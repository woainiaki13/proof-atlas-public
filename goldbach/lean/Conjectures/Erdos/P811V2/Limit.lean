import Conjectures.Erdos.P811V2.Sampling
import Conjectures.Erdos.P811V2.M01
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Tauto

set_option maxHeartbeats 80000000 in
section
set_option maxRecDepth 64000 in
section
namespace P811

/- A single subsequence for all arities -/

section
open Filter MeasureTheory TopologicalSpace
open scoped Topology
namespace P811ProbabilitySubsequence
lemma tendsto {X: ℕ→ Type*}
    [∀ k,TopologicalSpace (X k)] [∀ k,T2Space (X k)]
    [∀ k,PseudoMetrizableSpace (X k)] [∀ k,SeparableSpace (X k)]
    [∀ k,MeasurableSpace (X k)] [∀ k,BorelSpace (X k)] [∀ k,CompactSpace (X k)]
    (seq: (t k: ℕ)→ ProbabilityMeasure (X k)) :
    ∃ (μ: (k: ℕ)→ ProbabilityMeasure (X k)) (φ: ℕ→ ℕ),
      StrictMono φ ∧ ∀ k,Tendsto (fun t=> seq (φ t) k) atTop (𝓝 (μ k)):= by
  obtain ⟨μ,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq seq
  exact ⟨μ,φ,hφ,tendsto_pi_nhds.mp hlim⟩
end P811ProbabilitySubsequence
end

namespace Erdos811Profile
open Filter MeasureTheory
open scoped Topology
lemma common_subsequence (orders: ℕ→ℕ) (pos : ∀ t,0< orders t)
    (c: (t: ℕ)→Fin (orders t)→Fin (orders t)→Fin 6) :
    ∃ (μ: (k: ℕ)→ProbabilityMeasure (Profile k)) (φ: ℕ→ℕ),
      StrictMono φ∧ ∀ k,Tendsto (fun t=>law k (pos (φ t)) (c (φ t))) atTop (𝓝 (μ k)):=
  P811ProbabilitySubsequence.tendsto (X:=Profile) (fun t k=>law k (pos t) (c t))
end Erdos811Profile

/- Collision estimates, moments and the trace -/

section
open Finset Filter MeasureTheory
open Erdos811Profile Erdos811Weights Erdos811LimitLower Erdos811Mixed
open Erdos811Marginals Erdos811Sampling
namespace Erdos811ExtensionSupport
abbrev Word (k: ℕ):=Fin k→Fin 6
noncomputable def occupied {k: ℕ} (p:Profile k):Finset (Word k):=
  univ.filter (fun q=>0< (p q: ℝ))
end Erdos811ExtensionSupport
end
section
open Finset Filter MeasureTheory
open Erdos811Profile Erdos811Limit Erdos811Weights Erdos811Sampling Erdos811Moments
open scoped Topology
namespace Erdos811RootPermutations
def rename {k: ℕ} (σ:Equiv.Perm (Fin k)) (p:Profile k):Profile k:=
  fun w=>p (w ∘ σ.symm)
lemma continuous_rename {k: ℕ} (σ:Equiv.Perm (Fin k)) :
    Continuous (rename σ):=by
  unfold rename
  fun_prop [Erdos811Marginals.mass,Erdos811Marginals.transition,Erdos811Mixed.agrees,Erdos811Mixed.differs,Erdos811Mixed.mixed,Erdos811Profile.parent,Erdos811RootPermutations.rename,Erdos811Sampling.residual]
lemma rename_empirical {n k: ℕ} (hn: 0< n) (c:Fin n→Fin n→Fin 6)
    (σ:Equiv.Perm (Fin k)) (a:Fin k→Fin n) :
    rename σ (empirical hn c a)=empirical hn c (a ∘ σ):=by
  funext w
  apply Subtype.ext
  change ↑(empirical hn c a (w ∘ σ.symm))=(empirical hn c (a ∘ σ) w: ℝ)
  rw [empirical_eq,empirical_eq]
  have eq:block c a (w ∘ σ.symm)=block c (a ∘ σ) w:=by
    ext z
    simp only [block,mem_filter,mem_univ,true_and,Function.comp_apply]
    constructor
    · intro h i
      simpa using h (σ i)
    · intro h i
      simpa using h (σ.symm i)
  rw [eq]
lemma empirical_invariant {n k: ℕ} (hn: 0< n) (c:Fin n→Fin n→Fin 6)
    (σ:Equiv.Perm (Fin k)) (g:Profile k→ℝ) (hg:Measurable g) :
    (∫ p,g (rename σ p) ∂(law k hn c:Measure (Profile k))) =
      ∫ p,g p ∂(law k hn c:Measure (Profile k)):=by
  rw [integral_law_avg hn c (fun p=>g (rename σ p)) (hg.comp (continuous_rename σ).measurable),
    integral_law_avg hn c g hg]
  simp only [rename_empirical,avg]
  congr 1
  let reindex: (Fin k→Fin n) ≃ (Fin k→Fin n):=
    { toFun:=fun a=>a ∘ σ
      invFun:=fun a=>a ∘ σ.symm
      left_inv:=fun a=>by funext i; simp
      right_inv:=fun a=>by funext i; simp }
  exact reindex.sum_comp (fun a=>g (empirical hn c a))
lemma invariant_limit {k: ℕ} {orders: ℕ→ℕ} (pos : ∀ t,0< orders t)
    (c: (t: ℕ)→Fin (orders t)→Fin (orders t)→Fin 6)
    {μ:ProbabilityMeasure (Profile k)}
    (conv:Tendsto (fun t=>law k (pos t) (c t)) atTop (𝓝 μ)) (σ:Equiv.Perm (Fin k)) :
    (μ:Measure (Profile k)).map (rename σ)=μ:=by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map (continuous_rename σ).aemeasurable g.continuous.aestronglyMeasurable]
  apply tendsto_nhds_unique ((weak_test conv (g.continuous.comp (continuous_rename σ))).congr ?_)
    (weak_test conv g.continuous)
  intro t
  exact empirical_invariant (pos t) (c t) σ g g.continuous.measurable
lemma parent_law {orders: ℕ→ℕ} (pos : ∀ t,0< orders t)
    (c: (t: ℕ)→Sym2 (Fin (orders t))→Fin 6)
    {μ: (k: ℕ)→ProbabilityMeasure (Profile k)}
    (conv : ∀ k,Tendsto (fun t=>law k (pos t) (fun x z=>c t s(x,z))) atTop (𝓝 (μ k)))
    (k: ℕ) :
    (μ (k+1):Measure (Profile (k+1))).map parent=(μ k:Measure (Profile k)):=by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map (continuous_parent k).aemeasurable g.continuous.aestronglyMeasurable]
  exact limit_projection pos c conv g.continuous
lemma total_limit {k: ℕ} {orders: ℕ→ℕ} (pos : ∀ t,0< orders t)
    (c: (t: ℕ)→Fin (orders t)→Fin (orders t)→Fin 6)
    {μ:ProbabilityMeasure (Profile k)}
    (conv:Tendsto (fun t=>law k (pos t) (c t)) atTop (𝓝 μ)) :
    ∀ᵐ p ∂(μ:Measure (Profile k)),(∑ w,(p w: ℝ))=1:=by
  let test (p:Profile k):= |(∑ w,(p w: ℝ)) - 1|
  have ht:Continuous test:=by unfold test; fun_prop [Erdos811Marginals.mass,Erdos811Marginals.transition,Erdos811Mixed.agrees,Erdos811Mixed.differs,Erdos811Mixed.mixed,Erdos811Profile.parent,Erdos811RootPermutations.rename,Erdos811Sampling.residual]
  have lim:=weak_test conv ht
  have zero: (∫ p,test p ∂(μ:Measure (Profile k)))=0:=by
    apply tendsto_nhds_unique lim
    apply Tendsto.congr _ (tendsto_const_nhds (x:=(0: ℝ)))
    intro t
    rw [integral_law_avg (pos t) (c t) test ht.measurable]
    simp [test,empirical_total,avg]
  have ae_zero:=(integral_eq_zero_iff_of_nonneg (fun p=>abs_nonneg _) (compact_integrable _ ht)).mp zero
  filter_upwards [ae_zero] with p hp
  exact sub_eq_zero.mp (abs_eq_zero.mp hp)
end Erdos811RootPermutations
end
section
open Finset Erdos811Moments
namespace Erdos811Collisions
lemma equal_pair_count {V:Type*} [Fintype V] [DecidableEq V] {k: ℕ}
    {i j:Fin (k+1)} (hij:i ≠ j) :
    ((univ:Finset (Fin (k+1)→V)).filter (fun f=>f i=f j)).card≤
      (Fintype.card V)^k:=by
  let S:=(univ:Finset (Fin (k+1)→V)).filter (fun f=>f i=f j)
  let restrict: (Fin (k+1)→V)→(Fin k→V):=fun f l=>f (j.succAbove l)
  have inj:Set.InjOn restrict (↑S:Set (Fin (k+1)→V)):=by
    intro f hf g hg heq
    have hfi:f i=f j:=(mem_filter.mp hf).2
    have hgi:g i=g j:=(mem_filter.mp hg).2
    have other : ∀ a:Fin k,f (j.succAbove a)=g (j.succAbove a):=congrFun heq
    have i_eq:f i=g i:=by
      obtain ⟨a,ha⟩ :=Fin.exists_succAbove_eq hij
      rw [← ha]
      exact other a
    funext a
    refine Fin.succAboveCases j ?_ other a
    exact hfi.symm.trans (i_eq.trans hgi)
  calc
    S.card=(S.image restrict).card:=(card_image_of_injOn inj).symm
    _≤Fintype.card (Fin k→V):=card_le_univ _
    _=(Fintype.card V)^k:=by simp
lemma avg_noninjective {n: ℕ} (hn: 0< n) (f: (Fin 6→Fin n)→ℝ)
    (cap : ∀ a,f a≤1) (vanish : ∀ a,Function.Injective a→f a=0) :
    avg f≤36/(n:ℝ):=by
  classical
  let term (a:Fin 6→Fin n) (pair:Fin 6 × Fin 6): ℝ:=
    if pair.1 ≠ pair.2∧a pair.1=a pair.2 then 1 else 0
  have nonnegTerm (a:Fin 6→Fin n) (pair:Fin 6 × Fin 6) :
      0≤term a pair:=by
    unfold term
    split <;> norm_num
  have point (a:Fin 6→Fin n):f a≤ ∑ pair,term a pair:=by
    by_cases ha:Function.Injective a
    · rw [vanish a ha]
      exact sum_nonneg (fun p _=>nonnegTerm a p)
    · unfold Function.Injective at ha
      push Not at ha
      obtain ⟨i,j,h,hij⟩ :=ha
      exact (cap a).trans (by
        simpa [term,hij,h] using
          single_le_sum (f:=term a) (fun p _=>nonnegTerm a p) (mem_univ (i,j)))
  have term_bound (p:Fin 6 × Fin 6): (∑ a,term a p)≤(n:ℝ)^5:=by
    by_cases h:p.1=p.2
    · have h0 : ∀ a,term a p=0:=fun _=>by simp [term,h]
      simp [h0]
    · unfold term
      simp only [h,ne_eq,not_false_eq_true,true_and]
      rw [← Finset.natCast_card_filter]
      exact_mod_cast (show _≤n^5 by simpa using (equal_pair_count (V:=Fin n) h))
  have total: (∑ a,f a)≤36* (n:ℝ)^5:=by
    calc
      ∑ a,f a≤ ∑ a, ∑ p,term a p:=sum_le_sum (fun a _=>point a)
      _= ∑ p, ∑ a,term a p:=sum_comm
      _≤ ∑ _:Fin 6 × Fin 6,(n:ℝ)^5:=sum_le_sum (fun p _=>term_bound p)
      _=36* (n:ℝ)^5:=by norm_num
  have hp: (0:ℝ)< n:=by exact_mod_cast hn
  simp only [avg,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  rw [div_le_iff₀ (pow_pos hp _)]
  suffices (36/(n:ℝ))* (n:ℝ)^6=36* (n:ℝ)^5 by rwa [this]
  field_simp
end Erdos811Collisions
end
section
open Finset Filter MeasureTheory
open Erdos811Profile Erdos811Sampling Erdos811Moments Erdos811Marginals
open Erdos811Collisions Erdos811Limit Erdos811Weights P811
open scoped Topology
namespace Erdos811CycleSampling
private lemma avg_binary {V W:Type*} [Fintype V] [Fintype W]
    (f:V × W→ℝ):avg (fun v=>avg (fun w=>f (v,w)))=avg f:=by
  simp only [avg,Fintype.card_prod,Nat.cast_mul, ← sum_div,div_div,Fintype.sum_prod_type]
  rw [mul_comm (Fintype.card W: ℝ)]
private lemma avg_reindex {V W:Type*} [Fintype V] [Fintype W]
    (e:V ≃ W) (f:W→ℝ):avg (f ∘ e)=avg f:=by
  simp only [avg,Function.comp_apply,Equiv.sum_comp e f,Fintype.card_congr e]
private lemma prod_avg {I V:Type*} [Fintype I] [DecidableEq I] [Fintype V]
    (f:I→V→ℝ): (∏ i,avg (f i))=avg (fun a:I→V=> ∏ i,f i (a i)):=by
  classical
  simp only [avg,Fintype.card_fun,Nat.cast_pow,Finset.prod_div_distrib,Finset.prod_const,
    card_univ,Fintype.prod_sum]
def rootIndex (i:Fin 3):Fin 6:= ⟨2*i.val,by omega⟩
def colIndex (i:Fin 3):Fin 6:= ⟨2*i.val+1,by omega⟩
noncomputable def interleave (V:Type*): ((Fin 3→V) × (Fin 3→V)) ≃ (Fin 6→V) where
  toFun ar:= ![ar.1 0,ar.2 0,ar.1 1,ar.2 1,ar.1 2,ar.2 2]
  invFun f:=(fun i=>f (rootIndex i),fun i=>f (colIndex i))
  left_inv ar:=by
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  right_inv f:=by
    funext i
    fin_cases i <;> rfl
noncomputable def tripleProduct (p:Profile 3) (g:Fin 6→Fin 6): ℝ:=
  ∏ i:Fin 3,transition p i (i+1) (g (rootIndex i)) (g (colIndex i))
lemma continuous_tripleProduct (g:Fin 6→Fin 6) :
    Continuous (fun p=>tripleProduct p g):=by
  unfold tripleProduct
  fun_prop [Erdos811CycleSampling.tripleProduct,Erdos811Marginals.mass,Erdos811Marginals.transition,Erdos811Mixed.agrees,Erdos811Mixed.differs,Erdos811Mixed.mixed,Erdos811Profile.parent,Erdos811RootPermutations.rename,Erdos811Sampling.residual]
lemma tripleProduct_nonneg (p:Profile 3) (g:Fin 6→Fin 6) :
    0≤tripleProduct p g:=prod_nonneg (fun _ _=>transition_nonneg _ _ _ _ _)
noncomputable def cycleEvent {n: ℕ} (c:Sym2 (Fin n)→Fin 6) (g:Fin 6→Fin 6)
    (f:Fin 6→Fin n): ℝ:=
  if ∀ j,c s(f j,f (j+1))=g j then 1 else 0
lemma sample_cycle {n: ℕ} (hn: 0< n) (c:Sym2 (Fin n)→Fin 6) (g:Fin 6→Fin 6) :
    avg (fun a=>tripleProduct (empirical hn (fun x y=>c s(x,y)) a) g) =
      avg (cycleEvent c g):=by
  classical
  unfold tripleProduct
  simp_rw [finite_transition,prod_avg]
  rw [← avg_reindex (interleave (Fin n)) (cycleEvent c g), ← avg_binary]
  congr 1
  funext a
  congr 1
  funext b
  simp only [Fin.prod_univ_three,cycleEvent,Fin.forall_fin_succ,Fin.forall_fin_zero,
    Function.comp_apply]
  change
    (if c s(a 0,b 0)=g 0∧c s(a 1,b 0)=g 1 then (1:ℝ) else 0) *
    (if c s(a 1,b 1)=g 2∧c s(a 2,b 1)=g 3 then 1 else 0) *
    (if c s(a 2,b 2)=g 4∧c s(a 0,b 2)=g 5 then 1 else 0) =
    (if c s(a 0,b 0)=g 0∧c s(b 0,a 1)=g 1∧
        c s(a 1,b 1)=g 2∧c s(b 1,a 2)=g 3∧
        c s(a 2,b 2)=g 4∧c s(b 2,a 0)=g 5∧True then 1 else 0)
  rw [Sym2.eq_swap (a:=b 0),Sym2.eq_swap (a:=b 1),Sym2.eq_swap (a:=b 2)]
  split_ifs <;> simp_all
lemma no_rainbow_product {orders: ℕ→ℕ} (pos : ∀ t,0< orders t)
    (c: (t: ℕ)→Sym2 (Fin (orders t))→Fin 6)
    {μ:ProbabilityMeasure (Profile 3)}
    (conv:Tendsto (fun t=>law 3 (pos t) (fun x z=>c t s(x,z))) atTop (𝓝 μ))
    (grow:Tendsto orders atTop atTop) (free : ∀ t f, ¬ RainbowC6 (c t) f)
    {g:Fin 6→Fin 6} (hg:Function.Injective g) :
    ∀ᵐ p ∂(μ:Measure _),tripleProduct p g=0:=by
  have cont:=continuous_tripleProduct g
  have eq:=weak_test conv cont
  have zero:Tendsto
      (fun t=> ∫ p,tripleProduct p g ∂(law 3 (pos t) (fun x z=>c t s(x,z)):Measure _))
      atTop (𝓝 0):=by
    refine squeeze_zero (g:=fun t=>36/(orders t:ℝ))
      (fun t=>integral_nonneg (fun p=>tripleProduct_nonneg p g)) (fun t=> ?_) ?_
    · rw [integral_law_avg (pos t) _ _ cont.measurable,sample_cycle]
      apply avg_noninjective (pos t)
      · intro a
        unfold cycleEvent
        split <;> norm_num
      · intro a ha
        unfold cycleEvent
        rw [if_neg]
        intro h
        apply free t a
        refine ⟨ha, ?_⟩
        intro i j hEq
        exact hg (by rw [← h i, ← h j]; exact hEq)
    · simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=(36:ℝ))).mul
        ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp grow)
  exact (integral_eq_zero_iff_of_nonneg (fun p=>tripleProduct_nonneg p g)
    (compact_integrable _ cont)).mp (tendsto_nhds_unique eq zero)
end Erdos811CycleSampling
end
section
open Finset Filter MeasureTheory
open Erdos811Profile Erdos811Sampling Erdos811Rectangle Erdos811Limit Erdos811Weights
open scoped Topology
namespace Erdos811LimitRectangle
lemma transpose_moments {orders: ℕ→ ℕ} (pos : ∀ t,0< orders t)
    (c: (t: ℕ)→ Sym2 (Fin (orders t))→ Fin 6) {k: ℕ}
    {μ: (k: ℕ)→ ProbabilityMeasure (Profile k)}
    (conv : ∀ k,Tendsto (fun t=> law k (pos t) (fun x z=> c t s(x,z))) atTop (𝓝 (μ k)))
    (q r: Fin k→ Fin 6) :
    (∫ p,(p q: ℝ)* (p r: ℝ) ∂(μ k: Measure (Profile k))) =
      ∫ p, ∏ i,(p ![q i,r i]: ℝ) ∂(μ 2: Measure (Profile 2)):= by
  let f (p: Profile k):= (p q: ℝ)* (p r: ℝ)
  let g (p: Profile 2) := ∏ i,(p ![q i,r i]: ℝ)
  have hf: Continuous f:= by unfold f; fun_prop [Erdos811CycleSampling.tripleProduct,Erdos811Marginals.mass,Erdos811Marginals.transition,Erdos811Mixed.agrees,Erdos811Mixed.differs,Erdos811Mixed.mixed,Erdos811Profile.parent,Erdos811RootPermutations.rename,Erdos811Sampling.residual]
  have hg: Continuous g:= by unfold g; fun_prop [Erdos811CycleSampling.tripleProduct,Erdos811Marginals.mass,Erdos811Marginals.transition,Erdos811Mixed.agrees,Erdos811Mixed.differs,Erdos811Mixed.mixed,Erdos811Profile.parent,Erdos811RootPermutations.rename,Erdos811Sampling.residual]
  apply tendsto_nhds_unique ((weak_test (conv k) hf).congr ?_) (weak_test (conv 2) hg)
  intro t
  rw [integral_law_avg (pos t) _ f hf.measurable,integral_law_avg (pos t) _ g hg.measurable]
  exact empirical_rectangle (pos t) _ (fun x z=> by rw [Sym2.eq_swap]) q r
end Erdos811LimitRectangle
end
section
open Finset MeasureTheory Filter
namespace Erdos811Variance
lemma flat_of_trace {I Ω: Type*} [Fintype I] [MeasurableSpace Ω]
    (μ: Measure Ω) (X: I→ I→ Ω→ ℝ)
    (hi : ∀ i j,Integrable (fun p=> X i j p ^ 2) μ)
    (hj : ∀ i j,Integrable (fun p=> X i i p* X j j p) μ)
    (rect : ∀ i j,(∫ p,X i j p ^ 2 ∂μ) = ∫ p,X i i p* X j j p ∂μ)
    (trace : ∀ᵐ p ∂μ, ∑ i,X i i p= 0) :
    ∀ᵐ p ∂μ, ∀ i j,X i j p= 0:= by
  classical
  have total: (∑ i, ∑ j, ∫ p,X i j p ^ 2 ∂μ)= 0:= by
    simp_rw [rect]
    have eq: (∫ p,(∑ i,X i i p)* (∑ j,X j j p) ∂μ) =
        ∑ i, ∑ j, ∫ p,X i i p* X j j p ∂μ:= by
      simp_rw [Finset.sum_mul,Finset.mul_sum]
      rw [integral_finsetSum _ (fun i _=> integrable_finsetSum _ (fun j _=> hj i j))]
      exact sum_congr rfl (fun i _=> integral_finsetSum _ (fun j _=> hj i j))
    rw [← eq]
    trans ∫ _: Ω,(0:ℝ) ∂μ
    · apply integral_congr_ae
      filter_upwards [trace] with p hp
      simp [hp]
    · simp
  have nn (i j: I): 0 ≤ ∫ p,X i j p ^ 2 ∂μ:= integral_nonneg (fun _=> sq_nonneg _)
  refine ae_all_iff.2 (fun i=> ae_all_iff.2 (fun j => ?_))
  have row:= (sum_eq_zero_iff_of_nonneg (fun k _=> sum_nonneg (fun l _=> nn k l))).mp total i (mem_univ i)
  have h:= (sum_eq_zero_iff_of_nonneg (fun k _=> nn i k)).mp row j (mem_univ j)
  have a:= (integral_eq_zero_iff_of_nonneg (fun p=> sq_nonneg (X i j p)) (hi i j)).mp h
  filter_upwards [a] with p hp
  change X i j p ^ 2= 0 at hp
  nlinarith
end Erdos811Variance
end
section
open Finset Filter MeasureTheory
open Erdos811Limit Erdos811LimitRectangle Erdos811Profile Erdos811Weights
open Erdos811Marginals Erdos811Variance P811
open scoped Topology
namespace Erdos811LimitTrace
variable {orders: ℕ→ ℕ} (pos : ∀ t,0< orders t)
    (c: (t: ℕ)→ Sym2 (Fin (orders t))→ Fin 6)
    {μ: (k: ℕ)→ ProbabilityMeasure (Profile k)}
    (conv : ∀ k,Tendsto (fun t=> law k (pos t) (fun x z=> c t s(x,z))) atTop (𝓝 (μ k)))
    (grow: Tendsto orders atTop atTop) (modulus : ∀ t,orders t % 6= 1)
    (hc : ∀ t,Balanced (c t))
include conv grow modulus hc in
lemma first_moment (i j: Fin 6) :
    (∫ p,(p ![i,j]: ℝ) ∂(μ 2: Measure (Profile 2)))= 1/36:= by
  let q: Fin 1→ Fin 6:= fun _=> i
  have word: Fin.snoc q j = ![i,j]:= by
    funext t
    fin_cases t <;> rfl
  have calibration:= limit_calibration pos c conv grow modulus hc
    (g:= fun _: Profile 1=> (1:ℝ)) continuous_const q j
  simp only [Erdos811Sampling.residual,one_mul,word] at calibration
  have leafCon: Continuous (fun p: Profile 2=> (p ![i,j]: ℝ)):= by fun_prop [Erdos811CycleSampling.tripleProduct,Erdos811Marginals.mass,Erdos811Marginals.transition,Erdos811Mixed.agrees,Erdos811Mixed.differs,Erdos811Mixed.mixed,Erdos811Profile.parent,Erdos811RootPermutations.rename,Erdos811Sampling.residual]
  have parentCon: Continuous (fun p: Profile 2=> ((parent p q: ℝ)/6)):= by fun_prop [Erdos811CycleSampling.tripleProduct,Erdos811Marginals.mass,Erdos811Marginals.transition,Erdos811Mixed.agrees,Erdos811Mixed.differs,Erdos811Mixed.mixed,Erdos811Profile.parent,Erdos811RootPermutations.rename,Erdos811Sampling.residual]
  rw [integral_sub (compact_integrable _ leafCon) (compact_integrable _ parentCon)] at calibration
  have outcome:= sub_eq_zero.mp calibration
  rw [outcome,limit_projection pos c conv (g:= fun p: Profile 1=> (p q: ℝ)/6) (by fun_prop [Erdos811CycleSampling.tripleProduct,Erdos811Marginals.mass,Erdos811Marginals.transition,Erdos811Mixed.agrees,Erdos811Mixed.differs,Erdos811Mixed.mixed,Erdos811Profile.parent,Erdos811RootPermutations.rename,Erdos811Sampling.residual])]
  have bal:= balanced_limit pos c (conv 1) grow modulus hc 0 i
  have eq (p: Profile 1): mass p (fun w=> decide (w 0= i))= p q:= by
    unfold mass
    rw [show (univ.filter (fun w: Fin 1→ Fin 6=> decide (w 0= i)=true))= {q} by
      ext w
      simp only [mem_filter,mem_univ,true_and,decide_eq_true_eq,mem_singleton]
      constructor
      · intro h
        funext t
        fin_cases t
        exact h
      · rintro rfl
        rfl,sum_singleton]
  have aEq : ∀ᵐ p ∂(μ 1: Measure (Profile 1)),(p q: ℝ)/6= 1/36:= by
    filter_upwards [bal] with p hp
    rw [eq] at hp
    rw [hp]
    norm_num
  rw [integral_congr_ae aEq,integral_const]
  simp
noncomputable def centered (i j: Fin 6) (p: Profile 2): ℝ:= (p ![i,j]: ℝ) - 1/36
lemma continuous_centered (i j: Fin 6): Continuous (centered i j):= by
  unfold centered
  fun_prop [Erdos811CycleSampling.tripleProduct,Erdos811LimitTrace.centered,Erdos811Marginals.mass,Erdos811Marginals.transition,Erdos811Mixed.agrees,Erdos811Mixed.differs,Erdos811Mixed.mixed,Erdos811Profile.parent,Erdos811RootPermutations.rename,Erdos811Sampling.residual]
include conv grow modulus hc in
lemma centered_transpose (i j: Fin 6) :
    (∫ p,centered i j p ^ 2 ∂(μ 2: Measure (Profile 2))) =
      ∫ p,centered i i p* centered j j p ∂(μ 2: Measure (Profile 2)):= by
  let M: Measure (Profile 2):= μ 2
  let f (a b: Fin 6) (p: Profile 2): ℝ:= (p ![a,b]: ℝ)
  have C (a b: Fin 6): Continuous (f a b):= by unfold f; fun_prop [Erdos811CycleSampling.tripleProduct,Erdos811LimitTrace.centered,Erdos811Marginals.mass,Erdos811Marginals.transition,Erdos811Mixed.agrees,Erdos811Mixed.differs,Erdos811Mixed.mixed,Erdos811Profile.parent,Erdos811RootPermutations.rename,Erdos811Sampling.residual]
  have one (a b: Fin 6): (∫ p,f a b p ∂M)= 1/36 :=
    first_moment pos c conv grow modulus hc a b
  have core:= transpose_moments pos c conv ![i,j] ![i,j]
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at core
  change (∫ p,f i j p* f i j p ∂M) = ∫ p,f i i p* f j j p ∂M at core
  have expansion (a b d e: Fin 6) :
      (∫ p,centered a b p* centered d e p ∂M) =
        (∫ p,f a b p* f d e p ∂M) - (1/36)^2:= by
    have hf: Continuous (fun p=> f a b p* f d e p):= (C _ _).mul (C _ _)
    have ha: Continuous (fun p=> (1/36:ℝ)*f a b p):= continuous_const.mul (C _ _)
    have hd: Continuous (fun p=> (1/36:ℝ)*f d e p):= continuous_const.mul (C _ _)
    have point (p: Profile 2) :
        centered a b p* centered d e p =
          (f a b p* f d e p - (1/36)*f a b p - (1/36)*f d e p)+ (1/36)^2:= by
      unfold centered f
      ring
    simp_rw [point]
    rw [integral_add (f:= fun p=> f a b p* f d e p - (1/36)*f a b p - (1/36)*f d e p)
      (compact_integrable _ ((hf.sub ha).sub hd)) (integrable_const _),
      integral_sub (f:= fun p=> f a b p* f d e p - (1/36)*f a b p)
        (compact_integrable _ (hf.sub ha)) (compact_integrable _ hd),
      integral_sub (compact_integrable _ hf) (compact_integrable _ ha)]
    simp only [integral_const_mul,one,integral_const,probReal_univ,one_smul]
    ring
  simp only [pow_two]
  rw [expansion,expansion,core]
include conv grow modulus hc in
lemma all_pair_cells_positive
    (htrace : ∀ᵐ p ∂(μ 2: Measure (Profile 2)),(1/6:ℝ) ≤ ∑ i,(p ![i,i]: ℝ)) :
    ∀ᵐ p ∂(μ 2: Measure (Profile 2)), ∀ i j,(p ![i,j]: ℝ)= 1/36:= by
  let M: Measure (Profile 2):= μ 2
  let trace (p: Profile 2) := ∑ i,centered i i p
  have hCont: Continuous trace:= by unfold trace; fun_prop [Erdos811CycleSampling.tripleProduct,Erdos811LimitTrace.centered,Erdos811Marginals.mass,Erdos811Marginals.transition,Erdos811Mixed.agrees,Erdos811Mixed.differs,Erdos811Mixed.mixed,Erdos811Profile.parent,Erdos811RootPermutations.rename,Erdos811Sampling.residual]
  have sumCenter (p: Profile 2): trace p= (∑ i,(p ![i,i]: ℝ)) - 1/6:= by
    unfold trace centered
    rw [sum_sub_distrib]
    norm_num
  have nonneg : ∀ᵐ p ∂M,0≤ trace p:= by
    filter_upwards [htrace] with p hp
    simpa [sumCenter] using sub_nonneg.mpr hp
  have zero: (∫ p,trace p ∂M)= 0:= by
    unfold trace
    rw [integral_finsetSum _ (fun i _=> compact_integrable _ (continuous_centered i i))]
    apply sum_eq_zero
    intro i _
    have E: Continuous (fun p: Profile 2=> (p ![i,i]: ℝ)):= by fun_prop [Erdos811CycleSampling.tripleProduct,Erdos811LimitTrace.centered,Erdos811Marginals.mass,Erdos811Marginals.transition,Erdos811Mixed.agrees,Erdos811Mixed.differs,Erdos811Mixed.mixed,Erdos811Profile.parent,Erdos811RootPermutations.rename,Erdos811Sampling.residual]
    unfold centered
    rw [integral_sub (compact_integrable _ E) (integrable_const _),
      first_moment pos c conv grow modulus hc,integral_const]
    simp
  have vanish : ∀ᵐ p ∂M,trace p= 0 :=
    (integral_eq_zero_iff_of_nonneg_ae nonneg (compact_integrable _ hCont)).mp zero
  have flat:= flat_of_trace M centered
      (fun i j=> compact_integrable _ ((continuous_centered i j).pow 2))
      (fun i j=> compact_integrable _ ((continuous_centered i i).mul (continuous_centered j j)))
      (centered_transpose pos c conv grow modulus hc) vanish
  filter_upwards [flat] with p hp i j
  exact sub_eq_zero.mp (hp i j)
end Erdos811LimitTrace
end
section
open Finset Filter MeasureTheory
open Erdos811Profile Erdos811Sampling Erdos811RootPermutations Erdos811Marginals
open Erdos811CycleSampling Erdos811LimitTrace P811
open scoped Topology
namespace Erdos811FlatContradiction
lemma transition_renamed {k: ℕ} (p: Profile k) (σ: Equiv.Perm (Fin k))
    (a b: Fin k) (u v: Fin 6) :
    transition (rename σ p) a b u v= transition p (σ a) (σ b) u v:= by
  classical
  let reindex: (Fin k→ Fin 6) ≃ (Fin k→ Fin 6) :=
    { toFun:= fun w=> w ∘ σ.symm
      invFun:= fun w=> w ∘ σ
      left_inv:= fun w=> by funext i; simp
      right_inv:= fun w=> by funext i; simp }
  simp only [transition,mass,Finset.sum_filter,decide_eq_true_eq,rename]
  have eq (w: Fin k→ Fin 6) :
      (if w a= u∧ w b= v then (p (w ∘ σ.symm): ℝ) else 0) =
        (if reindex w (σ a)= u∧ reindex w (σ b)= v then (p (reindex w): ℝ) else 0):= by
    simp [reindex]
  simp_rw [eq]
  exact reindex.sum_comp (fun w=> if w (σ a)= u∧ w (σ b)= v then (p w: ℝ) else 0)
lemma transition_projection (p: Profile 3) (u v: Fin 6) :
    (parent p ![u,v]: ℝ)= min 1 (transition p 0 1 u v):= by
  classical
  change min 1 (∑ l: Fin 6,(p (Fin.snoc ![u,v] l): ℝ))= _
  congr 1
  rw [transition,mass,Finset.sum_filter,sum_snoc]
  apply sum_congr rfl
  intro l _
  have first (a: Fin 2→ Fin 6) :
      ((Fin.snoc a l: Fin 3→ Fin 6) 0= u ∧
        (Fin.snoc a l: Fin 3→ Fin 6) 1= v)↔ a = ![u,v]:= by
    constructor
    · rintro ⟨h₀,h₁⟩
      funext i
      fin_cases i
      · exact h₀
      · exact h₁
    · rintro rfl
      exact ⟨rfl,rfl⟩
  simp_rw [decide_eq_true_eq,first]
  simp
lemma uniform_pairs_impossible {orders: ℕ→ ℕ} (pos : ∀ t,0< orders t)
    (c: (t: ℕ)→ Sym2 (Fin (orders t))→ Fin 6)
    {μ: (k: ℕ)→ ProbabilityMeasure (Profile k)}
    (conv : ∀ k,Tendsto (fun t=> law k (pos t) (fun x z=> c t s(x,z))) atTop (𝓝 (μ k)))
    (grow: Tendsto orders atTop atTop) (free : ∀ t f, ¬ RainbowC6 (c t) f)
    (flat : ∀ᵐ p ∂(μ 2: Measure (Profile 2)), ∀ u v,(p ![u,v]: ℝ)= 1/36): False:= by
  have parentLaw:= parent_law pos c conv 2
  have posPair (i: Fin 3) (u v: Fin 6) :
      ∀ᵐ p ∂(μ 3: Measure (Profile 3)),0< transition p i (i+1) u v:= by
    let σ: Equiv.Perm (Fin 3):= Equiv.addRight i
    have ren:= invariant_limit pos (fun t x z=> c t s(x,z)) (conv 3) σ
    have proj: ((μ 3: Measure (Profile 3)).map (rename σ)).map parent= μ 2:= by rw [ren,parentLaw]
    rw [Measure.map_map (continuous_parent 2).measurable (continuous_rename σ).measurable] at proj
    have flatCell : ∀ᵐ p ∂(μ 2: Measure (Profile 2)),(p ![u,v]: ℝ)= 1/36:= by
      filter_upwards [flat] with p hp
      exact hp u v
    rw [← proj] at flatCell
    have measurableCell: MeasurableSet {p: Profile 2 | (p ![u,v]: ℝ)= 1/36}:= by
      exact measurableSet_eq_fun (by fun_prop [Erdos811CycleSampling.tripleProduct,Erdos811LimitTrace.centered,Erdos811Marginals.mass,Erdos811Marginals.transition,Erdos811Mixed.agrees,Erdos811Mixed.differs,Erdos811Mixed.mixed,Erdos811Profile.parent,Erdos811RootPermutations.rename,Erdos811Sampling.residual]) measurable_const
    have pull:= (ae_map_iff
      ((continuous_parent 2).comp (continuous_rename σ)).aemeasurable measurableCell).mp flatCell
    filter_upwards [pull] with p hp
    change (parent (rename σ p) ![u,v]: ℝ)= 1/36 at hp
    rw [transition_projection,transition_renamed] at hp
    have low: 0< transition p (σ 0) (σ 1) u v:= by
      apply (show (0:ℝ)< 1/36 by norm_num).trans_le
      rw [← hp]
      exact min_le_right _ _
    change 0< transition p ((0: Fin 3)+i) ((1: Fin 3)+i) u v at low
    simpa [add_comm] using low
  have positive : ∀ᵐ p ∂(μ 3: Measure (Profile 3)),0< tripleProduct p id:= by
    have allPos:= ae_all_iff.2 (fun i =>
      posPair i (rootIndex i) (colIndex i))
    filter_upwards [allPos] with p hp
    exact prod_pos (fun i _=> hp i)
  have zero:= no_rainbow_product pos c (conv 3) grow free (g:= id) Function.injective_id
  have impossible : ∀ᵐ p ∂(μ 3: Measure (Profile 3)),False:= by
    filter_upwards [positive,zero] with p hp hz
    exact hp.ne' hz
  have h1:= ae_iff.mp impossible
  simp at h1
lemma low_trace_has_positive_mass {orders: ℕ→ ℕ} (pos : ∀ t,0< orders t)
    (c: (t: ℕ)→ Sym2 (Fin (orders t))→ Fin 6)
    {μ: (k: ℕ)→ ProbabilityMeasure (Profile k)}
    (conv : ∀ k,Tendsto (fun t=> law k (pos t) (fun x z=> c t s(x,z))) atTop (𝓝 (μ k)))
    (grow: Tendsto orders atTop atTop) (modulus : ∀ t,orders t % 6= 1) (hc : ∀ t,Balanced (c t))
    (free : ∀ t f, ¬ RainbowC6 (c t) f) :
    (μ 2: Measure (Profile 2)) {p | (∑ i,(p ![i,i]: ℝ))< 1/6} ≠ 0:= by
  intro zero
  have trace : ∀ᵐ p ∂(μ 2: Measure (Profile 2)),(1/6:ℝ) ≤ ∑ i,(p ![i,i]: ℝ):= by
    rw [ae_iff]
    simpa only [not_le] using zero
  exact uniform_pairs_impossible pos c conv grow free
    (all_pair_cells_positive pos c conv grow modulus hc trace)
end Erdos811FlatContradiction
end

/- No rainbow product in a limiting link graph -/

section
open Finset Filter MeasureTheory
open Erdos811Profile Erdos811LimitRectangle Erdos811Marginals
namespace Erdos811PaletteGraph
abbrev Color:=Fin 6
abbrev Edge:=Color × Color
abbrev PaletteGraph:=Finset Edge
def edge (a b:Color):Edge:=(min a b,max a b)
end Erdos811PaletteGraph
end
section
open Finset Erdos811PaletteGraph
namespace Erdos811LinkTypes
def simpleEdges:PaletteGraph:=univ.filter (fun e=>e.1< e.2)
def colors (e:Edge):Finset Color:= {e.1,e.2}
def conflict (A:PaletteGraph) (e f:Edge):Prop:=
  ∃ g∈A,Disjoint (colors e) (colors f)∧
    Disjoint (colors e) (colors g)∧Disjoint (colors f) (colors g)
instance (A:PaletteGraph) (e f:Edge):Decidable (conflict A e f):=by
  unfold conflict
  infer_instance
def compatible (A U V:PaletteGraph):Prop:=
  ∀ e∈U, ∀ f∈V, ¬ conflict A e f
end Erdos811LinkTypes
end
section
open Finset Filter MeasureTheory
open Erdos811Profile Erdos811PaletteGraph Erdos811LinkTypes Erdos811Marginals
open Erdos811CycleSampling
namespace Erdos811LinkSampling
noncomputable def linkGraph {k: ℕ} (p:Profile k) (a b:Fin k):PaletteGraph:=
  simpleEdges.filter (fun e=>0< transition p a b e.1 e.2∨0< transition p a b e.2 e.1)
lemma linkGraph_realize {k: ℕ} (p:Profile k) (a b:Fin k)
    {e:Edge} (membership:e∈linkGraph p a b) :
    ∃ u v,u ≠ v∧colors (u,v)=colors e∧0< transition p a b u v:=by
  obtain ⟨simple,h⟩ :=mem_filter.mp membership
  have ne:e.1 ≠ e.2:=(mem_filter.mp simple).2.ne
  rcases h with h | h
  · exact ⟨e.1,e.2,ne,rfl,h⟩
  · exact ⟨e.2,e.1,ne.symm,pair_comm _ _,h⟩
private lemma six_distinct {a b c d e f:Color}
    (ab:a ≠ b) (cd:c ≠ d) (ef:e ≠ f)
    (first:Disjoint (colors (a,b)) (colors (c,d)))
    (second:Disjoint (colors (a,b)) (colors (e,f)))
    (third:Disjoint (colors (c,d)) (colors (e,f))) :
    Function.Injective (![a,b,c,d,e,f]:Fin 6→ Color):=by
  simp only [colors,disjoint_left,mem_insert,mem_singleton] at first second third
  have h₁ (x y:Color) (hx:x=a∨x=b) (hy:y=c∨y=d):x ≠ y:=by
    rintro rfl
    exact first hx hy
  have h₂ (x y:Color) (hx:x=a∨x=b) (hy:y=e∨y=f):x ≠ y:=by
    rintro rfl
    exact second hx hy
  have h₃ (x y:Color) (hx:x=c∨x=d) (hy:y=e∨y=f):x ≠ y:=by
    rintro rfl
    exact third hx hy
  let L:= [a,b,c,d,e,f]
  have nd:L.Nodup:=by
    simp [L,List.nodup_cons,ab,cd,ef,h₁ a c (Or.inl rfl) (Or.inl rfl),
      h₁ a d (Or.inl rfl) (Or.inr rfl),h₁ b c (Or.inr rfl) (Or.inl rfl),
      h₁ b d (Or.inr rfl) (Or.inr rfl),h₂ a e (Or.inl rfl) (Or.inl rfl),
      h₂ a f (Or.inl rfl) (Or.inr rfl),h₂ b e (Or.inr rfl) (Or.inl rfl),
      h₂ b f (Or.inr rfl) (Or.inr rfl),h₃ c e (Or.inl rfl) (Or.inl rfl),
      h₃ c f (Or.inl rfl) (Or.inr rfl),h₃ d e (Or.inr rfl) (Or.inl rfl),
      h₃ d f (Or.inr rfl) (Or.inr rfl)]
  have eq: (fun i:Fin 6=>L.get i)= ![a,b,c,d,e,f]:=by
    funext i
    fin_cases i <;> rfl
  rw [← eq]
  exact nd.injective_get
lemma compatible_links (p:Profile 3)
    (forbidden : ∀ g:Fin 6→Fin 6,Function.Injective g→tripleProduct p g=0) :
    compatible (linkGraph p 0 1) (linkGraph p 1 2) (linkGraph p 2 0):=by
  intro x hx y hy
  rintro ⟨z,hz,hxy,hxz,hyz⟩
  obtain ⟨a,b,hab,hzEq,ab⟩ :=linkGraph_realize p 0 1 hz
  obtain ⟨c,d,hcd,hxEq,cd⟩ :=linkGraph_realize p 1 2 hx
  obtain ⟨e,f,hef,hyEq,ef⟩ :=linkGraph_realize p 2 0 hy
  let g:Fin 6→Fin 6:= ![a,b,c,d,e,f]
  have hg:Function.Injective g:=
    six_distinct hab hcd hef (by rwa [hzEq,hxEq,disjoint_comm])
      (by rwa [hzEq,hyEq,disjoint_comm]) (by rwa [hxEq,hyEq])
  have pos: 0< tripleProduct p g:=by
    unfold tripleProduct
    rw [Fin.prod_univ_three]
    change 0< transition p 0 1 a b* transition p 1 2 c d* transition p 2 0 e f
    exact mul_pos (mul_pos ab cd) ef
  exact pos.ne' (forbidden g hg)
lemma typical_compatible (μ:Measure (Profile 3))
    (h : ∀ g:Fin 6→Fin 6,Function.Injective g→
      ∀ᵐ p ∂μ,tripleProduct p g=0) :
    ∀ᵐ p ∂μ,compatible (linkGraph p 0 1) (linkGraph p 1 2) (linkGraph p 2 0):=by
  have all : ∀ᵐ p ∂μ, ∀ g:Fin 6→Fin 6,
      Function.Injective g→tripleProduct p g=0:=by
    apply ae_all_iff.2
    intro g
    by_cases hg:Function.Injective g
    · filter_upwards [h g hg] with p hp _
      exact hp
    · exact Eventually.of_forall (fun _ hg' =>False.elim (hg hg'))
  filter_upwards [all] with p hp
  exact compatible_links p hp
end Erdos811LinkSampling
end

/- From a sequence of counterexamples to the finite classification problem -/

section
open Finset Filter MeasureTheory
open Erdos811Profile Erdos811RootPermutations Erdos811Marginals Erdos811Limit
open Erdos811LimitRectangle Erdos811LimitTrace Erdos811FlatContradiction
open Erdos811CycleSampling Erdos811LinkSampling Erdos811LinkTypes
open Erdos811Mixed Erdos811LimitLower Erdos811ParityApprox P811
open Erdos811ExtensionSupport
open scoped Topology
namespace Erdos811LawSystem
structure LawSystem (ε: ℝ) where
  μ: (k: ℕ)→ProbabilityMeasure (Profile k)
  total : ∀ k, ∀ᵐ p ∂(μ k:Measure (Profile k)), ∑ q,(p q: ℝ)=1
  uniform : ∀ k, ∀ᵐ p ∂(μ k:Measure (Profile k)), ∀ a i,
    mass p (fun q=>decide (q a=i))=1/6
  project : ∀ k,(μ (k+1):Measure (Profile (k+1))).map parent=(μ k:Measure (Profile k))
  permute : ∀ k σ,(μ k:Measure (Profile k)).map (rename σ)=μ k
  calibrated : ∀ k q l,
    (((μ (k+1):Measure (Profile (k+1))).withDensity
      (fun x=>ENNReal.ofReal (x (Fin.snoc q l): ℝ))).map parent) =
        (μ k:Measure (Profile k)).withDensity (fun p=>ENNReal.ofReal ((p q: ℝ)/6))
  mixing : ∀ k (r:Fin k) (H:Finset (Fin 6)),H.card=3→
    (μ k:Measure (Profile k)).withDensity (fun _=>ENNReal.ofReal ε)≤
      (((μ (k+1):Measure (Profile (k+1))).withDensity
        (fun x=>ENNReal.ofReal (mixed x H r.castSucc (Fin.last k)))).map parent)
  rectangles : ∀ k (q r:Word k),
    (∫ p,(p q: ℝ)*(p r: ℝ) ∂(μ k:Measure (Profile k))) =
      ∫ p, ∏ i,(p ![q i,r i]: ℝ) ∂(μ 2:Measure (Profile 2))
  compatible : ∀ᵐ p ∂(μ 3:Measure (Profile 3)),
    Erdos811LinkTypes.compatible (linkGraph p 0 1) (linkGraph p 1 2) (linkGraph p 2 0)
  firstMoment : ∀ i j,(∫ p,(p ![i,j]: ℝ) ∂(μ 2:Measure (Profile 2)))=1/36
  lowTrace: (μ 2:Measure (Profile 2)) {p | (∑ i,(p ![i,i]: ℝ))< 1/6} ≠ 0
lemma of_counterexamples {orders: ℕ→ℕ} (pos : ∀ t,0< orders t)
    (c: (t: ℕ)→Sym2 (Fin (orders t))→Fin 6)
    (grow:Tendsto orders atTop atTop) (modulus : ∀ t,orders t % 6=1)
    (hc : ∀ t,Balanced (c t)) (free : ∀ t f, ¬ RainbowC6 (c t) f)
    {δ: ℝ} (hδ: 0≤δ) (far : ∀ᶠ t in atTop,farFromCuts δ (c t)) :
    Nonempty (LawSystem (δ/3)):=by
  obtain ⟨μ,φ,hφ,converge⟩ :=common_subsequence orders pos (fun t x y=>c t s(x,y))
  let o (t: ℕ):=orders (φ t)
  let color (t: ℕ):Sym2 (Fin (o t))→Fin 6:=c (φ t)
  have p₀ : ∀ t,0< o t:=fun t=>pos (φ t)
  have g₀:Tendsto o atTop atTop:=grow.comp hφ.tendsto_atTop
  have m₀ : ∀ t,o t % 6=1:=fun t=>modulus (φ t)
  have bal : ∀ t,Balanced (color t):=fun t=>hc (φ t)
  have no : ∀ t f, ¬ RainbowC6 (color t) f:=fun t=>free (φ t)
  have f₀ : ∀ᶠ t in atTop,farFromCuts δ (color t):=hφ.tendsto_atTop.eventually far
  have conv (k: ℕ):Tendsto (fun t=>law k (p₀ t) (fun x z=>color t s(x,z)))
      atTop (𝓝 (μ k)):=converge k
  refine ⟨⟨μ, ?_, ?_,parent_law p₀ color conv, ?_,
    (fun _ q l=>calibrated_measures p₀ color conv g₀ m₀ bal q l), ?_,
    (fun _ q r=>transpose_moments p₀ color conv q r),
    ?_,first_moment p₀ color conv g₀ m₀ bal,
    low_trace_has_positive_mass p₀ color conv g₀ m₀ bal no⟩⟩
  · intro k
    exact total_limit p₀ (fun t x y=>color t s(x,y)) (conv k)
  · intro k
    exact ae_all_iff.2 (fun a=>ae_all_iff.2 (fun i=>
      balanced_limit p₀ color (conv k) g₀ m₀ bal a i))
  · intro k σ
    exact invariant_limit p₀ (fun t x y=>color t s(x,y)) (conv k) σ
  · intro k r H hH
    apply lower_extension p₀ (fun t x y=>color t s(x,y)) (conv (k+1)) (conv k)
      (continuous_mixed H r.castSucc (Fin.last k)) (fun p=>mixed_nonneg p H _ _)
      (div_nonneg hδ (by norm_num))
    filter_upwards [f₀] with t ht a
    exact mixed_lower_finite (p₀ t) (fun x y=>color t s(x,y))
      (fun x y=>by rw [Sym2.eq_swap]) a H r (ht H hH)
  · exact typical_compatible _ (fun _ hg=>no_rainbow_product p₀ color (conv 3) g₀ no hg)
end Erdos811LawSystem
end
section
open Finset Erdos811Profile Erdos811LinkSampling Erdos811LinkTypes
open Erdos811Marginals Erdos811PaletteGraph
namespace Erdos811LawStatementBridge
lemma linkGraph_as_filter {k: ℕ} (p:Profile k) (a b:Fin k) :
    linkGraph p a b=univ.filter (fun (i,j)=>i< j∧
      (0< mass p (fun q=>decide (q a=i∧q b=j))∨
        0< mass p (fun q=>decide (q a=j∧q b=i)))):=by
  ext e
  rcases e with ⟨i,j⟩
  simp [linkGraph,simpleEdges,transition,Finset.mem_filter]
end Erdos811LawStatementBridge
end
section
open Filter Erdos811LawSystem Erdos811LinkTypes Erdos811LawStatementBridge

open eD renaming c7 → lawsMeasure, eAr → lowTrace

/-- This is the sole interface needed from the finite classification. -/
def TraceBound : Prop :=
  ∀ ε μ, eD.Laws ε μ → lawsMeasure μ 2 {p | lowTrace p} = 0

theorem limit_of_counterexamples {δ : ℝ} (hδ : 0 < δ)
    (counterexamples : ∀ N, ∃ n ≥ N, n % 6 = 1 ∧
      ∃ c : Sym2 (Fin n) → Fin 6,
        Balanced c ∧ (∀ f, ¬ RainbowC6 c f) ∧ farFromCuts δ c) :
    ∃ μ, eD.Laws (δ / 3) μ ∧ lawsMeasure μ 2 {p | lowTrace p} ≠ 0 := by
  classical
  choose orders growth modulus color balanced free far using counterexamples
  have grows : Tendsto orders atTop atTop := tendsto_atTop.2 fun n =>
    (eventually_ge_atTop n).mono fun t ht => ht.trans (growth t)
  have positive (t : ℕ) : 0 < orders t := by
    have h := modulus t
    omega
  obtain ⟨L⟩ := of_counterexamples positive color grows modulus balanced free hδ.le
    (Eventually.of_forall far)
  refine ⟨L.μ, ⟨div_pos hδ (by norm_num), L.total, L.uniform, L.project,
    L.permute, L.calibrated, L.mixing, L.rectangles, ?_, L.firstMoment⟩, L.lowTrace⟩
  have triangles := L.compatible
  simp only [compatible, conflict, colors, linkGraph_as_filter, Erdos811Marginals.mass] at triangles
  exact triangles
end

end P811
end
end
