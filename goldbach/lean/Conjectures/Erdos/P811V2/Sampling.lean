import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 80000000 in
section
set_option maxRecDepth 64000 in
section
namespace P811

def Balanced {n : ℕ} (c : Sym2 (Fin n) → Fin 6) : Prop :=
  ∀ v : Fin n, ∀ i : Fin 6,
    (Finset.univ.filter (fun w : Fin n => w ≠ v ∧ c s(v,w) = i)).card = n / 6

def RainbowC6 {n : ℕ} (c : Sym2 (Fin n) → Fin 6) (f : Fin 6 → Fin n) : Prop :=
  Function.Injective f ∧ Function.Injective (fun i : Fin 6 => c s(f i,f (i + 1)))

/- Finite counts and averages -/

section
open Finset
open P811
namespace Erdos811Finite
lemma palette_degree {n: ℕ} {c: Sym2 (Fin n)→ Fin 6} (hc: Balanced c)
    (v: Fin n) (H: Finset (Fin 6)) :
    (univ.filter (fun w: Fin n=> w ≠ v∧ c s(v,w) ∈ H)).card= H.card* (n/6):= by
  classical
  let S: Finset (Fin n):= univ.filter (· ≠ v)
  have h:= sum_card_fiberwise_eq_card_filter S H (fun w=> c s(v,w))
  rw [← filter_filter]
  change (S.filter (fun w=> c s(v,w) ∈ H)).card= _
  rw [← h]
  apply sum_const_nat
  intro j _
  simpa [S,filter_filter] using hc v j
lemma column_bounds {n: ℕ} {c: Sym2 (Fin n)→ Fin 6} (hc: Balanced c)
    (z: Fin n) (l: Fin 6) :
    n/6≤ (univ.filter fun x=> c s(x,z)= l).card ∧
    (univ.filter fun x=> c s(x,z)= l).card≤ n/6+1:= by
  classical
  let S:= univ.filter fun x=> c s(x,z)= l
  have e: S.erase z= univ.filter (fun x=> x ≠ z∧ c s(z,x)= l):= by
    ext x
    simp [S,Sym2.eq_swap (a:= x) (b:= z)]
  have cnt: (S.erase z).card= n/6:= by rw [e]; exact hc z l
  change n/6≤ S.card∧ S.card≤ n/6+1
  by_cases hz: z ∈ S
  · have hh:= card_erase_add_one hz
    omega
  · rw [erase_eq_of_notMem hz] at cnt
    omega
lemma exists_defect {n: ℕ} (hn: 7≤ n) (hadm: n % 6= 1)
    {c: Sym2 (Fin n)→ Fin 6} (hc: Balanced c)
    (H: Finset (Fin 6)) (hH: H.card= 3) (side: Fin n→ Bool) :
    ∃ u v,u ≠ v ∧ ¬ (c s(u,v) ∈ H↔ side u ≠ side v):= by
  classical
  by_contra! h
  have degree (v: Fin n) :
      (univ.filter (fun w=> side v ≠ side w)).card= 3* (n / 6):= by
    rw [← hH, ← palette_degree hc v H]
    congr 1
    ext w
    simp only [mem_filter,mem_univ,true_and]
    by_cases hw: w= v
    · simp [hw]
    · simpa [hw] using (h v w (Ne.symm hw)).symm
  let u: Fin n:= ⟨0,by omega⟩
  have hpos: 0< (univ.filter (fun w=> side u ≠ side w)).card:= by
    rw [degree]; omega
  obtain ⟨v,hv⟩ := card_pos.mp hpos
  have huv: side u ≠ side v:= (mem_filter.mp hv).2
  have opp: (univ.filter fun w=> side v ≠ side w) =
      (univ.filter fun w => ¬ side u ≠ side w):= by
    ext w
    simp only [mem_filter,mem_univ,true_and,not_not]
    cases hu: side u <;> cases hv: side v <;> cases hw: side w <;> simp_all
  have count:= card_filter_add_card_filter_not (s:= (univ: Finset (Fin n)))
    (fun w=> side u ≠ side w)
  rw [← opp,degree,degree] at count
  simp only [card_univ,Fintype.card_fin] at count
  omega
lemma anchored_parity (p q r: Bool): (r != (p != q))= ((p != r) != q):= by
  cases p <;> cases q <;> cases r <;> rfl
lemma rainbow_of_lists {n: ℕ} (c: Sym2 (Fin n)→ Fin 6)
    {u a b v x y: Fin n} {i j k l m t: Fin 6}
    (vertices: ([u,a,b,v,x,y]: List (Fin n)).Nodup)
    (colors: ([i,j,k,l,m,t]: List (Fin 6)).Nodup)
    (e₀: c s(u,a)= i) (e₁: c s(a,b)= j) (e₂: c s(b,v)= k)
    (e₃: c s(v,x)= l) (e₄: c s(x,y)= m) (e₅: c s(y,u)= t) :
    ∃ f: Fin 6→ Fin n,RainbowC6 c f:= by
  let f: Fin 6→ Fin n := ![u,a,b,v,x,y]
  let g: Fin 6→ Fin 6 := ![i,j,k,l,m,t]
  have asVertices: (fun o: Fin 6=> ([u,a,b,v,x,y]: List (Fin n)).get o)= f:= by
    funext o
    fin_cases o <;> rfl
  have asColors: (fun o: Fin 6=> ([i,j,k,l,m,t]: List (Fin 6)).get o)= g:= by
    funext o
    fin_cases o <;> rfl
  have cycle: (fun o: Fin 6=> c s(f o,f (o+1)))= g:= by
    funext o
    fin_cases o
    exacts [e₀,e₁,e₂,e₃,e₄,e₅]
  refine ⟨f,?_⟩
  change Function.Injective f∧ Function.Injective (fun o: Fin 6=> c s(f o,f (o+1)))
  rw [cycle,← asVertices,← asColors]
  exact ⟨vertices.injective_get,colors.injective_get⟩
lemma eventual_of_no_sequence
    (exclude : ∀ (n: ℕ→ ℕ) (c: (t: ℕ)→ Sym2 (Fin (n t))→ Fin 6),
      (∀ t,t+7≤ n t)→ (∀ t,n t % 6= 1)→ (∀ t,Balanced (c t)) →
      (∀ t f, ¬ RainbowC6 (c t) f)→ False) :
    ∃ N₀: ℕ, ∀ n≥ N₀,n % 6= 1 →
      ∀ c: Sym2 (Fin n)→ Fin 6,Balanced c → ∃ f: Fin 6→ Fin n,RainbowC6 c f:= by
  classical
  by_contra! fail
  have h (t: ℕ):= fail (t+7)
  choose n hn hmod c hbal hfree using h
  exact exclude n c hn hmod hbal hfree
end Erdos811Finite
end
section
open Finset
namespace Erdos811Moments
lemma rectangle_transpose {I V R: Type*} [Fintype I] [DecidableEq I] [Fintype V]
    [CommSemiring R] (f g: I→ V→ V→ R) :
    ∑ a: I→ V,(∑ z, ∏ i,f i (a i) z)* (∑ w, ∏ i,g i (a i) w) =
    ∑ z, ∑ w, ∏ i, ∑ x,f i x z* g i x w:= by
  classical
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro z _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro w _
  simp only [Fintype.prod_sum,Finset.prod_mul_distrib]
noncomputable def avg {V: Type*} [Fintype V] (h: V→ ℝ): ℝ :=
  (∑ x,h x) / Fintype.card V
lemma avg_const {V: Type*} [Fintype V] [Nonempty V] (t: ℝ) :
    avg (fun _: V=> t)= t:= by
  simp [avg,Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
lemma avg_sub {V: Type*} [Fintype V] (u v: V→ ℝ) :
    avg (fun x=> u x-v x)= avg u - avg v:= by
  simp [avg,sum_sub_distrib,sub_div]
lemma avg_const_mul {V: Type*} [Fintype V] (t: ℝ) (u: V→ ℝ) :
    avg (fun x=> t*u x)= t* avg u:= by
  simp [avg, ← mul_sum,mul_div_assoc]
lemma abs_avg_le {V: Type*} [Fintype V] [Nonempty V] (f: V→ ℝ)
    {K: ℝ} (h : ∀ x, |f x| ≤ K) : |avg f| ≤ K:= by
  have hp: (0:ℝ)< Fintype.card V:= by exact_mod_cast Fintype.card_pos
  rw [avg,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  calc
    |∑ x,f x| ≤ ∑ x, |f x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _: V,K:= sum_le_sum (fun x _=> h x)
    _= K* (Fintype.card V: ℝ):= by simp [mul_comm]
lemma avg_rectangle {I V: Type*} [Fintype I] [DecidableEq I] [Fintype V]
    (f g: I→ V→ V→ ℝ) :
    avg (fun a: I→ V=> (avg fun z => ∏ i,f i (a i) z) *
      (avg fun w => ∏ i,g i (a i) w)) =
    avg (fun z=> avg (fun w => ∏ i,avg (fun x=> f i x z* g i x w))):= by
  classical
  simp only [avg,div_mul_div_comm,Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_univ, ← Finset.sum_div,Fintype.card_fun,Nat.cast_pow]
  rw [rectangle_transpose]
  ring
lemma three_color_walks {R: Type*} [Ring R] (a b c: R) :
    a*b*c+ a*c*b+ b*a*c+ b*c*a+ c*a*b+ c*b*a =
      (a+b+c)^3 -
       ((a^2+b^2+c^2)*(a+b+c)+ (a+b+c)*(a^2+b^2+c^2) +
        a*(a+b+c)*a+ b*(a+b+c)*b+ c*(a+b+c)*c) +
       2*(a^3+b^3+c^3):= by
  noncomm_ring
lemma zero_sum_squares {I: Type*} [Fintype I] {p: I→ ℝ} {t: ℝ}
    (h : ∑ i,(p i - t)^2= 0) (i: I): p i= t:= by
  have hi:= (sum_eq_zero_iff_of_nonneg (fun j _=> sq_nonneg (p j-t))).mp h i (mem_univ i)
  nlinarith
end Erdos811Moments
end
section
open MeasureTheory
open scoped ENNReal
namespace P811EmpiricalLaw
noncomputable def ofFintype {α Ω: Type*} [Fintype α] [Nonempty α] [MeasurableSpace Ω]
    (sample: α→ Ω): ProbabilityMeasure Ω:= by
  refine ⟨(Fintype.card α: ℝ≥0∞)⁻¹ • (∑ a: α,Measure.dirac (sample a)),⟨?_⟩⟩
  rw [Measure.smul_apply,Measure.finsetSum_apply]
  simp only [measure_univ,Finset.sum_const,Finset.card_univ,nsmul_one,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (by simp)
lemma integral_ofFintype {α Ω: Type*} [Fintype α] [Nonempty α] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (sample: α→ Ω) (f: Ω→ ℝ) :
    ∫ p,f p ∂(ofFintype sample: Measure Ω) =
      ∑ a: α,(Fintype.card α: ℝ)⁻¹* f (sample a):= by
  change ∫ p,f p ∂((Fintype.card α: ℝ≥0∞)⁻¹ • (∑ a: α,Measure.dirac (sample a)))= _
  have h (a: α) (_: a ∈ (Finset.univ: Finset α)): Integrable f (Measure.dirac (sample a)) :=
    integrable_dirac (by simp : ‖f (sample a)‖ₑ < ∞)
  rw [integral_smul_measure,integral_finsetSum_measure h]
  simp only [ENNReal.toReal_inv,ENNReal.toReal_natCast,integral_dirac,smul_eq_mul,Finset.mul_sum]
end P811EmpiricalLaw
end

/- Rooted samples and convergence of their laws -/

section
open Filter MeasureTheory Finset
open scoped Topology
namespace Erdos811Profile
abbrev Profile (k: ℕ):=(Fin k→Fin 6)→Set.Icc (0: ℝ) 1
noncomputable def empirical {n k: ℕ} (hn: 0< n)
    (c:Fin n→Fin n→Fin 6) (a:Fin k→Fin n):Profile k:=by
  classical
  intro q
  let S:Finset (Fin n):=univ.filter (fun z=> ∀ j,c (a j) z=q j)
  refine ⟨(S.card: ℝ) / n,div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  have hcard:S.card≤n:=by simpa using card_le_univ S
  have hp: (0: ℝ)< n:=by exact_mod_cast hn
  apply (div_le_iff₀ hp).2
  simpa using (Nat.cast_le.mpr hcard: (S.card: ℝ)≤n)
noncomputable def law {n: ℕ} (k: ℕ) (hn: 0< n)
    (c:Fin n→Fin n→Fin 6):ProbabilityMeasure (Profile k):=by
  letI:Nonempty (Fin n):= ⟨⟨0,hn⟩⟩
  exact P811EmpiricalLaw.ofFintype (empirical (k:=k) hn c)
lemma integral_law {n k: ℕ} (hn: 0< n) (c:Fin n→Fin n→Fin 6)
    (f:Profile k→ℝ) (hf:Measurable f) :
    ∫ p,f p ∂(law k hn c:Measure _) =
      ∑ a:Fin k→Fin n,((n: ℝ)^k)⁻¹* f (empirical hn c a):=by
  classical
  letI:Nonempty (Fin n):= ⟨⟨0,hn⟩⟩
  simpa only [law,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using
    P811EmpiricalLaw.integral_ofFintype (empirical (k:=k) hn c) f
lemma empirical_total {n k: ℕ} (hn: 0< n) (c:Fin n→Fin n→Fin 6)
    (a:Fin k→Fin n) : ∑ q,((empirical hn c a q:Set.Icc (0:ℝ) 1): ℝ)=1:=by
  classical
  let word (z:Fin n) (j:Fin k):=c (a j) z
  have h:=sum_card_fiberwise_eq_card_filter (univ:Finset (Fin n))
    (univ:Finset (Fin k→Fin 6)) word
  simp at h
  simp only [empirical, ← sum_div, ← Nat.cast_sum]
  have eqs (q:Fin k→Fin 6) :
      (univ.filter (fun z=> ∀ j,c (a j) z=q j))=univ.filter (fun z=>word z=q):=by
    ext z
    simp [word,funext_iff]
  simp_rw [eqs]
  rw [h]
  exact div_self (Nat.cast_ne_zero.mpr hn.ne' : (n: ℝ) ≠ 0)
def block {n k: ℕ} (c:Fin n→Fin n→Fin 6) (a:Fin k→Fin n)
    (q:Fin k→Fin 6):Finset (Fin n):=univ.filter (fun z=> ∀ j,c (a j) z=q j)
lemma block_snoc {n k: ℕ} (c:Fin n→Fin n→Fin 6) (a:Fin k→Fin n)
    (q:Fin k→Fin 6) (x:Fin n) (l:Fin 6) :
    block c (Fin.snoc a x) (Fin.snoc q l)=(block c a q).filter (fun z=>c x z=l):=by
  ext z
  simp [block,Fin.forall_iff_castSucc,and_comm]
lemma empirical_eq {n k: ℕ} (hn: 0< n) (c:Fin n→Fin n→Fin 6)
    (a:Fin k→Fin n) (q:Fin k→Fin 6) :
    (empirical hn c a q: ℝ)=(block c a q).card / (n: ℝ):=rfl
lemma empirical_project {n k: ℕ} (hn: 0< n) (c:Fin n→Fin n→Fin 6)
    (a:Fin k→Fin n) (q:Fin k→Fin 6) (x:Fin n) :
    ∑ l:Fin 6,(empirical hn c (Fin.snoc a x) (Fin.snoc q l): ℝ)=empirical hn c a q:=by
  classical
  simp_rw [empirical_eq,block_snoc]
  rw [← sum_div, ← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
  simp
noncomputable def parent {k: ℕ} (p:Profile (k+1)):Profile k:=
  fun q=> ⟨min 1 (∑ l:Fin 6,(p (Fin.snoc q l): ℝ)),
    le_min zero_le_one (sum_nonneg (fun l _=>(p (Fin.snoc q l)).property.1)),min_le_left _ _⟩
lemma continuous_parent (k: ℕ):Continuous (parent (k:=k)):=by
  unfold parent
  fun_prop [Erdos811Profile.parent]
lemma parent_empirical {n k: ℕ} (hn: 0< n) (c:Fin n→Fin n→Fin 6)
    (a:Fin k→Fin n) (x:Fin n) :
    parent (empirical hn c (Fin.snoc a x))=empirical hn c a:=by
  funext q
  apply Subtype.ext
  change min 1 _=_
  rw [empirical_project,min_eq_right (empirical hn c a q).property.2]
lemma child_column_count {n k: ℕ} (c:Fin n→Fin n→Fin 6) (a:Fin k→Fin n)
    (q:Fin k→Fin 6) (l:Fin 6) :
    ∑ x:Fin n,(block c (Fin.snoc a x) (Fin.snoc q l)).card =
    ∑ z∈block c a q,(univ.filter (fun x:Fin n=>c x z=l)).card:=by
  classical
  have h (S:Finset (Fin n)) (p:Fin n→Prop) [DecidablePred p] :
      (S.filter p).card= ∑ z∈S,if p z then 1 else 0:=by
    simpa only [Nat.cast_id] using (Finset.natCast_card_filter (R:=ℕ) p S)
  simp_rw [block_snoc,h]
  exact Finset.sum_comm
end Erdos811Profile
end
section
open Finset MeasureTheory
open Erdos811Profile Erdos811Moments
namespace Erdos811Rectangle
lemma empirical_indicator {n k: ℕ} (hn: 0< n) (c:Fin n→Fin n→Fin 6)
    (a:Fin k→Fin n) (q:Fin k→Fin 6) :
    (empirical hn c a q: ℝ) =
      avg (fun z=> ∏ i,(if c (a i) z=q i then (1:ℝ) else 0)):=by
  classical
  rw [empirical_eq]
  unfold avg block
  rw [Fintype.card_fin,Finset.natCast_card_filter]
  congr 1
  apply sum_congr rfl
  intro z _
  by_cases h : ∀ i,c (a i) z=q i
  · simp [h]
  · obtain ⟨i,hi⟩ :=Classical.not_forall.mp h
    rw [if_neg h]
    symm
    apply Finset.prod_eq_zero (mem_univ i)
    exact if_neg hi
lemma empirical_two {n: ℕ} (hn: 0< n) (c:Fin n→Fin n→Fin 6)
    (z w:Fin n) (i j:Fin 6) :
    (empirical hn c ![z,w] ![i,j]: ℝ) =
      avg (fun x=>(if c z x=i then (1:ℝ) else 0)*(if c w x=j then 1 else 0)):=by
  simp [empirical_indicator,Fin.prod_univ_two]
  rfl
lemma avg_pair {n: ℕ} (f: (Fin 2→Fin n)→ℝ) :
    avg (fun z=>avg (fun w=>f ![z,w]))=avg f:=by
  classical
  simp only [avg,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow, ← sum_div,div_div]
  rw [pow_two]
  congr 1
  rw [← (finTwoArrowEquiv _).symm.sum_comp f,Fintype.sum_prod_type]
  rfl
lemma empirical_rectangle {n k: ℕ} (hn: 0< n) (c:Fin n→Fin n→Fin 6)
    (cs : ∀ x z,c x z=c z x) (q r:Fin k→Fin 6) :
    avg (fun a=>(empirical hn c a q: ℝ)* (empirical hn c a r: ℝ)) =
      avg (fun b:Fin 2→Fin n=> ∏ i,(empirical hn c b ![q i,r i]: ℝ)):=by
  conv_lhs=>simp only [empirical_indicator]
  rw [avg_rectangle (fun i x z=>if c x z=q i then (1:ℝ) else 0)
    (fun i x w=>if c x w=r i then (1:ℝ) else 0)]
  have inner (z w:Fin n) (i:Fin k) :
      avg (fun x=>(if c x z=q i then (1:ℝ) else 0)*(if c x w=r i then 1 else 0)) =
        (empirical hn c ![z,w] ![q i,r i]: ℝ):=by
    rw [empirical_two]
    congr 1
    funext x
    rw [cs x z,cs x w]
  simp_rw [inner]
  exact avg_pair (fun b:Fin 2→Fin n=> ∏ i,(empirical hn c b ![q i,r i]: ℝ))
end Erdos811Rectangle
end
section
open Finset MeasureTheory
open Erdos811Finite Erdos811Profile P811
open Erdos811Moments
namespace Erdos811Sampling
lemma child_mass_bounds {n k: ℕ} (hn: 0< n) {c:Sym2 (Fin n)→Fin 6}
    (hc:Balanced c) (a:Fin k→Fin n) (q:Fin k→Fin 6) (l:Fin 6) :
    let C:=fun x z=>c s(x,z)
    let p: ℝ:=empirical hn C a q
    let h:= ∑ x:Fin n,(empirical hn C (Fin.snoc a x) (Fin.snoc q l): ℝ)
    ((n/6: ℕ): ℝ)*p≤h∧h≤((n/6: ℕ)+ 1: ℝ)*p:=by
  classical
  let C (x z:Fin n):=c s(x,z)
  let S:=block C a q
  let count (z:Fin n):=(univ.filter (fun x=>C x z=l)).card
  have bound (z:Fin n):n/6≤ count z∧count z≤n/6+1:=column_bounds hc z l
  have lo:S.card* (n/6)≤ ∑ z∈S,count z:=by
    simpa using (sum_le_sum (s:=S) (fun z _=>(bound z).1))
  have hi : ∑ z∈S,count z≤S.card* (n/6+1):=by
    simpa using (sum_le_sum (s:=S) (fun z _=>(bound z).2))
  have eq: (∑ x:Fin n,(empirical hn C (Fin.snoc a x) (Fin.snoc q l): ℝ)) =
      ((∑ z∈S,count z: ℕ): ℝ) / n:=by
    simp_rw [empirical_eq, ← sum_div, ← Nat.cast_sum]
    rw [child_column_count]
  change _* (empirical hn C a q: ℝ)≤_∧_≤_* (empirical hn C a q: ℝ)
  rw [eq,empirical_eq]
  change _* ((S.card: ℝ) / n)≤_∧_≤_* ((S.card: ℝ) / n)
  have hp: (0:ℝ)< n:=by exact_mod_cast hn
  rw [← mul_div_assoc, ← mul_div_assoc,div_le_div_iff_of_pos_right hp,
      div_le_div_iff_of_pos_right hp,mul_comm _ (S.card: ℝ),mul_comm _ (S.card: ℝ)]
  exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩
lemma child_average_error {n k: ℕ} (hn: 0< n) (modulus:n % 6=1)
    {c:Sym2 (Fin n)→Fin 6} (hc:Balanced c)
    (a:Fin k→Fin n) (q:Fin k→Fin 6) (l:Fin 6) :
    let C:=fun x z=>c s(x,z)
    |(∑ x:Fin n,(empirical hn C (Fin.snoc a x) (Fin.snoc q l): ℝ))/n -
      (empirical hn C a q: ℝ)/6| ≤1/(n:ℝ):=by
  let C (x z:Fin n):=c s(x,z)
  let p: ℝ:=empirical hn C a q
  let h:= ∑ x:Fin n,(empirical hn C (Fin.snoc a x) (Fin.snoc q l): ℝ)
  have pn: 0≤p:=(empirical hn C a q).property.1
  have pu:p≤1:=(empirical hn C a q).property.2
  have hp: (0:ℝ)< n:=by exact_mod_cast hn
  have nn: (n:ℝ)=6*((n/6: ℕ):ℝ)+1:=by
    exact_mod_cast (show n=6*(n/6)+1 by omega)
  obtain ⟨lo,hi⟩ :=child_mass_bounds hn hc a q l
  change ((n/6: ℕ): ℝ)*p≤h at lo
  change h≤(((n/6: ℕ): ℝ)+1)*p at hi
  change |h/n - p/6| ≤1/(n:ℝ)
  have eq:h/n - p/6=(h - (n:ℝ)*p/6)/n:=by field_simp
  rw [eq,abs_div,abs_of_pos hp,div_le_div_iff_of_pos_right hp,abs_le,nn]
  constructor <;> nlinarith
lemma sum_snoc {k: ℕ} {V:Type*} [Fintype V] (f: (Fin (k+1)→V)→ℝ) :
    ∑ b,f b= ∑ x:V, ∑ a:Fin k→V,f (Fin.snoc a x):=by
  classical
  rw [← (Fin.snocEquiv (n:=k) (fun _=>V)).sum_comp f,Fintype.sum_prod_type]
  rfl
lemma avg_snoc {k: ℕ} {V:Type*} [Fintype V] (f: (Fin (k+1)→V)→ℝ) :
    avg f=avg (fun a:Fin k→V=>avg (fun x:V=>f (Fin.snoc a x))):=by
  classical
  simp only [avg,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow, ← Finset.sum_div]
  rw [sum_snoc,Finset.sum_comm,pow_succ]
  ring
lemma integral_law_avg {n k: ℕ} (hn: 0< n) (C:Fin n→Fin n→Fin 6)
    (f:Profile k→ℝ) (hf:Measurable f) :
    (∫ p,f p ∂(law k hn C:Measure _))=avg (fun a=>f (empirical hn C a)):=by
  classical
  rw [integral_law hn C f hf]
  simp only [avg,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow, ← Finset.mul_sum,
    div_eq_inv_mul]
lemma integrate_parent {n k: ℕ} (hn: 0< n) (C:Fin n→Fin n→Fin 6)
    (g:Profile k→ℝ) (hg:Measurable g) :
    (∫ p,g (parent p) ∂(law (k+1) hn C:Measure _)) =
      ∫ p,g p ∂(law k hn C:Measure _):=by
  let:Nonempty (Fin n):= ⟨⟨0,hn⟩⟩
  rw [integral_law_avg hn C (fun p=>g (parent p)) (hg.comp (continuous_parent k).measurable),
    integral_law_avg hn C g hg,avg_snoc]
  simp only [parent_empirical,avg_const]
noncomputable def residual {k: ℕ} (g:Profile k→ℝ) (q:Fin k→Fin 6) (l:Fin 6)
    (p:Profile (k+1)): ℝ:=
  g (parent p)* ((p (Fin.snoc q l): ℝ) - (parent p q: ℝ)/6)
lemma continuous_residual {k: ℕ} {g:Profile k→ℝ} (hg:Continuous g)
    (q:Fin k→Fin 6) (l:Fin 6):Continuous (residual g q l):=by
  unfold residual
  fun_prop [Erdos811Profile.parent,Erdos811Sampling.residual]
lemma integral_child_error {n k: ℕ} (hn: 0< n) (modulus:n % 6=1)
    {c:Sym2 (Fin n)→Fin 6} (hc:Balanced c)
    (g:Profile k→ℝ) (hg:Continuous g) {K: ℝ} (hK : ∀ p, |g p| ≤K)
    (q:Fin k→Fin 6) (l:Fin 6) :
    |∫ p,residual g q l p ∂(law (k+1) hn (fun x z=>c s(x,z)):Measure _)| ≤K*(1/n):=by
  let:Nonempty (Fin n):= ⟨⟨0,hn⟩⟩
  let C (x z:Fin n):=c s(x,z)
  change |∫ p,residual g q l p ∂(law (k+1) hn C:Measure _)| ≤_
  rw [integral_law_avg hn C _ (continuous_residual hg q l).measurable,avg_snoc]
  apply abs_avg_le
  intro a
  simp only [residual,parent_empirical,avg_const_mul,avg_sub,avg_const,abs_mul]
  have err:=child_average_error hn modulus hc a q l
  have eq: (∑ x:Fin n,(empirical hn C (Fin.snoc a x) (Fin.snoc q l): ℝ)) / n =
      avg (fun x:Fin n=>(empirical hn C (Fin.snoc a x) (Fin.snoc q l): ℝ)):=by
    simp [avg]
  change |(∑ x:Fin n,(empirical hn C (Fin.snoc a x) (Fin.snoc q l): ℝ)) / n -
    (empirical hn C a q: ℝ)/6| ≤_ at err
  rw [eq] at err
  exact mul_le_mul (hK _) err (abs_nonneg _) (le_trans (abs_nonneg _) (hK (empirical hn C a)))
end Erdos811Sampling
end
section
open MeasureTheory Filter
open Erdos811Profile
namespace Erdos811Weights
lemma compact_integrable {k: ℕ} (μ:Measure (Profile k)) [IsFiniteMeasure μ]
    {f:Profile k→ℝ} (hf:Continuous f):Integrable f μ:=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
lemma le_of_continuous_tests {k: ℕ} {μ ν:Measure (Profile k)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (test : ∀ (g:Profile k→ℝ),Continuous g→(∀ p,0≤g p)→
      (∫ p,g p ∂μ)≤ ∫ p,g p ∂ν): μ≤ν:=by
  have ltTest (g:BoundedContinuousFunction (Profile k) NNReal) :
      (∫⁻ p,g p ∂μ)≤ ∫⁻ p,g p ∂ν:=by
    have hc:Continuous (fun p=>(g p: ℝ)):=NNReal.continuous_coe.comp g.continuous
    rw [lintegral_coe_eq_integral g (compact_integrable μ hc),
      lintegral_coe_eq_integral g (compact_integrable ν hc)]
    exact ENNReal.ofReal_le_ofReal (test _ hc (fun p=>(g p).property))
  have closed {F:Set (Profile k)} (hF:IsClosed F): μ F≤ν F:=
    le_of_tendsto_of_tendsto' (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF μ)
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF ν) (fun n=>ltTest (hF.apprSeq n))
  apply Measure.le_iff.mpr
  intro B hB
  rw [hB.measure_eq_iSup_isCompact]
  exact iSup_le (fun F=>iSup_le (fun hFB=>iSup_le (fun hF=>(closed hF.isClosed).trans
    (measure_mono hFB))))
lemma weighted_parent {k: ℕ} (ν:Measure (Profile (k+1))) (μ:Measure (Profile k))
    [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {u:Profile (k+1)→ℝ} {v:Profile k→ℝ}
    (hu:Continuous u) (hv:Continuous v) (u₀ : ∀ x,0≤u x) (v₀ : ∀ p,0≤v p)
    (test : ∀ (g:Profile k→ℝ),Continuous g→
      (∫ x,g (parent x)* u x ∂ν)= ∫ p,g p* v p ∂μ) :
    (ν.withDensity (fun x=>ENNReal.ofReal (u x))).map parent =
      μ.withDensity (fun p=>ENNReal.ofReal (v p)):=by
  let:=isFiniteMeasure_withDensity_ofReal (compact_integrable ν hu).2
  let:=isFiniteMeasure_withDensity_ofReal (compact_integrable μ hv).2
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map (continuous_parent k).aemeasurable g.continuous.aestronglyMeasurable]
  rw [integral_withDensity_eq_integral_toReal_smul hu.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top)),
    integral_withDensity_eq_integral_toReal_smul hv.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
  simpa only [ENNReal.toReal_ofReal (u₀ _),ENNReal.toReal_ofReal (v₀ _),smul_eq_mul,
    mul_comm] using test g g.continuous
lemma weighted_parent_lower {k: ℕ} (ν:Measure (Profile (k+1))) (μ:Measure (Profile k))
    [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {u:Profile (k+1)→ℝ} {v:Profile k→ℝ}
    (hu:Continuous u) (hv:Continuous v) (u₀ : ∀ x,0≤u x) (v₀ : ∀ p,0≤v p)
    (test : ∀ (g:Profile k→ℝ),Continuous g→(∀ p,0≤g p)→
      (∫ p,g p* v p ∂μ)≤ ∫ x,g (parent x)* u x ∂ν) :
    μ.withDensity (fun p=>ENNReal.ofReal (v p))≤
      (ν.withDensity (fun x=>ENNReal.ofReal (u x))).map parent:=by
  let:=isFiniteMeasure_withDensity_ofReal (compact_integrable ν hu).2
  let:=isFiniteMeasure_withDensity_ofReal (compact_integrable μ hv).2
  apply le_of_continuous_tests
  intro g hg g₀
  rw [integral_map (continuous_parent k).aemeasurable hg.aestronglyMeasurable]
  rw [integral_withDensity_eq_integral_toReal_smul hu.measurable.ennreal_ofReal
      (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top)),
    integral_withDensity_eq_integral_toReal_smul hv.measurable.ennreal_ofReal
      (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
  simpa only [ENNReal.toReal_ofReal (u₀ _),ENNReal.toReal_ofReal (v₀ _),smul_eq_mul,
    mul_comm] using test g hg g₀
lemma positive_extension_of_le {k: ℕ} (ν:Measure (Profile (k+1))) (μ:Measure (Profile k))
    {u:Profile (k+1)→ℝ} {v:Profile k→ℝ} (hu:Measurable u) (hv:Measurable v)
    (domination: μ.withDensity (fun p=>ENNReal.ofReal (v p))≤
      (ν.withDensity (fun x=>ENNReal.ofReal (u x))).map parent)
    {B:Set (Profile k)} (measB:MeasurableSet B) (positive: μ B ≠ 0)
    (v_pos : ∀ p∈B,0< v p) {typical:Profile (k+1)→Prop}
    (htypical : ∀ᵐ x ∂ν,typical x) :
    ∃ x,parent x∈B∧0< u x∧typical x:=by
  have preimage: μ.withDensity (fun p=>ENNReal.ofReal (v p)) B≤
      ν.withDensity (fun x=>ENNReal.ofReal (u x)) (parent ⁻¹' B):=by
    rw [← Measure.map_apply (continuous_parent k).measurable measB]
    exact Measure.le_iff.mp domination B measB
  have restriction :
      ν ({x | 0< u x} ∩ parent ⁻¹' B) ≠ 0:=by
    intro h
    have zero:=(withDensity_apply_eq_zero hu.ennreal_ofReal).2 (by
      simpa only [ENNReal.ofReal_ne_zero_iff] using h)
    have zero' :=le_antisymm (preimage.trans_eq zero) bot_le
    rw [withDensity_apply_eq_zero hv.ennreal_ofReal] at zero'
    apply positive (measure_mono_null (fun p hp=> ?_) zero')
    exact ⟨ENNReal.ofReal_ne_zero_iff.mpr (v_pos p hp),hp⟩
  by_contra none
  apply restriction
  have h : ∀ᵐ x ∂ν,x ∉ ({x | 0< u x} ∩ parent ⁻¹' B):=by
    filter_upwards [htypical] with x hx
    rintro ⟨hp,hparent⟩
    exact none ⟨x,hparent,hp,hx⟩
  simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using h
lemma positive_extension {k: ℕ} (ν:Measure (Profile (k+1))) (μ:Measure (Profile k))
    {u:Profile (k+1)→ℝ} {v:Profile k→ℝ} (hu:Measurable u) (hv:Measurable v)
    (calibration: (ν.withDensity (fun x=>ENNReal.ofReal (u x))).map parent =
      μ.withDensity (fun p=>ENNReal.ofReal (v p)))
    {B:Set (Profile k)} (measB:MeasurableSet B) (positive: μ B ≠ 0)
    (v_pos : ∀ p∈B,0< v p) {typical:Profile (k+1)→Prop}
    (htypical : ∀ᵐ x ∂ν,typical x) :
    ∃ x,parent x∈B∧0< u x∧typical x:=
  positive_extension_of_le ν μ hu hv (le_of_eq calibration.symm) measB positive v_pos htypical
lemma calibrated_event_integral {k: ℕ} (ν:Measure (Profile (k+1))) (μ:Measure (Profile k))
    [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {u:Profile (k+1)→ℝ} {v:Profile k→ℝ}
    (hu:Continuous u) (hv:Continuous v) (u₀ : ∀ x,0≤u x) (v₀ : ∀ p,0≤v p)
    (calibration: (ν.withDensity (fun x=>ENNReal.ofReal (u x))).map parent =
      μ.withDensity (fun p=>ENNReal.ofReal (v p)))
    {B:Set (Profile k)} (hB:MeasurableSet B) :
    (∫ x in parent ⁻¹' B,u x ∂ν)= ∫ p in B,v p ∂μ:=by
  have scalar:=congrArg (fun M:Measure (Profile k)=>M B) calibration
  change ((ν.withDensity (fun x=>ENNReal.ofReal (u x))).map parent) B =
    (μ.withDensity (fun p=>ENNReal.ofReal (v p))) B at scalar
  rw [Measure.map_apply (continuous_parent k).measurable hB,
    withDensity_apply _ (hB.preimage (continuous_parent k).measurable),withDensity_apply _ hB,
    ← ofReal_integral_eq_lintegral_ofReal
      (compact_integrable (ν.restrict (parent ⁻¹' B)) hu) (Eventually.of_forall u₀),
    ← ofReal_integral_eq_lintegral_ofReal
      (compact_integrable (μ.restrict B) hv) (Eventually.of_forall v₀)] at scalar
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg u₀) (integral_nonneg v₀)).mp scalar
end Erdos811Weights
end
section
open Filter MeasureTheory
open scoped Topology
open Erdos811Profile Erdos811Sampling P811
open Erdos811Weights
namespace Erdos811Limit
lemma weak_test {k: ℕ} {μ:ProbabilityMeasure (Profile k)}
    {ν: ℕ→ProbabilityMeasure (Profile k)} (hν:Tendsto ν atTop (𝓝 μ))
    {g:Profile k→ℝ} (hg:Continuous g) :
    Tendsto (fun t=> ∫ p,g p ∂(ν t:Measure _)) atTop (𝓝 (∫ p,g p ∂(μ:Measure _))):=
  (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν)
    (BoundedContinuousFunction.mkOfCompact ⟨g,hg⟩)
section
variable {orders: ℕ→ℕ} (pos : ∀ t,0< orders t)
    (c: (t: ℕ)→Sym2 (Fin (orders t))→Fin 6)
    {μ: (k: ℕ)→ProbabilityMeasure (Profile k)}
    (conv : ∀ k,Tendsto (fun t=>law k (pos t) (fun x z=>c t s(x,z))) atTop (𝓝 (μ k)))
include conv in
lemma limit_projection {k: ℕ} {g:Profile k→ℝ} (hg:Continuous g) :
    (∫ p,g (parent p) ∂(μ (k+1):Measure _))= ∫ p,g p ∂(μ k:Measure _):=by
  have h₁:=weak_test (conv (k+1)) (hg.comp (continuous_parent k))
  have h₂:=weak_test (conv k) hg
  exact tendsto_nhds_unique (h₁.congr (fun t=>integrate_parent (pos t) _ g hg.measurable)) h₂
include conv in
lemma limit_calibration (grow:Tendsto orders atTop atTop) (modulus : ∀ t,orders t % 6=1)
    (hc : ∀ t,Balanced (c t)) {k: ℕ} {g:Profile k→ℝ} (hg:Continuous g)
    (q:Fin k→Fin 6) (l:Fin 6) :
    (∫ p,residual g q l p ∂(μ (k+1):Measure _))=0:=by
  let G:=BoundedContinuousFunction.mkOfCompact (⟨g,hg⟩ :C(Profile k,ℝ))
  have bound (p:Profile k) : |g p| ≤ ‖G‖ :=G.norm_coe_le_norm p
  have lim:Tendsto (fun t=> ‖G‖ * (1/(orders t:ℝ))) atTop (𝓝 0):=by
    simpa using (tendsto_const_nhds (x:= ‖G‖)).mul
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp grow)
  apply tendsto_nhds_unique (weak_test (conv (k+1)) (continuous_residual hg q l))
  exact squeeze_zero_norm (fun t=>integral_child_error (pos t) (modulus t) (hc t)
    g hg bound q l) lim
include conv in
lemma calibrated_measures (grow:Tendsto orders atTop atTop) (modulus : ∀ t,orders t % 6=1)
    (hc : ∀ t,Balanced (c t)) {k: ℕ} (q:Fin k→Fin 6) (l:Fin 6) :
    (((μ (k+1):Measure _).withDensity
      (fun x=>ENNReal.ofReal (x (Fin.snoc q l): ℝ))).map parent) =
    (μ k:Measure _).withDensity (fun p=>ENNReal.ofReal ((p q: ℝ)/6)):=by
  apply weighted_parent _ _ (u:=fun x=>(x (Fin.snoc q l): ℝ))
    (v:=fun p=>(p q: ℝ)/6) (by fun_prop [Erdos811Profile.parent,Erdos811Sampling.residual]) (by fun_prop [Erdos811Profile.parent,Erdos811Sampling.residual])
    (fun x=>(x _).property.1) (fun p=>div_nonneg (p q).property.1 (by norm_num))
  intro g hg
  have cal:=limit_calibration pos c conv grow modulus hc hg q l
  have proj:=limit_projection pos c conv (g:=fun p=>g p *((p q: ℝ)/6)) (by fun_prop [Erdos811Profile.parent,Erdos811Sampling.residual])
  rw [← proj]
  have h₁:Continuous (fun p:Profile (k+1)=>g (parent p)* (p (Fin.snoc q l): ℝ)):=by
    fun_prop [Erdos811Profile.parent,Erdos811Sampling.residual]
  have h₂:Continuous (fun p:Profile (k+1)=>g (parent p)* ((parent p q: ℝ)/6)):=by
    fun_prop [Erdos811Profile.parent,Erdos811Sampling.residual]
  unfold Erdos811Sampling.residual at cal
  simp_rw [mul_sub] at cal
  rw [integral_sub (compact_integrable _ h₁) (compact_integrable _ h₂)] at cal
  exact sub_eq_zero.mp cal
end
end Erdos811Limit
end

/- Marginals and the distance from a two-class colouring -/

section
open Finset MeasureTheory Filter
open Erdos811Profile Erdos811Rectangle Erdos811Moments Erdos811Limit Erdos811Sampling
open Erdos811Finite Erdos811Weights P811
open scoped Topology
namespace Erdos811Marginals
noncomputable def mass {k: ℕ} (p:Profile k) (condition: (Fin k→Fin 6)→Bool): ℝ:=
  ∑ w∈univ.filter (fun w=>condition w),(p w: ℝ)
lemma continuous_mass {k: ℕ} (condition: (Fin k→Fin 6)→Bool) :
    Continuous (fun p=>mass p condition):=by
  unfold mass
  fun_prop [Erdos811Marginals.mass,Erdos811Profile.parent,Erdos811Sampling.residual]
lemma mass_nonneg {k: ℕ} (p:Profile k) (condition: (Fin k→Fin 6)→Bool) :
    0≤ mass p condition:=sum_nonneg (fun w _=>(p w).property.1)
lemma empirical_mass {n k: ℕ} (hn: 0< n) (c:Fin n→Fin n→Fin 6)
    (a:Fin k→Fin n) (condition: (Fin k→Fin 6)→Bool) :
    mass (empirical hn c a) condition =
      ((univ:Finset (Fin n)).filter (fun z=>condition (fun j=>c (a j) z))).card / (n:ℝ):=by
  classical
  let word (z:Fin n) (j:Fin k):=c (a j) z
  let F:Finset (Fin k→Fin 6):=univ.filter (fun w=>condition w)
  have blocks (w:Fin k→Fin 6) :
      block c a w=univ.filter (fun z=>word z=w):=by
    ext z
    simp [block,word,funext_iff]
  suffices ∑ w∈F,(block c a w).card =
      ((univ:Finset (Fin n)).filter (fun z=>condition (word z))).card by
    simp only [mass,empirical_eq, ← sum_div, ← Nat.cast_sum]
    exact congrArg (fun l: ℕ=>(l:ℝ) / n) this
  simp_rw [blocks]
  simpa [F] using sum_card_fiberwise_eq_card_filter (univ:Finset (Fin n)) F word
noncomputable def transition {k: ℕ} (p:Profile k) (a b:Fin k) (u v:Fin 6): ℝ:=
  mass p (fun w=>decide (w a=u∧w b=v))
lemma continuous_transition {k: ℕ} (a b:Fin k) (u v:Fin 6) :
    Continuous (fun p=>transition p a b u v):=continuous_mass _
lemma transition_nonneg {k: ℕ} (p:Profile k) (a b:Fin k) (u v:Fin 6) :
    0≤transition p a b u v:=mass_nonneg _ _
lemma finite_transition {n k: ℕ} (hn: 0< n) (c:Fin n→Fin n→Fin 6)
    (xs:Fin k→Fin n) (a b:Fin k) (u v:Fin 6) :
    transition (empirical hn c xs) a b u v =
      avg (fun z=>if c (xs a) z=u∧c (xs b) z=v then (1:ℝ) else 0):=by
  simp only [transition,empirical_mass,decide_eq_true_eq,avg,Fintype.card_fin]
  rw [Finset.natCast_card_filter]
lemma sum_transitions {k: ℕ} (p:Profile k) (a b:Fin k) (u:Fin 6) :
    ∑ v,transition p a b u v=mass p (fun w=>decide (w a=u)):=by
  classical
  simp only [transition,mass,Finset.sum_filter,decide_eq_true_eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  by_cases h:w a=u <;> simp [h,eq_comm]
lemma transition_swap {k: ℕ} (p:Profile k) (a b:Fin k) (u v:Fin 6) :
    transition p a b u v=transition p b a v u:=by
  unfold transition
  congr 1
  funext w
  simp only [and_comm]
lemma pair_word {p:Profile 2} (u v:Fin 6):transition p 0 1 u v=p ![u,v]:=by
  unfold transition mass
  rw [show univ.filter (fun w:Fin 2→Fin 6=>decide (w 0=u∧w 1=v)=true)= {![u,v]} by
    ext w
    simp only [mem_filter,mem_univ,true_and,decide_eq_true_eq,mem_singleton]
    constructor
    · rintro ⟨h₀,h₁⟩
      funext i
      fin_cases i
      · exact h₀
      · exact h₁
    · rintro rfl
      exact ⟨rfl,rfl⟩]
  exact sum_singleton _ _
lemma stochastic_transition {k: ℕ} (p:Profile k)
    (balance : ∀ a u,mass p (fun w=>decide (w a=u))=1/6) (a b:Fin k) :
    (fun u v=>6*transition p a b u v:Matrix (Fin 6) (Fin 6) ℝ)∈
      doublyStochastic ℝ (Fin 6):=by
  refine mem_doublyStochastic_iff_sum.2 ⟨?_, ?_, ?_⟩
  · exact fun u v=>mul_nonneg (by norm_num) (transition_nonneg p a b u v)
  · intro u
    simp [← mul_sum,sum_transitions,balance]
  · intro v
    simp_rw [transition_swap p a b]
    simp [← mul_sum,sum_transitions,balance]
lemma finite_singleton_error {n k: ℕ} (hn: 0< n) (modulus:n % 6=1)
    {c:Sym2 (Fin n)→Fin 6} (balanced:Balanced c) (a:Fin k→Fin n)
    (r:Fin k) (u:Fin 6) :
    |mass (empirical hn (fun x z=>c s(x,z)) a) (fun w=>decide (w r=u)) - 1/6| ≤1/n:=by
  simp only [empirical_mass,decide_eq_true_eq]
  let s:=(univ:Finset (Fin n)).filter (fun z=>c s(a r,z)=u)
  have symm (z:Fin n):c s(a r,z)=c s(z,a r):=by rw [Sym2.eq_swap]
  obtain ⟨lo,hi⟩ :n/6≤ s.card∧s.card≤n/6+1:=by
    simp only [s,symm]
    exact column_bounds balanced (a r) u
  change |(s.card:ℝ)/n - 1/6| ≤1/n
  have hp: (0:ℝ)< n:=by exact_mod_cast hn
  have realLo: ((n/6: ℕ): ℝ)≤ s.card:=by exact_mod_cast lo
  have realHi: (s.card:ℝ)≤((n/6: ℕ): ℝ)+1:=by exact_mod_cast hi
  have num: (n:ℝ)=6*((n/6: ℕ):ℝ)+1:=by
    exact_mod_cast (show n=6*(n/6)+1 by omega)
  have eq: (s.card:ℝ)/n - 1/6=((s.card:ℝ) - (n:ℝ)/6)/n:=by field_simp
  rw [eq,abs_div,abs_of_pos hp,div_le_div_iff_of_pos_right hp,abs_le,num]
  constructor <;> linarith
lemma balanced_limit {orders: ℕ→ℕ} (pos : ∀ t,0< orders t)
    (c: (t: ℕ)→Sym2 (Fin (orders t))→Fin 6) {k: ℕ}
    {μ:ProbabilityMeasure (Profile k)}
    (conv:Tendsto (fun t=>law k (pos t) (fun x z=>c t s(x,z))) atTop (𝓝 μ))
    (grow:Tendsto orders atTop atTop) (modulus : ∀ t,orders t % 6=1)
    (hc : ∀ t,Balanced (c t)) (r:Fin k) (u:Fin 6) :
    ∀ᵐ p ∂(μ:Measure _),mass p (fun w=>decide (w r=u))=1/6:=by
  let f (p:Profile k):= |mass p (fun w=>decide (w r=u)) - 1/6|
  have cont:Continuous f:=by
    unfold f
    fun_prop [Erdos811Marginals.mass,Erdos811Marginals.transition,Erdos811Profile.parent,Erdos811Sampling.residual]
  have exactlim:=weak_test conv cont
  have zero:Tendsto (fun t=> ∫ p,f p ∂(law k (pos t) (fun x z=>c t s(x,z)):Measure _))
      atTop (𝓝 0):=by
    refine squeeze_zero (g:=fun t=>1/(orders t:ℝ))
      (fun t=>integral_nonneg (fun p=>abs_nonneg _)) (fun t=> ?_) ?_
    · let:Nonempty (Fin (orders t)):= ⟨⟨0,pos t⟩⟩
      rw [integral_law_avg (pos t) _ f cont.measurable]
      exact le_trans (le_abs_self _) (abs_avg_le _ (fun a=>by
        simpa only [f,abs_abs] using finite_singleton_error (pos t) (modulus t) (hc t) a r u))
    · exact (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp grow
  have integral_zero:=tendsto_nhds_unique exactlim zero
  have ae_zero:=(integral_eq_zero_iff_of_nonneg (fun p=>abs_nonneg _)
    (compact_integrable _ cont)).mp integral_zero
  filter_upwards [ae_zero] with p hp
  exact sub_eq_zero.mp (abs_eq_zero.mp hp)
end Erdos811Marginals
end
section
open Finset Erdos811Moments
namespace Erdos811ParityApprox
def bit (b:Bool): ℝ:=if b then 1 else 0
lemma bit_nonneg (b:Bool): 0≤bit b:=by cases b <;> norm_num [bit]
private lemma avg_mono {V:Type*} [Fintype V] {f g:V→ℝ}
    (h : ∀ v,f v≤g v):avg f≤avg g:=
  div_le_div_of_nonneg_right (sum_le_sum (fun v _=>h v)) (Nat.cast_nonneg _)
private lemma avg_add {V:Type*} [Fintype V] (f g:V→ℝ) :
    avg (fun x=>f x+ g x)=avg f+ avg g:=by
  simp [avg,sum_add_distrib,add_div]
private lemma avg_swap {V:Type*} [Fintype V] (f:V→V→ℝ) :
    avg (fun x=>avg (fun y=>f x y))=avg (fun y=>avg (fun x=>f x y)):=by
  simp only [avg,← sum_div]
  rw [sum_comm]
private lemma exists_at_most_avg {V:Type*} [Fintype V] [Nonempty V] (f:V→ℝ) :
    ∃ x,f x≤avg f:=by
  by_contra! h
  have hp: (0:ℝ)< Fintype.card V:=by exact_mod_cast Fintype.card_pos
  have strict: (∑ _x:V,avg f) < ∑ x,f x:=by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact sum_lt_sum (fun x _=>(h x).le) ⟨v,mem_univ _,h v⟩
  have total: (∑ _x:V,avg f)= ∑ x,f x:=by
    simp only [sum_const,card_univ,nsmul_eq_mul]
    unfold avg
    field_simp
  rw [total] at strict
  exact (lt_irrefl _) strict
private lemma mismatch_bound (c r₀ r₁ s₀ s₁:Bool) :
    bit ((r₀ ^^ s₀) != (r₁ ^^ s₁))≤
      bit (c != (r₀ ^^ s₁))+ bit (c != (r₁ ^^ s₀)):=by
  cases c <;> cases r₀ <;> cases r₁ <;> cases s₀ <;> cases s₁ <;> norm_num [bit]
private lemma correction_bound (c r s₀ s₁ b:Bool) :
    bit (c != (s₀ ^^ s₁ ^^ b))≤
      bit (c != (r ^^ s₁))+ bit ((r ^^ s₀) != b):=by
  cases c <;> cases r <;> cases s₀ <;> cases s₁ <;> cases b <;> norm_num [bit]
noncomputable def error {V:Type*} [Fintype V] (A:V→V→Bool) (r s:V→Bool): ℝ:=
  avg (fun x=>avg (fun y=>bit (A x y != (r x ^^ s y))))
lemma cut_of_few_odd {V:Type*} [Fintype V] [Nonempty V] (A:V→V→Bool) :
    ∃ v:V,error A (A v) (A v)≤
      avg (fun v=>avg (fun x=>avg (fun y=>bit (A v x ^^ A x y ^^ A v y)))):=by
  have identity (a b c:Bool): (b != (a ^^ c))=(a ^^ b ^^ c):=by
    cases a <;> cases b <;> cases c <;> rfl
  unfold error
  simp_rw [identity]
  exact exists_at_most_avg _
lemma symmetric_approximation {V:Type*} [Fintype V] [Nonempty V]
    (A:V→V→Bool) (hA : ∀ x y,A x y=A y x) (r s:V→Bool) :
    ∃ b:Bool,
      avg (fun x=>avg (fun y=>bit (A x y != (s x ^^ s y ^^ b))))≤3*error A r s:=by
  let d (x:V):=r x ^^ s x
  let p:=avg (fun x=>bit (d x))
  have B (a b:Bool):bit (a != b)=bit a*(1-bit b)+ (1-bit a)*bit b:=by
    cases a <;> cases b <;> norm_num [bit]
  have ep:avg (fun x=>avg (fun y=>bit (d x != d y)))=2*p*(1-p):=by
    have inner (x:V):avg (fun y=>bit (d x != d y)) =
        (1-p)*bit (d x)+ p*(1-bit (d x)):=by
      simp only [B,avg_add,avg_const_mul,avg_sub,avg_const]
      change bit (d x)*(1-p)+ (1-bit (d x))*p=_
      ring
    simp_rw [inner,avg_add,avg_const_mul,avg_sub,avg_const]
    change (1-p)*p+ p*(1-p)=_
    ring
  have eBound: 2*p*(1-p)≤2*error A r s:=by
    rw [← ep]
    calc
      _≤avg (fun x=>avg (fun y=>bit (A x y != (r x ^^ s y)) +
          bit (A x y != (r y ^^ s x)))):=by
        apply avg_mono
        intro x
        apply avg_mono
        intro y
        exact mismatch_bound _ _ _ _ _
      _=_:=by
        simp only [avg_add]
        have second:avg (fun x=>avg (fun y=>bit (A x y != (r y ^^ s x)))) =
            error A r s:=by
          rw [avg_swap (fun x y=>bit (A x y != (r y ^^ s x)))]
          unfold error
          congr 1
          funext y
          congr 1
          funext x
          rw [hA x y]
        rw [second]
        change error A r s+ error A r s=_
        ring
  have p0: 0≤p:=by
    unfold p avg
    exact div_nonneg (sum_nonneg (fun _ _=>bit_nonneg _)) (Nat.cast_nonneg _)
  have p1:p≤1:=by
    rw [← avg_const (V:=V) 1]
    apply avg_mono
    intro x
    cases d x <;> norm_num [bit]
  have correct (b:Bool) :
      avg (fun x=>avg (fun y=>bit (A x y != (s x ^^ s y ^^ b))))≤
        error A r s+ avg (fun x=>bit (d x != b)):=by
    unfold error
    rw [← avg_add]
    apply avg_mono
    intro x
    rw [← avg_const (V:=V) (bit (d x != b)), ← avg_add]
    apply avg_mono
    intro y
    exact correction_bound _ _ _ _ _
  by_cases small:p≤1/2
  · refine ⟨false,(correct false).trans ?_⟩
    have eq:avg (fun x=>bit (d x != false))=p:=by
      simp [p]
    rw [eq]
    nlinarith [mul_nonneg p0 (show 0≤1-2*p by linarith)]
  · refine ⟨true,(correct true).trans ?_⟩
    have eq:avg (fun x=>bit (d x != true))=1-p:=by
      have point (x:V):bit (d x != true)=1 - bit (d x):=by
        cases d x <;> norm_num [bit]
      simp only [point,avg_sub,avg_const,p]
    rw [eq]
    nlinarith [mul_nonneg (sub_nonneg.mpr p1) (show 0≤2*p-1 by linarith)]
end Erdos811ParityApprox
end
section
open Finset Filter MeasureTheory
open Erdos811Limit Erdos811Profile Erdos811Sampling Erdos811Weights Erdos811Moments
open scoped Topology
namespace Erdos811LimitLower
lemma lower_extension {k: ℕ} {orders: ℕ→ℕ} (pos : ∀ t,0< orders t)
    (c: (t: ℕ)→Fin (orders t)→Fin (orders t)→Fin 6)
    {ν:ProbabilityMeasure (Profile (k+1))} {μ:ProbabilityMeasure (Profile k)}
    (convChild:Tendsto (fun t=>law (k+1) (pos t) (c t)) atTop (𝓝 ν))
    (convParent:Tendsto (fun t=>law k (pos t) (c t)) atTop (𝓝 μ))
    {u:Profile (k+1)→ℝ} (hu:Continuous u) (u₀ : ∀ x,0≤u x)
    {ε: ℝ} (eps₀: 0≤ε)
    (uniform : ∀ᶠ t in atTop, ∀ a:Fin k→Fin (orders t),
      ε≤avg (fun b=>u (empirical (pos t) (c t) (Fin.snoc a b)))) :
    (μ:Measure (Profile k)).withDensity (fun _=>ENNReal.ofReal ε)≤
      ((ν:Measure (Profile (k+1))).withDensity (fun x=>ENNReal.ofReal (u x))).map parent:=by
  apply weighted_parent_lower _ _ hu continuous_const u₀ (fun _=>eps₀)
  intro g hg g₀
  apply le_of_tendsto_of_tendsto (weak_test convParent (hg.mul continuous_const))
    (weak_test convChild ((hg.comp (continuous_parent k)).mul hu))
  filter_upwards [uniform] with t h
  change (∫ p,g p*ε ∂(law k (pos t) (c t):Measure (Profile k)))≤
      ∫ p,g (parent p)*u p ∂(law (k+1) (pos t) (c t):Measure (Profile (k+1)))
  rw [integral_law_avg (pos t) _ (fun p=>g p*ε) (hg.measurable.mul measurable_const),
      integral_law_avg (pos t) _ (fun p=>g (parent p)*u p)
        ((hg.measurable.comp (continuous_parent k).measurable).mul hu.measurable),
      avg_snoc]
  simp only [parent_empirical,avg_const_mul]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun a _=>
    mul_le_mul_of_nonneg_left (h a) (g₀ _))) (Nat.cast_nonneg _)
lemma parent_support {k: ℕ} (p:Profile (k+1)) (q:Fin k→Fin 6) :
    0< (parent p q: ℝ) ↔ ∃ i:Fin 6,0< (p (Fin.snoc q i): ℝ):=by
  change 0< min 1 (∑ i:Fin 6,(p (Fin.snoc q i): ℝ))↔ _
  rw [lt_min_iff]
  simp only [zero_lt_one,true_and]
  simpa only [mem_univ,true_and] using (sum_pos_iff_of_nonneg
    (s:=(univ:Finset (Fin 6))) (fun i _=>(p (Fin.snoc q i)).property.1))
end Erdos811LimitLower
end
section
open Finset Filter MeasureTheory
open Erdos811Profile Erdos811Marginals Erdos811Moments Erdos811ParityApprox
namespace Erdos811Mixed
def palette (H:Finset (Fin 6)) (i:Fin 6):Bool:=decide (i∈H)
noncomputable def agrees {k: ℕ} (p:Profile k) (H:Finset (Fin 6)) (a b:Fin k): ℝ:=
  mass p (fun q=>palette H (q a) == palette H (q b))
noncomputable def differs {k: ℕ} (p:Profile k) (H:Finset (Fin 6)) (a b:Fin k): ℝ:=
  mass p (fun q=>palette H (q a) != palette H (q b))
noncomputable def mixed {k: ℕ} (p:Profile k) (H:Finset (Fin 6)) (a b:Fin k): ℝ:=
  min (agrees p H a b) (differs p H a b)
lemma continuous_mixed {k: ℕ} (H:Finset (Fin 6)) (a b:Fin k) :
    Continuous (fun p=>mixed p H a b):=by
  unfold mixed agrees differs
  fun_prop [Erdos811Marginals.mass,Erdos811Marginals.transition,Erdos811Mixed.agrees,Erdos811Mixed.differs,Erdos811Mixed.mixed,Erdos811Profile.parent,Erdos811Sampling.residual]
lemma mixed_nonneg {k: ℕ} (p:Profile k) (H:Finset (Fin 6)) (a b:Fin k) :
    0≤ mixed p H a b:=
  le_min (mass_nonneg _ _) (mass_nonneg _ _)
lemma mixed_lower_finite {k n: ℕ} (hn: 0< n) (c:Fin n→Fin n→Fin 6)
    (cs : ∀ x y,c x y=c y x) (a:Fin k→Fin n)
    (H:Finset (Fin 6)) (r:Fin k) {δ: ℝ}
    (distance : ∀ s:Fin n→Bool, ∀ e:Bool,
      δ≤avg (fun x=>avg (fun y=>bit (palette H (c x y) != (s x ^^ s y ^^ e))))) :
    δ/3≤avg (fun b=>mixed (empirical hn c (Fin.snoc a b)) H r.castSucc (Fin.last k)):=by
  let:Nonempty (Fin n):= ⟨⟨0,hn⟩⟩
  let A (x y:Fin n):=palette H (c x y)
  let ref (y:Fin n):=A (a r) y
  let err (x:Fin n) (b:Bool):=avg (fun y=>bit (A x y != (b ^^ ref y)))
  let row (x:Fin n):Bool:=decide (err x true< err x false)
  have optimal (x:Fin n):err x (row x)=min (err x true) (err x false):=by
    by_cases h:err x true< err x false
    · simp [row,h,min_eq_left h.le]
    · simp [row,h,min_eq_right (le_of_not_gt h)]
  have trueSide (b:Fin n) :
      agrees (empirical hn c (Fin.snoc a b)) H r.castSucc (Fin.last k)=err b true:=by
    have identity (P Q:Bool) :
        (if (P == Q) then (1:ℝ) else 0)=bit (Q != (true ^^ P)):=by
      cases P <;> cases Q <;> rfl
    unfold agrees err
    rw [empirical_mass,Finset.natCast_card_filter]
    simp only [avg,Fintype.card_fin,Fin.snoc_castSucc,Fin.snoc_last,identity,A,ref]
  have falseSide (b:Fin n) :
      differs (empirical hn c (Fin.snoc a b)) H r.castSucc (Fin.last k)=err b false:=by
    have identity (P Q:Bool) :
        (if (P != Q) then (1:ℝ) else 0)=bit (Q != (false ^^ P)):=by
      cases P <;> cases Q <;> rfl
    unfold differs err
    rw [empirical_mass,Finset.natCast_card_filter]
    simp only [avg,Fintype.card_fin,Fin.snoc_castSucc,Fin.snoc_last,identity,A,ref]
  obtain ⟨e,bound⟩ :=symmetric_approximation A (fun x y=>by rw [show A x y=A y x by
    unfold A; rw [cs x y]]) row ref
  have eq:error A row ref=avg (fun b=>
      mixed (empirical hn c (Fin.snoc a b)) H r.castSucc (Fin.last k)):=by
    unfold error
    congr 1
    funext b
    change err b (row b)=_
    rw [optimal,mixed,trueSide,falseSide]
  have low:=(distance ref e).trans bound
  rw [eq] at low
  linarith
end Erdos811Mixed
end
section
open Finset Erdos811Moments Erdos811Mixed Erdos811ParityApprox P811
namespace Erdos811LawSystem
def farFromCuts {n: ℕ} (δ: ℝ) (c:Sym2 (Fin n)→Fin 6):Prop:=
  ∀ H:Finset (Fin 6),H.card=3→ ∀ s:Fin n→Bool, ∀ e:Bool,
    δ≤avg (fun x=>avg (fun y=>bit (palette H (c s(x,y)) != (s x ^^ s y ^^ e))))
end Erdos811LawSystem
end

end P811
end
end
