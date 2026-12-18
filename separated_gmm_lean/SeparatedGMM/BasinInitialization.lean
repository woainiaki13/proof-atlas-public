import SeparatedGMM.BasinStats
import SeparatedGMM.PhysicalPopulation
import SeparatedGMM.HistoryPanels

/-! # The observed §8 original-space starting estimates and their basin -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators Matrix
namespace SeparatedGMM.BasinInitialization
open AffineSampling BasinNearest BasinStats
variable {k d p N : ℕ}

def safeScale (v : ℝ) : NNReal := if h : 0<v then NNReal.sqrt ⟨v,h.le⟩ else 1
theorem positiveScale (v : ℝ) : 0<safeScale v := by
  unfold safeScale; split
  · exact NNReal.sqrt_pos.mpr (by assumption)
  · exact zero_lt_one
theorem squareScale {v : ℝ} (h : 0<v) : (safeScale v:ℝ)^2=v := by
  rw [safeScale,dif_pos h,←NNReal.coe_pow,NNReal.sq_sqrt]; rfl
theorem scaleMeasurable : Measurable (fun v => (safeScale v:ℝ)) := by
  have eq (v : ℝ) : (safeScale v:ℝ)=if 0<v then Real.sqrt v else 1 := by
    by_cases h : 0<v <;> simp [safeScale,h]
  simp_rw [eq]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) Real.continuous_sqrt.measurable measurable_const

def fitGroups (U : Matrix (Fin p) (Fin d) ℝ) (o : Point d) (hN : 0<N)
    (l : Fin N → Fin k) (X : Fin N → Point d) : Parameters k d where
  weight i := ⟨weight l i,weightNonneg l i⟩
  center i := projected U o (center l X i)
  scale i := safeScale (BasinScatter.variance (fiber l i) X)
  total := by apply NNReal.eq; simpa only [NNReal.coe_sum,NNReal.coe_one] using weightsSum l hN
  positive _ := positiveScale _

/-- Labels used in the estimator come from comparisons of observed distances. -/
def estimate (U : Matrix (Fin p) (Fin d) ℝ) (o : Point d) (hk : 0<k) (hN : 0<N)
    (c : Fin k → Point d) (X : Fin N → Point d) : Parameters k d :=
  fitGroups U o hN (fun j => nearest hk c (X j)) X

def align (q : Parameters k d) (τ : Equiv.Perm (Fin k)) : Parameters k d where
  weight i := q.weight (τ i)
  center i := q.center (τ i)
  scale i := q.scale (τ i)
  total := (Equiv.sum_comp τ q.weight).trans q.total
  positive _ := q.positive _

/-- This includes the stronger 0.1 mean estimate of the starting condition. -/
def Basin (P q : Parameters k d) (τ : Equiv.Perm (Fin k)) :=
  PhysicalPopulation.InBasin P (align q τ) (1/4) ∧
    ∀ i, Parameters.dist₂ (P.center i) (q.center (τ i)) ≤ (P.scale i:ℝ)/10 ∧ 0<q.weight (τ i)

structure BorelParameters {Ω : Type*} [MeasurableSpace Ω] (q : Ω → Parameters k d) : Prop where
  weight (i) : Measurable (fun x => (q x).weight i)
  center (i) : Measurable (fun x => (q x).center i)
  scale (i) : Measurable (fun x => (q x).scale i)

theorem measurableBasin {Ω : Type*} [MeasurableSpace Ω] (P : Parameters k d) (q : Ω → Parameters k d)
    (m : BorelParameters q) (τ : Equiv.Perm (Fin k)) : MeasurableSet {x | Basin P (q x) τ} := by
  have dw (i) : Measurable (fun x => Parameters.dist₂ (P.center i) ((q x).center (τ i))) := by
    simp_rw [euclDist]
    exact measurable_const.dist ((mvec d).comp (m.center _))
  have all {f : Fin k → Ω → Prop} (M : ∀ i, MeasurableSet {x | f i x}) : MeasurableSet {x | ∀ i, f i x} :=
    (MeasurableSet.iInter M).congr (by ext; simp)
  apply MeasurableSet.inter
  · apply all; intro i
    have wt := NNReal.continuous_coe.measurable.comp (m.weight (τ i))
    have sc := NNReal.continuous_coe.measurable.comp (m.scale (τ i))
    exact (measurableSet_le ((wt.sub_const _).abs) measurable_const).inter
      ((measurableSet_le (dw i) measurable_const).inter
        (measurableSet_le (measurable_const.mul (((sc.pow_const 2).sub_const _).abs)) measurable_const))
  · apply all; intro i
    exact (measurableSet_le (dw i) measurable_const).inter (measurableSet_lt measurable_const (NNReal.continuous_coe.measurable.comp (m.weight (τ i))))

theorem measurableEstimate {Ω : Type*} [MeasurableSpace Ω] (U : Ω → Matrix (Fin p) (Fin d) ℝ)
    (o : Ω → Point d) (hk : 0<k) (hN : 0<N) (c : Ω → Fin k → Point d) (X : Ω → Fin N → Point d)
    (mU : ∀ i j, Measurable (fun x => U x i j)) (mo : Measurable o) (mc : ∀ i, Measurable (fun x => c x i))
    (mX : Measurable X) : BorelParameters (fun x => estimate (U x) (o x) hk hN (c x) (X x)) := by
  let l := fun x j => nearest hk (c x) (X x j)
  have ml : Measurable l := measurable_pi_lambda _ (fun j => measurableNearest hk c _ mc ((measurable_pi_apply j).comp mX))
  have weightM (i) : Measurable (fun x => (estimate (U x) (o x) hk hN (c x) (X x)).weight i) := by
    exact (measurable_of_finite (fun z : Fin N → Fin k => (⟨weight z i,weightNonneg z i⟩ : NNReal))).comp ml
  have fixed (i : Fin k) (σ : Fin N → Fin k) :
      Measurable (fun x => group (fiber σ i) vec (X x)) := by
    unfold group; exact (Finset.measurable_sum _ (fun j _ => (mvec d).comp ((measurable_pi_apply j).comp mX))).const_smul _
  have mean (i) : Measurable (fun x => group (fiber (l x) i) vec (X x)) := by
    apply RecursiveTraining.glue l ml
    intro σ; have eq (x : {x // l x=σ}) : l x.val=σ := x.property
    simp only [eq]; exact (fixed i σ).comp measurable_subtype_coe
  have proj (x : Ω → Point d) (mx : Measurable x) : Measurable (fun w => projected (U w) (o w) (x w)) := by
    apply measurable_pi_lambda; intro i
    apply ((measurable_pi_apply i).comp mo).add
    dsimp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,AffineFit.project]
    apply Finset.measurable_sum; intro j _
    apply (mU j i).mul; apply Finset.measurable_sum; intro v _
    exact (mU j v).mul (((measurable_pi_apply v).comp mx).sub ((measurable_pi_apply v).comp mo))
  refine ⟨weightM,fun i => proj _ ((PiLp.continuous_ofLp 2 _).measurable.comp (mean i)),?_⟩
  intro i
  apply Measurable.subtype_mk
  apply scaleMeasurable.comp
  apply RecursiveTraining.glue l ml
  intro σ
  have eq (x : {x // l x=σ}) : l x.val=σ := x.property
  change Measurable (fun x : {x // l x=σ} => BasinScatter.variance (fiber (l x.val) i) (X x.val))
  simp only [eq,BasinScatter.variance,BasinScatter.centerEnergy]
  apply Measurable.div_const
  exact Finset.measurable_sum _ (fun j _ => ((((mvec d).comp ((measurable_pi_apply j).comp mX)).sub
    (fixed i σ)).norm.pow_const 2).comp measurable_subtype_coe)

private theorem sameParameters {q Q : Parameters k d} (w : q.weight=Q.weight) (m : q.center=Q.center) (s : q.scale=Q.scale) : q=Q := by
  rcases q with ⟨_,_,_,_,_⟩; rcases Q with ⟨_,_,_,_,_⟩
  cases w; cases m; cases s; rfl

private theorem actualOnLabels (U : Matrix (Fin p) (Fin d) ℝ) (o : Point d) (hk : 0<k) (hN : 0<N)
    (c : Fin k → Point d) (τ : Equiv.Perm (Fin k)) (l : Fin N → Fin k)
    (X : Fin N → Point d) (good : ∀ j, nearest hk c (X j)=τ (l j)) :
    align (estimate U o hk hN c X) τ = fitGroups U o hN l X := by
  have fibers (i : Fin k) : fiber (fun j => nearest hk c (X j)) (τ i)=fiber l i := by
    ext j
    simp [fiber,good]
  apply sameParameters
  · funext i
    apply NNReal.eq; exact congrArg (fun z : Finset (Fin N) => (z.card:ℝ)/N) (fibers i)
  · funext i
    exact congrArg (fun z => projected U o (meanU z X)) (fibers i)
  · funext i
    exact congrArg (fun z => safeScale (BasinScatter.variance z X)) (fibers i)

private theorem labeledGood (P : Parameters k d) (U : Matrix (Fin p) (Fin d) ℝ) (o : Point d)
    (X : Fin N → Point d) (l : Fin N → Fin k) (hd : 0<d) (hN : 0<N)
    (hw : ∀ i, |weight l i-P.weight i|≤(P.weight i:ℝ)/4) (hp : ∀ i, 0<P.weight i)
    (hm : ∀ i, Parameters.dist₂ (P.center i) (projected U o (center l X i))≤(P.scale i:ℝ)/10)
    (hv : ∀ i, Real.sqrt d*|BasinScatter.variance (fiber l i) X-(P.scale i:ℝ)^2|≤(P.scale i:ℝ)^2/4) :
    PhysicalPopulation.InBasin P (fitGroups U o hN l X) (1/4) ∧
      ∀ i, Parameters.dist₂ (P.center i) ((fitGroups U o hN l X).center i)≤(P.scale i:ℝ)/10 ∧
        0<(fitGroups U o hN l X).weight i := by
  have one : 1≤Real.sqrt (d:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
  have vp (i) : 0<BasinScatter.variance (fiber l i) X := by
    let v := BasinScatter.variance (fiber l i) X
    have b : |v-(P.scale i:ℝ)^2| ≤ (P.scale i:ℝ)^2/4 := (le_mul_of_one_le_left (abs_nonneg _) one).trans (hv i)
    have x : 0<(P.scale i:ℝ)^2 := sq_pos_of_pos (P.positive i)
    linarith only [(abs_le.mp b).1,x]
  constructor
  · intro i; refine ⟨?_,?_,?_⟩
    · exact (hw i).trans_eq (by ring)
    · exact (hm i).trans (by linarith [NNReal.coe_nonneg (P.scale i)])
    · change Real.sqrt d*|(safeScale (BasinScatter.variance (fiber l i) X):ℝ)^2-_| ≤ _
      rw [squareScale (vp i)]; exact (hv i).trans_eq (by ring)
  · intro i
    refine ⟨hm i,?_⟩
    change 0<weight l i
    have pos : 0<(P.weight i:ℝ) := hp i
    linarith only [(abs_le.mp (hw i)).1,pos]


/-- Conditional probability for a fixed good true-label sequence. The three
events share the same original observations and are combined by a union bound. -/
private theorem conditionalPilot (P : Parameters k d) (U : Matrix (Fin p) (Fin d) ℝ) (orth : U*Uᵀ=1)
    (o : Point d) (c : Fin k → Point d) (τ : Equiv.Perm (Fin k)) (hk : 0<k) (hd : 0<d) (hN : 0<N)
    (rough : Rough P c τ) {gap : ℝ} (hg : 0<gap)
    (sep : ∀ i j, i≠j → gap*(P.scale i:ℝ)≤dist (vec (P.center i)) (vec (P.center j)))
    (res : ∀ i, AffineFit.error U o (P.center i)≤(P.scale i:ℝ)/100)
    (l : Fin N → Fin k) (goodWeights : ∀ i, |weight l i-P.weight i|≤(P.weight i:ℝ)/4)
    (positiveWeights : ∀ i, 0<P.weight i) {H : ℕ} (hh : 2≤H) (counts : ∀ i, H≤(fiber l i).card) :
    (Sampling.tape (Screen.gaussianPanel d) N).real {g | ¬Basin P (estimate U o hk hN c (obs l P.center P.scale g)) τ} ≤
      N*(k*Real.exp (-(49*gap^2)/512))+k*((256*(p:ℝ)+4096)/H) := by
  let X := obs l P.center P.scale
  let A := {g : Fin N → Point d | ∃ j, nearest hk c (X g j)≠τ (l j)}
  let M (i : Fin k) := {g : Fin N → Point d | (P.scale i:ℝ)/10 < Parameters.dist₂ (P.center i)
    (projected U o (center l (X g) i))}
  let V (i : Fin k) := {g : Fin N → Point d | (P.scale i:ℝ)^2/4 <
    Real.sqrt d*|BasinScatter.variance (fiber l i) (X g)-(P.scale i:ℝ)^2|}
  have cap (i) : 2≤(fiber l i).card := hh.trans (counts i)
  have δA := allRows P hk c τ rough hg sep l
  have δ (i : Fin k) : (Sampling.tape (Screen.gaussianPanel d) N).real (M i∪V i) ≤ (256*(p:ℝ)+4096)/H := by
    have m := meanTail U orth o P l i (by have := cap i; omega) (res i)
    have v := BasinScatter.physicalTail l P i hd (cap i)
    apply (measureReal_union_le _ _).trans ((add_le_add m v).trans ?_)
    rw [←add_div]
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (show 0<H by omega)) (by exact_mod_cast counts i)
  have inc : {g : Fin N → Point d | ¬Basin P (estimate U o hk hN c (X g)) τ} ⊆ A ∪ ⋃ i, M i∪V i := by
    intro g fail
    by_contra e
    have al (j) : nearest hk c (X g j)=τ (l j) := by by_contra neg; exact e (Or.inl ⟨j,neg⟩)
    have ms (i) : _ ≤ (P.scale i:ℝ)/10 := le_of_not_gt (fun no => e (Or.inr (mem_iUnion.mpr ⟨i,Or.inl no⟩)))
    have vs (i) : _ ≤ (P.scale i:ℝ)^2/4 := le_of_not_gt (fun no => e (Or.inr (mem_iUnion.mpr ⟨i,Or.inr no⟩)))
    have fit := labeledGood P U o (X g) l hd hN goodWeights positiveWeights ms vs
    have eq := actualOnLabels U o hk hN c τ l (X g) al
    apply fail
    change PhysicalPopulation.InBasin P (align (estimate U o hk hN c (X g)) τ) (1/4) ∧
      ∀ i, Parameters.dist₂ (P.center i) ((align (estimate U o hk hN c (X g)) τ).center i) ≤ _ ∧ 0<(align (estimate U o hk hN c (X g)) τ).weight i
    rw [eq]; exact fit
  apply (measureReal_mono inc).trans ((measureReal_union_le _ _).trans (add_le_add δA ?_))
  exact (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum (fun i _ => δ i)).trans_eq (by simp))

def groupSize (k s p : ℕ) := 1000000*k*(p+s+1)
def pilotSize (k s p : ℕ) := 2*s*groupSize k s p

theorem pilotPositive {k s p : ℕ} (hk : 0<k) (hs : 0<s) : 0<pilotSize k s p := by
  unfold pilotSize groupSize; positivity

/-- Original-space initializer on exactly N fresh original unlabeled mixture
draws. The pilot size depends on the reduced dimension p, k and s. -/
theorem observedPilot (P : Parameters k d) (U : Matrix (Fin p) (Fin d) ℝ) (orth : U*Uᵀ=1)
    (o : Point d) (c : Fin k → Point d) (τ : Equiv.Perm (Fin k)) (hk : 0<k) (hd : 0<d) {s : ℕ} (hs : 0<s)
    (weights : ∀ i, 1/(s:ℝ)≤P.weight i) (rough : Rough P c τ) {gap : ℝ} (hg : 0<gap)
    (sep : ∀ i j, i≠j → gap*(P.scale i:ℝ)≤dist (vec (P.center i)) (vec (P.center j)))
    (res : ∀ i, AffineFit.error U o (P.center i)≤(P.scale i:ℝ)/100) :
    let N := pilotSize k s p
    (Sampling.tape P.law N).real {X | ¬Basin P (estimate U o hk (pilotPositive hk hs) c X) τ} ≤
      N*(k*Real.exp (-(49*gap^2)/512))+1/200 := by
  intro N
  let H := groupSize k s p
  have hn : 0<N := pilotPositive hk hs
  have pos : (0:ℝ)<s := by exact_mod_cast hs
  have pk : (0:ℝ)<k := by exact_mod_cast hk
  have hd' : (0:ℝ)<N := by exact_mod_cast hn
  have how : 2≤H := by dsimp [H,groupSize]; nlinarith only [hk,hs,Nat.zero_le p]
  let γ := Sampling.tape (Screen.gaussianPanel d) N
  let π' := Sampling.tape (PhaseRecovery.labelLaw P) N
  let gen := fun v : (Fin N → Fin k) × (Fin N → Point d) => obs v.1 P.center P.scale v.2
  let bad := {X : Fin N → Point d | ¬Basin P (estimate U o hk hn c X) τ}
  let good := {l : Fin N → Fin k | ∀ i, |weight l i-P.weight i| ≤ (P.weight i:ℝ)/4}
  have mBad : MeasurableSet bad := (measurableBasin P _
    (measurableEstimate (fun _ : Fin N → Point d => U) (fun _ => o) hk hn (fun _ => c) id
      (fun _ _ => measurable_const) measurable_const (fun _ => measurable_const) measurable_id) τ).compl
  have law : MeasurePreserving gen (π'.prod γ) (Sampling.tape P.law N) :=
    (measurePreserving_pi (fun _ : Fin N => Latent.oneDraw P) (fun _ => P.law) (fun _ => Latent.forgetOne P)).comp
      (PhaseRecovery.coupledPanelLaw P N)
  have budgets : π'.real goodᶜ ≤ k*(16*(s:ℝ)^2/N) := by
    simpa only [good,Set.compl_setOf,not_forall,not_le] using weightTail P hn hs weights
  have fixed (l : Fin N → Fin k) (hl : l∈good) : γ.real (Prod.mk l ⁻¹' (gen ⁻¹' bad)) ≤
      N*(k*Real.exp (-(49*gap^2)/512))+k*((256*(p:ℝ)+4096)/H) := by
    apply conditionalPilot P U orth o c τ hk hd hn rough hg sep res l hl
      (fun i => (show 0<(P.weight i:ℝ) from (one_div_pos.mpr pos).trans_le (weights i))) how
    · intro i
      have lower : 1/(s:ℝ)/2 ≤ weight l i := by
        have wr := (abs_le.mp (hl i)).1
        linarith only [wr,weights i,show 0≤(P.weight i:ℝ) from NNReal.coe_nonneg _]
      have prop (i) : weight l i*((N:ℕ):ℝ) = ((fiber l i).card:ℝ) := by
        unfold weight; field_simp
      have num : (N:ℝ) = 2*s*(H:ℝ) := by simp [N,pilotSize,H]
      have q := mul_le_mul_of_nonneg_right lower hd'.le
      rw [prop,num] at q
      exact_mod_cast (show (H:ℝ) ≤ (fiber l i).card by convert q using 1; field_simp)
  have joint := HistoryPanels.integrateTraining π' γ (gen ⁻¹' bad) (law.measurable mBad) good
    ((Set.toFinite good).measurableSet) (by positivity) budgets fixed
  apply (law.measureReal_preimage mBad.nullMeasurableSet).symm.le.trans (joint.trans ?_)
  have num : (N:ℝ)=2*s*(H:ℝ) := by simp [N,pilotSize,H]
  have ph : (0:ℝ)<H := by exact_mod_cast (show 0<H by omega)
  suffices rest : k*(16*(s:ℝ)^2/N)+k*((256*(p:ℝ)+4096)/H) ≤ 1/200 by linarith
  rw [num]
  dsimp [H,groupSize]
  push_cast
  field_simp
  nlinarith only [Nat.cast_nonneg (α:=ℝ) p,pos.le,pk.le]

end SeparatedGMM.BasinInitialization
