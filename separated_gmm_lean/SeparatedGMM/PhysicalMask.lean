import SeparatedGMM.PhysicalSplit
import SeparatedGMM.ScalePilot

/-! The observable homogeneous-variance screen of §4 for a fixed phase history.
Only the analysis refers to component labels. H counts the active saved centers. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix
namespace SeparatedGMM.PhysicalMask

structure Mask (m H : ℕ) where
  c : Fin H → Point m
  s : Fin H → ℝ
  b : ℝ
  C : ℝ
  e : ℝ

namespace Mask
open PhysicalSplit

variable {k d r m H : ℕ}

def passSet (M : Mask m H) : Set (Point m × Point m) :=
  Screen.passes (Screen.deletionSet M.c (fun i => M.s i*Real.sqrt m*(1+Screen.radiusSlack M.C*M.e)))
    (Real.sqrt 2*M.b*Real.sqrt m*(1+3*M.e))

theorem measurablePassSet (M : Mask m H) : MeasurableSet M.passSet := by
  let D := Screen.deletionSet M.c (fun i => M.s i*Real.sqrt m*(1+Screen.radiusSlack M.C*M.e))
  have md : MeasurableSet D := Screen.measurableSet_deletionSet _ _
  have rad : Measurable (fun z : Point m × Point m => Screen.radius 0 (z.1-z.2)) := by
    unfold Screen.radius Screen.sqDistance; fun_prop
  exact ((measurable_fst md.compl).inter ((measurable_snd md.compl).inter
    (measurableSet_le rad measurable_const)))

def screen (M : Mask m H) (Q : Rotation d) (h : (r+r)+m ≤ d) (z : Point d × Point d) : Bool := by
  classical exact if (panel Q h z.1,panel Q h z.2) ∈ M.passSet then true else false

@[simp] theorem screenTrue (M : Mask m H) (Q : Rotation d) (h : (r+r)+m ≤ d) (z : Point d × Point d) :
    M.screen Q h z = true ↔ (panel Q h z.1,panel Q h z.2) ∈ M.passSet := by
  classical simp [screen]
@[simp] theorem screenFalse (M : Mask m H) (Q : Rotation d) (h : (r+r)+m ≤ d) (z : Point d × Point d) :
    M.screen Q h z = false ↔ (panel Q h z.1,panel Q h z.2) ∉ M.passSet := by
  classical simp [screen]

private theorem panelMeas (Q : Rotation d) (h : (r+r)+m ≤ d) : Measurable (panel Q h) := by
  unfold panel Matrix.mulVec dotProduct; fun_prop

theorem screenMeasurable (M : Mask m H) (Q : Rotation d) (h : (r+r)+m ≤ d) :
    Measurable (M.screen Q h) := by
  classical
  exact Measurable.ite (((panelMeas Q h).prodMap (panelMeas Q h)) M.measurablePassSet)
    measurable_const measurable_const

def acceptance (M : Mask m H) (Q : Rotation d) (h : (r+r)+m ≤ d) (p : Parameters k d) (i j : Fin k) : ℝ :=
  ((ScalePilot.component p i).prod (ScalePilot.component p j)).real {z | M.screen Q h z = true}

def target (M : Mask m H) (p : Parameters k d) (i : Fin k) : Prop :=
  M.b ≤ p.scale i ∧ (p.scale i:ℝ) ≤ M.b*(1+M.e)

def admissible (M : Mask m H) (p : Parameters k d) (i j : Fin k) : Prop :=
  M.b*(1-Screen.lowerSlack M.C*M.e) ≤ p.scale i ∧
  M.b*(1-Screen.lowerSlack M.C*M.e) ≤ p.scale j ∧
  (pairScale (p.scale i) (p.scale j):ℝ) ≤ Real.sqrt 2*M.b*(1+8*M.e)

structure Good (M : Mask m H) (Q : Rotation d) (h : (r+r)+m ≤ d) (p : Parameters k d) (n : ℕ) : Prop where
  orthogonal : Q*Qᵀ = 1
  hC : 0 ≤ M.C
  hb : 0 < M.b
  he : 0 < M.e
  he' : M.e ≤ 1/2
  small : M.C*M.e ≤ 1/4
  dimension : Real.sqrt n ≤ 2*M.e*Real.sqrt m
  active : ∀ f, M.s f ≤ M.b*(1-Screen.activeSlack M.C*M.e)
  covered : ∀ i, (p.scale i : ℝ) < M.b*(1-Screen.lowerSlack M.C*M.e) →
    Screen.savedWitness (panel Q h (p.center i)) (p.scale i) M.C M.e n M.c M.s

theorem acceptanceEq (M : Mask m H) (Q : Rotation d) (h : (r+r)+m ≤ d) (hQ : Q*Qᵀ=1)
    (p : Parameters k d) (i j : Fin k) : M.acceptance Q h p i j =
    ((Screen.spherical (panel Q h (p.center i)) (p.scale i)).prod
      (Screen.spherical (panel Q h (p.center j)) (p.scale j))).real M.passSet := by
  let hp := panelPairLaw Q hQ h (p.center i) (p.center j) (p.scale i) (p.scale j)
  have hh := congrArg ENNReal.toReal (hp.measure_preimage M.measurablePassSet.nullMeasurableSet)
  unfold acceptance
  simp only [screenTrue]
  exact hh

private theorem scalePos (σ τ : NNReal) (hσ : 0 < σ) : 0 < pairScale σ τ := by
  unfold pairScale
  exact NNReal.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (pow_pos hσ 2) (zero_le _))

private theorem equalScale (σ : NNReal) : (pairScale σ σ:ℝ) = Real.sqrt 2*σ := by
  unfold pairScale
  rw [Real.coe_sqrt,NNReal.coe_add,NNReal.coe_pow,← two_mul,Real.sqrt_mul (by norm_num),Real.sqrt_sq σ.coe_nonneg]

/-- A physical equal-label target pair fails the actual Boolean screen only
with the sum of two endpoint tails and one central difference tail. -/
theorem targetReject (M : Mask m H) (Q : Rotation d) (h : (r+r)+m ≤ d)
    (p : Parameters k d) (n : ℕ) (good : M.Good Q h p n) (i : Fin k) (hi : M.target p i) :
    ((ScalePilot.component p i).prod (ScalePilot.component p i)).real {z | M.screen Q h z = false} ≤
    (2*(H:ℝ)+1)*Real.exp (-(m:ℝ)*M.e^2/16) := by
  let σ := p.scale i
  let μ := panel Q h (p.center i)
  have hp := panelPairLaw Q good.orthogonal h (p.center i) (p.center i) σ σ
  have hbound := Screen.targetBandPair μ σ (pairScale σ σ) (p.positive i) (scalePos _ _ (p.positive i))
    (NNReal.sq_sqrt _) (equalScale _) M.c M.s good.hC good.hb.le good.he good.he' hi good.active
  have tr := congrArg ENNReal.toReal (hp.measure_preimage M.measurablePassSet.compl.nullMeasurableSet)
  exact (show ((ScalePilot.component p i).prod (ScalePilot.component p i)).real {z | M.screen Q h z = false}
    = ((Screen.spherical μ σ).prod (Screen.spherical μ σ)).real M.passSetᶜ by
      simp only [screenFalse]; exact tr).trans_le hbound

/-- A physical pair outside the two-sided variance band is accepted only with
one Gaussian tail, uniformly in both component means. -/
theorem outsideAccept (M : Mask m H) (Q : Rotation d) (h : (r+r)+m ≤ d)
    (p : Parameters k d) (n : ℕ) (good : M.Good Q h p n) (i j : Fin k) (hout : ¬M.admissible p i j) :
    M.acceptance Q h p i j ≤ Real.exp (-(m:ℝ)*M.e^2/16) := by
  rw [M.acceptanceEq Q h good.orthogonal]
  apply Screen.inadmissiblePairPass _ _ (p.scale i) (p.scale j) (pairScale (p.scale i) (p.scale j))
    (p.positive _) (p.positive _) (scalePos _ _ (p.positive i)) (NNReal.sq_sqrt _)
    M.c M.s good.hC good.hb.le good.he good.he' good.small good.dimension (good.covered i) (good.covered j)
  unfold admissible at hout
  by_contra! inside
  exact hout ⟨inside.1,inside.2.1,inside.2.2⟩

/-- Averaging the conditional acceptances under the raw two-observation law
retains the original ordered label weights, including all rejected observations. -/
theorem mixtureAcceptance (M : Mask m H) (Q : Rotation d) (h : (r+r)+m ≤ d)
    (p : Parameters k d) : (p.law.prod p.law).real {z | M.screen Q h z = true} =
    ∑ i, ∑ j, (p.weight i:ℝ)*(p.weight j:ℝ)*M.acceptance Q h p i j :=
  ScalePilot.mixturePairs p _ ((M.screenMeasurable Q h) (measurableSet_singleton true))

/-- For any signal event, the accepted component pair has its original shifted
signal distribution, weighted by the observable acceptance probability. -/
theorem acceptedSignal (M : Mask m H) (Q : Rotation d) (h : (r+r)+m ≤ d) (hQ : Q*Qᵀ=1)
    (p : Parameters k d) (i j : Fin k) (S : Set (EuclideanSpace ℂ (Fin r))) (hS : MeasurableSet S) :
    ((ScalePilot.component p i).prod (ScalePilot.component p j)).real {z | M.screen Q h z = true ∧
      signal Q h z.1-signal Q h z.2 ∈ S} =
    M.acceptance Q h p i j*((Holomorphic.noise r).map (TensorTesting.shifted
      (signal Q h (p.center i)-signal Q h (p.center j)) (pairScale (p.scale i) (p.scale j)))).real S := by
  have tr := (pairLaw Q hQ h (p.center i) (p.center j) (p.scale i) (p.scale j)).measure_preimage
    (M.measurablePassSet.prod hS).nullMeasurableSet
  rw [M.acceptanceEq Q h hQ, ← measureReal_prod_prod M.passSet S]
  simp only [screenTrue]
  exact congrArg ENNReal.toReal tr

private def tags (i j : Fin k) (S : Set (Point d × Point d)) :
    Set ((Fin k × Point d) × (Fin k × Point d)) :=
  {z | z.1.1=i ∧ z.2.1=j ∧ (z.1.2,z.2.2) ∈ S}

private theorem tagsMass (p : Parameters k d) (i j : Fin k) (S : Set (Point d × Point d))
    (hS : MeasurableSet S) : ((Latent.oneDraw p).prod (Latent.oneDraw p)).real (tags i j S) =
      (p.weight i:ℝ)*(p.weight j:ℝ)*((ScalePilot.component p i).prod (ScalePilot.component p j)).real S := by
  classical
  let c := ScalePilot.component p
  let ν (u : Fin k) := (c u).map (Prod.mk u)
  let l (u : Fin k) := (p.weight u : ℝ≥0∞) • ν u
  have tag (u : Fin k) : Measurable (Prod.mk u : Point d → Fin k × Point d) := measurable_const.prodMk measurable_id
  have inst (u : Fin k) : IsProbabilityMeasure (ν u) := Measure.isProbabilityMeasure_map (tag u).aemeasurable
  have eq : Latent.oneDraw p = Measure.sum l := (Measure.sum_fintype _).symm
  have hm : MeasurableSet (tags i j S) :=
    ((measurable_fst.comp measurable_fst) (measurableSet_singleton i)).inter
      (((measurable_fst.comp measurable_snd) (measurableSet_singleton j)).inter
        (((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)) hS))
  have fibre (u v : Fin k) : (ν u).prod (ν v) (tags i j S) =
      if u=i ∧ v=j then (c i).prod (c j) S else 0 := by
    rw [show (ν u).prod (ν v) = ((c u).prod (c v)).map (Prod.map (Prod.mk u) (Prod.mk v)) from
      Measure.map_prod_map _ _ (tag u) (tag v),Measure.map_apply ((tag u).prodMap (tag v)) hm]
    by_cases hu : u=i <;> by_cases hv : v=j
    · subst u; subst v; simp only [true_and,if_true]; congr 1; ext z; simp [tags]
    · simp [tags,Set.preimage,hu,hv]
    · simp [tags,Set.preimage,hu]
    · simp [tags,Set.preimage,hu]
  change (((Latent.oneDraw p).prod (Latent.oneDraw p)) _).toReal = _
  rw [eq,Measure.prod_sum]
  simp only [Measure.sum_apply _ hm,tsum_fintype,l,Measure.prod_smul_left,Measure.prod_smul_right,
    Measure.smul_apply,smul_eq_mul,fibre,Fintype.sum_prod_type]
  simp [ite_and,mul_ite,ENNReal.toReal_mul,measureReal_def,c,mul_assoc,mul_left_comm]

/-- Under two genuinely tagged fresh observations, accepting the particular
ordered label pair contributes exactly its prior pair mass times acceptance. -/
theorem taggedAcceptance (M : Mask m H) (Q : Rotation d) (h : (r+r)+m ≤ d)
    (p : Parameters k d) (i j : Fin k) :
    ((Latent.oneDraw p).prod (Latent.oneDraw p)).real
      {z | z.1.1=i ∧ z.2.1=j ∧ M.screen Q h (z.1.2,z.2.2)=true} =
    (p.weight i:ℝ)*(p.weight j:ℝ)*M.acceptance Q h p i j :=
  tagsMass p i j _ ((M.screenMeasurable Q h) (measurableSet_singleton true))


def activeIndex (s : Fin H → ℝ) (b C e : ℝ) := {f : Fin H // s f ≤ b*(1-Screen.activeSlack C*e)}
instance (s : Fin H → ℝ) (b C e : ℝ) : Fintype (activeIndex s b C e) := inferInstanceAs
  (Fintype {f : Fin H // s f ≤ b*(1-Screen.activeSlack C*e)})

/-- Applying the activation rule to the entire finite saved history. -/
def fromSaved (c : Fin H → Point m) (s : Fin H → ℝ) (b C e : ℝ) :
    Mask m (Fintype.card (activeIndex s b C e)) :=
  let idx := (Fintype.equivFin (activeIndex s b C e)).symm
  ⟨fun i => c (idx i).val, fun i => s (idx i).val,b,C,e⟩

/-- Coverage by all saved fits implies coverage after the observable activation test. -/
theorem goodFromSaved (c : Fin H → Point m) (s : Fin H → ℝ) {b C e : ℝ}
    (Q : Rotation d) (h : (r+r)+m ≤ d) (p : Parameters k d) (n : ℕ)
    (hQ : Q*Qᵀ=1) (hC : 0 ≤ C) (hb : 0 < b) (he : 0 < e) (he' : e ≤ 1/2)
    (small : C*e ≤ 1/4) (dim : Real.sqrt n ≤ 2*e*Real.sqrt m)
    (covered : ∀ i, (p.scale i : ℝ) < b*(1-Screen.lowerSlack C*e) →
      Screen.savedWitness (panel Q h (p.center i)) (p.scale i) C e n c s) :
    (fromSaved c s b C e).Good Q h p n := by
  refine ⟨hQ,hC,hb,he,he',small,dim,?_,?_⟩
  · intro f
    exact ((Fintype.equivFin (activeIndex s b C e)).symm f).property
  · intro i low
    obtain ⟨idx,err,pos⟩ := covered i low
    have active := Screen.smallScaleActive hC he.le hb.le err low.le
    let old : activeIndex s b C e := ⟨idx,active⟩
    refine ⟨Fintype.equivFin (activeIndex s b C e) old,?_,?_⟩
    · simpa [fromSaved,old] using err
    · simpa [fromSaved,old] using pos


section Families
variable {Ω : Type*} [MeasurableSpace Ω]

private theorem measurableRadius {c x : Ω → Point m}
    (hc : ∀ i, Measurable fun w => c w i) (hx : ∀ i, Measurable fun w => x w i) :
    Measurable (fun w => Screen.radius (c w) (x w)) := by
  apply Real.continuous_sqrt.measurable.comp
  exact Finset.measurable_sum _ (fun i _ => ((hx i).sub (hc i)).pow_const 2)

private theorem projectedCoordinate (Q : Ω → Rotation d) (h : (r+r)+m ≤ d)
    (hQ : ∀ i j, Measurable fun w => Q w i j) (z : Ω → Point d) (hz : Measurable z) (i : Fin m) :
    Measurable fun w => panel (Q w) h (z w) i := by
  let row := (Fin.natAdd (r+r) i).castLE h
  change Measurable fun w => ∑ l, Q w row l * z w l
  exact Finset.measurable_sum Finset.univ fun l _ => (hQ row l).mul ((measurable_pi_apply l).comp hz)

private theorem measurableBallRadius (M : Ω → Mask m H) (j : Fin H)
    (hs : Measurable fun w => (M w).s j) (hC : Measurable fun w => (M w).C) (he : Measurable fun w => (M w).e) :
    Measurable fun w => (M w).s j*Real.sqrt m*(1+Screen.radiusSlack (M w).C*(M w).e) :=
  (hs.mul_const _).mul (measurable_const.add ((measurable_const.mul (hC.add_const 1)).mul he))

private theorem measurablePairRadius (M : Ω → Mask m H)
    (hb : Measurable fun w => (M w).b) (he : Measurable fun w => (M w).e) :
    Measurable fun w => Real.sqrt 2*(M w).b*Real.sqrt m*(1+3*(M w).e) :=
  ((measurable_const.mul hb).mul_const _).mul (measurable_const.add (measurable_const.mul he))

private theorem passFamily (M : Ω → Mask m H) {x y : Ω → Point m}
    (hx : ∀ i, Measurable fun w => x w i) (hy : ∀ i, Measurable fun w => y w i)
    (hc : ∀ j i, Measurable fun w => (M w).c j i) (hs : ∀ j, Measurable fun w => (M w).s j)
    (hb : Measurable fun w => (M w).b) (hC : Measurable fun w => (M w).C) (he : Measurable fun w => (M w).e) :
    MeasurableSet {w | (x w,y w) ∈ (M w).passSet} := by
  let D (w : Ω) := Screen.deletionSet (M w).c
    (fun j => (M w).s j*Real.sqrt m*(1+Screen.radiusSlack (M w).C*(M w).e))
  have del {x : Ω → Point m} (mx : ∀ i, Measurable fun w => x w i) :
      MeasurableSet {w | x w ∈ D w} := by
    have eq : {w | x w ∈ D w} = ⋃ j : Fin H, {w | Screen.radius ((M w).c j) (x w) ≤
        (M w).s j*Real.sqrt m*(1+Screen.radiusSlack (M w).C*(M w).e)} := by
      ext w; simp [D,Screen.deletionSet]
    rw [eq]; apply MeasurableSet.iUnion; intro j
    apply measurableSet_le (measurableRadius (hc j) mx)
    exact measurableBallRadius M j (hs j) hC he
  have cmp : MeasurableSet {w | Screen.radius 0 (x w-y w) ≤
      Real.sqrt 2*(M w).b*Real.sqrt m*(1+3*(M w).e)} :=
    measurableSet_le (measurableRadius (fun _ => measurable_const) (fun i => (hx i).sub (hy i)))
      (measurablePairRadius M hb he)
  exact (del hx).compl.inter ((del hy).compl.inter cmp)

/-- Joint measurability of the raw Boolean screen when the rotation, active
centers, active scales and phase parameters are functions of the observed past. -/
theorem screenFamilyMeasurable (M : Ω → Mask m H) (Q : Ω → Rotation d) (h : (r+r)+m ≤ d)
    (hQ : ∀ i j, Measurable fun w => Q w i j)
    (hc : ∀ j i, Measurable fun w => (M w).c j i) (hs : ∀ j, Measurable fun w => (M w).s j)
    (hb : Measurable fun w => (M w).b) (hC : Measurable fun w => (M w).C) (he : Measurable fun w => (M w).e) :
    Measurable (Function.uncurry (fun w => (M w).screen (Q w) h)) := by
  classical
  let W := Ω × (Point d × Point d)
  have projected := projectedCoordinate (fun w : W => Q w.1) h (fun i j => (hQ i j).comp measurable_fst)
  have mp := passFamily (fun w : W => M w.1)
    (projected _ (measurable_fst.comp measurable_snd)) (projected _ (measurable_snd.comp measurable_snd))
    (fun j i => (hc j i).comp measurable_fst) (fun j => (hs j).comp measurable_fst)
    (hb.comp measurable_fst) (hC.comp measurable_fst) (he.comp measurable_fst)
  exact Measurable.ite mp measurable_const measurable_const

/-- Membership of a fixed label in the target scale interval is a Borel event
in any measurable previous history. -/
theorem targetFamilyMeasurable (M : Ω → Mask m H) (p : Parameters k d)
    (hb : Measurable fun w => (M w).b) (he : Measurable fun w => (M w).e) (i : Fin k) :
    MeasurableSet {w | (M w).target p i} :=
  (measurableSet_le hb measurable_const).inter (measurableSet_le measurable_const
    (hb.mul (measurable_const.add he)))

private theorem delFromSaved (M : Mask m H) (x : Point m) :
    let A := fromSaved M.c M.s M.b M.C M.e
    x ∈ Screen.deletionSet A.c (fun j => A.s j*Real.sqrt m*(1+Screen.radiusSlack A.C*A.e)) ↔
    ∃ j, M.s j ≤ M.b*(1-Screen.activeSlack M.C*M.e) ∧
      Screen.radius (M.c j) x ≤ M.s j*Real.sqrt m*(1+Screen.radiusSlack M.C*M.e) := by
  dsimp only
  let I := activeIndex M.s M.b M.C M.e
  let e := Fintype.equivFin I
  rw [Screen.deletionSet,mem_iUnion]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨(e.symm j).val,(e.symm j).property,hj⟩
  · rintro ⟨j,ac,fit⟩
    let z : I := ⟨j,ac⟩
    refine ⟨e z,?_⟩
    simpa [fromSaved,e,z,I] using fit

/-- The joint screen is measurable even when the number of active entries
in the saved list changes with the observations. -/
theorem fromSavedScreenFamilyMeasurable (M : Ω → Mask m H) (Q : Ω → Rotation d) (h : (r+r)+m ≤ d)
    (hQ : ∀ i j, Measurable fun w => Q w i j)
    (hc : ∀ j i, Measurable fun w => (M w).c j i) (hs : ∀ j, Measurable fun w => (M w).s j)
    (hb : Measurable fun w => (M w).b) (hC : Measurable fun w => (M w).C) (he : Measurable fun w => (M w).e) :
    Measurable (Function.uncurry (fun w =>
      (fromSaved (M w).c (M w).s (M w).b (M w).C (M w).e).screen (Q w) h)) := by
  classical
  let W := Ω × (Point d × Point d)
  let A (w : W) := fromSaved (M w.1).c (M w.1).s (M w.1).b (M w.1).C (M w.1).e
  let rad (w : W) (j : Fin H) := (M w.1).s j*Real.sqrt m*(1+Screen.radiusSlack (M w.1).C*(M w.1).e)
  let active (w : W) (j : Fin H) := (M w.1).s j ≤ (M w.1).b*(1-Screen.activeSlack (M w.1).C*(M w.1).e)
  have pcoord := projectedCoordinate (fun w : W => Q w.1) h (fun i j => (hQ i j).comp measurable_fst)
  have del (z : W → Point d) (hz : Measurable z) :
      MeasurableSet {w : W | panel (Q w.1) h (z w) ∈ Screen.deletionSet (A w).c
        (fun j => (A w).s j*Real.sqrt m*(1+Screen.radiusSlack (A w).C*(A w).e))} := by
    have eq : {w : W | panel (Q w.1) h (z w) ∈ Screen.deletionSet (A w).c
        (fun j => (A w).s j*Real.sqrt m*(1+Screen.radiusSlack (A w).C*(A w).e))} =
        ⋃ j : Fin H, {w : W | active w j ∧ Screen.radius ((M w.1).c j) (panel (Q w.1) h (z w)) ≤ rad w j} := by
      ext w
      simpa only [mem_iUnion,mem_setOf_eq] using delFromSaved (M w.1) (panel (Q w.1) h (z w))
    rw [eq]; apply MeasurableSet.iUnion; intro j
    have act : MeasurableSet {w : W | active w j} := by
      exact measurableSet_le ((hs j).comp measurable_fst) ((hb.comp measurable_fst).mul
        (measurable_const.sub (((measurable_const.mul ((hC.comp measurable_fst).add_const 1)).add_const 1).mul
          (he.comp measurable_fst))))
    apply act.inter
    apply measurableSet_le (f:=fun w : W => Screen.radius ((M w.1).c j) (panel (Q w.1) h (z w))) (g:=fun w => rad w j)
    · exact measurableRadius (fun i => (hc j i).comp measurable_fst) (pcoord z hz)
    · exact measurableBallRadius (fun w : W => M w.1) j ((hs j).comp measurable_fst)
        (hC.comp measurable_fst) (he.comp measurable_fst)
  have pair : MeasurableSet {w : W | Screen.radius 0
      (panel (Q w.1) h w.2.1-panel (Q w.1) h w.2.2) ≤
      Real.sqrt 2*(M w.1).b*Real.sqrt m*(1+3*(M w.1).e)} := by
    apply measurableSet_le
    · exact measurableRadius (fun _ => measurable_const) (fun i =>
        (pcoord _ (measurable_fst.comp measurable_snd) i).sub (pcoord _ (measurable_snd.comp measurable_snd) i))
    · exact measurablePairRadius (fun w : W => M w.1) (hb.comp measurable_fst) (he.comp measurable_fst)
  have pass := (del _ (measurable_fst.comp measurable_snd)).compl.inter
    ((del _ (measurable_snd.comp measurable_snd)).compl.inter pair)
  exact Measurable.ite pass measurable_const measurable_const

end Families
end Mask
end SeparatedGMM.PhysicalMask
