import SeparatedGMM.PhysicalEdge
import SeparatedGMM.HistoryPanels

/-! Joint measurability of the actual finite-grid decision in an adaptive
history and a fresh pair, including variation of its trained projections. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SeparatedGMM.PhysicalEdge
open Capture
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A finite-dimensional trained projection acts measurably as soon as each
column in the fixed ambient basis is measurable in the preceding history. -/
theorem projectionFamily {r n : ℕ} (K : Ω → Submodule ℂ (TensorSpace r n))
    (column : ∀ j, Measurable (fun ω => (K ω).starProjection (EuclideanSpace.basisFun (Fin n → Fin r) ℂ j)))
    (x : Ω → TensorSpace r n) (mx : Measurable x) : Measurable (fun ω => (K ω).starProjection (x ω)) := by
  let b := EuclideanSpace.basisFun (Fin n → Fin r) ℂ
  have rep (ω : Ω) : (K ω).starProjection (x ω) = ∑ j, b.repr (x ω) j • (K ω).starProjection (b j) := by
    conv_lhs => rw [←b.sum_repr (x ω)]
    simp only [map_sum,map_smul]
  simp_rw [rep]
  apply Finset.measurable_sum
  intro j _
  exact (((PiLp.continuous_apply 2 _ j).measurable.comp (b.repr.continuous.measurable.comp mx))).smul (column j)

theorem observedSignalFamily {d r m : ℕ} (Q : Ω → PhysicalSplit.Rotation d) (dim : (r+r)+m≤d)
    (mQ : ∀ i j, Measurable (fun ω => Q ω i j)) :
    Measurable (Function.uncurry (fun ω => observedSignal (Q ω) dim)) := by
  have one (f : Ω × (Point d × Point d) → Point d) (m : Measurable f) :
      Measurable (fun t => PhysicalSplit.signal (Q t.1) dim (f t)) := by
    apply (PhysicalSplit.mchart r).comp
    apply measurable_pi_lambda
    intro i
    unfold PhysicalSplit.rawSignal Matrix.mulVec dotProduct
    apply Finset.measurable_sum
    intro j _
    exact ((mQ _ _).comp measurable_fst).mul ((measurable_pi_apply j).comp m)
  exact (one _ (measurable_fst.comp measurable_snd)).sub (one _ (measurable_snd.comp measurable_snd))

theorem decisionFamily {d r n J : ℕ} (scr : Ω → EdgePanel.Test d)
    (maskMeas : Measurable (Function.uncurry scr)) (sig : Ω → Point d × Point d → V r)
    (signalMeas : Measurable (Function.uncurry sig)) (B : Ω → ℝ) (mB : Measurable B)
    (K : Ω → Fin J → Submodule ℂ (TensorSpace r n)) (S : Ω → Fin J → ℝ)
    (mS : ∀ i, Measurable (fun ω => S ω i))
    (cols : ∀ i j, Measurable (fun ω => (K ω i).starProjection (EuclideanSpace.basisFun (Fin n → Fin r) ℂ j))) :
    Measurable (Function.uncurry (fun ω => test (scr ω) (sig ω) (B ω) (K ω) (S ω))) := by
  let T := Function.uncurry (fun ω => test (scr ω) (sig ω) (B ω) (K ω) (S ω))
  have scores (i : Fin J) : Measurable (fun t : Ω × (Point d × Point d) =>
      score (K t.1 i) (S t.1 i) (sig t.1 t.2)) := by
    let x := fun t : Ω × (Point d × Point d) => tensorPower n (scale (S t.1 i) (sig t.1 t.2))
    have m : Measurable x := (ctensor n).measurable.comp
      ((Complex.continuous_ofReal.measurable.comp ((mS i).comp measurable_fst)).inv.smul signalMeas)
    exact (projectionFamily (fun t : Ω × (Point d × Point d) => K t.1 i)
      (fun j => (cols i j).comp measurable_fst) x m).norm.pow_const 2
  have yes : {t | T t = true} =
      (((Function.uncurry scr) ⁻¹' {true}) ∩ {t | ‖sig t.1 t.2‖ ≤ B t.1}) ∩
        ⋂ i, {t | score (K t.1 i) (S t.1 i) (sig t.1 t.2) < (1/4:ℝ)^n/4} := by
    ext t
    simp only [mem_setOf_eq,mem_inter_iff,mem_preimage,mem_singleton_iff,mem_iInter]
    exact EdgePanel.boundedTest_near (scr t.1) (fun z => ‖sig t.1 z‖) (B t.1)
      (fun i z => score (K t.1 i) (S t.1 i) (sig t.1 z)) ((1/4:ℝ)^n/4) t.2
  have pos : MeasurableSet {t | T t=true} := by
    rw [yes]
    exact ((maskMeas (measurableSet_singleton true)).inter
      (measurableSet_le signalMeas.norm (mB.comp measurable_fst))).inter
      (MeasurableSet.iInter (fun i => measurableSet_lt (scores i) measurable_const))
  apply measurable_to_countable'
  intro b
  cases b with
  | true => exact pos
  | false =>
    apply pos.compl.congr
    ext t
    change (¬ T t = true) ↔ T t = false
    cases T t <;> simp

/-- The concrete test family passed to a fresh panel. The previous history
contains the rotation, active mask, first dyadic scale, and trained spaces. -/
def family {d r m H J n : ℕ} (Q : Ω → PhysicalSplit.Rotation d) (h : (r+r)+m≤d)
    (M : Ω → PhysicalMask.Mask m H) (S₀ : Ω → ℝ) (K : Ω → Fin (J+1) → Submodule ℂ (TensorSpace r n)) :=
  fun ω => test ((M ω).screen (Q ω) h) (observedSignal (Q ω) h) (normCut (M ω).b d n) (K ω) (grid (S₀ ω))

theorem familyMeasurable {d r m H J n : ℕ} (Q : Ω → PhysicalSplit.Rotation d) (h : (r+r)+m≤d)
    (M : Ω → PhysicalMask.Mask m H) (S₀ : Ω → ℝ) (K : Ω → Fin (J+1) → Submodule ℂ (TensorSpace r n))
    (hq : ∀ i j, Measurable (fun ω => Q ω i j)) (hc : ∀ j i, Measurable fun ω => (M ω).c j i)
    (hs : ∀ j, Measurable fun ω => (M ω).s j) (hb : Measurable fun ω => (M ω).b)
    (hC : Measurable fun ω => (M ω).C) (he : Measurable fun ω => (M ω).e)
    (hS : Measurable S₀)
    (cols : ∀ i j, Measurable (fun ω => (K ω i).starProjection (EuclideanSpace.basisFun (Fin n → Fin r) ℂ j))) :
    Measurable (Function.uncurry (family Q h M S₀ K)) := by
  apply decisionFamily _ (PhysicalMask.Mask.screenFamilyMeasurable M Q h hq hc hs hb hC he)
    _ (observedSignalFamily Q h hq) _ _ _ _ _ cols
  · unfold normCut; fun_prop
  · intro i; unfold grid; fun_prop

/-- Selection of a family by a past-measurable number of saved records permits
variable-length histories. The resulting test still uses only the packet actually
selected on that history. -/
theorem countableFamily {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    {d : ℕ} (layout : Ω → ι) (ml : Measurable layout) (T : ι → Ω → EdgePanel.Test d)
    (mt : ∀ i, Measurable (Function.uncurry (T i))) :
    Measurable (Function.uncurry (fun w => T (layout w) w)) := by
  have m : Measurable (fun z : ι × (Ω × (Point d × Point d)) => T z.1 z.2.1 z.2.2) :=
    measurable_from_prod_countable_right mt
  exact m.comp ((ml.comp measurable_fst).prodMk measurable_id)

/-- All statistical inputs for a good trained history refer to true component
parameters, the active witness table and concrete compressed-tensor residuals.
The shape of the retained spaces is allowed to depend on the training history. -/
structure TrainedAt {k d r m H J n : ℕ} (p : Parameters k d) (Q : PhysicalSplit.Rotation d)
    (dim : (r+r)+m≤d) (mask : PhysicalMask.Mask m H) (S₀ : ℝ)
    (K : Fin (J+1) → Submodule ℂ (TensorSpace r n)) (w α riskBudget : ℝ) (M : ℕ) : Prop where
  good : mask.Good Q dim p n
  small : mask.e ≤ 1/32
  positive : 0 < S₀
  top : 32*mask.b*(Real.sqrt d+Real.sqrt n) ≤ S₀*2^J
  lowerGrid : ∀ i j, i≠j → mask.admissible p i j → S₀ ≤ ‖meanDiff p Q dim i j‖
  retained : ∀ i, Module.finrank ℂ (K i) ≤ M
  residual : ∀ i j, i≠j → mask.admissible p i j →
    w^2*α ≤ (p.weight i:ℝ)*p.weight j*mask.acceptance Q dim p i j →
    ∀ a : Fin (J+1), let u := scale (grid S₀ a) (meanDiff p Q dim i j)
    1 ≤ ‖u‖ → ‖u‖ ≤ 2 → ‖tensorPower n u-(K a).starProjection (tensorPower n u)‖^2 ≤
      (1/200:ℝ)^n*(‖u‖^2)^n
  numeric : risk H m J n M mask.e α (stdCap mask.b mask.e/S₀) ≤ riskBudget

/-- Integrating over the trained history gives the true shared-panel failure
bound. The fresh-pair probability is derived from the tensor residuals and
the observed screen, including the rare-tag branch. -/
theorem trainedPanel {k d r m H J n M N h : ℕ} (π : Measure Ω) [IsProbabilityMeasure π]
    (p : Parameters k d) (Q : Ω → PhysicalSplit.Rotation d) (dim : (r+r)+m≤d)
    (mask : Ω → PhysicalMask.Mask m H) (S₀ : Ω → ℝ) (K : Ω → Fin (J+1) → Submodule ℂ (TensorSpace r n))
    (hq : ∀ i j, Measurable (fun ω => Q ω i j)) (hc : ∀ j i, Measurable fun ω => (mask ω).c j i)
    (hs : ∀ j, Measurable fun ω => (mask ω).s j) (hb : Measurable fun ω => (mask ω).b)
    (hC : Measurable fun ω => (mask ω).C) (he : Measurable fun ω => (mask ω).e)
    (hS : Measurable S₀)
    (cols : ∀ i j, Measurable (fun ω => (K ω i).starProjection (EuclideanSpace.basisFun (Fin n → Fin r) ℂ j)))
    {w α a u ε δ riskBudget : ℝ} (hw : 0≤w) (hα : 0≤α) (hwt : ∀ i, w ≤ p.weight i)
    (hh : 0<h) (hd : d≤h) (ha : 0≤a) (hu : 0≤u) (sched : 4*(Real.log (N+1:ℝ)+u+1) ≤ a^2)
    (hp : 0<ε) (hε : ε≤1) (hr : 0≤riskBudget) (G : Set Ω) (mG : MeasurableSet G)
    (hg : π.real Gᶜ ≤ δ)
    (cert : ∀ ω ∈ G, TrainedAt p (Q ω) dim (mask ω) (S₀ ω) (K ω) w α riskBudget M) :
    (π.prod (Sampling.tape (Latent.oneDraw p) N)).real (HistoryPanels.failure p (family Q dim mask S₀ K)
      (fun ω => (mask ω).target p) N h a ε) ≤
      δ + ((N:ℝ)^2*riskBudget + k*Real.exp ((h:ℝ)-N*w/2) + (N+1:ℝ)*Real.exp (-u) +
        N*(2*Real.exp (-(d:ℝ)*ε^2/16))) := by
  apply HistoryPanels.trainedPanel π p _ _ (familyMeasurable Q dim mask S₀ K hq hc hs hb hC he hS cols)
    (PhysicalMask.Mask.targetFamilyMeasurable mask p hb he) N h w hwt hh hd ha hu sched hp hε hr G mG hg
  intro ω hω
  have c := cert ω hω
  exact (freshPair p (Q ω) dim (mask ω) c.good c.small (K ω) (fun i => Module.finrank ℂ (K ω i))
    (fun i => stdOrthonormalBasis ℂ (K ω i)) c.retained c.positive hw hα hwt c.top c.lowerGrid c.residual).trans c.numeric

/-- The observer can activate a varying subset of a saved table and still pass
a jointly measurable test family to the panel theorem. -/
theorem savedFamilyMeasurable {d r m H J n : ℕ} (Q : Ω → PhysicalSplit.Rotation d) (h : (r+r)+m≤d)
    (M : Ω → PhysicalMask.Mask m H) (S₀ : Ω → ℝ) (K : Ω → Fin (J+1) → Submodule ℂ (TensorSpace r n))
    (hq : ∀ i j, Measurable (fun ω => Q ω i j)) (hc : ∀ j i, Measurable fun ω => (M ω).c j i)
    (hs : ∀ j, Measurable fun ω => (M ω).s j) (hb : Measurable fun ω => (M ω).b)
    (hC : Measurable fun ω => (M ω).C) (he : Measurable fun ω => (M ω).e)
    (hS : Measurable S₀)
    (cols : ∀ i j, Measurable (fun ω => (K ω i).starProjection (EuclideanSpace.basisFun (Fin n → Fin r) ℂ j))) :
    Measurable (Function.uncurry (fun ω =>
      let t := M ω
      let active := PhysicalMask.Mask.fromSaved t.c t.s t.b t.C t.e
      test (active.screen (Q ω) h) (observedSignal (Q ω) h) (normCut t.b d n) (K ω) (grid (S₀ ω)))) := by
  apply decisionFamily _ (PhysicalMask.Mask.fromSavedScreenFamilyMeasurable M Q h hq hc hs hb hC he)
    _ (observedSignalFamily Q h hq) _ _ _ _ _ cols
  · unfold normCut; fun_prop
  · intro i; unfold grid; fun_prop

end SeparatedGMM.PhysicalEdge
