import SeparatedGMM.Sampling
import Mathlib.MeasureTheory.Measure.Prod

/-! Event-wise total variation comparison for a Gaussian tape simulated with one shared
pilot and independent fresh raw draws. All measures in the tape are actual product laws. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SeparatedGMM.SimulatorTransfer
variable {X Y Z Θ : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace Θ]

/-- The event formulation of a one-sided total variation bound. On probabilities,
taking the complementary event gives the opposite inequality as well. -/
def EventBound (μ ν : Measure X) (ε : ℝ≥0∞) : Prop :=
  ∀ S, MeasurableSet S → μ S ≤ ν S + ε

theorem mapBound {μ ν : Measure X} {ε : ℝ≥0∞} (h : EventBound μ ν ε)
    (f : X → Y) (hf : Measurable f) : EventBound (μ.map f) (ν.map f) ε := by
  intro S hS
  simpa only [Measure.map_apply hf hS] using h (f ⁻¹' S) (hf hS)

theorem fixedLeft (μ : Measure X) (ν ν' : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] {ε : ℝ≥0∞} (h : EventBound ν ν' ε) :
    EventBound (μ.prod ν) (μ.prod ν') ε := by
  intro S hS
  rw [Measure.prod_apply hS,Measure.prod_apply hS]
  calc
    _ ≤ ∫⁻ x, ν' (Prod.mk x ⁻¹' S) + ε ∂μ :=
      lintegral_mono (fun x => h _ (measurable_prodMk_left hS))
    _ = _ := by rw [lintegral_add_right _ measurable_const]; simp

theorem fixedRight (μ μ' : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν] {ε : ℝ≥0∞} (h : EventBound μ μ' ε) :
    EventBound (μ.prod ν) (μ'.prod ν) ε := by
  intro S hS
  rw [Measure.prod_apply_symm hS,Measure.prod_apply_symm hS]
  calc
    _ ≤ ∫⁻ y, μ' ((fun x => (x,y)) ⁻¹' S) + ε ∂ν :=
      lintegral_mono (fun y => h _ (measurable_prodMk_right hS))
    _ = _ := by rw [lintegral_add_right _ measurable_const]; simp

theorem productBound {μ μ' : Measure X} {ν ν' : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] {ε η : ℝ≥0∞} (hμ : EventBound μ μ' ε) (hν : EventBound ν ν' η) :
    EventBound (μ.prod ν) (μ'.prod ν') (ε+η) := by
  intro S hS
  exact ((fixedLeft μ ν ν' hν S hS).trans (add_le_add_right (fixedRight μ μ' ν' hμ S hS) η)).trans_eq
    (add_assoc _ _ _)

/-- Tensorization costs at most one scalar error per simulated entry. -/
theorem iidBound {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ε : ℝ≥0∞} (h : EventBound μ ν ε) (n : ℕ) :
    EventBound (Sampling.tape μ n) (Sampling.tape ν n) (n • ε) := by
  induction n with
  | zero =>
    intro S hS
    rw [zero_smul,add_zero]
    have eq : Sampling.tape μ 0 = Sampling.tape ν 0 := by
      unfold Sampling.tape
      congr 1; funext i; exact Fin.elim0 i
    rw [eq]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0
    have p := productBound h ih
    intro S hS
    let A := e.symm ⁻¹' S
    have ha : MeasurableSet A := e.symm.measurable hS
    have eqA : e ⁻¹' A = S := by ext x; simp [A]
    have m₁ := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).measure_preimage ha.nullMeasurableSet
    have m₂ := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0).measure_preimage ha.nullMeasurableSet
    change (Sampling.tape μ (n+1)) (e ⁻¹' A) = _ at m₁
    change (Sampling.tape ν (n+1)) (e ⁻¹' A) = _ at m₂
    rw [eqA] at m₁ m₂
    rw [m₁,m₂,succ_nsmul,add_comm (n • ε) ε]
    exact p A ha

/-- An algorithm can use the shared random pilot. The bad-pilot mass is added
once, and every good pilot contributes at most n times its one-draw discrepancy. -/
theorem sharedPilot (π : Measure Θ) (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure π]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : Θ → X → Y)
    (hf : Measurable (Function.uncurry f)) (good : Set Θ) (hg : MeasurableSet good)
    {δ ε : ℝ≥0∞} (hbad : π goodᶜ ≤ δ)
    (h : ∀ θ ∈ good, EventBound (μ.map (f θ)) ν ε) (n : ℕ) :
    EventBound ((π.prod (Sampling.tape μ n)).map
      (fun t => fun i : Fin n => f t.1 (t.2 i))) (Sampling.tape ν n) (δ+n • ε) := by
  intro S hS
  let F := fun (t : Θ × (Fin n → X)) i => f t.1 (t.2 i)
  have mF : Measurable F := measurable_pi_lambda _ (fun i => hf.comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  rw [Measure.map_apply mF hS,Measure.prod_apply (mF hS)]
  let η := Sampling.tape ν n S+n • ε
  have fiber (θ : Θ) (hθ : θ ∈ good) :
      (Sampling.tape μ n) (Prod.mk θ ⁻¹' (F ⁻¹' S)) ≤ η := by
    have ff : Measurable (f θ) := hf.comp measurable_prodMk_left
    let m := μ.map (f θ)
    haveI : IsProbabilityMeasure m := Measure.isProbabilityMeasure_map ff.aemeasurable
    have mp : MeasurePreserving (f θ) μ m := ⟨ff,rfl⟩
    have pp := measurePreserving_pi (fun _ : Fin n => μ) (fun _ => m) (fun _ => mp)
    change (Sampling.tape μ n) ((fun (t : Fin n → X) i => f θ (t i)) ⁻¹' S) ≤ _
    exact (pp.measure_preimage hS.nullMeasurableSet).le.trans (iidBound (h θ hθ) n S hS)
  calc
    _ ≤ ∫⁻ θ, (goodᶜ.indicator (fun _ => (1 : ℝ≥0∞)) θ) + η ∂π := by
      apply lintegral_mono
      intro θ
      by_cases hθ : θ ∈ good
      · simpa [hθ,F] using fiber θ hθ
      · simp only [Set.mem_compl_iff,hθ,not_false_eq_true,Set.indicator_of_mem]
        exact (measure_mono (μ := Sampling.tape μ n) (Set.subset_univ _) |>.trans_eq measure_univ).trans (le_add_right le_rfl)
    _ = π goodᶜ + η := by rw [lintegral_add_right _ measurable_const,lintegral_indicator_const hg.compl]; simp
    _ ≤ δ + η := add_le_add_right hbad _
    _ = _ := by dsimp [η]; ac_rfl

end SeparatedGMM.SimulatorTransfer
