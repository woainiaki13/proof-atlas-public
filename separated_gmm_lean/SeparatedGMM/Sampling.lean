import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The capped rejection step of the auxiliary-noise simulator on a genuine iid tape. -/
noncomputable section
open MeasureTheory
namespace SeparatedGMM.Sampling
variable {α : Type*} [MeasurableSpace α]

abbrev tape (μ : Measure α) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

def firstHit (A : Set α) [DecidablePred (· ∈ A)] (fallback : α) : (n : ℕ) → (Fin n → α) → α
  | 0, _ => fallback
  | n+1, x => if x 0 ∈ A then x 0 else firstHit A fallback n (fun i => x i.succ)

theorem measurableFirstHit (A : Set α) [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    (fallback : α) (n : ℕ) : Measurable (firstHit A fallback n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact Measurable.ite ((measurable_pi_apply 0) hA) (measurable_pi_apply 0)
      (ih.comp (measurable_pi_lambda _ (fun i => measurable_pi_apply i.succ)))

/-- Exact output probability, including all histories on which the cap is reached. -/
theorem firstHitLaw (μ : Measure α) [IsProbabilityMeasure μ] (A S : Set α)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ S)] (hA : MeasurableSet A) (hS : MeasurableSet S)
    (fallback : α) (hpos : 0 < μ.real A) (n : ℕ) :
    (tape μ n).real (firstHit A fallback n ⁻¹' S) =
    (1-(1-μ.real A)^n)*(μ.real (A ∩ S)/μ.real A) + (1-μ.real A)^n*(if fallback ∈ S then 1 else 0) := by
  induction n with
  | zero => by_cases h : fallback ∈ S <;> simp [firstHit,h]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => α) 0
    let B := firstHit A fallback n ⁻¹' S
    let T := ((A ∩ S) ×ˢ (Set.univ : Set (Fin n → α))) ∪ (Aᶜ ×ˢ B)
    have tm : MeasurableSet T := ((hA.inter hS).prod MeasurableSet.univ).union
      (hA.compl.prod (measurableFirstHit A hA fallback n hS))
    have event : firstHit A fallback (n+1) ⁻¹' S = e ⁻¹' T := by
      ext x
      change (if x 0 ∈ A then x 0 else firstHit A fallback n (fun i => x i.succ)) ∈ S ↔ _
      simp only [T, Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true,
        Set.mem_inter_iff, Set.mem_compl_iff, e, MeasurableEquiv.piFinSuccAbove, B]
      by_cases hx : x 0 ∈ A <;> simp_all
      rfl
    have dis : Disjoint ((A ∩ S) ×ˢ (Set.univ : Set (Fin n → α))) (Aᶜ ×ˢ B) := by
      apply Set.disjoint_left.mpr
      intro x hx hy; exact hy.1 hx.1.1
    rw [event]
    have transfer := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).measure_preimage tm.nullMeasurableSet
    change ((tape μ (n+1)) (e ⁻¹' T)).toReal = _
    rw [transfer]
    change (μ.prod (tape μ n)).real T = _
    rw [show T = _ from rfl, measureReal_union dis (hA.compl.prod (measurableFirstHit A hA fallback n hS)),
      measureReal_prod_prod, measureReal_prod_prod, measureReal_univ_eq_one, measureReal_compl hA]
    dsimp only [B]
    rw [ih, pow_succ, measureReal_univ_eq_one]
    field_simp; ring

/-- Uniform event discrepancy from the ideal conditional draw is at most the probability
of exhausting the cap. The fallback may lie in or outside the event. -/
theorem firstHitError (μ : Measure α) [IsProbabilityMeasure μ] (A S : Set α)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ S)] (hA : MeasurableSet A) (hS : MeasurableSet S)
    (fallback : α) (hpos : 0 < μ.real A) (n : ℕ) :
    |(tape μ n).real (firstHit A fallback n ⁻¹' S) - μ.real (A ∩ S)/μ.real A| ≤ (1-μ.real A)^n := by
  let c := μ.real (A ∩ S)/μ.real A
  have hc : 0 ≤ c := div_nonneg measureReal_nonneg hpos.le
  have hc' : c ≤ 1 := (div_le_one hpos).2 (measureReal_mono Set.inter_subset_left)
  have hq : 0 ≤ (1 - μ.real A)^n := pow_nonneg (sub_nonneg.2 (by
    simpa using (measureReal_mono (μ := μ) (Set.subset_univ A)))) _
  rw [firstHitLaw μ A S hA hS fallback hpos n]
  change |(1- (1-μ.real A)^n)*c + (1-μ.real A)^n*(if fallback ∈ S then 1 else 0)-c| ≤ _
  rw [show (1-(1-μ.real A)^n)*c + (1-μ.real A)^n*(if fallback ∈ S then 1 else 0)-c =
      (1-μ.real A)^n*((if fallback ∈ S then 1 else 0)-c) by ring, abs_mul, abs_of_nonneg hq]
  apply mul_le_of_le_one_right hq
  split <;> apply abs_le.mpr <;> constructor <;> linarith
end SeparatedGMM.Sampling
