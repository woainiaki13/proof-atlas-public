import SeparatedGMM.ProbabilityBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Transfer from a stopped, labeled proof experiment to the success event for an unlabeled
register program. The stage bounds and the actual program producing the estimates are explicit
hypotheses in the transfer theorem. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SeparatedGMM.Recovery
open Parameters

/-- Promoting relative variance accuracy to relative standard-deviation accuracy loses no
factor, including for arbitrarily small positive absolute scales. -/
theorem scaleError {x y ε : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (h : |x^2-y^2| ≤ y^2*ε) : |x-y| ≤ y*ε := by
  rw [show x^2-y^2=(x-y)*(x+y) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ x+y)] at h
  have h' := mul_le_mul_of_nonneg_left (show y ≤ x+y by linarith) (abs_nonneg (x-y))
  by_contra! bad
  nlinarith only [h,h',mul_pos hy (sub_pos.2 bad)]

/-- A common permutation for all centered EM estimates survives the final conversion from
variance estimates to scale estimates. -/
theorem accurateOfSmallErrors {k d t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) (p q : Parameters k d)
    (τ : Equiv.Perm (Fin k)) (a : ℝ) (hat : a ≤ 1/((t:ℝ)*d))
    (hw : ∀ i, |(q.weight (τ i):ℝ)-p.weight i| ≤ (p.weight i:ℝ)*a)
    (hm : ∀ i, dist₂ (q.center (τ i)) (p.center i) ≤ (p.scale i:ℝ)*a)
    (hv : ∀ i, |(q.scale (τ i):ℝ)^2-(p.scale i:ℝ)^2| ≤ (p.scale i:ℝ)^2*a) :
    p.Accurate q t := by
  have pt : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0<t)
  have dd : (1:ℝ) ≤ d := by exact_mod_cast hd
  have at' : a ≤ 1/(t:ℝ) := hat.trans (one_div_le_one_div_of_le pt (by nlinarith only [mul_le_mul_of_nonneg_left dd pt.le]))
  refine ⟨τ,fun i => ⟨?_,?_,?_⟩⟩
  · simpa [div_eq_mul_inv] using (hw i).trans (mul_le_mul_of_nonneg_left at' (p.weight i).coe_nonneg)
  · simpa [div_eq_mul_inv] using (hm i).trans (mul_le_mul_of_nonneg_left at' (p.scale i).coe_nonneg)
  · have s := scaleError (q.scale (τ i)).coe_nonneg (show 0 < (p.scale i:ℝ) from p.positive i) (hv i)
    simpa [div_eq_mul_inv] using s.trans (mul_le_mul_of_nonneg_left hat (p.scale i).coe_nonneg)

/-- Probability accounting with two experiments. The simulation costs `1/100` in TV;
the coarse-center failure allowance is `4/100+13/100` under the Gaussian reference law.
Latent labels may live on the proof space `Ω`. The measured success event uses the actual
iid observations and independent fair bits seen by `program`. -/
theorem fromReferenceAndRefinement {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {k d s R t n : ℕ} (p : Parameters k d) (program : Machine.Program)
    (raw : Ω → History d n) (hr : MeasurePreserving raw μ (historyLaw p n))
    (coarse pilot refine : Set Ω) (refFail : ℝ)
    (hRef : refFail ≤ 4/100 + 13/100) (hTV : μ.real coarseᶜ ≤ refFail + 1/100)
    (hPilot : μ.real (coarse ∩ pilotᶜ) ≤ 6/100)
    (hRefine : μ.real ((coarse ∩ pilot) ∩ refineᶜ) ≤ 3/100)
    (m : MeasurableSet (good p program s R t n))
    (hOutput : ∀ x ∈ coarse ∩ pilot ∩ refine, ∃ q : Parameters k d,
      output program k d s R t n (raw x) = some q.words ∧ p.Accurate q t) :
    (2/3 : ℝ≥0∞) ≤ historyLaw p n (good p program s R t n) := by
  let event := good p program s R t n
  have inc : (raw ⁻¹' event)ᶜ ⊆ (coarseᶜ ∪ (coarse ∩ pilotᶜ)) ∪ ((coarse ∩ pilot) ∩ refineᶜ) := by
    intro x hfail
    by_cases hc : x ∈ coarse
    · by_cases hp : x ∈ pilot
      · right; exact ⟨⟨hc,hp⟩,fun hf => hfail (hOutput x ⟨⟨hc,hp⟩,hf⟩)⟩
      · exact Or.inl (Or.inr ⟨hc,hp⟩)
    · exact Or.inl (Or.inl hc)
  have b := (measureReal_mono (μ := μ) inc).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl))
  have total := measureReal_add_measureReal_compl (μ := μ) (hr.measurable m)
  rw [measureReal_univ_eq_one] at total
  have eq : μ.real (raw ⁻¹' event) = (historyLaw p n).real event := congrArg ENNReal.toReal (hr.measure_preimage m.nullMeasurableSet)
  change (2/3:ℝ≥0∞) ≤ historyLaw p n event
  apply (ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top _ _)).1
  change (2/3:ℝ≥0∞).toReal ≤ (historyLaw p n).real event
  rw [← eq]; norm_num only [ENNReal.toReal_div, ENNReal.toReal_ofNat]
  change μ.real (raw ⁻¹' event) + μ.real (raw ⁻¹' event)ᶜ = 1 at total
  linarith
end SeparatedGMM.Recovery
