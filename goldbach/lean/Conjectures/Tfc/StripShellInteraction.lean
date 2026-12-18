import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory

private theorem shellSide (x y R : ℝ) (hx : 0 < x) (hy : x < y) (hr : y ≤ R) :
    1/R^2 + (x*y)^2/(3*R^6) ≤ Real.log ((x+y)/|x-y|)/(2*x*y) := by
  have hy' := hx.trans hy
  have hR := hy'.trans_le hr
  have h := Real.sum_range_le_log_div (div_nonneg hx.le hy'.le)
    (by rwa [div_lt_one hy']) 2
  norm_num [Finset.sum_range_succ] at h
  have he : (1 + x/y)/(1 - x/y) = (x+y)/|x-y| := by
    rw [abs_of_neg (sub_neg.mpr hy), neg_sub]
    have hne := sub_pos.mpr hy
    have hxy : 0 < 1-x/y := sub_pos.mpr ((div_lt_one hy').mpr hy)
    field_simp
    <;> ring
  rw [he] at h
  calc
    _ ≤ 1/y^2 + (x*y)^2/(3*y^6) := by gcongr
    _ = (x/y+(x/y)^3/3)/(x*y) := by field_simp
    _ ≤ (1/2*Real.log ((x+y)/|x-y|))/(x*y) := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by ring


theorem Conjectures.Tfc.StripShellInteraction : (by
    classical
    exact
    ∀ (R : ℝ) (μ : MeasureTheory.Measure (ℝ × ℝ)) (W : ℝ × ℝ → ℝ),
    0 < R →
    let K := fun z : ℝ × ℝ =>
      Real.log ((z.1 + z.2) / |z.1 - z.2|) / (2 * z.1 * z.2);
    (∀ᵐ z ∂μ, 0 ≤ W z ∧ (W z ≠ 0 → z.1 ∈ Set.Ioc 0 R ∧ z.2 ∈ Set.Ioc 0 R ∧ z.1 ≠ z.2)) →
    MeasureTheory.Integrable W μ →
    MeasureTheory.Integrable (fun z => W z * (z.1 * z.2)^2) μ →
    MeasureTheory.Integrable (fun z => K z * W z) μ →
    (∫ z, W z ∂μ) / R^2 + (∫ z, W z * (z.1 * z.2)^2 ∂μ) / (3 * R^6) ≤
      ∫ z, K z * W z ∂μ) := by
  intro R μ W hr K hpos hw hw' hk
  rw [← integral_div, ← integral_div, ← integral_add (hw.div_const _) (hw'.div_const _)]
  apply integral_mono_ae ((hw.div_const _).add (hw'.div_const _)) hk
  filter_upwards [hpos] with z hz
  by_cases h : W z = 0
  · simp [h]
  obtain ⟨⟨hx,hxr⟩,⟨hy,hyr⟩,hne⟩ := hz.2 h
  have hu : 1/R^2 + (z.1*z.2)^2/(3*R^6) ≤ K z := by
    unfold K
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact shellSide _ _ _ hx hlt hyr
    · rw [add_comm z.1 z.2, abs_sub_comm, mul_comm z.1 z.2,
        mul_assoc 2, mul_comm z.1 z.2, ← mul_assoc]
      exact shellSide _ _ _ hy hlt hxr
  change W z / R^2 + W z * (z.1 * z.2)^2 / (3 * R^6) ≤ K z * W z
  convert mul_le_mul_of_nonneg_right hu hz.1 using 1
  <;> ring
