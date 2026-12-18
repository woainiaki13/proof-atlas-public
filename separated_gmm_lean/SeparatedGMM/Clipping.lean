import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Directional bias of radial clipping in the tensor training step. -/
noncomputable section
open MeasureTheory
namespace SeparatedGMM.Clipping
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def clip (R : ℝ) (x : E) := if ‖x‖ ≤ R then x else (R/‖x‖) • x

omit [CompleteSpace E] in
theorem clipNorm (R : ℝ) (hR : 0 ≤ R) (x : E) : ‖clip R x‖ = min ‖x‖ R := by
  unfold clip; split
  · rename_i h; rw [min_eq_left h]
  · rename_i h
    have hn : 0 < ‖x‖ := hR.trans_lt (lt_of_not_ge h)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hn.le), div_mul_cancel₀ _ hn.ne',
      min_eq_right (le_of_lt (lt_of_not_ge h))]

omit [CompleteSpace E] [IsProbabilityMeasure μ] in
private theorem measurableClip {X : Ω → E} (hx : AEStronglyMeasurable X μ) (R : ℝ) :
    AEStronglyMeasurable (fun x => clip R (X x)) μ := by
  let c := fun t : ℝ => if t ≤ R then 1 else R/t
  have hm : Measurable c := Measurable.ite measurableSet_Iic measurable_const (measurable_const.div measurable_id)
  have eq : (fun x => clip R (X x)) = fun x => c ‖X x‖ • X x := by
    funext x; simp [c,clip]
  rw [eq]
  exact (hm.comp_aemeasurable hx.norm.aemeasurable).aestronglyMeasurable.smul hx

omit [CompleteSpace E] in
private theorem weightedLoss (R : ℝ) (hR : 0 < R) (u x : E) :
    R * |inner ℝ u (x-clip R x)| ≤ |inner ℝ u x| * ‖x‖ := by
  unfold clip; split
  · simp [abs_nonneg, norm_nonneg, mul_nonneg]
  · rename_i h
    have hn := lt_of_not_ge h
    have hr : 0 ≤ R/‖x‖ := div_nonneg hR.le (norm_nonneg _)
    have hlo : R/‖x‖ ≤ 1 := (div_le_one (hR.trans hn)).2 hn.le
    rw [inner_sub_right, real_inner_smul_right, ← one_sub_mul, abs_mul,
      abs_of_nonneg (sub_nonneg.2 hlo)]
    calc R * ((1 - R/‖x‖)*|inner ℝ u x|) ≤ R * (1*|inner ℝ u x|) := by gcongr; linarith
    _ ≤ _ := by rw [one_mul,mul_comm]; gcongr

/-- If each unit-direction second moment is at most `V` and `E‖X‖² ≤ s² V`, the error
in the actual population mean is at most `s V / R`. In the paper `s = √(Mr)`. -/
theorem meanBias (X : Ω → E) (hX : MemLp X 2 μ) (R s V : ℝ) (hR : 0 < R) (hs : 0 < s)
    (hdir : ∀ u : E, ‖u‖ = 1 → (∫ x, (inner ℝ u (X x))^2 ∂μ) ≤ V)
    (htot : (∫ x, ‖X x‖^2 ∂μ) ≤ s^2*V) (hV : 0 ≤ V) :
    ‖(∫ x, X x ∂μ) - (∫ x, clip R (X x) ∂μ)‖ ≤ s*V/R := by
  let F := fun x => clip R (X x)
  have hxi := hX.integrable (by norm_num)
  have hf : Integrable F μ := hxi.norm.mono' (measurableClip hX.1 R)
    (ae_of_all _ (fun x => by simp [F,clipNorm, hR.le]))
  let e := (∫ x, X x ∂μ) - (∫ x, F x ∂μ)
  change ‖e‖ ≤ _
  by_cases he : ‖e‖ = 0
  · rw [he]; positivity
  let u := ‖e‖⁻¹ • e
  have hu : ‖u‖=1 := by simp [u,norm_smul,he]
  have hue : inner ℝ u e = ‖e‖ := by simp [u,real_inner_smul_left,real_inner_self_eq_norm_sq,he,pow_two]
  let err := fun x => inner ℝ u (X x - F x)
  have hi : Integrable err μ := (hxi.sub hf).const_inner u
  have ei : ∫ x, err x ∂μ = ‖e‖ := by
    calc
      _ = inner ℝ u (∫ x, (X x - F x) ∂μ) := integral_inner (hxi.sub hf) u
      _ = _ := by rw [integral_sub hxi hf]; exact hue
  have hr : Integrable (fun x => (inner ℝ u (X x))^2) μ := (hX.const_inner (𝕜 := ℝ) u).integrable_sq
  have ht : Integrable (fun x => ‖X x‖^2) μ := hX.norm.integrable_sq
  have calcB : (2*s*R) * (∫ x, err x ∂μ) ≤ s^2 * (∫ x, (inner ℝ u (X x))^2 ∂μ) + ∫ x, ‖X x‖^2 ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hr.const_mul _) ht]
    apply integral_mono (hi.const_mul _) ((hr.const_mul _).add ht)
    intro x
    have bound := weightedLoss R hR u (X x)
    have aux := mul_le_mul_of_nonneg_left (le_abs_self (err x)) hR.le
    have b' : R*err x ≤ |inner ℝ u (X x)| * ‖X x‖ := aux.trans bound
    have H := mul_le_mul_of_nonneg_left b' (show 0 ≤ 2*s by positivity)
    change 2*s*R*err x ≤ s^2*(inner ℝ u (X x))^2+‖X x‖^2
    have hsabs : s^2 * |inner ℝ u (X x)|^2 = s^2 * (inner ℝ u (X x))^2 := by rw [sq_abs]
    nlinarith only [H, hsabs, sq_nonneg (s * |inner ℝ u (X x)| - ‖X x‖),sq_abs (inner ℝ u (X x)),
      congrArg (fun y : ℝ => s^2 * y) (sq_abs (inner ℝ u (X x)))]
  rw [ei] at calcB
  apply (le_div_iff₀ hR).2
  have hfinal := calcB.trans (add_le_add (mul_le_mul_of_nonneg_left (hdir u hu) (sq_nonneg s)) htot)
  by_contra! bad
  nlinarith only [hfinal,mul_pos hs (sub_pos.2 bad)]

end SeparatedGMM.Clipping
