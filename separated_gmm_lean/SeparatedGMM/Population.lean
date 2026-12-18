import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Converting the population moment estimates into an EM contraction

The manuscript derives the three input moment bounds in Appendix A by
differentiating responsibilities along a segment. This file treats the
resulting bounds as explicit hypotheses.
-/

namespace SeparatedGMM.Population

open MeasureTheory
open scoped ENNReal BigOperators

/-- Logarithm of the scale factor from the Gaussian power integral. Its
linear term cancels; the bound is dimension-free after multiplication by d
because the basin gives d*e² ≤ 1/4. -/
theorem renyi_scale_log {e : ℝ} (he : |e| ≤ 1/2) :
    (4/3) * Real.log (1 + e) - Real.log (1 + (4/3)*e) ≤ (16/3)*e^2 := by
  let z := (4/3)*e
  have hden : 1/3 ≤ 1 + z := by dsimp [z]; linarith [(abs_le.mp he).1]
  have hz : 0 < 1 + z := by linarith
  have hup := Real.log_le_sub_one_of_pos (show 0 < 1 + e by linarith [(abs_le.mp he).1])
  have hlo := Real.one_sub_inv_le_log_of_pos hz
  calc
    (4/3) * Real.log (1 + e) - Real.log (1 + (4/3)*e) ≤ z - (1 - (1+z)⁻¹) := by
      dsimp [z] at *
      linarith
    _ = z^2 / (1+z) := by field_simp; ring
    _ ≤ 3*z^2 := by
      apply (div_le_iff₀ hz).2
      nlinarith [mul_le_mul_of_nonneg_right hden (sq_nonneg z)]
    _ = _ := by dsimp [z]; ring

/-- The logarithm of the complete Gaussian 4/3 power integral from the
closed formula is at most 5/6 in every dimension. Here b₂ is the squared
displacement in units of the true scale. -/
theorem renyi_log_moment {d e b₂ : ℝ} (hd : 0 ≤ d) (he : |e| ≤ 1/2)
    (hde : d*e^2 ≤ 1/4) (hb : b₂ ≤ 1/4) :
    (d/2) * ((4/3)*Real.log (1+e) - Real.log (1+(4/3)*e)) +
      ((2/9)*b₂) / (1+(4/3)*e) ≤ 5/6 := by
  have hden : 1/3 ≤ 1 + (4/3)*e := by linarith [(abs_le.mp he).1]
  have hz : 0 < 1+(4/3)*e := by linarith
  have hshift : ((2/9)*b₂)/(1+(4/3)*e) ≤ 1/6 := by
    apply (div_le_iff₀ hz).2
    linarith
  nlinarith only [hshift, hde,
    mul_le_mul_of_nonneg_left (renyi_scale_log he) (show 0 ≤ d/2 by linarith)]

/-- The four powers in the change-of-measure Hölder inequality of Appendix A. -/
private theorem holder_four {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {a b c d : Ω → ℝ≥0∞} (ha : AEMeasurable a Q) (hb : AEMeasurable b Q)
    (hc : AEMeasurable c Q) (hd : AEMeasurable d Q) :
    (∫⁻ x, a x ^ (3/4 : ℝ) * b x ^ (1/16 : ℝ) * c x ^ (1/16 : ℝ) * d x ^ (1/8 : ℝ) ∂Q) ≤
      (∫⁻ x, a x ∂Q) ^ (3/4 : ℝ) * (∫⁻ x, b x ∂Q) ^ (1/16 : ℝ) *
      (∫⁻ x, c x ∂Q) ^ (1/16 : ℝ) * (∫⁻ x, d x ∂Q) ^ (1/8 : ℝ) := by
  let f : Fin 4 → Ω → ℝ≥0∞ := ![a,b,c,d]
  let p : Fin 4 → ℝ := ![3/4,1/16,1/16,1/8]
  have hm (j : Fin 4) : AEMeasurable (f j) Q := by fin_cases j <;> assumption
  have hp (j : Fin 4) : 0 ≤ p j := by fin_cases j <;> norm_num [p]
  have hs : ∑ i, p i = 1 := by norm_num [p, Fin.sum_univ_succ]
  have h := ENNReal.lintegral_prod_norm_pow_le (f := f) Finset.univ
    (fun i _ ↦ hm i) hs (fun i _ ↦ hp i)
  simpa [f, p, Fin.prod_univ_succ, mul_assoc] using h

/-- The responsibility factors can pay for two local moments and an
overlap. Here z equals either of the two weights; the lemma only needs
their product to be bounded by z. -/
private theorem split_weights {a b z : ℝ≥0∞} (ha : a ≤ 1) (hb : b ≤ 1)
    (hz : a*b ≤ z) :
    a*b ≤ a^(1/16:ℝ) * z^(1/16:ℝ) * ((a*b)^(1/2:ℝ))^(1/8:ℝ) := by
  rw [← ENNReal.rpow_mul]
  norm_num
  have hab : a*b ≤ a := by simpa using mul_le_mul_left' hb a
  have hab1 : a*b ≤ 1 := hab.trans ha
  calc
    a*b = (a*b)^(1:ℝ) := (ENNReal.rpow_one _).symm
    _ ≤ (a*b)^(3/16:ℝ) := ENNReal.rpow_le_rpow_of_exponent_ge hab1 (by norm_num)
    _ = (a*b)^(1/16:ℝ) * (a*b)^(1/16:ℝ) * (a*b)^(1/16:ℝ) := by
      rw [← ENNReal.rpow_add_of_nonneg (1/16) (1/16) (by norm_num) (by norm_num),
        ← ENNReal.rpow_add_of_nonneg (1/16+1/16) (1/16) (by norm_num) (by norm_num)]
      norm_num
    _ ≤ _ := by gcongr

/-- The actual integral bound behind the population derivative estimate.
All quantities are nonnegative: R is the density ratio, F and S are the
absolute target and score, and i,j,l are the responsibility functions.
The overlap integral uses the square root of i*j. -/
theorem overlap_holder {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {R F S i j l : Ω → ℝ≥0∞} (hR : AEMeasurable R Q)
    (hF : AEMeasurable F Q) (hS : AEMeasurable S Q)
    (hi : AEMeasurable i Q) (hj : AEMeasurable j Q) (hl : AEMeasurable l Q)
    (hi1 : ∀ x, i x ≤ 1) (hj1 : ∀ x, j x ≤ 1) (hlower : ∀ x, i x * j x ≤ l x) :
    (∫⁻ x, R x * (i x * j x) * F x * S x ∂Q) ≤
      (∫⁻ x, R x ^ (4/3 : ℝ) ∂Q) ^ (3/4 : ℝ) *
      (∫⁻ x, i x * F x ^ (16 : ℝ) ∂Q) ^ (1/16 : ℝ) *
      (∫⁻ x, l x * S x ^ (16 : ℝ) ∂Q) ^ (1/16 : ℝ) *
      (∫⁻ x, (i x * j x) ^ (1/2 : ℝ) ∂Q) ^ (1/8 : ℝ) := by
  apply le_trans _ (holder_four (hR.pow_const _) (hi.mul (hF.pow_const _))
    (hl.mul (hS.pow_const _)) ((hi.mul hj).pow_const _))
  apply lintegral_mono
  intro x
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/16),
    ← ENNReal.rpow_mul]
  norm_num
  have hsplit := split_weights (hi1 x) (hj1 x) (hlower x)
  rw [← ENNReal.rpow_mul] at hsplit
  norm_num at hsplit
  calc
    R x * (i x * j x) * F x * S x ≤
        R x * (i x ^ (1/16:ℝ) * l x ^ (1/16:ℝ) * (i x*j x)^(1/16:ℝ)) * F x * S x := by
          gcongr
    _ = _ := by ac_rfl

/-- The scalar weight, Euclidean mean and centered variance update, each in
the units of the true component. Here b is the true-center first moment,
c the normalized radial moment, and r the square root of dimension. -/
theorem moment_to_contraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : E} {D π a c r : ℝ} (hπ : 0 < π) (hD : 0 ≤ D) (hbasin : D ≤ 1 / 2)
    (hr : 1 ≤ r) (hweight : |a - π| ≤ π * D / 16) (hfirst : ‖b‖ ≤ π * D / 16)
    (hsecond : |c| ≤ π * D / 16) :
    0 < a ∧ |a - π| / π ≤ D / 4 ∧ ‖a⁻¹ • b‖ ≤ D / 4 ∧
      |c / a - ‖a⁻¹ • b‖ ^ 2 / r| ≤ D / 4 := by
  have hden : π / 2 ≤ a := by
    nlinarith [mul_le_mul_of_nonneg_left hbasin hπ.le, (abs_le.mp hweight).1]
  have ha : 0 < a := by linarith
  have hweight' : |a - π| / π ≤ D / 4 := by
    apply (div_le_iff₀ hπ).mpr
    nlinarith [mul_nonneg hπ.le hD]
  have hnorm : ‖a⁻¹ • b‖ = ‖b‖ / a := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), div_eq_mul_inv, mul_comm]
  have hmean : ‖a⁻¹ • b‖ ≤ D / 8 := by
    rw [hnorm]
    apply (div_le_iff₀ ha).mpr
    nlinarith [mul_le_mul_of_nonneg_right hden hD]
  have hrad : |c / a| ≤ D / 8 := by
    rw [abs_div, abs_of_pos ha]
    apply (div_le_iff₀ ha).mpr
    nlinarith [mul_le_mul_of_nonneg_right hden hD]
  have hsmall : ‖a⁻¹ • b‖ ≤ 1 := by linarith
  have hsq : ‖a⁻¹ • b‖ ^ 2 / r ≤ D / 8 := by
    apply (div_le_iff₀ (show 0 < r by linarith)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsmall (norm_nonneg (a⁻¹ • b)),
      mul_le_mul_of_nonneg_left hr hD]
  refine ⟨ha, hweight', by linarith, ?_⟩
  calc
    |c / a - ‖a⁻¹ • b‖ ^ 2 / r| ≤ |c / a| + |‖a⁻¹ • b‖ ^ 2 / r| := abs_sub _ _
    _ ≤ D / 4 := by
      rw [abs_of_nonneg (div_nonneg (sq_nonneg ‖a⁻¹ • b‖) (show 0 ≤ r by linarith))]
      linarith

end SeparatedGMM.Population
