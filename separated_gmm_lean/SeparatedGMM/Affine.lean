import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Deterministic part of the reference affine fit. The observed scatter separates into
within- and between-label scatter. Each rare label is controlled by its empirical weight. -/
noncomputable section
open scoped BigOperators
namespace SeparatedGMM.Affine
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem scatter {ι : Type*} [Fintype ι] (x : ι → ℝ) (u o : ℝ)
    (h : ∑ i, (x i-u) = 0) :
    ∑ i, (x i-o)^2 = ∑ i, (x i-u)^2 + Fintype.card ι * (u-o)^2 := by
  have e (i : ι) : (x i-o)^2 = (x i-u)^2 + (x i-u)*(2*(u-o)) + (u-o)^2 := by ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.sum_mul, h]; simp

theorem empiricalScatter {ι : Type*} [Fintype ι] (y : ι → E) (u o z : E)
    (hu : ∑ i, (y i-u) = 0) :
    ∑ i, (inner ℝ z (y i-o))^2 = ∑ i, (inner ℝ z (y i-u))^2 +
      Fintype.card ι*(inner ℝ z (u-o))^2 := by
  simp only [inner_sub_right]
  apply scatter
  simp_rw [← inner_sub_right, ← inner_sum, hu, inner_zero_right]

/-- The scalar population-within-scatter subtraction used after the power iteration. -/
theorem betweenResidual {R b c lam M W σ2 : ℝ} (hR : 1 ≤ R) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hσ : 0 ≤ σ2) (hc : c ≤ R^2*σ2) (hlam : lam ≤ c+(b+4*(b/100))*σ2)
    (hM : M ≤ (1+b/(R+1)^2)*lam) (hW : c-b*σ2 ≤ W) : M-W ≤ 5*b*σ2 := by
  have den : 0 < (R+1)^2 := by positivity
  have upper : b/(R+1)^2 * (c+(b+4*(b/100))*σ2) ≤ 2*b*σ2 := by
    have mid : c+(b+4*(b/100))*σ2 ≤ 2*(R+1)^2*σ2 := by
      have base : R^2+(b+4*(b/100)) ≤ 2*(R+1)^2 := by nlinarith [sq_nonneg R]
      nlinarith only [mul_le_mul_of_nonneg_right base hσ,hc]
    calc
      _ ≤ b/(R+1)^2 * (2*(R+1)^2*σ2) := mul_le_mul_of_nonneg_left mid (div_nonneg hb den.le)
      _ = _ := by field_simp
  have mult := mul_le_mul_of_nonneg_left hlam (show 0 ≤ 1+b/(R+1)^2 by positivity)
  linarith only [hM, hW, mult, upper, mul_nonneg hb hσ]

/-- A bound on the empirical between-label quadratic form on the orthogonal complement
of the fitted plane gives an individual residual bound at each empirical weight. -/
theorem groupResidual {ι : Type*} [Fintype ι] (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (w : ι → ℝ) (v : ι → E) (i : ι) (bound : ℝ) (hw : ∀ j, 0 ≤ w j)
    (hwi : 0 < w i)
    (h : ∀ z ∈ Kᗮ, (∑ j, w j * (inner ℝ z (v j))^2) ≤ bound*‖z‖^2) :
    ‖v i - K.starProjection (v i)‖ ≤ Real.sqrt (bound / w i) := by
  let z := v i-K.starProjection (v i)
  have hz := K.sub_starProjection_mem_orthogonal (v i)
  have ort := K.starProjection_inner_eq_zero (v i) _ (K.starProjection_apply_mem (v i))
  have ip : inner ℝ z (v i) = ‖z‖^2 := by
    have id := real_inner_self_eq_norm_sq z
    conv_lhs at id => rhs; change v i - K.starProjection (v i)
    rwa [inner_sub_right, ort, sub_zero] at id
  have individual := (Finset.single_le_sum (f := fun j => w j*(inner ℝ z (v j))^2)
    (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) (Finset.mem_univ i)).trans (h z hz)
  rw [ip] at individual
  change ‖z‖ ≤ _
  by_cases zero : ‖z‖=0
  · rw [zero]; exact Real.sqrt_nonneg _
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ hwi).2
  have pos : 0 < ‖z‖^2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg z) (Ne.symm zero))
  apply (mul_le_mul_iff_left₀ pos).mp
  nlinarith only [individual]

theorem projectedSeparation (K : Submodule ℝ E) [K.HasOrthogonalProjection] (x y : E) (r : ℝ)
    (hx : ‖x-K.starProjection x‖ ≤ r) (hy : ‖y-K.starProjection y‖ ≤ r) :
    ‖x-y‖-2*r ≤ ‖K.starProjection x-K.starProjection y‖ := by
  have all := norm_add_le ((x-K.starProjection x)-(y-K.starProjection y)) (K.starProjection x-K.starProjection y)
  have combined : ((x-K.starProjection x)-(y-K.starProjection y))+(K.starProjection x-K.starProjection y)=x-y := by abel
  rw [combined] at all
  linarith [norm_sub_le (x-K.starProjection x) (y-K.starProjection y)]
end SeparatedGMM.Affine
