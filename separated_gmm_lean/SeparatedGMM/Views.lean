import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Independent screening blocks and the Gaussian generating identity used in §5. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SeparatedGMM.Views

private theorem gaussian_exp (a : ℝ) (v : NNReal) :
    ∫ x, Real.exp (a*x) ∂gaussianReal 0 v = Real.exp (v * a^2/2) := by
  simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) a

/-- The moment generating function of the actual two views, with independent common signal
noise and injected noise. Here `t` and `v` are real-coordinate variances. -/
theorem twoViewMGF (t v : NNReal) (a b : ℝ) :
    ∫ z : ℝ × ℝ, Real.exp (a*(z.1+z.2) + b*(z.1-z.2))
      ∂(gaussianReal 0 t).prod (gaussianReal 0 v) =
    Real.exp (((t:ℝ) * (a+b)^2 + (v:ℝ) * (a-b)^2)/2) := by
  have split (z : ℝ × ℝ) : Real.exp (a*(z.1+z.2) + b*(z.1-z.2)) =
      Real.exp ((a+b)*z.1) * Real.exp ((a-b)*z.2) := by rw [← Real.exp_add]; congr 1; ring
  simp_rw [split]
  rw [integral_prod_mul (fun x => Real.exp ((a+b)*x)) (fun y => Real.exp ((a-b)*y)),
    gaussian_exp, gaussian_exp, ← Real.exp_add]
  congr 1; ring

/-- Standardization gives the exact generating function `exp(ρ a b)`, including `ρ = 0`.
No conditional moment expansion or polynomial completeness is assumed here. -/
theorem hermiteGenerating (t v : NNReal) (hpos : 0 < (t:ℝ)+(v:ℝ)) (a b : ℝ) :
    let h := Real.sqrt ((t:ℝ)+v)
    ∫ z : ℝ × ℝ, Real.exp ((a/h)*(z.1+z.2) - a^2/2) *
        Real.exp ((b/h)*(z.1-z.2) - b^2/2) ∂(gaussianReal 0 t).prod (gaussianReal 0 v) =
      Real.exp ((((t:ℝ)-v)/((t:ℝ)+v)) * a * b) := by
  dsimp only
  set h := Real.sqrt ((t:ℝ)+(v:ℝ))
  have hsq : h^2 = (t:ℝ)+v := Real.sq_sqrt hpos.le
  have hn : h ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have split (z : ℝ × ℝ) : Real.exp (a/h*(z.1+z.2) - a^2/2) *
      Real.exp (b/h*(z.1-z.2) - b^2/2) = Real.exp (-(a^2+b^2)/2) *
        Real.exp (a/h*(z.1+z.2) + b/h*(z.1-z.2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  simp_rw [split]
  rw [integral_const_mul, twoViewMGF, ← Real.exp_add]
  congr 1
  rw [← hsq]
  field_simp
  nlinarith [congrArg (fun x : ℝ => x * a^2) hsq,
    congrArg (fun x : ℝ => x * b^2) hsq]

/-- The screening block factors from any measurable signal event given its label pair. -/
theorem masked_event {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (signal : Measure X) (screen : Measure Y) [SFinite screen] (event : Set X) (mask : Set Y) :
    (signal.prod screen) (event ×ˢ mask) = signal event * screen mask := by
  exact Measure.prod_prod _ _

/-- All accepted panel atoms with small acceptance probability together have small raw mass. -/
theorem rare_accepted_mass {ι : Type*} [Fintype ι] (p pass : ι → ℝ) (δ : ℝ)
    (hp : ∀ i, 0 ≤ p i) (htot : ∑ i, p i ≤ 1) (hδ : 0 ≤ δ) :
    (∑ i, if pass i < δ then p i * pass i else 0) ≤ δ := by
  calc
    _ ≤ ∑ i, p i * δ := by
      apply Finset.sum_le_sum
      intro i _
      split
      · next h => exact mul_le_mul_of_nonneg_left h.le (hp i)
      · exact mul_nonneg (hp i) hδ
    _ = (∑ i, p i) * δ := (Finset.sum_mul ..).symm
    _ ≤ δ := by simpa using mul_le_mul_of_nonneg_right htot hδ

end SeparatedGMM.Views
