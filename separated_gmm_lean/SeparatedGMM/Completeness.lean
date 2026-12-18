import SeparatedGMM.Density
import SeparatedGMM.Hermite

/-! Completeness of all product Hermite polynomials for the finite-dimensional standard
Gaussian. The orthogonality criterion is stated for actual square-integrable real functions. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Polynomial
open scoped ENNReal BigOperators
namespace SeparatedGMM.Completeness
open Hermite
variable {d : ℕ}

abbrev γ (d : ℕ) := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
def H (α : Fin d → ℕ) (x : Point d) : ℝ := ∏ i, (realHermite (α i)).eval (x i)
abbrev spanH (d : ℕ) := Submodule.span ℝ (Set.range (H (d := d)))

private theorem raiseEval (n : ℕ) (x : ℝ) : x * (realHermite n).eval x =
    (realHermite (n+1)).eval x + n * (realHermite (n-1)).eval x := by
  rw [realHermite_succ, eval_sub, eval_mul, eval_X]
  cases n with
  | zero => simp [realHermite]
  | succ n => rw [realHermite_lower]; simp

private theorem hUpdate (α : Fin d → ℕ) (i : Fin d) (j : ℕ) (x : Point d) :
    H (Function.update α i j) x = (realHermite j).eval (x i) *
      ∏ l ∈ Finset.univ.erase i, (realHermite (α l)).eval (x l) := by
  unfold H
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl (fun l hl => by rw [Function.update_of_ne (Finset.mem_erase.mp hl).1])

private theorem coordH (i : Fin d) (α : Fin d → ℕ) :
    (fun x => x i * H α x) ∈ spanH d := by
  let up := Function.update α i (α i+1)
  let down := Function.update α i (α i-1)
  have mem (a : Fin d → ℕ) : H a ∈ spanH d := Submodule.subset_span ⟨a,rfl⟩
  have eq : (fun x => x i * H α x) = H up + (α i : ℝ) • H down := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, up, down, hUpdate]
    unfold H
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc, raiseEval]; ring
  rw [eq]
  exact (spanH d).add_mem (mem up) ((spanH d).smul_mem _ (mem down))

private theorem coordSpan (i : Fin d) (g : Point d → ℝ) (hg : g ∈ spanH d) :
    (fun x => x i * g x) ∈ spanH d := by
  induction hg using Submodule.span_induction with
  | mem g h => obtain ⟨a,rfl⟩ := h; exact coordH i a
  | zero => simpa only [Pi.zero_apply, mul_zero] using (spanH d).zero_mem
  | add f g _ _ hf hg =>
    convert (spanH d).add_mem hf hg using 1; ext x; simp [mul_add]
  | smul r f _ hf =>
    convert (spanH d).smul_mem r hf using 1; ext x; simp [mul_left_comm]

private def coeffs (L : StrongDual ℝ (Point d)) (i : Fin d) : ℝ :=
  (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin d => ℝ) i)) 1

private theorem asSum (L : StrongDual ℝ (Point d)) (x : Point d) :
    L x = ∑ i, coeffs L i * x i := by
  rw [← L.sum_comp_single]
  apply Finset.sum_congr rfl
  intro i _
  have e := (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin d => ℝ) i)).map_smul (x i) (1:ℝ)
  simpa only [coeffs, smul_eq_mul, mul_one, mul_comm (x i), one_mul] using e

private theorem powerSpan (L : StrongDual ℝ (Point d)) (n : ℕ) :
    (fun x => L x ^ n) ∈ spanH d := by
  induction n with
  | zero =>
    have one : H (fun _ : Fin d => 0) = fun _ => 1 := by ext x; simp [H, realHermite]
    simpa only [pow_zero, ← one] using (Submodule.subset_span (R := ℝ)
      (s := Set.range (H (d := d))) (Set.mem_range_self (fun _ => 0)))
  | succ n ih =>
    have e : (fun x => L x ^ (n+1)) = ∑ i, coeffs L i • (fun x => x i * L x ^ n) := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
      conv_lhs => rhs; rw [asSum L x]
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [e]; apply (spanH d).sum_mem
    intro i _; exact (spanH d).smul_mem _ (coordSpan i _ ih)

theorem hMemLp (a : Fin d → ℕ) : MemLp (H a) 2 (γ d) := by
  have meas : AEStronglyMeasurable (H a) (γ d) := (continuous_finset_prod _ (fun i _ => (realHermite (a i)).continuous.comp (continuous_apply i))).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq meas).2
  have hi (i : Fin d) : Integrable (fun t => ((realHermite (a i)).eval t)^2)
      (gaussianReal 0 1) := by
    exact (integrableGaussianPolynomial ((realHermite (a i))^2)).congr (ae_of_all _ fun _ => Polynomial.eval_pow _)
  simpa [H, Finset.prod_pow] using Integrable.fintype_prod hi

private theorem annihilatesSpan (f : Point d → ℝ) (hf : MemLp f 2 (γ d))
    (h : ∀ a, ∫ x, f x * H a x ∂γ d = 0)
    (g : Point d → ℝ) (hg : g ∈ spanH d) :
    Integrable (f*g) (γ d) ∧ (∫ x, f x*g x ∂γ d) = 0 := by
  induction hg using Submodule.span_induction with
  | mem g hx => obtain ⟨a,rfl⟩ := hx; exact ⟨hf.integrable_mul (hMemLp a), h a⟩
  | zero => exact ⟨by rw [mul_zero]; exact integrable_zero _ _ _, by simp⟩
  | add a b _ _ ha hb =>
    constructor
    · simpa [mul_add] using ha.1.add hb.1
    · simp only [Pi.add_apply, mul_add]
      calc
        _ = (∫ x, f x*a x ∂γ d) + (∫ x, f x*b x ∂γ d) := integral_add ha.1 hb.1
        _ = 0 := by rw [ha.2, hb.2, add_zero]
  | smul r g _ hg =>
    have eq : f * (r • g) = r • (f*g) := by ext x; simp [mul_left_comm]
    constructor
    · rw [eq]; exact hg.1.smul r
    · change (∫ x, (f * (r • g)) x ∂γ d) = 0
      rw [eq]; simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, integral_const_mul, hg.2, mul_zero]

private theorem expLinear (L : StrongDual ℝ (Point d)) (b : ℝ) :
    Integrable (fun x => Real.exp (b * L x)) (γ d) := by
  have P := Pilot.directionMGF (fun _ : Fin d => 0) (coeffs L) 1 b
  have pos : 0 < mgf (Pilot.linearNoise (fun _ : Fin d => 0) (coeffs L)) (γ d) b := by
    rw [show γ d = Pilot.sphere (fun _ : Fin d => 0) 1 from rfl,P]; positivity
  have id : Pilot.linearNoise (fun _ : Fin d => 0) (coeffs L) = (L : Point d → ℝ) := by
    funext x; simp [Pilot.linearNoise, asSum L x]
  rw [id] at pos
  exact mgf_pos_iff.1 pos

private theorem expAbsMemLp (L : StrongDual ℝ (Point d)) :
    MemLp (fun x => Real.exp |L x|) 2 (γ d) := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  apply ((expLinear L 2).add (expLinear L (-2))).mono' (by fun_prop)
  filter_upwards with x
  have v := Real.exp_abs_le (2*L x)
  simpa [← Real.exp_nat_mul, abs_mul] using v

/-- Orthogonality to all product Hermites forces any real Gaussian L² function to vanish. -/
theorem gaussianHermitesTotal (f : Point d → ℝ) (hf : MemLp f 2 (γ d))
    (h : ∀ a, (∫ x, f x * H a x ∂γ d) = 0) : ∀ᵐ x ∂γ d, f x = 0 := by
  apply Density.ae_zero_of_fourier (γ d) f (hf.integrable (by norm_num))
  intro L
  apply Density.fourierZeroOfMoments _ _ _ hf.1 (by fun_prop)
  · simpa [Real.norm_eq_abs] using hf.norm.integrable_mul (expAbsMemLp L)
  · intro n; exact (annihilatesSpan f hf h _ (powerSpan L n)).2

end SeparatedGMM.Completeness
