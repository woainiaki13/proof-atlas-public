import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring

/-!
# Scalar Hermite moments and Hilbert-space extension

The first calculation uses the integration-by-parts identities of correlated
standard Gaussians. Its pairing takes two integer polynomials, one in each
variable. The final theorem extends a diagonal action from any orthonormal
Hilbert basis to arbitrary vectors in the space.
-/

namespace SeparatedGMM.Hermite

open Polynomial
open MeasureTheory ProbabilityTheory

/-- Gaussian integration by parts for every real polynomial under the
actual standard normal probability measure. -/
theorem standardGaussianStein (p : Polynomial ℝ) :
    (∫ x, x * p.eval x ∂gaussianReal 0 1) = ∫ x, p.derivative.eval x ∂gaussianReal 0 1 := by
  let g (x : ℝ) := Real.exp (-(1 / 2 : ℝ) * x ^ 2)
  have hint (q : Polynomial ℝ) : Integrable (fun x => q.eval x * g x) := by
    induction q using Polynomial.induction_on' with
    | add q r hq hr => simpa only [eval_add, add_mul] using hq.add hr
    | monomial n a =>
      have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (s := (n : ℝ))
        (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      simpa only [eval_monomial, mul_assoc, Real.rpow_natCast, g] using h.const_mul a
  have hd (x : ℝ) : HasDerivAt g (-x * g x) x := by
    have h := (((hasDerivAt_id x).pow 2).const_mul (-(1 / 2 : ℝ))).exp
    convert h using 1
    simp [g, id_eq]
    ring
  have hxd : Integrable (fun x => p.eval x * (-x * g x)) := by
    convert (hint (X * p)).neg using 1
    ext x
    simp [mul_comm, mul_assoc, mul_left_comm]
  have hi := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x => p.hasDerivAt x) hd hxd (hint p.derivative) (hint p)
  have hneg (x) : p.eval x * (-x * g x) = -(x * p.eval x * g x) := by ring
  simp_rw [hneg, integral_neg] at hi
  have hk := neg_inj.mp hi
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hpdf (x : ℝ) : gaussianPDFReal 0 1 x = C * g x := by
    simp [gaussianPDFReal, g, C, div_eq_mul_inv, mul_comm]
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0),
      integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  simp only [hpdf, smul_eq_mul]
  calc
    _ = ∫ x, C * (x * p.eval x * g x) := by congr 1; ext x; ring
    _ = C * ∫ x, x * p.eval x * g x := integral_const_mul ..
    _ = C * ∫ x, p.derivative.eval x * g x := by rw [hk]
    _ = ∫ x, C * (p.derivative.eval x * g x) := (integral_const_mul ..).symm
    _ = _ := by congr 1; ext x; ring

/-- The lowering relation for mathlib's probabilists' Hermite polynomials. -/
theorem derivative_hermite_succ (n : ℕ) :
    derivative (hermite (n + 1)) = (n + 1) • hermite n := by
  induction n with
  | zero => rw [hermite_one, derivative_X]; simp
  | succ n ih =>
    calc
      derivative (hermite (n + 1 + 1)) =
          hermite (n + 1) + X * derivative (hermite (n + 1)) -
            derivative (derivative (hermite (n + 1))) := by
        rw [hermite_succ (n + 1), map_sub, derivative_mul, derivative_X, one_mul]
      _ = hermite (n + 1) + (n + 1) • (X * hermite n - derivative (hermite n)) := by
        rw [ih, map_nsmul, smul_sub, mul_smul_comm]
        abel
      _ = _ := by
        rw [← hermite_succ]
        exact (add_comm ..).trans (succ_nsmul ..).symm

theorem integrableGaussianPolynomial (p : Polynomial ℝ) :
    Integrable (fun x => p.eval x) (gaussianReal 0 1) := by
  induction p using Polynomial.induction_on' with
  | add q r hq hr => simpa only [eval_add] using hq.add hr
  | monomial n a =>
    have h : Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) :=
      integrable_pow_of_mem_interior_integrableExpSet (by simp) n
    simpa only [eval_monomial] using h.const_mul a

/-- Standard normal integration, restricted to polynomials. -/
noncomputable def gaussianMoment : Polynomial ℝ →ₗ[ℝ] ℝ where
  toFun p := ∫ x, p.eval x ∂gaussianReal 0 1
  map_add' p q := by simp [integral_add, integrableGaussianPolynomial]
  map_smul' r p := by simp [smul_eq_C_mul, integral_const_mul, smul_eq_mul]

/-- Probabilists' Hermite polynomial with its coefficients cast to the reals. -/
noncomputable def realHermite (n : ℕ) : Polynomial ℝ := (hermite n).map (Int.castRingHom ℝ)

theorem realHermite_succ (n : ℕ) :
    realHermite (n + 1) = X * realHermite n - (realHermite n).derivative := by
  simp [realHermite]

theorem realHermite_lower (n : ℕ) : (realHermite (n + 1)).derivative =
    C ((n + 1 : ℕ) : ℝ) * realHermite n := by
  rw [realHermite, derivative_map, derivative_hermite_succ, nsmul_eq_mul]
  simp [realHermite]

/-- The scalar Gaussian averaging operator sends the actual Hermite
polynomial of order `n` to `ρ ^ n` times that polynomial. The Gaussian
integral and the measure in this result are explicit. -/
theorem gaussianHermiteEigenfunction (ρ b x : ℝ) (hunit : ρ ^ 2 + b ^ 2 = 1) (n : ℕ) :
    (∫ z, (realHermite n).eval (ρ * x + b * z) ∂gaussianReal 0 1) =
      ρ ^ n * (realHermite n).eval x := by
  let F := gaussianMoment
  let A : Polynomial ℝ := C (ρ * x) + C b * X
  have hc (r : ℝ) (p : Polynomial ℝ) : F (C r * p) = r * F p := by
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
  have hstein (p : Polynomial ℝ) : F (X * p) = F p.derivative := by
    simpa [F, gaussianMoment] using standardGaussianStein p
  have hderA : A.derivative = C b := by simp [A, derivative_mul]
  have hnext (j : ℕ) : F ((realHermite (j + 1)).comp A) =
      (ρ * x) * F ((realHermite j).comp A) +
        (b ^ 2 - 1) * F ((realHermite j).derivative.comp A) := by
    rw [realHermite_succ, sub_comp, mul_comp, X_comp, map_sub]
    nth_rw 1 [show A = C (ρ * x) + C b * X from rfl]
    rw [add_mul, map_add, mul_assoc, hc, hc, hstein, derivative_comp, hderA, hc]
    ring
  have h (j : ℕ) : F ((realHermite j).comp A) = ρ ^ j * (realHermite j).eval x := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero => simp [realHermite, F, gaussianMoment]
      | succ j =>
        rw [hnext, ih j (by omega)]
        cases j with
        | zero => simp [realHermite]
        | succ j =>
          rw [realHermite_lower, C_mul_comp, hc, ih j (by omega),
            realHermite_succ (j + 1), realHermite_lower, eval_sub, eval_mul, eval_X,
            eval_mul, eval_C, show b ^ 2 - 1 = -(ρ ^ 2) by linarith]
          simp only [pow_succ]
          ring
  simpa [F, gaussianMoment, eval_comp, A] using h n

/-- For a normalized polynomial moment pairing, the joint Stein identity
and the marginal Stein identity imply the scalar Hermite covariance
formula. `B p q` models the expectation of `p(X) q(Y)`. -/
theorem scalarMehlerOfStein (B : Polynomial ℤ →+ Polynomial ℤ →+ ℝ)
    (ρ : ℝ) (hone : B 1 1 = 1)
    (hx : ∀ p q, B (X * p) q = B (derivative p) q + ρ * B p (derivative q))
    (hy : ∀ q, B 1 (X * q) = B 1 (derivative q)) (n m : ℕ) :
    B (hermite n) (hermite m) = if n = m then ρ ^ n * (n.factorial : ℝ) else 0 := by
  have hraise (j : ℕ) (q : Polynomial ℤ) :
      B (hermite (j + 1)) q = ρ * B (hermite j) (derivative q) := by
    rw [hermite_succ, map_sub, AddMonoidHom.sub_apply, hx]
    ring
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simpa [hermite_zero] using hone
    | succ m =>
      rw [hermite_zero, map_one, hermite_succ m, map_sub, hy, sub_self, if_neg (by omega)]
  | succ n ih =>
    cases m with
    | zero =>
      rw [hraise, hermite_zero, map_one, derivative_one, map_zero, mul_zero, if_neg (by omega)]
    | succ m =>
      rw [hraise, derivative_hermite_succ, map_nsmul, nsmul_eq_mul, ih m]
      by_cases h : n = m
      · subst m
        simp [Nat.factorial_succ, pow_succ]
        ring
      · simp [h]

/-- The univariate standard-normal integral of two polynomials, both
represented over the integers as in the definition of `Polynomial.hermite`. -/
noncomputable def gaussianPolynomialPair : Polynomial ℤ →+ Polynomial ℤ →+ ℝ where
  toFun p := {
    toFun := fun q => gaussianMoment ((p * q).map (Int.castRingHom ℝ))
    map_zero' := by simp
    map_add' := by intro q r; simp [mul_add] }
  map_zero' := by ext q; simp
  map_add' := by intro p q; ext r; simp [add_mul]

/-- The actual unnormalized Hermite orthogonality integral. -/
theorem gaussianHermiteOrthogonality (n m : ℕ) :
    (∫ x, (realHermite n).eval x * (realHermite m).eval x ∂gaussianReal 0 1) =
      if n = m then (n.factorial : ℝ) else 0 := by
  let B := gaussianPolynomialPair
  have hs (p : Polynomial ℝ) : gaussianMoment (X * p) = gaussianMoment p.derivative := by
    simpa [gaussianMoment] using standardGaussianStein p
  have hB (p q : Polynomial ℤ) : B p q =
      gaussianMoment (p.map (Int.castRingHom ℝ) * q.map (Int.castRingHom ℝ)) := by
    simp [B, gaussianPolynomialPair]
  have h1 : B 1 1 = 1 := by simp [hB, gaussianMoment]
  have hx (p q) : B (X * p) q = B (derivative p) q + 1 * B p (derivative q) := by
    simp only [hB, Polynomial.map_mul, map_X, mul_assoc, one_mul, hs, derivative_mul,
      map_add, derivative_map]
  have hy (q) : B 1 (X * q) = B 1 (derivative q) := by simp [hB, hs]
  have h := scalarMehlerOfStein B 1 h1 hx hy n m
  simpa [hB, gaussianMoment, realHermite] using h

/-- The two-view moment of a genuinely correlated scalar Gaussian pair,
represented by `X, ρX + bZ` with independent standard normals. -/
theorem gaussianHermiteCrossMoment (ρ b : ℝ) (hunit : ρ ^ 2 + b ^ 2 = 1) (n m : ℕ) :
    (∫ x, (∫ z, (realHermite n).eval x * (realHermite m).eval (ρ * x + b * z)
      ∂gaussianReal 0 1) ∂gaussianReal 0 1) =
      if n = m then ρ ^ n * (n.factorial : ℝ) else 0 := by
  simp_rw [integral_const_mul, gaussianHermiteEigenfunction ρ b _ hunit]
  calc
    _ = ρ ^ m * ∫ x, (realHermite n).eval x * (realHermite m).eval x ∂gaussianReal 0 1 := by
      rw [← integral_const_mul]
      congr 1
      ext x
      ring
    _ = _ := by rw [gaussianHermiteOrthogonality]; split <;> simp_all

/-- Independent scalar innovations give the multiplier `ρ^(∑ i, α i)`
on a multivariate Hermite polynomial of any multi-degree. -/
theorem gaussianProductHermiteEigenfunction {ι : Type*} [Fintype ι] (α : ι → ℕ)
    (ρ b : ℝ) (hunit : ρ ^ 2 + b ^ 2 = 1) (x : ι → ℝ) :
    (∫ z, ∏ i, (realHermite (α i)).eval (ρ * x i + b * z i)
      ∂Measure.pi (fun _ : ι => gaussianReal 0 1)) =
      ρ ^ (∑ i, α i) * ∏ i, (realHermite (α i)).eval (x i) := by
  rw [integral_fintype_prod_eq_prod (fun i z => (realHermite (α i)).eval (ρ * x i + b * z))]
  simp only [gaussianHermiteEigenfunction ρ b _ hunit, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

/-- Pass a diagonal action on basis vectors to the mixed quadratic form of
arbitrary vectors by norm-convergent Hilbert expansion. For the Gaussian
application the two inputs are the Hermite Hilbert basis in Gaussian L²
and the conditional-expectation operator with the stated eigenvalues. -/
theorem diagonalHilbertExpansion {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] E)
    (eigen : ι → ℂ) (hb : ∀ i, T (b i) = eigen i • b i) (f g : E) :
    HasSum (fun i => eigen i * (inner ℂ f (b i) * inner ℂ (b i) g))
      (inner ℂ f (T g)) := by
  have h := ((b.hasSum_repr g).mapL T).mapL (innerSL ℂ f)
  convert h using 1
  ext i
  simp only [innerSL_apply, map_smul, hb, smul_eq_mul, b.repr_apply_apply]
  ring

end SeparatedGMM.Hermite
