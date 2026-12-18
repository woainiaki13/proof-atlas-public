import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic estimates for the strict arithmetic EM update

The estimates here start with bounds on the scores or on the exact fresh-batch
update. The Gaussian probability and population EM contraction statements are
external inputs to the manuscript's analysis.
-/

namespace SeparatedGMM.Refinement

private theorem pow_difference {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hba : b ≤ a) (hstep : a - b ≤ r * a) (n : ℕ) :
    a ^ n - b ^ n ≤ n * r * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      a ^ (n + 1) - b ^ (n + 1) = (a ^ n - b ^ n) * a + b ^ n * (a - b) := by
        simp only [pow_succ]
        ring
      _ ≤ (n * r * a ^ n) * a + a ^ n * (r * a) := by
        exact add_le_add (mul_le_mul_of_nonneg_right ih ha)
          (mul_le_mul (pow_le_pow_left₀ hb hba n) hstep (sub_nonneg.mpr hba) (pow_nonneg ha n))
      _ = (n + 1 : ℕ) * r * a ^ (n + 1) := by
        push_cast
        rw [pow_succ]
        ring

/-- A uniform rational approximation to the Gaussian score, in the weighted
norm needed for second moments. The exponent can be any positive multiple of
four. The proof uses Bernoulli's inequality and a telescoping power bound. -/
theorem rational_kernel_bound (M m : ℕ) (hm : M = m * 4) (hmpos : 0 < m)
    (u : ℝ) (hu : 0 ≤ u) :
    (1 + 2 * u) * |((1 + u / (M : ℝ))⁻¹) ^ M - Real.exp (-u)| ≤ 100 / (M : ℝ) := by
  have hmcast : (M : ℝ) = (m : ℝ) * 4 := by exact_mod_cast hm
  have hMnat : 0 < M := by omega
  have hM : 0 < (M : ℝ) := by exact_mod_cast hMnat
  let x := u / (M : ℝ)
  have hx : 0 ≤ x := div_nonneg hu hM.le
  have h1 : 0 < 1 + x := by linarith
  have hMx : (M : ℝ) * x = u := by
    dsimp [x]
    field_simp
  let a := (1 + x)⁻¹
  let b := Real.exp (-x)
  have ha : 0 ≤ a := (inv_pos.mpr h1).le
  have hb : 0 ≤ b := (Real.exp_pos _).le
  have hba : b ≤ a := by
    dsimp [a, b]
    rw [Real.exp_neg]
    exact inv_anti₀ h1 (by linarith [Real.add_one_le_exp x])
  have hstep : a - b ≤ x ^ 2 * a := by
    have hrat : a - (1 - x) = x ^ 2 * a := by
      dsimp [a]
      field_simp
      ring
    have he := Real.add_one_le_exp (-x)
    change a - Real.exp (-x) ≤ x ^ 2 * a
    linarith
  have hquarter : (1 + u / 4) ≤ (1 + x) ^ m := by
    have hber := one_add_mul_le_pow (by linarith : -2 ≤ x) m
    rw [hmcast] at hMx
    nlinarith
  have hden : (1 + u / 4) ^ 4 ≤ (1 + x) ^ M := by
    rw [hm, pow_mul]
    exact pow_le_pow_left₀ (by linarith) hquarter 4
  have hpoly : (1 + 2 * u) * u ^ 2 ≤ 100 * (1 + u / 4) ^ 4 := by
    nlinarith only [hu, sq_nonneg u, pow_nonneg hu 3, pow_nonneg hu 4]
  have hweighted : (1 + 2 * u) * u ^ 2 * a ^ M ≤ 100 := by
    dsimp [a]
    rw [inv_pow, ← div_eq_mul_inv]
    apply (div_le_iff₀ (pow_pos h1 _)).2
    linarith
  have hbpow : b ^ M = Real.exp (-u) := by
    dsimp [b]
    rw [← Real.exp_nat_mul]
    congr 1
    linarith
  change (1 + 2 * u) * |a ^ M - Real.exp (-u)| ≤ 100 / (M : ℝ)
  rw [← hbpow, abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hb hba M))]
  apply (le_div_iff₀ hM).2
  calc
    (1 + 2 * u) * (a ^ M - b ^ M) * M ≤ (1 + 2 * u) * (M * x ^ 2 * a ^ M) * M :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_difference ha hb hba hstep M) (by linarith)) hM.le
    _ = (1 + 2 * u) * ((M : ℝ) * x) ^ 2 * a ^ M := by ring
    _ ≤ 100 := by rw [hMx]; exact hweighted

/-- In particular, this bound holds for every exponent from the successive
squarings in the manuscript's score implementation. -/
theorem dyadic_kernel_bound (H : ℕ) (hH : 2 ≤ H) (u : ℝ) (hu : 0 ≤ u) :
    (1 + 2 * u) * |((1 + u / ((2 ^ H : ℕ) : ℝ))⁻¹) ^ (2 ^ H) - Real.exp (-u)| ≤
      100 / ((2 ^ H : ℕ) : ℝ) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hH
  exact rational_kernel_bound _ (2 ^ j) (by simp [pow_add, Nat.mul_comm]) (by positivity) u hu

/-- In the second-moment argument the planted component bounds a responsibility
by both one and an exponential. These two bounds remove the dependence on the
distance to the candidate mean in the weighted second moment. -/
theorem responsibility_envelope {w u H : ℝ} (hu : 0 ≤ u) (hH : 0 ≤ H)
    (hone : w ≤ 1) (htail : w ≤ Real.exp (H - u)) : w * u ≤ H + 1 := by
  by_cases h : u ≤ H
  · linarith [mul_le_mul_of_nonneg_right hone hu]
  · have hv : 0 ≤ u - H := by linarith
    calc
      w * u ≤ Real.exp (H - u) * u := mul_le_mul_of_nonneg_right htail hu
      _ = u / Real.exp (u - H) := by
        rw [show H - u = -(u - H) by ring, Real.exp_neg, div_eq_mul_inv, mul_comm]
      _ ≤ H + 1 := by
        apply (div_le_iff₀ (Real.exp_pos _)).2
        have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u - H))
          (show 0 ≤ H + 1 by linarith)
        nlinarith [mul_nonneg hH hv]

/-- Weighted errors of unnormalized scores control normalized responsibilities,
including the normalization error at a distant mean. -/
theorem normalized_score_bound
    {q q' Z Z' c δ κ : ℝ} (hZ : 0 < Z) (hZ' : 0 < Z') (hc : 0 ≤ c)
    (hq : c * |q' - q| ≤ δ) (hweighted : c * |q| ≤ 2)
    (hsum : |Z - Z'| ≤ κ) :
    c * |q' / Z' - q / Z| ≤ (δ * Z + 2 * κ) / (Z * Z') := by
  have hid : (q' / Z' - q / Z) * (Z * Z') = (q' - q) * Z + q * (Z - Z') := by
    field_simp
    ring
  apply (le_div_iff₀ (mul_pos hZ hZ')).2
  calc
    c * |q' / Z' - q / Z| * (Z * Z')
        = c * |(q' / Z' - q / Z) * (Z * Z')| := by
            rw [abs_mul, abs_of_pos (mul_pos hZ hZ')]
            ring
    _ ≤ c * (|(q' - q) * Z| + |q * (Z - Z')|) := by
            rw [hid]
            exact mul_le_mul_of_nonneg_left (abs_add_le ..) hc
    _ = c * |q' - q| * Z + (c * |q|) * |Z - Z'| := by
            rw [abs_mul, abs_mul, abs_of_pos hZ]
            ring
    _ ≤ δ * Z + 2 * κ := add_le_add (mul_le_mul_of_nonneg_right hq hZ.le)
            (mul_le_mul hweighted hsum (abs_nonneg _) (by norm_num))

/-- The public denominator lower bound and the scalar precision chosen in
Section 9 give the advertised per-component tolerance. -/
theorem responsibility_precision
    {q q' Z Z' c δ k l η : ℝ} (hl : 0 < l)
    (hZ : l ≤ Z) (hZ' : l / 2 ≤ Z') (hZ₁ : Z ≤ 1)
    (hk : 1 ≤ k) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hc : 0 ≤ c)
    (hq : c * |q' - q| ≤ δ) (hweighted : c * |q| ≤ 2)
    (hsum : |Z - Z'| ≤ k * δ) (hbudget : 16 * k * δ ≤ η * l ^ 2) :
    c * |q' / Z' - q / Z| ≤ η := by
  have hz := hl.trans_le hZ
  have hz' : 0 < Z' := by linarith
  apply (normalized_score_bound hz hz' hc hq hweighted hsum).trans
  apply (div_le_iff₀ (mul_pos hz hz')).2
  have hd := mul_le_mul_of_nonneg_left hZ₁ hδ
  have hkδ := mul_le_mul_of_nonneg_right hk hδ
  have hprod := mul_le_mul hZ hZ' (show 0 ≤ l / 2 by linarith) hz.le
  nlinarith [mul_le_mul_of_nonneg_left hprod hη]

/-- Convert a bound on the numerator error and a bound on the denominator
error into a bound for the change in their ratio, in any real normed space. -/
theorem weighted_ratio_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} {a b ε δ r : ℝ} (hb : 0 < b)
    (hnum : ‖b • y - a • x‖ ≤ ε) (hden : |a - b| ≤ δ) (hr : ‖x‖ ≤ r) :
    ‖y - x‖ ≤ (ε + δ * r) / b := by
  apply (le_div_iff₀ hb).2
  have hid : b • (y - x) = (b • y - a • x) + (a - b) • x := by
    rw [smul_sub, sub_smul]
    abel
  calc
    ‖y - x‖ * b = ‖b • (y - x)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb, mul_comm]
    _ ≤ ‖b • y - a • x‖ + ‖(a - b) • x‖ := by
      rw [hid]
      exact norm_add_le ..
    _ ≤ ε + δ * r := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add hnum (mul_le_mul hden hr (norm_nonneg _) ((abs_nonneg _).trans hden))

/-- The change in the quadratic correction of the centered M-step. -/
theorem squared_norm_change {E : Type*} [SeminormedAddCommGroup E]
    {x y : E} {r e : ℝ} (hr : ‖x‖ ≤ r) (he : ‖y - x‖ ≤ e) :
    |‖y‖ ^ 2 - ‖x‖ ^ 2| ≤ e * (2 * r + e) := by
  have hdiff : |‖y‖ - ‖x‖| ≤ e := (abs_norm_sub_norm_le y x).trans he
  have hsum : ‖y‖ + ‖x‖ ≤ 2 * r + e := by
    linarith [(abs_le.mp hdiff).2]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg x)),
    mul_comm (‖y‖ + ‖x‖)]
  exact mul_le_mul hdiff hsum (add_nonneg (norm_nonneg _) (norm_nonneg _))
    ((abs_nonneg _).trans hdiff)

/-- The centered M-step in units of the old scale. Here `x,y` are the
two first-moment ratios and `c,c'` the two second-moment ratios. The input
bounds are on the *unnormalized* sufficient statistics. -/
theorem centered_mstep_stability {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} {a b c c' s d η : ℝ} (hs : 1 ≤ s) (hd : 1 ≤ d)
    (hη : 0 ≤ η) (hsmall : s * η ≤ 1 / 40)
    (ha : 1 ≤ 2 * s * a) (hab : |a - b| ≤ η) (hx : ‖x‖ ≤ 3 / 2)
    (hc : |c| ≤ 3 * d + 2) (hB : ‖b • y - a • x‖ ≤ η) (hC : |b * c' - a * c| ≤ η) :
    1 ≤ 4 * s * b ∧ ‖y - x‖ ≤ 10 * s * η ∧
    |(c' - ‖y‖ ^ 2) - (c - ‖x‖ ^ 2)| ≤ 57 * s * d * η := by
  have hs₀ : 0 < s := by linarith
  have hd₀ : 0 ≤ d := by linarith
  have hb4 : 1 ≤ 4 * s * b := by
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp hab).2 hs₀.le]
  have hb : 0 < b := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hs₀.le hn]
  have hmean : ‖y - x‖ ≤ 10 * s * η := by
    apply (weighted_ratio_bound hb hB hab hx).trans
    apply (div_le_iff₀ hb).2
    nlinarith [mul_le_mul_of_nonneg_right hb4 hη]
  have hscalar : |c' - c| ≤ 24 * s * d * η := by
    have hB' : ‖b • c' - a • c‖ ≤ η := by simpa [Real.norm_eq_abs] using hC
    have hc' : ‖c‖ ≤ 3 * d + 2 := by simpa [Real.norm_eq_abs] using hc
    have h := weighted_ratio_bound hb hB' hab hc'
    rw [Real.norm_eq_abs] at h
    apply h.trans
    apply (div_le_iff₀ hb).2
    nlinarith [mul_le_mul_of_nonneg_right hb4 (mul_nonneg hd₀ hη),
      mul_le_mul_of_nonneg_right hd hη]
  have hsq : |‖y‖ ^ 2 - ‖x‖ ^ 2| ≤ 33 * s * η := by
    apply (squared_norm_change hx hmean).trans
    nlinarith [mul_le_mul_of_nonneg_right hsmall (mul_nonneg hs₀.le hη),
      mul_nonneg hs₀.le hη]
  refine ⟨hb4, hmean, ?_⟩
  calc
    |(c' - ‖y‖ ^ 2) - (c - ‖x‖ ^ 2)| = |(c' - c) - (‖y‖ ^ 2 - ‖x‖ ^ 2)| := by
      congr 1
      ring
    _ ≤ |c' - c| + |‖y‖ ^ 2 - ‖x‖ ^ 2| := abs_sub _ _
    _ ≤ 57 * s * d * η := by
      nlinarith [mul_le_mul_of_nonneg_right hd (mul_nonneg hs₀.le hη)]

/-- Inductively localize a perturbed contraction to the basin where its
one-step hypothesis is valid. -/
theorem stays_in_basin {D : ℕ → ℝ} {q target basin : ℝ} (hq : 0 ≤ q)
    (hq' : q ≤ 1) (htarget : target ≤ basin) (hinit : D 0 ≤ basin)
    (step : ∀ j, D j ≤ basin → D (j + 1) ≤ q * D j + (1 - q) * target) :
    ∀ j, D j ≤ basin := by
  intro j
  induction j with
  | zero => exact hinit
  | succ j ih =>
    have h := add_le_add (mul_le_mul_of_nonneg_left ih hq)
      (mul_le_mul_of_nonneg_left htarget (sub_nonneg.mpr hq'))
    linarith [step j ih]

/-- Iterate the geometric bound with its additive precision floor. -/
theorem iterate_contraction {D : ℕ → ℝ} {q target : ℝ} (hq : 0 ≤ q)
    (step : ∀ j, D (j + 1) ≤ q * D j + (1 - q) * target) :
    ∀ j, D j ≤ q ^ j * (D 0 - target) + target := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    nlinarith [step j, mul_le_mul_of_nonneg_left ih hq]

/-- Recover relative scale precision from relative variance precision. -/
theorem sqrt_relative_error {v : ℝ} (hv : 0 ≤ v) : |Real.sqrt v - 1| ≤ |v - 1| := by
  have hh : (Real.sqrt v - 1) * (Real.sqrt v + 1) = v - 1 := by
    nlinarith [Real.sq_sqrt hv]
  calc
    |Real.sqrt v - 1| = |Real.sqrt v - 1| * 1 := by ring
    _ ≤ |Real.sqrt v - 1| * (Real.sqrt v + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg v]) (abs_nonneg _)
    _ = |v - 1| := by
      rw [← hh, abs_mul, abs_of_nonneg (by linarith [Real.sqrt_nonneg v] : 0 ≤ Real.sqrt v + 1)]

end SeparatedGMM.Refinement
