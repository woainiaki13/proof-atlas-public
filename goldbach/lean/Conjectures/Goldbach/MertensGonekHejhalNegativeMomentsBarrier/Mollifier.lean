import Conjectures.NegMoments.ZetaHadamardVerticalDeriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped BigOperators Interval

namespace MertensBarrier

private theorem natCast_log_gap {n m : ℕ} (hm : 0 < m) (hnm : m < n) :
    1 / (n : ℝ) ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hm.trans hnm
  have hgap : (m : ℝ) + 1 ≤ n := by exact_mod_cast hnm
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hnR hmR)
  rw [Real.log_div hnR.ne' hmR.ne', inv_div] at h
  have hle : 1 / (n : ℝ) ≤ 1 - (m : ℝ) / n := by
    calc
      _ ≤ ((n : ℝ) - m) / n := by gcongr; linarith
      _ = _ := by rw [sub_div, div_self hnR.ne']
  exact hle.trans h

private theorem natCast_abs_log_gap {n m N : ℕ} (hn : 0 < n) (hm : 0 < m) (hne : n ≠ m)
    (hN : n ≤ N) :
    1 / (2 * (N : ℝ)) ≤ |Real.log (n : ℝ) - Real.log (m : ℝ)| := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hn.trans_le hN
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain hlt | hgt := lt_or_gt_of_ne hne
  · have hn1 : 0 < n + 1 := by omega
    have hN1 : (n : ℝ) + 1 ≤ 2 * (N : ℝ) := by
      have hN' : (n : ℝ) ≤ N := by exact_mod_cast hN
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hmono : Real.log ((n : ℝ) + 1) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hlt)
    have hgap := natCast_log_gap hn (show n < n + 1 by omega)
    push_cast at hgap
    calc
      _ ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hN1
      _ ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := hgap
      _ ≤ Real.log (m : ℝ) - Real.log (n : ℝ) := by linarith
      _ ≤ _ := by
        simpa only [neg_sub] using neg_le_abs (Real.log (n : ℝ) - Real.log (m : ℝ))
  · have hN' : (n : ℝ) ≤ N := by exact_mod_cast hN
    have hbound : (n : ℝ) ≤ 2 * (N : ℝ) := by linarith
    exact (one_div_le_one_div_of_le hnR hbound).trans
      ((natCast_log_gap hm hgt).trans (le_abs_self _))

theorem logFrequency_integral_bound {n m N : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hne : n ≠ m) (hN : n ≤ N) (a b : ℝ) :
    ‖∫ t in a..b, Complex.exp
      (((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * Complex.I * (t : ℂ))‖ ≤
      4 * (N : ℝ) := by
  let ω := Real.log (n : ℝ) - Real.log (m : ℝ)
  let c := (ω : ℂ) * Complex.I
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hn.trans_le hN
  have hgap : 1 / (2 * (N : ℝ)) ≤ |ω| := natCast_abs_log_gap hn hm hne hN
  have hcnorm : ‖c‖ = |ω| := by simp [c, Real.norm_eq_abs]
  have hapos : 0 < |ω| := (by positivity : 0 < 1 / (2 * (N : ℝ))).trans_le hgap
  have hc : c ≠ 0 := norm_pos_iff.mp (by simpa only [hcnorm] using hapos)
  have hunit (t : ℝ) : ‖Complex.exp (c * (t : ℂ))‖ = 1 := by
    simp [c, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  change ‖∫ t in a..b, Complex.exp (c * (t : ℂ))‖ ≤ _
  rw [integral_exp_mul_complex hc, norm_div, hcnorm]
  calc
    _ ≤ 2 / |ω| := by
      gcongr
      simpa only [hunit, one_add_one_eq_two] using
        norm_sub_le (Complex.exp (c * (b : ℂ))) (Complex.exp (c * (a : ℂ)))
    _ ≤ 4 * (N : ℝ) := by
      apply (div_le_iff₀ hapos).mpr
      have h := (div_le_iff₀ (show 0 < 2 * (N : ℝ) by positivity)).mp hgap
      linarith

noncomputable def moebiusCoefficients (n : ℕ) : ℂ := (ArithmeticFunction.moebius n : ℤ)

theorem moebiusCoefficients_norm_le (n : ℕ) : ‖moebiusCoefficients n‖ ≤ 1 := by
  unfold moebiusCoefficients
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

private theorem lSeries_term_vertical (f : ℕ → ℂ) (z : ℂ) (t : ℝ) (n : ℕ) :
    LSeries.term f (z + (t : ℂ) * Complex.I) n =
      LSeries.term f z n *
        Complex.exp (-(Real.log (n : ℝ) : ℂ) * Complex.I * (t : ℂ)) := by
  by_cases hn : n = 0
  · simp [hn]
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Complex.cpow_add _ _ hnC,
    Complex.cpow_def_of_ne_zero hnC ((t : ℂ) * Complex.I), ← Complex.natCast_log]
  rw [div_mul_eq_div_div, div_eq_mul_inv _ (Complex.exp _), ← Complex.exp_neg]
  congr 2; ring

private theorem lSeries_term_pair (f : ℕ → ℂ) (σ t : ℝ) (n m : ℕ) :
    LSeries.term moebiusCoefficients (1 - ((σ : ℂ) + (t : ℂ) * Complex.I)) n *
        LSeries.term f ((σ : ℂ) + (t : ℂ) * Complex.I) m =
      (LSeries.term moebiusCoefficients (1 - (σ : ℂ)) n *
        LSeries.term f (σ : ℂ) m) *
        Complex.exp (((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * Complex.I * (t : ℂ)) := by
  rw [show 1 - ((σ : ℂ) + (t : ℂ) * Complex.I) =
      1 - (σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    lSeries_term_vertical, lSeries_term_vertical]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem moebius_pair_diag (f : ℕ → ℂ) (σ : ℝ) (n : ℕ) (hn : n ≠ 0) :
    LSeries.term moebiusCoefficients (1 - (σ : ℂ)) n *
        LSeries.term f (σ : ℂ) n =
      moebiusCoefficients n * f n / (n : ℂ) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, div_mul_div_comm,
    ← Complex.cpow_add _ _ hnC, sub_add_cancel, Complex.cpow_one]

private theorem left_moebius_term_norm_le {σ : ℝ} (hσ : σ ≤ 2) (n : ℕ) :
    ‖LSeries.term moebiusCoefficients (1 - (σ : ℂ)) n‖ ≤ (n : ℝ) := by
  by_cases hn : n = 0
  · simp [hn]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hnR' : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [LSeries.norm_term_eq, ite_eq_right hn]
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
  calc
    _ ≤ 1 / (n : ℝ) ^ (1 - σ) := by gcongr; exact moebiusCoefficients_norm_le n
    _ = (n : ℝ) ^ (σ - 1) := by
      rw [show 1 - σ = -(σ - 1) by ring, Real.rpow_neg hnR.le]
      simp
    _ ≤ _ := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le hnR' (show σ - 1 ≤ 1 by linarith))

private theorem moebius_pair_norm_le (f : ℕ → ℂ) {σ : ℝ} (hσ : σ ≤ 2) (n m : ℕ) :
    ‖LSeries.term moebiusCoefficients (1 - (σ : ℂ)) n *
      LSeries.term f (σ : ℂ) m‖ ≤ (n : ℝ) * ‖LSeries.term f (σ : ℂ) m‖ := by
  rw [norm_mul]
  gcongr
  exact left_moebius_term_norm_le hσ n

theorem moebius_pair_integral_bound (f : ℕ → ℂ) {σ : ℝ} (hσ : σ ≤ 2) {n m N : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hne : n ≠ m) (hN : n ≤ N) (a b : ℝ) :
    ‖∫ t in a..b, LSeries.term moebiusCoefficients (1 - ((σ : ℂ) + (t : ℂ) * Complex.I)) n *
          LSeries.term f ((σ : ℂ) + (t : ℂ) * Complex.I) m‖ ≤
      4 * (N : ℝ) * (n : ℝ) * ‖LSeries.term f (σ : ℂ) m‖ := by
  simp_rw [lSeries_term_pair]
  rw [intervalIntegral.integral_const_mul, norm_mul]
  have hcoeff := moebius_pair_norm_le f hσ n m
  have hfreq := logFrequency_integral_bound hn hm hne hN a b
  calc
    _ ≤ ((n : ℝ) * ‖LSeries.term f (σ : ℂ) m‖) * (4 * (N : ℝ)) := by gcongr
    _ = _ := by ring

private noncomputable def offDiagonalIntegral (f : ℕ → ℂ) (σ a b : ℝ) (n m : ℕ) : ℂ :=
  if n = m then 0 else
    ∫ t in a..b, LSeries.term moebiusCoefficients (1 - ((σ : ℂ) + (t : ℂ) * Complex.I)) n *
      LSeries.term f ((σ : ℂ) + (t : ℂ) * Complex.I) m

private theorem offDiagonalIntegral_norm_le (f : ℕ → ℂ) {σ : ℝ} (hσ : σ ≤ 2) (a b : ℝ)
    {n N : ℕ} (hnN : n ≤ N) (m : ℕ) :
    ‖offDiagonalIntegral f σ a b n m‖ ≤ 4 * (N : ℝ) * (n : ℝ) * ‖LSeries.term f (σ : ℂ) m‖ := by
  by_cases hnm : n = m
  · simp [offDiagonalIntegral, hnm]
    positivity
  by_cases hn : n = 0
  · simp [offDiagonalIntegral, hn]
  by_cases hm : m = 0
  · simp [offDiagonalIntegral, hm]
  simpa only [offDiagonalIntegral, ite_eq_right hnm] using
    moebius_pair_integral_bound f hσ (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hm) hnm hnN a b

private theorem moebius_offDiagonal_sum_bound {f : ℕ → ℂ} {σ : ℝ} (hσ : σ ≤ 2)
    (hf : LSeriesSummable f (σ : ℂ)) (a b : ℝ) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, ∑' m, offDiagonalIntegral f σ a b n m‖ ≤
      4 * (N : ℝ) ^ 3 * ∑' m : ℕ, ‖LSeries.term f (σ : ℂ) m‖ := by
  have hsum := hf.norm
  have hp : 0 ≤ ∑' m : ℕ, ‖LSeries.term f (σ : ℂ) m‖ := tsum_nonneg (fun _ => norm_nonneg _)
  calc
    _ ≤ ∑ n ∈ Finset.range N, ‖∑' m, offDiagonalIntegral f σ a b n m‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range N, 4 * (N : ℝ) * (N : ℝ) * ∑' m : ℕ, ‖LSeries.term f (σ : ℂ) m‖ := by
      apply Finset.sum_le_sum
      intro n hn
      have hnN := (Finset.mem_range.mp hn).le
      have hN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
      have htail : Summable (fun m : ℕ => 4 * (N : ℝ) * (n : ℝ) * ‖LSeries.term f (σ : ℂ) m‖) :=
        hsum.mul_left _
      have hnTail := offDiagonalIntegral_norm_le f hσ a b hnN
      have hnorm := htail.of_nonneg_of_le (fun m => norm_nonneg _) hnTail
      calc
        _ ≤ ∑' m, ‖offDiagonalIntegral f σ a b n m‖ := norm_tsum_le_tsum_norm hnorm
        _ ≤ ∑' m : ℕ, 4 * (N : ℝ) * (n : ℝ) * ‖LSeries.term f (σ : ℂ) m‖ :=
          hnorm.tsum_le_tsum hnTail htail
        _ = 4 * (N : ℝ) * (n : ℝ) * ∑' m : ℕ, ‖LSeries.term f (σ : ℂ) m‖ := by rw [tsum_mul_left]
        _ ≤ _ := by gcongr
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

noncomputable def moebiusMollifier (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, LSeries.term moebiusCoefficients s n

theorem moebius_lSeries_eq_zeta_inv {s : ℂ} (hs : 1 < s.re) :
    LSeries moebiusCoefficients s = (riemannZeta s)⁻¹ := by
  have h := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h
  change riemannZeta s * LSeries moebiusCoefficients s = 1 at h
  apply (mul_left_cancel₀ (riemannZeta_ne_zero_of_one_lt_re hs))
  rw [h, mul_inv_cancel₀ (riemannZeta_ne_zero_of_one_lt_re hs)]

private theorem vertical_realPart {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by
  simpa [Complex.mul_re] using hσ

private theorem moebius_integral_diagonal (f : ℕ → ℂ) (σ a b : ℝ) (n : ℕ) :
    (∫ t in a..b, LSeries.term moebiusCoefficients (1 - ((σ : ℂ) + (t : ℂ) * Complex.I)) n *
      LSeries.term f ((σ : ℂ) + (t : ℂ) * Complex.I) n) =
      ((b - a : ℝ) : ℂ) * (moebiusCoefficients n * f n / (n : ℂ)) := by
  by_cases hn : n = 0
  · simp [hn]
  simp_rw [lSeries_term_pair, moebius_pair_diag f σ n hn, sub_self, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one]
  rw [intervalIntegral.integral_const, Complex.real_smul]

private theorem continuous_moebius_leftTerm (σ : ℝ) (n : ℕ) :
    Continuous (fun t : ℝ => LSeries.term moebiusCoefficients
      (1 - ((σ : ℂ) + (t : ℂ) * Complex.I)) n) := by
  simp_rw [show ∀ t : ℝ, 1 - ((σ : ℂ) + (t : ℂ) * Complex.I) =
    1 - (σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I by intro t; push_cast; ring,
    lSeries_term_vertical]
  fun_prop

private theorem continuous_zeta_inv_vertical {σ : ℝ} (hσ : 1 < σ) :
    Continuous (fun t : ℝ => (riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I))⁻¹) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have ht := vertical_realPart hσ t
  have hz : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at ht
    exact (lt_irrefl _ ht)
  have hc : ContinuousAt (fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I) t := by fun_prop
  have hcz : ContinuousAt (fun y : ℝ => riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I)) t :=
    ContinuousAt.comp (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I)
      (x := t) (differentiableAt_riemannZeta hz).continuousAt hc
  exact hcz.inv₀ (riemannZeta_ne_zero_of_one_lt_re ht)

private theorem mollifiedLSeries_integral_single_index {f : ℕ → ℂ} {σ : ℝ} (hσ : σ ≤ 2)
    (hf : LSeriesSummable f (σ : ℂ)) {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    (∫ t in a..b, LSeries.term moebiusCoefficients (1 - ((σ : ℂ) + (t : ℂ) * Complex.I)) n *
      LSeries f ((σ : ℂ) + (t : ℂ) * Complex.I)) =
      ((b - a : ℝ) : ℂ) * (moebiusCoefficients n * f n / (n : ℂ)) +
      ∑' m, offDiagonalIntegral f σ a b n m := by
  let F (m : ℕ) (t : ℝ) :=
    LSeries.term moebiusCoefficients (1 - ((σ : ℂ) + (t : ℂ) * Complex.I)) n *
      LSeries.term f ((σ : ℂ) + (t : ℂ) * Complex.I) m
  have hcont (m : ℕ) : Continuous (F m) := by
    unfold F
    simp_rw [lSeries_term_pair]
    fun_prop
  let ν : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hint (m : ℕ) : Integrable (F m) ν := ((hcont m).intervalIntegrable a b).1
  have hfreq (m : ℕ) (t : ℝ) :
      ‖Complex.exp (((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) *
        Complex.I * (t : ℂ))‖ = 1 := by
    let ω := Real.log (n : ℝ) - Real.log (m : ℝ)
    change ‖Complex.exp ((ω : ℂ) * Complex.I * (t : ℂ))‖ = 1
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hbound (m : ℕ) :
      (∫ t, ‖F m t‖ ∂ν) ≤ ((b - a) * (n : ℝ)) * ‖LSeries.term f (σ : ℂ) m‖ := by
    change (∫ t in Set.Ioc a b, ‖F m t‖) ≤ _
    rw [← intervalIntegral.integral_of_le hab]
    unfold F
    simp_rw [lSeries_term_pair, norm_mul, hfreq, mul_one]
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_assoc]
    gcongr
    exact left_moebius_term_norm_le hσ n
  have hnormSum : Summable (fun m => ∫ t, ‖F m t‖ ∂ν) :=
    (hf.norm.mul_left _).of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hbound
  have hsplit := hasSum_integral_of_summable_integral_norm hint hnormSum
  have hfun (t : ℝ) : (∑' m, F m t) =
      LSeries.term moebiusCoefficients (1 - ((σ : ℂ) + (t : ℂ) * Complex.I)) n *
        LSeries f ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    unfold F LSeries
    rw [tsum_mul_left]
  simp_rw [hfun] at hsplit
  rw [intervalIntegral.integral_of_le hab, ← hsplit.tsum_eq]
  rw [hsplit.summable.tsum_eq_add_tsum_ite n]
  have hdiag := moebius_integral_diagonal f σ a b n
  rw [intervalIntegral.integral_of_le hab] at hdiag
  rw [show (∫ t, F n t ∂ν) = _ by exact hdiag]
  congr 1
  apply tsum_congr
  intro m
  by_cases hmn : m = n
  · simp [hmn, offDiagonalIntegral]
  · simp only [ite_eq_right hmn, offDiagonalIntegral, ite_eq_right (Ne.symm hmn),
      intervalIntegral.integral_of_le hab]
    rfl

/-- Integrating on the right edge selects the matching Dirichlet coefficients. -/
theorem mollifiedLSeries_mean {f : ℕ → ℂ} {σ : ℝ} (hσ : σ ≤ 2)
    (hf : LSeriesSummable f (σ : ℂ))
    (hfc : Continuous (fun t : ℝ => LSeries f ((σ : ℂ) + (t : ℂ) * Complex.I)))
    {a b : ℝ} (hab : a ≤ b) (N : ℕ) :
    ‖(∫ t in a..b, moebiusMollifier N (1 - ((σ : ℂ) + (t : ℂ) * Complex.I)) *
      LSeries f ((σ : ℂ) + (t : ℂ) * Complex.I)) -
      ((b - a : ℝ) : ℂ) * ∑ n ∈ Finset.range N, moebiusCoefficients n * f n / (n : ℂ)‖ ≤
      4 * (N : ℝ) ^ 3 * ∑' m : ℕ, ‖LSeries.term f (σ : ℂ) m‖ := by
  unfold moebiusMollifier
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [mollifiedLSeries_integral_single_index hσ hf hab]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_sub_cancel_left]
    exact moebius_offDiagonal_sum_bound hσ hf a b N
  · intro n _
    exact ((continuous_moebius_leftTerm σ n).mul hfc).intervalIntegrable a b

theorem moebius_mollified_inverse_zeta_mean {σ : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ ≤ 2)
    {a b : ℝ} (hab : a ≤ b) (N : ℕ) :
    ‖(∫ t in a..b, moebiusMollifier N (1 - ((σ : ℂ) + (t : ℂ) * Complex.I)) *
      (riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I))⁻¹) -
      ((b - a : ℝ) : ℂ) * ∑ n ∈ Finset.range N, moebiusCoefficients n ^ 2 / (n : ℂ)‖ ≤
      4 * (N : ℝ) ^ 3 * ∑' m : ℕ, 1 / (m : ℝ) ^ σ := by
  have hf : LSeriesSummable moebiusCoefficients (σ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr (by simpa using hσ₁)
  have heq (t : ℝ) := moebius_lSeries_eq_zeta_inv (vertical_realPart hσ₁ t)
  have hfc : Continuous (fun t : ℝ => LSeries moebiusCoefficients ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    simp_rw [heq]
    exact continuous_zeta_inv_vertical hσ₁
  have h := mollifiedLSeries_mean hσ₂ hf hfc hab N
  simp_rw [heq, ← pow_two] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply hf.norm.tsum_le_tsum _ (Real.summable_one_div_nat_rpow.mpr hσ₁)
  intro m
  by_cases hm : m = 0
  · simp [hm]; positivity
  rw [LSeries.norm_term_eq, ite_eq_right hm, Complex.ofReal_re]
  gcongr
  exact moebiusCoefficients_norm_le m

private noncomputable def truncatedMoebius (N n : ℕ) : ℂ :=
  if n < N then moebiusCoefficients n else 0

private noncomputable def mangoldtCoefficients (n : ℕ) : ℂ :=
  ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)

noncomputable def mollifierMangoldtCoefficients (N : ℕ) : ℕ → ℂ :=
  LSeries.convolution (truncatedMoebius N) mangoldtCoefficients

theorem mollifierMangoldtCoefficients_norm_le (N n : ℕ) :
    ‖mollifierMangoldtCoefficients N n‖ ≤ Real.log (n : ℝ) := by
  rw [mollifierMangoldtCoefficients, LSeries.convolution_def]
  calc
    _ ≤ ∑ p ∈ n.divisorsAntidiagonal, ‖truncatedMoebius N p.1 * mangoldtCoefficients p.2‖ :=
      norm_sum_le _ _
    _ ≤ ∑ p ∈ n.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt p.2 := by
      apply Finset.sum_le_sum
      intro p _
      rw [norm_mul, mangoldtCoefficients, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      refine mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg ?_
      unfold truncatedMoebius
      split
      · exact moebiusCoefficients_norm_le _
      · simp
    _ = ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d := by
      rw [Nat.sum_divisorsAntidiagonal' (fun _ d => ArithmeticFunction.vonMangoldt d)]
    _ = _ := ArithmeticFunction.vonMangoldt_sum

private theorem truncatedMoebius_term (N n : ℕ) (s : ℂ) :
    LSeries.term (truncatedMoebius N) s n =
      if n < N then LSeries.term moebiusCoefficients s n else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
  simp only [truncatedMoebius, apply_ite (fun z : ℂ => z / (n : ℂ) ^ s), zero_div]

private theorem truncatedMoebius_summable (N : ℕ) (s : ℂ) :
    LSeriesSummable (truncatedMoebius N) s := by
  apply summable_of_ne_finset_zero (s := Finset.range N)
  intro n hn
  rw [truncatedMoebius_term, ite_eq_right (fun h => hn (Finset.mem_range.mpr h))]

private theorem truncatedMoebius_lSeries (N : ℕ) (s : ℂ) :
    LSeries (truncatedMoebius N) s = moebiusMollifier N s := by
  unfold LSeries moebiusMollifier
  rw [tsum_eq_sum (s := Finset.range N)]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [truncatedMoebius_term, ite_eq_left (Finset.mem_range.mp hn)]
  · intro n hn
    rw [truncatedMoebius_term, ite_eq_right (fun h => hn (Finset.mem_range.mpr h))]

private theorem logCoefficients_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => (Real.log (n : ℝ) : ℂ)) s := by
  have h := LSeriesSummable_logMul_of_lt_re
    (show LSeries.abscissaOfAbsConv 1 < s.re from by
      rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast hs)
  have heq : LSeries.logMul (1 : ℕ → ℂ) = fun n : ℕ => (Real.log (n : ℝ) : ℂ) := by
    funext n
    change Complex.log (n : ℂ) * 1 = (Real.log (n : ℝ) : ℂ)
    rw [mul_one, ← Complex.natCast_log]
  rwa [heq] at h

private theorem mollifierMangoldtCoefficients_summable (N : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (mollifierMangoldtCoefficients N) s := by
  rw [LSeriesSummable, ← summable_norm_iff]
  apply (logCoefficients_summable hs).norm.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  apply LSeries.norm_term_le
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg n)]
  exact mollifierMangoldtCoefficients_norm_le N n

theorem mollifierMangoldt_lSeries (N : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (mollifierMangoldtCoefficients N) s =
      moebiusMollifier N s * (-deriv riemannZeta s / riemannZeta s) := by
  rw [mollifierMangoldtCoefficients, LSeries_convolution' (truncatedMoebius_summable N s)
    (show LSeriesSummable mangoldtCoefficients s from ArithmeticFunction.LSeriesSummable_vonMangoldt hs)]
  rw [truncatedMoebius_lSeries]
  exact congrArg (moebiusMollifier N s * ·) (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs)

private theorem continuous_mollifierMangoldt_lSeries (N : ℕ) {σ : ℝ} (hσ : 1 < σ) :
    Continuous (fun t : ℝ => LSeries (mollifierMangoldtCoefficients N) ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  have h : LSeries.abscissaOfAbsConv (mollifierMangoldtCoefficients N) ≤ (1 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun y hy => mollifierMangoldtCoefficients_summable N (by simpa using hy))
  apply continuous_iff_continuousAt.mpr
  intro t
  have ht := vertical_realPart hσ t
  have ht' : LSeries.abscissaOfAbsConv (mollifierMangoldtCoefficients N) <
      ((σ : ℂ) + (t : ℂ) * Complex.I).re := h.trans_lt (by exact_mod_cast ht)
  exact ContinuousAt.comp (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I) (x := t)
    (LSeries_hasDerivAt ht').differentiableAt.continuousAt (by fun_prop)

private theorem sum_range_inv_le_harmonic (N : ℕ) :
    (∑ n ∈ Finset.range N, (n : ℝ)⁻¹) ≤ harmonic N := by
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast]
  calc
    _ = ∑ n ∈ (Finset.range N).filter (fun n : ℕ => 0 < n), (n : ℝ)⁻¹ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      split
      · rfl
      · have : n = 0 := by omega
        simp [this]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_range] at hn
        exact Finset.mem_Icc.mpr ⟨hn.2, hn.1.le⟩
      · exact fun _ _ _ => by positivity

private theorem mollifierMangoldt_diagonal_le (N : ℕ) :
    ‖∑ n ∈ Finset.range N, moebiusCoefficients n * mollifierMangoldtCoefficients N n / (n : ℂ)‖ ≤
      Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) := by
  calc
    _ ≤ ∑ n ∈ Finset.range N, ‖moebiusCoefficients n * mollifierMangoldtCoefficients N n / (n : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range N, Real.log (N : ℝ) * (n : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro n hn
      by_cases hn₀ : n = 0
      · simp [hn₀]
      rw [norm_div, norm_mul, Complex.norm_natCast, div_eq_mul_inv]
      gcongr
      calc
        _ ≤ ‖mollifierMangoldtCoefficients N n‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (moebiusCoefficients_norm_le n)
        _ ≤ Real.log (n : ℝ) := mollifierMangoldtCoefficients_norm_le N n
        _ ≤ _ := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn₀)
          (by exact_mod_cast (Finset.mem_range.mp hn).le)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      gcongr
      exact (sum_range_inv_le_harmonic N).trans (harmonic_le_one_add_log N)

private theorem mollifierMangoldt_sum_norm_le (N : ℕ) {σ : ℝ} (hσ : 1 < σ) :
    (∑' m : ℕ, ‖LSeries.term (mollifierMangoldtCoefficients N) (σ : ℂ) m‖) ≤
      ∑' m : ℕ, ‖LSeries.term (fun n : ℕ => (Real.log (n : ℝ) : ℂ)) (σ : ℂ) m‖ := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  apply (mollifierMangoldtCoefficients_summable N hs).norm.tsum_le_tsum _
    (logCoefficients_summable hs).norm
  intro m
  apply LSeries.norm_term_le
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg m)]
  exact mollifierMangoldtCoefficients_norm_le _ _

/-- The von Mangoldt convolution controls the arithmetic contribution to the sampled square. -/
theorem moebius_mollified_logDerivative_mean {σ : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ ≤ 2)
    {a b : ℝ} (hab : a ≤ b) (N : ℕ) :
    ‖∫ t in a..b, moebiusMollifier N (1 - ((σ : ℂ) + (t : ℂ) * Complex.I)) *
      (moebiusMollifier N ((σ : ℂ) + (t : ℂ) * Complex.I) *
        (-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) /
          riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)))‖ ≤
      (b - a) * (Real.log (N : ℝ) * (1 + Real.log (N : ℝ))) +
        4 * (N : ℝ) ^ 3 *
          ∑' m : ℕ, ‖LSeries.term (fun n : ℕ => (Real.log (n : ℝ) : ℂ)) (σ : ℂ) m‖ := by
  let v (t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  let p : ℂ := ∫ t in a..b, moebiusMollifier N (1 - v t) *
    LSeries (mollifierMangoldtCoefficients N) (v t)
  let d : ℂ := ((b - a : ℝ) : ℂ) * ∑ n ∈ Finset.range N,
    moebiusCoefficients n * mollifierMangoldtCoefficients N n / (n : ℂ)
  have hs : 1 < (σ : ℂ).re := by simpa using hσ₁
  have he := mollifiedLSeries_mean hσ₂ (mollifierMangoldtCoefficients_summable N hs)
    (continuous_mollifierMangoldt_lSeries N hσ₁) hab N
  change ‖p - d‖ ≤ _ at he
  have hed := mollifierMangoldt_diagonal_le N
  have hp : p = ∫ t in a..b, moebiusMollifier N (1 - v t) *
      (moebiusMollifier N (v t) * (-deriv riemannZeta (v t) / riemannZeta (v t))) := by
    unfold p v
    simp_rw [fun t => mollifierMangoldt_lSeries N (vertical_realPart hσ₁ t)]
  rw [← show p = _ from hp]
  calc
    _ ≤ ‖p - d‖ + ‖d‖ := by simpa only [sub_add_cancel] using norm_add_le (p - d) d
    _ ≤ _ := by
      rw [add_comm ((b - a) * _)]
      apply add_le_add
      · exact he.trans (mul_le_mul_of_nonneg_left (mollifierMangoldt_sum_norm_le N hσ₁) (by positivity))
      · unfold d
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)]
        exact mul_le_mul_of_nonneg_left hed (sub_nonneg.mpr hab)

end MertensBarrier

open Complex
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace MertensBarrier

theorem zeta_norm_reflection_at_three_halves (s : ℂ) (hs : s.re = 3 / 2) :
    ‖riemannZeta (1 - s)‖ = ‖riemannZeta s‖ * ‖1 - s‖ / (2 * Real.pi) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_re] at hs
    norm_num at hs
  have hb : (1 - s).re = -1 / 2 := by simp [hs]; ring
  have hb0 : 1 - s ≠ 0 := by
    intro h
    rw [h, zero_re] at hb
    norm_num at hb
  have hgamma : Gammaℝ (1 - s) ≠ 0 := by
    intro he
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp he
    rw [hn, neg_re, mul_re] at hb
    simp at hb
    have hn0 : (n : ℝ) = 0 ∨ 1 ≤ (n : ℝ) := by
      rcases Nat.eq_zero_or_pos n with h | h
      · left; simp [h]
      · right; exact_mod_cast h
    rcases hn0 with h | h <;> linarith
  have hg : ‖Gammaℝ s‖ = ‖Gammaℝ (1 - s)‖ * ‖1 - s‖ / (2 * Real.pi) := by
    have hconj : 1 - s + 2 = conj s := by
      apply Complex.ext
      · simp [hs]; norm_num
      · simp
    have hrec := congrArg norm (Gammaℝ_add_two hb0)
    rw [hconj, Gammaℝ_conj, norm_conj, norm_div, norm_div, norm_mul,
      norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at hrec
    rw [hrec]
    ring
  have h1 : ‖completedRiemannZeta s‖ = ‖riemannZeta s‖ * ‖Gammaℝ s‖ := by
    rw [riemannZeta_def_of_ne_zero hs0, norm_div,
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (Gammaℝ_ne_zero_of_re_pos (by linarith)))]
  rw [riemannZeta_def_of_ne_zero hb0, completedRiemannZeta_one_sub, norm_div, h1, hg]
  field_simp [Real.pi_ne_zero, norm_ne_zero_iff.mpr hgamma]

end MertensBarrier

namespace MertensBarrier

theorem moebius_term_abs_le_rpow (s : ℂ) (n : ℕ) :
    ‖LSeries.term moebiusCoefficients s n‖ ≤ 1 / (n : ℝ) ^ s.re := by
  rw [LSeries.norm_term_eq]
  split
  · positivity
  · apply div_le_div_of_nonneg_right (moebiusCoefficients_norm_le n)
    positivity

theorem moebius_term_abs_le_nat (s : ℂ) (hs : -1 ≤ s.re) (n : ℕ) :
    ‖LSeries.term moebiusCoefficients s n‖ ≤ n := by
  by_cases h : n = 0
  · simp [h]
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  apply (moebius_term_abs_le_rpow s n).trans
  rw [one_div, ← Real.rpow_neg hp.le]
  simpa only [Real.rpow_one] using
    (Real.rpow_le_rpow_of_exponent_le hn (show -s.re ≤ (1 : ℝ) by linarith))

theorem mollifier_norm_le_N_sq (N : ℕ) (s : ℂ) (hs : -1 ≤ s.re) :
    ‖moebiusMollifier N s‖ ≤ (N : ℝ)^2 := by
  unfold moebiusMollifier
  calc
    ‖∑ i ∈ Finset.range N, LSeries.term moebiusCoefficients s i‖ ≤
        ∑ i ∈ Finset.range N, ‖LSeries.term moebiusCoefficients s i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range N, (N : ℝ) := Finset.sum_le_sum fun i hi =>
      (moebius_term_abs_le_nat s hs i).trans (by exact_mod_cast (Finset.mem_range.mp hi).le)
    _ = (N : ℝ)^2 := by simp [pow_two]

noncomputable def absoluteMoebiusBound : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ)

theorem absoluteMoebiusBound_nonneg : 0 ≤ absoluteMoebiusBound :=
  tsum_nonneg (fun _ => by positivity)

theorem moebius_term_abs_le_three_halves (s : ℂ) (hs : 3 / 2 ≤ s.re) (n : ℕ) :
    ‖LSeries.term moebiusCoefficients s n‖ ≤ 1 / (n : ℝ) ^ (3 / 2 : ℝ) := by
  by_cases h : n = 0
  · simp [h]
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  exact (moebius_term_abs_le_rpow s n).trans
    (one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_le hn hs))

theorem mollifier_norm_le_abs (N : ℕ) (s : ℂ) (hs : 3 / 2 ≤ s.re) :
    ‖moebiusMollifier N s‖ ≤ absoluteMoebiusBound := by
  unfold moebiusMollifier absoluteMoebiusBound
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun n _ => moebius_term_abs_le_three_halves s hs n)).trans ?_)
  have hsum := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  exact hsum.sum_le_tsum _ (fun _ _ => by positivity)

theorem inv_zeta_norm_le_abs (s : ℂ) (hs : 3 / 2 ≤ s.re) :
    ‖(riemannZeta s)⁻¹‖ ≤ absoluteMoebiusBound := by
  have hsum := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  rw [← moebius_lSeries_eq_zeta_inv (by linarith)]
  have hnorm := hsum.of_nonneg_of_le (fun _ => norm_nonneg _) (moebius_term_abs_le_three_halves s hs)
  exact (norm_tsum_le_tsum_norm hnorm).trans
    (hnorm.tsum_le_tsum (moebius_term_abs_le_three_halves s hs) hsum)

end MertensBarrier

open Complex Set

namespace MertensBarrier

noncomputable def zetaPoint (σ t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * I

noncomputable def xiFactor (s : ℂ) : ℂ := s * (s - 1) / 2 * Gammaℝ s

theorem zetaPoint_re (σ t : ℝ) : (zetaPoint σ t).re = σ := by simp [zetaPoint]
theorem zetaPoint_im (σ t : ℝ) : (zetaPoint σ t).im = t := by simp [zetaPoint]

private theorem zetaPoint_half (σ t : ℝ) :
    zetaPoint σ t / 2 = zetaPoint (σ / 2) (t / 2) := by
  apply Complex.ext <;> simp [zetaPoint]

private theorem xiFactor_norm (σ t : ℝ) :
    ‖xiFactor (zetaPoint σ t)‖ =
      (‖zetaPoint σ t‖ * ‖zetaPoint σ t - 1‖ / 2) *
        Real.pi ^ (-σ / 2) * ‖Gamma (zetaPoint (σ / 2) (t / 2))‖ := by
  unfold xiFactor
  rw [Gammaℝ_def, norm_mul, norm_mul, norm_div, norm_mul, norm_ofNat,
    norm_cpow_eq_rpow_re_of_pos Real.pi_pos, neg_div, neg_re, zetaPoint_half, zetaPoint_re]
  ring

theorem xiFactor_strip_ratio (K : ℝ) (_hK : 0 ≤ K)
    (hstrip : ∀ x y : ℝ, x ∈ Icc (-(1 / 4 : ℝ)) (3 / 4) → 1 ≤ y →
      ‖Gamma (zetaPoint x y)‖ ≤
        (K * y ^ (1 / 2 : ℝ)) * ‖Gamma (zetaPoint (1 / 4) y)‖)
    (σ t : ℝ) (hσ : σ ∈ Icc (-(1 / 2 : ℝ)) (3 / 2)) (ht : 2 ≤ t) :
    ‖xiFactor (zetaPoint σ t)‖ ≤
      (4 * Real.pi ^ (1 / 2 : ℝ) * K) * (t / 2) ^ (1 / 2 : ℝ) *
        ‖xiFactor (zetaPoint (1 / 2) t)‖ := by
  have ht' : 0 ≤ t := by linarith
  have hp1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hz (a : ℝ) (ha : |a| ≤ 2) : ‖zetaPoint a t‖ ≤ 2 * t := by
    have H := Complex.norm_le_abs_re_add_abs_im (zetaPoint a t)
    rw [zetaPoint_re, zetaPoint_im, abs_of_nonneg ht'] at H
    linarith
  have hz1 : zetaPoint σ t - 1 = zetaPoint (σ - 1) t := by
    unfold zetaPoint
    push_cast
    ring
  have hn1 := hz σ (abs_le.mpr ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
  have hn2 : ‖zetaPoint σ t - 1‖ ≤ 2 * t := hz1 ▸
    hz (σ - 1) (abs_le.mpr ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
  have hcl1 : t ≤ ‖zetaPoint (1 / 2) t‖ := by
    simpa only [zetaPoint_im, abs_of_nonneg ht'] using Complex.abs_im_le_norm (zetaPoint (1 / 2) t)
  have hcl2 : t ≤ ‖zetaPoint (1 / 2) t - 1‖ := by
    simpa only [sub_im, zetaPoint_im, one_im, sub_zero, abs_of_nonneg ht'] using
      Complex.abs_im_le_norm (zetaPoint (1 / 2) t - 1)
  have hpoly : ‖zetaPoint σ t‖ * ‖zetaPoint σ t - 1‖ / 2 ≤
      4 * (‖zetaPoint (1 / 2) t‖ * ‖zetaPoint (1 / 2) t - 1‖ / 2) := by
    have h := mul_le_mul hn1 hn2 (norm_nonneg _) (by positivity : 0 ≤ 2 * t)
    have h' := mul_le_mul hcl1 hcl2 ht' (norm_nonneg _)
    linarith
  have hpow : Real.pi ^ (-σ / 2) ≤
      Real.pi ^ (1 / 2 : ℝ) * Real.pi ^ (-((1 / 2 : ℝ)) / 2) := by
    rw [← Real.rpow_add Real.pi_pos]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith [hσ.1])
  have hG := hstrip (σ / 2) (t / 2) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ (by linarith)
  rw [xiFactor_norm, xiFactor_norm]
  have hG' : ‖Gamma (zetaPoint (σ / 2) (t / 2))‖ ≤
      (K * (t / 2) ^ (1 / 2 : ℝ)) * ‖Gamma (zetaPoint ((1 / 2) / 2) (t / 2))‖ := by
    simpa only [show ((1 / 2 : ℝ) / 2) = 1 / 4 by norm_num] using hG
  calc
    _ ≤ _ := mul_le_mul
      (mul_le_mul hpoly hpow (by positivity) (by positivity))
      hG' (norm_nonneg _) (by positivity)
    _ = _ := by ring


theorem inv_zeta_le_of_factor_comparison (A σ t : ℝ) (ht : 0 < t)
    (hsize : ‖xiFactor (zetaPoint σ t)‖ ≤ A * ‖xiFactor (zetaPoint (1 / 2) t)‖)
    (hcenter : 1 / 2 ≤ ‖riemannZeta (zetaPoint (1 / 2) t)‖)
    (hmon : ‖xiFactor (zetaPoint (1 / 2) t) * riemannZeta (zetaPoint (1 / 2) t)‖ ≤
      ‖xiFactor (zetaPoint σ t) * riemannZeta (zetaPoint σ t)‖) :
    riemannZeta (zetaPoint σ t) ≠ 0 ∧ ‖(riemannZeta (zetaPoint σ t))⁻¹‖ ≤ 2 * A := by
  have hs0 : zetaPoint (1 / 2) t ≠ 0 := by
    intro h
    have h' := congrArg Complex.im h
    rw [zetaPoint_im, zero_im] at h'
    linarith
  have hs1 : zetaPoint (1 / 2) t - 1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.im h
    rw [sub_im, zetaPoint_im, one_im, sub_zero, zero_im] at h'
    linarith
  have hg := Gammaℝ_ne_zero_of_re_pos (s := zetaPoint (1 / 2) t) (by rw [zetaPoint_re]; norm_num)
  have hk : 0 < ‖xiFactor (zetaPoint (1 / 2) t)‖ :=
    norm_pos_iff.mpr (mul_ne_zero (div_ne_zero (mul_ne_zero hs0 hs1) two_ne_zero) hg)
  rw [norm_mul, norm_mul] at hmon
  have hle : ‖xiFactor (zetaPoint (1 / 2) t)‖ * (1 / 2) ≤
      (A * ‖xiFactor (zetaPoint (1 / 2) t)‖) * ‖riemannZeta (zetaPoint σ t)‖ :=
    (mul_le_mul_of_nonneg_left hcenter hk.le).trans
      (hmon.trans (mul_le_mul_of_nonneg_right hsize (norm_nonneg _)))
  have hb : (1 : ℝ) / 2 ≤ A * ‖riemannZeta (zetaPoint σ t)‖ := by
    apply le_of_mul_le_mul_left _ hk
    linarith only [hle]
  have hζ : riemannZeta (zetaPoint σ t) ≠ 0 := by
    intro h
    rw [h, norm_zero, mul_zero] at hb
    linarith
  refine ⟨hζ, ?_⟩
  rw [norm_inv, ← one_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr hζ)).mpr
  linarith only [hb]

end MertensBarrier

open Complex Set Filter
open scoped Topology Interval

namespace MertensBarrier

theorem simple_zero_pole_split {f W : ℂ → ℂ} {p : ℂ}
    (hf : AnalyticAt ℂ f p) (hW : AnalyticAt ℂ W p)
    (hf0 : f p = 0) (hf' : deriv f p ≠ 0) :
    ∃ e : ℂ → ℂ, AnalyticAt ℂ e p ∧
      ∀ z : ℂ, z ≠ p → W z / f z = (W p / deriv f p) / (z - p) + e z := by
  let g : ℂ → ℂ := fun z => W z / dslope f p z
  have hg : AnalyticAt ℂ g p := hW.fun_div (hf.dslope p) (by simpa only [dslope_same])
  refine ⟨dslope g p, hg.dslope p, ?_⟩
  intro z hz
  have hdiff : z - p ≠ 0 := sub_ne_zero.mpr hz
  have hfactor : f z = (z - p) * dslope f p z := by
    simpa only [smul_eq_mul, hf0, sub_zero] using (sub_smul_dslope f p z).symm
  have hsplit : (z - p) * dslope g p z = g z - g p := by
    simpa only [smul_eq_mul] using sub_smul_dslope g p z
  calc
    W z / f z = g z / (z - p) := by
      rw [hfactor, div_mul_eq_div_div_swap]
    _ = g p / (z - p) + dslope g p z := by
      apply (div_eq_iff hdiff).2
      rw [add_mul, div_mul_cancel₀ _ hdiff, mul_comm (dslope g p z), hsplit]
      ring
    _ = (W p / deriv f p) / (z - p) + dslope g p z := by
      simp only [g, dslope_same]


noncomputable def zetaRectBdInt (a b c d : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ x : ℝ in a..b, f (x + c * I)) - (∫ x : ℝ in a..b, f (x + d * I)) +
    I * (∫ y : ℝ in c..d, f (b + y * I)) - I * (∫ y : ℝ in c..d, f (a + y * I))

theorem rectangle_inverse_zeta_weighted
    (residue_theorem : ∀ (f : ℂ → ℂ) (a b c d : ℝ) (S : Finset ℂ) (r : ℂ → ℂ),
      a < b → c < d → (∀ p ∈ S, a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d) →
      DifferentiableOn ℂ f ((Icc a b ×ℂ Icc c d) \ S) →
      (∀ p ∈ S, ∃ e : ℂ → ℂ, AnalyticAt ℂ e p ∧
        ∀ᶠ z in 𝓝[≠] p, f z = r p / (z - p) + e z) →
      zetaRectBdInt a b c d f = 2 * Real.pi * I * ∑ p ∈ S, r p)
    (simple : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → deriv riemannZeta ρ ≠ 0)
    (W : ℂ → ℂ) (hW : Differentiable ℂ W) (B H : ℝ) (hB : 0 < B) (hBH : B < H)
    (hNe : ∀ s : ℂ, 0 < s.re → s.re < 1 → (s.im = B ∨ s.im = H) → riemannZeta s ≠ 0) :
    ∃ Z : Finset ℂ,
      (∀ z : ℂ, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ B < z.im ∧ z.im < H ∧ riemannZeta z = 0) ∧
      zetaRectBdInt (-(1 / 2)) (3 / 2) B H (fun z => W z / riemannZeta z) =
        2 * Real.pi * I * ∑ z ∈ Z, W z / deriv riemannZeta z := by
  classical
  let S : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ B < z.im ∧ z.im < H ∧ riemannZeta z = 0}
  have hcompact : IsCompact (Icc (0 : ℝ) 1 ×ℂ Icc B H) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hf : S.Finite := hcompact.inter_riemannZetaZeros_finite.subset
    (fun z hz => ⟨⟨⟨hz.1.le, hz.2.1.le⟩, ⟨hz.2.2.1.le, hz.2.2.2.1.le⟩⟩, hz.2.2.2.2⟩)
  let Z := hf.toFinset
  have hm (z : ℂ) : z ∈ Z ↔ z ∈ S := Set.Finite.mem_toFinset hf
  refine ⟨Z, hm, ?_⟩
  apply residue_theorem _ _ _ _ _ _ _ (by norm_num) hBH
  · intro z hz
    have h := (hm z).1 hz
    exact ⟨by linarith [h.1], by linarith [h.2.1], h.2.2.1, h.2.2.2.1⟩
  · intro z hz
    obtain ⟨hzrect, hzZ⟩ := hz
    have hloc : B ≤ z.im ∧ z.im ≤ H := hzrect.2
    have hz1 : z ≠ 1 := by
      intro e
      have : z.im = 0 := by simp [e]
      linarith [hloc.1]
    have hzNe : riemannZeta z ≠ 0 := by
      intro hz0
      have hr0 : 0 < z.re := by
        by_contra! h
        obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos h).mp hz0
        have : z.im = 0 := by simp [hn]
        linarith [hloc.1]
      have hr1 : z.re < 1 := lt_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h hz0)
      have hi0 : B < z.im :=
        hloc.1.lt_of_ne (fun e => hNe z hr0 hr1 (Or.inl e.symm) hz0)
      have hi1 : z.im < H :=
        hloc.2.lt_of_ne (fun e => hNe z hr0 hr1 (Or.inr e) hz0)
      exact hzZ ((hm z).2 ⟨hr0, hr1, hi0, hi1, hz0⟩)
    exact ((hW z).fun_div (differentiableAt_riemannZeta hz1) hzNe).differentiableWithinAt
  · intro z hz
    obtain ⟨h0, h1, hB', _, hZ⟩ := (hm z).1 hz
    have hz1 : z ≠ 1 := by
      intro e
      have : z.im = 0 := by simp [e]
      linarith
    obtain ⟨g, hg, hEq⟩ := simple_zero_pole_split (analyticOn_riemannZeta z hz1)
      (hW.analyticAt z) hZ (simple z h0 h1 hZ)
    exact ⟨g, hg, Filter.Eventually.mono self_mem_nhdsWithin hEq⟩

end MertensBarrier

open Complex Set
open scoped ComplexConjugate

namespace MertensBarrier

noncomputable def xiNumeratorFactor (s : ℂ) : ℂ :=
  (s * (s - 1) / 2) * Gammaℝ s

noncomputable def zetaHorizontalLine (t x : ℝ) : ℂ :=
  ((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * Complex.I

private theorem horizontal_im (t x : ℝ) :
    (zetaHorizontalLine t x).im = t := by
  simp [zetaHorizontalLine]

private theorem horizontal_re (t x : ℝ) :
    (zetaHorizontalLine t x).re = 1 / 2 + x := by
  simp [zetaHorizontalLine]

private theorem gamma_factor_ne_zero_of_im {s : ℂ} (hs : s.im ≠ 0) : Gammaℝ s ≠ 0 := by
  intro hz
  obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hz
  exact hs (by simp [hn])

private theorem xi_product_eq (s : ℂ) (hs : s.im ≠ 0) :
    xiNumeratorFactor s * riemannZeta s = (s * (s - 1) / 2) * completedRiemannZeta s := by
  have hs0 : s ≠ 0 := by
    intro h
    exact hs (by simp [h])
  rw [xiNumeratorFactor, riemannZeta_def_of_ne_zero hs0, mul_assoc, mul_comm (Gammaℝ s),
    div_mul_cancel₀ _ (gamma_factor_ne_zero_of_im hs)]

private theorem horizontal_norm_right
    (hRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2)
    (hDeriv : ∀ u t : ℝ, 0 < u → t ≠ 0 →
      HasDerivAt (fun x => Real.log ‖xiNumeratorFactor (zetaHorizontalLine t x) *
        riemannZeta (zetaHorizontalLine t x)‖)
        (∑' ρ : {s : ℂ // 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0},
          (analyticOrderNatAt riemannZeta ρ.1 : ℝ) *
            (u / (u ^ 2 + (t - ρ.1.im) ^ 2))) u)
    {t x : ℝ} (ht : t ≠ 0) (hx : 0 ≤ x) (hz : riemannZeta (zetaHorizontalLine t 0) ≠ 0) :
    ‖xiNumeratorFactor (zetaHorizontalLine t 0) * riemannZeta (zetaHorizontalLine t 0)‖ ≤
      ‖xiNumeratorFactor (zetaHorizontalLine t x) * riemannZeta (zetaHorizontalLine t x)‖ := by
  let f : ℝ → ℝ := fun y =>
    Real.log ‖xiNumeratorFactor (zetaHorizontalLine t y) * riemannZeta (zetaHorizontalLine t y)‖
  have him (y : ℝ) : (zetaHorizontalLine t y).im ≠ 0 := by rwa [horizontal_im]
  have factor_ne (y : ℝ) : xiNumeratorFactor (zetaHorizontalLine t y) ≠ 0 := by
    have h0 : zetaHorizontalLine t y ≠ 0 := by
      intro h
      exact him y (by simp [h])
    have h1 : zetaHorizontalLine t y ≠ 1 := by
      intro h
      exact him y (by simp [h])
    unfold xiNumeratorFactor
    exact mul_ne_zero (div_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) (by norm_num))
      (gamma_factor_ne_zero_of_im (him y))
  have hprod0 : xiNumeratorFactor (zetaHorizontalLine t 0) *
      riemannZeta (zetaHorizontalLine t 0) ≠ 0 := mul_ne_zero (factor_ne 0) hz
  have hcont0 : ContinuousAt f 0 := by
    let s := zetaHorizontalLine t 0
    have hcLine : ContinuousAt (zetaHorizontalLine t) 0 := by
      unfold zetaHorizontalLine
      fun_prop
    have h0 : s ≠ 0 := by
      intro h
      exact him 0 (show s.im = 0 by simp [h])
    have h1 : s ≠ 1 := by
      intro h
      exact him 0 (show s.im = 0 by simp [h])
    have hc : ContinuousAt (fun w : ℂ => (w * (w - 1) / 2) * completedRiemannZeta w) s :=
      (((continuousAt_id.mul (continuousAt_id.sub continuousAt_const)).div_const _).mul
        (differentiableAt_completedZeta h0 h1).continuousAt)
    have hpos : ‖(s * (s - 1) / 2) * completedRiemannZeta s‖ ≠ 0 := by
      rw [← xi_product_eq s (him 0)]
      exact norm_ne_zero_iff.mpr hprod0
    have he : f = fun y => Real.log ‖(zetaHorizontalLine t y *
        (zetaHorizontalLine t y - 1) / 2) * completedRiemannZeta (zetaHorizontalLine t y)‖ := by
      funext y
      exact congrArg (fun w : ℂ => Real.log ‖w‖) (xi_product_eq _ (him y))
    rw [he]
    have hc' : ContinuousAt (fun y : ℝ => ‖(zetaHorizontalLine t y *
        (zetaHorizontalLine t y - 1) / 2) * completedRiemannZeta (zetaHorizontalLine t y)‖) 0 :=
      (hc.comp (f := zetaHorizontalLine t)
        (g := fun w : ℂ => (w * (w - 1) / 2) * completedRiemannZeta w) hcLine).norm
    exact ContinuousAt.comp (g := Real.log) (Real.continuousAt_log hpos) hc'
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro y hy
      rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | h
      · exact hcont0.continuousWithinAt
      · exact (hDeriv y t h ht).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      intro y hy
      exact (hDeriv y t hy ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro y hy
      rw [(hDeriv y t hy ht).deriv]
      exact tsum_nonneg (fun ρ =>
        mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mem_Ioi.mp hy).le (by positivity)))
  have hlog := hmono (mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)) (mem_Ici.mpr hx) hx
  have hzx : riemannZeta (zetaHorizontalLine t x) ≠ 0 := by
    rcases eq_or_lt_of_le hx with rfl | hx'
    · exact hz
    · by_cases hs : (zetaHorizontalLine t x).re < 1
      · intro hzero
        have hsr : 0 < (zetaHorizontalLine t x).re := by rw [horizontal_re]; linarith
        have h := hRH _ hsr hs hzero
        rw [horizontal_re] at h
        linarith
      · exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt hs)
  exact (Real.log_le_log_iff (norm_pos_iff.mpr hprod0)
    (norm_pos_iff.mpr (mul_ne_zero (factor_ne x) hzx))).mp hlog

private theorem horizontal_norm_reflect (t x : ℝ) (ht : t ≠ 0) :
    ‖xiNumeratorFactor (zetaHorizontalLine t (-x)) * riemannZeta (zetaHorizontalLine t (-x))‖ =
      ‖xiNumeratorFactor (zetaHorizontalLine t x) * riemannZeta (zetaHorizontalLine t x)‖ := by
  have him (y : ℝ) : (zetaHorizontalLine t y).im ≠ 0 := by rwa [horizontal_im]
  have he : zetaHorizontalLine t (-x) = 1 - conj (zetaHorizontalLine t x) := by
    apply Complex.ext
    · simp only [horizontal_re, sub_re, one_re, conj_re]
      ring
    · simp only [horizontal_im, sub_im, one_im, conj_im, zero_sub, neg_neg]
  have hquad (z : ℂ) : (1 - z) * (1 - z - 1) / 2 = z * (z - 1) / 2 := by ring
  rw [xi_product_eq _ (him (-x)), xi_product_eq _ (him x), he, hquad,
    completedRiemannZeta_one_sub, completedRiemannZeta_conj]
  rw [← norm_conj ((zetaHorizontalLine t x * (zetaHorizontalLine t x - 1) / 2) *
    completedRiemannZeta (zetaHorizontalLine t x))]
  simp only [map_mul, map_div₀, map_sub, map_one, map_ofNat]

theorem horizontal_numerator_norm_le
    (hRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2)
    (hDeriv : ∀ u t : ℝ, 0 < u → t ≠ 0 →
      HasDerivAt (fun x => Real.log ‖xiNumeratorFactor (zetaHorizontalLine t x) *
        riemannZeta (zetaHorizontalLine t x)‖)
        (∑' ρ : {s : ℂ // 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0},
          (analyticOrderNatAt riemannZeta ρ.1 : ℝ) *
            (u / (u ^ 2 + (t - ρ.1.im) ^ 2))) u)
    {t x : ℝ} (ht : t ≠ 0) (hz : riemannZeta (zetaHorizontalLine t 0) ≠ 0) :
    ‖xiNumeratorFactor (zetaHorizontalLine t 0) * riemannZeta (zetaHorizontalLine t 0)‖ ≤
      ‖xiNumeratorFactor (zetaHorizontalLine t x) * riemannZeta (zetaHorizontalLine t x)‖ := by
  rcases le_or_gt 0 x with hx | hx
  · exact horizontal_norm_right hRH hDeriv ht hx hz
  · have h := horizontal_norm_right hRH hDeriv ht (neg_nonneg.mpr hx.le) hz
    rwa [horizontal_norm_reflect t x ht] at h

end MertensBarrier

open Complex Set Filter
open scoped Topology Interval MeasureTheory

namespace MertensBarrier

theorem differentiable_moebiusMollifier (N : ℕ) :
    Differentiable ℂ (moebiusMollifier N) := by
  classical
  unfold moebiusMollifier
  apply Differentiable.fun_sum
  intro n _
  by_cases hn : n = 0
  · simp [hn]
  simp only [LSeries.term_of_ne_zero hn]
  apply (differentiable_const (moebiusCoefficients n)).div
    (differentiable_id.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn)))
  intro s
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn))

theorem moebiusMollifier_one_sub_differentiable (N : ℕ) :
    Differentiable ℂ (fun s => moebiusMollifier N (1 - s)) :=
  (differentiable_moebiusMollifier N).comp ((differentiable_const (1 : ℂ)).sub differentiable_id)

noncomputable def weightedReciprocal (N : ℕ) (s : ℂ) : ℂ :=
  moebiusMollifier N (1 - s) / riemannZeta s

theorem weightedReciprocal_horizontal_bound (N : ℕ) (t A : ℝ) (_hA : 0 ≤ A)
    (hz : ∀ σ ∈ Icc (-(1 / 2 : ℝ)) (3 / 2),
      riemannZeta (zetaPoint σ t) ≠ 0 ∧ ‖(riemannZeta (zetaPoint σ t))⁻¹‖ ≤ A) :
    ‖∫ σ : ℝ in -(1 / 2)..(3 / 2), weightedReciprocal N (zetaPoint σ t)‖ ≤
      2 * ((N : ℝ)^2 * A) := by
  have hnorm : ∀ σ ∈ Icc (-(1 / 2 : ℝ)) (3 / 2),
      ‖weightedReciprocal N (zetaPoint σ t)‖ ≤ (N : ℝ)^2 * A := by
    intro σ hσ
    rw [weightedReciprocal, div_eq_mul_inv, norm_mul]
    exact mul_le_mul (mollifier_norm_le_N_sq _ _ (by
      simp only [sub_re, one_re, zetaPoint_re]
      linarith [hσ.2])) (hz σ hσ).2 (norm_nonneg _) (by positivity)
  calc
    _ ≤ (N : ℝ)^2 * A * |(3 / 2 : ℝ) - -(1 / 2)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx =>
        hnorm x (by simpa only [Set.uIcc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 3 / 2)]
          using Set.uIoc_subset_uIcc hx))
    _ = _ := by
      rw [show (3 / 2 : ℝ) - -(1 / 2) = 2 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]

theorem weightedReciprocal_left_point_bound (N : ℕ) (t : ℝ) (ht : 0 < t) :
    ‖weightedReciprocal N (zetaPoint (-(1 / 2)) t)‖ ≤
      (2 * Real.pi * absoluteMoebiusBound^2) / t := by
  let s := zetaPoint (3 / 2) (-t)
  have hsr : s.re = 3 / 2 := zetaPoint_re _ _
  have href : zetaPoint (-(1 / 2)) t = 1 - s := by
    apply Complex.ext <;> simp [s, zetaPoint] <;> norm_num
  have hσ : 3 / 2 ≤ (1 - zetaPoint (-(1 / 2)) t).re := by
    simp [zetaPoint_re]
    norm_num
  have hs1 : t ≤ ‖1 - s‖ := by
    simpa [s, zetaPoint_im, abs_of_pos ht] using Complex.abs_im_le_norm (1 - s)
  have hz1 : 0 < ‖riemannZeta s‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_le_re (by linarith))
  have hp := Real.pi_pos
  rw [weightedReciprocal, norm_div, href, zeta_norm_reflection_at_three_halves s hsr]
  have hW : ‖moebiusMollifier N (1 - (1 - s))‖ ≤ absoluteMoebiusBound := by
    rw [sub_sub_cancel]
    exact mollifier_norm_le_abs _ _ hsr.ge
  have hL := inv_zeta_norm_le_abs s hsr.ge
  rw [norm_inv, ← one_div] at hL
  rw [div_div_eq_mul_div]
  calc
    _ ≤ absoluteMoebiusBound * (2 * Real.pi) / (‖riemannZeta s‖ * t) := by
      exact div_le_div₀ (mul_nonneg absoluteMoebiusBound_nonneg (by positivity))
        (mul_le_mul_of_nonneg_right hW (by positivity))
        (mul_pos hz1 ht) (mul_le_mul_of_nonneg_left hs1 hz1.le)
    _ = (2 * Real.pi * absoluteMoebiusBound) * (1 / ‖riemannZeta s‖) / t := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ ht.le
      have hC : 0 ≤ 2 * Real.pi * absoluteMoebiusBound :=
        mul_nonneg (by positivity) absoluteMoebiusBound_nonneg
      simpa only [pow_two, mul_assoc] using mul_le_mul_of_nonneg_left hL hC

theorem weightedReciprocal_left_bound (N : ℕ) (B H : ℝ) (hB : 0 < B) (hBH : B ≤ H) :
    ‖∫ t : ℝ in B..H, weightedReciprocal N (zetaPoint (-(1 / 2)) t)‖ ≤
      (2 * Real.pi * absoluteMoebiusBound^2) * ((H - B) / B) := by
  let C := 2 * Real.pi * absoluteMoebiusBound^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ C / B * |H - B| := intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t ht => by
        rw [Set.uIoc_of_le hBH] at ht
        exact (weightedReciprocal_left_point_bound N t (hB.trans ht.1)).trans
          (div_le_div_of_nonneg_left hC hB ht.1.le))
    _ = _ := by rw [abs_of_nonneg (sub_nonneg.mpr hBH)]; dsimp [C]; ring

end MertensBarrier

namespace MertensBarrier

noncomputable def squareMoebiusMean (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, (ArithmeticFunction.moebius n : ℝ)^2 / (n : ℝ)

theorem squareMoebiusMean_nonneg (N : ℕ) : 0 ≤ squareMoebiusMean N :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem norm_numerator_diagonal (N : ℕ) (B H : ℝ) (hBH : B ≤ H) :
    ‖((H - B : ℝ) : ℂ) * ∑ n ∈ Finset.range N, moebiusCoefficients n^2 / (n : ℂ)‖ =
      (H - B) * squareMoebiusMean N := by
  have heq : ∑ n ∈ Finset.range N, moebiusCoefficients n^2 / (n : ℂ) =
      (squareMoebiusMean N : ℂ) := by
    push_cast [squareMoebiusMean]
    rfl
  rw [heq, ← ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hBH) (squareMoebiusMean_nonneg N))]

set_option maxHeartbeats 1000000 in
theorem weightedReciprocal_right_bound (N : ℕ) (B H : ℝ) (hBH : B ≤ H) :
    (H - B) * squareMoebiusMean N ≤
      ‖∫ t : ℝ in B..H, weightedReciprocal N (zetaPoint (3 / 2) t)‖ +
        4 * (N : ℝ)^3 * absoluteMoebiusBound := by
  let D : ℂ := ((H - B : ℝ) : ℂ) * ∑ n ∈ Finset.range N, moebiusCoefficients n^2 / (n : ℂ)
  let J : ℂ := ∫ t : ℝ in B..H, weightedReciprocal N (zetaPoint (3 / 2) t)
  have he : ‖J - D‖ ≤ 4 * (N : ℝ)^3 * absoluteMoebiusBound := by
    simpa only [J, D, weightedReciprocal, div_eq_mul_inv, zetaPoint, absoluteMoebiusBound]
      using moebius_mollified_inverse_zeta_mean (σ := 3 / 2) (by norm_num) (by norm_num) hBH N
  rw [← norm_numerator_diagonal N B H hBH]
  change ‖D‖ ≤ ‖J‖ + _
  have h : ‖D‖ ≤ ‖J‖ + ‖J - D‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le J (J - D)
  exact h.trans (add_le_add (le_refl _) he)

theorem right_integral_le_rect (f : ℂ → ℂ) (B H : ℝ) :
    ‖∫ t : ℝ in B..H, f (zetaPoint (3 / 2) t)‖ ≤
      ‖zetaRectBdInt (-(1 / 2)) (3 / 2) B H f‖ +
        ‖∫ σ : ℝ in -(1 / 2)..(3 / 2), f (zetaPoint σ B)‖ +
        ‖∫ σ : ℝ in -(1 / 2)..(3 / 2), f (zetaPoint σ H)‖ +
        ‖∫ t : ℝ in B..H, f (zetaPoint (-(1 / 2)) t)‖ := by
  let D := zetaRectBdInt (-(1 / 2)) (3 / 2) B H f
  let L := ∫ t : ℝ in B..H, f (zetaPoint (-(1 / 2)) t)
  let J := ∫ t : ℝ in B..H, f (zetaPoint (3 / 2) t)
  let U := ∫ σ : ℝ in -(1 / 2)..(3 / 2), f (zetaPoint σ H)
  let Q := ∫ σ : ℝ in -(1 / 2)..(3 / 2), f (zetaPoint σ B)
  have h : I * J = D - Q + U + I * L := by
    change _ = (Q - U + I * J - I * L) - Q + U + I * L
    ring
  calc
    ‖J‖ = ‖I * J‖ := by rw [norm_mul, norm_I, one_mul]
    _ = ‖D - Q + U + I * L‖ := congrArg norm h
    _ ≤ ‖D - Q + U‖ + ‖I * L‖ := norm_add_le _ _
    _ ≤ ‖D - Q‖ + ‖U‖ + ‖L‖ := by
      rw [norm_mul, norm_I, one_mul]
      exact add_le_add (norm_add_le (D - Q) U) (le_refl _)
    _ ≤ ‖D‖ + ‖Q‖ + ‖U‖ + ‖L‖ := by
      exact add_le_add (add_le_add (norm_sub_le D Q) (le_refl _)) (le_refl _)

theorem weightedReciprocal_residue_bound (N : ℕ) (B H : ℝ) (hB : 0 < B) (hBH : B ≤ H)
    (A_B A_H : ℝ) (hAB : 0 ≤ A_B) (hAH : 0 ≤ A_H)
    (hBz : ∀ σ ∈ Icc (-(1 / 2 : ℝ)) (3 / 2),
      riemannZeta (zetaPoint σ B) ≠ 0 ∧ ‖(riemannZeta (zetaPoint σ B))⁻¹‖ ≤ A_B)
    (hHz : ∀ σ ∈ Icc (-(1 / 2 : ℝ)) (3 / 2),
      riemannZeta (zetaPoint σ H) ≠ 0 ∧ ‖(riemannZeta (zetaPoint σ H))⁻¹‖ ≤ A_H)
    (r : ℂ)
    (heq : zetaRectBdInt (-(1 / 2)) (3 / 2) B H (weightedReciprocal N) =
      2 * Real.pi * I * r) :
    (H - B) * squareMoebiusMean N ≤
      2 * Real.pi * ‖r‖ + 2 * ((N : ℝ)^2 * A_B) + 2 * ((N : ℝ)^2 * A_H) +
        (2 * Real.pi * absoluteMoebiusBound^2) * ((H - B) / B) +
        4 * (N : ℝ)^3 * absoluteMoebiusBound := by
  have h := right_integral_le_rect (weightedReciprocal N) B H
  rw [heq, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, norm_I, mul_one] at h
  have hB' := weightedReciprocal_horizontal_bound N B A_B hAB hBz
  have hH' := weightedReciprocal_horizontal_bound N H A_H hAH hHz
  have hL := weightedReciprocal_left_bound N B H hB hBH
  have hR := weightedReciprocal_right_bound N B H hBH
  linarith only [h, hB', hH', hL, hR]

end MertensBarrier

namespace MertensBarrier

theorem select_short_mollifier_for_errors (A B C ε : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ T₀ : ℝ, 20 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      ∃ N : ℕ, N = ⌊T ^ (1 / 16 : ℝ)⌋₊ ∧ 2 ≤ N ∧
        1 ≤ Real.log T ∧ Real.log T / 32 ≤ Real.log ((N - 1 : ℕ) : ℝ) ∧
        Real.log (N : ℝ) ≤ Real.log T ∧ (N : ℝ) ^ 3 ≤ T ∧ (N : ℝ) ^ 4 ≤ T ∧
        A * (Real.sqrt T * (N : ℝ) ^ 2) + B * (N : ℝ) ^ 3 + C ≤ ε * T := by
  let Q : ℝ := max 2 ((A + B + C) / ε)
  have hQ : 2 ≤ Q := le_max_left _ _
  have hQT : (20 : ℝ) ≤ Q ^ 32 := calc
    _ ≤ (2 : ℝ) ^ 32 := by norm_num
    _ ≤ _ := by gcongr
  refine ⟨Q ^ 32, hQT, ?_⟩
  intro T hT
  have hT0 : 0 < T := by linarith
  let q : ℝ := T ^ (1 / 32 : ℝ)
  have hq0 : 0 < q := Real.rpow_pos_of_pos hT0 _
  have hqpow : q ^ 32 = T := by
    dsimp only [q]
    rw [← Real.rpow_mul_natCast hT0.le]
    norm_num
  have hqQ : Q ≤ q := by
    apply le_of_pow_le_pow_left₀ (n := 32) (by norm_num) hq0.le
    rwa [hqpow]
  have hq2 : 2 ≤ q := hQ.trans hqQ
  have hq1 : 1 ≤ q := by linarith
  have hqlog : Real.log q = Real.log T / 32 := by
    dsimp only [q]
    rw [Real.log_rpow hT0]
    ring
  have hlog : 1 ≤ Real.log T := by
    have h := Real.log_le_log (show 0 < (2 : ℝ) by norm_num) hq2
    linarith [Real.log_two_gt_d9]
  let N : ℕ := ⌊q ^ 2⌋₊
  have hNdef : N = ⌊T ^ (1 / 16 : ℝ)⌋₊ := by
    unfold N q
    congr 1
    rw [← Real.rpow_mul_natCast hT0.le]
    norm_num
  have hNle : (N : ℝ) ≤ q ^ 2 := Nat.floor_le (sq_nonneg q)
  have hNlt : q ^ 2 < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hqgap : q + 2 ≤ q ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq2) (show 0 ≤ q + 1 by linarith)]
  have hN2 : 2 ≤ N := by
    exact_mod_cast (show (2 : ℝ) ≤ (N : ℝ) by linarith)
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN1
  have hqN : q ≤ ((N - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hN1, Nat.cast_one]
    linarith
  have hlogNminus : Real.log T / 32 ≤ Real.log ((N - 1 : ℕ) : ℝ) :=
    hqlog ▸ Real.log_le_log hq0 hqN
  have hNpow (k : ℕ) : (N : ℝ) ^ k ≤ q ^ (2 * k) := by
    rw [pow_mul]
    gcongr
  have hNlog : Real.log (N : ℝ) ≤ Real.log T :=
    Real.log_le_log hNpos (hNle.trans (hqpow ▸ pow_le_pow_right₀ hq1 (by norm_num : 2 ≤ 32)))
  have hNcube : (N : ℝ) ^ 3 ≤ T :=
    (hNpow 3).trans (hqpow ▸ pow_le_pow_right₀ hq1 (by norm_num : 2 * 3 ≤ 32))
  have hNfour : (N : ℝ) ^ 4 ≤ T :=
    (hNpow 4).trans (hqpow ▸ pow_le_pow_right₀ hq1 (by norm_num : 2 * 4 ≤ 32))
  have hqC : A + B + C ≤ ε * q := by
    have h := le_max_right (2 : ℝ) ((A + B + C) / ε)
    have hh := (div_le_iff₀ hε).mp (h.trans hqQ)
    linarith
  have hsqrt : Real.sqrt T = q ^ 16 := by
    have h := Real.sqrt_sq (show 0 ≤ q ^ 16 by positivity)
    rw [show (q ^ 16) ^ 2 = T by rw [← hqpow]; ring] at h
    exact h
  have herrA : Real.sqrt T * (N : ℝ) ^ 2 ≤ q ^ 31 := calc
    _ ≤ q ^ 16 * q ^ (2 * 2) := by rw [hsqrt]; gcongr; exact hNpow 2
    _ = q ^ 20 := by ring
    _ ≤ _ := pow_le_pow_right₀ hq1 (by norm_num)
  have herrB : (N : ℝ) ^ 3 ≤ q ^ 31 :=
    (hNpow 3).trans (pow_le_pow_right₀ hq1 (by norm_num))
  have herrC : 1 ≤ q ^ 31 := one_le_pow₀ hq1
  have herr : A * (Real.sqrt T * (N : ℝ) ^ 2) + B * (N : ℝ) ^ 3 + C ≤ ε * T := calc
    _ ≤ A * q ^ 31 + B * q ^ 31 + C * q ^ 31 := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left herrA hA)
        (mul_le_mul_of_nonneg_left herrB hB)) (le_mul_of_one_le_right hC herrC)
    _ = (A + B + C) * q ^ 31 := by ring
    _ ≤ (ε * q) * q ^ 31 := by gcongr
    _ = ε * T := by rw [← hqpow]; ring
  exact ⟨N, hNdef, hN2, hlog, hlogNminus, hNlog, hNcube, hNfour, herr⟩


end MertensBarrier

namespace MertensBarrier

theorem weightedReciprocal_large_lower {T B H A A_B A_H D diagonal rNorm : ℝ} {N : ℕ}
    (hT : 20 ≤ T) (hlogT : 1 ≤ Real.log T)
    (hB_lower : T / 16 ≤ B) (hB_upper : B ≤ T / 8)
    (hH_lower : T / 4 ≤ H) (hH_upper : H ≤ T / 2)
    (hA_B : A_B ≤ A * Real.sqrt T) (hA_H : A_H ≤ A * Real.sqrt T)
    (hlogN : Real.log T / 32 ≤ Real.log ((N - 1 : ℕ) : ℝ))
    (hdiagonal : Real.log ((N - 1 : ℕ) : ℝ) / 3 ≤ diagonal)
    (hresidue : (H - B) * diagonal ≤
      2 * Real.pi * rNorm + 2 * ((N : ℝ)^2 * A_B) + 2 * ((N : ℝ)^2 * A_H) +
        (2 * Real.pi * D^2) * ((H - B) / B) + 4 * (N : ℝ)^3 * D)
    (herrors : 4 * A * (Real.sqrt T * (N : ℝ)^2) + 4 * D * (N : ℝ)^3 +
      16 * Real.pi * D^2 ≤ T / 1536) :
    (1 / (3072 * Real.pi)) * T * Real.log T ≤ rNorm := by
  have hT_nonneg : 0 ≤ T := by linarith
  have hlogT_nonneg : 0 ≤ Real.log T := by linarith
  have hB_pos : 0 < B := by linarith
  have hlength : T / 8 ≤ H - B := by linarith
  have hdiagonal_lower : Real.log T / 96 ≤ diagonal := by linarith
  have hmain : T * Real.log T / 768 ≤ (H - B) * diagonal := calc
    _ = (T / 8) * (Real.log T / 96) := by ring
    _ ≤ (H - B) * diagonal :=
      mul_le_mul hlength hdiagonal_lower (by positivity : 0 ≤ Real.log T / 96)
        (by linarith)
  have hratio : (H - B) / B ≤ 8 := (div_le_iff₀ hB_pos).2 (by linarith)
  have hleft : (2 * Real.pi * D^2) * ((H - B) / B) ≤ 16 * Real.pi * D^2 := calc
    _ ≤ (2 * Real.pi * D^2) * 8 :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by ring
  have hbottom := mul_le_mul_of_nonneg_left hA_B (sq_nonneg (N : ℝ))
  have htop := mul_le_mul_of_nonneg_left hA_H (sq_nonneg (N : ℝ))
  have hbound : (H - B) * diagonal ≤ 2 * Real.pi * rNorm + T / 1536 := by
    nlinarith only [hresidue, hbottom, htop, hleft, herrors]
  have habsorb : T / 1536 ≤ T * Real.log T / 1536 := by
    have h := mul_le_mul_of_nonneg_left hlogT hT_nonneg
    linarith
  have hremaining : T * Real.log T / 1536 ≤ 2 * Real.pi * rNorm := by
    linarith only [hmain, hbound, habsorb]
  have hpi : 0 < 2 * Real.pi := by positivity
  apply le_of_mul_le_mul_left _ hpi
  calc
    _ = T * Real.log T / 1536 := by
      field_simp [Real.pi_ne_zero]
      ring
    _ ≤ _ := hremaining

end MertensBarrier

namespace MertensBarrier

theorem rect_integral_le_edges (f : ℂ → ℂ) (B H : ℝ) {U V J : ℝ}
    (hB : ∀ σ ∈ Icc (-(1 / 2 : ℝ)) (3 / 2), ‖f (zetaPoint σ B)‖ ≤ U)
    (hH : ∀ σ ∈ Icc (-(1 / 2 : ℝ)) (3 / 2), ‖f (zetaPoint σ H)‖ ≤ V)
    (hR : ‖∫ t : ℝ in B..H, f (zetaPoint (3 / 2) t)‖ ≤ J)
    (hL : ‖∫ t : ℝ in B..H, f (zetaPoint (-(1 / 2)) t)‖ ≤ J) :
    ‖zetaRectBdInt (-(1 / 2)) (3 / 2) B H f‖ ≤ 2 * (U + V + J) := by
  have hhor (t C : ℝ) (hb : ∀ σ ∈ Icc (-(1 / 2 : ℝ)) (3 / 2), ‖f (zetaPoint σ t)‖ ≤ C) :
      ‖∫ σ : ℝ in -(1 / 2)..(3 / 2), f (zetaPoint σ t)‖ ≤ C * 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun σ => f (zetaPoint σ t)) (a := -(1 / 2 : ℝ)) (b := 3 / 2) (C := C)
      (fun x hx => hb x (by simpa only [Set.uIcc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 3 / 2)]
        using Set.uIoc_subset_uIcc hx))
    simpa only [show (3 / 2 : ℝ) - -(1 / 2) = 2 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      using h
  let D := zetaRectBdInt (-(1 / 2)) (3 / 2) B H f
  let L := ∫ t : ℝ in B..H, f (zetaPoint (-(1 / 2)) t)
  let R := ∫ t : ℝ in B..H, f (zetaPoint (3 / 2) t)
  let A := ∫ σ : ℝ in -(1 / 2)..(3 / 2), f (zetaPoint σ B)
  let C := ∫ σ : ℝ in -(1 / 2)..(3 / 2), f (zetaPoint σ H)
  change ‖D‖ ≤ _
  have h₁ : ‖A‖ ≤ U * 2 := hhor B U hB
  have h₂ : ‖C‖ ≤ V * 2 := hhor H V hH
  change ‖R‖ ≤ J at hR
  change ‖L‖ ≤ J at hL
  calc
    ‖D‖ = ‖A - C + I * R - I * L‖ := rfl
    _ ≤ ‖A - C + I * R‖ + ‖I * L‖ := norm_sub_le _ _
    _ ≤ ‖A - C‖ + ‖I * R‖ + ‖I * L‖ := by
      exact add_le_add (norm_add_le (A - C) _) (le_refl _)
    _ ≤ ‖A‖ + ‖C‖ + ‖R‖ + ‖L‖ := by
      simp only [norm_mul, norm_I, one_mul]
      exact add_le_add (add_le_add (norm_sub_le A C) (le_refl _)) (le_refl _)
    _ ≤ _ := by linarith only [h₁, h₂, hR, hL]

theorem residue_square_le_rect_bound (f W : ℂ → ℂ) (B H : ℝ) (N : ℕ)
    (Z : Finset ℂ) (C : ℝ)
    (hW : ∀ z ∈ Z, W z = (‖moebiusMollifier N (1 - z)‖^2 : ℝ))
    (hres : zetaRectBdInt (-(1 / 2)) (3 / 2) B H f = 2 * Real.pi * I * ∑ z ∈ Z, W z)
    (hBound : ‖zetaRectBdInt (-(1 / 2)) (3 / 2) B H f‖ ≤ 2 * C) :
    ∑ z ∈ Z, ‖moebiusMollifier N (1 - z)‖^2 ≤ C := by
  have hS : (∑ z ∈ Z, W z) = ((∑ z ∈ Z, ‖moebiusMollifier N (1 - z)‖^2 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl (fun z hz => by simpa only [Complex.ofReal_pow] using hW z hz)
  rw [hres, hS, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hBound
  have hπ : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hmono := mul_le_mul_of_nonneg_right hπ
    (Finset.sum_nonneg fun z (_ : z ∈ Z) => sq_nonneg ‖moebiusMollifier N (1 - z)‖)
  linarith only [hBound, hmono]

end MertensBarrier

namespace MGHZeta

theorem squarefree_harmonic (N : ℕ) :
    Real.log (N : ℝ) / 3 ≤ ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) ^ 2 / n := by
  classical
  let S := Finset.Icc 1 N
  let U := S.filter Squarefree
  choose e d heq hsf using fun n : ℕ => exists_sq_mul_squarefree n
  let pair : ℕ → ℕ × ℕ := fun n => (e n, d n)
  have hp : Function.Injective pair := by
    intro a b h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change e a = e b at h₁
    change d a = d b at h₂
    rw [← heq a, ← heq b, h₁, h₂]
  have hsub : S.image pair ⊆ S ×ˢ U := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have he1 : 1 ≤ e n := by
      by_contra! h
      have : e n = 0 := by omega
      have he := heq n
      simp [this] at he
      omega
    have hd1 : 1 ≤ d n := by
      by_contra! h
      have : d n = 0 := by omega
      have he := heq n
      simp [this] at he
      omega
    have heg : e n ≤ e n ^ 2 := by
      simpa [pow_two] using Nat.le_mul_of_pos_right (e n) (show 0 < e n by omega)
    have hes : e n ^ 2 ≤ n := by
      calc
        e n ^ 2 ≤ e n ^ 2 * d n := Nat.le_mul_of_pos_right _ (by omega)
        _ = n := heq n
    have hds : d n ≤ n := by
      have hepos : 0 < e n := by omega
      calc
        d n ≤ e n ^ 2 * d n := Nat.le_mul_of_pos_left _ (by positivity)
        _ = n := heq n
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨he1, heg.trans (hes.trans hnN)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hds.trans hnN⟩, hsf n⟩⟩
  have hid : ∑ n ∈ S, (n : ℝ)⁻¹ =
      ∑ p ∈ S.image pair, (1 / (p.1 : ℝ) ^ 2) * (p.2 : ℝ)⁻¹ := by
    rw [Finset.sum_image hp.injOn]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h := congrArg (Nat.cast : ℕ → ℝ) (heq n)
    push_cast at h
    change (n : ℝ)⁻¹ = (1 / (e n : ℝ) ^ 2) * (d n : ℝ)⁻¹
    rw [← h, mul_inv, one_div]
  have hb : (∑ k ∈ S, 1 / (k : ℝ) ^ 2) ≤ 3 := by
    have hu := hasSum_zeta_two.summable.sum_le_tsum S (fun k _ => by positivity)
    rw [hasSum_zeta_two.tsum_eq] at hu
    exact hu.trans (by
      have hp := mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le)
        (by positivity : (0 : ℝ) ≤ 4 + Real.pi)
      nlinarith only [hp])
  have hh : Real.log (N : ℝ) ≤ ∑ n ∈ S, (n : ℝ)⁻¹ := by
    have hm := log_add_one_le_harmonic N
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hm
    change Real.log ((N + 1 : ℕ) : ℝ) ≤ ∑ n ∈ S, (n : ℝ)⁻¹ at hm
    by_cases hN : N = 0
    · simp [hN, S]
    · refine (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hN) ?_).trans hm
      exact_mod_cast (Nat.le_succ N)
  have hcoef : ∑ n ∈ U, (n : ℝ)⁻¹ =
      ∑ n ∈ S, (ArithmeticFunction.moebius n : ℝ) ^ 2 / n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : Squarefree n
    · rw [ite_eq_left hn, ← Int.cast_pow, ArithmeticFunction.moebius_sq_eq_one_of_squarefree hn]
      simp [one_div]
    · simp [hn, ArithmeticFunction.moebius_eq_zero_of_not_squarefree]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
  calc
    Real.log (N : ℝ) ≤ ∑ n ∈ S, (n : ℝ)⁻¹ := hh
    _ = ∑ p ∈ S.image pair, (1 / (p.1 : ℝ) ^ 2) * (p.2 : ℝ)⁻¹ := hid
    _ ≤ ∑ p ∈ S ×ˢ U, (1 / (p.1 : ℝ) ^ 2) * (p.2 : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (∑ k ∈ S, 1 / (k : ℝ) ^ 2) * ∑ n ∈ U, (n : ℝ)⁻¹ := by
      rw [Finset.sum_product, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ ≤ 3 * ∑ n ∈ U, (n : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by rw [hcoef, mul_comm]

private lemma squarefree_diagonal_lower (N : ℕ) :
    Real.log (N : ℝ) / 3 ≤
      (∑ n ∈ Finset.range (N + 1), (ArithmeticFunction.moebius n : ℂ) ^ 2 / n).re := by
  have hS : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hS, Finset.sum_insert (by simp)]
  simp only [Nat.cast_zero, div_zero, zero_add, Complex.re_sum]
  convert squarefree_harmonic N using 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_intCast, ← Complex.ofReal_pow,
    ← Complex.ofReal_div, Complex.ofReal_re]

private lemma squarefree_harmonic_range (K : ℕ) (hK : 1 ≤ K) :
    Real.log ((K - 1 : ℕ) : ℝ) / 3 ≤
      ∑ n ∈ Finset.range K, (ArithmeticFunction.moebius n : ℝ) ^ 2 / n := by
  have hS : Finset.range K = insert 0 (Finset.Icc 1 (K - 1)) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hS, Finset.sum_insert (by simp), Nat.cast_zero, div_zero, zero_add]
  exact squarefree_harmonic (K - 1)

end MGHZeta

open private Complex.riemannXi Complex.riemannXi_zero Complex.differentiable_riemannXi
  from Conjectures.NegMoments.ZetaHadamardVerticalDeriv

namespace MertensBarrier

noncomputable abbrev contourXi : ℂ → ℂ := Complex.riemannXi

theorem contourXi_differentiable : Differentiable ℂ contourXi :=
  Complex.differentiable_riemannXi

theorem contourXi_zero : contourXi 0 = 1 / 2 := Complex.riemannXi_zero

end MertensBarrier

open Complex Set Filter
open scoped ComplexOrder

namespace MGHZeta

def zeros (T : ℝ) : Set ℂ :=
  {z | 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im ≤ T ∧ riemannZeta z = 0}

private theorem zeros_finite (T : ℝ) : (zeros T).Finite := by
  have h : IsCompact (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) T) :=
    isCompact_Icc.reProdIm isCompact_Icc
  refine h.inter_riemannZetaZeros_finite.subset ?_
  rintro z ⟨h₁, h₂, h₃, h₄, hz⟩
  exact ⟨⟨⟨h₁.le, h₂.le⟩, ⟨h₃.le, h₄⟩⟩, hz⟩

private noncomputable def moment (T : ℝ) : ℝ :=
  ∑' z : zeros T, ‖deriv riemannZeta z.1‖ ^ (-2 : ℝ)

private theorem moment_mono : Monotone moment := by
  intro S T hST
  let : Finite (zeros S) := (zeros_finite S).to_subtype
  let : Finite (zeros T) := (zeros_finite T).to_subtype
  let e : zeros S → zeros T := fun ⟨z, ha, hb, hp, hS, hz⟩ => ⟨z, ha, hb, hp, hS.trans hST, hz⟩
  have he : Function.Injective e := fun a b h => Subtype.ext (congrArg (fun z : zeros T => z.1) h)
  exact Summable.tsum_le_tsum_of_inj e he (fun _ _ => by positivity)
    (fun _ => le_rfl) (Summable.of_finite) (Summable.of_finite)

private theorem moment_pos (hS : ∀ z : ℂ, 0 < z.re → z.re < 1 →
    riemannZeta z = 0 → deriv riemannZeta z ≠ 0) {T : ℝ}
    (hz : (zeros T).Nonempty) : 0 < moment T := by
  obtain ⟨z, h₁, h₂, h₃, h₄, hz⟩ := hz
  let : Finite (zeros T) := (zeros_finite T).to_subtype
  let z₀ : zeros T := ⟨z, h₁, h₂, h₃, h₄, hz⟩
  let f : zeros T → ℝ := fun s => ‖deriv riemannZeta s.1‖ ^ (-2 : ℝ)
  have hf : Summable f := Summable.of_finite
  have hfz : 0 < f z₀ := Real.rpow_pos_of_pos (norm_pos_iff.mpr (hS z h₁ h₂ hz)) _
  exact hfz.trans_le (hf.le_tsum z₀ (fun _ _ => by dsimp [f]; positivity))

theorem moment_from_eventual
    (hS : ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 →
      deriv riemannZeta z ≠ 0)
    (hzero : (zeros 20).Nonempty)
    (hbig : ∃ a : ℝ, 0 < a ∧ ∀ᶠ T : ℝ in atTop, a * T ≤ moment T) :
    ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, 20 ≤ T → c * T ≤ moment T := by
  obtain ⟨a, ha, hbig⟩ := hbig
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hbig
  let U : ℝ := max 20 T₀
  have hU : 0 < U := (by norm_num : (0 : ℝ) < 20).trans_le (le_max_left _ _)
  have hpos := moment_pos hS hzero
  refine ⟨min a (moment 20 / U), lt_min ha (div_pos hpos hU), fun T hT => ?_⟩
  rcases le_total U T with hUT | hTU
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)).trans
      (hT₀ T ((le_max_right _ _).trans hUT))
  · calc
      _ ≤ (moment 20 / U) * T :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      _ ≤ (moment 20 / U) * U :=
        mul_le_mul_of_nonneg_left hTU (div_nonneg hpos.le hU.le)
      _ = moment 20 := div_mul_cancel₀ _ hU.ne'
      _ ≤ moment T := moment_mono hT

theorem moment_of_finset_weight {T a b L : ℝ} (hT : 0 < T) (hL : 0 < L)
    (ha : 0 < a) (hb : 0 < b) (W : ℂ → ℂ) {Z S : Finset ℂ}
    (hZ : ∀ z ∈ Z, z ∈ zeros T) (hZS : Z ⊆ S)
    (hres : a * T * L ≤ ‖∑ z ∈ Z, W z / deriv riemannZeta z‖)
    (hsq : (∑ z ∈ S, ‖W z‖ ^ 2) ≤ b * T * L ^ 2) :
    (a ^ 2 / b) * T ≤ moment T := by
  classical
  let : Finite (zeros T) := (zeros_finite T).to_subtype
  let f (z : ℂ) : ℝ := ‖deriv riemannZeta z‖⁻¹
  let g (z : ℂ) : ℝ := ‖W z‖
  let e : Z → zeros T := fun z => ⟨z.1, hZ _ z.2⟩
  have he : Function.Injective e := fun x y h =>
    Subtype.ext (congrArg (fun z : zeros T => z.1) h)
  have hmoment : ∑ z ∈ Z, f z ^ 2 ≤ moment T := by
    have hinj := Summable.tsum_le_tsum_of_inj (f := fun z : Z =>
      ‖deriv riemannZeta z.1‖ ^ (-2 : ℝ)) (g := fun z : zeros T =>
      ‖deriv riemannZeta z.1‖ ^ (-2 : ℝ)) e he
      (fun _ _ => by positivity) (fun _ => le_rfl) (Summable.of_finite) (Summable.of_finite)
    rw [tsum_fintype] at hinj
    have heq := Finset.sum_coe_sort Z (fun w => ‖deriv riemannZeta w‖ ^ (-2 : ℝ))
    rw [heq] at hinj
    simpa only [moment, f, Real.rpow_neg (norm_nonneg _), Real.rpow_two, inv_pow] using hinj
  have hsq' : ∑ z ∈ Z, g z ^ 2 ≤ b * T * L ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hZS (fun _ _ _ => sq_nonneg _)).trans hsq
  have hres' : a * T * L ≤ ∑ z ∈ Z, f z * g z := hres.trans
    (by simpa [f, g, norm_div, div_eq_mul_inv, mul_comm] using
      (norm_sum_le Z (fun z => W z / deriv riemannZeta z)))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Z f g
  have H : (a * T * L) ^ 2 ≤ moment T * (b * T * L ^ 2) := calc
    _ ≤ (∑ z ∈ Z, f z * g z) ^ 2 := pow_le_pow_left₀ (by positivity) hres' 2
    _ ≤ _ := hcs
    _ ≤ _ := mul_le_mul hmoment hsq' (by positivity) ((Finset.sum_nonneg
      fun _ _ => sq_nonneg _).trans hmoment)
  have heq : (a ^ 2 / b * T) * (b * T * L ^ 2) = (a * T * L) ^ 2 := by
    field_simp
  exact (mul_le_mul_iff_left₀ (show 0 < b * T * L ^ 2 by positivity)).mp (heq.le.trans H)

end MGHZeta
