import Conjectures.Goldbach.MertensGonekHejhalNegativeMomentsBarrier.FirstZero
import Conjectures.Goldbach.MertensGonekHejhalNegativeMomentsBarrier.Mollifier
import Conjectures.NegMoments.ZetaGuinandWeilInequality
import Conjectures.NegMoments.ZetaUnweightedGoodHeight
import Mathlib

open Complex MeasureTheory Set

namespace MGHZeta

private lemma log_gap_aux {n m N : ℕ} (hn : 0 < n) (hnm : n < m) (hnN : n ≤ N) :
    1 / (2 * (N : ℝ)) ≤ Real.log m - Real.log n := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hn.trans_le hnN
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hn.trans hnm
  have hmn : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
  have hratio : ((n : ℝ) + 1) / n ≤ (m : ℝ) / n :=
    div_le_div_of_nonneg_right hmn hn'.le
  have hlog := Real.log_le_log (by positivity : 0 < ((n : ℝ) + 1) / n) hratio
  have hlog' := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < ((n : ℝ) + 1) / n)
  rw [Real.log_div hm'.ne' hn'.ne'] at hlog
  rw [inv_div] at hlog'
  have hidentity : 1 - (n : ℝ) / (n + 1) = 1 / ((n : ℝ) + 1) := by
    field_simp
    ring
  rw [hidentity] at hlog'
  have hfactor : (n : ℝ) + 1 ≤ 2 * (N : ℝ) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
    linarith
  exact ((one_div_le_one_div_of_le (by positivity) hfactor).trans hlog').trans hlog

private lemma log_gap {n m N : ℕ} (hn : 0 < n) (hm : 0 < m) (hnN : n ≤ N)
    (hne : n ≠ m) : 1 / (2 * (N : ℝ)) ≤ |Real.log n - Real.log m| := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hl := log_gap_aux hn hlt hnN
    linarith [neg_le_abs (Real.log n - Real.log m)]
  · exact (log_gap_aux hm hgt (hgt.le.trans hnN)).trans (le_abs_self _)

private noncomputable def phase (u t : ℝ) : ℂ := Complex.exp (((u : ℂ) * I) * t)

private lemma phase_norm (u t : ℝ) : ‖phase u t‖ = 1 := by
  rw [phase, mul_right_comm (u : ℂ) I (t : ℂ), ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

private lemma phase_int_bound (a b : ℝ) {u : ℝ} (hu : u ≠ 0) :
    ‖∫ t in a..b, phase u t‖ ≤ 2 / |u| := by
  have hne : (u : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hu) I_ne_zero
  simp only [phase, integral_exp_mul_complex hne, norm_div, norm_mul, norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  change ‖phase u b - phase u a‖ ≤ 2
  simpa only [phase_norm, one_add_one_eq_two] using norm_sub_le (phase u b) (phase u a)

private lemma phase_frequency_bound (a b : ℝ) {n m N : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hnN : n ≤ N) (hne : n ≠ m) :
    ‖∫ t in a..b, phase (Real.log n - Real.log m) t‖ ≤ 4 * (N : ℝ) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hn.trans_le hnN
  have hgap := log_gap hn hm hnN hne
  have hnon : 0 < |Real.log n - Real.log m| :=
    (by positivity : 0 < 1 / (2 * (N : ℝ))).trans_le hgap
  have hl : Real.log n - Real.log m ≠ 0 := abs_pos.mp hnon
  apply (phase_int_bound a b hl).trans
  apply (div_le_iff₀ hnon).2
  have h := (div_le_iff₀ (by positivity : 0 < 2 * (N : ℝ))).1 hgap
  nlinarith only [h]


noncomputable def mollifier (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) *
    Complex.exp (-s * (Real.log n : ℂ))

private lemma mollifier_differentiable (N : ℕ) : Differentiable ℂ (mollifier N) := by
  unfold mollifier
  fun_prop

/- The frequency expansion follows Sidon in CentralPrimeAlmostPrimeSeven. -/
private noncomputable def mollifierCoeff (n : ℕ) : ℂ :=
  (ArithmeticFunction.moebius n : ℂ) * (Real.exp (-(1 / 2 : ℝ) * Real.log n) : ℂ)

private lemma mollifier_critical_eq (N : ℕ) (t : ℝ) :
    mollifier N ((1 / 2 : ℂ) + (t : ℂ) * I) =
      ∑ n ∈ Finset.Icc 1 N, mollifierCoeff n * phase (-Real.log n) t := by
  unfold mollifier
  apply Finset.sum_congr rfl
  intro n _
  unfold mollifierCoeff phase
  rw [Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma mollifier_coeff_sq {n : ℕ} (hn : 0 < n) : ‖mollifierCoeff n‖ ^ 2 ≤ (n : ℝ)⁻¹ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  rw [mollifierCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ (Real.exp (-(1 / 2 : ℝ) * Real.log n)) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le).trans_eq (one_mul _)
    _ = (n : ℝ)⁻¹ := by
      rw [pow_two, ← Real.exp_add]
      rw [show -(1 / 2 : ℝ) * Real.log n + -(1 / 2 : ℝ) * Real.log n = -Real.log n by ring,
        Real.exp_neg, Real.exp_log hn']

private lemma mollifier_coeff_norm {n : ℕ} (hn : 0 < n) : ‖mollifierCoeff n‖ ≤ 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := (mollifier_coeff_sq hn).trans (inv_le_one_of_one_le₀ hn')
  nlinarith [norm_nonneg (mollifierCoeff n)]

private lemma mollifier_critical_expand (N : ℕ) (t : ℝ) :
    (‖mollifier N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 : ℂ) =
      ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        (mollifierCoeff m * starRingEnd ℂ (mollifierCoeff n)) *
          phase (Real.log n - Real.log m) t := by
  rw [mollifier_critical_eq, ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj]
  simp only [map_sum, map_mul, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro m _
  have hphase : phase (-Real.log m) t * starRingEnd ℂ (phase (-Real.log n) t) =
      phase (Real.log n - Real.log m) t := by
    unfold phase
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [Complex.ofReal_sub, Complex.ofReal_neg, map_mul, map_neg,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [← hphase]
  ring

private lemma mollifier_critical_square_integral (N : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, ‖mollifier N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) ≤
      T * (1 + Real.log N) + 4 * (N : ℝ) ^ 3 := by
  let S := Finset.Icc 1 N
  let c (n m : ℕ) := mollifierCoeff m * starRingEnd ℂ (mollifierCoeff n)
  let f (n m : ℕ) (t : ℝ) := c n m * phase (Real.log n - Real.log m) t
  have hpoint (t : ℝ) :
      ‖mollifier N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 =
        (∑ n ∈ S, ∑ m ∈ S, f n m t).re := by
    simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using
      congrArg Complex.re (mollifier_critical_expand N t)
  simp_rw [hpoint]
  have hcont (n m : ℕ) : Continuous (f n m) := by
    unfold f phase
    fun_prop
  have hcont₁ (n : ℕ) : Continuous (fun t => ∑ m ∈ S, f n m t) :=
    continuous_finsetSum _ (fun m _ => hcont n m)
  have hcont₂ : Continuous (fun t => ∑ n ∈ S, ∑ m ∈ S, f n m t) :=
    continuous_finsetSum _ (fun n _ => hcont₁ n)
  rw [show (∫ t in (0 : ℝ)..T, (∑ n ∈ S, ∑ m ∈ S, f n m t).re) =
        (∫ t in (0 : ℝ)..T, ∑ n ∈ S, ∑ m ∈ S, f n m t).re from
      Complex.reCLM.intervalIntegral_comp_comm (hcont₂.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_finsetSum (fun n _ => (hcont₁ n).intervalIntegrable _ _)]
  simp only [Complex.re_sum, intervalIntegral.integral_finsetSum
    (fun (_m : ℕ) _ => (hcont _ _).intervalIntegrable _ _)]
  have hp (n m : ℕ) (hn : n ∈ S) (hm : m ∈ S) :
      (∫ t in (0 : ℝ)..T, f n m t).re ≤ (if n = m then T * (n : ℝ)⁻¹ else 0) + 4 * N := by
    have hn' := (Finset.mem_Icc.mp hn).1
    have hm' := (Finset.mem_Icc.mp hm).1
    change (∫ t in (0 : ℝ)..T, c n m * phase (Real.log n - Real.log m) t).re ≤ _
    rw [intervalIntegral.integral_const_mul]
    by_cases heq : n = m
    · subst m
      simp only [sub_self, phase, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, sub_zero, Complex.real_smul, c,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, ite_true]
      norm_cast
      linarith [mul_le_mul_of_nonneg_left (mollifier_coeff_sq hn') hT]
    · rw [ite_eq_right heq, zero_add]
      have hb := phase_frequency_bound 0 T hn' hm' (Finset.mem_Icc.mp hn).2 heq
      have hcoeff : ‖c n m‖ ≤ 1 := by
        simp only [c, norm_mul, Complex.norm_conj]
        exact (mul_le_mul (mollifier_coeff_norm hm') (mollifier_coeff_norm hn')
          (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
      calc
        _ ≤ ‖c n m * ∫ t in (0 : ℝ)..T, phase (Real.log n - Real.log m) t‖ :=
          Complex.re_le_norm _
        _ ≤ _ := by
          rw [norm_mul]
          simpa only [one_mul] using
            mul_le_mul hcoeff hb (norm_nonneg _) zero_le_one
  calc
    _ ≤ ∑ n ∈ S, ∑ m ∈ S, ((if n = m then T * (n : ℝ)⁻¹ else 0) + 4 * N) :=
      Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun m hm => hp n m hn hm
    _ = T * (harmonic N : ℝ) + 4 * (N : ℝ) ^ 3 := by
      simp only [Finset.sum_add_distrib]
      congr 1
      · rw [harmonic_eq_sum_Icc]
        push_cast
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n hn
        simp [hn]
      · simp [S, Nat.card_Icc]
        ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) hT) (le_refl _)

private lemma vertical_shift_norm (F : ℂ → ℂ) {a b l r C D : ℝ} (hab : a ≤ b) (hlr : l ≤ r)
    (hd : DifferentiableOn ℂ F (Icc a b ×ℂ Icc l r))
    (hbot : ∀ x ∈ Icc a b, ‖F ((x : ℂ) + (l : ℂ) * I)‖ ≤ C)
    (htop : ∀ x ∈ Icc a b, ‖F ((x : ℂ) + (r : ℂ) * I)‖ ≤ C)
    (hleft : ‖∫ t in l..r, F ((a : ℂ) + (t : ℂ) * I)‖ ≤ D) :
    ‖∫ t in l..r, F ((b : ℂ) + (t : ℂ) * I)‖ ≤ D + 2 * C * (b - a) := by
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    (⟨a, l⟩ : ℂ) (⟨b, r⟩ : ℂ)
  simp only [uIcc_of_le hab, uIcc_of_le hlr] at hrect
  specialize hrect hd
  let A := ∫ t in l..r, F ((a : ℂ) + (t : ℂ) * I)
  let B := ∫ t in l..r, F ((b : ℂ) + (t : ℂ) * I)
  let L := ∫ x in a..b, F ((x : ℂ) + (l : ℂ) * I)
  let R := ∫ x in a..b, F ((x : ℂ) + (r : ℂ) * I)
  change L - R + I * B - I * A = 0 at hrect
  have heq : I * B = I * A + (R - L) := by linear_combination hrect
  have hL : ‖L‖ ≤ C * (b - a) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_).trans_eq ?_
    · intro x hx
      rw [uIoc_of_le hab] at hx
      exact hbot x ⟨hx.1.le, hx.2⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  have hR : ‖R‖ ≤ C * (b - a) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_).trans_eq ?_
    · intro x hx
      rw [uIoc_of_le hab] at hx
      exact htop x ⟨hx.1.le, hx.2⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  change ‖B‖ ≤ _
  calc
    ‖B‖ = ‖I * B‖ := by rw [norm_mul, norm_I, one_mul]
    _ = ‖I * A + (R - L)‖ := by rw [heq]
    _ ≤ ‖I * A‖ + ‖R - L‖ := norm_add_le _ _
    _ ≤ ‖A‖ + (‖R‖ + ‖L‖) := by
      rw [norm_mul, norm_I, one_mul]
      exact add_le_add (le_refl _) (norm_sub_le _ _)
    _ ≤ _ := by linarith

private lemma norm_arch_integral_of_mean_square
    {P A : ℝ → ℂ} {M : ℝ → ℝ} {l r T C D : ℝ}
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ T)
    (hM : Continuous M)
    (hF : ContinuousOn (fun t => A t * P t) (Icc l r))
    (hP : ∀ t ∈ Icc l r, ‖P t‖ = M t ^ 2)
    (hA : ∀ t ∈ Icc l r, ‖A t‖ ≤ C)
    (hC : 0 ≤ C) (hmean : (∫ t in (0 : ℝ)..T, M t ^ 2) ≤ D) :
    ‖∫ t in l..r, A t * P t‖ ≤ C * D := by
  have hsquare : Continuous (fun t => M t ^ 2) := hM.pow 2
  have hfi : IntervalIntegrable (fun t => ‖A t * P t‖) volume l r :=
    hF.norm.intervalIntegrable_of_Icc hlr
  have hgi : IntervalIntegrable (fun t => C * M t ^ 2) volume l r :=
    (continuous_const.mul hsquare).intervalIntegrable _ _
  calc
    _ ≤ ∫ t in l..r, ‖A t * P t‖ := intervalIntegral.norm_integral_le_integral_norm hlr
    _ ≤ ∫ t in l..r, C * M t ^ 2 := by
      apply intervalIntegral.integral_mono_on hlr hfi hgi
      intro t ht
      rw [norm_mul, hP t ht]
      exact mul_le_mul_of_nonneg_right (hA t ht) (sq_nonneg _)
    _ = C * (∫ t in l..r, M t ^ 2) := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply le_trans _ hmean
      exact intervalIntegral.integral_mono_interval hl hlr hr
        (ae_of_all _ fun t => sq_nonneg (M t)) (hsquare.intervalIntegrable _ _)

lemma mollifier_lseries_eq (N : ℕ) (s : ℂ) :
    (∑ n ∈ Finset.range (N + 1), LSeries.term (fun j => (ArithmeticFunction.moebius j : ℂ)) s n) =
      mollifier N s := by
  have hS : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hS, Finset.sum_insert (by simp), LSeries.term_zero, zero_add, mollifier]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : n ≠ 0 := by
    have h := (Finset.mem_Icc.mp hn).1
    omega
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn'
  rw [LSeries.term_of_ne_zero hn', Complex.cpow_def_of_ne_zero hnC,
    ← Complex.natCast_log, div_eq_mul_inv, ← Complex.exp_neg]
  congr 2
  ring

lemma mollifier_conj (N : ℕ) (s : ℂ) :
    mollifier N (starRingEnd ℂ s) = starRingEnd ℂ (mollifier N s) := by
  simp only [mollifier, map_sum, map_mul, ← Complex.exp_conj, map_neg,
    Complex.conj_ofReal, map_intCast]

lemma mollifier_reflect {s : ℂ} (hs : s.re = 1 / 2) (N : ℕ) :
    mollifier N s * mollifier N (1 - s) = (‖mollifier N (1 - s)‖ ^ 2 : ℝ) := by
  have hrefl : 1 - s = starRingEnd ℂ s := by
    apply Complex.ext
    · simp [hs]
      norm_num
    · simp
  rw [hrefl, mollifier_conj, Complex.norm_conj, Complex.mul_conj']
  rw [Complex.ofReal_pow]

private lemma mollifier_norm_le {s : ℂ} (hs : -1 ≤ s.re) (N : ℕ) :
    ‖mollifier N s‖ ≤ (N : ℝ) ^ 2 := by
  rw [mollifier]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ Finset.Icc 1 N, (N : ℝ) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
      have hlog : 0 ≤ Real.log n := Real.log_nonneg h₁
      have hm : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      have hpow : -(s.re) * Real.log n ≤ Real.log n := by
        calc
          _ ≤ 1 * Real.log n := mul_le_mul_of_nonneg_right (by linarith) hlog
          _ = _ := one_mul _
      rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      calc
        _ ≤ 1 * Real.exp (Real.log n) :=
          mul_le_mul hm (Real.exp_le_exp.mpr hpow) (Real.exp_pos _).le zero_le_one
        _ = n := by rw [one_mul, Real.exp_log (by linarith)]
        _ ≤ _ := hN
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      simp [pow_two]

noncomputable def archPart (s : ℂ) : ℂ :=
  1 / s + 1 / (s - 1) - (Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (s / 2)

noncomputable def archConstant : ℝ := 8 + |Real.log Real.pi| / 2

lemma archConstant_pos : 0 < archConstant := by
  unfold archConstant
  positivity

private lemma vertical_re (x t : ℝ) : ((x : ℂ) + (t : ℂ) * I).re = x := by
  simp [Complex.mul_re]

private lemma vertical_im (x t : ℝ) : ((x : ℂ) + (t : ℂ) * I).im = t := by
  simp [Complex.mul_im]

lemma archPart_differentiable
    (hdigamma : DifferentiableOn ℂ Complex.digamma {z : ℂ | 0 < z.re})
    {s : ℂ} (hRe : 0 < s.re) (hIm : 0 < s.im) : DifferentiableAt ℂ archPart s := by
  have hs0 : s ≠ 0 := fun hs => by rw [hs, Complex.zero_im] at hIm; exact hIm.false
  have hs1 : s - 1 ≠ 0 := fun hs => by
    have he := sub_eq_zero.mp hs
    rw [he, Complex.one_im] at hIm
    exact hIm.false
  have hop : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hs2 : 0 < (s / 2).re := by
    rw [show (s / 2).re = s.re / 2 by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]]
    positivity
  have hgamma := hdigamma.differentiableAt (hop.mem_nhds hs2)
  have hd : DifferentiableAt ℂ (fun z : ℂ => Complex.digamma (z / 2)) s :=
    hgamma.comp s (differentiableAt_id.div_const _)
  have h₀ : DifferentiableAt ℂ (fun z : ℂ => 1 / z) s :=
    (differentiableAt_const (1 : ℂ)).fun_div differentiableAt_id hs0
  have h₁ : DifferentiableAt ℂ (fun z : ℂ => 1 / (z - 1)) s :=
    (differentiableAt_const (1 : ℂ)).fun_div (differentiableAt_id.sub_const 1) hs1
  unfold archPart
  exact ((h₀.fun_add h₁).sub_const _).fun_add (hd.const_mul _)

lemma archPart_norm (hdigamma : ∀ z : ℂ, 1 / 4 ≤ z.re →
    ‖Complex.digamma z - (Real.log (1 + ‖z‖) : ℂ)‖ ≤ 10)
    {T x t : ℝ} (hT : 2 ≤ T) (hLog : 1 ≤ Real.log T)
    (hx₁ : 1 / 2 ≤ x) (hx₂ : x ≤ 2) (ht₁ : 1 ≤ t) (ht₂ : t ≤ T) :
    ‖archPart ((x : ℂ) + (t : ℂ) * I)‖ ≤ archConstant * Real.log T := by
  let s := (x : ℂ) + (t : ℂ) * I
  have hs_re : s.re = x := vertical_re x t
  have hs_im : s.im = t := vertical_im x t
  have hnorm₀ : 1 ≤ ‖s‖ := by
    have h := Complex.abs_im_le_norm s
    rw [hs_im, abs_of_nonneg (by linarith : 0 ≤ t)] at h
    exact ht₁.trans h
  have hnorm₁ : 1 ≤ ‖s - 1‖ := by
    have h := Complex.abs_im_le_norm (s - 1)
    rw [Complex.sub_im, Complex.one_im, sub_zero, hs_im, abs_of_nonneg (by linarith : 0 ≤ t)] at h
    exact ht₁.trans h
  have hnorm₂ : ‖s‖ ≤ 2 + T := by
    have h : ‖s‖ ≤ ‖(x : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
      abs_of_nonneg (by linarith : 0 ≤ x), abs_of_nonneg (by linarith : 0 ≤ t)] at h
    linarith
  have hs₂re : 1 / 4 ≤ (s / 2).re := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, hs_re]
    linarith
  have hlogbound : Real.log (1 + ‖s / 2‖) ≤ 2 * Real.log T := by
    have hsmall : 1 + ‖s / 2‖ ≤ 2 * T := by
      rw [norm_div]
      norm_num only [norm_ofNat]
      linarith
    calc
      _ ≤ Real.log (2 * T) := Real.log_le_log (by positivity) hsmall
      _ = Real.log 2 + Real.log T := Real.log_mul (by norm_num) (by linarith)
      _ ≤ _ := by linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT]
  have hlognorm : ‖(Real.log (1 + ‖s / 2‖) : ℂ)‖ ≤ 2 * Real.log T := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg
      (le_add_of_nonneg_right (norm_nonneg _)))]
    exact hlogbound
  have hgamma := (norm_le_norm_sub_add (Complex.digamma (s / 2))
    (Real.log (1 + ‖s / 2‖) : ℂ)).trans
    (add_le_add (hdigamma (s / 2) hs₂re) hlognorm)
  have hdiv₀ : ‖(1 : ℂ) / s‖ ≤ 1 := by
    rw [norm_div, norm_one]
    exact (div_le_iff₀ (by linarith)).mpr (by simpa using hnorm₀)
  have hdiv₁ : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    exact (div_le_iff₀ (by linarith)).mpr (by simpa using hnorm₁)
  have habs : 0 ≤ |Real.log Real.pi| := abs_nonneg _
  have hlog := mul_nonneg habs (sub_nonneg.mpr hLog)
  unfold archPart archConstant
  change ‖1 / s + 1 / (s - 1) - (Real.log Real.pi : ℂ) / 2 +
    (1 / 2 : ℂ) * Complex.digamma (s / 2)‖ ≤ _
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) (le_refl _)).trans ?_)
  refine (add_le_add (add_le_add (norm_add_le _ _) (le_refl _)) (le_refl _)).trans ?_
  simp only [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_two] at hdiv₀ hdiv₁ ⊢
  nlinarith only [hdiv₀, hdiv₁, hgamma, hLog, hlog]

noncomputable def archWeighted (N : ℕ) (s : ℂ) : ℂ :=
  archPart s * (mollifier N s * mollifier N (1 - s))

private lemma archWeighted_norm
    (hdigamma : ∀ z : ℂ, 1 / 4 ≤ z.re →
      ‖Complex.digamma z - (Real.log (1 + ‖z‖) : ℂ)‖ ≤ 10)
    {T x t : ℝ} (hT : 2 ≤ T) (hLog : 1 ≤ Real.log T)
    (hx₁ : 1 / 2 ≤ x) (hx₂ : x ≤ 2) (ht₁ : 1 ≤ t) (ht₂ : t ≤ T) (N : ℕ) :
    ‖archWeighted N ((x : ℂ) + (t : ℂ) * I)‖ ≤ archConstant * Real.log T * (N : ℝ) ^ 4 := by
  unfold archWeighted
  rw [norm_mul, norm_mul]
  refine mul_le_mul (archPart_norm hdigamma hT hLog hx₁ hx₂ ht₁ ht₂) ?_ (by positivity)
    (mul_nonneg archConstant_pos.le (by linarith))
  rw [show (N : ℝ) ^ 4 = (N : ℝ) ^ 2 * (N : ℝ) ^ 2 by ring]
  refine mul_le_mul (mollifier_norm_le ?_ N) (mollifier_norm_le ?_ N) (norm_nonneg _) (sq_nonneg _)
  · rw [vertical_re]
    linarith
  · rw [Complex.sub_re, Complex.one_re, vertical_re]
    linarith

lemma archWeighted_integral
    (hdigamma : ∀ z : ℂ, 1 / 4 ≤ z.re →
      ‖Complex.digamma z - (Real.log (1 + ‖z‖) : ℂ)‖ ≤ 10)
    (hpdigamma : DifferentiableOn ℂ Complex.digamma {z : ℂ | 0 < z.re})
    {T l r x : ℝ} (hT : 2 ≤ T) (hLog : 1 ≤ Real.log T) (hx : 1 / 2 ≤ x) (hx2 : x ≤ 2)
    (hl : 1 ≤ l) (hlr : l ≤ r) (hr : r ≤ T)
    (N : ℕ) (hN : Real.log N ≤ Real.log T) (hN₃ : (N : ℝ) ^ 3 ≤ T) (hN₄ : (N : ℝ) ^ 4 ≤ T) :
    ‖∫ t in l..r, archWeighted N ((x : ℂ) + (t : ℂ) * I)‖ ≤
      9 * archConstant * T * Real.log T ^ 2 := by
  have hdiff : ∀ z : ℂ, 0 < z.re → 0 < z.im → DifferentiableAt ℂ (archWeighted N) z := by
    intro z hRe hIm
    exact (archPart_differentiable hpdigamma hRe hIm).mul
      ((mollifier_differentiable N z).mul
        ((mollifier_differentiable N (1 - z)).comp z
          ((differentiableAt_const _).sub differentiableAt_id)))
  have hM : Continuous (fun t : ℝ => ‖mollifier N ((1 / 2 : ℂ) + (t : ℂ) * I)‖) :=
    ((mollifier_differentiable N).continuous.comp (by fun_prop)).norm
  have hF : ContinuousOn (fun t : ℝ => archWeighted N ((1 / 2 : ℂ) + (t : ℂ) * I)) (Icc l r) := by
    intro t ht
    exact ((hdiff _ (by norm_num [Complex.mul_re]) (by
      rw [show ((1 / 2 : ℂ) + (t : ℂ) * I).im = t by norm_num [Complex.mul_im]]
      exact (by linarith : 0 < l).trans_le ht.1)).continuousAt.comp
        (by fun_prop : ContinuousAt (fun u : ℝ => (1 / 2 : ℂ) + (u : ℂ) * I) t)).continuousWithinAt
  have hP (t : ℝ) (_ : t ∈ Icc l r) :
      ‖mollifier N ((1 / 2 : ℂ) + (t : ℂ) * I) *
        mollifier N (1 - ((1 / 2 : ℂ) + (t : ℂ) * I))‖ =
        ‖mollifier N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
    let s := (1 / 2 : ℂ) + (t : ℂ) * I
    have hs : s.re = 1 / 2 := by norm_num [s, Complex.mul_re]
    have hsym : 1 - s = starRingEnd ℂ s := by
      apply Complex.ext
      · simp [hs]
        norm_num
      · simp
    change ‖mollifier N s * mollifier N (1 - s)‖ = ‖mollifier N s‖ ^ 2
    rw [mollifier_reflect hs, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      hsym, mollifier_conj, Complex.norm_conj]
  have hnon : 0 ≤ archConstant * Real.log T := mul_nonneg archConstant_pos.le (by linarith)
  have hleft : ‖∫ t in l..r, archWeighted N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
      archConstant * Real.log T * (T * (1 + Real.log N) + 4 * (N : ℝ) ^ 3) := by
    apply norm_arch_integral_of_mean_square (by linarith : 0 ≤ l) hlr hr hM hF hP _ hnon
      (mollifier_critical_square_integral N (by linarith))
    intro t ht
    have h := archPart_norm hdigamma hT hLog (le_refl (1 / 2 : ℝ)) (by norm_num)
      (hl.trans ht.1) (ht.2.trans hr)
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using h
  have hshift := vertical_shift_norm (archWeighted N) hx hlr
    (fun z hz => (hdiff _ (by linarith [hz.1.1]) (by linarith [hz.2.1])).differentiableWithinAt)
    (fun y hy => archWeighted_norm hdigamma hT hLog hy.1 (hy.2.trans hx2) hl (hlr.trans hr) N)
    (fun y hy => archWeighted_norm hdigamma hT hLog hy.1 (hy.2.trans hx2) (hl.trans hlr) hr N)
    (by simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hleft)
  refine hshift.trans ?_
  have helem : T * (1 + Real.log N) + 4 * (N : ℝ) ^ 3 + 3 * (N : ℝ) ^ 4 ≤
      9 * T * Real.log T := by
    nlinarith only [hN₃, hN₄, mul_nonneg (by linarith : 0 ≤ T) (sub_nonneg.mpr hN),
      mul_nonneg (by linarith : 0 ≤ T) (sub_nonneg.mpr hLog)]
  have hbig := mul_le_mul_of_nonneg_left helem hnon
  have hwidth := mul_nonneg (mul_nonneg hnon (show 0 ≤ (N : ℝ) ^ 4 by positivity))
    (sub_nonneg.mpr hx2)
  nlinarith only [hbig, hwidth]

end MGHZeta

namespace MertensBarrier

noncomputable def primitive (σ x : ℝ) : ℝ :=
  (x / 2) * Real.log (σ ^ 2 + x ^ 2) - x + σ * Real.arctan (x / σ)

noncomputable def potential (R σ τ : ℝ) : ℝ :=
  (primitive σ (τ + R) - primitive σ (τ - R)) / (2 * R) -
    (1 / 2) * Real.log (σ ^ 2 + τ ^ 2)

private theorem square_sum_pos (a x : ℝ) (h : a ≠ 0) :
    0 < a ^ 2 + x ^ 2 := by
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg x)

private theorem log_square_hasDerivAt (a x : ℝ) (h : a ^ 2 + x ^ 2 ≠ 0) :
    HasDerivAt (fun u : ℝ => Real.log (a ^ 2 + u ^ 2))
      (2 * x / (a ^ 2 + x ^ 2)) x := by
  convert (((hasDerivAt_id' x).pow 2).const_add (a ^ 2)).log h using 1
  simp only [Pi.pow_apply]
  ring

private theorem half_log_square_hasDerivAt (a x : ℝ) (h : a ^ 2 + x ^ 2 ≠ 0) :
    HasDerivAt (fun u : ℝ => (1 / 2) * Real.log (a ^ 2 + u ^ 2))
      (x / (a ^ 2 + x ^ 2)) x := by
  convert (log_square_hasDerivAt a x h).const_mul (1 / 2) using 1
  ring

theorem primitive_hasDerivAt_x (σ x : ℝ) (hσ : 0 < σ) :
    HasDerivAt (primitive σ) ((1 / 2) * Real.log (σ ^ 2 + x ^ 2)) x := by
  have hden := (square_sum_pos σ x hσ.ne').ne'
  have hlog := log_square_hasDerivAt σ x hden
  have harc := ((hasDerivAt_id' x).div_const σ).arctan
  have h := ((((hasDerivAt_id' x).div_const 2).mul hlog).sub
    (hasDerivAt_id' x)).add (harc.const_mul σ)
  unfold primitive
  convert h using 1
  field_simp [hσ.ne', hden]
  ring

private theorem arctan_ratio_hasDerivAt (σ x : ℝ) (hσ : 0 < σ) :
    HasDerivAt (fun s => Real.arctan (x / s)) (-x / (σ ^ 2 + x ^ 2)) σ := by
  have hden := (square_sum_pos σ x hσ.ne').ne'
  have h := ((hasDerivAt_const σ x).div (hasDerivAt_id' σ) hσ.ne').arctan
  convert h using 1
  simp only [Pi.div_apply]
  field_simp [hσ.ne']
  ring

private theorem primitive_hasDerivAt_sigma (σ x : ℝ) (hσ : 0 < σ) :
    HasDerivAt (fun s => primitive s x) (Real.arctan (x / σ)) σ := by
  have hlog : HasDerivAt (fun s => Real.log (s ^ 2 + x ^ 2))
      (2 * σ / (σ ^ 2 + x ^ 2)) σ := by
    simpa only [add_comm] using log_square_hasDerivAt x σ
      (by rw [add_comm]; exact (square_sum_pos σ x hσ.ne').ne')
  have h := ((hlog.const_mul (x / 2)).sub_const x).add
    ((hasDerivAt_id' σ).mul (arctan_ratio_hasDerivAt σ x hσ))
  unfold primitive
  convert h using 1
  ring

private theorem potential_hasDerivAt_sigma (R σ τ : ℝ) (hσ : 0 < σ) :
    HasDerivAt (fun s => potential R s τ)
      ((Real.arctan ((τ + R) / σ) - Real.arctan ((τ - R) / σ)) / (2 * R) -
        σ / (σ ^ 2 + τ ^ 2)) σ := by
  have hden := (square_sum_pos σ τ hσ.ne').ne'
  have hlog : HasDerivAt (fun s => (1 / 2) * Real.log (s ^ 2 + τ ^ 2))
      (σ / (σ ^ 2 + τ ^ 2)) σ := by
    simpa only [add_comm] using half_log_square_hasDerivAt τ σ (by rwa [add_comm])
  exact (((primitive_hasDerivAt_sigma σ (τ + R) hσ).sub
    (primitive_hasDerivAt_sigma σ (τ - R) hσ)).div_const (2 * R)).sub hlog

private theorem potential_hasDerivAt_tau (R σ τ : ℝ) (hσ : 0 < σ) :
    HasDerivAt (potential R σ)
      (((1 / 2) * Real.log (σ ^ 2 + (τ + R) ^ 2) -
        (1 / 2) * Real.log (σ ^ 2 + (τ - R) ^ 2)) / (2 * R) -
        τ / (σ ^ 2 + τ ^ 2)) τ := by
  have hadd : HasDerivAt (fun t => primitive σ (t + R))
      ((1 / 2) * Real.log (σ ^ 2 + (τ + R) ^ 2)) τ := by
    simpa only [Function.comp_def, mul_one] using
      (primitive_hasDerivAt_x σ (τ + R) hσ).comp τ ((hasDerivAt_id' τ).add_const R)
  have hsub : HasDerivAt (fun t => primitive σ (t - R))
      ((1 / 2) * Real.log (σ ^ 2 + (τ - R) ^ 2)) τ := by
    simpa only [Function.comp_def, mul_one] using
      (primitive_hasDerivAt_x σ (τ - R) hσ).comp τ ((hasDerivAt_id' τ).sub_const R)
  exact (((hadd.sub hsub).div_const (2 * R)).sub
    (half_log_square_hasDerivAt σ τ (square_sum_pos σ τ hσ.ne').ne'))

private theorem ratio_square_hasDerivAt (a x : ℝ) (h : a ^ 2 + x ^ 2 ≠ 0) :
    HasDerivAt (fun u : ℝ => u / (a ^ 2 + u ^ 2))
      ((a ^ 2 - x ^ 2) / (a ^ 2 + x ^ 2) ^ 2) x := by
  convert (hasDerivAt_id' x).div (((hasDerivAt_id' x).pow 2).const_add (a ^ 2)) h using 1
  simp only [Pi.pow_apply]
  ring

theorem potential_harmonic (R σ τ : ℝ) (_hR : 0 < R) (hσ : 0 < σ) :
    deriv (fun s => deriv (fun s' => potential R s' τ) s) σ +
      deriv (fun t => deriv (fun t' => potential R σ t') t) τ = 0 := by
  have hden := (square_sum_pos σ τ hσ.ne').ne'
  have hsratio : HasDerivAt (fun s => s / (s ^ 2 + τ ^ 2))
      ((τ ^ 2 - σ ^ 2) / (σ ^ 2 + τ ^ 2) ^ 2) σ := by
    simpa only [add_comm] using ratio_square_hasDerivAt τ σ (by rwa [add_comm])
  have hs := (((arctan_ratio_hasDerivAt σ (τ + R) hσ).sub
    (arctan_ratio_hasDerivAt σ (τ - R) hσ)).div_const (2 * R)).sub hsratio
  have hs' := hs.congr_of_eventuallyEq
    (f₁ := fun s => deriv (fun s' => potential R s' τ) s) (by
      filter_upwards [lt_mem_nhds hσ] with s h
      simpa only [Pi.sub_apply] using (potential_hasDerivAt_sigma R s τ h).deriv)
  have hadd := (half_log_square_hasDerivAt σ (τ + R)
    (square_sum_pos σ (τ + R) hσ.ne').ne').comp τ ((hasDerivAt_id' τ).add_const R)
  have hsub := (half_log_square_hasDerivAt σ (τ - R)
    (square_sum_pos σ (τ - R) hσ.ne').ne').comp τ ((hasDerivAt_id' τ).sub_const R)
  have ht := (((hadd.sub hsub).div_const (2 * R)).sub (ratio_square_hasDerivAt σ τ hden))
  have ht' := ht.congr_of_eventuallyEq
    (f₁ := fun t => deriv (fun t' => potential R σ t') t) (by
      filter_upwards [] with t
      simpa only [Function.comp_def, Pi.sub_apply] using
        (potential_hasDerivAt_tau R σ t hσ).deriv)
  rw [hs'.deriv, ht'.deriv]
  ring

theorem primitive_neg (σ x : ℝ) : primitive σ (-x) = -primitive σ x := by
  simp only [primitive, neg_sq, neg_div, Real.arctan_neg]
  ring

theorem primitive_lower (σ x : ℝ) (hσ : 0 < σ) (hx : 0 < x) :
    x * (Real.log x - 1) ≤ primitive σ x := by
  have hlog := Real.log_le_log (sq_pos_of_ne_zero hx.ne' : 0 < x ^ 2)
    (show x ^ 2 ≤ σ ^ 2 + x ^ 2 by linarith [sq_nonneg σ])
  rw [Real.log_pow] at hlog
  have hscaled := mul_le_mul_of_nonneg_left hlog
    (div_nonneg hx.le (by norm_num : (0 : ℝ) ≤ 2))
  have harc := mul_nonneg hσ.le (Real.arctan_nonneg.mpr (div_nonneg hx.le hσ.le))
  unfold primitive
  norm_num at hscaled
  linarith

theorem potential_center_lower (R σ X M : ℝ) (hR : 0 < R) (hσ : 0 < σ)
    (hX : 0 < X) (hM : 1 ≤ M) :
    M * Real.log (X * R / M) ≤ X * σ + M * potential R σ 0 := by
  have hMpos : 0 < M := by linarith
  have hform : potential R σ 0 = primitive σ R / R - Real.log σ := by
    simp only [potential, zero_add, zero_sub, primitive_neg, zero_pow (by decide : 2 ≠ 0), add_zero,
      Real.log_pow]
    field_simp [hR.ne']
    ring
  have hpotential : Real.log (R / σ) - 1 ≤ potential R σ 0 := by
    rw [hform, Real.log_div hR.ne' hσ.ne']
    have h := (le_div_iff₀ hR).mpr (by
      simpa only [mul_comm] using primitive_lower σ R hσ hR)
    linarith
  have hy : 0 < X * σ / M := div_pos (mul_pos hX hσ) hMpos
  have hsplit : Real.log (X * R / M) =
      Real.log (X * σ / M) + Real.log (R / σ) := by
    rw [← Real.log_mul hy.ne' (div_pos hR hσ).ne']
    congr 1
    field_simp
  have hlin := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hy) hMpos.le
  have hcancel : M * (X * σ / M) = X * σ := by
    field_simp
  have hmul := mul_le_mul_of_nonneg_left hpotential hMpos.le
  rw [mul_sub, hcancel, mul_one] at hlin
  rw [mul_sub, mul_one] at hmul
  rw [hsplit, mul_add]
  linarith

end MertensBarrier

open MeasureTheory intervalIntegral
open scoped Interval

namespace MertensBarrier

private theorem mul_log_ratio_lower {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x - y ≤ x * Real.log (x / y) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have hm := mul_le_mul_of_nonneg_left h hx.le
  simp only [mul_sub, ← mul_div_assoc, mul_comm x y, mul_div_cancel_right₀ _ hx.ne', mul_one] at hm
  rw [Real.log_div hx.ne' hy.ne']
  linarith

private theorem mul_log_ratio_endpoints {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    R ≤ (r + R) * Real.log ((r + R) / r) - (r - R) * Real.log ((r - R) / r) := by
  have hplus : 0 < r + R := by positivity
  by_cases h : R ≤ r
  · have hminus : 0 ≤ r - R := sub_nonneg.mpr h
    have hminuslog := Real.log_nonpos (div_nonneg hminus hr.le)
      ((div_le_iff₀ hr).mpr (by linarith))
    have hterm := mul_nonpos_of_nonneg_of_nonpos hminus hminuslog
    have hmain := mul_log_ratio_lower hplus hr
    linarith
  · have hgap : 0 < R - r := sub_pos.mpr (lt_of_not_ge h)
    have hp := mul_log_ratio_lower hplus (show 0 < 2 * r by positivity)
    have hm := mul_log_ratio_lower hgap (show 0 < r / 4 by positivity)
    have hpEq : (r + R) / r = (r + R) / (2 * r) * 2 := by
      field_simp
    have hmEq : (R - r) / r = (R - r) / (r / 4) / 4 := by
      field_simp
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [hpEq, Real.log_mul (div_pos hplus (by positivity)).ne' (by norm_num)]
    rw [show r - R = -(R - r) by ring, neg_div, Real.log_neg_eq_log, hmEq,
      Real.log_div (div_pos hgap (by positivity)).ne' (by norm_num), hlog4]
    have hlo : 0 ≤ 2 * Real.log 2 - 5 / 4 := by
      linarith [Real.log_two_gt_d9]
    have hhi : 0 ≤ 1 - Real.log 2 := by
      linarith [Real.log_two_lt_d9]
    nlinarith [mul_nonneg hr.le hlo, mul_nonneg hgap.le hhi]

private theorem mul_log_ratio_expand {x r : ℝ} (hr : 0 < r) :
    x * Real.log (x / r) = x * Real.log x - x * Real.log r := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.log_div hx hr.ne', mul_sub]

private theorem shifted_log_integral_lower {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    2 * R * Real.log r - R ≤ ∫ y in (r - R)..(r + R), Real.log y := by
  rw [integral_log]
  have h := mul_log_ratio_endpoints hr hR
  rw [mul_log_ratio_expand hr, mul_log_ratio_expand hr] at h
  nlinarith

-- Pairing opposite offsets reduces the estimate to the real logarithm.
private theorem paired_log_lower {σ τ r y : ℝ} (hσ : 0 < σ)
    (hsq : r ^ 2 = σ ^ 2 + τ ^ 2) (hy₁ : y ≠ -r) (hy₂ : y ≠ r) :
    Real.log (r + y) + Real.log (r + -y) ≤
      (1 / 2) * Real.log (σ ^ 2 + (τ + y) ^ 2) +
      (1 / 2) * Real.log (σ ^ 2 + (τ + -y) ^ 2) := by
  have h₁ : r + y ≠ 0 := by
    intro h
    apply hy₁
    linarith
  have h₂ : r + -y ≠ 0 := by
    intro h
    apply hy₂
    linarith
  have h₃ : 0 < σ ^ 2 + (τ + y) ^ 2 := by positivity
  have h₄ : 0 < σ ^ 2 + (τ + -y) ^ 2 := by positivity
  have hprod :
      ((r + y) * (r + -y)) ^ 2 ≤ (σ ^ 2 + (τ + y) ^ 2) * (σ ^ 2 + (τ + -y) ^ 2) := by
    rw [show (r + y) * (r + -y) = r ^ 2 - y ^ 2 by ring, hsq]
    calc
      _ ≤ (σ ^ 2 + τ ^ 2 - y ^ 2) ^ 2 + 4 * σ ^ 2 * y ^ 2 :=
        le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  have h := Real.log_le_log (sq_pos_of_ne_zero (mul_ne_zero h₁ h₂)) hprod
  rw [Real.log_pow, Real.log_mul h₁ h₂, Real.log_mul h₃.ne' h₄.ne'] at h
  norm_num at h
  linarith

private theorem symmetric_integral_reflect {f : ℝ → ℝ} {R : ℝ} :
    (∫ y in (-R)..R, f (-y)) = ∫ y in (-R)..R, f y := by
  rw [intervalIntegral.integral_comp_neg, neg_neg]

private theorem smooth_log_integral_lower {R σ τ : ℝ} (hR : 0 < R) (hσ : 0 < σ) :
    R * Real.log (σ ^ 2 + τ ^ 2) - R ≤
      ∫ y in (τ - R)..(τ + R), (1 / 2) * Real.log (σ ^ 2 + y ^ 2) := by
  let r := Real.sqrt (σ ^ 2 + τ ^ 2)
  have hpos : 0 < σ ^ 2 + τ ^ 2 := by positivity
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hsq : r ^ 2 = σ ^ 2 + τ ^ 2 := Real.sq_sqrt hpos.le
  let f : ℝ → ℝ := fun y => (1 / 2) * Real.log (σ ^ 2 + (τ + y) ^ 2)
  let g : ℝ → ℝ := fun y => Real.log (r + y)
  have hfc : Continuous f := by
    unfold f
    apply Continuous.const_mul
    apply Continuous.log (by fun_prop)
    intro y
    exact (show 0 < σ ^ 2 + (τ + y) ^ 2 by positivity).ne'
  have hfi : IntervalIntegrable f volume (-R) R := hfc.intervalIntegrable _ _
  have hfin : IntervalIntegrable (fun y => f (-y)) volume (-R) R :=
    (hfc.comp continuous_neg).intervalIntegrable _ _
  have hgi : IntervalIntegrable g volume (-R) R := by
    have h := (intervalIntegrable_log' (a := r - R) (b := r + R)).comp_add_left r
    convert h using 1 <;> ring
  have hgin : IntervalIntegrable (fun y => g (-y)) volume (-R) R := by
    have h := (intervalIntegrable_log' (a := r - R) (b := r + R)).comp_sub_left r
    convert h.symm using 1 <;> ring
  have hae : (fun y => g y + g (-y)) ≤ᵐ[volume] (fun y => f y + f (-y)) := by
    filter_upwards [(volume : Measure ℝ).ae_ne (-r), (volume : Measure ℝ).ae_ne r] with y hy₁ hy₂
    exact paired_log_lower hσ hsq hy₁ hy₂
  have hi := intervalIntegral.integral_mono_ae
    (show -R ≤ R by linarith) (hgi.add hgin) (hfi.add hfin) hae
  rw [intervalIntegral.integral_add hgi hgin, intervalIntegral.integral_add hfi hfin,
    symmetric_integral_reflect, symmetric_integral_reflect] at hi
  have hig : (∫ y in (-R)..R, g y) = ∫ y in (r - R)..(r + R), Real.log y := by
    simpa only [g, sub_eq_add_neg] using
      intervalIntegral.integral_comp_add_left (a := -R) (b := R) Real.log r
  have hif : (∫ y in (-R)..R, f y) =
      ∫ y in (τ - R)..(τ + R), (1 / 2) * Real.log (σ ^ 2 + y ^ 2) := by
    have h := intervalIntegral.integral_comp_add_left
      (a := -R) (b := R) (fun y => (1 / 2) * Real.log (σ ^ 2 + y ^ 2)) τ
    convert h using 1
  have hb := shifted_log_integral_lower hr hR
  rw [hig, hif] at hi
  rw [← hsq, Real.log_pow]
  push_cast
  linarith

theorem potential_overshoot_of_derivative (P : ℝ → ℝ) (R σ τ : ℝ)
    (hR : 0 < R) (hσ : 0 < σ)
    (hP : ∀ x, HasDerivAt P ((1 / 2) * Real.log (σ ^ 2 + x ^ 2)) x) :
    -((P (τ + R) - P (τ - R)) / (2 * R) - (1 / 2) * Real.log (σ ^ 2 + τ ^ 2)) ≤
      1 / 2 := by
  have hcont : Continuous (fun x : ℝ => (1 / 2) * Real.log (σ ^ 2 + x ^ 2)) := by
    apply Continuous.const_mul
    apply Continuous.log (by fun_prop)
    intro x
    exact (show 0 < σ ^ 2 + x ^ 2 by positivity).ne'
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hP x) (hcont.intervalIntegrable (τ - R) (τ + R))
  have h := smooth_log_integral_lower hR hσ (τ := τ)
  rw [hFTC] at h
  have hR' : 0 < 2 * R := by positivity
  have hmain : (1 / 2) * Real.log (σ ^ 2 + τ ^ 2) - 1 / 2 ≤
      (P (τ + R) - P (τ - R)) / (2 * R) := by
    apply (le_div_iff₀ hR').mpr
    linear_combination h
  linarith


theorem potential_overshoot (R σ τ : ℝ) (hR : 0 < R) (hσ : 0 < σ) :
    -potential R σ τ ≤ 1 / 2 :=
  potential_overshoot_of_derivative (primitive σ) R σ τ hR hσ
    (fun x => primitive_hasDerivAt_x σ x hσ)

end MertensBarrier

open Set MeasureTheory
open scoped Interval

namespace MertensBarrier

private theorem potential_window_lower (R σ τ : ℝ) (hR : 2 ≤ R) (hσ : 0 < σ)
    (hτ : |τ| ≤ 1) :
    Real.log (R / 2) - 1 - Real.log (σ + 1) ≤ potential R σ τ := by
  have hR' : 0 < R := by linarith
  obtain ⟨hl, hu⟩ := abs_le.mp hτ
  have hbound (x : ℝ) (hx : R / 2 ≤ x) : 
      x * Real.log (R / 2) - x ≤ primitive σ x := by
    have hx' : 0 < x := by linarith
    have hlog := Real.log_le_log (show 0 < R / 2 by positivity) hx
    linarith [mul_le_mul_of_nonneg_left hlog hx'.le, primitive_lower σ x hσ hx']
  have ha := hbound (τ + R) (by linarith)
  have hb := hbound (R - τ) (by linarith)
  have havg : Real.log (R / 2) - 1 ≤
      (primitive σ (τ + R) - primitive σ (τ - R)) / (2 * R) := by
    rw [le_div_iff₀ (by positivity), show τ - R = -(R - τ) by ring, primitive_neg]
    linarith
  have hlog := Real.log_le_log (show 0 < σ^2 + τ^2 by positivity)
    (show σ^2 + τ^2 ≤ (σ + 1)^2 by
      have hsq : τ^2 ≤ 1 := by
        nlinarith [mul_nonneg (show 0 ≤ 1 - τ by linarith) (show 0 ≤ 1 + τ by linarith)]
      nlinarith)
  rw [Real.log_pow] at hlog
  norm_num at hlog
  unfold potential
  linarith

private theorem potential_curve_continuous (R C : ℝ) (σ : ℝ → ℝ) (hc : Continuous σ)
    (hp : ∀ t, 0 < σ t) : Continuous fun t => potential R (σ t) (t - C) := by
  have hF (f : ℝ → ℝ) (hf : Continuous f) : Continuous fun t => primitive (σ t) (f t) := by
    unfold primitive
    exact (((hf.div_const 2).mul (((hc.pow 2).add (hf.pow 2)).log
      (fun t => ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hp t)) (sq_nonneg (f t)))))).sub hf).add
      (hc.mul (Real.continuous_arctan.comp (hf.div hc (fun t => (hp t).ne'))))
  have ht : Continuous fun t : ℝ => t - C := continuous_id.sub continuous_const
  unfold potential
  exact (((hF _ (ht.add continuous_const)).sub (hF _ (ht.sub continuous_const))).div_const _).sub
    (continuous_const.mul (((hc.pow 2).add (ht.pow 2)).log
      (fun t => ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hp t)) (sq_nonneg (t - C))))))

private theorem barrier_window_integral (T X q C : ℝ) (hT : 10 ≤ T) (hX : 2 ≤ X)
    (hC : C = 3 * T / 2) (hq : Real.exp q ≤
      (1 / T) * Real.exp (2 * Real.log (T / 10) - 2))
    (σ : ℝ → ℝ) (hc : Continuous σ) (hp : ∀ t, 0 < σ t) :
    Real.exp q ≤ (1 / T) *
      (∫ t in T..2 * T, Real.exp (X * σ t + 2 * potential (T / 5) (σ t) (t - C))) := by
  let f (t : ℝ) := Real.exp (X * σ t + 2 * potential (T / 5) (σ t) (t - C))
  let B := Real.exp (2 * Real.log (T / 10) - 2)
  have hf : Continuous f := Real.continuous_exp.comp ((continuous_const.mul hc).add
    (continuous_const.mul (potential_curve_continuous (T / 5) C σ hc hp)))
  have hpoint (t : ℝ) (ht : t ∈ Icc (C - 1) (C + 1)) : B ≤ f t := by
    have hτ : |t - C| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hu := potential_window_lower (T / 5) (σ t) (t - C) (by linarith) (hp t) hτ
    rw [show T / 5 / 2 = T / 10 by ring] at hu
    have hlog := Real.log_le_sub_one_of_pos (show 0 < σ t + 1 by linarith [hp t])
    have hx := mul_le_mul_of_nonneg_right hX (hp t).le
    exact Real.exp_le_exp.mpr (by linarith)
  have hi1 : B ≤ (∫ t in C - 1..C + 1, f t) := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : C - 1 ≤ C + 1)
      (continuous_const.intervalIntegrable (μ := volume) (C - 1) (C + 1))
      (hf.intervalIntegrable (μ := volume) (C - 1) (C + 1)) hpoint
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show C + 1 - (C - 1) = 2 by ring] at hmono
    have : 0 ≤ B := Real.exp_nonneg _
    linarith
  have hi2 : (∫ t in C - 1..C + 1, f t) ≤ ∫ t in T..2 * T, f t :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall (fun t => Real.exp_nonneg _))
      (hf.intervalIntegrable (μ := volume) _ _)
  exact hq.trans (mul_le_mul_of_nonneg_left (hi1.trans hi2) (by positivity))

private theorem barrier_parameters (c q : ℝ) (hc : 0 < c) (hq : 0 ≤ q) :
    ∃ T : ℝ, 10 ≤ T ∧ 2 ≤ (c / 2) * Real.log T / Real.log (Real.log T) ∧
      Real.exp q ≤ (1 / T) * Real.exp (2 * Real.log (T / 10) - 2) := by
  let A := (8 / c)^2 + 100 + q
  have hA : 100 + q ≤ A := by dsimp [A]; linarith [sq_nonneg (8 / c)]
  have hA' : 0 < A := by linarith
  have hAl : 0 < Real.log A := Real.log_pos (by linarith)
  have hS : 0 < Real.sqrt A := Real.sqrt_pos.2 hA'
  have hSq := Real.sq_sqrt hA'.le
  refine ⟨Real.exp A, ?_, ?_, ?_⟩
  · linarith [Real.add_one_le_exp A]
  · rw [Real.log_exp, le_div_iff₀ hAl]
    have hlog := Real.log_le_sub_one_of_pos hS
    have hlogEq : Real.log A = 2 * Real.log (Real.sqrt A) := by
      rw [Real.log_sqrt hA'.le]
      ring
    have hS' : 8 / c ≤ Real.sqrt A :=
      Real.le_sqrt_of_sq_le (by dsimp [A]; linarith)
    have hcS : 8 ≤ Real.sqrt A * c := (div_le_iff₀ hc).mp hS'
    have hmul := mul_le_mul_of_nonneg_right hcS hS.le
    nlinarith only [hlog, hlogEq, hmul, congrArg (fun y : ℝ => c * y) hSq]
  · rw [Real.log_div (Real.exp_ne_zero _) (by norm_num), Real.log_exp,
      one_div, ← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]

theorem potential_barrier
    (c : ℝ) (hc : 0 < c) (_ : c ≤ (3 : ℝ) / 10) :
    ∃ c_bar X₀ : ℝ, 0 < c_bar ∧ 1000 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∃ (T R M : ℝ) (K : ℕ) (centers : Fin K → ℝ),
        10 ≤ T ∧ 0 < R ∧ 1 ≤ M ∧ 1 ≤ K ∧
          (∀ j : Fin K, T + 2 * R ≤ centers j ∧ centers j ≤ 2 * T - 2 * R) ∧
          (∀ i j : Fin K, i ≠ j → 4 * R ≤ |centers i - centers j|) ∧
          M ≤ (c / 2) * Real.log T / Real.log (Real.log T) ∧
          let u : ℝ → ℝ → ℝ := fun σ t =>
            Finset.sum Finset.univ (fun j : Fin K => M * potential R σ (t - centers j))
          (∀ σ t : ℝ, 0 < σ → deriv (fun s => deriv (fun s' => u s' t) s) σ +
              deriv (fun y => deriv (fun y' => u σ y') y) t = 0) ∧
          (∀ curve : ℝ → ℝ, Continuous curve → (∀ t : ℝ, 0 < curve t) →
              Real.exp (c_bar * Real.sqrt X / Real.log X) ≤ (1 / T) *
                intervalIntegral (fun t : ℝ => Real.exp (X * curve t + u (curve t) t))
                  T (2 * T) volume) := by
  refine ⟨1, 1000, by norm_num, le_rfl, ?_⟩
  intro X hX
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  obtain ⟨T, hT, hM, hq⟩ := barrier_parameters c (Real.sqrt X / Real.log X) hc (by positivity)
  have hR : 0 < T / 5 := by linarith
  refine ⟨T, T / 5, 2, 1, fun _ => 3 * T / 2, hT, hR, by norm_num, le_rfl, ?_, ?_,
    hM, ?_⟩
  · intro j
    constructor <;> linarith
  · intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  simp only [Fin.sum_univ_one, one_mul]
  constructor
  · intro σ t hσ
    simp only [deriv_const_mul_field', deriv_comp_sub_const]
    linarith [potential_harmonic (T / 5) σ (t - 3 * T / 2) hR hσ]
  · intro curve hc' hp
    exact barrier_window_integral T X (Real.sqrt X / Real.log X) (3 * T / 2) hT
      (by linarith) rfl hq curve hc' hp

end MertensBarrier

theorem MertensBarrier.harmonicPotentialAndBarrier : (by
  classical
  exact (let F₀ : ℝ → ℝ → ℝ := fun σ x => (x / 2) * Real.log (σ ^ 2 + x ^ 2) - x + σ * Real.arctan (x / σ); let u₁ : ℝ → ℝ → ℝ → ℝ := fun R σ τ => (F₀ σ (τ + R) - F₀ σ (τ - R)) / (2 * R) - (1 / 2) * Real.log (σ ^ 2 + τ ^ 2); (∀ R σ τ : ℝ, 0 < R → 0 < σ → deriv (fun s => deriv (fun s' => u₁ R s' τ) s) σ + deriv (fun t => deriv (fun t' => u₁ R σ t') t) τ = 0) ∧ (∀ R σ τ : ℝ, 0 < R → 0 < σ → -u₁ R σ τ ≤ (1 : ℝ) / 2) ∧ (∀ R σ X M : ℝ, 0 < R → 0 < σ → 0 < X → 1 ≤ M → M * Real.log (X * R / M) ≤ X * σ + M * u₁ R σ 0) ∧ (∀ c_L : ℝ, 0 < c_L → c_L ≤ (3 : ℝ) / 10 → ∃ c_bar X₀ : ℝ, 0 < c_bar ∧ 1000 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∃ (T_star R M : ℝ) (K : ℕ) (centers : Fin K → ℝ), 10 ≤ T_star ∧ 0 < R ∧ 1 ≤ M ∧ 1 ≤ K ∧ (∀ j : Fin K, T_star + 2 * R ≤ centers j ∧ centers j ≤ 2 * T_star - 2 * R) ∧ (∀ i j : Fin K, i ≠ j → 4 * R ≤ |centers i - centers j|) ∧ M ≤ (c_L / 2) * Real.log T_star / Real.log (Real.log T_star) ∧ let u_tot : ℝ → ℝ → ℝ := fun σ t => Finset.sum Finset.univ (fun j : Fin K => M * u₁ R σ (t - centers j)); (∀ σ t : ℝ, 0 < σ → deriv (fun s => deriv (fun s' => u_tot s' t) s) σ + deriv (fun y => deriv (fun y' => u_tot σ y') y) t = 0) ∧ (∀ σ_curve : ℝ → ℝ, Continuous σ_curve → (∀ t : ℝ, 0 < σ_curve t) → Real.exp (c_bar * Real.sqrt X / Real.log X) ≤ (1 / T_star) * intervalIntegral (fun t : ℝ => Real.exp (X * σ_curve t + u_tot (σ_curve t) t)) T_star (2 * T_star) MeasureTheory.volume)))) := by
  exact ⟨potential_harmonic, potential_overshoot, potential_center_lower, potential_barrier⟩

open Complex Metric

namespace MertensBarrier

private theorem horizontalLogGamma_hasDerivAt (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t => Real.log ‖Gamma (zetaPoint t y)‖)
      (digamma (zetaPoint x y)).re x := by
  let f (z : ℂ) := Gamma (z + (y : ℂ) * I)
  let s := zetaPoint x y
  have hs (m : ℕ) : s ≠ -(m : ℂ) := by
    intro e
    have h := congrArg Complex.im e
    simp [s, zetaPoint] at h
    linarith
  have hf : HasDerivAt f (deriv Gamma s) (x : ℂ) := by
    have hi := (hasDerivAt_id' (x : ℂ)).add_const ((y : ℂ) * I)
    have hh := (differentiableAt_Gamma s hs).hasDerivAt.comp (x : ℂ) hi
    simpa only [f, Function.comp_def, mul_one] using hh
  have hn : f x ≠ 0 := Gamma_ne_zero hs
  have H := ((hf.comp_ofReal.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))).div_const 2)
  convert H using 1
  · funext t
    rw [Real.log_pow]
    change Real.log ‖f t‖ = 2 * Real.log ‖f t‖ / 2
    ring
  · change (digamma s).re = _
    rw [digamma_def, logDeriv_apply, Complex.div_re, ← Complex.sq_norm, real_inner_eq_re_inner ℂ]
    simp [RCLike.inner_apply]
    change _ = (2 * ((deriv Gamma s).re * (Gamma s).re + (deriv Gamma s).im * (Gamma s).im) /
      ‖Gamma s‖^2) / 2
    ring

private theorem horizontalDigamma_norm
    (hd : ∀ z : ℂ, 1 / 4 ≤ z.re →
      ‖digamma z - (Real.log (1 + ‖z‖) : ℂ)‖ ≤ 10)
    {x y : ℝ} (hx : x ∈ Icc (-(1 / 4 : ℝ)) (3 / 4)) (hy : 1 ≤ y) :
    ‖digamma (zetaPoint x y)‖ ≤ 11 + Real.log (4 * y) := by
  let s := zetaPoint x y
  have hs (m : ℕ) : s ≠ -(m : ℂ) := by
    intro e
    have h := congrArg Complex.im e
    simp [s, zetaPoint] at h
    linarith
  have ht : 1 / 4 ≤ (s + 1).re := by
    simp only [add_re, one_re, s, zetaPoint_re]
    linarith [hx.1]
  have hn : ‖s + 1‖ ≤ 7 / 4 + y := by
    have hb := Complex.norm_le_abs_re_add_abs_im (s + 1)
    simp only [add_re, add_im, one_re, one_im, add_zero, s, zetaPoint_re, zetaPoint_im] at hb
    rw [abs_of_nonneg (by linarith [hx.1] : 0 ≤ x + 1), abs_of_nonneg (by linarith : 0 ≤ y)] at hb
    linarith [hx.2]
  have hlog : ‖(Real.log (1 + ‖s + 1‖) : ℂ)‖ ≤ Real.log (4 * y) := by
    have hlog0 : 0 ≤ Real.log (1 + ‖s + 1‖) :=
      Real.log_nonneg (le_add_of_nonneg_right (norm_nonneg _))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog0]
    exact Real.log_le_log (by positivity) (by linarith)
  have hpsi := (norm_le_norm_sub_add (digamma (s + 1)) (Real.log (1 + ‖s + 1‖) : ℂ)).trans
    (add_le_add (hd (s + 1) ht) hlog)
  have hnorm : 1 ≤ ‖s‖ := hy.trans (by
    simpa only [s, zetaPoint_im, abs_of_nonneg (by linarith : 0 ≤ y)] using Complex.abs_im_le_norm s)
  have hInv : ‖s⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hnorm
  have he : digamma s = digamma (s + 1) - s⁻¹ := by rw [digamma_apply_add_one s hs, add_sub_cancel_right]
  rw [he]
  have h := norm_sub_le (digamma (s + 1)) s⁻¹
  linarith only [h, hpsi, hInv]

noncomputable def horizontalGammaConstant : ℝ := Real.exp (11 / 2) * (4 : ℝ) ^ (1 / 2 : ℝ)

theorem horizontalGammaConstant_pos : 0 < horizontalGammaConstant := by
  unfold horizontalGammaConstant
  positivity

theorem gamma_strip_ratio_of_digamma
    (hd : ∀ z : ℂ, 1 / 4 ≤ z.re →
      ‖digamma z - (Real.log (1 + ‖z‖) : ℂ)‖ ≤ 10)
    {x y : ℝ} (hx : x ∈ Icc (-(1 / 4 : ℝ)) (3 / 4)) (hy : 1 ≤ y) :
    ‖Gamma (zetaPoint x y)‖ ≤
      (horizontalGammaConstant * y ^ (1 / 2 : ℝ)) * ‖Gamma (zetaPoint (1 / 4) y)‖ := by
  let F (t : ℝ) := Real.log ‖Gamma (zetaPoint t y)‖
  let C := 11 + Real.log (4 * y)
  have hy' : 0 < y := by linarith
  have hC : 0 ≤ C := by
    have h := Real.log_nonneg (show 1 ≤ 4 * y by linarith)
    dsimp [C]
    linarith
  have hD (u : ℝ) (_ : u ∈ Icc (-(1 / 4 : ℝ)) (3 / 4)) :
      HasDerivWithinAt F (digamma (zetaPoint u y)).re (Icc (-(1 / 4 : ℝ)) (3 / 4)) u :=
    (horizontalLogGamma_hasDerivAt u y hy').hasDerivWithinAt
  have hb (u : ℝ) (hu : u ∈ Icc (-(1 / 4 : ℝ)) (3 / 4)) :
      ‖(digamma (zetaPoint u y)).re‖ ≤ C := by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm (digamma (zetaPoint u y))).trans
      (horizontalDigamma_norm hd hu hy)
  have hc : (1 / 4 : ℝ) ∈ Icc (-(1 / 4 : ℝ)) (3 / 4) := by constructor <;> norm_num
  have hmean := (convex_Icc (-(1 / 4 : ℝ)) (3 / 4)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hD hb hc hx
  have hΔ : F x - F (1 / 4) ≤ C / 2 := by
    have hdist : ‖x - (1 / 4 : ℝ)‖ ≤ 1 / 2 := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h := hmean.trans (mul_le_mul_of_nonneg_left hdist hC)
    rw [Real.norm_eq_abs, show C * (1 / 2) = C / 2 by ring] at h
    exact (le_abs_self _).trans h
  have hp (u : ℝ) : 0 < ‖Gamma (zetaPoint u y)‖ := by
    apply norm_pos_iff.mpr (Gamma_ne_zero _)
    intro m e
    have h := congrArg Complex.im e
    simp only [zetaPoint_im, neg_im, natCast_im, neg_zero] at h
    linarith
  have hExp : ‖Gamma (zetaPoint x y)‖ / ‖Gamma (zetaPoint (1 / 4) y)‖ ≤ Real.exp (C / 2) := by
    have h := Real.exp_le_exp.mpr hΔ
    simpa only [F, Real.exp_sub, Real.exp_log (hp x), Real.exp_log (hp (1 / 4))] using h
  have he : Real.exp (C / 2) = horizontalGammaConstant * y ^ (1 / 2 : ℝ) := by
    unfold C horizontalGammaConstant
    rw [show (11 + Real.log (4 * y)) / 2 = 11 / 2 + Real.log (4 * y) * (1 / 2) by ring,
      Real.exp_add, ← Real.rpow_def_of_pos (by positivity : 0 < 4 * y), Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hy'.le]
    ring
  exact (div_le_iff₀ (hp (1 / 4))).mp (he ▸ hExp)

end MertensBarrier

open private NegMomentsHeight.exists_height from Conjectures.NegMoments.ZetaUnweightedGoodHeight
open private NegMomentsGW.digamma_log_bound from Conjectures.NegMoments.ZetaGuinandWeilInequality

namespace MertensBarrier

theorem riemannHypothesis_of_strip
    (hr : ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2) :
    RiemannHypothesis := by
  intro s hs htr _
  have hlo : 0 < s.re := by
    by_contra! h
    exact htr ((riemannZeta_eq_zero_iff_of_re_nonpos h).mp hs)
  have hhi : s.re < 1 := lt_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h hs)
  exact hr s hlo hhi hs

theorem exists_reciprocal_good_height
    (hr : ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2) :
    ∃ A : ℝ, 0 < A ∧ ∀ X : ℝ, 1000000 ≤ X →
      ∃ H : ℝ, X ≤ H ∧ H ≤ 2 * X ∧
        ∀ σ ∈ Set.Icc (-(1 / 2 : ℝ)) (3 / 2),
          riemannZeta (zetaPoint σ H) ≠ 0 ∧ ‖(riemannZeta (zetaPoint σ H))⁻¹‖ ≤
            A * (H / 2) ^ (1 / 2 : ℝ) := by
  refine ⟨8 * Real.pi ^ (1 / 2 : ℝ) * horizontalGammaConstant,
    by have := horizontalGammaConstant_pos; positivity, ?_⟩
  intro X hX
  obtain ⟨H, hH, hH', hzeta⟩ := NegMomentsHeight.exists_height hX (d := 1 / 2) le_rfl (by norm_num)
  refine ⟨H, hH, hH', ?_⟩
  intro σ hσ
  have hp : 0 < H := by linarith
  have h0 : riemannZeta (zetaHorizontalLine H 0) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    exact ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le
      (by simpa [zetaHorizontalLine] using hzeta))
  have hderiv := (Conjectures.NegMoments.ZetaHadamardVerticalDeriv (riemannHypothesis_of_strip hr)).1
  have hmono := horizontal_numerator_norm_le hr
    (by simpa only [xiNumeratorFactor, zetaHorizontalLine, Complex.Gammaℝ_def, mul_assoc] using hderiv)
    (t := H) (x := σ - 1 / 2) hp.ne' h0
  have hmono' :
      ‖xiFactor (zetaPoint (1 / 2) H) * riemannZeta (zetaPoint (1 / 2) H)‖ ≤
        ‖xiFactor (zetaPoint σ H) * riemannZeta (zetaPoint σ H)‖ := by
    simpa only [xiFactor, xiNumeratorFactor, zetaPoint, zetaHorizontalLine, add_zero,
      show (1 / 2 : ℝ) + (σ - 1 / 2) = σ by ring] using hmono
  have hsize := xiFactor_strip_ratio horizontalGammaConstant horizontalGammaConstant_pos.le
    (fun _ _ hx hy => gamma_strip_ratio_of_digamma (fun _ hz => NegMomentsGW.digamma_log_bound hz) hx hy)
    σ H hσ (by linarith)
  obtain ⟨hNZ, hbound⟩ := inv_zeta_le_of_factor_comparison _ _ _ hp hsize hzeta hmono'
  exact ⟨hNZ, hbound.trans_eq (by ring)⟩

end MertensBarrier

open private NegMomentsGW.Landau.exists_good_shift_height_zeta from Conjectures.NegMoments.ZetaGuinandWeilInequality

namespace MertensBarrier

noncomputable def logDerivativeHeightConstant : ℝ :=
  3000 * (Real.log 5760 + 2)^2

theorem logDerivativeHeightConstant_nonneg : 0 ≤ logDerivativeHeightConstant := by
  unfold logDerivativeHeightConstant
  positivity

theorem good_height_log_bound {U T : ℝ} (hU : 2 ≤ U) (hUT : U ≤ T)
    (hT : 3 ≤ T) (hlog : 1 ≤ Real.log T) :
    3000 * Real.log (1440 * (U + 3)^2)^2 ≤ logDerivativeHeightConstant * Real.log T^2 := by
  have hP : 1 ≤ 1440 * (U + 3)^2 := by
    have hS := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) (show 5 ≤ U + 3 by linarith) 2
    linarith
  have h : Real.log (1440 * (U + 3)^2) ≤ (Real.log 5760 + 2) * Real.log T := by
    calc
      _ ≤ Real.log (5760 * T^2) := by
        refine Real.log_le_log (by linarith) ?_
        have hS := pow_le_pow_left₀ (show 0 ≤ U + 3 by linarith) (show U + 3 ≤ 2 * T by linarith) 2
        nlinarith only [hS]
      _ = Real.log 5760 + 2 * Real.log T := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        norm_num
      _ ≤ _ := by
        have hlogC : 0 ≤ Real.log 5760 := Real.log_nonneg (by norm_num)
        nlinarith only [mul_nonneg hlogC (sub_nonneg.mpr hlog)]
  calc
    _ ≤ 3000 * ((Real.log 5760 + 2) * Real.log T)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hP) h 2) (by norm_num)
    _ = _ := by unfold logDerivativeHeightConstant; ring

theorem exists_logDerivative_good_height (hr : RiemannHypothesis)
    {U T : ℝ} (hU : 2 ≤ U) (hUT : U ≤ T) (hT : 3 ≤ T) (hlog : 1 ≤ Real.log T) :
    ∃ V : ℝ, U ≤ V ∧ V ≤ U + 1 ∧ ∀ σ ∈ Icc (1 / 2 : ℝ) (3 / 2),
      riemannZeta (zetaPoint σ V) ≠ 0 ∧
      ‖deriv riemannZeta (zetaPoint σ V) / riemannZeta (zetaPoint σ V)‖ ≤
        logDerivativeHeightConstant * Real.log T^2 := by
  obtain ⟨V, hV, hV', hE⟩ := NegMomentsGW.Landau.exists_good_shift_height_zeta hr hU
  refine ⟨V, hV, hV', fun σ hσ => ?_⟩
  obtain ⟨hZ, hD⟩ := hE σ V (by linarith [hσ.1]) hσ.2 (Or.inl rfl)
  exact ⟨hZ, hD.trans (good_height_log_bound hU hUT hT hlog)⟩

theorem no_strip_zero_at_good_height
    (hr : ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2)
    (V : ℝ) (hV : riemannZeta (zetaPoint (1 / 2) V) ≠ 0)
    (s : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 1) (hsV : s.im = V) :
    riemannZeta s ≠ 0 := by
  intro h
  have he : s = zetaPoint (1 / 2) V := Complex.ext
    (by simpa [zetaPoint] using hr s hs0 hs1 h) (by simpa [zetaPoint] using hsV)
  exact hV (he ▸ h)

end MertensBarrier

open Complex MeasureTheory Set Filter
open scoped Topology Interval

open private NegMomentVertical.strip_iff NegMomentVertical.orders
  from Conjectures.NegMoments.ZetaHadamardVerticalDeriv

open private NegMomentsGW.rectBdInt NegMomentsGW.residue_rectangle_simple_poles
  NegMomentsGW.logDeriv_eq_order_div_add_analytic NegMomentsGW.pos_mul_eq_residue_div_add_analytic
  NegMomentsGW.xi_ratio NegMomentsGW.xi_logDeriv_conj NegMomentsGW.xi_neg_logDeriv_eq_one_sub
  NegMomentsGW.xi_logDeriv_eq_of_re_gt_neg_two NegMomentsGW.logDeriv_Gammaℝ_of_re_gt_neg_two
  from Conjectures.NegMoments.ZetaGuinandWeilInequality

namespace MertensBarrier

noncomputable def xiLogDeriv (s : ℂ) : ℂ :=
  deriv contourXi s / contourXi s

theorem xiLogDeriv_split {s : ℂ} (hs : -2 < s.re) (h0 : s ≠ 0) (h1 : s ≠ 1)
    (hz : riemannZeta s ≠ 0) :
    xiLogDeriv s = deriv riemannZeta s / riemannZeta s +
      (1 / s + 1 / (s - 1) - (Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * digamma (s / 2)) := by
  rw [xiLogDeriv, NegMomentsGW.xi_ratio, NegMomentsGW.xi_logDeriv_eq_of_re_gt_neg_two hs h0 h1 hz,
    NegMomentsGW.logDeriv_Gammaℝ_of_re_gt_neg_two hs h0]
  ring

theorem xiLogDeriv_split_right {s : ℂ} (hs : 1 < s.re) :
    xiLogDeriv s = deriv riemannZeta s / riemannZeta s +
      (1 / s + 1 / (s - 1) - (Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * digamma (s / 2)) := by
  have h0 : s ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
  have h1 : s ≠ 1 := by rintro rfl; exact lt_irrefl _ hs
  exact xiLogDeriv_split (by linarith) h0 h1 (riemannZeta_ne_zero_of_one_lt_re hs)

theorem rectangle_xi_logDeriv_weighted_simple
    (simple : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → deriv riemannZeta ρ ≠ 0)
    (W : ℂ → ℂ) (hW : Differentiable ℂ W)
    {σ B H : ℝ} (hσ : 1 < σ) (hBH : B < H)
    (hfree : ∀ p : ℂ, 0 < p.re → p.re < 1 → (p.im = B ∨ p.im = H) → riemannZeta p ≠ 0) :
    ∃ Z : Finset ℂ,
      (∀ z : ℂ, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ B < z.im ∧ z.im < H ∧ riemannZeta z = 0) ∧
      NegMomentsGW.rectBdInt (1 - σ) σ B H (fun z => xiLogDeriv z * W z) =
        2 * Real.pi * I * ∑ z ∈ Z, W z := by
  classical
  let S : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ B < z.im ∧ z.im < H ∧ riemannZeta z = 0}
  have hcompact : IsCompact (Icc (0 : ℝ) 1 ×ℂ Icc B H) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hf : S.Finite := hcompact.inter_riemannZetaZeros_finite.subset
    (fun z hz => ⟨⟨⟨hz.1.le, hz.2.1.le⟩, ⟨hz.2.2.1.le, hz.2.2.2.1.le⟩⟩, hz.2.2.2.2⟩)
  let Z := hf.toFinset
  have hm (z : ℂ) : z ∈ Z ↔ z ∈ S := Set.Finite.mem_toFinset hf
  have hd := contourXi_differentiable
  have h0 : contourXi 0 ≠ 0 := by rw [contourXi_zero]; norm_num
  have hl : AnalyticOnNhd ℂ contourXi univ :=
    analyticOnNhd_univ_iff_differentiable.mpr hd
  refine ⟨Z, hm, ?_⟩
  apply NegMomentsGW.residue_rectangle_simple_poles _ _ _ _ _ _ _ (by linarith) hBH
  · intro z hz
    have h := (hm z).1 hz
    exact ⟨by linarith [h.1], by linarith [h.2.1], h.2.2.1, h.2.2.2.1⟩
  · intro z hz
    obtain ⟨hzrect, hzZ⟩ := hz
    have hloc : B ≤ z.im ∧ z.im ≤ H := hzrect.2
    have hn : contourXi z ≠ 0 := by
      intro he
      obtain ⟨hre, hre', hz0⟩ := (NegMomentVertical.strip_iff z).mpr he
      have hi0 : B < z.im :=
        hloc.1.lt_of_ne (fun e => hfree z hre hre' (Or.inl e.symm) hz0)
      have hi1 : z.im < H :=
        hloc.2.lt_of_ne (fun e => hfree z hre hre' (Or.inr e) hz0)
      exact hzZ ((hm z).2 ⟨hre, hre', hi0, hi1, hz0⟩)
    exact (((hd.deriv z).div (hd z) hn).mul (hW z)).differentiableWithinAt
  · intro z hz
    obtain ⟨hre, hre', _, _, hz0⟩ := (hm z).1 hz
    have hnot : ¬ ∀ᶠ s in 𝓝 z, contourXi s = 0 := by
      intro e
      exact h0 (hl.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ z) e (mem_univ 0))
    have hz1 : z ≠ 1 := by
      rintro rfl
      exact lt_irrefl _ hre'
    have hord : analyticOrderNatAt contourXi z = 1 := by
      rw [NegMomentVertical.orders ⟨z, hre, hre', hz0⟩, analyticOrderNatAt,
        (analyticOn_riemannZeta z hz1).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz0
          (simple z hre hre' hz0)]
      rfl
    obtain ⟨g, hg, he⟩ := NegMomentsGW.logDeriv_eq_order_div_add_analytic
      contourXi z (hd.analyticAt z) hnot
    simpa only [xiLogDeriv, hord, Nat.cast_one, one_mul] using
      (NegMomentsGW.pos_mul_eq_residue_div_add_analytic hg (hW.analyticAt z)
        (he.mono fun _ h => h.2))

theorem xiLogDeriv_reflect_conj (s : ℂ) :
    xiLogDeriv (1 - starRingEnd ℂ s) = -starRingEnd ℂ (xiLogDeriv s) := by
  rw [xiLogDeriv, xiLogDeriv, NegMomentsGW.xi_ratio, NegMomentsGW.xi_ratio,
    ← NegMomentsGW.xi_neg_logDeriv_eq_one_sub, NegMomentsGW.xi_logDeriv_conj]

theorem xiLogDeriv_horizontal_reflect_norm (x t : ℝ) :
    ‖xiLogDeriv (((1 - x : ℝ) : ℂ) + (t : ℂ) * I)‖ =
      ‖xiLogDeriv ((x : ℂ) + (t : ℂ) * I)‖ := by
  have he : ((1 - x : ℝ) : ℂ) + (t : ℂ) * I = 1 - starRingEnd ℂ ((x : ℂ) + (t : ℂ) * I) := by
    apply Complex.ext <;> simp
  rw [he, xiLogDeriv_reflect_conj, norm_neg, Complex.norm_conj]

theorem xiLogDeriv_strip_norm_le {σ t C : ℝ}
    (h : ∀ x ∈ Icc (1 / 2 : ℝ) σ, ‖xiLogDeriv ((x : ℂ) + (t : ℂ) * I)‖ ≤ C) :
    ∀ x ∈ Icc (1 - σ) σ, ‖xiLogDeriv ((x : ℂ) + (t : ℂ) * I)‖ ≤ C := by
  intro x hx
  rcases le_or_gt (1 / 2 : ℝ) x with hx₀ | hx₀
  · exact h x ⟨hx₀, hx.2⟩
  · have hmem : 1 - x ∈ Icc (1 / 2 : ℝ) σ := ⟨by linarith, by linarith [hx.1]⟩
    rw [← xiLogDeriv_horizontal_reflect_norm]
    exact h (1 - x) hmem

theorem xiLogDeriv_vertical_reflect
    (W : ℂ → ℂ) (hW : ∀ s, W (1 - starRingEnd ℂ s) = starRingEnd ℂ (W s))
    (σ : ℝ) {B H : ℝ} (hBH : B ≤ H) :
    (∫ t in B..H, xiLogDeriv (((1 - σ : ℝ) : ℂ) + (t : ℂ) * I) *
        W (((1 - σ : ℝ) : ℂ) + (t : ℂ) * I)) =
      -starRingEnd ℂ (∫ t in B..H, xiLogDeriv ((σ : ℂ) + (t : ℂ) * I) *
        W ((σ : ℂ) + (t : ℂ) * I)) := by
  let f (t : ℝ) := xiLogDeriv ((σ : ℂ) + (t : ℂ) * I) * W ((σ : ℂ) + (t : ℂ) * I)
  have he (t : ℝ) :
      ((1 - σ : ℝ) : ℂ) + (t : ℂ) * I = 1 - starRingEnd ℂ ((σ : ℂ) + (t : ℂ) * I) := by
    apply Complex.ext <;> simp
  calc
    _ = ∫ t in B..H, -starRingEnd ℂ (f t) := by
      congr 1
      funext t
      dsimp [f]
      rw [he, xiLogDeriv_reflect_conj, hW, map_mul, neg_mul]
    _ = _ := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le hBH,
        intervalIntegral.integral_of_le hBH]
      exact congrArg Neg.neg integral_conj


end MertensBarrier

open private NegMomentsGW.digamma_log_bound from Conjectures.NegMoments.ZetaGuinandWeilInequality

namespace MertensBarrier

theorem exists_xi_logDerivative_good_height
    (hr : ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2)
    {U T : ℝ} (hU : 2 ≤ U) (hUT : U + 1 ≤ T) (hlog : 1 ≤ Real.log T) :
    ∃ V : ℝ, U ≤ V ∧ V ≤ U + 1 ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → s.im = V → riemannZeta s ≠ 0) ∧
      ∀ x ∈ Icc (1 - (3 / 2 : ℝ)) (3 / 2),
        ‖xiLogDeriv (zetaPoint x V)‖ ≤
          (logDerivativeHeightConstant + MGHZeta.archConstant) * Real.log T ^ 2 := by
  have hT : 3 ≤ T := by linarith
  obtain ⟨V, hV₁, hV₂, hgood⟩ :=
    exists_logDerivative_good_height (riemannHypothesis_of_strip hr) hU (by linarith) hT hlog
  have hcritical := (hgood (1 / 2) ⟨le_rfl, by norm_num⟩).1
  refine ⟨V, hV₁, hV₂, no_strip_zero_at_good_height hr V hcritical, ?_⟩
  apply xiLogDeriv_strip_norm_le
  intro x hx
  obtain ⟨hZ, hD⟩ := hgood x hx
  have hrx : (zetaPoint x V).re = x := by simp [zetaPoint]
  have hiy : (zetaPoint x V).im = V := by simp [zetaPoint]
  have h₀ : zetaPoint x V ≠ 0 :=
    Complex.ne_zero_of_re_pos (by rw [hrx]; linarith [hx.1])
  have h₁ : zetaPoint x V ≠ 1 := by
    intro he
    rw [he, Complex.one_im] at hiy
    linarith
  change ‖xiLogDeriv (zetaPoint x V)‖ ≤ _
  rw [xiLogDeriv_split (by rw [hrx]; linarith [hx.1]) h₀ h₁ hZ]
  change ‖deriv riemannZeta (zetaPoint x V) / riemannZeta (zetaPoint x V) +
    MGHZeta.archPart (zetaPoint x V)‖ ≤ _
  have hA : ‖MGHZeta.archPart (zetaPoint x V)‖ ≤ MGHZeta.archConstant * Real.log T :=
    MGHZeta.archPart_norm (fun _ h => NegMomentsGW.digamma_log_bound h) (by linarith) hlog hx.1
      (by linarith [hx.2]) (by linarith) (by linarith)
  have hlogSq : Real.log T ≤ Real.log T ^ 2 := by
    nlinarith only [mul_nonneg (by linarith : 0 ≤ Real.log T) (sub_nonneg.mpr hlog)]
  calc
    _ ≤ ‖deriv riemannZeta (zetaPoint x V) / riemannZeta (zetaPoint x V)‖ +
      ‖MGHZeta.archPart (zetaPoint x V)‖ := norm_add_le _ _
    _ ≤ logDerivativeHeightConstant * Real.log T ^ 2 + MGHZeta.archConstant * Real.log T := by
      linarith only [hD, hA]
    _ ≤ logDerivativeHeightConstant * Real.log T ^ 2 + MGHZeta.archConstant * Real.log T ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_left hlogSq MGHZeta.archConstant_pos.le]
    _ = _ := by ring

end MertensBarrier

open private NegMomentsGW.rectBdInt NegMomentsGW.residue_rectangle_simple_poles from
  Conjectures.NegMoments.ZetaGuinandWeilInequality

namespace MertensBarrier

theorem squareMoebiusMean_log_lower (N : ℕ) (hN : 1 ≤ N) :
    Real.log ((N - 1 : ℕ) : ℝ) / 3 ≤ squareMoebiusMean N := by
  classical
  have hset : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [squareMoebiusMean, hset, Finset.sum_insert (by simp), Nat.cast_zero, div_zero, zero_add]
  exact MGHZeta.squarefree_harmonic (N - 1)

theorem reciprocal_rect_residue
    (hr : ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2)
    (simple : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → deriv riemannZeta ρ ≠ 0)
    (N : ℕ) {B H : ℝ} (hB : 0 < B) (hBH : B < H)
    (hBz : riemannZeta (zetaPoint (1 / 2) B) ≠ 0)
    (hHz : riemannZeta (zetaPoint (1 / 2) H) ≠ 0) :
    ∃ Z : Finset ℂ,
      (∀ z : ℂ, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ B < z.im ∧ z.im < H ∧ riemannZeta z = 0) ∧
      zetaRectBdInt (-(1 / 2)) (3 / 2) B H (weightedReciprocal N) =
        2 * Real.pi * I * ∑ z ∈ Z, moebiusMollifier N (1 - z) / deriv riemannZeta z := by
  exact rectangle_inverse_zeta_weighted NegMomentsGW.residue_rectangle_simple_poles simple
    (fun s => moebiusMollifier N (1 - s)) (moebiusMollifier_one_sub_differentiable N) B H hB hBH
    (fun s hs0 hs1 h => h.elim (no_strip_zero_at_good_height hr B hBz s hs0 hs1)
      (no_strip_zero_at_good_height hr H hHz s hs0 hs1))

theorem good_height_sqrt_le {t T : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ T) :
    (t / 2) ^ (1 / 2 : ℝ) ≤ Real.sqrt T := by
  rw [← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt (by linarith)

end MertensBarrier

open private NegMomentsGW.digamma_log_bound NegMomentsGW.differentiableOn_digamma_rightHalf from
  Conjectures.NegMoments.ZetaGuinandWeilInequality

namespace MertensBarrier

noncomputable def squareMollifier (N : ℕ) (s : ℂ) : ℂ :=
  moebiusMollifier N s * moebiusMollifier N (1 - s)

theorem moebiusMollifier_eq_inclusive (N : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    moebiusMollifier N s = MGHZeta.mollifier (N - 1) s := by
  have h := MGHZeta.mollifier_lseries_eq (N - 1) s
  rw [Nat.sub_add_cancel hN] at h
  exact h

theorem squareMollifier_reflect (N : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    squareMollifier N (1 - starRingEnd ℂ s) = starRingEnd ℂ (squareMollifier N s) := by
  have hconj (z : ℂ) : 1 - starRingEnd ℂ z = starRingEnd ℂ (1 - z) := by simp
  simp only [squareMollifier, moebiusMollifier_eq_inclusive N hN,
    hconj, sub_sub_cancel,
    MGHZeta.mollifier_conj, map_mul]
  ring

theorem squareMollifier_at_zero (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : s.re = 1 / 2) :
    squareMollifier N s = (‖moebiusMollifier N (1 - s)‖^2 : ℝ) := by
  simpa only [squareMollifier, moebiusMollifier_eq_inclusive N hN] using
    MGHZeta.mollifier_reflect hs (N - 1)

theorem squareMollifier_differentiable (N : ℕ) :
    Differentiable ℂ (squareMollifier N) :=
  (differentiable_moebiusMollifier N).mul (moebiusMollifier_one_sub_differentiable N)

theorem squareMollifier_norm_le (N : ℕ) (s : ℂ) (h₀ : -1 ≤ s.re) (h₁ : s.re ≤ 2) :
    ‖squareMollifier N s‖ ≤ (N : ℝ)^4 := by
  rw [squareMollifier, norm_mul, show (N : ℝ)^4 = (N : ℝ)^2 * (N : ℝ)^2 by ring]
  exact mul_le_mul (mollifier_norm_le_N_sq N s h₀) (mollifier_norm_le_N_sq N (1 - s) (by
    simp only [sub_re, one_re]
    linarith)) (norm_nonneg _) (sq_nonneg _)

noncomputable def mangoldtIntegralConstant : ℝ :=
  4 * ∑' m : ℕ, ‖LSeries.term (fun n : ℕ => (Real.log (n : ℝ) : ℂ)) (3 / 2 : ℂ) m‖

theorem mangoldtIntegralConstant_nonneg : 0 ≤ mangoldtIntegralConstant :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ => norm_nonneg _)

theorem squareMollifier_zeta_vertical {B H T : ℝ} (hBH : B ≤ H) (hB : 0 ≤ B) (hHT : H ≤ T)
    (hLog : 1 ≤ Real.log T) (N : ℕ) (hLogN : Real.log (N : ℝ) ≤ Real.log T)
    (hNcube : (N : ℝ)^3 ≤ T) :
    ‖∫ t in B..H, deriv riemannZeta (zetaPoint (3 / 2) t) /
      riemannZeta (zetaPoint (3 / 2) t) * squareMollifier N (zetaPoint (3 / 2) t)‖ ≤
      (2 + mangoldtIntegralConstant) * T * Real.log T^2 := by
  let g (t : ℝ) : ℂ := moebiusMollifier N (1 - zetaPoint (3 / 2) t) *
    (moebiusMollifier N (zetaPoint (3 / 2) t) *
      (-deriv riemannZeta (zetaPoint (3 / 2) t) / riemannZeta (zetaPoint (3 / 2) t)))
  have h := moebius_mollified_logDerivative_mean (σ := 3 / 2) (by norm_num) (by norm_num) hBH N
  have hh : ‖∫ t in B..H, g t‖ ≤ (H - B) * (Real.log (N : ℝ) * (1 + Real.log (N : ℝ))) +
      mangoldtIntegralConstant * (N : ℝ)^3 := by
    convert h using 1
    · rfl
    · unfold mangoldtIntegralConstant
      simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
  have he (t : ℝ) : deriv riemannZeta (zetaPoint (3 / 2) t) /
      riemannZeta (zetaPoint (3 / 2) t) * squareMollifier N (zetaPoint (3 / 2) t) = -g t := by
    simp only [g, squareMollifier, neg_div]
    ring
  simp_rw [he, intervalIntegral.integral_neg, norm_neg]
  refine hh.trans ?_
  have hlognon : 0 ≤ Real.log T := by linarith
  have hNlognon : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg _
  calc
    _ ≤ T * (Real.log T * (2 * Real.log T)) + mangoldtIntegralConstant * (T * Real.log T^2) := by
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left
        (hNcube.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hLog))) mangoldtIntegralConstant_nonneg)
      gcongr <;> linarith
    _ = _ := by ring

theorem squareMollifier_arch_vertical {B H T : ℝ} (hT : 2 ≤ T) (hLog : 1 ≤ Real.log T)
    (hB : 1 ≤ B) (hBH : B ≤ H) (hH : H ≤ T)
    (N : ℕ) (hN : 2 ≤ N) (hLogN : Real.log (N : ℝ) ≤ Real.log T)
    (hNcube : (N : ℝ)^3 ≤ T) (hNfour : (N : ℝ)^4 ≤ T) :
    ‖∫ t in B..H, MGHZeta.archPart (zetaPoint (3 / 2) t) *
      squareMollifier N (zetaPoint (3 / 2) t)‖ ≤ 9 * MGHZeta.archConstant * T * Real.log T^2 := by
  have hN' : 1 ≤ N := by omega
  have hcast : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
  have hpos : 0 < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
  simpa only [zetaPoint, squareMollifier, moebiusMollifier_eq_inclusive N hN', MGHZeta.archWeighted] using
    MGHZeta.archWeighted_integral (fun _ h => NegMomentsGW.digamma_log_bound h)
      NegMomentsGW.differentiableOn_digamma_rightHalf hT hLog (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)
      (by norm_num) hB hBH hH (N - 1) ((Real.log_le_log hpos hcast).trans hLogN)
      ((pow_le_pow_left₀ hpos.le hcast 3).trans hNcube)
      ((pow_le_pow_left₀ hpos.le hcast 4).trans hNfour)

end MertensBarrier

namespace MertensBarrier

noncomputable def squareMollifierVerticalConstant : ℝ :=
  2 + mangoldtIntegralConstant + 9 * MGHZeta.archConstant

theorem squareMollifierVerticalConstant_pos : 0 < squareMollifierVerticalConstant := by
  unfold squareMollifierVerticalConstant
  linarith [mangoldtIntegralConstant_nonneg, MGHZeta.archConstant_pos]

theorem squareMollifier_xi_right_vertical {B H T : ℝ} (hT : 2 ≤ T) (hLog : 1 ≤ Real.log T)
    (hB : 1 ≤ B) (hBH : B ≤ H) (hH : H ≤ T)
    (N : ℕ) (hN : 2 ≤ N) (hLogN : Real.log (N : ℝ) ≤ Real.log T)
    (hNcube : (N : ℝ)^3 ≤ T) (hNfour : (N : ℝ)^4 ≤ T) :
    ‖∫ t in B..H, xiLogDeriv (zetaPoint (3 / 2) t) *
      squareMollifier N (zetaPoint (3 / 2) t)‖ ≤
      squareMollifierVerticalConstant * T * Real.log T^2 := by
  let v := zetaPoint (3 / 2)
  let gz (s : ℂ) := deriv riemannZeta s / riemannZeta s * squareMollifier N s
  let ga (s : ℂ) := MGHZeta.archPart s * squareMollifier N s
  have hv : Continuous v := by unfold v zetaPoint; fun_prop
  have hGz : Continuous (fun t => gz (v t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hr : 1 < (v t).re := by norm_num [v, zetaPoint_re]
    have h1 : v t ≠ 1 := by rintro h; rw [h, one_re] at hr; exact (lt_irrefl _ hr)
    have hζ := analyticOn_riemannZeta (v t) h1
    exact ((hζ.deriv.continuousAt.div hζ.continuousAt (riemannZeta_ne_zero_of_one_lt_re hr)).mul
      ((squareMollifier_differentiable N (v t)).continuousAt)).comp hv.continuousAt
  have hGa : ContinuousOn (fun t => ga (v t)) (Icc B H) := by
    intro t ht
    have hr : 0 < (v t).re := by norm_num [v, zetaPoint_re]
    have hi : 0 < (v t).im := by simp only [v, zetaPoint_im]; linarith [ht.1]
    exact (((MGHZeta.archPart_differentiable NegMomentsGW.differentiableOn_digamma_rightHalf
      hr hi).continuousAt.mul ((squareMollifier_differentiable N (v t)).continuousAt)).comp
      hv.continuousAt).continuousWithinAt
  have he (t : ℝ) : xiLogDeriv (v t) * squareMollifier N (v t) = gz (v t) + ga (v t) := by
    rw [xiLogDeriv_split_right (by norm_num [v, zetaPoint_re])]
    change (_ + MGHZeta.archPart _) * _ = _ + _
    exact add_mul _ _ _
  change ‖∫ t in B..H, xiLogDeriv (v t) * squareMollifier N (v t)‖ ≤ _
  simp_rw [he]
  rw [intervalIntegral.integral_add (hGz.intervalIntegrable _ _) (hGa.intervalIntegrable_of_Icc hBH)]
  apply (norm_add_le _ _).trans
  have h₁ := squareMollifier_zeta_vertical hBH (by linarith : 0 ≤ B) hH hLog N hLogN hNcube
  have h₂ := squareMollifier_arch_vertical hT hLog hB hBH hH N hN hLogN hNcube hNfour
  calc
    _ ≤ (2 + mangoldtIntegralConstant) * T * Real.log T^2 +
        9 * MGHZeta.archConstant * T * Real.log T^2 := add_le_add h₁ h₂
    _ = _ := by unfold squareMollifierVerticalConstant; ring

noncomputable def squareMollifierBandConstant : ℝ :=
  2 * (logDerivativeHeightConstant + MGHZeta.archConstant) + squareMollifierVerticalConstant

theorem squareMollifierBandConstant_pos : 0 < squareMollifierBandConstant := by
  unfold squareMollifierBandConstant
  linarith [logDerivativeHeightConstant_nonneg, squareMollifierVerticalConstant_pos, MGHZeta.archConstant_pos]

/-- The residues of the completed-zeta logarithmic derivative give the sampled square. -/
theorem squareMollifier_xi_band
    (hr : ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2)
    (simple : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → deriv riemannZeta ρ ≠ 0)
    {B H T : ℝ} (hT : 2 ≤ T) (hLog : 1 ≤ Real.log T)
    (hB : 1 ≤ B) (hBH : B < H) (hH : H ≤ T)
    (N : ℕ) (hN : 2 ≤ N) (hLogN : Real.log (N : ℝ) ≤ Real.log T)
    (hNcube : (N : ℝ)^3 ≤ T) (hNfour : (N : ℝ)^4 ≤ T)
    (hNoZero : ∀ s : ℂ, 0 < s.re → s.re < 1 → (s.im = B ∨ s.im = H) → riemannZeta s ≠ 0)
    (hHoriz : ∀ v ∈ ({B, H} : Finset ℝ), ∀ x ∈ Icc (-(1 / 2 : ℝ)) (3 / 2),
      ‖xiLogDeriv (zetaPoint x v)‖ ≤ (logDerivativeHeightConstant + MGHZeta.archConstant) * Real.log T^2) :
    ∃ S : Finset ℂ,
      (∀ z : ℂ, z ∈ S ↔ 0 < z.re ∧ z.re < 1 ∧ B < z.im ∧ z.im < H ∧ riemannZeta z = 0) ∧
      ∑ z ∈ S, ‖moebiusMollifier N (1 - z)‖^2 ≤ squareMollifierBandConstant * T * Real.log T^2 := by
  classical
  let W := squareMollifier N
  let f (z : ℂ) := xiLogDeriv z * W z
  obtain ⟨S, hS, hrS⟩ := rectangle_xi_logDeriv_weighted_simple simple W
    (squareMollifier_differentiable N) (σ := 3 / 2) (by norm_num) hBH hNoZero
  refine ⟨S, hS, ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hR := squareMollifier_xi_right_vertical hT hLog hB hBH.le hH N hN hLogN hNcube hNfour
  have hL : ‖∫ t in B..H, f (zetaPoint (-(1 / 2)) t)‖ ≤
      squareMollifierVerticalConstant * T * Real.log T^2 := by
    have hrefl := xiLogDeriv_vertical_reflect W (squareMollifier_reflect N hN1) (3 / 2) hBH.le
    have heL : (1 - (3 / 2 : ℝ)) = -(1 / 2) := by norm_num
    rw [heL] at hrefl
    change ‖∫ t in B..H, xiLogDeriv (zetaPoint (-(1 / 2)) t) * W (zetaPoint (-(1 / 2)) t)‖ ≤ _
    rw [show (∫ t in B..H, xiLogDeriv (zetaPoint (-(1 / 2)) t) * W (zetaPoint (-(1 / 2)) t)) = _ from hrefl,
      norm_neg, Complex.norm_conj]
    exact hR
  let C := logDerivativeHeightConstant + MGHZeta.archConstant
  have hC : 0 ≤ C := by dsimp [C]; linarith [logDerivativeHeightConstant_nonneg, MGHZeta.archConstant_pos]
  have hHor v (hv : v ∈ ({B, H} : Finset ℝ)) x (hx : x ∈ Icc (-(1 / 2 : ℝ)) (3 / 2)) :
      ‖f (zetaPoint x v)‖ ≤ C * T * Real.log T^2 := by
    change ‖xiLogDeriv (zetaPoint x v) * squareMollifier N (zetaPoint x v)‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ (C * Real.log T^2) * (N : ℝ)^4 := by
        exact mul_le_mul (hHoriz v hv x hx) (squareMollifier_norm_le N _ (by
          rw [zetaPoint_re]; linarith [hx.1]) (by rw [zetaPoint_re]; linarith [hx.2]))
          (norm_nonneg _) (by positivity)
      _ ≤ (C * Real.log T^2) * T := mul_le_mul_of_nonneg_left hNfour (by positivity)
      _ = _ := by ring
  have hbd := rect_integral_le_edges f B H
    (hHor B (by simp)) (hHor H (by simp)) hR hL
  have heL : (1 - (3 / 2 : ℝ)) = -(1 / 2) := by norm_num
  rw [heL] at hrS
  apply residue_square_le_rect_bound f W B H N S _
    (fun z hz => by
      have h := (hS z).mp hz
      exact squareMollifier_at_zero N hN1 (hr z h.1 h.2.1 h.2.2.2.2)) hrS
  unfold squareMollifierBandConstant
  nlinarith only [hbd]

end MertensBarrier

open Complex Set Filter
open scoped Topology Interval

namespace MertensBarrier

/-- Gonek’s mollified residue sum and the sampled-square bound give the negative moment. -/
theorem gonek_negative_second_moment
    (hr : ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2)
    (simple : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → deriv riemannZeta ρ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, 20 ≤ T → c * T ≤
      ∑' ρ : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0},
        ‖deriv riemannZeta ρ.1‖ ^ (-2 : ℝ) := by
  classical
  apply MGHZeta.moment_from_eventual simple first_zeta_zero
  let a : ℝ := 1 / (3072 * Real.pi)
  let b : ℝ := squareMollifierBandConstant
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := squareMollifierBandConstant_pos
  refine ⟨a^2 / b, by positivity, ?_⟩
  obtain ⟨A, hA, hGood⟩ := exists_reciprocal_good_height hr
  let D := absoluteMoebiusBound
  have hD : 0 ≤ D := absoluteMoebiusBound_nonneg
  obtain ⟨T₀, hT₀, hCut⟩ := select_short_mollifier_for_errors (4 * A) (4 * D)
    (16 * Real.pi * D^2) (1 / 1536) (by positivity) (mul_nonneg (by norm_num) hD)
    (by positivity) (by norm_num)
  filter_upwards [eventually_ge_atTop (max T₀ (16000000 : ℝ))] with T hT
  have hTT₀ : T₀ ≤ T := (le_max_left _ _).trans hT
  have hLarge : (16000000 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have h20 : 20 ≤ T := hT₀.trans hTT₀
  have hpos : 0 < T := by linarith
  obtain ⟨N, _, hN, hlog, hlogNlow, hlogN, hNcube, hNfour, hCutN⟩ := hCut T hTT₀
  obtain ⟨B, hB₀, hB₁raw, hBgood⟩ := hGood (T / 16) (by linarith)
  obtain ⟨H, hH₀, hH₁raw, hHgood⟩ := hGood (T / 4) (by linarith)
  have hB₁ : B ≤ T / 8 := by linarith
  have hH₁ : H ≤ T / 2 := by linarith
  have hB : 0 < B := by linarith
  have hBH : B < H := by linarith
  have hA0 : 0 ≤ A * Real.sqrt T := by positivity
  have hGood' {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ T)
      (htgood : ∀ x ∈ Icc (-(1 / 2 : ℝ)) (3 / 2),
        riemannZeta (zetaPoint x t) ≠ 0 ∧
        ‖(riemannZeta (zetaPoint x t))⁻¹‖ ≤ A * (t / 2) ^ (1 / 2 : ℝ)) :
      ∀ x ∈ Icc (-(1 / 2 : ℝ)) (3 / 2),
        riemannZeta (zetaPoint x t) ≠ 0 ∧ ‖(riemannZeta (zetaPoint x t))⁻¹‖ ≤ A * Real.sqrt T :=
    fun x hx => ⟨(htgood x hx).1, (htgood x hx).2.trans
      (mul_le_mul_of_nonneg_left (good_height_sqrt_le ht0 ht) hA.le)⟩
  have hBg := hGood' hB.le (by linarith) hBgood
  have hHg := hGood' (hB.trans hBH).le (by linarith) hHgood
  have hmem : (1 / 2 : ℝ) ∈ Icc (-(1 / 2 : ℝ)) (3 / 2) := by constructor <;> norm_num
  obtain ⟨Z, hZ, hEq⟩ := reciprocal_rect_residue hr simple N hB hBH (hBg _ hmem).1 (hHg _ hmem).1
  have hContour := weightedReciprocal_residue_bound N B H hB hBH.le
    (A * Real.sqrt T) (A * Real.sqrt T) hA0 hA0 hBg hHg _ hEq
  have herr : 4 * A * (Real.sqrt T * (N : ℝ) ^ 2) + 4 * D * (N : ℝ)^3 +
      16 * Real.pi * D^2 ≤ T / 1536 := by
    convert hCutN using 1 <;> ring
  have hLower : a * T * Real.log T ≤ ‖∑ z ∈ Z, moebiusMollifier N (1 - z) / deriv riemannZeta z‖ :=
    weightedReciprocal_large_lower h20 hlog hB₀ hB₁ hH₀ hH₁ le_rfl le_rfl hlogNlow
      (squareMoebiusMean_log_lower N (by omega)) hContour herr
  obtain ⟨B₀, hBb, hBb', hBb₀, hBbξ⟩ := exists_xi_logDerivative_good_height hr
    (U := B - 2) (T := T) (by linarith) (by linarith) hlog
  obtain ⟨H₁, hHh, hHh', hHh₀, hHhξ⟩ := exists_xi_logDerivative_good_height hr
    (U := H + 1) (T := T) (by linarith) (by linarith) hlog
  have hB₀H₁ : B₀ < H₁ := by linarith
  have hNzero (s : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 1) (h : s.im = B₀ ∨ s.im = H₁) :
      riemannZeta s ≠ 0 := h.elim (hBb₀ s hs0 hs1) (hHh₀ s hs0 hs1)
  have hHoriz (v : ℝ) (hv : v ∈ ({B₀, H₁} : Finset ℝ)) x
      (hx : x ∈ Icc (-(1 / 2 : ℝ)) (3 / 2)) :
      ‖xiLogDeriv (zetaPoint x v)‖ ≤
        (logDerivativeHeightConstant + MGHZeta.archConstant) * Real.log T^2 := by
    have hX : x ∈ Icc (1 - (3 / 2 : ℝ)) (3 / 2) := ⟨by linarith [hx.1], hx.2⟩
    rcases Finset.mem_insert.mp hv with hv | hv
    · exact hv ▸ hBbξ x hX
    · have hv' := Finset.mem_singleton.mp hv
      exact hv' ▸ hHhξ x hX
  obtain ⟨S, hS, hUpper⟩ := squareMollifier_xi_band hr simple (by linarith : 2 ≤ T) hlog
    (by linarith : 1 ≤ B₀) hB₀H₁ (by linarith : H₁ ≤ T) N hN hlogN hNcube hNfour hNzero hHoriz
  have hZT (z : ℂ) (hz : z ∈ Z) : z ∈ MGHZeta.zeros T := by
    obtain ⟨hz₀, hz₁, hzB, hzH, hzζ⟩ := (hZ z).mp hz
    exact ⟨hz₀, hz₁, by linarith, by linarith, hzζ⟩
  have hZS : Z ⊆ S := by
    intro z hz
    obtain ⟨hz₀, hz₁, hzB, hzH, hzζ⟩ := (hZ z).mp hz
    exact (hS z).mpr ⟨hz₀, hz₁, by linarith, by linarith, hzζ⟩
  exact MGHZeta.moment_of_finset_weight hpos (by linarith) ha hb
    (fun z => moebiusMollifier N (1 - z)) hZT hZS hLower hUpper

end MertensBarrier

theorem Conjectures.Goldbach.MertensGonekHejhalNegativeMomentsBarrier : (by
  classical
  exact ((∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2) → (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → deriv riemannZeta ρ ≠ 0) → ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, 20 ≤ T → c * T ≤ tsum (fun ρ : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0} => ‖deriv riemannZeta ρ.1‖ ^ (-2 : ℝ))) ∧ (let F₀ : ℝ → ℝ → ℝ := fun σ x => (x / 2) * Real.log (σ ^ 2 + x ^ 2) - x + σ * Real.arctan (x / σ); let u₁ : ℝ → ℝ → ℝ → ℝ := fun R σ τ => (F₀ σ (τ + R) - F₀ σ (τ - R)) / (2 * R) - (1 / 2) * Real.log (σ ^ 2 + τ ^ 2); (∀ R σ τ : ℝ, 0 < R → 0 < σ → deriv (fun s => deriv (fun s' => u₁ R s' τ) s) σ + deriv (fun t => deriv (fun t' => u₁ R σ t') t) τ = 0) ∧ (∀ R σ τ : ℝ, 0 < R → 0 < σ → -u₁ R σ τ ≤ (1 : ℝ) / 2) ∧ (∀ R σ X M : ℝ, 0 < R → 0 < σ → 0 < X → 1 ≤ M → M * Real.log (X * R / M) ≤ X * σ + M * u₁ R σ 0) ∧ (∀ c_L : ℝ, 0 < c_L → c_L ≤ (3 : ℝ) / 10 → ∃ c_bar X₀ : ℝ, 0 < c_bar ∧ 1000 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∃ (T_star R M : ℝ) (K : ℕ) (centers : Fin K → ℝ), 10 ≤ T_star ∧ 0 < R ∧ 1 ≤ M ∧ 1 ≤ K ∧ (∀ j : Fin K, T_star + 2 * R ≤ centers j ∧ centers j ≤ 2 * T_star - 2 * R) ∧ (∀ i j : Fin K, i ≠ j → 4 * R ≤ |centers i - centers j|) ∧ M ≤ (c_L / 2) * Real.log T_star / Real.log (Real.log T_star) ∧ let u_tot : ℝ → ℝ → ℝ := fun σ t => Finset.sum Finset.univ (fun j : Fin K => M * u₁ R σ (t - centers j)); (∀ σ t : ℝ, 0 < σ → deriv (fun s => deriv (fun s' => u_tot s' t) s) σ + deriv (fun y => deriv (fun y' => u_tot σ y') y) t = 0) ∧ (∀ σ_curve : ℝ → ℝ, Continuous σ_curve → (∀ t : ℝ, 0 < σ_curve t) → Real.exp (c_bar * Real.sqrt X / Real.log X) ≤ (1 / T_star) * intervalIntegral (fun t : ℝ => Real.exp (X * σ_curve t + u_tot (σ_curve t) t)) T_star (2 * T_star) MeasureTheory.volume)))) := by
  exact ⟨MertensBarrier.gonek_negative_second_moment, MertensBarrier.harmonicPotentialAndBarrier⟩
