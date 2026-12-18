import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace KcNearPointGRH

noncomputable def scale (M h : ℝ) : ℝ :=
  min (h / (Real.sqrt M * Real.log M)) (Real.log h)

noncomputable def factor (M h c : ℝ) : ℝ :=
  (1 / Real.log (2 + scale M h)) ^ c

private theorem scale_ge_one {M h : ℝ}
    (hM : Real.exp 2 ≤ M) (hh : Real.sqrt M * Real.log M ≤ h) :
    1 ≤ scale M h := by
  have hexp : 1 ≤ Real.exp (2 : ℝ) := Real.one_le_exp (by norm_num)
  have hM1 : 1 ≤ M := hexp.trans hM
  have hlog : 2 ≤ Real.log M := (Real.le_log_iff_exp_le (by positivity)).2 hM
  have hsqrt : Real.exp (1 : ℝ) ≤ Real.sqrt M := by
    rw [Real.le_sqrt (Real.exp_pos _).le (by positivity), ← Real.exp_nat_mul]
    simpa using hM
  have hunit : 1 ≤ Real.sqrt M := (Real.one_le_exp (by norm_num)).trans hsqrt
  have hs : 0 < Real.sqrt M * Real.log M := by positivity
  apply le_min
  · exact (one_le_div hs).2 hh
  · apply (Real.le_log_iff_exp_le (lt_of_lt_of_le hs hh)).2
    exact hsqrt.trans ((le_mul_of_one_le_right (by positivity) (by linarith)).trans hh)

theorem factor_lower {M h c B : ℝ}
    (hM : Real.exp 2 ≤ M) (hh : Real.sqrt M * Real.log M ≤ h)
    (hc : 0 ≤ c) (hB : scale M h ≤ B) :
    (1 / Real.log (2 + B)) ^ c ≤ factor M h c := by
  have hscale := scale_ge_one hM hh
  have hpos : 0 < Real.log (2 + scale M h) := Real.log_pos (by linarith)
  have hposB : 0 < Real.log (2 + B) := Real.log_pos (by linarith)
  unfold factor
  apply Real.rpow_le_rpow (one_div_nonneg.mpr hposB.le) _ hc
  exact one_div_le_one_div_of_le hpos (Real.log_le_log (by linarith) (by linarith))

theorem window_card_le {M h : ℝ} (hM : 0 ≤ M) (hh : 1 ≤ h)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc ⌈M⌉₊ ⌊M + h⌋₊) :
    (A.card : ℝ) ≤ 2 * h := by
  have hcard : (A.card : ℝ) ≤ ((Finset.Icc ⌈M⌉₊ ⌊M + h⌋₊).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hA
  apply hcard.trans
  rw [Nat.card_Icc]
  by_cases hab : ⌈M⌉₊ ≤ ⌊M + h⌋₊ + 1
  · rw [Nat.cast_sub hab, Nat.cast_add, Nat.cast_one]
    have hfloor := Nat.floor_le (show 0 ≤ M + h by linarith)
    have hceil := Nat.le_ceil M
    linarith
  · have hz : ⌊M + h⌋₊ + 1 - ⌈M⌉₊ = 0 := by omega
    rw [hz, Nat.cast_zero]
    linarith

theorem dyadic_prime_card_le {Y : ℝ} (hY : 1 < Y) (A : Finset ℕ)
    (hA : ∀ p ∈ A, Y < (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y ∧ p.Prime) :
    (A.card : ℝ) ≤ (2 * Real.log 4) * Y / Real.log Y := by
  have hYlog := Real.log_pos hY
  apply (le_div_iff₀ hYlog).2
  calc
    (A.card : ℝ) * Real.log Y = ∑ p ∈ A, Real.log Y := by simp
    _ ≤ ∑ p ∈ A, Real.log (p : ℝ) := Finset.sum_le_sum fun p hp =>
      Real.log_le_log (by linarith) (hA p hp).1.le
    _ ≤ Chebyshev.theta (2 * Y) := by
      rw [Chebyshev.theta_eq_sum_Icc]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        have ⟨_, hpY, hprime⟩ := hA p hp
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Nat.le_floor_iff (by positivity)).2 hpY⟩,
            hprime⟩
      · intro p hp _
        exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
    _ ≤ Real.log 4 * (2 * Y) := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ = (2 * Real.log 4) * Y := by ring

theorem bounded_scale_window {M h c B C : ℝ}
    (hM : Real.exp 2 ≤ M) (hh : Real.sqrt M * Real.log M ≤ h)
    (hc : 0 ≤ c) (hB : scale M h ≤ B) (hC : 0 ≤ C)
    (hbound : 2 ≤ C * (1 / Real.log (2 + B)) ^ c)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc ⌈M⌉₊ ⌊M + h⌋₊) :
    (A.card : ℝ) ≤ C * factor M h c * h := by
  have hM0 : 0 ≤ M := (Real.exp_pos _).le.trans hM
  have hM1 : 1 ≤ M := (Real.one_le_exp (by norm_num)).trans hM
  have hlog := (Real.le_log_iff_exp_le (lt_of_lt_of_le (by norm_num) hM1)).2 hM
  have hsqrt : 1 ≤ Real.sqrt M := (Real.le_sqrt (by norm_num) hM0).2 (by simpa using hM1)
  have hs : 1 ≤ Real.sqrt M * Real.log M :=
    one_le_mul_of_one_le_of_one_le hsqrt (by linarith)
  have hh1 := hs.trans hh
  have hfrac := hbound.trans (mul_le_mul_of_nonneg_left (factor_lower hM hh hc hB) hC)
  exact (window_card_le hM0 hh1 A hA).trans (mul_le_mul_of_nonneg_right hfrac (by linarith))

theorem bounded_scale_primes {M h Y c B C : ℝ}
    (hM : Real.exp 2 ≤ M) (hh : Real.sqrt M * Real.log M ≤ h)
    (hY : 1 < Y) (hc : 0 ≤ c) (hB : scale M h ≤ B) (hC : 0 ≤ C)
    (hbound : 2 * Real.log 4 ≤ C * (1 / Real.log (2 + B)) ^ c)
    (A : Finset ℕ) (hA : ∀ p ∈ A, Y < (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y ∧ p.Prime) :
    (A.card : ℝ) ≤ C * factor M h c * Y / Real.log Y := by
  have hfrac := hbound.trans (mul_le_mul_of_nonneg_left (factor_lower hM hh hc hB) hC)
  exact (dyadic_prime_card_le hY A hA).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfrac (by linarith))
      (Real.log_pos hY).le)


theorem wheel_cutoff {ψ : ℝ} (hψ : Real.exp 64 ≤ ψ) :
    let z := ⌊Real.log ψ / 8⌋₊
    8 ≤ z ∧ (primorial z : ℝ) ≤ ψ ^ (1 / 4 : ℝ) ∧
      Real.log (2 + ψ) ≤ 17 * (z : ℝ) ∧
      (z : ℝ) ≤ 2 * ψ ^ (1 / 12 : ℝ) := by
  have hψ0 : 0 < ψ := (Real.exp_pos _).trans_le hψ
  have hψ2 : 2 ≤ ψ := (by linarith [Real.add_one_le_exp (64 : ℝ)] : 2 ≤ Real.exp 64).trans hψ
  have hlog : 64 ≤ Real.log ψ := (Real.le_log_iff_exp_le hψ0).2 hψ
  have hlog0 : 0 ≤ Real.log ψ / 8 := by linarith
  dsimp only
  set z := ⌊Real.log ψ / 8⌋₊
  have hz8 : 8 ≤ z := Nat.le_floor (by norm_num; linarith)
  have hzlo : (z : ℝ) ≤ Real.log ψ / 8 := Nat.floor_le hlog0
  have hzhi : Real.log ψ / 8 < (z : ℝ) + 1 := Nat.lt_floor_add_one _
  have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  refine ⟨hz8, ?_, ?_, ?_⟩
  · have htheta := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg z)
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at htheta
    apply (Real.log_le_log_iff (by exact_mod_cast primorial_pos z)
      (Real.rpow_pos_of_pos hψ0 _)).1
    rw [Real.log_rpow hψ0]
    calc
      _ ≤ Real.log 4 * (z : ℝ) := htheta
      _ ≤ 2 * (z : ℝ) := mul_le_mul_of_nonneg_right hlog4 (by positivity)
      _ ≤ _ := by linarith
  · have h := Real.log_le_log (show 0 < 2 + ψ by linarith)
      (show 2 + ψ ≤ 2 * ψ by linarith)
    rw [Real.log_mul (by norm_num) hψ0.ne'] at h
    linarith
  · have h := Real.log_le_rpow_div hψ0.le (show (0 : ℝ) < 1 / 12 by norm_num)
    have hnonneg : 0 ≤ ψ ^ (1 / 12 : ℝ) := Real.rpow_nonneg hψ0.le _
    linarith

theorem cutoff_loss {ψ c : ℝ} {z : ℕ} (hψ : 2 ≤ ψ) (hz : 0 < z)
    (hc : 0 ≤ c) (hzc : Real.log (2 + ψ) ≤ 17 * (z : ℝ)) :
    (z : ℝ) ^ (-c) ≤ 17 ^ c * (1 / Real.log (2 + ψ)) ^ c := by
  have hlog : 0 < Real.log (2 + ψ) := Real.log_pos (by linarith)
  have hz0 : 0 < (z : ℝ) := by exact_mod_cast hz
  have heq : (1 / (z : ℝ)) ^ c = 1 / (z : ℝ) ^ c := by
    rw [Real.div_rpow zero_le_one hz0.le, Real.one_rpow]
  rw [Real.rpow_neg hz0.le, ← one_div, ← heq,
    ← Real.mul_rpow (by norm_num) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hc
  rw [show (17 : ℝ) * (1 / Real.log (2 + ψ)) = 17 / Real.log (2 + ψ) by ring]
  apply (div_le_div_iff₀ hz0 hlog).2
  simpa only [one_mul] using hzc

theorem shift_parameter_gt_one {d : ℕ} {M h : ℝ} (hd : 0 < d)
    (hM : Real.exp 2 ≤ M) (hMd : (2 * (2 : ℝ) ^ ((d : ℝ) + 3)) ^ (2 : ℕ) ≤ M)
    (hh : Real.sqrt M * Real.log M ≤ h) :
    1 < ((2 : ℝ) ^ (-(d : ℝ) - 3) * h) ^ (1 / (d : ℝ)) := by
  have hM0 : 0 < M := (Real.exp_pos _).trans_le hM
  have hlog : 2 ≤ Real.log M := (Real.le_log_iff_exp_le hM0).2 hM
  have hpow : 0 < (2 : ℝ) ^ ((d : ℝ) + 3) := by positivity
  have hsize : 2 * (2 : ℝ) ^ ((d : ℝ) + 3) ≤ h :=
    ((Real.le_sqrt (by positivity) hM0.le).2 hMd).trans
      ((le_mul_of_one_le_right (Real.sqrt_nonneg _) (by linarith)).trans hh)
  have hbase : 1 < (2 : ℝ) ^ (-(d : ℝ) - 3) * h := by
    rw [show -(d : ℝ) - 3 = -((d : ℝ) + 3) by ring, Real.rpow_neg (by norm_num)]
    rw [inv_mul_eq_div]
    apply (lt_div_iff₀ hpow).2
    linarith
  exact Real.one_lt_rpow hbase (one_div_pos.mpr (by exact_mod_cast hd))


noncomputable def primeWeight (p : ℕ) : ℝ :=
  if p.Prime then Real.log (p : ℝ) else 0

noncomputable def twinFactor (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

noncomputable def series (n : ℕ) : ℝ :=
  2 * (∏' p : ℕ, twinFactor p) *
    ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

noncomputable def smallPrimes (h lo hi : ℝ) (lc rc : Bool) : Finset ℕ :=
  (Finset.Icc 1 ⌊h⌋₊).filter (fun t : ℕ =>
    (if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
    (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))

def badInterval (h err : ℝ) (nMinus nPlus : ℕ) : Prop :=
  ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧
    let T := smallPrimes h lo hi lc rc
    err < |(∑ t ∈ T, primeWeight t * primeWeight (nMinus - t)) - (hi - lo) * series nMinus| ∨
    err < |(∑ t ∈ T, primeWeight t * primeWeight (nPlus + t)) - (hi - lo) * series nPlus|

noncomputable def integerExceptions (M h err : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc ⌈M⌉₊ ⌊M + h⌋₊).filter (fun n => Even n ∧ badInterval h err n n)

noncomputable def shiftParameter (d : ℕ) (h : ℝ) : ℝ :=
  ((2 : ℝ) ^ (-(d : ℝ) - 3) * h) ^ (1 / (d : ℝ))

noncomputable def primeExceptions (d M : ℕ) (h err : ℝ) : Finset ℕ := by
  classical
  let Y := shiftParameter d h
  let P := (Finset.Icc 1 ⌊2 * Y⌋₊).filter
    (fun r : ℕ => Y < (r : ℝ) ∧ (r : ℝ) ≤ 2 * Y ∧ r.Prime)
  exact P.filter (fun r => badInterval h err ((M : ℤ) - 2 * (r : ℤ) ^ d).toNat
    ((M : ℤ) + 2 * (r : ℤ) ^ d).toNat)

private theorem bad_mono {h a b : ℝ} (hab : a ≤ b) {nMinus nPlus : ℕ}
    (hbad : badInterval h b nMinus nPlus) : badInterval h a nMinus nPlus := by
  obtain ⟨lo, hi, lc, rc, hlo, hle, hhi, hbad⟩ := hbad
  exact ⟨lo, hi, lc, rc, hlo, hle, hhi,
    hbad.imp (lt_of_le_of_lt hab) (lt_of_le_of_lt hab)⟩

noncomputable def cutoff (M h : ℝ) : ℕ := ⌊Real.log (scale M h) / 8⌋₊

theorem assemble {d : ℕ} (hd : 0 < d) {c D M₀ : ℝ}
    (hc : 0 < c) (hD : 0 ≤ D) (hM₀ : 0 ≤ M₀)
    (hWindow : ∀ (M h : ℝ), M₀ ≤ M → Real.sqrt M * Real.log M ≤ h → h ≤ M / 10 →
      Real.exp 64 ≤ scale M h →
      let z : ℝ := cutoff M h
      ((integerExceptions M h (D * h * z ^ (-c))).card : ℝ) ≤ D * z ^ (-c) * h)
    (hShifts : ∀ (M : ℕ), M₀ ≤ (M : ℝ) → Even M → ∀ h : ℝ,
      Real.sqrt (M : ℝ) * Real.log (M : ℝ) ≤ h → h ≤ (M : ℝ) / 10 →
      Real.exp 64 ≤ scale M h →
      let z : ℝ := cutoff M h
      let Y := shiftParameter d h
      ((primeExceptions d M h (D * h * z ^ (-c))).card : ℝ) ≤ D * z ^ (-c) * Y / Real.log Y) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M h : ℝ), C ≤ M → Real.sqrt M * Real.log M ≤ h → h ≤ M / 10 →
      ((integerExceptions M h (C * h * factor M h c)).card : ℝ) ≤ C * factor M h c * h ∧
      (∀ (M' : ℕ), C ≤ (M' : ℝ) → Even M' → ∀ h' : ℝ,
        Real.sqrt (M' : ℝ) * Real.log (M' : ℝ) ≤ h' → h' ≤ (M' : ℝ) / 10 →
        let Y := shiftParameter d h'
        ((primeExceptions d M' h' (C * h' * factor M' h' c)).card : ℝ) ≤
          C * factor M' h' c * Y / Real.log Y) := by
  classical
  let A := (2 * (2 : ℝ) ^ ((d : ℝ) + 3)) ^ (2 : ℕ)
  let F := (1 / Real.log (2 + Real.exp 64)) ^ c
  have hL : 0 < Real.log (2 + Real.exp 64) := Real.log_pos (by linarith [Real.exp_pos (64 : ℝ)])
  have hF : 0 < F := Real.rpow_pos_of_pos (one_div_pos.mpr hL) _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hDa : 0 ≤ D * (17 : ℝ) ^ c := by positivity
  have hLog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  let C := 1 + Real.exp 2 + A + M₀ + D * (17 : ℝ) ^ c + 2 * (1 + Real.log 4) / F
  have ht : 0 ≤ 2 * (1 + Real.log 4) / F := by positivity
  have he := (Real.exp_pos (2 : ℝ)).le
  have hC1 : 1 ≤ C := by dsimp [C]; linarith
  have hCe : Real.exp 2 ≤ C := by dsimp [C]; linarith
  have hCA : A ≤ C := by dsimp [C]; linarith
  have hCM : M₀ ≤ C := by dsimp [C]; linarith
  have hCD : D * (17 : ℝ) ^ c ≤ C := by dsimp [C]; linarith
  have hCF : 2 * (1 + Real.log 4) ≤ C * F := (div_le_iff₀ hF).1 (by dsimp [C]; linarith)
  have hmajor {N H : ℝ} (hψ : Real.exp 64 ≤ scale N H) :
      D * ((cutoff N H : ℕ) : ℝ) ^ (-c) ≤ C * factor N H c := by
    obtain ⟨hz, _, hlog, _⟩ := wheel_cutoff hψ
    have hψ2 : 2 ≤ scale N H :=
      (by linarith [Real.add_one_le_exp (64 : ℝ)] : 2 ≤ Real.exp 64).trans hψ
    have hv := cutoff_loss hψ2 (show 0 < cutoff N H from by
      unfold cutoff
      omega) hc.le hlog
    have hfnn : 0 ≤ factor N H c := by
      unfold factor
      exact Real.rpow_nonneg (one_div_nonneg.mpr (Real.log_nonneg (by linarith))) _
    exact (mul_le_mul_of_nonneg_left hv hD).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hCD hfnn)
  refine ⟨C, hC1, ?_⟩
  intro M h hM hh1 hh2
  have hh0 : 0 ≤ h := le_trans
    (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (hC1.trans hM))) hh1
  constructor
  · by_cases hb : scale M h ≤ Real.exp 64
    · apply bounded_scale_window (hCe.trans hM) hh1 hc.le hb (by linarith)
        (show 2 ≤ C * F by linarith)
      unfold integerExceptions
      exact Finset.filter_subset _ _
    · have hb' := (lt_of_not_ge hb).le
      have hdle := hmajor hb'
      have hth : D * h * ((cutoff M h : ℕ) : ℝ) ^ (-c) ≤ C * h * factor M h c := by
        simpa only [mul_right_comm] using mul_le_mul_of_nonneg_right hdle hh0
      have hsub : integerExceptions M h (C * h * factor M h c) ⊆
          integerExceptions M h (D * h * ((cutoff M h : ℕ) : ℝ) ^ (-c)) := by
        classical
        intro n hn
        simp only [integerExceptions, Finset.mem_filter] at hn ⊢
        exact ⟨hn.1, hn.2.1, bad_mono hth hn.2.2⟩
      exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans
        ((hWindow M h (hCM.trans hM) hh1 hh2 hb').trans (mul_le_mul_of_nonneg_right hdle hh0))
  · intro M' hM' hev h' hh1' hh2'
    let Y := shiftParameter d h'
    have hY : 1 < Y := shift_parameter_gt_one hd (hCe.trans hM') (hCA.trans hM') hh1'
    have hh0' : 0 ≤ h' := le_trans
      (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (hC1.trans hM'))) hh1'
    by_cases hb : scale (M' : ℝ) h' ≤ Real.exp 64
    · apply bounded_scale_primes (hCe.trans hM') hh1' hY hc.le hb (by linarith)
        (show 2 * Real.log 4 ≤ C * F by linarith)
      intro r hr
      simp only [primeExceptions, Finset.mem_filter] at hr
      exact hr.1.2
    · have hb' := (lt_of_not_ge hb).le
      have hdle := hmajor hb'
      have hth : D * h' * ((cutoff (M' : ℝ) h' : ℕ) : ℝ) ^ (-c) ≤
          C * h' * factor (M' : ℝ) h' c := by
        simpa only [mul_right_comm] using mul_le_mul_of_nonneg_right hdle hh0'
      have hsub : primeExceptions d M' h' (C * h' * factor (M' : ℝ) h' c) ⊆
          primeExceptions d M' h' (D * h' * ((cutoff (M' : ℝ) h' : ℕ) : ℝ) ^ (-c)) := by
        classical
        intro r hr
        simp only [primeExceptions, Finset.mem_filter] at hr ⊢
        exact ⟨hr.1, bad_mono hth hr.2⟩
      exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans
        ((hShifts M' (hCM.trans hM') hev h' hh1' hh2' hb').trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdle (by linarith : 0 ≤ Y))
            (Real.log_pos hY).le))


theorem smoothing_scales {M h : ℝ} (hM : Real.exp 2 ≤ M)
    (hh : Real.sqrt M * Real.log M ≤ h) (hMh : h ≤ M / 10)
    (hψ : Real.exp 64 ≤ scale M h) :
    let ψ := scale M h
    let δ := h / (M * Real.sqrt ψ)
    let z := cutoff M h
    1 / M ≤ δ ∧ δ ≤ 1 / 100 ∧ (primorial z : ℝ) ≤ M / 8 ∧
      ∀ l : ℝ, l ≤ h →
        (primorial z : ℝ) * (Real.sqrt M * Real.log M * (1 + l / (M * δ)) + M * δ) ≤
          6 * h / (z : ℝ) := by
  let ψ := scale M h
  let δ := h / (M * Real.sqrt ψ)
  let z := cutoff M h
  have hMpos : 0 < M := (Real.exp_pos _).trans_le hM
  have hM1 : 1 ≤ M := (Real.one_le_exp (by norm_num)).trans hM
  have hsqrtM : 1 ≤ Real.sqrt M := (Real.le_sqrt (by norm_num) hMpos.le).2 (by simpa using hM1)
  have hlogM : 2 ≤ Real.log M := (Real.le_log_iff_exp_le hMpos).2 hM
  have hbase1 : 1 ≤ Real.sqrt M * Real.log M :=
    one_le_mul_of_one_le_of_one_le hsqrtM (by linarith)
  have hbase : 0 < Real.sqrt M * Real.log M := lt_of_lt_of_le zero_lt_one hbase1
  have hψ1 : 1 ≤ ψ := scale_ge_one hM hh
  have hψpos : 0 < ψ := lt_of_lt_of_le zero_lt_one hψ1
  have hsψ : 0 < Real.sqrt ψ := Real.sqrt_pos.2 hψpos
  have ha : ψ * (Real.sqrt M * Real.log M) ≤ h :=
    (le_div_iff₀ hbase).1 (min_le_left _ _)
  have hψh : ψ ≤ h := (le_mul_of_one_le_right hψpos.le hbase1).trans ha
  have hhp : 0 < h := hψpos.trans_le hψh
  have hsψsq : Real.sqrt ψ * Real.sqrt ψ = ψ := Real.mul_self_sqrt hψpos.le
  have hsψ1 : 1 ≤ Real.sqrt ψ := (Real.le_sqrt (by norm_num) hψpos.le).2 (by simpa using hψ1)
  have hsψ10 : 10 ≤ Real.sqrt ψ := by
    have hexp : Real.exp (32 : ℝ) ≤ Real.sqrt ψ := by
      rw [Real.le_sqrt (Real.exp_pos _).le hψpos.le, ← Real.exp_nat_mul]
      norm_num
      exact hψ
    linarith [Real.add_one_le_exp (32 : ℝ)]
  have hδ : M * δ = h / Real.sqrt ψ := by
    dsimp [δ]
    field_simp
  have hmδ : 0 < M * δ := by rw [hδ]; positivity
  obtain ⟨hz8, hV, _, hzr⟩ := wheel_cutoff hψ
  have hz0 : 0 < (z : ℝ) := by
    exact_mod_cast (show 0 < z from lt_of_lt_of_le (by decide) hz8)
  change 1 / M ≤ δ ∧ δ ≤ 1 / 100 ∧ (primorial z : ℝ) ≤ M / 8 ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (div_le_iff₀ hMpos).2
    rw [mul_comm δ M, hδ]
    have hself : Real.sqrt ψ ≤ ψ := by
      simpa only [mul_one, hsψsq] using mul_le_mul_of_nonneg_left hsψ1 hsψ.le
    exact (one_le_div hsψ).2 (hself.trans hψh)
  · apply (le_div_iff₀ (by norm_num)).2
    have hb : h / Real.sqrt ψ ≤ M / 100 := by
      apply (div_le_iff₀ hsψ).2
      nlinarith [mul_le_mul_of_nonneg_left hsψ10 hMpos.le]
    have hc : δ ≤ M / 100 / M := (le_div_iff₀ hMpos).2 (by rwa [mul_comm δ M, hδ])
    have heq : M / 100 / M = 1 / 100 := by field_simp
    linarith
  · have hVψ : (primorial z : ℝ) ≤ ψ := hV.trans (by
      conv_rhs => rw [← Real.rpow_one ψ]
      exact Real.rpow_le_rpow_of_exponent_le hψ1 (by norm_num))
    linarith
  · intro l hl
    have hlδ : l / (M * δ) ≤ Real.sqrt ψ := by
      apply (div_le_iff₀ hmδ).2
      rw [hδ, mul_comm, div_mul_cancel₀ _ hsψ.ne']
      exact hl
    have hterm : Real.sqrt M * Real.log M * Real.sqrt ψ ≤ h / Real.sqrt ψ := by
      apply (le_div_iff₀ hsψ).2
      rw [mul_assoc, hsψsq, mul_comm]
      exact ha
    have hsum : Real.sqrt M * Real.log M * (1 + l / (M * δ)) + M * δ ≤
        3 * h / Real.sqrt ψ := by
      have hle : 1 + l / (M * δ) ≤ 2 * Real.sqrt ψ := by linarith
      have hprod := mul_le_mul_of_nonneg_left hle hbase.le
      rw [mul_comm 2, ← mul_assoc] at hprod
      rw [mul_comm _ (2 : ℝ)] at hprod
      calc
        _ ≤ 2 * (Real.sqrt M * Real.log M * Real.sqrt ψ) + M * δ := add_le_add_left hprod _
        _ ≤ 2 * (h / Real.sqrt ψ) + h / Real.sqrt ψ := by
          rw [hδ]
          gcongr
        _ = _ := by ring
    have hψhalf : Real.sqrt ψ = ψ ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow ψ
    have hrpow : ψ ^ (1 / 4 : ℝ) / Real.sqrt ψ = ψ ^ (-(1 / 4) : ℝ) := by
      rw [hψhalf, ← Real.rpow_sub hψpos]
      norm_num
    have hbound : ψ ^ (-(1 / 4) : ℝ) ≤ 2 / (z : ℝ) := by
      have hhpow : ψ ^ (-(1 / 4) : ℝ) ≤ ψ ^ (-(1 / 12) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hψ1 (by norm_num)
      refine hhpow.trans ?_
      rw [Real.rpow_neg hψpos.le]
      have hpr : 0 < ψ ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos hψpos _
      exact (le_div_iff₀ hz0).2 (by
        rw [mul_comm, ← div_eq_mul_inv]
        exact (div_le_iff₀ hpr).2 hzr)
    calc
      _ ≤ (primorial z : ℝ) * (3 * h / Real.sqrt ψ) :=
        mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
      _ ≤ ψ ^ (1 / 4 : ℝ) * (3 * h / Real.sqrt ψ) :=
        mul_le_mul_of_nonneg_right hV (by positivity)
      _ = 3 * h * ψ ^ (-(1 / 4) : ℝ) := by rw [← hrpow]; ring
      _ ≤ 3 * h * (2 / (z : ℝ)) := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = _ := by ring

theorem cutoff_ranges {M h : ℝ} (hM : Real.exp 2 ≤ M)
    (hh : Real.sqrt M * Real.log M ≤ h) (hMh : h ≤ M / 10)
    (hψ : Real.exp 64 ≤ scale M h) :
    let z := cutoff M h
    8 ≤ z ∧ (primorial z : ℝ) ≤ Real.log h ∧ (z : ℝ) ≤ Real.log (3 * M) ∧
      Real.sqrt M ≤ h := by
  dsimp only
  have hMpos : 0 < M := (Real.exp_pos _).trans_le hM
  have hlogM : 2 ≤ Real.log M := (Real.le_log_iff_exp_le hMpos).2 hM
  have hroot : Real.sqrt M ≤ h :=
    (le_mul_of_one_le_right (Real.sqrt_nonneg _) (by linarith)).trans hh
  have hψone : 1 ≤ scale M h := scale_ge_one hM hh
  have hψpos : 0 < scale M h := zero_lt_one.trans_le hψone
  have hψlog : scale M h ≤ Real.log h := min_le_right _ _
  have hhpos : 0 < h := (Real.sqrt_pos.2 hMpos).trans_le hroot
  obtain ⟨hz, hV, _, _⟩ := wheel_cutoff hψ
  refine ⟨hz, hV.trans (le_trans ?_ hψlog), ?_, hroot⟩
  · conv_rhs => rw [← Real.rpow_one (scale M h)]
    exact Real.rpow_le_rpow_of_exponent_le hψone (by norm_num)
  · have hf : (cutoff M h : ℝ) ≤ Real.log (scale M h) / 8 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg hψone) (by norm_num))
    have hs := Real.log_le_sub_one_of_pos hψpos
    exact (hf.trans (by linarith : Real.log (scale M h) / 8 ≤ scale M h)).trans
      (hψlog.trans (Real.log_le_log hhpos (by linarith)))

end KcNearPointGRH
