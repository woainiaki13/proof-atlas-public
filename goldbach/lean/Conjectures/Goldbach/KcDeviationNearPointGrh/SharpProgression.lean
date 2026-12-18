import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointGrh.SelbergExplicitCore

namespace KcNearGrh
open Complex ArithmeticFunction

noncomputable def primeWeight (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n : ℝ) else 0

theorem primeWeight_le_vonMangoldt (n : ℕ) : primeWeight n ≤ vonMangoldt n := by
  unfold primeWeight
  by_cases hp : n.Prime
  · simp [hp, vonMangoldt_apply_prime hp]
  · simp [hp, vonMangoldt_nonneg]

open scoped Classical in
theorem weighted_ap_bound {q : ℕ} [NeZero q] {a : ℕ} (ha : a.Coprime q)
    (F : Finset ℕ) (f : ℕ → ℝ) (H B : ℝ)
    (hb : ∀ χ : DirichletCharacter ℂ q,
      ‖(∑ n ∈ F, (f n : ℂ) * χ (n : ZMod q)) - (if χ = 1 then (H : ℂ) else 0)‖ ≤ B) :
    |(∑ n ∈ F.filter (fun n : ℕ => (n : ZMod q) = (a : ZMod q)), f n) -
      H / (q.totient : ℝ)| ≤ B := by
  classical
  let A : ZMod q := (a : ZMod q)
  let k (χ : DirichletCharacter ℂ q) : ℂ := χ A⁻¹
  let T (χ : DirichletCharacter ℂ q) : ℂ := ∑ n ∈ F, (f n : ℂ) * χ (n : ZMod q)
  let P (χ : DirichletCharacter ℂ q) : ℂ := if χ = 1 then (H : ℂ) else 0
  let R := ∑ n ∈ F.filter (fun n : ℕ => (n : ZMod q) = A), f n
  have hunit : IsUnit A := (ZMod.isUnit_iff_coprime a q).mpr ha
  have ht : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have horth : (q.totient : ℂ) * (R : ℂ) = ∑ χ, k χ * T χ := by
    dsimp only [R, k, T]
    rw [Complex.ofReal_sum, Finset.sum_filter]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    have horthN := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit (n : ZMod q)
    calc
      _ = (if A = (n : ZMod q) then (q.totient : ℂ) else 0) * (f n : ℂ) := by
        by_cases hn : A = (n : ZMod q) <;> simp [hn, eq_comm]
      _ = _ := by
        rw [← horthN, Finset.sum_mul]
        exact Finset.sum_congr rfl fun χ _ => by ring
  have hmain : ∑ χ, k χ * P χ = (H : ℂ) := by
    have hunitI : IsUnit A⁻¹ :=
      isUnit_of_dvd_one ⟨A, (ZMod.inv_mul_of_unit _ hunit).symm⟩
    rw [Finset.sum_eq_single_of_mem (1 : DirichletCharacter ℂ q) (Finset.mem_univ _)]
    · simp [k, P, MulChar.one_apply hunitI]
    · intro χ _ hχ
      simp [P, hχ]
  have hdiff : (q.totient : ℂ) * ((R - H / (q.totient : ℝ) : ℝ) : ℂ) =
      ∑ χ, k χ * (T χ - P χ) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast, mul_sub,
      Finset.sum_sub_distrib, horth, hmain]
    have hne : (q.totient : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp [hne]
  have hnorm : ‖∑ χ, k χ * (T χ - P χ)‖ ≤ (q.totient : ℝ) * B := calc
    _ ≤ ∑ χ, ‖k χ * (T χ - P χ)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : DirichletCharacter ℂ q, B := by
      refine Finset.sum_le_sum fun χ _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hb χ)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, nsmul_eq_mul]
  rw [← hdiff, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at hnorm
  exact le_of_mul_le_mul_left hnorm ht

theorem weighted_prime_twist_sub_vonMangoldt {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X : ℝ) (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) :
    ‖(∑ n ∈ Finset.Icc 0 ⌊X⌋₊, ((primeWeight n * f n : ℝ) : ℂ) * χ (n : ZMod q)) -
      ∑ n ∈ Finset.Icc 0 ⌊X⌋₊, χ (n : ZMod q) * (vonMangoldt n : ℂ) * (f n : ℂ)‖ ≤
      Chebyshev.psi X - Chebyshev.theta X := by
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Finset.sum_filter,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  have he :
      ((primeWeight n * f n : ℝ) : ℂ) * χ (n : ZMod q) -
        χ (n : ZMod q) * (vonMangoldt n : ℂ) * (f n : ℂ) =
      -(((vonMangoldt n - primeWeight n : ℝ) : ℂ) * (f n : ℂ) * χ (n : ZMod q)) := by
    push_cast
    ring
  rw [he, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (primeWeight_le_vonMangoldt n))]
  exact ((mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr (primeWeight_le_vonMangoldt n)) (abs_nonneg _)) (χ.norm_le_one _)).trans
    (mul_le_of_le_one_right (sub_nonneg.mpr (primeWeight_le_vonMangoldt n)) (hf n)))

end KcNearGrh

namespace KcNearGrh
open Complex MeasureTheory GoldbachR581 GoldbachR581.Triangular
open Conjectures.Goldbach.LinnikK3EhOnly.BundledOutside.SingleN2sSelberg
open scoped Interval Topology

-- The derivative argument follows LinnikK3EhOnly.SelbergGrhMeanSquare.
private lemma hasDerivAt_ofReal_cpow_const {x : ℝ} (hx : 0 < x) (c : ℂ) :
    HasDerivAt (fun y : ℝ => ((y : ℂ) ^ c)) (c * ((x : ℂ) ^ (c - 1))) x := by
  have heq : (fun y : ℝ => ((y : ℂ) ^ c)) =ᶠ[nhds x] (fun y : ℝ => Complex.exp (c * (Real.log y : ℂ))) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => by
      dsimp only
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'), ← Complex.ofReal_log hy.le, mul_comm]
  have hd_log : HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) ((x⁻¹ : ℝ) : ℂ) x :=
    (Real.hasDerivAt_log hx.ne').ofReal_comp
  have hd_exp : HasDerivAt (fun y : ℝ => Complex.exp (c * (Real.log y : ℂ)))
      (Complex.exp (c * (Real.log x : ℂ)) * (c * ((x⁻¹ : ℝ) : ℂ))) x :=
    (hd_log.const_mul c).cexp
  have hval : Complex.exp (c * (Real.log x : ℂ)) * (c * ((x⁻¹ : ℝ) : ℂ)) = c * ((x : ℂ) ^ (c - 1)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le]
    have hlogx : Complex.exp (-(Real.log x : ℂ)) = ((x⁻¹ : ℝ) : ℂ) := by
      rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hx, Complex.ofReal_inv]
    rw [show (Real.log x : ℂ) * (c - 1) = c * (Real.log x : ℂ) + -(Real.log x : ℂ) by ring,
      Complex.exp_add, hlogx]
    ring
  rw [hval] at hd_exp
  exact hd_exp.congr_of_eventuallyEq heq

private lemma norm_cpow_sub_div {M x h : ℝ} (hM : 0 < M) (hx : M / 2 ≤ x)
    (hh : 0 ≤ h) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖(((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ‖ ≤ h * (2 / Real.sqrt M) := by
  have hρne : ρ ≠ 0 := by intro hz; simp [hz] at hρ
  let f (t : ℝ) : ℂ := ((x + t : ℝ) : ℂ) ^ (ρ - 1)
  let F (t : ℝ) : ℂ := ((x + t : ℝ) : ℂ) ^ ρ / ρ
  have hpos : ∀ t ∈ Set.uIcc 0 h, 0 < x + t := by
    rw [Set.uIcc_of_le hh]
    intro t ht
    linarith [ht.1]
  have hderiv (t : ℝ) (ht : t ∈ Set.uIcc 0 h) : HasDerivAt F (f t) t := by
    have hadd : HasDerivAt (fun u : ℝ => x + u) 1 t := by
      simpa using (hasDerivAt_id t).const_add x
    have h2 : HasDerivAt (fun u : ℝ => (((x + u : ℝ) : ℂ) ^ ρ))
        (ρ * (((x + t : ℝ) : ℂ) ^ (ρ - 1))) t := by
      simpa only [Function.comp_def, one_smul] using
        (hasDerivAt_ofReal_cpow_const (hpos t ht) ρ).scomp t hadd
    convert h2.div_const ρ using 1
    dsimp [f]
    field_simp [hρne]
  have hcont : ContinuousOn f (Set.uIcc 0 h) := by
    intro t ht
    exact ((hasDerivAt_ofReal_cpow_const (hpos t ht) (ρ - 1)).continuousAt.comp
      (f := fun u : ℝ => x + u) (continuousAt_const.add continuousAt_id)).continuousWithinAt
  have heq : ∫ t in (0 : ℝ)..h, f t =
      (((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp [F, sub_div]
  rw [← heq]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) h, ‖f t‖ ≤ 2 / Real.sqrt M := by
    rw [Set.uIoc_of_le hh]
    intro t ht
    have hxt : 0 < x + t := by linarith [ht.1]
    have hs : Real.sqrt M ≤ 2 * Real.sqrt (x + t) := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num), ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2)]
      apply Real.sqrt_le_sqrt
      nlinarith [ht.1]
    dsimp [f]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hxt, Complex.sub_re, hρ, Complex.one_re,
      show (1 / 2 : ℝ) - 1 = -(1 / 2) by ring, Real.rpow_neg hxt.le, ← Real.sqrt_eq_rpow]
    rw [← one_div]
    exact (div_le_div_iff₀ (Real.sqrt_pos.mpr hxt) (Real.sqrt_pos.mpr hM)).mpr (by simpa using hs)
  simpa [abs_of_nonneg hh, mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const hbound

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h := Real.exp_one_lt_d9
  have hs : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private theorem primitive_zero_count {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hGRH : GRHProp)
    {M T : ℝ} (hM : 16 ≤ M) (hqM : (q : ℝ) ≤ M) (hT : 2 ≤ T) (hTM : T ≤ M)
    (hlogM : 1 ≤ Real.log M) (Z : Finset ℂ)
    (hZ : ∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ χ.LFunction z = 0) :
    ((∑ ρ ∈ Z, analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) ≤
      (3 * (zetaLowZeroConst+20)) * T * Real.log M := by
  classical
  let k (z : ℂ) := ⌊z.im⌋
  let K := Z.image k
  let m (z : ℂ) : ℝ := (analyticOrderNatAt χ.LFunction z : ℕ)
  have hZK : K ⊆ Finset.Icc (-⌊T⌋ - 1) ⌊T⌋ := by
    intro j hj
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    have hc := abs_le.mp (hZ z hz).2.2.1
    refine Finset.mem_Icc.mpr ⟨Int.le_floor.mpr ?_, Int.floor_le_floor hc.2⟩
    push_cast
    linarith [Int.lt_floor_add_one T]
  have hK : (K.card : ℝ) ≤ 3*T := by
    have hc : ((Finset.Icc (-⌊T⌋ - 1) ⌊T⌋).card : ℝ) = 2 * ((⌊T⌋ : ℤ) : ℝ) + 2 := by
      rw [Int.card_Icc]
      have hn : (0 : ℤ) ≤ ⌊T⌋ := Int.floor_nonneg.mpr (by linarith)
      have hZeq : (((⌊T⌋ + 1 - (-⌊T⌋ - 1)).toNat : ℕ) : ℤ) = 2 * ⌊T⌋ + 2 := by
        rw [Int.toNat_of_nonneg (by omega)]
        omega
      have hReq : (((⌊T⌋ + 1 - (-⌊T⌋ - 1)).toNat : ℕ) : ℝ) = ((2 * ⌊T⌋ + 2 : ℤ) : ℝ) := by
        exact_mod_cast hZeq
      rw [hReq]
      push_cast
      ring
    have hcard : (K.card : ℝ) ≤ ((Finset.Icc (-⌊T⌋ - 1) ⌊T⌋).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hZK
    linarith [Int.floor_le T]
  have hbin (j : ℤ) (hj : j ∈ K) :
      ∑ z ∈ Z.filter (fun z => k z = j), m z ≤ (zetaLowZeroConst+20)*Real.log M := by
    have hshape (z : ℂ) (hz : z ∈ Z.filter (fun z => k z = j)) :
        z.re = 1/2 ∧ |z.im-((j : ℝ)+1/2)| ≤ 1/2 ∧ χ.LFunction z = 0 := by
      obtain ⟨hz, hjz⟩ := Finset.mem_filter.mp hz
      have hJ₀ : (j : ℝ) ≤ z.im := by rw [← hjz]; exact Int.floor_le z.im
      have hJ₁ : z.im < (j : ℝ) + 1 := by rw [← hjz]; exact Int.lt_floor_add_one z.im
      obtain ⟨hRe₀, hRe₁, _, hχz⟩ := hZ z hz
      exact ⟨hGRH q χ z hRe₀ hRe₁ hχz, abs_le.mpr ⟨by linarith, by linarith⟩, hχz⟩
    have hcount := primitive_unit_zero_count_all χ hχ ((j : ℝ) + 1/2) _ hshape
    have hjs : |((j : ℝ)+1/2)| ≤ M+2 := by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
      have h1 := Int.floor_le z.im
      have h2 := Int.lt_floor_add_one z.im
      obtain ⟨hlo, hhi⟩ := abs_le.mp ((hZ z hz).2.2.1.trans hTM)
      exact abs_le.mpr ⟨by dsimp [k]; linarith, by dsimp [k]; linarith⟩
    have harg : 96 * (q : ℝ) * (|((j : ℝ)+1/2)|+3) ≤ M^4 := by
      have h₂ : (192 : ℝ) ≤ M^2 := by
        calc
          _ ≤ (16 : ℝ)^2 := by norm_num
          _ ≤ _ := by gcongr
      calc
        _ ≤ 96 * M * (2*M) := by gcongr; linarith
        _ = 192 * M^2 := by ring
        _ ≤ _ := by
          rw [show M^4 = M^2 * M^2 by ring]
          exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg M)
    have hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    have hlogarg : Real.log (96 * (q : ℝ) * (|((j : ℝ)+1/2)|+3)) ≤ 4*Real.log M :=
      (Real.log_le_log (by positivity) harg).trans_eq (by rw [Real.log_pow]; norm_num)
    have hζ := mul_le_mul_of_nonneg_left hlogM zetaLowZeroConst_nonneg
    rw [Nat.cast_sum] at hcount
    dsimp only [m]
    nlinarith only [hcount, hlogarg, hζ]
  have hgroup : (∑ z ∈ Z, m z) = ∑ j ∈ K, ∑ z ∈ Z.filter (fun z => k z = j), m z :=
    (Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem k hz) m).symm
  rw [Nat.cast_sum]
  change (∑ z ∈ Z, m z) ≤ _
  rw [hgroup]
  calc
    _ ≤ ∑ j ∈ K, (zetaLowZeroConst+20)*Real.log M := Finset.sum_le_sum hbin
    _ = (K.card : ℝ) * ((zetaLowZeroConst+20)*Real.log M) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3*T)*((zetaLowZeroConst+20)*Real.log M) :=
      mul_le_mul_of_nonneg_right hK
        (mul_nonneg (by linarith [zetaLowZeroConst_nonneg]) (by linarith))
    _ = _ := by ring

theorem primitive_smoothed_window (hGRH : GRHProp) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ (M x h δ : ℝ),
      16 ≤ M → M / 2 ≤ x → x + h ≤ 2 * M → 0 < h → h ≤ x →
      1 / M ≤ δ → δ ≤ 1 / 4 → (q : ℝ) ≤ M →
      ‖mangoldtSum χ (difference (Real.log (x + h)) δ (Real.log x) δ) -
        (if q = 1 then (h : ℂ) * mellin δ 1 else 0)‖ ≤
        C * Real.sqrt M * Real.log M * (1 + h / (M * δ)) := by
  let K := 3 * (zetaLowZeroConst+20)
  have hK : 0 < K := by dsimp [K]; linarith [zetaLowZeroConst_nonneg]
  refine ⟨2200+4*K, by positivity, ?_⟩
  intro q _ χ hχ M x h δ hM hx hxh hh hhx hδlo hδhi hqM
  have hMp : 0 < M := by linarith
  have hδp : 0 < δ := (one_div_pos.mpr hMp).trans_le hδlo
  let T := 1 / δ
  have hT : 2 ≤ T := (le_div_iff₀ hδp).mpr (by linarith)
  have hTM : T ≤ M := by simpa [T, one_div] using (one_div_le_one_div_of_le (one_div_pos.mpr hMp) hδlo)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
  have hlogM : 1 ≤ Real.log M := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have hqT1 : 1 ≤ (q : ℝ) * T := one_le_mul_of_one_le_of_one_le hq1 (by linarith)
  have hqTlog : Real.log ((q : ℝ) * T) ≤ 2 * Real.log M := calc
    _ ≤ Real.log (M ^ 2) := Real.log_le_log (by linarith [hqT1])
      (by rw [pow_two]; exact mul_le_mul hqM hTM (by linarith) hMp.le)
    _ = _ := by rw [Real.log_pow]; norm_num
  have hqTlog0 : 0 ≤ Real.log ((q : ℝ) * T) := Real.log_nonneg hqT1
  obtain ⟨Z, hZ, hformula⟩ := smoothed_diff_explicit_formula hGRH χ hχ
    (show 4 ≤ x by linarith) hh hhx hδp hδhi hT
  have hzeroCount : ((∑ ρ ∈ Z, analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) ≤
      K*T*Real.log M :=
    primitive_zero_count χ hχ hGRH hM hqM hT hTM hlogM Z (by
      intro z hz
      exact (hZ z).mp hz)
  let zeroSum : ℂ := ∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) *
    ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ)
  have hzero : ‖zeroSum‖ ≤ (4*K) * (h / Real.sqrt M) * (T * Real.log M) := by
    refine (norm_sum_le _ _).trans ?_
    have hpoint (ρ : ℂ) (hρ : ρ ∈ Z) :
        ‖((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) *
          ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ)‖ ≤
        (analyticOrderNatAt χ.LFunction ρ : ℝ) * (4 * (h / Real.sqrt M)) := by
      obtain ⟨hre₀, hre₁, _, hz⟩ := (hZ ρ).mp hρ
      have hre := hGRH q χ ρ hre₀ hre₁ hz
      have hne : ρ ≠ 0 := by intro he; simp [he] at hre
      have hmel : ‖mellin δ ρ‖ ≤ 2 := (norm_mellin_le_exp hδp hne).trans (by
        rw [hre, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact (Real.exp_le_exp.mpr (by linarith [hδhi])).trans exp_half_le_two)
      rw [mul_div_right_comm, norm_mul, norm_mul, Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        _ ≤ (h * (2 / Real.sqrt M)) * 2 := mul_le_mul
          (norm_cpow_sub_div hMp hx hh.le hre) hmel (norm_nonneg _) (by positivity)
        _ = _ := by ring
    calc
      _ ≤ ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ) * (4 * (h / Real.sqrt M)) :=
        Finset.sum_le_sum hpoint
      _ = ((∑ ρ ∈ Z, analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) * (4 * (h / Real.sqrt M)) := by
        rw [← Finset.sum_mul, Nat.cast_sum]
      _ ≤ (K * T * Real.log M) * (4 * (h / Real.sqrt M)) :=
        mul_le_mul_of_nonneg_right hzeroCount (by positivity)
      _ = _ := by ring
  have hexp : Real.exp (δ / 2) ≤ 2 :=
    (Real.exp_le_exp.mpr (by linarith)).trans exp_half_le_two
  have hsqrt : Real.sqrt (x + h) ≤ 2 * Real.sqrt M := by
    have h1 := Real.sqrt_le_sqrt (show x + h ≤ 4 * M by linarith)
    rw [Real.sqrt_mul (show 0 ≤ (4 : ℝ) by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)] at h1
    exact h1
  have hlog_xh : Real.log (x + h) ≤ 2 * Real.log M := calc
    _ ≤ Real.log (M ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
    _ = _ := by rw [Real.log_pow]; norm_num
  have hsqrt1 : 1 ≤ Real.sqrt M := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ M by linarith)
  have htail : (8 * Real.sqrt (x + h) * Real.exp (δ / 2) / δ ^ 2) *
          (8 * (Real.log ((q : ℝ) * T) + 6) / T ^ 2) ≤ 2048 * (Real.sqrt M * Real.log M) := by
    have ht : δ ^ 2 * T ^ 2 = 1 := by dsimp [T]; field_simp
    calc
      _ = 64 * (Real.sqrt (x + h) * Real.exp (δ / 2)) * (Real.log ((q : ℝ) * T) + 6) := by
        rw [div_mul_div_comm, ht, div_one]
        ring
      _ ≤ 64 * (2 * Real.sqrt M * 2) * (8 * Real.log M) := by
        gcongr
        linarith
      _ = _ := by ring
  have hlin : 5 * (Real.log (x + h) + δ - 1 / 8) ≤ 12 * (Real.sqrt M * Real.log M) := by
    have hconst := mul_le_mul_of_nonneg_right hsqrt1 (show 0 ≤ Real.log M by linarith)
    nlinarith only [hconst, hlog_xh, hδhi, hlogM]
  have hswitch : (4*K) * (h / Real.sqrt M) * (T * Real.log M) =
      (4*K) * (Real.sqrt M * Real.log M) * (h / (M * δ)) := by
    dsimp [T]
    field_simp [show Real.sqrt M ≠ 0 from (Real.sqrt_pos.mpr hMp).ne', hMp.ne', hδp.ne']
    rw [Real.sq_sqrt hMp.le]
  have hdecomp :
      mangoldtSum χ (difference (Real.log (x + h)) δ (Real.log x) δ) -
          (if q = 1 then (h : ℂ) * mellin δ 1 else 0) =
        (mangoldtSum χ (difference (Real.log (x + h)) δ (Real.log x) δ) -
          ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - zeroSum)) - zeroSum := by ring
  rw [hdecomp]
  have hfinal := (norm_sub_le _ _).trans (add_le_add hformula hzero)
  rw [hswitch] at hfinal
  refine hfinal.trans ?_
  have hbase : 0 ≤ Real.sqrt M * Real.log M :=
    mul_nonneg (Real.sqrt_nonneg M) (by linarith)
  have hcross : 0 ≤ (Real.sqrt M * Real.log M) * (h / (M * δ)) :=
    mul_nonneg hbase (by positivity)
  have hprod := mul_nonneg (show 0 ≤ 4*K by positivity) hbase
  nlinarith only [htail, hlin, hbase, hcross, hprod]

end KcNearGrh

namespace KcNearGrh
open Complex ArithmeticFunction GoldbachR581 GoldbachR581.Triangular
open Conjectures.Goldbach.LinnikK3EhOnly.BundledOutside.SingleN2sSelberg

noncomputable def windowWeight (x h δ : ℝ) (n : ℕ) : ℝ :=
  difference (Real.log (x + h)) δ (Real.log x) δ (Real.log (n : ℝ))

private lemma abs_windowWeight_le_one {x h δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    |windowWeight x h δ n| ≤ 1 := by
  have hlo := window_mem_Icc hδ (Real.log (n : ℝ) - Real.log x)
  have hhi := window_mem_Icc hδ (Real.log (n : ℝ) - Real.log (x + h))
  change |window δ (Real.log (n : ℝ) - Real.log (x + h)) -
    window δ (Real.log (n : ℝ) - Real.log x)| ≤ 1
  exact abs_le.mpr ⟨by linarith [hlo.2, hhi.1], by linarith [hlo.1, hhi.2]⟩

theorem windowWeight_zero_of_log_le {x h δ : ℝ} (hx : 0 < x) (hh : 0 ≤ h)
    {n : ℕ} (hn : Real.log (n : ℝ) ≤ Real.log x - δ) :
    windowWeight x h δ n = 0 := by
  have hlog := Real.log_le_log hx (show x ≤ x+h by linarith)
  dsimp [windowWeight, difference]
  rw [window_eq_one (by linarith : Real.log (n : ℝ) - Real.log (x + h) ≤ -δ),
    window_eq_one (by linarith : Real.log (n : ℝ) - Real.log x ≤ -δ), sub_self]

theorem windowWeight_zero_of_le_log {x h δ : ℝ} (hx : 0 < x) (hh : 0 ≤ h)
    (hδ : 0 < δ) {n : ℕ} (hn : Real.log (x + h) + δ ≤ Real.log (n : ℝ)) :
    windowWeight x h δ n = 0 := by
  have hlog := Real.log_le_log hx (show x ≤ x+h by linarith)
  dsimp [windowWeight, difference]
  rw [window_eq_zero hδ (by linarith : δ ≤ Real.log (n : ℝ) - Real.log (x + h)),
    window_eq_zero hδ (by linarith : δ ≤ Real.log (n : ℝ) - Real.log x), sub_self]

private lemma window_mangoldt_sum_eq_finite {q : ℕ} (χ : DirichletCharacter ℂ q)
    {M x h δ : ℝ} (hM : 0 < M) (hx : 0 < x) (hxh : x+h ≤ 2*M) (hh : 0 ≤ h)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/4) :
    mangoldtSum χ (difference (Real.log (x + h)) δ (Real.log x) δ) =
      ∑ n ∈ Finset.Icc 0 ⌊4*M⌋₊, χ (n : ZMod q) * (vonMangoldt n : ℂ) *
        (windowWeight x h δ n : ℂ) := by
  classical
  apply tsum_eq_sum
  intro n hn
  have hupper : ⌊4*M⌋₊ < n := by
    by_contra! h
    exact hn (Finset.mem_Icc.mpr ⟨Nat.zero_le n,h⟩)
  have hN : 4*M < (n : ℝ) := (Nat.floor_lt (by positivity)).mp hupper
  have hlog2 : (1/4 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog : Real.log (x + h) + δ ≤ Real.log (n : ℝ) := by
    have hl := Real.log_le_log (show 0 < x + h by linarith) hxh
    have hu := Real.log_le_log (show 0 < 4*M by positivity) hN.le
    rw [show (4*M : ℝ) = 2*(2*M) by ring, Real.log_mul (by norm_num) (by positivity)] at hu
    linarith
  rw [show difference (Real.log (x + h)) δ (Real.log x) δ (Real.log (n : ℝ)) =
    windowWeight x h δ n by rfl, windowWeight_zero_of_le_log hx hh hδ hlog]
  simp

theorem smoothed_prime_ap_window (hGRH : GRHProp) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q a : ℕ) [NeZero q], a.Coprime q → ∀ (M x h δ : ℝ),
      16 ≤ M → M / 2 ≤ x → x + h ≤ 2 * M → 0 < h → h ≤ x →
      1 / M ≤ δ → δ ≤ 1 / 4 → (q : ℝ) ≤ M / 8 →
      |(∑ n ∈ (Finset.Icc 0 ⌊4*M⌋₊).filter (fun n : ℕ => (n : ZMod q) = (a : ZMod q)),
          primeWeight n * windowWeight x h δ n) - h / (q.totient : ℝ)| ≤
        C * Real.sqrt M * Real.log M * (1 + h / (M * δ)) + 2*h*δ := by
  classical
  obtain ⟨C, hC, hprim⟩ := primitive_smoothed_window hGRH
  refine ⟨C+16, by linarith, ?_⟩
  intro q a _ ha M x h δ hM hx hxh hh hhx hδlow hδhi hq
  apply weighted_ap_bound ha
  intro χ
  have hM0 : 0 < M := by linarith
  have hx0 : 0 < x := by linarith
  have hδ0 : 0 < δ := (one_div_pos.mpr hM0).trans_le hδlow
  let f := windowWeight x h δ
  let F := Finset.Icc 0 ⌊4*M⌋₊
  have heq : (∑ n ∈ F, ((primeWeight n * f n : ℝ) : ℂ) * χ (n : ZMod q)) =
      ∑ n ∈ F, ((primeWeight n * f n : ℝ) : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hpr : Nat.Prime n
    · by_cases hfn : f n = 0
      · simp [hfn]
      · have hnq : q < n := by
          by_contra! hnq
          have hnR : (n : ℝ) ≤ q := by exact_mod_cast hnq
          have hl : Real.log (n : ℝ) ≤ Real.log (x / 2) :=
            Real.log_le_log (by exact_mod_cast hpr.pos) (by linarith)
          rw [Real.log_div hx0.ne' (by norm_num : (2:ℝ) ≠ 0)] at hl
          have hlogn : Real.log (n : ℝ) ≤ Real.log x - δ := by linarith [Real.log_two_gt_d9]
          exact hfn (windowWeight_zero_of_log_le hx0 hh.le hlogn)
        have hcop : n.Coprime q := hpr.coprime_iff_not_dvd.mpr
          (fun hdvd => (Nat.not_le_of_gt hnq) (Nat.le_of_dvd (NeZero.pos q) hdvd))
        have hχeq := χ.primitiveCharacter_apply_of_isCoprime
          (Nat.isCoprime_iff_coprime.mpr hcop)
        rw [Int.cast_natCast, Int.cast_natCast] at hχeq
        rw [hχeq]
    · simp [primeWeight,hpr]
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hcondle : (χ.conductor : ℝ) ≤ M := by
    have hcond : χ.conductor ≤ q := Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
    have hcondR : (χ.conductor : ℝ) ≤ q := by exact_mod_cast hcond
    linarith
  let tm : ℂ := mangoldtSum χ.primitiveCharacter (difference (Real.log (x+h)) δ (Real.log x) δ)
  let m : ℂ := if χ.conductor = 1 then (h : ℂ) * mellin δ 1 else 0
  let main : ℂ := if χ = 1 then (h : ℂ) else 0
  let U : ℂ := ∑ n ∈ F, ((primeWeight n * f n : ℝ) : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor)
  have hprime :
      ‖U - tm‖ ≤ 16 * (Real.sqrt M * Real.log M) := by
    dsimp only [U, tm, F, f]
    rw [window_mangoldt_sum_eq_finite _ hM0 hx0 hxh hh.le hδ0 hδhi]
    refine (weighted_prime_twist_sub_vonMangoldt _ _ _ (abs_windowWeight_le_one hδ0)).trans ?_
    have hpp := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (show (1 : ℝ) ≤ 4 * M by linarith)
    have hlog2 : Real.log 2 ≤ Real.log M := Real.log_le_log (by norm_num) (by linarith)
    have hlog : Real.log (4 * M) ≤ 3 * Real.log M := by
      rw [show (4*M : ℝ) = 2*(2*M) by ring, Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by norm_num) hM0.ne']
      linarith
    rw [Real.sqrt_mul (show (0:ℝ) ≤ 4 by norm_num), show (4 : ℝ) = 2^2 by norm_num,
      Real.sqrt_sq (show (0:ℝ) ≤ 2 by norm_num)] at hpp
    norm_num only [show (2:ℝ)^2 = 4 by norm_num] at hpp
    calc
      _ ≤ |Chebyshev.psi (4*M) - Chebyshev.theta (4*M)| := le_abs_self _
      _ ≤ _ := hpp
      _ ≤ _ := by
        have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
        have hF := mul_nonneg (Real.sqrt_nonneg M) hlogM
        nlinarith only [mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg M), hF]
  have ha1 : ‖tm - m‖ ≤ C * Real.sqrt M * Real.log M * (1 + h / (M * δ)) :=
    hprim _ χ.primitiveCharacter χ.primitiveCharacter_isPrimitive M x h δ
      hM hx hxh hh hhx hδlow hδhi hcondle
  have hmel : ‖m - main‖ ≤ 2*h*δ := by
    dsimp only [m, main]
    by_cases hχ : χ = 1
    · have hc := DirichletCharacter.eq_one_iff_conductor_eq_one.mp hχ
      rw [ite_eq_left hc, ite_eq_left hχ, show (h:ℂ) * mellin δ 1 - (h:ℂ) =
        (h:ℂ) * (mellin δ 1 - 1) by ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hh]
      exact (mul_le_mul_of_nonneg_left (norm_mellin_one_sub_one_le hδ0 hδhi) hh.le).trans_eq (by ring)
    · have hc : χ.conductor ≠ 1 := fun hEq => hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hEq)
      simp only [ite_eq_right hc, ite_eq_right hχ, sub_self, norm_zero]
      positivity
  change ‖(∑ n ∈ F, ((primeWeight n * f n : ℝ) : ℂ) * χ (n : ZMod q)) - _‖ ≤ _
  rw [heq]
  have htriangle : ‖U - main‖ ≤ ‖U - tm‖ + (‖tm - m‖ + ‖m - main‖) := by
    calc
      _ ≤ ‖U - tm‖ + ‖tm - main‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
  have hresult := htriangle.trans (add_le_add hprime (add_le_add ha1 hmel))
  have hbound : ‖U - main‖ ≤ (C+16) * Real.sqrt M * Real.log M * (1 + h / (M * δ)) + 2*h*δ := by
    refine hresult.trans ?_
    have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
    have hn : 0 ≤ (Real.sqrt M * Real.log M) * (h / (M * δ)) := by positivity
    nlinarith only [hn]
  by_cases hc : χ = 1
  · simpa only [U, main, ite_eq_left hc] using hbound
  · simpa only [U, main, ite_eq_right hc] using hbound

end KcNearGrh

namespace KcNearGrh
open MeasureTheory GoldbachR581.Triangular
open Conjectures.Goldbach.LinnikK3EhOnly.BundledOutside.SingleN2sSelberg
open scoped Interval

private lemma window_antitone {δ : ℝ} (hδ : 0 < δ) : Antitone (window δ) := by
  intro x y hxy
  let c (t : ℝ) := max (-δ) (min δ t)
  have hcliplo (t : ℝ) : -δ ≤ c t := le_max_left _ _
  have hcliphi (t : ℝ) : c t ≤ δ := max_le (by linarith) (min_le_left _ _)
  have hc : c x ≤ c y := max_le_max_left _ (min_le_min_left _ hxy)
  rw [window_eq_integral δ y hδ, window_eq_integral δ x hδ]
  change (∫ v in c y..δ, kernel δ v) ≤ ∫ v in c x..δ, kernel δ v
  have hsum := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((kernel_continuous δ).intervalIntegrable (c x) (c y))
    ((kernel_continuous δ).intervalIntegrable (c y) δ)
  have hnonnegative : 0 ≤ ∫ v in c x..c y, kernel δ v :=
    intervalIntegral.integral_nonneg hc fun v hv =>
      Conjectures.Goldbach.GmSmoothingKernelMellin_aux.ker_nonneg hδ
        (abs_le.mpr ⟨(hcliplo x).trans hv.1, hv.2.trans (hcliphi y)⟩)
  linarith

private lemma windowWeight_nonneg {x h δ : ℝ} (hx : 0 < x) (hh : 0 ≤ h) (hδ : 0 < δ)
    (n : ℕ) : 0 ≤ windowWeight x h δ n := by
  have hl := Real.log_le_log hx (show x ≤ x+h by linarith)
  exact sub_nonneg.mpr (window_antitone hδ (by linarith))

private lemma windowWeight_eq_one_of_log_bounds {x h δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (hlo : Real.log x + δ ≤ Real.log (n : ℝ))
    (hhi : Real.log (n : ℝ) ≤ Real.log (x+h) - δ) : windowWeight x h δ n = 1 := by
  dsimp [windowWeight, difference]
  rw [window_eq_one (by linarith : Real.log (n : ℝ) - Real.log (x+h) ≤ -δ),
    window_eq_zero hδ (by linarith : δ ≤ Real.log (n : ℝ) - Real.log x), sub_zero]

private lemma exp_le_one_add_twice {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1/2) :
    Real.exp u ≤ 1+2*u := by
  have hb := Real.exp_bound (x := u) (by rw [abs_of_nonneg hu₀]; linarith) (n := 2) (by norm_num)
  have he := (abs_sub_le_iff.mp hb).1
  rw [Finset.sum_range_succ, Finset.sum_range_one, sq_abs] at he
  norm_num [Nat.factorial] at he
  have hs := mul_nonneg hu₀ (show 0 ≤ 1-u by linarith)
  nlinarith

def inside (a b : ℝ) (lc rc : Bool) (n : ℕ) : Prop :=
  (if lc = true then a ≤ (n : ℝ) else a < (n : ℝ)) ∧
  (if rc = true then (n : ℝ) ≤ b else (n : ℝ) < b)

private lemma inside_closed {a b : ℝ} {lc rc : Bool} {n : ℕ} (hn : inside a b lc rc n) :
    a ≤ (n : ℝ) ∧ (n : ℝ) ≤ b := by
  unfold inside at hn
  obtain ⟨hlo, hhi⟩ := hn
  constructor
  · split at hlo
    · exact hlo
    · exact hlo.le
  · split at hhi
    · exact hhi
    · exact hhi.le

private lemma inside_of_strict {a b : ℝ} {lc rc : Bool} {n : ℕ}
    (hlo : a < (n : ℝ)) (hhi : (n : ℝ) < b) : inside a b lc rc n := by
  cases lc <;> cases rc <;> simp [inside, hlo, hhi, hlo.le, hhi.le]

set_option maxHeartbeats 1000000 in
open scoped Classical in
theorem sharp_prime_ap_window (hGRH : GRHProp) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q r : ℕ) [NeZero q], r.Coprime q →
      ∀ (M a b δ : ℝ) (lc rc : Bool),
      16 ≤ M → 3*M/4 ≤ a → b ≤ 3*M/2 → a ≤ b → b-a ≤ M/10 →
      1/M ≤ δ → δ ≤ 1/100 → (q : ℝ) ≤ M/8 →
      |(∑ n ∈ (Finset.Icc 0 ⌊4*M⌋₊).filter (fun n : ℕ =>
          (n : ZMod q) = (r : ZMod q) ∧ inside a b lc rc n), primeWeight n) -
        (b-a) / (q.totient : ℝ)| ≤
        D * Real.sqrt M * Real.log M * (1 + (b-a)/(M*δ)) + D*M*δ := by
  classical
  obtain ⟨C, hC, hap⟩ := smoothed_prime_ap_window hGRH
  refine ⟨6*C+10, by positivity, ?_⟩
  intro q r _ hr M a b δ lc rc hM ha hb hab hlen hδlo hδhi hq
  have hMp : 0 < M := by linarith
  have hap₀ : 0 < a := by linarith
  have hbp : 0 < b := by linarith
  have hδp : 0 < δ := (one_div_pos.mpr hMp).trans_le hδlo
  have hMδ : 0 < M*δ := mul_pos hMp hδp
  have hlenn : 0 ≤ b-a := sub_nonneg.mpr hab
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have htot : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hdexp : Real.exp δ ≤ 1+2*δ := exp_le_one_add_twice hδp.le (by linarith)
  have hdexp₁ : 1 < Real.exp δ := by simpa using Real.exp_lt_exp.mpr hδp
  have hndexp : 1-δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  have hndexp₁ : Real.exp (-δ) < 1 := by simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hδp)
  let ao := a * Real.exp (-δ)
  let bo := b * Real.exp δ
  let ai := a * Real.exp δ
  let bi := b * Real.exp (-δ)
  have hao_l : M / 2 ≤ ao := by
    dsimp [ao]
    calc
      _ ≤ (3*M/4) * (1-δ) := by nlinarith [mul_le_mul_of_nonneg_left hδhi hMp.le]
      _ ≤ _ := mul_le_mul ha hndexp (by linarith) hap₀.le
  have hbo_u : bo ≤ 2*M := by
    dsimp [bo]
    calc
      _ ≤ (3*M/2) * (1+2*δ) := mul_le_mul hb hdexp (Real.exp_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hδhi hMp.le]
  have hao : ao < a := by
    exact (mul_lt_mul_of_pos_left hndexp₁ hap₀).trans_eq (mul_one a)
  have hbo : b < bo := by
    simpa only [bo, mul_one] using (mul_lt_mul_of_pos_left hdexp₁ hbp)
  have hai : a ≤ ai := by
    simpa only [ai, mul_one] using (mul_le_mul_of_nonneg_left hdexp₁.le hap₀.le)
  have hbi : bi ≤ b := by
    exact (mul_le_mul_of_nonneg_left hndexp₁.le hbp.le).trans_eq (mul_one b)
  have hao_diff : a-ao ≤ (3*M/2)*δ := by
    have H := mul_le_mul_of_nonneg_left hndexp hap₀.le
    have H₂ := mul_le_mul_of_nonneg_right (hab.trans hb) hδp.le
    dsimp [ao]
    nlinarith only [H, H₂]
  have hbo_diff : bo-b ≤ (3*M/2)*(2*δ) := by
    have H := mul_le_mul_of_nonneg_left hdexp hbp.le
    have H₂ := mul_le_mul_of_nonneg_right hb (show 0 ≤ 2*δ by positivity)
    dsimp [bo]
    nlinarith only [H, H₂]
  have hai_diff : ai-a ≤ (3*M/2)*(2*δ) := by
    have H := mul_le_mul_of_nonneg_left hdexp hap₀.le
    have H₂ := mul_le_mul_of_nonneg_right (hab.trans hb) (show 0 ≤ 2*δ by positivity)
    dsimp [ai]
    nlinarith only [H, H₂]
  have hbi_diff : b-bi ≤ (3*M/2)*δ := by
    have H := mul_le_mul_of_nonneg_left hndexp hbp.le
    have H₂ := mul_le_mul_of_nonneg_right hb hδp.le
    dsimp [bi]
    nlinarith only [H, H₂]
  have ho : 0 < bo-ao := by linarith
  have ho_diff : bo-ao ≤ (b-a)+5*M*δ := by nlinarith only [hao_diff, hbo_diff, hMδ]
  have ho_a : bo-ao ≤ ao := by
    nlinarith [mul_le_mul_of_nonneg_left hδhi hMp.le]
  have hl_ao : Real.log ao = Real.log a - δ := by
    simp [ao, Real.log_mul hap₀.ne' (Real.exp_pos (-δ)).ne', Real.log_exp, sub_eq_add_neg]
  have hl_bo : Real.log bo = Real.log b + δ := by
    simp [bo, Real.log_mul hbp.ne' (Real.exp_pos δ).ne', Real.log_exp]
  have hl_ai : Real.log ai = Real.log a + δ := by
    simp [ai, Real.log_mul hap₀.ne' (Real.exp_pos δ).ne', Real.log_exp]
  have hl_bi : Real.log bi = Real.log b - δ := by
    simp [bi, Real.log_mul hbp.ne' (Real.exp_pos (-δ)).ne', Real.log_exp, sub_eq_add_neg]
  let F : Finset ℕ := (Finset.Icc 0 ⌊4*M⌋₊).filter (fun n : ℕ => (n : ZMod q) = (r : ZMod q))
  let R : ℝ := ∑ n ∈ F.filter (inside a b lc rc), primeWeight n
  let Lo := (b-a)/(q.totient : ℝ)
  let B := Real.sqrt M * Real.log M * (1+(b-a)/(M*δ))
  let D := 6*C+10
  have hD1 : 1 ≤ D := by dsimp [D]; linarith
  have hB_nonneg : 0 ≤ B := by dsimp [B]; positivity
  have hRnonneg : 0 ≤ R := Finset.sum_nonneg fun n _ => by
    unfold primeWeight
    split_ifs with hp
    · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    · exact le_rfl
  have hRsum : R = ∑ n ∈ F, if inside a b lc rc n then primeWeight n else 0 := by
    dsimp only [R]
    rw [Finset.sum_filter]
  have hw_nonneg (n : ℕ) : 0 ≤ primeWeight n := by
    unfold primeWeight
    split_ifs with hp
    · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    · exact le_rfl
  have hupper_comp : R ≤ ∑ n ∈ F, primeWeight n * windowWeight ao (bo-ao) δ n := by
    rw [hRsum]
    refine Finset.sum_le_sum fun n hn => ?_
    by_cases hin : inside a b lc rc n
    · obtain ⟨hlo, hhi⟩ := inside_closed hin
      have hn₀ : 0 < (n : ℝ) := hap₀.trans_le hlo
      have hloglo := Real.log_le_log hap₀ hlo
      have hloghi := Real.log_le_log hn₀ hhi
      have hlog_add : Real.log (ao+(bo-ao)) = Real.log bo := by congr 1; ring
      have hw := windowWeight_eq_one_of_log_bounds (x := ao) (h := bo-ao) (n := n) hδp
        (by linarith [hl_ao]) (by rw [hlog_add, hl_bo]; linarith)
      simp [hin, hw]
    · rw [ite_eq_right hin]
      exact mul_nonneg (hw_nonneg n) (windowWeight_nonneg (by linarith) ho.le hδp n)
  have hou := hap q r hr M ao (bo-ao) δ hM hao_l
    (by linarith) ho ho_a hδlo (by linarith) hq
  have hou' := (abs_le.mp hou).2
  change (∑ n ∈ F, primeWeight n * windowWeight ao (bo-ao) δ n) -
    (bo-ao)/(q.totient : ℝ) ≤ _ at hou'
  have hOb : Real.sqrt M * Real.log M *
      (1 + (bo-ao)/(M*δ)) ≤ 6*B := by
    dsimp [B]
    have ht : (bo-ao)/(M*δ) ≤ (b-a)/(M*δ)+5 := by
      apply (div_le_iff₀ hMδ).2
      have he : ((b-a)/(M*δ)+5)*(M*δ) = (b-a)+5*M*δ := by field_simp
      rw [he]
      exact ho_diff
    have hFrac : 0 ≤ (b-a)/(M*δ) := by positivity
    calc
      _ ≤ (Real.sqrt M * Real.log M) * (6 + (b-a)/(M*δ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (Real.sqrt M * Real.log M) * (6 * (1+(b-a)/(M*δ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hOU : (bo-ao)/(q.totient : ℝ) ≤ Lo + 5*M*δ := by
    calc
      _ ≤ ((b-a)+5*M*δ)/(q.totient : ℝ) :=
        div_le_div_of_nonneg_right ho_diff (by linarith)
      _ = Lo + (5*M*δ)/(q.totient : ℝ) := by rw [add_div]
      _ ≤ _ := add_le_add le_rfl (div_le_self (show 0 ≤ 5*M*δ by positivity) htot)
  have hoD : 2*(bo-ao)*δ ≤ 2*(M*δ) := by
    exact (mul_le_mul_of_nonneg_right (show 2*(bo-ao) ≤ 2*M by linarith) hδp.le).trans_eq (by ring)
  have hupper : R - Lo ≤ D*B + D*M*δ := by
    have he₁ := mul_le_mul_of_nonneg_left hOb hC.le
    have he₂ : 7*(M*δ) ≤ D*M*δ := by
      dsimp [D]
      have hprod := mul_nonneg hC.le hMδ.le
      nlinarith
    calc
      _ ≤ 6*C*B + 7*(M*δ) := by
        nlinarith only [hou', hupper_comp, he₁, hOU, hoD]
      _ ≤ _ := by
        have hx : 6*C*B ≤ D*B := mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) hB_nonneg
        linarith
  have hlower : Lo - R ≤ D*B + D*M*δ := by
    by_cases hai_bi : ai < bi
    · have hi : 0 < bi-ai := sub_pos.mpr hai_bi
      have hia : bi-ai ≤ ai := by linarith
      have hi_bound : bi-ai ≤ b-a := by linarith
      have hi_diff : (b-a)-(bi-ai) ≤ 5*M*δ := by nlinarith only [hai_diff, hbi_diff, hMδ]
      have hi_comp : (∑ n ∈ F, primeWeight n * windowWeight ai (bi-ai) δ n) ≤ R := by
        rw [hRsum]
        refine Finset.sum_le_sum fun n _ => ?_
        by_cases hin : inside a b lc rc n
        · rw [ite_eq_left hin]
          have hh := window_mem_Icc hδp (Real.log (n : ℝ) - Real.log (ai+(bi-ai)))
          have hl := window_mem_Icc hδp (Real.log (n : ℝ) - Real.log ai)
          apply mul_le_of_le_one_right (hw_nonneg n)
          change window δ (Real.log (n : ℝ) - Real.log (ai+(bi-ai))) -
            window δ (Real.log (n : ℝ) - Real.log ai) ≤ 1
          linarith [hh.2, hl.1]
        · rw [ite_eq_right hin]
          by_cases hn : 0 < n
          · have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
            have hlog_add : Real.log (ai+(bi-ai)) = Real.log bi := by congr 1; ring
            have houtside : (n : ℝ) ≤ a ∨ b ≤ (n : ℝ) := by
              by_contra! hh
              exact hin (inside_of_strict hh.1 hh.2)
            obtain hn' | hn' := houtside
            · have hl := Real.log_le_log hn₀ hn'
              rw [windowWeight_zero_of_log_le (x := ai) (h := bi-ai) (δ := δ) (n := n)
                (by linarith) hi.le (by linarith only [hl, hl_ai]), mul_zero]
            · have hl := Real.log_le_log hbp hn'
              rw [windowWeight_zero_of_le_log (x := ai) (h := bi-ai) (n := n) (by linarith) hi.le hδp
                (by rw [hlog_add, hl_bi]; linarith only [hl]), mul_zero]
          · have hn0 : n = 0 := by omega
            subst n
            simp [primeWeight]
      have hiL := (abs_le.mp (hap q r hr M ai (bi-ai) δ hM (by linarith) (by linarith)
        hi hia hδlo (by linarith) hq)).1
      change -_ ≤ (∑ n ∈ F, primeWeight n * windowWeight ai (bi-ai) δ n) -
        (bi-ai)/(q.totient : ℝ) at hiL
      have hIB : C * Real.sqrt M * Real.log M * (1+(bi-ai)/(M*δ)) ≤ C*B := by
        dsimp [B]
        have hl := div_le_div_of_nonneg_right hi_bound hMδ.le
        calc
          _ ≤ C * Real.sqrt M * Real.log M * (1+(b-a)/(M*δ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := by ring
      have hLoI : Lo ≤ (bi-ai)/(q.totient : ℝ) + 5*M*δ := by
        dsimp [Lo]
        have htotp : 0 < (q.totient : ℝ) := by linarith
        have hI : (b-a)/(q.totient : ℝ) - (bi-ai)/(q.totient : ℝ) ≤ 5*M*δ := by
          rw [← sub_div]
          exact (div_le_div_of_nonneg_right hi_diff htotp.le).trans (div_le_self (by positivity) htot)
        linarith only [hI]
      have hiD : 2*(bi-ai)*δ ≤ 2*(M*δ) := by
        exact (mul_le_mul_of_nonneg_right (show 2*(bi-ai) ≤ 2*M by linarith) hδp.le).trans_eq (by ring)
      have hDB : C*B ≤ D*B := mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) hB_nonneg
      have hDδ : 7*(M*δ) ≤ D*M*δ := by
        dsimp [D]
        nlinarith [mul_nonneg hC.le hMδ.le]
      linarith only [hiL, hIB, hLoI, hiD, hDB, hDδ, hi_comp]
    · have hshort : b-a ≤ 5*M*δ := by nlinarith only [not_lt.mp hai_bi, hai_diff, hbi_diff, hMδ]
      have hLo : Lo ≤ b-a := div_le_self (sub_nonneg.mpr hab) htot
      have hDδ : 5*M*δ ≤ D*M*δ := by
        dsimp [D]
        nlinarith [mul_nonneg hC.le hMδ.le]
      linarith only [hshort, hRnonneg, hLo, hDδ, mul_nonneg (by linarith : 0 ≤ D) hB_nonneg]
  have hfinal : |R - Lo| ≤ D*B + D*M*δ := abs_le.mpr ⟨by linarith, hupper⟩
  rw [← Finset.filter_filter]
  exact hfinal.trans_eq (by dsimp [D, B]; ring)

end KcNearGrh
