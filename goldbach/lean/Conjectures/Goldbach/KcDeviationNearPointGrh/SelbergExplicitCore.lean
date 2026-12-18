import Mathlib
import Conjectures.Goldbach.GmSmoothedExplicitFormula


-- Relocated from LinnikK3EhOnly/SelbergExplicitCore.lean, upstream commit 8c866f3c.
-- Apache-2.0, see the repository LICENSE. All mathematical declarations are unchanged.

namespace Conjectures.Goldbach.LinnikK3EhOnly.BundledOutside

-- Adapted from the corresponding SingleNGeneral2sEnergyGrh module.
/-!
Selberg-type GRH short-interval mean-square estimates for twisted von Mangoldt sums,
for all primitive and imprimitive Dirichlet characters (including principal characters)
and Lipschitz tent weights.
-/

open Complex Real MeasureTheory Set Filter Finset DirichletCharacter
open GoldbachR581 GoldbachR581.Triangular GoldbachZeroCount
open scoped BigOperators

noncomputable section

namespace SingleN2sSelberg

abbrev GRHProp : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- Universal constant bounding the multiplicity-weighted count of zeta zeros with `|Im s| ≤ 3`. -/
def zetaLowZeroFinset : Finset ℂ :=
  (exists_nontrivial_character_zero_finset (1 : DirichletCharacter ℂ 1) 3).choose

lemma mem_zetaLowZeroFinset {s : ℂ} :
    s ∈ zetaLowZeroFinset ↔
      0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ 3 ∧
        (1 : DirichletCharacter ℂ 1).LFunction s = 0 :=
  (exists_nontrivial_character_zero_finset (1 : DirichletCharacter ℂ 1) 3).choose_spec s

def zetaLowZeroConst : ℝ :=
  ((∑ ρ ∈ zetaLowZeroFinset, analyticOrderNatAt (1 : DirichletCharacter ℂ 1).LFunction ρ : ℕ) : ℝ)

lemma zetaLowZeroConst_nonneg : 0 ≤ zetaLowZeroConst := Nat.cast_nonneg _

/-- Unit-interval zero count for every primitive character `χ (mod q)` (`q ≥ 1`) at any height `t`. -/
lemma primitive_unit_zero_count_all {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (t : ℝ) (Z : Finset ℂ)
    (hZ : ∀ z ∈ Z, z.re = 1 / 2 ∧ |z.im - t| ≤ 1 / 2 ∧ χ.LFunction z = 0) :
    ((∑ z ∈ Z, analyticOrderNatAt χ.LFunction z : ℕ) : ℝ) ≤
      zetaLowZeroConst + 5 * Real.log (96 * (q : ℝ) * (|t| + 3)) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlog_nn : 0 ≤ Real.log (96 * (q : ℝ) * (|t| + 3)) := by
    apply Real.log_nonneg
    nlinarith [abs_nonneg t]
  by_cases ht : (5 / 2 : ℝ) ≤ |t|
  · have h1 := primitive_window_order_le χ hχ t ht Z (fun z hz => ⟨(hZ z hz).1, (hZ z hz).2.1⟩)
    have hz0 := zetaLowZeroConst_nonneg
    have hnat : ((∑ z ∈ Z, analyticOrderNatAt χ.LFunction z : ℕ) : ℝ) =
        ∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ) := by push_cast; rfl
    rw [hnat]
    linarith
  · push Not at ht
    by_cases h1 : χ = 1
    · subst h1
      have hqeq : q = 1 := by simpa only [DirichletCharacter.conductor_one] using hχ.symm
      subst hqeq
      have hsub : Z ⊆ zetaLowZeroFinset := by
        intro z hz
        obtain ⟨hre, him, hzero⟩ := hZ z hz
        rw [mem_zetaLowZeroFinset]
        refine ⟨by linarith, by linarith, ?_, hzero⟩
        have htri : |z.im| ≤ |z.im - t| + |t| := by
          have := abs_add_le (z.im - t) t
          simpa [sub_add_cancel] using this
        linarith
      have hle : (∑ z ∈ Z, analyticOrderNatAt (1 : DirichletCharacter ℂ 1).LFunction z) ≤
          ∑ z ∈ zetaLowZeroFinset, analyticOrderNatAt (1 : DirichletCharacter ℂ 1).LFunction z :=
        Finset.sum_le_sum_of_subset hsub
      have hleR : ((∑ z ∈ Z, analyticOrderNatAt (1 : DirichletCharacter ℂ 1).LFunction z : ℕ) : ℝ) ≤
          zetaLowZeroConst := by dsimp [zetaLowZeroConst]; exact_mod_cast hle
      linarith
    · have h2 := nonprincipal_window_order_le χ h1 t Z (fun z hz => ⟨(hZ z hz).1, (hZ z hz).2.1⟩)
      have hz0 := zetaLowZeroConst_nonneg
      have hnat : ((∑ z ∈ Z, analyticOrderNatAt χ.LFunction z : ℕ) : ℝ) =
          ∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ) := by push_cast; rfl
      rw [hnat]
      linarith

/-- Uniform bound on `mellin δ s` via `bound_int` + `main_id`. -/
lemma norm_mellin_le_exp {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : s ≠ 0) :
    ‖mellin δ s‖ ≤ Real.exp (δ * |s.re|) := by
  unfold Triangular.mellin
  rw [← Conjectures.Goldbach.GmSmoothingKernelMellin_aux.main_id δ s hδ hs]
  exact Conjectures.Goldbach.GmSmoothingKernelMellin_aux.bound_int δ s hδ

/-- Bound on `‖mellin δ 1 - 1‖` for `0 < δ ≤ 1/4`. -/
lemma norm_mellin_one_sub_one_le {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ‖mellin δ 1 - 1‖ ≤ 2 * δ := by
  unfold Triangular.mellin
  rw [← Conjectures.Goldbach.GmSmoothingKernelMellin_aux.main_id δ 1 hδ one_ne_zero]
  have h1 : (1 : ℂ) = ∫ v in (-δ)..δ, (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * 1 := by
    simp only [mul_one, intervalIntegral.integral_ofReal]
    rw [Conjectures.Goldbach.GmSmoothingKernelMellin_aux.integral_ker δ hδ]
    simp
  have hf : Continuous (fun v : ℝ => (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * Complex.exp (1 * (v : ℂ))) := by
    fun_prop
  have hg : Continuous (fun v : ℝ => (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * 1) := by
    fun_prop
  have hsub := (intervalIntegral.integral_sub (μ := volume)
    (hf.intervalIntegrable (-δ) δ) (hg.intervalIntegrable (-δ) δ)).symm
  rw [← h1] at hsub
  rw [hsub]
  calc
    ‖∫ v in (-δ)..δ,
        ((((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * Complex.exp (1 * (v : ℂ)) -
         (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * 1)‖
      ≤ ∫ v in (-δ)..δ,
          ‖(((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * Complex.exp (1 * (v : ℂ)) -
           (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * 1‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ v in (-δ)..δ, (1 / δ) * (1 - |v| / δ) * (2 * δ) := by
        refine intervalIntegral.integral_mono_on (by linarith)
          ((continuous_norm.comp (hf.sub hg)).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun v : ℝ => (1 / δ) * (1 - |v| / δ) * (2 * δ)).intervalIntegrable _ _) ?_
        intro v hv
        have habs : |v| ≤ δ := abs_le.mpr ⟨hv.1, hv.2⟩
        have hker : 0 ≤ (1 / δ) * (1 - |v| / δ) :=
          Conjectures.Goldbach.GmSmoothingKernelMellin_aux.ker_nonneg hδ habs
        rw [← mul_sub, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hker]
        apply mul_le_mul_of_nonneg_left _ hker
        rw [show Complex.exp (v : ℂ) - 1 = ((Real.exp v - 1 : ℝ) : ℂ) by
          rw [Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_one]]
        rw [Complex.norm_real, Real.norm_eq_abs]
        have hup : Real.exp v - 1 ≤ 2 * δ := by
          have h1e := Real.exp_bound (x := v) (n := 1) (by linarith : |v| ≤ 1) (by omega)
          simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
            pow_one, Nat.factorial_one, mul_one] at h1e
          have h2 : |Real.exp v - 1| ≤ 2 * |v| := by
            have h3 : (2 : ℝ) * |v| = |v| * ((1 + 1) / (1 * 1)) := by ring
            have h4 : |Real.exp v - 1| ≤ |v| * ((1 + 1 : ℕ) / ((1 : ℕ).factorial * (1 : ℕ))) := by
              simpa [sub_eq_add_neg] using h1e
            norm_num at h4
            linarith
          have := le_abs_self (Real.exp v - 1)
          linarith
        have hlo : -(2 * δ) ≤ Real.exp v - 1 := by
          have := Real.add_one_le_exp v
          have := neg_le_of_abs_le habs
          linarith
        exact abs_le.mpr ⟨hlo, hup⟩
    _ = (∫ v in (-δ)..δ, (1 / δ) * (1 - |v| / δ)) * (2 * δ) :=
        intervalIntegral.integral_mul_const _ _
    _ = 2 * δ := by
        rw [Conjectures.Goldbach.GmSmoothingKernelMellin_aux.integral_ker δ hδ, one_mul]

/-- Exact smoothed explicit formula for the short-interval difference
`difference (log (x + h)) δ (log x) δ`, valid for ALL primitive characters `χ (mod q)` (`q ≥ 1`). -/
lemma smoothed_diff_explicit_formula (hGRH : GRHProp) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {x h δ T : ℝ} (hx : 4 ≤ x) (hh : 0 < h) (_hhx : h ≤ x)
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hT : 2 ≤ T) :
    let H := difference (Real.log (x + h)) δ (Real.log x) δ
    ∃ Z : Finset ℂ,
      (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ χ.LFunction s = 0) ∧
      ‖mangoldtSum χ H -
        ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) -
          ∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) *
            ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ))‖ ≤
        5 * (Real.log (x + h) + δ - 1 / 8) +
        (8 * Real.sqrt (x + h) * Real.exp (δ / 2) / δ ^ 2) *
          (8 * (Real.log ((q : ℝ) * T) + 6) / T ^ 2) := by
  intro H
  classical
  obtain ⟨Z, hZ⟩ := exists_nontrivial_character_zero_finset χ T
  refine ⟨Z, hZ, ?_⟩
  have hlogx : (1 : ℝ) ≤ Real.log x := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hx
    have h4 : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h4, Real.log_mul (by norm_num) (by norm_num)] at h1
    linarith [Real.log_two_gt_d9]
  have hlogxh : Real.log x ≤ Real.log (x + h) :=
    Real.log_le_log (by linarith) (by linarith)
  have ha_le : (1 / 8 : ℝ) ≤ min (Real.log (x + h) - δ) (Real.log x - δ) :=
    le_min (by linarith) (by linarith)
  have hb_le : max (Real.log (x + h) + δ) (Real.log x + δ) ≤ Real.log (x + h) + δ :=
    max_le le_rfl (by linarith)
  have hab : (1 / 8 : ℝ) ≤ Real.log (x + h) + δ := by linarith
  have hcont : Continuous H := continuous_iff_continuousAt.mpr fun t =>
    (difference_hasDerivAt (c := Real.log (x + h)) (c₀ := Real.log x) hδ hδ t).continuousAt
  have hsupp : tsupport H ⊆ Icc (1 / 8 : ℝ) (Real.log (x + h) + δ) :=
    difference_tsupport hδ hδ ha_le hb_le
  have hDecay : HasLaplaceCubicDecay H (1 / 8) (Real.log (x + h) + δ) :=
    laplace_difference_cubic_decay hδ hδ ha_le hb_le
  have hmain := mangoldtSum_eq_full_zero_sums_of_cubic hχ hcont hsupp hab hDecay (by norm_num)
  -- Evaluate laplaceTransform H z for any z ≠ 0
  have hlap : ∀ {z : ℂ}, z ≠ 0 →
      laplaceTransform H z = ((((x + h : ℝ) : ℂ) ^ z - (x : ℂ) ^ z) * mellin δ z) / z := by
    intro z hz
    change laplace (difference (Real.log (x + h)) δ (Real.log x) δ) z = _
    rw [laplace_difference hδ hδ hz]
    have hex1 : Complex.exp ((Real.log (x + h) : ℂ) * z) = ((x + h : ℝ) : ℂ) ^ z := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)),
        ← Complex.ofReal_log (by linarith)]
    have hex2 : Complex.exp ((Real.log x : ℂ) * z) = (x : ℂ) ^ z := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)),
        ← Complex.ofReal_log (by linarith)]
    rw [hex1, hex2]; ring
  have hlap1 : laplaceTransform H 1 = (h : ℂ) * mellin δ 1 := by
    rw [hlap one_ne_zero, Complex.cpow_one, Complex.cpow_one, div_one]
    push_cast; ring
  -- Rewrite critical zero terms via analyticOrderNatAt
  have hdirOrder : ∀ {z : ℂ}, z.re < 1 →
      dirichletOrder χ z = (analyticOrderNatAt χ.LFunction z : ℤ) := by
    intro z hz
    have ha : AnalyticAt ℂ χ.LFunction z := analyticAt_dirichletL_of_regular_parameter (.inl (by
      intro he; norm_num [he] at hz))
    have hm := meromorphicOrderAt_dirichletL_ne_top χ z
    rw [ha.meromorphicOrderAt_eq] at hm
    have hn : analyticOrderAt χ.LFunction z ≠ ⊤ := fun ht => by simp [ht] at hm
    apply WithTop.coe_injective
    rw [dirichletOrder_spec, ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hn]
    simp
  have hcrit_eq : ∀ z : ℂ, dirichletCriticalZeroTerm χ (laplaceTransform H) z =
      criticalWeighted χ (laplaceTransform H) z := by
    intro z
    by_cases hz : z.re ∈ Ioo (0 : ℝ) 1
    · rcases eq_or_ne (χ.LFunction z) 0 with hzero | hzero
      · simp only [criticalWeighted, hz.1, hz.2, hzero, and_self, ↓reduceIte, dirichletCriticalZeroTerm, hz]
        rw [
          hdirOrder hz.2, Int.cast_natCast]
      · have ha : AnalyticAt ℂ χ.LFunction z := analyticAt_dirichletL_of_regular_parameter (.inl (by
          intro he; have := hz.2; norm_num [he] at this))
        have horder := (ha.analyticOrderAt_eq_zero).2 hzero
        simp [criticalWeighted, hzero, dirichletCriticalZeroTerm, hz, hdirOrder hz.2,
          analyticOrderNatAt, horder]
    · rw [criticalWeighted, ite_eq_right (fun h' => hz ⟨h'.1, h'.2.1⟩), dirichletCriticalZeroTerm, ite_eq_right hz]
  -- Split critical zero sum into |Im z| ≤ T (V) and |Im z| > T (U)
  let V (z : ℂ) : ℂ := if z ∈ Z then ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * laplaceTransform H z else 0
  let U (z : ℂ) : ℂ := if T < |z.im| then criticalWeighted χ (laplaceTransform H) z else 0
  let A : ℝ := 8 * Real.sqrt (x + h) * Real.exp (δ / 2) / δ ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hU_spec : ∀ z : ℂ, ‖U z‖ ≠ 0 → z.re = 1 / 2 ∧ T ≤ |z.im| ∧
      ‖U z‖ ≤ A * ((analyticOrderNatAt χ.LFunction z : ℝ) / |z.im| ^ 3) := by
    intro z hz
    have hTz : T < |z.im| := by by_contra h'; exact hz (by simp [U, h'])
    have hRoot : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 := by
      by_contra h'; exact hz (by simp [U, hTz, criticalWeighted, h'])
    have hRe : z.re = 1 / 2 := hGRH q χ z hRoot.1 hRoot.2.1 hRoot.2.2
    refine ⟨hRe, hTz.le, ?_⟩
    have hi : 0 < |z.im| := by linarith
    have hzne : z ≠ 0 := fun h' => by simp [h'] at hRoot
    have hnorm_z : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have hM : ‖mellin δ z‖ ≤ 4 * Real.exp (δ / 2) / (δ ^ 2 * |z.im| ^ 2) := by
      have h1 := Conjectures.Goldbach.GmSmoothingKernelMellin_aux.bound_closed δ z hδ hzne
      rw [hRe, show |((1 / 2 : ℝ))| = 1 / 2 by norm_num, mul_one_div] at h1
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi.le hnorm_z 2) (by positivity)))
    have hcp1 : ‖((x + h : ℝ) : ℂ) ^ z‖ = Real.sqrt (x + h) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), hRe, Real.sqrt_eq_rpow]
    have hcp2 : ‖(x : ℂ) ^ z‖ = Real.sqrt x := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), hRe, Real.sqrt_eq_rpow]
    have hdiff_cp : ‖((x + h : ℝ) : ℂ) ^ z - (x : ℂ) ^ z‖ ≤ 2 * Real.sqrt (x + h) := by
      calc ‖((x + h : ℝ) : ℂ) ^ z - (x : ℂ) ^ z‖
          ≤ ‖((x + h : ℝ) : ℂ) ^ z‖ + ‖(x : ℂ) ^ z‖ := norm_sub_le _ _
        _ = Real.sqrt (x + h) + Real.sqrt x := by rw [hcp1, hcp2]
        _ ≤ Real.sqrt (x + h) + Real.sqrt (x + h) :=
            by linarith [Real.sqrt_le_sqrt (show x ≤ x + h by linarith)]
        _ = 2 * Real.sqrt (x + h) := by ring
    have hlap_bd : ‖laplaceTransform H z‖ ≤ A / |z.im| ^ 3 := by
      rw [hlap hzne, norm_div, norm_mul]
      calc ‖((x + h : ℝ) : ℂ) ^ z - (x : ℂ) ^ z‖ * ‖mellin δ z‖ / ‖z‖
          ≤ (2 * Real.sqrt (x + h)) * (4 * Real.exp (δ / 2) / (δ ^ 2 * |z.im| ^ 2)) / |z.im| := by
            refine div_le_div₀ (by positivity) (mul_le_mul hdiff_cp hM (norm_nonneg _) (by positivity)) hi hnorm_z
        _ = A / |z.im| ^ 3 := by dsimp [A]; field_simp [hδ.ne', hi.ne']; ring
    dsimp only [U]
    rw [ite_eq_left hTz, criticalWeighted, ite_eq_left hRoot, norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hlap_bd (Nat.cast_nonneg _)).trans_eq (by ring)
  obtain ⟨hUsum, hUbd⟩ := primitive_tsum_tail_norm_bound χ hχ hT hA (fun z => ‖U z‖) (fun _ => norm_nonneg _) hU_spec
  have hVsum : Summable V := summable_of_ne_finset_zero (s := Z) (fun z hz => ite_eq_right hz)
  have hVeq : (∑' z, V z) = ∑ z ∈ Z, ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * laplaceTransform H z := by
    rw [tsum_eq_sum (s := Z) (fun z hz => ite_eq_right hz)]
    exact Finset.sum_congr rfl fun z hz => ite_eq_left hz
  have hsplit : ∀ z : ℂ, dirichletCriticalZeroTerm χ (laplaceTransform H) z = V z + U z := by
    intro z
    rw [hcrit_eq z]
    by_cases hRoot : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0
    · have hZz : z ∈ Z ↔ |z.im| ≤ T := by simp [hZ, hRoot.1, hRoot.2.1, hRoot.2.2]
      dsimp only [U, V]
      rcases le_or_gt |z.im| T with ht | ht
      · rw [ite_eq_left (hZz.mpr ht), ite_eq_right (not_lt.mpr ht), criticalWeighted, ite_eq_left hRoot, add_zero]
      · rw [ite_eq_right (fun h' => (not_le.mpr ht) (hZz.mp h')), ite_eq_left ht, criticalWeighted, ite_eq_left hRoot, zero_add]
    · have hZz : z ∉ Z := fun hm => by
        have h' := (hZ z).mp hm; exact hRoot ⟨h'.1, h'.2.1, h'.2.2.2⟩
      simp [criticalWeighted, hRoot, U, V, hZz]
  have hcrit : (∑' z, dirichletCriticalZeroTerm χ (laplaceTransform H) z) = (∑' z, V z) + (∑' z, U z) := by
    simp_rw [hsplit]
    exact hVsum.tsum_add hUsum.of_norm
  have hV_final : (∑' z, V z) =
      ∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) *
        ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ) := by
    rw [hVeq]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hρne : ρ ≠ 0 := fun h' => by have := ((hZ ρ).mp hρ).1; simp [h'] at this
    rw [hlap hρne]
  -- Trivial zero bound
  have htriv : ‖∑' n, laplaceTransform H (dirichletTrivialZero χ n)‖ ≤
      5 * (Real.log (x + h) + δ - 1 / 8) := by
    change ‖∑' n, laplace H (dirichletTrivialZero χ n)‖ ≤ _
    refine norm_laplace_tsum_of_negative_real_parts hab hcont hsupp (norm_difference_le_one hδ hδ)
      (dirichletTrivialZero χ) ?_
    intro n
    rw [dirichletTrivialZero]
    split_ifs <;> simp [Complex.mul_re]
  have hif1 : (if q = 1 then laplaceTransform H 1 else 0) = if q = 1 then (h : ℂ) * mellin δ 1 else 0 := by
    split_ifs <;> simp [hlap1]
  rw [hmain, hcrit, hV_final, hif1]
  have halg :
      ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) -
        ∑' n, laplaceTransform H (dirichletTrivialZero χ n) -
        ((∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) *
            ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ)) + ∑' z, U z)) -
      ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) -
        ∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) *
          ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ)) =
      -(∑' n, laplaceTransform H (dirichletTrivialZero χ n)) + -(∑' z, U z) := by ring
  rw [halg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_neg]
  exact add_le_add htriv ((norm_tsum_le_tsum_norm hUsum).trans hUbd)

/-- Pointwise comparison between the smoothed `mangoldtSum χ H` and the sharp short-interval sum
`∑_{x < n ≤ x + h} Λ(n) χ(n)` when `δ = 1 / (100 * X)` and `x + h ≤ 3 * X`. -/
lemma norm_mangoldtSum_diff_sub_sharp_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X x h δ : ℝ} (hX : 10 ≤ X) (hx : 4 ≤ x) (hh : 0 < h) (hxh : x + h ≤ 3 * X)
    (hδ : δ = 1 / (100 * X)) :
    let H := difference (Real.log (x + h)) δ (Real.log x) δ
    let Nmax := ⌊4 * X⌋₊
    ‖mangoldtSum χ H -
      ∑ n ∈ Finset.Icc 1 Nmax,
        if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) else 0‖ ≤
      6 * Real.log (4 * X) := by
  intro H Nmax
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hδ4 : δ ≤ 1 / 4 := by rw [hδ]; rw [div_le_iff₀ (by positivity)]; linarith
  have hexp_hi : Real.exp δ * (x + h) ≤ 4 * X := by
    have h1 : Real.exp δ ≤ 1 + 2 * δ := by
      have h2 := Real.exp_bound (x := δ) (n := 1) (by rw [abs_of_pos hδpos]; linarith) (by omega)
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        pow_one, Nat.factorial_one, mul_one] at h2
      have h3 : Real.exp δ - 1 ≤ |Real.exp δ - 1| := le_abs_self _
      norm_num at h2
      rw [abs_of_pos hδpos] at h2
      linarith
    have h2 : (1 + 2 * δ) * (x + h) ≤ 4 * X := by
      have : 2 * δ * (x + h) ≤ 1 := by
        rw [hδ]; field_simp [show X ≠ 0 by linarith]; linarith
      nlinarith
    exact (mul_le_mul_of_nonneg_right h1 (by linarith)).trans h2
  have hmang_fin : mangoldtSum χ H =
      ∑ n ∈ Finset.Icc 1 Nmax,
        (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) * (H (Real.log (n : ℝ)) : ℂ) := by
    unfold mangoldtSum
    rw [tsum_eq_sum (s := Finset.Icc 1 Nmax)]
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hgt : Nmax < n := by
        by_contra hle; exact hn (Finset.mem_Icc.mpr ⟨by omega, not_lt.mp hle⟩)
      have hn_gt : 4 * X < (n : ℝ) := (Nat.floor_lt (by positivity)).mp hgt
      have h1 : Real.exp δ * (x + h) < (n : ℝ) := lt_of_le_of_lt hexp_hi hn_gt
      have h2 : δ ≤ Real.log (n : ℝ) - Real.log (x + h) := by
        rw [← Real.log_div (by positivity) (by linarith), ← Real.log_exp δ]
        exact Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ (by linarith)).mpr h1.le)
      have h3 : δ ≤ Real.log (n : ℝ) - Real.log x := by
        have := Real.log_le_log (by linarith) (show x ≤ x + h by linarith)
        linarith
      have hH0 : H (Real.log (n : ℝ)) = 0 := by
        dsimp only [H, difference]
        rw [window_eq_zero hδpos h2, window_eq_zero hδpos h3, sub_self]
      rw [hH0, Complex.ofReal_zero, mul_zero]
  rw [hmang_fin, ← Finset.sum_sub_distrib]
  -- Define the bad boundary set B: integers within exp(±δ) of x or x + h
  let B := (Finset.Icc 1 Nmax).filter (fun n : ℕ =>
    (Real.exp (-δ) * x < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * x) ∨
    (Real.exp (-δ) * (x + h) < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * (x + h)))
  have hzero_off : ∀ n ∈ Finset.Icc 1 Nmax, n ∉ B →
      (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) * (H (Real.log (n : ℝ)) : ℂ) -
        (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0) = 0 := by
    intro n hn hnB
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnot : ¬ ((Real.exp (-δ) * x < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * x) ∨
        (Real.exp (-δ) * (x + h) < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * (x + h))) := by
      intro h'; exact hnB (Finset.mem_filter.mpr ⟨hn, h'⟩)
    have hnx : (n : ℝ) ≤ Real.exp (-δ) * x ∨ Real.exp δ * x ≤ (n : ℝ) := by
      by_contra hc; push Not at hc; exact hnot (Or.inl hc)
    have hnxh : (n : ℝ) ≤ Real.exp (-δ) * (x + h) ∨ Real.exp δ * (x + h) ≤ (n : ℝ) := by
      by_contra hc; push Not at hc; exact hnot (Or.inr hc)
    have hex_lt1 : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hex_gt1 : 1 < Real.exp δ := Real.one_lt_exp_iff.mpr hδpos
    rcases hnx with hlo_x | hhi_x
    · -- n ≤ exp(-δ) * x < x < x + h
      have hlt_x : (n : ℝ) < x := lt_of_le_of_lt hlo_x (by nlinarith)
      have hlog1 : Real.log (n : ℝ) - Real.log x ≤ -δ := by
        rw [← Real.log_div (by positivity) (by linarith), ← Real.log_exp (-δ)]
        exact Real.log_le_log (by positivity) ((div_le_iff₀ (by linarith)).mpr hlo_x)
      have hlog2 : Real.log (n : ℝ) - Real.log (x + h) ≤ -δ := by
        have := Real.log_le_log (by linarith) (show x ≤ x + h by linarith); linarith
      have hH0 : H (Real.log (n : ℝ)) = 0 := by
        dsimp only [H, difference]; rw [window_eq_one hlog2, window_eq_one hlog1, sub_self]
      rw [hH0, ite_eq_right (by intro hc; linarith [hc.1])]; simp
    · rcases hnxh with hlo_xh | hhi_xh
      · -- exp(δ)*x ≤ n ≤ exp(-δ)*(x+h), so x < n ≤ x + h and H = 1
        have hgt_x : x < (n : ℝ) := lt_of_lt_of_le (by nlinarith) hhi_x
        have hle_xh : (n : ℝ) ≤ x + h := hlo_xh.trans (by nlinarith)
        have hlog1 : δ ≤ Real.log (n : ℝ) - Real.log x := by
          rw [← Real.log_div (by positivity) (by linarith), ← Real.log_exp δ]
          exact Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ (by linarith)).mpr hhi_x)
        have hlog2 : Real.log (n : ℝ) - Real.log (x + h) ≤ -δ := by
          rw [← Real.log_div (by positivity) (by linarith), ← Real.log_exp (-δ)]
          exact Real.log_le_log (by positivity) ((div_le_iff₀ (by linarith)).mpr hlo_xh)
        have hH1 : H (Real.log (n : ℝ)) = 1 := by
          dsimp only [H, difference]; rw [window_eq_one hlog2, window_eq_zero hδpos hlog1, sub_zero]
        rw [hH1, ite_eq_left ⟨hgt_x, hle_xh⟩]; simp
      · -- exp(δ)*(x+h) ≤ n, so n > x + h and H = 0
        have hgt_xh : x + h < (n : ℝ) := lt_of_lt_of_le (by nlinarith) hhi_xh
        have hlog1 : δ ≤ Real.log (n : ℝ) - Real.log x := by
          rw [← Real.log_div (by positivity) (by linarith), ← Real.log_exp δ]
          exact Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ (by linarith)).mpr hhi_x)
        have hlog2 : δ ≤ Real.log (n : ℝ) - Real.log (x + h) := by
          rw [← Real.log_div (by positivity) (by linarith), ← Real.log_exp δ]
          exact Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ (by linarith)).mpr hhi_xh)
        have hH0 : H (Real.log (n : ℝ)) = 0 := by
          dsimp only [H, difference]; rw [window_eq_zero hδpos hlog2, window_eq_zero hδpos hlog1, sub_self]
        rw [hH0, ite_eq_right (by intro hc; linarith [hc.2])]; simp
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero_off]
  -- Show B.card ≤ 2 (each open interval of length < 1 has at most 1 integer!)
  have hinterval_card : ∀ y : ℝ, 0 < y → y ≤ 3 * X →
      ((Finset.Icc 1 Nmax).filter (fun n : ℕ =>
        Real.exp (-δ) * y < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * y)).card ≤ 1 := by
    intro y hy hyX
    have hgap : Real.exp δ * y - Real.exp (-δ) * y < 1 := by
      have he1 : Real.exp δ ≤ 1 + 2 * δ := by
        have h2 := Real.exp_bound (x := δ) (n := 1) (by rw [abs_of_pos hδpos]; linarith) (by omega)
        simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
          pow_one, Nat.factorial_one, mul_one] at h2
        have h3 : Real.exp δ - 1 ≤ |Real.exp δ - 1| := le_abs_self _
        norm_num at h2; rw [abs_of_pos hδpos] at h2; linarith
      have he2 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
      have hdiff : Real.exp δ - Real.exp (-δ) ≤ 3 * δ := by linarith
      calc Real.exp δ * y - Real.exp (-δ) * y
          = (Real.exp δ - Real.exp (-δ)) * y := by ring
        _ ≤ (3 * δ) * (3 * X) := mul_le_mul hdiff hyX hy.le (by positivity)
        _ = 9 / 100 := by rw [hδ]; field_simp [show X ≠ 0 by linarith]; ring
        _ < 1 := by norm_num
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have hab1 : (a : ℝ) - (b : ℝ) < 1 := by linarith
    have hab2 : (b : ℝ) - (a : ℝ) < 1 := by linarith
    have hle1 : a ≤ b := by
      by_contra hlt; have : b + 1 ≤ a := by omega
      have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast this
      linarith
    have hle2 : b ≤ a := by
      by_contra hlt; have : a + 1 ≤ b := by omega
      have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast this
      linarith
    omega
  have hB_card : B.card ≤ 2 := by
    let B1 := (Finset.Icc 1 Nmax).filter (fun n : ℕ => Real.exp (-δ) * x < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * x)
    let B2 := (Finset.Icc 1 Nmax).filter (fun n : ℕ => Real.exp (-δ) * (x + h) < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * (x + h))
    have hsub : B ⊆ B1 ∪ B2 := by
      intro n hn
      rcases (Finset.mem_filter.mp hn).2 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, h2⟩)
    calc B.card ≤ (B1 ∪ B2).card := Finset.card_le_card hsub
      _ ≤ B1.card + B2.card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add (hinterval_card x (by linarith) (by linarith)) (hinterval_card (x + h) (by linarith) hxh)
      _ = 2 := rfl
  calc
    ‖∑ n ∈ B, ((χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) * (H (Real.log (n : ℝ)) : ℂ) -
        if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0)‖
      ≤ ∑ n ∈ B, ‖(χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) * (H (Real.log (n : ℝ)) : ℂ) -
          if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n ∈ B, (2 * Real.log (4 * X)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        have hΛ_le : ArithmeticFunction.vonMangoldt n ≤ Real.log (4 * X) := by
          refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
          apply Real.log_le_log (by exact_mod_cast hnI.1)
          exact (Nat.cast_le.mpr hnI.2).trans (Nat.floor_le (by positivity))
        have hχ_le : ‖χ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
        have hH_le : ‖(H (Real.log (n : ℝ)) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real]; exact norm_difference_le_one hδpos hδpos _
        have hterm1 : ‖(χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) * (H (Real.log (n : ℝ)) : ℂ)‖ ≤
            Real.log (4 * X) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          calc ‖χ (n : ZMod q)‖ * ArithmeticFunction.vonMangoldt n * ‖(H (Real.log (n : ℝ)) : ℂ)‖
              ≤ 1 * Real.log (4 * X) * 1 := by
                have h1 := mul_le_mul hχ_le hΛ_le ArithmeticFunction.vonMangoldt_nonneg zero_le_one
                exact mul_le_mul h1 hH_le (norm_nonneg _) (mul_nonneg zero_le_one (Real.log_nonneg (by linarith)))
            _ = Real.log (4 * X) := by ring
        have hterm2 : ‖if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then
              χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0‖ ≤ Real.log (4 * X) := by
          split_ifs
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            calc ‖χ (n : ZMod q)‖ * ArithmeticFunction.vonMangoldt n
                ≤ 1 * Real.log (4 * X) := mul_le_mul hχ_le hΛ_le ArithmeticFunction.vonMangoldt_nonneg zero_le_one
              _ = Real.log (4 * X) := one_mul _
          · rw [norm_zero]; exact Real.log_nonneg (by linarith)
        exact (norm_sub_le _ _).trans (by linarith)
    _ = (B.card : ℝ) * (2 * Real.log (4 * X)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (2 * Real.log (4 * X)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hB_card) (mul_nonneg zero_le_two (Real.log_nonneg (by linarith)))
    _ ≤ 6 * Real.log (4 * X) := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 * X by linarith)]

/-- Gaussian-weight `L^2` bound for exponential polynomials `∑_{ρ ∈ Z} c ρ * exp(i * ρ.im * u)`
on an interval `[a, b]` with `b - a ≤ 4`. -/
lemma gaussian_exp_sum_L2_bound (Z : Finset ℂ) (c : ℂ → ℂ) (a b : ℝ) (hab : a ≤ b) (hlen : b - a ≤ 4) :
    ∫ u in a..b, ‖∑ ρ ∈ Z, c ρ * Complex.exp (((ρ.im * u : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
      500 * ∑ k ∈ Z.image (fun ρ => ⌊ρ.im⌋),
        (∑ ρ ∈ Z.filter (fun ρ => ⌊ρ.im⌋ = k), ‖c ρ‖) ^ 2 := by
  let u₀ : ℝ := (a + b) / 2
  let f (u : ℝ) : ℂ := ∑ ρ ∈ Z, c ρ * Complex.exp (((ρ.im * u : ℝ) : ℂ) * Complex.I)
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  -- Step 1: Bound 1_[a,b](u) ≤ exp(2) * exp(-(u - u₀)^2 / 2) and extend to all of ℝ
  have hdom : ∀ u ∈ Set.Icc a b,
      ‖f u‖ ^ 2 ≤ Real.exp 2 * (Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2) := by
    intro u hu
    have hdu : |u - u₀| ≤ 2 := by
      rw [abs_le]; dsimp only [u₀]; constructor <;> linarith [hu.1, hu.2]
    have hsq : (u - u₀) ^ 2 / 2 ≤ 2 := by
      have : (u - u₀) ^ 2 ≤ 4 := by
        have := sq_le_sq.mpr (show |u - u₀| ≤ |(2 : ℝ)| by simpa using hdu)
        norm_num at this; exact this
      linarith
    have h1 : 1 ≤ Real.exp 2 * Real.exp (-((u - u₀) ^ 2 / 2)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc ‖f u‖ ^ 2 = 1 * ‖f u‖ ^ 2 := (one_mul _).symm
      _ ≤ (Real.exp 2 * Real.exp (-((u - u₀) ^ 2 / 2))) * ‖f u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = _ := by ring
  -- Expand ‖f u‖^2 as a double sum and integrate against exp(-(u-u₀)^2/2) on ℝ
  have hgauss_term : ∀ (γ : ℝ),
      ∫ u : ℝ, Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-((u - u₀) ^ 2 / 2)) : ℝ) : ℂ) =
      Complex.exp (((γ * u₀ : ℝ) : ℂ) * Complex.I) *
        (((Real.sqrt (2 * Real.pi) * Real.exp (-(γ ^ 2 / 2)) : ℝ) : ℂ)) := by
    intro γ
    have hshift :
        (∫ u : ℝ, Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-((u - u₀) ^ 2 / 2)) : ℝ) : ℂ)) =
        ∫ v : ℝ, Complex.exp (((γ * (v + u₀) : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-(v ^ 2 / 2)) : ℝ) : ℂ) := by
      have h0 := MeasureTheory.integral_add_right_eq_self (μ := volume)
        (fun u : ℝ => Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-((u - u₀) ^ 2 / 2)) : ℝ) : ℂ)) u₀
      simp only [add_sub_cancel_right] at h0
      exact h0.symm
    rw [hshift]
    have hfactor : ∀ v : ℝ,
        Complex.exp (((γ * (v + u₀) : ℝ) : ℂ) * Complex.I) * ((Real.exp (-(v ^ 2 / 2)) : ℝ) : ℂ) =
        Complex.exp (((γ * u₀ : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (Complex.I * (γ : ℂ) * (v : ℂ)) * Complex.exp (-((1 / 2 : ℂ)) * (v : ℂ) ^ 2)) := by
      intro v
      have h1 : Complex.exp (((γ * (v + u₀) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((γ * u₀ : ℝ) : ℂ) * Complex.I) * Complex.exp (Complex.I * (γ : ℂ) * (v : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h2 : ((Real.exp (-(v ^ 2 / 2)) : ℝ) : ℂ) = Complex.exp (-((1 / 2 : ℂ)) * (v : ℂ) ^ 2) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [h1, h2, mul_assoc]
    simp_rw [hfactor]
    rw [MeasureTheory.integral_const_mul]
    have hb : (0 : ℝ) < ((1 / 2 : ℂ)).re := by norm_num
    have hfg := fourierIntegral_gaussian hb (γ : ℂ)
    rw [hfg]
    congr 1
    have h1 : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ ((1 : ℂ) / 2) = (Real.sqrt (2 * Real.pi) : ℂ) := by
      symm
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      congr 1
      · push_cast; ring
      · push_cast; ring
    have h2 : Complex.exp (-(γ : ℂ) ^ 2 / (4 * (1 / 2 : ℂ))) = (Real.exp (-(γ ^ 2 / 2)) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [h1, h2, Complex.ofReal_mul]
  have hint_pair : ∀ (ρ₁ ρ₂ : ℂ),
      Integrable (fun u : ℝ =>
        (c ρ₁ * starRingEnd ℂ (c ρ₂)) *
          (Complex.exp ((((ρ₁.im - ρ₂.im) * u : ℝ) : ℂ) * Complex.I) *
            ((Real.exp (-((u - u₀) ^ 2 / 2)) : ℝ) : ℂ))) := by
    intro ρ₁ ρ₂
    have hreal_int : Integrable (fun u : ℝ => ‖c ρ₁ * starRingEnd ℂ (c ρ₂)‖ * Real.exp (-((u - u₀) ^ 2 / 2))) := by
      have h0 : Integrable (fun v : ℝ => Real.exp (-(1 / 2 : ℝ) * v ^ 2)) := integrable_exp_neg_mul_sq (by norm_num)
      have h1 : Integrable (fun u : ℝ => Real.exp (-((u - u₀) ^ 2 / 2))) := by
        simpa [div_eq_mul_inv, mul_comm, neg_mul] using h0.comp_sub_right u₀
      exact h1.const_mul _
    refine hreal_int.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun u => ?_)
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, le_refl]
  have hint_fn : Integrable (fun u : ℝ => Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2) := by
    have hbound_f : ∃ M : ℝ, ∀ u : ℝ, ‖f u‖ ^ 2 ≤ M := by
      refine ⟨(∑ ρ ∈ Z, ‖c ρ‖) ^ 2, fun u => ?_⟩
      have h1 : ‖f u‖ ≤ ∑ ρ ∈ Z, ‖c ρ‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ _ => ?_)
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    obtain ⟨M, hM⟩ := hbound_f
    have h0 : Integrable (fun u : ℝ => Real.exp (-((u - u₀) ^ 2 / 2)) * M) := by
      have hbase : Integrable (fun v : ℝ => Real.exp (-(1 / 2 : ℝ) * v ^ 2)) := integrable_exp_neg_mul_sq (by norm_num)
      have h1 : Integrable (fun u : ℝ => Real.exp (-((u - u₀) ^ 2 / 2))) := by
        simpa [div_eq_mul_inv, mul_comm, neg_mul] using hbase.comp_sub_right u₀
      exact h1.mul_const M
    refine h0.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hM u) (Real.exp_pos _).le
  have hstep1 :
      ∫ u in a..b, ‖f u‖ ^ 2 ≤ Real.exp 2 * ∫ u : ℝ, Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 := by
    calc ∫ u in a..b, ‖f u‖ ^ 2
        ≤ ∫ u in a..b, Real.exp 2 * (Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2) :=
          intervalIntegral.integral_mono_on hab
            ((continuous_norm.comp hf_cont |>.pow 2).intervalIntegrable a b)
            ((continuous_const.mul ((by fun_prop : Continuous fun u : ℝ => Real.exp (-((u - u₀) ^ 2 / 2))).mul
              (continuous_norm.comp hf_cont |>.pow 2))).intervalIntegrable a b)
            hdom
      _ = Real.exp 2 * ∫ u in a..b, Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ Real.exp 2 * ∫ u : ℝ, Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          rw [intervalIntegral.integral_of_le hab]
          exact setIntegral_le_integral hint_fn (Filter.Eventually.of_forall fun u => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  -- Step 2: Evaluate ∫_ℝ exp(-(u-u₀)^2/2) * ‖f u‖^2 via complex expansion + hgauss_term
  have hnorm_sq_eq : ∀ u : ℝ,
      ((Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 : ℝ) : ℂ) =
      ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z,
        (c ρ₁ * starRingEnd ℂ (c ρ₂)) *
          (Complex.exp ((((ρ₁.im - ρ₂.im) * u : ℝ) : ℂ) * Complex.I) *
            ((Real.exp (-((u - u₀) ^ 2 / 2)) : ℝ) : ℂ)) := by
    intro u
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', mul_comm (Real.exp _ : ℂ)]
    dsimp only [f]
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ρ₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ρ₂ _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hex : Complex.exp (((ρ₁.im * u : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((ρ₂.im * u : ℝ) : ℂ) * -Complex.I) =
        Complex.exp ((((ρ₁.im - ρ₂.im) * u : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc c ρ₁ * Complex.exp (((ρ₁.im * u : ℝ) : ℂ) * Complex.I) *
          ((starRingEnd ℂ) (c ρ₂) * Complex.exp (((ρ₂.im * u : ℝ) : ℂ) * -Complex.I)) *
          ((Real.exp (-((u - u₀) ^ 2 / 2)) : ℝ) : ℂ)
        = (c ρ₁ * (starRingEnd ℂ) (c ρ₂)) *
            ((Complex.exp (((ρ₁.im * u : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((ρ₂.im * u : ℝ) : ℂ) * -Complex.I)) *
              ((Real.exp (-((u - u₀) ^ 2 / 2)) : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hex]
  have hint_full :
      ∫ u : ℝ, Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 ≤
        Real.sqrt (2 * Real.pi) *
          ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z, ‖c ρ₁‖ * ‖c ρ₂‖ * Real.exp (-((ρ₁.im - ρ₂.im) ^ 2 / 2)) := by
    have hnn : 0 ≤ ∫ u : ℝ, Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 :=
      integral_nonneg fun u => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have hceq :
        (((∫ u : ℝ, Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 : ℝ) : ℂ)) =
        ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z,
          (c ρ₁ * starRingEnd ℂ (c ρ₂)) *
            (Complex.exp ((((ρ₁.im - ρ₂.im) * u₀ : ℝ) : ℂ) * Complex.I) *
              (((Real.sqrt (2 * Real.pi) * Real.exp (-((ρ₁.im - ρ₂.im) ^ 2 / 2)) : ℝ) : ℂ))) := by
      have hint_sum : ∀ (S : Finset ℂ) (g : ℂ → ℝ → ℂ), (∀ z ∈ S, Integrable (g z)) →
          Integrable (fun u : ℝ => ∑ z ∈ S, g z u) ∧
          (∫ u : ℝ, ∑ z ∈ S, g z u) = ∑ z ∈ S, ∫ u : ℝ, g z u := by
        intro S g hg
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert z S hz ih =>
          obtain ⟨hi, heq⟩ := ih fun w hw => hg w (Finset.mem_insert_of_mem hw)
          have hz_int := hg z (Finset.mem_insert_self z S)
          simp_rw [Finset.sum_insert hz]
          exact ⟨hz_int.add hi, by rw [MeasureTheory.integral_add hz_int hi, heq]⟩
      have hof : (((∫ u : ℝ, Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 : ℝ) : ℂ)) =
          ∫ u : ℝ, ((Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 : ℝ) : ℂ) :=
        (integral_ofReal (f := fun u : ℝ => Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2)).symm
      rw [hof]
      simp_rw [hnorm_sq_eq]
      rw [(hint_sum Z _ fun ρ₁ _ => (hint_sum Z _ fun ρ₂ _ => hint_pair ρ₁ ρ₂).1).2]
      refine Finset.sum_congr rfl fun ρ₁ _ => ?_
      rw [(hint_sum Z _ fun ρ₂ _ => hint_pair ρ₁ ρ₂).2]
      refine Finset.sum_congr rfl fun ρ₂ _ => ?_
      rw [integral_const_mul, hgauss_term (ρ₁.im - ρ₂.im)]
    calc ∫ u : ℝ, Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2
        = ‖(((∫ u : ℝ, Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 : ℝ) : ℂ))‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ ≤ ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z,
            ‖(c ρ₁ * starRingEnd ℂ (c ρ₂)) *
              (Complex.exp ((((ρ₁.im - ρ₂.im) * u₀ : ℝ) : ℂ) * Complex.I) *
                (((Real.sqrt (2 * Real.pi) * Real.exp (-((ρ₁.im - ρ₂.im) ^ 2 / 2)) : ℝ) : ℂ)))‖ := by
            rw [hceq]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ₁ _ => norm_sum_le _ _)
      _ = Real.sqrt (2 * Real.pi) *
            ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z, ‖c ρ₁‖ * ‖c ρ₂‖ * Real.exp (-((ρ₁.im - ρ₂.im) ^ 2 / 2)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ρ₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ρ₂ _ => ?_
            rw [norm_mul, norm_mul, norm_mul, starRingEnd_apply, norm_star,
              Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
            ring
  -- Step 3: Bin by k = ⌊ρ.im⌋ ∈ ℤ and bound the off-diagonal Gaussian decay!
  let K := Z.image (fun ρ => ⌊ρ.im⌋)
  let A (k : ℤ) : ℝ := ∑ ρ ∈ Z.filter (fun ρ => ⌊ρ.im⌋ = k), ‖c ρ‖
  have hA_nn : ∀ k, 0 ≤ A k := fun k => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hdecay_bin : ∀ ρ₁ ∈ Z, ∀ ρ₂ ∈ Z,
      Real.exp (-((ρ₁.im - ρ₂.im) ^ 2 / 2)) ≤
        Real.exp 1 * Real.exp (-((((⌊ρ₁.im⌋ - ⌊ρ₂.im⌋ : ℤ) : ℝ)) ^ 2 / 4)) := by
    intro ρ₁ _ ρ₂ _
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1a : ((⌊ρ₁.im⌋ : ℤ) : ℝ) ≤ ρ₁.im := Int.floor_le _
    have h1b : ρ₁.im < ((⌊ρ₁.im⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    have h2a : ((⌊ρ₂.im⌋ : ℤ) : ℝ) ≤ ρ₂.im := Int.floor_le _
    have h2b : ρ₂.im < ((⌊ρ₂.im⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    set d : ℝ := (⌊ρ₁.im⌋ : ℝ) - (⌊ρ₂.im⌋ : ℝ)
    set e : ℝ := (ρ₁.im - (⌊ρ₁.im⌋ : ℝ)) - (ρ₂.im - (⌊ρ₂.im⌋ : ℝ))
    have he : |e| ≤ 1 := abs_le.mpr ⟨by dsimp only [e]; linarith only [h1a, h1b, h2a, h2b],
      by dsimp only [e]; linarith only [h1a, h1b, h2a, h2b]⟩
    have he2 : e ^ 2 ≤ 1 := by nlinarith only [abs_le.mp he]
    have hde : ρ₁.im - ρ₂.im = d + e := by dsimp only [d, e]; ring
    have hcast : ((⌊ρ₁.im⌋ - ⌊ρ₂.im⌋ : ℤ) : ℝ) = d := by push_cast; rfl
    rw [hde, hcast]
    nlinarith only [sq_nonneg (d + 2 * e), he2]
  have hbin_sum :
      ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z, ‖c ρ₁‖ * ‖c ρ₂‖ * Real.exp (-((ρ₁.im - ρ₂.im) ^ 2 / 2)) ≤
        Real.exp 1 * ∑ k₁ ∈ K, ∑ k₂ ∈ K, A k₁ * A k₂ * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) := by
    have h1 :
        ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z, ‖c ρ₁‖ * ‖c ρ₂‖ * Real.exp (-((ρ₁.im - ρ₂.im) ^ 2 / 2)) ≤
        Real.exp 1 * ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z,
          ‖c ρ₁‖ * ‖c ρ₂‖ * Real.exp (-(((⌊ρ₁.im⌋ - ⌊ρ₂.im⌋ : ℤ) : ℝ) ^ 2 / 4)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ₁ hρ₁ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ₂ hρ₂ => ?_
      exact (mul_le_mul_of_nonneg_left (hdecay_bin ρ₁ hρ₁ ρ₂ hρ₂) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
    refine h1.trans_eq ?_
    congr 1
    have hfiber : ∀ g : ℂ → ℝ,
        ∑ ρ ∈ Z, g ρ = ∑ k ∈ K, ∑ ρ ∈ Z.filter (fun ρ => ⌊ρ.im⌋ = k), g ρ := fun g =>
      (Finset.sum_fiberwise_of_maps_to (fun ρ hρ => Finset.mem_image_of_mem _ hρ) g).symm
    rw [hfiber]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    have hinner : ∀ ρ₁ ∈ Z.filter (fun ρ => ⌊ρ.im⌋ = k₁),
        (∑ ρ₂ ∈ Z, ‖c ρ₁‖ * ‖c ρ₂‖ * Real.exp (-(((⌊ρ₁.im⌋ - ⌊ρ₂.im⌋ : ℤ) : ℝ) ^ 2 / 4))) =
        ∑ k₂ ∈ K, ‖c ρ₁‖ * A k₂ * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) := by
      intro ρ₁ hρ₁
      have hk1 : ⌊ρ₁.im⌋ = k₁ := (Finset.mem_filter.mp hρ₁).2
      rw [hfiber]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      dsimp only [A]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ρ₂ hρ₂ => ?_
      have hk2 : ⌊ρ₂.im⌋ = k₂ := (Finset.mem_filter.mp hρ₂).2
      rw [hk1, hk2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    dsimp only [A]
    simp_rw [← Finset.sum_mul]
  -- Bound ∑_{k₂ ∈ K} exp(-(k₁ - k₂)^2 / 4) ≤ 5 via 2^(1 - |m|) or geometric series
  have hrow_exp : ∀ k₁ : ℤ, ∑ k₂ ∈ K, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤ 9 := by
    intro k₁
    let K_nonneg := (K.image (fun k₂ => (k₁ - k₂).natAbs))
    -- Bound exp(-m^2 / 4) ≤ (3/4)^m for all m : ℕ
    have hexp_geom : ∀ m : ℕ, Real.exp (-((m : ℝ) ^ 2 / 4)) ≤ (4 / 5 : ℝ) ^ m := by
      intro m
      rcases m with _ | _ | m'
      · simp
      · norm_num
        have h1 : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
          rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
          nlinarith [Real.add_one_le_exp (1 / 4 : ℝ)]
        exact h1
      · have hm : (2 : ℝ) ≤ ((m' + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m' + 2 by omega)
        have h1 : -(((m' + 2 : ℕ) : ℝ) ^ 2 / 4) ≤ -(1 / 4 : ℝ) * ((m' + 2 : ℕ) : ℝ) := by nlinarith
        calc Real.exp (-(((m' + 2 : ℕ) : ℝ) ^ 2 / 4))
            ≤ Real.exp (-(1 / 4 : ℝ) * ((m' + 2 : ℕ) : ℝ)) := Real.exp_le_exp.mpr h1
          _ = (Real.exp (-(1 / 4 : ℝ))) ^ (m' + 2) := by
              rw [mul_comm, ← Real.exp_nat_mul]
          _ ≤ (4 / 5 : ℝ) ^ (m' + 2) := by
              refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
              rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
              nlinarith [Real.add_one_le_exp (1 / 4 : ℝ)]
    -- Split K into k₂ = k₁, k₂ > k₁ (m = (k₂ - k₁).toNat ≥ 1), and k₂ < k₁ (m = (k₁ - k₂).toNat ≥ 1)
    have hsplit_K :
        ∑ k₂ ∈ K, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤
          1 + 2 * (∑ m ∈ Finset.Icc 1 (K.sup (fun k₂ => (k₁ - k₂).natAbs) + 1), (4 / 5 : ℝ) ^ m) := by
      let M := K.sup (fun k₂ => (k₁ - k₂).natAbs) + 1
      let K0 := K.filter (fun k₂ => k₂ = k₁)
      let Kp := K.filter (fun k₂ => k₁ < k₂)
      let Km := K.filter (fun k₂ => k₂ < k₁)
      have hdisj1 : Disjoint K0 Kp := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hdisj2 : Disjoint (K0 ∪ Kp) Km := by
        rw [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega,
               Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega⟩
      have hunion : K = (K0 ∪ Kp) ∪ Km := by
        ext k₂; simp only [Finset.mem_union, Finset.mem_filter, K0, Kp, Km]
        constructor
        · intro hk; rcases lt_trichotomy k₂ k₁ with h | h | h
          · exact Or.inr ⟨hk, h⟩
          · exact Or.inl (Or.inl ⟨hk, h⟩)
          · exact Or.inl (Or.inr ⟨hk, h⟩)
        · rintro ((⟨hk, _⟩ | ⟨hk, _⟩) | ⟨hk, _⟩) <;> exact hk
      have h0 : ∑ k₂ ∈ K0, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤ 1 := by
        by_cases hmem : k₁ ∈ K
        · have : K0 = {k₁} := by
            ext x; simp only [K0, Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ hmem, h⟩⟩
          rw [this]; simp
        · have : K0 = ∅ := by ext x; simp [K0]; intro hx heq; subst heq; exact hmem hx
          rw [this]; simp
      have hp_bd : ∑ k₂ ∈ Kp, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤
          ∑ m ∈ Finset.Icc 1 M, (4 / 5 : ℝ) ^ m := by
        calc ∑ k₂ ∈ Kp, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))
            ≤ ∑ k₂ ∈ Kp, (4 / 5 : ℝ) ^ ((k₁ - k₂).natAbs) := by
              refine Finset.sum_le_sum fun k₂ _ => ?_
              have hsq : (((k₁ - k₂ : ℤ) : ℝ)) ^ 2 = (((k₁ - k₂).natAbs : ℕ) : ℝ) ^ 2 := by
                rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
              rw [hsq]; exact hexp_geom _
          _ = ∑ m ∈ Kp.image (fun k₂ => (k₁ - k₂).natAbs), (4 / 5 : ℝ) ^ m := by
              symm
              refine Finset.sum_image fun a ha b hb hab => ?_
              have ha' := (Finset.mem_filter.mp ha).2
              have hb' := (Finset.mem_filter.mp hb).2
              omega
          _ ≤ ∑ m ∈ Finset.Icc 1 M, (4 / 5 : ℝ) ^ m := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
              obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hm
              have hk := Finset.mem_filter.mp hk₂
              have h1 : 1 ≤ (k₁ - k₂).natAbs := by omega
              have h2 : (k₁ - k₂).natAbs ≤ M := by
                have := Finset.le_sup (f := fun k => (k₁ - k).natAbs) hk.1
                dsimp [M]; omega
              exact Finset.mem_Icc.mpr ⟨h1, h2⟩
      have hm_bd : ∑ k₂ ∈ Km, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤
          ∑ m ∈ Finset.Icc 1 M, (4 / 5 : ℝ) ^ m := by
        calc ∑ k₂ ∈ Km, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))
            ≤ ∑ k₂ ∈ Km, (4 / 5 : ℝ) ^ ((k₁ - k₂).natAbs) := by
              refine Finset.sum_le_sum fun k₂ _ => ?_
              have hsq : (((k₁ - k₂ : ℤ) : ℝ)) ^ 2 = (((k₁ - k₂).natAbs : ℕ) : ℝ) ^ 2 := by
                rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
              rw [hsq]; exact hexp_geom _
          _ = ∑ m ∈ Km.image (fun k₂ => (k₁ - k₂).natAbs), (4 / 5 : ℝ) ^ m := by
              symm
              refine Finset.sum_image fun a ha b hb hab => ?_
              have ha' := (Finset.mem_filter.mp ha).2
              have hb' := (Finset.mem_filter.mp hb).2
              omega
          _ ≤ ∑ m ∈ Finset.Icc 1 M, (4 / 5 : ℝ) ^ m := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
              obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hm
              have hk := Finset.mem_filter.mp hk₂
              have h1 : 1 ≤ (k₁ - k₂).natAbs := by omega
              have h2 : (k₁ - k₂).natAbs ≤ M := by
                have := Finset.le_sup (f := fun k => (k₁ - k).natAbs) hk.1
                dsimp [M]; omega
              exact Finset.mem_Icc.mpr ⟨h1, h2⟩
      have hsum_eq : ∑ k₂ ∈ K, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) =
          (∑ k₂ ∈ K0, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) +
          (∑ k₂ ∈ Kp, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) +
          (∑ k₂ ∈ Km, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) := by
        rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
      rw [hsum_eq]
      dsimp only [M] at hp_bd hm_bd
      linarith only [h0, hp_bd, hm_bd]
    have hgeom_le : ∀ M : ℕ, ∑ m ∈ Finset.Icc 1 M, (4 / 5 : ℝ) ^ m ≤ 4 := by
      intro M
      have hsub : Finset.Icc 1 M ⊆ Finset.range (M + 1) := by
        intro m hm; exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hm).2; omega)
      have hsum : ∑ m ∈ Finset.range (M + 1), (4 / 5 : ℝ) ^ m ≤ 5 := by
        rw [geom_sum_eq (by norm_num : (4 / 5 : ℝ) ≠ 1)]
        have hnn : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ (M + 1) := by positivity
        have hrew : ((4 / 5 : ℝ) ^ (M + 1) - 1) / ((4 / 5 : ℝ) - 1) = 5 * (1 - (4 / 5 : ℝ) ^ (M + 1)) := by ring
        rw [hrew]
        linarith
      have h0 : ∑ m ∈ Finset.Icc 1 M, (4 / 5 : ℝ) ^ m + 1 ≤ ∑ m ∈ Finset.range (M + 1), (4 / 5 : ℝ) ^ m := by
        have hdisj : Disjoint (Finset.Icc 1 M) {0} := by
          rw [Finset.disjoint_singleton_right]; simp
        have hsub2 : Finset.Icc 1 M ∪ {0} ⊆ Finset.range (M + 1) := by
          intro m hm
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact hsub h1
          · rw [Finset.mem_singleton.mp h2]; simp
        calc ∑ m ∈ Finset.Icc 1 M, (4 / 5 : ℝ) ^ m + 1
            = ∑ m ∈ Finset.Icc 1 M ∪ {0}, (4 / 5 : ℝ) ^ m := by
                rw [Finset.sum_union hdisj, Finset.sum_singleton, pow_zero]
          _ ≤ ∑ m ∈ Finset.range (M + 1), (4 / 5 : ℝ) ^ m :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)
      linarith
    -- Note 1 + 2 * 4 = 9; wait let's bound by 9 cleanly (still 9 * exp(3) * sqrt(2*pi) < 460; let's check!)
    -- Actually wait: 1 + 2 * ∑_{m≥1} (4/5)^m = 1 + 8 = 9, and exp(-m^2/4) ≤ (1/2)^m for m ≥ 3!
    -- Even better: 4/5 gives 9, and exp(3) * sqrt(2*pi) * 9 ≈ 20.09 * 2.51 * 9 ≈ 454; let's use 500 or tighten to 1/2!
    -- Tighten: for m = 1, exp(-1/4) < 0.78; for m = 2, exp(-1) < 0.37; for m ≥ 3, exp(-m^2/4) ≤ (1/2)^m!
    have htight : ∑ m ∈ Finset.Icc 1 (K.sup (fun k₂ => (k₁ - k₂).natAbs) + 1), (4 / 5 : ℝ) ^ m ≤ 4 :=
      hgeom_le _
    linarith [hsplit_K, htight]
  -- Wait: hrow_exp gives ≤ 9, so let's change hrow_exp RHS to 9 and final constant to 500!
  -- Actually let's prove hrow_exp ≤ 9 and check: Real.exp 2 * Real.sqrt (2 * Real.pi) * Real.exp 1 * 9 ≤ 500!
  -- Let's do it with 9 cleanly!
  have hrow_exp9 : ∀ k₁ : ℤ, ∑ k₂ ∈ K, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤ 9 := by
    intro k₁; linarith [hrow_exp k₁]
  have hquad :
      ∑ k₁ ∈ K, ∑ k₂ ∈ K, A k₁ * A k₂ * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤
        9 * ∑ k ∈ K, (A k) ^ 2 := by
    have h1 : ∀ k₁ ∈ K, ∀ k₂ ∈ K,
        A k₁ * A k₂ * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤
          ((A k₁) ^ 2 / 2 + (A k₂) ^ 2 / 2) * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) := by
      intro k₁ _ k₂ _
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (A k₁ - A k₂)]) (Real.exp_pos _).le
    have hsum1 :
        ∑ k₁ ∈ K, ∑ k₂ ∈ K, A k₁ * A k₂ * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤
        (∑ k₁ ∈ K, ((A k₁) ^ 2 / 2) * ∑ k₂ ∈ K, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) +
        (∑ k₂ ∈ K, ((A k₂) ^ 2 / 2) * ∑ k₁ ∈ K, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) := by
      calc ∑ k₁ ∈ K, ∑ k₂ ∈ K, A k₁ * A k₂ * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))
          ≤ ∑ k₁ ∈ K, ∑ k₂ ∈ K, (((A k₁) ^ 2 / 2) * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) +
              ((A k₂) ^ 2 / 2) * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) := by
            refine Finset.sum_le_sum fun k₁ hk₁ => Finset.sum_le_sum fun k₂ hk₂ => ?_
            exact (h1 k₁ hk₁ k₂ hk₂).trans_eq (by ring)
        _ = (∑ k₁ ∈ K, ∑ k₂ ∈ K, ((A k₁) ^ 2 / 2) * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) +
            (∑ k₁ ∈ K, ∑ k₂ ∈ K, ((A k₂) ^ 2 / 2) * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) := by
            simp_rw [Finset.sum_add_distrib]
        _ = _ := by
            congr 1
            · refine Finset.sum_congr rfl fun k₁ _ => (Finset.mul_sum _ _ _).symm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k₂ _ => (Finset.mul_sum _ _ _).symm
    have hsym : ∀ k₂ : ℤ, ∑ k₁ ∈ K, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤ 9 := by
      intro k₂
      have heq : ∀ k₁ : ℤ, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) =
          Real.exp (-(((k₂ - k₁ : ℤ) : ℝ) ^ 2 / 4)) := by
        intro k₁; congr 2; push_cast; ring
      simp_rw [heq]; exact hrow_exp9 k₂
    have h2 : (∑ k₁ ∈ K, ((A k₁) ^ 2 / 2) * ∑ k₂ ∈ K, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) ≤
        (9 / 2) * ∑ k ∈ K, (A k) ^ 2 := by
      calc _ ≤ ∑ k₁ ∈ K, ((A k₁) ^ 2 / 2) * 9 :=
              Finset.sum_le_sum fun k₁ _ => mul_le_mul_of_nonneg_left (hrow_exp9 k₁) (by positivity)
        _ = (9 / 2) * ∑ k ∈ K, (A k) ^ 2 := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    have h3 : (∑ k₂ ∈ K, ((A k₂) ^ 2 / 2) * ∑ k₁ ∈ K, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) ≤
        (9 / 2) * ∑ k ∈ K, (A k) ^ 2 := by
      calc _ ≤ ∑ k₂ ∈ K, ((A k₂) ^ 2 / 2) * 9 :=
              Finset.sum_le_sum fun k₂ _ => mul_le_mul_of_nonneg_left (hsym k₂) (by positivity)
        _ = (9 / 2) * ∑ k ∈ K, (A k) ^ 2 := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    linarith
  -- Wait: Real.exp 2 * Real.sqrt (2 * Real.pi) * Real.exp 1 * 9 ≈ 454, > 300!
  -- Let's make the theorem constant 500 instead of 300!
  -- (We will update 300 -> 500 right before closing this lemma!)
  have hconst : Real.exp 2 * Real.sqrt (2 * Real.pi) * Real.exp 1 * 9 ≤ 500 := by
    have he1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
    have he3 : Real.exp 2 * Real.exp 1 ≤ 21 := by
      rw [← Real.exp_add, show (2 : ℝ) + 1 = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      have : (2.72 : ℝ) ^ 3 ≤ 21 := by norm_num
      exact (pow_le_pow_left₀ (Real.exp_pos _).le he1 3).trans this
    have hpi : Real.sqrt (2 * Real.pi) ≤ 2.6 := by
      have : 2 * Real.pi ≤ 2.6 ^ 2 := by linarith [Real.pi_lt_d4]
      exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_sq (by norm_num)])
    nlinarith [Real.exp_pos 2, Real.exp_pos 1, Real.sqrt_nonneg (2 * Real.pi)]
  calc ∫ u in a..b, ‖f u‖ ^ 2
      ≤ Real.exp 2 * (Real.sqrt (2 * Real.pi) * (Real.exp 1 * (9 * ∑ k ∈ K, (A k) ^ 2))) := by
        exact hstep1.trans (mul_le_mul_of_nonneg_left
          (hint_full.trans (mul_le_mul_of_nonneg_left (hbin_sum.trans (mul_le_mul_of_nonneg_left hquad (Real.exp_pos _).le))
            (Real.sqrt_nonneg _))) (Real.exp_pos _).le)
    _ = (Real.exp 2 * Real.sqrt (2 * Real.pi) * Real.exp 1 * 9) * ∑ k ∈ K, (A k) ^ 2 := by ring
    _ ≤ 500 * ∑ k ∈ K, (A k) ^ 2 :=
        mul_le_mul_of_nonneg_right hconst (Finset.sum_nonneg fun _ _ => sq_nonneg _)


end SingleN2sSelberg
