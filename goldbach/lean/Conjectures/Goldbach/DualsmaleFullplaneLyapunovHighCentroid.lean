import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

namespace HighCentroid

private theorem varianceBound {n : ℕ} (x : Fin n → ℝ) {R M : ℝ}
    (hmean : ∑ j, x j = (n : ℝ) * R)
    (hlo : ∀ j, -1 ≤ x j) (hhi : ∀ j, x j ≤ M) :
    ∑ j, (x j - R)^2 ≤ (n : ℝ) * (1 + R) * (M - R) := by
  have hzero : ∑ j, (x j - R) = 0 := by
    rw [Finset.sum_sub_distrib, hmean]
    simp
  calc
    ∑ j, (x j - R)^2 ≤
        ∑ j, ((M - R - (1 + R)) * (x j - R) + (1 + R) * (M - R)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hp := mul_nonneg (show 0 ≤ x j + 1 by linarith [hlo j])
        (sub_nonneg.mpr (hhi j))
      nlinarith
    _ = (n : ℝ) * (1 + R) * (M - R) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hzero]
      simp
      ring

private theorem firstPart (n : ℕ) (w : Fin n → ℂ) (k₀ : Fin n)
    (hn : 6 ≤ n) (hw : ∀ j, ‖w j‖ ≤ 1) (hex : ∃ j, ‖w j‖ = 1)
    (_him : (∑ j : Fin n, w j).im = 0)
    (hRpos : (0 : ℝ) < ((∑ j : Fin n, w j) / (n : ℂ)).re)
    (hRlt : ((∑ j : Fin n, w j) / (n : ℂ)).re < 1)
    (hmax : ∀ j : Fin n, (w j).re ≤ (w k₀).re) :
    let R : ℝ := ((∑ j : Fin n, w j) / (n : ℂ)).re
    let ρ₀ : ℝ := ‖w k₀‖
    let A : ℝ := (ρ₀ - R) / R
    let σx2 : ℝ := ∑ j : Fin n, ((w j).re - R) ^ 2
    let σy2 : ℝ := ∑ j : Fin n, (w j).im ^ 2
    let B : ℝ := σy2 / (ρ₀ ^ 2 * (n : ℝ) * ((n : ℝ) - 1))
    0 ≤ A ∧ 0 ≤ B ∧ 0 < A + B ∧
      σx2 / ρ₀ ^ 2 ≤ (2 * (1 + R) / R) * (n : ℝ) * A := by
  intro R ρ₀ A σx2 σy2 B
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnsub : (0 : ℝ) < (n : ℝ) - 1 := by
    have h : (6 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hR : 0 < R := hRpos
  have hmean : ∑ j : Fin n, (w j).re = (n : ℝ) * R := by
    change ∑ j : Fin n, (w j).re = (n : ℝ) * ((∑ j : Fin n, w j) / (n : ℂ)).re
    rw [Complex.div_natCast_re, Complex.re_sum, mul_div_cancel₀ _ hnpos.ne']
  have hRmax : R ≤ (w k₀).re := by
    apply le_of_mul_le_mul_left _ hnpos
    rw [← hmean]
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun j _ => hmax j)
  have hRrho : R ≤ ρ₀ := hRmax.trans (Complex.re_le_norm _)
  have hrho : 0 < ρ₀ := hR.trans_le hRrho
  have hA : 0 ≤ A := div_nonneg (sub_nonneg.mpr hRrho) hR.le
  have hy : 0 ≤ σy2 := Finset.sum_nonneg fun j _ => sq_nonneg (w j).im
  have hden : 0 < ρ₀ ^ 2 * (n : ℝ) * ((n : ℝ) - 1) := by positivity
  have hB : 0 ≤ B := div_nonneg hy hden.le
  refine ⟨hA, hB, ?_, ?_⟩
  · by_contra! hpos
    have hA0 : A = 0 := by linarith
    have hB0 : B = 0 := by linarith
    have hρeq : ρ₀ = R := by
      change (ρ₀ - R) / R = 0 at hA0
      rw [div_eq_iff hR.ne', zero_mul, sub_eq_zero] at hA0
      exact hA0
    have hy0 : σy2 = 0 := by
      change σy2 / _ = 0 at hB0
      exact (div_eq_iff hden.ne').mp hB0 |>.trans (zero_mul _)
    have him0 (j : Fin n) : (w j).im = 0 := by
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => sq_nonneg (w k).im)).mp hy0 j (Finset.mem_univ _)
      nlinarith
    have hxle (j : Fin n) : (w j).re ≤ R :=
      (hmax j).trans ((Complex.re_le_norm (w k₀)).trans_eq hρeq)
    have hsum : ∑ j : Fin n, (R - (w j).re) = 0 := by
      rw [Finset.sum_sub_distrib, hmean]
      simp
    obtain ⟨j, hj⟩ := hex
    have hx : (w j).re = R := by
      have hdiff := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => sub_nonneg.mpr (hxle k))).mp hsum j (Finset.mem_univ _)
      linarith
    have hwj : w j = (R : ℂ) := Complex.ext (by simpa using hx) (by simpa using him0 j)
    rw [hwj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] at hj
    exact (ne_of_lt hRlt) hj
  · have hxlo (j : Fin n) : -1 ≤ (w j).re :=
      (abs_le.mp ((Complex.abs_re_le_norm _).trans (hw j))).1
    have hxhi (j : Fin n) : (w j).re ≤ ρ₀ := (hmax j).trans (Complex.re_le_norm _)
    have hv : σx2 ≤ (n : ℝ) * (1 + R) * (ρ₀ - R) :=
      varianceBound (fun j => (w j).re) hmean hxlo hxhi
    have hv0 : 0 ≤ σx2 := Finset.sum_nonneg fun j _ => sq_nonneg ((w j).re - R)
    have hRsq : 0 < R ^ 2 := by positivity
    have hrhosq : R ^ 2 ≤ ρ₀ ^ 2 := by gcongr
    calc
      σx2 / ρ₀ ^ 2 ≤ σx2 / R ^ 2 := div_le_div_of_nonneg_left hv0 hRsq hrhosq
      _ ≤ ((n : ℝ) * (1 + R) * (ρ₀ - R)) / R ^ 2 := div_le_div_of_nonneg_right hv hRsq.le
      _ = ((1 + R) / R) * (n : ℝ) * A := by
        dsimp only [A]
        field_simp
      _ ≤ (2 * (1 + R) / R) * (n : ℝ) * A := by
        gcongr
        linarith

private theorem complexMeanEq {n : ℕ} (w : Fin n → ℂ) (hn : 0 < n)
    (him : (∑ j, w j).im = 0) :
    (∑ j, w j) = (n : ℂ) * (((∑ j, w j) / (n : ℂ)).re : ℂ) := by
  apply Complex.ext
  · rw [Complex.div_natCast_re, Complex.mul_re]
    simp [mul_div_cancel₀, (show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne')]
  · rw [him, Complex.mul_im]
    simp

private theorem normalizedCoordinates (z : ℂ) {R : ℝ} (hR : 0 < R) :
    ((z / (R : ℂ) - 1).re = (z.re - R) / R) ∧
      ((z / (R : ℂ) - 1).im = z.im / R) := by
  constructor
  · rw [Complex.sub_re, Complex.div_ofReal_re, Complex.one_re, sub_div, div_self hR.ne']
  · simp

private theorem normalizedMoments {n : ℕ} (w : Fin n → ℂ) (R : ℝ)
    (hR : 0 < R) (hmean : (∑ j, w j) = (n : ℂ) * (R : ℂ)) :
    let a : Fin n → ℂ := fun j => w j / (R : ℂ) - 1
    (∑ j, a j) = 0 ∧
      R ^ 2 * (∑ j, ‖a j‖ ^ 2) = (∑ j, ‖w j‖ ^ 2) - (n : ℝ) * R ^ 2 ∧
      (∑ j, (a j).re ^ 2) = (∑ j, ((w j).re - R) ^ 2) / R ^ 2 ∧
      (∑ j, (a j).im ^ 2) = (∑ j, (w j).im ^ 2) / R ^ 2 := by
  intro a
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have ha (j : Fin n) : a j = (w j - (R : ℂ)) / (R : ℂ) := by
    dsimp only [a]
    rw [sub_div, div_self hRC]
  have hre : ∑ j, (w j).re = (n : ℝ) * R := by
    simpa [Complex.re_sum, Complex.mul_re] using congrArg Complex.re hmean
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [a, Finset.sum_sub_distrib, ← Finset.sum_div, hmean,
      mul_div_cancel_right₀ _ hRC, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sub_self]
  · calc
      R ^ 2 * (∑ j, ‖a j‖ ^ 2) = ∑ j, ‖w j - (R : ℂ)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ha, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_pow]
        field_simp
      _ = ∑ j, (‖w j‖ ^ 2 + R ^ 2 - (2 * R) * (w j).re) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
        simp [Complex.mul_re]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hre]
        simp
        ring
  · simp only [a, fun j => (normalizedCoordinates (w j) hR).1, div_pow, Finset.sum_div]
  · simp only [a, fun j => (normalizedCoordinates (w j) hR).2, div_pow, Finset.sum_div]

private theorem sumSquareRe {n : ℕ} (a : Fin n → ℂ) :
    (∑ j, a j ^ 2).re = (∑ j, (a j).re ^ 2) - (∑ j, (a j).im ^ 2) := by
  simp [Complex.re_sum, pow_two, Complex.mul_re, Finset.sum_sub_distrib]

private theorem sumNormSqParts {n : ℕ} (a : Fin n → ℂ) :
    (∑ j, ‖a j‖ ^ 2) = (∑ j, (a j).re ^ 2) + (∑ j, (a j).im ^ 2) := by
  simp_rw [Complex.sq_norm, Complex.normSq_apply, Finset.sum_add_distrib, pow_two]

private theorem normalizedEstimates (n : ℕ) (w : Fin n → ℂ) (k₀ : Fin n)
    (hn : 6 ≤ n) (hw : ∀ j, ‖w j‖ ≤ 1) (hex : ∃ j, ‖w j‖ = 1)
    (him : (∑ j, w j).im = 0)
    (hmax : ∀ j, (w j).re ≤ (w k₀).re)
    (hRmin : (9 : ℝ) / 10 ≤ ((∑ j, w j) / (n : ℂ)).re)
    (hRlt : ((∑ j, w j) / (n : ℂ)).re < 1) :
    let R : ℝ := ((∑ j, w j) / (n : ℂ)).re
    let A : ℝ := (‖w k₀‖ - R) / R
    let a : Fin n → ℂ := fun j => w j / (R : ℂ) - 1
    let V : ℝ := ∑ j, ‖a j‖ ^ 2
    let X : ℝ := ∑ j, (a j).re ^ 2
    let Y : ℝ := ∑ j, (a j).im ^ 2
    (∑ j, a j) = 0 ∧ V ≤ (n : ℝ) * (1 - R ^ 2) / R ^ 2 ∧
      X ≤ 3 * (n : ℝ) * A ∧ 0 ≤ A ∧ 0 < A + Y := by
  intro R A a V X Y
  have hRlo : (9 : ℝ) / 10 ≤ R := hRmin
  have hR : 0 < R := by linarith
  have hR2 : 0 < R ^ 2 := by positivity
  have hmean : (∑ j, w j) = (n : ℂ) * (R : ℂ) := complexMeanEq w (by omega) him
  have hxmean : ∑ j, (w j).re = (n : ℝ) * R := by
    simpa [Complex.re_sum, Complex.mul_re] using congrArg Complex.re hmean
  obtain ⟨hs, hV, hX, hY⟩ := normalizedMoments w R hR hmean
  obtain ⟨hA, _, hAB, _⟩ := firstPart n w k₀ hn hw hex him hR hRlt hmax
  refine ⟨hs, ?_, ?_, hA, ?_⟩
  · apply (le_div_iff₀ hR2).mpr
    rw [mul_comm V, hV]
    have hnrm : ∑ j, ‖w j‖ ^ 2 ≤ (n : ℝ) := by
      calc
        ∑ j, ‖w j‖ ^ 2 ≤ ∑ _j : Fin n, (1 : ℝ) ^ 2 := by
          exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hw j) _
        _ = _ := by simp
    linarith
  · have hxlo (j : Fin n) : -1 ≤ (w j).re :=
      (abs_le.mp ((Complex.abs_re_le_norm _).trans (hw j))).1
    have hxhi (j : Fin n) : (w j).re ≤ ‖w k₀‖ := (hmax j).trans (Complex.re_le_norm _)
    calc
      X = (∑ j, ((w j).re - R) ^ 2) / R ^ 2 := hX
      _ ≤ ((n : ℝ) * (1 + R) * (‖w k₀‖ - R)) / R ^ 2 :=
        div_le_div_of_nonneg_right (varianceBound (fun j => (w j).re) hxmean hxlo hxhi) hR2.le
      _ = ((1 + R) / R) * (n : ℝ) * A := by
        dsimp only [A]
        field_simp
      _ ≤ 3 * (n : ℝ) * A := by
        gcongr
        exact (div_le_iff₀ hR).mpr (by linarith)
  · by_contra! hnpos
    have hY0 : 0 ≤ Y := Finset.sum_nonneg fun j _ => sq_nonneg (a j).im
    have hAz : A = 0 := by linarith
    have hYz : Y = 0 := by linarith
    have him0 : (∑ j, (w j).im ^ 2) = 0 := by
      have hz : (∑ j, (w j).im ^ 2) / R ^ 2 = 0 := hY.symm.trans hYz
      exact ((div_eq_iff hR2.ne').mp hz).trans (zero_mul _)
    change 0 < A + ((∑ j, (w j).im ^ 2) / _) at hAB
    simp [hAz, him0] at hAB

end HighCentroid

namespace HighCentroid

private theorem normProdLePow {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (z : ι → ℂ)
    {c : ℝ} (hc : 0 ≤ c) (hle : ∑ j ∈ s, ‖z j‖ ^ 2 ≤ (s.card : ℝ) * c ^ 2) :
    ‖∏ j ∈ s, z j‖ ≤ c ^ s.card := by
  have hspos : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hgm := Real.geom_mean_le_arith_mean s (fun _ => (1 : ℝ)) (fun j => ‖z j‖ ^ 2)
    (fun _ _ => zero_le_one) (by simpa using hspos) (fun _ _ => sq_nonneg _)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hgm
  have h' : (∑ j ∈ s, ‖z j‖ ^ 2) / (s.card : ℝ) ≤ c ^ 2 :=
    (div_le_iff₀ hspos).mpr ((mul_comm (s.card : ℝ) (c ^ 2)) ▸ hle)
  have h := hgm.trans h'
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg
    (fun j _ => sq_nonneg ‖z j‖)) _) h s.card
  rw [Real.rpow_inv_natCast_pow (Finset.prod_nonneg (fun j _ => sq_nonneg ‖z j‖))
    hs.card_pos.ne', Finset.prod_pow, ← norm_prod, ← pow_mul, Nat.mul_comm, pow_mul] at hpow
  exact (sq_le_sq₀ (norm_nonneg _) (pow_nonneg hc _)).mp hpow

private theorem centeredNormSqSum {n : ℕ} (a : Fin n → ℂ) (q : ℂ)
    (ha : ∑ j, a j = 0) :
    ∑ j, ‖(1 : ℂ) - q * (1 + a j)‖ ^ 2 =
      (n : ℝ) * ‖(1 : ℂ) - q‖ ^ 2 + ‖q‖ ^ 2 * ∑ j, ‖a j‖ ^ 2 := by
  calc
    ∑ j, ‖(1 : ℂ) - q * (1 + a j)‖ ^ 2 =
        ∑ j, (‖(1 : ℂ) - q‖ ^ 2 + ‖q‖ ^ 2 * ‖a j‖ ^ 2 -
          2 * (((1 : ℂ) - q) * star (q * a j)).re) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (1 : ℂ) - q * (1 + a j) = (1 - q) - q * a j by ring,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_mul, mul_pow]
      rfl
    _ = _ := by
      have hstar : ∑ j, star (q * a j) = 0 := by
        change ∑ j, (starRingEnd ℂ) (q * a j) = 0
        rw [← map_sum, ← Finset.mul_sum, ha, mul_zero, map_zero]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum, hstar]
      simp

private theorem highCoefficientBound {n k : ℕ} (a : Fin n → ℂ)
    (hk₂ : 2 ≤ k) (hkn : k ≤ n) (hhalf : n / 2 < k)
    (hV : ∑ j, ‖a j‖ ^ 2 ≤ (n : ℝ) / 5) :
    ‖∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ j ∈ S, a j‖ /
      (n.choose k : ℝ) ≤
      (2 * (∑ j, ‖a j‖ ^ 2) / (n : ℝ)) * (16 / 25 : ℝ) ^ (k - 2) := by
  classical
  let V : ℝ := ∑ j, ‖a j‖ ^ 2
  let c : ℝ := Real.sqrt (V / (k : ℝ))
  have hV₀ : 0 ≤ V := Finset.sum_nonneg fun j _ => sq_nonneg ‖a j‖
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkn₂ : (n : ℝ) ≤ 2 * (k : ℝ) := by
    exact_mod_cast (show n ≤ 2 * k by omega)
  have hc₀ : 0 ≤ c := Real.sqrt_nonneg _
  have hc₂ : c ^ 2 = V / (k : ℝ) := Real.sq_sqrt (div_nonneg hV₀ hk₀.le)
  have hc₂le : c ^ 2 ≤ 2 * V / (n : ℝ) := by
    rw [hc₂, div_le_div_iff₀ hk₀ hn₀]
    calc
      V * (n : ℝ) ≤ V * (2 * (k : ℝ)) := mul_le_mul_of_nonneg_left hkn₂ hV₀
      _ = 2 * V * (k : ℝ) := by ring
  have hc : c ≤ 16 / 25 := by
    apply (sq_le_sq₀ hc₀ (by norm_num)).mp
    have h : 2 * V / (n : ℝ) ≤ 2 / 5 := by
      apply (div_le_iff₀ hn₀).mpr
      have hV' : V ≤ (n : ℝ) / 5 := hV
      linarith
    exact hc₂le.trans (h.trans (by norm_num))
  have hprod (S : Finset (Fin n))
      (hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard k) :
      ‖∏ j ∈ S, a j‖ ≤ c ^ k := by
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hScard]; omega)
    rw [← hScard]
    apply normProdLePow S hSne a hc₀
    rw [hScard, hc₂, mul_div_cancel₀ _ hk₀.ne']
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ =>
      sq_nonneg ‖a j‖
  have hchoose : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  calc
    _ ≤ c ^ k := by
      apply (div_le_iff₀ hchoose).mpr
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hprod).trans_eq ?_)
      simp [Finset.card_powersetCard, mul_comm]
    _ = c ^ 2 * c ^ (k - 2) := by
      rw [← pow_add, show 2 + (k - 2) = k by omega]
    _ ≤ _ := mul_le_mul hc₂le (pow_le_pow_left₀ hc₀ hc _) (pow_nonneg hc₀ _)
      (div_nonneg (mul_nonneg (by norm_num) hV₀) hn₀.le)


private theorem segmentProductBound {n : ℕ} (hn : 40 ≤ n) (a : Fin n → ℂ)
    (ha : ∑ j, a j = 0) (u : ℂ) (hu : ‖u‖ ≤ 1) (hu₁ : ‖1 - u‖ ^ 2 ≤ 1 / 5)
    (huV : ‖1 - u‖ ^ 2 ≤ ∑ j, ‖a j‖ ^ 2)
    (hv : ∑ j, ‖a j‖ ^ 2 ≤ (n : ℝ) / 5) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    ‖∏ j, (1 - (1 + (t : ℂ) * (u - 1)) * (1 + a j))‖ ≤
      2 * (∑ j, ‖a j‖ ^ 2) * (16 / 25 : ℝ) ^ (n - 2) := by
  let V : ℝ := ∑ j, ‖a j‖ ^ 2
  let z : ℂ := 1 + (t : ℂ) * (u - 1)
  let m : ℝ := ‖1 - z‖ ^ 2 + V / (n : ℝ)
  let b : ℝ := Real.sqrt m
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0 < (n : ℝ) := by linarith
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun j _ => sq_nonneg ‖a j‖
  have hz : ‖z‖ ≤ 1 := by
    have hz' : z = ((1 - t : ℝ) : ℂ) + (t : ℂ) * u := by
      dsimp only [z]
      push_cast
      ring
    rw [hz']
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
    have htu : t * ‖u‖ ≤ t := by simpa using mul_le_mul_of_nonneg_left hu ht0
    linarith only [htu]
  have hdist : ‖1 - z‖ ≤ ‖1 - u‖ := by
    have hz' : 1 - z = (t : ℂ) * (1 - u) := by dsimp only [z]; ring
    rw [hz', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    simpa using mul_le_mul_of_nonneg_right ht1 (norm_nonneg (1 - u))
  have hsq : ‖1 - z‖ ^ 2 ≤ ‖1 - u‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdist 2
  have hzsq : ‖z‖ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg z) hz 2
  have hm0 : 0 ≤ m := add_nonneg (sq_nonneg _) (div_nonneg hV0 hn0.le)
  have hb0 : 0 ≤ b := Real.sqrt_nonneg m
  have hb2 : b ^ 2 = m := Real.sq_sqrt hm0
  have hVr : V / (n : ℝ) ≤ 1 / 5 := by
    apply (div_le_iff₀ hn0).mpr
    change V ≤ (1 / 5) * (n : ℝ)
    linarith only [show V ≤ (n : ℝ) / 5 from hv]
  have hVn : V / (n : ℝ) ≤ V :=
    (div_le_iff₀ hn0).mpr (le_mul_of_one_le_right hV0 hn1)
  have hbm : b ≤ 16 / 25 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    change ‖1 - z‖ ^ 2 + V / (n : ℝ) ≤ (16 / 25 : ℝ) ^ 2
    linarith only [hsq.trans hu₁, hVr]
  have hbV : b ^ 2 ≤ 2 * V := by
    rw [hb2]
    change ‖1 - z‖ ^ 2 + V / (n : ℝ) ≤ 2 * V
    linarith only [hsq.trans huV, hVn]
  have hmean : ∑ j, ‖(1 : ℂ) - z * (1 + a j)‖ ^ 2 ≤ (n : ℝ) * b ^ 2 := by
    rw [centeredNormSqSum a z ha, hb2]
    change (n : ℝ) * ‖1 - z‖ ^ 2 + ‖z‖ ^ 2 * V ≤
      (n : ℝ) * (‖1 - z‖ ^ 2 + V / (n : ℝ))
    have hzV := mul_le_mul_of_nonneg_right hzsq hV0
    rw [mul_add, mul_div_cancel₀ V hn0.ne']
    linarith only [hzV]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr
    ⟨⟨0, by omega⟩⟩
  have hp := normProdLePow Finset.univ hne (fun j => (1 : ℂ) - z * (1 + a j)) hb0
    (by simpa only [Finset.card_fin] using hmean)
  simp only [Finset.card_fin] at hp
  calc
    _ ≤ b ^ n := hp
    _ = b ^ 2 * b ^ (n - 2) := by rw [← pow_add, show 2 + (n - 2) = n by omega]
    _ ≤ _ := mul_le_mul hbV (pow_le_pow_left₀ hb0 hbm _) (pow_nonneg hb0 _)
      (mul_nonneg (by norm_num) hV0)

end HighCentroid

namespace HighCentroidPhase

open MeasureTheory

-- The following beta identities and the scaled bound are from
-- Conjectures.Goldbach.DualsmaleCenteredFactorAndLens by meishijin10086.
private lemma integral_one_sub_pow_real (n : ℕ) :
    intervalIntegral (fun t : ℝ => (1 - t) ^ n) 0 1 volume =
      1 / ((n + 1 : ℕ) : ℝ) := by
  let F : ℝ → ℝ := fun t => -(1 - t) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - t) ^ n) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => -(1 - s) ^ (n + 1))
        (-(((n + 1 : ℕ) : ℝ) * (1 - t) ^ n * (-1))) t :=
      (h1.pow (n + 1)).neg
    have h3 := h2.div_const ((n + 1 : ℕ) : ℝ)
    convert h3 using 1
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  have hcont : Continuous (fun t : ℝ => (1 - t) ^ n) :=
    (continuous_const.sub continuous_id).pow n
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  rw [hint]
  simp [F]
  ring

theorem beta :
    ∀ (n k : ℕ), k ≤ n →
      ((n + 1 : ℕ) : ℝ) * intervalIntegral (fun t : ℝ => t ^ k * (1 - t) ^ (n - k)) 0 1 volume =
        1 / (Nat.choose n k : ℝ) := by
  intro n k hkn
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, div_one]
    rw [integral_one_sub_pow_real]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  | succ k ih =>
    have ih' := ih (Nat.le_of_succ_le hkn)
    let G : ℝ → ℝ := fun t => t ^ (k + 1) * (1 - t) ^ (n - k)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt G (((k + 1 : ℕ) : ℝ) * (t ^ k * (1 - t) ^ (n - k)) -
          ((n - k : ℕ) : ℝ) * (t ^ (k + 1) * (1 - t) ^ (n - (k + 1)))) t := by
      intro t _
      have ht : HasDerivAt (fun s : ℝ => s ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t := by
        simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (k + 1) t
      have h1sub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have hnkm : n - k = (n - (k + 1)) + 1 := by omega
      have hpow : HasDerivAt (fun s : ℝ => (1 - s) ^ (n - k))
          (((n - k : ℕ) : ℝ) * (1 - t) ^ (n - (k + 1)) * (-1)) t := by
        have h := (h1sub.pow (n - k))
        rwa [show n - k - 1 = n - (k + 1) by omega] at h
      have hprod := ht.mul hpow
      convert hprod using 1
      ring
    have hcont1 : Continuous (fun t : ℝ => t ^ k * (1 - t) ^ (n - k)) :=
      (continuous_id.pow k).mul ((continuous_const.sub continuous_id).pow (n - k))
    have hcont2 : Continuous (fun t : ℝ => t ^ (k + 1) * (1 - t) ^ (n - (k + 1))) :=
      (continuous_id.pow (k + 1)).mul ((continuous_const.sub continuous_id).pow (n - (k + 1)))
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((hcont1.const_mul _).sub (hcont2.const_mul _)).intervalIntegrable 0 1)
    have hG1 : G 1 = 0 := by
      dsimp only [G]
      rw [sub_self, zero_pow (by omega)]
      ring
    have hG0 : G 0 = 0 := by
      dsimp only [G]
      rw [zero_pow (Nat.succ_ne_zero k)]
      ring
    rw [hG1, hG0, sub_zero] at hint
    rw [intervalIntegral.integral_sub ((hcont1.const_mul _).intervalIntegrable 0 1)
        ((hcont2.const_mul _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
    have hstep : ((n - k : ℕ) : ℝ) *
        (((n + 1 : ℕ) : ℝ) * intervalIntegral (fun t : ℝ => t ^ (k + 1) * (1 - t) ^ (n - (k + 1))) 0 1 volume) =
        ((k + 1 : ℕ) : ℝ) * (1 / (Nat.choose n k : ℝ)) := by
      have hsub : ((n - k : ℕ) : ℝ) *
          intervalIntegral (fun t : ℝ => t ^ (k + 1) * (1 - t) ^ (n - (k + 1))) 0 1 volume =
          ((k + 1 : ℕ) : ℝ) * intervalIntegral (fun t : ℝ => t ^ k * (1 - t) ^ (n - k)) 0 1 volume := by
        linarith
      calc ((n - k : ℕ) : ℝ) *
            (((n + 1 : ℕ) : ℝ) * intervalIntegral (fun t : ℝ => t ^ (k + 1) * (1 - t) ^ (n - (k + 1))) 0 1 volume)
          = ((n + 1 : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) *
              intervalIntegral (fun t : ℝ => t ^ (k + 1) * (1 - t) ^ (n - (k + 1))) 0 1 volume) := by ring
        _ = ((n + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) *
              intervalIntegral (fun t : ℝ => t ^ k * (1 - t) ^ (n - k)) 0 1 volume) := by rw [hsub]
        _ = ((k + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) *
              intervalIntegral (fun t : ℝ => t ^ k * (1 - t) ^ (n - k)) 0 1 volume) := by ring
        _ = ((k + 1 : ℕ) : ℝ) * (1 / (Nat.choose n k : ℝ)) := by rw [ih']
    have hch_nat : Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) :=
      Nat.choose_succ_right_eq n k
    have hch_real : (Nat.choose n (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        (Nat.choose n k : ℝ) * ((n - k : ℕ) : ℝ) := by
      exact_mod_cast hch_nat
    have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show n - k ≠ 0 by omega)
    have hck_ne : (Nat.choose n k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_of_succ_le hkn)).ne'
    have hck1_ne : (Nat.choose n (k + 1) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hkn).ne'
    apply mul_left_cancel₀ hnk_ne
    rw [hstep]
    field_simp [hck_ne, hck1_ne]
    linarith [hch_real]

theorem betaScaledBound (n k : ℕ) (hkn : k ≤ n) (a b : ℝ)
    (ha : 0 < a) (hb0 : 0 ≤ b) (hba : b ≤ 1 / a) :
    intervalIntegral (fun t : ℝ => t ^ k * (1 - a * t) ^ (n - k)) 0 b volume ≤
      1 / (a ^ (k + 1) * ((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ)) := by
  let f : ℝ → ℝ := fun t => t ^ k * (1 - a * t) ^ (n - k)
  have hf_cont : Continuous f :=
    (continuous_id.pow k).mul ((continuous_const.sub (continuous_const.mul continuous_id)).pow (n - k))
  have hf_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) (1 / a), 0 ≤ f t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 / a := ht.2
    have h1at : 0 ≤ 1 - a * t := by
      have : a * t ≤ 1 := (le_div_iff₀' ha).mp ht1
      linarith
    exact mul_nonneg (pow_nonneg ht0 k) (pow_nonneg h1at (n - k))
  have hsplit : intervalIntegral f 0 (1 / a) volume =
      intervalIntegral f 0 b volume + intervalIntegral f b (1 / a) volume :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 b) (hf_cont.intervalIntegrable b (1 / a))).symm
  have htail_nonneg : 0 ≤ intervalIntegral f b (1 / a) volume := by
    refine intervalIntegral.integral_nonneg hba (fun t ht => hf_nonneg t ⟨hb0.trans ht.1, ht.2⟩)
  have hle : intervalIntegral f 0 b volume ≤ intervalIntegral f 0 (1 / a) volume := by linarith
  have hfull : intervalIntegral f 0 (1 / a) volume =
      1 / (a ^ (k + 1) * ((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ)) := by
    have hfun : f = fun t : ℝ => (a ^ k)⁻¹ * ((a * t) ^ k * (1 - a * t) ^ (n - k)) := by
      funext t
      dsimp only [f]
      rw [mul_pow, ← mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero k ha.ne')]
    rw [hfun, intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_mul_left (fun y : ℝ => y ^ k * (1 - y) ^ (n - k))
      ha.ne' (a := (0 : ℝ)) (b := 1 / a)
    simp only [mul_zero, mul_one_div_cancel ha.ne', smul_eq_mul] at hcomp
    rw [hcomp]
    have hbeta := beta n k hkn
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hch_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
    have hbeta' : intervalIntegral (fun y : ℝ => y ^ k * (1 - y) ^ (n - k)) 0 1 volume =
        1 / (((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ)) := by
      have h1 : ((n + 1 : ℕ) : ℝ) * intervalIntegral (fun y : ℝ => y ^ k * (1 - y) ^ (n - k)) 0 1 volume =
          1 / (Nat.choose n k : ℝ) := hbeta
      field_simp [hn1_pos.ne', hch_pos.ne'] at h1 ⊢
      linarith
    rw [hbeta']
    field_simp [ha.ne', hn1_pos.ne', hch_pos.ne']
    ring
  exact hle.trans_eq hfull

private theorem chooseTwo (n : ℕ) (hn : 6 ≤ n) :
    (n.choose 2 : ℝ) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
  have h : (n - 1) * n = 2 * n.choose 2 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n 2
    norm_num [show (2 : ℕ) = 1 + 1 by rfl, Nat.descFactorial_succ,
      Nat.descFactorial_one, Nat.descFactorial_zero, Nat.factorial_succ, Nat.factorial_zero] at h
    exact h
  have h' : (((n - 1 : ℕ) : ℝ)) * (n : ℝ) = 2 * (n.choose 2 : ℝ) := by
    exact_mod_cast h
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h'
  linarith only [h']

private theorem chooseThree (n : ℕ) (hn : 6 ≤ n) :
    (n.choose 3 : ℝ) * 6 = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  have h : (n - 2) * ((n - 1) * n) = 6 * n.choose 3 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n 3
    norm_num [show (3 : ℕ) = 2 + 1 by rfl, show (2 : ℕ) = 1 + 1 by rfl,
      Nat.descFactorial_succ, Nat.descFactorial_one, Nat.descFactorial_zero,
      Nat.factorial_succ, Nat.factorial_zero] at h
    exact h
  have h' : (((n - 2 : ℕ) : ℝ)) * ((((n - 1 : ℕ) : ℝ)) * (n : ℝ)) =
      6 * (n.choose 3 : ℝ) := by exact_mod_cast h
  rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_one, Nat.cast_ofNat] at h'
  linarith only [h']

private theorem normPowSub (x y : ℂ) (q : ℝ) (hx : ‖x‖ ≤ q) (hy : ‖y‖ ≤ q)
    (m : ℕ) : ‖x ^ (m + 1) - y ^ (m + 1)‖ ≤ ((m : ℝ) + 1) * q ^ m * ‖x - y‖ := by
  have hq := (norm_nonneg x).trans hx
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      ‖x ^ (m + 1 + 1) - y ^ (m + 1 + 1)‖ =
          ‖x * (x ^ (m + 1) - y ^ (m + 1)) + (x - y) * y ^ (m + 1)‖ := by
            congr 1
            simp only [pow_succ x (m + 1), pow_succ y (m + 1)]
            ring
      _ ≤ ‖x * (x ^ (m + 1) - y ^ (m + 1))‖ + ‖(x - y) * y ^ (m + 1)‖ := norm_add_le _ _
      _ ≤ q * (((m : ℝ) + 1) * q ^ m * ‖x - y‖) + ‖x - y‖ * q ^ (m + 1) := by
        simp only [norm_mul, norm_pow]
        gcongr
      _ = _ := by push_cast; rw [pow_succ]; ring

private theorem normNegPhaseSubOne (θ : ℝ) :
    ‖Complex.exp (-(Complex.I * (θ : ℂ))) - 1‖ ≤ |θ| := by
  simpa only [Complex.ofReal_neg, mul_neg, Real.norm_eq_abs, abs_neg] using
    Real.norm_exp_I_mul_ofReal_sub_one_le (x := -θ)

private theorem chordBound (u : ℂ) (s t : ℝ) (h : ‖1 - u‖ ≤ s)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(1 : ℂ) - u * (t : ℂ)‖ ≤ 1 - (1 - s) * t := by
  calc
    ‖(1 : ℂ) - u * (t : ℂ)‖ = ‖((1 - t : ℝ) : ℂ) + (t : ℂ) * (1 - u)‖ := by
      congr 1
      push_cast
      ring
    _ ≤ ‖((1 - t : ℝ) : ℂ)‖ + ‖(t : ℂ) * (1 - u)‖ := norm_add_le _ _
    _ = (1 - t) + t * ‖1 - u‖ := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
    _ ≤ (1 - t) + t * s := by gcongr; exact ht.1
    _ = _ := by ring

theorem secondPart : ∀ (n : ℕ) (r rstar θ : ℝ), 6 ≤ n → 0 < rstar → rstar ≤ r → r ≤ 1 → |θ| ≤ Real.pi / 2 →
    let sstar : ℝ := Real.sqrt (1 - rstar ^ 2); ‖(1 : ℂ) - (r : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))‖ ≤ sstar →
    let d : ℕ := n + 1
    let I2r : ℝ := (d : ℝ) * ∫ t in (0 : ℝ)..1, t ^ 2 * (1 - r * t) ^ (n - 2)
    let I2u : ℂ := (d : ℂ) * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ 2 * (1 - (r : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))) * (t : ℂ)) ^ (n - 2)
    (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ I2r ∧
    ‖Complex.exp (-(3 * Complex.I * (θ : ℂ))) * I2u - (I2r : ℂ)‖ ≤
    ((6 / (1 - sstar) ^ 3 + 6 / (1 - sstar) ^ 4) * |θ|) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  intro n r rstar θ hn hrs hsr hr1 _ s hs d I2r I2u
  let e : ℂ := Complex.exp (-(Complex.I * (θ : ℂ)))
  let u : ℂ := (r : ℂ) * e
  let q : ℝ := 1 - s
  have hrr : 0 < r := hrs.trans_le hsr
  have hR0 : 0 ≤ rstar := hrs.le
  have hR1 : rstar ≤ 1 := hsr.trans hr1
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s < 1 := by
    dsimp only [s]
    have hsq : rstar ^ 2 ≤ 1 := by nlinarith only [hR1, hR0, mul_nonneg (sub_nonneg.mpr hR1) (show 0 ≤ 1 + rstar by positivity)]
    have heq := Real.sq_sqrt (sub_nonneg.mpr hsq)
    by_contra! h
    nlinarith only [heq, h, hrs, pow_pos hrs 2,
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.sqrt (1 - rstar ^ 2) + 1 by positivity)]
  have hq0 : 0 < q := sub_pos.mpr hs1
  have hq1 : q ≤ 1 := sub_le_self _ hs0
  have hb : (1 : ℝ) ≤ 1 / q := (le_div_iff₀ hq0).mpr (by simpa using hq1)
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hD0 : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  have hn2 : 0 < (n : ℝ) - 2 := by linarith
  have hd0 : 0 < (d : ℝ) := by dsimp [d]; positivity
  have hnc2 : 2 ≤ n := by omega
  have hnc3 : 3 ≤ n := by omega
  have hb2 := beta n 2 hnc2
  have hchoose2 := chooseTwo n hn
  have hchoose3 := chooseThree n hn
  have hc2 : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by linarith
  have hc3 : (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by linarith
  have hnsub : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub hnc2, Nat.cast_ofNat]
  have hmono : (∫ t : ℝ in 0..1, t ^ 2 * (1 - t) ^ (n - 2)) ≤
      ∫ t : ℝ in 0..1, t ^ 2 * (1 - r * t) ^ (n - 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ ?_
    · exact (by fun_prop : Continuous (fun t : ℝ => t ^ 2 * (1 - t) ^ (n - 2))).intervalIntegrable 0 1
    · exact (by fun_prop : Continuous (fun t : ℝ => t ^ 2 * (1 - r * t) ^ (n - 2))).intervalIntegrable 0 1
    · intro t ht
      have ht0 := ht.1
      have ht1 := ht.2
      have hrt : r * t ≤ t := by simpa using (mul_le_mul_of_nonneg_right hr1 ht0)
      gcongr
  constructor
  · rw [hc2] at hb2
    calc
      (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = 1 / ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
        field_simp [hD0.ne']
      _ = (d : ℝ) * ∫ t : ℝ in 0..1, t ^ 2 * (1 - t) ^ (n - 2) := hb2.symm
      _ ≤ I2r := mul_le_mul_of_nonneg_left hmono hd0.le
  have heNorm : ‖e‖ = 1 := by
    simpa only [e, Complex.ofReal_neg, mul_neg] using Complex.norm_exp_I_mul_ofReal (-θ)
  have huNorm : ‖u‖ = r := by simp [u, heNorm, abs_of_pos hrr, Complex.norm_real, Real.norm_eq_abs]
  have hrNorm : ‖(1 : ℂ) - (r : ℂ)‖ ≤ s := by
    have h := norm_sub_norm_le (1 : ℂ) u
    rw [norm_one, huNorm] at h
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hr1)]
    exact h.trans hs
  let f : ℝ → ℂ := fun t => (t : ℂ) ^ 2 * (1 - u * (t : ℂ)) ^ (n - 2)
  let g : ℝ → ℂ := fun t => (t : ℂ) ^ 2 * (1 - (r : ℂ) * (t : ℂ)) ^ (n - 2)
  let F : ℝ → ℝ := fun t => t ^ 2 * (1 - q * t) ^ (n - 2)
  let G : ℝ → ℝ := fun t => t ^ 3 * (1 - q * t) ^ (n - 3)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hF : Continuous F := by unfold F; fun_prop
  have hG : Continuous G := by unfold G; fun_prop
  have hFInt : (d : ℝ) * (∫ t in (0 : ℝ)..1, F t) ≤
       (2 / q ^ 3) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    have h := mul_le_mul_of_nonneg_left (betaScaledBound n 2 hnc2 q 1 hq0 zero_le_one hb) hd0.le
    rw [hc2] at h
    refine h.trans_eq ?_
    change (d : ℝ) * (1 / (q ^ 3 * (d : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) / 2))) = _
    field_simp [hq0.ne', hd0.ne', hD0.ne']
  have hGInt : (d : ℝ) * ((n - 2 : ℕ) : ℝ) * (∫ t in (0 : ℝ)..1, G t) ≤
       (6 / q ^ 4) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    have h := mul_le_mul_of_nonneg_left (betaScaledBound n 3 hnc3 q 1 hq0 zero_le_one hb)
        (show 0 ≤ (d : ℝ) * ((n - 2 : ℕ) : ℝ) by positivity)
    rw [hc3, hnsub] at h
    rw [hnsub]
    refine h.trans_eq ?_
    change (d : ℝ) * ((n : ℝ) - 2) *
      (1 / (q ^ 4 * (d : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6))) = _
    field_simp [hq0.ne', hd0.ne', hD0.ne', hn2.ne']
  have hIu : I2u = (d : ℂ) * ∫ t in (0 : ℝ)..1, f t := rfl
  have hIr : (I2r : ℂ) = (d : ℂ) * ∫ t in (0 : ℝ)..1, g t := by
    dsimp only [I2r]
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, ← intervalIntegral.integral_ofReal]
    congr 1
    refine intervalIntegral.integral_congr ?_
    intro t _
    simp only [g, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one]
  have hFbound : ‖I2u‖ ≤ (2 / q ^ 3) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [hIu, norm_mul, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ (hF.intervalIntegrable 0 1))
      hd0.le).trans hFInt
    filter_upwards with t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hz := chordBound u s t hs ht'
    simp only [f, F, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity)
  have hGbound : ‖I2u - (I2r : ℂ)‖ ≤ (6 / q ^ 4) / ((n : ℝ) * ((n : ℝ) - 1)) * |θ| := by
    rw [hIu, hIr, ← mul_sub, ← intervalIntegral.integral_sub (hf.intervalIntegrable 0 1)
      (hg.intervalIntegrable 0 1), norm_mul, Complex.norm_natCast]
    let c : ℝ := ((n - 2 : ℕ) : ℝ) * |θ|
    have hcb : IntervalIntegrable (fun t => c * G t) volume 0 1 :=
      (hG.const_mul c).intervalIntegrable 0 1
    refine (mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hcb) hd0.le).trans ?_
    · filter_upwards with t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      let x : ℂ := 1 - u * (t : ℂ)
      let y : ℂ := 1 - (r : ℂ) * (t : ℂ)
      have hx : ‖x‖ ≤ 1 - q * t := chordBound u s t hs ht'
      have hy : ‖y‖ ≤ 1 - q * t := chordBound r s t hrNorm ht'
      have hxy : ‖x - y‖ ≤ |θ| * t := by
        have heq : x - y = -((r : ℂ) * (e - 1) * (t : ℂ)) := by
          dsimp [x, y, u]
          ring
        rw [heq, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hrr, abs_of_pos ht.1]
        calc
          r * ‖e - 1‖ * t ≤ 1 * |θ| * t := by
            gcongr
            · exact ht.1.le
            · exact normNegPhaseSubOne θ
          _ = _ := by ring
      have hp := normPowSub x y _ hx hy (n - 3)
      rw [← Nat.cast_add_one, show n - 3 + 1 = n - 2 by omega] at hp
      change ‖(t : ℂ) ^ 2 * x ^ (n - 2) - (t : ℂ) ^ 2 * y ^ (n - 2)‖ ≤ c * G t
      rw [← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      refine (mul_le_mul_of_nonneg_left hp (sq_nonneg t)).trans ?_
      calc
        _ ≤ t ^ 2 * (((n - 2 : ℕ) : ℝ) * (1 - q * t) ^ (n - 3) * (|θ| * t)) := by
          have hqt : 0 ≤ 1 - q * t := (norm_nonneg x).trans hx
          gcongr
        _ = c * G t := by dsimp [c, G]; ring
    · rw [intervalIntegral.integral_const_mul]
      calc
        _ = ((d : ℝ) * ((n - 2 : ℕ) : ℝ) * ∫ t in (0 : ℝ)..1, G t) * |θ| := by
          dsimp only [c]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hGInt (abs_nonneg θ)
  have hp : ‖Complex.exp (-(3 * Complex.I * (θ : ℂ))) - 1‖ ≤ 3 * |θ| := by
    have h : -(3 * Complex.I * (θ : ℂ)) = -(Complex.I * ((3 * θ : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [h, ← show |(3 : ℝ)| = 3 by norm_num, ← abs_mul]
    exact normNegPhaseSubOne (3 * θ)
  let a : ℂ := Complex.exp (-(3 * Complex.I * (θ : ℂ)))
  change ‖a * I2u - (I2r : ℂ)‖ ≤ _
  calc
    ‖a * I2u - (I2r : ℂ)‖ = ‖(a - 1) * I2u + (I2u - (I2r : ℂ))‖ := by congr 1; ring
    _ ≤ ‖(a - 1) * I2u‖ + ‖I2u - (I2r : ℂ)‖ := norm_add_le _ _
    _ ≤ 3 * |θ| * ((2 / q ^ 3) / ((n : ℝ) * ((n : ℝ) - 1))) +
        (6 / q ^ 4) / ((n : ℝ) * ((n : ℝ) - 1)) * |θ| := by
      rw [norm_mul]
      gcongr
    _ = _ := by change _ = ((6 / q ^ 3 + 6 / q ^ 4) * |θ|) / ((n : ℝ) * ((n : ℝ) - 1)); ring

end HighCentroidPhase

namespace HighCentroidLow

open Finset

private def denominator (n k : ℕ) : ℝ := (k : ℝ) ^ k * (n.choose k : ℝ) ^ 2

private theorem denominator_pos {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    0 < denominator n k := by
  have ha : (0 : ℝ) < k := by exact_mod_cast hk
  have hb : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  unfold denominator
  positivity

private theorem denominator_step {n k : ℕ} {V : ℝ} (hV : V ≤ (n : ℝ) / 5)
    (hk : 3 ≤ k) (hkn : k + 1 ≤ n / 2) :
    (3 * V) * denominator n k ≤ (3 / 5 : ℝ) * denominator n (k + 1) := by
  have hkk : k ≤ n := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkp1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsplit : k - 1 + 1 = k := by omega
  have hpow : (k : ℝ) ^ k = (k : ℝ) ^ (k - 1) * (k : ℝ) := by
    calc
      (k : ℝ) ^ k = (k : ℝ) ^ (k - 1 + 1) :=
        congrArg (fun m : ℕ => (k : ℝ) ^ m) hsplit.symm
      _ = _ := pow_succ _ _
  have hBernoulli : 2 * (k : ℝ) ^ k ≤ ((k : ℝ) + 1) ^ k := by
    calc
      2 * (k : ℝ) ^ k = (k : ℝ) ^ k + (k : ℝ) * (k : ℝ) ^ (k - 1) * 1 := by
        rw [hpow]
        ring
      _ ≤ ((k : ℝ) + 1) ^ k :=
        pow_add_mul_le_add_pow hkpos.le (by positivity) k
  have hch : (n.choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
      (n.choose k : ℝ) * ((n : ℝ) - (k : ℝ)) := by
    have h := congrArg (fun j : ℕ => (j : ℝ)) (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub hkk] at h
    exact h
  have hD : denominator n (k + 1) * ((k : ℝ) + 1) =
      ((k : ℝ) + 1) ^ k * ((n.choose k : ℝ) * ((n : ℝ) - (k : ℝ))) ^ 2 := by
    unfold denominator
    rw [Nat.cast_add, Nat.cast_one, pow_succ, ← hch]
    ring
  have hn2 : (n : ℝ) ≤ 2 * ((n : ℝ) - (k : ℝ)) := by
    have h : 2 * k ≤ n := by omega
    have h' : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    linarith
  have hkn2 : (k : ℝ) + 1 ≤ (n : ℝ) - (k : ℝ) := by
    have h : 2 * k + 1 ≤ n := by omega
    have h' : (2 : ℝ) * (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h
    linarith
  have hnk_nonneg : 0 ≤ (n : ℝ) - (k : ℝ) := by linarith
  have hVstep : (3 * V) * ((k : ℝ) + 1) ≤ (6 / 5 : ℝ) * ((n : ℝ) - (k : ℝ)) ^ 2 := by
    calc
      (3 * V) * ((k : ℝ) + 1) ≤ (3 * ((n : ℝ) / 5)) * ((k : ℝ) + 1) := by gcongr
      _ ≤ (3 * (2 * ((n : ℝ) - (k : ℝ)) / 5)) * ((n : ℝ) - (k : ℝ)) := by gcongr
      _ = _ := by ring
  apply (mul_le_mul_iff_of_pos_right hkp1).mp
  rw [mul_assoc (3 / 5 : ℝ), hD]
  calc
    _ = ((3 * V) * ((k : ℝ) + 1)) * denominator n k := by ring
    _ ≤ ((6 / 5 : ℝ) * ((n : ℝ) - (k : ℝ)) ^ 2) * denominator n k :=
      mul_le_mul_of_nonneg_right hVstep (denominator_pos (by omega) hkk).le
    _ = (3 / 5 : ℝ) * (2 * (k : ℝ) ^ k) *
        ((n.choose k : ℝ) * ((n : ℝ) - (k : ℝ))) ^ 2 := by unfold denominator; ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hBernoulli (sq_nonneg _)) (by norm_num)

private theorem choose_three_cast {n : ℕ} (hn : 3 ≤ n) :
    (n.choose 3 : ℝ) * 6 = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  have h1 : (n.choose 2 : ℝ) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
    have h := congrArg (fun j : ℕ => (j : ℝ)) (Nat.choose_succ_right_eq n 1)
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at h
    simpa using h
  have h2 : (n.choose 3 : ℝ) * 3 = (n.choose 2 : ℝ) * ((n : ℝ) - 2) := by
    have h := congrArg (fun j : ℕ => (j : ℝ)) (Nat.choose_succ_right_eq n 2)
    push_cast [Nat.cast_sub (show 2 ≤ n by omega)] at h
    simpa using h
  calc
    (n.choose 3 : ℝ) * 6 = ((n.choose 3 : ℝ) * 3) * 2 := by ring
    _ = ((n.choose 2 : ℝ) * 2) * ((n : ℝ) - 2) := by rw [h2]; ring
    _ = _ := by rw [h1]

private theorem envelope_three {n : ℕ} {V : ℝ} (hn : 40 ≤ n) (hV : 0 ≤ V)
    (hV₂ : V ≤ (n : ℝ) ^ 2 / 1250) :
    Real.sqrt ((3 * V) ^ 3 / denominator n 3) ≤ (9 / 50) * V / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hnR : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  have hd : (0 : ℝ) < ((n : ℝ) - 2) := by linarith
  have hch := choose_three_cast (n := n) (by omega)
  have hchpos : (0 : ℝ) < (n.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 3 ≤ n)
  have hVbound : Real.sqrt V ≤ (3 / 100 : ℝ) * ((n : ℝ) - 2) := by
    have h := Real.sq_sqrt hV
    have hb : Real.sqrt V ≤ (17 / 600 : ℝ) * (n : ℝ) := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [h]
      refine hV₂.trans ?_
      nlinarith [sq_nonneg (n : ℝ)]
    exact hb.trans (by linarith)
  have hf : Real.sqrt ((3 * V) ^ 3 / denominator n 3) = V * Real.sqrt V / (n.choose 3 : ℝ) := by
    have heq : (3 * V) ^ 3 / denominator n 3 = (V * Real.sqrt V / (n.choose 3 : ℝ)) ^ 2 := by
      unfold denominator
      rw [div_pow, mul_pow V, Real.sq_sqrt hV]
      norm_num
      field_simp
      ring
    rw [heq, Real.sqrt_sq (by positivity)]
  rw [hf, div_le_div_iff₀ hchpos hN]
  calc
    V * Real.sqrt V * ((n : ℝ) * ((n : ℝ) - 1))
        ≤ V * ((3 / 100 : ℝ) * ((n : ℝ) - 2)) * ((n : ℝ) * ((n : ℝ) - 1)) := by gcongr
    _ = (9 / 50 : ℝ) * V * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6) := by ring
    _ = _ := by rw [← hch]; ring

theorem lowSum (n : ℕ) (V : ℝ) (a : ℕ → ℝ) (hn : 40 ≤ n) (hV : 0 ≤ V)
    (hV₁ : V ≤ (n : ℝ) / 5) (hV₂ : V ≤ (n : ℝ) ^ 2 / 1250)
    (ha : ∀ k, 3 ≤ k → k ≤ n / 2 → 0 ≤ a k)
    (hb : ∀ k, 3 ≤ k → k ≤ n / 2 →
      (a k) ^ 2 * (k : ℝ) ^ k * (n.choose k : ℝ) ^ 2 ≤ (3 * V) ^ k) :
    ∑ k ∈ Finset.Icc 3 (n / 2), a k ≤
      (9 / 10) * V / ((n : ℝ) * ((n : ℝ) - 1)) := by
  let f : ℕ → ℝ := fun k => Real.sqrt ((3 * V) ^ k / denominator n k)
  have hf_nonneg : ∀ k, 0 ≤ f k := fun _ => Real.sqrt_nonneg _
  have hf_sq : ∀ k, 3 ≤ k → k ≤ n / 2 →
      (f k) ^ 2 = (3 * V) ^ k / denominator n k := by
    intro k hk hkn
    exact Real.sq_sqrt (div_nonneg (by positivity) (denominator_pos (by omega) (by omega)).le)
  have hf_step : ∀ k, 3 ≤ k → k + 1 ≤ n / 2 → f (k + 1) ≤ (4 / 5 : ℝ) * f k := by
    intro k hk hkn
    apply (sq_le_sq₀ (hf_nonneg _) (by positivity)).mp
    rw [mul_pow, hf_sq _ (by omega) hkn, hf_sq _ hk (by omega)]
    rw [mul_div_assoc', div_le_div_iff₀
      (denominator_pos (by omega) (by omega)) (denominator_pos (by omega) (by omega))]
    calc
      _ = (3 * V) ^ k * ((3 * V) * denominator n k) := by rw [pow_succ]; ring
      _ ≤ (3 * V) ^ k * ((3 / 5 : ℝ) * denominator n (k + 1)) :=
        mul_le_mul_of_nonneg_left (denominator_step hV₁ hk hkn) (by positivity)
      _ ≤ ((4 / 5 : ℝ) ^ 2 * (3 * V) ^ k) * denominator n (k + 1) := by
        rw [← mul_assoc, mul_comm ((3 * V) ^ k)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (by positivity) _))
          (denominator_pos (by omega) (by omega)).le
  have hf_decay : ∀ j : ℕ, j + 3 ≤ n / 2 → f (j + 3) ≤ f 3 * (4 / 5 : ℝ) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      calc
        f (j + 1 + 3) = f (j + 3 + 1) := by congr 1
        _ ≤ (4 / 5 : ℝ) * f (j + 3) := hf_step _ (by omega) (by omega)
        _ ≤ (4 / 5 : ℝ) * (f 3 * (4 / 5 : ℝ) ^ j) := by gcongr
        _ = _ := by rw [pow_succ]; ring
  have hgeom : ∑ k ∈ Finset.Icc 3 (n / 2), (4 / 5 : ℝ) ^ (k - 3) ≤ 5 := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left, ← Nat.Ico_zero_eq_range]
    have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := n / 2 + 1 - 3)
      (by norm_num) (by norm_num : (4 / 5 : ℝ) < 1)
    norm_num at hg
    have he : n / 2 + 1 - 3 = n / 2 - 2 := by omega
    simpa [Nat.Ico_zero_eq_range, he] using hg
  have h3 := envelope_three hn hV hV₂
  calc
    _ ≤ ∑ k ∈ Finset.Icc 3 (n / 2), f 3 * (4 / 5 : ℝ) ^ (k - 3) := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hkₗ, hkᵤ⟩ := Finset.mem_Icc.mp hk
      have haf : a k ≤ f k := by
        apply (sq_le_sq₀ (ha k hkₗ hkᵤ) (hf_nonneg _)).mp
        rw [hf_sq _ hkₗ hkᵤ, le_div_iff₀ (denominator_pos (by omega) (by omega))]
        rw [denominator, ← mul_assoc]
        exact hb k hkₗ hkᵤ
      have hdec := hf_decay (k - 3) (by omega)
      rw [Nat.sub_add_cancel hkₗ] at hdec
      exact haf.trans hdec
    _ = f 3 * ∑ k ∈ Finset.Icc 3 (n / 2), (4 / 5 : ℝ) ^ (k - 3) := by rw [Finset.mul_sum]
    _ ≤ f 3 * 5 := mul_le_mul_of_nonneg_left hgeom (hf_nonneg _)
    _ ≤ _ := by
      change f 3 ≤ _ at h3
      calc
        f 3 * 5 ≤ ((9 / 50 : ℝ) * V / ((n : ℝ) * ((n : ℝ) - 1))) * 5 :=
          mul_le_mul_of_nonneg_right h3 (by norm_num)
        _ = _ := by ring

end HighCentroidLow

namespace GoldbachHighCentroid

open Finset MeasureTheory
open scoped BigOperators Interval

/-- Coefficient extraction and beta moments adapted from DualsmaleCenteredFactorAndLens by meishijin10086. -/
private noncomputable def elemSymmC (n : ℕ) (δ : Fin n → ℂ) (k : ℕ) : ℂ :=
  Finset.sum ((Finset.univ : Finset (Fin n)).powersetCard k)
    (fun S => Finset.prod S (fun j => δ j))

private lemma prod_one_add_mul_C (n : ℕ) (δ : Fin n → ℂ) (w : ℂ) :
    Finset.prod Finset.univ (fun j : Fin n => (1 : ℂ) + δ j * w) =
      Finset.sum (Finset.range (n + 1)) (fun m => elemSymmC n δ m * w ^ m) := by
  rw [Finset.prod_one_add, Finset.powerset_card_disjiUnion]
  erw [Finset.sum_disjiUnion]
  rw [Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  unfold elemSymmC
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have hcard : S.card = m := (Finset.mem_powersetCard.mp hS).2
  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]

private lemma orth_two_pi (d : ℤ) :
    intervalIntegral (fun θ : ℝ => Complex.exp (((d : ℂ) * Complex.I) * (θ : ℂ)))
      0 (2 * Real.pi) volume =
      if d = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp
  · have hdc : (d : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hd) Complex.I_ne_zero
    rw [integral_exp_mul_complex hdc]
    have h2pi : Complex.exp (((d : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : ((d : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ) =
          (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    push_cast at h2pi
    simp [hd, h2pi]

private lemma norm_one_add_le_exp (z : ℂ) :
    ‖(1 : ℂ) + z‖ ≤ Real.exp (z.re + ‖z‖ ^ 2 / 2) := by
  have hsq : ‖(1 : ℂ) + z‖ ^ 2 = 1 + (2 * z.re + ‖z‖ ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      zero_add]
    ring
  have hexp : 1 + (2 * z.re + ‖z‖ ^ 2) ≤ Real.exp (2 * z.re + ‖z‖ ^ 2) := by
    linarith [Real.add_one_le_exp (2 * z.re + ‖z‖ ^ 2)]
  have hsq_exp : Real.exp (2 * z.re + ‖z‖ ^ 2) = (Real.exp (z.re + ‖z‖ ^ 2 / 2)) ^ 2 := by
    rw [pow_two (Real.exp _), ← Real.exp_add]
    congr 1
    ring
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le, hsq, ← hsq_exp]
  exact hexp

private lemma centeredCoefficientBound :
    ∀ (n k : ℕ) (δ : Fin n → ℂ), 2 ≤ k → k ≤ n → Finset.sum Finset.univ (fun j : Fin n => δ j) = 0 →
      let σ2 : ℝ := Finset.sum Finset.univ (fun j : Fin n => ‖δ j‖ ^ 2);
      ‖Finset.sum ((Finset.univ : Finset (Fin n)).powersetCard k) (fun S => Finset.prod S (fun j => δ j))‖ ≤
        (Real.exp 1 * σ2 / (k : ℝ)) ^ ((k : ℝ) / 2) := by
  intro n k δ hk2 hkn hsum
  dsimp only
  set σ2 : ℝ := Finset.sum Finset.univ (fun j : Fin n => ‖δ j‖ ^ 2)
  have hσ2_nonneg : 0 ≤ σ2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  by_cases hσ2_zero : σ2 = 0
  · have hδ_zero : ∀ j : Fin n, δ j = 0 := by
      have hsq : ∀ j ∈ (Finset.univ : Finset (Fin n)), ‖δ j‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hσ2_zero
      intro j
      have h1 : ‖δ j‖ ^ 2 = 0 := hsq j (Finset.mem_univ j)
      have h2 : ‖δ j‖ = 0 := sq_eq_zero_iff.mp h1
      exact norm_eq_zero.mp h2
    have hprod_zero : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        Finset.prod S (fun j => δ j) = 0 := by
      intro S hS
      have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨j, hj⟩
      exact Finset.prod_eq_zero hj (hδ_zero j)
    rw [Finset.sum_eq_zero hprod_zero, norm_zero]
    rw [hσ2_zero, mul_zero, zero_div, Real.zero_rpow (by positivity)]
  · have hσ2_pos : 0 < σ2 := lt_of_le_of_ne hσ2_nonneg (Ne.symm hσ2_zero)
    set r : ℝ := Real.sqrt ((k : ℝ) / σ2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_sq : r ^ 2 = (k : ℝ) / σ2 := Real.sq_sqrt (by positivity)
    let F : ℝ → ℂ := fun θ =>
      Finset.prod Finset.univ (fun j : Fin n => (1 : ℂ) + δ j * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
    let G : ℝ → ℂ := fun θ => F θ * Complex.exp (-(((k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)
    have hG_eq : ∀ θ : ℝ, G θ = Finset.sum (Finset.range (n + 1)) (fun m =>
        (elemSymmC n δ m * (r : ℂ) ^ m) *
          Complex.exp (((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I) * (θ : ℂ))) := by
      intro θ
      dsimp only [G, F]
      rw [prod_one_add_mul_C n δ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)), Finset.sum_mul]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      have hpow : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m =
          (r : ℂ) ^ m * Complex.exp (((m : ℕ) : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [mul_pow, ← Complex.exp_nat_mul]
        congr 2
        ring
      rw [hpow]
      have hexp : Complex.exp (((m : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
          Complex.exp (-(((k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I) =
          Complex.exp (((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I) * (θ : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc elemSymmC n δ m * ((r : ℂ) ^ m * Complex.exp (((m : ℕ) : ℂ) * (θ : ℂ) * Complex.I)) *
            Complex.exp (-(((k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)
          = (elemSymmC n δ m * (r : ℂ) ^ m) *
              (Complex.exp (((m : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
                Complex.exp (-(((k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)) := by ring
        _ = _ := by rw [hexp]
    have hG_int : intervalIntegral G 0 (2 * Real.pi) volume =
        (2 * Real.pi : ℂ) * (r : ℂ) ^ k * elemSymmC n δ k := by
      have hfun : G = fun θ : ℝ => Finset.sum (Finset.range (n + 1)) (fun m =>
          (elemSymmC n δ m * (r : ℂ) ^ m) *
            Complex.exp (((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I) * (θ : ℂ))) :=
        funext hG_eq
      rw [hfun, intervalIntegral.integral_finsetSum]
      · have hterm : ∀ m ∈ Finset.range (n + 1),
            intervalIntegral (fun θ : ℝ => (elemSymmC n δ m * (r : ℂ) ^ m) *
              Complex.exp (((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I) * (θ : ℂ)))
              0 (2 * Real.pi) volume =
            if m = k then (2 * Real.pi : ℂ) * (r : ℂ) ^ k * elemSymmC n δ k else 0 := by
          intro m _
          rw [intervalIntegral.integral_const_mul, orth_two_pi ((m : ℤ) - (k : ℤ))]
          by_cases hmk : m = k
          · subst hmk
            simp [sub_self]
            ring
          · have hne : (m : ℤ) - (k : ℤ) ≠ 0 := by omega
            simp [hmk, hne]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)]
      · intro m _
        have hc : Continuous (fun θ : ℝ => (elemSymmC n δ m * (r : ℂ) ^ m) *
            Complex.exp (((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I) * (θ : ℂ))) := by
          fun_prop
        exact hc.intervalIntegrable 0 (2 * Real.pi)
    have hG_pt : ∀ θ : ℝ, ‖G θ‖ ≤ Real.exp ((k : ℝ) / 2) := by
      intro θ
      let z : Fin n → ℂ := fun j => δ j * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      have hnorm_exp : ‖Complex.exp (-(((k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)‖ = 1 := by
        have harg : -(((k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I =
            (((-(k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
          push_cast
          ring
        rw [harg]
        exact Complex.norm_exp_ofReal_mul_I _
      have hGnorm : ‖G θ‖ = Finset.prod Finset.univ (fun j : Fin n => ‖(1 : ℂ) + z j‖) := by
        dsimp only [G, F]
        rw [norm_mul, hnorm_exp, mul_one, norm_prod]
      rw [hGnorm]
      have hle : Finset.prod Finset.univ (fun j : Fin n => ‖(1 : ℂ) + z j‖) ≤
          Finset.prod Finset.univ (fun j : Fin n => Real.exp ((z j).re + ‖z j‖ ^ 2 / 2)) := by
        gcongr with j
        exact norm_one_add_le_exp (z j)
      refine hle.trans_eq ?_
      rw [← Real.exp_sum]
      congr 1
      have hre_sum : Finset.sum Finset.univ (fun j : Fin n => (z j).re) = 0 := by
        have h1 : Finset.sum Finset.univ (fun j : Fin n => (z j).re) =
            (Finset.sum Finset.univ z).re := (Complex.re_sum _ _).symm
        have h2 : Finset.sum Finset.univ z =
            (Finset.sum Finset.univ δ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
          dsimp only [z]
          rw [← Finset.sum_mul]
        rw [h1, h2, hsum, zero_mul, Complex.zero_re]
      have hsq_sum : Finset.sum Finset.univ (fun j : Fin n => ‖z j‖ ^ 2) = (k : ℝ) := by
        have h1 : ∀ j : Fin n, ‖z j‖ ^ 2 = ‖δ j‖ ^ 2 * r ^ 2 := by
          intro j
          dsimp only [z]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
            Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow]
        simp_rw [h1, ← Finset.sum_mul]
        change σ2 * r ^ 2 = (k : ℝ)
        rw [hr_sq]
        field_simp [hσ2_pos.ne']
      rw [Finset.sum_add_distrib, hre_sum, zero_add, ← Finset.sum_div, hsq_sum]
    have h2pi_nonneg : 0 ≤ 2 * Real.pi := by positivity
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hint_bound : ‖intervalIntegral G 0 (2 * Real.pi) volume‖ ≤
        (2 * Real.pi) * Real.exp ((k : ℝ) / 2) := by
      have h1 := intervalIntegral.norm_integral_le_integral_norm (f := G) (μ := volume) h2pi_nonneg
      have hG_int_norm : IntervalIntegrable (fun θ => ‖G θ‖) volume 0 (2 * Real.pi) := by
        have hc : Continuous G := by
          dsimp only [G, F]
          fun_prop
        exact hc.norm.intervalIntegrable 0 (2 * Real.pi)
      have hconst_int : IntervalIntegrable (fun _ : ℝ => Real.exp ((k : ℝ) / 2)) volume 0 (2 * Real.pi) :=
        continuous_const.intervalIntegrable 0 (2 * Real.pi)
      have h2 := intervalIntegral.integral_mono_on h2pi_nonneg hG_int_norm hconst_int
        (fun θ _ => hG_pt θ)
      simpa using h1.trans h2
    have hnorm_lhs : ‖intervalIntegral G 0 (2 * Real.pi) volume‖ =
        (2 * Real.pi) * r ^ k * ‖elemSymmC n δ k‖ := by
      rw [hG_int, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_nonneg,
        Real.norm_of_nonneg hr_pos.le]
    rw [hnorm_lhs] at hint_bound
    have hrk_pos : 0 < r ^ k := pow_pos hr_pos k
    have hdiv : ‖elemSymmC n δ k‖ ≤ Real.exp ((k : ℝ) / 2) / r ^ k := by
      have h1 : (2 * Real.pi * r ^ k) * ‖elemSymmC n δ k‖ ≤
          (2 * Real.pi * r ^ k) * (Real.exp ((k : ℝ) / 2) / r ^ k) := by
        have hcancel : (2 * Real.pi * r ^ k) * (Real.exp ((k : ℝ) / 2) / r ^ k) =
            2 * Real.pi * Real.exp ((k : ℝ) / 2) := by
          field_simp [hrk_pos.ne']
        linarith
      exact le_of_mul_le_mul_left h1 (by positivity)
    refine hdiv.trans_eq ?_
    have hexp_eq : Real.exp ((k : ℝ) / 2) = (Real.exp 1) ^ ((k : ℝ) / 2) := by
      rw [← Real.exp_one_rpow]
    have hrk_eq : r ^ k = ((k : ℝ) / σ2) ^ ((k : ℝ) / 2) := by
      calc r ^ k = r ^ (k : ℝ) := (Real.rpow_natCast r k).symm
        _ = r ^ ((2 : ℝ) * ((k : ℝ) / 2)) := by congr 1; ring
        _ = (r ^ (2 : ℝ)) ^ ((k : ℝ) / 2) := Real.rpow_mul hr_pos.le 2 ((k : ℝ) / 2)
        _ = (r ^ 2) ^ ((k : ℝ) / 2) := by rw [Real.rpow_two]
        _ = ((k : ℝ) / σ2) ^ ((k : ℝ) / 2) := by rw [hr_sq]
    rw [hexp_eq, hrk_eq, ← Real.div_rpow (Real.exp_pos 1).le (by positivity)]
    congr 1
    field_simp [hσ2_pos.ne']

private lemma elemSymmC_zero (n : ℕ) (δ : Fin n → ℂ) : elemSymmC n δ 0 = 1 := by
  simp [elemSymmC, Finset.powersetCard_zero]

private lemma elemSymmC_one (n : ℕ) (δ : Fin n → ℂ) :
    elemSymmC n δ 1 = Finset.sum Finset.univ δ := by
  simp [elemSymmC, Finset.powersetCard_one]

private lemma sum_sq_eq_sq_sum_add_two_elemSymmC {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℂ) :
    (Finset.sum s f) ^ 2 =
      Finset.sum s (fun i => (f i) ^ 2) +
        2 * Finset.sum (s.powersetCard 2) (fun S => Finset.prod S f) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : Finset.powersetCard 2 (∅ : Finset ι) = ∅ := Finset.powersetCard_eq_empty.mpr (by simp)
    simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    rw [Finset.powersetCard_succ_insert ha 1]
    have hdisj : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rw [Finset.mem_powersetCard] at hS1
      rw [Finset.mem_image] at hS2
      rcases hS2 with ⟨T, hT, rfl⟩
      rw [Finset.mem_powersetCard] at hT
      exact ha (hS1.1 (Finset.mem_insert_self a T))
    rw [Finset.sum_union hdisj]
    have himg : Finset.sum ((s.powersetCard 1).image (insert a)) (fun S => Finset.prod S f) =
        f a * Finset.sum s f := by
      rw [Finset.sum_image]
      · have hterm : ∀ T ∈ s.powersetCard 1, Finset.prod (insert a T) f = f a * Finset.prod T f := by
          intro T hT
          have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT).1 h)
          exact Finset.prod_insert haT
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.powersetCard_one,
          Finset.sum_map]
        simp
      · intro T₁ hT₁ T₂ hT₂ heq
        have ha1 : a ∉ T₁ := fun h => ha ((Finset.mem_powersetCard.mp hT₁).1 h)
        have ha2 : a ∉ T₂ := fun h => ha ((Finset.mem_powersetCard.mp hT₂).1 h)
        ext x
        by_cases hx : x = a
        · subst hx; simp [ha1, ha2]
        · have hx1 : x ∈ insert a T₁ ↔ x ∈ T₁ := by simp [hx]
          have hx2 : x ∈ insert a T₂ ↔ x ∈ T₂ := by simp [hx]
          rw [← hx1, ← hx2, heq]
    rw [himg, add_sq, ih]
    ring

private lemma elemSymmC_two_of_sum_zero (n : ℕ) (δ : Fin n → ℂ)
    (hsum : Finset.sum Finset.univ δ = 0) :
    2 * elemSymmC n δ 2 = -Finset.sum Finset.univ (fun j => (δ j) ^ 2) := by
  have h := sum_sq_eq_sq_sum_add_two_elemSymmC Finset.univ δ
  rw [hsum, zero_pow two_ne_zero] at h
  change 0 = Finset.sum Finset.univ (fun j => (δ j) ^ 2) + 2 * elemSymmC n δ 2 at h
  linear_combination -h

private lemma prod_one_sub_centered (n : ℕ) (u : ℂ) (δ : Fin n → ℂ) (t : ℂ) :
    Finset.prod Finset.univ (fun j : Fin n => (1 : ℂ) - t * (u + δ j)) =
      Finset.sum (Finset.range (n + 1)) (fun k =>
        ((-1 : ℂ) ^ k * elemSymmC n δ k) * (t ^ k * (1 - t * u) ^ (n - k))) := by
  have hrew : Finset.prod Finset.univ (fun j : Fin n => (1 : ℂ) - t * (u + δ j)) =
      Finset.prod Finset.univ (fun j : Fin n => (-t * δ j) + (1 - t * u)) := by
    refine Finset.prod_congr rfl (fun j _ => by ring)
  rw [hrew, Finset.prod_add, Finset.powerset_card_disjiUnion]
  erw [Finset.sum_disjiUnion]
  rw [Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold elemSymmC
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hsdiff : (Finset.univ \ S).card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hcard]
  rw [Finset.prod_const, hsdiff]
  have hprodS : Finset.prod S (fun j => -t * δ j) = (-1 : ℂ) ^ k * t ^ k * Finset.prod S (fun j => δ j) := by
    have h1 : Finset.prod S (fun j => -t * δ j) =
        Finset.prod S (fun _ => (-1 : ℂ) * t) * Finset.prod S (fun j => δ j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun j _ => by ring)
    rw [h1, Finset.prod_const, hcard, mul_pow]
  rw [hprodS]
  ring

private lemma centered_integral_decomp (n : ℕ) (hn : 2 ≤ n) (z : Fin n → ℂ) (u : ℂ)
    (hsum : Finset.sum Finset.univ (fun j : Fin n => z j - u) = 0) :
    let δ : Fin n → ℂ := fun j => z j - u;
    ((n + 1 : ℕ) : ℂ) * intervalIntegral
      (fun t : ℝ => Finset.prod Finset.univ (fun j : Fin n => (1 : ℂ) - (t : ℂ) * z j))
      0 1 volume =
      ((n + 1 : ℕ) : ℂ) * intervalIntegral (fun t : ℝ => (1 - (t : ℂ) * u) ^ n) 0 1 volume +
        Finset.sum (Finset.Icc 2 n) (fun k =>
          ((-1 : ℂ) ^ k * elemSymmC n δ k) *
            (((n + 1 : ℕ) : ℂ) * intervalIntegral
              (fun t : ℝ => (t : ℂ) ^ k * (1 - (t : ℂ) * u) ^ (n - k)) 0 1 volume)) := by
  intro δ
  have hfun : (fun t : ℝ => Finset.prod Finset.univ (fun j : Fin n => (1 : ℂ) - (t : ℂ) * z j)) =
      fun t : ℝ => Finset.sum (Finset.range (n + 1)) (fun k =>
        ((-1 : ℂ) ^ k * elemSymmC n δ k) * ((t : ℂ) ^ k * (1 - (t : ℂ) * u) ^ (n - k))) := by
    funext t
    have hz : ∀ j : Fin n, z j = u + δ j := fun j => by dsimp only [δ]; ring
    simp_rw [hz]
    exact prod_one_sub_centered n u δ (t : ℂ)
  rw [hfun, intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    have hsplit : Finset.range (n + 1) = insert 0 (insert 1 (Finset.Icc 2 n)) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have h0 : ((n + 1 : ℕ) : ℂ) * intervalIntegral
        (fun t : ℝ => ((-1 : ℂ) ^ 0 * elemSymmC n δ 0) * ((t : ℂ) ^ 0 * (1 - (t : ℂ) * u) ^ (n - 0)))
        0 1 volume =
        ((n + 1 : ℕ) : ℂ) * intervalIntegral (fun t : ℝ => (1 - (t : ℂ) * u) ^ n) 0 1 volume := by
      congr 1
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      simp [elemSymmC_zero]
    have h1 : ((n + 1 : ℕ) : ℂ) * intervalIntegral
        (fun t : ℝ => ((-1 : ℂ) ^ 1 * elemSymmC n δ 1) * ((t : ℂ) ^ 1 * (1 - (t : ℂ) * u) ^ (n - 1)))
        0 1 volume = 0 := by
      have he1 : elemSymmC n δ 1 = 0 := by rw [elemSymmC_one]; exact hsum
      simp [he1]
    rw [h0, h1, zero_add]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [intervalIntegral.integral_const_mul]
    ring
  · intro k _
    have hc : Continuous (fun t : ℝ =>
        ((-1 : ℂ) ^ k * elemSymmC n δ k) * ((t : ℂ) ^ k * (1 - (t : ℂ) * u) ^ (n - k))) := by
      fun_prop
    exact hc.intervalIntegrable 0 1


open Polynomial

/-- Primitive construction adapted from DualsmaleOuterRescalingAndTwoScaleSplitting by han088693-debug. -/
private theorem polynomialPrimitive (D : Polynomial ℂ) :
    ∃ F : Polynomial ℂ, F.derivative = D ∧ F.eval 0 = 0 := by
  classical
  let F : Polynomial ℂ := ∑ m ∈ Finset.range (D.natDegree + 1),
    C (D.coeff m / ((m + 1 : ℕ) : ℂ)) * X ^ (m + 1)
  refine ⟨F, ?_, by simp [F, Polynomial.eval_finsetSum]⟩
  conv_rhs => rw [Polynomial.as_sum_range' D (D.natDegree + 1) (Nat.lt_succ_self _)]
  unfold F
  rw [Polynomial.derivative_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [Polynomial.derivative_C_mul_X_pow, ← Polynomial.C_mul_X_pow_eq_monomial]
  have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  congr 1
  congr 1
  field_simp


end GoldbachHighCentroid

namespace GoldbachHighCentroid

open Finset MeasureTheory Polynomial
open scoped BigOperators Interval

private theorem coeffSquare (n k : ℕ) (a : Fin n → ℂ) (hk : 2 ≤ k) (hkn : k ≤ n)
    (ha : ∑ j, a j = 0) :
    let V := ∑ j, ‖a j‖ ^ 2
    (‖elemSymmC n a k‖ / (n.choose k : ℝ)) ^ 2 * (k : ℝ) ^ k *
      (n.choose k : ℝ) ^ 2 ≤ (3 * V) ^ k := by
  dsimp only
  let V := ∑ j, ‖a j‖ ^ 2
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have h := centeredCoefficientBound n k a hk hkn ha
  change ‖elemSymmC n a k‖ ≤ (Real.exp 1 * V / (k : ℝ)) ^ ((k : ℝ) / 2) at h
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hb : 0 ≤ Real.exp 1 * V / (k : ℝ) := by positivity
  have he : ((Real.exp 1 * V / (k : ℝ)) ^ ((k : ℝ) / 2)) ^ (2 : ℕ) =
      (Real.exp 1 * V / (k : ℝ)) ^ k := by
    rw [← Real.rpow_natCast ((Real.exp 1 * V / (k : ℝ)) ^ ((k : ℝ) / 2)) 2,
      ← Real.rpow_mul hb]
    norm_num
  rw [he] at hh
  calc
    _ = ‖elemSymmC n a k‖ ^ 2 * (k : ℝ) ^ k := by field_simp [hc.ne']
    _ ≤ (Real.exp 1 * V / (k : ℝ)) ^ k * (k : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = (Real.exp 1 * V) ^ k := by rw [← mul_pow, div_mul_cancel₀ _ hkR.ne']
    _ ≤ (3 * V) ^ k := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hV) _

private theorem betaComplex (n k : ℕ) (hkn : k ≤ n) :
    ((n + 1 : ℕ) : ℂ) * ∫ t : ℝ in 0..1,
      (t : ℂ) ^ k * (1 - (t : ℂ)) ^ (n - k) = ((1 / (n.choose k : ℝ) : ℝ) : ℂ) := by
  have hf : (fun t : ℝ => (t : ℂ) ^ k * (1 - (t : ℂ)) ^ (n - k)) =
      fun t : ℝ => ((t ^ k * (1 - t) ^ (n - k) : ℝ) : ℂ) := by
    funext t
    push_cast
    rfl
  rw [hf, intervalIntegral.integral_ofReal]
  exact_mod_cast HighCentroidPhase.beta n k hkn

private theorem realEndpoint (n : ℕ) (a : Fin n → ℂ) (hn : 2 ≤ n) (ha : ∑ j, a j = 0) :
    let X := ∑ j, (a j).re ^ 2
    let Y := ∑ j, (a j).im ^ 2
    let E := ∑ k ∈ Finset.Icc 3 n, ‖elemSymmC n a k‖ / (n.choose k : ℝ)
    1 + (Y - X) / ((n : ℝ) * ((n : ℝ) - 1)) - E ≤
      (((n + 1 : ℕ) : ℂ) * ∫ t : ℝ in 0..1, ∏ j, (1 - (t : ℂ) * (1 + a j))).re := by
  dsimp only
  have h : ∑ j, (1 + a j - (1 : ℂ)) = 0 := by
    simpa only [add_sub_cancel_left] using ha
  have hsplit := centered_integral_decomp n hn (fun j => 1 + a j) 1 h
  dsimp only at hsplit
  simp only [add_sub_cancel_left, mul_one] at hsplit
  have h0 : ((n + 1 : ℕ) : ℂ) * (∫ t : ℝ in 0..1, (1 - (t : ℂ)) ^ n) = 1 := by
    simpa using betaComplex n 0 (Nat.zero_le n)
  rw [h0] at hsplit
  rw [hsplit]
  have hsplit' : Finset.Icc 2 n = insert 2 (Finset.Icc 3 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit', Finset.sum_insert (by simp), Complex.add_re, Complex.add_re]
  have h2 := elemSymmC_two_of_sum_zero n a ha
  have h2re : 2 * (elemSymmC n a 2).re = ∑ j, (a j).im ^ 2 - ∑ j, (a j).re ^ 2 := by
    have hh := congrArg Complex.re h2
    rw [Complex.neg_re, HighCentroid.sumSquareRe] at hh
    norm_num [Complex.mul_re] at hh
    linarith
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hc : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have hch' : ((n.choose 2 : ℕ) : ℝ) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
    have hnat := Nat.choose_succ_right_eq n 1
    simp only [Nat.choose_one_right] at hnat
    have hh : (n.choose 2 : ℝ) * (2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [Nat.cast_sub (by omega : 1 ≤ n)] using hh
  have hsecond :
      (((-1 : ℂ) ^ 2 * elemSymmC n a 2) *
        (((n + 1 : ℕ) : ℂ) * ∫ t : ℝ in 0..1, (t : ℂ)^2 * (1 - (t : ℂ))^(n-2))).re =
        ((∑ j, (a j).im ^ 2) - ∑ j, (a j).re ^ 2) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [betaComplex n 2 hn, neg_sq, one_pow, one_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, ← hch', ← h2re]
    field_simp
  rw [hsecond, Complex.one_re]
  have htail :
      -(∑ k ∈ Finset.Icc 3 n, ‖elemSymmC n a k‖ / (n.choose k : ℝ)) ≤
        (∑ k ∈ Finset.Icc 3 n, ((-1 : ℂ) ^ k * elemSymmC n a k) *
        (((n + 1 : ℕ) : ℂ) * ∫ t : ℝ in 0..1, (t : ℂ) ^ k * (1 - (t : ℂ)) ^ (n - k))).re := by
    rw [Complex.re_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro k hk
    rw [betaComplex n k (Finset.mem_Icc.mp hk).2]
    apply (neg_le_of_abs_le ?_)
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    ring
  linarith

/-- Integrating a polynomial derivative along a segment evaluates its primitive. -/
private theorem primitiveSegment (F : Polynomial ℂ) (x y : ℂ) :
    F.eval y - F.eval x = ∫ t : ℝ in 0..1,
      (y - x) * F.derivative.eval (x + (t : ℂ) * (y - x)) := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => F.eval (x + (t : ℂ) * (y - x)))
      ((y - x) * F.derivative.eval (x + (t : ℂ) * (y - x))) t := by
    have h₁ : HasDerivAt (fun t : ℝ => x + (t : ℂ) * (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const (y - x)).const_add x
    have hc := (Polynomial.hasDerivAt F (x + (t : ℂ) * (y - x))).comp t h₁
    rw [mul_comm] at hc
    exact hc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)]
  · simp
  · apply Continuous.intervalIntegrable
    fun_prop

private noncomputable def productPoly {n : ℕ} (a : Fin n → ℂ) : Polynomial ℂ :=
  ∏ j, (1 - Polynomial.X * Polynomial.C (1 + a j))

private theorem eval_productPoly {n : ℕ} (a : Fin n → ℂ) (x : ℂ) :
    (productPoly a).eval x = ∏ j, (1 - x * (1 + a j)) := by
  simp [productPoly, Polynomial.eval_prod]

private theorem integrateProduct {n : ℕ} (a : Fin n → ℂ) (u : ℂ)
    (F : Polynomial ℂ) (hF : F.derivative = productPoly a) (hF0 : F.eval 0 = 0) :
    F.eval u = u * ∫ t : ℝ in 0..1, ∏ j, (1 - (t : ℂ) * (u * (1 + a j))) := by
  simpa only [hF, hF0, sub_zero, zero_add, eval_productPoly, ← mul_assoc,
    intervalIntegral.integral_const_mul] using primitiveSegment F 0 u

end GoldbachHighCentroid

namespace GoldbachHighCentroid

open Finset MeasureTheory Polynomial
open scoped BigOperators Interval

private theorem geomTail (n : ℕ) (hn : 40 ≤ n) :
    ∑ k ∈ Finset.Icc (n / 2 + 1) n, (16 / 25 : ℝ) ^ (k - 2) ≤
      (16 / 25 : ℝ) ^ (n / 2 - 1) / (1 - 16 / 25) := by
  let p : ℝ := 16 / 25
  have hp : 0 < 1 - p := by norm_num [p]
  have hset : Finset.Icc (n / 2 + 1) n = Finset.Ico (n / 2 + 1) (n + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hset, Finset.sum_Ico_eq_sum_range]
  have he : ∀ i : ℕ, n / 2 + 1 + i - 2 = i + (n / 2 - 1) := by omega
  simp_rw [he, pow_add]
  rw [← Finset.sum_mul]
  change (∑ i ∈ Finset.range _, p ^ i) * p ^ (n / 2 - 1) ≤ p ^ (n / 2 - 1) / (1 - p)
  apply (le_div_iff₀ hp).mpr
  rw [mul_right_comm, geom_sum_mul_neg]
  have hpow : 0 ≤ p ^ (n + 1 - (n / 2 + 1)) := by positivity
  have hb : 1 - p ^ (n + 1 - (n / 2 + 1)) ≤ 1 := by linarith
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (pow_nonneg (by positivity) _)

private theorem geomTailConstant (m : ℕ) (hm : 19 ≤ m) :
    ((m : ℝ) + 1) * (16 / 25 : ℝ) ^ m ≤ 9 / 2000 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Nat.cast_succ, pow_succ]
    have hm' : (19 : ℝ) ≤ m := by exact_mod_cast hm
    calc
      _ = (((m : ℝ) + 1 + 1) * (16 / 25)) * (16 / 25 : ℝ) ^ m := by ring
      _ ≤ ((m : ℝ) + 1) * (16 / 25 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := ih

private theorem highSum (n : ℕ) (V : ℝ) (hn : 40 ≤ n) (hV : 0 ≤ V) (a : ℕ → ℝ)
    (ha : ∀ k, n / 2 < k → k ≤ n → a k ≤ 2 * V / (n : ℝ) * (16 / 25 : ℝ) ^ (k - 2)) :
    ∑ k ∈ Finset.Icc (n / 2 + 1) n, a k ≤ (1 / 20) * V / ((n : ℝ) * ((n : ℝ) - 1)) := by
  let p : ℝ := 16 / 25
  have hnR : (40 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : 0 < (n : ℝ) := by positivity
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hm : 19 ≤ n / 2 - 1 := by omega
  have hmc := geomTailConstant (n / 2 - 1) hm
  have hnle : (n : ℝ) - 1 ≤ 2 * ((n / 2 - 1 : ℕ) + 1 : ℝ) := by
    have hh : ((n - 1 : ℕ) : ℝ) ≤ 2 * ((n / 2 - 1 : ℕ) + 1 : ℝ) := by
      exact_mod_cast (show n - 1 ≤ 2 * ((n / 2 - 1 : ℕ) + 1) by omega)
    simpa [Nat.cast_sub (by omega : 1 ≤ n)] using hh
  have hmul := mul_le_mul_of_nonneg_right hnle (show 0 ≤ p ^ (n / 2 - 1) by positivity)
  have hcoef : 2 * ((n : ℝ) - 1) * p ^ (n / 2 - 1) ≤ (1 - p) / 20 := by
    dsimp [p] at *
    linarith
  calc
    _ ≤ ∑ k ∈ Finset.Icc (n / 2 + 1) n, 2 * V / (n : ℝ) * p ^ (k - 2) := by
      apply Finset.sum_le_sum
      intro k hk
      exact ha k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
    _ ≤ (2 * V / (n : ℝ)) * (p ^ (n / 2 - 1) / (1 - p)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (geomTail n hn) (by positivity)
    _ ≤ _ := by
      have hp : 0 < 1 - p := by norm_num [p]
      apply (le_div_iff₀ (mul_pos hnp hn1)).mpr
      calc
        _ = V * (2 * ((n : ℝ) - 1) * p ^ (n / 2 - 1) / (1 - p)) := by field_simp
        _ ≤ V * (1 / 20) := by
          apply mul_le_mul_of_nonneg_left _ hV
          exact (div_le_iff₀ hp).mpr (by linarith)
        _ = _ := by ring

private theorem segmentConstant (m : ℕ) (hm : 38 ≤ m) :
    ((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1) * (16 / 25 : ℝ) ^ m ≤ 1 / 200 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Nat.cast_succ, pow_succ]
    have hm' : (38 : ℝ) ≤ m := by exact_mod_cast hm
    calc
      _ = (((m : ℝ) + 3) * ((m : ℝ) + 2) * (16 / 25 : ℝ) ^ m) *
        (((m : ℝ) + 4) * (16 / 25)) := by ring
      _ ≤ (((m : ℝ) + 3) * ((m : ℝ) + 2) * (16 / 25 : ℝ) ^ m) * ((m : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1) * (16 / 25 : ℝ) ^ m := by ring
      _ ≤ _ := ih

private theorem segmentError (n : ℕ) (hn : 40 ≤ n) (a : Fin n → ℂ) (u : ℂ) (V : ℝ)
    (hV : 0 ≤ V) (hu : ‖1 - u‖ ^ 2 ≤ (1 / 5 : ℝ))
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖∏ j, (1 - (1 + (t : ℂ) * (u - 1)) * (1 + a j))‖ ≤ 2 * V * (16 / 25 : ℝ) ^ (n - 2))
    (F : Polynomial ℂ) (hF : F.derivative = productPoly a) :
    ‖((n + 1 : ℕ) : ℂ) * (F.eval u - F.eval 1)‖ ≤
      (1 / 100) * V / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hnR : (40 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  have hu' : ‖u - 1‖ ≤ 1 := by
    rw [norm_sub_rev]
    nlinarith [norm_nonneg (1 - u)]
  have h := primitiveSegment F 1 u
  rw [hF] at h
  simp only [eval_productPoly] at h
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := 2 * V * (16 / 25 : ℝ) ^ (n - 2))
    (f := fun t : ℝ => (u - 1) * ∏ j, (1 - (1 + (t : ℂ) * (u - 1)) * (1 + a j))) (by
      intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le zero_le_one] at ht
        exact ⟨ht.1.le, ht.2⟩
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu').trans (hB t ht'))
  norm_num only [sub_zero, abs_one, mul_one] at hi
  have hc := segmentConstant (n - 2) (by omega)
  rw [Nat.cast_sub (by omega : 2 ≤ n)] at hc
  have hc' : ((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1) * (16 / 25 : ℝ) ^ (n - 2) ≤
      1 / 200 := by convert hc using 1; ring
  rw [norm_mul, Complex.norm_natCast, Nat.cast_add, Nat.cast_one, h]
  apply le_trans (mul_le_mul_of_nonneg_left hi (by positivity))
  apply (le_div_iff₀ hden).mpr
  calc
    _ = (2 * V) * (((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1) * (16 / 25 : ℝ) ^ (n - 2)) := by ring
    _ ≤ (2 * V) * (1 / 200) := mul_le_mul_of_nonneg_left hc' (by positivity)
    _ = _ := by ring

end GoldbachHighCentroid

namespace GoldbachHighCentroid

open Finset MeasureTheory Polynomial
open scoped BigOperators Interval

private theorem regimeBounds {n : ℕ} {R : ℝ}
    (h : (842 ≤ n + 1 ∧ (915 : ℝ) / 1000 ≤ R) ∨ (498 ≤ n + 1 ∧ (93 : ℝ) / 100 ≤ R) ∨
      (219 ≤ n + 1 ∧ (95 : ℝ) / 100 ≤ R) ∨ (87 ≤ n + 1 ∧ (97 : ℝ) / 100 ≤ R) ∨
      (41 ≤ n + 1 ∧ (985 : ℝ) / 1000 ≤ R)) :
    40 ≤ n ∧ 9 / 10 ≤ R ∧ 1 - R ^ 2 ≤ R ^ 2 / 5 ∧ 1 - R ^ 2 ≤ R ^ 2 * ((n : ℝ) / 1250) := by
  have promote (m : ℕ) (q : ℝ) (hm : 40 ≤ m) (hmn : m ≤ n)
      (hq : 9 / 10 ≤ q) (hqR : q ≤ R)
      (h₁ : 1 - q ^ 2 ≤ q ^ 2 / 5) (h₂ : 1 - q ^ 2 ≤ q ^ 2 * ((m : ℝ) / 1250)) :
      40 ≤ n ∧ 9 / 10 ≤ R ∧ 1 - R ^ 2 ≤ R ^ 2 / 5 ∧ 1 - R ^ 2 ≤ R ^ 2 * ((n : ℝ) / 1250) := by
    have hq0 : 0 ≤ q := by linarith
    have hq2 : q ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hq0 hqR 2
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    refine ⟨hm.trans hmn, hq.trans hqR, by linarith, ?_⟩
    refine (show 1 - R ^ 2 ≤ 1 - q ^ 2 by linarith).trans (h₂.trans ?_)
    gcongr
  rcases h with H | H | H | H | H
  · exact promote 841 (915/1000) (by decide) (by omega) (by norm_num) H.2 (by norm_num) (by norm_num)
  · exact promote 497 (93/100) (by decide) (by omega) (by norm_num) H.2 (by norm_num) (by norm_num)
  · exact promote 218 (95/100) (by decide) (by omega) (by norm_num) H.2 (by norm_num) (by norm_num)
  · exact promote 86 (97/100) (by decide) (by omega) (by norm_num) H.2 (by norm_num) (by norm_num)
  · exact promote 40 (985/1000) (by decide) (by omega) (by norm_num) H.2 (by norm_num) (by norm_num)

private theorem inverseEndpoint {R : ℝ} {z : ℂ} (hR : 0 < R) (hRe : R ≤ z.re)
    (hz : ‖z‖ ≤ 1) :
    let u := (R : ℂ) / z
    ‖u‖ = R / ‖z‖ ∧ ‖u‖ ≤ 1 ∧ ‖1 - u‖ ^ 2 ≤ 1 - R ^ 2 := by
  intro u
  have hρ : R ≤ ‖z‖ := hRe.trans (Complex.re_le_norm _)
  have hρ0 : 0 < ‖z‖ := hR.trans_le hρ
  have hz0 : z ≠ 0 := norm_pos_iff.mp hρ0
  have hu : ‖u‖ = R / ‖z‖ := by
    dsimp only [u]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  refine ⟨hu, hu.trans_le ((div_le_one hρ0).mpr hρ), ?_⟩
  have he : 1 - u = (z - (R : ℂ)) / z := by
    dsimp only [u]
    field_simp
  have hsq : ‖z - (R : ℂ)‖ ^ 2 = ‖z‖ ^ 2 - 2 * R * z.re + R ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero]
    ring
  have hm : 0 ≤ R * (z.re - R) := mul_nonneg hR.le (sub_nonneg.mpr hRe)
  have hρ2 : ‖z‖ ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 1 + ‖z‖ by positivity)]
  have hh : ‖z‖ ^ 2 - 2 * R * z.re + R ^ 2 ≤ (1 - R ^ 2) * ‖z‖ ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg R) (sub_nonneg.mpr hρ2)]
  rw [he, norm_div, div_pow, hsq]
  exact (div_le_iff₀ (by positivity)).mpr hh

private theorem closeNumerically {n : ℕ} (hn : 40 ≤ n) {A X Y r g : ℝ}
    (hA : 0 ≤ A) (hY : 0 ≤ Y) (hpos : 0 < A + Y)
    (hvar : X ≤ 3 * (n : ℝ) * A) (hr : 9 / 10 ≤ r) (hrA : 1 - r = r * A)
    (hg : 1 + (Y - X) / ((n : ℝ) * ((n : ℝ) - 1)) -
      (96 / 100) * (X + Y) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ g) : r < g := by
  have hnR : (40 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by positivity
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  let D := (n : ℝ) * ((n : ℝ) - 1)
  have hD : 0 < D := mul_pos hn0 hn1
  have hXA : X / D ≤ A / 10 := by
    apply (div_le_iff₀ hD).mpr
    have ht := mul_nonneg (show 0 ≤ (n : ℝ) - 31 by linarith) (show 0 ≤ (n : ℝ) * A by positivity)
    dsimp [D]
    nlinarith
  have har : (9 / 10 : ℝ) * A ≤ r * A := mul_le_mul_of_nonneg_right hr hA
  have hyD : 0 ≤ Y / D := div_nonneg hY hD.le
  have hs : 0 < (7 / 10 : ℝ) * A + (4 / 100) * (Y / D) := by
    by_cases h : A = 0
    · have : 0 < Y := by linarith
      rw [h, mul_zero, zero_add]
      positivity
    · have : 0 < A := lt_of_le_of_ne hA (Ne.symm h)
      positivity
  change 1 + (Y - X) / D - (96 / 100) * (X + Y) / D ≤ g at hg
  rw [sub_div, mul_div_assoc, add_div] at hg
  linarith

end GoldbachHighCentroid

namespace GoldbachHighCentroid

open Finset MeasureTheory Polynomial
open scoped BigOperators Interval

private theorem coefficientError (n : ℕ) (hn : 40 ≤ n) (a : Fin n → ℂ)
    (ha : ∑ j, a j = 0) (V : ℝ) (hV : V = ∑ j, ‖a j‖ ^ 2)
    (hv₁ : V ≤ (n : ℝ) / 5) (hv₂ : V ≤ (n : ℝ) ^ 2 / 1250) :
    ∑ k ∈ Finset.Icc 3 n, ‖elemSymmC n a k‖ / (n.choose k : ℝ) ≤
      (95 / 100) * V / ((n : ℝ) * ((n : ℝ) - 1)) := by
  let c := fun k => ‖elemSymmC n a k‖ / (n.choose k : ℝ)
  have hV₀ : 0 ≤ V := by
    rw [hV]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hl := HighCentroidLow.lowSum n V c hn hV₀ hv₁ hv₂
    (fun _ _ _ => by dsimp [c]; positivity)
    (fun k hk hkn => by rw [hV]; exact coeffSquare n k a (by omega) (by omega) ha)
  have hv₁' : ∑ j, ‖a j‖ ^ 2 ≤ (n : ℝ) / 5 := by simpa only [hV] using hv₁
  have hh := highSum n V hn hV₀ c fun k hk hkn => by
    have he := HighCentroid.highCoefficientBound a (by omega) hkn hk hv₁'
    simpa [c, elemSymmC, hV] using he
  have hs : Finset.Icc 3 n = Finset.Icc 3 (n / 2) ∪ Finset.Icc (n / 2 + 1) n := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hd : Disjoint (Finset.Icc 3 (n / 2)) (Finset.Icc (n / 2 + 1) n) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_Icc]
    omega
  change ∑ k ∈ Finset.Icc 3 n, c k ≤ _
  rw [hs, Finset.sum_union hd]
  calc
    _ ≤ (9 / 10) * V / ((n : ℝ) * ((n : ℝ) - 1)) +
        (1 / 20) * V / ((n : ℝ) * ((n : ℝ) - 1)) := add_le_add hl hh
    _ = _ := by ring

private theorem lowerIntegral (n : ℕ) (hn : 40 ≤ n) (a : Fin n → ℂ)
    (ha : ∑ j, a j = 0) (u : ℂ) (hu : ‖u‖ ≤ 1)
    (hu₁ : ‖1 - u‖ ^ 2 ≤ 1 / 5) (huV : ‖1 - u‖ ^ 2 ≤ ∑ j, ‖a j‖ ^ 2)
    (hv₁ : ∑ j, ‖a j‖ ^ 2 ≤ (n : ℝ) / 5) (hv₂ : ∑ j, ‖a j‖ ^ 2 ≤ (n : ℝ) ^ 2 / 1250)
    (F : Polynomial ℂ) (hF : F.derivative = productPoly a) (hF0 : F.eval 0 = 0) :
    let X := ∑ j, (a j).re ^ 2
    let Y := ∑ j, (a j).im ^ 2
    1 + (Y - X) / ((n : ℝ) * ((n : ℝ) - 1)) -
      (96 / 100) * (X + Y) / ((n : ℝ) * ((n : ℝ) - 1)) ≤
      (((n + 1 : ℕ) : ℂ) * F.eval u).re := by
  intro X Y
  let V := ∑ j, ‖a j‖ ^ 2
  let D := (n : ℝ) * ((n : ℝ) - 1)
  let d := ((n + 1 : ℕ) : ℂ)
  have hV : V = X + Y := HighCentroid.sumNormSqParts a
  have hV₀ : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh := coefficientError n hn a ha V rfl hv₁ hv₂
  have ho := integrateProduct a 1 F hF hF0
  simp only [one_mul] at ho
  have hre := realEndpoint n a (by omega) ha
  rw [← ho] at hre
  have hs := segmentError n hn a u V hV₀ hu₁
    (HighCentroid.segmentProductBound hn a ha u hu hu₁ huV hv₁) F hF
  have hs' := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hs)
  have hsub : (d * (F.eval u - F.eval 1)).re = (d * F.eval u).re - (d * F.eval 1).re := by
    rw [mul_sub, Complex.sub_re]
  rw [hsub] at hs'
  change 1 + (Y - X) / D - _ ≤ (d * F.eval 1).re at hre
  change 1 + (Y - X) / D - (96 / 100) * (X + Y) / D ≤ (d * F.eval u).re
  rw [← hV]
  calc
    _ = 1 + (Y - X) / D - (95 / 100) * V / D - (1 / 100) * V / D := by ring
    _ ≤ _ := by linarith

end GoldbachHighCentroid

namespace GoldbachHighCentroid

open Finset MeasureTheory Polynomial
open scoped BigOperators Interval

private theorem thirdPart (n : ℕ) (w : Fin n → ℂ) (k₀ : Fin n) (hn : 6 ≤ n)
    (hw : ∀ j, ‖w j‖ ≤ 1) (hex : ∃ j, ‖w j‖ = 1) (him : (∑ j : Fin n, w j).im = 0)
    (hmax : ∀ j : Fin n, (w j).re ≤ (w k₀).re) :
    let d : ℕ := n + 1
    let R : ℝ := ((∑ j : Fin n, w j) / (n : ℂ)).re
    R < 1 →
      ((842 ≤ d ∧ (915 : ℝ) / 1000 ≤ R) ∨ (498 ≤ d ∧ (93 : ℝ) / 100 ≤ R) ∨
        (219 ≤ d ∧ (95 : ℝ) / 100 ≤ R) ∨ (87 ≤ d ∧ (97 : ℝ) / 100 ≤ R) ∨
        (41 ≤ d ∧ (985 : ℝ) / 1000 ≤ R)) →
      (1 : ℝ) < ‖(d : ℂ) * ∫ t in (0 : ℝ)..1, ∏ j : Fin n, (1 - (t : ℂ) * (w j / w k₀))‖ := by
  intro d R hRlt hreg
  obtain ⟨hn₄₀, hRmin, hreg₁, hreg₂⟩ := regimeBounds hreg
  have hR : 0 < R := by linarith
  have hR2 : 0 < R ^ 2 := by positivity
  let a : Fin n → ℂ := fun j => w j / (R : ℂ) - 1
  let u : ℂ := (R : ℂ) / w k₀
  let ρ : ℝ := ‖w k₀‖
  let A : ℝ := (ρ - R) / R
  let r : ℝ := ‖u‖
  let V : ℝ := ∑ j, ‖a j‖ ^ 2
  let X : ℝ := ∑ j, (a j).re ^ 2
  let Y : ℝ := ∑ j, (a j).im ^ 2
  obtain ⟨ha, hV, hX, hA, hpos⟩ := HighCentroid.normalizedEstimates n w k₀ hn hw hex him hmax hRmin hRlt
  change ∑ j, a j = 0 at ha
  change V ≤ (n : ℝ) * (1 - R ^ 2) / R ^ 2 at hV
  change X ≤ 3 * (n : ℝ) * A at hX
  change 0 ≤ A at hA
  change 0 < A + Y at hpos
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmean : ∑ j : Fin n, (w j).re = (n : ℝ) * R := by
    change ∑ j : Fin n, (w j).re = (n : ℝ) * ((∑ j : Fin n, w j) / (n : ℂ)).re
    rw [Complex.div_natCast_re, Complex.re_sum, mul_div_cancel₀ _ hnR.ne']
  have hmaxR : R ≤ (w k₀).re := by
    apply le_of_mul_le_mul_left _ hnR
    rw [← hmean]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hmax j)
  have hρR : R ≤ ρ := hmaxR.trans (Complex.re_le_norm _)
  have hρ0 : 0 < ρ := hR.trans_le hρR
  have hρ1 : ρ ≤ 1 := hw k₀
  have hw₀ : w k₀ ≠ 0 := norm_pos_iff.mp hρ0
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  obtain ⟨hr, hu, hdist⟩ := inverseEndpoint hR hmaxR hρ1
  change r = R / ρ at hr
  change ‖u‖ ≤ 1 at hu
  change ‖1 - u‖ ^ 2 ≤ 1 - R ^ 2 at hdist
  have hrR : R ≤ r := by
    rw [hr]
    exact (le_div_iff₀ hρ0).mpr (by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hρ1)])
  have hr0 : 0 < r := hR.trans_le hrR
  have hrA : 1 - r = r * A := by
    rw [hr]
    dsimp only [A]
    field_simp [hρ0.ne', hR.ne']
  have hρsq : R ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hR.le (hρR.trans hρ1) 2
  have hu₁ : ‖1 - u‖ ^ 2 ≤ 1 / 5 := hdist.trans (by linarith)
  have hv₁ : V ≤ (n : ℝ) / 5 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mpr
    have hq := mul_le_mul_of_nonneg_left hreg₁ hnR.le
    have hV' := (le_div_iff₀ hR2).mp hV
    apply le_of_mul_le_mul_right _ hR2
    nlinarith
  have hv₂ : V ≤ (n : ℝ) ^ 2 / 1250 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1250)).mpr
    have hq := mul_le_mul_of_nonneg_left hreg₂ hnR.le
    have hV' := (le_div_iff₀ hR2).mp hV
    apply le_of_mul_le_mul_right _ hR2
    nlinarith
  have hmul (j : Fin n) : u * (1 + a j) = w j / w k₀ := by
    dsimp only [u, a]
    field_simp [hw₀, hRC]
    ring
  have he : 1 - u = u * a k₀ := by
    have heq := hmul k₀
    rw [div_self hw₀] at heq
    linear_combination -heq
  have huV : ‖1 - u‖ ^ 2 ≤ V := by
    rw [he, norm_mul, mul_pow]
    have hus : ‖u‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg u) hu 2
    exact (mul_le_of_le_one_left (sq_nonneg _) hus).trans
      (Finset.single_le_sum (f := fun j => ‖a j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k₀))
  obtain ⟨F, hF, hF0⟩ := polynomialPrimitive (productPoly a)
  have hg := lowerIntegral n hn₄₀ a ha u hu hu₁ huV hv₁ hv₂ F hF hF0
  have hgt := closeNumerically hn₄₀ hA
    (show 0 ≤ Y from Finset.sum_nonneg fun _ _ => sq_nonneg _)
    hpos hX (hRmin.trans hrR) hrA hg
  have hnorm := hgt.trans_le (Complex.re_le_norm _)
  have hFu := integrateProduct a u F hF hF0
  simp_rw [hmul] at hFu
  change r < ‖(d : ℂ) * F.eval u‖ at hnorm
  rw [hFu, mul_left_comm, norm_mul] at hnorm
  change r < r * _ at hnorm
  exact (lt_mul_iff_one_lt_right hr0).mp hnorm

end GoldbachHighCentroid

theorem Conjectures.Goldbach.DualsmaleFullplaneLyapunovHighCentroid : ((∀ (n : ℕ) (w : Fin n → ℂ) (k₀ : Fin n), 6 ≤ n → (∀ j, ‖w j‖ ≤ 1) → (∃ j, ‖w j‖ = 1) → (∑ j : Fin n, w j).im = 0 → (0 : ℝ) < ((∑ j : Fin n, w j) / (n : ℂ)).re → ((∑ j : Fin n, w j) / (n : ℂ)).re < 1 → (∀ j : Fin n, (w j).re ≤ (w k₀).re) → let R : ℝ := ((∑ j : Fin n, w j) / (n : ℂ)).re; let ρ₀ : ℝ := ‖w k₀‖; let A : ℝ := (ρ₀ - R) / R; let σx2 : ℝ := ∑ j : Fin n, ((w j).re - R) ^ 2; let σy2 : ℝ := ∑ j : Fin n, (w j).im ^ 2; let B : ℝ := σy2 / (ρ₀ ^ 2 * (n : ℝ) * ((n : ℝ) - 1)); 0 ≤ A ∧ 0 ≤ B ∧ 0 < A + B ∧ σx2 / ρ₀ ^ 2 ≤ (2 * (1 + R) / R) * (n : ℝ) * A) ∧ (∀ (n : ℕ) (r rstar θ : ℝ), 6 ≤ n → 0 < rstar → rstar ≤ r → r ≤ 1 → |θ| ≤ Real.pi / 2 → let sstar : ℝ := Real.sqrt (1 - rstar ^ 2); ‖(1 : ℂ) - (r : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))‖ ≤ sstar → let d : ℕ := n + 1; let I2r : ℝ := (d : ℝ) * ∫ t in (0 : ℝ)..1, t ^ 2 * (1 - r * t) ^ (n - 2); let I2u : ℂ := (d : ℂ) * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ 2 * (1 - (r : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))) * (t : ℂ)) ^ (n - 2); (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ I2r ∧ ‖Complex.exp (-(3 * Complex.I * (θ : ℂ))) * I2u - (I2r : ℂ)‖ ≤ ((6 / (1 - sstar) ^ 3 + 6 / (1 - sstar) ^ 4) * |θ|) / ((n : ℝ) * ((n : ℝ) - 1))) ∧ (∀ (n : ℕ) (w : Fin n → ℂ) (k₀ : Fin n), 6 ≤ n → (∀ j, ‖w j‖ ≤ 1) → (∃ j, ‖w j‖ = 1) → (∑ j : Fin n, w j).im = 0 → (∀ j : Fin n, (w j).re ≤ (w k₀).re) → let d : ℕ := n + 1; let R : ℝ := ((∑ j : Fin n, w j) / (n : ℂ)).re; R < 1 → ((842 ≤ d ∧ (915 : ℝ) / 1000 ≤ R) ∨ (498 ≤ d ∧ (93 : ℝ) / 100 ≤ R) ∨ (219 ≤ d ∧ (95 : ℝ) / 100 ≤ R) ∨ (87 ≤ d ∧ (97 : ℝ) / 100 ≤ R) ∨ (41 ≤ d ∧ (985 : ℝ) / 1000 ≤ R)) → (1 : ℝ) < ‖(d : ℂ) * ∫ t in (0 : ℝ)..1, ∏ j : Fin n, (1 - (t : ℂ) * (w j / w k₀))‖)) := by
  exact ⟨HighCentroid.firstPart, HighCentroidPhase.secondPart, GoldbachHighCentroid.thirdPart⟩
