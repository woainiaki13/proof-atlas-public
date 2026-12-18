import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

open scoped BigOperators
open Nat

namespace KcNearPointSelbergNormalizer

-- Squarefree harmonic argument adapted from MertensGonekHejhalNegativeMomentsBarrier Mollifier.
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


theorem log_le_selberg_normalizer (B : ℕ) :
    Real.log (B : ℝ) / 3 ≤
      ∑ t ∈ (Finset.Icc 1 B).filter Squarefree, (1 : ℝ) / t.totient := by
  have hp : (∑ n ∈ Finset.Icc 1 B, (ArithmeticFunction.moebius n : ℝ)^2/n) =
      ∑ n ∈ (Finset.Icc 1 B).filter Squarefree, (1 : ℝ) / n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : Squarefree n
    · rw [ite_eq_left hn, ← Int.cast_pow, ArithmeticFunction.moebius_sq_eq_one_of_squarefree hn]
      simp
    · simp [hn, ArithmeticFunction.moebius_eq_zero_of_not_squarefree]
  refine (squarefree_harmonic B).trans ?_
  rw [hp]
  apply Finset.sum_le_sum
  intro n hn
  have hn0 : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  have hφ : 0 < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn0
  exact one_div_le_one_div_of_le hφ (by exact_mod_cast Nat.totient_le n)

theorem log_weight_over_normalizer {Y beta : ℝ} (hY : 2 ≤ Y) (hb : 0 < beta)
    (hscale : 4 ≤ Y^beta) :
    Real.log (2*Y) ≤ (12/beta) *
      ∑ t ∈ (Finset.Icc 1 ⌊Y^beta⌋₊).filter Squarefree, (1 : ℝ)/t.totient := by
  let X := Y^beta
  let B : ℕ := ⌊X⌋₊
  have hX : 4 ≤ X := hscale
  have hX0 : 0 < X := by linarith
  have hBlt : X < (B : ℝ)+1 := Nat.lt_floor_add_one X
  have hBX : X/2 ≤ (B : ℝ) := by linarith
  have hs : Real.sqrt X ≤ X/2 := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · linarith
    · nlinarith only [mul_nonneg (show 0 ≤ X from hX0.le) (show 0 ≤ X-4 by linarith)]
  have hsB : Real.sqrt X ≤ (B : ℝ) := hs.trans hBX
  have hlogB := Real.log_le_log (Real.sqrt_pos.mpr hX0) hsB
  rw [Real.log_sqrt hX0.le] at hlogB
  have hlogX : Real.log X = beta * Real.log Y := by
    exact Real.log_rpow (by linarith) _
  rw [hlogX] at hlogB
  have hG := log_le_selberg_normalizer B
  have hlog2 : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hY
  rw [Real.log_mul (by norm_num) (by linarith : Y ≠ 0)]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hb).mpr
  nlinarith only [hlogB,hG,mul_le_mul_of_nonneg_right hlog2 hb.le]

end KcNearPointSelbergNormalizer