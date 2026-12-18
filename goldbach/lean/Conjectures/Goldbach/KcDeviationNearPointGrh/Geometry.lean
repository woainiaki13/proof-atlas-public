import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace KcNearPointGeometry

theorem shift_le_quarter {d r : ℕ} {h : ℝ} (hd : 0 < d) (hh : 0 ≤ h)
    (hr : (r : ℝ) ≤ 2 * ((2 : ℝ) ^ (-(d : ℝ) - 3) * h) ^ (1 / (d : ℝ))) :
    2 * (r : ℝ) ^ d ≤ h / 4 := by
  have h2 : (2 : ℝ) ^ (-(d : ℝ) - 3) = 1 / (2 ^ d * 8) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
    ring
  set c := (2 : ℝ) ^ (-(d : ℝ) - 3) * h with hc
  have hc' : c = h / (2 ^ d * 8) := by rw [hc, h2]; ring
  have hc0 : 0 ≤ c := by rw [hc']; positivity
  set Y := c ^ (1 / (d : ℝ)) with hY
  have hYd : Y ^ d = c := by
    rw [hY, one_div]
    exact Real.rpow_inv_natCast_pow hc0 (Nat.ne_of_gt hd)
  have e1 := pow_le_pow_left₀ (a := (r : ℝ)) (b := 2 * Y) (by positivity) hr d
  rw [mul_pow, hYd, hc'] at e1
  have e2 : (2 : ℝ) ^ d * (h / (2 ^ d * 8)) = h / 8 := by field_simp
  linarith

theorem shift_lt_centre {d r M : ℕ} {h : ℝ}
    (hM : 0 < M) (hm : h ≤ (M : ℝ) / 10) (hr : 2 * (r : ℝ) ^ d ≤ h / 4) :
    2 * r ^ d < M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have e : (2 : ℝ) * (r : ℝ) ^ d < (M : ℝ) := by linarith
  exact_mod_cast e

theorem minus_toNat (M r d : ℕ) :
    ((M : ℤ) - 2 * (r : ℤ) ^ d).toNat = M - 2 * r ^ d := by
  rw [show (2 : ℤ) * (r : ℤ) ^ d = ((2 * r ^ d : ℕ) : ℤ) by push_cast; ring]
  exact Int.toNat_sub _ _

theorem plus_toNat (M r d : ℕ) :
    ((M : ℤ) + 2 * (r : ℤ) ^ d).toNat = M + 2 * r ^ d := by
  rw [show (M : ℤ) + 2 * (r : ℤ) ^ d = ((M + 2 * r ^ d : ℕ) : ℤ) by push_cast; ring]
  exact Int.toNat_natCast _

theorem shift_properties {M r d : ℕ} (he : Even M) (hr : 2 * r ^ d < M) :
    0 < M - 2 * r ^ d ∧ Even (M - 2 * r ^ d) ∧
    0 < M + 2 * r ^ d ∧ Even (M + 2 * r ^ d) ∧
    ((M - 2 * r ^ d : ℕ) : ℤ) = (M : ℤ) - 2 * (r : ℤ) ^ d := by
  obtain ⟨k, hk⟩ := he
  refine ⟨by omega, ⟨k - r ^ d, by omega⟩, by omega, ⟨k + r ^ d, by omega⟩, ?_⟩
  push_cast [Nat.cast_sub hr.le] <;> rfl

theorem plus_injective (M : ℕ) {d : ℕ} (hd : 0 < d) :
    Function.Injective (fun r : ℕ => M + 2 * r ^ d) := by
  intro r s hrs
  change M + 2 * r ^ d = M + 2 * s ^ d at hrs
  have hpow : r ^ d = s ^ d := by omega
  exact (Nat.pow_left_inj (Nat.ne_of_gt hd)).mp hpow

theorem minus_injOn (M : ℕ) {d : ℕ} (hd : 0 < d) :
    Set.InjOn (fun r : ℕ => M - 2 * r ^ d) {r | 2 * r ^ d ≤ M} := by
  intro r hr s hs hrs
  change 2 * r ^ d ≤ M at hr
  change 2 * s ^ d ≤ M at hs
  change M - 2 * r ^ d = M - 2 * s ^ d at hrs
  apply plus_injective M hd
  change M + 2 * r ^ d = M + 2 * s ^ d
  omega

end KcNearPointGeometry