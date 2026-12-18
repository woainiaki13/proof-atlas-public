import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The binomial rank cap with the arithmetic degree schedule

The signal dimension is D = 2r. The positive integer h satisfies
2^h ≤ x < 2^(h+1), so D ≤ 2 A n 2^h. The implemented degree is the
integer ceiling of C n / h. All logarithms used to specify integer schedules
below are the natural-number base-two ceiling logarithm.
-/

open scoped BigOperators

namespace SeparatedGMM.RankCost

private theorem choose_tilt {m l B q : ℕ} (hl : l ≤ m) (hB : 0 < B) (hm : m ≤ B * q) :
    m.choose l ≤ 4 ^ q * B ^ l := by
  have hb : 0 < (B : ℝ) := by exact_mod_cast hB
  let t := (B : ℝ)⁻¹
  have ht : 0 ≤ t := (inv_pos.mpr hb).le
  have hterm : t ^ l * (m.choose l : ℝ) ≤ (t + 1) ^ m := by
    rw [add_pow]
    simp only [one_pow, mul_one]
    exact Finset.single_le_sum (f := fun i ↦ t ^ i * (m.choose i : ℝ))
      (fun i _ ↦ mul_nonneg (pow_nonneg ht _) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (by omega))
  have hmt : (m : ℝ) * t ≤ (q : ℝ) := by
    dsimp [t]
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ hb).2
    exact_mod_cast hm.trans_eq (Nat.mul_comm B q)
  have hexp : Real.exp 1 ≤ 4 := by
    have hex := Real.exp_bound' (x := 1) (n := 1) (by norm_num) le_rfl (by decide)
    norm_num at hex
    linarith
  have hscale : (t + 1) ^ m ≤ (4 : ℝ) ^ q := calc
    _ ≤ (Real.exp t) ^ m :=
      pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp t) m
    _ = Real.exp (m * t) := (Real.exp_nat_mul t m).symm
    _ ≤ Real.exp (q : ℝ) := Real.exp_le_exp.mpr hmt
    _ = (Real.exp 1) ^ q := by simpa using Real.exp_nat_mul (1 : ℝ) q
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hexp q
  have h := hterm.trans hscale
  have hre : (m.choose l : ℝ) ≤ 4 ^ q * (B : ℝ) ^ l := by
    change ((B : ℝ)⁻¹) ^ l * (m.choose l : ℝ) ≤ 4 ^ q at h
    rw [inv_pow, mul_comm, ← div_eq_mul_inv] at h
    exact (div_le_iff₀ (pow_pos hb _)).mp h
  exact_mod_cast hre

/-- Integer ceiling used by the loop that selects the least degree meeting
the Hermite-tail requirement. -/
def degree (C n h : ℕ) := (C * n + h - 1) / h

theorem degree_spec {C n h : ℕ} (hh : 0 < h) :
    C * n ≤ degree C n h * h ∧ degree C n h * h ≤ C * n + h - 1 := by
  unfold degree
  have hq := Nat.div_add_mod (C * n + h - 1) h
  have hr := Nat.mod_lt (C * n + h - 1) hh
  rw [Nat.mul_comm h] at hq
  exact ⟨by omega, Nat.div_mul_le_self _ _⟩

/-- The ceiling is the least integer whose multiple of h reaches the target. -/
theorem degree_le_iff {C n h m : ℕ} (hh : 0 < h) :
    degree C n h ≤ m ↔ C * n ≤ m * h := by
  have hs := degree_spec (C := C) (n := n) hh
  constructor
  · exact fun hm ↦ hs.1.trans (Nat.mul_le_mul_right _ hm)
  · intro hm
    by_contra! hn
    have hmul := Nat.mul_le_mul_right h (show m + 1 ≤ degree C n h by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

/-- Explicit dyadic exponent for one binomial. Its dependence on the design
constant A is through clog 2 A, which permits the final mask union bound. -/
def rankExponent (C A : ℕ) := 2 * (C + 3) + (Nat.clog 2 A + 1) * (C + 1)

theorem choose_bound {C A n h D : ℕ} (hh : 0 < h) (hhn : h ≤ n)
    (hD : D ≤ 2 * A * n * 2 ^ h) :
    (D + degree C n h).choose (degree C n h) ≤ 2 ^ (rankExponent C A * n) := by
  let a := Nat.clog 2 A
  let B := 2 ^ (a + h)
  let l := degree C n h
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : A ≤ 2 ^ a := Nat.le_pow_clog (by decide) A
  have hlh : l * h ≤ (C + 1) * n := by
    have hs := (degree_spec (C := C) (n := n) hh).2
    dsimp [l]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hl : l ≤ (C + 1) * n := le_trans (Nat.le_mul_of_pos_right l hh) hlh
  have hDim : D ≤ B * (2 * n) := calc
    D ≤ _ := hD
    _ ≤ 2 * 2 ^ a * n * 2 ^ h := by gcongr
    _ = B * (2 * n) := by dsimp [B]; rw [pow_add]; ring
  have hm : D + l ≤ B * ((C + 3) * n) := by
    have hbl := le_trans hl (Nat.le_mul_of_pos_left ((C + 1) * n) hB)
    nlinarith only [hDim, hbl]
  have htilt := choose_tilt (m := D + l) (l := l) (by omega) hB hm
  change (D + l).choose l ≤ _
  apply htilt.trans
  change 4 ^ ((C + 3) * n) * (2 ^ (a + h)) ^ l ≤ _
  rw [show 4 = (2 : ℕ) ^ 2 by decide, ← pow_mul, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  change 2 * ((C + 3) * n) + (a + h) * l ≤ (2 * (C + 3) + (a + 1) * (C + 1)) * n
  nlinarith only [hlh, Nat.mul_le_mul_left a hl]

/-- The complete rank cap M, including all ordered label pairs and the
additive safety margin. -/
def rankCap (C n h D k : ℕ) :=
  2 * k ^ 2 * (D + degree C n h).choose (degree C n h) + 2

theorem rankCap_dyadic {C A n h D k : ℕ} (hh : 0 < h) (hhn : h ≤ n)
    (hD : D ≤ 2 * A * n * 2 ^ h) (hk : k ≤ 2 ^ n) :
    rankCap C n h D k ≤ 2 ^ ((rankExponent C A + 4) * n) := by
  let E := rankExponent C A
  have hb := choose_bound (C := C) (A := A) hh hhn hD
  have hp : 0 < (2 ^ n) ^ 2 * 2 ^ (E * n) := by positivity
  calc
    rankCap C n h D k ≤ 2 * (2 ^ n) ^ 2 * 2 ^ (E * n) + 2 := by
      unfold rankCap
      gcongr
    _ ≤ 4 * (2 ^ n) ^ 2 * 2 ^ (E * n) := by linarith
    _ = 2 ^ (2 + n * 2 + E * n) := by
      rw [show 4 = (2 : ℕ) ^ 2 by decide, ← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [E]; nlinarith)

theorem ceil_log_rounding {P : ℕ} (hP : 1 < P) : 2 ^ Nat.clog 2 P ≤ 2 * P := by
  have hp := Nat.pow_pred_clog_lt_self (b := 2) (by decide) hP
  have hg := Nat.clog_pos (b := 2) (by decide) hP
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
  rw [hj] at hp ⊢
  simp only [Nat.pred_succ] at hp
  rw [pow_succ]
  omega

/-- Fixed polynomial in the public size P = sR. The prerequisites express
the dyadic grid: 2^h ≤ k ≤ P and D ≤ 2 A n 2^h, with
n = C₀ ceil(log₂ P). The exponent is explicit and independent of the inputs
P, D, h and k. -/
theorem rankCap_polynomial {C A C₀ P h D k : ℕ} (hC₀ : 0 < C₀) (hP : 1 < P)
    (hh : 0 < h) (hhk : 2 ^ h ≤ k) (hkP : k ≤ P)
    (hD : D ≤ 2 * A * (C₀ * Nat.clog 2 P) * 2 ^ h) :
    rankCap C (C₀ * Nat.clog 2 P) h D k ≤
      (2 * P) ^ (C₀ * (rankExponent C A + 4)) := by
  let n := C₀ * Nat.clog 2 P
  have hk : k ≤ 2 ^ n := hkP.trans <| (Nat.le_pow_clog (by decide) P).trans <|
    Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hC₀)
  have hhn : h ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hhk.trans hk)
  apply (rankCap_dyadic (C := C) hh hhn hD hk).trans
  calc
    2 ^ ((rankExponent C A + 4) * n) =
        (2 ^ Nat.clog 2 P) ^ (C₀ * (rankExponent C A + 4)) := by
      rw [← pow_mul]
      dsimp [n]
      congr 1
      ring
    _ ≤ _ := Nat.pow_le_pow_left (ceil_log_rounding hP) _

/-- The dyadic grid exponent computed by integer division and doubling. -/
def gridExponent (p A n : ℕ) := Nat.log 2 (p / (A * n))

/-- The complete public high-dimensional schedule. Here P = sR, p ≤ k is
the reduced dimension, and the number of real signal coordinates is 2⌊p/4⌋.
The large-dimension branch has p ≥ A X₀ n with X₀ ≥ 2. -/
theorem scheduled_rank_polynomial {C A C₀ P p k : ℕ} (hA : 0 < A) (hC₀ : 0 < C₀)
    (hP : 1 < P) (hpk : p ≤ k) (hkP : k ≤ P)
    (hlarge : 2 * (A * (C₀ * Nat.clog 2 P)) ≤ p) :
    let n := C₀ * Nat.clog 2 P
    rankCap C n (gridExponent p A n) (2 * (p / 4)) k ≤
      (2 * P) ^ (C₀ * (rankExponent C A + 4)) := by
  let n := C₀ * Nat.clog 2 P
  have hbase : 0 < A * n := Nat.mul_pos hA (Nat.mul_pos hC₀ (Nat.clog_pos (by decide) hP))
  have hx : 2 ≤ p / (A * n) := (Nat.le_div_iff_mul_le hbase).2 hlarge
  have hx₀ : p / (A * n) ≠ 0 := by omega
  have hge : 0 < gridExponent p A n := (Nat.le_log_iff_pow_le (by decide) hx₀).2 (by simpa using hx)
  have hpower := Nat.pow_log_le_self 2 hx₀
  have hright := (Nat.div_lt_iff_lt_mul hbase).1 (Nat.lt_pow_succ_log_self
    (by decide : 1 < 2) (p / (A * n)))
  apply rankCap_polynomial hC₀ hP hge (hpower.trans ((Nat.div_le_self _ _).trans hpk)) hkP
  change 2 * (p / 4) ≤ 2 * A * n * 2 ^ Nat.log 2 (p / (A * n))
  rw [pow_succ] at hright
  have hd : 2 * (p / 4) ≤ p := by omega
  nlinarith only [hd, hright]

end SeparatedGMM.RankCost
