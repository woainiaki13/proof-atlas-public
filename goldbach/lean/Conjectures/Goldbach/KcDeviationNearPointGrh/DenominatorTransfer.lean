import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

namespace KcNearDenominator

def offRationalBoxes (α Q η : ℝ) : Prop :=
  ∀ (s : ℕ) (a : ℤ), 0 < s → (s : ℝ) ≤ Q → η < |(s : ℝ) * α - a|

def offReducedBoxes (α Q η : ℝ) : Prop :=
  ∀ t : ℚ, (t.den : ℝ) ≤ Q → η < |(t.den : ℝ) * α - t.num|

theorem offRationalBoxes_iff_reduced {α Q η : ℝ} :
    offRationalBoxes α Q η ↔ offReducedBoxes α Q η := by
  constructor
  · intro h t ht
    exact h t.den t.num t.pos ht
  · intro h s a hs hQ
    let t : ℚ := (a : ℚ) / ((s : ℤ) : ℚ)
    have hdvd : (t.den : ℤ) ∣ (s : ℤ) := by
      change (((a : ℚ) / ((s : ℤ) : ℚ)).den : ℤ) ∣ (s : ℤ)
      rw [Rat.intCast_div_eq_divInt]
      exact Rat.den_dvd a s
    have hsZ : 0 < (s : ℤ) := by exact_mod_cast hs
    have hds : t.den ≤ s := by exact_mod_cast (Int.le_of_dvd hsZ hdvd)
    have hd : 0 < (t.den : ℝ) := Nat.cast_pos.mpr t.pos
    have hsR : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
    have hdR : (t.den : ℝ) ≤ s := by exact_mod_cast hds
    have hv : (t : ℝ) = (a : ℝ)/(s : ℝ) := by
      change (((a : ℚ) / ((s : ℤ) : ℚ) : ℚ) : ℝ) = _
      push_cast <;> rfl
    rw [Rat.cast_def] at hv
    have hv' := (div_eq_div_iff hd.ne' hsR.ne').mp hv
    have he : (t.den : ℝ)*((s : ℝ)*α-a) = (s : ℝ)*((t.den : ℝ)*α-t.num) := by
      linear_combination hv'
    have heabs : (t.den : ℝ) * |(s : ℝ)*α-a| = (s : ℝ) * |(t.den : ℝ)*α-t.num| := by
      simpa only [abs_mul,abs_of_pos hd,abs_of_pos hsR] using congrArg abs he
    refine (h t (hdR.trans hQ)).trans_le ?_
    apply (mul_le_mul_iff_right₀ hsR).mp
    rw [← heabs]
    exact mul_le_mul_of_nonneg_right hdR (abs_nonneg _)

theorem rationalBoxes_iff_reduced {α Q η : ℝ} :
    (∃ (s : ℕ) (a : ℤ), 0 < s ∧ (s : ℝ) ≤ Q ∧ |(s : ℝ)*α-a| ≤ η) ↔
      ∃ t : ℚ, (t.den : ℝ) ≤ Q ∧ |(t.den : ℝ)*α-t.num| ≤ η := by
  classical
  have hs := not_congr (@offRationalBoxes_iff_reduced α Q η)
  unfold offRationalBoxes offReducedBoxes at hs
  push_neg at hs
  exact hs

theorem offRationalBoxes_neg {α Q η : ℝ} (h : offRationalBoxes α Q η) :
    offRationalBoxes (-α) Q η := by
  intro s a hs hQ
  have he := h s (-a) hs hQ
  rw [Int.cast_neg] at he
  rwa [show (s:ℝ)*(-α)-(a:ℝ) = -((s:ℝ)*α-(-(a:ℝ))) by ring, abs_neg]

theorem denominator_transfer {α Q η B W U : ℝ} {L R d : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hU : 0 < U)
    (hminor : offRationalBoxes α Q η)
    (hbudget : (L : ℝ) * B ≤ Q)
    (herr : 1 / ((R : ℝ) + 1) ≤ η)
    (hupper : (R : ℝ) ≤ W * U ^ d) :
    ∃ t : ℚ, t.den ≤ R ∧ B < (t.den : ℝ) ∧ (t.den : ℝ) / U ^ d ≤ W ∧
      |(L : ℝ) * α - t| ≤ 1 / (t.den : ℝ) ^ 2 := by
  obtain ⟨t, ht, htR⟩ :=
    Real.exists_rat_abs_sub_le_and_den_le ((L : ℝ) * α) hR
  have hd : 0 < (t.den : ℝ) := Nat.cast_pos.mpr t.pos
  have hRr : 0 < (R : ℝ) + 1 := by positivity
  have hiden : (t.den : ℝ) * ((L : ℝ) * α - (t : ℝ)) =
      ((L * t.den : ℕ) : ℝ) * α - t.num := by
    rw [Rat.cast_def, Nat.cast_mul]
    field_simp
    <;> ring
  have ha : |((L * t.den : ℕ) : ℝ) * α - (t.num : ℝ)| ≤ 1 / ((R : ℝ) + 1) := by
    rw [← hiden, abs_mul, abs_of_pos hd]
    calc
      _ ≤ (t.den : ℝ) * (1 / (((R : ℝ) + 1) * t.den)) :=
        mul_le_mul_of_nonneg_left ht hd.le
      _ = _ := by field_simp
  have hden : B < (t.den : ℝ) := by
    by_contra! h
    have hb : ((L * t.den : ℕ) : ℝ) ≤ Q := by
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans hbudget
    exact (not_lt_of_ge (ha.trans herr)) (hminor (L * t.den) t.num (Nat.mul_pos hL t.pos) hb)
  have hp : (t.den : ℝ) ≤ R := by exact_mod_cast htR
  refine ⟨t, htR, hden, (div_le_iff₀ (pow_pos hU _)).mpr (hp.trans hupper), ht.trans ?_⟩
  apply one_div_le_one_div_of_le (sq_pos_of_pos hd)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (by linarith) hd.le

theorem scaled_denominator_transfer {Y κ α U : ℝ} {L d : ℕ}
    (hY : 1 ≤ Y) (hκ : 0 ≤ κ) (hd : κ/2 ≤ d) (hL : 0 < L)
    (hsmall : (L : ℝ) ≤ Y ^ (κ/4)) (hU : 0 < U)
    (hwindow : Y ^ d ≤ U ^ d * Y ^ (κ/4))
    (hminor : offRationalBoxes α (Y ^ κ) (2 * Y ^ (κ/2 - d))) :
    ∃ t : ℚ, t.den ≤ ⌊Y ^ ((d : ℝ)-κ/2)⌋₊ ∧ Y ^ (3*κ/4) < (t.den : ℝ) ∧
      (t.den : ℝ) / U ^ d ≤ Y ^ (-κ/4) ∧
      |(L : ℝ) * α - t| ≤ 1 / (t.den : ℝ) ^ 2 := by
  have hy : 0 < Y := by linarith
  let A := Y ^ ((d : ℝ)-κ/2)
  have hA : 1 ≤ A := Real.one_le_rpow hY (sub_nonneg.mpr hd)
  have hR : 0 < ⌊A⌋₊ := Nat.floor_pos.mpr hA
  have hlb : (L : ℝ) * Y ^ (3*κ/4) ≤ Y ^ κ := by
    calc
      _ ≤ Y ^ (κ/4) * Y ^ (3*κ/4) := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = Y ^ κ := by rw [← Real.rpow_add hy]; congr 1 <;> ring
  have herr : 1 / ((⌊A⌋₊ : ℝ)+1) ≤ 2 * Y ^ (κ/2 - d) := by
    calc
      _ ≤ 1 / A := one_div_le_one_div_of_le (by linarith) (Nat.lt_floor_add_one A).le
      _ = Y ^ (κ/2-d) := by
        dsimp [A]
        rw [one_div, ← Real.rpow_neg hy.le]
        congr 1 <;> ring
      _ ≤ _ := by linarith [Real.rpow_nonneg hy.le (κ/2-(d : ℝ))]
  have hsr : A * Y ^ (κ/4) = Y ^ (-κ/4) * Y ^ d := by
    dsimp [A]
    rw [← Real.rpow_natCast Y d, ← Real.rpow_add hy, ← Real.rpow_add hy]
    congr 1 <;> ring
  have hupper : (⌊A⌋₊ : ℝ) ≤ Y ^ (-κ/4) * U ^ d := by
    apply (Nat.floor_le (by linarith : 0 ≤ A)).trans
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hy (κ/4))).mp
    rw [hsr, mul_assoc]
    exact mul_le_mul_of_nonneg_left hwindow (by positivity)
  exact denominator_transfer hL hR hU hminor hlb herr hupper

theorem window_budget {Y U : ℝ} {d l : ℕ} {κ : ℝ} (hY : 0 ≤ Y) (hl : 0 < l)
    (hU : Y/(2*(l:ℝ)) ≤ U) (hpow : (2*(l:ℝ)) ^ d ≤ Y ^ (κ/4)) :
    Y ^ d ≤ U ^ d * Y ^ (κ/4) := by
  have htw : 0 < 2*(l:ℝ) := by positivity
  have hU0 : 0 ≤ U := (div_nonneg hY htw.le).trans hU
  have hyU : Y ≤ U*(2*(l:ℝ)) := (div_le_iff₀ htw).mp hU
  calc
    _ ≤ (U*(2*(l:ℝ))) ^ d := pow_le_pow_left₀ hY hyU d
    _ = _ := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (pow_nonneg hU0 _)

theorem multiplier_budgets {κ ρ : ℝ} (d : ℕ)
    (hgap : 0 < κ/4 - (2*ρ)*(d : ℝ)) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ (Y : ℝ), Y₀ ≤ Y → ∀ (l : ℕ),
      (l : ℝ) ≤ Y ^ (2*ρ) →
      ((2 * d.factorial * l^d : ℕ) : ℝ) ≤ Y ^ (κ/4) ∧
      (2*(l : ℝ)) ^ d ≤ Y ^ (κ/4) := by
  let g := κ/4 - (2*ρ)*(d : ℝ)
  let C : ℝ := max (2*d.factorial : ℝ) ((2 : ℝ)^d)
  have hgp : 0 < g := hgap
  have hC0 : 0 ≤ C := le_trans (by positivity : 0 ≤ (2 : ℝ)^d) (le_max_right _ _)
  refine ⟨max 1 (C^(1/g)), le_max_left _ _, ?_⟩
  intro Y hY l hl
  have hy : 0 < Y := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hY)
  have hC : C ≤ Y ^ g := by
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg hC0 _) ((le_max_right _ _).trans hY) hgp.le
    rwa [← Real.rpow_mul hC0, one_div_mul_cancel hgp.ne', Real.rpow_one] at hp
  have hld : (l : ℝ)^d ≤ Y ^ ((2*ρ)*(d:ℝ)) := by
    rw [Real.rpow_mul hy.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hl d
  have hcost : C*(l:ℝ)^d ≤ Y^(κ/4) := by
    calc
      _ ≤ Y^g * Y^((2*ρ)*(d:ℝ)) := mul_le_mul hC hld (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hy]; congr 1; dsimp [g]; ring
  constructor
  · push_cast
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hcost
  · rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hcost

theorem all_multipliers {κ ρ : ℝ} {d : ℕ}
    (hκ : 0 ≤ κ) (hd : κ/2 ≤ d)
    (hgap : 0 < κ/4 - (2*ρ)*(d : ℝ)) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ (Y U α : ℝ), Y₀ ≤ Y →
      offRationalBoxes α (Y ^ κ) (2 * Y ^ (κ/2 - d)) →
      ∀ (l : ℕ), 0 < l → (l : ℝ) ≤ Y^(2*ρ) → Y/(2*(l:ℝ)) ≤ U →
      ∃ t : ℚ, t.den ≤ ⌊Y ^ ((d : ℝ)-κ/2)⌋₊ ∧ Y ^ (3*κ/4) < (t.den : ℝ) ∧
        (t.den : ℝ) / U ^ d ≤ Y ^ (-κ/4) ∧
        |((2 * d.factorial * l^d : ℕ) : ℝ) * α - t| ≤ 1 / (t.den : ℝ) ^ 2 := by
  obtain ⟨Y₀,h₀,hb⟩ := multiplier_budgets d hgap
  refine ⟨Y₀,h₀,?_⟩
  intro Y U α hY hminor l hl hlY hU
  obtain ⟨hbL,hbW⟩ := hb Y hY l hlY
  have hy : 1 ≤ Y := h₀.trans hY
  have hy0 : 0 < Y := lt_of_lt_of_le zero_lt_one hy
  have hu : 0 < U := (div_pos hy0 (by positivity)).trans_le hU
  exact scaled_denominator_transfer hy hκ hd (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.factorial_pos d)) (pow_pos hl d)) hbL hu
    (window_budget hy0.le hl hU hbW) hminor

theorem prescribed_gap {κ : ℝ} {d : ℕ} (hκ : 0 < κ) (hd : 0 < d) :
    0 < κ/4 - (2*(κ/((2:ℝ)^(d+8)*d)))*(d:ℝ) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hpos : 0 < (2:ℝ)^(d+8) := by positivity
  have hpow : (8 : ℝ) < (2:ℝ)^(d+8) := by
    calc
      8 < (2:ℝ)^8 := by norm_num
      _ ≤ (2:ℝ)^(d+8) := pow_le_pow_right₀ (by norm_num) (by omega)
  have heq : (2*(κ/((2:ℝ)^(d+8)*d)))*(d:ℝ) = 2*κ / (2:ℝ)^(d+8) := by
    field_simp
  rw [heq, sub_pos, div_lt_iff₀ hpos]
  linarith [mul_lt_mul_of_pos_left hpow hκ]

theorem prescribed_multipliers (d : ℕ) (hd : 2 ≤ d) :
    let κ : ℝ := 1/(100*(d:ℝ))
    let ρ : ℝ := κ/((2:ℝ)^(d+8)*d)
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ (Y U α : ℝ), Y₀ ≤ Y →
      offRationalBoxes α (Y ^ κ) (2 * Y ^ (κ/2 - d)) →
      ∀ (l : ℕ), 0 < l → (l : ℝ) ≤ Y^(2*ρ) → Y/(2*(l:ℝ)) ≤ U →
      ∃ t : ℚ, t.den ≤ ⌊Y ^ ((d : ℝ)-κ/2)⌋₊ ∧ Y ^ (3*κ/4) < (t.den : ℝ) ∧
        (t.den : ℝ) / U ^ d ≤ Y ^ (-κ/4) ∧
        |((2 * d.factorial * l^d : ℕ) : ℝ) * α - t| ≤ 1 / (t.den : ℝ) ^ 2 := by
  intro κ ρ
  have hd' : 0 < d := by omega
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hk : 0 < κ := by dsimp [κ]; positivity
  have hkle : κ ≤ 1 := by
    dsimp [κ]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 100*(d:ℝ))).mpr
    linarith
  exact all_multipliers hk.le (by linarith) (prescribed_gap hk hd')

theorem weyl_inputs {d l : ℕ} {α : ℝ} {t : ℚ}
    (h : |((2 * d.factorial * l^d : ℕ) : ℝ) * α - t| ≤ 1/(t.den : ℝ)^2) :
    Int.gcd t.num (t.den : ℤ) = 1 ∧
    |(d.factorial : ℝ) * (2 * (l : ℝ)^d * α) - (t.num : ℝ)/(t.den : ℝ)|
      ≤ 2 / ((t.den : ℝ)*(t.den : ℝ)) := by
  constructor
  · simpa [Int.gcd] using t.reduced
  · rw [← Rat.cast_def]
    have heq : (d.factorial : ℝ) * (2*(l : ℝ)^d*α) =
        ((2 * d.factorial * l^d : ℕ) : ℝ) * α := by push_cast; ring
    rw [heq]
    refine h.trans ?_
    rw [pow_two]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

end KcNearDenominator
