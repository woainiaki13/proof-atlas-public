import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Trigonometric
import Conjectures.Goldbach.KcDeviationNearPointGrh.WeylMinorPrep

/-!
SPDX-License-Identifier: Apache-2.0
The elementary differencing proof is adapted from KcDeviationNearPointAccuracy.B,
verified at 740783fb920b26d23bed9880db06b5e83410ba6c by socralee.
The geometric and rational spacing bounds are adapted from SingleNCubicShiftFourGrh.WeylMinor,
verified at c1c138d86dfc168cc05bd725cfa1de3fdcd79ade, source judge leck.
Both are from the research desk repository under Apache 2.0.
The resulting estimate applies at every integer degree at least two.
-/

open scoped BigOperators

namespace KcNearWeylReplay
open Polynomial Finset

noncomputable def intPhase (n : ℤ) (α : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * ((n : ℝ) * α) : ℝ) : ℂ) * Complex.I)

def hua_H (N : ℕ) : Finset ℤ := Finset.Ioo (-(N:ℤ)) N

def hua_T (B : Finset ℤ) : ℕ → Finset (List ℤ)
  | 0 => {[]}
  | j+1 => (B ×ˢ hua_T B j).image (fun p => p.1 :: p.2)

def hua_Dom (N : ℕ) : List ℤ → Finset ℤ
  | [] => (Finset.Icc 1 N).image (fun n : ℕ => (n:ℤ))
  | h :: l => (hua_Dom N l).filter (fun x => x + h ∈ hua_Dom N l)

noncomputable def hua_G (d : ℕ) : List ℤ → ℤ[X]
  | [] => X ^ d
  | h :: l => (hua_G d l).comp (X + C h) - hua_G d l

noncomputable def hua_S (d N : ℕ) (l : List ℤ) (α : ℝ) : ℂ :=
  ∑ x ∈ hua_Dom N l, intPhase ((hua_G d l).eval x) α

theorem hua_Dom_sub (N : ℕ) : ∀ l : List ℤ, ∀ x ∈ hua_Dom N l, 1 ≤ x ∧ x ≤ N
  | [] => by
    intro x hx
    simp only [hua_Dom, Finset.mem_image, Finset.mem_Icc] at hx
    obtain ⟨n, ⟨h1, h2⟩, rfl⟩ := hx
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  | h :: l => by
    intro x hx
    simp only [hua_Dom, Finset.mem_filter] at hx
    exact hua_Dom_sub N l x hx.1

theorem hua_e_mul (a b : ℤ) (α : ℝ) :
    intPhase a α * (starRingEnd ℂ) (intPhase b α) = intPhase (a - b) α := by
  unfold intPhase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem hua_diff_sq (N : ℕ) (A : Finset ℤ) (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N) (g : ℤ[X])
    (α : ℝ) :
    ((‖∑ x ∈ A, intPhase (g.eval x) α‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ hua_H N, ∑ x ∈ A.filter (fun x => x + h ∈ A),
        intPhase ((g.comp (X + C h) - g).eval x) α := by
  rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  simp only [hua_e_mul, eval_sub, eval_comp, eval_add, eval_X, eval_C]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.sum_comm (s := hua_H N)]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun y => y - x) (fun h => x + h) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    have h1 := hA x hx
    have h2 := hA y hy
    simp only [hua_H, Finset.mem_filter, Finset.mem_Ioo]
    refine ⟨⟨by omega, by omega⟩, by simpa using hy⟩
  · intro h hh
    simp only [Finset.mem_filter] at hh
    simpa using hh.2
  · intro y _; simp
  · intro h _; simp
  · intro y _; simp [add_sub_cancel]

theorem hua_S_sq (d N : ℕ) (l : List ℤ) (α : ℝ) :
    ((‖hua_S d N l α‖ ^ 2 : ℝ) : ℂ) = ∑ h ∈ hua_H N, hua_S d N (h :: l) α := by
  unfold hua_S
  rw [hua_diff_sq N _ (hua_Dom_sub N l)]
  rfl

theorem hua_mem_T (B : Finset ℤ) : ∀ (j : ℕ) (l : List ℤ),
    l ∈ hua_T B j ↔ l.length = j ∧ ∀ h ∈ l, h ∈ B
  | 0, l => by
    cases l <;> simp [hua_T]
  | j+1, l => by
    cases l with
    | nil => simp [hua_T]
    | cons a l =>
      show a :: l ∈ (B ×ˢ hua_T B j).image (fun p => p.1 :: p.2) ↔ _
      simp only [Finset.mem_image, Finset.mem_product, Prod.exists, List.cons.injEq,
        List.length_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨a', l', ⟨h1, h2⟩, rfl, rfl⟩
        rw [hua_mem_T B j] at h2
        exact ⟨by omega, h1, h2.2⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨a, l, ⟨h2, (hua_mem_T B j l).2 ⟨by omega, h3⟩⟩, rfl, rfl⟩

theorem hua_T_sum {M : Type*} [AddCommMonoid M] (B : Finset ℤ) (j : ℕ) (F : List ℤ → M) :
    ∑ l ∈ hua_T B (j+1), F l = ∑ h ∈ B, ∑ l ∈ hua_T B j, F (h :: l) := by
  rw [hua_T, Finset.sum_image, Finset.sum_product]
  intro p _ q _ hpq
  simp only [List.cons.injEq] at hpq
  exact Prod.ext hpq.1 hpq.2

theorem hua_T_card (B : Finset ℤ) : ∀ j, (hua_T B j).card = B.card ^ j
  | 0 => by simp [hua_T]
  | j+1 => by
    rw [hua_T, Finset.card_image_of_injective, Finset.card_product, hua_T_card B j, pow_succ,
      mul_comm]
    intro p q hpq
    simp only [List.cons.injEq] at hpq
    exact Prod.ext hpq.1 hpq.2

theorem hua_weyl (d N : ℕ) (α : ℝ) : ∀ k : ℕ,
    ‖hua_S d N [] α‖ ^ (2 ^ (k+1)) ≤ ((hua_H N).card : ℝ) ^ (2 ^ (k+1) - k - 2) *
      ∑ l ∈ hua_T (hua_H N) k, ‖hua_S d N l α‖ ^ 2
  | 0 => by simp [hua_T]
  | k+1 => by
    have ih := hua_weyl d N α k
    set B : ℝ := ((hua_H N).card : ℝ) with hB
    have hB0 : 0 ≤ B := by positivity
    set V := ∑ l ∈ hua_T (hua_H N) k, ‖hua_S d N l α‖ ^ 2 with hVdef
    have hVc : ((V : ℝ) : ℂ) = ∑ l ∈ hua_T (hua_H N) (k+1), hua_S d N l α := by
      rw [hua_T_sum, Finset.sum_comm, hVdef]
      push_cast
      refine Finset.sum_congr rfl (fun l _ => ?_)
      exact_mod_cast hua_S_sq d N l α
    have hV0 : 0 ≤ V := Finset.sum_nonneg (fun _ _ => by positivity)
    have hV1 : V ≤ ∑ l ∈ hua_T (hua_H N) (k+1), ‖hua_S d N l α‖ := by
      have : ‖((V : ℝ) : ℂ)‖ = V := by
        rw [Complex.norm_real, Real.norm_of_nonneg hV0]
      rw [← this, hVc]
      exact norm_sum_le _ _
    have hV2 : V ^ 2 ≤ B ^ (k+1) * ∑ l ∈ hua_T (hua_H N) (k+1), ‖hua_S d N l α‖ ^ 2 := by
      calc V ^ 2 ≤ (∑ l ∈ hua_T (hua_H N) (k+1), ‖hua_S d N l α‖) ^ 2 :=
            pow_le_pow_left₀ hV0 hV1 2
        _ ≤ ((hua_T (hua_H N) (k+1)).card : ℝ) *
              ∑ l ∈ hua_T (hua_H N) (k+1), ‖hua_S d N l α‖ ^ 2 := sq_sum_le_card_mul_sum_sq
        _ = _ := by rw [hua_T_card]; push_cast; rfl
    have hP : k + 2 ≤ 2 ^ (k+1) := Nat.lt_two_pow_self
    have hP2 : 2 ^ (k+1+1) = 2 * 2 ^ (k+1) := by rw [pow_succ]; ring
    have hexp : 2 ^ (k+1+1) - (k+1) - 2 = 2 * (2 ^ (k+1) - k - 2) + (k+1) := by omega
    calc ‖hua_S d N [] α‖ ^ (2 ^ (k+1+1)) = (‖hua_S d N [] α‖ ^ (2 ^ (k+1))) ^ 2 := by
          rw [← pow_mul, hP2, mul_comm]
      _ ≤ (B ^ (2 ^ (k+1) - k - 2) * V) ^ 2 := pow_le_pow_left₀ (by positivity) ih 2
      _ = (B ^ (2 ^ (k+1) - k - 2)) ^ 2 * V ^ 2 := by ring
      _ ≤ (B ^ (2 ^ (k+1) - k - 2)) ^ 2 *
            (B ^ (k+1) * ∑ l ∈ hua_T (hua_H N) (k+1), ‖hua_S d N l α‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hV2 (by positivity)
      _ = _ := by rw [hexp, pow_add B (2 * (2 ^ (k+1) - k - 2)) (k+1), pow_mul' B]; ring


theorem hua_V_cast (d N k : ℕ) (α : ℝ) :
    ((∑ l ∈ hua_T (hua_H N) k, ‖hua_S d N l α‖ ^ 2 : ℝ) : ℂ) =
      ∑ l ∈ hua_T (hua_H N) (k+1), hua_S d N l α := by
  rw [hua_T_sum, Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl (fun l _ => ?_)
  exact_mod_cast hua_S_sq d N l α

def hua_Dz (m : ℤ) : Finset ℤ :=
  (m.natAbs.divisors).image (fun n : ℕ => (n:ℤ)) ∪ (m.natAbs.divisors).image (fun n : ℕ => -(n:ℤ))

theorem hua_Dz_card (m : ℤ) : (hua_Dz m).card ≤ 2 * m.natAbs.divisors.card := by
  unfold hua_Dz
  calc _ ≤ _ := Finset.card_union_le _ _
    _ ≤ m.natAbs.divisors.card + m.natAbs.divisors.card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = _ := by ring

theorem hua_mem_Dz (m h : ℤ) (hm : m ≠ 0) (hd : h ∣ m) : h ∈ hua_Dz m := by
  unfold hua_Dz
  have h1 : h.natAbs ∈ m.natAbs.divisors := by
    rw [Nat.mem_divisors]
    exact ⟨Int.natAbs_dvd_natAbs.2 hd, by simpa using hm⟩
  rcases Int.natAbs_eq h with h2 | h2
  · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, h1, h2.symm⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, h1, h2.symm⟩)

theorem hua_Dom_card (N : ℕ) : ∀ l : List ℤ, (hua_Dom N l).card ≤ N
  | [] => by
    simp only [hua_Dom]
    calc _ ≤ (Finset.Icc 1 N).card := Finset.card_image_le
      _ = N := by simp
  | h :: l => by
    simp only [hua_Dom]
    exact (Finset.card_filter_le _ _).trans (hua_Dom_card N l)

theorem hua_zc (B : Finset ℤ) : ∀ j,
    ((hua_T B j).filter (fun l => (0:ℤ) ∈ l)).card ≤ j * B.card ^ (j-1)
  | 0 => by simp [hua_T]
  | j+1 => by
    classical
    have ih := hua_zc B j
    rw [Finset.card_filter, hua_T_sum]
    have h1 : ∀ h ∈ B, ∑ l ∈ hua_T B j, (if (0:ℤ) ∈ h :: l then 1 else 0) ≤
        (if h = 0 then (hua_T B j).card else 0) +
          ((hua_T B j).filter (fun l => (0:ℤ) ∈ l)).card := by
      intro h _
      rw [Finset.card_filter]
      by_cases h0 : h = 0
      · subst h0
        simp only [List.mem_cons, true_or, ↓reduceIte, Finset.sum_const, smul_eq_mul, mul_one]
        omega
      · simp only [h0, ↓reduceIte, zero_add, List.mem_cons]
        apply le_of_eq
        refine Finset.sum_congr rfl (fun l _ => ?_)
        have : ¬ ((0:ℤ) = h) := fun e => h0 e.symm
        simp [this]
    calc _ ≤ ∑ h ∈ B, ((if h = 0 then (hua_T B j).card else 0) +
          ((hua_T B j).filter (fun l => (0:ℤ) ∈ l)).card) := Finset.sum_le_sum h1
      _ = (if (0:ℤ) ∈ B then (hua_T B j).card else 0) +
          B.card * ((hua_T B j).filter (fun l => (0:ℤ) ∈ l)).card := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, smul_eq_mul]
      _ ≤ B.card ^ j + B.card * (j * B.card ^ (j-1)) := by
          apply Nat.add_le_add
          · split_ifs
            · rw [hua_T_card]
            · exact Nat.zero_le _
          · exact Nat.mul_le_mul_left _ ih
      _ ≤ (j+1) * B.card ^ (j+1-1) := by
          rcases j with _ | j
          · simp
          · simp only [Nat.add_sub_cancel]
            rw [← mul_assoc, mul_comm B.card (j+1), mul_assoc, ← pow_succ']
            ring_nf
            exact le_refl _

theorem minor_fourier_norm (n : ℤ) (α : ℝ) : ‖intPhase n α‖ = 1 := by
  unfold intPhase
  exact Complex.norm_exp_ofReal_mul_I _


end KcNearWeylReplay

namespace KcNearSpacingReplay
open Finset Filter

noncomputable section

def e (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have h : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma e_add_int (x : ℝ) (k : ℤ) : e (x + (k : ℝ)) = e x := by
  rw [e_add, e_int, mul_one]

def distToInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := abs_nonneg _

lemma distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := abs_sub_round x

lemma distToInt_le_abs_sub (x : ℝ) (k : ℤ) : distToInt x ≤ |x - (k : ℝ)| :=
  round_le x k

lemma distToInt_add_int (x : ℝ) (k : ℤ) : distToInt (x + (k : ℝ)) = distToInt x := by
  apply le_antisymm
  · have h := distToInt_le_abs_sub (x + (k : ℝ)) (round x + k)
    refine h.trans_eq ?_
    unfold distToInt
    push_cast
    ring_nf
  · have h := distToInt_le_abs_sub x (round (x + (k : ℝ)) - k)
    refine h.trans_eq ?_
    unfold distToInt
    push_cast
    ring_nf

lemma distToInt_sub_le (x y : ℝ) : distToInt x - |y| ≤ distToInt (x + y) := by
  have h1 : distToInt x ≤ |x - (round (x + y) : ℝ)| := distToInt_le_abs_sub x (round (x + y))
  have h2 : |x - (round (x + y) : ℝ)| ≤ |x + y - (round (x + y) : ℝ)| + |y| := by
    have heq : x - (round (x + y) : ℝ) = (x + y - (round (x + y) : ℝ)) - y := by ring
    rw [heq]
    exact abs_sub _ _
  unfold distToInt at *
  linarith

def minTerm (M : ℕ) (θ : ℝ) : ℝ :=
  min (M : ℝ) (if distToInt θ = 0 then (M : ℝ) else 1 / (2 * distToInt θ))

lemma minTerm_nonneg (M : ℕ) (θ : ℝ) : 0 ≤ minTerm M θ := by
  unfold minTerm
  apply le_min (Nat.cast_nonneg M)
  split_ifs
  · exact Nat.cast_nonneg M
  · have h := distToInt_nonneg θ
    positivity

lemma minTerm_le_M (M : ℕ) (θ : ℝ) : minTerm M θ ≤ (M : ℝ) :=
  min_le_left _ _

lemma minTerm_le_inv (M : ℕ) (θ : ℝ) (hpos : 0 < distToInt θ) :
    minTerm M θ ≤ 1 / (2 * distToInt θ) := by
  unfold minTerm
  simp [hpos.ne']

lemma norm_e_sub_one_ge (θ : ℝ) : 4 * distToInt θ ≤ ‖e θ - 1‖ := by
  set u : ℝ := θ - (round θ : ℝ)
  have hu_eq : e θ = e u := by
    have h1 : θ = u + (round θ : ℝ) := by dsimp only [u]; ring
    rw [h1, e_add_int]
  rw [hu_eq]
  have hdist : distToInt θ = |u| := rfl
  have hu_half : |u| ≤ 1 / 2 := distToInt_le_half θ
  have hsin_eq : ‖e u - 1‖ = 2 * Real.sin (Real.pi * |u|) := by
    have hfactor : e u - 1 = e (u / 2) * (e (u / 2) - e (-(u / 2))) := by
      rw [mul_sub, ← e_add, ← e_add]
      have h1 : u / 2 + u / 2 = u := by ring
      have h2 : u / 2 + -(u / 2) = 0 := by ring
      rw [h1, h2, e_zero]
    rw [hfactor, norm_mul, norm_e, one_mul]
    have hdiff : e (u / 2) - e (-(u / 2)) =
        (2 * Complex.I) * ((Real.sin (Real.pi * u) : ℝ) : ℂ) := by
      unfold e
      set t : ℝ := Real.pi * u
      have ha : (((2 * Real.pi * (u / 2) : ℝ) : ℂ) * Complex.I) = (t : ℂ) * Complex.I := by
        dsimp only [t]; push_cast; ring
      have hb : (((2 * Real.pi * (-(u / 2)) : ℝ) : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I := by
        dsimp only [t]; push_cast; ring
      rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
      ring
    rw [hdiff, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    have hsin_abs : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
      rcases le_or_gt 0 u with hu0 | hu0
      · rw [abs_of_nonneg hu0, abs_of_nonneg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
          (by nlinarith [Real.pi_pos, abs_of_nonneg hu0])
      · rw [abs_of_neg hu0]
        have hsin_neg : Real.sin (Real.pi * u) = -Real.sin (Real.pi * (-u)) := by
          rw [mul_neg, Real.sin_neg, neg_neg]
        rw [hsin_neg, abs_neg, abs_of_nonneg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos, abs_of_neg hu0])
    rw [hsin_abs]
  rw [hsin_eq, hdist]
  have hle := Real.mul_le_sin (x := Real.pi * |u|) (by positivity)
    (by nlinarith [Real.pi_pos])
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h2 : 2 * (2 / Real.pi * (Real.pi * |u|)) = 4 * |u| := by field_simp [hpi]; ring
  linarith

lemma norm_geom_e_le (L : ℕ) (θ : ℝ) :
    ‖∑ m ∈ Finset.Icc 1 L, e ((m : ℝ) * θ)‖ ≤ minTerm L θ := by
  have htriv : ‖∑ m ∈ Finset.Icc 1 L, e ((m : ℝ) * θ)‖ ≤ (L : ℝ) := by
    calc ‖∑ m ∈ Finset.Icc 1 L, e ((m : ℝ) * θ)‖
        ≤ ∑ m ∈ Finset.Icc 1 L, ‖e ((m : ℝ) * θ)‖ := norm_sum_le _ _
      _ = ∑ _m ∈ Finset.Icc 1 L, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_e _
      _ = (L : ℝ) := by simp
  unfold minTerm
  apply le_min htriv
  split_ifs with h0
  · exact htriv
  · have hdpos : 0 < distToInt θ := lt_of_le_of_ne (distToInt_nonneg θ) (Ne.symm h0)
    have htele_all : ∀ K : ℕ, (∑ m ∈ Finset.Icc 1 K, e ((m : ℝ) * θ)) * (e θ - 1) =
        e (((K + 1 : ℕ) : ℝ) * θ) - e θ := by
      intro K
      induction K with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), add_mul, ih]
        have hstep : e (((k + 1 : ℕ) : ℝ) * θ) * e θ = e (((k + 2 : ℕ) : ℝ) * θ) := by
          rw [← e_add]; congr 1; push_cast; ring
        rw [mul_sub, mul_one, hstep]
        ring
    have htele := htele_all L
    have hnorm_prod : ‖∑ m ∈ Finset.Icc 1 L, e ((m : ℝ) * θ)‖ * ‖e θ - 1‖ ≤ 2 := by
      rw [← norm_mul, htele]
      calc ‖e (((L + 1 : ℕ) : ℝ) * θ) - e θ‖
          ≤ ‖e (((L + 1 : ℕ) : ℝ) * θ)‖ + ‖e θ‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_e, norm_e]
        _ = 2 := by norm_num
    have hlb := norm_e_sub_one_ge θ
    have h4 : ‖∑ m ∈ Finset.Icc 1 L, e ((m : ℝ) * θ)‖ * (4 * distToInt θ) ≤ 2 :=
      (mul_le_mul_of_nonneg_left hlb (norm_nonneg _)).trans hnorm_prod
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * distToInt θ)]
    linarith

lemma harmonic_sum_le_log_add_one (N : ℕ) (hN : 1 ≤ N) :
    ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ) ≤ Real.log (N : ℝ) + 1 := by
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := by omega
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hih := ih hk1
      have hlog : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        rw [← Real.log_div (by positivity) hkpos.ne']
        have h1 : 1 - ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
          have hinv := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / (k : ℝ))
          simpa [inv_div] using hinv
        have h2 : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith

lemma sum_minTerm_block (M q Q : ℕ) (a : ℤ) (θ : ℝ) (b : ℕ)
    (hM : 1 ≤ M) (hq : 1 ≤ q) (hqQ : q ≤ Q) (hcop : Int.gcd a q = 1)
    (happrox : |θ - (a : ℝ) / (q : ℝ)| ≤ 2 / ((q : ℝ) * (Q : ℝ))) :
    ∑ r ∈ Finset.range q, minTerm M (((b * q + r : ℕ) : ℝ) * θ) ≤
      6 * (M : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 2) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (hq.trans hqQ)
  have hq_le_Q : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
  set δ : ℝ := θ - (a : ℝ) / (q : ℝ)
  set c_b : ℝ := (q : ℝ) * ((b * q : ℕ) : ℝ) * θ
  set k_b : ℤ := ⌊c_b⌋
  set η_b : ℝ := c_b - (k_b : ℝ)
  have hη0 : 0 ≤ η_b := sub_nonneg.mpr (Int.floor_le c_b)
  have hη1 : η_b < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one c_b)
  -- Map r -> u = ((k_b + r * a) mod q).toNat in range q
  let ufn : ℕ → ℕ := fun r => Int.toNat (Int.emod (k_b + (r : ℤ) * a) (q : ℤ))
  have hufn_mem : ∀ r ∈ Finset.range q, ufn r ∈ Finset.range q := fun r _ => by
    rw [Finset.mem_range]
    have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    have hlt : Int.emod (k_b + (r : ℤ) * a) (q : ℤ) < (q : ℤ) :=
      Int.emod_lt_of_pos (k_b + (r : ℤ) * a) hqZ
    have hnn : 0 ≤ Int.emod (k_b + (r : ℤ) * a) (q : ℤ) :=
      Int.emod_nonneg (k_b + (r : ℤ) * a) hqZ.ne'
    have hcast : ((ufn r : ℕ) : ℤ) = Int.emod (k_b + (r : ℤ) * a) (q : ℤ) :=
      Int.toNat_of_nonneg hnn
    omega
  have hufn_inj : Set.InjOn ufn (Finset.range q : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    have hnn₁ : 0 ≤ Int.emod (k_b + (r₁ : ℤ) * a) (q : ℤ) :=
      Int.emod_nonneg (k_b + (r₁ : ℤ) * a) hqZ.ne'
    have hnn₂ : 0 ≤ Int.emod (k_b + (r₂ : ℤ) * a) (q : ℤ) :=
      Int.emod_nonneg (k_b + (r₂ : ℤ) * a) hqZ.ne'
    have heqZ : Int.emod (k_b + (r₁ : ℤ) * a) (q : ℤ) = Int.emod (k_b + (r₂ : ℤ) * a) (q : ℤ) := by
      have h := congrArg (Nat.cast (R := ℤ)) heq
      dsimp only [ufn] at h
      rwa [Int.toNat_of_nonneg hnn₁, Int.toNat_of_nonneg hnn₂] at h
    have hdvd : (q : ℤ) ∣ ((r₁ : ℤ) - (r₂ : ℤ)) * a := by
      have hsub : ((r₁ : ℤ) - (r₂ : ℤ)) * a = (k_b + (r₁ : ℤ) * a) - (k_b + (r₂ : ℤ) * a) := by ring
      rw [hsub, Int.dvd_iff_emod_eq_zero]
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heqZ
    have hcop' : IsCoprime (q : ℤ) a := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      have h1 : Int.gcd a (q : ℤ) = Int.gcd a q := rfl
      rw [h1, hcop]
    have hdvd2 : (q : ℤ) ∣ (r₁ : ℤ) - (r₂ : ℤ) := by
      rw [mul_comm] at hdvd
      exact hcop'.dvd_of_dvd_mul_left hdvd
    rcases hdvd2 with ⟨t, ht⟩
    have hlt1 : -((q : ℤ)) < (r₁ : ℤ) - (r₂ : ℤ) := by omega
    have hlt2 : (r₁ : ℤ) - (r₂ : ℤ) < (q : ℤ) := by omega
    have ht0 : t = 0 := by nlinarith
    rw [ht0, mul_zero] at ht
    omega
  -- Pointwise bound in terms of u = ufn r
  let boundU : ℕ → ℝ := fun u =>
    if u < 3 ∨ q - 3 ≤ u then (M : ℝ)
    else (q : ℝ) / (2 * ((min u (q - 1 - u) - 2 : ℕ) : ℝ))
  have hpt : ∀ r ∈ Finset.range q, minTerm M (((b * q + r : ℕ) : ℝ) * θ) ≤ boundU (ufn r) := by
    intro r hr
    have hrq : r < q := Finset.mem_range.mp hr
    set u := ufn r
    dsimp only [boundU]
    split_ifs with hbad
    · exact minTerm_le_M M _
    · push Not at hbad
      obtain ⟨hu3, huq3⟩ := hbad
      have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
      have hnn : 0 ≤ Int.emod (k_b + (r : ℤ) * a) (q : ℤ) :=
        Int.emod_nonneg (k_b + (r : ℤ) * a) hqZ.ne'
      have huZ : (u : ℤ) = Int.emod (k_b + (r : ℤ) * a) (q : ℤ) := Int.toNat_of_nonneg hnn
      set tZ : ℤ := Int.ediv (k_b + (r : ℤ) * a) (q : ℤ)
      have hdecomp : k_b + (r : ℤ) * a = (q : ℤ) * tZ + (u : ℤ) := by
        rw [huZ]; exact (Int.mul_ediv_add_emod _ _).symm
      have harg : ((b * q + r : ℕ) : ℝ) * θ =
          ((u : ℝ) + η_b) / (q : ℝ) + (tZ : ℝ) + (r : ℝ) * δ := by
        have hdecompR : (k_b : ℝ) + (r : ℝ) * (a : ℝ) = (q : ℝ) * (tZ : ℝ) + (u : ℝ) := by
          exact_mod_cast hdecomp
        have hcb : (b : ℝ) * (q : ℝ) * θ = ((k_b : ℝ) + η_b) / (q : ℝ) := by
          have h1 : ((b * q : ℕ) : ℝ) * θ = ((k_b : ℝ) + η_b) / (q : ℝ) := by
            dsimp only [η_b, c_b]
            field_simp [hqpos.ne']; ring
          simpa [Nat.cast_mul] using h1
        have hθ : θ = (a : ℝ) / (q : ℝ) + δ := by dsimp only [δ]; ring
        push_cast
        rw [add_mul, hcb, hθ]
        field_simp [hqpos.ne']
        linarith
      have hdist_u : ((min u (q - 1 - u) : ℕ) : ℝ) / (q : ℝ) ≤
          distToInt (((u : ℝ) + η_b) / (q : ℝ)) := by
        have h0 : 0 ≤ ((u : ℝ) + η_b) / (q : ℝ) := by positivity
        have h1 : ((u : ℝ) + η_b) / (q : ℝ) < 1 := by
          rw [div_lt_one hqpos]
          have hu_lt : u < q := by omega
          have huR : (u : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hu_lt
          linarith
        have hdist_eq : ∀ z : ℤ,
            ((min u (q - 1 - u) : ℕ) : ℝ) / (q : ℝ) ≤ |((u : ℝ) + η_b) / (q : ℝ) - (z : ℝ)| := by
          intro z
          rcases le_or_gt z 0 with hz0 | hz1
          · have hzR : (z : ℝ) ≤ 0 := by exact_mod_cast hz0
            rw [abs_of_nonneg (by linarith)]
            have hm : ((min u (q - 1 - u) : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast min_le_left u _
            calc ((min u (q - 1 - u) : ℕ) : ℝ) / (q : ℝ)
                ≤ (u : ℝ) / (q : ℝ) := div_le_div_of_nonneg_right hm hqpos.le
              _ ≤ ((u : ℝ) + η_b) / (q : ℝ) := div_le_div_of_nonneg_right (by linarith) hqpos.le
              _ ≤ ((u : ℝ) + η_b) / (q : ℝ) - (z : ℝ) := by linarith
          · have hzR : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
            rw [abs_of_nonpos (by linarith)]
            have hm : ((min u (q - 1 - u) : ℕ) : ℝ) ≤ ((q - 1 - u : ℕ) : ℝ) := by
              exact_mod_cast min_le_right u _
            have hqsub : ((q - 1 - u : ℕ) : ℝ) = (q : ℝ) - 1 - (u : ℝ) := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
            calc ((min u (q - 1 - u) : ℕ) : ℝ) / (q : ℝ)
                ≤ ((q : ℝ) - 1 - (u : ℝ)) / (q : ℝ) := by
                  rw [← hqsub]; exact div_le_div_of_nonneg_right hm hqpos.le
              _ ≤ ((q : ℝ) - ((u : ℝ) + η_b)) / (q : ℝ) :=
                  div_le_div_of_nonneg_right (by linarith) hqpos.le
              _ = 1 - ((u : ℝ) + η_b) / (q : ℝ) := by field_simp [hqpos.ne']
              _ ≤ -(((u : ℝ) + η_b) / (q : ℝ) - (z : ℝ)) := by linarith
        exact hdist_eq (round (((u : ℝ) + η_b) / (q : ℝ)))
      have hrδ : |(r : ℝ) * δ| ≤ 2 / (q : ℝ) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
        have hr_le : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hrq.le
        calc (r : ℝ) * |δ|
            ≤ (q : ℝ) * (2 / ((q : ℝ) * (Q : ℝ))) := mul_le_mul hr_le happrox (abs_nonneg _) hqpos.le
          _ = 2 / (Q : ℝ) := by field_simp [hqpos.ne']
          _ ≤ 2 / (q : ℝ) := div_le_div_of_nonneg_left (by norm_num) hqpos hq_le_Q
      have hmin_ge3 : 3 ≤ min u (q - 1 - u) := le_min hu3 (by omega)
      have hdist_final : (((min u (q - 1 - u) - 2 : ℕ) : ℝ)) / (q : ℝ) ≤
          distToInt (((b * q + r : ℕ) : ℝ) * θ) := by
        rw [harg]
        have htri := distToInt_sub_le (((u : ℝ) + η_b) / (q : ℝ) + (tZ : ℝ)) ((r : ℝ) * δ)
        rw [distToInt_add_int] at htri
        have hcast : ((min u (q - 1 - u) - 2 : ℕ) : ℝ) = ((min u (q - 1 - u) : ℕ) : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        rw [hcast, sub_div]
        linarith
      have hd_pos : 0 < distToInt (((b * q + r : ℕ) : ℝ) * θ) := by
        have h1 : (0 : ℝ) < (((min u (q - 1 - u) - 2 : ℕ) : ℝ)) / (q : ℝ) := by
          have : 1 ≤ min u (q - 1 - u) - 2 := by omega
          positivity
        exact h1.trans_le hdist_final
      refine (minTerm_le_inv M _ hd_pos).trans ?_
      have hdenom_pos : (0 : ℝ) < 2 * ((((min u (q - 1 - u) - 2 : ℕ) : ℝ)) / (q : ℝ)) := by
        have : 1 ≤ min u (q - 1 - u) - 2 := by omega
        positivity
      calc 1 / (2 * distToInt (((b * q + r : ℕ) : ℝ) * θ))
          ≤ 1 / (2 * ((((min u (q - 1 - u) - 2 : ℕ) : ℝ)) / (q : ℝ))) :=
            one_div_le_one_div_of_le hdenom_pos (mul_le_mul_of_nonneg_left hdist_final (by norm_num))
        _ = (q : ℝ) / (2 * ((min u (q - 1 - u) - 2 : ℕ) : ℝ)) := by
            field_simp [hqpos.ne']
  have hsum_u : ∑ r ∈ Finset.range q, minTerm M (((b * q + r : ℕ) : ℝ) * θ) ≤
      ∑ u ∈ Finset.range q, boundU u := by
    calc ∑ r ∈ Finset.range q, minTerm M (((b * q + r : ℕ) : ℝ) * θ)
        ≤ ∑ r ∈ Finset.range q, boundU (ufn r) := Finset.sum_le_sum hpt
      _ = ∑ u ∈ (Finset.range q).image ufn, boundU u := (Finset.sum_image hufn_inj).symm
      _ ≤ ∑ u ∈ Finset.range q, boundU u := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun u _ _ => ?_)
          · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
            exact hufn_mem r hr
          · dsimp only [boundU]; split_ifs <;> positivity
  refine hsum_u.trans ?_
  -- Split Finset.range q into bad (<= 6 elements) and good
  set badSet := (Finset.range q).filter (fun u => u < 3 ∨ q - 3 ≤ u)
  set goodSet := (Finset.range q).filter (fun u => ¬ (u < 3 ∨ q - 3 ≤ u))
  have hsplit : ∑ u ∈ Finset.range q, boundU u =
      (∑ u ∈ badSet, boundU u) + (∑ u ∈ goodSet, boundU u) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hbad_card : badSet.card ≤ 6 := by
    have hsub : badSet ⊆ Finset.range 3 ∪ Finset.Ico (q - 3) q := fun u hu => by
      obtain ⟨hur, hcond⟩ := Finset.mem_filter.mp hu
      have huq := Finset.mem_range.mp hur
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      rcases hcond with h1 | h2
      · exact Or.inl h1
      · exact Or.inr ⟨h2, huq⟩
    calc badSet.card
        ≤ (Finset.range 3 ∪ Finset.Ico (q - 3) q).card := Finset.card_le_card hsub
      _ ≤ (Finset.range 3).card + (Finset.Ico (q - 3) q).card := Finset.card_union_le _ _
      _ ≤ 3 + 3 := by simp; omega
      _ = 6 := by norm_num
  have hbad_sum : ∑ u ∈ badSet, boundU u ≤ 6 * (M : ℝ) := by
    calc ∑ u ∈ badSet, boundU u
        = ∑ _u ∈ badSet, (M : ℝ) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hcond : u < 3 ∨ q - 3 ≤ u := (Finset.mem_filter.mp hu).2
          dsimp only [boundU]; simp only [hcond, ite_true]
      _ = (badSet.card : ℝ) * (M : ℝ) := by simp
      _ ≤ 6 * (M : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hbad_card) (Nat.cast_nonneg M)
  have hgood_sum : ∑ u ∈ goodSet, boundU u ≤ (q : ℝ) * (Real.log (q : ℝ) + 2) := by
    set goodL := goodSet.filter (fun u => u ≤ q - 1 - u)
    set goodR := goodSet.filter (fun u => ¬ (u ≤ q - 1 - u))
    have hgsplit : ∑ u ∈ goodSet, boundU u = (∑ u ∈ goodL, boundU u) + (∑ u ∈ goodR, boundU u) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hgsplit]
    have hL : ∑ u ∈ goodL, boundU u ≤ (q : ℝ) / 2 * (Real.log (q : ℝ) + 1) := by
      have hstep : ∑ u ∈ goodL, boundU u =
          ∑ u ∈ goodL, ((q : ℝ) / 2) * ((1 : ℝ) / ((u - 2 : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        obtain ⟨hg, hle⟩ := Finset.mem_filter.mp hu
        have hnot := (Finset.mem_filter.mp hg).2
        dsimp only [boundU]
        simp only [hnot, ite_false, min_eq_left hle]
        ring
      rw [hstep, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hinj : Set.InjOn (fun u : ℕ => u - 2) (goodL : Set ℕ) := by
        intro u₁ hu₁ u₂ hu₂ heq
        dsimp only at heq
        have h1 : 3 ≤ u₁ := by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).2; omega
        have h2 : 3 ≤ u₂ := by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).2; omega
        omega
      calc ∑ u ∈ goodL, (1 : ℝ) / ((u - 2 : ℕ) : ℝ)
          = ∑ j ∈ goodL.image (fun u : ℕ => u - 2), (1 : ℝ) / (j : ℝ) :=
            (Finset.sum_image (f := fun j : ℕ => (1 : ℝ) / (j : ℝ)) hinj).symm
        _ ≤ ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => by positivity)
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
            have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hu).1
            have huq := Finset.mem_range.mp h1.1
            have hu3 : 3 ≤ u := by have := h1.2; omega
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        _ ≤ Real.log (q : ℝ) + 1 := harmonic_sum_le_log_add_one q hq
    have hR : ∑ u ∈ goodR, boundU u ≤ (q : ℝ) / 2 * (Real.log (q : ℝ) + 1) := by
      have hstep : ∑ u ∈ goodR, boundU u =
          ∑ u ∈ goodR, ((q : ℝ) / 2) * ((1 : ℝ) / ((q - 1 - u - 2 : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        obtain ⟨hg, hgt⟩ := Finset.mem_filter.mp hu
        have hnot := (Finset.mem_filter.mp hg).2
        dsimp only [boundU]
        simp only [hnot, ite_false, min_eq_right (by omega : q - 1 - u ≤ u)]
        ring
      rw [hstep, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hinj : Set.InjOn (fun u : ℕ => q - 1 - u - 2) (goodR : Set ℕ) := by
        intro u₁ hu₁ u₂ hu₂ heq
        dsimp only at heq
        have h1 : u₁ < q - 3 := by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).2; omega
        have h2 : u₂ < q - 3 := by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).2; omega
        omega
      calc ∑ u ∈ goodR, (1 : ℝ) / ((q - 1 - u - 2 : ℕ) : ℝ)
          = ∑ j ∈ goodR.image (fun u : ℕ => q - 1 - u - 2), (1 : ℝ) / (j : ℝ) :=
            (Finset.sum_image (f := fun j : ℕ => (1 : ℝ) / (j : ℝ)) hinj).symm
        _ ≤ ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => by positivity)
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
            have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hu).1
            have huq3 : u < q - 3 := by have := h1.2; omega
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        _ ≤ Real.log (q : ℝ) + 1 := harmonic_sum_le_log_add_one q hq
    linarith
  linarith

lemma sum_minTerm_le (M B q Q : ℕ) (a : ℤ) (θ : ℝ)
    (hM : 1 ≤ M) (hq : 1 ≤ q) (hqQ : q ≤ Q) (hcop : Int.gcd a q = 1)
    (happrox : |θ - (a : ℝ) / (q : ℝ)| ≤ 2 / ((q : ℝ) * (Q : ℝ))) :
    ∑ n ∈ Finset.Icc 1 B, minTerm M ((n : ℝ) * θ) ≤
      ((B : ℝ) / (q : ℝ) + 1) * (6 * (M : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 2)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set K : ℕ := B / q + 1
  have hsub : Finset.Icc 1 B ⊆ (Finset.range K ×ˢ Finset.range q).image (fun p => p.1 * q + p.2) := by
    intro n hn
    have hnB : n ≤ B := (Finset.mem_Icc.mp hn).2
    rw [Finset.mem_image]
    refine ⟨(n / q, Nat.mod n q), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hnB), Nat.mod_lt n (by omega)⟩
    · rw [mul_comm]; exact Nat.div_add_mod n q
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * q + p.2)
      ((Finset.range K ×ˢ Finset.range q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
    have hd : p₁.1 = p₂.1 := by
      have h1 : (p₁.1 * q + p₁.2) / q = p₁.1 := by
        rw [mul_comm p₁.1 q, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp₁.2, add_zero]
      have h2 : (p₂.1 * q + p₂.2) / q = p₂.1 := by
        rw [mul_comm p₂.1 q, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp₂.2, add_zero]
      rw [← h1, ← h2, heq]
    have hr : p₁.2 = p₂.2 := by rw [hd] at heq; omega
    exact Prod.ext hd hr
  have hle1 : ∑ n ∈ Finset.Icc 1 B, minTerm M ((n : ℝ) * θ) ≤
      ∑ b ∈ Finset.range K, ∑ r ∈ Finset.range q, minTerm M (((b * q + r : ℕ) : ℝ) * θ) := by
    calc ∑ n ∈ Finset.Icc 1 B, minTerm M ((n : ℝ) * θ)
        ≤ ∑ n ∈ (Finset.range K ×ˢ Finset.range q).image (fun p => p.1 * q + p.2),
            minTerm M ((n : ℝ) * θ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => minTerm_nonneg M _
      _ = ∑ p ∈ Finset.range K ×ˢ Finset.range q, minTerm M (((p.1 * q + p.2 : ℕ) : ℝ) * θ) :=
          Finset.sum_image hinj
      _ = ∑ b ∈ Finset.range K, ∑ r ∈ Finset.range q, minTerm M (((b * q + r : ℕ) : ℝ) * θ) :=
          Finset.sum_product _ _ _
  refine hle1.trans ?_
  have hblk : ∑ b ∈ Finset.range K, ∑ r ∈ Finset.range q, minTerm M (((b * q + r : ℕ) : ℝ) * θ) ≤
      (K : ℝ) * (6 * (M : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 2)) := by
    calc ∑ b ∈ Finset.range K, ∑ r ∈ Finset.range q, minTerm M (((b * q + r : ℕ) : ℝ) * θ)
        ≤ ∑ _b ∈ Finset.range K, (6 * (M : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 2)) :=
          Finset.sum_le_sum fun b _ => sum_minTerm_block M q Q a θ b hM hq hqQ hcop happrox
      _ = (K : ℝ) * (6 * (M : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine hblk.trans ?_
  have hKle : (K : ℝ) ≤ (B : ℝ) / (q : ℝ) + 1 := by
    dsimp only [K]
    push_cast
    have hdiv : ((B / q : ℕ) : ℝ) ≤ (B : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hqpos]
      exact_mod_cast Nat.div_mul_le_self B q
    linarith
  have hpos2 : 0 ≤ 6 * (M : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 2) := by
    have hlog0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
    positivity
  exact mul_le_mul_of_nonneg_right hKle hpos2
end

end KcNearSpacingReplay
namespace KcNearPointWeyl

open KcNearWeylReplay
open Finset Polynomial
open KcNearSpacingReplay

private theorem g_eq (d : ℕ) (l : List ℤ) : hua_G d l = iterDiff d l := by
  induction l with
  | nil => rfl
  | cons h l ih => simp only [hua_G, iterDiff, ih]

private theorem dom_eq (N : ℕ) (l : List ℤ) : hua_Dom N l = diffDomain N l := by
  induction l with
  | nil => rfl
  | cons h l ih => simp only [hua_Dom, diffDomain, ih]

private theorem lin_eval (d : ℕ) (l : List ℤ) (hl : l.length + 1 = d) (x : ℤ) :
    (hua_G d l).eval x = (iterDiff d l).coeff 0 + (d.factorial : ℤ) * l.prod * x := by
  rw [g_eq]
  conv_lhs => rw [iterDiff_linear d l hl]
  simp only [eval_add, eval_C, eval_mul, eval_X]

private theorem intPhase_eq_e (m : ℤ) (x : ℝ) : intPhase m x = e ((m : ℝ) * x) := rfl

theorem power_sum_eq (d N : ℕ) (α : ℝ) :
    hua_S d N [] α = ∑ n ∈ Finset.Icc 1 N, e (((n : ℝ) ^ d) * α) := by
  unfold hua_S
  rw [hua_Dom, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [intPhase_eq_e]
    simp [hua_G]
  · intro a ha b hb hab
    change (a : ℤ) = (b : ℤ) at hab
    exact_mod_cast hab

private theorem geom_range (θ : ℝ) : ∀ D : ℕ,
    (∑ j ∈ Finset.range D, e (((j + 1 : ℕ) : ℝ) * θ)) =
      ∑ j ∈ Finset.Icc 1 D, e ((j : ℝ) * θ)
  | 0 => by simp
  | D + 1 => by
    rw [Finset.sum_range_succ, geom_range θ D, Finset.sum_Icc_succ_top (by omega : 1 ≤ D + 1)]

private theorem interval_eq (a b c s : ℤ) (α : ℝ) :
    (∑ t ∈ Finset.Icc a b, e (((c + s * t : ℤ) : ℝ) * α)) =
      e (((c + s * (a - 1) : ℤ) : ℝ) * α) *
        ∑ j ∈ Finset.Icc 1 (b + 1 - a).toNat, e ((j : ℝ) * ((s : ℝ) * α)) := by
  rw [Int.Icc_eq_finset_map, Finset.sum_map, ← geom_range, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  change e (((c + s * (a + (j : ℤ)) : ℤ) : ℝ) * α) =
    e (((c + s * (a - 1) : ℤ) : ℝ) * α) * e (((j + 1 : ℕ) : ℝ) * ((s : ℝ) * α))
  rw [← e_add]
  congr 1
  push_cast
  ring

private theorem minTerm_mono (D N : ℕ) (hD : D ≤ N) (θ : ℝ) :
    minTerm D θ ≤ minTerm N θ := by
  unfold minTerm
  split_ifs
  · simp only [min_self]
    exact_mod_cast hD
  · exact min_le_min (by exact_mod_cast hD) le_rfl

theorem diff_geometric (d N : ℕ) (l : List ℤ) (hl : l.length + 1 = d) (α : ℝ) :
    ‖hua_S d N l (α : ℝ)‖ ≤
      minTerm N (((d.factorial : ℝ) * (l.prod : ℝ)) * α) := by
  obtain ⟨a, b, hab⟩ := diffDomain_is_interval N l
  have hD : (b + 1 - a).toNat ≤ N := by
    have H := hua_Dom_card N l
    rwa [dom_eq, hab, Int.card_Icc] at H
  unfold hua_S
  rw [dom_eq, hab]
  simp_rw [lin_eval d l hl, intPhase_eq_e]
  rw [interval_eq, norm_mul, norm_e, one_mul]
  have H := norm_geom_e_le (b + 1 - a).toNat ((((d.factorial : ℤ) * l.prod : ℤ) : ℝ) * α)
  exact H.trans (by push_cast; exact minTerm_mono _ _ hD _)

theorem diff_norm_trivial (d N : ℕ) (l : List ℤ) (α : ℝ) :
    ‖hua_S d N l α‖ ≤ (N : ℝ) := by
  unfold hua_S
  calc
    _ ≤ ∑ x ∈ hua_Dom N l, ‖intPhase ((hua_G d l).eval x) α‖ := norm_sum_le _ _
    _ = ((hua_Dom N l).card : ℝ) := by simp [minor_fourier_norm]
    _ ≤ N := by exact_mod_cast hua_Dom_card N l

private theorem extend_differencing (d N k : ℕ) (α : ℝ) :
    ‖hua_S d N [] α‖ ^ (2 ^ (k+1)) ≤ ((hua_H N).card : ℝ) ^ (2 ^ (k+1) - k - 2) *
      ∑ l ∈ hua_T (hua_H N) (k+1), ‖hua_S d N l α‖ := by
  have hs : (0 : ℝ) ≤ ∑ l ∈ hua_T (hua_H N) k, ‖hua_S d N l α‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have H := norm_sum_le (s := hua_T (hua_H N) (k + 1)) (f := fun l => hua_S d N l α)
  rw [← hua_V_cast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs] at H
  exact (hua_weyl d N α k).trans (mul_le_mul_of_nonneg_left H (by positivity))


private theorem distToInt_neg (α : ℝ) : distToInt (-α) = distToInt α := by
  have H : ∀ x : ℝ, distToInt (-x) ≤ distToInt x := by
    intro x
    calc
      distToInt (-x) ≤ |-x - ((-(round x) : ℤ) : ℝ)| := distToInt_le_abs_sub _ _
      _ = distToInt x := by
        unfold distToInt
        push_cast
        rw [show -x - -(round x : ℝ) = -(x - (round x : ℝ)) by ring, abs_neg]
  exact le_antisymm (H α) (by simpa using H (-α))

private theorem minTerm_neg (N : ℕ) (α : ℝ) : minTerm N (-α) = minTerm N α := by
  simp only [minTerm, distToInt_neg]

private theorem minTerm_natAbs (N : ℕ) (z : ℤ) (α : ℝ) :
    minTerm N ((z : ℝ) * α) = minTerm N ((z.natAbs : ℝ) * α) := by
  obtain h | h := Int.natAbs_eq z
  · have H : (z.natAbs : ℝ) = z := by
      simpa only [Int.cast_natCast] using congrArg (fun n : ℤ => (n : ℝ)) h.symm
    rw [H]
  · have hi : (z.natAbs : ℤ) = -z := by omega
    have H : (z.natAbs : ℝ) = -(z : ℝ) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun n : ℤ => (n : ℝ)) hi
    rw [H, neg_mul, minTerm_neg]

private theorem prod_abs_le (N : ℕ) (l : List ℤ) (h : ∀ b ∈ l, b ∈ hua_H N) :
    l.prod.natAbs ≤ N ^ l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hb := h b List.mem_cons_self
    simp only [hua_H, Finset.mem_Ioo] at hb
    have hbn : b.natAbs ≤ N := by omega
    have ht := ih (fun c hc => h c (List.mem_cons_of_mem b hc))
    simpa [List.prod_cons, List.length_cons, Int.natAbs_mul, pow_succ'] using Nat.mul_le_mul hbn ht

private theorem prod_fiber_le (H : Finset ℤ) (j m : ℕ) (hm : 0 < m) :
    ((hua_T H j).filter (fun l => l.prod.natAbs = m)).card ≤
      (2 * m.divisors.card) ^ j := by
  have Hsub : ((hua_T H j).filter (fun l => l.prod.natAbs = m)) ⊆ hua_T (hua_Dz (m : ℤ)) j := by
    intro l hl
    rcases (Finset.mem_filter.1 hl) with ⟨hl, hprod⟩
    rw [hua_mem_T] at hl ⊢
    refine ⟨hl.1, ?_⟩
    intro n hn
    refine hua_mem_Dz (m : ℤ) n (by exact_mod_cast hm.ne') ?_
    rw [← hprod]
    exact Int.dvd_natAbs.2 (List.dvd_prod hn)
  calc
    _ ≤ (hua_T (hua_Dz (m : ℤ)) j).card := Finset.card_le_card Hsub
    _ = (hua_Dz (m : ℤ)).card ^ j := hua_T_card _ _
    _ ≤ _ := Nat.pow_le_pow_left (by simpa using hua_Dz_card (m : ℤ)) _

private theorem estimate_diff_normalized (d N j : ℕ) (hj : j + 1 = d)
    (α D : ℝ) (hD : ∀ m ∈ Finset.Icc 1 (N ^ j), (((2 * m.divisors.card) ^ j : ℕ) : ℝ) ≤ D) :
    (∑ l ∈ hua_T (hua_H N) j, ‖hua_S d N l (α : ℝ)‖) ≤
      ((j * (hua_H N).card ^ (j - 1) : ℕ) : ℝ) * N +
        D * ∑ m ∈ Finset.Icc 1 (N ^ j), minTerm N ((m : ℝ) * ((d.factorial : ℝ) * α)) := by
  classical
  let T := hua_T (hua_H N) j
  let Z := T.filter (fun l => (0 : ℤ) ∈ l)
  let U := T.filter (fun l => (0 : ℤ) ∉ l)
  let K := Finset.Icc 1 (N ^ j)
  let F := fun m : ℕ => minTerm N ((m : ℝ) * ((d.factorial : ℝ) * α))
  have hz : (∑ l ∈ Z, ‖hua_S d N l (α : ℝ)‖) ≤
      ((j * (hua_H N).card ^ (j - 1) : ℕ) : ℝ) * N := by
    calc
      _ ≤ ∑ l ∈ Z, (N : ℝ) := Finset.sum_le_sum (fun l _ => diff_norm_trivial d N l _)
      _ = (Z.card : ℝ) * N := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hua_zc (hua_H N) j) (by positivity)
  have hmap : ∀ l ∈ U, l.prod.natAbs ∈ K := by
    intro l hl
    rcases Finset.mem_filter.1 hl with ⟨hl,hzero⟩
    rw [hua_mem_T] at hl
    apply Finset.mem_Icc.2
    constructor
    · exact Nat.one_le_iff_ne_zero.2 (by simpa using List.prod_ne_zero hzero)
    · rw [← hl.1]
      exact prod_abs_le N l hl.2
  have hu : (∑ l ∈ U, ‖hua_S d N l (α : ℝ)‖) ≤ D * ∑ m ∈ K, F m := by
    calc
      _ ≤ ∑ l ∈ U, F l.prod.natAbs := by
        apply Finset.sum_le_sum
        intro l hl
        have hl' := (hua_mem_T (hua_H N) j l).1 (Finset.mem_filter.1 hl).1
        have hdeg : l.length + 1 = d := by omega
        have hd := diff_geometric d N l hdeg α
        unfold F
        rw [show ((d.factorial : ℝ) * (l.prod : ℝ)) * α = (l.prod : ℝ) * ((d.factorial : ℝ) * α) by ring,
          minTerm_natAbs] at hd
        exact hd
      _ = ∑ m ∈ K, ∑ l ∈ U.filter (fun l => l.prod.natAbs = m), F m :=
        (Finset.sum_fiberwise_of_maps_to' hmap F).symm
      _ ≤ ∑ m ∈ K, D * F m := by
        apply Finset.sum_le_sum
        intro m hm
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hcard := Finset.card_le_card (show U.filter (fun l => l.prod.natAbs = m) ⊆
            T.filter (fun l => l.prod.natAbs = m) by
          intro l hl
          exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hl).1).1,
            (Finset.mem_filter.1 hl).2⟩)
        have hm1 : 0 < m := (Finset.mem_Icc.1 hm).1
        have Hb := hcard.trans (prod_fiber_le (hua_H N) j m hm1)
        exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr Hb).trans (hD m hm)) (minTerm_nonneg _ _)
      _ = _ := by rw [Finset.mul_sum]
  calc
    _ = (∑ l ∈ Z, ‖hua_S d N l (α : ℝ)‖) +
        ∑ l ∈ U, ‖hua_S d N l (α : ℝ)‖ :=
      (Finset.sum_filter_add_sum_filter_not T (fun l => (0 : ℤ) ∈ l) _).symm
    _ ≤ _ := add_le_add hz hu

theorem general_weyl_rational_spacing (d N q Q : ℕ) (hd : 2 ≤ d) (hN : 1 ≤ N)
    (hq : 1 ≤ q) (hqQ : q ≤ Q) (a : ℤ) (hcop : Int.gcd a q = 1)
    (α D : ℝ) (hD0 : 0 ≤ D)
    (happ : |(d.factorial : ℝ) * α - (a : ℝ) / (q : ℝ)| ≤ 2 / ((q : ℝ) * (Q : ℝ)))
    (hD : ∀ m ∈ Finset.Icc 1 (N ^ (d - 1)),
      (((2 * m.divisors.card) ^ (d - 1) : ℕ) : ℝ) ≤ D) :
    let T := ((hua_H N).card : ℝ)
    let B := (N ^ (d - 1) : ℕ)
    ‖hua_S d N [] (α : ℝ)‖ ^ (2 ^ (d - 1)) ≤
      T ^ (2 ^ (d - 1) - d) *
        (((d - 1 : ℕ) : ℝ) * T ^ (d - 2) * N +
          D * ((B : ℝ) / q + 1) * (6 * N + (q : ℝ) * (Real.log (q : ℝ) + 2))) := by
  dsimp only
  have h1 : d - 2 + 1 = d - 1 := by omega
  have h2 : d - 1 - 1 = d - 2 := by omega
  have h3 : 2 ^ (d - 1) - (d - 2) - 2 = 2 ^ (d - 1) - d := by omega
  have H := extend_differencing d N (d - 2) α
  rw [h1, h3] at H
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have Hsum := estimate_diff_normalized d N (d - 1) (by omega) α D hD
  rw [h2] at Hsum
  push_cast at Hsum
  apply Hsum.trans
  have Hsp := sum_minTerm_le N (N ^ (d - 1)) q Q a ((d.factorial : ℝ) * α) hN hq hqQ hcop happ
  have HH := mul_le_mul_of_nonneg_left Hsp hD0
  have Hfin := add_le_add_left HH
    (((d - 1 : ℕ) : ℝ) * ((KcNearWeylReplay.hua_H N).card : ℝ) ^ (d - 2) * (N : ℝ))
  convert Hfin using 1 <;> ring

end KcNearPointWeyl
