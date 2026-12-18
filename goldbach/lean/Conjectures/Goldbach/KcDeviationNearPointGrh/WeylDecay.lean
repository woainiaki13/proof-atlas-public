import Conjectures.Goldbach.KcDeviationNearPointGrh.GeneralWeyl
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.GCongr

open scoped BigOperators

/-!
SPDX-License-Identifier: Apache-2.0
The divisor-count estimate is adapted from SingleNCubicShiftFourGrh.WeylMinor
at c1c138d86dfc168cc05bd725cfa1de3fdcd79ade, under Apache 2.0.
-/

namespace KcNearPointWeylDecay
open Finset
lemma nat_add_one_le_two_pow (a : ℕ) : a + 1 ≤ 2 ^ a := by
  induction a with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]
    omega

lemma div_two_rpow_le (η : ℝ) (hη : 0 < η) (a : ℕ) :
    ((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (η * (a : ℝ)) ≤ 1 + 1 / (η * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (η * (a : ℝ)) := by positivity
  have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (η * (a : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.one_le_exp (by positivity)
  have hexp : η * (a : ℝ) * Real.log 2 + 1 ≤ (2 : ℝ) ^ (η * (a : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h := Real.add_one_le_exp (Real.log 2 * (η * (a : ℝ)))
    linarith
  rw [div_le_iff₀ h2pos]
  have hpos_prod : 0 < η * Real.log 2 := mul_pos hη hlog2
  have ha_le : (a : ℝ) ≤ (2 : ℝ) ^ (η * (a : ℝ)) / (η * Real.log 2) := by
    rw [le_div_iff₀ hpos_prod]
    linarith
  push_cast
  calc (a : ℝ) + 1
      ≤ (2 : ℝ) ^ (η * (a : ℝ)) / (η * Real.log 2) + (2 : ℝ) ^ (η * (a : ℝ)) := by linarith
    _ = (1 + 1 / (η * Real.log 2)) * (2 : ℝ) ^ (η * (a : ℝ)) := by ring

lemma prime_factor_divisor_ratio (η : ℝ) (hη : 0 < η) {p a : ℕ} (hp : p.Prime) :
    ((a + 1 : ℕ) : ℝ) / ((p : ℝ) ^ a) ^ η ≤
      if p ≤ ⌈(2 : ℝ) ^ (1 / η)⌉₊ then 1 + 1 / (η * Real.log 2) else 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpow_eq : ((p : ℝ) ^ a) ^ η = (p : ℝ) ^ (η * (a : ℝ)) := by
    rw [← Real.rpow_natCast (p : ℝ) a, ← Real.rpow_mul hp_pos.le, mul_comm]
  rw [hpow_eq]
  split_ifs with hsmall
  · have h2le : (2 : ℝ) ^ (η * (a : ℝ)) ≤ (p : ℝ) ^ (η * (a : ℝ)) :=
      Real.rpow_le_rpow (by norm_num) hp_ge2 (by positivity)
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) h2le).trans
      (div_two_rpow_le η hη a)
  · push Not at hsmall
    have h2_le_p : (2 : ℝ) ^ (1 / η) ≤ (p : ℝ) := by
      have h1 : (⌈(2 : ℝ) ^ (1 / η)⌉₊ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hsmall.le
      exact (Nat.le_ceil _).trans h1
    have h2_le_pη : (2 : ℝ) ≤ (p : ℝ) ^ η := by
      have h1 := Real.rpow_le_rpow (by positivity) h2_le_p hη.le
      rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hη.ne',
        Real.rpow_one] at h1
    have hpow2 : (2 : ℝ) ^ a ≤ (p : ℝ) ^ (η * (a : ℝ)) := by
      rw [Real.rpow_mul hp_pos.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by norm_num) h2_le_pη a
    have ha2 : ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := by
      exact_mod_cast nat_add_one_le_two_pow a
    rw [div_le_one (by positivity)]
    exact ha2.trans hpow2

lemma prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma card_divisors_le_rpow (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ η := by
  set P₀ : ℕ := ⌈(2 : ℝ) ^ (1 / η)⌉₊
  set K : ℝ := 1 + 1 / (η * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK1 : 1 ≤ K := by
    dsimp only [K]
    have : 0 < 1 / (η * Real.log 2) := by positivity
    linarith
  refine ⟨K ^ P₀, by positivity, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac_prod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
    have hnat : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
      simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hn0).symm
    conv_lhs => rw [hnat]
    push_cast
    rfl
  have hrpow_prod : (n : ℝ) ^ η = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ η := by
    rw [hfac_prod, prod_rpow_of_nonneg _ _ η (fun p _ => by positivity)]
  rw [← div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ η)]
  rw [Nat.card_divisors hn0, Nat.cast_prod, hrpow_prod, ← Finset.prod_div_distrib]
  have hle1 : ∏ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (n.factorization p)) ^ η ≤
      ∏ p ∈ n.primeFactors, (if p ≤ P₀ then K else 1) := by
    refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
    exact prime_factor_divisor_ratio η hη (Nat.prime_of_mem_primeFactors hp)
  refine hle1.trans ?_
  rw [← Finset.prod_filter]
  have hsub : n.primeFactors.filter (fun p => p ≤ P₀) ⊆ Finset.Icc 1 P₀ := fun p hp => by
    obtain ⟨hpf, hle⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpf).one_le, hle⟩
  calc ∏ _p ∈ n.primeFactors.filter (fun p => p ≤ P₀), K
      = K ^ (n.primeFactors.filter (fun p => p ≤ P₀)).card := by simp
    _ ≤ K ^ (Finset.Icc 1 P₀).card := pow_le_pow_right₀ hK1 (Finset.card_le_card hsub)
    _ = K ^ P₀ := by simp


end KcNearPointWeylDecay

namespace KcNearPointWeylBudget

theorem divisor_fiber_budget
    (tauBound : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ η)
    (j : ℕ) (hj : 0 < j) (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ N n : ℕ, 1 ≤ N → 1 ≤ n → n ≤ N^j →
      ((2 * n.divisors.card : ℕ) : ℝ)^j ≤ D * (N : ℝ)^ε := by
  have hjR : 0 < (j : ℝ) := by exact_mod_cast hj
  let η : ℝ := ε / ((j : ℝ)^2)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨C, hC, ht⟩ := tauBound η hη
  refine ⟨(2*C)^j, by positivity, ?_⟩
  intro N n hN hn hnp
  have hN₀ : 0 ≤ (N : ℝ) := by positivity
  have hnp' : (n : ℝ) ≤ (N : ℝ)^j := by exact_mod_cast hnp
  have hp : (n : ℝ)^η ≤ ((N : ℝ)^j)^η :=
    Real.rpow_le_rpow (by positivity) hnp' hη.le
  push_cast
  calc
    (2 * (n.divisors.card : ℝ)) ^ j ≤ (2 * (C * ((N : ℝ)^j)^η)) ^ j :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left ((ht n hn).trans (mul_le_mul_of_nonneg_left hp hC.le))
          (by norm_num)) j
    _ = (2*C)^j * (((N : ℝ)^j)^η)^j := by rw [← mul_assoc, mul_pow]
    _ = (2*C)^j * (N : ℝ)^ε := by
      have heq : ((j : ℝ)*η)*(j : ℝ) = ε := by
        dsimp [η]
        field_simp [hjR.ne']
        <;> ring
      rw [← Real.rpow_natCast_mul hN₀ j η, ← Real.rpow_mul_natCast hN₀, heq]

end KcNearPointWeylBudget
namespace KcNearPointWeylDecay

open Finset
open KcNearWeylReplay KcNearSpacingReplay

private theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ (2 : ℕ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

private theorem hCard_le (N : ℕ) : ((hua_H N).card : ℝ) ≤ 2 * (N : ℝ) := by
  have ht : (hua_H N).card ≤ 2 * N := by
    rw [hua_H, Int.card_Ioo]
    omega
  exact_mod_cast ht

private theorem log_bound {x t : ℝ} (hx : 1 ≤ x) (ht : 0 < t) :
    Real.log x ≤ x ^ t / t := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) t)
  rw [Real.log_rpow (zero_lt_one.trans_le hx)] at h
  apply (le_div_iff₀ ht).2
  linarith

private theorem spacing_bound
    {d : ℕ} (hd : 2 ≤ d) {x q σ t : ℝ} (hx : 1 ≤ x)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (ht : 0 < t)
    (hq1 : x ^ σ ≤ q) (hq2 : q ≤ x ^ ((d : ℝ) - σ)) :
    (x ^ (d - 1) / q + 1) * (6 * x + q * (Real.log q + 2)) ≤
      (16 + 2 * (d : ℝ) / t) * x ^ ((d : ℝ) - σ + t) := by
  have hxp := zero_lt_one.trans_le hx
  have hqp : 0 < q := (Real.rpow_pos_of_pos hxp _).trans_le hq1
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1 : 1 ≤ d := by omega
  have hexp : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1, Nat.cast_one]
  have hx1 : x ≤ x ^ ((d : ℝ) - σ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith : (1 : ℝ) ≤ (d : ℝ) - σ))
  have hxB : x ^ (d - 1) ≤ x ^ ((d : ℝ) - σ) := by
    rw [← Real.rpow_natCast, hexp]
    apply Real.rpow_le_rpow_of_exponent_le hx
    linarith
  have hqd : q ≤ x ^ d := hq2.trans (by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hx
    linarith)
  have hqge : 1 ≤ x ^ σ := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hx hσ.le
  have hlog0 : 0 ≤ Real.log q := Real.log_nonneg (hqge.trans hq1)
  have hlog : Real.log q ≤ (d : ℝ) * Real.log x := by
    have H := Real.log_le_log hqp hqd
    rwa [Real.log_pow] at H
  have hdiv : x ^ d / q ≤ x ^ ((d : ℝ) - σ) := by
    rw [Real.rpow_sub hxp, Real.rpow_natCast]
    exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hxp _) hq1
  have hmain :
      (x ^ (d - 1) / q + 1) * (6 * x + q * (Real.log q + 2)) =
        6 * (x ^ d / q) + 6 * x + x ^ (d - 1) * (Real.log q + 2) + q * (Real.log q + 2) := by
    have he : x ^ d = x ^ (d - 1) * x := by
      nth_rw 1 [show d = (d - 1) + 1 by omega]
      rw [pow_succ]
    rw [he]
    field_simp [hqp.ne']
    <;> ring
  have hxT : 1 ≤ x ^ t := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hx ht.le
  have hlogX := log_bound hx ht
  calc
    _ = 6 * (x ^ d / q) + 6 * x + x ^ (d - 1) * (Real.log q + 2) +
        q * (Real.log q + 2) := hmain
    _ ≤ 6 * x ^ ((d : ℝ) - σ) + 6 * x ^ ((d : ℝ) - σ) +
        x ^ ((d : ℝ) - σ) * ((d : ℝ) * Real.log x + 2) +
        x ^ ((d : ℝ) - σ) * ((d : ℝ) * Real.log x + 2) := by
      have ha : 0 ≤ Real.log q + 2 := by linarith
      have hb : Real.log q + 2 ≤ (d : ℝ) * Real.log x + 2 := by linarith
      exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hdiv (by norm_num))
        (mul_le_mul_of_nonneg_left hx1 (by norm_num))) (mul_le_mul hxB hb ha (by positivity)))
        (mul_le_mul hq2 hb ha (by positivity))
    _ = (16 + 2 * (d : ℝ) * Real.log x) * x ^ ((d : ℝ) - σ) := by ring
    _ ≤ ((16 + 2 * (d : ℝ) / t) * x ^ t) * x ^ ((d : ℝ) - σ) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hlogX (show 0 ≤ 2 * (d : ℝ) by positivity)
      have hmul16 := mul_le_mul_of_nonneg_left hxT (show 0 ≤ (16 : ℝ) by norm_num)
      have he : (16 + 2 * (d : ℝ) / t) * x ^ t =
          16 * x ^ t + (2 * (d : ℝ)) * (x ^ t / t) := by ring
      rw [he]
      linarith
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hxp]
      rw [show t + ((d : ℝ) - σ) = (d : ℝ) - σ + t by ring]

theorem minor_power_saving_sharp (d : ℕ) (hd : 2 ≤ d) (σ t : ℝ)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (ht : 0 < t) (_htσ : 2 * t < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N q Q : ℕ), 1 ≤ N → 1 ≤ q → q ≤ Q →
      ∀ (a : ℤ), Int.gcd a q = 1 → ∀ α : ℝ,
        |(d.factorial : ℝ) * α - (a : ℝ) / (q : ℝ)| ≤ 2 / ((q : ℝ) * (Q : ℝ)) →
        (N : ℝ) ^ σ ≤ (q : ℝ) → (q : ℝ) ≤ (N : ℝ) ^ ((d : ℝ) - σ) →
        ‖hua_S d N [] α‖ ≤ C * (N : ℝ) ^ (1 - (σ - 2 * t) / ((2 ^ (d - 1) : ℕ) : ℝ)) := by
  let j : ℕ := d - 1
  let eN : ℕ := 2 ^ j
  have hj : 0 < j := by dsimp [j]; omega
  have hE : d ≤ eN := by
    have h := succ_le_two_pow j
    change j + 1 ≤ eN at h
    have he : j + 1 = d := by dsimp [j]; omega
    simpa only [he] using h
  have he0 : eN ≠ 0 := by omega
  have heR : 0 < (eN : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he0
  obtain ⟨D0, hD0, HD⟩ := KcNearPointWeylBudget.divisor_fiber_budget
    card_divisors_le_rpow j hj t ht
  let A : ℝ := (2 : ℝ) ^ (eN - d) *
    (((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) +
      D0 * (16 + 2 * (d : ℝ) / t))
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A ^ ((eN : ℝ)⁻¹), Real.rpow_pos_of_pos hA _, ?_⟩
  intro N q Q hN hq hqQ a hcop α happrox hlo hhi
  let x : ℝ := N
  let T : ℝ := (hua_H N).card
  have hx : 1 ≤ x := by
    change (1 : ℝ) ≤ (N : ℝ)
    exact_mod_cast hN
  have hxp := zero_lt_one.trans_le hx
  have hT : T ≤ 2 * x := hCard_le N
  have hT0 : 0 ≤ T := by positivity
  have hqlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hd1 : 1 ≤ d := by omega
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hcastTerm : x ^ (d - 1) ≤ x ^ ((d : ℝ) - σ + 2 * t) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hd1, Nat.cast_one]
    apply Real.rpow_le_rpow_of_exponent_le hx
    linarith
  have hz :
      (((d - 1 : ℕ) : ℝ) * T ^ (d - 2) * x) ≤
      (((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2)) * x ^ ((d : ℝ) - σ + 2 * t) := by
    calc
      _ ≤ (((d - 1 : ℕ) : ℝ) * (2 * x) ^ (d - 2) * x) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT0 hT _) (by positivity)) hxp.le
      _ = (((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2)) * x ^ (d - 1) := by
        rw [mul_pow, show d - 1 = (d - 2) + 1 by omega, pow_succ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcastTerm (by positivity)
  have hsp := spacing_bound hd hx hσ hσ1 ht hlo hhi
  have hmain := KcNearPointWeyl.general_weyl_rational_spacing d N q Q hd hN hq hqQ a hcop
    α (D0 * x ^ t) (by positivity) happrox (by
      intro m hm
      rw [Finset.mem_Icc] at hm
      push_cast
      have H := HD N m hN hm.1 hm.2
      push_cast at H
      exact H)
  have hmain' : ‖hua_S d N [] α‖ ^ eN ≤ T ^ (eN - d) *
    ((((d - 1 : ℕ) : ℝ) * T ^ (d - 2) * x) +
      (D0 * x ^ t) * ((x ^ (d - 1) / (q : ℝ) + 1) *
         (6 * x + (q : ℝ) * (Real.log (q : ℝ) + 2)))) := by
    simpa only [T, x, eN, j, Nat.cast_pow, mul_assoc] using hmain
  have hmul := mul_le_mul_of_nonneg_left hsp (show 0 ≤ D0 * x ^ t by positivity)
  have hmerge :
      (D0 * x ^ t) * ((16 + 2 * (d : ℝ) / t) * x ^ ((d : ℝ) - σ + t)) =
        (D0 * (16 + 2 * (d : ℝ) / t)) * x ^ ((d : ℝ) - σ + 2 * t) := by
    calc
      _ = (D0 * (16 + 2 * (d : ℝ) / t)) *
          (x ^ t * x ^ ((d : ℝ) - σ + t)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hxp]
        rw [show t + ((d : ℝ) - σ + t) = (d : ℝ) - σ + 2 * t by ring]
  rw [hmerge] at hmul
  have H : ‖hua_S d N [] α‖ ^ eN ≤ A * x ^ ((eN : ℝ) - σ + 2 * t) := by
    let K : ℝ := (((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) +
      D0 * (16 + 2 * (d : ℝ) / t))
    have hsum := add_le_add hz hmul
    rw [← add_mul] at hsum
    refine hmain'.trans ?_
    calc
      _ ≤ (2 * x) ^ (eN - d) * (K * x ^ ((d : ℝ) - σ + 2 * t)) :=
        mul_le_mul (pow_le_pow_left₀ hT0 hT _) hsum (by positivity) (by positivity)
      _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast x (eN - d)]
        change (2 : ℝ) ^ (eN - d) * x ^ ((eN - d : ℕ) : ℝ) *
          (K * x ^ ((d : ℝ) - σ + 2 * t)) = A * x ^ ((eN : ℝ) - σ + 2 * t)
        have heq : ((eN - d : ℕ) : ℝ) + ((d : ℝ) - σ + 2 * t) = (eN : ℝ) - σ + 2 * t := by
          rw [Nat.cast_sub hE]
          ring
        rw [← heq, Real.rpow_add hxp ((eN - d : ℕ) : ℝ) ((d : ℝ) - σ + 2 * t)]
        unfold A K
        ring
  have Hr := Real.rpow_le_rpow (by positivity) H (inv_nonneg.mpr heR.le)
  rw [Real.pow_rpow_inv_natCast (norm_nonneg _) he0, Real.mul_rpow hA.le (by positivity),
    ← Real.rpow_mul hxp.le] at Hr
  have heq : ((eN : ℝ) - σ + 2 * t) * ((eN : ℝ)⁻¹) =
      1 - (σ - 2 * t) / (eN : ℝ) := by
    field_simp [heR.ne']
    <;> ring
  rw [heq] at Hr
  exact Hr


theorem minor_power_saving (d : ℕ) (hd : 2 ≤ d) (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N q Q : ℕ), 1 ≤ N → 1 ≤ q → q ≤ Q →
      ∀ (a : ℤ), Int.gcd a q = 1 → ∀ α : ℝ,
        |(d.factorial : ℝ) * α - (a : ℝ) / (q : ℝ)| ≤ 2 / ((q : ℝ) * (Q : ℝ)) →
        (N : ℝ) ^ σ ≤ (q : ℝ) → (q : ℝ) ≤ (N : ℝ) ^ ((d : ℝ) - σ) →
        ‖hua_S d N [] α‖ ≤ C * (N : ℝ) ^ (1 - σ / (2 * ((2 ^ (d - 1) : ℕ) : ℝ))) := by
  have H := minor_power_saving_sharp d hd σ (σ / 4) hσ hσ1 (by positivity) (by linarith)
  have heq : (σ - 2 * (σ / 4)) / ((2 ^ (d - 1) : ℕ) : ℝ) =
      σ / (2 * ((2 ^ (d - 1) : ℕ) : ℝ)) := by
    have hE : ((2 ^ (d - 1) : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hE]
    <;> ring
  simpa only [heq] using H

private theorem factorial_reduced
    (d N : ℕ) (hN : 1 ≤ N) (a : ℤ) (ha : Int.gcd a N = 1) :
    ∃ (q : ℕ) (b : ℤ), 1 ≤ q ∧ q ≤ N ∧ Int.gcd b q = 1 ∧
      (N : ℝ) ≤ (d.factorial : ℝ) * (q : ℝ) ∧
      (d.factorial : ℝ) * ((a : ℝ) / (N : ℝ)) = (b : ℝ) / (q : ℝ) := by
  let R : ℚ := Rat.divInt ((d.factorial : ℤ) * a) (N : ℤ)
  have hNz : (N : ℤ) ≠ 0 := by omega
  obtain ⟨c, hca, hcN⟩ := Rat.num_den_mk (q := R) hNz
    (show R = Rat.divInt ((d.factorial : ℤ) * a) (N : ℤ) by rfl)
  have hqp : 0 < R.den := R.pos
  have hq1 : 1 ≤ R.den := hqp
  have hqzi : 0 < (R.den : ℤ) := by exact_mod_cast hqp
  have hc : 0 < c := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h hqzi.le
    rw [← hcN] at this
    omega
  have hc1 : 1 ≤ c := by omega
  have hqN : R.den ≤ N := by
    have h := mul_le_mul_of_nonneg_right hc1 hqzi.le
    rw [one_mul, ← hcN] at h
    exact_mod_cast h
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.2 ha
  have hcD : c ∣ (d.factorial : ℤ) := by
    have hdA : c ∣ (d.factorial : ℤ) * a := ⟨R.num, hca⟩
    have hdN : c ∣ (N : ℤ) := ⟨(R.den : ℤ), hcN⟩
    have H := dvd_add (dvd_mul_of_dvd_right hdA u)
      (dvd_mul_of_dvd_right hdN ((d.factorial : ℤ) * v))
    have hh : u * ((d.factorial : ℤ) * a) + (d.factorial : ℤ) * v * (N : ℤ) =
        (d.factorial : ℤ) := by
      calc
        _ = (d.factorial : ℤ) * (u * a + v * (N : ℤ)) := by ring
        _ = _ := by rw [huv, mul_one]
    rwa [hh] at H
  have hcF : c ≤ (d.factorial : ℤ) := by
    have H := Int.natAbs_le_of_dvd_ne_zero hcD
      (by exact_mod_cast Nat.factorial_ne_zero d)
    simp only [Int.natAbs_natCast] at H
    omega
  have hNq : (N : ℝ) ≤ (d.factorial : ℝ) * (R.den : ℝ) := by
    have HH := mul_le_mul_of_nonneg_right hcF hqzi.le
    rw [← hcN] at HH
    exact_mod_cast HH
  have hg : Int.gcd R.num R.den = 1 := by
    simpa [Int.gcd, Nat.Coprime] using R.reduced
  refine ⟨R.den, R.num, hq1, hqN, hg, hNq, ?_⟩
  have H0 : (R : ℝ) = ((d.factorial : ℝ) * (a : ℝ)) / (N : ℝ) := by
    dsimp [R]
    rw [Rat.cast_divInt, Int.cast_mul] <;> push_cast <;> rfl
  have H1 : (R : ℝ) = (R.num : ℝ) / (R.den : ℝ) := by
    have H := congrArg (fun r : ℚ => (r : ℝ)) (Rat.num_divInt_den R).symm
    simpa only [Rat.cast_divInt, Int.cast_natCast] using H
  rw [← mul_div_assoc, ← H0, H1]

theorem complete_power_saving (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ a : ℤ, Int.gcd a N = 1 →
      ‖hua_S d N [] ((a : ℝ) / (N : ℝ))‖ / (N : ℝ) ≤
        C * (N : ℝ) ^ (-((3 / 4 : ℝ) / ((2 ^ (d - 1) : ℕ) : ℝ))) := by
  obtain ⟨B, hB, HB⟩ := minor_power_saving_sharp d hd (7/8) (1/16) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  let K : ℕ := d.factorial ^ 8
  let δ : ℝ := (3 / 4) / ((2 ^ (d - 1) : ℕ) : ℝ)
  have hE : 0 < ((2 ^ (d - 1) : ℕ) : ℝ) := by positivity
  have hE1 : 1 ≤ ((2 ^ (d - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (by positivity : (0 : ℕ) < 2 ^ (d - 1))
  have hδ1 : δ ≤ 1 := by
    change (3 / 4 : ℝ) / ((2 ^ (d - 1) : ℕ) : ℝ) ≤ 1
    apply (div_le_one hE).2
    linarith
  refine ⟨max B (K : ℝ), hB.trans_le (le_max_left _ _), ?_⟩
  intro N hN a ha
  let x : ℝ := N
  have hx : 1 ≤ x := by
    change (1 : ℝ) ≤ (N : ℝ)
    exact_mod_cast hN
  have hxp := zero_lt_one.trans_le hx
  have hcast : ((7 / 8 : ℝ) - 2 * (1 / 16 : ℝ)) / ((2 ^ (d - 1) : ℕ) : ℝ) = δ := by
    norm_num [δ]
  have hb : ‖hua_S d N [] ((a : ℝ) / x)‖ ≤ max B (K : ℝ) * x ^ (1 - δ) := by
    by_cases hNK : K ≤ N
    · obtain ⟨q, b, hq, hqN, hcop, hNq, hφ⟩ := factorial_reduced d N hN a ha
      have hfac : (d.factorial : ℝ) ≤ x ^ (1 / 8 : ℝ) := by
        have h8 : (d.factorial : ℝ) ^ (8 : ℕ) ≤ x := by
          dsimp [K] at hNK
          change (d.factorial : ℝ) ^ (8 : ℕ) ≤ (N : ℝ)
          exact_mod_cast hNK
        have hroot := Real.rpow_le_rpow (by positivity) h8 (by norm_num : (0 : ℝ) ≤ 1 / 8)
        have hpow : (1 / 8 : ℝ) = ((8 : ℕ) : ℝ)⁻¹ := by norm_num
        rw [hpow, Real.pow_rpow_inv_natCast (by positivity) (by decide : (8 : ℕ) ≠ 0), ← hpow] at hroot
        exact hroot
      have hsxp : 0 < x ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hxp _
      have hxs : x ≤ x ^ (1 / 8 : ℝ) * (q : ℝ) := hNq.trans
        (mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg _))
      have hlo : x ^ (7 / 8 : ℝ) ≤ (q : ℝ) := by
        apply (mul_le_mul_iff_left₀ hsxp).1
        rw [← Real.rpow_add hxp, show (7 / 8 : ℝ) + 1 / 8 = 1 by norm_num, Real.rpow_one]
        simpa only [mul_comm] using hxs
      have hqXR : (q : ℝ) ≤ x := by
        change (q : ℝ) ≤ (N : ℝ)
        exact_mod_cast hqN
      have hd1 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hhi : (q : ℝ) ≤ x ^ ((d : ℝ) - 7 / 8) := by
        apply hqXR.trans
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le hx (by linarith : (1 : ℝ) ≤ (d : ℝ) - 7 / 8))
      have happrox : |(d.factorial : ℝ) * ((a : ℝ) / x) - (b : ℝ) / (q : ℝ)| ≤
          2 / ((q : ℝ) * (q : ℝ)) := by
        change |(d.factorial : ℝ) * ((a : ℝ) / (N : ℝ)) - (b : ℝ) / (q : ℝ)| ≤ _
        rw [hφ, sub_self, abs_zero]
        positivity
      have HH := HB N q q hN hq le_rfl b hcop ((a : ℝ) / x) happrox hlo hhi
      rw [hcast] at HH
      exact HH.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hxK : x ≤ (K : ℝ) := by
        change (N : ℝ) ≤ (K : ℝ)
        exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hNK))
      have h1 : 1 ≤ x ^ (1 - δ) := by
        simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hx (sub_nonneg.mpr hδ1)
      calc
        _ ≤ x := KcNearPointWeyl.diff_norm_trivial d N [] _
        _ ≤ max B (K : ℝ) := hxK.trans (le_max_right _ _)
        _ ≤ _ := le_mul_of_one_le_right ((Nat.cast_nonneg K).trans (le_max_right _ _)) h1
  have HH := div_le_div_of_nonneg_right hb hxp.le
  rw [mul_div_assoc, ← Real.rpow_sub_one hxp.ne', show (1 : ℝ) - δ - 1 = -δ by ring] at HH
  exact HH

theorem complete_decay_exponent_budget (d : ℕ) (hd : 2 ≤ d) :
    let κ := (3 / 4 : ℝ) / ((2 ^ (d - 1) : ℕ) : ℝ)
    (d : ℝ) * κ ≤ 1 ∧ 2 < ((2 ^ (d + 1) + 2 : ℕ) : ℝ) * κ := by
  let e := (2 ^ (d - 1) : ℕ)
  have heR : 0 < (e : ℝ) := by dsimp [e]; positivity
  have heNat : d ≤ e := by
    have h := succ_le_two_pow (d - 1)
    change d - 1 + 1 ≤ e at h
    omega
  have he : (d : ℝ) ≤ (e : ℝ) := by exact_mod_cast heNat
  change (d : ℝ) * ((3 / 4 : ℝ) / (e : ℝ)) ≤ 1 ∧
    2 < ((2 ^ (d + 1) + 2 : ℕ) : ℝ) * ((3 / 4 : ℝ) / (e : ℝ))
  constructor
  · rw [← mul_div_assoc]
    apply (div_le_one heR).2
    linarith
  · have hpow : (2 ^ (d + 1) : ℕ) = 4 * e := by
      dsimp [e]
      nth_rw 1 [show d + 1 = 2 + (d - 1) by omega]
      rw [pow_add] <;> rfl
    rw [hpow]
    push_cast
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ heR).2
    linarith

end KcNearPointWeylDecay
