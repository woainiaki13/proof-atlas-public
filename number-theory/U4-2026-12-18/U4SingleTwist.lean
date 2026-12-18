import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Finset

namespace U4SingleTwist

/-- A class where all old conductors have a constant divisibility pattern
cannot contain two primes, of which exactly one divides a repeated conductor. -/
theorem fresh {old E : Finset ℕ} (p r q : ℕ)
    (hp : p ∈ E) (hr : r ∈ E) (pr : r.Prime)
    (hne : r ≠ p) (pp : p.Prime) (hcop : ¬ r ∣ q)
    (pattern : ∀ f ∈ old, ∀ a ∈ E, ∀ b ∈ E, a ∣ f ↔ b ∣ f) :
    p*q ∉ old := by
  intro h
  have hdiv := (pattern (p*q) h p hp r hr).mp (Nat.dvd_mul_right p q)
  rcases pr.dvd_mul.mp hdiv with h1 | h2
  · rcases (Nat.dvd_prime pp).mp h1 with h3 | h4
    · exact pr.ne_one h3
    · exact hne h4
  · exact hcop h2

/-- A joint hit descends to one factor, with the discrepancy of the repair
    measured directly on the true environment character. -/
theorem one_factor {I : Finset ℕ} {q : ℕ}
    (χ : DirichletCharacter ℂ q) (m p H : ℕ) (w b : ℕ → ℂ)
    (err Q : ℝ)
    (he : ∑ n ∈ I, ‖b n - (if m ∣ H-n then w n else 0)‖ ≤ err)
    (hc : ∀ n ∈ I, ‖χ (n : ZMod q)‖ ≤ 1)
    (hs : Q < ‖∑ n ∈ I, (if p ∣ H-n then (if m ∣ H-n then w n else 0) else 0) * χ (n : ZMod q)‖) :
    Q-err < ‖∑ n ∈ I, (if p ∣ H-n then b n else 0) * χ (n : ZMod q)‖ := by
  let a (n : ℕ) : ℂ := if p ∣ H-n then (if m ∣ H-n then w n else 0) else 0
  let u (n : ℕ) : ℂ := if p ∣ H-n then b n else 0
  let g (n : ℕ) := χ (n : ZMod q)
  have h : ‖(∑ n ∈ I, u n * g n) - ∑ n ∈ I, a n * g n‖ ≤ err := by
    rw [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    refine (sum_le_sum ?_).trans he
    intro n hn
    rw [← sub_mul, Complex.norm_mul]
    have hng : ‖g n‖ ≤ 1 := hc n hn
    have h1 := mul_le_mul_of_nonneg_left hng (norm_nonneg (u n - a n))
    rw [mul_one] at h1
    apply h1.trans
    by_cases hd : p ∣ H-n
    · simp [u,a,hd]
    · simp [u,a,hd]
  have h2 := norm_sub_norm_le (∑ n ∈ I, a n * g n) (∑ n ∈ I, u n * g n)
  rw [norm_sub_rev] at h2
  change Q < ‖∑ n ∈ I, a n * g n‖ at hs
  change Q-err < ‖∑ n ∈ I, u n * g n‖
  linarith

/-- Two bad choices of the real interpolation parameter must be close,
    irrespective of the other blocks' complex phases. -/
theorem short_bad_interval (z v : ℂ) (s t R : ℝ)
    (hs : ‖z + (s : ℂ)*v‖ ≤ R) (ht : ‖z + (t : ℂ)*v‖ ≤ R) :
    |s-t| * ‖v‖ ≤ 2*R := by
  have h := norm_sub_le (z + (s : ℂ)*v) (z + (t : ℂ)*v)
  have e : z + (s : ℂ)*v - (z + (t : ℂ)*v) = ((s-t : ℝ) : ℂ)*v := by
    rw [Complex.ofReal_sub]
    ring
  rw [e, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
  linarith

#check @fresh
#check @one_factor
#check @short_bad_interval
#print axioms fresh
#print axioms one_factor
#print axioms short_bad_interval
end U4SingleTwist
