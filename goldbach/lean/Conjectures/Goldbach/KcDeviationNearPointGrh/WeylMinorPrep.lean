import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.LinearCombination

namespace KcNearPointWeyl

open Polynomial

noncomputable def iterDiff (d : ℕ) : List ℤ → ℤ[X]
  | [] => X ^ d
  | s :: l => (iterDiff d l).comp (X + C s) - iterDiff d l

private theorem diff_coeff (Q : ℤ[X]) (h : ℤ) (k : ℕ) :
    (Q.comp (X + C h) - Q).coeff k =
      (hasseDeriv k Q).eval h - Q.coeff k := by
  rw [coeff_sub, ← taylor_apply, taylor_coeff]

theorem diff_degree_le (Q : ℤ[X]) (h : ℤ) (m : ℕ)
    (hQ : Q.natDegree ≤ m + 1) :
    (Q.comp (X + C h) - Q).natDegree ≤ m := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [diff_coeff]
  have hd : (hasseDeriv k Q).natDegree ≤ 0 := by
    have := natDegree_hasseDeriv_le Q k
    omega
  rw [eq_C_of_natDegree_le_zero hd, eval_C, hasseDeriv_coeff]
  simp

theorem diff_top_coeff (Q : ℤ[X]) (h : ℤ) (m : ℕ)
    (hQ : Q.natDegree ≤ m + 1) :
    (Q.comp (X + C h) - Q).coeff m =
      ((m : ℤ) + 1) * Q.coeff (m + 1) * h := by
  rw [diff_coeff]
  have hd : (hasseDeriv m Q).natDegree < 2 := by
    have := natDegree_hasseDeriv_le Q m
    omega
  rw [eval_eq_sum_range' hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hasseDeriv_coeff,
    zero_add, Nat.choose_self, pow_zero, pow_one]
  have hc : (1 + m).choose m = m + 1 := by
    rw [add_comm]
    exact Nat.choose_succ_self_right m
  rw [hc, add_comm 1 m]
  push_cast
  ring

theorem iterDiff_degree_coeff (d : ℕ) (l : List ℤ) (hl : l.length ≤ d) :
    (iterDiff d l).natDegree ≤ d - l.length ∧
    (iterDiff d l).coeff (d - l.length) * ((d - l.length).factorial : ℤ) =
      (d.factorial : ℤ) * l.prod := by
  induction l with
  | nil =>
    simp [iterDiff]
  | cons h l ih =>
    have hl' : l.length ≤ d := by simp only [List.length_cons] at hl; omega
    obtain ⟨hdeg, hcoeff⟩ := ih hl'
    have hsub : d - l.length = (d - (h :: l).length) + 1 := by
      simp only [List.length_cons] at hl ⊢
      omega
    rw [hsub] at hdeg hcoeff
    constructor
    · rw [iterDiff]
      exact diff_degree_le _ h _ hdeg
    · rw [iterDiff, diff_top_coeff _ h _ hdeg]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcoeff
      rw [List.prod_cons]
      linear_combination h * hcoeff

theorem iterDiff_linear (d : ℕ) (l : List ℤ) (hl : l.length + 1 = d) :
    iterDiff d l =
      C ((iterDiff d l).coeff 0) + C ((d.factorial : ℤ) * l.prod) * X := by
  have hld : l.length ≤ d := by omega
  obtain ⟨hdeg, htop⟩ := iterDiff_degree_coeff d l hld
  have hs : d - l.length = 1 := by omega
  rw [hs] at hdeg htop
  have hcoeff : (iterDiff d l).coeff 1 = (d.factorial : ℤ) * l.prod := by simpa using htop
  apply AddMonoidAlgebra.ext
  apply DFunLike.ext
  intro k
  rw [coeff_add, coeff_C, coeff_C_mul_X]
  rcases k with _ | (_ | k)
  · simp
  · simp [hcoeff]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : (iterDiff d l).natDegree < k + 2)]
    simp

theorem iterDiff_linear_eval_add (d : ℕ) (l : List ℤ) (hl : l.length + 1 = d)
    (x y : ℤ) :
    (iterDiff d l).eval (x + y) = (iterDiff d l).eval x + (d.factorial : ℤ) * l.prod * y := by
  conv_lhs => rw [iterDiff_linear d l hl]
  conv_rhs =>
    arg 1
    rw [iterDiff_linear d l hl]
  simp only [eval_add, eval_C, eval_mul, eval_X]
  ring


def diffDomain (N : ℕ) : List ℤ → Finset ℤ
  | [] => (Finset.Icc 1 N).image (fun n : ℕ => (n : ℤ))
  | h :: l => (diffDomain N l).filter (fun x => x + h ∈ diffDomain N l)

theorem diffDomain_is_interval (N : ℕ) (l : List ℤ) :
    ∃ a b : ℤ, diffDomain N l = Finset.Icc a b := by
  induction l with
  | nil =>
    refine ⟨1, N, ?_⟩
    ext x
    simp only [diffDomain, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨n, ⟨hn, hN⟩, rfl⟩
      omega
    · rintro ⟨hx, hN⟩
      refine ⟨x.toNat, ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
  | cons h l ih =>
    obtain ⟨a, b, hab⟩ := ih
    refine ⟨max a (a - h), min b (b - h), ?_⟩
    ext x
    rw [diffDomain, hab]
    simp only [Finset.mem_filter, Finset.mem_Icc, max_le_iff, le_min_iff]
    omega

end KcNearPointWeyl
