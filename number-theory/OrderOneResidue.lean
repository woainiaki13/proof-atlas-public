import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

namespace OrderOneResidue
open Finset

def block (x m : ℕ) := ∑ i ∈ Finset.range m, x^i

private theorem block_pos {x m : ℕ} (hm : 0 < m) : 0 < block x m := by
  apply lt_of_lt_of_le (show 0 < x^0 by simp)
  exact Finset.single_le_sum (f := fun i : ℕ => x^i) (fun i _ => Nat.zero_le _)
    (Finset.mem_range.mpr hm)

private theorem block_eq {x : ℕ} (hx : 1 ≤ x) (m : ℕ) :
    block x m * (x-1) + 1 = x^m := by
  simpa only [block, Nat.sub_add_cancel hx] using geom_sum_mul_add (x-1) m

private theorem split {x : ℕ} (hx : 1 < x) (m n : ℕ) :
    block x (m*n) = block x m * block (x^m) n := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < x-1 by omega)
  have hm := block_eq hx.le m
  have he : block x m * (x-1) = x^m-1 := by omega
  have hmn := block_eq hx.le (m*n)
  have hpow := block_eq (show 1 ≤ x^m from pow_pos (by omega : 0 < x) m) n
  rw [pow_mul] at hmn
  rw [mul_right_comm, he, mul_comm (x^m-1)]
  omega


private theorem root {r x m : ℕ} (h : r ∣ block x m) : (x : ZMod r)^m = 1 := by
  have hv : (∑ i ∈ Finset.range m, (x : ZMod r)^i) = 0 := by
    simpa [block] using (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [← sub_eq_zero, ← geom_sum_mul, hv, zero_mul]

private theorem at_one {x r k : ℕ} (he : (x : ZMod r) = 1)
    (h : r ∣ block x k) : r ∣ k := by
  rw [← ZMod.natCast_eq_zero_iff]
  simpa [block,he] using (ZMod.natCast_eq_zero_iff _ _).mpr h

private theorem lower {x m : ℕ} (hm : 0 < m) : x^(m-1) ≤ block x m :=
  Finset.single_le_sum (f:=fun i : ℕ => x^i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by omega : m-1 < m))

private theorem upper {x m : ℕ} (hx : 1 < x) : block x m ≤ x^m := by
  have h := block_eq hx.le m
  have h' := Nat.le_mul_of_pos_right (block x m) (by omega : 0 < x-1)
  omega

theorem coprime_blocks {x a b : ℕ} (hc : a.Coprime b) :
    (block x a).Coprime (block x b) := by
  apply Nat.coprime_of_dvd'
  intro p _ ha hb
  have h1 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (root ha))
    (orderOf_dvd_of_pow_eq_one (root hb))
  rw [hc.gcd_eq_one] at h1
  have he := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one h1)
  have hd := Nat.dvd_gcd (at_one he ha) (at_one he hb)
  rwa [hc.gcd_eq_one] at hd

theorem residual_gap {x q j r b : ℕ} (hx : 1 < x) (pq : q.Prime) (hq : 3 ≤ q)
    (hj : 2 ≤ j) (rprime : r.Prime) (hr : q < r) (hn : ¬ q ∣ j)
    (hd : r^b ∣ block (x^q) j) :
    r^b * x^(j-1) ≤ block (x^q) j := by
  have he : block x q * block (x^q) j = block x j * block (x^j) q := by
    rw [← split hx,← split hx,mul_comm q]
  have hc : (block x j).Coprime (block x q) :=
    coprime_blocks (pq.coprime_iff_not_dvd.mpr hn).symm
  have hjd : block x j ∣ block (x^q) j := by
    apply hc.dvd_of_dvd_mul_left
    rw [he]
    exact dvd_mul_right _ _
  by_cases h : r ∣ block x j
  · have hn' : ¬ r ∣ block (x^j) q := by
      have heq : ((x^j : ℕ) : ZMod r) = 1 := by rw [Nat.cast_pow, root h]
      exact fun hdiv => Nat.not_dvd_of_pos_of_lt pq.pos hr (at_one heq hdiv)
    have hd' : r^b ∣ block x j * block (x^j) q := by rw [← he]; exact dvd_mul_of_dvd_right hd _
    have hle := Nat.le_of_dvd (block_pos (by omega : 0 < j))
      (((rprime.coprime_iff_not_dvd.mpr hn').pow_left b).dvd_of_dvd_mul_right hd')
    apply le_trans (Nat.mul_le_mul_right (x^(j-1)) (hle.trans (upper hx)))
    rw [← pow_add]
    apply le_trans _ (lower (x:=x^q) (by omega : 0 < j))
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by omega : 0 < x)
    have := Nat.mul_le_mul_right (j-1) hq
    omega
  have hm := ((rprime.coprime_iff_not_dvd.mpr h).pow_left b).mul_dvd_of_dvd_of_dvd hd hjd
  exact (Nat.mul_le_mul_left _ (lower (by omega : 0 < j))).trans
    (Nat.le_of_dvd (block_pos (by omega : 0 < j)) hm)


theorem multiple_gap {x q k r b : ℕ} (hx : 1 < x) (pq : q.Prime)
    (hk : 2 ≤ k) (pr : r.Prime) (hr : k < r) (hd : r^b ∣ block (x^q) (q*k)) :
    r^b * x^(q*(q-1)) ≤ block (x^q) (q*k) := by
  have hx1 : 1 < x^q := Nat.one_lt_pow pq.ne_zero hx
  rw [split hx1] at hd ⊢
  rw [pow_mul]
  by_cases h : r ∣ block (x^q) q
  · have he : (((x^q)^q : ℕ) : ZMod r) = 1 := by rw [Nat.cast_pow, root h]
    have hn : ¬ r ∣ block ((x^q)^q) k := fun hdiv =>
      Nat.not_dvd_of_pos_of_lt (by omega : 0 < k) hr (at_one he hdiv)
    have hb := ((pr.coprime_iff_not_dvd.mpr hn).pow_left b).dvd_of_dvd_mul_right hd
    refine Nat.mul_le_mul (Nat.le_of_dvd (block_pos pq.pos) hb) ?_
    apply le_trans (Nat.pow_le_pow_right (show 0 < x^q by omega) (Nat.sub_le q 1))
    have h1 := Finset.single_le_sum (f:=fun i : ℕ => ((x^q)^q)^i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega : 1 < k))
    simpa [block] using h1
  · have hb := ((pr.coprime_iff_not_dvd.mpr h).pow_left b).dvd_of_dvd_mul_left hd
    rw [mul_comm (block (x^q) q)]
    exact Nat.mul_le_mul (Nat.le_of_dvd (block_pos (by omega : 0 < k)) hb) (lower pq.pos)

theorem square_column {q x r : ℕ} (pq : q.Prime) (pr : r.Prime) (hr : q < r)
    (hd : r ∣ block (x^q) q) : q^2 ∣ r-1 := by
  let : Fact r.Prime := ⟨pr⟩
  have hne : (x : ZMod r)^q ≠ 1 := by
    intro h
    have h1 : ((x^q : ℕ) : ZMod r) = 1 := by rw [Nat.cast_pow,h]
    exact Nat.not_dvd_of_pos_of_lt pq.pos hr (at_one h1 hd)
  have he := root hd
  rw [Nat.cast_pow,← pow_mul,← sq] at he
  have h0 : (x : ZMod r) ≠ 0 := by
    intro h
    rw [h,zero_pow (pow_ne_zero _ pq.ne_zero)] at he
    exact zero_ne_one he
  have ht := orderOf_dvd_of_pow_eq_one he
  obtain ⟨d,hd',hde⟩ := (Nat.dvd_prime_pow pq).mp ht
  have heq : d = 2 := by
    by_contra h
    have hl : d ≤ 1 := by omega
    apply hne
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [hde]
    simpa using pow_dvd_pow q hl
  rw [heq] at hde
  rw [← hde]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)

#print axioms OrderOneResidue.residual_gap
#print axioms OrderOneResidue.multiple_gap
#print axioms OrderOneResidue.square_column
end OrderOneResidue
