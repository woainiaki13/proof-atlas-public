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

namespace OrderOneEnlarge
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

private theorem twice_geom {R : Type*} [CommRing R] (d : R) (hd : d ^ 2 = 0) (m : ℕ) :
    2 * (∑ i ∈ Finset.range m, (1 + d) ^ i) =
      2 * (m : R) + (m : R) * ((m : R) - 1) * d := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [geom_sum_succ, mul_add, mul_left_comm, ih, Nat.cast_succ]
    apply sub_eq_zero.mp
    calc
      _ = (k : R) * ((k : R) - 1) * d ^ 2 := by ring
      _ = 0 := by rw [hd, mul_zero]

private theorem geom_not_sq {y q : ℕ} (hq : q.Prime) (hodd : Odd q) (hy : 1 ≤ y)
    (hone : (y : ZMod q) = 1) :
    ¬ q ^ 2 ∣ ∑ i ∈ Finset.range q, y ^ i := by
  intro h
  have hdiv : q ∣ y - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hy, Nat.cast_one, hone, sub_self]
  obtain ⟨k, hk⟩ := hdiv
  have he : y = 1 + q * k := by omega
  have hz : (q : ZMod (q ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  have heq := twice_geom ((q : ZMod (q ^ 2)) * k) (by rw [mul_pow, hz, zero_mul]) q
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [he, Nat.cast_sum] at hzero
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul] at hzero
  rw [hzero, mul_zero] at heq
  have htail : (q : ZMod (q ^ 2)) * (q - 1) * (q * k) = 0 := by
    rw [mul_mul_mul_comm, ← sq, hz, zero_mul]
  rw [htail, add_zero] at heq
  have hd : q ^ 2 ∣ q * 2 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
    exact heq.symm
  rw [sq] at hd
  have ht := (Nat.dvd_of_mul_dvd_mul_left hq.pos hd)
  have h2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ht
  exact (by decide : ¬ Odd 2) (h2 ▸ hodd)

def row (n x : ℕ) := (x^n.factorization x).divisors.sum id
def base (n x : ℕ) := x^n.factorization x

private theorem eq_geom {n x : ℕ} (hx : x.Prime) :
    row n x = ∑ i ∈ Finset.range (n.factorization x+1), x^i := by
  simpa [row,ArithmeticFunction.sigma_apply] using
    (ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := n.factorization x) hx)

private theorem pos_and_le {n x : ℕ} (hx : x.Prime) :
    0 < base n x ∧ base n x ≤ row n x := by
  rw [eq_geom hx]
  exact ⟨pow_pos hx.pos _, Finset.single_le_sum (f := fun i : ℕ => x^i)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self _))⟩

def external (n : ℕ) (s : Finset ℕ) :=
  (∏ i ∈ s, row n i) / Nat.gcd (∏ i ∈ s, row n i) (∏ i ∈ s, base n i)


def keep (y q : ℕ) := if q ∣ block y q then block y q / q else block y q

private theorem keep_dvd (y q : ℕ) : keep y q ∣ block y q := by
  unfold keep
  split_ifs with h
  · exact Nat.div_dvd_of_dvd h
  exact dvd_refl _

private theorem lose_one (y q : ℕ) : block y q ∣ q * keep y q := by
  unfold keep
  split_ifs with h
  · exact dvd_of_eq (Nat.mul_div_cancel' h).symm
  exact dvd_mul_left _ _

theorem keep_avoids {y q r : ℕ} (hy : 1 ≤ y) (pq : q.Prime)
    (ho : Odd q) (pr : r.Prime) (h : ¬ q ∣ r-1) :
    ¬ r ∣ keep y q := by
  intro hr
  have hb := hr.trans (keep_dvd y q)
  have hz : (∑ i ∈ Finset.range q, (y : ZMod r)^i) = 0 := by
    simpa [block] using (ZMod.natCast_eq_zero_iff _ _).mpr hb
  have hp : (y : ZMod r)^q = 1 := by
    rw [← sub_eq_zero, ← geom_sum_mul, hz, zero_mul]
  let : Fact r.Prime := ⟨pr⟩
  have hn : (y : ZMod r) ≠ 0 := by
    intro he
    rw [he,zero_pow pq.ne_zero] at hp
    exact zero_ne_one hp
  have he : (y : ZMod r) = 1 := by
    have hd := orderOf_dvd_of_pow_eq_one hp
    rcases (Nat.dvd_prime pq).mp hd with h1|he
    · exact orderOf_eq_one_iff.mp h1
    have hf := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)
    exact (h (he ▸ hf)).elim
  have hq : r ∣ q := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [he] using hz
  have hrq := (Nat.prime_dvd_prime_iff_eq pr pq).mp hq
  subst r
  apply geom_not_sq pq ho hy he
  unfold keep at hr
  rw [ite_eq_left hb] at hr
  have ht := Nat.mul_dvd_mul_left q hr
  rwa [Nat.mul_div_cancel' hb,← sq] at ht

def d (n q x : ℕ) := (n.factorization x + 1)/q
def low (n q x : ℕ) := q * block x (d n q x)
def high (n q x : ℕ) := keep (x^(d n q x)) q

private theorem pieces {n q x : ℕ} (px : x.Prime) (hm : q ∣ n.factorization x+1) :
    high n q x ∣ row n x ∧ row n x ∣ low n q x * high n q x := by
  have he : row n x = block x (d n q x) * block (x^(d n q x)) q := by
    rw [← split px.one_lt,show d n q x*q=n.factorization x+1 from Nat.div_mul_cancel hm]
    exact eq_geom px
  rw [he]
  refine ⟨dvd_mul_of_dvd_right (keep_dvd _ _) _,?_⟩
  unfold low high
  rw [mul_comm q, mul_assoc]
  exact Nat.mul_dvd_mul_left _ (lose_one _ _)

private theorem denominator {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    (∏ i ∈ s, row n i) ∣ external n s * ∏ i ∈ s, base n i ∧
    (∀ A : ℕ, (∏ i ∈ s, row n i) ∣ A * ∏ i ∈ s, base n i → external n s ∣ A) := by
  let F := ∏ i ∈ s, row n i
  let B := ∏ i ∈ s, base n i
  let G := Nat.gcd F B
  have hb : 0 < B := Finset.prod_pos fun i hi =>
    (pos_and_le (n:=n) (Nat.prime_of_mem_primeFactors (hs hi))).1
  have hg : 0 < G := Nat.gcd_pos_of_pos_right F hb
  have hh : external n s * G = F := Nat.div_mul_cancel (Nat.gcd_dvd_left F B)
  constructor
  · change F ∣ external n s * B
    exact (dvd_of_eq hh.symm).trans (Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right F B))
  intro A ha
  have hd : F ∣ A * G := by
    change F ∣ A * Nat.gcd F B
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_left F A) ha
  rw [← hh] at hd
  exact Nat.dvd_of_mul_dvd_mul_right hg hd


private theorem across {n q : ℕ} {s t : Finset ℕ} (pq : q.Prime) (ho : Odd q)
    (hs : s ∪ t ⊆ n.primeFactors) (hdis : Disjoint s t)
    (ha : ∀ r ∈ t, ¬ q ∣ r-1) (hm : ∀ x ∈ s ∪ t, q ∣ n.factorization x+1)
    (u : Finset ℕ) (hu : u ⊆ s ∪ t) :
    (∏ x ∈ u, row n x) ∣
      (∏ x ∈ u, low n q x) * (external n (s ∪ t) * ∏ x ∈ s, base n x) := by
  have hp : ∀ x ∈ s ∪ t, Nat.Prime x := fun x h => Nat.prime_of_mem_primeFactors (hs h)
  have hd : (∏ x ∈ u, high n q x) ∣ ∏ x ∈ s ∪ t, row n x := by
    apply dvd_trans _ (Finset.prod_dvd_prod_of_subset u (s ∪ t) (row n) hu)
    exact Finset.prod_dvd_prod_of_dvd _ _ fun x h =>
      (pieces (hp x (hu h)) (hm x (hu h))).1
  have hc : Nat.Coprime (∏ x ∈ u, high n q x) (∏ r ∈ t, base n r) := by
    refine Nat.coprime_prod_left_iff.mpr fun x hx => Nat.coprime_prod_right_iff.mpr fun r hr => ?_
    have pr := hp r (Finset.mem_union_right _ hr)
    have hne := keep_avoids (show 1 ≤ x^d n q x from pow_pos (hp x (hu hx)).pos _)
      pq ho pr (ha r hr)
    exact ((pr.coprime_iff_not_dvd.mpr hne).symm).pow_right _
  have hl := hd.trans (denominator hs).1
  rw [Finset.prod_union hdis, ← mul_assoc] at hl
  have hc' := hc.dvd_of_dvd_mul_right hl
  apply dvd_trans _ (Nat.mul_dvd_mul_left _ hc')
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun x h =>
    (pieces (hp x (hu h)) (hm x (hu h))).2

theorem enlarge {n q : ℕ} {s t : Finset ℕ} (pq : q.Prime) (ho : Odd q)
    (hs : s ∪ t ⊆ n.primeFactors) (hdis : Disjoint s t)
    (ha : ∀ r ∈ t, ¬ q ∣ r-1) (hm : ∀ x ∈ s ∪ t, q ∣ n.factorization x+1) :
    external n s ∣ (∏ x ∈ s, low n q x) * external n (s ∪ t) ∧
    (∏ x ∈ t, row n x) ≤ (∏ x ∈ s ∪ t, low n q x) * external n (s ∪ t) := by
  have hsu : s ⊆ s ∪ t := Finset.subset_union_left
  have hp : ∀ x ∈ s ∪ t, Nat.Prime x := fun x h => Nat.prime_of_mem_primeFactors (hs h)
  constructor
  · apply (denominator (hsu.trans hs)).2
    rw [mul_assoc]
    exact across pq ho hs hdis ha hm s hsu
  have hbase : 0 < ∏ x ∈ s, base n x :=
    Finset.prod_pos fun x h => (pos_and_le (n:=n) (hp _ (hsu h))).1
  have ht : (∏ x ∈ s, base n x) ≤ ∏ x ∈ s, row n x :=
    Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun x h => (pos_and_le (hp _ (hsu h))).2
  have ha' := across pq ho hs hdis ha hm (s ∪ t) (Finset.Subset.refl _)
  rw [Finset.prod_union hdis (f:=row n),← mul_assoc] at ha'
  have hlow : 0 < ∏ x ∈ s ∪ t, low n q x := by
    refine Finset.prod_pos fun x h => Nat.mul_pos pq.pos (block_pos ?_)
    exact Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) (hm x h)) pq.pos
  have hr : 0 < ∏ x ∈ s ∪ t, row n x := by
    refine Finset.prod_pos fun x h => ?_
    exact (pos_and_le (n:=n) (hp _ h)).1.trans_le (pos_and_le (hp _ h)).2
  have he : 0 < external n (s ∪ t) := Nat.div_pos
    (Nat.le_of_dvd hr (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hr)
  apply Nat.le_of_mul_le_mul_right _ hbase
  apply le_trans _ (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hlow he) hbase) ha')
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ ht

#print axioms OrderOneEnlarge.enlarge
#print axioms OrderOneEnlarge.keep_avoids
end OrderOneEnlarge
