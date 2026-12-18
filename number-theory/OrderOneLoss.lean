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

namespace OrderOneLoss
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

private theorem smaller {x q : ℕ} (hx : x.Prime) (h : q ∣ x - 1) : q < x := by
  have hx2 := hx.two_le
  have := Nat.le_of_dvd (show 0 < x - 1 by omega) h
  omega

private theorem cast_one {x q : ℕ} (hx : x.Prime) :
    (x : ZMod q) = 1 ↔ q ∣ x - 1 := by
  have h := hx.one_lt
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (show 1 ≤ x by omega), Nat.cast_one,
    sub_eq_zero]

private theorem combine {s : Finset ℕ} {f : ℕ → ℕ} {P : ℕ}
    (hp : ∀ q ∈ s, Nat.Prime q) (hd : ∀ q ∈ s, q^(f q) ∣ P) :
    (∏ q ∈ s, q^(f q)) ∣ P := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hmem : ∀ i ∈ s, i ∈ insert a s := fun i hi => Finset.mem_insert_of_mem hi
    have haa := Finset.mem_insert_self a s
    have hc : Nat.Coprime (a^(f a)) (∏ i ∈ s, i^(f i)) := by
      refine Nat.coprime_prod_right_iff.mpr fun i hi =>
        Nat.coprime_pow_primes _ _ (hp a haa) (hp i (hmem i hi)) ?_
      exact fun he => ha (he.symm ▸ hi)
    rw [Finset.prod_insert ha]
    exact hc.mul_dvd_of_dvd_of_dvd (hd a haa)
      (ih (fun i hi => hp i (hmem i hi)) (fun i hi => hd i (hmem i hi)))


def cost (x q j : ℕ) := block (x^(q^j)) q / q
def row (D x : ℕ) := block x (D.factorization x+1)

theorem layer {x q j : ℕ} (px : x.Prime) (pq : q.Prime)
    (hodd : Odd q) (hd : q ∣ x-1) :
    q * cost x q j = block (x^(q^j)) q ∧
    q^(q^(j+1)) ≤ (cost x q j)^3 ∧
    ∀ r : ℕ, r.Prime → r ∣ cost x q j →
       orderOf (x : ZMod r) = q^(j+1) ∧ q^(j+1) ∣ r-1 := by
  let y := x^(q^j)
  have hy : x ≤ y := Nat.le_self_pow (pow_ne_zero _ pq.ne_zero) _
  have hqy := (smaller px hd).trans_le hy
  have hone : (y : ZMod q) = 1 := by simp [y,(cast_one px).mpr hd]
  have hqG : q ∣ block y q := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp [block,hone]
  have hc : q * cost x q j = block y q := Nat.mul_div_cancel' hqG
  have hq3 : 3 ≤ q := by
    have := pq.two_le
    have hne : q ≠ 2 := by intro h; subst q; exact (by decide : ¬ Odd 2) hodd
    omega
  refine ⟨hc,?_,?_⟩
  · have hlow : y^(q-2) ≤ cost x q j := by
      apply Nat.le_of_mul_le_mul_left _ pq.pos
      rw [hc]
      calc
        _ ≤ y*y^(q-2) := Nat.mul_le_mul_right _ hqy.le
        _ = y^(q-1) := by rw [← pow_succ',show q-2+1=q-1 by omega]
        _ ≤ block y q := Finset.single_le_sum (f := fun i => y^i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    apply le_trans _ (Nat.pow_le_pow_left hlow 3)
    rw [pow_succ q j,pow_mul q (q^j),← pow_mul y]
    have hl : q^(q^j) ≤ y := Nat.pow_le_pow_left (smaller px hd).le _
    exact (Nat.pow_le_pow_left hl q).trans (Nat.pow_le_pow_right
      (show 0 < y by omega) (by omega))
  intro r pr hrc
  have hrq : ¬ r ∣ q := by
    intro he
    have hh := (Nat.prime_dvd_prime_iff_eq pr pq).mp he
    have hs : ¬ q^2 ∣ block y q := geom_not_sq pq hodd (px.one_lt.le.trans hy) hone
    apply hs
    rw [← hc,sq]
    exact Nat.mul_dvd_mul_left q (hh ▸ hrc)
  have hrG : r ∣ block y q := by rw [← hc]; exact dvd_mul_of_dvd_right hrc q
  have hzero : (∑ i ∈ Finset.range q, (y : ZMod r) ^ i) = 0 := by
    simpa [block] using (ZMod.natCast_eq_zero_iff (block y q) r).mpr hrG
  have hno : (y : ZMod r) ≠ 1 := by
    intro he
    apply hrq
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [he] using hzero
  have hpow : (y : ZMod r) ^ q = 1 := by
    rw [← sub_eq_zero, ← geom_sum_mul, hzero, zero_mul]
  let : Fact q.Prime := ⟨pq⟩
  let : Fact r.Prime := ⟨pr⟩
  have he : orderOf (x : ZMod r) = q^(j+1) := by
    apply orderOf_eq_prime_pow
    · simpa [y] using hno
    · rw [pow_succ,pow_mul]
      simpa [y] using hpow
  have hnz : (x : ZMod r) ≠ 0 := by
    intro hh
    rw [hh,orderOf_zero] at he
    exact pow_ne_zero _ pq.ne_zero he.symm
  refine ⟨he,?_⟩
  rw [← he]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hnz)

theorem cost_dvd {D x q j : ℕ} (px : x.Prime) (pq : q.Prime)
    (hodd : Odd q) (hd : q ∣ x-1) (hm : q^(j+1) ∣ D.factorization x+1) :
    cost x q j ∣ row D x := by
  obtain ⟨m,hm'⟩ := hm
  unfold row
  rw [hm',split px.one_lt,pow_succ,split px.one_lt (q^j) q]
  apply dvd_mul_of_dvd_left
  apply dvd_mul_of_dvd_right
  rw [← (layer (j:=j) px pq hodd hd).1]
  exact dvd_mul_left _ _


theorem joint {D p e : ℕ} {s : Finset ℕ} (x j : ℕ → ℕ)
    (ho : Odd D) (pp : p.Prime) (hsig : D.divisors.sum id ∣ 2 * p^e * D)
    (hs : s ⊆ D.primeFactors)
    (hw : ∀ q ∈ s, x q ∈ D.primeFactors ∧ q ∣ x q-1 ∧
        q^(j q+1) ∣ D.factorization (x q)+1)
    (hm : ∀ q ∈ s, ∀ r ∈ D.primeFactors, orderOf (x q : ZMod r) ≠ q^(j q+1)) :
    Set.InjOn x (s : Set ℕ) ∧
    (∏ q ∈ s, q^(j q+1)) ∣ p-1 ∧
    (∏ q ∈ s, cost (x q) q (j q)) ∣ p^e ∧
    (∏ q ∈ s, q^(q^(j q+1))) ≤ (p^e)^3 := by
  classical
  have hD : D ≠ 0 := by obtain ⟨w,hw⟩ := ho; omega
  have htop : (∏ i ∈ D.primeFactors, row D i) ∣ 2 * p^e * D := by
    have he : (∏ i ∈ D.primeFactors, row D i) = D.divisors.sum id := by
      change _ = ∑ i ∈ D.divisors, i
      rw [Nat.sum_divisors hD]
      apply Finset.prod_congr rfl
      intro y hy
      symm
      simpa [row,block,ArithmeticFunction.sigma_apply] using
        (ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := D.factorization y)
          (Nat.prime_of_mem_primeFactors hy))
    rw [he]; exact hsig
  let c : ℕ → ℕ := fun q => cost (x q) q (j q)
  have hp : ∀ q ∈ s, Nat.Prime q := fun _ h => Nat.prime_of_mem_primeFactors (hs h)
  have hodd : ∀ q ∈ s, Odd q := fun _ h => ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hs h))
  have hcost : ∀ q ∈ s, c q ∣ row D (x q) := by
    intro q hq
    obtain ⟨hx,hd,hk⟩ := hw q hq
    exact cost_dvd (Nat.prime_of_mem_primeFactors hx) (hp q hq) (hodd q hq) hd hk
  have hl : ∀ q ∈ s, q^(q^(j q+1)) ≤ c q ^ 3 := by
    intro q hq
    obtain ⟨hx,hd,_⟩ := hw q hq
    exact (layer (Nat.prime_of_mem_primeFactors hx) (hp q hq) (hodd q hq) hd).2.1
  have heads : ∀ q ∈ s, ∀ r : ℕ, r.Prime → r ∣ c q →
        r ≠ 2 ∧ ¬ r ∣ D ∧ r = p ∧
        orderOf (x q : ZMod r) = q^(j q+1) ∧ q^(j q+1) ∣ r-1 := by
    intro q hq r pr hr
    obtain ⟨hx,hd,_⟩ := hw q hq
    obtain ⟨he,hdiv⟩ := (layer (j:=j q)
      (Nat.prime_of_mem_primeFactors hx) (hp q hq) (hodd q hq) hd).2.2 r pr hr
    have hr2 : r ≠ 2 := by
      have h1 : 1 < q^(j q+1) := one_lt_pow₀ (hp q hq).one_lt (Nat.succ_ne_zero (j q))
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt pr.one_lt) hdiv
      omega
    have hnr : ¬ r ∣ D := fun h => hm q hq r (pr.mem_primeFactors h hD) he
    have ht : r ∣ 2 * p^e * D := (hr.trans (hcost q hq)).trans
      ((Finset.dvd_prod_of_mem (row D) hx).trans htop)
    have hrp : r ∣ p^e := (pr.dvd_mul.mp ((pr.dvd_mul.mp ht).resolve_right hnr)).resolve_left
      (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h))
    exact ⟨hr2,hnr,(Nat.prime_dvd_prime_iff_eq pr pp).mp (pr.dvd_of_dvd_pow hrp),he,hdiv⟩
  have both : ∀ q ∈ s, orderOf (x q : ZMod p) = q^(j q+1) ∧ q^(j q+1) ∣ p-1 := by
    intro q hq
    have hne : c q ≠ 1 := by
      intro h
      have ht := hl q hq
      rw [h,one_pow] at ht
      exact (one_lt_pow₀ (hp q hq).one_lt (pow_ne_zero _ (hp q hq).ne_zero)).not_ge ht
    obtain ⟨r,pr,hr⟩ := Nat.exists_prime_and_dvd hne
    obtain ⟨_,_,e',hh⟩ := heads q hq r pr hr
    subst r
    exact hh
  have hi : Set.InjOn x (s : Set ℕ) := by
    intro a ha b hb he
    have h1 := (both a ha).1
    rw [he,(both b hb).1] at h1
    have hd : a ∣ b^(j b+1) := by rw [h1]; exact dvd_pow_self a (Nat.succ_ne_zero _)
    exact (Nat.prime_dvd_prime_iff_eq (hp a ha) (hp b hb)).mp ((hp a ha).dvd_of_dvd_pow hd)
  have hsub : s.image x ⊆ D.primeFactors := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hr
    exact (hw q hq).1
  have hall : (∏ q ∈ s, c q) ∣ 2 * p^e * D := by
    apply dvd_trans _ htop
    apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ (row D) hsub)
    rw [Finset.prod_image hi]
    exact Finset.prod_dvd_prod_of_dvd _ _ hcost
  have hc : Nat.Coprime (∏ q ∈ s, c q) (2 * D) := by
    refine Nat.coprime_prod_left_iff.mpr fun q hq => ?_
    by_contra hh
    obtain ⟨r,pr,hr,hr'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    obtain ⟨hne,hnd,_⟩ := heads q hq r pr hr
    exact (pr.dvd_mul.mp hr').elim
      (fun h => hne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)) hnd
  rw [mul_right_comm] at hall
  have hfin := hc.dvd_of_dvd_mul_left hall
  refine ⟨hi,combine hp (fun q hq => (both q hq).2),hfin,?_⟩
  have hle := Nat.le_of_dvd (pow_pos pp.pos e) hfin
  apply le_trans _ (Nat.pow_le_pow_left hle 3)
  rw [← Finset.prod_pow]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) hl

#print axioms joint
#print axioms layer
end OrderOneLoss
