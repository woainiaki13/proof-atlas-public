import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

namespace OrderOneClock

private theorem negative_power {x V n m b : ℕ} (hm : 0 < m)
    (hp : (x : ZMod n) ^ m = 1)
    (h : (x : ZMod n) ^ b * V = -1) :
    -(V : ZMod n) = (x : ZMod n) ^ ((m-1) * b) := by
  calc
    -(V : ZMod n) = -(((x : ZMod n) ^ m) ^ b * V) := by rw [hp, one_pow, one_mul]
    _ = -(((x : ZMod n) ^ ((m-1)*b)) * ((x : ZMod n) ^ b * V)) := by
      rw [← mul_assoc, ← pow_add, ← pow_mul, show (m-1)*b+b = m*b by
        rw [← Nat.succ_mul, show (m-1).succ = m by omega]]
    _ = _ := by rw [h, mul_neg_one, neg_neg]

private theorem pow_reduce {x n m : ℕ} (hp : (x : ZMod n) ^ m = 1) (a : ℕ) :
    (x : ZMod n) ^ (Nat.mod a m) = (x : ZMod n) ^ a := by
  calc
    _ = (x : ZMod n) ^ (Nat.mod a m + m * (a / m)) := by
      rw [pow_add, pow_mul, hp, one_pow, mul_one]
    _ = _ := by exact congrArg (fun k : ℕ => (x : ZMod n) ^ k) (Nat.mod_add_div a m)

private theorem distinct_pairs {x V i j k l : ℕ}
    (hx : 1 < x) (ho : Odd x) (hv : 0 < V) (he : 2 ∣ V)
    (h : x^i * V^j = x^k * V^l) : i = k ∧ j = l := by
  have hx0 : x ≠ 0 := by omega
  have hv0 := hv.ne'
  have h2 := congrArg (fun t : ℕ => t.factorization 2) h
  rw [Nat.factorization_mul (pow_ne_zero _ hx0) (pow_ne_zero _ hv0),
    Nat.factorization_mul (pow_ne_zero _ hx0) (pow_ne_zero _ hv0)] at h2
  have hxo : x.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd ho.not_two_dvd_nat
  simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul, hxo, mul_zero, zero_add] at h2
  have hv2 : 0 < V.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hv0 he
  have hjl := Nat.eq_of_mul_eq_mul_right hv2 h2
  subst l
  exact ⟨Nat.pow_right_injective hx (Nat.eq_of_mul_eq_mul_right (pow_pos hv _) h), rfl⟩

theorem small_products {x V n m b : ℕ} (hx : 1 < x) (ho : Odd x)
    (hv : 0 < V) (he : 2 ∣ V) (hm : 0 < m)
    (hp : (x : ZMod n) ^ m = 1)
    (h : (x : ZMod n) ^ b * V = -1) (S : Finset (ℕ × ℕ))
    (hs : ∀ t ∈ S, 2 * (x ^ t.1 * V ^ t.2) < n) : S.card ≤ m := by
  let a := fun t : ℕ × ℕ => Nat.mod (t.1 + (m-1)*b*t.2) m
  let z := fun t : ℕ × ℕ => (x : ℤ) ^ t.1 * (-(V : ℤ)) ^ t.2
  have hz (t : ℕ × ℕ) : (z t : ZMod n) = (x : ZMod n) ^ a t := by
    simp only [z, a, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_neg,
      negative_power hm hp h, pow_reduce hp, pow_add, pow_mul (x : ZMod n) ((m-1)*b)]
  have ha (t : ℕ × ℕ) : (z t).natAbs = x ^ t.1 * V ^ t.2 := by
    simp [z, Int.natAbs_mul, Int.natAbs_pow]
  apply le_trans _ (Finset.card_range m).le
  apply Finset.card_le_card_of_injOn a
  · intro t _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hm)
  · intro t ht w hw heq
    have hcast : (z t : ZMod n) = (z w : ZMod n) := by rw [hz, hz, heq]
    have hd : (n : ℤ) ∣ z t - z w := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hcast, sub_self]
    have hlt : (z t - z w).natAbs < (n : ℤ).natAbs := by
      apply lt_of_le_of_lt (Int.natAbs_sub_le _ _)
      rw [ha, ha, Int.natAbs_natCast]
      have ht' := hs t ht
      have hw' := hs w hw
      omega
    have htw := sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hlt)
    have habs := congrArg Int.natAbs htw
    rw [ha, ha] at habs
    obtain ⟨h1, h2⟩ := distinct_pairs hx ho hv he habs
    exact Prod.ext h1 h2

theorem at_prime_power {x r m f b a R : ℕ} (hx : 1 < x) (ho : Odd x)
    (hr : r.Prime) (hro : Odd r) (hm : 0 < m) (hf : f ≤ a)
    (hp : (x : ZMod (r ^ f)) ^ m = 1)
    (h : (r ^ a).divisors.sum id = x ^ b * R)
    (S : Finset (ℕ × ℕ))
    (hs : ∀ t ∈ S, 2 * (x ^ t.1 * ((r-1)*R) ^ t.2) < r ^ f) : S.card ≤ m := by
  have hsig : (r ^ a).divisors.sum id = ∑ i ∈ Finset.range (a + 1), r ^ i := by
    simpa [ArithmeticFunction.sigma_apply] using
      (ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := a) hr)
  have hr2 := hr.two_le
  have hsum : 0 < ∑ i ∈ Finset.range (a + 1), r ^ i := by
    apply lt_of_lt_of_le (show 0 < r ^ 0 by simp)
    exact Finset.single_le_sum (f := fun i : ℕ => r ^ i) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  rw [← hsig, h] at hsum
  have hrpos : 0 < R := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz, mul_zero] at hsum
    omega)
  have he : 2 ∣ r - 1 := by
    obtain ⟨k, hk⟩ := hro
    exact ⟨k, by omega⟩
  apply small_products (b := b) hx ho (Nat.mul_pos (by omega : 0 < r-1) hrpos)
    (dvd_mul_of_dvd_left he R) hm hp _ S hs
  have hd : r ^ f ∣ r ^ (a+1) := pow_dvd_pow r (by omega)
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_pow] at hz
  rw [← Nat.cast_pow, ← Nat.cast_mul, mul_left_comm, ← h, hsig,
    Nat.cast_mul, Nat.cast_sum, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  simp only [Nat.cast_pow]
  rw [mul_comm, geom_sum_mul, hz, zero_sub]


theorem positive_products {x V n m b : ℕ} (hx : x.Prime) (hv : 1 < V) (he : ¬ x ∣ V)
    (hm : 0 < m) (hp : (x : ZMod n) ^ m = 1)
    (h : (x : ZMod n) ^ b * V = 1) (S : Finset (ℕ × ℕ))
    (hs : ∀ t ∈ S, x ^ t.1 * V ^ t.2 < n) : S.card ≤ m := by
  have hvpow : (V : ZMod n) = (x : ZMod n) ^ ((m-1) * b) := by
    calc
      (V : ZMod n) = ((x : ZMod n) ^ m) ^ b * V := by rw [hp, one_pow, one_mul]
      _ = ((x : ZMod n) ^ ((m-1)*b)) * ((x : ZMod n) ^ b * V) := by
        rw [← mul_assoc, ← pow_add, ← pow_mul, show (m-1)*b+b = m*b by
          rw [← Nat.succ_mul, show (m-1).succ = m by omega]]
      _ = _ := by rw [h, mul_one]
  let a := fun t : ℕ × ℕ => Nat.mod (t.1 + (m-1)*b*t.2) m
  let z := fun t : ℕ × ℕ => x ^ t.1 * V ^ t.2
  have hz (t : ℕ × ℕ) : (z t : ZMod n) = (x : ZMod n) ^ a t := by
    simp only [z, a, Nat.cast_mul, Nat.cast_pow, hvpow, pow_reduce hp, pow_add,
      pow_mul (x : ZMod n) ((m-1)*b)]
  apply le_trans _ (Finset.card_range m).le
  apply Finset.card_le_card_of_injOn a
  · intro t _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hm)
  · intro t ht w hw heq
    have hcast : (z t : ZMod n) = (z w : ZMod n) := by rw [hz, hz, heq]
    have ht' : z t < n := hs t ht
    have hw' : z w < n := hs w hw
    have htw := (ZMod.natCast_eq_natCast_iff (z t) (z w) n).mp hcast
    change Nat.mod (z t) n = Nat.mod (z w) n at htw
    replace htw : z t = z w := (Nat.mod_eq_of_lt ht').symm.trans (htw.trans (Nat.mod_eq_of_lt hw'))
    have hv0 : V ≠ 0 := by omega
    have hfac := congrArg (fun y : ℕ => y.factorization x) htw
    dsimp only [z] at hfac
    rw [Nat.factorization_mul (pow_ne_zero _ hx.ne_zero) (pow_ne_zero _ hv0),
      Nat.factorization_mul (pow_ne_zero _ hx.ne_zero) (pow_ne_zero _ hv0)] at hfac
    simp only [Finsupp.add_apply, hx.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_pow V, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd he, mul_zero, add_zero] at hfac
    apply Prod.ext hfac
    dsimp only [z] at htw
    rw [hfac] at htw
    exact Nat.pow_right_injective hv (Nat.eq_of_mul_eq_mul_left (pow_pos hx.pos _) htw)

#print axioms positive_products
#print axioms small_products
#print axioms at_prime_power

end OrderOneClock
