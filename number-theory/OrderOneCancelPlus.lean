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

namespace OrderOneCancelPlus
open Finset

private theorem deficit {s : Finset ℕ} {u v : ℕ → ℕ} {H : ℕ}
    (hv : ∀ i ∈ s, v i + 1 = u i) (hh : ∀ i ∈ s, H ≤ u i) :
    H * (∏ i ∈ s, u i) ≤ H * (∏ i ∈ s, v i) + s.card * (∏ i ∈ s, u i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hm : ∀ i ∈ t, i ∈ insert a t := fun _ h => Finset.mem_insert_of_mem h
    have hk := ih (fun i hi => hv i (hm i hi)) (fun i hi => hh i (hm i hi))
    have hua := hv a (Finset.mem_insert_self _ _)
    have hha := hh a (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert ha,Finset.prod_insert ha,Finset.card_insert_of_notMem ha]
    calc
      _ = v a * (H*(∏ i ∈ t, u i)) + H*(∏ i ∈ t, u i) := by rw [← hua]; ring
      _ ≤ v a * (H*(∏ i ∈ t, v i) + t.card*(∏ i ∈ t, u i)) + u a*(∏ i ∈ t, u i) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hk) (Nat.mul_le_mul_right _ hha)
      _ ≤ _ := by
        have h := Nat.mul_le_mul_right (t.card*(∏ i ∈ t, u i)) (show v a ≤ u a by omega)
        nlinarith only [h]

theorem scaled_gap {s : Finset ℕ} {u v : ℕ → ℕ} {H D K : ℕ}
    (hs : s.Nonempty) (hv : ∀ i ∈ s, v i + 1 = u i)
    (hh : ∀ i ∈ s, H ≤ u i) (hd : D ∣ K * ∏ i ∈ s, u i) (he : D ∣ K * ∏ i ∈ s, v i) :
    0 < K → H * D ≤ K * s.card * ∏ i ∈ s, u i := by
  intro hk
  have hlt : (∏ i ∈ s, v i) < ∏ i ∈ s, u i := by
    by_cases hz : (∏ i ∈ s, v i) = 0
    · rw [hz]
      exact Finset.prod_pos fun i hi => by have := hv i hi; omega
    · have hp : ∀ i ∈ s, v i ≠ 0 := Finset.prod_ne_zero_iff.mp hz
      exact Finset.prod_lt_prod_of_nonempty₀ (fun i hi => Nat.pos_of_ne_zero (hp i hi))
        (fun i hi => by have := hv i hi; omega) hs
  have hsub := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_pos_left hlt hk)) (Nat.dvd_sub hd he)
  have hl := Nat.mul_le_mul_left H hsub
  rw [Nat.mul_sub] at hl
  have ht := Nat.mul_le_mul_left K (deficit hv hh)
  rw [mul_add, mul_left_comm K H, mul_left_comm K H, ← mul_assoc K s.card] at ht
  omega

def row (n x : ℕ) := (x^n.factorization x).divisors.sum id
def base (n x : ℕ) := x^n.factorization x

private theorem eq_geom {n x : ℕ} (hx : x.Prime) :
    row n x = ∑ i ∈ Finset.range (n.factorization x+1), x^i := by
  simpa [row,ArithmeticFunction.sigma_apply] using
    (ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := n.factorization x) hx)

private theorem equation {n x : ℕ} (hx : x.Prime) :
    row n x * (x-1)+1 = x^(n.factorization x+1) := by
  rw [eq_geom hx]
  simpa only [Nat.sub_add_cancel hx.one_lt.le] using geom_sum_mul_add (x-1) (n.factorization x+1)

private theorem pos_and_le {n x : ℕ} (hx : x.Prime) :
    0 < base n x ∧ base n x ≤ row n x := by
  rw [eq_geom hx]
  exact ⟨pow_pos hx.pos _, Finset.single_le_sum (f := fun i : ℕ => x^i)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self _))⟩



theorem cancel {n K H G : ℕ} {s : Finset ℕ}
    (hs : s.Nonempty) (hp : s ⊆ n.primeFactors)
    (hh : ∀ i ∈ s, H ≤ i^(n.factorization i+1)) (hk : 0 < K)
    (hd : (∏ i ∈ s, base n i) ∣ K * ∏ i ∈ s, row n i)
    (h1 : G ∣ K * ∏ i ∈ s, i) (h2 : G ∣ ∏ i ∈ s, (i-1)) :
    H * G ≤ K * s.card * ∏ i ∈ s, i := by
  let B := ∏ i ∈ s, base n i
  let u := fun i => i^(n.factorization i+1)
  let v := fun i => row n i*(i-1)
  have hl : ∀ i ∈ s, Nat.Prime i := fun _ hi => Nat.prime_of_mem_primeFactors (hp hi)
  have hu : (∏ i ∈ s, u i) = B*(∏ i ∈ s, i) := by
    simp only [u, pow_succ, Finset.prod_mul_distrib, B, base]
  have hb : 0 < B := Finset.prod_pos fun i hi => (pos_and_le (hl i hi)).1
  have hu' : B*G ∣ K * ∏ i ∈ s, u i := by
    rw [hu,mul_left_comm K B]
    exact Nat.mul_dvd_mul_left B h1
  have hv : B*G ∣ K * ∏ i ∈ s, v i := by
    unfold v
    rw [Finset.prod_mul_distrib,← mul_assoc]
    exact Nat.mul_dvd_mul hd h2
  have h := scaled_gap hs (fun i hi => equation (n:=n) (hl i hi)) hh hu' hv hk
  rw [hu,mul_left_comm H B,mul_left_comm (K*s.card) B] at h
  exact Nat.le_of_mul_le_mul_left h hb

theorem deleted {n x H G : ℕ} (hn : n.Perfect) (hx : x ∈ n.primeFactors)
    (hs : (n.primeFactors.erase x).Nonempty)
    (hh : ∀ i ∈ n.primeFactors.erase x, H ≤ i^(n.factorization i+1))
    (h1 : G ∣ row n x * ∏ i ∈ n.primeFactors.erase x, i)
    (h2 : G ∣ ∏ i ∈ n.primeFactors.erase x, (i-1)) :
    H * G ≤ row n x * (n.primeFactors.erase x).card *
      ∏ i ∈ n.primeFactors.erase x, i := by
  obtain ⟨hpos,hle⟩ := pos_and_le (n:=n) (Nat.prime_of_mem_primeFactors hx)
  refine cancel hs (Finset.erase_subset _ _) hh (hpos.trans_le hle) ?_ h1 h2
  have he : ∏ i ∈ n.primeFactors, row n i = 2*n := by
    rw [← (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn, Nat.sum_divisors hn.2.ne']
    exact Finset.prod_congr rfl fun i hi => eq_geom (Nat.prime_of_mem_primeFactors hi)
  rw [Finset.mul_prod_erase _ (row n) hx,he]
  apply dvd_trans (Finset.prod_dvd_prod_of_subset _ _ (base n) (Finset.erase_subset _ _))
  unfold base
  rw [← Nat.prod_primeFactors_pow_factorization hn.2.ne']
  exact dvd_mul_left n 2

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

private theorem factor_one {x q : ℕ} (hq : q.Prime) (hodd : Odd q)
    (hx : 1 ≤ x) (h : (x : ZMod q) = 1) :
    (block x q).factorization q = 1 := by
  have hd : q ∣ block x q := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp [block, h]
  have hs : ¬ q^2 ∣ block x q := geom_not_sq hq hodd hx h
  have hne : block x q ≠ 0 := (block_pos hq.pos).ne'
  have hlt := hq.factorization_pos_of_dvd hne hd
  have hle : ¬ 2 ≤ (block x q).factorization q :=
    fun hh => hs ((hq.pow_dvd_iff_le_factorization hne).mpr hh)
  omega

private theorem cast_block {x m r : ℕ} (hd : r ∣ block x m) :
    (∑ i ∈ Finset.range m, (x : ZMod r)^i) = 0 := by
  simpa [block] using (ZMod.natCast_eq_zero_iff (block x m) r).mpr hd

theorem exponent_eq {x q M : ℕ} (hx : x.Prime) (hq : q.Prime)
    (hodd : Odd q) (ho : (x : ZMod q) = 1) (hm : 0 < M) :
    (block x M).factorization q = M.factorization q := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    by_cases h : q ∣ M
    · obtain ⟨K,hK⟩ := h
      have hk : 0 < K := Nat.pos_of_ne_zero (fun hz => by rw [hz, mul_zero] at hK; omega)
      have hlt : K < M := by
        rw [hK]
        exact lt_mul_of_one_lt_left hk hq.one_lt
      rw [hK, mul_comm q, split hx.one_lt,
        Nat.factorization_mul (block_pos hk).ne' (block_pos hq.pos).ne',
        Nat.factorization_mul hk.ne' hq.ne_zero, Finsupp.add_apply, Finsupp.add_apply,
        ih K hlt hk, factor_one hq hodd (pow_pos hx.pos K) (by rw [Nat.cast_pow,ho,one_pow]),
        hq.factorization, Finsupp.single_eq_same]
    · have hn : ¬ q ∣ block x M := by
        intro hh
        apply h
        rw [← ZMod.natCast_eq_zero_iff]
        simpa [ho] using cast_block hh
      rw [Nat.factorization_eq_zero_of_not_dvd hn, Nat.factorization_eq_zero_of_not_dvd h]

private theorem smaller {x q : ℕ} (hx : x.Prime) (h : q ∣ x - 1) : q < x := by
  have hx2 := hx.two_le
  have := Nat.le_of_dvd (show 0 < x - 1 by omega) h
  omega

private theorem cast_one {x q : ℕ} (hx : x.Prime) :
    (x : ZMod q) = 1 ↔ q ∣ x - 1 := by
  have h := hx.one_lt
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (show 1 ≤ x by omega), Nat.cast_one,
    sub_eq_zero]

theorem prime_power_head {x q : ℕ} (hx : x.Prime) (hq : q.Prime)
    (hodd : Odd q) (h : q ∣ x - 1) (j : ℕ) :
    ∃ r : ℕ, r.Prime ∧ orderOf (x : ZMod r) = q ^ (j + 1) := by
  let y := x ^ (q ^ j)
  let G := ∑ i ∈ Finset.range q, y ^ i
  have hy : x ≤ y := Nat.le_self_pow (by exact pow_ne_zero _ hq.ne_zero) _
  have hone : (y : ZMod q) = 1 := by
    simp [y, (cast_one hx).mpr h]
  have hqG : q ∣ G := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp [G, hone]
  have hs : ¬ q ^ 2 ∣ G := geom_not_sq hq hodd (hx.one_lt.le.trans hy) hone
  have hlt : q < G := by
    apply ((smaller hx h).trans_le hy).trans_le
    have ht := Finset.single_le_sum (f := fun i : ℕ => y ^ i)
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr hq.one_lt)
    simpa [G] using ht
  obtain ⟨c, hc⟩ := hqG
  have hc1 : c ≠ 1 := by
    intro he
    rw [he, mul_one] at hc
    exact hlt.ne hc.symm
  obtain ⟨r, hr, hrc⟩ := Nat.exists_prime_and_dvd hc1
  have hrq : ¬ r ∣ q := by
    intro he
    have hh := (Nat.prime_dvd_prime_iff_eq hr hq).mp he
    apply hs
    rw [hc, sq]
    exact Nat.mul_dvd_mul_left q (hh ▸ hrc)
  have hrG : r ∣ G := hc.symm ▸ dvd_mul_of_dvd_right hrc q
  have hzero : (∑ i ∈ Finset.range q, (y : ZMod r) ^ i) = 0 := by
    simpa [G] using (ZMod.natCast_eq_zero_iff G r).mpr hrG
  have hno : (y : ZMod r) ≠ 1 := by
    intro he
    apply hrq
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [he] using hzero
  have hpow : (y : ZMod r) ^ q = 1 := by
    rw [← sub_eq_zero, ← geom_sum_mul, hzero, zero_mul]
  let : Fact q.Prime := ⟨hq⟩
  refine ⟨r, hr, orderOf_eq_prime_pow ?_ ?_⟩
  · simpa [y] using hno
  · rw [pow_succ, pow_mul]
    simpa [y] using hpow



private theorem sigma_of_order {x r a : ℕ} (hx : x.Prime) (hr : r.Prime)
    (hlt : 1 < orderOf (x : ZMod r)) (hd : orderOf (x : ZMod r) ∣ a + 1) :
    r ∣ (x ^ a).divisors.sum id := by
  let : Fact r.Prime := ⟨hr⟩
  have hpow := orderOf_dvd_iff_pow_eq_one.mp hd
  have hxne : (x : ZMod r) - 1 ≠ 0 :=
    sub_ne_zero.mpr (fun he => hlt.ne' (orderOf_eq_one_iff.mpr he))
  have hzero := geom_sum_mul (x : ZMod r) (a + 1)
  rw [hpow, sub_self] at hzero
  rw [show (x ^ a).divisors.sum id = ∑ i ∈ Finset.range (a + 1), x ^ i by
    simpa [ArithmeticFunction.sigma_apply] using (ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := a) hx), ← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  simp only [Nat.cast_pow]
  exact (mul_eq_zero.mp hzero).resolve_right hxne

private theorem support_of_order {n x r : ℕ} (ho : Odd n) (hn : n.Perfect)
    (hx : x ∈ n.primeFactors) (hr : r.Prime)
    (hlt : 1 < orderOf (x : ZMod r))
    (hd : orderOf (x : ZMod r) ∣ n.factorization x + 1) : r ∈ n.primeFactors := by
  obtain ⟨px, hxdiv, hn0⟩ := Nat.mem_primeFactors.mp hx
  have hr2 : r ≠ 2 := by
    intro he
    subst r
    exact hlt.ne' (orderOf_eq_one_iff.mpr (ho.of_dvd_nat hxdiv).natCast_zmod_two)
  have hs := sigma_of_order px hr hlt hd
  have hc := (Nat.coprime_ordCompl px hn0).pow_left (n.factorization x)
  have hprod := hc.sum_divisors_mul
  rw [Nat.ordProj_mul_ordCompl_eq_self, (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn] at hprod
  have hrn : r ∣ 2 * n := by
    rw [hprod]
    exact dvd_mul_of_dvd_left hs _
  exact hr.mem_primeFactors ((hr.dvd_mul.mp hrn).resolve_left
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))) hn0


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



private theorem successor {n x q b : ℕ} (ho : Odd n) (hn : n.Perfect)
    (hx : x ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hd : q ∣ x-1)
    (hb : 0 < b) (hm : q^b ∣ n.factorization x+1) :
    ∃ r ∈ n.primeFactors.erase x, orderOf (x : ZMod r) = q^b ∧ q^b ∣ r-1 := by
  have px := Nat.prime_of_mem_primeFactors hx
  have pq := Nat.prime_of_mem_primeFactors hq
  obtain ⟨r,pr,he⟩ := prime_power_head px pq
    (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)) hd (b-1)
  rw [Nat.sub_add_cancel hb] at he
  have hlt : 1 < orderOf (x : ZMod r) := he.symm ▸ one_lt_pow₀ pq.one_lt hb.ne'
  have hmem := support_of_order ho hn hx pr hlt (he.symm ▸ hm)
  let : Fact r.Prime := ⟨pr⟩
  have h0 : (x : ZMod r) ≠ 0 := by
    intro hz
    have heq : (x : ZMod r)^(q^b) = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq he)
    rw [hz,zero_pow (pow_ne_zero b pq.ne_zero)] at heq
    exact zero_ne_one heq
  have hne : r ≠ x := by
    intro h
    apply h0
    rw [← h,ZMod.natCast_self]
  refine ⟨r,Finset.mem_erase.mpr ⟨hne,hmem⟩,he,?_⟩
  rw [← he]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)

theorem deeper {n x q b : ℕ} (ho : Odd n) (hn : n.Perfect)
    (hx : x ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hd : q ∣ x-1)
    (hb : 2 ≤ b) (hm : q^b ∣ n.factorization x+1) :
    q^(b+1) ∣ ∏ i ∈ n.primeFactors.erase x, (i-1) := by
  obtain ⟨r,hr,he,hrd⟩ := successor ho hn hx hq hd (by omega : 0 < b) hm
  obtain ⟨z,hz,he',hzd⟩ := successor ho hn hx hq hd (by decide : 0 < 1)
    ((pow_dvd_pow q (by omega : 1 ≤ b)).trans hm)
  have hne : z ≠ r := by
    intro h
    rw [h,he] at he'
    exact (Nat.pow_lt_pow_right (Nat.prime_of_mem_primeFactors hq).one_lt
      (by omega : 1 < b)).ne he'.symm
  rw [pow_succ,← Finset.mul_prod_erase _ (fun i : ℕ => i-1) hr]
  rw [pow_one] at hzd
  exact Nat.mul_dvd_mul hrd (hzd.trans
    (Finset.dvd_prod_of_mem (fun i : ℕ => i-1) (Finset.mem_erase.mpr ⟨hne,hz⟩)))


private theorem growth {x q l : ℕ} (hx : 1 < x) (hq : 3 ≤ q) (hl : 2 ≤ l) :
    l * block x q < block (x^l) q := by
  have hupper : block x q < x^q := by
    have ht := block_eq hx.le q
    have hh := Nat.le_mul_of_pos_right (block x q) (by omega : 0 < x-1)
    omega
  have hlow : x^(l*(q-1)) ≤ block (x^l) q := by
    rw [pow_mul]
    exact Finset.single_le_sum (f := fun i => (x^l)^i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega : q-1 < q))
  have hm : l ≤ x^(l-1) := by
    have hh : l-1 < 2^(l-1) := Nat.lt_two_pow_self
    exact (by omega : l ≤ 2^(l-1)).trans (Nat.pow_le_pow_left hx _)
  have ht : l-1+q ≤ l*(q-1) := by
    have hp := Nat.mul_le_mul_left (l-2) (show 1 ≤ q-2 by omega)
    have he : l*(q-1) = (l-2)*(q-2)+l+2*(q-2) := by
      rw [show q-1=q-2+1 by omega, mul_add, mul_one,add_right_comm ((l-2)*(q-2)),
        ← add_mul,Nat.sub_add_cancel hl]
    omega
  calc
    _ < l*x^q := Nat.mul_lt_mul_of_pos_left hupper (by omega)
    _ ≤ x^(l-1)*x^q := Nat.mul_le_mul_right _ hm
    _ ≤ x^(l*(q-1)) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) ht
    _ ≤ _ := hlow

theorem new_head {x q l : ℕ} (px : x.Prime) (pq : q.Prime) (pl : l.Prime)
    (hq : Odd q) (hx : q ∣ x-1) :
    ∃ y : ℕ, y.Prime ∧ q ∣ y-1 ∧ orderOf (x : ZMod y) ∣ l*q ∧
        ¬ orderOf (x : ZMod y) ∣ q := by
  let G := block (x^l) q
  have hn := pq.two_le
  have hq3 : 3 ≤ q := by
    have hne : q ≠ 2 := by intro h; subst q; exact (by decide : ¬ Odd 2) hq
    omega
  have hg : 0 < G := block_pos pq.pos
  have hp : 0 < l * block x q := Nat.mul_pos pl.pos (block_pos pq.pos)
  have hnd : ¬ G ∣ l * block x q := fun hd =>
    (growth px.one_lt hq3 pl.two_le).not_ge (Nat.le_of_dvd hp hd)
  have hbad : ∃ y, (l * block x q).factorization y < G.factorization y := by
    by_contra! h
    exact hnd ((Nat.factorization_le_iff_dvd hg.ne' hp.ne').mp h)
  obtain ⟨y,hy⟩ := hbad
  have hmem : y ∈ G.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr (lt_of_le_of_lt (Nat.zero_le _) hy).ne'
  obtain ⟨py,hyg,_⟩ := Nat.mem_primeFactors.mp hmem
  rw [Nat.factorization_mul pl.ne_zero (block_pos pq.pos).ne', Finsupp.add_apply] at hy
  have hne : y ≠ q := by
    intro he
    subst y
    have hone := (cast_one px).mpr hx
    have hv := factor_one pq hq (pow_pos px.pos l) (by rw [Nat.cast_pow,hone,one_pow])
    change _ < (block (x^l) q).factorization q at hy
    rw [hv, factor_one pq hq px.one_lt.le hone] at hy
    omega
  have hno : (x : ZMod y)^l ≠ 1 := by
    intro he
    have hd : y ∣ q := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa [he] using cast_block hyg
    exact hne ((Nat.prime_dvd_prime_iff_eq py pq).mp hd)
  let : Fact y.Prime := ⟨py⟩
  have heq : (x : ZMod y)^(l*q) = 1 := by
    rw [pow_mul,← Nat.cast_pow,← sub_eq_zero,← geom_sum_mul,cast_block hyg,zero_mul]
  have hnz : (x : ZMod y) ≠ 0 := by
    intro h
    rw [h,zero_pow (Nat.mul_ne_zero pl.ne_zero pq.ne_zero)] at heq
    exact zero_ne_one heq
  have hqord : q ∣ y-1 := by
    have hv := heq
    rw [pow_mul] at hv
    have hh := ((Nat.dvd_prime pq).mp (orderOf_dvd_of_pow_eq_one hv)).resolve_left
      (fun e => hno (orderOf_eq_one_iff.mp e))
    rw [← hh]
    exact (orderOf_pow_dvd l).trans
      (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hnz))
  refine ⟨y,py,hqord,orderOf_dvd_of_pow_eq_one heq,?_⟩
  intro hd
  have hone : ((x^q : ℕ) : ZMod y) = 1 := by
    rw [Nat.cast_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp hd
  have hlift : (block (x^q) l).factorization y = l.factorization y := by
    by_cases he : y = l
    · subst l
      have hodd : Odd y := py.odd_of_ne_two (by
        have : q ≤ y-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt py.one_lt) hqord
        omega)
      rw [factor_one py hodd (pow_pos px.pos q) hone,py.factorization,Finsupp.single_eq_same]
    · have hny : ¬ y ∣ l := fun h => he ((Nat.prime_dvd_prime_iff_eq py pl).mp h)
      have hnb : ¬ y ∣ block (x^q) l := by
        intro h
        apply hny
        rw [← ZMod.natCast_eq_zero_iff]
        simpa [hone] using cast_block h
      rw [Nat.factorization_eq_zero_of_not_dvd hnb,Nat.factorization_eq_zero_of_not_dvd hny]
  have hdiv : G ∣ block x q * block (x^q) l := by
    rw [← split px.one_lt,mul_comm q,split px.one_lt]
    exact dvd_mul_left G (block x l)
  have hle := (Nat.factorization_le_iff_dvd hg.ne'
    (Nat.mul_pos (block_pos pq.pos) (block_pos pl.pos)).ne').mpr hdiv y
  rw [Nat.factorization_mul (block_pos pq.pos).ne' (block_pos pl.pos).ne',
    Finsupp.add_apply,hlift,add_comm] at hle
  exact hy.not_ge hle


theorem extra {n x q : ℕ} (ho : Odd n) (hn : n.Perfect)
    (hx : x ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hd : q ∣ x-1)
    (hm : q ∣ n.factorization x+1) (ht : q < n.factorization x+1) :
    q^2 ∣ ∏ i ∈ n.primeFactors.erase x, (i-1) := by
  have pq := Nat.prime_of_mem_primeFactors hq
  obtain ⟨r,hr,he,hrd⟩ := successor ho hn hx hq hd (by decide : 0 < 1)
    (by rw [pow_one]; exact hm)
  rw [pow_one] at he hrd
  obtain ⟨k,hk⟩ := hm
  obtain ⟨l,pl,hl⟩ := Nat.exists_prime_and_dvd
    (show k ≠ 1 by intro hh; rw [hh,mul_one] at hk; omega)
  obtain ⟨y,py,hyd,hyp,hyn⟩ := new_head (Nat.prime_of_mem_primeFactors hx) pq pl
    (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)) hd
  have hp : 0 < orderOf (x : ZMod y) :=
    Nat.pos_of_dvd_of_pos hyp (Nat.mul_pos pl.pos pq.pos)
  have hlt : 1 < orderOf (x : ZMod y) := by
    have hne : orderOf (x : ZMod y) ≠ 1 := fun e => hyn (by rw [e]; exact one_dvd _)
    omega
  have hyx : y ≠ x := by
    intro e
    subst y
    let : Fact x.Prime := ⟨py⟩
    rw [ZMod.natCast_self,orderOf_zero] at hp
    exact (lt_irrefl 0) hp
  have hyr : y ≠ r := by intro e; apply hyn; rw [e,he]
  have hym : y ∈ n.primeFactors := support_of_order ho hn hx py hlt
    (hyp.trans (by rw [hk,mul_comm l]; exact mul_dvd_mul_left q hl))
  rw [sq,← Finset.mul_prod_erase _ (fun i : ℕ => i-1) hr]
  exact Nat.mul_dvd_mul hrd (hyd.trans (Finset.dvd_prod_of_mem (fun i : ℕ => i-1)
    (Finset.mem_erase.mpr ⟨hyr,Finset.mem_erase.mpr ⟨hyx,hym⟩⟩)))

def bonus (n x q : ℕ) :=
  let b := (n.factorization x+1).factorization q
  if q ∣ x-1 ∧ q ∣ n.factorization x+1 ∧ q < n.factorization x+1 then b else 0

theorem savings {n x q : ℕ} (ho : Odd n) (hn : n.Perfect)
    (hx : x ∈ n.primeFactors) (hq : q ∈ n.primeFactors.erase x)
    (hw : ∃ y ∈ n.primeFactors, q ∣ y-1 ∧ q ∣ n.factorization y+1) :
    q^(bonus n x q+1) ∣ row n x * ∏ i ∈ n.primeFactors.erase x, i ∧
    q^(bonus n x q+1) ∣ ∏ i ∈ n.primeFactors.erase x, (i-1) := by
  have hq' := (Finset.mem_erase.mp hq).2
  have px := Nat.prime_of_mem_primeFactors hx
  have pq := Nat.prime_of_mem_primeFactors hq'
  have hr : q ∣ ∏ i ∈ n.primeFactors.erase x, i :=
    Finset.dvd_prod_of_mem (fun i => i) hq
  unfold bonus
  dsimp only
  split_ifs with h
  · have he : (row n x).factorization q = (n.factorization x+1).factorization q := by
      rw [eq_geom px]
      exact exponent_eq px pq (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq'))
        ((cast_one px).mpr h.1) (Nat.succ_pos _)
    have hd : q^((n.factorization x+1).factorization q+1) ∣ ∏ i ∈ n.primeFactors.erase x, (i-1) := by
      by_cases hb : 2 ≤ (n.factorization x+1).factorization q
      · exact deeper ho hn hx hq' h.1 hb (Nat.ordProj_dvd _ _)
      · exact (pow_dvd_pow q (by omega : (n.factorization x+1).factorization q+1 ≤ 2)).trans
          (extra ho hn hx hq' h.1 h.2.1 h.2.2)
    refine ⟨?_,hd⟩
    rw [pow_succ,← he]
    exact Nat.mul_dvd_mul (Nat.ordProj_dvd _ _) hr
  · rw [zero_add,pow_one]
    refine ⟨dvd_mul_of_dvd_right hr _,?_⟩
    obtain ⟨y,hy,hy1,hym⟩ := hw
    by_cases hxy : y = x
    · subst y
      obtain ⟨r,hr',_,hd⟩ := successor ho hn hx hq' hy1 (by decide : 0 < 1)
        (by rw [pow_one]; exact hym)
      rw [pow_one] at hd
      exact hd.trans (Finset.dvd_prod_of_mem (fun i : ℕ => i-1) hr')
    · exact hy1.trans (Finset.dvd_prod_of_mem (fun i : ℕ => i-1)
        (Finset.mem_erase.mpr ⟨hxy,hy⟩))

theorem all_targets {n x H : ℕ} {T : Finset ℕ} (ho : Odd n) (hn : n.Perfect)
    (hx : x ∈ n.primeFactors) (hs : (n.primeFactors.erase x).Nonempty)
    (hh : ∀ i ∈ n.primeFactors.erase x, H ≤ i^(n.factorization i+1))
    (ht : T ⊆ n.primeFactors.erase x)
    (hw : ∀ q ∈ T, ∃ y ∈ n.primeFactors, q ∣ y-1 ∧ q ∣ n.factorization y+1) :
    H * (∏ q ∈ T, q^(bonus n x q+1)) ≤ row n x * (n.primeFactors.erase x).card *
      ∏ i ∈ n.primeFactors.erase x, i := by
  have hp : ∀ q ∈ T, Nat.Prime q := fun _ h =>
    Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (ht h)).2
  apply deleted hn hx hs hh
  · exact combine hp fun q hq => (savings ho hn hx (ht hq) (hw q hq)).1
  · exact combine hp fun q hq => (savings ho hn hx (ht hq) (hw q hq)).2

#print axioms new_head
#print axioms all_targets
#print axioms deeper
#print axioms cancel

end OrderOneCancelPlus
