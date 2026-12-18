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

import Mathlib.Data.Nat.Log

namespace OrderOneSlice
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

theorem exponent_eq {x q M : ℕ} (hx : 1 < x) (hq : q.Prime)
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
      rw [hK, mul_comm q, split hx,
        Nat.factorization_mul (block_pos hk).ne' (block_pos hq.pos).ne',
        Nat.factorization_mul hk.ne' hq.ne_zero, Finsupp.add_apply, Finsupp.add_apply,
        ih K hlt hk, factor_one hq hodd (pow_pos (by omega : 0 < x) K) (by rw [Nat.cast_pow,ho,one_pow]),
        hq.factorization, Finsupp.single_eq_same]
    · have hn : ¬ q ∣ block x M := by
        intro hh
        apply h
        rw [← ZMod.natCast_eq_zero_iff]
        simpa [ho] using cast_block hh
      rw [Nat.factorization_eq_zero_of_not_dvd hn, Nat.factorization_eq_zero_of_not_dvd h]



private theorem single {x q m : ℕ} (hx : 1 < x) (hq : q.Prime) (ho : Odd q)
    (hm : 0 < m) : q^(block x m).factorization q ≤ x^(q-1)*m := by
  have hxp : 0 < x := by omega
  by_cases hd : q ∣ block x m
  · let : Fact q.Prime := ⟨hq⟩
    have hz : (x : ZMod q) ≠ 0 := by
      have hh : (x : ZMod q)^m = 1 := by
        rw [← sub_eq_zero, ← geom_sum_mul, cast_block hd, zero_mul]
      intro h
      rw [h, zero_pow hm.ne'] at hh
      exact zero_ne_one hh
    have hf : ((x^(q-1) : ℕ) : ZMod q) = 1 := by
      rw [Nat.cast_pow]
      exact ZMod.pow_card_sub_one_eq_one hz
    have hp : 0 < q-1 := Nat.sub_pos_of_lt hq.one_lt
    have hb : 0 < block x (q-1) := block_pos hp
    have hs : block x m ∣ block x ((q-1)*m) := by
      rw [mul_comm, split hx]
      exact dvd_mul_right _ _
    have hv := (Nat.factorization_le_iff_dvd (block_pos hm).ne'
      (block_pos (Nat.mul_pos hp hm)).ne').mpr hs q
    rw [split hx, Nat.factorization_mul hb.ne' (block_pos hm).ne',
      Finsupp.add_apply, exponent_eq (one_lt_pow₀ hx hp.ne') hq ho hf hm] at hv
    apply le_trans (Nat.pow_le_pow_right hq.pos hv)
    rw [pow_add]
    have hl : block x (q-1) ≤ x^(q-1) := by
      have he := block_eq hx.le (q-1)
      have ht := Nat.le_mul_of_pos_right (block x (q-1)) (show 0 < x-1 by omega)
      omega
    exact Nat.mul_le_mul ((Nat.le_of_dvd hb
      (hq.pow_dvd_iff_le_factorization hb.ne' |>.mpr le_rfl)).trans hl)
      (Nat.le_of_dvd hm (hq.pow_dvd_iff_le_factorization hm.ne' |>.mpr le_rfl))
  · rw [Nat.factorization_eq_zero_of_not_dvd hd, pow_zero]
    exact Nat.mul_pos (pow_pos hxp _) hm

def rows (s : Finset ℕ) (a : ℕ → ℕ) := ∏ x ∈ s, block x (a x + 1)
def body (s : Finset ℕ) (a : ℕ → ℕ) := ∏ x ∈ s, x^(a x)
def indices (s : Finset ℕ) (a : ℕ → ℕ) := ∏ x ∈ s, (a x + 1)
def rad (s : Finset ℕ) := ∏ x ∈ s, x

theorem payment {s : Finset ℕ} {q : ℕ} (a : ℕ → ℕ) (hs : ∀ x ∈ s, 1 < x)
    (hq : q.Prime) (ho : Odd q) :
    q^(rows s a).factorization q ≤ rad s^(q-1) * indices s a := by
  have ht : ∀ x ∈ s, block x (a x+1) ≠ 0 := fun _ _ => (block_pos (Nat.succ_pos _)).ne'
  unfold rows indices rad
  rw [Nat.factorization_prod_apply ht, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun x h => single (hs x h) hq ho (Nat.succ_pos _)

private theorem base_bound {s : Finset ℕ} {a : ℕ → ℕ} {K q : ℕ}
    (hs : ∀ x ∈ s, x.Prime ∧ Odd x) (hk : 0 < K)
    (hd : rows s a ∣ K * body s a) (hq : q ∈ s) :
    2^(a q) ≤ (K * rad s * indices s a)^q := by
  have hp := (hs q hq).1
  have hh : ∀ x ∈ s, 1 < x := fun _ h => (hs _ h).1.one_lt
  have hb : 0 < body s a := Finset.prod_pos fun x h => pow_pos (hs x h).1.pos _
  have hf : 0 < rows s a := Finset.prod_pos fun _ _ => block_pos (Nat.succ_pos _)
  have hle : body s a ≤ rows s a := by
    apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    intro x hx
    exact Finset.single_le_sum (f := fun i : ℕ => x^i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self _))
  obtain ⟨L,hL⟩ := hd
  have hl : 0 < L := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz, mul_zero] at hL
    exact (Nat.mul_pos hk hb).ne' hL)
  have hlk : L ≤ K := by
    apply Nat.le_of_mul_le_mul_left _ hf
    rw [← hL, mul_comm K]
    exact Nat.mul_le_mul_right K hle
  have hdq : q^(a q) ∣ rows s a * L := by
    rw [← hL]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x => x^(a x)) hq) K
  have hv := (hp.pow_dvd_iff_le_factorization (Nat.mul_pos hf hl).ne').mp hdq
  rw [Nat.factorization_mul hf.ne' hl.ne', Finsupp.add_apply] at hv
  have hR : 0 < rad s := Finset.prod_pos fun x h => (hs x h).1.pos
  have hA : 0 < indices s a := Finset.prod_pos fun _ _ => Nat.succ_pos _
  calc
    _ ≤ q^(a q) := Nat.pow_le_pow_left hp.two_le _
    _ ≤ q^((rows s a).factorization q + L.factorization q) := Nat.pow_le_pow_right hp.pos hv
    _ = q^((rows s a).factorization q) * q^(L.factorization q) := pow_add q _ _
    _ ≤ rad s^(q-1) * indices s a * K :=
      Nat.mul_le_mul (payment a hh hp (hs q hq).2)
        ((Nat.le_of_dvd hl (hp.pow_dvd_iff_le_factorization hl.ne' |>.mpr le_rfl)).trans hlk)
    _ ≤ rad s^q * (indices s a)^q * K^q := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_right hR (by omega)) (Nat.le_self_pow hp.pos.ne' _))
      (Nat.le_self_pow hp.pos.ne' _)
    _ = _ := by simp only [mul_pow]; ring


private theorem floor_sum (s : Finset ℕ) (d l : ℕ) (hl : 0 < l)
    (h : ∀ x ∈ s, l < x) : ∑ x ∈ s, d / (x * (x-1)) ≤ d / l := by
  induction s using Finset.strongInductionOn generalizing l with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|hs
    · simp [he]
    let z := s.min' hs
    have hz : z ∈ s := Finset.min'_mem _ hs
    have hlz := h z hz
    have hz1 : 0 < z-1 := by omega
    have hb := ih (s.erase z) (Finset.erase_ssubset hz) z (by omega)
      (fun x hx => lt_of_le_of_ne (Finset.min'_le _ x (Finset.mem_erase.mp hx).2)
        (Finset.mem_erase.mp hx).1.symm)
    rw [← Finset.add_sum_erase _ _ hz]
    apply le_trans (Nat.add_le_add (le_refl _) hb)
    apply le_trans _ (Nat.div_le_div_left (show l ≤ z-1 by omega) hl)
    rw [Nat.le_div_iff_mul_le hz1, add_mul]
    have hh : d / (z * (z-1)) * (z-1) ≤ d / z := by
      rw [← Nat.div_div_eq_div_mul]
      exact Nat.div_mul_le_self _ _
    apply le_trans (Nat.add_le_add_right hh _)
    conv_lhs => lhs; rw [← mul_one (d/z)]
    rw [← mul_add, show 1 + (z-1) = z by omega]
    exact Nat.div_mul_le_self _ _


private theorem local_cost {x a B b : ℕ} (hx : 1 < x) (hb : 0 < b)
    (ha : 2^a ≤ B^x) :
    a+1 ≤ b * x^3 * 2^(Nat.log 2 B / b / (x * (x-1))) := by
  let H := Nat.log 2 B
  let c := x * (x-1)
  have hxp : 0 < x := by omega
  have hc : 0 < c := Nat.mul_pos hxp (by omega)
  have hpow : 2^a < 2^((H+1)*x) := by
    rw [pow_mul]
    exact lt_of_le_of_lt ha (Nat.pow_lt_pow_left
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) B) hxp.ne')
  have hle : a+1 ≤ (H+1)*x :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  have ht : H+1 ≤ 2^(H/b/c) * (b*c) := by
    rw [Nat.div_div_eq_div_mul]
    have hh : H < (H/(b*c)+1) * (b*c) :=
      (Nat.div_lt_iff_lt_mul (Nat.mul_pos hb hc)).mp (Nat.lt_succ_self _)
    exact le_trans hh (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := H/(b*c))))
  apply le_trans hle
  apply le_trans (Nat.mul_le_mul_right x ht)
  have hd : c ≤ x*x := Nat.mul_le_mul_left _ (by omega)
  apply le_trans (Nat.mul_le_mul_right x
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left b hd)))
  change 2^(H/b/c) * (b * (x*x)) * x ≤ b * x^3 * 2^(H/b/c)
  exact le_of_eq (by ring)


theorem slice {s : Finset ℕ} {a : ℕ → ℕ} {K b : ℕ} (hs : ∀ x ∈ s, x.Prime ∧ Odd x)
    (hk : 0 < K) (hd : rows s a ∣ K * body s a) (hb : 0 < b) :
    (indices s a)^(b-1) ≤ (b^s.card * rad s^3)^b * (K * rad s) := by
  let B := K * rad s * indices s a
  let H := Nat.log 2 B
  have ha : 0 < indices s a := Finset.prod_pos fun _ _ => Nat.succ_pos _
  have hr : 0 < rad s := Finset.prod_pos fun _ h => (hs _ h).1.pos
  have hB : 0 < B := Nat.mul_pos (Nat.mul_pos hk hr) ha
  have hsum : ∑ x ∈ s, H/b/(x*(x-1)) ≤ H/b := by
    simpa using floor_sum s (H/b) 1 (by decide) (fun x h => (hs x h).1.one_lt)
  have hl : indices s a ≤ b^s.card * rad s^3 * 2^(H/b) := by
    calc
      _ ≤ ∏ x ∈ s, b * x^3 * 2^(H/b/(x*(x-1))) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun x h =>
          local_cost (hs x h).1.one_lt hb (base_bound hs hk hd h)
      _ = b^s.card * rad s^3 * 2^(∑ x ∈ s, H/b/(x*(x-1))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.prod_pow, Finset.prod_pow_eq_pow_sum]
        rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hsum)
  have ht : (2^(H/b))^b ≤ B := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self _ _)).trans
      (Nat.pow_log_le_self 2 hB.ne')
  apply Nat.le_of_mul_le_mul_right _ ha
  rw [← pow_succ, Nat.sub_add_cancel hb, mul_assoc]
  apply le_trans (Nat.pow_le_pow_left hl b)
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ ht

#print axioms OrderOneSlice.payment
#print axioms OrderOneSlice.slice
end OrderOneSlice

