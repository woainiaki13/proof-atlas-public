import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Sym.Card
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OrderOneColumn

open Finset

private theorem unique {r b x y : ℕ} (hr : r.Prime)
    (hx : x < r^b) (hxy : y ≤ x)
    (he : (x : ZMod r) = y) (hn : (x : ZMod r) ≠ 0)
    (h1 : (x : ZMod (r^b))^(r-1) = 1) (h2 : (y : ZMod (r^b))^(r-1) = 1) :
    x = y := by
  let : Fact r.Prime := ⟨hr⟩
  let g := ∑ i ∈ Finset.range (r-1), x^i*y^(r-1-1-i)
  have hg : ¬ r ∣ g := by
    intro hg
    rw [← ZMod.natCast_eq_zero_iff] at hg
    unfold g at hg
    simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,← he,geom_sum₂_self] at hg
    have h0 : ((r-1 : ℕ) : ZMod r) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      have h := hr.two_le
      exact fun hdiv => (by have := Nat.le_of_dvd (by omega : 0 < r-1) hdiv; omega)
    exact (mul_ne_zero h0 (pow_ne_zero _ hn)) hg
  have hd : r^b ∣ g*(x-y) := by
    unfold g
    rw [geom_sum₂_mul_of_ge hxy, ← ZMod.natCast_eq_zero_iff,
        Nat.cast_sub (Nat.pow_le_pow_left hxy _), Nat.cast_pow,Nat.cast_pow,h1,h2,sub_self]
  have hc : Nat.Coprime (r^b) g := (hr.coprime_iff_not_dvd.mpr hg).pow_left b
  have hz := hc.dvd_of_dvd_mul_left hd
  by_contra hne
  have := Nat.le_of_dvd (by omega : 0 < x-y) hz
  omega

def factor {s : Finset ℕ} : Option s → ℕ
  | none => 1
  | some p => p.val

def value {s : Finset ℕ} (l : Multiset (Option s)) := (l.map factor).prod

private theorem pos {s : Finset ℕ} (hp : ∀ p ∈ s, Nat.Prime p) (l : Multiset (Option s)) :
    0 < value l := by
  induction l using Multiset.induction_on with
  | empty => simp [value]
  | cons a l ih =>
    change 0 < (Multiset.map factor (a ::ₘ l)).prod
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine Nat.mul_pos ?_ ih
    cases a with
    | none => exact Nat.one_pos
    | some p => exact (hp p p.property).pos

private theorem counts {s : Finset ℕ} (hp : ∀ p ∈ s, Nat.Prime p)
    (l : Multiset (Option s)) (p : s) :
    l.count (some p) = (value l).factorization p := by
  induction l using Multiset.induction_on with
  | empty => simp [value]
  | cons a l ih =>
    have hval : value (a ::ₘ l) = factor a * value l := by simp [value]
    rw [hval,Multiset.count_cons]
    cases a with
    | none => simpa [factor] using ih
    | some q =>
      rw [show factor (some q) = q.val from rfl, Nat.factorization_mul (hp q q.property).ne_zero (pos hp l).ne',
        Finsupp.add_apply, (hp q q.property).factorization]
      by_cases h : p=q
      · subst q; simp [ih,add_comm]
      · have hn : p.val ≠ q.val := fun he => h (Subtype.ext he)
        simp [h,hn,ih]

private theorem size_count {s : Finset ℕ} (l : Multiset (Option s)) :
    l.count none + (∑ p : s, l.count (some p)) = l.card := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons a l ih =>
    cases a with
    | none =>
      simp only [Multiset.count_cons, ite_true,reduceCtorEq,ite_false,add_zero,Multiset.card_cons]
      omega
    | some q =>
      simp only [Multiset.count_cons, reduceCtorEq,ite_false,add_zero,Multiset.card_cons,
        Option.some.injEq, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      omega

private theorem inj {s : Finset ℕ} (hp : ∀ p ∈ s, Nat.Prime p)
    {a b : Multiset (Option s)} (hc : a.card=b.card) (hv : value a=value b) : a=b := by
  have hsome : ∀ p : s, a.count (some p) = b.count (some p) := by
    intro p
    rw [counts hp a,counts hp b,hv]
  apply Multiset.ext.mpr
  intro x
  cases x with
  | some p => exact hsome p
  | none =>
    have h1 := size_count a
    have h2 := size_count b
    simp only [hsome] at h1
    omega

private theorem prod_le {P : ℕ} {s : Finset ℕ} (hp : 0 < P)
    (hl : ∀ p ∈ s, p ≤ P) (l : Multiset (Option s)) : value l ≤ P^l.card := by
  induction l using Multiset.induction_on with
  | empty => simp [value]
  | cons a l ih =>
    have hval : value (a ::ₘ l) = factor a * value l := by simp [value]
    rw [hval, Multiset.card_cons, pow_succ']
    refine Nat.mul_le_mul ?_ ih
    cases a with
    | none => exact hp
    | some p => exact hl p p.property

private theorem root {s : Finset ℕ} {N d : ℕ}
    (h : ∀ p ∈ s, (p : ZMod N)^d = 1) (l : Multiset (Option s)) :
    (value l : ZMod N)^d = 1 := by
  induction l using Multiset.induction_on with
  | empty => simp [value]
  | cons a l ih =>
    have hval : value (a ::ₘ l) = factor a * value l := by simp [value]
    rw [hval, Nat.cast_mul,mul_pow,ih,mul_one]
    cases a with
    | none => simp [factor]
    | some p => exact h p p.property

theorem count_roots {r b P m : ℕ} {s : Finset ℕ} (hr : r.Prime) (hb : 0 < b)
    (hP : 0 < P) (hmax : P^m ≤ r^b)
    (hp : ∀ p ∈ s, Nat.Prime p) (hl : ∀ p ∈ s, p ≤ P)
    (hn : ∀ p ∈ s, p ≠ r)
    (hv : ∀ p ∈ s, (p : ZMod (r^b))^(r-1) = 1) :
    Nat.choose (s.card+m) m ≤ r-1 := by
  let : Fact r.Prime := ⟨hr⟩
  let f : Sym (Option s) m → ℕ := fun l => value l.val
  have hzero : ∀ l, (f l : ZMod r) ≠ 0 := by
    intro l
    have hh : ∀ p ∈ s, (p : ZMod r)^(r-1) = 1 := by
      intro p h
      apply ZMod.pow_card_sub_one_eq_one
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact fun hd => hn p h ((Nat.prime_dvd_prime_iff_eq hr (hp p h)).mp hd).symm
    have he : (f l : ZMod r)^(r-1) = 1 := root hh l.val
    intro hz
    have h2 := hr.two_le
    rw [hz,zero_pow (by omega : r-1 ≠ 0)] at he
    exact zero_ne_one he
  have hlt : ∀ l, f l < r^b := by
    intro l
    have hu := prod_le hP hl l.val
    rw [l.property] at hu
    refine lt_of_le_of_ne (hu.trans hmax) ?_
    intro he
    apply hzero l
    rw [ZMod.natCast_eq_zero_iff,he]
    exact dvd_pow_self r hb.ne'
  let g : Sym (Option s) m → (Finset.univ.erase (0:ZMod r)) :=
    fun l => ⟨f l,Finset.mem_erase.mpr ⟨hzero l,Finset.mem_univ _⟩⟩
  have hi : Function.Injective g := by
    intro a b' he
    have heq : (f a : ZMod r) = f b' := congrArg Subtype.val he
    have hval : f a = f b' := by
      rcases le_total (f b') (f a) with h|h
      · exact unique hr (hlt a) h heq (hzero a) (root hv a.val) (root hv b'.val)
      · exact (unique hr (hlt b') h heq.symm (hzero b') (root hv b'.val)
          (root hv a.val)).symm
    exact Sym.ext (inj hp (a.property.trans b'.property.symm) hval)
  have ht := Fintype.card_le_of_injective g hi
  rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_coe,Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,ZMod.card,
      show s.card+1+m-1=s.card+m by omega] at ht
  exact ht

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

private theorem sigma_pow {p a : ℕ} (hp : p.Prime) :
    (p ^ a).divisors.sum id = ∑ i ∈ Finset.range (a + 1), p ^ i := by
  simpa [ArithmeticFunction.sigma_apply] using
    (ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := a) hp)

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


theorem strip {x r a b : ℕ} (hx : x.Prime) (hr : r.Prime) (ho : Odd r) (hne : x ≠ r)
    (h : b + (a+1).factorization r ≤ ((x^a).divisors.sum id).factorization r) :
    (x : ZMod (r^b))^(r-1) = 1 := by
  let : Fact r.Prime := ⟨hr⟩
  have h0 : (x : ZMod r) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun hd => hne ((Nat.prime_dvd_prime_iff_eq hr hx).mp hd).symm
  have he : ((x^(r-1) : ℕ) : ZMod r) = 1 := by
    rw [Nat.cast_pow]
    exact ZMod.pow_card_sub_one_eq_one h0
  have h1 : 0 < r-1 := by have := hr.two_le; omega
  have h2 : 0 < a+1 := Nat.succ_pos _
  have hdiv : block x (a+1) ∣ block x ((r-1)*(a+1)) := by
    rw [mul_comm (r-1), split hx.one_lt]
    exact dvd_mul_right _ _
  rw [sigma_pow hx] at h
  change b+(a+1).factorization r ≤ (block x (a+1)).factorization r at h
  have hl : b+(a+1).factorization r ≤ (block x ((r-1)*(a+1))).factorization r := by
    apply (hr.pow_dvd_iff_le_factorization (block_pos (Nat.mul_pos h1 h2)).ne').mp
    exact ((hr.pow_dvd_iff_le_factorization (block_pos h2).ne').mpr h).trans hdiv
  rw [split hx.one_lt, Nat.factorization_mul (block_pos h1).ne' (block_pos h2).ne',
    Finsupp.add_apply, exponent_eq (one_lt_pow₀ hx.one_lt h1.ne') hr ho he h2] at hl
  have hd : r^b ∣ block x (r-1) :=
    (hr.pow_dvd_iff_le_factorization (block_pos h1).ne').mpr (by omega)
  rw [← sub_eq_zero, ← geom_sum_mul, cast_block hd, zero_mul]

def heavy (n r P b : ℕ) :=
  n.primeFactors.filter fun x => x ≠ r ∧ x ≤ P ∧
    b+(n.factorization x+1).factorization r ≤
      ((x^n.factorization x).divisors.sum id).factorization r

theorem count_payments {n r b P m : ℕ} (hr : r ∈ n.primeFactors) (ho : Odd n)
    (hb : 0 < b) (hP : 0 < P) (hmax : P^m ≤ r^b) :
    Nat.choose ((heavy n r P b).card+m) m ≤ r-1 := by
  have pr := Nat.prime_of_mem_primeFactors hr
  have hor := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr)
  refine count_roots pr hb hP hmax (fun p h =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1)
    (fun p h => (Finset.mem_filter.mp h).2.2.1)
    (fun p h => (Finset.mem_filter.mp h).2.1) ?_
  intro p h
  obtain ⟨hp,hne,_,hd⟩ := Finset.mem_filter.mp h
  exact strip (Nat.prime_of_mem_primeFactors hp) pr hor hne hd

#print axioms count_payments

#print axioms count_roots
end OrderOneColumn

