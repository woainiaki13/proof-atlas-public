import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Sym.Card
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OrderOneOuter

open Finset

private theorem unique {r b x y q : ℕ} (hr : r.Prime) (hnq : ¬r ∣ q)
    (hx : x < r^b) (hxy : y ≤ x)
    (he : (x : ZMod r) = y) (hn : (x : ZMod r) ≠ 0)
    (h1 : (x : ZMod (r^b))^q = 1) (h2 : (y : ZMod (r^b))^q = 1) :
    x = y := by
  let : Fact r.Prime := ⟨hr⟩
  let g := ∑ i ∈ Finset.range q, x^i*y^(q-1-i)
  have hg : ¬ r ∣ g := by
    intro hg
    rw [← ZMod.natCast_eq_zero_iff] at hg
    unfold g at hg
    simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,← he,geom_sum₂_self] at hg
    have h0 : (q : ZMod r) ≠ 0 := by
      rwa [Ne,ZMod.natCast_eq_zero_iff]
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

def factor (e : ℕ → ℕ) {s : Finset ℕ} : Option s → ℕ
  | none => 1
  | some p => p.val^(e p)

def value (e : ℕ → ℕ) {s : Finset ℕ} (l : Multiset (Option s)) := (l.map (factor e)).prod

variable {e : ℕ → ℕ}

private theorem pos {s : Finset ℕ} (hp : ∀ p ∈ s, Nat.Prime p) (l : Multiset (Option s)) :
    0 < value e l := by
  induction l using Multiset.induction_on with
  | empty => simp [value]
  | cons a l ih =>
    change 0 < (Multiset.map (factor e) (a ::ₘ l)).prod
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine Nat.mul_pos ?_ ih
    cases a with
    | none => exact Nat.one_pos
    | some p => exact pow_pos (hp p p.property).pos _

private theorem counts {s : Finset ℕ} (hp : ∀ p ∈ s, Nat.Prime p)
    (l : Multiset (Option s)) (p : s) :
    l.count (some p) * e p = (value e l).factorization p := by
  induction l using Multiset.induction_on with
  | empty => simp [value]
  | cons a l ih =>
    have hval : value e (a ::ₘ l) = factor e a * value e l := by simp [value]
    rw [hval,Multiset.count_cons]
    cases a with
    | none => simpa [factor] using ih
    | some q =>
      rw [show factor e (some q) = q.val^(e q) from rfl, Nat.factorization_mul (pow_ne_zero _ (hp q q.property).ne_zero) (pos (e:=e) hp l).ne',
        Finsupp.add_apply, (hp q q.property).factorization_pow]
      by_cases h : p=q
      · subst q; simp [add_mul,ih,add_comm]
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

private theorem inj {s : Finset ℕ} (he : ∀ p ∈ s, 0 < e p) (hp : ∀ p ∈ s, Nat.Prime p)
    {a b : Multiset (Option s)} (hc : a.card=b.card) (hv : value e a=value e b) : a=b := by
  have hsome : ∀ p : s, a.count (some p) = b.count (some p) := by
    intro p
    apply Nat.eq_of_mul_eq_mul_right (he p p.property)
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
    (hl : ∀ p ∈ s, p^(e p) ≤ P) (l : Multiset (Option s)) : value e l ≤ P^l.card := by
  induction l using Multiset.induction_on with
  | empty => simp [value]
  | cons a l ih =>
    have hval : value e (a ::ₘ l) = factor e a * value e l := by simp [value]
    rw [hval, Multiset.card_cons, pow_succ']
    refine Nat.mul_le_mul ?_ ih
    cases a with
    | none => exact hp
    | some p => exact hl p p.property

private theorem root {s : Finset ℕ} {N d : ℕ}
    (h : ∀ p ∈ s, ((p^(e p):ℕ) : ZMod N)^d = 1) (l : Multiset (Option s)) :
    (value e l : ZMod N)^d = 1 := by
  induction l using Multiset.induction_on with
  | empty => simp [value]
  | cons a l ih =>
    have hval : value e (a ::ₘ l) = factor e a * value e l := by simp [value]
    rw [hval, Nat.cast_mul,mul_pow,ih,mul_one]
    cases a with
    | none => simp [factor]
    | some p => exact h p p.property


def geom (x n : ℕ) := ∑ i ∈ Finset.range n, x^i

private theorem at_root {x N d : ℕ} (hd : N ∣ geom x d) :
    (x : ZMod N)^d = 1 := by
  have hz : (∑ i ∈ Finset.range d, (x : ZMod N)^i) = 0 := by
    simpa [geom] using (ZMod.natCast_eq_zero_iff (geom x d) N).mpr hd
  rw [← sub_eq_zero,← geom_sum_mul,hz,zero_mul]

theorem common_degree {r b P m q : ℕ} {s : Finset ℕ}
    (hr : r.Prime) (hb : 0 < b) (hq : 0 < q) (hne : ¬r ∣ q)
    (hP : 0 < P) (hmax : P^m ≤ r^b)
    (hp : ∀ p ∈ s, Nat.Prime p) (he : ∀ p ∈ s, 0 < e p)
    (hl : ∀ p ∈ s, p^(e p) ≤ P)
    (hv : ∀ p ∈ s, r^b ∣ geom (p^(e p)) q) :
    Nat.choose (s.card+m) m ≤ q := by
  let : Fact r.Prime := ⟨hr⟩
  let f : Sym (Option s) m → ℕ := fun l => value e l.val
  have hv' : ∀ l, (f l : ZMod (r^b))^q = 1 := by
    intro l
    exact root (fun p h => at_root (hv p h)) l.val
  have hh : ∀ l, (f l : ZMod r)^q = 1 := by
    intro l
    exact root (fun p h => at_root ((dvd_pow_self r hb.ne').trans (hv p h))) l.val
  have hzero : ∀ l, (f l : ZMod r) ≠ 0 := by
    intro l hz
    have ht := hh l
    rw [hz,zero_pow hq.ne'] at ht
    exact zero_ne_one ht
  have hlt : ∀ l, f l < r^b := by
    intro l
    have hu := prod_le hP hl l.val
    rw [l.property] at hu
    refine lt_of_le_of_ne (hu.trans hmax) ?_
    intro h
    apply hzero l
    rw [ZMod.natCast_eq_zero_iff,h]
    exact dvd_pow_self r hb.ne'
  classical
  let g : Sym (Option s) m → (Polynomial.nthRoots q (1:ZMod r)).toFinset :=
    fun l => ⟨f l,Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hq).mpr (hh l))⟩
  have hi : Function.Injective g := by
    intro a b' h
    have heq : (f a : ZMod r) = f b' := congrArg Subtype.val h
    have hval : f a = f b' := by
      rcases le_total (f b') (f a) with h'|h'
      · exact unique hr hne (hlt a) h' heq (hzero a) (hv' a) (hv' b')
      · exact (unique hr hne (hlt b') h' heq.symm (hzero b') (hv' b') (hv' a)).symm
    exact Sym.ext (inj he hp (a.property.trans b'.property.symm) hval)
  have ht := Fintype.card_le_of_injective g hi
  rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_coe,Fintype.card_coe,
      show s.card+1+m-1=s.card+m by omega] at ht
  exact ht.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _))

theorem outer_count {n r b P m q : ℕ} {s : Finset ℕ}
    (hr : r.Prime) (hb : 0 < b) (hq : q.Prime) (hne : r ≠ q)
    (hP : 0 < P) (hmax : P^m ≤ r^b)
    (hs : s ⊆ n.primeFactors)
    (hd : ∀ p ∈ s, q ∣ n.factorization p+1)
    (hl : ∀ p ∈ s, p^((n.factorization p+1)/q) ≤ P)
    (hv : ∀ p ∈ s, r^b ∣ geom (p^((n.factorization p+1)/q)) q) :
    Nat.choose (s.card+m) m ≤ q := by
  apply common_degree (e:=fun p => (n.factorization p+1)/q) hr hb hq.pos
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hr hq).mp h)) hP hmax
    (fun _ h => Nat.prime_of_mem_primeFactors (hs h)) _ hl hv
  intro p h
  exact Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) (hd p h)) hq.pos

#print axioms common_degree
#print axioms outer_count
end OrderOneOuter

