import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Sym.Card
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OrderOneMixed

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

private theorem geom_pos {x m : ℕ} (hm : 0 < m) : 0 < geom x m := by
  apply lt_of_lt_of_le (show 0 < x^0 by simp)
  exact Finset.single_le_sum (f := fun i : ℕ => x^i) (fun i _ => Nat.zero_le _)
    (Finset.mem_range.mpr hm)

private theorem geom_eq {x : ℕ} (hx : 1 ≤ x) (m : ℕ) :
    geom x m * (x-1) + 1 = x^m := by
  simpa only [geom, Nat.sub_add_cancel hx] using geom_sum_mul_add (x-1) m

private theorem split {x : ℕ} (hx : 1 < x) (m n : ℕ) :
    geom x (m*n) = geom x m * geom (x^m) n := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < x-1 by omega)
  have hm := geom_eq hx.le m
  have he : geom x m * (x-1) = x^m-1 := by omega
  have hmn := geom_eq hx.le (m*n)
  have hpow := geom_eq (show 1 ≤ x^m from pow_pos (by omega : 0 < x) m) n
  rw [pow_mul] at hmn
  rw [mul_right_comm, he, mul_comm (x^m-1)]
  omega


theorem common_column {x y r b X m q j k : ℕ}
    (hx : x.Prime) (hy : y.Prime) (hxy : x ≠ y)
    (hr : r.Prime) (hb : 0 < b) (hq : 0 < q) (hj : 0 < j) (hk : 0 < k)
    (hrq : q < r) (hrj : j < r) (hrk : k < r)
    (hX : x ≤ X) (hY : y ≤ X) (hsize : X^m ≤ r^b)
    (h1 : r^b ∣ geom x (q*j)) (h2 : r^b ∣ geom y (q*k)) :
    (m+1)*(m+2) ≤ 2*(q*j*k) := by
  let s : Finset ℕ := {x,y}
  have hcard : s.card = 2 := by simp [s,hxy]
  have hne : ¬ r ∣ q*j*k := by
    rw [hr.dvd_mul,hr.dvd_mul]
    exact not_or.mpr ⟨not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt hq hrq,
      Nat.not_dvd_of_pos_of_lt hj hrj⟩, Nat.not_dvd_of_pos_of_lt hk hrk⟩
  have hh : ∀ p ∈ s, p=x ∨ p=y := by simp [s]
  have hp : ∀ p ∈ s, Nat.Prime p := by
    intro p h
    rcases hh p h with rfl|rfl <;> assumption
  have hl : ∀ p ∈ s, p^1 ≤ X := by
    intro p h
    rw [pow_one]
    rcases hh p h with rfl|rfl <;> assumption
  have hv : ∀ p ∈ s, r^b ∣ geom (p^1) (q*j*k) := by
    intro p h
    rw [pow_one]
    rcases hh p h with he|he
    · rw [he, split hx.one_lt]
      exact dvd_mul_of_dvd_left h1 _
    · rw [he,mul_right_comm q,split hy.one_lt]
      exact dvd_mul_of_dvd_left h2 _
  have hc := common_degree (e:=fun _ => 1) hr hb (Nat.mul_pos (Nat.mul_pos hq hj) hk)
    hne (hx.pos.trans_le hX) hsize hp (fun _ _ => Nat.one_pos) hl hv
  rw [hcard,← Nat.choose_symm_add, Nat.choose_two_right,
    show 2+m-1=m+1 by omega,show 2+m=m+2 by omega, mul_comm (m+2)] at hc
  have he : Even ((m+1)*(m+2)) := by
    rcases Nat.even_or_odd (m+1) with h|h
    · exact h.mul_right _
    · have hh : Even (m+2) := by
        obtain ⟨u,hu⟩ := h
        exact ⟨u+1,by omega⟩
      exact hh.mul_left _
  obtain ⟨u,hu⟩ := he
  omega


private theorem at_one {x r k : ℕ} (he : (x : ZMod r) = 1)
    (hk : 0 < k) (hr : k < r) : ¬ r ∣ geom x k := by
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have h0 : (k : ZMod r) = 0 := by simpa [geom,he] using hz
  exact Nat.not_dvd_of_pos_of_lt hk hr ((ZMod.natCast_eq_zero_iff _ _).mp h0)

theorem layer_gap {x q r j b : ℕ} (hx : 1 < x) (hr : r.Prime)
    (hq : 0 < q) (hj : 2 ≤ j) (hrj : j < r)
    (hd : r^b ∣ geom x (q*j)) :
    r^b * x^(q-1) ≤ geom x (q*j) := by
  rw [split hx] at hd ⊢
  by_cases h : r ∣ geom x q
  · have he : ((x^q : ℕ) : ZMod r) = 1 := by
      rw [Nat.cast_pow]
      exact at_root h
    have hc := (hr.coprime_iff_not_dvd.mpr (at_one he (by omega) hrj)).pow_left b
    have hb := hc.dvd_of_dvd_mul_right hd
    refine Nat.mul_le_mul (Nat.le_of_dvd (geom_pos hq) hb) ?_
    apply le_trans (Nat.pow_le_pow_right (show 0 < x by omega) (Nat.sub_le q 1))
    have h1 := Finset.single_le_sum (f:=fun i : ℕ => (x^q)^i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega : 1 < j))
    simpa [geom] using h1
  · have hc := (hr.coprime_iff_not_dvd.mpr h).pow_left b
    have hb := hc.dvd_of_dvd_mul_left hd
    rw [mul_comm (geom x q)]
    exact Nat.mul_le_mul (Nat.le_of_dvd (geom_pos (by omega : 0 < j)) hb)
      (Finset.single_le_sum (f:=fun i : ℕ => x^i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega : q-1 < q)))

#print axioms OrderOneMixed.common_column
#print axioms OrderOneMixed.layer_gap
end OrderOneMixed

