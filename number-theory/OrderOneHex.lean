import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OrderOneHex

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



private theorem signed {r b A B : ℕ} (hr : r.Prime) (ho : Odd r)
    (hb : 0 < b) (hA : 0 < A) (hB : 0 < B) (hs : A+B < r^b)
    (ha : (A : ZMod (r^b))^(r-1) = 1) (hc : (B : ZMod (r^b))^(r-1) = 1)
    (hn : (A : ZMod r) ≠ 0) (e f : Bool)
    (he : (if e then -(A : ZMod r) else A) = (if f then -(B : ZMod r) else B)) :
    e = f ∧ A = B := by
  have hh : (A : ZMod r) ≠ -(B : ZMod r) := by
    intro h
    have hb' : (r^b : ℕ) - B < r^b := by omega
    have hz : ((r^b : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_pow_self r hb.ne')
    have ht : Even (r-1) := by
      obtain ⟨k,hk⟩ := ho
      exact ⟨k,by omega⟩
    have hi : (((r^b-B : ℕ) : ZMod (r^b)))^(r-1) = 1 := by
      rw [Nat.cast_sub (by omega : B ≤ r^b), ZMod.natCast_self, zero_sub, ht.neg_pow, hc]
    have hm : ((r^b-B : ℕ) : ZMod r) = A := by
      rw [Nat.cast_sub (by omega : B ≤ r^b), hz, zero_sub, h]
    have hne := unique hr hb' (by omega : A ≤ r^b-B) hm (hm.symm ▸ hn) hi ha
    omega
  have hpos : (A : ZMod r) = B → A = B := by
    intro h
    rcases le_total B A with h1|h1
    · exact unique hr (by omega) h1 h hn ha hc
    · exact (unique hr (by omega) h1 h.symm (h ▸ hn) hc ha).symm
  cases e <;> cases f
  · exact ⟨rfl,hpos he⟩
  · exact (hh he).elim
  · exact (hh (neg_eq_iff_eq_neg.mp he)).elim
  · exact ⟨rfl,hpos (neg_inj.mp he)⟩

private abbrev Idx (l : ℕ) := Fin 3 × Fin l × Fin l

private def point {l : ℕ} (i : Idx l) : ℕ × ℕ :=
  let a := i.2.1.val
  let b := i.2.2.val
  if i.1.val = 0 then (l+a,b) else
  if i.1.val = 1 then (a,l+b) else
  if a+b < l then (l+a,l+b) else (a,b)

private theorem domain {l : ℕ} (i : Idx l) :
    (point i).1 < 2*l ∧ (point i).2 < 2*l ∧ l ≤ (point i).1+(point i).2 ∧
      (point i).1+(point i).2 < 3*l := by
  unfold point
  dsimp
  split_ifs <;> dsimp <;> omega

private theorem inj {l : ℕ} : Function.Injective (@point l) := by
  rintro ⟨a,b,c⟩ ⟨u,v,w⟩ he
  simp only [point] at he
  split_ifs at he <;> simp only [Prod.mk.injEq] at he ⊢ <;>
    simp only [Fin.ext_iff] <;> omega

private def val (x y : ℕ) (i : ℕ × ℕ) := x^i.1 * y^i.2

private theorem val_root {x y N d : ℕ} (hx : (x : ZMod N)^d = 1)
    (hy : (y : ZMod N)^d = 1) (i : ℕ × ℕ) :
    (val x y i : ZMod N)^d = 1 := by
  unfold val
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,mul_pow,← pow_mul,← pow_mul,
    mul_comm i.1,mul_comm i.2,pow_mul,pow_mul,hx,hy,one_pow,one_pow,one_mul]

private theorem val_inj {x y : ℕ} (px : x.Prime) (py : y.Prime) (hne : x ≠ y)
    {i j : ℕ × ℕ} (he : val x y i = val x y j) : i = j := by
  have hv (i : ℕ × ℕ) : (val x y i).factorization =
      Finsupp.single x i.1 + Finsupp.single y i.2 := by
    unfold val
    rw [Nat.factorization_mul (pow_ne_zero _ px.ne_zero) (pow_ne_zero _ py.ne_zero),
        px.factorization_pow,py.factorization_pow]
  have h := congrArg Nat.factorization he
  rw [hv,hv] at h
  apply Prod.ext
  · simpa only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne hne,
      add_zero] using DFunLike.congr_fun h x
  · simpa only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne hne.symm,
      zero_add] using DFunLike.congr_fun h y

private def delta (i j : ℕ × ℕ) := (i.1 - j.1, i.2 - j.2)

private theorem delta_size {x y X l : ℕ} (hx : x ≤ X) (hy : y ≤ X) (hx0 : 0 < X)
    (i j : Idx l) : val x y (delta (point i) (point j)) ≤ X^(2*l) := by
  have hi := domain i
  have hj := domain j
  apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hx _) (Nat.pow_le_pow_left hy _))
  rw [← pow_add]
  exact Nat.pow_le_pow_right hx0 (by simp only [delta]; omega)


private def rep (x y r : ℕ) (e : Bool) (i : ℕ × ℕ) : ZMod r :=
  if e then -(val x y i : ZMod r) else val x y i

private theorem cancel {x y r : ℕ} (hr : r.Prime) (hx : (x : ZMod r) ≠ 0)
    (hy : (y : ZMod r) ≠ 0) {i j : ℕ × ℕ} {e f : Bool}
    (he : rep x y r e i = rep x y r f j) :
    rep x y r e (delta i j) = rep x y r f (delta j i) := by
  let : Fact r.Prime := ⟨hr⟩
  let t := (min i.1 j.1, min i.2 j.2)
  have hn : (val x y t : ZMod r) ≠ 0 := by
    simp only [val,Nat.cast_mul,Nat.cast_pow]
    exact mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
  have hi : val x y (delta i j) * val x y t = val x y i := by
    simp only [val,delta,t]
    rw [mul_mul_mul_comm,← pow_add, ← pow_add]
    congr 2 <;> omega
  have hj : val x y (delta j i) * val x y t = val x y j := by
    simp only [val,delta,t]
    rw [mul_mul_mul_comm,← pow_add, ← pow_add]
    congr 2 <;> omega
  apply mul_right_cancel₀ hn
  unfold rep at he ⊢
  rw [← hi,← hj,Nat.cast_mul,Nat.cast_mul] at he
  simpa only [ite_mul,neg_mul] using he

theorem two_large {x y r b X l : ℕ} (px : x.Prime) (py : y.Prime) (hne : x ≠ y)
    (hr : r.Prime) (ho : Odd r) (hb : 0 < b)
    (hx : x ≤ X) (hy : y ≤ X) (hx0 : (x : ZMod r) ≠ 0) (hy0 : (y : ZMod r) ≠ 0)
    (hx1 : (x : ZMod (r^b))^(r-1) = 1) (hy1 : (y : ZMod (r^b))^(r-1) = 1)
    (hsize : 2 * X^(2*l) < r^b) :
    6*l^2 ≤ r-1 := by
  let : Fact r.Prime := ⟨hr⟩
  have hX : 0 < X := px.pos.trans_le hx
  have hn (i : ℕ × ℕ) : (val x y i : ZMod r) ≠ 0 := by
    simp only [val,Nat.cast_mul,Nat.cast_pow]
    exact mul_ne_zero (pow_ne_zero _ hx0) (pow_ne_zero _ hy0)
  have hp (i : ℕ × ℕ) : 0 < val x y i := Nat.mul_pos (pow_pos px.pos _) (pow_pos py.pos _)
  have hrep (e : Bool) (i : Idx l) : rep x y r e (point i) ≠ 0 := by
    cases e <;> simp [rep,hn]
  let g : (Bool × Idx l) → (Finset.univ.erase (0:ZMod r)) := fun a =>
    ⟨rep x y r a.1 (point a.2), Finset.mem_erase.mpr ⟨hrep _ _,Finset.mem_univ _⟩⟩
  have hi : Function.Injective g := by
    rintro ⟨e,i⟩ ⟨f,j⟩ he
    have heq : rep x y r e (point i) = rep x y r f (point j) := congrArg Subtype.val he
    have hh := cancel hr hx0 hy0 heq
    have hs : val x y (delta (point i) (point j)) +
        val x y (delta (point j) (point i)) < r^b := by
      have := delta_size hx hy hX i j
      have := delta_size hx hy hX j i
      omega
    obtain ⟨hef,hval⟩ := signed hr ho hb (hp _) (hp _) hs (val_root hx1 hy1 _)
      (val_root hx1 hy1 _) (hn _) e f hh
    have hh' := val_inj px py hne hval
    simp only [delta, Prod.mk.injEq] at hh'
    have hpij : point i = point j := Prod.ext (by omega) (by omega)
    exact Prod.ext hef (inj hpij)
  have ht := Fintype.card_le_of_injective g hi
  simp only [Idx,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,ZMod.card] at ht
  convert ht using 1
  ring

#print axioms OrderOneHex.two_large
end OrderOneHex

