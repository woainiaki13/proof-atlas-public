import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CCSource
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELGrid0
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELGrid2
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELJoin
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreEmptyFourB
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreOrbit0
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Pair

namespace RedBOneOutsideHighValuationAux.PairBudget

def slack (x y : Exp) : Exp :=
  ⟨x.a-y.a,x.b-y.b,x.x-y.x,x.r-y.r,x.d-y.d,x.h-y.h,x.e-y.e,x.k-y.k⟩

abbrev enough (p t i j : Exp) (d : ℕ) : Prop :=
  let lhs := add (scale (d+1) t) i
  let rhs := add (scale (d+1) p) j
  lhs = add rhs (slack lhs rhs)

lemma e1 {u p t : Exp} (hu : ∀ r, 0 < val u r) (d : ℕ)
    {a0 b0 : Exp} (z0 : ℕ) (h0 : cmp u a0 b0)
    (he : enough p t
      (scale z0 a0)
      (scale z0 b0) d) :
    cmp u p t :=
  finish (d+1) _ hu (raise z0 h0) (Nat.succ_pos d) he

lemma e2 {u p t : Exp} (hu : ∀ r, 0 < val u r) (d : ℕ)
    {a0 b0 : Exp} (z0 : ℕ) (h0 : cmp u a0 b0)
    {a1 b1 : Exp} (z1 : ℕ) (h1 : cmp u a1 b1)
    (he : enough p t
      (add (scale z0 a0) (scale z1 a1))
      (add (scale z0 b0) (scale z1 b1)) d) :
    cmp u p t :=
  finish (d+1) _ hu (mul (raise z0 h0) (raise z1 h1)) (Nat.succ_pos d) he

lemma e3 {u p t : Exp} (hu : ∀ r, 0 < val u r) (d : ℕ)
    {a0 b0 : Exp} (z0 : ℕ) (h0 : cmp u a0 b0)
    {a1 b1 : Exp} (z1 : ℕ) (h1 : cmp u a1 b1)
    {a2 b2 : Exp} (z2 : ℕ) (h2 : cmp u a2 b2)
    (he : enough p t
      (add (scale z0 a0) (add (scale z1 a1) (scale z2 a2)))
      (add (scale z0 b0) (add (scale z1 b1) (scale z2 b2))) d) :
    cmp u p t :=
  finish (d+1) _ hu (mul (raise z0 h0) (mul (raise z1 h1) (raise z2 h2))) (Nat.succ_pos d) he

lemma e4 {u p t : Exp} (hu : ∀ r, 0 < val u r) (d : ℕ)
    {a0 b0 : Exp} (z0 : ℕ) (h0 : cmp u a0 b0)
    {a1 b1 : Exp} (z1 : ℕ) (h1 : cmp u a1 b1)
    {a2 b2 : Exp} (z2 : ℕ) (h2 : cmp u a2 b2)
    {a3 b3 : Exp} (z3 : ℕ) (h3 : cmp u a3 b3)
    (he : enough p t
      (add (add (scale z0 a0) (scale z1 a1)) (add (scale z2 a2) (scale z3 a3)))
      (add (add (scale z0 b0) (scale z1 b1)) (add (scale z2 b2) (scale z3 b3))) d) :
    cmp u p t :=
  finish (d+1) _ hu (mul (mul (raise z0 h0) (raise z1 h1)) (mul (raise z2 h2) (raise z3 h3))) (Nat.succ_pos d) he

lemma e5 {u p t : Exp} (hu : ∀ r, 0 < val u r) (d : ℕ)
    {a0 b0 : Exp} (z0 : ℕ) (h0 : cmp u a0 b0)
    {a1 b1 : Exp} (z1 : ℕ) (h1 : cmp u a1 b1)
    {a2 b2 : Exp} (z2 : ℕ) (h2 : cmp u a2 b2)
    {a3 b3 : Exp} (z3 : ℕ) (h3 : cmp u a3 b3)
    {a4 b4 : Exp} (z4 : ℕ) (h4 : cmp u a4 b4)
    (he : enough p t
      (add (add (scale z0 a0) (scale z1 a1)) (add (scale z2 a2) (add (scale z3 a3) (scale z4 a4))))
      (add (add (scale z0 b0) (scale z1 b1)) (add (scale z2 b2) (add (scale z3 b3) (scale z4 b4)))) d) :
    cmp u p t :=
  finish (d+1) _ hu (mul (mul (raise z0 h0) (raise z1 h1)) (mul (raise z2 h2) (mul (raise z3 h3) (raise z4 h4)))) (Nat.succ_pos d) he

lemma e6 {u p t : Exp} (hu : ∀ r, 0 < val u r) (d : ℕ)
    {a0 b0 : Exp} (z0 : ℕ) (h0 : cmp u a0 b0)
    {a1 b1 : Exp} (z1 : ℕ) (h1 : cmp u a1 b1)
    {a2 b2 : Exp} (z2 : ℕ) (h2 : cmp u a2 b2)
    {a3 b3 : Exp} (z3 : ℕ) (h3 : cmp u a3 b3)
    {a4 b4 : Exp} (z4 : ℕ) (h4 : cmp u a4 b4)
    {a5 b5 : Exp} (z5 : ℕ) (h5 : cmp u a5 b5)
    (he : enough p t
      (add (add (scale z0 a0) (add (scale z1 a1) (scale z2 a2))) (add (scale z3 a3) (add (scale z4 a4) (scale z5 a5))))
      (add (add (scale z0 b0) (add (scale z1 b1) (scale z2 b2))) (add (scale z3 b3) (add (scale z4 b4) (scale z5 b5)))) d) :
    cmp u p t :=
  finish (d+1) _ hu (mul (mul (raise z0 h0) (mul (raise z1 h1) (raise z2 h2))) (mul (raise z3 h3) (mul (raise z4 h4) (raise z5 h5)))) (Nat.succ_pos d) he

lemma e7 {u p t : Exp} (hu : ∀ r, 0 < val u r) (d : ℕ)
    {a0 b0 : Exp} (z0 : ℕ) (h0 : cmp u a0 b0)
    {a1 b1 : Exp} (z1 : ℕ) (h1 : cmp u a1 b1)
    {a2 b2 : Exp} (z2 : ℕ) (h2 : cmp u a2 b2)
    {a3 b3 : Exp} (z3 : ℕ) (h3 : cmp u a3 b3)
    {a4 b4 : Exp} (z4 : ℕ) (h4 : cmp u a4 b4)
    {a5 b5 : Exp} (z5 : ℕ) (h5 : cmp u a5 b5)
    {a6 b6 : Exp} (z6 : ℕ) (h6 : cmp u a6 b6)
    (he : enough p t
      (add (add (scale z0 a0) (add (scale z1 a1) (scale z2 a2))) (add (add (scale z3 a3) (scale z4 a4)) (add (scale z5 a5) (scale z6 a6))))
      (add (add (scale z0 b0) (add (scale z1 b1) (scale z2 b2))) (add (add (scale z3 b3) (scale z4 b4)) (add (scale z5 b5) (scale z6 b6)))) d) :
    cmp u p t :=
  finish (d+1) _ hu (mul (mul (raise z0 h0) (mul (raise z1 h1) (raise z2 h2))) (mul (mul (raise z3 h3) (raise z4 h4)) (mul (raise z5 h5) (raise z6 h6)))) (Nat.succ_pos d) he

lemma e8 {u p t : Exp} (hu : ∀ r, 0 < val u r) (d : ℕ)
    {a0 b0 : Exp} (z0 : ℕ) (h0 : cmp u a0 b0)
    {a1 b1 : Exp} (z1 : ℕ) (h1 : cmp u a1 b1)
    {a2 b2 : Exp} (z2 : ℕ) (h2 : cmp u a2 b2)
    {a3 b3 : Exp} (z3 : ℕ) (h3 : cmp u a3 b3)
    {a4 b4 : Exp} (z4 : ℕ) (h4 : cmp u a4 b4)
    {a5 b5 : Exp} (z5 : ℕ) (h5 : cmp u a5 b5)
    {a6 b6 : Exp} (z6 : ℕ) (h6 : cmp u a6 b6)
    {a7 b7 : Exp} (z7 : ℕ) (h7 : cmp u a7 b7)
    (he : enough p t
      (add (add (add (scale z0 a0) (scale z1 a1)) (add (scale z2 a2) (scale z3 a3))) (add (add (scale z4 a4) (scale z5 a5)) (add (scale z6 a6) (scale z7 a7))))
      (add (add (add (scale z0 b0) (scale z1 b1)) (add (scale z2 b2) (scale z3 b3))) (add (add (scale z4 b4) (scale z5 b5)) (add (scale z6 b6) (scale z7 b7)))) d) :
    cmp u p t :=
  finish (d+1) _ hu (mul (mul (mul (raise z0 h0) (raise z1 h1)) (mul (raise z2 h2) (raise z3 h3))) (mul (mul (raise z4 h4) (raise z5 h5)) (mul (raise z6 h6) (raise z7 h7)))) (Nat.succ_pos d) he

end RedBOneOutsideHighValuationAux.PairBudget

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Empty.Grid
open Interpolation PairBudget

variable {a b q α β i T L m n k s P R r e d : ℕ} {f : List Term} {right : Bool}

structure Context (a b q α β i T L m n : ℕ) (right : Bool) (d : ℕ) : Prop where
  h : Input a b q α β i L
  ds : Setup a b q α β i T L m n
  h3 : 3 ∣ q-1
  hrow : if right then b^d ∣ row a else a^d ∣ row b
  hmod : 0 < d → (if right then b else a) % 3 = 1

lemma Context.pos (u : Context a b q α β i T L m n right d) : 0 < α ∨ 0 < β := by
  by_contra! h
  have hu := u.h.hbad
  rw [Nat.eq_zero_of_le_zero h.1,Nat.eq_zero_of_le_zero h.2,pow_zero] at hu
  have ha := u.h.pa.pos
  have hb := u.h.pb.pos
  have hq := u.h.pq.pos
  have hl : 0 < L := by have := u.h.hl;omega
  apply hu
  rw [one_pow,one_mul]
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

def extra (f : List Term) (k P R d r : ℕ) (right : Bool) : Bool :=
  decide (r=0) || (decide (0 < d) &&
    if right then layers k P d r f else layers k R d r (flipTerms f))

lemma Context.additional (u : Context a b q α β i T L m n right d)
    (hc : extra f k P R d r right=true) :
    (if right then b else a)^r ∣ (value f a b T L k).natAbs := by
  rw [← Int.natCast_dvd_natCast,Int.dvd_natAbs,Nat.cast_pow]
  simp only [extra,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases hc with rfl|⟨hd,hc⟩
  · simp
  have h3 := u.hmod hd
  have ha := u.h.ha
  have hab := u.h.hab
  have hr := u.hrow
  cases right
  · simp only [Bool.false_eq_true,ite_false] at h3 hr hc ⊢
    rw [← flip_value]
    exact div_layers _ _ _ _ (by omega) (by omega) hd hr hc
  simp only [ite_true] at h3 hr hc ⊢
  exact div_layers _ _ _ _ (by omega) (by omega) hd hr hc

def live (f : List Term) (k d : ℕ) (right : Bool) : Bool :=
  nonzero f k || decide (0 < d) &&
    decide (¬ 3 ∣ value f 1 1 0 1 k) &&
    (if right then decide (¬ 3 ∣ value f (-1) 1 0 1 k)
     else decide (¬ 3 ∣ value f 1 (-1) 0 1 k))

lemma Context.ne (u : Context a b q α β i T L m n right d)
    (hc : live f k d right=true) : value f a b T L k ≠ 0 := by
  simp only [live,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases hc with h|⟨⟨hd,h1⟩,h2⟩
  · exact u.ds.value_ne h
  intro hz
  obtain ⟨ha,hb,ht,hl⟩ := u.ds.mod_three
  have hn := Interpolation.mod_one (u.hmod hd)
  have sign : ∀ z : ZMod 3, z ≠ 0 → z=↑(1:ℤ) ∨ z=↑(-1:ℤ) := by decide
  have bad {x y : ℤ} (hx : (a:ZMod 3)=↑x) (hy : (b:ZMod 3)=↑y) :
      3 ∣ value f x y 0 1 k := by
    have he := Interpolation.reduce (L:=L) f k hx hy ht
    rw [hz,Int.cast_zero] at he
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      ((mul_eq_zero.mp he.symm).resolve_right (pow_ne_zero _ hl))
  cases right
  · simp only [Bool.false_eq_true,ite_false,decide_eq_true_eq] at hn h2
    have h' : (a:ZMod 3)=↑(1:ℤ) := by simpa using hn
    exact (sign _ hb).elim (fun h => h1 (bad h' h)) (fun h => h2 (bad h' h))
  simp only [ite_true,decide_eq_true_eq] at hn h2
  have h' : (b:ZMod 3)=↑(1:ℤ) := by simpa using hn
  exact (sign _ ha).elim (fun h => h1 (bad h h')) (fun h => h2 (bad h h'))

def options (u : Exp) : List (Exp × Exp) → Prop
  | [] => False
  | [t] => PairBudget.cmp u t.1 t.2
  | t::v::l => PairBudget.cmp u t.1 t.2 ∨ options u (v::l)

lemma option_of_mem {u : Exp} {g : List (Exp × Exp)} {t : Exp × Exp}
    (ht : t ∈ g) (hc : PairBudget.cmp u t.1 t.2) : options u g := by
  induction g with
  | nil => simp at ht
  | cons v l ih =>
    cases l with
    | nil => simp only [List.mem_singleton] at ht;subst v;exact hc
    | cons z l =>
      rw [options]
      rcases List.mem_cons.mp ht with h|h
      · subst v;exact Or.inl hc
      exact Or.inr (ih h)

private lemma min_elt {A : Type} (f : A → ℕ) {l : List A} (h : l ≠ []) :
    ∃ t ∈ l, ∀ u ∈ l, f t ≤ f u := by
  induction l with
  | nil => contradiction
  | cons t l ih =>
    by_cases hl : l=[]
    · subst l
      exact ⟨t,List.mem_cons_self,by simp⟩
    obtain ⟨v,hv,hu⟩ := ih hl
    rcases le_total (f t) (f v) with hle|hle
    · refine ⟨t,List.mem_cons_self,fun u h => ?_⟩
      rcases List.mem_cons.mp h with rfl|h
      · exact le_rfl
      exact hle.trans (hu u h)
    refine ⟨v,List.mem_cons_of_mem _ hv,fun u h => ?_⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact hle
    exact hu u h

private lemma max_elt {A : Type} (f : A → ℕ) {l : List A} (h : l ≠ []) :
    ∃ t ∈ l, ∀ u ∈ l, f u ≤ f t := by
  induction l with
  | nil => contradiction
  | cons t l ih =>
    by_cases hl : l=[]
    · subst l
      exact ⟨t,List.mem_cons_self,by simp⟩
    obtain ⟨v,hv,hu⟩ := ih hl
    rcases le_total (f v) (f t) with hle|hle
    · refine ⟨t,List.mem_cons_self,fun u h => ?_⟩
      rcases List.mem_cons.mp h with rfl|h
      · exact le_rfl
      exact (hu u h).trans hle
    refine ⟨v,List.mem_cons_of_mem _ hv,fun u h => ?_⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact hle
    exact hu u h



def params (a b q α β i T L : ℕ) : Exp := ⟨a,b,q^α,q^β,q^i,L,T,2⟩

def pair (right : Bool) (k r n : ℕ) (o t : Index) : Exp × Exp :=
  (⟨if right then 0 else r, if right then r else 0,o.u,o.v,o.h,0,0,0⟩,
   ⟨t.u,t.v,0,0,0,k-t.h,t.h,n⟩)

def rows (O U : List Index) (right : Bool) (k r n : ℕ) :=
  O.flatMap fun o => U.map (pair right k r n o)

def valid (f : List Term) (O U : List Index) (right up : Bool) (m n d k s r z P R : ℕ) :=
  checked f m n k s P R O && live f k d right && extra f k P R d r right &&
    f.all (dominates U up k) && decide (mass f ≤ 2^z) && !O.isEmpty && !U.isEmpty

lemma transfer (o t : Index) (z : ℕ)
    (hz : q^(α*o.u+β*o.v+i*o.h)*(if right then b else a)^r ≤
      2^z*(a^t.u*b^t.v*T^t.h*L^(k-t.h))) :
    PairBudget.cmp (params a b q α β i T L) (pair right k r z o t).1
      (pair right k r z o t).2 := by
  cases right <;>
    simp only [PairBudget.cmp,PairBudget.val,params,pair,pow_zero,one_mul,mul_one,pow_mul,
      pow_add,Bool.false_eq_true,ite_false,ite_true] at hz ⊢ <;>
    simpa only [mul_comm,mul_assoc,mul_left_comm] using hz

set_option maxHeartbeats 1400000 in
theorem certificate (u : Context a b q α β i T L m n right d)
    (hr : (s=1 ∧ q^(min α β) ∣ b-a) ∨ (s=2 ∧ q^(min α β) ∣ a+b+1))
    {up : Bool} (ht : if up then L ≤ T else T ≤ L)
    (f : List Term) (O U : List Index) (k r z P R : ℕ)
    (hv : valid f O U right up m n d k s r z P R = true) :
    options (params a b q α β i T L) (rows O U right k r z) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',List.isEmpty_eq_false_iff] at hv
  obtain ⟨⟨⟨⟨⟨⟨hc,hn⟩,he⟩,ha⟩,hm⟩,ho⟩,hu⟩ := hv
  obtain ⟨o,hv,hle⟩ := min_elt (fun t : Index => α*t.u+β*t.v+i*t.h) ho
  obtain ⟨t,ht',hh⟩ := max_elt (fun t : Index => a^t.u*b^t.v*T^t.h*L^(k-t.h)) hu
  apply option_of_mem (t:=pair right k r z o t)
    (List.mem_flatMap.mpr ⟨o,hv,List.mem_map.mpr ⟨t,ht',rfl⟩⟩)
  apply transfer
  let e := α*o.u+β*o.v+i*o.h
  obtain ⟨p⟩ := u.ds.point u.h.hq u.h3 u.pos hr e
  have hq : q^e ∣ (value f a b T L k).natAbs := by
    rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs, Nat.cast_pow]
    exact u.ds.jet_dvd u.h.pb p hc hle
  have hcp : q.Coprime (if right then b else a) := by
    split
    · exact (Nat.coprime_primes u.h.pq u.h.pb).mpr (u.h.hqa.trans u.h.hab).ne
    exact (Nat.coprime_primes u.h.pq u.h.pa).mpr u.h.hqa.ne
  have he' := ((hcp.pow_left e).pow_right r).mul_dvd_of_dvd_of_dvd hq (u.additional he)
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr (u.ne hn)) he').trans
    ((u.ds.bounded ht hh ha).trans (Nat.mul_le_mul_right _ hm))

end Empty.Grid

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Empty.Grid.Packed
open PairBudget

abbrev Row := Exp × Exp

structure Test where
  a : Exp
  b : Exp
  strict : Bool

def Holds (u : Exp) (t : Test) : Prop :=
  cmp u t.a t.b ∧ (t.strict=true → val u t.a < val u t.b)

def nil : Test := ⟨⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0⟩,false⟩
def weak (r : Row) : Test := ⟨r.1,r.2,false⟩
def rev (r : Row) : Test := ⟨r.2,r.1,true⟩
def plus (n : ℕ) (s t : Test) : Test :=
  ⟨add (scale (n+1) s.a) t.a,add (scale (n+1) s.b) t.b,s.strict || t.strict⟩

variable {u : Exp}

lemma initial (u : Exp) : Holds u nil := ⟨le_rfl,by simp [nil]⟩

lemma positive {r : Row} (h : cmp u r.1 r.2) : Holds u (weak r) :=
  ⟨h,by simp [weak]⟩
lemma negative {r : Row} (h : ¬cmp u r.1 r.2) : Holds u (rev r) :=
  ⟨(lt_of_not_ge h).le,fun _ => lt_of_not_ge h⟩

lemma plus_ok (hu : ∀ t, 0 < val u t) (n : ℕ) {s t : Test}
    (hs : Holds u s) (ht : Holds u t) : Holds u (plus n s t) := by
  refine ⟨mul (raise (n+1) hs.1) ht.1,?_⟩
  simp only [plus,Bool.or_eq_true,val_add,val_scale]
  rintro (h|h)
  · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left (hs.2 h) (Nat.succ_ne_zero _)) (hu _))
      (Nat.mul_le_mul_left _ ht.1)
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs.1 _))
    (Nat.mul_lt_mul_of_pos_left (ht.2 h) (pow_pos (hu _) _))

def Terms (u : Exp) (l : List Test) := ∀ t ∈ l, Holds u t

lemma Terms.prepend {l : List Test} {t : Test} (h : Terms u l) (ht : Holds u t) :
    Terms u (t::l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact ht
  exact h _ hx

def lookup {α : Type} (z : α) : List α → ℕ → α
  | [],_ => z
  | x::_,0 => x
  | _::l,i+1 => lookup z l i

lemma pick {α : Type} {z : α} (l : List α) (i : ℕ) :
    lookup z l i ∈ l ∨ lookup z l i=z := by
  induction l generalizing i with
  | nil => exact .inr rfl
  | cons x l ih =>
    cases i with
    | zero => exact .inl List.mem_cons_self
    | succ i => exact (ih i).imp_left (List.mem_cons_of_mem _)

-- Each positive summand stores an index and a positive multiplicity.
def blend (l : List Test) (base : ℕ) : ℕ → ℕ → Test
  | 0,_ => nil
  | _+1,0 => nil
  | k+1,n+1 => plus (n / 128 % base) (lookup nil l (n % 128))
      (blend l base k (n / 128 / base))

lemma blend_ok (hu : ∀ t, 0 < val u t) {l : List Test} (h : Terms u l)
    (b k n : ℕ) : Holds u (blend l b k n) := by
  induction k generalizing n with
  | zero => exact initial _
  | succ k ih =>
    cases n with
    | zero => exact initial _
    | succ n =>
      apply plus_ok hu _ _ (ih _)
      rcases pick (z:=nil) l (n % 128) with hs|hs
      · exact h _ hs
      rw [hs]
      exact initial _

def covers (x y : Exp) : Bool :=
  (y.a ≤ x.a) && (y.b ≤ x.b) && (y.x ≤ x.x) && (y.r ≤ x.r) &&
  (y.d ≤ x.d) && (y.h ≤ x.h) && (y.e ≤ x.e) && (y.k ≤ x.k)

lemma covers_ok (hu : ∀ t, 0 < val u t) {x y : Exp} (h : covers x y=true) :
    cmp u y x := by
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hx⟩,hr⟩,hd⟩,hh⟩,he⟩,hk⟩ := h
  have hxy : add y (slack x y)=x := by
    cases x
    cases y
    simp only [add,slack,Nat.add_sub_of_le ha,Nat.add_sub_of_le hb,Nat.add_sub_of_le hx,
      Nat.add_sub_of_le hr,Nat.add_sub_of_le hd,Nat.add_sub_of_le hh,Nat.add_sub_of_le he,
      Nat.add_sub_of_le hk]
  have ht := Nat.le_mul_of_pos_right (val u y) (hu (slack x y))
  rw [← val_add,hxy] at ht
  exact ht

def conflict (l : List Test) (n : ℕ) : Bool :=
  let t := blend l (2^(n % 64)) 9 (n / 64)
  t.strict && covers t.a t.b

lemma conflict_ok (hu : ∀ t, 0 < val u t) {l : List Test} (h : Terms u l) (n : ℕ)
    (hc : conflict l n=true) : False := by
  obtain ⟨hs,hc⟩ := Bool.and_eq_true _ _ |>.mp hc
  exact (blend_ok hu h _ _ _).2 hs |>.not_ge (covers_ok hu hc)

def casesOk (l : List Test) : List Row → List ℕ → Bool
  | [],_ => true
  | _::_,[] => false
  | r::rs,n::ns => conflict (weak r::l) n && casesOk l rs ns

lemma cases_sound (hu : ∀ t, 0 < val u t) {l : List Test} (h : Terms u l)
    (rs : List Row) (ns : List ℕ) (hc : casesOk l rs ns=true) :
    ∀ r ∈ rs, ¬ cmp u r.1 r.2 := by
  induction rs generalizing ns with
  | nil => simp
  | cons s rs ih =>
    cases ns with
    | nil => contradiction
    | cons n ns =>
      obtain ⟨hn,hc⟩ := Bool.and_eq_true _ _ |>.mp hc
      intro r hr he
      rcases List.mem_cons.mp hr with rfl|hr
      · exact conflict_ok hu (h.prepend (positive he)) n hn
      exact ih ns hc _ hr he

def HoldsGroup (u : Exp) (g : List Row) := ∃ r ∈ g, cmp u r.1 r.2

lemma from_options (g : List Row) (h : options u g) : HoldsGroup u g := by
  induction g with
  | nil => contradiction
  | cons r rs ih =>
    cases rs with
    | nil => exact ⟨r,List.mem_cons_self,h⟩
    | cons a l =>
      rw [options] at h
      rcases h with h|h
      · exact ⟨r,List.mem_cons_self,h⟩
      obtain ⟨v,hv,h⟩ := ih h
      exact ⟨v,List.mem_cons_of_mem _ hv,h⟩

def zeroRow : Row := (nil.a,nil.b)

inductive Plan
  | done (g : ℕ) (ns : List ℕ)
  | fork (g j : ℕ) (left right : Plan)

def run (groups : List (List Row)) (l : List Test) : Plan → Bool
  | .done g ns => casesOk l (lookup [zeroRow] groups g) ns
  | .fork g j t v =>
    let r := lookup zeroRow (lookup [zeroRow] groups g) j
    run groups (weak r::l) t && run groups (rev r::l) v

lemma sound (hu : ∀ t, 0 < val u t) {groups : List (List Row)}
    (hg : ∀ g ∈ groups, HoldsGroup u g) {l : List Test} (h : Terms u l)
    (t : Plan) (ht : run groups l t=true) : False := by
  induction t generalizing l with
  | done g ns =>
    have hw : HoldsGroup u (lookup [zeroRow] groups g) := by
      rcases pick (z:=[zeroRow]) groups g with hx|hx
      · exact hg _ hx
      rw [hx]
      exact ⟨zeroRow,List.mem_cons_self,le_rfl⟩
    obtain ⟨r,hr,hc⟩ := hw
    exact cases_sound hu h _ ns ht r hr hc
  | fork g j t v ih iv =>
    let r := lookup zeroRow (lookup [zeroRow] groups g) j
    rw [run,Bool.and_eq_true] at ht
    by_cases hc : cmp u r.1 r.2
    · exact ih (h.prepend (positive hc)) ht.1
    exact iv (h.prepend (negative hc)) ht.2

end Empty.Grid.Packed

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Empty.Grid
open Interpolation PairBudget

variable {a b q α β i T L m n k s P R r e d : ℕ} {f : List Term} {right : Bool}

private lemma minimum {A : Type} (f : A → ℕ) {l : List A} (h : l ≠ []) :
    ∃ t ∈ l, ∀ u ∈ l, f t ≤ f u := by
  induction l with
  | nil => contradiction
  | cons t l ih =>
    by_cases hl : l=[]
    · subst l
      exact ⟨t,List.mem_cons_self,by simp⟩
    obtain ⟨v,hv,hu⟩ := ih hl
    rcases le_total (f t) (f v) with hle|hle
    · refine ⟨t,List.mem_cons_self,fun u h => ?_⟩
      rcases List.mem_cons.mp h with rfl|h
      · exact le_rfl
      exact hle.trans (hu u h)
    refine ⟨v,List.mem_cons_of_mem _ hv,fun u h => ?_⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact hle
    exact hu u h

private lemma maximum {A : Type} (f : A → ℕ) {l : List A} (h : l ≠ []) :
    ∃ t ∈ l, ∀ u ∈ l, f u ≤ f t := by
  induction l with
  | nil => contradiction
  | cons t l ih =>
    by_cases hl : l=[]
    · subst l
      exact ⟨t,List.mem_cons_self,by simp⟩
    obtain ⟨v,hv,hu⟩ := ih hl
    rcases le_total (f v) (f t) with hle|hle
    · refine ⟨t,List.mem_cons_self,fun u h => ?_⟩
      rcases List.mem_cons.mp h with rfl|h
      · exact le_rfl
      exact (hu u h).trans hle
    refine ⟨v,List.mem_cons_of_mem _ hv,fun u h => ?_⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact hle
    exact hu u h





def earlier (lo : Bool) (u v : Index) : Bool :=
  decide (u.h ≤ v.h ∧ u.u+u.v+2*u.h ≤ v.u+v.v+2*v.h ∧
    (if lo then u.v+u.h ≤ v.v+v.h else u.u+u.h ≤ v.u+v.h))

lemma order_bound (z w : Index) {lo : Bool} (hl : if lo then α ≤ β else β ≤ α)
    (hi : α+β ≤ i) (hc : earlier lo z w=true) :
    α*z.u+β*z.v+i*z.h ≤ α*w.u+β*w.v+i*w.h := by
  obtain ⟨h1,h2,h3⟩ := of_decide_eq_true hc
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi
  cases lo
  · simp only [Bool.false_eq_true,ite_false] at h3 hl
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hl
    rw [hj,hk]
    linarith only [Nat.mul_le_mul_left j h1,Nat.mul_le_mul_left β h2,Nat.mul_le_mul_left k h3]
  simp only [ite_true] at h3 hl
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hl
  rw [hj,hk]
  linarith only [Nat.mul_le_mul_left j h1,Nat.mul_le_mul_left α h2,Nat.mul_le_mul_left k h3]

lemma Context.index (u : Context a b q α β i T L m n right d) : α+β ≤ i := by
  apply (Nat.pow_le_pow_iff_right u.h.pq.one_lt).mp
  rw [pow_add]
  exact (Nat.le_mul_of_pos_left _ u.h.pa.pos).trans (by rw [← mul_assoc];exact u.h.hi)

set_option maxHeartbeats 1400000 in
theorem shorter (u : Context a b q α β i T L m n right d)
    (hr : (s=1 ∧ q^(min α β) ∣ b-a) ∨ (s=2 ∧ q^(min α β) ∣ a+b+1))
    {up : Bool} (ht : if up then L ≤ T else T ≤ L)
    {lo : Bool} (hl : if lo then α ≤ β else β ≤ α)
    (f : List Term) (W O U : List Index) (k r z P R : ℕ)
    (hv : (valid f W U right up m n d k s r z P R && (W.all fun w => O.any fun o => earlier lo o w) && !O.isEmpty) = true) :
    options (params a b q α β i T L) (rows O U right k r z) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',List.isEmpty_eq_false_iff] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hc,hn⟩,he⟩,ha⟩,hm⟩,_⟩,hu⟩,hw⟩,ho⟩ := hv
  obtain ⟨o,hv,hle⟩ := minimum (fun t : Index => α*t.u+β*t.v+i*t.h) ho
  obtain ⟨t,ht',hh⟩ := maximum (fun t : Index => a^t.u*b^t.v*T^t.h*L^(k-t.h)) hu
  apply option_of_mem (t:=pair right k r z o t)
    (List.mem_flatMap.mpr ⟨o,hv,List.mem_map.mpr ⟨t,ht',rfl⟩⟩)
  apply transfer
  let e := α*o.u+β*o.v+i*o.h
  obtain ⟨p⟩ := u.ds.point u.h.hq u.h3 u.pos hr e
  have hq : q^e ∣ (value f a b T L k).natAbs := by
    rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs, Nat.cast_pow]
    apply u.ds.jet_dvd u.h.pb p hc
    intro w hw'
    obtain ⟨v,hv,hc'⟩ := List.any_eq_true.mp (List.all_eq_true.mp hw w hw')
    exact (hle v hv).trans (order_bound v w hl u.index hc')
  have hcp : q.Coprime (if right then b else a) := by
    split
    · exact (Nat.coprime_primes u.h.pq u.h.pb).mpr (u.h.hqa.trans u.h.hab).ne
    exact (Nat.coprime_primes u.h.pq u.h.pa).mpr u.h.hqa.ne
  have he' := ((hcp.pow_left e).pow_right r).mul_dvd_of_dvd_of_dvd hq (u.additional he)
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr (u.ne hn)) he').trans
    ((u.ds.bounded ht hh ha).trans (Nat.mul_le_mul_right _ hm))


end Empty.Grid

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Empty.Grid

open PairBudget Interpolation
variable {a b q α β i T L : ℕ}

abbrev Plain (a b q α β i T L : ℕ) := Context a b q α β i T L 2 2 false 0

structure Strict (a b q α β i T L : ℕ) : Prop where
  toPlain : Plain a b q α β i T L
  bad : ¬ (q^α)^7*(q^β)^7 ≤ 2^210*a^2*b^2*(q^i)^2*L^5

namespace Strict
variable (u : Strict a b q α β i T L)
include u

lemma h : Input a b q α β i L := u.toPlain.h
lemma ds : Setup a b q α β i T L 2 2 := u.toPlain.ds

lemma squareA : Square a q α i L := by
  have h1 := u.h.hlb
  exact ⟨u.h.ha,u.h.pq,by have := u.h.hl;omega,u.h.hA,by
    rw [u.ds.he,mul_assoc]
    exact dvd_mul_right _ _,
    (Nat.mul_le_mul_right _ u.h.hab.le).trans h1.le,
    (Nat.le_add_right α β).trans u.toPlain.index⟩

lemma squareB : Square b q β i L := by
  exact ⟨u.h.ha.trans u.h.hab.le,u.h.pq,by have := u.h.hl;omega,u.h.hB,by
    rw [u.ds.he,mul_comm (a^2),mul_assoc]
    exact dvd_mul_right _ _,u.h.hlb.le,
    (Nat.le_add_left β α).trans u.toPlain.index⟩

lemma largeA : 13 ≤ a := by
  by_contra! hs
  have hx := (Nat.le_of_dvd (show 0 < row a by unfold row;omega) u.h.hA).trans
    (show row a ≤ 256 by
      unfold row
      have := Nat.pow_le_pow_left (show a ≤ 12 by omega) 2
      omega)
  have hv : 256^7*2^25 ≤ 2^210*a^2 :=
    (show 256^7*2^25 ≤ 2^210 by decide).trans (Nat.le_mul_of_pos_right _ (pow_pos u.h.pa.pos 2))
  apply u.bad
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left hx 7) u.squareB.basic).trans ?_
  calc
    _ = 256^7*2^25*(b^2*(q^i)^2*L^5) := by ring
    _ ≤ 2^210*a^2*(b^2*(q^i)^2*L^5) := Nat.mul_le_mul_right _ hv
    _ = _ := by ring

lemma min_bound :
    q^(min α β) ≤ b*2^2 := by
  have hab := u.h.hab
  have hr := pair_cross_roots u.h.pq u.h.hq hab
    ((pow_dvd_pow q (min_le_left α β)).trans u.h.hA)
    ((pow_dvd_pow q (min_le_right α β)).trans u.h.hB)
  rcases hr with h|h
  · exact (Nat.le_of_dvd (by omega) h).trans (by omega)
  exact (Nat.le_of_dvd (by omega) h).trans (by omega)

lemma smallA (hl : α ≤ β) : q^α ≤ b*2^2 := by simpa only [min_eq_left hl] using u.min_bound
lemma smallB (hl : β ≤ α) : q^β ≤ b*2^2 := by simpa only [min_eq_right hl] using u.min_bound

lemma ht : 4 ≤ T := by
  have h0 : 0 < T := Nat.pos_of_ne_zero (by
    intro h
    have h1 := u.ds.he
    rw [h,mul_zero] at h1
    have := u.h.hl
    omega)
  obtain ⟨j,hj⟩ := u.ds.et
  have := u.ds.ht3
  omega

lemma upper : a^2*b^2*T ≤ q^i*2 := by
  have ht := (Nat.le_mul_of_pos_left L u.h.pb.pos).trans u.h.hlb.le
  rw [← u.ds.he]
  omega

lemma cross :
    (q^α)^3 ≤ a^4*2^4 ∨ (q^α)^3 ≤ b^2*2^4 ∨
    q^α*q^β ≤ a^4*2^4 ∨ q^α*q^β ≤ b^2*2^4 :=
  ScBounds.cross u.h.pq u.h.hq u.h.ha u.h.hA u.h.hB

lemma hu : ∀ r, 0 < val (params a b q α β i T L) r := by
  intro r
  have ha := u.h.pa.pos
  have hb := u.h.pb.pos
  have hq := u.h.pq.pos
  have hl : 0 < L := by have := u.h.hl;omega
  have ht : 0 < T := by have := u.ht;omega
  unfold val params
  dsimp
  positivity

lemma goal (h : PairBudget.cmp (params a b q α β i T L)
    ⟨0,0,7,7,0,0,0,0⟩ ⟨2,2,0,0,2,5,0,210⟩) : False := by
  apply u.bad
  simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,mul_one,one_mul,
    mul_assoc,mul_left_comm,mul_comm] using h

end Strict

end Empty.Grid

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux.Empty.Grid.GridDown00
open PairBudget Interpolation

private def f37 : List Term := [⟨0,0,0,1⟩,⟨0,1,1,-2⟩,⟨1,0,1,1⟩]

abbrev group37 (u : Exp) : Prop :=
  options u (rows [⟨0,2,0⟩,⟨1,0,0⟩] [⟨0,0,0⟩,⟨0,1,1⟩] false 1 0 2)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply37 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : T ≤ L)
    (hr : (1=1 ∧ q^(min α β) ∣ b-a) ∨ (1=2 ∧ q^(min α β) ∣ a+b+1)) :
    group37 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=false) ht (lo:=false) hl f37
    [⟨0,2,0⟩,⟨1,0,0⟩,⟨0,0,1⟩] [⟨0,2,0⟩,⟨1,0,0⟩] [⟨0,0,0⟩,⟨0,1,1⟩]
    1 0 2 2 2 (by decide +kernel)

private def f38 : List Term := [⟨0,0,0,1⟩,⟨1,0,1,-1⟩]

abbrev group38 (u : Exp) : Prop :=
  options u (rows [⟨0,1,0⟩] [⟨0,0,0⟩,⟨1,0,1⟩] false 1 0 1)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply38 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : T ≤ L)
    (hr : (1=1 ∧ q^(min α β) ∣ b-a) ∨ (1=2 ∧ q^(min α β) ∣ a+b+1)) :
    group38 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=false) ht (lo:=false) hl f38
    [⟨0,1,0⟩,⟨1,0,0⟩,⟨0,0,1⟩] [⟨0,1,0⟩] [⟨0,0,0⟩,⟨1,0,1⟩]
    1 0 1 2 2 (by decide +kernel)

private def f39 : List Term := [⟨0,0,1,3⟩,⟨0,0,0,-1⟩,⟨1,0,1,2⟩,⟨0,1,1,2⟩,⟨1,0,0,-6⟩,⟨0,1,0,4⟩,⟨2,0,1,5⟩]

abbrev group39 (u : Exp) : Prop :=
  options u (rows [⟨0,2,0⟩] [⟨0,1,0⟩,⟨2,0,1⟩] false 1 0 5)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply39 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : T ≤ L)
    (hr : (1=1 ∧ q^(min α β) ∣ b-a) ∨ (1=2 ∧ q^(min α β) ∣ a+b+1)) :
    group39 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=false) ht (lo:=false) hl f39
    [⟨0,2,0⟩,⟨1,1,0⟩,⟨2,0,0⟩,⟨0,0,1⟩] [⟨0,2,0⟩] [⟨0,1,0⟩,⟨2,0,1⟩]
    1 0 5 3 3 (by decide +kernel)

private def f40 : List Term := [⟨0,0,0,-48⟩,⟨0,0,1,20⟩,⟨0,1,0,66⟩,⟨0,1,1,-21⟩,⟨1,0,0,-150⟩,⟨1,0,1,57⟩,⟨0,2,1,-48⟩,⟨1,1,0,50⟩,⟨1,1,1,54⟩,⟨2,0,0,-102⟩,⟨2,0,1,42⟩,⟨0,3,0,-15⟩,⟨0,3,1,16⟩,⟨1,2,0,75⟩,⟨1,2,1,-96⟩,⟨2,1,0,-84⟩,⟨2,1,1,54⟩,⟨3,0,1,22⟩]

abbrev group40 (u : Exp) : Prop :=
  options u (rows [⟨0,5,0⟩,⟨1,3,0⟩,⟨2,1,0⟩,⟨0,0,1⟩] [⟨0,3,0⟩] false 1 0 10)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply40 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : T ≤ L)
    (hr : (1=1 ∧ q^(min α β) ∣ b-a) ∨ (1=2 ∧ q^(min α β) ∣ a+b+1)) :
    group40 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=false) ht (lo:=false) hl f40
    [⟨0,5,0⟩,⟨1,3,0⟩,⟨2,1,0⟩,⟨3,0,0⟩,⟨0,0,1⟩] [⟨0,5,0⟩,⟨1,3,0⟩,⟨2,1,0⟩,⟨0,0,1⟩] [⟨0,3,0⟩]
    1 0 10 4 5 (by decide +kernel)

private def f41 : List Term := [⟨0,0,0,-6⟩,⟨1,0,0,-7⟩,⟨2,0,0,-6⟩,⟨0,2,1,-1⟩,⟨3,0,0,-3⟩,⟨1,2,1,-3⟩,⟨4,0,0,-1⟩]

abbrev group41 (u : Exp) : Prop :=
  options u (rows [⟨3,0,0⟩,⟨0,0,1⟩] [⟨1,2,1⟩,⟨4,0,0⟩] false 1 0 5)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply41 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : T ≤ L)
    (hr : (1=1 ∧ q^(min α β) ∣ b-a) ∨ (1=2 ∧ q^(min α β) ∣ a+b+1)) :
    group41 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=false) ht (lo:=false) hl f41
    [⟨3,0,0⟩,⟨0,0,1⟩] [⟨3,0,0⟩,⟨0,0,1⟩] [⟨1,2,1⟩,⟨4,0,0⟩]
    1 0 5 6 2 (by decide +kernel)

private def f42 : List Term := [⟨0,0,1,1⟩,⟨0,0,0,-127⟩,⟨1,0,1,8⟩,⟨1,0,0,-115⟩,⟨0,1,1,-24⟩,⟨0,1,0,4⟩,⟨2,0,1,8⟩,⟨2,0,0,-51⟩,⟨1,1,1,-24⟩,⟨1,1,0,-8⟩,⟨0,2,1,-35⟩,⟨0,2,0,3⟩,⟨3,0,1,10⟩,⟨3,0,0,-23⟩,⟨2,1,1,-36⟩,⟨2,1,0,4⟩,⟨1,2,1,-81⟩]

abbrev group42 (u : Exp) : Prop :=
  options u (rows [⟨0,4,0⟩,⟨2,1,0⟩,⟨0,0,1⟩] [⟨0,2,0⟩,⟨1,2,1⟩,⟨2,1,0⟩] false 1 0 10)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply42 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : T ≤ L)
    (hr : (1=1 ∧ q^(min α β) ∣ b-a) ∨ (1=2 ∧ q^(min α β) ∣ a+b+1)) :
    group42 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=false) ht (lo:=false) hl f42
    [⟨0,4,0⟩,⟨1,3,0⟩,⟨2,1,0⟩,⟨3,0,0⟩,⟨0,0,1⟩] [⟨0,4,0⟩,⟨2,1,0⟩,⟨0,0,1⟩] [⟨0,2,0⟩,⟨1,2,1⟩,⟨2,1,0⟩]
    1 0 10 5 4 (by decide +kernel)

private def f43 : List Term := [⟨0,0,0,-109⟩,⟨0,0,1,351⟩,⟨0,0,2,-513⟩,⟨1,0,0,269⟩,⟨1,0,1,815⟩,⟨1,0,2,-403⟩,⟨0,1,0,-158⟩,⟨0,1,1,24⟩,⟨0,1,2,-382⟩,⟨2,0,0,147⟩,⟨2,0,1,-77⟩,⟨2,0,2,-259⟩,⟨1,1,0,-100⟩,⟨1,1,1,92⟩,⟨1,1,2,-858⟩]

abbrev group43 (u : Exp) : Prop :=
  options u (rows [⟨0,4,0⟩,⟨1,2,0⟩,⟨0,0,1⟩] [⟨1,1,0⟩] false 2 0 13)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply43 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : T ≤ L)
    (hr : (1=1 ∧ q^(min α β) ∣ b-a) ∨ (1=2 ∧ q^(min α β) ∣ a+b+1)) :
    group43 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=false) ht (lo:=false) hl f43
    [⟨0,4,0⟩,⟨1,2,0⟩,⟨2,1,0⟩,⟨3,0,0⟩,⟨0,0,1⟩] [⟨0,4,0⟩,⟨1,2,0⟩,⟨0,0,1⟩] [⟨1,1,0⟩]
    2 0 13 6 5 (by decide +kernel)

private def f44 : List Term := [⟨0,0,2,-2⟩,⟨0,0,1,-2220⟩,⟨0,0,0,4072⟩,⟨1,0,2,84⟩,⟨1,0,1,-28⟩,⟨0,1,2,300⟩,⟨1,0,0,3004⟩,⟨0,1,1,-5236⟩,⟨0,1,0,76⟩,⟨2,0,2,313⟩,⟨2,0,1,-160⟩,⟨1,1,2,-1336⟩,⟨2,0,0,963⟩,⟨1,1,1,-3520⟩,⟨0,2,2,2062⟩,⟨1,1,0,720⟩,⟨0,2,1,449⟩]

abbrev group44 (u : Exp) : Prop :=
  options u (rows [⟨0,4,0⟩,⟨2,1,0⟩,⟨0,0,1⟩] [⟨0,2,1⟩,⟨1,1,0⟩] false 2 0 15)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply44 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : T ≤ L)
    (hr : (1=1 ∧ q^(min α β) ∣ b-a) ∨ (1=2 ∧ q^(min α β) ∣ a+b+1)) :
    group44 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=false) ht (lo:=false) hl f44
    [⟨0,4,0⟩,⟨1,3,0⟩,⟨2,1,0⟩,⟨3,0,0⟩,⟨0,0,1⟩] [⟨0,4,0⟩,⟨2,1,0⟩,⟨0,0,1⟩] [⟨0,2,1⟩,⟨1,1,0⟩]
    2 0 15 6 5 (by decide +kernel)

private def f45 : List Term := [⟨0,0,1,-5⟩,⟨0,0,0,-30⟩,⟨1,0,1,-39⟩,⟨0,1,1,24⟩,⟨1,0,0,3⟩,⟨0,1,0,-18⟩,⟨2,0,1,-21⟩,⟨1,1,1,-30⟩,⟨0,2,1,21⟩,⟨2,0,0,48⟩,⟨1,1,0,-80⟩,⟨0,2,0,27⟩,⟨3,0,1,-35⟩]

abbrev group45 (u : Exp) : Prop :=
  options u (rows [⟨0,3,0⟩,⟨0,0,1⟩] [⟨0,2,0⟩,⟨3,0,1⟩] false 1 0 9)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply45 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : T ≤ L)
    (hr : (1=1 ∧ q^(min α β) ∣ b-a) ∨ (1=2 ∧ q^(min α β) ∣ a+b+1)) :
    group45 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=false) ht (lo:=false) hl f45
    [⟨0,3,0⟩,⟨1,2,0⟩,⟨2,1,0⟩,⟨3,0,0⟩,⟨0,0,1⟩] [⟨0,3,0⟩,⟨0,0,1⟩] [⟨0,2,0⟩,⟨3,0,1⟩]
    1 0 9 4 4 (by decide +kernel)

private def f46 : List Term := [⟨0,0,1,177⟩,⟨0,0,0,-40⟩,⟨1,0,2,-4⟩,⟨0,1,2,20⟩,⟨1,0,1,163⟩,⟨0,1,1,-20⟩,⟨1,0,0,-55⟩,⟨0,1,0,-2⟩,⟨2,0,2,-4⟩,⟨1,1,2,20⟩,⟨0,2,2,49⟩,⟨2,0,1,79⟩,⟨0,2,1,2⟩,⟨2,0,0,-24⟩,⟨1,1,0,-4⟩,⟨3,0,2,-4⟩,⟨2,1,2,20⟩,⟨1,2,2,133⟩,⟨0,3,2,-20⟩,⟨3,0,1,35⟩,⟨2,1,1,-20⟩,⟨1,2,1,-29⟩,⟨0,3,1,2⟩,⟨3,0,0,-13⟩,⟨2,1,0,-2⟩]

abbrev group46 (u : Exp) : Prop :=
  options u (rows [⟨1,5,0⟩,⟨2,2,0⟩,⟨3,0,0⟩,⟨0,0,1⟩] [⟨0,3,1⟩,⟨2,1,0⟩] false 2 0 10)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply46 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : T ≤ L)
    (hr : (1=1 ∧ q^(min α β) ∣ b-a) ∨ (1=2 ∧ q^(min α β) ∣ a+b+1)) :
    group46 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=false) ht (lo:=false) hl f46
    [⟨1,5,0⟩,⟨2,2,0⟩,⟨3,0,0⟩,⟨0,0,1⟩] [⟨1,5,0⟩,⟨2,2,0⟩,⟨3,0,0⟩,⟨0,0,1⟩] [⟨0,3,1⟩,⟨2,1,0⟩]
    2 0 10 7 5 (by decide +kernel)

structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩
  v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩
  v4 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨2,2,0,0,0,0,1,0⟩
  v5 : cmp u ⟨2,2,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩
  v11 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩
  v12 : cmp u ⟨0,0,0,0,0,0,1,0⟩ ⟨0,0,0,0,0,1,0,0⟩
  v15 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,2⟩
  c1 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩ ∨
    cmp u ⟨0,0,13,0,0,0,0,0⟩ ⟨16,0,0,0,0,6,0,48⟩
  c2 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩ ∨
    cmp u ⟨0,0,2,0,1,0,0,0⟩ ⟨6,0,0,0,0,2,0,11⟩
  c37 : group37 u
  c38 : group38 u
  c39 : group39 u
  c40 : group40 u
  c41 : group41 u
  c42 : group42 u
  c43 : group43 u
  c44 : group44 u
  c45 : group45 u
  c46 : group46 u

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma step0 {u : Exp} (f : Facts u)
    (t0 : cmp u ⟨6,0,0,0,0,2,0,11⟩ ⟨0,0,2,0,1,0,0,0⟩)
    (t1 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (t2 : cmp u ⟨0,0,1,2,0,0,0,0⟩ ⟨1,1,0,0,0,2,0,13⟩)
    (t3 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,0,0,0,0,0,1,1⟩)
    (t4 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨4,0,0,0,0,1,0,5⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨2,2,0,0,2,5,0,210⟩ := by
  by_cases t5 : cmp u ⟨0,0,2,1,0,0,0,0⟩ ⟨1,1,0,0,0,2,0,15⟩
  · by_cases t6 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,1,0,0,0,1,0,5⟩
    · rcases f.c42 with t7|t7|t7|t7|t7|t7|t7|t7|t7
      · exact e7 f.hu 15 13 f.v5 19 t1 13 t3 7 t4 17 t5 37 t6 2 t7 rfl
      · exact e7 f.hu 6 6 f.v5 8 t1 5 t3 3 t4 8 t5 16 t6 1 t7 rfl
      · exact e7 f.hu 3 3 f.v5 5 t1 3 t3 1 t4 5 t5 8 t6 1 t7 rfl
      · exact e7 f.hu 9 9 f.v5 11 t1 9 t3 5 t4 9 t5 25 t6 2 t7 rfl
      · exact e7 f.hu 3 4 f.v5 4 t1 3 t3 2 t4 4 t5 10 t6 1 t7 rfl
      · exact e6 f.hu 0 1 f.v5 1 t1 1 t3 1 t5 2 t6 1 t7 rfl
      · exact e7 f.hu 7 7 f.v5 10 t1 7 t3 4 t4 7 t5 21 t6 1 t7 rfl
      · exact e7 f.hu 13 13 f.v5 17 t1 11 t3 7 t4 13 t5 37 t6 2 t7 rfl
      · exact e7 f.hu 7 7 f.v5 11 t1 7 t3 3 t4 7 t5 21 t6 2 t7 rfl
    have n6 := t6
    by_cases t7 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨2,0,0,0,0,0,1,5⟩
    · rcases f.c42 with t8|t8|t8|t8|t8|t8|t8|t8|t8
      · exact e5 f.hu 0 1 f.v5 1 t1 2 t5 1 t7 1 t8 rfl
      · exact e6 f.hu 5 8 f.v5 5 f.v15 4 t1 15 t5 5 t7 3 t8 rfl
      · exact e5 f.hu 0 1 f.v5 1 f.v15 1 t1 2 t5 1 t8 rfl
      · exact e6 f.hu 2 5 f.v5 2 f.v15 1 t1 6 t5 5 t7 3 t8 rfl
      · exact e5 f.hu 1 4 f.v5 3 f.v15 5 t5 2 t7 2 t8 rfl
      · exact e7 f.hu 3 5 f.v5 6 f.v15 1 t0 2 t1 10 t5 5 t7 2 t8 rfl
      · exact e6 f.hu 0 2 f.v5 1 f.v15 1 t1 2 t5 2 t7 1 t8 rfl
      · exact e6 f.hu 5 11 f.v5 11 f.v15 4 t1 15 t5 8 t7 3 t8 rfl
      · exact e6 f.hu 0 2 f.v5 3 f.v15 1 t1 2 t5 1 t7 1 t8 rfl
    have n7 := t7
    rcases f.c39 with t8|t8
    · exact (n6 t8).elim
    · exact (n7 t8).elim
  have n5 := t5
  by_cases t6 : cmp u ⟨0,0,0,4,0,0,0,0⟩ ⟨1,1,0,0,0,2,0,15⟩
  · by_cases t7 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨2,1,0,0,0,2,0,10⟩
    · rcases f.c37 with t8|t8|t8|t8
      · exact e6 f.hu 59 19 f.v5 9 t0 92 t1 104 t6 54 t7 2 t8 rfl
      · exact e6 f.hu 13 5 f.v5 2 t0 21 t1 24 t6 13 t7 1 t8 rfl
      · exact e6 f.hu 47 15 f.v5 7 t0 74 t1 84 t6 42 t7 2 t8 rfl
      · exact e6 f.hu 7 3 f.v5 1 t0 12 t1 14 t6 7 t7 1 t8 rfl
    have n7 := t7
    rcases f.c46 with t8|t8|t8|t8|t8|t8|t8|t8
    · exact e6 f.hu 5 4 f.v5 8 t1 5 t2 3 t4 3 t6 4 t8 rfl
    · exact e4 f.hu 1 1 f.v0 4 t1 1 t6 2 t8 rfl
    · exact e5 f.hu 15 23 f.v5 9 t1 15 t4 18 t6 20 t8 rfl
    · exact e5 f.hu 7 5 f.v0 4 f.v5 12 t1 9 t6 10 t8 rfl
    · exact e5 f.hu 23 27 f.v5 21 t1 15 t4 42 t6 20 t8 rfl
    · exact (n7 t8).elim
    · exact e5 f.hu 23 27 f.v5 41 t1 15 t4 42 t6 20 t8 rfl
    · exact (n7 (e2 f.hu 0 1 t1 1 t8 rfl)).elim
  have n6 := t6
  by_cases t7 : cmp u ⟨0,0,2,1,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,15⟩
  · rcases f.c45 with t8|t8|t8|t8
    · exact e7 f.hu 4 10 f.v5 1 f.v15 3 t2 3 t3 6 t4 7 t7 6 t8 rfl
    · exact e6 f.hu 6 14 f.v5 11 f.v15 9 t2 6 t4 11 t7 3 t8 rfl
    · exact e7 f.hu 7 19 f.v5 19 f.v15 9 t2 9 t3 9 t4 10 t7 3 t8 rfl
    · exact e7 f.hu 24 56 f.v5 59 f.v15 33 t2 15 t3 24 t4 35 t7 6 t8 rfl
  have n7 := t7
  by_cases t8 : cmp u ⟨0,0,0,4,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,15⟩
  · rcases f.c46 with t9|t9|t9|t9|t9|t9|t9|t9
    · exact e6 f.hu 5 5 f.v5 7 t1 10 t2 3 t4 3 t8 2 t9 rfl
    · exact e6 f.hu 5 3 f.v5 9 t1 10 t2 1 t4 3 t8 2 t9 rfl
    · exact e6 f.hu 3 5 f.v5 3 t1 6 t2 3 t4 3 t8 2 t9 rfl
    · exact e6 f.hu 3 3 f.v5 5 t1 6 t2 1 t4 3 t8 2 t9 rfl
    · exact e7 f.hu 3 6 f.v5 1 f.v12 2 t1 4 t2 4 t4 5 t8 2 t9 rfl
    · exact e7 f.hu 3 4 f.v5 1 f.v12 4 t1 4 t2 2 t4 5 t8 2 t9 rfl
    · exact e7 f.hu 3 6 f.v5 1 f.v12 4 t1 4 t2 4 t4 5 t8 2 t9 rfl
    · exact e7 f.hu 3 4 f.v5 1 f.v12 6 t1 4 t2 2 t4 5 t8 2 t9 rfl
  have n8 := t8
  rcases f.c44 with t9|t9|t9|t9|t9|t9
  · exact (n8 t9).elim
  · exact (n6 t9).elim
  · exact (n7 t9).elim
  · exact (n5 t9).elim
  · exact e5 f.hu 2 13 f.v5 3 f.v11 18 f.v15 8 t4 7 t9 rfl
  · exact e7 f.hu 1 5 f.v5 9 f.v15 2 t0 2 t1 5 t3 4 t4 5 t9 rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma step1 {u : Exp} (f : Facts u)
    (t0 : cmp u ⟨0,0,2,0,1,0,0,0⟩ ⟨6,0,0,0,0,2,0,11⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨2,2,0,0,2,5,0,210⟩ := by
  by_cases t1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,1,2⟩
  · by_cases t2 : cmp u ⟨0,0,1,2,0,0,0,0⟩ ⟨1,1,0,0,0,2,0,13⟩
    · by_cases t3 : cmp u ⟨0,0,2,1,0,0,0,0⟩ ⟨2,1,0,0,0,1,0,10⟩
      · by_cases t4 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,0,0,0,0,0,1,1⟩
        · by_cases t5 : cmp u ⟨0,0,2,1,0,0,0,0⟩ ⟨1,1,0,0,0,2,0,15⟩
          · rcases f.c39 with t6|t6
            · exact e7 f.hu 0 2 f.v5 1 f.v15 1 t1 2 t3 1 t4 1 t5 1 t6 rfl
            · exact e6 f.hu 0 2 f.v5 2 f.v15 1 t1 1 t3 2 t5 1 t6 rfl
          have n5 := t5
          rcases f.c44 with t6|t6|t6|t6|t6|t6
          · exact e5 f.hu 1 4 f.v0 5 f.v5 1 t0 6 t3 2 t6 rfl
          · exact e5 f.hu 0 1 f.v0 2 f.v5 1 t1 3 t3 1 t6 rfl
          · exact e6 f.hu 1 4 f.v5 3 f.v11 1 t2 5 t3 1 t4 3 t6 rfl
          · exact (n5 t6).elim
          · exact e6 f.hu 0 2 f.v0 3 f.v5 1 f.v11 4 t3 2 t4 1 t6 rfl
          · exact e7 f.hu 0 1 f.v0 3 f.v5 2 f.v15 1 t1 3 t3 2 t4 1 t6 rfl
        have n4 := t4
        rcases f.c38 with t5|t5
        · exact e6 f.hu 0 3 f.v5 4 f.v15 1 t0 3 t1 1 t3 2 t5 rfl
        · exact (n4 t5).elim
      have n3 := t3
      by_cases t4 : cmp u ⟨0,0,0,4,0,0,0,0⟩ ⟨2,1,0,0,0,1,0,10⟩
      · by_cases t5 : cmp u ⟨0,0,2,1,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,10⟩
        · rcases f.c44 with t6|t6|t6|t6|t6|t6
          · exact e7 f.hu 24 73 f.v5 23 t0 65 t1 10 t2 24 t4 27 t5 8 t6 rfl
          · exact e7 f.hu 16 49 f.v5 15 t0 49 t1 2 t2 16 t4 19 t5 8 t6 rfl
          · exact e7 f.hu 26 75 f.v5 21 t0 67 t1 14 t2 32 t4 25 t5 8 t6 rfl
          · exact e7 f.hu 18 51 f.v5 13 t0 51 t1 6 t2 24 t4 17 t5 8 t6 rfl
          · exact e7 f.hu 56 169 f.v5 47 t0 161 t1 26 t2 72 t4 59 t5 8 t6 rfl
          · exact e7 f.hu 48 145 f.v5 39 t0 145 t1 18 t2 64 t4 51 t5 8 t6 rfl
        have n5 := t5
        rcases f.c40 with t6|t6|t6|t6
        · exact e6 f.hu 2 10 f.v0 11 f.v5 5 t0 11 t1 4 t4 1 t6 rfl
        · exact e7 f.hu 4 11 f.v0 17 f.v5 7 t0 17 t1 1 t2 6 t4 3 t6 rfl
        · exact (n5 t6).elim
        · exact e7 f.hu 3 8 f.v0 2 f.v1 16 f.v5 5 t0 16 t1 7 t4 3 t6 rfl
      have n4 := t4
      rcases f.c42 with t5|t5|t5|t5|t5|t5|t5|t5|t5
      · exact e7 f.hu 4 2 f.v0 17 f.v5 15 f.v15 7 t0 17 t1 4 t2 3 t5 rfl
      · exact e6 f.hu 1 8 f.v0 8 f.v5 4 t0 5 t1 1 t2 3 t5 rfl
      · exact (n4 t5).elim
      · exact e4 f.hu 1 7 f.v5 10 f.v15 3 t0 4 t5 rfl
      · exact e5 f.hu 1 5 f.v5 2 f.v15 1 t0 4 t2 4 t5 rfl
      · exact (n3 t5).elim
      · exact e5 f.hu 0 5 f.v5 7 f.v15 2 t0 3 t1 1 t5 rfl
      · exact e6 f.hu 1 9 f.v5 10 f.v15 3 t0 6 t1 2 t2 2 t5 rfl
      · exact e5 f.hu 1 11 f.v5 14 f.v15 3 t0 8 t1 4 t5 rfl
    have n2 := t2
    have t2 : cmp u ⟨1,1,0,0,0,2,0,13⟩ ⟨0,0,1,2,0,0,0,0⟩ := le_of_not_ge t2
    rcases f.c43 with t3|t3|t3
    · exact e7 f.hu 1 5 f.v0 8 f.v5 6 f.v15 4 t0 8 t1 2 t2 3 t3 rfl
    · exact (n2 t3).elim
    · exact e6 f.hu 1 13 f.v5 22 f.v15 5 t0 8 t1 4 t2 4 t3 rfl
  have n1 := t1
  by_cases t2 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,0,0,0,0,1,0,2⟩
  · rcases f.c1 with t3|t3
    · exact e6 f.hu 3 28 f.v0 19 f.v1 10 f.v5 3 t0 14 t2 1 t3 rfl
    · exact e6 f.hu 7 54 f.v0 37 f.v1 19 f.v5 3 t0 28 t2 1 t3 rfl
  have n2 := t2
  by_cases t3 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,1,0,0,0,0,1,2⟩
  · rcases f.c1 with t4|t4
    · exact e6 f.hu 3 28 f.v0 5 f.v1 17 f.v5 10 t0 14 t3 1 t4 rfl
    · exact e6 f.hu 7 54 f.v0 9 f.v1 33 f.v5 17 t0 28 t3 1 t4 rfl
  have n3 := t3
  rcases f.c37 with t4|t4|t4|t4
  · exact (n2 t4).elim
  · exact (n3 t4).elim
  · exact e5 f.hu 1 4 f.v1 5 f.v5 14 f.v15 1 t0 8 t4 rfl
  · exact (n1 t4).elim

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma step2 {u : Exp} (f : Facts u)
    (n0 : ¬ cmp u ⟨0,0,2,0,1,0,0,0⟩ ⟨6,0,0,0,0,2,0,11⟩)
    (t0 : cmp u ⟨6,0,0,0,0,2,0,11⟩ ⟨0,0,2,0,1,0,0,0⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨2,2,0,0,2,5,0,210⟩ := by
  by_cases t1 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩
  · by_cases t2 : cmp u ⟨0,0,1,2,0,0,0,0⟩ ⟨1,1,0,0,0,2,0,13⟩
    · by_cases t3 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,0,0,0,0,0,1,1⟩
      · by_cases t4 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨4,0,0,0,0,1,0,5⟩
        · exact step0 f t0 t1 t2 t3 t4
        have n4 := t4
        by_cases t5 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨1,2,0,0,0,0,1,5⟩
        · rcases f.c39 with t6|t6
          · exact e6 f.hu 2 4 f.v1 6 f.v5 5 t2 1 t3 4 t5 5 t6 rfl
          · exact e7 f.hu 1 1 f.v1 4 f.v5 1 f.v11 1 f.v15 5 t2 3 t5 1 t6 rfl
        have n5 := t5
        rcases f.c41 with t6|t6|t6|t6
        · exact (n5 t6).elim
        · exact (n4 t6).elim
        · exact e6 f.hu 3 9 f.v1 15 f.v5 8 f.v15 3 t1 10 t2 10 t6 rfl
        · exact (n4 (e2 f.hu 0 1 t1 1 t6 rfl)).elim
      have n3 := t3
      rcases f.c38 with t4|t4
      · exact e4 f.hu 0 1 f.v1 2 f.v15 2 t1 5 t4 rfl
      · exact (n3 t4).elim
    have n2 := t2
    have t2 : cmp u ⟨1,1,0,0,0,2,0,13⟩ ⟨0,0,1,2,0,0,0,0⟩ := le_of_not_ge t2
    by_cases t3 : cmp u ⟨0,0,0,4,0,0,0,0⟩ ⟨1,1,0,0,0,2,0,13⟩
    · by_cases t4 : cmp u ⟨0,0,2,2,0,0,0,0⟩ ⟨0,3,0,0,0,1,1,10⟩
      · rcases f.c41 with t5|t5|t5|t5
        · exact e6 f.hu 7 5 f.v1 9 f.v5 1 f.v12 7 t1 14 t3 10 t5 rfl
        · exact e5 f.hu 15 23 f.v5 9 t1 18 t3 20 t4 15 t5 rfl
        · exact e6 f.hu 7 5 f.v1 9 f.v5 1 f.v12 17 t1 14 t3 10 t5 rfl
        · exact e5 f.hu 15 23 f.v5 24 t1 18 t3 20 t4 15 t5 rfl
      have n4 := t4
      have t4 : cmp u ⟨0,3,0,0,0,1,1,10⟩ ⟨0,0,2,2,0,0,0,0⟩ := le_of_not_ge t4
      by_cases t5 : cmp u ⟨0,0,1,5,0,0,0,0⟩ ⟨0,3,0,0,0,1,1,10⟩
      · rcases f.c41 with t6|t6|t6|t6
        · exact e6 f.hu 10 8 f.v4 12 f.v12 30 t1 29 t4 27 t5 6 t6 rfl
        · exact e6 f.hu 4 1 f.v5 3 f.v12 9 t1 5 t4 9 t5 3 t6 rfl
        · exact e6 f.hu 10 8 f.v4 12 f.v12 36 t1 29 t4 27 t5 6 t6 rfl
        · exact e6 f.hu 4 1 f.v5 3 f.v12 12 t1 5 t4 9 t5 3 t6 rfl
      have n5 := t5
      rcases f.c46 with t6|t6|t6|t6|t6|t6|t6|t6
      · exact (n5 t6).elim
      · exact e4 f.hu 1 1 f.v0 4 t1 1 t3 2 t6 rfl
      · exact (n4 t6).elim
      · exact e5 f.hu 7 5 f.v0 4 f.v5 12 t1 9 t3 10 t6 rfl
      · exact (n4 (e3 f.hu 0 1 t2 1 t3 1 t6 rfl)).elim
      · exact e6 f.hu 5 2 f.v5 1 t0 9 t1 1 t2 11 t3 6 t6 rfl
      · exact (n4 (e4 f.hu 0 1 t1 1 t2 1 t3 1 t6 rfl)).elim
      · exact e6 f.hu 5 2 f.v5 1 t0 15 t1 1 t2 11 t3 6 t6 rfl
    have n3 := t3
    rcases f.c43 with t4|t4|t4
    · exact (n3 t4).elim
    · exact (n2 t4).elim
    · exact (n2 (e3 f.hu 0 2 f.v11 1 t1 1 t4 rfl)).elim
  have n1 := t1
  rcases f.c2 with t2|t2
  · exact (n1 t2).elim
  · exact (n0 t2).elim

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma conclude {u : Exp} (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨2,2,0,0,2,5,0,210⟩ := by
  by_cases t0 : cmp u ⟨0,0,2,0,1,0,0,0⟩ ⟨6,0,0,0,0,2,0,11⟩
  · exact step1 f t0
  have n0 := t0
  have t0 : cmp u ⟨6,0,0,0,0,2,0,11⟩ ⟨0,0,2,0,1,0,0,0⟩ := le_of_not_ge t0
  exact step2 f n0 t0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem finish {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : T ≤ L)
    (hr : (1=1 ∧ q^(min α β) ∣ b-a) ∨ (1=2 ∧ q^(min α β) ∣ a+b+1)) : False := by
  have ha := u.largeA
  have hb : 13 ≤ b := ha.trans u.h.hab.le
  apply u.goal
  apply conclude
  refine Facts.mk u.hu ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.h.hab.le
  · simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Nat.le_of_dvd (by unfold row;omega) u.h.hA).trans (row_bound (by omega)).le
  · simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (show q^i ≤ a^2*b^2*T by rw [← u.ds.he];omega)
  · simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.upper
  · simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Nat.pow_le_pow_right u.h.pq.pos hl)
  · simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using ht
  · simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.smallB hl
  · simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (u.squareA.mid ha).1
  · simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (u.squareA.mid ha).2
  · exact supply37 u hl ht hr
  · exact supply38 u hl ht hr
  · exact supply39 u hl ht hr
  · exact supply40 u hl ht hr
  · exact supply41 u hl ht hr
  · exact supply42 u hl ht hr
  · exact supply43 u hl ht hr
  · exact supply44 u hl ht hr
  · exact supply45 u hl ht hr
  · exact supply46 u hl ht hr

end RedBOneOutsideHighValuationAux.Empty.Grid.GridDown00

namespace RedBOneOutsideHighValuationAux.Empty.Grid.GridDown01
open PairBudget Interpolation

private def f37 : List Term := [⟨0,0,0,1⟩,⟨0,0,1,-1⟩]

abbrev group37 (u : Exp) : Prop :=
  options u (rows [⟨0,1,0⟩] [⟨0,0,0⟩] false 1 0 1)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply37 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : T ≤ L)
    (hr : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1)) :
    group37 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=false) ht (lo:=false) hl f37
    [⟨0,1,0⟩,⟨1,0,0⟩,⟨0,0,1⟩] [⟨0,1,0⟩] [⟨0,0,0⟩]
    1 0 1 2 2 (by decide +kernel)

private def f38 : List Term := [⟨0,0,1,-3⟩,⟨0,0,0,-3⟩,⟨0,1,1,-3⟩,⟨1,0,1,-3⟩,⟨0,1,0,-1⟩,⟨0,2,1,-2⟩,⟨1,0,0,-1⟩,⟨2,0,1,-2⟩]

abbrev group38 (u : Exp) : Prop :=
  options u (rows [⟨0,3,0⟩,⟨1,1,0⟩] [⟨0,1,0⟩,⟨0,2,1⟩] false 1 0 5)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply38 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : T ≤ L)
    (hr : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1)) :
    group38 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=false) ht (lo:=false) hl f38
    [⟨0,3,0⟩,⟨1,1,0⟩,⟨3,0,0⟩,⟨0,0,1⟩] [⟨0,3,0⟩,⟨1,1,0⟩] [⟨0,1,0⟩,⟨0,2,1⟩]
    1 0 5 3 3 (by decide +kernel)

private def f39 : List Term := [⟨0,0,1,-1⟩,⟨0,0,0,-5⟩,⟨0,1,1,-6⟩,⟨1,0,1,-5⟩,⟨0,2,2,-1⟩,⟨1,0,0,-5⟩,⟨0,2,1,-1⟩,⟨1,1,1,-4⟩,⟨2,0,1,-3⟩,⟨0,3,2,-2⟩,⟨1,2,2,-3⟩,⟨2,0,0,-3⟩,⟨1,2,1,-3⟩,⟨2,1,1,-2⟩,⟨3,0,1,-1⟩,⟨1,3,2,-4⟩,⟨2,2,2,-4⟩,⟨3,0,0,-1⟩]

abbrev group39 (u : Exp) : Prop :=
  options u (rows [⟨2,2,0⟩,⟨3,0,0⟩,⟨0,1,1⟩] [⟨1,2,1⟩,⟨1,3,2⟩,⟨3,0,0⟩] false 2 0 6)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply39 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : T ≤ L)
    (hr : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1)) :
    group39 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=false) ht (lo:=false) hl f39
    [⟨2,2,0⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨1,0,1⟩,⟨0,0,2⟩] [⟨2,2,0⟩,⟨3,0,0⟩,⟨0,1,1⟩] [⟨1,2,1⟩,⟨1,3,2⟩,⟨3,0,0⟩]
    2 0 6 7 4 (by decide +kernel)

private def f40 : List Term := [⟨0,0,1,1⟩,⟨0,0,0,-5⟩,⟨1,0,1,2⟩,⟨1,0,0,-6⟩,⟨0,1,1,3⟩,⟨0,1,0,1⟩,⟨2,0,1,2⟩,⟨2,0,0,-2⟩,⟨1,1,1,3⟩,⟨1,1,0,1⟩,⟨3,0,1,1⟩,⟨3,0,0,-1⟩,⟨2,1,1,3⟩,⟨2,1,0,1⟩,⟨1,2,1,-4⟩]

abbrev group40 (u : Exp) : Prop :=
  options u (rows [⟨1,3,0⟩,⟨2,1,0⟩,⟨0,0,1⟩] [⟨1,2,1⟩,⟨2,1,0⟩] false 1 0 6)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply40 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : T ≤ L)
    (hr : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1)) :
    group40 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=false) ht (lo:=false) hl f40
    [⟨1,3,0⟩,⟨2,1,0⟩,⟨3,0,0⟩,⟨0,0,1⟩] [⟨1,3,0⟩,⟨2,1,0⟩,⟨0,0,1⟩] [⟨1,2,1⟩,⟨2,1,0⟩]
    1 0 6 5 3 (by decide +kernel)

structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩
  v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩
  v5 : cmp u ⟨2,2,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩
  v15 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,2⟩
  c1 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩ ∨
    cmp u ⟨0,0,13,0,0,0,0,0⟩ ⟨16,0,0,0,0,6,0,48⟩
  c37 : group37 u
  c38 : group38 u
  c39 : group39 u
  c40 : group40 u

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma conclude {u : Exp} (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨2,2,0,0,2,5,0,210⟩ := by
  by_cases t0 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,0,1,0,1⟩
  · by_cases t1 : cmp u ⟨0,0,13,0,0,0,0,0⟩ ⟨16,0,0,0,0,6,0,48⟩
    · by_cases t2 : cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,5⟩
      · rcases f.c40 with t3|t3|t3|t3|t3|t3
        · exact e7 f.hu 12 8 f.v0 26 f.v5 18 f.v15 35 t0 5 t1 20 t2 6 t3 rfl
        · exact e7 f.hu 2 2 f.v0 6 f.v5 2 f.v15 7 t0 1 t1 6 t2 2 t3 rfl
        · exact e6 f.hu 2 6 f.v5 6 f.v15 9 t0 1 t1 4 t2 2 t3 rfl
        · exact e5 f.hu 0 1 f.v1 2 f.v5 3 t0 2 t2 2 t3 rfl
        · exact e7 f.hu 2 2 f.v1 8 f.v5 6 f.v15 9 t0 1 t1 6 t2 2 t3 rfl
        · exact e5 f.hu 0 3 f.v1 4 f.v5 3 t0 4 t2 2 t3 rfl
      have n2 := t2
      by_cases t3 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,5⟩
      · rcases f.c39 with t4|t4|t4|t4|t4|t4|t4|t4|t4
        · exact e6 f.hu 28 70 f.v0 58 f.v5 51 t0 15 t1 48 t3 4 t4 rfl
        · exact e6 f.hu 3 9 f.v0 8 f.v5 8 t0 2 t1 6 t3 1 t4 rfl
        · exact e6 f.hu 2 10 f.v0 6 f.v5 1 t0 1 t1 4 t3 4 t4 rfl
        · exact e6 f.hu 36 86 f.v0 74 f.v5 67 t0 19 t1 64 t3 4 t4 rfl
        · exact e6 f.hu 5 13 f.v0 12 f.v5 12 t0 3 t1 10 t3 1 t4 rfl
        · exact e6 f.hu 10 26 f.v0 22 f.v5 17 t0 5 t1 20 t3 4 t4 rfl
        · exact e6 f.hu 38 98 f.v0 82 f.v5 65 t0 21 t1 68 t3 4 t4 rfl
        · exact e6 f.hu 12 32 f.v0 28 f.v5 23 t0 7 t1 22 t3 2 t4 rfl
        · exact e6 f.hu 12 38 f.v0 30 f.v5 15 t0 7 t1 24 t3 4 t4 rfl
      have n3 := t3
      rcases f.c38 with t4|t4|t4|t4
      · exact e6 f.hu 1 6 f.v0 1 f.v1 4 f.v5 2 f.v15 1 t1 4 t4 rfl
      · exact (n3 t4).elim
      · exact e5 f.hu 0 3 f.v1 2 f.v5 2 f.v15 1 t0 4 t4 rfl
      · exact (n2 t4).elim
    have n1 := t1
    rcases f.c1 with t2|t2
    · exact e4 f.hu 0 1 f.v1 2 f.v15 5 t0 2 t2 rfl
    · exact (n1 t2).elim
  have n0 := t0
  have t1 := f.c37
  · exact (n0 t1).elim

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem finish {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : T ≤ L)
    (hr : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1)) : False := by
  have ha := u.largeA
  have hb : 13 ≤ b := ha.trans u.h.hab.le
  apply u.goal
  apply conclude
  refine Facts.mk u.hu ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.h.hab.le
  · simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Nat.le_of_dvd (by unfold row;omega) u.h.hA).trans (row_bound (by omega)).le
  · simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.upper
  · simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.smallB hl
  · simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (u.squareA.mid ha).1
  · exact supply37 u hl ht hr
  · exact supply38 u hl ht hr
  · exact supply39 u hl ht hr
  · exact supply40 u hl ht hr

end RedBOneOutsideHighValuationAux.Empty.Grid.GridDown01

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Empty.Grid

variable {a b q α β i T L m k : ℕ}

lemma Square.interval (d : Square b q β i L) (hk : 2 ≤ k) :
    q^i ≤ (q^β)^k ∨ (q^β)^(k+1) ≤ q^i ∨
    q^i*(q^β)^k ≤ b^(4*k-2)*L^2*2^(5*k+5) := by
  rcases le_total (q^i) ((q^β)^k) with h|h
  · exact .inl h
  rcases le_total ((q^β)^(k+1)) (q^i) with h'|h'
  · exact .inr (.inl h')
  exact .inr (.inr (d.shift hk h' h))

lemma interpB (ds : Interpolation.Setup a b q α β i T L m 2) (hb : 13 ≤ b) (ht : L ≤ T) :
    AtCC.Interp b (a^m*T) (q^i) (q^β) L :=
  ⟨hb,ds.hb3,dvd_mul_of_dvd_right ds.ht3 _,ds.hl3,ds.hB,
    ds.he.trans (by ring),pow_pos ds.pq.pos _,ht.trans (Nat.le_mul_of_pos_left _ (pow_pos ds.pa.pos _))⟩

lemma fourth (d : Square b q β i L) (hb : 13 ≤ b)
    {N : ℕ} (u : AtCC.Interp b N (q^i) (q^β) L) (h4 : i ≤ 4*β) :
    (q^β)^3 ≤ b^5*L*2^8 := by
  rcases le_total (3*β) i with h|h
  · exact (u.third d.pq.pos h h4).v15
  have h2 := (Nat.le_of_dvd (by unfold row;omega) d.hB).trans (row_bound (by omega)).le
  rcases le_total b L with hbl|hbl
  · linarith only [Nat.pow_le_pow_left h2 3,Nat.mul_le_mul_left (b^5) hbl,Nat.zero_le (b^6)]
  rcases (d.mid hb).1 with ht|ht
  · have he' : q^i ≤ b^4*L*2^4 := d.reverse_of (k:=3) (by decide) (by decide) h
    have hh := Nat.le_mul_of_pos_right (b^4) (show 0<b by omega)
    linarith only [ht,he',Nat.mul_le_mul_right L hh,Nat.zero_le (b^4*L)]
  apply le_of_not_gt
  intro hgt
  have h13 := Nat.pow_lt_pow_left hgt (by decide : 13 ≠ 0)
  have hk : (2:ℕ)^144*L^5 ≤ 2^104*b^17 := by
    have h0 := Nat.pow_le_pow_left hb 12
    linarith only [Nat.mul_le_mul_right (b^5) h0,
      Nat.pow_le_pow_left hbl 5,Nat.zero_le (b^5)]
  linarith only [h13,Nat.pow_le_pow_left ht 3,Nat.mul_le_mul_left (b^48*L^13) hk]



variable {R I M K E C N : ℕ}

set_option maxHeartbeats 1500000 in
lemma size_two (hi : 0 < I) (hb : 13 ≤ b) (hI : I=K*R^2)
    (hB : row b=R*M) (hn : b^2*N=K*(1+2*b)+L*M^2)
    (hc : K*b^2*C ≤ 16*(K+L*M^2)^2) :
    (b*R^2*N ≤ 4*I ∨ R^2*N ≤ 4*L*b^2) ∧
    (b^2*R^2*C ≤ 256*I ∨ I*R^2*C ≤ 256*L^2*b^6) := by
  have hu : 3*(R*M) ≤ 4*b^2 := by
    rw [← hB]
    unfold row
    nlinarith
  have hm : R^2*M^2 ≤ 2*b^4 := by
    linarith only [Nat.pow_le_pow_left hu 2,Nat.zero_le (b^4)]
  have hp : 0<b := by omega
  have h2 : I*R^2*b^2*C ≤ 16*(I+2*L*b^4)^2 := by
    calc
      _ ≤ 16*(K*R^2+L*(R^2*M^2))^2 := by
        rw [hI]
        linarith only [Nat.mul_le_mul_left (R^4) hc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.add_le_add hI.ge (by linarith only [Nat.mul_le_mul_left L hm])) 2)
  constructor
  · have h3 : 8*(R*M)^2 ≤ 10*b^4 := by
      have ht : 10*(R*M) ≤ 11*b^2 := by rw [← hB];unfold row;nlinarith
      linarith only [Nat.pow_le_pow_left ht 2,Nat.zero_le (b^4)]
    have h4 : 8*(b^2*R^2*N) ≤ 18*I*b+10*L*b^4 := by
      rw [hI]
      linarith only [congrArg (fun t => t*R^2) hn,Nat.mul_le_mul_left L h3,
        Nat.mul_le_mul_left (K*R^2) hb,Nat.zero_le (K*R^2)]
    rcases le_total (L*b^4) (I*b) with ht|ht
    · left
      apply Nat.le_of_mul_le_mul_left _ hp
      linarith only [h4,ht,Nat.zero_le (I*b)]
    right
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hp 2)
    linarith only [h4,ht,Nat.zero_le (L*b^4)]
  rcases le_total (2*L*b^4) I with h|h
  · left
    apply Nat.le_of_mul_le_mul_left _ hi
    linarith only [h2,Nat.pow_le_pow_left (Nat.add_le_add_left h I) 2,Nat.zero_le (I^2)]
  right
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hp 2)
  linarith only [h2,Nat.pow_le_pow_left (Nat.add_le_add_right h (2*L*b^4)) 2]


def DigitOne (b R I L : ℕ) :=
  b^6*R^3 ≤ I^2*2^22 ∨ R^3*I^2 ≤ b^10*L^4*2^22 ∨
    b^4*R^3 ≤ I^2*2^10 ∨ R^3 ≤ b^2*L^2*2^10

def DigitTwo (b R I L : ℕ) :=
  b^10*R^4 ≤ I^3*2^42 ∨ R^4*I^3 ≤ b^14*L^6*2^42 ∨
    b^4*R^3 ≤ I^2*2^10 ∨ R^3 ≤ b^2*L^2*2^10 ∨
    b^6*R^4 ≤ I^3*2^20 ∨ R^4*I ≤ b^6*L^4*2^20

set_option maxHeartbeats 1900000 in
lemma digits_cost (hb : 0 < b) (hI : 0<I) (he : I*E=R^3) (hm : b^2 ≤ R*M)
    (hn : b*R^2*N ≤ 4*I ∨ R^2*N ≤ 4*L*b^2)
    (hc : b^2*R^2*C ≤ 256*I ∨ I*R^2*C ≤ 256*L^2*b^6)
    (h1 : M ≤ 43*(max C N)^2)
    (h2 : M ≤ 43*N^2 ∨ M^2 ≤ 2^17*C^3 ∨ M ≤ 3904*E*N^4) :
    DigitOne b R I L ∧ DigitTwo b R I L := by
  have hw (h : M ≤ 43*N^2) : b^4*R^3 ≤ I^2*2^10 ∨ R^3 ≤ b^2*L^2*2^10 := by
    have ht := hm.trans (Nat.mul_le_mul_left _ h)
    rcases hn with hl|hl
    · left
      linarith only [Nat.mul_le_mul_left (b^2*R^3) ht,Nat.pow_le_pow_left hl 2,Nat.zero_le (I^2)]
    right
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hb 2)
    linarith only [Nat.mul_le_mul_left (R^3) ht,Nat.pow_le_pow_left hl 2,Nat.zero_le (L^2*b^4)]
  constructor
  · rcases le_total C N with h|h
    · rw [max_eq_right h] at h1
      exact .inr (.inr (hw h1))
    rw [max_eq_left h] at h1
    have ht := hm.trans (Nat.mul_le_mul_left _ h1)
    rcases hc with hl|hl
    · left
      linarith only [Nat.mul_le_mul_left (b^4*R^3) ht,Nat.pow_le_pow_left hl 2,Nat.zero_le (I^2)]
    refine .inr (.inl ?_)
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hb 2)
    linarith only [Nat.mul_le_mul_left (R^3*I^2) ht,Nat.pow_le_pow_left hl 2,Nat.zero_le (L^4*b^12)]
  rcases h2 with h|h|h
  · exact .inr (.inr ((hw h).imp_right Or.inl))
  · have ht : (b^2)^2 ≤ R^2*(2^17*C^3) := (Nat.pow_le_pow_left hm 2).trans (by
      rw [mul_pow]
      exact Nat.mul_le_mul_left (R^2) h)
    rcases hc with hl|hl
    · left
      linarith only [Nat.mul_le_mul_left (b^6*R^4) ht,Nat.pow_le_pow_left hl 3,Nat.zero_le (I^3)]
    refine .inr (.inl ?_)
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hb 4)
    linarith only [Nat.mul_le_mul_left (R^4*I^3) ht,Nat.pow_le_pow_left hl 3,Nat.zero_le (L^6*b^18)]
  have ht : b^2*I ≤ 3904*R^4*N^4 := by
    linarith only [Nat.mul_le_mul_right I (hm.trans (Nat.mul_le_mul_left _ h)),
      congrArg (fun t => t*R*N^4) he]
  refine .inr (.inr (.inr (.inr ?_)))
  rcases hn with hl|hl
  · left
    apply Nat.le_of_mul_le_mul_left _ hI
    linarith only [Nat.mul_le_mul_left (b^4*R^4) ht,Nat.pow_le_pow_left hl 4,Nat.zero_le (I^4)]
  right
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hb 2)
  linarith only [Nat.mul_le_mul_left (R^4) ht,Nat.pow_le_pow_left hl 4,Nat.zero_le (L^4*b^8)]

lemma Square.digits (d : Square b q β i L) (pb : b.Prime) (hb : 13 ≤ b)
    (h2 : 2*β ≤ i) (h3 : i ≤ 3*β) :
    DigitOne b (q^β) (q^i) L ∧ DigitTwo b (q^β) (q^i) L := by
  let K := q^(i-2*β)
  let E := q^(3*β-i)
  have hK : 0 < K := pow_pos d.pq.pos _
  have hI : q^i=K*(q^β)^2 := by
    unfold K
    rw [← pow_mul,← pow_add,show i-2*β+β*2=i by omega]
  have hE : q^β = K*E := by
    unfold K E
    rw [← pow_add,show i-2*β+(3*β-i)=β by omega]
  obtain ⟨M,hm⟩ := d.hB
  have hd := d.hd
  rw [hI,hE] at hd
  obtain ⟨N,C,_,_,hn,hc,hp,hr⟩ := Two.estimate (E:=E) pb hK (hm.trans (by rw [hE])) hd
  have hi := pow_pos d.pq.pos i
  obtain ⟨hN,hC⟩ := size_two hi hb hI hm hn hc
  exact digits_cost pb.pos hi (by rw [hI,hE];ring) ((show b^2 ≤ row b by unfold row;omega).trans_eq hm)
    hN hC hp hr

end Empty.Grid

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Empty.Grid
open PairBudget Interpolation

variable {a b q α β i T L m n k r z d K : ℕ} {right : Bool}

def before (K : ℕ) (x y w : Index) : Bool :=
  let h := x.h+y.h
  let p := x.u+y.u
  let v := x.v+y.v
  decide (v+K*h ≤ 2*(w.v+K*w.h) ∧ p+v+K*h ≤ 2*(w.u+w.v+K*w.h) ∧
    v+(K+1)*h ≤ 2*(w.v+(K+1)*w.h) ∧ p+v+(K+1)*h ≤ 2*(w.u+w.v+(K+1)*w.h))

def after (k : ℕ) (x y w : Index) : Bool :=
  decide (2*(w.u+w.v) ≤ x.u+y.u+(x.v+y.v) ∧ 2*w.v ≤ x.v+y.v ∧
    2*w.h ≤ x.h+y.h ∧ x.h ≤ k ∧ y.h ≤ k)

def span (f : Index → Index → Index → Bool) (O : List Index) (w : Index) : Bool :=
  O.any fun x => O.any fun y => f x y w

def wt (α β i : ℕ) (t : Index) := α*t.u+β*t.v+i*t.h
def top (a b T L k : ℕ) (t : Index) := a^t.u*b^t.v*T^t.h*L^(k-t.h)

set_option maxHeartbeats 1500000 in
lemma before_ok (hl : α ≤ β) (hb : K*β ≤ i) (he : i ≤ (K+1)*β)
    {x y w : Index} (h : before K x y w = true) :
    wt α β i x + wt α β i y ≤ 2 * wt α β i w := by
  obtain ⟨h0,h1,h2,h3⟩ := of_decide_eq_true h
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hb
  have hj' : j ≤ β := by rw [add_mul,one_mul] at he;omega
  unfold wt
  rw [hj]
  rcases le_total j α with ha|ha
  · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hl
    rw [hv,hu]
    linarith only [Nat.mul_le_mul_left v h0,Nat.mul_le_mul_left u h1,Nat.mul_le_mul_left j h3]
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hj'
  rw [hv,hu]
  linarith only [Nat.mul_le_mul_left v h0,Nat.mul_le_mul_left u h2,Nat.mul_le_mul_left α h3]

lemma after_ok (ds : Setup a b q α β i T L m n) (ht : L≤T)
    {x y w : Index} (h : after k x y w = true) :
    top a b T L k w ^ 2 ≤ top a b T L k x * top a b T L k y := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := of_decide_eq_true h
  have hw := ds.term (2*w.u) (2*w.v) (2*w.h) (x.u+y.u) (x.v+y.v) (x.h+y.h) (2*k) (by omega) h2 h3 (by omega) (.inl ht)
  rw [show 2*k-2*w.h=2*(k-w.h) by omega,
    show 2*k-(x.h+y.h)=(k-x.h)+(k-y.h) by omega] at hw
  simp only [two_mul,pow_add] at hw
  unfold top
  linarith only [hw]

lemma smaller {O : List Index} {w : Index} (hl : α ≤ β) (hb : K*β ≤ i) (he : i ≤ (K+1)*β)
    (h : span (before K) O w=true) :
    ∃ v ∈ O, wt α β i v ≤ wt α β i w := by
  obtain ⟨x,hx,h⟩ := List.any_eq_true.mp h
  obtain ⟨y,hy,h⟩ := List.any_eq_true.mp h
  have := before_ok hl hb he h
  rcases le_total (wt α β i x) (wt α β i y) with hxy|hxy
  · exact ⟨x,hx,by omega⟩
  exact ⟨y,hy,by omega⟩

lemma larger {U : List Index} {w : Index}
    (ds : Setup a b q α β i T L m n) (ht : L≤T)
    (h : span (after k) U w=true) :
    ∃ v ∈ U, top a b T L k w ≤ top a b T L k v := by
  obtain ⟨x,hx,h⟩ := List.any_eq_true.mp h
  obtain ⟨y,hy,h⟩ := List.any_eq_true.mp h
  have := after_ok ds ht h
  rw [sq] at this
  rcases le_total (top a b T L k x) (top a b T L k y) with hxy|hxy
  · refine ⟨y,hy,le_of_not_gt (fun hh => ?_)⟩
    exact (Nat.mul_lt_mul_of_lt_of_lt (hxy.trans_lt hh) hh).not_ge this
  refine ⟨x,hx,le_of_not_gt (fun hh => ?_)⟩
  exact (Nat.mul_lt_mul_of_lt_of_lt hh (hxy.trans_lt hh)).not_ge this

lemma pair_value (o t : Index) :
    PairBudget.cmp (params a b q α β i T L) (pair right k r z o t).1 (pair right k r z o t).2 ↔
    q^(wt α β i o)*(if right then b else a)^r ≤ 2^z*top a b T L k t := by
  cases right <;>
    simp only [PairBudget.cmp,PairBudget.val,params,pair,wt,top,pow_zero,one_mul,mul_one,pow_mul,
      pow_add,Bool.false_eq_true,ite_false,ite_true,mul_comm,mul_assoc,mul_left_comm]

lemma prune (u : Context a b q α β i T L m n right d)
    (hl : α ≤ β) (ht : L ≤ T) (hb : K*β ≤ i) (he : i ≤ (K+1)*β)
    (O U O' U' : List Index) (k r z : ℕ)
    (hc : (O.all (span (before K) O') && U.all (span (after k) U'))=true)
    (ho : options (params a b q α β i T L) (rows O U right k r z)) :
    options (params a b q α β i T L) (rows O' U' right k r z) := by
  obtain ⟨c,hc',hw⟩ := Packed.from_options _ ho
  obtain ⟨o,h1,hh⟩ := List.mem_flatMap.mp hc'
  obtain ⟨t,h2,rfl⟩ := List.mem_map.mp hh
  obtain ⟨h3,h4⟩ := Bool.and_eq_true _ _ |>.mp hc
  obtain ⟨o',ho',hv⟩ := smaller hl hb he (List.all_eq_true.mp h3 o h1)
  obtain ⟨t',ht',hp⟩ := larger u.ds ht (List.all_eq_true.mp h4 t h2)
  apply option_of_mem (t:=pair right k r z o' t')
    (List.mem_flatMap.mpr ⟨o',ho',List.mem_map.mpr ⟨t',ht',rfl⟩⟩)
  rw [pair_value]
  rw [pair_value] at hw
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right u.h.pq.pos hv)).trans
    (hw.trans (Nat.mul_le_mul_left _ hp))

end Empty.Grid

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Supply
variable {s q G : ℕ}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p31 (d : Small s q G) (hp31 : 31 ∈ s.primeFactors) : Allowed s q 31 := by
  have h0 := start s q
  rcases d.row hp31 with ⟨e31,i31,h⟩ | ⟨e31,i31,h⟩
  · by_cases u331 : q=331
    · subst q
      have h1 := h0.step hp31 (by decide) h (m:=3) (by decide) (by decide)
      have hp3 := d.member h1 pr3 (by decide)
      rcases d.row hp3 with ⟨e3,i3,h⟩ | ⟨e3,i3,h⟩
      · have h2 := h1.step hp3 (by decide) h (m:=13) (by decide) (by decide)
        have hp13 := d.member h2 pr13 (by decide)
        rcases d.row hp13 with ⟨e13,i13,h⟩ | ⟨e13,i13,h⟩
        · have h3 := h2.step hp13 (by decide) h (m:=183) (by decide) (by decide)
          have hp61 := d.member h3 pr61 (by decide)
          rcases d.row hp61 with ⟨e61,i61,h⟩ | ⟨e61,i61,h⟩
          · have h4 := h3.step hp61 (by decide) h (m:=3783) (by decide) (by decide)
            exact (d.excess h4 hp3 e3 (by decide)).elim
          · have h4 := h3.step hp61 (by decide) h (m:=14076605) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        · have h3 := h2.step hp13 (by decide) h (m:=30941) (by decide) (by decide)
          have hp30941 := d.member h3 pr30941 (by decide)
          rcases d.row hp30941 with ⟨e30941,i30941,h⟩ | ⟨e30941,i30941,h⟩
          · have h4 := h3.step hp30941 (by decide) h (m:=957376423) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp30941 (by decide) h (m:=0xcb8344450081cfd) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
      · have h2 := h1.step hp3 (by decide) h (m:=121) (by decide) (by decide)
        have hp11 := d.member h2 pr11 (by decide)
        rcases d.row hp11 with ⟨e11,i11,h⟩ | ⟨e11,i11,h⟩
        · have h3 := h2.step hp11 (by decide) h (m:=133) (by decide) (by decide)
          have hp19 := d.member h3 pr19 (by decide)
          rcases d.row hp19 with ⟨e19,i19,h⟩ | ⟨e19,i19,h⟩
          · have h4 := h3.step hp19 (by decide) h (m:=381) (by decide) (by decide)
            have hp127 := d.member h4 pr127 (by decide)
            rcases d.row hp127 with ⟨e127,i127,h⟩ | ⟨e127,i127,h⟩
            · have h5 := h4.step hp127 (by decide) h (m:=16257) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp127 (by decide) h (m:=262209281) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
          · have h4 := h3.step hp19 (by decide) h (m:=137561) (by decide) (by decide)
            have hp911 := d.member h4 pr911 (by decide)
            rcases d.row hp911 with ⟨e911,i911,h⟩ | ⟨e911,i911,h⟩
            · have h5 := h4.step hp911 (by decide) h (m:=830833) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp911 (by decide) h (m:=689525755105) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
        · have h3 := h2.step hp11 (by decide) h (m:=16105) (by decide) (by decide)
          have hp3221 := d.member h3 pr3221 (by decide)
          rcases d.row hp3221 with ⟨e3221,i3221,h⟩ | ⟨e3221,i3221,h⟩
          · have h4 := h3.step hp3221 (by decide) h (m:=10378063) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp3221 (by decide) h (m:=0x61ed0d041aad) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
    have h1 := h0.step hp31 (by decide) h (m:=993) (by decide) (Supply.cop (d.apart pr331 u331) (d.apart pr3 (d.skip (by decide))))
    have hp331 := d.member h1 pr331 (by decide)
    rcases d.row hp331 with ⟨e331,i331,h⟩ | ⟨e331,i331,h⟩
    · by_cases u7 : q=7
      · subst q
        have h2 := h1.step hp331 (by decide) h (m:=15699) (by decide) (by decide)
        have hp5233 := d.member h2 pr5233 (by decide)
        rcases d.row hp5233 with ⟨e5233,i5233,h⟩ | ⟨e5233,i5233,h⟩
        · have h3 := h2.step hp5233 (by decide) h (m:=3912789) (by decide) (by decide)
          have hp42073 := d.member h3 pr42073 (by decide)
          rcases d.row hp42073 with ⟨e42073,i42073,h⟩ | ⟨e42073,i42073,h⟩
          · have h4 := h3.step hp42073 (by decide) h (m:=1770179403) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp42073 (by decide) h (m:=0x2b7c49d9bd6527f5) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        · have h3 := h2.step hp5233 (by decide) h (m:=750042613409381) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
      by_cases u5233 : q=5233
      · subst q
        have h2 := h1.step hp331 (by decide) h (m:=21) (by decide) (by decide)
        have hp7 := d.member h2 pr7 (by decide)
        rcases d.row hp7 with ⟨e7,i7,h⟩ | ⟨e7,i7,h⟩
        · have h3 := h2.step hp7 (by decide) h (m:=57) (by decide) (by decide)
          have hp19 := d.member h3 pr19 (by decide)
          rcases d.row hp19 with ⟨e19,i19,h⟩ | ⟨e19,i19,h⟩
          · have h4 := h3.step hp19 (by decide) h (m:=381) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp19 (by decide) h (m:=137561) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        · have h3 := h2.step hp7 (by decide) h (m:=2801) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
      have h2 := h1.step hp331 (by decide) h (m:=109893) (by decide) (Supply.cop (d.apart pr5233 u5233) (Supply.cop (d.apart pr7 u7) (d.apart pr3 (d.skip (by decide)))))
      have hp5233 := d.member h2 pr5233 (by decide)
      rcases d.row hp5233 with ⟨e5233,i5233,h⟩ | ⟨e5233,i5233,h⟩
      · by_cases u31 : q=31
        · subst q
          have h3 := h2.step hp5233 (by decide) h (m:=883533) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        by_cases u42073 : q=42073
        · subst q
          have h3 := h2.step hp5233 (by decide) h (m:=651) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        have h3 := h2.step hp5233 (by decide) h (m:=27389523) (by decide) (Supply.cop (d.apart pr42073 u42073) (Supply.cop (d.apart pr31 u31) (Supply.cop (d.apart pr7 u7) (d.apart pr3 (d.skip (by decide))))))
        have hp42073 := d.member h3 pr42073 (by decide)
        rcases d.row hp42073 with ⟨e42073,i42073,h⟩ | ⟨e42073,i42073,h⟩
        · exact (d.high h3 hp42073 (by decide) h (by decide)
            (d.no4 h3 (N:=1) (by decide) (by decide) (by decide))).elim
        · exact (d.high h3 hp42073 (by decide) h (by decide)
            (d.no4 h3 (N:=1) (by decide) (by decide) (by decide))).elim
      · exact (d.high h2 hp5233 (by decide) h (by decide)
          (d.no4 h2 (N:=365) (by decide) (by decide) (by decide +kernel))).elim
    · by_cases u63601 : q=63601
      · subst q
        have h2 := h1.step hp331 (by decide) h (m:=189305) (by decide) (by decide)
        exact (d.fail h2 le_rfl (by decide)).elim
      by_cases u37861 : q=37861
      · subst q
        have h2 := h1.step hp331 (by decide) h (m:=318005) (by decide) (by decide)
        exact (d.fail h2 le_rfl (by decide)).elim
      have h2 := h1.step hp331 (by decide) h (m:=12039987305) (by decide) (Supply.cop (d.apart pr37861 u37861) (Supply.cop (d.apart pr63601 u63601) (d.apart pr5 (d.skip (by decide)))))
      have hp63601 := d.member h2 pr63601 (by decide)
      rcases d.row hp63601 with ⟨e63601,i63601,h⟩ | ⟨e63601,i63601,h⟩
      · exact (d.high h2 hp63601 (by decide) h (by decide)
          (d.no4 h2 (N:=7) (by decide) (by decide) (by decide))).elim
      · exact (d.high h2 hp63601 (by decide) h (by decide)
          (d.no4 h2 (N:=7) (by decide) (by decide) (by decide))).elim
  · have h1 := h0.step hp31 (by decide) h (m:=954305) (by decide) (Supply.cop (d.apart pr17351 (d.skip (by decide))) (Supply.cop (d.apart pr11 (d.skip (by decide))) (d.apart pr5 (d.skip (by decide)))))
    have hp17351 := d.member h1 pr17351 (by decide)
    rcases d.row hp17351 with ⟨e17351,i17351,h⟩ | ⟨e17351,i17351,h⟩
    · by_cases u13 : q=13
      · subst q
        have h2 := h1.step hp17351 (by decide) h (m:=23159581) (by decide) (by decide)
        have hp21787 := d.member h2 pr21787 (by decide)
        rcases d.row hp21787 with ⟨e21787,i21787,h⟩ | ⟨e21787,i21787,h⟩
        · have h3 := h2.step hp21787 (by decide) h (m:=474695157) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        · have h3 := h2.step hp21787 (by decide) h (m:=0x3208407923651c9) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
      by_cases u1063 : q=1063
      · subst q
        have h2 := h1.step hp17351 (by decide) h (m:=283231) (by decide) (by decide)
        exact (d.fail h2 le_rfl (by decide)).elim
      by_cases u21787 : q=21787
      · subst q
        have h2 := h1.step hp17351 (by decide) h (m:=13819) (by decide) (by decide)
        exact (d.fail h2 le_rfl (by decide)).elim
      have h2 := h1.step hp17351 (by decide) h (m:=301074553) (by decide) (Supply.cop (d.apart pr21787 u21787) (Supply.cop (d.apart pr1063 u1063) (d.apart pr13 u13)))
      have hp21787 := d.member h2 pr21787 (by decide)
      rcases d.row hp21787 with ⟨e21787,i21787,h⟩ | ⟨e21787,i21787,h⟩
      · exact (d.high h2 hp21787 (by decide) h (by decide)
          (d.no4 h2 (N:=2) (by decide) (by decide) (by decide))).elim
      · exact (d.high h2 hp21787 (by decide) h (by decide)
          (d.no4 h2 (N:=2) (by decide) (by decide) (by decide))).elim
    · exact (d.high h1 hp17351 (by decide) h (by decide)
        (d.no4 h1 (N:=1774) (by decide) (by decide) (by decide +kernel))).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p37 (d : Small s q G) (hp37 : 37 ∈ s.primeFactors) : Allowed s q 37 := by
  have h0 := start s q
  rcases d.row hp37 with ⟨e37,i37,h⟩ | ⟨e37,i37,h⟩
  · by_cases u7 : q=7
    · subst q
      have h1 := h0.step hp37 (by decide) h (m:=201) (by decide) (by decide)
      have hp67 := d.member h1 pr67 (by decide)
      rcases d.row hp67 with ⟨e67,i67,h⟩ | ⟨e67,i67,h⟩
      · have h2 := h1.step hp67 (by decide) h (m:=93) (by decide) (by decide)
        have hp31 := d.member h2 pr31 (by decide)
        rcases d.row hp31 with ⟨e31,i31,h⟩ | ⟨e31,i31,h⟩
        · have h3 := h2.step hp31 (by decide) h (m:=993) (by decide) (by decide)
          have hp331 := d.member h3 pr331 (by decide)
          rcases d.row hp331 with ⟨e331,i331,h⟩ | ⟨e331,i331,h⟩
          · have h4 := h3.step hp331 (by decide) h (m:=15699) (by decide) (by decide)
            have hp5233 := d.member h4 pr5233 (by decide)
            rcases d.row hp5233 with ⟨e5233,i5233,h⟩ | ⟨e5233,i5233,h⟩
            · have h5 := h4.step hp5233 (by decide) h (m:=3912789) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp5233 (by decide) h (m:=750042613409381) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
          · have h4 := h3.step hp331 (by decide) h (m:=12039987305) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        · have h3 := h2.step hp31 (by decide) h (m:=954305) (by decide) (by decide)
          have hp17351 := d.member h3 pr17351 (by decide)
          rcases d.row hp17351 with ⟨e17351,i17351,h⟩ | ⟨e17351,i17351,h⟩
          · have h4 := h3.step hp17351 (by decide) h (m:=301074553) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp17351 (by decide) h (m:=90640662218523505) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
      · have h2 := h1.step hp67 (by decide) h (m:=20456441) (by decide) (by decide)
        have hp26881 := d.member h2 pr26881 (by decide)
        rcases d.row hp26881 with ⟨e26881,i26881,h⟩ | ⟨e26881,i26881,h⟩
        · have h3 := h2.step hp26881 (by decide) h (m:=722615043) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        · have h3 := h2.step hp26881 (by decide) h (m:=0x73f0f748bae1a05) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
    by_cases u67 : q=67
    · subst q
      have h1 := h0.step hp37 (by decide) h (m:=21) (by decide) (by decide)
      have hp7 := d.member h1 pr7 (by decide)
      rcases d.row hp7 with ⟨e7,i7,h⟩ | ⟨e7,i7,h⟩
      · have h2 := h1.step hp7 (by decide) h (m:=57) (by decide) (by decide)
        have hp19 := d.member h2 pr19 (by decide)
        rcases d.row hp19 with ⟨e19,i19,h⟩ | ⟨e19,i19,h⟩
        · have h3 := h2.step hp19 (by decide) h (m:=381) (by decide) (by decide)
          have hp127 := d.member h3 pr127 (by decide)
          rcases d.row hp127 with ⟨e127,i127,h⟩ | ⟨e127,i127,h⟩
          · have h4 := h3.step hp127 (by decide) h (m:=16257) (by decide) (by decide)
            have hp5419 := d.member h4 pr5419 (by decide)
            rcases d.row hp5419 with ⟨e5419,i5419,h⟩ | ⟨e5419,i5419,h⟩
            · have h5 := h4.step hp5419 (by decide) h (m:=29370981) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp5419 (by decide) h (m:=862495334190761) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
          · have h4 := h3.step hp127 (by decide) h (m:=262209281) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        · have h3 := h2.step hp19 (by decide) h (m:=137561) (by decide) (by decide)
          have hp911 := d.member h3 pr911 (by decide)
          rcases d.row hp911 with ⟨e911,i911,h⟩ | ⟨e911,i911,h⟩
          · have h4 := h3.step hp911 (by decide) h (m:=830833) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp911 (by decide) h (m:=689525755105) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
      · have h2 := h1.step hp7 (by decide) h (m:=2801) (by decide) (by decide)
        have hp2801 := d.member h2 pr2801 (by decide)
        rcases d.row hp2801 with ⟨e2801,i2801,h⟩ | ⟨e2801,i2801,h⟩
        · have h3 := h2.step hp2801 (by decide) h (m:=7848403) (by decide) (by decide)
          have hp4933 := d.member h3 pr4933 (by decide)
          rcases d.row hp4933 with ⟨e4933,i4933,h⟩ | ⟨e4933,i4933,h⟩
          · have h4 := h3.step hp4933 (by decide) h (m:=24339423) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp4933 (by decide) h (m:=592287421264781) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        · have h3 := h2.step hp2801 (by decide) h (m:=61575438428005) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
    have h1 := h0.step hp37 (by decide) h (m:=1407) (by decide) (Supply.cop (d.apart pr67 u67) (Supply.cop (d.apart pr7 u7) (d.apart pr3 (d.skip (by decide)))))
    have hp67 := d.member h1 pr67 (by decide)
    rcases d.row hp67 with ⟨e67,i67,h⟩ | ⟨e67,i67,h⟩
    · by_cases u31 : q=31
      · subst q
        have h2 := h1.step hp67 (by decide) h (m:=147) (by decide) (by decide)
        have hp7 := d.member h2 pr7 (by decide)
        rcases d.row hp7 with ⟨e7,i7,h⟩ | ⟨e7,i7,h⟩
        · have h3 := h2.step hp7 (by decide) h (m:=57) (by decide) (by decide)
          exact (d.excess h3 hp7 e7 (by decide)).elim
        · have h3 := h2.step hp7 (by decide) h (m:=2801) (by decide) (by decide)
          have hp2801 := d.member h3 pr2801 (by decide)
          rcases d.row hp2801 with ⟨e2801,i2801,h⟩ | ⟨e2801,i2801,h⟩
          · have h4 := h3.step hp2801 (by decide) h (m:=7848403) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp2801 (by decide) h (m:=61575438428005) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
      have h2 := h1.step hp67 (by decide) h (m:=4557) (by decide) (Supply.cop (d.apart pr31 u31) (Supply.cop (d.apart pr7 u7) (Supply.cop (d.apart pr7 u7) (d.apart pr3 (d.skip (by decide))))))
      have hp31 := d.member h2 pr31 (by decide)
      rcases d.row hp31 with ⟨e31,i31,h⟩ | ⟨e31,i31,h⟩
      · by_cases u331 : q=331
        · subst q
          have h3 := h2.step hp31 (by decide) h (m:=3) (by decide) (by decide)
          have hp7 := d.member h3 pr7 (by decide)
          rcases d.row hp7 with ⟨e7,i7,h⟩ | ⟨e7,i7,h⟩
          · have h4 := h3.step hp7 (by decide) h (m:=57) (by decide) (by decide)
            exact (d.excess h4 hp7 e7 (by decide)).elim
          · have h4 := h3.step hp7 (by decide) h (m:=2801) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        have h3 := h2.step hp31 (by decide) h (m:=993) (by decide) (Supply.cop (d.apart pr331 u331) (d.apart pr3 (d.skip (by decide))))
        have hp331 := d.member h3 pr331 (by decide)
        rcases d.row hp331 with ⟨e331,i331,h⟩ | ⟨e331,i331,h⟩
        · by_cases u5233 : q=5233
          · subst q
            have h4 := h3.step hp331 (by decide) h (m:=21) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          have h4 := h3.step hp331 (by decide) h (m:=109893) (by decide) (Supply.cop (d.apart pr5233 u5233) (Supply.cop (d.apart pr7 u7) (d.apart pr3 (d.skip (by decide)))))
          have hp5233 := d.member h4 pr5233 (by decide)
          rcases d.row hp5233 with ⟨e5233,i5233,h⟩ | ⟨e5233,i5233,h⟩
          · exact (d.high h4 hp5233 (by decide) h (by decide)
              (d.no4 h4 (N:=1) (by decide) (by decide) (by decide))).elim
          · exact (d.high h4 hp5233 (by decide) h (by decide)
              (d.no4 h4 (N:=1) (by decide) (by decide) (by decide))).elim
        · exact (d.high h3 hp331 (by decide) h (by decide)
            (d.no4 h3 (N:=55) (by decide) (by decide) (by decide))).elim
      · have h3 := h2.step hp31 (by decide) h (m:=954305) (by decide) (Supply.cop (d.apart pr17351 (d.skip (by decide))) (Supply.cop (d.apart pr11 (d.skip (by decide))) (d.apart pr5 (d.skip (by decide)))))
        have hp17351 := d.member h3 pr17351 (by decide)
        rcases d.row hp17351 with ⟨e17351,i17351,h⟩ | ⟨e17351,i17351,h⟩
        · exact (d.high h3 hp17351 (by decide) h (by decide)
            (d.no4 h3 (N:=9) (by decide) (by decide) (by decide))).elim
        · exact (d.high h3 hp17351 (by decide) h (by decide)
            (d.no4 h3 (N:=9) (by decide) (by decide) (by decide))).elim
    · by_cases u26881 : q=26881
      · subst q
        have h2 := h1.step hp67 (by decide) h (m:=761) (by decide) (by decide)
        exact (d.fail h2 le_rfl (by decide)).elim
      have h2 := h1.step hp67 (by decide) h (m:=20456441) (by decide) (Supply.cop (d.apart pr26881 u26881) (d.apart pr761 (d.skip (by decide))))
      have hp26881 := d.member h2 pr26881 (by decide)
      rcases d.row hp26881 with ⟨e26881,i26881,h⟩ | ⟨e26881,i26881,h⟩
      · exact (d.high h2 hp26881 (by decide) h (by decide)
          (d.no4 h2 (N:=27) (by decide) (by decide) (by decide))).elim
      · exact (d.high h2 hp26881 (by decide) h (by decide)
          (d.no4 h2 (N:=56) (by decide) (by decide) (by decide))).elim
  · have h1 := h0.step hp37 (by decide) h (m:=1926221) (by decide) (Supply.cop (d.apart pr4271 (d.skip (by decide))) (Supply.cop (d.apart pr41 (d.skip (by decide))) (d.apart pr11 (d.skip (by decide)))))
    have hp4271 := d.member h1 pr4271 (by decide)
    rcases d.row hp4271 with ⟨e4271,i4271,h⟩ | ⟨e4271,i4271,h⟩
    · by_cases u199 : q=199
      · subst q
        have h2 := h1.step hp4271 (by decide) h (m:=91687) (by decide) (by decide)
        exact (d.fail h2 le_rfl (by decide)).elim
      by_cases u277 : q=277
      · subst q
        have h2 := h1.step hp4271 (by decide) h (m:=65869) (by decide) (by decide)
        exact (d.fail h2 le_rfl (by decide)).elim
      by_cases u331 : q=331
      · subst q
        have h2 := h1.step hp4271 (by decide) h (m:=55123) (by decide) (by decide)
        exact (d.fail h2 le_rfl (by decide)).elim
      have h2 := h1.step hp4271 (by decide) h (m:=18245713) (by decide) (Supply.cop (d.apart pr331 u331) (Supply.cop (d.apart pr277 u277) (d.apart pr199 u199)))
      have hp331 := d.member h2 pr331 (by decide)
      rcases d.row hp331 with ⟨e331,i331,h⟩ | ⟨e331,i331,h⟩
      · exact (d.high h2 hp331 (by decide) h (by decide)
          (d.no4 h2 (N:=2) (by decide) (by decide) (by decide))).elim
      · exact (d.high h2 hp331 (by decide) h (by decide)
          (d.no4 h2 (N:=5) (by decide) (by decide) (by decide))).elim
    · exact (d.high h1 hp4271 (by decide) h (by decide)
        (d.no4 h1 (N:=711) (by decide) (by decide) (by decide +kernel))).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p41 (d : Small s q G) (hp41 : 41 ∈ s.primeFactors) : Allowed s q 41 := by
  have h0 := start s q
  rcases d.row hp41 with ⟨e41,i41,h⟩ | ⟨e41,i41,h⟩
  · by_cases u1723 : q=1723
    · subst q
      have h1 := h0.step hp41 (by decide) h (m:=1) (by decide) (by decide)
      exact .inr (.inr (.inl ⟨by decide,by decide,by decide⟩))
    have h1 := h0.step hp41 (by decide) h (m:=1723) (by decide) (d.apart pr1723 u1723)
    have hp1723 := d.member h1 pr1723 (by decide)
    rcases d.row hp1723 with ⟨e1723,i1723,h⟩ | ⟨e1723,i1723,h⟩
    · by_cases u990151 : q=990151
      · subst q
        have h2 := h1.step hp1723 (by decide) h (m:=3) (by decide) (by decide)
        exact (d.fail h2 le_rfl (by decide)).elim
      have h2 := h1.step hp1723 (by decide) h (m:=2970453) (by decide) (Supply.cop (d.apart pr990151 u990151) (d.apart pr3 (d.skip (by decide))))
      have hp990151 := d.member h2 pr990151 (by decide)
      rcases d.row hp990151 with ⟨e990151,i990151,h⟩ | ⟨e990151,i990151,h⟩
      · exact (d.high h2 hp990151 (by decide) h (by decide)
          (d.no4 h2 (N:=101) (by decide) (by decide) (by decide))).elim
      · exact (d.high h2 hp990151 (by decide) h (by decide)
          (d.no4 h2 (N:=101) (by decide) (by decide) (by decide))).elim
    · have h2 := h1.step hp1723 (by decide) h (m:=8818469965961) (by decide) (Supply.cop (d.apart pr1445413861 (d.skip (by decide))) (d.apart pr6101 (d.skip (by decide))))
      exact (d.fail h2 d.hq (by decide)).elim
  · have h1 := h0.step hp41 (by decide) h (m:=2896405) (by decide) (Supply.cop (d.apart pr579281 (d.skip (by decide))) (d.apart pr5 (d.skip (by decide))))
    have hp579281 := d.member h1 pr579281 (by decide)
    rcases d.row hp579281 with ⟨e579281,i579281,h⟩ | ⟨e579281,i579281,h⟩
    · by_cases u331 : q=331
      · subst q
        have h2 := h1.step hp579281 (by decide) h (m:=1013797753) (by decide) (by decide)
        exact (d.fail h2 le_rfl (by decide)).elim
      by_cases u541 : q=541
      · subst q
        have h2 := h1.step hp579281 (by decide) h (m:=620271823) (by decide) (by decide)
        exact (d.fail h2 le_rfl (by decide)).elim
      by_cases u1051 : q=1051
      · subst q
        have h2 := h1.step hp579281 (by decide) h (m:=319283593) (by decide) (by decide)
        exact (d.fail h2 le_rfl (by decide)).elim
      by_cases u1783 : q=1783
      · subst q
        have h2 := h1.step hp579281 (by decide) h (m:=188203621) (by decide) (by decide)
        exact (d.fail h2 le_rfl (by decide)).elim
      have h2 := h1.step hp579281 (by decide) h (m:=335567056243) (by decide) (Supply.cop (d.apart pr1783 u1783) (Supply.cop (d.apart pr1051 u1051) (Supply.cop (d.apart pr541 u541) (d.apart pr331 u331))))
      exact (d.fail h2 d.hq (by decide)).elim
    · exact (d.high h1 hp579281 (by decide) h (by decide)
        (d.no4 h1 (N:=1225) (by decide) (by decide) (by decide +kernel))).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p43_13 (d : Small s 13 G) (hp43 : 43 ∈ s.primeFactors) : Allowed s 13 43 := by
  have h0 := start s 13
  rcases d.row hp43 with ⟨e43,i43,h⟩ | ⟨e43,i43,h⟩
  · have h1 := h0.step hp43 (by decide) h (m:=1893) (by decide) (by decide)
    have hp631 := d.member h1 pr631 (by decide)
    rcases d.row hp631 with ⟨e631,i631,h⟩ | ⟨e631,i631,h⟩
    · have h2 := h1.step hp631 (by decide) h (m:=398793) (by decide) (by decide)
      have hp433 := d.member h2 pr433 (by decide)
      rcases d.row hp433 with ⟨e433,i433,h⟩ | ⟨e433,i433,h⟩
      · have h3 := h2.step hp433 (by decide) h (m:=187923) (by decide) (by decide)
        have hp1693 := d.member h3 pr1693 (by decide)
        rcases d.row hp1693 with ⟨e1693,i1693,h⟩ | ⟨e1693,i1693,h⟩
        · have h4 := h3.step hp1693 (by decide) h (m:=220611) (by decide) (by decide)
          exact (d.fail h4 le_rfl (by decide)).elim
        · have h4 := h3.step hp1693 (by decide) h (m:=8220238757501) (by decide) (by decide)
          exact (d.fail h4 le_rfl (by decide)).elim
      · have h3 := h2.step hp433 (by decide) h (m:=35233495781) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp631 (by decide) h (m:=158783820305) (by decide) (by decide)
      have hp46601 := d.member h2 pr46601 (by decide)
      rcases d.row hp46601 with ⟨e46601,i46601,h⟩ | ⟨e46601,i46601,h⟩
      · have h3 := h2.step hp46601 (by decide) h (m:=167053831) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp46601 (by decide) h (m:=0x41733ba84b9b78d5) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
  · have h1 := h0.step hp43 (by decide) h (m:=3500201) (by decide) (by decide)
    have hp3500201 := d.member h1 pr3500201 (by decide)
    rcases d.row hp3500201 with ⟨e3500201,i3500201,h⟩ | ⟨e3500201,i3500201,h⟩
    · have h2 := h1.step hp3500201 (by decide) h (m:=942416195431) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
    · have h2 := h1.step hp3500201 (by decide) h (m:=0x7c28479d658f1a174a3715) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p43_61 (d : Small s 61 G) (hp43 : 43 ∈ s.primeFactors) : Allowed s 61 43 := by
  have h0 := start s 61
  rcases d.row hp43 with ⟨e43,i43,h⟩ | ⟨e43,i43,h⟩
  · have h1 := h0.step hp43 (by decide) h (m:=1893) (by decide) (by decide)
    have hp631 := d.member h1 pr631 (by decide)
    rcases d.row hp631 with ⟨e631,i631,h⟩ | ⟨e631,i631,h⟩
    · have h2 := h1.step hp631 (by decide) h (m:=398793) (by decide) (by decide)
      have hp433 := d.member h2 pr433 (by decide)
      rcases d.row hp433 with ⟨e433,i433,h⟩ | ⟨e433,i433,h⟩
      · have h3 := h2.step hp433 (by decide) h (m:=187923) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp433 (by decide) h (m:=35233495781) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp631 (by decide) h (m:=158783820305) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
  · have h1 := h0.step hp43 (by decide) h (m:=3500201) (by decide) (by decide)
    have hp3500201 := d.member h1 pr3500201 (by decide)
    rcases d.row hp3500201 with ⟨e3500201,i3500201,h⟩ | ⟨e3500201,i3500201,h⟩
    · have h2 := h1.step hp3500201 (by decide) h (m:=0xb2480f9283b) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
    · have h2 := h1.step hp3500201 (by decide) h (m:=0x7c28479d658f1a174a3715) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p43_97 (d : Small s 97 G) (hp43 : 43 ∈ s.primeFactors) : Allowed s 97 43 := by
  have h0 := start s 97
  rcases d.row hp43 with ⟨e43,i43,h⟩ | ⟨e43,i43,h⟩
  · have h1 := h0.step hp43 (by decide) h (m:=1893) (by decide) (by decide)
    have hp631 := d.member h1 pr631 (by decide)
    rcases d.row hp631 with ⟨e631,i631,h⟩ | ⟨e631,i631,h⟩
    · have h2 := h1.step hp631 (by decide) h (m:=398793) (by decide) (by decide)
      have hp433 := d.member h2 pr433 (by decide)
      rcases d.row hp433 with ⟨e433,i433,h⟩ | ⟨e433,i433,h⟩
      · have h3 := h2.step hp433 (by decide) h (m:=187923) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp433 (by decide) h (m:=35233495781) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp631 (by decide) h (m:=158783820305) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
  · have h1 := h0.step hp43 (by decide) h (m:=3500201) (by decide) (by decide)
    have hp3500201 := d.member h1 pr3500201 (by decide)
    rcases d.row hp3500201 with ⟨e3500201,i3500201,h⟩ | ⟨e3500201,i3500201,h⟩
    · have h2 := h1.step hp3500201 (by decide) h (m:=0xb2480f9283b) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
    · have h2 := h1.step hp3500201 (by decide) h (m:=0x7c28479d658f1a174a3715) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p47_13 (d : Small s 13 G) (hp47 : 47 ∈ s.primeFactors) : Allowed s 13 47 := by
  have h0 := start s 13
  rcases d.row hp47 with ⟨e47,i47,h⟩ | ⟨e47,i47,h⟩
  · have h1 := h0.step hp47 (by decide) h (m:=2257) (by decide) (by decide)
    have hp61 := d.member h1 pr61 (by decide)
    rcases d.row hp61 with ⟨e61,i61,h⟩ | ⟨e61,i61,h⟩
    · have h2 := h1.step hp61 (by decide) h (m:=291) (by decide) (by decide)
      have hp97 := d.member h2 pr97 (by decide)
      rcases d.row hp97 with ⟨e97,i97,h⟩ | ⟨e97,i97,h⟩
      · have h3 := h2.step hp97 (by decide) h (m:=9507) (by decide) (by decide)
        have hp3169 := d.member h3 pr3169 (by decide)
        rcases d.row hp3169 with ⟨e3169,i3169,h⟩ | ⟨e3169,i3169,h⟩
        · have h4 := h3.step hp3169 (by decide) h (m:=10045731) (by decide) (by decide)
          exact (d.fail h4 le_rfl (by decide)).elim
        · have h4 := h3.step hp3169 (by decide) h (m:=0x5bc1169f63c5) (by decide) (by decide)
          exact (d.fail h4 le_rfl (by decide)).elim
      · have h3 := h2.step hp97 (by decide) h (m:=89451461) (by decide) (by decide)
        have hp262321 := d.member h3 pr262321 (by decide)
        rcases d.row hp262321 with ⟨e262321,i262321,h⟩ | ⟨e262321,i262321,h⟩
        · have h4 := h3.step hp262321 (by decide) h (m:=68812569363) (by decide) (by decide)
          exact (d.fail h4 le_rfl (by decide)).elim
        · have h4 := h3.step hp262321 (by decide) h (m:=0x100b16e0aefcdfdb0e5) (by decide) (by decide)
          exact (d.fail h4 le_rfl (by decide)).elim
    · have h2 := h1.step hp61 (by decide) h (m:=14076605) (by decide) (by decide)
      have hp21491 := d.member h2 pr21491 (by decide)
      rcases d.row hp21491 with ⟨e21491,i21491,h⟩ | ⟨e21491,i21491,h⟩
      · have h3 := h2.step hp21491 (by decide) h (m:=461884573) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp21491 (by decide) h (m:=0x2f5e42b4a5aff99) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
  · have h1 := h0.step hp47 (by decide) h (m:=4985761) (by decide) (by decide)
    have hp14621 := d.member h1 pr14621 (by decide)
    rcases d.row hp14621 with ⟨e14621,i14621,h⟩ | ⟨e14621,i14621,h⟩
    · have h2 := h1.step hp14621 (by decide) h (m:=16445251) (by decide) (by decide)
      have hp16445251 := d.member h2 pr16445251 (by decide)
      rcases d.row hp16445251 with ⟨e16445251,i16445251,h⟩ | ⟨e16445251,i16445251,h⟩
      · have h3 := h2.step hp16445251 (by decide) h (m:=0xf5f82f751acd) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp16445251 (by decide) h (m:=0xec54fa8106ba2201add8b5f9) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp14621 (by decide) h (m:=0xa25dfed9d1877d) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p47_61 (d : Small s 61 G) (hp47 : 47 ∈ s.primeFactors) : Allowed s 61 47 := by
  have h0 := start s 61
  rcases d.row hp47 with ⟨e47,i47,h⟩ | ⟨e47,i47,h⟩
  · have h1 := h0.step hp47 (by decide) h (m:=37) (by decide) (by decide)
    have hp37 := d.member h1 pr37 (by decide)
    rcases d.row hp37 with ⟨e37,i37,h⟩ | ⟨e37,i37,h⟩
    · have h2 := h1.step hp37 (by decide) h (m:=1407) (by decide) (by decide)
      have hp67 := d.member h2 pr67 (by decide)
      rcases d.row hp67 with ⟨e67,i67,h⟩ | ⟨e67,i67,h⟩
      · have h3 := h2.step hp67 (by decide) h (m:=4557) (by decide) (by decide)
        have hp31 := d.member h3 pr31 (by decide)
        rcases d.row hp31 with ⟨e31,i31,h⟩ | ⟨e31,i31,h⟩
        · have h4 := h3.step hp31 (by decide) h (m:=993) (by decide) (by decide)
          have hp331 := d.member h4 pr331 (by decide)
          rcases d.row hp331 with ⟨e331,i331,h⟩ | ⟨e331,i331,h⟩
          · have h5 := h4.step hp331 (by decide) h (m:=109893) (by decide) (by decide)
            exact (d.fail h5 le_rfl (by decide)).elim
          · have h5 := h4.step hp331 (by decide) h (m:=12039987305) (by decide) (by decide)
            exact (d.fail h5 le_rfl (by decide)).elim
        · have h4 := h3.step hp31 (by decide) h (m:=954305) (by decide) (by decide)
          exact (d.fail h4 le_rfl (by decide)).elim
      · have h3 := h2.step hp67 (by decide) h (m:=20456441) (by decide) (by decide)
        have hp26881 := d.member h3 pr26881 (by decide)
        rcases d.row hp26881 with ⟨e26881,i26881,h⟩ | ⟨e26881,i26881,h⟩
        · have h4 := h3.step hp26881 (by decide) h (m:=722615043) (by decide) (by decide)
          exact (d.fail h4 le_rfl (by decide)).elim
        · have h4 := h3.step hp26881 (by decide) h (m:=0x73f0f748bae1a05) (by decide) (by decide)
          exact (d.fail h4 le_rfl (by decide)).elim
    · have h2 := h1.step hp37 (by decide) h (m:=1926221) (by decide) (by decide)
      have hp4271 := d.member h2 pr4271 (by decide)
      rcases d.row hp4271 with ⟨e4271,i4271,h⟩ | ⟨e4271,i4271,h⟩
      · have h3 := h2.step hp4271 (by decide) h (m:=18245713) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp4271 (by decide) h (m:=332828097196705) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
  · have h1 := h0.step hp47 (by decide) h (m:=4985761) (by decide) (by decide)
    have hp14621 := d.member h1 pr14621 (by decide)
    rcases d.row hp14621 with ⟨e14621,i14621,h⟩ | ⟨e14621,i14621,h⟩
    · have h2 := h1.step hp14621 (by decide) h (m:=213788263) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
    · have h2 := h1.step hp14621 (by decide) h (m:=0xa25dfed9d1877d) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p47_97 (d : Small s 97 G) (hp47 : 47 ∈ s.primeFactors) : Allowed s 97 47 := by
  have h0 := start s 97
  rcases d.row hp47 with ⟨e47,i47,h⟩ | ⟨e47,i47,h⟩
  · have h1 := h0.step hp47 (by decide) h (m:=2257) (by decide) (by decide)
    have hp61 := d.member h1 pr61 (by decide)
    rcases d.row hp61 with ⟨e61,i61,h⟩ | ⟨e61,i61,h⟩
    · have h2 := h1.step hp61 (by decide) h (m:=39) (by decide) (by decide)
      have hp37 := d.member h2 pr37 (by decide)
      rcases d.row hp37 with ⟨e37,i37,h⟩ | ⟨e37,i37,h⟩
      · have h3 := h2.step hp37 (by decide) h (m:=1407) (by decide) (by decide)
        have hp67 := d.member h3 pr67 (by decide)
        rcases d.row hp67 with ⟨e67,i67,h⟩ | ⟨e67,i67,h⟩
        · have h4 := h3.step hp67 (by decide) h (m:=4557) (by decide) (by decide)
          have hp31 := d.member h4 pr31 (by decide)
          rcases d.row hp31 with ⟨e31,i31,h⟩ | ⟨e31,i31,h⟩
          · have h5 := h4.step hp31 (by decide) h (m:=993) (by decide) (by decide)
            exact (d.fail h5 le_rfl (by decide)).elim
          · have h5 := h4.step hp31 (by decide) h (m:=954305) (by decide) (by decide)
            exact (d.fail h5 le_rfl (by decide)).elim
        · have h4 := h3.step hp67 (by decide) h (m:=20456441) (by decide) (by decide)
          exact (d.fail h4 le_rfl (by decide)).elim
      · have h3 := h2.step hp37 (by decide) h (m:=1926221) (by decide) (by decide)
        have hp4271 := d.member h3 pr4271 (by decide)
        rcases d.row hp4271 with ⟨e4271,i4271,h⟩ | ⟨e4271,i4271,h⟩
        · have h4 := h3.step hp4271 (by decide) h (m:=18245713) (by decide) (by decide)
          exact (d.fail h4 le_rfl (by decide)).elim
        · have h4 := h3.step hp4271 (by decide) h (m:=332828097196705) (by decide) (by decide)
          exact (d.fail h4 le_rfl (by decide)).elim
    · have h2 := h1.step hp61 (by decide) h (m:=14076605) (by decide) (by decide)
      have hp21491 := d.member h2 pr21491 (by decide)
      rcases d.row hp21491 with ⟨e21491,i21491,h⟩ | ⟨e21491,i21491,h⟩
      · have h3 := h2.step hp21491 (by decide) h (m:=461884573) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp21491 (by decide) h (m:=0x2f5e42b4a5aff99) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
  · have h1 := h0.step hp47 (by decide) h (m:=4985761) (by decide) (by decide)
    have hp14621 := d.member h1 pr14621 (by decide)
    rcases d.row hp14621 with ⟨e14621,i14621,h⟩ | ⟨e14621,i14621,h⟩
    · have h2 := h1.step hp14621 (by decide) h (m:=213788263) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
    · have h2 := h1.step hp14621 (by decide) h (m:=0xa25dfed9d1877d) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p53_13 (d : Small s 13 G) (hp53 : 53 ∈ s.primeFactors) : Allowed s 13 53 := by
  have h0 := start s 13
  rcases d.row hp53 with ⟨e53,i53,h⟩ | ⟨e53,i53,h⟩
  · have h1 := h0.step hp53 (by decide) h (m:=2863) (by decide) (by decide)
    have hp409 := d.member h1 pr409 (by decide)
    rcases d.row hp409 with ⟨e409,i409,h⟩ | ⟨e409,i409,h⟩
    · have h2 := h1.step hp409 (by decide) h (m:=167691) (by decide) (by decide)
      have hp55897 := d.member h2 pr55897 (by decide)
      rcases d.row hp55897 with ⟨e55897,i55897,h⟩ | ⟨e55897,i55897,h⟩
      · have h3 := h2.step hp55897 (by decide) h (m:=3124530507) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp55897 (by decide) h (m:=0x877b6cca7b8903f5) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp409 (by decide) h (m:=28051518581) (by decide) (by decide)
      have hp44041 := d.member h2 pr44041 (by decide)
      rcases d.row hp44041 with ⟨e44041,i44041,h⟩ | ⟨e44041,i44041,h⟩
      · have h3 := h2.step hp44041 (by decide) h (m:=1939653723) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp44041 (by decide) h (m:=0x3435eab7cf7754d5) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
  · have h1 := h0.step hp53 (by decide) h (m:=8042221) (by decide) (by decide)
    have hp5581 := d.member h1 pr5581 (by decide)
    rcases d.row hp5581 with ⟨e5581,i5581,h⟩ | ⟨e5581,i5581,h⟩
    · have h2 := h1.step hp5581 (by decide) h (m:=31153143) (by decide) (by decide)
      have hp1321 := d.member h2 pr1321 (by decide)
      rcases d.row hp1321 with ⟨e1321,i1321,h⟩ | ⟨e1321,i1321,h⟩
      · have h3 := h2.step hp1321 (by decide) h (m:=1746363) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp1321 (by decide) h (m:=3047475037205) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp5581 (by decide) h (m:=970344421939805) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p53_61 (d : Small s 61 G) (hp53 : 53 ∈ s.primeFactors) : Allowed s 61 53 := by
  have h0 := start s 61
  rcases d.row hp53 with ⟨e53,i53,h⟩ | ⟨e53,i53,h⟩
  · have h1 := h0.step hp53 (by decide) h (m:=2863) (by decide) (by decide)
    have hp409 := d.member h1 pr409 (by decide)
    rcases d.row hp409 with ⟨e409,i409,h⟩ | ⟨e409,i409,h⟩
    · have h2 := h1.step hp409 (by decide) h (m:=167691) (by decide) (by decide)
      have hp55897 := d.member h2 pr55897 (by decide)
      rcases d.row hp55897 with ⟨e55897,i55897,h⟩ | ⟨e55897,i55897,h⟩
      · have h3 := h2.step hp55897 (by decide) h (m:=3124530507) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp55897 (by decide) h (m:=0x877b6cca7b8903f5) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp409 (by decide) h (m:=28051518581) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
  · have h1 := h0.step hp53 (by decide) h (m:=8042221) (by decide) (by decide)
    have hp5581 := d.member h1 pr5581 (by decide)
    rcases d.row hp5581 with ⟨e5581,i5581,h⟩ | ⟨e5581,i5581,h⟩
    · have h2 := h1.step hp5581 (by decide) h (m:=31153143) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
    · have h2 := h1.step hp5581 (by decide) h (m:=970344421939805) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p53_97 (d : Small s 97 G) (hp53 : 53 ∈ s.primeFactors) : Allowed s 97 53 := by
  have h0 := start s 97
  rcases d.row hp53 with ⟨e53,i53,h⟩ | ⟨e53,i53,h⟩
  · have h1 := h0.step hp53 (by decide) h (m:=2863) (by decide) (by decide)
    have hp409 := d.member h1 pr409 (by decide)
    rcases d.row hp409 with ⟨e409,i409,h⟩ | ⟨e409,i409,h⟩
    · have h2 := h1.step hp409 (by decide) h (m:=167691) (by decide) (by decide)
      have hp55897 := d.member h2 pr55897 (by decide)
      rcases d.row hp55897 with ⟨e55897,i55897,h⟩ | ⟨e55897,i55897,h⟩
      · have h3 := h2.step hp55897 (by decide) h (m:=3124530507) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp55897 (by decide) h (m:=0x877b6cca7b8903f5) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp409 (by decide) h (m:=28051518581) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
  · have h1 := h0.step hp53 (by decide) h (m:=8042221) (by decide) (by decide)
    have hp5581 := d.member h1 pr5581 (by decide)
    rcases d.row hp5581 with ⟨e5581,i5581,h⟩ | ⟨e5581,i5581,h⟩
    · have h2 := h1.step hp5581 (by decide) h (m:=31153143) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
    · have h2 := h1.step hp5581 (by decide) h (m:=970344421939805) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p59_13 (d : Small s 13 G) (hp59 : 59 ∈ s.primeFactors) : Allowed s 13 59 := by
  have h0 := start s 13
  rcases d.row hp59 with ⟨e59,i59,h⟩ | ⟨e59,i59,h⟩
  · have h1 := h0.step hp59 (by decide) h (m:=3541) (by decide) (by decide)
    have hp3541 := d.member h1 pr3541 (by decide)
    rcases d.row hp3541 with ⟨e3541,i3541,h⟩ | ⟨e3541,i3541,h⟩
    · have h2 := h1.step hp3541 (by decide) h (m:=12542223) (by decide) (by decide)
      have hp313 := d.member h2 pr313 (by decide)
      rcases d.row hp313 with ⟨e313,i313,h⟩ | ⟨e313,i313,h⟩
      · have h3 := h2.step hp313 (by decide) h (m:=98283) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp313 (by decide) h (m:=9628687541) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp3541 (by decide) h (m:=0x8f07a145872d) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
  · have h1 := h0.step hp59 (by decide) h (m:=12326281) (by decide) (by decide)
    have hp181 := d.member h1 pr181 (by decide)
    rcases d.row hp181 with ⟨e181,i181,h⟩ | ⟨e181,i181,h⟩
    · have h2 := h1.step hp181 (by decide) h (m:=32943) (by decide) (by decide)
      have hp151 := d.member h2 pr151 (by decide)
      rcases d.row hp151 with ⟨e151,i151,h⟩ | ⟨e151,i151,h⟩
      · have h3 := h2.step hp151 (by decide) h (m:=22953) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp151 (by decide) h (m:=523351505) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp181 (by decide) h (m:=1079245805) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p59_61 (d : Small s 61 G) (hp59 : 59 ∈ s.primeFactors) : Allowed s 61 59 := by
  have h0 := start s 61
  rcases d.row hp59 with ⟨e59,i59,h⟩ | ⟨e59,i59,h⟩
  · have h1 := h0.step hp59 (by decide) h (m:=3541) (by decide) (by decide)
    have hp3541 := d.member h1 pr3541 (by decide)
    rcases d.row hp3541 with ⟨e3541,i3541,h⟩ | ⟨e3541,i3541,h⟩
    · have h2 := h1.step hp3541 (by decide) h (m:=12542223) (by decide) (by decide)
      have hp313 := d.member h2 pr313 (by decide)
      rcases d.row hp313 with ⟨e313,i313,h⟩ | ⟨e313,i313,h⟩
      · have h3 := h2.step hp313 (by decide) h (m:=98283) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp313 (by decide) h (m:=9628687541) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp3541 (by decide) h (m:=0x8f07a145872d) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
  · have h1 := h0.step hp59 (by decide) h (m:=12326281) (by decide) (by decide)
    have hp181 := d.member h1 pr181 (by decide)
    rcases d.row hp181 with ⟨e181,i181,h⟩ | ⟨e181,i181,h⟩
    · have h2 := h1.step hp181 (by decide) h (m:=32943) (by decide) (by decide)
      have hp151 := d.member h2 pr151 (by decide)
      rcases d.row hp151 with ⟨e151,i151,h⟩ | ⟨e151,i151,h⟩
      · have h3 := h2.step hp151 (by decide) h (m:=22953) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp151 (by decide) h (m:=523351505) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp181 (by decide) h (m:=1079245805) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p59_97 (d : Small s 97 G) (hp59 : 59 ∈ s.primeFactors) : Allowed s 97 59 := by
  have h0 := start s 97
  rcases d.row hp59 with ⟨e59,i59,h⟩ | ⟨e59,i59,h⟩
  · have h1 := h0.step hp59 (by decide) h (m:=3541) (by decide) (by decide)
    have hp3541 := d.member h1 pr3541 (by decide)
    rcases d.row hp3541 with ⟨e3541,i3541,h⟩ | ⟨e3541,i3541,h⟩
    · have h2 := h1.step hp3541 (by decide) h (m:=12542223) (by decide) (by decide)
      have hp313 := d.member h2 pr313 (by decide)
      rcases d.row hp313 with ⟨e313,i313,h⟩ | ⟨e313,i313,h⟩
      · have h3 := h2.step hp313 (by decide) h (m:=98283) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp313 (by decide) h (m:=9628687541) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp3541 (by decide) h (m:=0x8f07a145872d) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
  · have h1 := h0.step hp59 (by decide) h (m:=12326281) (by decide) (by decide)
    have hp181 := d.member h1 pr181 (by decide)
    rcases d.row hp181 with ⟨e181,i181,h⟩ | ⟨e181,i181,h⟩
    · have h2 := h1.step hp181 (by decide) h (m:=32943) (by decide) (by decide)
      have hp151 := d.member h2 pr151 (by decide)
      rcases d.row hp151 with ⟨e151,i151,h⟩ | ⟨e151,i151,h⟩
      · have h3 := h2.step hp151 (by decide) h (m:=22953) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp151 (by decide) h (m:=523351505) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp181 (by decide) h (m:=1079245805) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p61_13 (d : Small s 13 G) (hp61 : 61 ∈ s.primeFactors) : Allowed s 13 61 := by
  have h0 := start s 13
  rcases d.row hp61 with ⟨e61,i61,h⟩ | ⟨e61,i61,h⟩
  · have h1 := h0.step hp61 (by decide) h (m:=291) (by decide) (by decide)
    have hp97 := d.member h1 pr97 (by decide)
    rcases d.row hp97 with ⟨e97,i97,h⟩ | ⟨e97,i97,h⟩
    · have h2 := h1.step hp97 (by decide) h (m:=9507) (by decide) (by decide)
      have hp3169 := d.member h2 pr3169 (by decide)
      rcases d.row hp3169 with ⟨e3169,i3169,h⟩ | ⟨e3169,i3169,h⟩
      · have h3 := h2.step hp3169 (by decide) h (m:=10045731) (by decide) (by decide)
        have hp3348577 := d.member h3 pr3348577 (by decide)
        rcases d.row hp3348577 with ⟨e3348577,i3348577,h⟩ | ⟨e3348577,i3348577,h⟩
        · have h4 := h3.step hp3348577 (by decide) h (m:=0xa32b92b6d23) (by decide) (by decide)
          exact (d.fail h4 le_rfl (by decide)).elim
        · have h4 := h3.step hp3348577 (by decide) h (m:=0x68008236599c58bba7dbc5) (by decide) (by decide)
          exact (d.fail h4 le_rfl (by decide)).elim
      · have h3 := h2.step hp3169 (by decide) h (m:=0x5bc1169f63c5) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp97 (by decide) h (m:=89451461) (by decide) (by decide)
      have hp262321 := d.member h2 pr262321 (by decide)
      rcases d.row hp262321 with ⟨e262321,i262321,h⟩ | ⟨e262321,i262321,h⟩
      · have h3 := h2.step hp262321 (by decide) h (m:=68812569363) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp262321 (by decide) h (m:=0x100b16e0aefcdfdb0e5) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
  · have h1 := h0.step hp61 (by decide) h (m:=14076605) (by decide) (by decide)
    have hp21491 := d.member h1 pr21491 (by decide)
    rcases d.row hp21491 with ⟨e21491,i21491,h⟩ | ⟨e21491,i21491,h⟩
    · have h2 := h1.step hp21491 (by decide) h (m:=461884573) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
    · have h2 := h1.step hp21491 (by decide) h (m:=0x2f5e42b4a5aff99) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p61_97 (d : Small s 97 G) (hp61 : 61 ∈ s.primeFactors) : Allowed s 97 61 := by
  have h0 := start s 97
  rcases d.row hp61 with ⟨e61,i61,h⟩ | ⟨e61,i61,h⟩
  · have h1 := h0.step hp61 (by decide) h (m:=39) (by decide) (by decide)
    have hp13 := d.member h1 pr13 (by decide)
    rcases d.row hp13 with ⟨e13,i13,h⟩ | ⟨e13,i13,h⟩
    · have h2 := h1.step hp13 (by decide) h (m:=183) (by decide) (by decide)
      have hp3 := d.member h2 pr3 (by decide)
      rcases d.row hp3 with ⟨e3,i3,h⟩ | ⟨e3,i3,h⟩
      · have h3 := h2.step hp3 (by decide) h (m:=13) (by decide) (by decide)
        exact .inr (.inl ⟨by decide,by decide,e61⟩)
      · have h3 := h2.step hp3 (by decide) h (m:=121) (by decide) (by decide)
        have hp11 := d.member h3 pr11 (by decide)
        rcases d.row hp11 with ⟨e11,i11,h⟩ | ⟨e11,i11,h⟩
        · have h4 := h3.step hp11 (by decide) h (m:=133) (by decide) (by decide)
          have hp19 := d.member h4 pr19 (by decide)
          rcases d.row hp19 with ⟨e19,i19,h⟩ | ⟨e19,i19,h⟩
          · have h5 := h4.step hp19 (by decide) h (m:=381) (by decide) (by decide)
            have hp127 := d.member h5 pr127 (by decide)
            rcases d.row hp127 with ⟨e127,i127,h⟩ | ⟨e127,i127,h⟩
            · have h6 := h5.step hp127 (by decide) h (m:=16257) (by decide) (by decide)
              exact (d.fail h6 le_rfl (by decide)).elim
            · have h6 := h5.step hp127 (by decide) h (m:=262209281) (by decide) (by decide)
              exact (d.fail h6 le_rfl (by decide)).elim
          · have h5 := h4.step hp19 (by decide) h (m:=137561) (by decide) (by decide)
            exact (d.fail h5 le_rfl (by decide)).elim
        · have h4 := h3.step hp11 (by decide) h (m:=16105) (by decide) (by decide)
          have hp3221 := d.member h4 pr3221 (by decide)
          rcases d.row hp3221 with ⟨e3221,i3221,h⟩ | ⟨e3221,i3221,h⟩
          · have h5 := h4.step hp3221 (by decide) h (m:=10378063) (by decide) (by decide)
            exact (d.fail h5 le_rfl (by decide)).elim
          · have h5 := h4.step hp3221 (by decide) h (m:=0x61ed0d041aad) (by decide) (by decide)
            exact (d.fail h5 le_rfl (by decide)).elim
    · have h2 := h1.step hp13 (by decide) h (m:=30941) (by decide) (by decide)
      have hp30941 := d.member h2 pr30941 (by decide)
      rcases d.row hp30941 with ⟨e30941,i30941,h⟩ | ⟨e30941,i30941,h⟩
      · have h3 := h2.step hp30941 (by decide) h (m:=957376423) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp30941 (by decide) h (m:=0xcb8344450081cfd) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
  · have h1 := h0.step hp61 (by decide) h (m:=14076605) (by decide) (by decide)
    have hp21491 := d.member h1 pr21491 (by decide)
    rcases d.row hp21491 with ⟨e21491,i21491,h⟩ | ⟨e21491,i21491,h⟩
    · have h2 := h1.step hp21491 (by decide) h (m:=461884573) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
    · have h2 := h1.step hp21491 (by decide) h (m:=0x2f5e42b4a5aff99) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim


end Supply

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace SmallRows.Dual

variable {P N W y h g p a q i t : ℕ} {d z u : ℤ}

lemma residue (hp : N ∣ P)
    (hz : z^2+3=4*(P:ℤ)*g) (hr : (N:ℤ) ∣ g+(y:ℤ)*z) (hg : 0 < g) :
    ∃ h : ℕ, ∃ u : ℤ, 0<h ∧ g^2+3*y^2=N*h ∧
      (N:ℤ)*u=g*z-3*y ∧ (N:ℤ)*(3*h+6*y*u+N*u^2)=4*P*(g:ℤ)^3 := by
  have h0 : (N:ℤ) ∣ z^2+3 := by
    rw [hz]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by exact_mod_cast hp : (N:ℤ) ∣ P) _) _
  have hw : (N:ℤ) ∣ (g:ℤ)^2+3*y^2 := by
    rw [show (g:ℤ)^2+3*y^2=(g+y*z)*(g-y*z)+y^2*(z^2+3) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hr _) (dvd_mul_of_dvd_right h0 _)
  obtain ⟨h,hh⟩ := (show N ∣ g^2+3*y^2 by exact_mod_cast hw)
  obtain ⟨u,hu⟩ : (N:ℤ) ∣ g*z-3*y := by
    rw [show (g:ℤ)*z-3*y=(g+y*z)*z-y*(z^2+3) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left hr _) (dvd_mul_of_dvd_right h0 _)
  have hh' : (g:ℤ)^2+3*y^2=N*h := by exact_mod_cast hh
  refine ⟨h,u,?_,hh,hu.symm,?_⟩
  · by_contra! he
    rw [show h=0 by omega,mul_zero] at hh
    have := pow_pos hg 2
    omega
  linear_combination (g:ℤ)^2*hz - 3*hh' - ((g:ℤ)*z+3*y+N*u)*hu

lemma vanish (hg : 0 < g) (hh : 0 < h) (hg' : g ≤ y)
    (he : g^2+3*y^2=N*h) (hd : (N:ℤ)*d=3*h+6*y*u)
    (hz : 9*(h:ℤ)^2-12*g^2*d=0) : N ≤ 64*g^4*h^2 := by
  have he' : (g:ℤ)^2+3*y^2=N*h := by exact_mod_cast he
  have h1 : (y:ℤ)*(3*h*y-8*g^2*u) = 3*h*(g:ℤ)^2 := by
    apply mul_left_cancel₀ (by decide : (9:ℤ) ≠ 0)
    linear_combination (N:ℤ)*hz + (12*(g:ℤ)^2)*hd + (9*(h:ℤ))*he'
  have h2 : (y:ℤ) ∣ 3*h*(g:ℤ)^2 := ⟨_,h1.symm⟩
  have h3 : y ≤ 3*h*g^2 := Nat.le_of_dvd (by positivity) (by exact_mod_cast h2)
  have h4 : N*h ≤ 4*y^2 := by linarith only [he,Nat.pow_le_pow_left hg' 2]
  linarith only [h4,Nat.pow_le_pow_left h3 2,Nat.le_mul_of_pos_right N hh,Nat.zero_le (g^4*h^2)]

lemma compare (hW : W ∣ N) (hW' : W ∣ P)
    (hu : (N:ℤ)*d=3*h+6*y*u) (he : g^2+3*y^2=N*h)
    (hv : d+u^2=4*P*(g:ℤ)^3) :
    (W:ℤ) ∣ 9*(h:ℤ)^2-12*g^2*d := by
  have h0 : (W:ℤ) ∣ (N:ℤ) := by exact_mod_cast hW
  have h1 : (W:ℤ) ∣ (P:ℤ) := by exact_mod_cast hW'
  have he' : (g:ℤ)^2+3*y^2=N*h := by exact_mod_cast he
  have ht : 9*(h:ℤ)^2-12*g^2*d=
      N*(6*h*d-N*d^2+12*h*u^2)-P*(48*(g:ℤ)^5) := by
    linear_combination ((N:ℤ)*d-3*h+6*y*u)*hu + 12*u^2*he' - 12*(g:ℤ)^2*hv
  rw [ht]
  exact dvd_sub (dvd_mul_of_dvd_left h0 _) (dvd_mul_of_dvd_left h1 _)



lemma compare_bound (hg : 0 < g) (hh : 0 < h) (hg' : g ≤ y)
    (hW : W ∣ N) (hW' : W ∣ P)
    (hu : (N:ℤ)*d=3*h+6*y*u) (he : g^2+3*y^2=N*h)
    (hv : d+u^2=4*P*(g:ℤ)^3) (hn : 0<N) :
    W ≤ 64*g^4*h^2 ∨ W ≤ 32*g^2*d.natAbs := by
  by_cases hz : 9*(h:ℤ)^2-12*g^2*d=0
  · exact .inl ((Nat.le_of_dvd hn hW).trans (vanish hg hh hg' he hu hz))
  have ht := Int.natAbs_dvd_natAbs.mpr (compare hW hW' hu he hv)
  have ha := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) ht
  have hb := ha.trans (Int.natAbs_sub_le _ _)
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hb
  have h9 : (9:ℤ).natAbs=9 := rfl
  have h12 : (12:ℤ).natAbs=12 := rfl
  have hx := Nat.le_mul_of_pos_left (h^2) (pow_pos hg 4)
  rw [show 64*g^4*h^2=64*(g^4*h^2) by ring,show 32*g^2*d.natAbs=32*(g^2*d.natAbs) by ring]
  rw [h9,h12,mul_assoc 12] at hb
  omega

lemma size (hp : 0 < p) (hy : g ≤ y) (hy' : y ≤ p*g)
    (hz : z.natAbs=2*p+1) (he : g^2+3*y^2=N*h)
    (hu : (N:ℤ)*u=g*z-3*y) :
    N*h ≤ 4*y^2 ∧ N*(3*(h:ℤ)+6*y*u).natAbs ≤ 48*y*g*p := by
  have hh : N*h ≤ 4*y^2 := by linarith only [he,Nat.pow_le_pow_left hy 2]
  have hm : N*u.natAbs ≤ 6*p*g := by
    have h1 := Int.natAbs_sub_le ((g:ℤ)*z) (3*y)
    rw [← hu,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,
      Int.natAbs_natCast,hz,Int.natAbs_natCast,show (3:ℤ).natAbs=3 by rfl] at h1
    linarith only [h1,hy',Nat.le_mul_of_pos_left g hp,Nat.zero_le (p*g)]
  refine ⟨hh,?_⟩
  have h1 := Int.natAbs_add_le (3*(h:ℤ)) (6*y*u)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at h1
  rw [show (3:ℤ).natAbs=3 by rfl,show (6:ℤ).natAbs=6 by rfl] at h1
  linarith only [Nat.mul_le_mul_left N h1,hh,Nat.mul_le_mul_left y hy',Nat.mul_le_mul_left y hm]


end SmallRows.Dual

end RedBOneOutsideHighValuationAux
