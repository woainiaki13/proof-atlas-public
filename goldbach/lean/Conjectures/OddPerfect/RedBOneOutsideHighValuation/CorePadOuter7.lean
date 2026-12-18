import Conjectures.OddPerfect.RedBEulerTopThreeProduct
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Base
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreEmptyFourB
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreGridUp01
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreOrbit0
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreOrbit2
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.NormNum

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Supply
variable {s q G : ℕ}

private lemma below43 : ∀ r : Fin 43, (r.val).Prime → 3 ≤ r.val →
    r.val=3 ∨ r.val=5 ∨ r.val=7 ∨ r.val=11 ∨ r.val=13 ∨ r.val=17 ∨ r.val=19 ∨ r.val=23 ∨ r.val=29 ∨ r.val=31 ∨ r.val=37 ∨ r.val=41 := by
  decide

lemma Small.locate43 (d : Small s q G) (ho : Odd s) {p : ℕ}
    (hp : p ∈ s.primeFactors) (hl : p < 43) : Allowed s q p := by
  have hh := Nat.prime_of_mem_primeFactors hp
  have h3 := odd_prime_ge_three hh (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
  have h : p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 := below43 ⟨p,hl⟩ hh h3
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact d.p3 hp
  · exact d.p5 hp
  · exact d.p7 hp
  · exact d.p11 hp
  · exact d.p13 hp
  · exact d.p17 hp
  · exact d.p19 hp
  · exact d.p23 hp
  · exact d.p29 hp
  · exact d.p31 hp
  · exact d.p37 hp
  · exact d.p41 hp

private lemma below97 : ∀ r : Fin 97, (r.val).Prime → 3 ≤ r.val →
    r.val=3 ∨ r.val=5 ∨ r.val=7 ∨ r.val=11 ∨ r.val=13 ∨ r.val=17 ∨ r.val=19 ∨ r.val=23 ∨ r.val=29 ∨ r.val=31 ∨ r.val=37 ∨ r.val=41 ∨ r.val=43 ∨ r.val=47 ∨ r.val=53 ∨ r.val=59 ∨ r.val=61 ∨ r.val=67 ∨ r.val=71 ∨ r.val=73 ∨ r.val=79 ∨ r.val=83 ∨ r.val=89 := by
  decide

lemma Small.locate97 (d : Small s q G) (ho : Odd s) (hx : Special q) {p : ℕ}
    (hp : p ∈ s.primeFactors) (hl : p < 97) : Allowed s q p := by
  have hh := Nat.prime_of_mem_primeFactors hp
  have h3 := odd_prime_ge_three hh (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
  have h : p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 ∨ p=67 ∨ p=71 ∨ p=73 ∨ p=79 ∨ p=83 ∨ p=89 := below97 ⟨p,hl⟩ hh h3
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact d.p3 hp
  · exact d.p5 hp
  · exact d.p7 hp
  · exact d.p11 hp
  · exact d.p13 hp
  · exact d.p17 hp
  · exact d.p19 hp
  · exact d.p23 hp
  · exact d.p29 hp
  · exact d.p31 hp
  · exact d.p37 hp
  · exact d.p41 hp
  · rcases hx with rfl|rfl|rfl
    · exact d.p43_13 hp
    · exact d.p43_61 hp
    · exact d.p43_97 hp
  · rcases hx with rfl|rfl|rfl
    · exact d.p47_13 hp
    · exact d.p47_61 hp
    · exact d.p47_97 hp
  · rcases hx with rfl|rfl|rfl
    · exact d.p53_13 hp
    · exact d.p53_61 hp
    · exact d.p53_97 hp
  · rcases hx with rfl|rfl|rfl
    · exact d.p59_13 hp
    · exact d.p59_61 hp
    · exact d.p59_97 hp
  · rcases hx with rfl|rfl|rfl
    · exact d.p61_13 hp
    · exact (d.avoid hp rfl).elim
    · exact d.p61_97 hp
  · rcases hx with rfl|rfl|rfl
    · exact d.p67_13 hp
    · exact d.p67_61 hp
    · exact d.p67_97 hp
  · rcases hx with rfl|rfl|rfl
    · exact d.p71_13 hp
    · exact d.p71_61 hp
    · exact d.p71_97 hp
  · rcases hx with rfl|rfl|rfl
    · exact d.p73_13 hp
    · exact d.p73_61 hp
    · exact d.p73_97 hp
  · rcases hx with rfl|rfl|rfl
    · exact d.p79_13 hp
    · exact d.p79_61 hp
    · exact d.p79_97 hp
  · rcases hx with rfl|rfl|rfl
    · exact d.p83_13 hp
    · exact d.p83_61 hp
    · exact d.p83_97 hp
  · rcases hx with rfl|rfl|rfl
    · exact d.p89_13 hp
    · exact d.p89_61 hp
    · exact d.p89_97 hp


end Supply

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux.Empty.Coupled
open PairBudget Outside

structure Gate where
  n : ℕ
  d : ℕ
  row : Mix

def selfGate (n : ℕ) (v : Mix) : Gate := ⟨n,n,times 119 v⟩

def center : Mix :=
  ⟨⟨0,0,0,0,15,0,0,0⟩,⟨0,0,15,15,0,0,0,2464⟩,
    ⟨0,0,0,226,0,140,0,0⟩,⟨15,240,17,0,17,0,0,0⟩⟩

def paid : Mix := join (times 7 center) (join (times 240 drow) (times 15 baseQ))
def capL : Mix := ⟨empty,⟨2,0,0,0,0,0,0,1⟩,⟨0,0,0,0,1,0,0,0⟩,empty⟩
def capR : Mix := ⟨empty,⟨4,0,0,0,0,0,0,1⟩,⟨0,0,1,0,0,0,0,0⟩,empty⟩
def xCap : List Gate := [selfGate 1 capL]
def yCap : List Gate := [selfGate 1 capR]

def compareRow (b : Bool) (i j c h : ℕ) : Mix :=
  ⟨⟨0,0,ev b i 0,ev b 0 i,0,0,0,0⟩,⟨ev b j 0,ev b 0 j,0,0,0,0,0,c⟩,
    empty,⟨0,0,0,0,0,h,0,0⟩⟩
def compareX (b : Bool) (i j c h : ℕ) : Mix :=
  ⟨empty,⟨ev b j 0,ev b 0 j,0,0,0,0,0,c⟩,⟨0,0,0,0,i,0,0,0⟩,⟨0,0,0,0,0,h,0,0⟩⟩
def xDual (b : Bool) : List Gate :=
  [⟨1,1,join (times 119 capL) (times 70 (compareRow b 10 11 56 14))⟩,
   ⟨1,1,join (times 119 capL) (times 245 (compareRow b 1 1 12 4))⟩,
   selfGate 2 (compareX b 2 1 3 0),selfGate 1 (compareX b 1 0 12 3)]
def xStrong (b : Bool) : List Gate :=
  [⟨3,3,join (times 357 capL) (times 196 (compareRow b 5 6 125 15))⟩,
   selfGate 19 (compareX b 19 2 408 114)]

def xpow (k : ℕ) : Mix := ⟨empty,⟨0,0,0,0,1,0,0,0⟩,⟨0,0,0,0,k+1,0,0,0⟩,empty⟩
def xtiny : Mix := ⟨empty,⟨0,0,0,0,0,0,0,1⟩,⟨0,0,0,0,1,0,0,0⟩,⟨0,2,0,0,0,0,0,0⟩⟩
def xdig (k : ℕ) : Mix :=
  ⟨empty,⟨0,0,0,0,0,2,0,3*k+6⟩,⟨0,0,0,0,1,0,0,0⟩,⟨0,0,0,0,0,2*k-1,0,0⟩⟩
def xpay : Mix := ⟨empty,empty,⟨0,0,0,0,0,1,0,0⟩,⟨0,1,0,0,0,0,0,0⟩⟩
def clipRow (b : Bool) (i j c h : ℕ) : Gate :=
  ⟨0,0,join (times 7 (compareRow b i j c h)) (times h (join g7 (times 7 xpay)))⟩
def xClip (b : Bool) : List Gate :=
  [clipRow b 10 11 56 14,clipRow b 1 1 12 4,
    selfGate 2 (compareX b 2 1 3 0),selfGate 1 (compareX b 1 0 12 3)]
def xClipped (b : Bool) : List Gate :=
  [clipRow b 5 6 125 15,selfGate 19 (compareX b 19 2 408 114)]
def xLow (k : ℕ) : List Gate :=
  [selfGate (k+1) (xpow k),⟨1,1,join (times 119 xtiny) (times 34 g7)⟩,
   ⟨1,1,join (times 119 (xdig k)) (times (17*(2*k-1)-140) (join g7 (times 7 xpay)))⟩]
def yHigh (n K : ℕ) : List Gate :=
  [selfGate (n+1) (powI (n+1)),⟨1,1,join (times 119 below) (times 68 g7)⟩,
   ⟨1,1,join (times 119 (digit n K)) (times (17*(4*n-1)-226) (join g7 (times 7 cofac)))⟩]

def domain (x y u m e : ℕ) : Mix :=
  ⟨empty,⟨0,0,0,0,0,0,0,e⟩,⟨0,0,y,0,x,0,0,0⟩,⟨0,0,0,0,0,0,u,m⟩⟩
def direct (z x y u m e : ℕ) : Mix :=
  join (domain x y u m e) (join (times u boundU) (times m (boundM z)))
def xSide (z k : ℕ) : List Gate :=
  xLow k ++ [selfGate 1 (direct z 1 0 2 0 1),selfGate 1 (direct z 1 0 0 2 1)]
def ySide (z n K : ℕ) : List Gate :=
  yHigh n K ++ [selfGate 3 (direct z 0 3 4 4 3)]
def ySplit (z n K m : ℕ) : List Gate :=
  yHigh n K ++ [selfGate (m+1) (direct z 0 (m+1) 4 0 (m+1)),
    selfGate (3-m) (direct z 0 (3-m) 0 4 (3-m))]
def combo (z : ℕ) : List Gate := [⟨3,1,times 119 (direct z 2 3 4 4 5)⟩]

inductive First (z : ℕ) : List Gate → Prop
  | cap : First z xCap
  | dual (b : Bool) : First z (xDual b)
  | clip (b : Bool) : First z (xClip b)
  | clipped (b : Bool) : First z (xClipped b)
  | strong (b : Bool) : First z (xStrong b)
  | side (k : ℕ) : First z (xSide z k)

inductive Second (z : ℕ) : List Gate → Prop
  | cap : Second z yCap
  | side (n K : ℕ) (h : 2^25*n^12 ≤ 2^K) : Second z (ySide z n K)
  | split (n K m : ℕ) (h : 2^25*n^12 ≤ 2^K) (hm : m ≤ 2) : Second z (ySplit z n K m)

def passed (u v : Exp) (A : List Gate) : Prop := ∃ e ∈ A, Valid u v e.row
def mergeRow (s t : Gate) : Mix :=
  join (times (s.n*t.n) paid) (join (times t.d s.row) (times s.n t.row))
def joint (A B : List Gate) := A.flatMap fun s => if s.n=0 then [s.row] else B.map (mergeRow s)
def group (z k n K : ℕ) (A B : List Gate) :=
  (joint (xLow k) B ++ joint A (yHigh n K)) ++ joint A (combo z)
def test (m : Mix) : Bool :=
  decide (m.j.a ≤ m.i.a ∧ m.j.b ≤ m.i.b ∧ m.j.x ≤ m.i.x ∧ m.j.r ≤ m.i.r ∧
    m.j.d ≤ m.i.d ∧ m.j.h ≤ m.i.h ∧ m.j.e ≤ m.i.e ∧ m.j.k ≤ m.i.k)
def project (m : Mix) := (slack m.p m.t,slack m.t m.p)
def conclusions (u : Exp) (R : List Mix) := Grid.options u (R.map project)

structure Source (u v : Exp) (z : ℕ) : Prop where
  hu : ∀ t, 0 < val u t
  hv : ∀ t, 0 < val v t
  top : Valid u v paid
  one : ∀ {A}, First z A → passed u v A
  two : ∀ {B}, Second z B → passed u v B
  mixed : ∀ k n K, 2^25*n^12 ≤ 2^K →
    passed u v (xLow k) ∨ passed u v (yHigh n K) ∨ passed u v (combo z)

def Mixed (u : Exp) (z : ℕ) := ∃ v, Source u v z

variable {u v : Exp} {z : ℕ} {A B : List Gate}

private lemma ok {m : Mix} (h : test m=true) : Drops m := by
  rcases m with ⟨_,_,⟨_,_,_,_,_,_,_,_⟩,⟨_,_,_,_,_,_,_,_⟩⟩
  simp only [test,decide_eq_true_eq] at h
  simp only [Drops,add,slack]
  congr 1 <;> omega

lemma take_pair (hp : Valid u v paid) (ha : passed u v A) (hb : passed u v B) :
    ∃ e ∈ joint A B, Valid u v e := by
  obtain ⟨s,hs,h1⟩ := ha
  obtain ⟨t,ht,h2⟩ := hb
  by_cases h : s.n=0
  · exact ⟨s.row,List.mem_flatMap.mpr ⟨s,hs,by simp [h]⟩,h1⟩
  refine ⟨mergeRow s t,List.mem_flatMap.mpr ⟨s,hs,?_⟩,
    (hp.byNat (s.n*t.n)).plus ((h1.byNat t.d).plus (h2.byNat s.n))⟩
  simp only [h,↓reduceIte]
  exact List.mem_map.mpr ⟨t,ht,rfl⟩

lemma sealMix {R : List Mix} (d : Source u v z)
    (hr : R.all test=true) (h : ∃ m ∈ R, Valid u v m) : conclusions u R := by
  obtain ⟨m,hm,hv⟩ := h
  exact Grid.option_of_mem (List.mem_map.mpr ⟨m,hm,rfl⟩)
    (hv.accept d.hu d.hv (ok (List.all_eq_true.mp hr m hm)))

lemma Mixed.pair (d : Mixed u z) (ha : First z A) (hb : Second z B)
    (ht : (joint A B).all test=true) : conclusions u (joint A B) := by
  obtain ⟨v,hv⟩ := d
  exact sealMix hv ht (take_pair hv.top (hv.one ha) (hv.two hb))

lemma Mixed.both (d : Mixed u z) (ha : First z A) (hb : Second z B)
    (k n K : ℕ) (hK : 2^25*n^12 ≤ 2^K)
    (ht : (group z k n K A B).all test=true) : conclusions u (group z k n K A B) := by
  obtain ⟨v,hv⟩ := d
  apply sealMix hv ht
  rcases hv.mixed k n K hK with h|h|h
  · obtain ⟨e,he,hp⟩ := take_pair hv.top h (hv.two hb)
    exact ⟨e,List.mem_append.mpr (.inl (List.mem_append.mpr (.inl he))),hp⟩
  · obtain ⟨e,he,hp⟩ := take_pair hv.top (hv.one ha) h
    exact ⟨e,List.mem_append.mpr (.inl (List.mem_append.mpr (.inr he))),hp⟩
  obtain ⟨e,he,hp⟩ := take_pair hv.top (hv.one ha) h
  exact ⟨e,List.mem_append.mpr (.inr he),hp⟩

end RedBOneOutsideHighValuationAux.Empty.Coupled

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace SmallRows.Dual

variable {P N W y h g p a q i t : ℕ} {d z u : ℤ}

open PairBudget

lemma budget (hP : 0<P) (hn : 0<N) (hy : 0<y) (hp : 0<p) (hg : 0<g) (ha : 0<a)
    (h0 : N ≤ 2^2*y^2) (h1 : p^2 ≤ P*g) (h2 : P*y ≤ 2*a)
    (h3 : N^2 ≤ 2^6*y*g*p)
    (h4 : N^3 ≤ 2^10*g^4*y^4 ∨ N^3 ≤ 2^11*y*g^3*p ∨
      P ≤ 2^10*g^4*y^4 ∨ P ≤ 2^11*y*g^3*p) :
    (P*N)^10 ≤ 2^56*a^11*g^14 := by
  let v : Exp := ⟨P,N,y,p,g,a,2,1⟩
  have hv : ∀ t, 0 < val v t := by intro t;simp only [v,val];positivity
  have v0 : cmp v ⟨0,1,0,0,0,0,0,0⟩ ⟨0,0,2,0,0,0,2,0⟩ := by
    simpa only [v,PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm] using h0
  have v1 : cmp v ⟨0,0,0,2,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,0⟩ := by
    simpa only [v,PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] using h1
  have v2 : cmp v ⟨1,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,1,1,0⟩ := by
    simpa only [v,PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm] using h2
  have v3 : cmp v ⟨0,2,0,0,0,0,0,0⟩ ⟨0,0,1,1,1,0,6,0⟩ := by
    simpa only [v,PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h3
  have H : cmp v ⟨10,10,0,0,0,0,0,0⟩ ⟨0,0,0,0,14,11,56,0⟩ := by
    rcases h4 with h|h|h|h
    · have w : cmp v ⟨0,3,0,0,0,0,0,0⟩ ⟨0,0,4,0,4,0,10,0⟩ := by
        simpa only [v,PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h
      exact e5 hv 1 22 v2 3 v0 3 w 2 v1 4 v3 rfl
    · have w : cmp v ⟨0,3,0,0,0,0,0,0⟩ ⟨0,0,1,1,3,0,11,0⟩ := by
        simpa only [v,PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h
      exact e5 hv 1 22 v2 9 v0 3 w 2 v1 1 v3 rfl
    · have w : cmp v ⟨1,0,0,0,0,0,0,0⟩ ⟨0,0,4,0,4,0,10,0⟩ := by
        simpa only [v,PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h
      exact e4 hv 1 22 v2 3 w 5 v1 10 v3 rfl
    have w : cmp v ⟨1,0,0,0,0,0,0,0⟩ ⟨0,0,1,1,3,0,11,0⟩ := by
      simpa only [v,PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h
    exact e5 hv 1 22 v2 6 v0 3 w 5 v1 7 v3 rfl
  simpa only [v,PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_pow,mul_comm,mul_left_comm,mul_assoc] using H

set_option maxHeartbeats 2600000 in
lemma lifted (hp : 0 < p) (ha : 0 < a) (hg : 0<g) (hP : 0<P)
    (hn : 0<N) (hnP : N ∣ P) (hy : g ≤ y) (hy' : y ≤ p*g)
    (hbig : P*y ≤ 2*a) (hsmall : p^2 ≤ P*g) (hn' : N ≤ 32*p*g)
    (hz : z^2+3=4*(P:ℤ)*g) (hs : z.natAbs=2*p+1)
    (hr : (N:ℤ) ∣ g+(y:ℤ)*z)
    (hcmp : P ∣ N^2 ∨ N^2 ∣ P) (hcmp' : ∀ v : ℕ, P=N^2*v → N ∣ v ∨ v ∣ N) :
    (P*N)^10 ≤ 2^56*a^11*g^14 ∨ P*N ≤ 2^12*a*g^4 := by
  obtain ⟨h,u,hh,he,hu,hv⟩ := residue hnP hz hr hg
  obtain ⟨hm,hb⟩ := size hp hy hy' hs he hu
  let D := 3*(h:ℤ)+6*y*u
  change N*D.natAbs ≤ _ at hb
  by_cases hd : D=0
  · right
    have hy2 : (y:ℤ) ∣ 3*(g:ℤ)^2 := by
      have he' : (g:ℤ)^2+3*y^2=N*h := by exact_mod_cast he
      refine ⟨-6*(N:ℤ)*u-9*y,?_⟩
      unfold D at hd
      linear_combination 3*he' + (N:ℤ)*hd
    have hy3 : y ≤ 3*g^2 := Nat.le_of_dvd (by positivity) (by exact_mod_cast hy2)
    have hn1 := (Nat.le_mul_of_pos_right N hh).trans hm
    have hn2 : N ≤ 36*g^4 := by linarith only [hn1,Nat.pow_le_pow_left hy3 2]
    have hp2 := (Nat.le_mul_of_pos_right P (lt_of_lt_of_le hg hy)).trans hbig
    linarith only [Nat.mul_le_mul hp2 hn2,Nat.zero_le (a*g^4)]
  obtain ⟨K,hK⟩ := hnP
  have ht : D+(N:ℤ)*u^2=4*K*(g:ℤ)^3 := by
    apply mul_left_cancel₀ (by exact_mod_cast hn.ne' : (N:ℤ)≠0)
    unfold D
    rw [hK] at hv
    push_cast at hv
    linarith only [hv]
  rcases hcmp with hcmp|hcmp
  · right
    have hk : K ∣ N := by
      rw [hK,sq] at hcmp
      exact Nat.dvd_of_mul_dvd_mul_left hn hcmp
    have hkD : (K:ℤ) ∣ D := by
      rw [show D=4*K*(g:ℤ)^3-N*u^2 by linarith only [ht]]
      exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
        (dvd_mul_of_dvd_left (by exact_mod_cast hk : (K:ℤ) ∣ N) _)
    have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr hd) (Int.natAbs_dvd_natAbs.mpr hkD)
    rw [Int.natAbs_natCast] at hl
    have hpa : P ≤ 48*y*g*p := by rw [hK];exact (Nat.mul_le_mul_left _ hl).trans hb
    have hpa' : P*N ≤ 3072*a*g^3 := by
      linarith only [Nat.mul_le_mul hpa hn',Nat.mul_le_mul_left (y*g^2) hsmall,
        Nat.mul_le_mul_right (g^3) hbig]
    linarith only [hpa',Nat.mul_le_mul_left (a*g^3) hg,Nat.zero_le (a*g^3)]
  left
  obtain ⟨V,hV⟩ := hcmp
  have hk : K=N*V := Nat.eq_of_mul_eq_mul_left hn
    (hK.symm.trans (hV.trans (by ring)))
  have hnd : (N:ℤ) ∣ D := by
    refine ⟨4*V*(g:ℤ)^3-u^2,?_⟩
    rw [hk] at ht
    push_cast at ht
    linarith only [ht]
  obtain ⟨d,hd'⟩ := hnd
  have hdd : d+u^2=4*V*(g:ℤ)^3 := by
    apply mul_left_cancel₀ (by exact_mod_cast hn.ne' : (N:ℤ)≠0)
    rw [hk,hd'] at ht
    push_cast at ht
    linarith only [ht]
  have hnn : N^2 ≤ 2^6*y*g*p := by
    have ht := Nat.le_of_dvd (Int.natAbs_pos.mpr hd)
      (Int.natAbs_dvd_natAbs.mpr (show (N:ℤ) ∣ D from ⟨d,hd'⟩))
    rw [Int.natAbs_natCast] at ht
    linarith only [Nat.mul_le_mul_left N ht,hb,Nat.zero_le (y*g*p)]
  rw [hd',Int.natAbs_mul,Int.natAbs_natCast] at hb
  have hnn' := (Nat.le_mul_of_pos_right N hh).trans hm
  apply budget hP hn (lt_of_lt_of_le hg hy) hp hg ha hnn' hsmall hbig hnn
  have hh' {W : ℕ} (hw : W ∣ N) (hw' : W ∣ V) :
      W*N^2 ≤ 2^10*g^4*y^4 ∨ W*N^2 ≤ 2^11*y*g^3*p := by
    rcases compare_bound hg hh hy hw hw' hd'.symm he hdd hn with h|h
    · left
      linarith only [Nat.mul_le_mul_right (N^2) h,Nat.mul_le_mul_left (g^4) (Nat.pow_le_pow_left hm 2)]
    right
    linarith only [Nat.mul_le_mul_right (N^2) h,Nat.mul_le_mul_left (g^2) hb,Nat.zero_le (y*g^3*p)]
  rcases hcmp' V hV with h|h
  · rcases hh' (dvd_refl _) h with h1|h1
    · exact .inl (by linarith only [h1])
    exact .inr (.inl (by linarith only [h1]))
  refine .inr (.inr ?_)
  rw [hV,mul_comm (N^2)]
  exact hh' h (dvd_refl _)


end SmallRows.Dual

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux.Empty.PadOuter
variable {p r N Y j : ℕ}

set_option maxHeartbeats 4400000 in
private lemma stage2_1 (hp : 0<p) (hr : 0<r)
    (hd : N ∣ Y^2) (h5 : p^5 ≡ 1 [MOD Y]) (hr5 : r^5 ≡ 1 [MOD N])
    (hrow : Y ∣ p^4+p^3+p^2+p+1) (hu : IsUnit (5:ZMod N)) (he : p^1 ≡ r [MOD Y]) :
    N ≤ 2^7*p^5 ∨ N ≤ 2^7*p^3*r := by
  obtain ⟨v,hv,hv5,hvj,_⟩ := Five.roots hp hr (by decide : 1 ≤ 1) (by decide) hd h5 hr5 he
  have hh : v^1*(6-1*(v^5)^1) = 5^1 := by
    linear_combination (-5-4*v^1-3*v^2-2*v^3-1*v^4)*hv
  have hv' : (p:ZMod N)^1*(6-1*((p:ZMod N)^5)^1) = 5^1*r := by
    rw [← hv5,← hvj]
    linear_combination (r:ZMod N)*hh
  have hs := (ZMod.natCast_eq_zero_iff _ N).mpr (hd.trans (pow_dvd_pow_of_dvd hrow 2))
  push_cast at hs
  have h0 : (↑(1*p^0+1*p^0*r+2*p^1*r+3*p^2*r+4*p^3*r:ℕ):ZMod N)=↑(1*p^2+2*p^3+3*p^4:ℕ) := by
    apply (hu.pow 1).mul_left_cancel
    push_cast
    linear_combination -(1+2*(p:ZMod N)^1+3*(p:ZMod N)^2+4*(p:ZMod N)^3)*hv' - (-5+4*(p:ZMod N)^1)*hs
  have h1 : (↑(1*p^4+13*p^0*r+6*p^1*r:ℕ):ZMod N)=↑(3*p^0+20*p^1+13*p^2+6*p^3+4*p^5+1*p^2*r+8*p^3*r:ℕ) := by
    apply (hu.pow 1).mul_left_cancel
    push_cast
    linear_combination -(13+6*(p:ZMod N)^1-1*(p:ZMod N)^2-8*(p:ZMod N)^3)*hv' - (15-8*(p:ZMod N)^1)*hs
  have hn : 1*p^0+1*p^0*r+2*p^1*r+3*p^2*r+4*p^3*r ≠ 1*p^2+2*p^3+3*p^4 ∨
      1*p^4+13*p^0*r+6*p^1*r ≠ 3*p^0+20*p^1+13*p^2+6*p^3+4*p^5+1*p^2*r+8*p^3*r := by
    by_contra! h
    have hA := congrArg (fun n : ℕ => (n:ℤ)) h.1
    have hB := congrArg (fun n : ℕ => (n:ℤ)) h.2
    push_cast at hA hB
    have heq : 16*((p:ℤ)^4+p^3+p^2+p+1)^2 = 0 := by
      linear_combination (13+6*(p:ℤ)^1-1*(p:ℤ)^2-8*(p:ℤ)^3)*hA - (1+2*(p:ℤ)^1+3*(p:ℤ)^2+4*(p:ℤ)^3)*hB
    exact (by positivity : 16*((p:ℤ)^4+p^3+p^2+p+1)^2 ≠ 0) heq
  have hp' : ∀ k : ℕ, k ≤ 5 → p^k ≤ p^5 := fun _ h => Nat.pow_le_pow_right hp h
  have hr' : ∀ k : ℕ, k ≤ 3 → p^k*r ≤ p^3*r :=
    fun _ h => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp h)
  by_contra! hx
  rcases hn with h|h
  · linarith only [Five.size h0 h,hx.1,hx.2,Nat.zero_le (p^5),Nat.zero_le (p^3*r),
      hp' 0 (by decide),hp' 2 (by decide),hp' 3 (by decide),hp' 4 (by decide),hr' 0 (by decide),hr' 1 (by decide),hr' 2 (by decide),hr' 3 (by decide)]
  · linarith only [Five.size h1 h,hx.1,hx.2,Nat.zero_le (p^5),Nat.zero_le (p^3*r),
      hp' 0 (by decide),hp' 1 (by decide),hp' 2 (by decide),hp' 3 (by decide),hp' 4 (by decide),hp' 5 (by decide),hr' 0 (by decide),hr' 1 (by decide),hr' 2 (by decide),hr' 3 (by decide)]

set_option maxHeartbeats 4400000 in
private lemma stage2_2 (hp : 0<p) (hr : 0<r)
    (hd : N ∣ Y^2) (h5 : p^5 ≡ 1 [MOD Y]) (hr5 : r^5 ≡ 1 [MOD N])
    (hrow : Y ∣ p^4+p^3+p^2+p+1) (hu : IsUnit (5:ZMod N)) (he : p^2 ≡ r [MOD Y]) :
    N ≤ 2^7*p^5 ∨ N ≤ 2^7*p^3*r := by
  obtain ⟨v,hv,hv5,hvj,_⟩ := Five.roots hp hr (by decide : 1 ≤ 2) (by decide) hd h5 hr5 he
  have hh : v^2*(7-2*(v^5)^1) = 5^1 := by
    linear_combination (-5-10*v^1-8*v^2-6*v^3-4*v^4-2*v^5)*hv
  have hv' : (p:ZMod N)^2*(7-2*((p:ZMod N)^5)^1) = 5^1*r := by
    rw [← hv5,← hvj]
    linear_combination (r:ZMod N)*hh
  have hs := (ZMod.natCast_eq_zero_iff _ N).mpr (hd.trans (pow_dvd_pow_of_dvd hrow 2))
  push_cast at hs
  have h0 : (↑(1*p^4+2*p^5:ℕ):ZMod N)=↑(2*p^1+1*p^2+1*p^0*r+2*p^1*r+3*p^2*r+4*p^3*r:ℕ) := by
    apply (hu.pow 1).mul_left_cancel
    push_cast
    linear_combination -(-1-2*(p:ZMod N)^1-3*(p:ZMod N)^2-4*(p:ZMod N)^3)*hv' - (10*(p:ZMod N)^1-8*(p:ZMod N)^2)*hs
  have h1 : (↑(4*p^0+2*p^1+1*p^2+4*p^5+1*p^0*r+2*p^1*r+3*p^2*r:ℕ):ZMod N)=↑(1*p^4+6*p^3*r:ℕ) := by
    apply (hu.pow 1).mul_left_cancel
    push_cast
    linear_combination -(1+2*(p:ZMod N)^1+3*(p:ZMod N)^2-6*(p:ZMod N)^3)*hv' - (-20+30*(p:ZMod N)^1-12*(p:ZMod N)^2)*hs
  have hn : 1*p^4+2*p^5 ≠ 2*p^1+1*p^2+1*p^0*r+2*p^1*r+3*p^2*r+4*p^3*r ∨
      4*p^0+2*p^1+1*p^2+4*p^5+1*p^0*r+2*p^1*r+3*p^2*r ≠ 1*p^4+6*p^3*r := by
    by_contra! h
    have hA := congrArg (fun n : ℕ => (n:ℤ)) h.1
    have hB := congrArg (fun n : ℕ => (n:ℤ)) h.2
    push_cast at hA hB
    have heq : 4*((p:ℤ)^4+p^3+p^2+p+1)^2 = 0 := by
      linear_combination (1+2*(p:ℤ)^1+3*(p:ℤ)^2-6*(p:ℤ)^3)*hA - (-1-2*(p:ℤ)^1-3*(p:ℤ)^2-4*(p:ℤ)^3)*hB
    exact (by positivity : 4*((p:ℤ)^4+p^3+p^2+p+1)^2 ≠ 0) heq
  have hp' : ∀ k : ℕ, k ≤ 5 → p^k ≤ p^5 := fun _ h => Nat.pow_le_pow_right hp h
  have hr' : ∀ k : ℕ, k ≤ 3 → p^k*r ≤ p^3*r :=
    fun _ h => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp h)
  by_contra! hx
  rcases hn with h|h
  · linarith only [Five.size h0 h,hx.1,hx.2,Nat.zero_le (p^5),Nat.zero_le (p^3*r),
      hp' 1 (by decide),hp' 2 (by decide),hp' 4 (by decide),hp' 5 (by decide),hr' 0 (by decide),hr' 1 (by decide),hr' 2 (by decide),hr' 3 (by decide)]
  · linarith only [Five.size h1 h,hx.1,hx.2,Nat.zero_le (p^5),Nat.zero_le (p^3*r),
      hp' 0 (by decide),hp' 1 (by decide),hp' 2 (by decide),hp' 4 (by decide),hp' 5 (by decide),hr' 0 (by decide),hr' 1 (by decide),hr' 2 (by decide),hr' 3 (by decide)]

set_option maxHeartbeats 4400000 in
private lemma stage2_3 (hp : 0<p) (hr : 0<r)
    (hd : N ∣ Y^2) (h5 : p^5 ≡ 1 [MOD Y]) (hr5 : r^5 ≡ 1 [MOD N])
    (hrow : Y ∣ p^4+p^3+p^2+p+1) (hu : IsUnit (5:ZMod N)) (he : p^3 ≡ r [MOD Y]) :
    N ≤ 2^7*p^5 ∨ N ≤ 2^7*p^3*r := by
  obtain ⟨v,hv,hv5,hvj,_⟩ := Five.roots hp hr (by decide : 1 ≤ 3) (by decide) hd h5 hr5 he
  have hh : v^3*(8-3*(v^5)^1) = 5^1 := by
    linear_combination (-5-10*v^1-15*v^2-12*v^3-9*v^4-6*v^5-3*v^6)*hv
  have hv' : (p:ZMod N)^3*(8-3*((p:ZMod N)^5)^1) = 5^1*r := by
    rw [← hv5,← hvj]
    linear_combination (r:ZMod N)*hh
  have hs := (ZMod.natCast_eq_zero_iff _ N).mpr (hd.trans (pow_dvd_pow_of_dvd hrow 2))
  push_cast at hs
  have h0 : (↑(3*p^0+3*p^1+6*p^2+4*p^3+2*p^4+2*p^5+2*p^0*r+4*p^1*r+1*p^2*r+3*p^3*r:ℕ):ZMod N)=↑(0:ℕ) := by
    apply (hu.pow 1).mul_left_cancel
    push_cast
    linear_combination -(2+4*(p:ZMod N)^1+1*(p:ZMod N)^2+3*(p:ZMod N)^3)*hv' - (-15+15*(p:ZMod N)^1-15*(p:ZMod N)^2+9*(p:ZMod N)^3)*hs
  have h1 : (↑(5*p^2*r:ℕ):ZMod N)=↑(3*p^0+2*p^5:ℕ) := by
    apply (hu.pow 1).mul_left_cancel
    push_cast
    linear_combination -(5*(p:ZMod N)^2)*hv' - (15-30*(p:ZMod N)^1+15*(p:ZMod N)^2)*hs
  have hn : 3*p^0+3*p^1+6*p^2+4*p^3+2*p^4+2*p^5+2*p^0*r+4*p^1*r+1*p^2*r+3*p^3*r ≠ 0 ∨
      5*p^2*r ≠ 3*p^0+2*p^5 := by
    by_contra! h
    have hA := congrArg (fun n : ℕ => (n:ℤ)) h.1
    have hB := congrArg (fun n : ℕ => (n:ℤ)) h.2
    push_cast at hA hB
    have heq : 6*((p:ℤ)^4+p^3+p^2+p+1)^2 = 0 := by
      linear_combination (5*(p:ℤ)^2)*hA - (2+4*(p:ℤ)^1+1*(p:ℤ)^2+3*(p:ℤ)^3)*hB
    exact (by positivity : 6*((p:ℤ)^4+p^3+p^2+p+1)^2 ≠ 0) heq
  have hp' : ∀ k : ℕ, k ≤ 5 → p^k ≤ p^5 := fun _ h => Nat.pow_le_pow_right hp h
  have hr' : ∀ k : ℕ, k ≤ 3 → p^k*r ≤ p^3*r :=
    fun _ h => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp h)
  by_contra! hx
  rcases hn with h|h
  · linarith only [Five.size h0 h,hx.1,hx.2,Nat.zero_le (p^5),Nat.zero_le (p^3*r),
      hp' 0 (by decide),hp' 1 (by decide),hp' 2 (by decide),hp' 3 (by decide),hp' 4 (by decide),hp' 5 (by decide),hr' 0 (by decide),hr' 1 (by decide),hr' 2 (by decide),hr' 3 (by decide)]
  · linarith only [Five.size h1 h,hx.1,hx.2,Nat.zero_le (p^5),Nat.zero_le (p^3*r),
      hp' 0 (by decide),hp' 5 (by decide),hr' 2 (by decide)]

set_option maxHeartbeats 4400000 in
private lemma stage2_4 (hp : 0<p) (hr : 0<r)
    (hd : N ∣ Y^2) (h5 : p^5 ≡ 1 [MOD Y]) (hr5 : r^5 ≡ 1 [MOD N])
    (hrow : Y ∣ p^4+p^3+p^2+p+1) (hu : IsUnit (5:ZMod N)) (he : p^4 ≡ r [MOD Y]) :
    N ≤ 2^7*p^5 ∨ N ≤ 2^7*p^3*r := by
  obtain ⟨v,hv,hv5,hvj,_⟩ := Five.roots hp hr (by decide : 1 ≤ 4) (by decide) hd h5 hr5 he
  have hh : v^4*(9-4*(v^5)^1) = 5^1 := by
    linear_combination (-5-10*v^1-15*v^2-20*v^3-16*v^4-12*v^5-8*v^6-4*v^7)*hv
  have hv' : (p:ZMod N)^4*(9-4*((p:ZMod N)^5)^1) = 5^1*r := by
    rw [← hv5,← hvj]
    linear_combination (r:ZMod N)*hh
  have hs := (ZMod.natCast_eq_zero_iff _ N).mpr (hd.trans (pow_dvd_pow_of_dvd hrow 2))
  push_cast at hs
  have h0 : (↑(4*p^3+3*p^4+2*p^5+1*p^0*r+2*p^1*r+8*p^2*r+4*p^3*r:ℕ):ZMod N)=↑(4*p^1:ℕ) := by
    apply (hu.pow 1).mul_left_cancel
    push_cast
    linear_combination -(1+2*(p:ZMod N)^1+8*(p:ZMod N)^2+4*(p:ZMod N)^3)*hv' - (20*(p:ZMod N)^1-40*(p:ZMod N)^2+16*(p:ZMod N)^4)*hs
  have h1 : (↑(5*p^1*r:ℕ):ZMod N)=↑(4*p^0+1*p^5:ℕ) := by
    apply (hu.pow 1).mul_left_cancel
    push_cast
    linear_combination -(5*(p:ZMod N)^1)*hv' - (20-40*(p:ZMod N)^1+20*(p:ZMod N)^2)*hs
  have hn : 4*p^3+3*p^4+2*p^5+1*p^0*r+2*p^1*r+8*p^2*r+4*p^3*r ≠ 4*p^1 ∨
      5*p^1*r ≠ 4*p^0+1*p^5 := by
    by_contra! h
    have hA := congrArg (fun n : ℕ => (n:ℤ)) h.1
    have hB := congrArg (fun n : ℕ => (n:ℤ)) h.2
    push_cast at hA hB
    have heq : 4*((p:ℤ)^4+p^3+p^2+p+1)^2 = 0 := by
      linear_combination (5*(p:ℤ)^1)*hA - (1+2*(p:ℤ)^1+8*(p:ℤ)^2+4*(p:ℤ)^3)*hB
    exact (by positivity : 4*((p:ℤ)^4+p^3+p^2+p+1)^2 ≠ 0) heq
  have hp' : ∀ k : ℕ, k ≤ 5 → p^k ≤ p^5 := fun _ h => Nat.pow_le_pow_right hp h
  have hr' : ∀ k : ℕ, k ≤ 3 → p^k*r ≤ p^3*r :=
    fun _ h => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp h)
  by_contra! hx
  rcases hn with h|h
  · linarith only [Five.size h0 h,hx.1,hx.2,Nat.zero_le (p^5),Nat.zero_le (p^3*r),
      hp' 1 (by decide),hp' 3 (by decide),hp' 4 (by decide),hp' 5 (by decide),hr' 0 (by decide),hr' 1 (by decide),hr' 2 (by decide),hr' 3 (by decide)]
  · linarith only [Five.size h1 h,hx.1,hx.2,Nat.zero_le (p^5),Nat.zero_le (p^3*r),
      hp' 0 (by decide),hp' 5 (by decide),hr' 1 (by decide)]

lemma stage2 (hp : 0<p) (hr : 0<r)
    (hd : N ∣ Y^2) (h5 : p^5 ≡ 1 [MOD Y]) (hr5 : r^5 ≡ 1 [MOD N])
    (hrow : Y ∣ p^4+p^3+p^2+p+1) (hu : IsUnit (5:ZMod N)) (hj : 1≤j)
    (hj4 : j≤4) (he : p^j ≡ r [MOD Y]) : N ≤ 2^7*p^5 ∨ N ≤ 2^7*p^3*r := by
  interval_cases j
  · exact stage2_1 hp hr hd h5 hr5 hrow hu he
  · exact stage2_2 hp hr hd h5 hr5 hrow hu he
  · exact stage2_3 hp hr hd h5 hr5 hrow hu he
  · exact stage2_4 hp hr hd h5 hr5 hrow hu he

end RedBOneOutsideHighValuationAux.Empty.PadOuter

namespace RedBOneOutsideHighValuationAux.Empty.PadOuter
variable {p r N Y j : ℕ}

set_option maxHeartbeats 4400000 in
private lemma stage4_1 (hp : 0<p) (hr : 0<r)
    (hd : N ∣ Y^4) (h5 : p^5 ≡ 1 [MOD Y]) (hr5 : r^5 ≡ 1 [MOD N])
    (hrow : Y ∣ p^4+p^3+p^2+p+1) (hu : IsUnit (5:ZMod N)) (he : p^1 ≡ r [MOD Y]) :
    N ≤ 2^15*p^10 ∨ N ≤ 2^15*p^6*r := by
  obtain ⟨v,hv,hv5,hvj,_⟩ := Five.roots hp hr (by decide : 1 ≤ 1) (by decide) hd h5 hr5 he
  have hh : v^1*(176-88*(v^5)^1+48*(v^5)^2-11*(v^5)^3) = 5^3 := by
    linear_combination (-125-324*v^1-546*v^2-740*v^3-855*v^4-840*v^5-732*v^6-568*v^7-385*v^8-220*v^9-110*v^10-44*v^11-11*v^12)*hv
  have hv' : (p:ZMod N)^1*(176-88*((p:ZMod N)^5)^1+48*((p:ZMod N)^5)^2-11*((p:ZMod N)^5)^3) = 5^3*r := by
    rw [← hv5,← hvj]
    linear_combination (r:ZMod N)*hh
  have hs := (ZMod.natCast_eq_zero_iff _ N).mpr (hd.trans (pow_dvd_pow_of_dvd hrow 4))
  push_cast at hs
  have h0 : (↑(16*p^0+156*p^1+231*p^2+184*p^3+20*p^2*r+240*p^3*r+390*p^4*r+252*p^5*r+103*p^6*r:ℕ):ZMod N)=↑(42*p^4+216*p^5+156*p^6+76*p^7+14*p^8+8*p^9+62*p^0*r+68*p^1*r:ℕ) := by
    apply (hu.pow 3).mul_left_cancel
    push_cast
    linear_combination -(-62-68*(p:ZMod N)^1+20*(p:ZMod N)^2+240*(p:ZMod N)^3+390*(p:ZMod N)^4+252*(p:ZMod N)^5+103*(p:ZMod N)^6)*hv' - (-2000-588*(p:ZMod N)^1+5445*(p:ZMod N)^2-2420*(p:ZMod N)^3-1760*(p:ZMod N)^5+1133*(p:ZMod N)^6)*hs
  have h1 : (↑(1330*p^0*r+1060*p^1*r+900*p^2*r+500*p^3*r+2070*p^5*r+515*p^6*r:ℕ):ZMod N)=↑(1*p^0+2250*p^1+1965*p^2+2020*p^3+1890*p^4+1068*p^5+2900*p^6+1360*p^7+630*p^8+360*p^9+206*p^10+475*p^4*r:ℕ) := by
    apply (hu.pow 3).mul_left_cancel
    push_cast
    linear_combination -(1330+1060*(p:ZMod N)^1+900*(p:ZMod N)^2+500*(p:ZMod N)^3-475*(p:ZMod N)^4+2070*(p:ZMod N)^5+515*(p:ZMod N)^6)*hv' - (125+46670*(p:ZMod N)^1-128865*(p:ZMod N)^2+140360*(p:ZMod N)^3-62315*(p:ZMod N)^4+110*(p:ZMod N)^5+5665*(p:ZMod N)^6)*hs
  have hn : 16*p^0+156*p^1+231*p^2+184*p^3+20*p^2*r+240*p^3*r+390*p^4*r+252*p^5*r+103*p^6*r ≠ 42*p^4+216*p^5+156*p^6+76*p^7+14*p^8+8*p^9+62*p^0*r+68*p^1*r ∨
      1330*p^0*r+1060*p^1*r+900*p^2*r+500*p^3*r+2070*p^5*r+515*p^6*r ≠ 1*p^0+2250*p^1+1965*p^2+2020*p^3+1890*p^4+1068*p^5+2900*p^6+1360*p^7+630*p^8+360*p^9+206*p^10+475*p^4*r := by
    by_contra! h
    have hA := congrArg (fun n : ℕ => (n:ℤ)) h.1
    have hB := congrArg (fun n : ℕ => (n:ℤ)) h.2
    push_cast at hA hB
    have heq : 21218*((p:ℤ)^4+p^3+p^2+p+1)^4 = 0 := by
      linear_combination (1330+1060*(p:ℤ)^1+900*(p:ℤ)^2+500*(p:ℤ)^3-475*(p:ℤ)^4+2070*(p:ℤ)^5+515*(p:ℤ)^6)*hA - (-62-68*(p:ℤ)^1+20*(p:ℤ)^2+240*(p:ℤ)^3+390*(p:ℤ)^4+252*(p:ℤ)^5+103*(p:ℤ)^6)*hB
    exact (by positivity : 21218*((p:ℤ)^4+p^3+p^2+p+1)^4 ≠ 0) heq
  have hp' : ∀ k : ℕ, k ≤ 10 → p^k ≤ p^10 := fun _ h => Nat.pow_le_pow_right hp h
  have hr' : ∀ k : ℕ, k ≤ 6 → p^k*r ≤ p^6*r :=
    fun _ h => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp h)
  by_contra! hx
  rcases hn with h|h
  · linarith only [Five.size h0 h,hx.1,hx.2,Nat.zero_le (p^10),Nat.zero_le (p^6*r),
      hp' 0 (by decide),hp' 1 (by decide),hp' 2 (by decide),hp' 3 (by decide),hp' 4 (by decide),hp' 5 (by decide),hp' 6 (by decide),hp' 7 (by decide),hp' 8 (by decide),hp' 9 (by decide),hr' 0 (by decide),hr' 1 (by decide),hr' 2 (by decide),hr' 3 (by decide),hr' 4 (by decide),hr' 5 (by decide),hr' 6 (by decide)]
  · linarith only [Five.size h1 h,hx.1,hx.2,Nat.zero_le (p^10),Nat.zero_le (p^6*r),
      hp' 0 (by decide),hp' 1 (by decide),hp' 2 (by decide),hp' 3 (by decide),hp' 4 (by decide),hp' 5 (by decide),hp' 6 (by decide),hp' 7 (by decide),hp' 8 (by decide),hp' 9 (by decide),hp' 10 (by decide),hr' 0 (by decide),hr' 1 (by decide),hr' 2 (by decide),hr' 3 (by decide),hr' 4 (by decide),hr' 5 (by decide),hr' 6 (by decide)]

set_option maxHeartbeats 4400000 in
private lemma stage4_2 (hp : 0<p) (hr : 0<r)
    (hd : N ∣ Y^4) (h5 : p^5 ≡ 1 [MOD Y]) (hr5 : r^5 ≡ 1 [MOD N])
    (hrow : Y ∣ p^4+p^3+p^2+p+1) (hu : IsUnit (5:ZMod N)) (he : p^2 ≡ r [MOD Y]) :
    N ≤ 2^15*p^10 ∨ N ≤ 2^15*p^6*r := by
  obtain ⟨v,hv,hv5,hvj,_⟩ := Five.roots hp hr (by decide : 1 ≤ 2) (by decide) hd h5 hr5 he
  have hh : v^2*(238-204*(v^5)^1+119*(v^5)^2-28*(v^5)^3) = 5^3 := by
    linear_combination (-125-500*v^1-1012*v^2-1548*v^3-1995*v^4-2240*v^5-2170*v^6-1876*v^7-1449*v^8-980*v^9-560*v^10-280*v^11-112*v^12-28*v^13)*hv
  have hv' : (p:ZMod N)^2*(238-204*((p:ZMod N)^5)^1+119*((p:ZMod N)^5)^2-28*((p:ZMod N)^5)^3) = 5^3*r := by
    rw [← hv5,← hvj]
    linear_combination (r:ZMod N)*hh
  have hs := (ZMod.natCast_eq_zero_iff _ N).mpr (hd.trans (pow_dvd_pow_of_dvd hrow 4))
  push_cast at hs
  have h0 : (↑(28*p^3+63*p^4+42*p^5+14*p^6+2*p^9+35*p^4*r+42*p^5*r+28*p^6*r:ℕ):ZMod N)=↑(7*p^0+14*p^1+3*p^8+7*p^0*r+18*p^1*r+30*p^2*r:ℕ) := by
    apply (hu.pow 3).mul_left_cancel
    push_cast
    linear_combination -(-7-18*(p:ZMod N)^1-30*(p:ZMod N)^2+35*(p:ZMod N)^4+42*(p:ZMod N)^5+28*(p:ZMod N)^6)*hv' - (875-1750*(p:ZMod N)^1-84*(p:ZMod N)^2+1120*(p:ZMod N)^3+980*(p:ZMod N)^5-1960*(p:ZMod N)^6+784*(p:ZMod N)^7)*hs
  have h1 : (↑(21*p^0+70*p^1+140*p^2+140*p^3+35*p^4+5*p^0*r+50*p^1*r+150*p^2*r+200*p^3*r+175*p^4*r+70*p^5*r:ℕ):ZMod N)=↑(42*p^5+70*p^6+40*p^7+15*p^8+10*p^9+4*p^10:ℕ) := by
    apply (hu.pow 3).mul_left_cancel
    push_cast
    linear_combination -(5+50*(p:ZMod N)^1+150*(p:ZMod N)^2+200*(p:ZMod N)^3+175*(p:ZMod N)^4+70*(p:ZMod N)^5)*hv' - (-2625+1750*(p:ZMod N)^1+560*(p:ZMod N)^2+3360*(p:ZMod N)^3-2240*(p:ZMod N)^4-2940*(p:ZMod N)^5+1960*(p:ZMod N)^6)*hs
  have hn : 28*p^3+63*p^4+42*p^5+14*p^6+2*p^9+35*p^4*r+42*p^5*r+28*p^6*r ≠ 7*p^0+14*p^1+3*p^8+7*p^0*r+18*p^1*r+30*p^2*r ∨
      21*p^0+70*p^1+140*p^2+140*p^3+35*p^4+5*p^0*r+50*p^1*r+150*p^2*r+200*p^3*r+175*p^4*r+70*p^5*r ≠ 42*p^5+70*p^6+40*p^7+15*p^8+10*p^9+4*p^10 := by
    by_contra! h
    have hA := congrArg (fun n : ℕ => (n:ℤ)) h.1
    have hB := congrArg (fun n : ℕ => (n:ℤ)) h.2
    push_cast at hA hB
    have heq : 112*((p:ℤ)^4+p^3+p^2+p+1)^4 = 0 := by
      linear_combination (5+50*(p:ℤ)^1+150*(p:ℤ)^2+200*(p:ℤ)^3+175*(p:ℤ)^4+70*(p:ℤ)^5)*hA - (-7-18*(p:ℤ)^1-30*(p:ℤ)^2+35*(p:ℤ)^4+42*(p:ℤ)^5+28*(p:ℤ)^6)*hB
    exact (by positivity : 112*((p:ℤ)^4+p^3+p^2+p+1)^4 ≠ 0) heq
  have hp' : ∀ k : ℕ, k ≤ 10 → p^k ≤ p^10 := fun _ h => Nat.pow_le_pow_right hp h
  have hr' : ∀ k : ℕ, k ≤ 6 → p^k*r ≤ p^6*r :=
    fun _ h => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp h)
  by_contra! hx
  rcases hn with h|h
  · linarith only [Five.size h0 h,hx.1,hx.2,Nat.zero_le (p^10),Nat.zero_le (p^6*r),
      hp' 0 (by decide),hp' 1 (by decide),hp' 3 (by decide),hp' 4 (by decide),hp' 5 (by decide),hp' 6 (by decide),hp' 8 (by decide),hp' 9 (by decide),hr' 0 (by decide),hr' 1 (by decide),hr' 2 (by decide),hr' 4 (by decide),hr' 5 (by decide),hr' 6 (by decide)]
  · linarith only [Five.size h1 h,hx.1,hx.2,Nat.zero_le (p^10),Nat.zero_le (p^6*r),
      hp' 0 (by decide),hp' 1 (by decide),hp' 2 (by decide),hp' 3 (by decide),hp' 4 (by decide),hp' 5 (by decide),hp' 6 (by decide),hp' 7 (by decide),hp' 8 (by decide),hp' 9 (by decide),hp' 10 (by decide),hr' 0 (by decide),hr' 1 (by decide),hr' 2 (by decide),hr' 3 (by decide),hr' 4 (by decide),hr' 5 (by decide)]

set_option maxHeartbeats 4400000 in
private lemma stage4_3 (hp : 0<p) (hr : 0<r)
    (hd : N ∣ Y^4) (h5 : p^5 ≡ 1 [MOD Y]) (hr5 : r^5 ≡ 1 [MOD N])
    (hrow : Y ∣ p^4+p^3+p^2+p+1) (hu : IsUnit (5:ZMod N)) (he : p^3 ≡ r [MOD Y]) :
    N ≤ 2^15*p^10 ∨ N ≤ 2^15*p^6*r := by
  obtain ⟨v,hv,hv5,hvj,_⟩ := Five.roots hp hr (by decide : 1 ≤ 3) (by decide) hd h5 hr5 he
  have hh : v^3*(312-351*(v^5)^1+216*(v^5)^2-52*(v^5)^3) = 5^3 := by
    linear_combination (-125-500*v^1-1250*v^2-2188*v^3-3127*v^4-3880*v^5-4260*v^6-4080*v^7-3504*v^8-2696*v^9-1820*v^10-1040*v^11-520*v^12-208*v^13-52*v^14)*hv
  have hv' : (p:ZMod N)^3*(312-351*((p:ZMod N)^5)^1+216*((p:ZMod N)^5)^2-52*((p:ZMod N)^5)^3) = 5^3*r := by
    rw [← hv5,← hvj]
    linear_combination (r:ZMod N)*hh
  have hs := (ZMod.natCast_eq_zero_iff _ N).mpr (hd.trans (pow_dvd_pow_of_dvd hrow 4))
  push_cast at hs
  have h0 : (↑(240*p^4+1336*p^5+964*p^6+424*p^7+119*p^8+10*p^9+51*p^10+200*p^3*r+1160*p^4*r+1336*p^5*r+884*p^6*r:ℕ):ZMod N)=↑(12*p^0+384*p^1+804*p^2+544*p^3+131*p^0*r+354*p^1*r+595*p^2*r:ℕ) := by
    apply (hu.pow 3).mul_left_cancel
    push_cast
    linear_combination -(-131-354*(p:ZMod N)^1-595*(p:ZMod N)^2+200*(p:ZMod N)^3+1160*(p:ZMod N)^4+1336*(p:ZMod N)^5+884*(p:ZMod N)^6)*hv' - (1500+42000*(p:ZMod N)^1-82500*(p:ZMod N)^2-11128*(p:ZMod N)^3+57460*(p:ZMod N)^4+2080*(p:ZMod N)^5+58240*(p:ZMod N)^6-114400*(p:ZMod N)^7+45968*(p:ZMod N)^8)*hs
  have h1 : (↑(24*p^0+68*p^6*r:ℕ):ZMod N)=↑(48*p^1+228*p^2+408*p^3+480*p^4+224*p^5+92*p^6+32*p^7+17*p^8+20*p^9+27*p^0*r+108*p^1*r+340*p^2*r+400*p^3*r+280*p^4*r+88*p^5*r:ℕ) := by
    apply (hu.pow 3).mul_left_cancel
    push_cast
    linear_combination -(-27-108*(p:ZMod N)^1-340*(p:ZMod N)^2-400*(p:ZMod N)^3-280*(p:ZMod N)^4-88*(p:ZMod N)^5+68*(p:ZMod N)^6)*hv' - (-3000+18000*(p:ZMod N)^1-13500*(p:ZMod N)^2-6576*(p:ZMod N)^3-4160*(p:ZMod N)^5+24960*(p:ZMod N)^6-18720*(p:ZMod N)^7+3536*(p:ZMod N)^8)*hs
  have hn : 240*p^4+1336*p^5+964*p^6+424*p^7+119*p^8+10*p^9+51*p^10+200*p^3*r+1160*p^4*r+1336*p^5*r+884*p^6*r ≠ 12*p^0+384*p^1+804*p^2+544*p^3+131*p^0*r+354*p^1*r+595*p^2*r ∨
      24*p^0+68*p^6*r ≠ 48*p^1+228*p^2+408*p^3+480*p^4+224*p^5+92*p^6+32*p^7+17*p^8+20*p^9+27*p^0*r+108*p^1*r+340*p^2*r+400*p^3*r+280*p^4*r+88*p^5*r := by
    by_contra! h
    have hA := congrArg (fun n : ℕ => (n:ℤ)) h.1
    have hB := congrArg (fun n : ℕ => (n:ℤ)) h.2
    push_cast at hA hB
    have heq : 3468*((p:ℤ)^4+p^3+p^2+p+1)^4 = 0 := by
      linear_combination (-27-108*(p:ℤ)^1-340*(p:ℤ)^2-400*(p:ℤ)^3-280*(p:ℤ)^4-88*(p:ℤ)^5+68*(p:ℤ)^6)*hA - (-131-354*(p:ℤ)^1-595*(p:ℤ)^2+200*(p:ℤ)^3+1160*(p:ℤ)^4+1336*(p:ℤ)^5+884*(p:ℤ)^6)*hB
    exact (by positivity : 3468*((p:ℤ)^4+p^3+p^2+p+1)^4 ≠ 0) heq
  have hp' : ∀ k : ℕ, k ≤ 10 → p^k ≤ p^10 := fun _ h => Nat.pow_le_pow_right hp h
  have hr' : ∀ k : ℕ, k ≤ 6 → p^k*r ≤ p^6*r :=
    fun _ h => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp h)
  by_contra! hx
  rcases hn with h|h
  · linarith only [Five.size h0 h,hx.1,hx.2,Nat.zero_le (p^10),Nat.zero_le (p^6*r),
      hp' 0 (by decide),hp' 1 (by decide),hp' 2 (by decide),hp' 3 (by decide),hp' 4 (by decide),hp' 5 (by decide),hp' 6 (by decide),hp' 7 (by decide),hp' 8 (by decide),hp' 9 (by decide),hp' 10 (by decide),hr' 0 (by decide),hr' 1 (by decide),hr' 2 (by decide),hr' 3 (by decide),hr' 4 (by decide),hr' 5 (by decide),hr' 6 (by decide)]
  · linarith only [Five.size h1 h,hx.1,hx.2,Nat.zero_le (p^10),Nat.zero_le (p^6*r),
      hp' 0 (by decide),hp' 1 (by decide),hp' 2 (by decide),hp' 3 (by decide),hp' 4 (by decide),hp' 5 (by decide),hp' 6 (by decide),hp' 7 (by decide),hp' 8 (by decide),hp' 9 (by decide),hr' 0 (by decide),hr' 1 (by decide),hr' 2 (by decide),hr' 3 (by decide),hr' 4 (by decide),hr' 5 (by decide),hr' 6 (by decide)]

set_option maxHeartbeats 4400000 in
private lemma stage4_4 (hp : 0<p) (hr : 0<r)
    (hd : N ∣ Y^4) (h5 : p^5 ≡ 1 [MOD Y]) (hr5 : r^5 ≡ 1 [MOD N])
    (hrow : Y ∣ p^4+p^3+p^2+p+1) (hu : IsUnit (5:ZMod N)) (he : p^4 ≡ r [MOD Y]) :
    N ≤ 2^15*p^10 ∨ N ≤ 2^15*p^6*r := by
  obtain ⟨v,hv,hv5,hvj,_⟩ := Five.roots hp hr (by decide : 1 ≤ 4) (by decide) hd h5 hr5 he
  have hh : v^4*(399-532*(v^5)^1+342*(v^5)^2-84*(v^5)^3) = 5^3 := by
    linear_combination (-125-500*v^1-1250*v^2-2500*v^3-3976*v^4-5404*v^5-6510*v^6-7020*v^7-6660*v^8-5688*v^9-4362*v^10-2940*v^11-1680*v^12-840*v^13-336*v^14-84*v^15)*hv
  have hv' : (p:ZMod N)^4*(399-532*((p:ZMod N)^5)^1+342*((p:ZMod N)^5)^2-84*((p:ZMod N)^5)^3) = 5^3*r := by
    rw [← hv5,← hvj]
    linear_combination (r:ZMod N)*hh
  have hs := (ZMod.natCast_eq_zero_iff _ N).mpr (hd.trans (pow_dvd_pow_of_dvd hrow 4))
  push_cast at hs
  have h0 : (↑(12*p^3+33*p^4+12*p^5+12*p^6+6*p^7+3*p^8+2*p^9+1*p^0*r+24*p^1*r+30*p^2*r+30*p^3*r+15*p^4*r+6*p^6*r:ℕ):ZMod N)=↑(12*p^0+12*p^1+6*p^2+6*p^5*r:ℕ) := by
    apply (hu.pow 3).mul_left_cancel
    push_cast
    linear_combination -(1+24*(p:ZMod N)^1+30*(p:ZMod N)^2+30*(p:ZMod N)^3+15*(p:ZMod N)^4-6*(p:ZMod N)^5+6*(p:ZMod N)^6)*hv' - (1500-4500*(p:ZMod N)^1+3750*(p:ZMod N)^2-1500*(p:ZMod N)^3+1476*(p:ZMod N)^4+2520*(p:ZMod N)^5-7560*(p:ZMod N)^6+6300*(p:ZMod N)^7-2520*(p:ZMod N)^8+504*(p:ZMod N)^9)*hs
  have h1 : (↑(20*p^1*r+30*p^6*r:ℕ):ZMod N)=↑(12*p^0+36*p^5+2*p^10:ℕ) := by
    apply (hu.pow 3).mul_left_cancel
    push_cast
    linear_combination -(20*(p:ZMod N)^1+30*(p:ZMod N)^6)*hv' - (1500-6000*(p:ZMod N)^1+9000*(p:ZMod N)^2-6000*(p:ZMod N)^3+1500*(p:ZMod N)^4+2520*(p:ZMod N)^5-10080*(p:ZMod N)^6+15120*(p:ZMod N)^7-10080*(p:ZMod N)^8+2520*(p:ZMod N)^9)*hs
  have hn : 12*p^3+33*p^4+12*p^5+12*p^6+6*p^7+3*p^8+2*p^9+1*p^0*r+24*p^1*r+30*p^2*r+30*p^3*r+15*p^4*r+6*p^6*r ≠ 12*p^0+12*p^1+6*p^2+6*p^5*r ∨
      20*p^1*r+30*p^6*r ≠ 12*p^0+36*p^5+2*p^10 := by
    by_contra! h
    have hA := congrArg (fun n : ℕ => (n:ℤ)) h.1
    have hB := congrArg (fun n : ℕ => (n:ℤ)) h.2
    push_cast at hA hB
    have heq : 12*((p:ℤ)^4+p^3+p^2+p+1)^4 = 0 := by
      linear_combination (20*(p:ℤ)^1+30*(p:ℤ)^6)*hA - (1+24*(p:ℤ)^1+30*(p:ℤ)^2+30*(p:ℤ)^3+15*(p:ℤ)^4-6*(p:ℤ)^5+6*(p:ℤ)^6)*hB
    exact (by positivity : 12*((p:ℤ)^4+p^3+p^2+p+1)^4 ≠ 0) heq
  have hp' : ∀ k : ℕ, k ≤ 10 → p^k ≤ p^10 := fun _ h => Nat.pow_le_pow_right hp h
  have hr' : ∀ k : ℕ, k ≤ 6 → p^k*r ≤ p^6*r :=
    fun _ h => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp h)
  by_contra! hx
  rcases hn with h|h
  · linarith only [Five.size h0 h,hx.1,hx.2,Nat.zero_le (p^10),Nat.zero_le (p^6*r),
      hp' 0 (by decide),hp' 1 (by decide),hp' 2 (by decide),hp' 3 (by decide),hp' 4 (by decide),hp' 5 (by decide),hp' 6 (by decide),hp' 7 (by decide),hp' 8 (by decide),hp' 9 (by decide),hr' 0 (by decide),hr' 1 (by decide),hr' 2 (by decide),hr' 3 (by decide),hr' 4 (by decide),hr' 5 (by decide),hr' 6 (by decide)]
  · linarith only [Five.size h1 h,hx.1,hx.2,Nat.zero_le (p^10),Nat.zero_le (p^6*r),
      hp' 0 (by decide),hp' 5 (by decide),hp' 10 (by decide),hr' 1 (by decide),hr' 6 (by decide)]

lemma stage4 (hp : 0<p) (hr : 0<r)
    (hd : N ∣ Y^4) (h5 : p^5 ≡ 1 [MOD Y]) (hr5 : r^5 ≡ 1 [MOD N])
    (hrow : Y ∣ p^4+p^3+p^2+p+1) (hu : IsUnit (5:ZMod N)) (hj : 1≤j)
    (hj4 : j≤4) (he : p^j ≡ r [MOD Y]) : N ≤ 2^15*p^10 ∨ N ≤ 2^15*p^6*r := by
  interval_cases j
  · exact stage4_1 hp hr hd h5 hr5 hrow hu he
  · exact stage4_2 hp hr hd h5 hr5 hrow hu he
  · exact stage4_3 hp hr hd h5 hr5 hrow hu he
  · exact stage4_4 hp hr hd h5 hr5 hrow hu he

end RedBOneOutsideHighValuationAux.Empty.PadOuter

namespace RedBOneOutsideHighValuationAux.Empty.PadOuter
variable {p r N Y j : ℕ}

set_option maxHeartbeats 4400000 in
private lemma stage7_1 (hp : 0<p) (hr : 0<r)
    (hd : N ∣ Y^7) (h5 : p^5 ≡ 1 [MOD Y]) (hr5 : r^5 ≡ 1 [MOD N])
    (hrow : Y ∣ p^4+p^3+p^2+p+1) (hu : IsUnit (5:ZMod N)) (he : p^1 ≡ r [MOD Y]) :
    N ≤ 2^35*p^19 ∨ N ≤ 2^35*p^9*r := by
  obtain ⟨v,hv,hv5,hvj,_⟩ := Five.roots hp hr (by decide : 1 ≤ 1) (by decide) hd h5 hr5 he
  have hh : v^1*(124124-124124*(v^5)^1+169260*(v^5)^2-155155*(v^5)^3+88660*(v^5)^4-28644*(v^5)^5+4004*(v^5)^6) = 5^7 := by
    linear_combination (78125+422751*v^1+1318632*v^2+3087028*v^3+5979834*v^4+10027710*v^5+14966336*v^6+20240792*v^7+25088063*v^8+28697669*v^9+30450420*v^10+30066036*v^11+27659632*v^12+23707068*v^13+18919164*v^14+14024780*v^15+9617916*v^16+6068832*v^17+3499188*v^18+1821204*v^19+840840*v^20+336336*v^21+112112*v^22+28028*v^23+4004*v^24)*hv
  have hv' : (p:ZMod N)^1*(124124-124124*((p:ZMod N)^5)^1+169260*((p:ZMod N)^5)^2-155155*((p:ZMod N)^5)^3+88660*((p:ZMod N)^5)^4-28644*((p:ZMod N)^5)^5+4004*((p:ZMod N)^5)^6) = 5^7*r := by
    rw [← hv5,← hvj]
    linear_combination (r:ZMod N)*hh
  have hs := (ZMod.natCast_eq_zero_iff _ N).mpr (hd.trans (pow_dvd_pow_of_dvd hrow 7))
  push_cast at hs
  have h0 : (↑(4136*p^0+103400*p^1+217844*p^2+311388*p^3+238392*p^4+37664*p^9+9548*p^10+102060*p^11+90412*p^12+69664*p^13+48796*p^14+34044*p^15+17070*p^16+8141*p^17+3437*p^18+1148*p^19+92400*p^3*r+413700*p^4*r+427000*p^5*r+410200*p^6*r+240400*p^7*r+104100*p^8*r+135300*p^9*r:ℕ):ZMod N)=↑(74228*p^5+87780*p^6+134772*p^7+45364*p^8+39250*p^0*r+69325*p^1*r+57025*p^2*r:ℕ) := by
    apply (hu.pow 7).mul_left_cancel
    push_cast
    linear_combination -(-39250-69325*(p:ZMod N)^1-57025*(p:ZMod N)^2+92400*(p:ZMod N)^3+413700*(p:ZMod N)^4+427000*(p:ZMod N)^5+410200*(p:ZMod N)^6+240400*(p:ZMod N)^7+104100*(p:ZMod N)^8+135300*(p:ZMod N)^9)*hv' - (-323125000-944383000*(p:ZMod N)^1+7244014800*(p:ZMod N)^2-14371896000*(p:ZMod N)^3+14861847000*(p:ZMod N)^4-10325815500*(p:ZMod N)^5+3558786000*(p:ZMod N)^6+6381236400*(p:ZMod N)^7-14798784000*(p:ZMod N)^8+15303288000*(p:ZMod N)^9-9421412000*(p:ZMod N)^10+3375372000*(p:ZMod N)^11-541741200*(p:ZMod N)^12)*hs
  have h1 : (↑(13775*p^0*r+20450*p^1*r+17375*p^2*r+19600*p^5*r+44800*p^6*r+53500*p^7*r+22200*p^8*r:ℕ):ZMod N)=↑(792*p^0+32428*p^1+55264*p^2+69300*p^3+54516*p^4+8624*p^5+114576*p^6+152328*p^7+169180*p^8+144892*p^9+83776*p^10+96264*p^11+73052*p^12+50540*p^13+32768*p^14+20808*p^15+10107*p^16+4606*p^17+1855*p^18+574*p^19+9450*p^3*r+60900*p^4*r+45100*p^9*r:ℕ) := by
    apply (hu.pow 7).mul_left_cancel
    push_cast
    linear_combination -(13775+20450*(p:ZMod N)^1+17375*(p:ZMod N)^2-9450*(p:ZMod N)^3-60900*(p:ZMod N)^4+19600*(p:ZMod N)^5+44800*(p:ZMod N)^6+53500*(p:ZMod N)^7+22200*(p:ZMod N)^8-45100*(p:ZMod N)^9)*hv' - (61875000+390504400*(p:ZMod N)^1-2686866600*(p:ZMod N)^2+5933851000*(p:ZMod N)^3-6668777500*(p:ZMod N)^4+4304261500*(p:ZMod N)^5-1197457800*(p:ZMod N)^6-2407358800*(p:ZMod N)^7+6110104000*(p:ZMod N)^8-6866860000*(p:ZMod N)^9+4200196000*(p:ZMod N)^10-1352951600*(p:ZMod N)^11+180580400*(p:ZMod N)^12)*hs
  have hn : 4136*p^0+103400*p^1+217844*p^2+311388*p^3+238392*p^4+37664*p^9+9548*p^10+102060*p^11+90412*p^12+69664*p^13+48796*p^14+34044*p^15+17070*p^16+8141*p^17+3437*p^18+1148*p^19+92400*p^3*r+413700*p^4*r+427000*p^5*r+410200*p^6*r+240400*p^7*r+104100*p^8*r+135300*p^9*r ≠ 74228*p^5+87780*p^6+134772*p^7+45364*p^8+39250*p^0*r+69325*p^1*r+57025*p^2*r ∨
      13775*p^0*r+20450*p^1*r+17375*p^2*r+19600*p^5*r+44800*p^6*r+53500*p^7*r+22200*p^8*r ≠ 792*p^0+32428*p^1+55264*p^2+69300*p^3+54516*p^4+8624*p^5+114576*p^6+152328*p^7+169180*p^8+144892*p^9+83776*p^10+96264*p^11+73052*p^12+50540*p^13+32768*p^14+20808*p^15+10107*p^16+4606*p^17+1855*p^18+574*p^19+9450*p^3*r+60900*p^4*r+45100*p^9*r := by
    by_contra! h
    have hA := congrArg (fun n : ℕ => (n:ℤ)) h.1
    have hB := congrArg (fun n : ℕ => (n:ℤ)) h.2
    push_cast at hA hB
    have heq : 25887400*((p:ℤ)^4+p^3+p^2+p+1)^7 = 0 := by
      linear_combination (13775+20450*(p:ℤ)^1+17375*(p:ℤ)^2-9450*(p:ℤ)^3-60900*(p:ℤ)^4+19600*(p:ℤ)^5+44800*(p:ℤ)^6+53500*(p:ℤ)^7+22200*(p:ℤ)^8-45100*(p:ℤ)^9)*hA - (-39250-69325*(p:ℤ)^1-57025*(p:ℤ)^2+92400*(p:ℤ)^3+413700*(p:ℤ)^4+427000*(p:ℤ)^5+410200*(p:ℤ)^6+240400*(p:ℤ)^7+104100*(p:ℤ)^8+135300*(p:ℤ)^9)*hB
    exact (by positivity : 25887400*((p:ℤ)^4+p^3+p^2+p+1)^7 ≠ 0) heq
  have hp' : ∀ k : ℕ, k ≤ 19 → p^k ≤ p^19 := fun _ h => Nat.pow_le_pow_right hp h
  have hr' : ∀ k : ℕ, k ≤ 9 → p^k*r ≤ p^9*r :=
    fun _ h => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp h)
  by_contra! hx
  rcases hn with h|h
  · linarith only [Five.size h0 h,hx.1,hx.2,Nat.zero_le (p^19),Nat.zero_le (p^9*r),
      hp' 0 (by decide),hp' 1 (by decide),hp' 2 (by decide),hp' 3 (by decide),hp' 4 (by decide),hp' 5 (by decide),hp' 6 (by decide),hp' 7 (by decide),hp' 8 (by decide),hp' 9 (by decide),hp' 10 (by decide),hp' 11 (by decide),hp' 12 (by decide),hp' 13 (by decide),hp' 14 (by decide),hp' 15 (by decide),hp' 16 (by decide),hp' 17 (by decide),hp' 18 (by decide),hp' 19 (by decide),hr' 0 (by decide),hr' 1 (by decide),hr' 2 (by decide),hr' 3 (by decide),hr' 4 (by decide),hr' 5 (by decide),hr' 6 (by decide),hr' 7 (by decide),hr' 8 (by decide),hr' 9 (by decide)]
  · linarith only [Five.size h1 h,hx.1,hx.2,Nat.zero_le (p^19),Nat.zero_le (p^9*r),
      hp' 0 (by decide),hp' 1 (by decide),hp' 2 (by decide),hp' 3 (by decide),hp' 4 (by decide),hp' 5 (by decide),hp' 6 (by decide),hp' 7 (by decide),hp' 8 (by decide),hp' 9 (by decide),hp' 10 (by decide),hp' 11 (by decide),hp' 12 (by decide),hp' 13 (by decide),hp' 14 (by decide),hp' 15 (by decide),hp' 16 (by decide),hp' 17 (by decide),hp' 18 (by decide),hp' 19 (by decide),hr' 0 (by decide),hr' 1 (by decide),hr' 2 (by decide),hr' 3 (by decide),hr' 4 (by decide),hr' 5 (by decide),hr' 6 (by decide),hr' 7 (by decide),hr' 8 (by decide),hr' 9 (by decide)]

set_option maxHeartbeats 4400000 in
private lemma stage7_2 (hp : 0<p) (hr : 0<r)
    (hd : N ∣ Y^7) (h5 : p^5 ≡ 1 [MOD Y]) (hr5 : r^5 ≡ 1 [MOD N])
    (hrow : Y ∣ p^4+p^3+p^2+p+1) (hu : IsUnit (5:ZMod N)) (he : p^2 ≡ r [MOD Y]) :
    N ≤ 2^35*p^19 ∨ N ≤ 2^35*p^9*r := by
  obtain ⟨v,hv,hv5,hvj,_⟩ := Five.roots hp hr (by decide : 1 ≤ 2) (by decide) hd h5 hr5 he
  have hh : v^2*(188496-323136*(v^5)^1+471240*(v^5)^2-443520*(v^5)^3+257040*(v^5)^4-83776*(v^5)^5+11781*(v^5)^6) = 5^7 := by
    linear_combination (78125+546875*v^1+1999004*v^2+5243028*v^3+11128362*v^4+20260086*v^5+32603340*v^6+47300484*v^7+62701023*v^8+76604297*v^9+86714936*v^10+91311080*v^11+89654124*v^12+82139988*v^13+70191912*v^14+55894776*v^15+41370945*v^16+28341159*v^17+17870468*v^18+10299212*v^19+5359046*v^20+2474010*v^21+989604*v^22+329868*v^23+82467*v^24+11781*v^25)*hv
  have hv' : (p:ZMod N)^2*(188496-323136*((p:ZMod N)^5)^1+471240*((p:ZMod N)^5)^2-443520*((p:ZMod N)^5)^3+257040*((p:ZMod N)^5)^4-83776*((p:ZMod N)^5)^5+11781*((p:ZMod N)^5)^6) = 5^7*r := by
    rw [← hv5,← hvj]
    linear_combination (r:ZMod N)*hh
  have hs := (ZMod.natCast_eq_zero_iff _ N).mpr (hd.trans (pow_dvd_pow_of_dvd hrow 7))
  push_cast at hs
  have h0 : (↑(1070286*p^2+97987218*p^3+314027910*p^4+502667424*p^5+493150518*p^6+277479882*p^7+162011700*p^4*r+424075200*p^5*r+610258350*p^6*r+529418250*p^7*r+297076275*p^8*r+92323175*p^9*r:ℕ):ZMod N)=↑(4825093*p^0+15637671*p^1+2754*p^8+117717520*p^9+112469994*p^10+67161798*p^11+33176622*p^12+21111246*p^13+10079640*p^14+4225962*p^15+1707174*p^16+625296*p^17+44968*p^18+5844700*p^0*r+24107850*p^1*r+52670250*p^2*r+15243900*p^3*r:ℕ) := by
    apply (hu.pow 7).mul_left_cancel
    push_cast
    linear_combination -(-5844700-24107850*(p:ZMod N)^1-52670250*(p:ZMod N)^2-15243900*(p:ZMod N)^3+162011700*(p:ZMod N)^4+424075200*(p:ZMod N)^5+610258350*(p:ZMod N)^6+529418250*(p:ZMod N)^7+297076275*(p:ZMod N)^8+92323175*(p:ZMod N)^9)*hv' - (376960390625-1417029687500*(p:ZMod N)^1+382403352450*(p:ZMod N)^2+2224316857700*(p:ZMod N)^3-0xec170f9304*(p:ZMod N)^4+2357018943125*(p:ZMod N)^5-9412251271500*(p:ZMod N)^6+7383049158100*(p:ZMod N)^7+849448748225*(p:ZMod N)^8-1221589561500*(p:ZMod N)^9+0xf26bc36776*(p:ZMod N)^10-4578933051000*(p:ZMod N)^11+4113759676950*(p:ZMod N)^12-0xfd3d8c3503*(p:ZMod N)^13)*hs
  have h1 : (↑(52112956*p^0+270079663*p^1+829970260*p^2+1383404512*p^3+1116113614*p^4+4934250*p^0*r+164198100*p^1*r+763225950*p^2*r+1710410800*p^3*r+2488854400*p^4*r+2041041250*p^5*r+629292400*p^6*r:ℕ):ZMod N)=↑(120828078*p^5+1785232764*p^6+2383735920*p^7+1899748266*p^8+1273661862*p^9+853057212*p^10+734406936*p^11+567739140*p^12+370201554*p^13+235116018*p^14+139584416*p^15+66747338*p^16+28893200*p^17+11367692*p^18+3041234*p^19+471942950*p^7*r+753476550*p^8*r+276969525*p^9*r:ℕ) := by
    apply (hu.pow 7).mul_left_cancel
    push_cast
    linear_combination -(4934250+164198100*(p:ZMod N)^1+763225950*(p:ZMod N)^2+1710410800*(p:ZMod N)^3+2488854400*(p:ZMod N)^4+2041041250*(p:ZMod N)^5+629292400*(p:ZMod N)^6-471942950*(p:ZMod N)^7-753476550*(p:ZMod N)^8-276969525*(p:ZMod N)^9)*hv' - (-4071324687500+7399299140625*(p:ZMod N)^1-3569515684875*(p:ZMod N)^2+20768345049025*(p:ZMod N)^3-43056334369125*(p:ZMod N)^4+5354009458875*(p:ZMod N)^5+39216809112250*(p:ZMod N)^6-27798197253750*(p:ZMod N)^7+30510852418200*(p:ZMod N)^8-51871016995875*(p:ZMod N)^9+25873209833625*(p:ZMod N)^10+0xadd4a115369*(p:ZMod N)^11-0xcb347851261*(p:ZMod N)^12+3262977974025*(p:ZMod N)^13)*hs
  have hn : 1070286*p^2+97987218*p^3+314027910*p^4+502667424*p^5+493150518*p^6+277479882*p^7+162011700*p^4*r+424075200*p^5*r+610258350*p^6*r+529418250*p^7*r+297076275*p^8*r+92323175*p^9*r ≠ 4825093*p^0+15637671*p^1+2754*p^8+117717520*p^9+112469994*p^10+67161798*p^11+33176622*p^12+21111246*p^13+10079640*p^14+4225962*p^15+1707174*p^16+625296*p^17+44968*p^18+5844700*p^0*r+24107850*p^1*r+52670250*p^2*r+15243900*p^3*r ∨
      52112956*p^0+270079663*p^1+829970260*p^2+1383404512*p^3+1116113614*p^4+4934250*p^0*r+164198100*p^1*r+763225950*p^2*r+1710410800*p^3*r+2488854400*p^4*r+2041041250*p^5*r+629292400*p^6*r ≠ 120828078*p^5+1785232764*p^6+2383735920*p^7+1899748266*p^8+1273661862*p^9+853057212*p^10+734406936*p^11+567739140*p^12+370201554*p^13+235116018*p^14+139584416*p^15+66747338*p^16+28893200*p^17+11367692*p^18+3041234*p^19+471942950*p^7*r+753476550*p^8*r+276969525*p^9*r := by
    by_contra! h
    have hA := congrArg (fun n : ℕ => (n:ℤ)) h.1
    have hB := congrArg (fun n : ℕ => (n:ℤ)) h.2
    push_cast at hA hB
    have heq : 0xff5d5851cf7e*((p:ℤ)^4+p^3+p^2+p+1)^7 = 0 := by
      linear_combination (4934250+164198100*(p:ℤ)^1+763225950*(p:ℤ)^2+1710410800*(p:ℤ)^3+2488854400*(p:ℤ)^4+2041041250*(p:ℤ)^5+629292400*(p:ℤ)^6-471942950*(p:ℤ)^7-753476550*(p:ℤ)^8-276969525*(p:ℤ)^9)*hA - (-5844700-24107850*(p:ℤ)^1-52670250*(p:ℤ)^2-15243900*(p:ℤ)^3+162011700*(p:ℤ)^4+424075200*(p:ℤ)^5+610258350*(p:ℤ)^6+529418250*(p:ℤ)^7+297076275*(p:ℤ)^8+92323175*(p:ℤ)^9)*hB
    exact (by positivity : 0xff5d5851cf7e*((p:ℤ)^4+p^3+p^2+p+1)^7 ≠ 0) heq
  have hp' : ∀ k : ℕ, k ≤ 19 → p^k ≤ p^19 := fun _ h => Nat.pow_le_pow_right hp h
  have hr' : ∀ k : ℕ, k ≤ 9 → p^k*r ≤ p^9*r :=
    fun _ h => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp h)
  by_contra! hx
  rcases hn with h|h
  · linarith only [Five.size h0 h,hx.1,hx.2,Nat.zero_le (p^19),Nat.zero_le (p^9*r),
      hp' 0 (by decide),hp' 1 (by decide),hp' 2 (by decide),hp' 3 (by decide),hp' 4 (by decide),hp' 5 (by decide),hp' 6 (by decide),hp' 7 (by decide),hp' 8 (by decide),hp' 9 (by decide),hp' 10 (by decide),hp' 11 (by decide),hp' 12 (by decide),hp' 13 (by decide),hp' 14 (by decide),hp' 15 (by decide),hp' 16 (by decide),hp' 17 (by decide),hp' 18 (by decide),hr' 0 (by decide),hr' 1 (by decide),hr' 2 (by decide),hr' 3 (by decide),hr' 4 (by decide),hr' 5 (by decide),hr' 6 (by decide),hr' 7 (by decide),hr' 8 (by decide),hr' 9 (by decide)]
  · linarith only [Five.size h1 h,hx.1,hx.2,Nat.zero_le (p^19),Nat.zero_le (p^9*r),
      hp' 0 (by decide),hp' 1 (by decide),hp' 2 (by decide),hp' 3 (by decide),hp' 4 (by decide),hp' 5 (by decide),hp' 6 (by decide),hp' 7 (by decide),hp' 8 (by decide),hp' 9 (by decide),hp' 10 (by decide),hp' 11 (by decide),hp' 12 (by decide),hp' 13 (by decide),hp' 14 (by decide),hp' 15 (by decide),hp' 16 (by decide),hp' 17 (by decide),hp' 18 (by decide),hp' 19 (by decide),hr' 0 (by decide),hr' 1 (by decide),hr' 2 (by decide),hr' 3 (by decide),hr' 4 (by decide),hr' 5 (by decide),hr' 6 (by decide),hr' 7 (by decide),hr' 8 (by decide),hr' 9 (by decide)]

set_option maxHeartbeats 4400000 in
private lemma stage7_3 (hp : 0<p) (hr : 0<r)
    (hd : N ∣ Y^7) (h5 : p^5 ≡ 1 [MOD Y]) (hr5 : r^5 ≡ 1 [MOD N])
    (hrow : Y ∣ p^4+p^3+p^2+p+1) (hu : IsUnit (5:ZMod N)) (he : p^3 ≡ r [MOD Y]) :
    N ≤ 2^35*p^19 ∨ N ≤ 2^35*p^9*r := by
  obtain ⟨v,hv,hv5,hvj,_⟩ := Five.roots hp hr (by decide : 1 ≤ 3) (by decide) hd h5 hr5 he
  have hh : v^3*(276276-621621*(v^5)^1+956340*(v^5)^2-920920*(v^5)^3+540540*(v^5)^4-177606*(v^5)^5+25116*(v^5)^6) = 5^7 := by
    linear_combination (78125+546875*v^1+2187500*v^2+6286224*v^3+14472318*v^4+28358022*v^5+48980316*v^6+76044540*v^7+107591484*v^8+140087948*v^9+168940772*v^10+189434336*v^11+198091530*v^12+193501854*v^13+176616648*v^14+150511452*v^15+119615496*v^16+88408320*v^17+60504444*v^18+38126088*v^19+21963942*v^20+11425986*v^21+5274360*v^22+2109744*v^23+703248*v^24+175812*v^25+25116*v^26)*hv
  have hv' : (p:ZMod N)^3*(276276-621621*((p:ZMod N)^5)^1+956340*((p:ZMod N)^5)^2-920920*((p:ZMod N)^5)^3+540540*((p:ZMod N)^5)^4-177606*((p:ZMod N)^5)^5+25116*((p:ZMod N)^5)^6) = 5^7*r := by
    rw [← hv5,← hvj]
    linear_combination (r:ZMod N)*hh
  have hs := (ZMod.natCast_eq_zero_iff _ N).mpr (hd.trans (pow_dvd_pow_of_dvd hrow 7))
  push_cast at hs
  have h0 : (↑(30571632*p^2+119062944*p^3+257021856*p^4+320641776*p^5+272628720*p^6+147105504*p^7+51459408*p^8+54257112*p^9+63567504*p^10+62473320*p^11+46833696*p^12+29402352*p^13+19543608*p^14+11021472*p^15+5163480*p^16+2226168*p^17+877296*p^18+179424*p^19+1453200*p^0*r+12259800*p^1*r+64562400*p^2*r+152019000*p^3*r+226497600*p^4*r+207244800*p^5*r+66238200*p^6*r:ℕ):ZMod N)=↑(3118752*p^0+533520*p^1+47174400*p^7*r+82251000*p^8*r+43734600*p^9*r:ℕ) := by
    apply (hu.pow 7).mul_left_cancel
    push_cast
    linear_combination -(1453200+12259800*(p:ZMod N)^1+64562400*(p:ZMod N)^2+152019000*(p:ZMod N)^3+226497600*(p:ZMod N)^4+207244800*(p:ZMod N)^5+66238200*(p:ZMod N)^6-47174400*(p:ZMod N)^7-82251000*(p:ZMod N)^8-43734600*(p:ZMod N)^9)*hv' - (243652500000-1663886250000*(p:ZMod N)^1+2436525000000*(p:ZMod N)^2-636946783200*(p:ZMod N)^3+1368426477600*(p:ZMod N)^4-745530786000*(p:ZMod N)^5-0x9b8f3421250*(p:ZMod N)^6+0xfcde0562bc0*(p:ZMod N)^7-8900411457600*(p:ZMod N)^8+3499771438800*(p:ZMod N)^9-2536439724000*(p:ZMod N)^10-5020663284000*(p:ZMod N)^11+9791321904000*(p:ZMod N)^12-5623251379200*(p:ZMod N)^13+0xffc004ffe0*(p:ZMod N)^14)*hs
  have h1 : (↑(10932012*p^6+21909888*p^7+20934459*p^8+10357620*p^9+3366909*p^10+555828*p^11+1092*p^12+12411*p^13+10852275*p^5*r+26139750*p^6*r+27573975*p^7*r+17683575*p^8*r+6247800*p^9*r:ℕ):ZMod N)=↑(11622*p^0+1217034*p^1+5475756*p^2+11634168*p^3+14651910*p^4+5366634*p^5+210210*p^14+126903*p^15+62181*p^16+33474*p^17+18452*p^18+354025*p^0*r+1842750*p^1*r+5643225*p^2*r+8099700*p^3*r+2857050*p^4*r:ℕ) := by
    apply (hu.pow 7).mul_left_cancel
    push_cast
    linear_combination -(-354025-1842750*(p:ZMod N)^1-5643225*(p:ZMod N)^2-8099700*(p:ZMod N)^3-2857050*(p:ZMod N)^4+10852275*(p:ZMod N)^5+26139750*(p:ZMod N)^6+27573975*(p:ZMod N)^7+17683575*(p:ZMod N)^8+6247800*(p:ZMod N)^9)*hv' - (907968750+88725000000*(p:ZMod N)^1-218704687500*(p:ZMod N)^2-22908576600*(p:ZMod N)^3+294305916450*(p:ZMod N)^4-114527390250*(p:ZMod N)^5+632772504000*(p:ZMod N)^6-1559766838500*(p:ZMod N)^7+898258356450*(p:ZMod N)^8+193450877100*(p:ZMod N)^9-167658718500*(p:ZMod N)^10+356546736000*(p:ZMod N)^11-878877909000*(p:ZMod N)^12+654297543900*(p:ZMod N)^13-156919744800*(p:ZMod N)^14)*hs
  have hn : 30571632*p^2+119062944*p^3+257021856*p^4+320641776*p^5+272628720*p^6+147105504*p^7+51459408*p^8+54257112*p^9+63567504*p^10+62473320*p^11+46833696*p^12+29402352*p^13+19543608*p^14+11021472*p^15+5163480*p^16+2226168*p^17+877296*p^18+179424*p^19+1453200*p^0*r+12259800*p^1*r+64562400*p^2*r+152019000*p^3*r+226497600*p^4*r+207244800*p^5*r+66238200*p^6*r ≠ 3118752*p^0+533520*p^1+47174400*p^7*r+82251000*p^8*r+43734600*p^9*r ∨
      10932012*p^6+21909888*p^7+20934459*p^8+10357620*p^9+3366909*p^10+555828*p^11+1092*p^12+12411*p^13+10852275*p^5*r+26139750*p^6*r+27573975*p^7*r+17683575*p^8*r+6247800*p^9*r ≠ 11622*p^0+1217034*p^1+5475756*p^2+11634168*p^3+14651910*p^4+5366634*p^5+210210*p^14+126903*p^15+62181*p^16+33474*p^17+18452*p^18+354025*p^0*r+1842750*p^1*r+5643225*p^2*r+8099700*p^3*r+2857050*p^4*r := by
    by_contra! h
    have hA := congrArg (fun n : ℕ => (n:ℤ)) h.1
    have hB := congrArg (fun n : ℕ => (n:ℤ)) h.2
    push_cast at hA hB
    have heq : 1121005267200*((p:ℤ)^4+p^3+p^2+p+1)^7 = 0 := by
      linear_combination (-354025-1842750*(p:ℤ)^1-5643225*(p:ℤ)^2-8099700*(p:ℤ)^3-2857050*(p:ℤ)^4+10852275*(p:ℤ)^5+26139750*(p:ℤ)^6+27573975*(p:ℤ)^7+17683575*(p:ℤ)^8+6247800*(p:ℤ)^9)*hA - (1453200+12259800*(p:ℤ)^1+64562400*(p:ℤ)^2+152019000*(p:ℤ)^3+226497600*(p:ℤ)^4+207244800*(p:ℤ)^5+66238200*(p:ℤ)^6-47174400*(p:ℤ)^7-82251000*(p:ℤ)^8-43734600*(p:ℤ)^9)*hB
    exact (by positivity : 1121005267200*((p:ℤ)^4+p^3+p^2+p+1)^7 ≠ 0) heq
  have hp' : ∀ k : ℕ, k ≤ 19 → p^k ≤ p^19 := fun _ h => Nat.pow_le_pow_right hp h
  have hr' : ∀ k : ℕ, k ≤ 9 → p^k*r ≤ p^9*r :=
    fun _ h => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp h)
  by_contra! hx
  rcases hn with h|h
  · linarith only [Five.size h0 h,hx.1,hx.2,Nat.zero_le (p^19),Nat.zero_le (p^9*r),
      hp' 0 (by decide),hp' 1 (by decide),hp' 2 (by decide),hp' 3 (by decide),hp' 4 (by decide),hp' 5 (by decide),hp' 6 (by decide),hp' 7 (by decide),hp' 8 (by decide),hp' 9 (by decide),hp' 10 (by decide),hp' 11 (by decide),hp' 12 (by decide),hp' 13 (by decide),hp' 14 (by decide),hp' 15 (by decide),hp' 16 (by decide),hp' 17 (by decide),hp' 18 (by decide),hp' 19 (by decide),hr' 0 (by decide),hr' 1 (by decide),hr' 2 (by decide),hr' 3 (by decide),hr' 4 (by decide),hr' 5 (by decide),hr' 6 (by decide),hr' 7 (by decide),hr' 8 (by decide),hr' 9 (by decide)]
  · linarith only [Five.size h1 h,hx.1,hx.2,Nat.zero_le (p^19),Nat.zero_le (p^9*r),
      hp' 0 (by decide),hp' 1 (by decide),hp' 2 (by decide),hp' 3 (by decide),hp' 4 (by decide),hp' 5 (by decide),hp' 6 (by decide),hp' 7 (by decide),hp' 8 (by decide),hp' 9 (by decide),hp' 10 (by decide),hp' 11 (by decide),hp' 12 (by decide),hp' 13 (by decide),hp' 14 (by decide),hp' 15 (by decide),hp' 16 (by decide),hp' 17 (by decide),hp' 18 (by decide),hr' 0 (by decide),hr' 1 (by decide),hr' 2 (by decide),hr' 3 (by decide),hr' 4 (by decide),hr' 5 (by decide),hr' 6 (by decide),hr' 7 (by decide),hr' 8 (by decide),hr' 9 (by decide)]

set_option maxHeartbeats 4400000 in
private lemma stage7_4 (hp : 0<p) (hr : 0<r)
    (hd : N ∣ Y^7) (h5 : p^5 ≡ 1 [MOD Y]) (hr5 : r^5 ≡ 1 [MOD N])
    (hrow : Y ∣ p^4+p^3+p^2+p+1) (hu : IsUnit (5:ZMod N)) (he : p^4 ≡ r [MOD Y]) :
    N ≤ 2^35*p^19 ∨ N ≤ 2^35*p^9*r := by
  obtain ⟨v,hv,hv5,hvj,_⟩ := Five.roots hp hr (by decide : 1 ≤ 4) (by decide) hd h5 hr5 he
  have hh : v^4*(393414-1049104*(v^5)^1+1686060*(v^5)^2-1656480*(v^5)^3+983535*(v^5)^4-325584*(v^5)^5+46284*(v^5)^6) = 5^7 := by
    linear_combination (78125+546875*v^1+2187500*v^2+6562500*v^3+16012836*v^4+33339852*v^5+61171908*v^6+101015724*v^7+151992435*v^8+210307461*v^9+269454192*v^10+321151488*v^11+357014994*v^12+370962270*v^13+360665676*v^14+328053012*v^15+278855913*v^16+221205999*v^17+163278780*v^18+111641796*v^19+70306992*v^20+40487328*v^21+21057624*v^22+9719640*v^23+3887856*v^24+1295952*v^25+323988*v^26+46284*v^27)*hv
  have hv' : (p:ZMod N)^4*(393414-1049104*((p:ZMod N)^5)^1+1686060*((p:ZMod N)^5)^2-1656480*((p:ZMod N)^5)^3+983535*((p:ZMod N)^5)^4-325584*((p:ZMod N)^5)^5+46284*((p:ZMod N)^5)^6) = 5^7*r := by
    rw [← hv5,← hvj]
    linear_combination (r:ZMod N)*hh
  have hs := (ZMod.natCast_eq_zero_iff _ N).mpr (hd.trans (pow_dvd_pow_of_dvd hrow 7))
  push_cast at hs
  have h0 : (↑(2197692*p^7+20707596*p^8+30633505*p^9+21256956*p^10+13296192*p^11+7808108*p^12+4529574*p^13+2700360*p^14+1234328*p^15+530576*p^16+207339*p^17+62152*p^18+1273275*p^1*r+1305300*p^2*r+2568700*p^3*r+8702100*p^4*r+19829250*p^5*r+40623100*p^6*r+43754200*p^7*r+31653300*p^8*r+14000525*p^9*r:ℕ):ZMod N)=↑(783888*p^0+1112181*p^1+2238264*p^2+5805072*p^3+10897740*p^4+21406896*p^5+15577212*p^6+68500*p^0*r:ℕ) := by
    apply (hu.pow 7).mul_left_cancel
    push_cast
    linear_combination -(-68500+1273275*(p:ZMod N)^1+1305300*(p:ZMod N)^2+2568700*(p:ZMod N)^3+8702100*(p:ZMod N)^4+19829250*(p:ZMod N)^5+40623100*(p:ZMod N)^6+43754200*(p:ZMod N)^7+31653300*(p:ZMod N)^8+14000525*(p:ZMod N)^9)*hv' - (61241250000-341799609375*(p:ZMod N)^1+852706640625*(p:ZMod N)^2-0xfd9f68cea3*(p:ZMod N)^3+478161749625*(p:ZMod N)^4+610581510525*(p:ZMod N)^5-2593520748000*(p:ZMod N)^6+6470201556000*(p:ZMod N)^7-8265443004000*(p:ZMod N)^8+4478945772000*(p:ZMod N)^9-229436650800*(p:ZMod N)^10-1687450999500*(p:ZMod N)^11+4209778576500*(p:ZMod N)^12-5377836313500*(p:ZMod N)^13+3070960756500*(p:ZMod N)^14-648000299100*(p:ZMod N)^15)*hs
  have h1 : (↑(78559509*p^0+162693447*p^1+138859980*p^2+122074050*p^5*r+269178700*p^6*r+162020600*p^7*r:ℕ):ZMod N)=↑(224632212*p^3+1009476384*p^4+1198575252*p^5+1050688296*p^6+651207900*p^7+465461829*p^8+751938243*p^9+648621848*p^10+510909924*p^11+353797290*p^12+224727706*p^13+145915212*p^14+78212284*p^15+36393227*p^16+15504665*p^17+5730628*p^18+960036*p^19+10281675*p^0*r+218826325*p^1*r+523220100*p^2*r+770526000*p^3*r+609935150*p^4*r+144321625*p^8*r+266009975*p^9*r:ℕ) := by
    apply (hu.pow 7).mul_left_cancel
    push_cast
    linear_combination -(-10281675-218826325*(p:ZMod N)^1-523220100*(p:ZMod N)^2-770526000*(p:ZMod N)^3-609935150*(p:ZMod N)^4+122074050*(p:ZMod N)^5+269178700*(p:ZMod N)^6+162020600*(p:ZMod N)^7-144321625*(p:ZMod N)^8-266009975*(p:ZMod N)^9)*hv' - (-6137461640625+30251805937500*(p:ZMod N)^1-50762151562500*(p:ZMod N)^2+41380664062500*(p:ZMod N)^3-37698861517800*(p:ZMod N)^4-0xa5317fadd67*(p:ZMod N)^5+0xc17cfbd3c040*(p:ZMod N)^6-385175084112000*(p:ZMod N)^7+313989858000000*(p:ZMod N)^8-0x900726e0a930*(p:ZMod N)^9+43428112532700*(p:ZMod N)^10+0x6e3d749de7f0*(p:ZMod N)^11-0xe3edda73d2d0*(p:ZMod N)^12+0xb9ce10064d50*(p:ZMod N)^13-79504257688800*(p:ZMod N)^14+0xb329cb9a6d4*(p:ZMod N)^15)*hs
  have hn : 2197692*p^7+20707596*p^8+30633505*p^9+21256956*p^10+13296192*p^11+7808108*p^12+4529574*p^13+2700360*p^14+1234328*p^15+530576*p^16+207339*p^17+62152*p^18+1273275*p^1*r+1305300*p^2*r+2568700*p^3*r+8702100*p^4*r+19829250*p^5*r+40623100*p^6*r+43754200*p^7*r+31653300*p^8*r+14000525*p^9*r ≠ 783888*p^0+1112181*p^1+2238264*p^2+5805072*p^3+10897740*p^4+21406896*p^5+15577212*p^6+68500*p^0*r ∨
      78559509*p^0+162693447*p^1+138859980*p^2+122074050*p^5*r+269178700*p^6*r+162020600*p^7*r ≠ 224632212*p^3+1009476384*p^4+1198575252*p^5+1050688296*p^6+651207900*p^7+465461829*p^8+751938243*p^9+648621848*p^10+510909924*p^11+353797290*p^12+224727706*p^13+145915212*p^14+78212284*p^15+36393227*p^16+15504665*p^17+5730628*p^18+960036*p^19+10281675*p^0*r+218826325*p^1*r+523220100*p^2*r+770526000*p^3*r+609935150*p^4*r+144321625*p^8*r+266009975*p^9*r := by
    by_contra! h
    have hA := congrArg (fun n : ℕ => (n:ℤ)) h.1
    have hB := congrArg (fun n : ℕ => (n:ℤ)) h.2
    push_cast at hA hB
    have heq : 0xc397a8225d4*((p:ℤ)^4+p^3+p^2+p+1)^7 = 0 := by
      linear_combination (-10281675-218826325*(p:ℤ)^1-523220100*(p:ℤ)^2-770526000*(p:ℤ)^3-609935150*(p:ℤ)^4+122074050*(p:ℤ)^5+269178700*(p:ℤ)^6+162020600*(p:ℤ)^7-144321625*(p:ℤ)^8-266009975*(p:ℤ)^9)*hA - (-68500+1273275*(p:ℤ)^1+1305300*(p:ℤ)^2+2568700*(p:ℤ)^3+8702100*(p:ℤ)^4+19829250*(p:ℤ)^5+40623100*(p:ℤ)^6+43754200*(p:ℤ)^7+31653300*(p:ℤ)^8+14000525*(p:ℤ)^9)*hB
    exact (by positivity : 0xc397a8225d4*((p:ℤ)^4+p^3+p^2+p+1)^7 ≠ 0) heq
  have hp' : ∀ k : ℕ, k ≤ 19 → p^k ≤ p^19 := fun _ h => Nat.pow_le_pow_right hp h
  have hr' : ∀ k : ℕ, k ≤ 9 → p^k*r ≤ p^9*r :=
    fun _ h => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp h)
  by_contra! hx
  rcases hn with h|h
  · linarith only [Five.size h0 h,hx.1,hx.2,Nat.zero_le (p^19),Nat.zero_le (p^9*r),
      hp' 0 (by decide),hp' 1 (by decide),hp' 2 (by decide),hp' 3 (by decide),hp' 4 (by decide),hp' 5 (by decide),hp' 6 (by decide),hp' 7 (by decide),hp' 8 (by decide),hp' 9 (by decide),hp' 10 (by decide),hp' 11 (by decide),hp' 12 (by decide),hp' 13 (by decide),hp' 14 (by decide),hp' 15 (by decide),hp' 16 (by decide),hp' 17 (by decide),hp' 18 (by decide),hr' 0 (by decide),hr' 1 (by decide),hr' 2 (by decide),hr' 3 (by decide),hr' 4 (by decide),hr' 5 (by decide),hr' 6 (by decide),hr' 7 (by decide),hr' 8 (by decide),hr' 9 (by decide)]
  · linarith only [Five.size h1 h,hx.1,hx.2,Nat.zero_le (p^19),Nat.zero_le (p^9*r),
      hp' 0 (by decide),hp' 1 (by decide),hp' 2 (by decide),hp' 3 (by decide),hp' 4 (by decide),hp' 5 (by decide),hp' 6 (by decide),hp' 7 (by decide),hp' 8 (by decide),hp' 9 (by decide),hp' 10 (by decide),hp' 11 (by decide),hp' 12 (by decide),hp' 13 (by decide),hp' 14 (by decide),hp' 15 (by decide),hp' 16 (by decide),hp' 17 (by decide),hp' 18 (by decide),hp' 19 (by decide),hr' 0 (by decide),hr' 1 (by decide),hr' 2 (by decide),hr' 3 (by decide),hr' 4 (by decide),hr' 5 (by decide),hr' 6 (by decide),hr' 7 (by decide),hr' 8 (by decide),hr' 9 (by decide)]

lemma stage7 (hp : 0<p) (hr : 0<r)
    (hd : N ∣ Y^7) (h5 : p^5 ≡ 1 [MOD Y]) (hr5 : r^5 ≡ 1 [MOD N])
    (hrow : Y ∣ p^4+p^3+p^2+p+1) (hu : IsUnit (5:ZMod N)) (hj : 1≤j)
    (hj4 : j≤4) (he : p^j ≡ r [MOD Y]) : N ≤ 2^35*p^19 ∨ N ≤ 2^35*p^9*r := by
  interval_cases j
  · exact stage7_1 hp hr hd h5 hr5 hrow hu he
  · exact stage7_2 hp hr hd h5 hr5 hrow hu he
  · exact stage7_3 hp hr hd h5 hr5 hrow hu he
  · exact stage7_4 hp hr hd h5 hr5 hrow hu he

end RedBOneOutsideHighValuationAux.Empty.PadOuter

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux SmallRows
namespace Empty.PadOuter

variable {p r q Y X j i t g h : ℕ}

private lemma coarse (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (hj : 1≤j) (hj4 : j≤4) (he : p^j ≡ r [MOD Y]) (hd : Y ∣ p^4+p^3+p^2+p+1) :
    Y ≤ 2^3*p^2 ∨ Y ≤ 2^3*p*r := by
  have he' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  have hh : Y ≤ p^2+p*r+p^2+p^2+p*r := by
    have hp1 : 1 ≤ p^2 := pow_pos hp.pos _
    have hp2 : p ≤ p^2 := Nat.le_self_pow (by decide) _
    have hr1 : r ≤ p*r := Nat.le_mul_of_pos_left _ hp.pos
    by_cases h2 : j ≤ 2
    · have hx : p^j ≠ r := by
        intro hz
        exact hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp (by
          rw [← hz]
          exact dvd_pow_self _ (by omega)))
      have := Five.size he' hx
      have := Nat.pow_le_pow_right hp.pos h2
      omega
    have hz := (ZMod.natCast_eq_zero_iff _ Y).mpr hd
    push_cast at hz he'
    rcases (by omega : j=3 ∨ j=4) with rfl|rfl
    · have hc : Y ∣ p*r+r+p^2+p+1 := by
        apply (ZMod.natCast_eq_zero_iff _ Y).mp
        push_cast
        linear_combination hz - ((p:ZMod Y)+1)*he'
      have := Nat.le_of_dvd (by positivity) hc
      omega
    have hx : (↑(p*r:ℕ):ZMod Y) = ↑(1:ℕ) := by
      push_cast
      linear_combination ((p:ZMod Y)-1)*hz - (p:ZMod Y)*he'
    have hr2 : 1 < p*r := lt_of_lt_of_le hr.one_lt hr1
    have := Five.size hx hr2.ne'
    omega
  rw [mul_assoc (2^3)]
  omega

private lemma unit5 (pq : q.Prime) (hq : 7 ≤ q) (m : ℕ) : IsUnit (5:ZMod (q^m)) := by
  have hc : Nat.Coprime 5 q := (pq.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.le_of_dvd (by decide : 0<5) h
    omega)).symm
  exact_mod_cast (ZMod.isUnit_iff_coprime 5 (q^m)).mpr (hc.pow_right m)

open PairBudget

set_option maxHeartbeats 2800000 in
private lemma chain (hp : 0<p) (hr : 0<r) (hg : 0<g) (hh : 0<h)
    (hy : 0<Y) (hx : Y ≤ X) (hp4 : p^4 ≤ Y*g) (hr4 : r^4 ≤ X*h)
    (hu : Y ≤ 2^3*p^2 ∨ Y ≤ 2^3*p*r)
    (h2 : min (Y^2) X ≤ 2^7*p^5 ∨ min (Y^2) X ≤ 2^7*p^3*r)
    (h4 : min (Y^4) X ≤ 2^15*p^10 ∨ min (Y^4) X ≤ 2^15*p^6*r)
    (h7 : min (Y^7) X ≤ 2^35*p^19 ∨ min (Y^7) X ≤ 2^35*p^9*r) :
    Y^19 ≤ 2^350*X*g^38*h^12 := by
  let u : Exp := ⟨p,r,Y,X,g,h,1,2⟩
  have hhX := hy.trans_le hx
  have pos (s : Exp) : 0 < val u s := by simp only [u,val];positivity
  have A : cmp u ⟨4,0,0,0,0,0,0,0⟩ ⟨0,0,1,0,1,0,0,0⟩ := by
    simpa only [PairBudget.cmp,u,val,pow_zero,pow_one,mul_one,one_mul] using hp4
  have B : cmp u ⟨0,4,0,0,0,0,0,0⟩ ⟨0,0,0,1,0,1,0,0⟩ := by
    simpa only [PairBudget.cmp,u,val,pow_zero,pow_one,mul_one,one_mul] using hr4
  have C : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,1,0,0,0,0⟩ := by
    simpa only [PairBudget.cmp,u,val,pow_zero,pow_one,mul_one,one_mul] using hx
  have H0 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨1,1,0,0,0,0,0,3⟩ := by
    simpa only [PairBudget.cmp,u,val,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_left_comm,mul_comm]
      using hu
  have H2 : (cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨5,0,0,0,0,0,0,7⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨5,0,0,0,0,0,0,7⟩) ∨
      (cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨3,1,0,0,0,0,0,7⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨3,1,0,0,0,0,0,7⟩) := by
    simpa only [min_le_iff,PairBudget.cmp,u,val,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_left_comm,mul_comm]
      using h2
  have H4 : (cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨10,0,0,0,0,0,0,15⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨10,0,0,0,0,0,0,15⟩) ∨
      (cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨6,1,0,0,0,0,0,15⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨6,1,0,0,0,0,0,15⟩) := by
    simpa only [min_le_iff,PairBudget.cmp,u,val,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_left_comm,mul_comm]
      using h4
  have H7 : (cmp u ⟨0,0,7,0,0,0,0,0⟩ ⟨19,0,0,0,0,0,0,35⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨19,0,0,0,0,0,0,35⟩) ∨
      (cmp u ⟨0,0,7,0,0,0,0,0⟩ ⟨9,1,0,0,0,0,0,35⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨9,1,0,0,0,0,0,35⟩) := by
    simpa only [min_le_iff,PairBudget.cmp,u,val,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_left_comm,mul_comm]
      using h7
  suffices cmp u ⟨0,0,19,0,0,0,0,0⟩ ⟨0,0,0,1,38,12,0,350⟩ by
    simpa only [PairBudget.cmp,u,val,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_left_comm,mul_comm] using this
  rcases H0 with P|Q
  · exact e3 pos 0 18 A 1 C 36 P rfl
  rcases H2 with (aa|ab)|(ac|ad)
  · exact e3 pos 0 30 A 1 C 24 aa rfl
  · exact e4 pos 0 23 A 11 B 42 Q 10 ab rfl
  · rcases H4 with (ba|bb)|(bc|bd)
    · exact e3 pos 0 30 A 1 C 12 ba rfl
    · exact e4 pos 0 36 A 7 B 28 ac 6 bb rfl
    · rcases H7 with (ca|cb)|(cc|cd)
      · exact e3 pos 0 38 A 1 C 8 ca rfl
      · exact e4 pos 0 28 A 3 B 12 bc 2 cb rfl
      · exact e3 pos 0 9 A 1 B 4 cc rfl
      exact e4 pos 0 20 A 3 B 10 bc 2 cd rfl
    exact e4 pos 0 29 A 8 B 24 ac 7 bd rfl
  exact e5 pos 0 18 A 12 B 1 C 36 Q 12 ad rfl

end Empty.PadOuter

open Empty.PadOuter

lemma Empty.Wheel.outer19 {p r q i t g h : ℕ}
    (hp : p.Prime) (_op : Odd p) (hr : r.Prime) (_orr : Odd r) (hne : p≠r)
    (pq : q.Prime) (hq : 7≤q) (_h3 : 3∣q-1) (hit : i≤t)
    (h1 : sig (p^4)=q^i*g) (h2 : sig (r^4)=q^t*h) :
    (q^i)^19 ≤ 2^350*q^t*g^38*h^12 := by
  have hp4 : p^4 ≤ q^i*g := by
    rw [← h1,sig_pp hp]
    exact Finset.single_le_sum (f:=fun k => p^k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by decide))
  have hr4 : r^4 ≤ q^t*h := by
    rw [← h2,sig_pp hr]
    exact Finset.single_le_sum (f:=fun k => r^k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by decide))
  have hg : 0<g := Nat.pos_of_ne_zero (by
    intro h
    rw [h,mul_zero] at hp4
    exact (pow_pos hp.pos _).not_ge hp4)
  have hh : 0<h := Nat.pos_of_ne_zero (by
    intro H
    rw [H,mul_zero] at hr4
    exact (pow_pos hr.pos _).not_ge hr4)
  have hq0 := pq.pos
  by_cases hi : i=0
  · rw [hi,pow_zero,one_pow]
    exact Nat.succ_le_of_lt (by positivity)
  have hd : q^i ∣ sig (p^4) := ⟨_,h1⟩
  have hd' : q^t ∣ sig (r^4) := ⟨_,h2⟩
  obtain ⟨j,hj,hj4,he⟩ := fifth_relation hp hr pq hq hi hd ((pow_dvd_pow q hit).trans hd')
  have hrow : q^i ∣ p^4+p^3+p^2+p+1 := by
    convert hd using 1
    rw [sig_pp hp]
    simp [Finset.sum_range_succ]
    ring
  have hm (k : ℕ) : min ((q^i)^k) (q^t) = q^(min (i*k) t) := by
    rw [← pow_mul]
    rcases le_total (i*k) t with hh|hh
    · rw [min_eq_left hh,min_eq_left (Nat.pow_le_pow_right pq.pos hh)]
    rw [min_eq_right hh,min_eq_right (Nat.pow_le_pow_right pq.pos hh)]
  have hn (k : ℕ) : q^(min (i*k) t) ∣ (q^i)^k := by
    rw [← pow_mul]
    exact pow_dvd_pow _ (min_le_left _ _)
  have ht (k : ℕ) : r^5 ≡ 1 [MOD q^(min (i*k) t)] :=
    (five_mod hr hd').of_dvd (pow_dvd_pow _ (min_le_right _ _))
  apply chain hp.pos hr.pos hg hh (pow_pos pq.pos _) (Nat.pow_le_pow_right pq.pos hit)
    hp4 hr4 (coarse hp hr hne hj hj4 he hrow)
  · rw [hm]
    exact stage2 hp.pos hr.pos (hn 2) (five_mod hp hd) (ht 2) hrow (unit5 pq hq _) hj hj4 he
  · rw [hm]
    exact stage4 hp.pos hr.pos (hn 4) (five_mod hp hd) (ht 4) hrow (unit5 pq hq _) hj hj4 he
  rw [hm]
  exact stage7 hp.pos hr.pos (hn 7) (five_mod hp hd) (ht 7) hrow (unit5 pq hq _) hj hj4 he

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux.Pad61
open Finset

/-- The coefficient of the jth power of z in the expansion of
    (1 - 4 z) to the power n - 1/2. -/
def coeff : ℕ → ℕ → ℤ
  | 0, j => Nat.centralBinom j
  | _ + 1, 0 => 1
  | n + 1, j + 1 => coeff n (j+1) - 4 * coeff n j

@[simp] lemma coeff_zero (n : ℕ) : coeff n 0 = 1 := by
  cases n <;> simp [coeff]

lemma coeff_next (n j : ℕ) :
    ((j:ℤ)+1) * coeff n (j+1) = 2*(2*(j:ℤ)+1-2*(n:ℤ))*coeff n j := by
  induction n generalizing j with
  | zero =>
    simp only [coeff, Nat.cast_zero, mul_zero, sub_zero]
    exact_mod_cast Nat.succ_mul_centralBinom_succ j
  | succ n ih =>
    rw [coeff, Nat.cast_succ]
    cases j with
    | zero =>
      rw [coeff_zero,coeff_zero,Nat.cast_zero]
      have h := ih 0
      rw [Nat.cast_zero,coeff_zero] at h
      linarith only [h]
    | succ j =>
      rw [show coeff (n+1) (j+1) = coeff n (j+1) - 4*coeff n j by rfl,Nat.cast_succ]
      have h := ih (j+1)
      rw [Nat.cast_succ] at h
      linarith only [h,ih j]

lemma coeff_step (n j : ℕ) :
    ((j:ℤ)+1)*coeff (n+1) (j+1) = -2*(2*(n:ℤ)+1)*coeff n j := by
  rw [coeff]
  linarith only [coeff_next n j]

def part (n r s j : ℕ) : ℤ :=
  coeff n j * ((r+s-j).choose s:ℤ) * 61^j

def evalP (n r s : ℕ) : ℤ := ∑ j ∈ range (r+1), part n r s j

def num (r s : ℕ) := evalP (s+1) r s
def den (r s : ℕ) := evalP r s r
def err (t : ℤ) (r s : ℕ) := num r s - t*den r s

@[simp] lemma evalP_zero (n s : ℕ) : evalP n 0 s = 1 := by
  simp [evalP, part]

@[simp] lemma num_zero (s : ℕ) : num 0 s = 1 := evalP_zero _ _
@[simp] lemma den_zero (r : ℕ) : den r 0 = 1 := evalP_zero _ _

lemma part_last (n r s : ℕ) : part n r s r = coeff n r * 61^r := by
  simp [part]

lemma evalP_add (n r s : ℕ) :
    evalP n (r+1) (s+1) = evalP n r (s+1) + evalP n (r+1) s := by
  unfold evalP
  rw [sum_range_succ _ (r+1),sum_range_succ (part n (r+1) s) (r+1),← add_assoc,
    ← sum_add_distrib,part_last,part_last]
  congr 1
  refine sum_congr rfl ?_
  intro j hj
  have hj' := mem_range.mp hj
  unfold part
  rw [show r+1+(s+1)-j=r+1+s-j+1 by omega,
    show r+(s+1)-j=r+1+s-j by omega,Nat.choose_succ_succ',Nat.cast_add]
  ring

lemma evalP_step (n r s : ℕ) :
    evalP (n+1) (r+1) s = evalP n (r+1) s - 244 * evalP n r s := by
  unfold evalP
  rw [sum_range_succ' _ (r+1),sum_range_succ' (part n (r+1) s) (r+1), add_sub_right_comm, mul_sum, ← sum_sub_distrib]
  congr 1
  · refine sum_congr rfl ?_
    intro j _
    unfold part
    rw [coeff,show r+1+s-(j+1)=r+s-j by omega,pow_succ]
    ring
  simp [part]

lemma grid (n r s : ℕ) :
    evalP (n+1) (r+1) (s+1) =
      evalP (n+1) r (s+1) + evalP n (r+1) s - 244 * evalP n r s := by
  rw [evalP_add,evalP_step n r s,add_sub_assoc]

lemma err_grid (t : ℤ) (r s : ℕ) :
    err t (r+1) (s+1) = err t r (s+1) + err t (r+1) s - 244 * err t r s := by
  unfold err num den
  rw [grid (s+1) r s,grid r s r]
  ring

private lemma choose_step (r s j : ℕ) (h : j ≤ r+1) :
    ((r:ℤ)+1)*(Nat.choose (r+1+(s+1)-j) (s+1):ℤ) -
      ((r:ℤ)+1+(s+1:ℤ))*(Nat.choose (r+(s+1)-j) (s+1):ℤ) =
    (j:ℤ)*(Nat.choose (r+1+s-j) s:ℤ) := by
  have h1 := Nat.choose_succ_right_eq (r+1+s-j) s
  rw [show r+1+s-j-s=r+1-j by omega] at h1
  have h2 : (Nat.choose (r+1+s-j) (s+1):ℤ)*((s:ℤ)+1) =
      (Nat.choose (r+1+s-j) s:ℤ)*((r:ℤ)+1-j) := by
    have h3 := congrArg (fun n : ℕ => (n:ℤ)) h1
    simpa only [Nat.cast_mul,Nat.cast_sub h,Nat.cast_succ] using h3
  rw [show r+1+(s+1)-j=r+1+s-j+1 by omega,
    show r+(s+1)-j=r+1+s-j by omega,Nat.choose_succ_succ',Nat.cast_add]
  linarith only [h2]

lemma evalP_adj (n r s : ℕ) :
    ((r:ℤ)+1)*evalP (n+1) (r+1) (s+1) -
        ((r:ℤ)+1+(s+1:ℤ))*evalP (n+1) r (s+1) =
      -122*(2*(n:ℤ)+1)*evalP n r s := by
  have he : evalP (n+1) r (s+1) = ∑ j ∈ range (r+1+1), part (n+1) r (s+1) j := by
    rw [sum_range_succ,show part (n+1) r (s+1) (r+1)=0 by
      unfold part
      rw [show r+(s+1)-(r+1)=s by omega,Nat.choose_succ_self]
      simp,add_zero]
    rfl
  rw [he,evalP,evalP,mul_sum,mul_sum,← sum_sub_distrib,mul_sum,sum_range_succ' _ (r+1)]
  have hpart (j : ℕ) (h : j ≤ r+1) :
      ((r:ℤ)+1)*part (n+1) (r+1) (s+1) j -
          ((r:ℤ)+1+(s+1:ℤ))*part (n+1) r (s+1) j =
        (j:ℤ)*coeff (n+1) j*((r+1+s-j).choose s:ℤ)*61^j := by
    unfold part
    linarith only [congrArg (fun x : ℤ => x*coeff (n+1) j*61^j) (choose_step r s j h)]
  rw [hpart 0 (by omega),Nat.cast_zero,zero_mul,zero_mul,zero_mul,add_zero]
  refine sum_congr rfl ?_
  intro j hj
  have h := mem_range.mp hj
  rw [hpart (j+1) (by omega),Nat.cast_succ,coeff_step,show r+1+s-(j+1)=r+s-j by omega,pow_succ]
  unfold part
  ring

lemma err_adj (t : ℤ) (r s : ℕ) :
    ((r:ℤ)+1)*err t (r+1) (s+1) -
        ((r:ℤ)+1+(s+1:ℤ))*err t r (s+1) =
      -122*(2*((s:ℤ)+1)+1)*err t r s := by
  have h1 := evalP_adj (s+1) r s
  rw [Nat.cast_succ] at h1
  have h2 := evalP_adj r s r
  unfold err num den
  have h3 := grid r s r
  linarith only [h1,congrArg (fun x : ℤ => t*x) h2,
    congrArg (fun x : ℤ => t*((r:ℤ)+1+(s+1:ℤ))*x) h3]

lemma adjacent (t : ℤ) (r s : ℕ) :
    err t (r+1) s ≠ 0 ∨ err t r s ≠ 0 := by
  by_contra! h
  induction s with
  | zero =>
    have h0 := h.1
    simp only [err,den_zero,num,evalP] at h0
    rw [sum_range_succ,part_last] at h0
    have h1 := h.2
    simp only [err,den_zero,num,evalP] at h1
    have hu : coeff 1 (r+1) ≠ 0 := by
      have hc : coeff 0 r ≠ 0 := by
        rw [coeff]
        exact_mod_cast Nat.centralBinom_ne_zero r
      intro hz
      have hh := coeff_step 0 r
      rw [hz] at hh
      norm_num at hh
      exact hc hh
    have heq : (∑ j ∈ range (r+1), part 1 (r+1) 0 j) =
        ∑ j ∈ range (r+1), part 1 r 0 j := by simp [part]
    rw [heq] at h0
    exact (mul_ne_zero hu (show (61:ℤ)^(r+1) ≠ 0 by positivity)) (by linarith only [h0,h1])
  | succ s ih =>
    have hl := err_adj t r s
    rw [h.1,h.2,mul_zero,mul_zero,sub_zero] at hl
    have h3 := (mul_eq_zero.mp hl.symm).resolve_left (by
      have : 0 < 2*((s:ℤ)+1)+1 := by positivity
      exact mul_ne_zero (by decide) this.ne')
    have h4 := err_grid t r s
    rw [h.1,h.2,h3] at h4
    exact ih ⟨by linarith only [h4],h3⟩

end RedBOneOutsideHighValuationAux.Pad61

namespace RedBOneOutsideHighValuationAux.Pad61
open Finset

private def atom (n j : ℕ) := coeff n j * 61^j

private def convol (a b : ℕ → ℤ) (n : ℕ) :=
  ∑ j ∈ range (n+1), a j * b (n-j)

@[simp] private lemma atom_zero (n : ℕ) : atom n 0 = 1 := by simp [atom]

@[simp] private lemma conv_zero (a b : ℕ → ℤ) : convol a b 0 = a 0*b 0 := by simp [convol]

private lemma atom_rec (n j : ℕ) :
    ((j:ℤ)+1)*atom n (j+1) = 122*(2*(j:ℤ)+1-2*(n:ℤ))*atom n j := by
  unfold atom
  rw [← mul_assoc,coeff_next,pow_succ]
  ring

private lemma weighted (a : ℕ → ℤ) (r : ℕ) :
    (r:ℤ)*convol a a r = 2*∑ j ∈ range (r+1), (j:ℤ)*a j*a (r-j) := by
  have h : (∑ j ∈ range (r+1), (j:ℤ)*a j*a (r-j)) =
      ∑ j ∈ range (r+1), ((r-j:ℕ):ℤ)*a (r-j)*a j := by
    rw [← sum_range_reflect (fun j => (j:ℤ)*a j*a (r-j)) (r+1)]
    refine sum_congr rfl ?_
    intro j hj
    have := mem_range.mp hj
    rw [Nat.add_sub_cancel, show r-(r-j)=j by omega]
  rw [two_mul]
  conv_rhs => rhs; rw [h]
  unfold convol
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j hj
  rw [Nat.cast_sub (show j ≤ r from Nat.le_of_lt_succ (mem_range.mp hj))]
  ring

private lemma conv_step (n r : ℕ) :
    ((r:ℤ)+1)*convol (atom n) (atom n) (r+1) =
       244*((r:ℤ)+1-2*(n:ℤ))*convol (atom n) (atom n) r := by
  have h := weighted (atom n) (r+1)
  rw [Nat.cast_succ,sum_range_succ' _ (r+1),Nat.cast_zero,zero_mul,zero_mul,add_zero] at h
  rw [h]
  have h1 := weighted (atom n) r
  have h2 : (∑ j ∈ range (r+1), ((j+1:ℕ):ℤ)*atom n (j+1)*atom n (r+1-(j+1))) =
      122 * (2*(∑ j ∈ range (r+1), (j:ℤ)*atom n j*atom n (r-j)) +
        (1-2*(n:ℤ))*convol (atom n) (atom n) r) := by
    unfold convol
    rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl ?_
    intro j _
    rw [Nat.cast_succ,atom_rec,Nat.add_sub_add_right]
    ring
  rw [h2,← h1]
  ring

private lemma convA (r : ℕ) : convol (atom 0) (atom 0) r = 244^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    apply mul_left_cancel₀ (show (r:ℤ)+1 ≠ 0 by positivity)
    rw [conv_step,ih,Nat.cast_zero,pow_succ]
    ring

private lemma convB (r : ℕ) :
    convol (atom 1) (atom 1) (r+1) = if r=0 then -244 else 0 := by
  induction r with
  | zero =>
    have h := conv_step 1 0
    norm_num at h ⊢
    exact h
  | succ r ih =>
    apply mul_left_cancel₀ (show ((r+1:ℕ):ℤ)+1 ≠ 0 by positivity)
    rw [conv_step,ih,ite_eq_right (Nat.succ_ne_zero _)]
    split
    · subst r
      norm_num
    ring

private lemma first_row (t : ℤ) (r : ℕ) :
    err t (r+1) 0 - err t r 0 = atom 1 (r+1) := by
  simp only [err,den_zero,num,evalP,part,Nat.choose_zero_right,Nat.cast_one,mul_one]
  rw [sum_range_succ _ (r+1)]
  unfold atom
  ring

private lemma first_col (t : ℤ) (s : ℕ) :
    err t 0 (s+1) - err t 0 s = -t*atom 0 (s+1) := by
  simp only [err,num_zero,den,evalP,part,Nat.choose_zero_right,Nat.cast_one,mul_one]
  rw [sum_range_succ _ (s+1)]
  unfold atom
  ring

private lemma conv_diff (a b c : ℕ → ℤ) (x y : ℤ) (r : ℕ)
    (h : ∀ j, b (j+1) - b j = x*c (j+1)) (hc : c 0 = 1) (hb : b 0=x+y) :
    convol a b (r+1) - convol a b r = x*convol a c (r+1) + y*a (r+1) := by
  unfold convol
  rw [sum_range_succ _ (r+1),sum_range_succ (fun j => a j * c (r+1-j)) (r+1),
    Nat.sub_self,hb,hc,add_sub_right_comm,← sum_sub_distrib]
  have hs : (∑ j ∈ range (r+1), (a j*b (r+1-j) - a j*b (r-j))) =
      x * ∑ j ∈ range (r+1), a j*c (r+1-j) := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro j hj
    have := mem_range.mp hj
    rw [← mul_sub,show r+1-j=r-j+1 by omega,h]
    ring
  rw [hs]
  ring

private lemma conv_grid (a : ℕ → ℤ) (f : ℕ → ℕ → ℤ)
    (hf : ∀ r s, f (r+1) (s+1) = f r (s+1) + f (r+1) s - 244*f r s)
    (r s : ℕ) :
    convol a (fun j => f j (s+1)) (r+1) - convol a (fun j => f j (s+1)) r -
      convol a (fun j => f j s) (r+1) + 244*convol a (fun j => f j s) r =
      a (r+1)*(f 0 (s+1) - f 0 s) := by
  unfold convol
  rw [sum_range_succ _ (r+1),sum_range_succ (fun j => a j * f (r+1-j) s) (r+1),
    Nat.sub_self]
  have hs : (∑ j ∈ range (r+1), a j*f (r+1-j) (s+1)) =
      (∑ j ∈ range (r+1), a j*f (r-j) (s+1)) +
      (∑ j ∈ range (r+1), a j*f (r+1-j) s) - 244*∑ j ∈ range (r+1), a j*f (r-j) s := by
    rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro j hj
    have := mem_range.mp hj
    rw [show r+1-j=r-j+1 by omega,hf]
    ring
  rw [hs]
  ring

private def paired (t : ℤ) (r s : ℕ) :=
  convol (atom 1) (fun j => err t j s) r + t*convol (atom 0) (err t r) s

private lemma paired_grid (t : ℤ) (r s : ℕ) :
    paired t (r+1) (s+1) =
      paired t r (s+1) + paired t (r+1) s - 244*paired t r s := by
  have h := conv_grid (atom 1) (err t) (err_grid t) r s
  have h' := conv_grid (atom 0) (fun j k => err t k j) (fun j k => by rw [err_grid];ring) s r
  rw [first_col] at h
  rw [first_row] at h'
  unfold paired
  linarith only [h,congrArg (fun u : ℤ => t*u) h']

private lemma paired_left (t : ℤ) (r : ℕ) : paired t (r+1) 0 = -243-t^2 := by
  have hh (k : ℕ) :
      paired t (k+1) 0 - paired t k 0 = if k=0 then -244 else 0 := by
    have h := conv_diff (atom 1) (fun j => err t j 0) (atom 1) 1 (-t) k
      (by intro j;rw [first_row,one_mul]) (atom_zero _) (by simp [err, sub_eq_add_neg])
    rw [convB] at h
    simp only [paired,conv_zero,atom_zero,one_mul]
    linarith only [h,congrArg (fun u : ℤ => t*u) (first_row t k)]
  induction r with
  | zero =>
    have h := hh 0
    have h0 : paired t 0 0 = 1-t^2 := by simp [paired,err];ring
    rw [h0,ite_eq_left rfl] at h
    linarith
  | succ r ih =>
    have h := hh (r+1)
    rw [ih,ite_eq_right (Nat.succ_ne_zero _)] at h
    linarith

private lemma paired_right (t : ℤ) (s : ℕ) :
    paired t 0 (s+1) - paired t 0 s = -t^2*244^(s+1) := by
  have h := conv_diff (atom 0) (err t 0) (atom 0) (-t) 1 s
    (first_col t) (atom_zero _) (by simp [err];ring)
  rw [convA] at h
  simp only [paired,conv_zero,atom_zero,one_mul]
  linarith only [congrArg (fun x : ℤ => t*x) h,first_col t s]

private lemma paired_corr (t m : ℤ) (hm : m ∣ -243-t^2) (r s : ℕ) :
    m ∣ paired t r s - (if r=0 then 244^(s+1) else 0) := by
  induction s generalizing r with
  | zero =>
    cases r with
    | zero =>
      have he : paired t 0 0 - (if (0:ℕ)=0 then 244^(0+1) else 0) = -243-t^2 := by
        simp [paired,err]
        ring
      rw [he]
      exact hm
    | succ r => simpa only [paired_left,ite_eq_right (Nat.succ_ne_zero _),sub_zero] using hm
  | succ s ih =>
    induction r with
    | zero =>
      have h := ih 0
      simp only [ite_true] at h ⊢
      have he : paired t 0 (s+1)-244^(s+1+1) =
          paired t 0 s-244^(s+1) + (-243-t^2)*244^(s+1) := by
        rw [pow_succ _ (s+1)]
        linarith only [paired_right t s]
      rw [he]
      exact dvd_add h (dvd_mul_of_dvd_left hm _)
    | succ r hr =>
      rw [ite_eq_right (Nat.succ_ne_zero _),sub_zero,paired_grid]
      have h0 := ih r
      have h1 := ih (r+1)
      rw [ite_eq_right (Nat.succ_ne_zero _),sub_zero] at h1
      have hh := dvd_add (dvd_sub hr (dvd_mul_of_dvd_right h0 244)) h1
      convert hh using 1
      split <;> ring

private lemma peel (n : ℕ) (f : ℕ → ℤ) (r m : ℕ)
    (h : ∀ j < r, (61:ℤ)^(m-(r-j)) ∣ f j) :
    (61:ℤ)^m ∣ convol (atom n) f r - f r := by
  cases r with
  | zero => simp
  | succ r =>
    unfold convol
    rw [sum_range_succ' _ (r+1),atom_zero,one_mul,Nat.sub_zero,add_sub_cancel_right]
    apply Finset.dvd_sum
    intro j hj
    have hj' := mem_range.mp hj
    have h1 := h (r+1-(j+1)) (by omega)
    rw [show r+1-(r+1-(j+1))=j+1 by omega] at h1
    apply (pow_dvd_pow (61:ℤ) (show m ≤ (j+1)+(m-(j+1)) by omega)).trans
    rw [pow_add]
    exact mul_dvd_mul (dvd_mul_left _ _) h1

theorem err_dvd (t : ℤ) (h1 : (61:ℤ) ∣ t-1)
    (r s m : ℕ) (hm : m ≤ r+s+1) (ht : (61:ℤ)^m ∣ -243-t^2) :
    (61:ℤ)^m ∣ err t r s := by
  induction m using Nat.strong_induction_on generalizing r s with
  | ind m ih =>
    rcases m with _|m
    · simp
    have hcv := paired_corr t _ ht r s
    have hc : (61:ℤ)^(m+1) ∣ paired t r s := by
      apply (dvd_sub_left ?_).mp hcv
      split
      · subst r
        exact (pow_dvd_pow _ (show m+1 ≤ s+1 by omega)).trans (pow_dvd_pow_of_dvd (by decide : (61:ℤ) ∣ 244) _)
      exact dvd_zero _
    have hx := peel 1 (fun j => err t j s) r (m+1) (by
      intro j hj
      exact ih _ (by omega) j s (by omega) ((pow_dvd_pow _ (Nat.sub_le _ _)).trans ht))
    have hy := peel 0 (err t r) s (m+1) (by
      intro j hj
      exact ih _ (by omega) r j (by omega) ((pow_dvd_pow _ (Nat.sub_le _ _)).trans ht))
    have hcop : IsCoprime (61:ℤ) (1+t) := by
      obtain ⟨k,hk⟩ := h1
      refine ⟨-(1+31*k),31,?_⟩
      linarith
    apply (hcop.pow_left (m:=m+1)).dvd_of_dvd_mul_left
    have hh := dvd_sub hc (dvd_add hx (dvd_mul_of_dvd_right hy t))
    unfold paired at hh
    convert hh using 1
    ring

end RedBOneOutsideHighValuationAux.Pad61

namespace RedBOneOutsideHighValuationAux.Pad61
open Finset

lemma coeff_norm (n j : ℕ) :
    (j+1)*(coeff (n+1) (j+1)).natAbs = (4*n+2)*(coeff n j).natAbs := by
  have h := congrArg Int.natAbs (coeff_step n j)
  rw [← Nat.cast_succ,show -2*(2*(n:ℤ)+1) = -((4*n+2:ℕ):ℤ) by push_cast;ring] at h
  simpa only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast] using h

lemma coeff_low {j n : ℕ} (h : j ≤ n) :
    (coeff n j).natAbs ≤ 4^j*n.choose j := by
  induction n generalizing j with
  | zero => simp [show j=0 by omega]
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      apply Nat.le_of_mul_le_mul_left _ (show 0<j+1 by omega)
      rw [coeff_norm]
      calc
        _ ≤ 4*(n+1)*(4^j*n.choose j) :=
            Nat.mul_le_mul (by omega) (ih (by omega))
        _ = 4^(j+1)*((n+1)*n.choose j) := by ring
        _ = _ := by rw [Nat.add_one_mul_choose_eq];ring

lemma coeff_high {j n : ℕ} (h : n ≤ j) :
    (coeff n j).natAbs * j.choose n ≤ 4^j := by
  induction n generalizing j with
  | zero =>
    simpa only [coeff,Int.natAbs_natCast,Nat.choose_zero_right,mul_one] using
      Nat.centralBinom_le_four_pow j
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      apply Nat.le_of_mul_le_mul_right _ (show 0<n+1 by omega)
      calc
        _ = ((j+1)*(coeff (n+1) (j+1)).natAbs)*j.choose n := by
          rw [mul_assoc,← Nat.add_one_mul_choose_eq]
          ring
        _ = (4*n+2)*((coeff n j).natAbs*j.choose n) := by rw [coeff_norm,mul_assoc]
        _ ≤ 4*(n+1)*4^j := Nat.mul_le_mul (by omega) (ih (by omega))
        _ = _ := by ring

lemma term_norm (n r s j : ℕ) :
    (part n r s j).natAbs = (coeff n j).natAbs*(r+s-j).choose s*61^j := by
  simp [part, Int.natAbs_mul,Int.natAbs_pow]

lemma sum_norm (f : ℕ → ℤ) (n : ℕ) :
    (∑ j ∈ range n, f j).natAbs ≤ ∑ j ∈ range n, (f j).natAbs := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_right ih _)

lemma den_bound (r s : ℕ) (h : s ≤ r) :
    (den r s).natAbs ≤ (r+s).choose s*245^s := by
  refine (sum_norm (part r s r) (s+1)).trans ?_
  rw [show (245:ℕ)=244+1 by decide,add_pow,mul_sum]
  refine sum_le_sum ?_
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [term_norm,one_pow,mul_one,Nat.cast_id]
  have he : (s+r-j).choose r = (r+s-j).choose (s-j) := by
    rw [add_comm s r]
    exact Nat.choose_symm_of_eq_add (by omega)
  rw [he]
  calc
    _ ≤ 4^j*(r+s).choose j*(r+s-j).choose (s-j)*61^j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        ((coeff_low (hj'.trans h)).trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose j (by omega)))))
    _ = 4^j*((r+s).choose s*s.choose j)*61^j := by
      rw [mul_assoc (4^j),← Nat.choose_mul hj']
    _ = _ := by rw [show (244:ℕ)=4*61 by decide,mul_pow];ring

lemma bin_upper (x y n k : ℕ) (h : k ≤ n) :
    x^k*y^(n-k)*n.choose k ≤ (x+y)^n := by
  rw [add_pow]
  exact single_le_sum (f:=fun j => x^j*y^(n-j)*n.choose j)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : k<n+1))

theorem den_estimate (m r : ℕ) (h : 2*m ≤ r) (hr : r ≤ 9*m) :
    (den r (2*m)).natAbs ≤ 61^(4*m) := by
  refine (den_bound _ _ h).trans ((Nat.mul_le_mul_right _
    (Nat.choose_le_choose (2*m) (by omega : r+2*m ≤ 11*m))).trans ?_)
  have hb := bin_upper 2 9 (11*m) (2*m) (by omega)
  rw [show 11*m-2*m=9*m by omega] at hb
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(2*m)*9^(9*m) by positivity)
  rw [← mul_assoc]
  apply (Nat.mul_le_mul_right _ hb).trans
  rw [pow_mul,pow_mul,pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow,← mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

private def topProd (m : ℕ) :=
  (9*m+1)*(9*m+2)*(9*m+3)*(9*m+4)*(9*m+5)*(9*m+6)*(9*m+7)*(9*m+8)*(9*m+9)

private def botProd (m : ℕ) :=
  (2*m+2)*(2*m+3)*(7*m)*(7*m+1)*(7*m+2)*(7*m+3)*(7*m+4)*(7*m+5)*(7*m+6)

set_option maxHeartbeats 1000000 in
private lemma prod_ge (m : ℕ) : 84 * botProd m ≤ topProd m := by
  rw [show topProd m = 84 * botProd m +
        (362880+6699024*m+47191356*m^2+172518912*m^3+380665509*m^4+584289825*m^5+
          713340474*m^6+682537398*m^7+415194981*m^8+110710041*m^9) by
    unfold topProd botProd
    ring]
  exact Nat.le_add_right _ _

set_option maxHeartbeats 4000000 in
private lemma prod_eq (m : ℕ) (h : 1 ≤ m) :
    (9*(m+1)).choose (2*(m+1)+1) * botProd m = (9*m).choose (2*m+1) * topProd m := by
  apply Nat.eq_of_mul_eq_mul_right
    (show 0 < (2*m+1).factorial*(7*m-1).factorial from
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : 2*m+1 ≤ 9*m)
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : 2*(m+1)+1 ≤ 9*(m+1))
  rw [show 9*m-(2*m+1)=7*m-1 by omega] at h1
  rw [show 9*(m+1)-(2*(m+1)+1)=7*m-1+7 by omega,show 2*(m+1)+1=2*m+1+2 by omega,
    show 9*(m+1)=9*m+9 by omega] at h2
  have ht : (9*m+9).factorial = (9*m).factorial * topProd m := by
    unfold topProd
    simp only [Nat.factorial_succ]
    ring
  have hb : (2*m+1+2).factorial*(7*m-1+7).factorial =
      botProd m*((2*m+1).factorial*(7*m-1).factorial) := by
    unfold botProd
    rw [show 7*m-1+7=7*m+6 by omega]
    have hsplit : (7*m).factorial = 7*m*(7*m-1).factorial := by
      have hs := Nat.factorial_succ (7*m-1)
      rwa [show 7*m-1+1=7*m by omega] at hs
    simp only [Nat.factorial_succ,hsplit]
    ring
  rw [show 9*(m+1)=9*m+9 by omega,show 2*(m+1)+1=2*m+1+2 by omega,
    mul_assoc,← hb,← mul_assoc,h2,ht,← h1]
  ac_rfl

lemma choose_ge (m : ℕ) (hm : 1 ≤ m) : 84^m ≤ (9*m).choose (2*m+1) := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m h ih =>
    apply Nat.le_of_mul_le_mul_right _ (show 0 < botProd m by unfold botProd;positivity)
    rw [prod_eq m h,pow_succ,mul_assoc]
    exact Nat.mul_le_mul ih (prod_ge m)

private lemma choose_up {j r n : ℕ} (h : 2*n ≤ j) (hj : j ≤ r) :
    r.choose n ≤ j.choose n * 2^(r-j) := by
  induction r,hj using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    have hb : (r+1).choose n ≤ r.choose n * 2 := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < r+1-n)
      rw [← Nat.choose_mul_succ_eq,mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [show r+1-j=r-j+1 by omega,pow_succ,← mul_assoc]
    exact hb.trans (Nat.mul_le_mul_right _ ih)

private lemma coeff_cap (m j : ℕ) (hm : 1 ≤ m) (hj : j ≤ 9*m) :
    (coeff (2*m+1) j).natAbs*84^m ≤ 4^j*8^(9*m-j) := by
  by_cases h : 2*(2*m+1) ≤ j
  · have hv := (choose_ge m hm).trans (choose_up h hj)
    apply (Nat.mul_le_mul_left _ hv).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul (coeff_high (by omega)) (Nat.pow_le_pow_left (by decide) _)
  have hx : (coeff (2*m+1) j).natAbs ≤ 4^j*2^(2*m+1) := by
    rcases le_total j (2*m+1) with hl|hl
    · exact (coeff_low hl).trans (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _))
    have hy := (Nat.le_mul_of_pos_right (coeff (2*m+1) j).natAbs
      (Nat.choose_pos hl)).trans (coeff_high hl)
    exact hy.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hb := (choose_ge m hm).trans (Nat.choose_le_two_pow _ _)
  apply (Nat.mul_le_mul hx hb).trans
  rw [mul_assoc,← pow_add,show (8:ℕ)=2^3 by decide,← pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

lemma num_part (m r j : ℕ) (hm : 1 ≤ m) (hr : r ≤ 9*m) (hj : j ≤ r) :
    (part (2*m+1) r (2*m) j).natAbs * 2^(r-j) * 61^(9*m-r) ≤ 2^(9*m-r)*61^(11*m) := by
  have h1 := coeff_cap m j hm (hj.trans hr)
  have h2 := bin_upper 14 1 (r+2*m-j) (2*m) (by omega)
  rw [one_pow,mul_one,show r+2*m-j=2*m+(r-j) by omega,pow_add] at h2
  have h3 := Nat.pow_le_pow_left (by decide : 8*15*2 ≤ 244) (r-j)
  have h4 := Nat.pow_le_pow_left (by decide : 4^9*15^2 ≤ 61^2*(84*14^2)) m
  rw [term_norm,show r+2*m-j=2*m+(r-j) by omega]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 84^m*14^(2*m) by positivity)
  calc
    _ = ((coeff (2*m+1) j).natAbs*84^m)*
        (14^(2*m)*(2*m+(r-j)).choose (2*m))*
        (61^j * 2^(r-j)*61^(9*m-r)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
    _ = (8*15*2)^(r-j) * (4^j*8^(9*m-r)*15^(2*m)*61^j*61^(9*m-r)) := by
      rw [show 9*m-j=9*m-r+(r-j) by omega,pow_add 8,mul_pow,mul_pow]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ h3
    _ = (4^9*15^2)^m * (2^(9*m-r)*61^(9*m)) := by
      rw [show (244:ℕ)=4*61 by decide,show (8:ℕ)=2*4 by decide,
        mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul]
      rw [show 9*m=(r-j)+j+(9*m-r) by omega] -- expand the combined exponent
      simp only [show r-j+j+(9*m-r)-r=9*m-r by omega,pow_add]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ h4
    _ = _ := by
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul,show 11*m=2*m+9*m by omega,pow_add 61 (2*m)]
      ring

private lemma geom_sum (n : ℕ) : (∑ j ∈ range (n+1), 2^j) + 1 = 2^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_range_succ _ (n+1),pow_succ _ (n+1)]
    omega

theorem num_estimate (m r : ℕ) (hm : 1 ≤ m) (hr : r ≤ 9*m) :
    (num r (2*m)).natAbs * 61^(9*m-r) ≤ 2*2^(9*m-r)*61^(11*m) := by
  have ht := sum_norm (part (2*m+1) r (2*m)) (r+1)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^r by positivity)
  unfold num evalP
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)).trans ?_
  rw [sum_mul,sum_mul]
  calc
    _ ≤ ∑ j ∈ range (r+1), 2^(9*m-r)*61^(11*m)*2^j := by
      refine sum_le_sum ?_
      intro j hj
      have h := Nat.le_of_lt_succ (mem_range.mp hj)
      exact le_trans (le_of_eq (by
        rw [show (2:ℕ)^r=2^(r-j)*2^j by rw [← pow_add,Nat.sub_add_cancel h]]
        ring)) (Nat.mul_le_mul_right _ (num_part m r j hm hr h))
    _ ≤ _ := by
      rw [← mul_sum]
      have hh := geom_sum r
      have he : ∑ j ∈ range (r+1), 2^j ≤ 2*2^r := by rw [pow_succ] at hh;omega
      exact (Nat.mul_le_mul_left _ he).trans_eq (by ring)

end RedBOneOutsideHighValuationAux.Pad61

namespace RedBOneOutsideHighValuationAux.Pad13
open Finset

/-- The coefficient of the jth power of z in the expansion of
    (1 - 4 z) to the power n - 1/2. -/
def coeff : ℕ → ℕ → ℤ
  | 0, j => Nat.centralBinom j
  | _ + 1, 0 => 1
  | n + 1, j + 1 => coeff n (j+1) - 4 * coeff n j

@[simp] lemma coeff_zero (n : ℕ) : coeff n 0 = 1 := by
  cases n <;> simp [coeff]

lemma coeff_next (n j : ℕ) :
    ((j:ℤ)+1) * coeff n (j+1) = 2*(2*(j:ℤ)+1-2*(n:ℤ))*coeff n j := by
  induction n generalizing j with
  | zero =>
    simp only [coeff, Nat.cast_zero, mul_zero, sub_zero]
    exact_mod_cast Nat.succ_mul_centralBinom_succ j
  | succ n ih =>
    rw [coeff, Nat.cast_succ]
    cases j with
    | zero =>
      rw [coeff_zero,coeff_zero,Nat.cast_zero]
      have h := ih 0
      rw [Nat.cast_zero,coeff_zero] at h
      linarith only [h]
    | succ j =>
      rw [show coeff (n+1) (j+1) = coeff n (j+1) - 4*coeff n j by rfl,Nat.cast_succ]
      have h := ih (j+1)
      rw [Nat.cast_succ] at h
      linarith only [h,ih j]

lemma coeff_step (n j : ℕ) :
    ((j:ℤ)+1)*coeff (n+1) (j+1) = -2*(2*(n:ℤ)+1)*coeff n j := by
  rw [coeff]
  linarith only [coeff_next n j]

def part (n r s j : ℕ) : ℤ :=
  coeff n j * ((r+s-j).choose s:ℤ) * 169^j

def evalP (n r s : ℕ) : ℤ := ∑ j ∈ range (r+1), part n r s j

def num (r s : ℕ) := evalP (s+1) r s
def den (r s : ℕ) := evalP r s r
def err (t : ℤ) (r s : ℕ) := num r s - t*den r s

@[simp] lemma evalP_zero (n s : ℕ) : evalP n 0 s = 1 := by
  simp [evalP, part]

@[simp] lemma num_zero (s : ℕ) : num 0 s = 1 := evalP_zero _ _
@[simp] lemma den_zero (r : ℕ) : den r 0 = 1 := evalP_zero _ _

lemma part_last (n r s : ℕ) : part n r s r = coeff n r * 169^r := by
  simp [part]

lemma evalP_add (n r s : ℕ) :
    evalP n (r+1) (s+1) = evalP n r (s+1) + evalP n (r+1) s := by
  unfold evalP
  rw [sum_range_succ _ (r+1),sum_range_succ (part n (r+1) s) (r+1),← add_assoc,
    ← sum_add_distrib,part_last,part_last]
  congr 1
  refine sum_congr rfl ?_
  intro j hj
  have hj' := mem_range.mp hj
  unfold part
  rw [show r+1+(s+1)-j=r+1+s-j+1 by omega,
    show r+(s+1)-j=r+1+s-j by omega,Nat.choose_succ_succ',Nat.cast_add]
  ring

lemma evalP_step (n r s : ℕ) :
    evalP (n+1) (r+1) s = evalP n (r+1) s - 676 * evalP n r s := by
  unfold evalP
  rw [sum_range_succ' _ (r+1),sum_range_succ' (part n (r+1) s) (r+1), add_sub_right_comm, mul_sum, ← sum_sub_distrib]
  congr 1
  · refine sum_congr rfl ?_
    intro j _
    unfold part
    rw [coeff,show r+1+s-(j+1)=r+s-j by omega,pow_succ]
    ring
  simp [part]

lemma grid (n r s : ℕ) :
    evalP (n+1) (r+1) (s+1) =
      evalP (n+1) r (s+1) + evalP n (r+1) s - 676 * evalP n r s := by
  rw [evalP_add,evalP_step n r s,add_sub_assoc]

lemma err_grid (t : ℤ) (r s : ℕ) :
    err t (r+1) (s+1) = err t r (s+1) + err t (r+1) s - 676 * err t r s := by
  unfold err num den
  rw [grid (s+1) r s,grid r s r]
  ring

private lemma choose_step (r s j : ℕ) (h : j ≤ r+1) :
    ((r:ℤ)+1)*(Nat.choose (r+1+(s+1)-j) (s+1):ℤ) -
      ((r:ℤ)+1+(s+1:ℤ))*(Nat.choose (r+(s+1)-j) (s+1):ℤ) =
    (j:ℤ)*(Nat.choose (r+1+s-j) s:ℤ) := by
  have h1 := Nat.choose_succ_right_eq (r+1+s-j) s
  rw [show r+1+s-j-s=r+1-j by omega] at h1
  have h2 : (Nat.choose (r+1+s-j) (s+1):ℤ)*((s:ℤ)+1) =
      (Nat.choose (r+1+s-j) s:ℤ)*((r:ℤ)+1-j) := by
    have h3 := congrArg (fun n : ℕ => (n:ℤ)) h1
    simpa only [Nat.cast_mul,Nat.cast_sub h,Nat.cast_succ] using h3
  rw [show r+1+(s+1)-j=r+1+s-j+1 by omega,
    show r+(s+1)-j=r+1+s-j by omega,Nat.choose_succ_succ',Nat.cast_add]
  linarith only [h2]

lemma evalP_adj (n r s : ℕ) :
    ((r:ℤ)+1)*evalP (n+1) (r+1) (s+1) -
        ((r:ℤ)+1+(s+1:ℤ))*evalP (n+1) r (s+1) =
      -338*(2*(n:ℤ)+1)*evalP n r s := by
  have he : evalP (n+1) r (s+1) = ∑ j ∈ range (r+1+1), part (n+1) r (s+1) j := by
    rw [sum_range_succ,show part (n+1) r (s+1) (r+1)=0 by
      unfold part
      rw [show r+(s+1)-(r+1)=s by omega,Nat.choose_succ_self]
      simp,add_zero]
    rfl
  rw [he,evalP,evalP,mul_sum,mul_sum,← sum_sub_distrib,mul_sum,sum_range_succ' _ (r+1)]
  have hpart (j : ℕ) (h : j ≤ r+1) :
      ((r:ℤ)+1)*part (n+1) (r+1) (s+1) j -
          ((r:ℤ)+1+(s+1:ℤ))*part (n+1) r (s+1) j =
        (j:ℤ)*coeff (n+1) j*((r+1+s-j).choose s:ℤ)*169^j := by
    unfold part
    linarith only [congrArg (fun x : ℤ => x*coeff (n+1) j*169^j) (choose_step r s j h)]
  rw [hpart 0 (by omega),Nat.cast_zero,zero_mul,zero_mul,zero_mul,add_zero]
  refine sum_congr rfl ?_
  intro j hj
  have h := mem_range.mp hj
  rw [hpart (j+1) (by omega),Nat.cast_succ,coeff_step,show r+1+s-(j+1)=r+s-j by omega,pow_succ]
  unfold part
  ring

lemma err_adj (t : ℤ) (r s : ℕ) :
    ((r:ℤ)+1)*err t (r+1) (s+1) -
        ((r:ℤ)+1+(s+1:ℤ))*err t r (s+1) =
      -338*(2*((s:ℤ)+1)+1)*err t r s := by
  have h1 := evalP_adj (s+1) r s
  rw [Nat.cast_succ] at h1
  have h2 := evalP_adj r s r
  unfold err num den
  have h3 := grid r s r
  linarith only [h1,congrArg (fun x : ℤ => t*x) h2,
    congrArg (fun x : ℤ => t*((r:ℤ)+1+(s+1:ℤ))*x) h3]

lemma adjacent (t : ℤ) (r s : ℕ) :
    err t (r+1) s ≠ 0 ∨ err t r s ≠ 0 := by
  by_contra! h
  induction s with
  | zero =>
    have h0 := h.1
    simp only [err,den_zero,num,evalP] at h0
    rw [sum_range_succ,part_last] at h0
    have h1 := h.2
    simp only [err,den_zero,num,evalP] at h1
    have hu : coeff 1 (r+1) ≠ 0 := by
      have hc : coeff 0 r ≠ 0 := by
        rw [coeff]
        exact_mod_cast Nat.centralBinom_ne_zero r
      intro hz
      have hh := coeff_step 0 r
      rw [hz] at hh
      norm_num at hh
      exact hc hh
    have heq : (∑ j ∈ range (r+1), part 1 (r+1) 0 j) =
        ∑ j ∈ range (r+1), part 1 r 0 j := by simp [part]
    rw [heq] at h0
    exact (mul_ne_zero hu (show (169:ℤ)^(r+1) ≠ 0 by positivity)) (by linarith only [h0,h1])
  | succ s ih =>
    have hl := err_adj t r s
    rw [h.1,h.2,mul_zero,mul_zero,sub_zero] at hl
    have h3 := (mul_eq_zero.mp hl.symm).resolve_left (by
      have : 0 < 2*((s:ℤ)+1)+1 := by positivity
      exact mul_ne_zero (by decide) this.ne')
    have h4 := err_grid t r s
    rw [h.1,h.2,h3] at h4
    exact ih ⟨by linarith only [h4],h3⟩

end RedBOneOutsideHighValuationAux.Pad13


namespace RedBOneOutsideHighValuationAux.Pad13
open Finset

private def atom (n j : ℕ) := coeff n j * 169^j

private def convol (a b : ℕ → ℤ) (n : ℕ) :=
  ∑ j ∈ range (n+1), a j * b (n-j)

@[simp] private lemma atom_zero (n : ℕ) : atom n 0 = 1 := by simp [atom]

@[simp] private lemma conv_zero (a b : ℕ → ℤ) : convol a b 0 = a 0*b 0 := by simp [convol]

private lemma atom_rec (n j : ℕ) :
    ((j:ℤ)+1)*atom n (j+1) = 338*(2*(j:ℤ)+1-2*(n:ℤ))*atom n j := by
  unfold atom
  rw [← mul_assoc,coeff_next,pow_succ]
  ring

private lemma weighted (a : ℕ → ℤ) (r : ℕ) :
    (r:ℤ)*convol a a r = 2*∑ j ∈ range (r+1), (j:ℤ)*a j*a (r-j) := by
  have h : (∑ j ∈ range (r+1), (j:ℤ)*a j*a (r-j)) =
      ∑ j ∈ range (r+1), ((r-j:ℕ):ℤ)*a (r-j)*a j := by
    rw [← sum_range_reflect (fun j => (j:ℤ)*a j*a (r-j)) (r+1)]
    refine sum_congr rfl ?_
    intro j hj
    have := mem_range.mp hj
    rw [Nat.add_sub_cancel, show r-(r-j)=j by omega]
  rw [two_mul]
  conv_rhs => rhs; rw [h]
  unfold convol
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j hj
  rw [Nat.cast_sub (show j ≤ r from Nat.le_of_lt_succ (mem_range.mp hj))]
  ring

private lemma conv_step (n r : ℕ) :
    ((r:ℤ)+1)*convol (atom n) (atom n) (r+1) =
       676*((r:ℤ)+1-2*(n:ℤ))*convol (atom n) (atom n) r := by
  have h := weighted (atom n) (r+1)
  rw [Nat.cast_succ,sum_range_succ' _ (r+1),Nat.cast_zero,zero_mul,zero_mul,add_zero] at h
  rw [h]
  have h1 := weighted (atom n) r
  have h2 : (∑ j ∈ range (r+1), ((j+1:ℕ):ℤ)*atom n (j+1)*atom n (r+1-(j+1))) =
      338 * (2*(∑ j ∈ range (r+1), (j:ℤ)*atom n j*atom n (r-j)) +
        (1-2*(n:ℤ))*convol (atom n) (atom n) r) := by
    unfold convol
    rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl ?_
    intro j _
    rw [Nat.cast_succ,atom_rec,Nat.add_sub_add_right]
    ring
  rw [h2,← h1]
  ring

private lemma convA (r : ℕ) : convol (atom 0) (atom 0) r = 676^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    apply mul_left_cancel₀ (show (r:ℤ)+1 ≠ 0 by positivity)
    rw [conv_step,ih,Nat.cast_zero,pow_succ]
    ring

private lemma convB (r : ℕ) :
    convol (atom 1) (atom 1) (r+1) = if r=0 then -676 else 0 := by
  induction r with
  | zero =>
    have h := conv_step 1 0
    norm_num at h ⊢
    exact h
  | succ r ih =>
    apply mul_left_cancel₀ (show ((r+1:ℕ):ℤ)+1 ≠ 0 by positivity)
    rw [conv_step,ih,ite_eq_right (Nat.succ_ne_zero _)]
    split
    · subst r
      norm_num
    ring

private lemma first_row (t : ℤ) (r : ℕ) :
    err t (r+1) 0 - err t r 0 = atom 1 (r+1) := by
  simp only [err,den_zero,num,evalP,part,Nat.choose_zero_right,Nat.cast_one,mul_one]
  rw [sum_range_succ _ (r+1)]
  unfold atom
  ring

private lemma first_col (t : ℤ) (s : ℕ) :
    err t 0 (s+1) - err t 0 s = -t*atom 0 (s+1) := by
  simp only [err,num_zero,den,evalP,part,Nat.choose_zero_right,Nat.cast_one,mul_one]
  rw [sum_range_succ _ (s+1)]
  unfold atom
  ring

private lemma conv_diff (a b c : ℕ → ℤ) (x y : ℤ) (r : ℕ)
    (h : ∀ j, b (j+1) - b j = x*c (j+1)) (hc : c 0 = 1) (hb : b 0=x+y) :
    convol a b (r+1) - convol a b r = x*convol a c (r+1) + y*a (r+1) := by
  unfold convol
  rw [sum_range_succ _ (r+1),sum_range_succ (fun j => a j * c (r+1-j)) (r+1),
    Nat.sub_self,hb,hc,add_sub_right_comm,← sum_sub_distrib]
  have hs : (∑ j ∈ range (r+1), (a j*b (r+1-j) - a j*b (r-j))) =
      x * ∑ j ∈ range (r+1), a j*c (r+1-j) := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro j hj
    have := mem_range.mp hj
    rw [← mul_sub,show r+1-j=r-j+1 by omega,h]
    ring
  rw [hs]
  ring

private lemma conv_grid (a : ℕ → ℤ) (f : ℕ → ℕ → ℤ)
    (hf : ∀ r s, f (r+1) (s+1) = f r (s+1) + f (r+1) s - 676*f r s)
    (r s : ℕ) :
    convol a (fun j => f j (s+1)) (r+1) - convol a (fun j => f j (s+1)) r -
      convol a (fun j => f j s) (r+1) + 676*convol a (fun j => f j s) r =
      a (r+1)*(f 0 (s+1) - f 0 s) := by
  unfold convol
  rw [sum_range_succ _ (r+1),sum_range_succ (fun j => a j * f (r+1-j) s) (r+1),
    Nat.sub_self]
  have hs : (∑ j ∈ range (r+1), a j*f (r+1-j) (s+1)) =
      (∑ j ∈ range (r+1), a j*f (r-j) (s+1)) +
      (∑ j ∈ range (r+1), a j*f (r+1-j) s) - 676*∑ j ∈ range (r+1), a j*f (r-j) s := by
    rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro j hj
    have := mem_range.mp hj
    rw [show r+1-j=r-j+1 by omega,hf]
    ring
  rw [hs]
  ring

private def paired (t : ℤ) (r s : ℕ) :=
  convol (atom 1) (fun j => err t j s) r + t*convol (atom 0) (err t r) s

private lemma paired_grid (t : ℤ) (r s : ℕ) :
    paired t (r+1) (s+1) =
      paired t r (s+1) + paired t (r+1) s - 676*paired t r s := by
  have h := conv_grid (atom 1) (err t) (err_grid t) r s
  have h' := conv_grid (atom 0) (fun j k => err t k j) (fun j k => by rw [err_grid];ring) s r
  rw [first_col] at h
  rw [first_row] at h'
  unfold paired
  linarith only [h,congrArg (fun u : ℤ => t*u) h']

private lemma paired_left (t : ℤ) (r : ℕ) : paired t (r+1) 0 = -675-t^2 := by
  have hh (k : ℕ) :
      paired t (k+1) 0 - paired t k 0 = if k=0 then -676 else 0 := by
    have h := conv_diff (atom 1) (fun j => err t j 0) (atom 1) 1 (-t) k
      (by intro j;rw [first_row,one_mul]) (atom_zero _) (by simp [err, sub_eq_add_neg])
    rw [convB] at h
    simp only [paired,conv_zero,atom_zero,one_mul]
    linarith only [h,congrArg (fun u : ℤ => t*u) (first_row t k)]
  induction r with
  | zero =>
    have h := hh 0
    have h0 : paired t 0 0 = 1-t^2 := by simp [paired,err];ring
    rw [h0,ite_eq_left rfl] at h
    linarith
  | succ r ih =>
    have h := hh (r+1)
    rw [ih,ite_eq_right (Nat.succ_ne_zero _)] at h
    linarith

private lemma paired_right (t : ℤ) (s : ℕ) :
    paired t 0 (s+1) - paired t 0 s = -t^2*676^(s+1) := by
  have h := conv_diff (atom 0) (err t 0) (atom 0) (-t) 1 s
    (first_col t) (atom_zero _) (by simp [err];ring)
  rw [convA] at h
  simp only [paired,conv_zero,atom_zero,one_mul]
  linarith only [congrArg (fun x : ℤ => t*x) h,first_col t s]

private lemma paired_corr (t m : ℤ) (hm : m ∣ -675-t^2) (r s : ℕ) :
    m ∣ paired t r s - (if r=0 then 676^(s+1) else 0) := by
  induction s generalizing r with
  | zero =>
    cases r with
    | zero =>
      have he : paired t 0 0 - (if (0:ℕ)=0 then 676^(0+1) else 0) = -675-t^2 := by
        simp [paired,err]
        ring
      rw [he]
      exact hm
    | succ r => simpa only [paired_left,ite_eq_right (Nat.succ_ne_zero _),sub_zero] using hm
  | succ s ih =>
    induction r with
    | zero =>
      have h := ih 0
      simp only [ite_true] at h ⊢
      have he : paired t 0 (s+1)-676^(s+1+1) =
          paired t 0 s-676^(s+1) + (-675-t^2)*676^(s+1) := by
        rw [pow_succ _ (s+1)]
        linarith only [paired_right t s]
      rw [he]
      exact dvd_add h (dvd_mul_of_dvd_left hm _)
    | succ r hr =>
      rw [ite_eq_right (Nat.succ_ne_zero _),sub_zero,paired_grid]
      have h0 := ih r
      have h1 := ih (r+1)
      rw [ite_eq_right (Nat.succ_ne_zero _),sub_zero] at h1
      have hh := dvd_add (dvd_sub hr (dvd_mul_of_dvd_right h0 676)) h1
      convert hh using 1
      split <;> ring

private lemma peel (n : ℕ) (f : ℕ → ℤ) (r m : ℕ)
    (h : ∀ j < r, (169:ℤ)^(m-(r-j)) ∣ f j) :
    (169:ℤ)^m ∣ convol (atom n) f r - f r := by
  cases r with
  | zero => simp
  | succ r =>
    unfold convol
    rw [sum_range_succ' _ (r+1),atom_zero,one_mul,Nat.sub_zero,add_sub_cancel_right]
    apply Finset.dvd_sum
    intro j hj
    have hj' := mem_range.mp hj
    have h1 := h (r+1-(j+1)) (by omega)
    rw [show r+1-(r+1-(j+1))=j+1 by omega] at h1
    apply (pow_dvd_pow (169:ℤ) (show m ≤ (j+1)+(m-(j+1)) by omega)).trans
    rw [pow_add]
    exact mul_dvd_mul (dvd_mul_left _ _) h1

theorem err_dvd (t : ℤ) (h1 : (169:ℤ) ∣ t-1)
    (r s m : ℕ) (hm : m ≤ r+s+1) (ht : (169:ℤ)^m ∣ -675-t^2) :
    (169:ℤ)^m ∣ err t r s := by
  induction m using Nat.strong_induction_on generalizing r s with
  | ind m ih =>
    rcases m with _|m
    · simp
    have hcv := paired_corr t _ ht r s
    have hc : (169:ℤ)^(m+1) ∣ paired t r s := by
      apply (dvd_sub_left ?_).mp hcv
      split
      · subst r
        exact (pow_dvd_pow _ (show m+1 ≤ s+1 by omega)).trans (pow_dvd_pow_of_dvd (by decide : (169:ℤ) ∣ 676) _)
      exact dvd_zero _
    have hx := peel 1 (fun j => err t j s) r (m+1) (by
      intro j hj
      exact ih _ (by omega) j s (by omega) ((pow_dvd_pow _ (Nat.sub_le _ _)).trans ht))
    have hy := peel 0 (err t r) s (m+1) (by
      intro j hj
      exact ih _ (by omega) r j (by omega) ((pow_dvd_pow _ (Nat.sub_le _ _)).trans ht))
    have hcop : IsCoprime (169:ℤ) (1+t) := by
      obtain ⟨k,hk⟩ := h1
      refine ⟨-(1+85*k),85,?_⟩
      linarith
    apply (hcop.pow_left (m:=m+1)).dvd_of_dvd_mul_left
    have hh := dvd_sub hc (dvd_add hx (dvd_mul_of_dvd_right hy t))
    unfold paired at hh
    convert hh using 1
    ring

end RedBOneOutsideHighValuationAux.Pad13


namespace RedBOneOutsideHighValuationAux.Pad13
open Finset

lemma coeff_norm (n j : ℕ) :
    (j+1)*(coeff (n+1) (j+1)).natAbs = (4*n+2)*(coeff n j).natAbs := by
  have h := congrArg Int.natAbs (coeff_step n j)
  rw [← Nat.cast_succ,show -2*(2*(n:ℤ)+1) = -((4*n+2:ℕ):ℤ) by push_cast;ring] at h
  simpa only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast] using h

lemma coeff_low {j n : ℕ} (h : j ≤ n) :
    (coeff n j).natAbs ≤ 4^j*n.choose j := by
  induction n generalizing j with
  | zero => simp [show j=0 by omega]
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      apply Nat.le_of_mul_le_mul_left _ (show 0<j+1 by omega)
      rw [coeff_norm]
      calc
        _ ≤ 4*(n+1)*(4^j*n.choose j) :=
            Nat.mul_le_mul (by omega) (ih (by omega))
        _ = 4^(j+1)*((n+1)*n.choose j) := by ring
        _ = _ := by rw [Nat.add_one_mul_choose_eq];ring

lemma coeff_high {j n : ℕ} (h : n ≤ j) :
    (coeff n j).natAbs * j.choose n ≤ 4^j := by
  induction n generalizing j with
  | zero =>
    simpa only [coeff,Int.natAbs_natCast,Nat.choose_zero_right,mul_one] using
      Nat.centralBinom_le_four_pow j
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      apply Nat.le_of_mul_le_mul_right _ (show 0<n+1 by omega)
      calc
        _ = ((j+1)*(coeff (n+1) (j+1)).natAbs)*j.choose n := by
          rw [mul_assoc,← Nat.add_one_mul_choose_eq]
          ring
        _ = (4*n+2)*((coeff n j).natAbs*j.choose n) := by rw [coeff_norm,mul_assoc]
        _ ≤ 4*(n+1)*4^j := Nat.mul_le_mul (by omega) (ih (by omega))
        _ = _ := by ring

lemma term_norm (n r s j : ℕ) :
    (part n r s j).natAbs = (coeff n j).natAbs*(r+s-j).choose s*169^j := by
  simp [part, Int.natAbs_mul,Int.natAbs_pow]

lemma sum_norm (f : ℕ → ℤ) (n : ℕ) :
    (∑ j ∈ range n, f j).natAbs ≤ ∑ j ∈ range n, (f j).natAbs := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_right ih _)

lemma den_bound (r s : ℕ) (h : s ≤ r) :
    (den r s).natAbs ≤ (r+s).choose s*677^s := by
  refine (sum_norm (part r s r) (s+1)).trans ?_
  rw [show (677:ℕ)=676+1 by decide,add_pow,mul_sum]
  refine sum_le_sum ?_
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [term_norm,one_pow,mul_one,Nat.cast_id]
  have he : (s+r-j).choose r = (r+s-j).choose (s-j) := by
    rw [add_comm s r]
    exact Nat.choose_symm_of_eq_add (by omega)
  rw [he]
  calc
    _ ≤ 4^j*(r+s).choose j*(r+s-j).choose (s-j)*169^j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        ((coeff_low (hj'.trans h)).trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose j (by omega)))))
    _ = 4^j*((r+s).choose s*s.choose j)*169^j := by
      rw [mul_assoc (4^j),← Nat.choose_mul hj']
    _ = _ := by rw [show (676:ℕ)=4*169 by decide,mul_pow];ring

lemma bin_upper (x y n k : ℕ) (h : k ≤ n) :
    x^k*y^(n-k)*n.choose k ≤ (x+y)^n := by
  rw [add_pow]
  exact single_le_sum (f:=fun j => x^j*y^(n-j)*n.choose j)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : k<n+1))

private def topProd (m : ℕ) :=
  (9*m+1)*(9*m+2)*(9*m+3)*(9*m+4)*(9*m+5)*(9*m+6)*(9*m+7)*(9*m+8)*(9*m+9)

private def botProd (m : ℕ) :=
  (2*m+2)*(2*m+3)*(7*m)*(7*m+1)*(7*m+2)*(7*m+3)*(7*m+4)*(7*m+5)*(7*m+6)

set_option maxHeartbeats 1000000 in
private lemma prod_ge (m : ℕ) : 84 * botProd m ≤ topProd m := by
  rw [show topProd m = 84 * botProd m +
        (362880+6699024*m+47191356*m^2+172518912*m^3+380665509*m^4+584289825*m^5+
          713340474*m^6+682537398*m^7+415194981*m^8+110710041*m^9) by
    unfold topProd botProd
    ring]
  exact Nat.le_add_right _ _

set_option maxHeartbeats 4000000 in
private lemma prod_eq (m : ℕ) (h : 1 ≤ m) :
    (9*(m+1)).choose (2*(m+1)+1) * botProd m = (9*m).choose (2*m+1) * topProd m := by
  apply Nat.eq_of_mul_eq_mul_right
    (show 0 < (2*m+1).factorial*(7*m-1).factorial from
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : 2*m+1 ≤ 9*m)
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : 2*(m+1)+1 ≤ 9*(m+1))
  rw [show 9*m-(2*m+1)=7*m-1 by omega] at h1
  rw [show 9*(m+1)-(2*(m+1)+1)=7*m-1+7 by omega,show 2*(m+1)+1=2*m+1+2 by omega,
    show 9*(m+1)=9*m+9 by omega] at h2
  have ht : (9*m+9).factorial = (9*m).factorial * topProd m := by
    unfold topProd
    simp only [Nat.factorial_succ]
    ring
  have hb : (2*m+1+2).factorial*(7*m-1+7).factorial =
      botProd m*((2*m+1).factorial*(7*m-1).factorial) := by
    unfold botProd
    rw [show 7*m-1+7=7*m+6 by omega]
    have hsplit : (7*m).factorial = 7*m*(7*m-1).factorial := by
      have hs := Nat.factorial_succ (7*m-1)
      rwa [show 7*m-1+1=7*m by omega] at hs
    simp only [Nat.factorial_succ,hsplit]
    ring
  rw [show 9*(m+1)=9*m+9 by omega,show 2*(m+1)+1=2*m+1+2 by omega,
    mul_assoc,← hb,← mul_assoc,h2,ht,← h1]
  ac_rfl

lemma choose_ge (m : ℕ) (hm : 1 ≤ m) : 84^m ≤ (9*m).choose (2*m+1) := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m h ih =>
    apply Nat.le_of_mul_le_mul_right _ (show 0 < botProd m by unfold botProd;positivity)
    rw [prod_eq m h,pow_succ,mul_assoc]
    exact Nat.mul_le_mul ih (prod_ge m)

private lemma choose_up {j r n : ℕ} (h : 2*n ≤ j) (hj : j ≤ r) :
    r.choose n ≤ j.choose n * 2^(r-j) := by
  induction r,hj using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    have hb : (r+1).choose n ≤ r.choose n * 2 := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < r+1-n)
      rw [← Nat.choose_mul_succ_eq,mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [show r+1-j=r-j+1 by omega,pow_succ,← mul_assoc]
    exact hb.trans (Nat.mul_le_mul_right _ ih)

private lemma coeff_cap (m j : ℕ) (hm : 1 ≤ m) (hj : j ≤ 9*m) :
    (coeff (2*m+1) j).natAbs*84^m ≤ 4^j*8^(9*m-j) := by
  by_cases h : 2*(2*m+1) ≤ j
  · have hv := (choose_ge m hm).trans (choose_up h hj)
    apply (Nat.mul_le_mul_left _ hv).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul (coeff_high (by omega)) (Nat.pow_le_pow_left (by decide) _)
  have hx : (coeff (2*m+1) j).natAbs ≤ 4^j*2^(2*m+1) := by
    rcases le_total j (2*m+1) with hl|hl
    · exact (coeff_low hl).trans (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _))
    have hy := (Nat.le_mul_of_pos_right (coeff (2*m+1) j).natAbs
      (Nat.choose_pos hl)).trans (coeff_high hl)
    exact hy.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hb := (choose_ge m hm).trans (Nat.choose_le_two_pow _ _)
  apply (Nat.mul_le_mul hx hb).trans
  rw [mul_assoc,← pow_add,show (8:ℕ)=2^3 by decide,← pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

lemma num_part (m r j : ℕ) (hm : 1 ≤ m) (hr : r ≤ 9*m) (hj : j ≤ r) :
    (part (2*m+1) r (2*m) j).natAbs * 2^(r-j) * 169^(9*m-r) ≤ 2^(9*m-r)*169^(11*m) := by
  have h1 := coeff_cap m j hm (hj.trans hr)
  have h2 := bin_upper 14 1 (r+2*m-j) (2*m) (by omega)
  rw [one_pow,mul_one,show r+2*m-j=2*m+(r-j) by omega,pow_add] at h2
  have h3 := Nat.pow_le_pow_left (by decide : 8*15*2 ≤ 676) (r-j)
  have h4 := Nat.pow_le_pow_left (by decide : 4^9*15^2 ≤ 169^2*(84*14^2)) m
  rw [term_norm,show r+2*m-j=2*m+(r-j) by omega]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 84^m*14^(2*m) by positivity)
  calc
    _ = ((coeff (2*m+1) j).natAbs*84^m)*
        (14^(2*m)*(2*m+(r-j)).choose (2*m))*
        (169^j * 2^(r-j)*169^(9*m-r)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
    _ = (8*15*2)^(r-j) * (4^j*8^(9*m-r)*15^(2*m)*169^j*169^(9*m-r)) := by
      rw [show 9*m-j=9*m-r+(r-j) by omega,pow_add 8,mul_pow,mul_pow]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ h3
    _ = (4^9*15^2)^m * (2^(9*m-r)*169^(9*m)) := by
      rw [show (676:ℕ)=4*169 by decide,show (8:ℕ)=2*4 by decide,
        mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul]
      rw [show 9*m=(r-j)+j+(9*m-r) by omega] -- expand the combined exponent
      simp only [show r-j+j+(9*m-r)-r=9*m-r by omega,pow_add]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ h4
    _ = _ := by
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul,show 11*m=2*m+9*m by omega,pow_add 169 (2*m)]
      ring

private lemma geom_sum (n : ℕ) : (∑ j ∈ range (n+1), 2^j) + 1 = 2^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_range_succ _ (n+1),pow_succ _ (n+1)]
    omega

theorem num_estimate (m r : ℕ) (hm : 1 ≤ m) (hr : r ≤ 9*m) :
    (num r (2*m)).natAbs * 169^(9*m-r) ≤ 2*2^(9*m-r)*169^(11*m) := by
  have ht := sum_norm (part (2*m+1) r (2*m)) (r+1)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^r by positivity)
  unfold num evalP
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)).trans ?_
  rw [sum_mul,sum_mul]
  calc
    _ ≤ ∑ j ∈ range (r+1), 2^(9*m-r)*169^(11*m)*2^j := by
      refine sum_le_sum ?_
      intro j hj
      have h := Nat.le_of_lt_succ (mem_range.mp hj)
      exact le_trans (le_of_eq (by
        rw [show (2:ℕ)^r=2^(r-j)*2^j by rw [← pow_add,Nat.sub_add_cancel h]]
        ring)) (Nat.mul_le_mul_right _ (num_part m r j hm hr h))
    _ ≤ _ := by
      rw [← mul_sum]
      have hh := geom_sum r
      have he : ∑ j ∈ range (r+1), 2^j ≤ 2*2^r := by rw [pow_succ] at hh;omega
      exact (Nat.mul_le_mul_left _ he).trans_eq (by ring)

end RedBOneOutsideHighValuationAux.Pad13

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux SmallRows

namespace Empty.Wheel

private lemma square_first {X Y g h : ℕ}
    (hg : 0<g) (hh : 0<h) (hy : Y ≤ X) (hv : Y^2 ≤ X*g^2)
    (hx : X^3 ≤ 2^148*g^7*h^20) :
    Y^15 ≤ 2^348*X*g^31*h^90 := by
  have h14 : Y^14 ≤ 2^348*g^31*h^90 := by
    by_contra! hn
    refine (Nat.pow_lt_pow_left hn (by decide : 3 ≠ 0)).not_ge ?_
    calc
      _ = (Y^2)^21 := by ring
      _ ≤ (X*g^2)^21 := Nat.pow_le_pow_left hv _
      _ = (X^3)^7*g^42 := by ring
      _ ≤ (2^148*g^7*h^20)^7*g^42 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx _)
      _ = 2^1036*g^91*h^140 := by generalize (2:ℕ)=v;ring
      _ ≤ 2^1044*g^93*h^270 := Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) (by decide : 1036 ≤ 1044))
        (Nat.pow_le_pow_right hg (by decide))) (Nat.pow_le_pow_right hh (by decide))
      _ = _ := by generalize (2:ℕ)=v;ring
  exact (Nat.mul_le_mul h14 hy).trans_eq (by ring)

private lemma square_second {X Y g h : ℕ}
    (hx : 0<X) (hg : 0<g) (he : Y^19 ≤ 2^408*X*g*h^114) :
    Y^15 ≤ 2^348*X*g^31*h^90 := by
  by_contra! hn
  refine (Nat.pow_lt_pow_left hn (by decide : 19 ≠ 0)).not_ge ?_
  calc
    _ = (Y^19)^15 := by ring
    _ ≤ (2^408*X*g*h^114)^15 := Nat.pow_le_pow_left he _
    _ = 2^6120*X^15*g^15*h^1710 := by generalize (2:ℕ)=v;ring
    _ ≤ 2^6612*X^19*g^589*h^1710 := Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by decide : 6120 ≤ 6612))
        (Nat.pow_le_pow_right hx (by decide))) (Nat.pow_le_pow_right hg (by decide)))
    _ = _ := by generalize (2:ℕ)=v;ring

set_option maxHeartbeats 1100000 in
lemma square_pair {p r q i j g h : ℕ}
    (pp : p.Prime) (op : Odd p) (pr : r.Prime) (orr : Odd r) (hne : r ≠ p)
    (pq : q.Prime) (oq : Odd q) (hq : 7 ≤ q) (h3 : 3 ∣ q-1) (hji : j ≤ i)
    (hp : sig (p^2)=q^i*g) (hr : sig (r^2)=q^j*h) :
    (q^j)^15 ≤ 2^348*q^i*g^31*h^90 := by
  have hg : 0 < g := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hp;exact (sig_pos (pow_pos pp.pos _)).ne' hp)
  have hh : 0 < h := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hr;exact (sig_pos (pow_pos pr.pos _)).ne' hr)
  have hi := pow_pos pq.pos i
  have hj := pow_pos pq.pos j
  rcases lt_or_gt_of_ne hne with hl|hl
  · have hu : p^2 ≤ q^i*g ∧ row p = q^i*g := by
      have h0 : row p=q^i*g := by
        rw [← hp,sig_pp pp]
        simp [Finset.sum_range_succ,row]
        ring
      exact ⟨by rw [← h0];unfold row;omega,h0⟩
    have hv := common_cost pr pp pq op hq h3 oq (.inl rfl) hl ⟨_,hr⟩ hp hji
    rcases outer_square pr orr pp op hl pq hq hr (show q^i ∣ row p from ⟨_,hu.2⟩) with ht|ht
    · refine square_first hg hh (Nat.pow_le_pow_right pq.pos hji) hv ?_
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hi 7)
      linarith only [Nat.pow_le_pow_left ht 2,
        Nat.mul_le_mul_left (2^148*h^20) (Nat.pow_le_pow_left hu.1 7)]
    refine square_second hi hg (ht.trans ?_)
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu.1)).trans_eq (by ring)
  have hd : q^j ∣ sig (p^2) := by
    rw [hp];exact dvd_mul_of_dvd_left (pow_dvd_pow q hji) _
  have hy := Nat.le_of_mul_le_mul_left
    (show q^j*q^j ≤ q^j*h^2 by
      rw [← sq];exact common_cost pp pr pq orr hq h3 oq (.inl rfl) hl hd hr le_rfl) hj
  calc
    _ ≤ (h^2)^15 := Nat.pow_le_pow_left hy _
    _ = h^30 := by ring
    _ ≤ h^90 := Nat.pow_le_pow_right hh (by decide)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

end Empty.Wheel

end RedBOneOutsideHighValuationAux
