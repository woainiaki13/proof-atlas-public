import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELGrid0
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELJoin
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreEmptyFourB
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreOrbit2
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreVFirst
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreVLast

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux PairBudget

namespace Empty.Outside

structure Mix where
  p : Exp
  t : Exp
  i : Exp
  j : Exp

def Valid (u v : Exp) (r : Mix) := val u r.p * val v r.i ≤ val u r.t * val v r.j
def join (r s : Mix) : Mix := ⟨add r.p s.p,add r.t s.t,add r.i s.i,add r.j s.j⟩
def times (n : ℕ) (r : Mix) : Mix := ⟨scale n r.p,scale n r.t,scale n r.i,scale n r.j⟩
def Accept (u : Exp) (r : Mix) := cmp u (slack r.p r.t) (slack r.t r.p)
def Drops (r : Mix) := r.i = add r.j (slack r.i r.j)

variable {u v : Exp} {r s : Mix}

lemma Valid.plus (h : Valid u v r) (g : Valid u v s) : Valid u v (join r s) := by
  unfold Valid join
  simp only [val_add]
  exact (mul_mul_mul_comm _ _ _ _).le.trans
    ((Nat.mul_le_mul h g).trans (mul_mul_mul_comm _ _ _ _).le)

lemma Valid.byNat (h : Valid u v r) (n : ℕ) : Valid u v (times n r) := by
  unfold Valid times
  simp only [val_scale,← mul_pow]
  exact Nat.pow_le_pow_left h n

lemma Valid.accept (h : Valid u v r) (hu : ∀ t, 0 < val u t)
    (hv : ∀ t, 0 < val v t) (hd : Drops r) : Accept u r := by
  have h' : val u r.p ≤ val u r.t := by
    apply Nat.le_of_mul_le_mul_right _ (hv r.j)
    have he := congrArg (val v) hd
    rw [val_add] at he
    exact (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_right _ (hv _)).trans_eq he.symm)).trans h
  have eq : add r.p (slack r.t r.p) = add r.t (slack r.p r.t) := by
    simp only [add,slack]
    congr 1 <;> omega
  have he := congrArg (val u) eq
  rw [val_add,val_add] at he
  apply Nat.le_of_mul_le_mul_left _ (hu r.t)
  rw [← he]
  exact Nat.mul_le_mul_right _ h'

def empty : Exp := ⟨0,0,0,0,0,0,0,0⟩
def drow : Mix := ⟨⟨2,2,0,0,2,5,0,0⟩,⟨0,0,7,7,0,0,0,0⟩,⟨21,7,0,0,0,0,0,0⟩,empty⟩
def baseG : Mix := ⟨⟨0,0,0,0,0,0,0,57⟩,empty,empty,⟨21,0,0,0,0,0,0,0⟩⟩
def baseQ : Mix := ⟨⟨0,0,0,0,0,0,0,912⟩,empty,empty,⟨329,0,0,0,0,0,0,0⟩⟩
def fromW : Mix := ⟨⟨0,0,0,0,1,0,0,0⟩,⟨0,0,1,1,0,0,0,0⟩,empty,⟨0,0,0,0,0,1,0,0⟩⟩
def intoW : Mix := ⟨fromW.t,fromW.p,fromW.j,fromW.i⟩
def ev (right : Bool) (a b : ℕ) : ℕ := if right then b else a
def small (right : Bool) : Mix :=
  ⟨⟨0,0,ev right 5 0,ev right 0 5,0,0,0,0⟩,⟨ev right 6 0,ev right 0 6,0,0,0,0,0,125⟩,
   empty,⟨0,15,0,0,0,0,0,0⟩⟩
def main (right : Bool) : Mix :=
  ⟨empty,⟨ev right 60 0,ev right 0 60,0,0,0,0,0,30936⟩,
    ⟨0,0,0,3724,0,285,0,0⟩,⟨285,4560,323,0,0,0,0,0⟩⟩
def low : Mix := ⟨empty,empty,⟨0,0,2,0,0,0,0,0⟩,⟨0,0,0,0,0,1,0,0⟩⟩
def below : Mix := ⟨empty,⟨0,0,0,0,0,0,0,1⟩,⟨0,0,1,0,0,0,0,0⟩,⟨0,4,0,0,0,0,0,0⟩⟩
def quartic : Mix := ⟨empty,⟨0,0,0,0,0,0,0,1⟩,⟨0,0,1,1,0,0,0,0⟩,⟨0,0,0,0,4,0,0,0⟩⟩
def primeLt : Mix := ⟨empty,⟨1,0,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩,empty⟩
def cubic : Mix := ⟨⟨4,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,11⟩,
  ⟨0,0,3,0,0,0,0,0⟩,⟨0,0,0,1,0,4,0,0⟩⟩
def boundU : Mix := ⟨⟨0,0,1,0,0,0,0,0⟩,⟨2,0,0,0,0,0,0,1⟩,⟨0,0,0,0,0,0,1,0⟩,empty⟩
def boundM (z : ℕ) : Mix := ⟨⟨z,0,0,1,0,0,0,0⟩,⟨0,2,0,0,0,0,0,1⟩,⟨0,0,0,0,0,0,0,1⟩,empty⟩
def prodUM : Mix := ⟨empty,empty,⟨0,0,0,0,3,0,0,0⟩,⟨0,0,0,0,0,0,1,1⟩⟩
def powI (k : ℕ) : Mix := ⟨empty,⟨0,0,0,0,1,0,0,0⟩,⟨0,0,k,0,0,0,0,0⟩,empty⟩
def digit (k K : ℕ) : Mix := ⟨empty,⟨0,0,0,0,0,4,0,K⟩,⟨0,0,1,0,0,0,0,0⟩,⟨0,0,0,4*k-1,0,0,0,0⟩⟩
def cofac : Mix := ⟨empty,empty,⟨0,0,0,1,0,0,0,0⟩,⟨0,1,0,0,0,0,0,0⟩⟩
def profU (n : ℕ) : Mix := ⟨empty,empty,⟨0,0,0,0,n+1,0,0,0⟩,⟨0,0,0,0,0,0,1,0⟩⟩
def profM (n : ℕ) : Mix := ⟨empty,empty,⟨0,0,0,0,n+1,0,0,0⟩,⟨0,0,0,0,0,0,0,1⟩⟩
def profT (n : ℕ) : Mix := ⟨empty,⟨0,0,0,0,0,0,1,1⟩,⟨0,0,0,0,n+1,0,0,0⟩,empty⟩

def g7 := join drow baseG
def lowPay (b : Bool) := join (times 7 (small b)) (times 15 g7)
def floorF (b : Bool) := join (join (times 7 (main b)) (times 1995 fromW))
  (join (times 4560 drow) (times 285 baseQ))
def lowF (b : Bool) := join (times 2 (floorF b)) (times 2261 (join low intoW))
def tinyF (b : Bool) := join (floorF b) (join (times 2261 below) (times 1292 g7))
def floorP (b : Bool) := join (floorF b) (times 2261 quartic)
def highF (b : Bool) := join (floorP b) (times 9044 primeLt)
def cubF (b : Bool) := join (times 3 (floorF b)) (join (times 2261 cubic) (times 9044 intoW))
def powF (b : Bool) (k : ℕ) := join (times k (floorF b)) (times 2261 (powI k))
def umF (b : Bool) (z : ℕ) := join (times 3 (floorP b))
  (times 9044 (join (join prodUM boundU) (boundM z)))
def digF (b : Bool) (k K : ℕ) := join (join (floorF b) (times 2261 (digit k K)))
  (times (323*(4*k-1)-3724) (join g7 (times 7 cofac)))
def divU (b : Bool) (n : ℕ) := join (times (n+1) (floorP b)) (times 9044 (join (profU n) boundU))
def divM (b : Bool) (z n : ℕ) := join (times (n+1) (floorP b)) (times 9044 (join (profM n) (boundM z)))
def divT (b : Bool) (n : ℕ) := join (times (n+1) (floorP b)) (times 9044 (profT n))

structure Costs (u : Exp) (b : Bool) (z : ℕ) : Prop where
  high : Accept u (highF b)
  cube : Accept u (cubF b)
  cost : ∀ k K : ℕ, 1 ≤ k → 2*(64*k^3)^4 ≤ 2^K →
    Accept u (powF b k) ∨ Accept u (umF b z) ∨ Accept u (digF b k K)
  split : ∀ l m t : ℕ, l+m+t=3 →
    Accept u (divU b l) ∨ Accept u (divM b z m) ∨ Accept u (divT b t)

def All (u : Exp) (b : Bool) (z : ℕ) : Prop :=
  Accept u (lowPay b) ∨ Accept u (lowF b) ∨ Accept u (tinyF b) ∨ Costs u b z

variable {b : Bool} {z : ℕ}

structure Bundle (u v : Exp) (b : Bool) (z : ℕ) : Prop where
  hu : ∀ t, 0 < val u t
  hv : ∀ t, 0 < val v t
  hlim : Valid u v drow
  hg : Valid u v baseG
  hq : Valid u v baseQ
  hw : Valid u v fromW
  hy : Valid u v intoW
  hcases : Valid u v (small b) ∨ Valid u v (main b) ∧ (Valid u v low ∨ Valid u v below ∨
    Valid u v quartic ∧ Valid u v primeLt ∧ Valid u v cubic ∧ Valid u v boundU ∧
    Valid u v (boundM z) ∧ Valid u v cofac ∧
    (∀ k K, 1 ≤ k → 2*(64*k^3)^4 ≤ 2^K → Valid u v (powI k) ∨ Valid u v prodUM ∨
      Valid u v (digit k K)) ∧
    (∀ l m t, l+m+t=3 → Valid u v (profU l) ∨ Valid u v (profM m) ∨ Valid u v (profT t)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem Bundle.close (d : Bundle u v b z) : All u b z := by
  have hg := d.hlim.plus d.hg
  rcases d.hcases with h|⟨h,hc⟩
  · exact .inl (((h.byNat 7).plus (hg.byNat 15)).accept d.hu d.hv (by
        simp [Drops,join,times,scale,add,slack,small,drow,baseG,baseQ,fromW,intoW,
          low,below,main,quartic,primeLt,cubic,prodUM,boundU,boundM,empty]))
  have hf := ((h.byNat 7).plus (d.hw.byNat 1995)).plus
    ((d.hlim.byNat 4560).plus (d.hq.byNat 285))
  rcases hc with hl|ht|⟨hq,hp,hc,hu,hm,hh,hd,hs⟩
  · exact .inr (.inl (((hf.byNat 2).plus ((hl.plus d.hy).byNat 2261)).accept d.hu d.hv (by
        simp [Drops,join,times,scale,add,slack,small,drow,baseG,baseQ,fromW,intoW,
          low,below,main,quartic,primeLt,cubic,prodUM,boundU,boundM,empty])))
  · exact .inr (.inr (.inl ((hf.plus ((ht.byNat 2261).plus
      (hg.byNat 1292))).accept d.hu d.hv (by
        simp [Drops,join,times,scale,add,slack,small,drow,baseG,baseQ,fromW,intoW,
          low,below,main,quartic,primeLt,cubic,prodUM,boundU,boundM,empty]))))
  have hf' := hf.plus (hq.byNat 2261)
  refine .inr (.inr (.inr ⟨(hf'.plus (hp.byNat 9044)).accept d.hu d.hv (by
        simp [Drops,join,times,scale,add,slack,small,drow,baseG,baseQ,fromW,intoW,
          low,below,main,quartic,primeLt,cubic,prodUM,boundU,boundM,empty]),
    ((hf.byNat 3).plus ((hc.byNat 2261).plus (d.hy.byNat 9044))).accept d.hu d.hv (by
        simp [Drops,join,times,scale,add,slack,small,drow,baseG,baseQ,fromW,intoW,
          low,below,main,quartic,primeLt,cubic,prodUM,boundU,boundM,empty]),?_,?_⟩))
  · intro k K hk hK
    rcases hd k K hk hK with hk'|hm'|hd'
    · refine .inl (((hf.byNat k).plus (hk'.byNat 2261)).accept d.hu d.hv ?_)
      change Drops (powF b k)
      simp only [Drops,powF,floorF,join,times,scale,add,slack,empty,main,fromW,drow,baseQ,powI]
      simp <;> omega
    · exact .inr (.inl (((hf'.byNat 3).plus (((hm'.plus hu).plus hm).byNat 9044)).accept d.hu d.hv (by
        simp [Drops,join,times,scale,add,slack,small,drow,baseG,baseQ,fromW,intoW,
          low,below,main,quartic,primeLt,cubic,prodUM,boundU,boundM,empty])))
    · refine .inr (.inr (((hf.plus (hd'.byNat 2261)).plus
        ((hg.plus (hh.byNat 7)).byNat (323*(4*k-1)-3724))).accept d.hu d.hv ?_))
      change Drops (digF b k K)
      simp only [Drops,digF,floorF,join,times,scale,add,slack,empty,main,fromW,drow,baseQ,digit,g7,baseG,cofac]
      simp <;> omega
  · intro l m t ht
    rcases hs l m t ht with hu'|hm'|ht'
    · refine .inl (((hf'.byNat (l+1)).plus ((hu'.plus hu).byNat 9044)).accept d.hu d.hv ?_)
      change Drops (divU b l)
      simp only [Drops,divU,floorP,floorF,join,times,scale,add,slack,empty,main,fromW,drow,baseQ,
        quartic,profU,boundU]
      simp <;> omega
    · refine .inr (.inl (((hf'.byNat (m+1)).plus ((hm'.plus hm).byNat 9044)).accept d.hu d.hv ?_))
      change Drops (divM b z m)
      simp only [Drops,divM,floorP,floorF,join,times,scale,add,slack,empty,main,fromW,drow,baseQ,
        quartic,profM,boundM]
      simp <;> omega
    refine .inr (.inr (((hf'.byNat (t+1)).plus (ht'.byNat 9044)).accept d.hu d.hv ?_))
    change Drops (divT b t)
    simp only [Drops,divT,floorP,floorF,join,times,scale,add,slack,empty,main,fromW,drow,baseQ,
      quartic,profT]
    simp <;> omega

end Empty.Outside

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux PairBudget

namespace Empty.Outside

variable {a b c q e s α β i T L G j z U M k K F h Y p : ℕ}

lemma allocate (pp : p.Prime) (hu : 0 < U) (hm : 0 < M) (ht : 0 < T)
    (hd : p^4 ∣ U*M*T) :
    (p^3 ≤ U*M ∨ p^2 ∣ T) ∧
    ∀ l m t : ℕ, l+m+t=3 → p^(l+1) ≤ U ∨ p^(m+1) ≤ M ∨ p^(t+1) ≤ 2*T := by
  have hum := Nat.mul_pos hu hm
  have h := (pp.pow_dvd_iff_le_factorization (Nat.mul_pos hum ht).ne').mp hd
  rw [Nat.factorization_mul hum.ne' ht.ne', Finsupp.add_apply] at h
  constructor
  · by_cases h2 : 2 ≤ T.factorization p
    · exact .inr ((pp.pow_dvd_iff_le_factorization ht.ne').mpr h2)
    exact .inl (Nat.le_of_dvd hum ((pp.pow_dvd_iff_le_factorization hum.ne').mpr (by omega)))
  intro l m t hl
  rw [Nat.factorization_mul hu.ne' hm.ne', Finsupp.add_apply] at h
  by_cases h1 : l+1 ≤ U.factorization p
  · exact .inl (Nat.le_of_dvd hu ((pp.pow_dvd_iff_le_factorization hu.ne').mpr h1))
  by_cases h2 : m+1 ≤ M.factorization p
  · exact .inr (.inl (Nat.le_of_dvd hm ((pp.pow_dvd_iff_le_factorization hm.ne').mpr h2)))
  exact .inr (.inr ((Nat.le_of_dvd ht
    ((pp.pow_dvd_iff_le_factorization ht.ne').mpr (show t+1 ≤ T.factorization p by omega))).trans
    (by omega)))

private lemma between {F I k : ℕ} (hF : 0 < F) (hf : F ≤ I) (hi : I < F^k) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧ F^t ≤ I ∧ I ≤ F^(t+1) := by
  induction k with
  | zero => rw [pow_zero] at hi;omega
  | succ k ih =>
    rcases lt_or_ge I (F^k) with h|h
    · obtain ⟨t,h1,h2,h3,h4⟩ := ih h
      exact ⟨t,h1,by omega,h3,h4⟩
    have hk : 1 ≤ k := by
      by_contra! h0
      rw [show k=0 by omega,pow_one] at hi
      omega
    exact ⟨k,hk,by omega,h,hi.le⟩

set_option maxHeartbeats 1400000 in
theorem digit_bound (pp : p.Prime) (pq : q.Prime) (hh : 0 < h) (hF : 0 < F)
    (hl : 1 < L) (hlq : ¬ q ∣ L) (hpow : ∃ r : ℕ, F=q^r) (hf : F ≤ q^i)
    (he : F*h=p^4+p^3+p^2+p+1) (hu : F*h ≤ 2*p^4)
    (hi : p^2 ∣ q^i+L) (hk : 1 ≤ k) (hK : 2*(64*k^3)^4 ≤ 2^K) :
    F^k ≤ q^i ∨ F ≤ 2^K*L^4*h^(4*k-1) := by
  rcases le_or_gt (F^k) (q^i) with h0|h0
  · exact .inl h0
  right
  obtain ⟨t,h1,h2,h3,h4⟩ := between hF hf h0
  have hp : p ≤ 64*k^3*h^k*L := by
    have hy := row_remainder pp.two_le h1 hl hh he pq hlq hpow ⟨i,rfl⟩ h3 h4 hi
    exact hy.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)) (Nat.pow_le_pow_right hh h2)))
  apply Nat.le_of_mul_le_mul_right _ hh
  calc
    _ ≤ 2*p^4 := hu
    _ ≤ 2*(64*k^3*h^k*L)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)
    _ = 2*(64*k^3)^4*L^4*h^(4*k) := by rw [mul_comm 4 k,pow_mul];ring
    _ ≤ 2^K*L^4*h^(4*k) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK)
    _ = _ := by rw [mul_assoc _ (h^(4*k-1)),← pow_succ,Nat.sub_add_cancel (by omega)]

private lemma positive {a b x r i l t k : ℕ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hr : 0 < r) (hi : 0 < i) (hl : 0 < l) (ht : 0 < t) (hk : 0 < k) :
    ∀ n, 0 < val ⟨a,b,x,r,i,l,t,k⟩ n := by
  intro n
  simp only [val]
  positivity

def params (a b q α β i T L : ℕ) : Exp := ⟨a,b,q^α,q^β,q^i,L,T,2⟩
def aux (q G F h p Y U M : ℕ) : Exp := ⟨q,G,F,h,p,Y,U,M⟩

set_option maxRecDepth 5000 in
theorem common (d : Budget a b q s α β i L G j) (hu : 0 < U) (hm : 0 < M)
    (ht : 0 < T) (hF : 0 < F) (hh : 0 < h) (hp : 0 < p) :
    let u := params a b q α β i T L
    let v := aux q G F h p (weight q s) U M
    (∀ t, 0 < val u t) ∧ (∀ t, 0 < val v t) ∧ Valid u v drow ∧ Valid u v baseG ∧
      Valid u v baseQ ∧ Valid u v fromW ∧ Valid u v intoW := by
  dsimp only
  have pq := d.h.pq.pos
  have pw : 0 < weight q s := Nat.mul_pos pq (pow_pos pq _)
  refine ⟨positive d.h.pa.pos d.h.pb.pos (pow_pos pq _) (pow_pos pq _) (pow_pos pq _)
    (lt_of_lt_of_le (by decide) d.h.hl) ht (by decide),positive pq d.hg hF hh hp pw hu hm,
    ?_,?_,?_,?_,?_⟩
  · simp only [Valid,drow,empty,val,params,aux,pow_zero,one_mul,mul_one]
    have hh := (lt_of_not_ge d.limit).le
    rw [mul_pow (q^3) G,← pow_mul q 3 7] at hh
    simpa only [show (3:ℕ)*7=21 by decide,mul_comm,mul_left_comm,mul_assoc] using hh
  · simp only [Valid,baseG,empty,val,params,aux,pow_zero,one_mul,mul_one]
    exact le_trans (by decide : 2^57 ≤ 7^21) (Nat.pow_le_pow_left d.h.hq _)
  · simp only [Valid,baseQ,empty,val,params,aux,pow_zero,one_mul,mul_one]
    exact le_trans (by decide +kernel : 2^912 ≤ 7^329) (Nat.pow_le_pow_left d.h.hq _)
  · simp only [Valid,fromW,empty,val,params,aux,pow_zero,pow_one,one_mul,mul_one]
    exact (d.hI.trans (by ac_rfl)).le
  simp only [Valid,intoW,fromW,empty,val,params,aux,pow_zero,pow_one,one_mul,mul_one]
  exact (d.hI.trans (by ac_rfl)).ge

private lemma large_xr (d : Input a b q α β i L) : 3 ≤ q^α*q^β := by
  by_contra! h
  have ha := d.pa.pos
  have hb := d.pb.pos
  have hq := d.pq.pos
  have hl := d.hl
  apply d.hbad
  calc
    _ = (q^α*q^β)^7 := (mul_pow _ _ _).symm
    _ ≤ 2^7 := Nat.pow_le_pow_left (show q^α*q^β ≤ 2 by omega) _
    _ ≤ 2^58 := by decide
    _ ≤ 2^58*(a^2*b^2*(q^i)^2*L^5) := Nat.le_mul_of_pos_right _ (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1700000 in
theorem high_inputs (d : Budget a b q s α β i L G j) (hT : T ∣ q^i+L)
    (hu : 0 < U) (hm : 0 < M) (ht : 0 < T) (hF : 0 < F) (hh : 0 < h)
    (hd : weight q s+j=U*M*T) (pp : p.Prime) (op : Odd p)
    (h4 : p^4 ∣ weight q s+j) (hpow : ∃ r : ℕ, F=q^r)
    (he : sig (p^4)=F*h) (hc : F^3 ≤ 8*j^4*h) :
    F*h ≤ 2*p^4 ∧ a^4*F^3 ≤ 2^11*(h*(weight q s)^4) ∧
    (∀ k K : ℕ, 1 ≤ k → 2*(64*k^3)^4 ≤ 2^K →
      F^k ≤ q^i ∨ p^3 ≤ U*M ∨ F ≤ 2^K*L^4*h^(4*k-1)) ∧
    ∀ l m t : ℕ, l+m+t=3 → p^(l+1) ≤ U ∨ p^(m+1) ≤ M ∨ p^(t+1) ≤ 2*T := by
  have hp := pp.pos
  have hp3 : 3 ≤ p := by have := pp.two_le;obtain ⟨w,hw⟩ := op;omega
  have hrow : F*h = p^4+p^3+p^2+p+1 := by
    rw [← he,sig_pp pp]
    simp [Finset.sum_range_succ]
    ring
  have hf4 : F*h ≤ 2*p^4 := by
    rw [← he]
    apply Nat.le_of_mul_le_mul_left _ hp
    exact (sig_pp_bounds pp hp3 (by decide : 0 < 4)).2.trans (by
      linarith only [Nat.mul_le_mul_right (p^4) (show p+2 ≤ 2*p by omega)])
  have hfi : F ≤ q^i := by
    have hp4 := Nat.le_of_dvd (show 0 < weight q s+j by have := d.hj;omega) h4
    have hj : 2*j ≤ weight q s := by
      linarith only [d.haj,Nat.mul_le_mul_right j d.h.ha,Nat.zero_le j]
    rw [d.hI, mul_assoc]
    exact (Nat.le_mul_of_pos_right _ hh).trans (hf4.trans (le_trans
      (show 2*p^4 ≤ weight q s*3 by omega) (Nat.mul_le_mul_left _ (large_xr d.h))))
  have hch : a^4*F^3 ≤ 2^11*(h*(weight q s)^4) := by
    have hj : a*j ≤ 4*weight q s := by linarith only [d.haj,Nat.zero_le (weight q s)]
    linarith only [Nat.mul_le_mul_left (a^4) hc,
      Nat.mul_le_mul_right h (Nat.pow_le_pow_left hj 4)]
  obtain ⟨hs,hlt⟩ := allocate pp hu hm ht (hd ▸ h4)
  refine ⟨hf4,hch,?_,hlt⟩
  intro k K hk hK
  rcases hs with hs|hs
  · exact .inr (.inl hs)
  rcases digit_bound pp d.h.pq hh hF (lt_of_lt_of_le (by decide) d.h.hl) d.h.hlq
      hpow hfi hrow hf4 (hs.trans hT) hk hK with h|h
  · exact .inl h
  exact .inr (.inr h)

private lemma witness (d : Budget a b q s α β i L G j)
    (hz : z ≤ 2) (hb : a^z ∣ row b) (hI : q^i+L=a^(2-z)*b^2*T) :
    ∃ U M : ℕ, 0 < U ∧ 0 < M ∧ 0 < T ∧ weight q s+j=U*M*T ∧
      q^α*U ≤ a^2*2 ∧ a^z*(q^β)*M ≤ b^2*2 := by
  obtain ⟨U,hU⟩ := d.h.hA
  have hm := (((Nat.coprime_primes d.h.pa d.h.pq).mpr d.h.hqa.ne').pow_left z
    |>.pow_right β).mul_dvd_of_dvd_of_dvd hb d.h.hB
  obtain ⟨M,hM⟩ := hm
  have hu : 0 < U := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hU;unfold row at hU;omega)
  have hm : 0 < M := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hM;unfold row at hM;omega)
  have ht : 0 < T := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hI;have := d.h.hl;omega)
  have ha := d.h.ha
  have hab := d.h.hab
  refine ⟨U,M,hu,hm,ht,?_,?_,?_⟩
  · have hh := d.he
    rw [hU,hM,hI] at hh
    have hq := d.h.pq.pos
    have ha0 := d.h.pa.pos
    have hb0 := d.h.pb.pos
    apply Nat.eq_of_mul_eq_mul_right (show 0 < a^2*b^2*(q^α*q^β) by positivity)
    rw [mul_assoc (weight q s+j) (a^2) (b^2),mul_assoc _ (a^2*b^2) (q^α*q^β)] at hh
    rw [hh]
    calc
      _ = a^z*a^(2-z)*(q^α*q^β)*(U*M*T)*b^2 := by ring
      _ = _ := by rw [← pow_add,Nat.add_sub_of_le hz];ring
  · rw [← hU,mul_comm (a^2)];exact (row_bound (by omega : 3 ≤ a)).le
  rw [← hM,mul_comm (b^2)];exact (row_bound (by omega : 3 ≤ b)).le

set_option maxHeartbeats 24000000 in
theorem obtain_all (d : Budget a b q s α β i L G j) (d0 : Data a b c q e s)
    (h3 : 3 ∣ q-1) (hz : z ≤ 2) (hb : a^z ∣ row b)
    (ds : Interpolation.Setup a b q α β i T L (2-z) 2) (right : Bool) :
    All (params a b q α β i T L) right z := by
  obtain ⟨U,M,hu,hm,ht,hd,hU,hM⟩ := witness d hz hb ds.he
  have hd0 : s ∣ G*(weight q s+j) := ⟨_,d.hbal.trans (mul_comm _ _)⟩
  let u := params a b q α β i T L
  let v := fun F h p => aux q G F h p (weight q s) U M
  have finish {F h p : ℕ} (hF : 0 < F) (hh : 0 < h) (hp : 0 < p)
      (hc : Valid u (v F h p) (small right) ∨ Valid u (v F h p) (main right) ∧
        (Valid u (v F h p) low ∨ Valid u (v F h p) below ∨
        Valid u (v F h p) quartic ∧ Valid u (v F h p) primeLt ∧ Valid u (v F h p) cubic ∧
        Valid u (v F h p) boundU ∧ Valid u (v F h p) (boundM z) ∧ Valid u (v F h p) cofac ∧
        (∀ k K, 1 ≤ k → 2*(64*k^3)^4 ≤ 2^K → Valid u (v F h p) (powI k) ∨
          Valid u (v F h p) prodUM ∨ Valid u (v F h p) (digit k K)) ∧
        (∀ l m t, l+m+t=3 → Valid u (v F h p) (profU l) ∨ Valid u (v F h p) (profM m) ∨
          Valid u (v F h p) (profT t)))) : All u right z := by
    obtain ⟨hu',hv',hl,hg,hq,hw,hy⟩ := common d hu hm ht hF hh hp
    exact Bundle.close (u:=u) (v:=v F h p) ⟨hu',hv',hl,hg,hq,hw,hy,hc⟩
  have hx : (q^(ev right α β))^5 ≤ 2^125*(ev right a b)^6*G^15 ∨
      ∃ F h : ℕ, 0 < F ∧ 0 < h ∧ h ≤ G ∧
        (weight q s)^285*h^3724 ≤ 2^30936*q^285*(ev right a b)^60*F^323*G^4560 ∧
        (F^2 ≤ weight q s ∨ F^3 ≤ 8*j^4*h ∨ F ≤ 2*G^4) ∧
        (F^2 ≤ weight q s ∨ F ≤ 2*G^4 ∨ ∃ p r : ℕ, p.Prime ∧ Odd p ∧ p<a ∧ F=q^r ∧
          sig (p^4)=F*h ∧ p^4 ∣ weight q s+j) := by
    cases right
    · exact d0.outer_rows_refined d.h.hq h3 d.hj d.hjq d.hG hd0 d.h.pa d.h.oa le_rfl d.h.hA
    exact d0.outer_rows_refined d.h.hq h3 d.hj d.hjq d.hG hd0 d.h.pb d.h.ob d.h.hab.le d.h.hB
  rcases hx with hx|⟨F,h,hF,hh,hg,hmain,hsize,hrow⟩
  · apply finish (F:=1) (h:=1) (p:=1) (by decide) (by decide) (by decide)
    left
    cases right <;>
      simpa only [Valid,small,val,u,v,params,aux,ev,empty,pow_zero,one_mul,mul_one,
        Bool.false_eq_true,ite_false,ite_true,mul_comm,mul_left_comm,mul_assoc] using hx
  have hx {p : ℕ} : Valid u (v F h p) (main right) := by
    cases right <;>
      simpa only [Valid,main,val,u,v,params,aux,ev,empty,pow_zero,one_mul,mul_one,
        Bool.false_eq_true,ite_false,ite_true,mul_comm,mul_left_comm,mul_assoc] using hmain
  by_cases hlo : F^2 ≤ weight q s
  · apply finish hF hh (p:=1) (by decide)
    exact .inr ⟨hx,.inl (by
      simpa only [Valid,low,val,u,v,params,aux,empty,pow_zero,pow_one,one_mul,mul_one] using hlo)⟩
  by_cases hti : F ≤ 2*G^4
  · apply finish hF hh (p:=1) (by decide)
    exact .inr ⟨hx,.inr (.inl (by
      simpa only [Valid,below,val,u,v,params,aux,empty,pow_zero,pow_one,one_mul,mul_one] using hti))⟩
  obtain ⟨p,r,pp,op,hpa,hpow,hrow,hd4⟩ := ((hrow.resolve_left hlo).resolve_left hti)
  have hc := (hsize.resolve_left hlo).resolve_right hti
  have hT : T ∣ q^i+L := by rw [ds.he];exact dvd_mul_left _ _
  obtain ⟨hq,hc',hk,hs⟩ := high_inputs d hT hu hm ht hF hh hd pp op hd4 ⟨r,hpow⟩ hrow hc
  apply finish hF hh pp.pos
  simpa only [Valid,quartic,primeLt,cubic,boundU,boundM,cofac,powI,prodUM,digit,
      profU,profM,profT,val,u,v,params,aux,empty,pow_zero,pow_one,one_mul,mul_one,
      mul_comm,mul_left_comm,mul_assoc] using
    (show Valid u (v F h p) (small right) ∨ Valid u (v F h p) (main right) ∧
      (Valid u (v F h p) low ∨ Valid u (v F h p) below ∨
      F*h ≤ 2*p^4 ∧ p ≤ a ∧ a^4*F^3 ≤ 2^11*(h*(weight q s)^4) ∧
      q^α*U ≤ a^2*2 ∧ a^z*(q^β)*M ≤ b^2*2 ∧ h ≤ G ∧
      (∀ k K : ℕ, 1 ≤ k → 2*(64*k^3)^4 ≤ 2^K →
        F^k ≤ q^i ∨ p^3 ≤ U*M ∨ F ≤ 2^K*L^4*h^(4*k-1)) ∧
      ∀ l m t : ℕ, l+m+t=3 → p^(l+1) ≤ U ∨ p^(m+1) ≤ M ∨ p^(t+1) ≤ 2*T) from
        .inr ⟨hx,.inr (.inr ⟨hq,hpa.le,hc',hU,hM,hg,hk,hs⟩)⟩)

end Empty.Outside

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux.Empty.Grid.GridUp01
open PairBudget Interpolation

private def f73 : List Term := [⟨0,0,0,1⟩,⟨0,0,1,-1⟩]

abbrev group73 (u : Exp) : Prop :=
  options u (rows [⟨0,1,0⟩] [⟨0,0,1⟩] false 1 0 1)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply73 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : L ≤ T)
    (hr : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1)) :
    group73 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=true) ht (lo:=false) hl f73
    [⟨0,1,0⟩,⟨1,0,0⟩,⟨0,0,1⟩] [⟨0,1,0⟩] [⟨0,0,1⟩]
    1 0 1 2 2 (by decide +kernel)

private def f74 : List Term := [⟨0,0,0,312⟩,⟨1,0,0,-552⟩,⟨0,1,0,-840⟩,⟨2,0,0,-957⟩,⟨1,1,0,-1400⟩,⟨0,2,0,-165⟩,⟨0,0,1,2⟩,⟨3,0,0,-651⟩,⟨2,1,0,-375⟩,⟨1,2,0,885⟩,⟨0,3,0,321⟩,⟨1,0,1,-84⟩,⟨0,1,1,-210⟩,⟨4,0,0,-381⟩,⟨3,1,0,30⟩,⟨2,2,0,1485⟩,⟨1,3,0,1038⟩,⟨0,4,0,195⟩,⟨2,0,1,-87⟩,⟨1,1,1,-450⟩,⟨0,2,1,-159⟩,⟨5,0,0,-111⟩,⟨4,1,0,-125⟩,⟨3,2,0,435⟩,⟨2,3,0,561⟩,⟨1,4,0,235⟩,⟨0,5,0,33⟩,⟨3,0,1,-49⟩,⟨2,1,1,-195⟩,⟨1,2,1,129⟩,⟨0,3,1,-85⟩]

abbrev group74 (u : Exp) : Prop :=
  options u (rows [⟨0,6,0⟩,⟨2,3,0⟩,⟨3,1,0⟩,⟨0,0,1⟩] [⟨0,3,1⟩,⟨0,5,0⟩] false 1 0 14)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply74 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : L ≤ T)
    (hr : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1)) :
    group74 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=true) ht (lo:=false) hl f74
    [⟨0,6,0⟩,⟨1,5,0⟩,⟨2,3,0⟩,⟨3,1,0⟩,⟨4,0,0⟩,⟨0,0,1⟩] [⟨0,6,0⟩,⟨2,3,0⟩,⟨3,1,0⟩,⟨0,0,1⟩] [⟨0,3,1⟩,⟨0,5,0⟩]
    1 0 14 7 7 (by decide +kernel)

private def f75 : List Term := [⟨0,0,0,-45⟩,⟨0,0,1,-15⟩,⟨1,1,0,24⟩,⟨0,0,2,1⟩,⟨1,1,1,40⟩,⟨2,2,0,-5⟩]

abbrev group75 (u : Exp) : Prop :=
  options u (rows [⟨0,5,0⟩,⟨0,0,1⟩] [⟨0,0,2⟩,⟨1,1,1⟩,⟨2,2,0⟩] false 2 0 8)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply75 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : L ≤ T)
    (hr : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1)) :
    group75 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=true) ht (lo:=false) hl f75
    [⟨0,5,0⟩,⟨1,4,0⟩,⟨2,3,0⟩,⟨3,2,0⟩,⟨4,1,0⟩,⟨5,0,0⟩,⟨0,0,1⟩] [⟨0,5,0⟩,⟨0,0,1⟩] [⟨0,0,2⟩,⟨1,1,1⟩,⟨2,2,0⟩]
    2 0 8 6 6 (by decide +kernel)

private def f76 : List Term := [⟨0,0,0,-6⟩,⟨1,0,0,-24⟩,⟨2,0,0,-45⟩,⟨3,0,0,-60⟩,⟨4,0,0,-54⟩,⟨5,0,0,-36⟩,⟨6,0,0,-15⟩,⟨0,2,1,1⟩,⟨7,0,0,-4⟩]

abbrev group76 (u : Exp) : Prop :=
  options u (rows [⟨4,0,0⟩,⟨0,0,1⟩] [⟨0,2,1⟩,⟨7,0,0⟩] false 1 0 8)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply76 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : L ≤ T)
    (hr : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1)) :
    group76 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=true) ht (lo:=false) hl f76
    [⟨4,0,0⟩,⟨0,0,1⟩] [⟨4,0,0⟩,⟨0,0,1⟩] [⟨0,2,1⟩,⟨7,0,0⟩]
    1 0 8 9 2 (by decide +kernel)

private def f77 : List Term := [⟨0,0,0,105⟩,⟨1,1,0,-84⟩,⟨0,0,1,21⟩,⟨2,2,0,35⟩,⟨1,1,1,-70⟩,⟨0,0,2,-1⟩,⟨3,3,0,-6⟩]

abbrev group77 (u : Exp) : Prop :=
  options u (rows [⟨0,6,0⟩,⟨0,0,1⟩] [⟨0,0,2⟩,⟨1,1,1⟩,⟨3,3,0⟩] false 2 0 9)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply77 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : L ≤ T)
    (hr : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1)) :
    group77 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=true) ht (lo:=false) hl f77
    [⟨0,6,0⟩,⟨1,5,0⟩,⟨2,4,0⟩,⟨3,3,0⟩,⟨4,2,0⟩,⟨5,1,0⟩,⟨6,0,0⟩,⟨0,0,1⟩] [⟨0,6,0⟩,⟨0,0,1⟩] [⟨0,0,2⟩,⟨1,1,1⟩,⟨3,3,0⟩]
    2 0 9 7 7 (by decide +kernel)

private def f78 : List Term := [⟨0,0,0,-6⟩,⟨1,0,0,-7⟩,⟨2,0,0,-6⟩,⟨3,0,0,-3⟩,⟨0,2,1,-1⟩,⟨4,0,0,-1⟩,⟨1,2,1,-3⟩]

abbrev group78 (u : Exp) : Prop :=
  options u (rows [⟨3,0,0⟩,⟨0,0,1⟩] [⟨1,2,1⟩,⟨4,0,0⟩] false 1 0 5)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply78 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : L ≤ T)
    (hr : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1)) :
    group78 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=true) ht (lo:=false) hl f78
    [⟨3,0,0⟩,⟨0,0,1⟩] [⟨3,0,0⟩,⟨0,0,1⟩] [⟨1,2,1⟩,⟨4,0,0⟩]
    1 0 5 6 2 (by decide +kernel)

private def f79 : List Term := [⟨0,0,0,1922112594636⟩,⟨1,0,0,271216972116⟩,⟨0,1,0,3834539644728⟩,⟨0,0,1,-2168307226646⟩,⟨2,0,0,-4233821244800⟩,⟨1,1,0,2675432321128⟩,⟨0,2,0,1307096992080⟩,⟨1,0,1,375448294340⟩,⟨0,1,1,3751509104020⟩,⟨0,0,2,4103725532⟩,⟨3,0,0,-2204937719780⟩,⟨2,1,0,2828744336888⟩,⟨1,2,0,2353557776232⟩,⟨0,3,0,666539338320⟩,⟨2,0,1,1691165408550⟩,⟨1,1,1,7136840782516⟩,⟨0,2,1,557963988850⟩,⟨1,0,2,-200948969648⟩,⟨0,1,2,267388543608⟩,⟨4,0,0,-1111615062740⟩,⟨3,1,0,1540924407376⟩,⟨2,2,0,2129301834727⟩,⟨1,3,0,1511940413136⟩,⟨0,4,0,388663972700⟩,⟨0,0,3,16209572619⟩,⟨3,0,1,745280560760⟩,⟨2,1,1,1970982640848⟩,⟨1,2,1,-5716789538744⟩,⟨0,3,1,-714736991040⟩,⟨2,0,2,-137769386456⟩,⟨1,1,2,696308029848⟩,⟨5,0,0,-296410520084⟩,⟨0,2,2,131460307004⟩,⟨4,1,0,701459019896⟩,⟨3,2,0,1391287124022⟩,⟨2,3,0,1590255245070⟩,⟨1,4,0,804465774052⟩,⟨0,5,0,141816984856⟩,⟨1,0,3,1974739302⟩,⟨0,1,3,-20284899986⟩,⟨4,0,1,83598208940⟩,⟨3,1,1,-1656306427792⟩,⟨2,2,1,-0xd8298bf08b4⟩,⟨1,3,1,-4087133660272⟩,⟨0,4,1,-334868953180⟩,⟨3,0,2,-43011684716⟩,⟨2,1,2,397343144328⟩,⟨6,0,0,-55948249040⟩,⟨1,2,2,-0xeec6f534e8⟩,⟨5,1,0,176871842432⟩,⟨0,3,2,90358521248⟩,⟨4,2,0,373852646095⟩,⟨3,3,0,560284457790⟩,⟨2,4,0,420674742435⟩,⟨1,5,0,145255293920⟩,⟨0,6,0,19065702732⟩,⟨2,0,3,4347060207⟩,⟨1,1,3,-93508290706⟩,⟨5,0,1,10471879184⟩,⟨0,2,3,-9191766893⟩,⟨4,1,1,-874870069200⟩,⟨3,2,1,-9596320707776⟩,⟨2,3,1,-6019615138216⟩,⟨1,4,1,-647357741320⟩,⟨0,5,1,-52685866896⟩]

abbrev group79 (u : Exp) : Prop :=
  options u (rows [⟨0,10,0⟩,⟨1,8,0⟩,⟨2,6,0⟩,⟨3,4,0⟩,⟨4,2,0⟩,⟨5,0,0⟩,⟨0,2,1⟩,⟨1,0,1⟩] [⟨0,2,3⟩,⟨0,3,2⟩,⟨0,5,1⟩,⟨0,6,0⟩] false 3 0 47)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply79 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : L ≤ T)
    (hr : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1)) :
    group79 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=true) ht (lo:=false) hl f79
    [⟨0,10,0⟩,⟨1,8,0⟩,⟨2,6,0⟩,⟨3,4,0⟩,⟨4,2,0⟩,⟨5,0,0⟩,⟨0,2,1⟩,⟨1,0,1⟩,⟨0,0,2⟩] [⟨0,10,0⟩,⟨1,8,0⟩,⟨2,6,0⟩,⟨3,4,0⟩,⟨4,2,0⟩,⟨5,0,0⟩,⟨0,2,1⟩,⟨1,0,1⟩] [⟨0,2,3⟩,⟨0,3,2⟩,⟨0,5,1⟩,⟨0,6,0⟩]
    3 0 47 12 12 (by decide +kernel)

private def f80 : List Term := [⟨0,0,0,0x7ae59d040cbc⟩,⟨1,0,0,0x862b611a4c68⟩,⟨0,1,0,0xa5f5acea84a8⟩,⟨0,0,1,-0x6607be88a876⟩,⟨2,0,0,22895253816000⟩,⟨1,1,0,0x9e9cd1626088⟩,⟨0,2,0,40644369120180⟩,⟨1,0,1,-93058507160460⟩,⟨0,1,1,59027674733940⟩,⟨0,0,2,-6338146104848⟩,⟨3,0,0,55104926115620⟩,⟨2,1,0,0xa850ef2c0960⟩,⟨1,2,0,62852195683872⟩,⟨0,3,0,6757672682240⟩,⟨2,0,1,-4197223183530⟩,⟨1,1,1,0xb65a1bf65a14⟩,⟨0,2,1,0xd46b876d3d6⟩,⟨1,0,2,-4031718453416⟩,⟨0,1,2,8392048016728⟩,⟨0,0,3,-95734053925⟩,⟨4,0,0,21905708961600⟩,⟨3,1,0,53008585973136⟩,⟨2,2,0,-18223199818973⟩,⟨1,3,0,-0xcb04895a190⟩,⟨3,0,1,3827196963560⟩,⟨0,4,0,-0xf633ee7580⟩,⟨2,1,1,0x98bd299fc6c0⟩,⟨1,2,1,-33948002248952⟩,⟨0,3,1,4949704574480⟩,⟨2,0,2,164366384224⟩,⟨1,1,2,35738970184968⟩,⟨0,2,2,-1908258500696⟩,⟨1,0,3,-24504366686⟩,⟨5,0,0,8327377156212⟩,⟨0,1,3,-272734315898⟩,⟨4,1,0,3799834733872⟩,⟨3,2,0,-49218590372798⟩,⟨2,3,0,-36743122965194⟩,⟨4,0,1,-0xf63ccd2570⟩,⟨1,4,0,-8271370272644⟩,⟨3,1,1,7457343237616⟩,⟨0,5,0,-507195731328⟩,⟨2,2,1,-334351566823788⟩,⟨1,3,1,-18079231730480⟩,⟨3,0,2,-374990297892⟩,⟨0,4,1,1740107414760⟩,⟨2,1,2,28554197637088⟩,⟨1,2,2,-35121783193856⟩,⟨0,3,2,-320495638896⟩,⟨2,0,3,-48410746701⟩,⟨6,0,0,1649963598304⟩,⟨1,1,3,669797198478⟩,⟨5,1,0,2684617361136⟩,⟨0,2,3,153890777835⟩,⟨4,2,0,-0xbaa69368395⟩,⟨3,3,0,-0xded49473f02⟩,⟨5,0,1,-309907193400⟩,⟨2,4,0,-6151508000945⟩,⟨4,1,1,-0xf1d35992d50⟩,⟨1,5,0,-0xed40c42c50⟩,⟨3,2,1,-310702130175476⟩,⟨0,6,0,-54969540524⟩,⟨2,3,1,-0x9aff3ee08bb0⟩]

abbrev group80 (u : Exp) : Prop :=
  options u (rows [⟨0,10,0⟩,⟨1,8,0⟩,⟨2,6,0⟩,⟨3,4,0⟩,⟨4,1,0⟩,⟨0,2,1⟩,⟨1,0,1⟩] [⟨0,2,3⟩,⟨0,3,2⟩,⟨0,4,1⟩,⟨0,6,0⟩,⟨2,3,1⟩] false 3 0 52)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply80 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : L ≤ T)
    (hr : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1)) :
    group80 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=true) ht (lo:=false) hl f80
    [⟨0,10,0⟩,⟨1,8,0⟩,⟨2,6,0⟩,⟨3,4,0⟩,⟨4,1,0⟩,⟨5,0,0⟩,⟨0,2,1⟩,⟨1,0,1⟩,⟨0,0,2⟩] [⟨0,10,0⟩,⟨1,8,0⟩,⟨2,6,0⟩,⟨3,4,0⟩,⟨4,1,0⟩,⟨0,2,1⟩,⟨1,0,1⟩] [⟨0,2,3⟩,⟨0,3,2⟩,⟨0,4,1⟩,⟨0,6,0⟩,⟨2,3,1⟩]
    3 0 52 12 12 (by decide +kernel)

private def f81 : List Term := [⟨0,0,0,-15⟩,⟨0,0,1,-15⟩,⟨0,0,2,-1⟩,⟨1,1,0,6⟩,⟨1,1,1,20⟩,⟨1,1,2,6⟩,⟨2,2,0,-1⟩]

abbrev group81 (u : Exp) : Prop :=
  options u (rows [⟨0,6,0⟩,⟨0,0,1⟩] [⟨1,1,2⟩,⟨2,2,0⟩] false 2 0 6)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply81 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : L ≤ T)
    (hr : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1)) :
    group81 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=true) ht (lo:=false) hl f81
    [⟨0,6,0⟩,⟨1,5,0⟩,⟨2,4,0⟩,⟨3,3,0⟩,⟨4,2,0⟩,⟨5,1,0⟩,⟨6,0,0⟩,⟨0,0,1⟩] [⟨0,6,0⟩,⟨0,0,1⟩] [⟨1,1,2⟩,⟨2,2,0⟩]
    2 0 6 6 6 (by decide +kernel)

private def f82 : List Term := [⟨0,0,0,-35⟩,⟨0,0,1,-35⟩,⟨0,0,2,7⟩,⟨1,1,0,8⟩,⟨0,0,3,-1⟩,⟨1,1,1,56⟩]

abbrev group82 (u : Exp) : Prop :=
  options u (rows [⟨0,5,0⟩,⟨0,0,1⟩] [⟨0,0,3⟩,⟨1,1,1⟩] false 3 0 8)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply82 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : L ≤ T)
    (hr : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1)) :
    group82 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=true) ht (lo:=false) hl f82
    [⟨0,5,0⟩,⟨1,4,0⟩,⟨2,3,0⟩,⟨3,2,0⟩,⟨4,1,0⟩,⟨5,0,0⟩,⟨0,0,1⟩] [⟨0,5,0⟩,⟨0,0,1⟩] [⟨0,0,3⟩,⟨1,1,1⟩]
    3 0 8 7 7 (by decide +kernel)

private def f83 : List Term := [⟨0,0,0,140⟩,⟨0,0,1,210⟩,⟨1,1,0,-48⟩,⟨0,0,2,28⟩,⟨1,1,1,-224⟩,⟨0,0,3,-1⟩,⟨2,2,0,7⟩,⟨1,1,2,-112⟩]

abbrev group83 (u : Exp) : Prop :=
  options u (rows [⟨0,7,0⟩,⟨0,0,1⟩] [⟨0,0,3⟩,⟨1,1,2⟩,⟨2,2,0⟩] false 3 0 10)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply83 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : L ≤ T)
    (hr : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1)) :
    group83 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=true) ht (lo:=false) hl f83
    [⟨0,7,0⟩,⟨1,6,0⟩,⟨2,5,0⟩,⟨3,4,0⟩,⟨4,3,0⟩,⟨5,2,0⟩,⟨6,1,0⟩,⟨7,0,0⟩,⟨0,0,1⟩] [⟨0,7,0⟩,⟨0,0,1⟩] [⟨0,0,3⟩,⟨1,1,2⟩,⟨2,2,0⟩]
    3 0 10 8 8 (by decide +kernel)

private def f84 : List Term := [⟨0,0,0,5434015016⟩,⟨1,0,0,9816880104⟩,⟨0,1,0,-766698765⟩,⟨0,0,1,2599392615⟩,⟨2,0,0,7749939945⟩,⟨1,1,0,-7950640644⟩,⟨0,2,0,-3097516395⟩,⟨1,0,1,3601677720⟩,⟨0,1,1,-1492769560⟩,⟨0,0,2,829794⟩,⟨3,0,0,-4159165400⟩,⟨2,1,0,-23325752439⟩,⟨1,2,0,-14470710848⟩,⟨0,3,0,-3037170920⟩,⟨2,0,1,4608332190⟩,⟨1,1,1,-6354037920⟩,⟨0,2,1,-626792130⟩,⟨1,0,2,-5763936⟩,⟨0,1,2,138967758⟩,⟨4,0,0,-7016218695⟩,⟨3,1,0,-28150305174⟩,⟨2,2,0,-25407690927⟩,⟨1,3,0,-10492378866⟩,⟨0,4,0,-1670327385⟩,⟨3,0,1,2759660970⟩,⟨2,1,1,-9201164370⟩,⟨1,2,1,290526420⟩,⟨0,3,1,-587511240⟩,⟨2,0,2,16373669⟩,⟨1,1,2,159625402⟩,⟨0,2,2,204160206⟩,⟨5,0,0,-3077258856⟩,⟨4,1,0,-13801647519⟩,⟨3,2,0,-17426931258⟩,⟨2,3,0,-11289332646⟩,⟨1,4,0,-3655984254⟩,⟨0,5,0,-479205111⟩,⟨4,0,1,1119606630⟩,⟨3,1,1,-9567953630⟩,⟨2,2,1,-29152067⟩,⟨1,3,1,-124495230⟩,⟨0,4,1,-164622610⟩,⟨3,0,2,19486674⟩,⟨2,1,2,338206203⟩,⟨1,2,2,743775756⟩,⟨6,0,0,-501695506⟩,⟨0,3,2,110539794⟩,⟨5,1,0,-2677418040⟩,⟨4,2,0,-4029555375⟩,⟨3,3,0,-3678104350⟩,⟨2,4,0,-1869565830⟩,⟨1,5,0,-501342716⟩,⟨5,0,1,370290390⟩,⟨0,6,0,-56142835⟩,⟨4,1,1,-3127278120⟩]

abbrev group84 (u : Exp) : Prop :=
  options u (rows [⟨0,9,0⟩,⟨1,7,0⟩,⟨2,5,0⟩,⟨3,3,0⟩,⟨4,1,0⟩,⟨0,2,1⟩,⟨1,0,1⟩] [⟨0,3,2⟩,⟨0,4,1⟩,⟨0,6,0⟩,⟨4,1,1⟩] false 2 0 38)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply84 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : L ≤ T)
    (hr : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1)) :
    group84 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=true) ht (lo:=false) hl f84
    [⟨0,9,0⟩,⟨1,7,0⟩,⟨2,5,0⟩,⟨3,3,0⟩,⟨4,1,0⟩,⟨5,0,0⟩,⟨0,2,1⟩,⟨1,0,1⟩,⟨0,0,2⟩] [⟨0,9,0⟩,⟨1,7,0⟩,⟨2,5,0⟩,⟨3,3,0⟩,⟨4,1,0⟩,⟨0,2,1⟩,⟨1,0,1⟩] [⟨0,3,2⟩,⟨0,4,1⟩,⟨0,6,0⟩,⟨4,1,1⟩]
    2 0 38 10 10 (by decide +kernel)

private def f85 : List Term := [⟨0,0,0,-63⟩,⟨1,0,0,-177⟩,⟨2,0,0,-301⟩,⟨3,0,0,-370⟩,⟨0,2,1,-15⟩,⟨4,0,0,-352⟩,⟨1,2,1,-77⟩,⟨5,0,0,-266⟩,⟨2,2,1,-98⟩,⟨6,0,0,-161⟩,⟨3,2,1,-89⟩,⟨7,0,0,-77⟩,⟨0,4,2,-1⟩,⟨4,2,1,-56⟩,⟨8,0,0,-28⟩,⟨1,4,2,-7⟩,⟨5,2,1,-23⟩,⟨9,0,0,-7⟩,⟨2,4,2,-13⟩,⟨6,2,1,-5⟩,⟨10,0,0,-1⟩]

abbrev group85 (u : Exp) : Prop :=
  options u (rows [⟨7,0,0⟩,⟨3,0,1⟩,⟨0,0,2⟩] [⟨2,4,2⟩,⟨6,2,1⟩,⟨10,0,0⟩] false 2 0 12)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply85 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : L ≤ T)
    (hr : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1)) :
    group85 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=true) ht (lo:=false) hl f85
    [⟨7,0,0⟩,⟨3,0,1⟩,⟨0,0,2⟩] [⟨7,0,0⟩,⟨3,0,1⟩,⟨0,0,2⟩] [⟨2,4,2⟩,⟨6,2,1⟩,⟨10,0,0⟩]
    2 0 12 14 4 (by decide +kernel)

structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩
  v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩
  v2 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩
  v3 : cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩
  v5 : cmp u ⟨2,2,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩
  v11 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩
  v12 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,0,0,1,0⟩
  v13 : cmp u ⟨0,0,7,0,0,0,0,0⟩ ⟨2,0,0,0,2,5,0,25⟩
  v15 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,2⟩
  c2 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩ ∨
    cmp u ⟨0,0,2,0,1,0,0,0⟩ ⟨6,0,0,0,0,2,0,11⟩
  c11 : cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩ ∨
    cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨6,0,0,0,0,1,0,5⟩
  c12 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,4,0,0,0,0,0⟩ ∨
    cmp u ⟨1,0,4,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,4⟩ ∨
    cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨6,0,0,0,0,1,0,5⟩
  c40 : cmp u ⟨0,30,0,0,30,75,0,0⟩ ⟨12,0,70,105,0,0,0,20⟩ ∨
    cmp u ⟨17400,18240,0,0,19969,45600,0,86736⟩ ⟨0,0,65569,65569,0,0,0,0⟩ ∨
    cmp u ⟨11284,11704,0,0,13699,29260,0,114751⟩ ⟨0,0,42959,42959,0,0,0,0⟩ ∨
    cmp u ⟨26100,27360,0,0,31084,68400,0,130104⟩ ⟨0,0,101745,101745,0,0,0,0⟩ ∨
    cmp u ⟨8012,9272,0,0,33345,68400,0,105233⟩ ⟨0,0,92701,92701,0,0,0,0⟩ ∨
    cmp u ⟨8700,9120,0,0,11115,13756,0,0⟩ ⟨0,0,33915,33915,0,0,0,58377⟩
  c73 : group73 u
  c74 : group74 u
  c75 : group75 u
  c76 : group76 u
  c77 : group77 u
  c78 : group78 u
  c79 : group79 u
  c80 : group80 u
  c81 : group81 u
  c82 : group82 u
  c83 : group83 u
  c84 : group84 u
  c85 : group85 u

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma step0 {u : Exp} (f : Facts u)
    (t3 : cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (t4 : cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨7,0,0,0,0,1,0,8⟩)
    (t5 : cmp u ⟨0,0,0,5,0,0,0,0⟩ ⟨0,0,0,0,0,0,2,8⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨2,2,0,0,2,5,0,210⟩ := by
  by_cases t6 : cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨3,3,0,0,0,2,0,9⟩
  · by_cases t7 : cmp u ⟨0,0,7,0,0,0,0,0⟩ ⟨2,4,0,0,0,0,2,12⟩
    · by_cases t8 : cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨6,0,0,0,0,1,0,5⟩
      · rcases f.c40 with t9|t9|t9|t9|t9|t9
        · exact e6 f.hu 5 84 f.v0 42 f.v5 42 f.v15 21 t5 28 t8 1 t9 rfl
        · exact e6 f.hu 12127 218638 f.v0 104132 f.v5 86842 f.v15 52066 t5 86793 t8 4 t9 rfl
        · exact e6 f.hu 370 80430 f.v0 28140 f.v5 18165 f.v11 14070 t5 26670 t8 2 t9 rfl
        · exact e6 f.hu 4573 149282 f.v0 71316 f.v5 57218 f.v15 35658 t5 58877 t8 2 t9 rfl
        · exact e6 f.hu 18191 339262 f.v0 169764 f.v5 73738 f.v15 84882 t5 124537 t8 4 t9 rfl
        · exact e6 f.hu 2954 80430 f.v0 28140 f.v5 18165 f.v11 14070 t5 26670 t8 2 t9 rfl
      have n8 := t8
      rcases f.c12 with t9|t9|t9
      · exact e6 f.hu 38 480 f.v5 66 t4 9 t5 38 t6 231 t7 402 t9 rfl
      · exact e6 f.hu 272 144 f.v5 60 t4 63 t5 266 t6 9 t7 402 t9 rfl
      · exact (n8 t9).elim
    have n7 := t7
    have t7 : cmp u ⟨2,4,0,0,0,0,2,12⟩ ⟨0,0,7,0,0,0,0,0⟩ := le_of_not_ge t7
    by_cases t8 : cmp u ⟨0,0,7,0,0,0,0,0⟩ ⟨6,2,0,0,0,1,1,12⟩
    · exact e6 f.hu 2 15 f.v0 6 f.v5 3 t5 1 t6 3 t7 6 t8 rfl
    have n8 := t8
    rcases f.c85 with t9|t9|t9|t9|t9|t9|t9|t9|t9
    · exact (n7 t9).elim
    · exact (n8 t9).elim
    · exact e5 f.hu 2 15 f.v0 6 f.v5 3 t5 1 t6 3 t9 rfl
    · exact e6 f.hu 38 480 f.v5 66 t4 9 t5 38 t6 171 t7 402 t9 rfl
    · exact e6 f.hu 6 22 f.v0 21 f.v5 4 t3 5 t5 4 t6 11 t9 rfl
    · exact e6 f.hu 2 15 f.v0 6 f.v5 3 t3 3 t5 1 t6 3 t9 rfl
    · exact e6 f.hu 311 606 f.v5 480 t3 66 t4 72 t5 304 t6 231 t9 rfl
    · exact e6 f.hu 59 66 f.v0 81 f.v5 105 t3 24 t5 50 t6 33 t9 rfl
    · exact e6 f.hu 71 165 f.v0 84 f.v5 126 t3 42 t5 49 t6 33 t9 rfl
  have n6 := t6
  have t6 : cmp u ⟨3,3,0,0,0,2,0,9⟩ ⟨0,0,0,6,0,0,0,0⟩ := le_of_not_ge t6
  by_cases t7 : cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,0,0,0,0,0,2,9⟩
  · by_cases t8 : cmp u ⟨0,0,7,0,0,0,0,0⟩ ⟨2,4,0,0,0,0,2,12⟩
    · by_cases t9 : cmp u ⟨1,0,4,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,4⟩
      · rcases f.c40 with t10|t10|t10|t10|t10|t10
        · exact e6 f.hu 123 154 f.v5 616 f.v15 98 t4 77 t7 154 t9 2 t10 rfl
        · exact e6 f.hu 112228 159558 f.v5 634774 f.v15 113617 t4 79779 t7 164745 t9 5 t10 rfl
        · exact e6 f.hu 32766 39018 f.v5 155274 f.v15 27867 t4 19509 t7 40215 t9 1 t10 rfl
        · exact e6 f.hu 29824 44702 f.v5 176414 f.v15 31598 t4 22351 t7 46032 t9 1 t10 rfl
        · exact e6 f.hu 248608 332038 f.v5 1207654 f.v15 219037 t4 166019 t7 331905 t9 5 t10 rfl
        · exact e6 f.hu 34058 39018 f.v5 155274 f.v15 27867 t4 19509 t7 40215 t9 1 t10 rfl
      have n9 := t9
      rcases f.c12 with t10|t10|t10
      · exact e6 f.hu 1 22 f.v5 8 f.v15 4 t4 1 t7 10 t8 18 t10 rfl
      · exact (n9 t10).elim
      · exact e6 f.hu 5 10 f.v0 12 f.v5 18 f.v15 4 t7 2 t8 7 t10 rfl
    have n8 := t8
    have t8 : cmp u ⟨2,4,0,0,0,0,2,12⟩ ⟨0,0,7,0,0,0,0,0⟩ := le_of_not_ge t8
    rcases f.c85 with t9|t9|t9|t9|t9|t9|t9|t9|t9
    · exact (n8 t9).elim
    · exact e4 f.hu 1 4 f.v5 8 f.v15 1 t7 2 t9 rfl
    · exact e6 f.hu 17 20 f.v0 22 f.v5 60 f.v15 14 t3 11 t7 10 t9 rfl
    · exact e6 f.hu 1 22 f.v5 8 f.v15 4 t4 1 t7 8 t8 18 t9 rfl
    · exact e5 f.hu 1 4 f.v5 8 f.v15 2 t3 1 t7 2 t9 rfl
    · exact e6 f.hu 17 20 f.v0 22 f.v5 60 f.v15 24 t3 11 t7 10 t9 rfl
    · exact e6 f.hu 7 18 f.v5 32 f.v15 8 t3 6 t4 4 t7 5 t9 rfl
    · exact e6 f.hu 11 17 f.v5 48 f.v15 17 t3 4 t4 6 t7 5 t9 rfl
    · exact e6 f.hu 15 16 f.v5 64 f.v15 26 t3 2 t4 8 t7 5 t9 rfl
  have n7 := t7
  by_cases t8 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨3,3,0,0,0,2,0,9⟩
  · exact e7 f.hu 11 44 f.v5 28 f.v15 17 t3 4 t4 22 t5 9 t6 37 t8 rfl
  have n8 := t8
  rcases f.c77 with t9|t9|t9|t9|t9|t9
  · exact (n7 t9).elim
  · exact e6 f.hu 11 42 f.v0 15 f.v5 9 t3 12 t4 1 t6 15 t9 rfl
  · exact (n6 t9).elim
  · exact e5 f.hu 3 10 f.v5 28 f.v15 3 t3 4 t4 5 t9 rfl
  · exact e6 f.hu 75 135 f.v5 357 f.v15 82 t3 51 t4 35 t5 65 t9 rfl
  · exact (n8 t9).elim

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma step1 {u : Exp} (f : Facts u)
    (n5 : ¬ cmp u ⟨0,0,0,5,0,0,0,0⟩ ⟨0,0,0,0,0,0,2,8⟩)
    (t1 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,1⟩)
    (t3 : cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (t4 : cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨7,0,0,0,0,1,0,8⟩)
    (t5 : cmp u ⟨0,0,0,0,0,0,2,8⟩ ⟨0,0,0,5,0,0,0,0⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨2,2,0,0,2,5,0,210⟩ := by
  by_cases t6 : cmp u ⟨0,0,0,5,0,0,0,0⟩ ⟨1,1,0,0,0,1,1,8⟩
  · rcases f.c40 with t7|t7|t7|t7|t7|t7
    · exact e6 f.hu 89 21 f.v0 35 f.v5 175 t3 112 t5 259 t6 1 t7 rfl
    · exact e5 f.hu 38052 13090 f.v5 82985 t3 53298 t5 119686 t6 1 t7 rfl
    · exact e5 f.hu 59562 17850 f.v5 114975 t3 74130 t5 166110 t6 1 t7 rfl
    · exact e5 f.hu 46904 17374 f.v5 107520 t3 68642 t5 154658 t6 1 t7 rfl
    · exact e5 f.hu 28816 17374 f.v5 73605 t3 41510 t5 100394 t6 1 t7 rfl
    · exact e5 f.hu 60854 17850 f.v5 114975 t3 74130 t5 166110 t6 1 t7 rfl
  have n6 := t6
  by_cases t7 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨2,2,0,0,0,2,0,8⟩
  · rcases f.c82 with t8|t8|t8|t8
    · exact e6 f.hu 14 25 f.v1 33 f.v5 50 f.v15 20 t3 23 t7 11 t8 rfl
    · exact e7 f.hu 77 50 f.v1 24 f.v2 52 f.v3 94 f.v5 111 t3 101 t7 94 t8 rfl
    · exact e7 f.hu 5 14 f.v1 23 f.v5 28 f.v15 14 t1 7 t3 15 t7 3 t8 rfl
    · exact e6 f.hu 3 12 f.v1 13 f.v5 4 f.v11 24 f.v15 5 t3 10 t8 rfl
  have n7 := t7
  by_cases t8 : cmp u ⟨0,0,0,5,0,0,0,0⟩ ⟨2,2,0,0,0,2,0,8⟩
  · by_cases t9 : cmp u ⟨0,0,0,7,0,0,0,0⟩ ⟨1,1,0,0,0,1,2,10⟩
    · rcases f.c40 with t10|t10|t10|t10|t10|t10
      · exact e6 f.hu 129 63 f.v0 70 f.v5 280 t3 196 t8 35 t9 3 t10 rfl
      · exact e6 f.hu 78598 1260 f.v0 30380 f.v5 186725 t3 128114 t8 15190 t9 3 t10 rfl
      · exact e6 f.hu 38562 210 f.v0 12600 f.v5 78225 t3 53760 t8 6300 t9 1 t10 rfl
      · exact e6 f.hu 96418 1890 f.v0 41048 f.v5 245042 t3 167300 t8 20524 t9 3 t10 rfl
      · exact e6 f.hu 42154 1890 f.v0 41048 f.v5 143297 t3 85904 t8 20524 t9 3 t10 rfl
      · exact e6 f.hu 39854 210 f.v0 12600 f.v5 78225 t3 53760 t8 6300 t9 1 t10 rfl
    have n9 := t9
    have t9 : cmp u ⟨1,1,0,0,0,1,2,10⟩ ⟨0,0,0,7,0,0,0,0⟩ := le_of_not_ge t9
    by_cases t10 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨1,1,0,0,0,1,2,10⟩
    · exact e5 f.hu 3 4 f.v5 7 t3 7 t8 1 t9 3 t10 rfl
    have n10 := t10
    rcases f.c83 with t11|t11|t11|t11|t11|t11
    · exact e5 f.hu 3 1 f.v5 7 t3 7 t8 4 t9 3 t11 rfl
    · exact (n9 t11).elim
    · exact e5 f.hu 3 1 f.v5 1 t1 7 t3 4 t8 1 t11 rfl
    · exact e5 f.hu 7 5 f.v5 14 t3 14 t8 2 t9 3 t11 rfl
    · exact (n10 t11).elim
    · exact e5 f.hu 3 3 f.v5 3 t1 7 t3 5 t8 2 t11 rfl
  have n8 := t8
  rcases f.c75 with t9|t9|t9|t9|t9|t9
  · exact (n5 t9).elim
  · exact (n6 t9).elim
  · exact (n8 t9).elim
  · exact e5 f.hu 3 10 f.v5 28 f.v15 3 t3 4 t4 5 t9 rfl
  · exact e6 f.hu 0 3 f.v1 3 f.v5 6 f.v15 1 t1 1 t3 2 t9 rfl
  · exact (n7 t9).elim

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma step2 {u : Exp} (f : Facts u)
    (t2 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨1,2,0,0,0,0,1,5⟩)
    (t6 : cmp u ⟨0,0,3,0,1,0,0,0⟩ ⟨10,0,0,0,0,2,0,12⟩)
    (t8 : cmp u ⟨0,0,0,7,0,0,0,0⟩ ⟨1,1,0,0,0,1,2,10⟩)
    (t9 : cmp u ⟨0,0,0,10,0,0,0,0⟩ ⟨0,5,0,0,0,2,1,47⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨2,2,0,0,2,5,0,210⟩ := by
  by_cases t10 : cmp u ⟨0,0,0,10,0,0,0,0⟩ ⟨2,3,0,0,0,2,1,52⟩
  · rcases f.c40 with t11|t11|t11|t11|t11|t11
    · exact e6 f.hu 1169 3136 f.v5 2254 t2 616 t6 819 t9 63 t10 6 t11 rfl
    · exact e6 f.hu 539537 1502984 f.v5 1085966 t2 304094 t6 385749 t9 31269 t10 6 t11 rfl
    · exact e6 f.hu 238825 633360 f.v5 457590 t2 128310 t6 162645 t9 13125 t10 2 t11 rfl
    · exact e6 f.hu 340214 968968 f.v5 700294 t2 195286 t6 246918 t9 21756 t10 3 t11 rfl
    · exact e6 f.hu 164921 635600 f.v5 464534 t2 105686 t6 107205 t9 63861 t10 6 t11 rfl
    · exact e6 f.hu 241409 633360 f.v5 457590 t2 128310 t6 162645 t9 13125 t10 2 t11 rfl
  have n10 := t10
  by_cases t11 : cmp u ⟨0,0,0,10,0,0,0,0⟩ ⟨0,2,0,0,0,0,3,52⟩
  · rcases f.c40 with t12|t12|t12|t12|t12|t12
    · exact e6 f.hu 584 1577 f.v5 1118 t2 317 t6 432 t9 9 t11 3 t12 rfl
    · exact e6 f.hu 269768 755959 f.v5 538516 t2 156514 t6 204042 t9 4467 t11 3 t12 rfl
    · exact e6 f.hu 119412 318555 f.v5 226920 t2 66030 t6 86010 t9 1875 t11 1 t12 rfl
    · exact e6 f.hu 340214 975184 f.v5 694078 t2 201502 t6 262458 t9 6216 t11 3 t12 rfl
    · exact e6 f.hu 82460 326923 f.v5 223144 t2 61966 t6 76410 t9 9123 t11 3 t12 rfl
    · exact e6 f.hu 120704 318555 f.v5 226920 t2 66030 t6 86010 t9 1875 t11 1 t12 rfl
  have n11 := t11
  rcases f.c80 with t12|t12|t12|t12|t12|t12|t12|t12|t12|t12|t12|t12|t12|t12|t12|t12|t12|t12|t12|t12|t12|t12|t12|t12|t12|t12|t12|t12|t12|t12|t12|t12|t12|t12|t12
  · exact (n11 t12).elim
  · exact e6 f.hu 29 9 f.v0 77 f.v5 53 t2 17 t6 18 t9 3 t12 rfl
  · exact e6 f.hu 110 280 f.v5 201 t2 58 t6 1 t8 71 t9 6 t12 rfl
  · exact e6 f.hu 11 30 f.v5 22 t2 6 t6 2 t8 4 t9 3 t12 rfl
  · exact (n10 t12).elim
  · exact e6 f.hu 3 6 f.v0 11 f.v5 6 t2 3 t6 2 t9 1 t12 rfl
  · exact e6 f.hu 41 6 f.v0 107 f.v5 74 t2 23 t6 27 t9 3 t12 rfl
  · exact e6 f.hu 62 159 f.v5 113 t2 33 t6 1 t8 41 t9 3 t12 rfl
  · exact e6 f.hu 38 98 f.v5 69 t2 20 t6 5 t8 19 t9 6 t12 rfl
  · exact e6 f.hu 3 1 f.v0 10 f.v5 7 t2 2 t6 2 t9 1 t12 rfl
  · exact e6 f.hu 7 5 f.v0 21 f.v5 13 t2 5 t6 5 t9 1 t12 rfl
  · exact e6 f.hu 53 3 f.v0 137 f.v5 95 t2 29 t6 36 t9 3 t12 rfl
  · exact e6 f.hu 140 356 f.v5 251 t2 74 t6 3 t8 93 t9 6 t12 rfl
  · exact e6 f.hu 26 68 f.v5 47 t2 14 t6 3 t8 15 t9 3 t12 rfl
  · exact e5 f.hu 7 20 f.v5 14 t2 4 t6 5 t9 1 t12 rfl
  · exact e6 f.hu 11 4 f.v0 31 f.v5 20 t2 7 t6 8 t9 1 t12 rfl
  · exact e5 f.hu 65 167 f.v5 116 t2 35 t6 45 t9 3 t12 rfl
  · exact e6 f.hu 77 197 f.v5 138 t2 41 t6 2 t8 52 t9 3 t12 rfl
  · exact e6 f.hu 68 174 f.v5 119 t2 36 t6 7 t8 41 t9 6 t12 rfl
  · exact e6 f.hu 62 158 f.v5 109 t2 32 t6 1 t8 41 t9 6 t12 rfl
  · exact e6 f.hu 8 12 f.v0 25 f.v5 10 t2 7 t6 6 t9 3 t12 rfl
  · exact e5 f.hu 12 33 f.v5 22 t2 7 t6 9 t9 1 t12 rfl
  · exact e6 f.hu 50 129 f.v5 88 t2 27 t6 2 t8 34 t9 3 t12 rfl
  · exact e6 f.hu 14 38 f.v5 19 t2 8 t6 7 t8 5 t9 6 t12 rfl
  · exact e6 f.hu 8 22 f.v5 9 t2 4 t6 1 t8 5 t9 6 t12 rfl
  · exact e6 f.hu 5 4 f.v0 17 f.v5 10 t2 4 t6 4 t9 1 t12 rfl
  · exact e5 f.hu 47 125 f.v5 86 t2 26 t6 33 t9 3 t12 rfl
  · exact e6 f.hu 59 155 f.v5 108 t2 32 t6 2 t8 40 t9 3 t12 rfl
  · exact e6 f.hu 32 90 f.v5 59 t2 18 t6 7 t8 17 t9 6 t12 rfl
  · exact e6 f.hu 26 74 f.v5 49 t2 14 t6 1 t8 17 t9 6 t12 rfl
  · exact e6 f.hu 9 3 f.v0 27 f.v5 17 t2 6 t6 7 t9 1 t12 rfl
  · exact e6 f.hu 110 288 f.v5 197 t2 60 t6 1 t8 77 t9 6 t12 rfl
  · exact e6 f.hu 134 348 f.v5 241 t2 72 t6 5 t8 91 t9 6 t12 rfl
  · exact e6 f.hu 23 64 f.v5 42 t2 13 t6 4 t8 14 t9 3 t12 rfl
  · exact e6 f.hu 20 56 f.v5 37 t2 11 t6 1 t8 14 t9 3 t12 rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma step3 {u : Exp} (f : Facts u)
    (n9 : ¬ cmp u ⟨0,0,0,10,0,0,0,0⟩ ⟨0,5,0,0,0,2,1,47⟩)
    (t2 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨1,2,0,0,0,0,1,5⟩)
    (t6 : cmp u ⟨0,0,3,0,1,0,0,0⟩ ⟨10,0,0,0,0,2,0,12⟩)
    (t8 : cmp u ⟨0,0,0,7,0,0,0,0⟩ ⟨1,1,0,0,0,1,2,10⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨2,2,0,0,2,5,0,210⟩ := by
  by_cases t10 : cmp u ⟨0,0,0,10,0,0,0,0⟩ ⟨0,2,0,0,0,0,3,47⟩
  · rcases f.c40 with t11|t11|t11|t11|t11|t11
    · exact e6 f.hu 584 3024 f.v0 2009 f.v5 686 t2 749 t6 441 t10 3 t11 rfl
    · exact e6 f.hu 269768 1428294 f.v0 960001 f.v5 334474 t2 360556 t6 208509 t10 3 t11 rfl
    · exact e6 f.hu 119412 602070 f.v0 404565 f.v5 140910 t2 152040 t6 87885 t10 1 t11 rfl
    · exact e6 f.hu 340214 1837206 f.v0 1237642 f.v5 431620 t2 463960 t6 268674 t10 3 t11 rfl
    · exact e6 f.hu 82460 534870 f.v0 403333 f.v5 146734 t2 138376 t6 85533 t10 3 t11 rfl
    · exact e6 f.hu 120704 602070 f.v0 404565 f.v5 140910 t2 152040 t6 87885 t10 1 t11 rfl
  have n10 := t10
  rcases f.c79 with t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11
  · exact (n10 t11).elim
  · exact e6 f.hu 47 171 f.v0 143 f.v5 65 t2 47 t6 18 t8 21 t11 rfl
  · exact (n9 t11).elim
  · exact e6 f.hu 47 24 f.v0 122 f.v5 86 t2 26 t6 18 t8 21 t11 rfl
  · exact e6 f.hu 9 54 f.v0 33 f.v5 8 t2 13 t6 2 t8 7 t11 rfl
  · exact e6 f.hu 50 204 f.v0 155 f.v5 59 t2 53 t6 27 t8 21 t11 rfl
  · exact e6 f.hu 9 5 f.v0 26 f.v5 15 t2 6 t6 2 t8 7 t11 rfl
  · exact e6 f.hu 50 57 f.v0 134 f.v5 80 t2 32 t6 27 t8 21 t11 rfl
  · exact e6 f.hu 10 65 f.v0 37 f.v5 6 t2 15 t6 5 t8 7 t11 rfl
  · exact e6 f.hu 53 237 f.v0 167 f.v5 53 t2 59 t6 36 t8 21 t11 rfl
  · exact e6 f.hu 10 16 f.v0 30 f.v5 13 t2 8 t6 5 t8 7 t11 rfl
  · exact e6 f.hu 53 90 f.v0 146 f.v5 74 t2 38 t6 36 t8 21 t11 rfl
  · exact e6 f.hu 11 76 f.v0 41 f.v5 4 t2 17 t6 8 t8 7 t11 rfl
  · exact e6 f.hu 56 270 f.v0 179 f.v5 47 t2 65 t6 45 t8 21 t11 rfl
  · exact e6 f.hu 11 27 f.v0 34 f.v5 11 t2 10 t6 8 t8 7 t11 rfl
  · exact e6 f.hu 56 123 f.v0 158 f.v5 68 t2 44 t6 45 t8 21 t11 rfl
  · exact e6 f.hu 12 87 f.v0 45 f.v5 2 t2 19 t6 11 t8 7 t11 rfl
  · exact e6 f.hu 59 303 f.v0 191 f.v5 41 t2 71 t6 54 t8 21 t11 rfl
  · exact e6 f.hu 12 38 f.v0 38 f.v5 9 t2 12 t6 11 t8 7 t11 rfl
  · exact e6 f.hu 59 156 f.v0 170 f.v5 62 t2 50 t6 54 t8 21 t11 rfl
  · exact e5 f.hu 1 14 f.v0 7 f.v5 3 t6 2 t8 1 t11 rfl
  · exact e6 f.hu 8 48 f.v0 29 f.v5 5 t2 11 t6 9 t8 3 t11 rfl
  · exact e6 f.hu 1 7 f.v0 6 f.v5 1 t2 2 t6 2 t8 1 t11 rfl
  · exact e6 f.hu 8 27 f.v0 26 f.v5 8 t2 8 t6 9 t8 3 t11 rfl
  · exact e6 f.hu 5 52 f.v0 31 f.v5 2 t2 12 t6 4 t8 7 t11 rfl
  · exact e6 f.hu 38 198 f.v0 149 f.v5 41 t2 50 t6 33 t8 21 t11 rfl
  · exact e6 f.hu 5 3 f.v0 24 f.v5 9 t2 5 t6 4 t8 7 t11 rfl
  · exact e6 f.hu 38 51 f.v0 128 f.v5 62 t2 29 t6 33 t8 21 t11 rfl
  · exact e5 f.hu 0 9 f.v0 5 f.v5 2 t6 1 t8 1 t11 rfl
  · exact e6 f.hu 5 33 f.v0 23 f.v5 5 t2 8 t6 6 t8 3 t11 rfl
  · exact e6 f.hu 0 2 f.v0 4 f.v5 1 t2 1 t6 1 t8 1 t11 rfl
  · exact e6 f.hu 5 12 f.v0 20 f.v5 8 t2 5 t6 6 t8 3 t11 rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma step4 {u : Exp} (f : Facts u)
    (t2 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨1,2,0,0,0,0,1,5⟩)
    (t5 : cmp u ⟨0,0,0,5,0,0,0,0⟩ ⟨2,2,0,0,0,2,0,8⟩)
    (t6 : cmp u ⟨0,0,3,0,1,0,0,0⟩ ⟨10,0,0,0,0,2,0,12⟩)
    (t7 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨1,1,0,0,0,1,2,10⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨2,2,0,0,2,5,0,210⟩ := by
  by_cases t8 : cmp u ⟨0,0,1,0,1,0,0,0⟩ ⟨0,6,0,0,0,2,0,38⟩
  · rcases f.c81 with t9|t9|t9|t9
    · exact e7 f.hu 128 550 f.v5 182 t2 81 t5 83 t6 101 t7 108 t8 83 t9 rfl
    · exact e7 f.hu 213 776 f.v5 392 t2 200 t5 83 t6 192 t7 73 t8 83 t9 rfl
    · exact e7 f.hu 179 752 f.v5 308 t2 252 t5 83 t6 56 t7 87 t8 166 t9 rfl
    · exact e7 f.hu 349 1204 f.v5 728 t2 490 t5 83 t6 238 t7 17 t8 166 t9 rfl
  have n8 := t8
  have t8 : cmp u ⟨0,6,0,0,0,2,0,38⟩ ⟨0,0,1,0,1,0,0,0⟩ := le_of_not_ge t8
  by_cases t9 : cmp u ⟨0,0,4,1,0,0,0,0⟩ ⟨0,6,0,0,0,2,0,38⟩
  · rcases f.c81 with t10|t10|t10|t10
    · exact e7 f.hu 4 16 f.v5 2 t5 3 t6 5 t7 2 t8 7 t9 3 t10 rfl
    · exact e6 f.hu 57 88 f.v5 15 t6 44 t7 87 t8 112 t9 49 t10 rfl
    · exact e7 f.hu 91 268 f.v5 98 t5 39 t6 56 t7 89 t8 154 t9 78 t10 rfl
    · exact e5 f.hu 6 24 f.v0 6 t5 27 t8 19 t9 13 t10 rfl
  have n9 := t9
  by_cases t10 : cmp u ⟨0,0,4,1,0,0,0,0⟩ ⟨4,1,0,0,0,1,1,38⟩
  · by_cases t11 : cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,5,0,0,0,1,0,14⟩
    · rcases f.c40 with t12|t12|t12|t12|t12|t12
      · exact e7 f.hu 649 2541 f.v0 3717 f.v5 588 t6 1379 t7 959 t10 861 t11 15 t12 rfl
      · exact e7 f.hu 80364 351813 f.v0 525546 f.v5 82544 t6 182427 t7 160692 t10 121618 t11 5 t12 rfl
      · exact e7 f.hu 25962 88767 f.v0 132594 f.v5 20916 t6 46053 t7 40488 t10 30702 t11 1 t12 rfl
      · exact e7 f.hu 80979 406756 f.v0 625527 f.v5 94423 t6 213724 t7 198079 t10 146251 t11 5 t12 rfl
      · exact e7 f.hu 47064 300489 f.v0 514738 f.v5 69552 t6 184331 t7 146076 t10 107814 t11 5 t12 rfl
      · exact e7 f.hu 18210 52591 f.v0 87374 f.v5 11872 t6 27965 t7 31444 t10 21658 t11 1 t12 rfl
    have n11 := t11
    by_cases t12 : cmp u ⟨0,0,3,1,0,0,0,0⟩ ⟨0,5,0,0,0,1,0,14⟩
    · rcases f.c40 with t13|t13|t13|t13|t13|t13
      · exact e7 f.hu 3369 11025 f.v5 3738 t5 189 t6 3556 t7 3913 t10 2877 t12 18 t13 rfl
      · exact e7 f.hu 680625 2298492 f.v5 779205 t5 39123 t6 718396 t7 861700 t10 596778 t12 9 t13 rfl
      · exact e7 f.hu 303253 966420 f.v5 327705 t5 16695 t6 302120 t7 362180 t10 250950 t12 3 t13 rfl
      · exact e7 f.hu 1521847 5328603 f.v5 1815324 t5 76671 t6 1648724 t7 2031155 t10 1376571 t12 18 t13 rfl
      · exact e7 f.hu 179781 688002 f.v5 223419 t5 9387 t6 219016 t7 249970 t10 169512 t12 3 t13 rfl
      · exact e7 f.hu 550585 1719018 f.v5 603267 t5 9387 t6 508424 t7 702170 t10 440832 t12 9 t13 rfl
    have n12 := t12
    rcases f.c74 with t13|t13|t13|t13|t13|t13|t13|t13
    · exact e7 f.hu 30 159 f.v0 126 f.v5 15 t5 27 t6 37 t7 34 t10 18 t13 rfl
    · exact (n11 t13).elim
    · exact e7 f.hu 58 219 f.v0 198 f.v5 57 t5 27 t6 53 t7 74 t10 18 t13 rfl
    · exact e7 f.hu 10 21 f.v0 36 f.v5 9 t5 3 t6 11 t7 14 t10 6 t13 rfl
    · exact e7 f.hu 21 69 f.v0 72 f.v5 24 t5 9 t6 19 t7 25 t10 9 t13 rfl
    · exact (n12 t13).elim
    · exact e7 f.hu 10 36 f.v0 36 f.v5 12 t5 3 t6 8 t7 17 t10 3 t13 rfl
    · exact e6 f.hu 19 30 f.v0 63 f.v5 21 t5 14 t7 35 t10 9 t13 rfl
  have n10 := t10
  rcases f.c84 with t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11|t11
  · exact e7 f.hu 47 229 f.v0 213 f.v5 55 t2 33 t5 57 t6 60 t7 19 t11 rfl
  · exact e7 f.hu 62 202 f.v0 257 f.v5 90 t2 54 t5 57 t6 74 t7 19 t11 rfl
  · exact e7 f.hu 47 96 f.v0 194 f.v5 74 t2 33 t5 38 t6 60 t7 19 t11 rfl
  · exact e7 f.hu 32 199 f.v0 150 f.v5 39 t2 12 t5 38 t6 46 t7 19 t11 rfl
  · exact e7 f.hu 82 375 f.v0 360 f.v5 86 t2 63 t5 95 t6 99 t7 38 t11 rfl
  · exact e7 f.hu 112 321 f.v0 448 f.v5 156 t2 105 t5 95 t6 127 t7 38 t11 rfl
  · exact e7 f.hu 82 109 f.v0 322 f.v5 124 t2 63 t5 57 t6 99 t7 38 t11 rfl
  · exact e7 f.hu 52 315 f.v0 234 f.v5 54 t2 21 t5 57 t6 71 t7 38 t11 rfl
  · exact e7 f.hu 34 146 f.v0 147 f.v5 31 t2 30 t5 38 t6 39 t7 19 t11 rfl
  · exact e7 f.hu 49 119 f.v0 191 f.v5 66 t2 51 t5 38 t6 53 t7 19 t11 rfl
  · exact e7 f.hu 34 13 f.v0 128 f.v5 50 t2 30 t5 19 t6 39 t7 19 t11 rfl
  · exact e7 f.hu 19 116 f.v0 84 f.v5 15 t2 9 t5 19 t6 25 t7 19 t11 rfl
  · exact e7 f.hu 2 11 f.v0 12 f.v5 2 t2 3 t5 3 t6 3 t7 2 t11 rfl
  · exact e7 f.hu 86 155 f.v0 316 f.v5 108 t2 99 t5 57 t6 85 t7 38 t11 rfl
  · exact e7 f.hu 173 572 f.v5 176 t2 144 t5 83 t6 198 t7 57 t8 166 t11 rfl
  · exact e7 f.hu 26 149 f.v0 102 f.v5 6 t2 15 t5 19 t6 29 t7 38 t11 rfl
  · exact e7 f.hu 21 63 f.v0 81 f.v5 7 t2 27 t5 19 t6 18 t7 19 t11 rfl
  · exact e7 f.hu 36 36 f.v0 125 f.v5 42 t2 48 t5 19 t6 32 t7 19 t11 rfl
  · exact (n9 t11).elim
  · exact (n10 t11).elim
  · exact e7 f.hu 62 183 f.v0 276 f.v5 90 t2 73 t5 57 t6 55 t7 38 t11 rfl
  · exact e7 f.hu 92 129 f.v0 364 f.v5 160 t2 115 t5 57 t6 83 t7 38 t11 rfl
  · exact e7 f.hu 1 8 f.v5 4 t2 2 t5 1 t6 2 t7 1 t8 2 t11 rfl
  · exact e7 f.hu 32 123 f.v0 150 f.v5 58 t2 31 t5 19 t6 27 t7 38 t11 rfl
  · exact e7 f.hu 24 50 f.v0 105 f.v5 33 t2 35 t5 19 t6 17 t7 19 t11 rfl
  · exact e7 f.hu 39 23 f.v0 149 f.v5 68 t2 56 t5 19 t6 31 t7 19 t11 rfl
  · exact (n8 t11).elim
  · exact e6 f.hu 9 20 f.v0 42 f.v5 17 t2 14 t5 3 t7 19 t11 rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma step5 {u : Exp} (f : Facts u)
    (n7 : ¬ cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨1,1,0,0,0,1,2,10⟩)
    (t1 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,1⟩)
    (t2 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨1,2,0,0,0,0,1,5⟩)
    (t5 : cmp u ⟨0,0,0,5,0,0,0,0⟩ ⟨2,2,0,0,0,2,0,8⟩)
    (t6 : cmp u ⟨0,0,3,0,1,0,0,0⟩ ⟨10,0,0,0,0,2,0,12⟩)
    (t7 : cmp u ⟨1,1,0,0,0,1,2,10⟩ ⟨0,0,0,0,1,0,0,0⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨2,2,0,0,2,5,0,210⟩ := by
  by_cases t8 : cmp u ⟨0,0,0,7,0,0,0,0⟩ ⟨1,1,0,0,0,1,2,10⟩
  · by_cases t9 : cmp u ⟨0,0,0,10,0,0,0,0⟩ ⟨0,5,0,0,0,2,1,47⟩
    · exact step2 f t2 t6 t8 t9
    have n9 := t9
    exact step3 f n9 t2 t6 t8
  have n8 := t8
  by_cases t9 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨2,2,0,0,0,3,0,10⟩
  · rcases f.c82 with t10|t10|t10|t10
    · exact e7 f.hu 164 484 f.v5 350 t2 161 t5 35 t6 38 t7 157 t9 70 t10 rfl
    · exact e7 f.hu 230 652 f.v5 32 t1 490 t2 187 t5 49 t6 141 t9 130 t10 rfl
    · exact e7 f.hu 230 717 f.v5 32 t1 490 t2 317 t5 49 t6 141 t9 65 t10 rfl
    · exact e7 f.hu 296 894 f.v5 134 t1 630 t2 389 t5 63 t6 107 t9 130 t10 rfl
  have n9 := t9
  rcases f.c83 with t10|t10|t10|t10|t10|t10
  · exact e5 f.hu 2 24 f.v0 11 f.v5 2 t2 5 t6 3 t10 rfl
  · exact (n8 t10).elim
  · exact e6 f.hu 32 73 f.v5 3 t1 70 t2 12 t5 7 t6 24 t10 rfl
  · exact e7 f.hu 14 87 f.v0 63 f.v5 16 t2 21 t5 19 t6 5 t7 19 t10 rfl
  · exact (n7 t10).elim
  · exact (n9 t10).elim

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma step6 {u : Exp} (f : Facts u)
    (t1 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,1⟩)
    (t3 : cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨2,2,0,0,2,5,0,210⟩ := by
  by_cases t4 : cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨7,0,0,0,0,1,0,8⟩
  · by_cases t5 : cmp u ⟨0,0,0,5,0,0,0,0⟩ ⟨0,0,0,0,0,0,2,8⟩
    · exact step0 f t3 t4 t5
    have n5 := t5
    have t5 : cmp u ⟨0,0,0,0,0,0,2,8⟩ ⟨0,0,0,5,0,0,0,0⟩ := le_of_not_ge t5
    exact step1 f n5 t1 t3 t4 t5
  have n4 := t4
  by_cases t5 : cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,8⟩
  · by_cases t6 : cmp u ⟨0,0,0,5,0,0,0,0⟩ ⟨0,0,0,0,0,0,2,8⟩
    · rcases f.c40 with t7|t7|t7|t7|t7|t7
      · exact e6 f.hu 32 147 f.v1 126 f.v5 266 f.v15 56 t5 35 t6 2 t7 rfl
      · exact e6 f.hu 2037 34783 f.v1 24045 f.v5 47880 f.v15 11263 t5 6391 t6 1 t7 rfl
      · exact e6 f.hu 15280 84525 f.v1 57960 f.v5 115710 f.v15 27090 t5 15435 t6 2 t7 rfl
      · exact e6 f.hu 5444 192871 f.v1 135226 f.v5 264670 f.v15 63056 t5 36085 t6 4 t7 rfl
      · exact e6 f.hu 17418 126959 f.v1 101528 f.v5 166250 f.v15 45094 t5 28217 t6 2 t7 rfl
      · exact e6 f.hu 17864 84525 f.v1 57960 f.v5 115710 f.v15 27090 t5 15435 t6 2 t7 rfl
    have n6 := t6
    rcases f.c75 with t7|t7|t7|t7|t7|t7
    · exact (n6 t7).elim
    · exact e5 f.hu 5 14 f.v1 12 f.v5 17 f.v15 7 t5 5 t7 rfl
    · exact e4 f.hu 4 3 f.v1 10 f.v5 8 t5 7 t7 rfl
    · exact e6 f.hu 0 4 f.v1 3 f.v5 1 f.v11 6 f.v15 1 t5 1 t7 rfl
    · exact e5 f.hu 0 6 f.v5 1 f.v11 6 f.v15 2 t5 4 t7 rfl
    · exact e5 f.hu 0 2 f.v1 3 f.v5 7 f.v11 3 t5 1 t7 rfl
  have n5 := t5
  rcases f.c76 with t6|t6|t6|t6
  · exact (n5 t6).elim
  · exact (n4 t6).elim
  · exact e6 f.hu 2 17 f.v1 14 f.v5 16 f.v15 5 t1 1 t3 9 t6 rfl
  · exact (n4 (e2 f.hu 0 1 t3 1 t6 rfl)).elim

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma step7 {u : Exp} (f : Facts u)
    (n3 : ¬ cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (t0 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (t1 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,1⟩)
    (t2 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨1,2,0,0,0,0,1,5⟩)
    (t3 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,4,0,0,0,0,0⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨2,2,0,0,2,5,0,210⟩ := by
  by_cases t4 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨6,0,0,0,0,1,0,5⟩
  · by_cases t5 : cmp u ⟨0,0,0,5,0,0,0,0⟩ ⟨2,2,0,0,0,2,0,8⟩
    · by_cases t6 : cmp u ⟨0,0,3,0,1,0,0,0⟩ ⟨10,0,0,0,0,2,0,12⟩
      · by_cases t7 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨1,1,0,0,0,1,2,10⟩
        · exact step4 f t2 t5 t6 t7
        have n7 := t7
        have t7 : cmp u ⟨1,1,0,0,0,1,2,10⟩ ⟨0,0,0,0,1,0,0,0⟩ := le_of_not_ge t7
        exact step5 f n7 t1 t2 t5 t6 t7
      have n6 := t6
      have t6 : cmp u ⟨10,0,0,0,0,2,0,12⟩ ⟨0,0,3,0,1,0,0,0⟩ := le_of_not_ge t6
      by_cases t7 : cmp u ⟨0,0,3,0,1,0,0,0⟩ ⟨6,2,0,0,0,1,1,12⟩
      · exact e6 f.hu 2 11 f.v5 1 t1 2 t2 4 t5 3 t6 8 t7 rfl
      have n7 := t7
      rcases f.c85 with t8|t8|t8|t8|t8|t8|t8|t8|t8
      · exact e5 f.hu 2 7 f.v5 1 t1 1 t4 4 t5 3 t8 rfl
      · exact e6 f.hu 2 6 f.v5 1 t1 2 t3 4 t5 2 t6 5 t8 rfl
      · exact (n6 (e2 f.hu 0 1 t3 1 t8 rfl)).elim
      · exact e6 f.hu 2 13 f.v5 1 t1 2 t2 2 t4 4 t5 5 t8 rfl
      · exact (n7 t8).elim
      · exact (n6 t8).elim
      · exact e6 f.hu 5 26 f.v5 2 t1 14 t2 4 t4 8 t5 5 t8 rfl
      · exact e6 f.hu 11 12 f.v0 50 f.v5 9 t1 28 t2 15 t5 13 t8 rfl
      · exact e6 f.hu 2 11 f.v5 1 t1 10 t2 4 t5 3 t6 4 t8 rfl
    have n5 := t5
    have t5 : cmp u ⟨2,2,0,0,0,2,0,8⟩ ⟨0,0,0,5,0,0,0,0⟩ := le_of_not_ge t5
    by_cases t6 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨2,2,0,0,0,2,0,8⟩
    · rcases f.c82 with t7|t7|t7|t7
      · exact e6 f.hu 59 278 f.v5 190 f.v15 140 t2 55 t4 103 t6 46 t7 rfl
      · exact e7 f.hu 4 9 f.v0 5 f.v1 17 f.v5 10 t2 3 t4 4 t6 7 t7 rfl
      · exact e6 f.hu 17 111 f.v5 126 f.v15 42 t2 28 t4 24 t6 23 t7 rfl
      · exact e7 f.hu 0 1 f.v1 5 f.v5 6 f.v15 1 t1 2 t2 1 t4 2 t7 rfl
    have n6 := t6
    by_cases t7 : cmp u ⟨0,0,0,5,0,0,0,0⟩ ⟨1,1,0,0,0,1,1,8⟩
    · rcases f.c85 with t8|t8|t8|t8|t8|t8|t8|t8|t8
      · exact e6 f.hu 24 85 f.v0 87 f.v5 14 t2 37 t4 35 t7 19 t8 rfl
      · exact e6 f.hu 24 85 f.v0 68 f.v5 14 t2 18 t4 35 t7 19 t8 rfl
      · exact e6 f.hu 24 88 f.v0 50 f.v5 14 t2 1 t5 36 t7 19 t8 rfl
      · exact e6 f.hu 14 51 f.v0 75 f.v5 16 t2 26 t4 21 t7 19 t8 rfl
      · exact e6 f.hu 14 51 f.v0 56 f.v5 16 t2 7 t4 21 t7 19 t8 rfl
      · exact e6 f.hu 14 87 f.v0 49 f.v5 16 t2 12 t5 33 t7 19 t8 rfl
      · exact e6 f.hu 29 102 f.v0 150 f.v5 70 t2 52 t4 42 t7 19 t8 rfl
      · exact e6 f.hu 29 102 f.v0 131 f.v5 70 t2 33 t4 42 t7 19 t8 rfl
      · exact e6 f.hu 29 102 f.v0 112 f.v5 70 t2 14 t4 42 t7 19 t8 rfl
    have n7 := t7
    by_cases t8 : cmp u ⟨0,0,0,5,0,0,0,0⟩ ⟨0,0,0,0,0,0,2,8⟩
    · rcases f.c85 with t9|t9|t9|t9|t9|t9|t9|t9|t9
      · exact e5 f.hu 1 16 f.v0 10 f.v5 6 t4 3 t8 2 t9 rfl
      · exact e5 f.hu 1 16 f.v0 8 f.v5 4 t4 3 t8 2 t9 rfl
      · exact e6 f.hu 2 20 f.v0 1 f.v2 8 f.v5 2 t4 4 t8 3 t9 rfl
      · exact e5 f.hu 2 26 f.v0 24 f.v5 11 t4 5 t8 7 t9 rfl
      · exact e5 f.hu 2 26 f.v0 17 f.v5 4 t4 5 t8 7 t9 rfl
      · exact e6 f.hu 29 228 f.v0 98 f.v5 9 t0 14 t2 42 t8 47 t9 rfl
      · exact e6 f.hu 9 76 f.v0 176 f.v5 42 t2 50 t4 14 t8 53 t9 rfl
      · exact e5 f.hu 1 16 f.v0 24 f.v5 8 t2 3 t8 10 t9 rfl
      · exact e5 f.hu 5 68 f.v0 42 f.v5 14 t2 14 t8 15 t9 rfl
    have n8 := t8
    rcases f.c75 with t9|t9|t9|t9|t9|t9
    · exact (n8 t9).elim
    · exact (n7 t9).elim
    · exact (n5 t9).elim
    · exact e6 f.hu 2 1 f.v0 15 f.v5 21 f.v15 7 t2 5 t4 4 t9 rfl
    · exact e6 f.hu 5 42 f.v5 41 f.v15 1 t1 14 t2 3 t4 27 t9 rfl
    · exact (n6 t9).elim
  have n4 := t4
  rcases f.c11 with t5|t5
  · exact (n3 t5).elim
  · exact (n4 t5).elim

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma conclude {u : Exp} (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨2,2,0,0,2,5,0,210⟩ := by
  by_cases t0 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩
  · by_cases t1 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,1⟩
    · by_cases t2 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨1,2,0,0,0,0,1,5⟩
      · by_cases t3 : cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩
        · exact step6 f t1 t3
        have n3 := t3
        have t3 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,4,0,0,0,0,0⟩ := le_of_not_ge t3
        exact step7 f n3 t0 t1 t2 t3
      have n2 := t2
      have t2 : cmp u ⟨1,2,0,0,0,0,1,5⟩ ⟨0,0,3,0,0,0,0,0⟩ := le_of_not_ge t2
      by_cases t3 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨4,0,0,0,0,1,0,5⟩
      · rcases f.c82 with t4|t4|t4|t4
        · exact e6 f.hu 5 47 f.v0 12 f.v5 7 f.v15 9 t2 23 t3 7 t4 rfl
        · exact e6 f.hu 5 27 f.v0 12 f.v5 2 f.v15 5 t1 14 t3 7 t4 rfl
        · exact e6 f.hu 5 12 f.v0 19 f.v5 42 f.v15 2 t2 16 t3 7 t4 rfl
        · exact e6 f.hu 5 13 f.v0 19 f.v5 30 f.v15 12 t1 14 t3 7 t4 rfl
      have n3 := t3
      rcases f.c78 with t4|t4|t4|t4
      · exact (n2 t4).elim
      · exact (n3 t4).elim
      · exact e6 f.hu 5 35 f.v1 50 f.v5 1 f.v13 32 f.v15 10 t1 40 t4 rfl
      · exact e6 f.hu 2 24 f.v0 13 f.v5 8 f.v15 7 t0 13 t1 14 t4 rfl
    have n1 := t1
    have t2 := f.c73
    · exact (n1 t2).elim
  have n0 := t0
  have t0 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,3,0,0,0,0,0⟩ := le_of_not_ge t0
  by_cases t1 : cmp u ⟨0,0,2,0,1,0,0,0⟩ ⟨6,0,0,0,0,2,0,11⟩
  · exact e6 f.hu 1 32 f.v0 21 f.v5 21 f.v12 14 f.v15 4 t0 13 t1 rfl
  have n1 := t1
  rcases f.c2 with t2|t2
  · exact (n0 t2).elim
  · exact (n1 t2).elim

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem finish {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : L ≤ T)
    (hr : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1))
    (P0 : Outside.All (params a b q α β i T L) false 0)
    (P1 : Outside.All (params a b q α β i T L) true 0) : False := by
  have ha := u.largeA
  have hb : 13 ≤ b := ha.trans u.h.hab.le
  apply u.goal
  apply conclude
  refine Facts.mk u.hu ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.h.hab.le
  · simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Nat.le_of_dvd (by unfold row;omega) u.h.hA).trans (row_bound (by omega)).le
  · simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Nat.le_of_dvd (by unfold row;omega) u.h.hB).trans (row_bound (by omega)).le
  · simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.h.hi
  · simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.upper
  · simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Nat.pow_le_pow_right u.h.pq.pos hl)
  · simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using ht
  · simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.squareA.basic
  · simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.smallB hl
  · simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (u.squareA.mid ha).2
  · simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.squareA.reverse (k:=4) (by decide) (by decide)
  · simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.squareA.forward (k:=4) (by decide) (by decide)
  · rcases P0 with h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    exact .inr (.inr (.inr (h.cost 3 45 (by decide) (by decide))))
  · exact supply73 u hl ht hr
  · exact supply74 u hl ht hr
  · exact supply75 u hl ht hr
  · exact supply76 u hl ht hr
  · exact supply77 u hl ht hr
  · exact supply78 u hl ht hr
  · exact supply79 u hl ht hr
  · exact supply80 u hl ht hr
  · exact supply81 u hl ht hr
  · exact supply82 u hl ht hr
  · exact supply83 u hl ht hr
  · exact supply84 u hl ht hr
  · exact supply85 u hl ht hr

end RedBOneOutsideHighValuationAux.Empty.Grid.GridUp01

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Empty.Grid

open PairBudget Interpolation Packed
variable {a b q α β i T L : ℕ}

lemma Strict.interp (u : Strict a b q α β i T L) (ht : L ≤ T) :
    AtCC.Interp b (a^2*T) (q^i) (q^β) L :=
  ⟨u.largeA.trans u.h.hab.le,u.ds.hb3,dvd_mul_of_dvd_right u.ds.ht3 _,u.ds.hl3,u.h.hB,
    by rw [u.ds.he]; ring, pow_pos u.h.pq.pos _,ht.trans (Nat.le_mul_of_pos_left _ (pow_pos u.h.pa.pos _))⟩

def Ready (u : Exp) (gs : List (List Row)) := ∀ g ∈ gs, HoldsGroup u g

lemma groupCons {u : Exp} {g : List Row} {gs : List (List Row)}
    (h : options u g) (hl : Ready u gs) : Ready u (g::gs) := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl|hw
  · exact from_options _ h
  exact hl _ hw

lemma rowCons {u : Exp} {r : Row} {l : List Test}
    (h : cmp u r.1 r.2) (hl : Terms u l) : Terms u (weak r::l) :=
  hl.prepend (positive h)

lemma closeGrid {u : Exp} {gs : List (List Row)} {xs : List Test} {r : Row}
    (hu : ∀ t, 0 < val u t) (hg : Ready u gs) (hx : Terms u xs)
    (p : Plan) (hc : run gs (rev r::xs) p = true) : cmp u r.1 r.2 := by
  by_contra h
  exact sound hu hg (hx.prepend (negative h)) p hc

end Empty.Grid

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Empty.Grid
open PairBudget Interpolation

variable {a b q α β i T L m n k r z d K : ℕ} {right : Bool}

variable {lo up : Bool}

def beforeAny (lo : Bool) (x y w : Index) : Bool :=
  earlier lo ⟨x.u+y.u,x.v+y.v,x.h+y.h⟩ ⟨2*w.u,2*w.v,2*w.h⟩

def afterAny (up : Bool) (k : ℕ) (x y w : Index) : Bool :=
  decide (2*(w.u+w.v) ≤ x.u+y.u+(x.v+y.v) ∧ 2*w.v ≤ x.v+y.v ∧
    (if up then 2*w.h ≤ x.h+y.h else x.h+y.h ≤ 2*w.h) ∧ x.h ≤ k ∧ y.h ≤ k ∧ w.h ≤ k)

lemma beforeAny_ok (hl : if lo then α ≤ β else β ≤ α) (hi : α+β ≤ i)
    {x y w : Index} (h : beforeAny lo x y w = true) :
    wt α β i x + wt α β i y ≤ 2 * wt α β i w := by
  have h' := order_bound _ _ hl hi h
  dsimp at h'
  unfold wt
  linarith only [h']

lemma afterAny_ok (ds : Setup a b q α β i T L m n) (ht : if up then L ≤ T else T ≤ L)
    {x y w : Index} (h : afterAny up k x y w = true) :
    top a b T L k w ^ 2 ≤ top a b T L k x * top a b T L k y := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := of_decide_eq_true h
  have hw : a^(2*w.u)*b^(2*w.v)*T^(2*w.h)*L^(2*k-2*w.h) ≤
      a^(x.u+y.u)*b^(x.v+y.v)*T^(x.h+y.h)*L^(2*k-(x.h+y.h)) := by
    cases up
    · simp only [Bool.false_eq_true,ite_false] at h3 ht
      have hb := ds.term (2*w.u) (2*w.v) (2*w.h) (x.u+y.u) (x.v+y.v) (2*w.h) (2*k)
        (by omega) h2 le_rfl (by omega) (.inr rfl)
      refine hb.trans ?_
      obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h3
      rw [hz,show 2*k-(x.h+y.h)=(2*k-(x.h+y.h+z))+z by omega,pow_add T,pow_add L]
      have h' := Nat.mul_le_mul_left (a^(x.u+y.u)*b^(x.v+y.v)*T^(x.h+y.h)*L^(2*k-(x.h+y.h+z)))
        (Nat.pow_le_pow_left ht z)
      linarith only [h']
    simp only [ite_true] at ht h3
    exact ds.term _ _ _ _ _ _ _ (by omega) h2 h3 (by omega) (.inl ht)
  rw [show 2*k-2*w.h=2*(k-w.h) by omega,
    show 2*k-(x.h+y.h)=(k-x.h)+(k-y.h) by omega] at hw
  simp only [two_mul,pow_add] at hw
  unfold top
  linarith only [hw]

lemma smallerAny {O : List Index} {w : Index} (hl : if lo then α ≤ β else β ≤ α) (hi : α+β ≤ i)
    (h : span (beforeAny lo) O w=true) :
    ∃ v ∈ O, wt α β i v ≤ wt α β i w := by
  obtain ⟨x,hx,h⟩ := List.any_eq_true.mp h
  obtain ⟨y,hy,h⟩ := List.any_eq_true.mp h
  have := beforeAny_ok hl hi h
  rcases le_total (wt α β i x) (wt α β i y) with hxy|hxy
  · exact ⟨x,hx,by omega⟩
  exact ⟨y,hy,by omega⟩

lemma largerAny {U : List Index} {w : Index}
    (ds : Setup a b q α β i T L m n) (ht : if up then L ≤ T else T ≤ L)
    (h : span (afterAny up k) U w=true) :
    ∃ v ∈ U, top a b T L k w ≤ top a b T L k v := by
  obtain ⟨x,hx,h⟩ := List.any_eq_true.mp h
  obtain ⟨y,hy,h⟩ := List.any_eq_true.mp h
  have := afterAny_ok ds ht h
  rw [sq] at this
  rcases le_total (top a b T L k x) (top a b T L k y) with hxy|hxy
  · refine ⟨y,hy,le_of_not_gt (fun hh => ?_)⟩
    exact (Nat.mul_lt_mul_of_lt_of_lt (hxy.trans_lt hh) hh).not_ge this
  refine ⟨x,hx,le_of_not_gt (fun hh => ?_)⟩
  exact (Nat.mul_lt_mul_of_lt_of_lt hh (hxy.trans_lt hh)).not_ge this

lemma pruneAny (u : Context a b q α β i T L m n right d)
    (hl : if lo then α ≤ β else β ≤ α) (ht : if up then L ≤ T else T ≤ L)
    (O U O' U' : List Index) (k r z : ℕ)
    (hc : (O.all (span (beforeAny lo) O') && U.all (span (afterAny up k) U'))=true)
    (ho : options (params a b q α β i T L) (rows O U right k r z)) :
    options (params a b q α β i T L) (rows O' U' right k r z) := by
  obtain ⟨c,hc',hw⟩ := Packed.from_options _ ho
  obtain ⟨o,h1,hh⟩ := List.mem_flatMap.mp hc'
  obtain ⟨t,h2,rfl⟩ := List.mem_map.mp hh
  obtain ⟨h3,h4⟩ := Bool.and_eq_true _ _ |>.mp hc
  obtain ⟨o',ho',hv⟩ := smallerAny hl u.index (List.all_eq_true.mp h3 o h1)
  obtain ⟨t',ht',hp⟩ := largerAny u.ds ht (List.all_eq_true.mp h4 t h2)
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
lemma Small.p67_13 (d : Small s 13 G) (hp67 : 67 ∈ s.primeFactors) : Allowed s 13 67 := by
  have h0 := start s 13
  rcases d.row hp67 with ⟨e67,i67,h⟩ | ⟨e67,i67,h⟩
  · have h1 := h0.step hp67 (by decide) h (m:=4557) (by decide) (by decide)
    have hp31 := d.member h1 pr31 (by decide)
    rcases d.row hp31 with ⟨e31,i31,h⟩ | ⟨e31,i31,h⟩
    · have h2 := h1.step hp31 (by decide) h (m:=993) (by decide) (by decide)
      have hp331 := d.member h2 pr331 (by decide)
      rcases d.row hp331 with ⟨e331,i331,h⟩ | ⟨e331,i331,h⟩
      · have h3 := h2.step hp331 (by decide) h (m:=109893) (by decide) (by decide)
        have hp5233 := d.member h3 pr5233 (by decide)
        rcases d.row hp5233 with ⟨e5233,i5233,h⟩ | ⟨e5233,i5233,h⟩
        · have h4 := h3.step hp5233 (by decide) h (m:=27389523) (by decide) (by decide)
          exact (d.fail h4 le_rfl (by decide)).elim
        · have h4 := h3.step hp5233 (by decide) h (m:=750042613409381) (by decide) (by decide)
          exact (d.fail h4 le_rfl (by decide)).elim
      · have h3 := h2.step hp331 (by decide) h (m:=12039987305) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp31 (by decide) h (m:=954305) (by decide) (by decide)
      have hp17351 := d.member h2 pr17351 (by decide)
      rcases d.row hp17351 with ⟨e17351,i17351,h⟩ | ⟨e17351,i17351,h⟩
      · have h3 := h2.step hp17351 (by decide) h (m:=23159581) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp17351 (by decide) h (m:=90640662218523505) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
  · have h1 := h0.step hp67 (by decide) h (m:=20456441) (by decide) (by decide)
    have hp26881 := d.member h1 pr26881 (by decide)
    rcases d.row hp26881 with ⟨e26881,i26881,h⟩ | ⟨e26881,i26881,h⟩
    · have h2 := h1.step hp26881 (by decide) h (m:=722615043) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
    · have h2 := h1.step hp26881 (by decide) h (m:=0x73f0f748bae1a05) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p67_61 (d : Small s 61 G) (hp67 : 67 ∈ s.primeFactors) : Allowed s 61 67 := by
  have h0 := start s 61
  rcases d.row hp67 with ⟨e67,i67,h⟩ | ⟨e67,i67,h⟩
  · have h1 := h0.step hp67 (by decide) h (m:=4557) (by decide) (by decide)
    have hp31 := d.member h1 pr31 (by decide)
    rcases d.row hp31 with ⟨e31,i31,h⟩ | ⟨e31,i31,h⟩
    · have h2 := h1.step hp31 (by decide) h (m:=993) (by decide) (by decide)
      have hp331 := d.member h2 pr331 (by decide)
      rcases d.row hp331 with ⟨e331,i331,h⟩ | ⟨e331,i331,h⟩
      · have h3 := h2.step hp331 (by decide) h (m:=109893) (by decide) (by decide)
        have hp5233 := d.member h3 pr5233 (by decide)
        rcases d.row hp5233 with ⟨e5233,i5233,h⟩ | ⟨e5233,i5233,h⟩
        · have h4 := h3.step hp5233 (by decide) h (m:=27389523) (by decide) (by decide)
          exact (d.fail h4 le_rfl (by decide)).elim
        · have h4 := h3.step hp5233 (by decide) h (m:=750042613409381) (by decide) (by decide)
          exact (d.fail h4 le_rfl (by decide)).elim
      · have h3 := h2.step hp331 (by decide) h (m:=12039987305) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp31 (by decide) h (m:=954305) (by decide) (by decide)
      have hp17351 := d.member h2 pr17351 (by decide)
      rcases d.row hp17351 with ⟨e17351,i17351,h⟩ | ⟨e17351,i17351,h⟩
      · have h3 := h2.step hp17351 (by decide) h (m:=301074553) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp17351 (by decide) h (m:=90640662218523505) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
  · have h1 := h0.step hp67 (by decide) h (m:=20456441) (by decide) (by decide)
    have hp26881 := d.member h1 pr26881 (by decide)
    rcases d.row hp26881 with ⟨e26881,i26881,h⟩ | ⟨e26881,i26881,h⟩
    · have h2 := h1.step hp26881 (by decide) h (m:=722615043) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
    · have h2 := h1.step hp26881 (by decide) h (m:=0x73f0f748bae1a05) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p67_97 (d : Small s 97 G) (hp67 : 67 ∈ s.primeFactors) : Allowed s 97 67 := by
  have h0 := start s 97
  rcases d.row hp67 with ⟨e67,i67,h⟩ | ⟨e67,i67,h⟩
  · have h1 := h0.step hp67 (by decide) h (m:=4557) (by decide) (by decide)
    have hp31 := d.member h1 pr31 (by decide)
    rcases d.row hp31 with ⟨e31,i31,h⟩ | ⟨e31,i31,h⟩
    · have h2 := h1.step hp31 (by decide) h (m:=993) (by decide) (by decide)
      have hp331 := d.member h2 pr331 (by decide)
      rcases d.row hp331 with ⟨e331,i331,h⟩ | ⟨e331,i331,h⟩
      · have h3 := h2.step hp331 (by decide) h (m:=109893) (by decide) (by decide)
        have hp5233 := d.member h3 pr5233 (by decide)
        rcases d.row hp5233 with ⟨e5233,i5233,h⟩ | ⟨e5233,i5233,h⟩
        · have h4 := h3.step hp5233 (by decide) h (m:=27389523) (by decide) (by decide)
          exact (d.fail h4 le_rfl (by decide)).elim
        · have h4 := h3.step hp5233 (by decide) h (m:=750042613409381) (by decide) (by decide)
          exact (d.fail h4 le_rfl (by decide)).elim
      · have h3 := h2.step hp331 (by decide) h (m:=12039987305) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp31 (by decide) h (m:=954305) (by decide) (by decide)
      have hp17351 := d.member h2 pr17351 (by decide)
      rcases d.row hp17351 with ⟨e17351,i17351,h⟩ | ⟨e17351,i17351,h⟩
      · have h3 := h2.step hp17351 (by decide) h (m:=301074553) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp17351 (by decide) h (m:=90640662218523505) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
  · have h1 := h0.step hp67 (by decide) h (m:=20456441) (by decide) (by decide)
    have hp26881 := d.member h1 pr26881 (by decide)
    rcases d.row hp26881 with ⟨e26881,i26881,h⟩ | ⟨e26881,i26881,h⟩
    · have h2 := h1.step hp26881 (by decide) h (m:=722615043) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
    · have h2 := h1.step hp26881 (by decide) h (m:=0x73f0f748bae1a05) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p71_13 (d : Small s 13 G) (hp71 : 71 ∈ s.primeFactors) : Allowed s 13 71 := by
  have h0 := start s 13
  rcases d.row hp71 with ⟨e71,i71,h⟩ | ⟨e71,i71,h⟩
  · have h1 := h0.step hp71 (by decide) h (m:=5113) (by decide) (by decide)
    have hp5113 := d.member h1 pr5113 (by decide)
    rcases d.row hp5113 with ⟨e5113,i5113,h⟩ | ⟨e5113,i5113,h⟩
    · have h2 := h1.step hp5113 (by decide) h (m:=26147883) (by decide) (by decide)
      have hp8715961 := d.member h2 pr8715961 (by decide)
      rcases d.row hp8715961 with ⟨e8715961,i8715961,h⟩ | ⟨e8715961,i8715961,h⟩
      · have h3 := h2.step hp8715961 (by decide) h (m:=75967984869483) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp8715961 (by decide) h (m:=0x12a5c52c70b525cd734033b5) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp5113 (by decide) h (m:=683578065113141) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
  · have h1 := h0.step hp71 (by decide) h (m:=25774705) (by decide) (by decide)
    have hp2221 := d.member h1 pr2221 (by decide)
    rcases d.row hp2221 with ⟨e2221,i2221,h⟩ | ⟨e2221,i2221,h⟩
    · have h2 := h1.step hp2221 (by decide) h (m:=4935063) (by decide) (by decide)
      have hp235003 := d.member h2 pr235003 (by decide)
      rcases d.row hp235003 with ⟨e235003,i235003,h⟩ | ⟨e235003,i235003,h⟩
      · have h3 := h2.step hp235003 (by decide) h (m:=55226645013) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp235003 (by decide) h (m:=0xa556d3cc20830bb609) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp2221 (by decide) h (m:=24343881106205) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p71_61 (d : Small s 61 G) (hp71 : 71 ∈ s.primeFactors) : Allowed s 61 71 := by
  have h0 := start s 61
  rcases d.row hp71 with ⟨e71,i71,h⟩ | ⟨e71,i71,h⟩
  · have h1 := h0.step hp71 (by decide) h (m:=5113) (by decide) (by decide)
    have hp5113 := d.member h1 pr5113 (by decide)
    rcases d.row hp5113 with ⟨e5113,i5113,h⟩ | ⟨e5113,i5113,h⟩
    · have h2 := h1.step hp5113 (by decide) h (m:=26147883) (by decide) (by decide)
      have hp8715961 := d.member h2 pr8715961 (by decide)
      rcases d.row hp8715961 with ⟨e8715961,i8715961,h⟩ | ⟨e8715961,i8715961,h⟩
      · have h3 := h2.step hp8715961 (by decide) h (m:=75967984869483) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp8715961 (by decide) h (m:=0x12a5c52c70b525cd734033b5) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp5113 (by decide) h (m:=683578065113141) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
  · have h1 := h0.step hp71 (by decide) h (m:=25774705) (by decide) (by decide)
    have hp2221 := d.member h1 pr2221 (by decide)
    rcases d.row hp2221 with ⟨e2221,i2221,h⟩ | ⟨e2221,i2221,h⟩
    · have h2 := h1.step hp2221 (by decide) h (m:=4935063) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
    · have h2 := h1.step hp2221 (by decide) h (m:=24343881106205) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p71_97 (d : Small s 97 G) (hp71 : 71 ∈ s.primeFactors) : Allowed s 97 71 := by
  have h0 := start s 97
  rcases d.row hp71 with ⟨e71,i71,h⟩ | ⟨e71,i71,h⟩
  · have h1 := h0.step hp71 (by decide) h (m:=5113) (by decide) (by decide)
    have hp5113 := d.member h1 pr5113 (by decide)
    rcases d.row hp5113 with ⟨e5113,i5113,h⟩ | ⟨e5113,i5113,h⟩
    · have h2 := h1.step hp5113 (by decide) h (m:=26147883) (by decide) (by decide)
      have hp8715961 := d.member h2 pr8715961 (by decide)
      rcases d.row hp8715961 with ⟨e8715961,i8715961,h⟩ | ⟨e8715961,i8715961,h⟩
      · have h3 := h2.step hp8715961 (by decide) h (m:=75967984869483) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp8715961 (by decide) h (m:=0x12a5c52c70b525cd734033b5) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp5113 (by decide) h (m:=683578065113141) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
  · have h1 := h0.step hp71 (by decide) h (m:=25774705) (by decide) (by decide)
    have hp2221 := d.member h1 pr2221 (by decide)
    rcases d.row hp2221 with ⟨e2221,i2221,h⟩ | ⟨e2221,i2221,h⟩
    · have h2 := h1.step hp2221 (by decide) h (m:=4935063) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
    · have h2 := h1.step hp2221 (by decide) h (m:=24343881106205) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p73_13 (d : Small s 13 G) (hp73 : 73 ∈ s.primeFactors) : Allowed s 13 73 := by
  have h0 := start s 13
  rcases d.row hp73 with ⟨e73,i73,h⟩ | ⟨e73,i73,h⟩
  · have h1 := h0.step hp73 (by decide) h (m:=5403) (by decide) (by decide)
    have hp1801 := d.member h1 pr1801 (by decide)
    rcases d.row hp1801 with ⟨e1801,i1801,h⟩ | ⟨e1801,i1801,h⟩
    · have h2 := h1.step hp1801 (by decide) h (m:=3245403) (by decide) (by decide)
      have hp154543 := d.member h2 pr154543 (by decide)
      rcases d.row hp154543 with ⟨e154543,i154543,h⟩ | ⟨e154543,i154543,h⟩
      · have h3 := h2.step hp154543 (by decide) h (m:=23883693393) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp154543 (by decide) h (m:=0x1eec443a7c90021ca1) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp1801 (by decide) h (m:=0x992f5b902d5) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
  · have h1 := h0.step hp73 (by decide) h (m:=28792661) (by decide) (by decide)
    have hp28792661 := d.member h1 pr28792661 (by decide)
    rcases d.row hp28792661 with ⟨e28792661,i28792661,h⟩ | ⟨e28792661,i28792661,h⟩
    · have h2 := h1.step hp28792661 (by decide) h (m:=829017356253583) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
    · have h2 := h1.step hp28792661 (by decide) h (m:=0x8acb03721bbb701ee0d0c662d) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p73_61 (d : Small s 61 G) (hp73 : 73 ∈ s.primeFactors) : Allowed s 61 73 := by
  have h0 := start s 61
  rcases d.row hp73 with ⟨e73,i73,h⟩ | ⟨e73,i73,h⟩
  · have h1 := h0.step hp73 (by decide) h (m:=5403) (by decide) (by decide)
    have hp1801 := d.member h1 pr1801 (by decide)
    rcases d.row hp1801 with ⟨e1801,i1801,h⟩ | ⟨e1801,i1801,h⟩
    · have h2 := h1.step hp1801 (by decide) h (m:=3245403) (by decide) (by decide)
      have hp154543 := d.member h2 pr154543 (by decide)
      rcases d.row hp154543 with ⟨e154543,i154543,h⟩ | ⟨e154543,i154543,h⟩
      · have h3 := h2.step hp154543 (by decide) h (m:=23883693393) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp154543 (by decide) h (m:=0x1eec443a7c90021ca1) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp1801 (by decide) h (m:=0x992f5b902d5) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
  · have h1 := h0.step hp73 (by decide) h (m:=28792661) (by decide) (by decide)
    have hp28792661 := d.member h1 pr28792661 (by decide)
    rcases d.row hp28792661 with ⟨e28792661,i28792661,h⟩ | ⟨e28792661,i28792661,h⟩
    · have h2 := h1.step hp28792661 (by decide) h (m:=829017356253583) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
    · have h2 := h1.step hp28792661 (by decide) h (m:=0x8acb03721bbb701ee0d0c662d) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p73_97 (d : Small s 97 G) (hp73 : 73 ∈ s.primeFactors) : Allowed s 97 73 := by
  have h0 := start s 97
  rcases d.row hp73 with ⟨e73,i73,h⟩ | ⟨e73,i73,h⟩
  · have h1 := h0.step hp73 (by decide) h (m:=5403) (by decide) (by decide)
    have hp1801 := d.member h1 pr1801 (by decide)
    rcases d.row hp1801 with ⟨e1801,i1801,h⟩ | ⟨e1801,i1801,h⟩
    · have h2 := h1.step hp1801 (by decide) h (m:=3245403) (by decide) (by decide)
      have hp154543 := d.member h2 pr154543 (by decide)
      rcases d.row hp154543 with ⟨e154543,i154543,h⟩ | ⟨e154543,i154543,h⟩
      · have h3 := h2.step hp154543 (by decide) h (m:=23883693393) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp154543 (by decide) h (m:=0x1eec443a7c90021ca1) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp1801 (by decide) h (m:=0x992f5b902d5) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
  · have h1 := h0.step hp73 (by decide) h (m:=28792661) (by decide) (by decide)
    have hp28792661 := d.member h1 pr28792661 (by decide)
    rcases d.row hp28792661 with ⟨e28792661,i28792661,h⟩ | ⟨e28792661,i28792661,h⟩
    · have h2 := h1.step hp28792661 (by decide) h (m:=829017356253583) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
    · have h2 := h1.step hp28792661 (by decide) h (m:=0x8acb03721bbb701ee0d0c662d) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p79_13 (d : Small s 13 G) (hp79 : 79 ∈ s.primeFactors) : Allowed s 13 79 := by
  have h0 := start s 13
  rcases d.row hp79 with ⟨e79,i79,h⟩ | ⟨e79,i79,h⟩
  · have h1 := h0.step hp79 (by decide) h (m:=6321) (by decide) (by decide)
    have hp43 := d.member h1 pr43 (by decide)
    rcases d.row hp43 with ⟨e43,i43,h⟩ | ⟨e43,i43,h⟩
    · have h2 := h1.step hp43 (by decide) h (m:=1893) (by decide) (by decide)
      have hp631 := d.member h2 pr631 (by decide)
      rcases d.row hp631 with ⟨e631,i631,h⟩ | ⟨e631,i631,h⟩
      · have h3 := h2.step hp631 (by decide) h (m:=398793) (by decide) (by decide)
        have hp433 := d.member h3 pr433 (by decide)
        rcases d.row hp433 with ⟨e433,i433,h⟩ | ⟨e433,i433,h⟩
        · have h4 := h3.step hp433 (by decide) h (m:=187923) (by decide) (by decide)
          exact (d.fail h4 le_rfl (by decide)).elim
        · have h4 := h3.step hp433 (by decide) h (m:=35233495781) (by decide) (by decide)
          exact (d.fail h4 le_rfl (by decide)).elim
      · have h3 := h2.step hp631 (by decide) h (m:=158783820305) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp43 (by decide) h (m:=3500201) (by decide) (by decide)
      have hp3500201 := d.member h2 pr3500201 (by decide)
      rcases d.row hp3500201 with ⟨e3500201,i3500201,h⟩ | ⟨e3500201,i3500201,h⟩
      · have h3 := h2.step hp3500201 (by decide) h (m:=942416195431) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp3500201 (by decide) h (m:=0x7c28479d658f1a174a3715) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
  · have h1 := h0.step hp79 (by decide) h (m:=39449441) (by decide) (by decide)
    have hp39449441 := d.member h1 pr39449441 (by decide)
    rcases d.row hp39449441 with ⟨e39449441,i39449441,h⟩ | ⟨e39449441,i39449441,h⟩
    · have h2 := h1.step hp39449441 (by decide) h (m:=0x58768a72d3e23) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
    · have h2 := h1.step hp39449441 (by decide) h (m:=0x1e91b605de407ecf89c244e9c5) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p79_61 (d : Small s 61 G) (hp79 : 79 ∈ s.primeFactors) : Allowed s 61 79 := by
  have h0 := start s 61
  rcases d.row hp79 with ⟨e79,i79,h⟩ | ⟨e79,i79,h⟩
  · have h1 := h0.step hp79 (by decide) h (m:=6321) (by decide) (by decide)
    have hp43 := d.member h1 pr43 (by decide)
    rcases d.row hp43 with ⟨e43,i43,h⟩ | ⟨e43,i43,h⟩
    · have h2 := h1.step hp43 (by decide) h (m:=1893) (by decide) (by decide)
      have hp631 := d.member h2 pr631 (by decide)
      rcases d.row hp631 with ⟨e631,i631,h⟩ | ⟨e631,i631,h⟩
      · have h3 := h2.step hp631 (by decide) h (m:=398793) (by decide) (by decide)
        have hp433 := d.member h3 pr433 (by decide)
        rcases d.row hp433 with ⟨e433,i433,h⟩ | ⟨e433,i433,h⟩
        · have h4 := h3.step hp433 (by decide) h (m:=187923) (by decide) (by decide)
          exact (d.fail h4 le_rfl (by decide)).elim
        · have h4 := h3.step hp433 (by decide) h (m:=35233495781) (by decide) (by decide)
          exact (d.fail h4 le_rfl (by decide)).elim
      · have h3 := h2.step hp631 (by decide) h (m:=158783820305) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp43 (by decide) h (m:=3500201) (by decide) (by decide)
      have hp3500201 := d.member h2 pr3500201 (by decide)
      rcases d.row hp3500201 with ⟨e3500201,i3500201,h⟩ | ⟨e3500201,i3500201,h⟩
      · have h3 := h2.step hp3500201 (by decide) h (m:=0xb2480f9283b) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp3500201 (by decide) h (m:=0x7c28479d658f1a174a3715) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
  · have h1 := h0.step hp79 (by decide) h (m:=39449441) (by decide) (by decide)
    have hp39449441 := d.member h1 pr39449441 (by decide)
    rcases d.row hp39449441 with ⟨e39449441,i39449441,h⟩ | ⟨e39449441,i39449441,h⟩
    · have h2 := h1.step hp39449441 (by decide) h (m:=0x58768a72d3e23) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
    · have h2 := h1.step hp39449441 (by decide) h (m:=0x21a66194f112a3ab8ea125d) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p79_97 (d : Small s 97 G) (hp79 : 79 ∈ s.primeFactors) : Allowed s 97 79 := by
  have h0 := start s 97
  rcases d.row hp79 with ⟨e79,i79,h⟩ | ⟨e79,i79,h⟩
  · have h1 := h0.step hp79 (by decide) h (m:=6321) (by decide) (by decide)
    have hp43 := d.member h1 pr43 (by decide)
    rcases d.row hp43 with ⟨e43,i43,h⟩ | ⟨e43,i43,h⟩
    · have h2 := h1.step hp43 (by decide) h (m:=1893) (by decide) (by decide)
      have hp631 := d.member h2 pr631 (by decide)
      rcases d.row hp631 with ⟨e631,i631,h⟩ | ⟨e631,i631,h⟩
      · have h3 := h2.step hp631 (by decide) h (m:=398793) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp631 (by decide) h (m:=158783820305) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp43 (by decide) h (m:=3500201) (by decide) (by decide)
      have hp3500201 := d.member h2 pr3500201 (by decide)
      rcases d.row hp3500201 with ⟨e3500201,i3500201,h⟩ | ⟨e3500201,i3500201,h⟩
      · have h3 := h2.step hp3500201 (by decide) h (m:=0xb2480f9283b) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp3500201 (by decide) h (m:=0x7c28479d658f1a174a3715) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
  · have h1 := h0.step hp79 (by decide) h (m:=39449441) (by decide) (by decide)
    have hp39449441 := d.member h1 pr39449441 (by decide)
    rcases d.row hp39449441 with ⟨e39449441,i39449441,h⟩ | ⟨e39449441,i39449441,h⟩
    · have h2 := h1.step hp39449441 (by decide) h (m:=0x58768a72d3e23) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
    · have h2 := h1.step hp39449441 (by decide) h (m:=0x1e91b605de407ecf89c244e9c5) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p83_13 (d : Small s 13 G) (hp83 : 83 ∈ s.primeFactors) : Allowed s 13 83 := by
  have h0 := start s 13
  rcases d.row hp83 with ⟨e83,i83,h⟩ | ⟨e83,i83,h⟩
  · have h1 := h0.step hp83 (by decide) h (m:=6973) (by decide) (by decide)
    have hp367 := d.member h1 pr367 (by decide)
    rcases d.row hp367 with ⟨e367,i367,h⟩ | ⟨e367,i367,h⟩
    · have h2 := h1.step hp367 (by decide) h (m:=10389) (by decide) (by decide)
      have hp3463 := d.member h2 pr3463 (by decide)
      rcases d.row hp3463 with ⟨e3463,i3463,h⟩ | ⟨e3463,i3463,h⟩
      · have h3 := h2.step hp3463 (by decide) h (m:=11995833) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp3463 (by decide) h (m:=0x82d6a827eff1) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp367 (by decide) h (m:=18190692641) (by decide) (by decide)
      have hp5885051 := d.member h2 pr5885051 (by decide)
      rcases d.row hp5885051 with ⟨e5885051,i5885051,h⟩ | ⟨e5885051,i5885051,h⟩
      · have h3 := h2.step hp5885051 (by decide) h (m:=2664140858281) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp5885051 (by decide) h (m:=0x3e03470cbcac02563655109) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
  · have h1 := h0.step hp83 (by decide) h (m:=48037081) (by decide) (by decide)
    have hp48037081 := d.member h1 pr48037081 (by decide)
    rcases d.row hp48037081 with ⟨e48037081,i48037081,h⟩ | ⟨e48037081,i48037081,h⟩
    · have h2 := h1.step hp48037081 (by decide) h (m:=0x832b6f590eccb) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
    · have h2 := h1.step hp48037081 (by decide) h (m:=0x43357b3c4462c13ffef54e6cf5) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p83_61 (d : Small s 61 G) (hp83 : 83 ∈ s.primeFactors) : Allowed s 61 83 := by
  have h0 := start s 61
  rcases d.row hp83 with ⟨e83,i83,h⟩ | ⟨e83,i83,h⟩
  · have h1 := h0.step hp83 (by decide) h (m:=6973) (by decide) (by decide)
    have hp367 := d.member h1 pr367 (by decide)
    rcases d.row hp367 with ⟨e367,i367,h⟩ | ⟨e367,i367,h⟩
    · have h2 := h1.step hp367 (by decide) h (m:=135057) (by decide) (by decide)
      have hp3463 := d.member h2 pr3463 (by decide)
      rcases d.row hp3463 with ⟨e3463,i3463,h⟩ | ⟨e3463,i3463,h⟩
      · have h3 := h2.step hp3463 (by decide) h (m:=196653) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp3463 (by decide) h (m:=0x82d6a827eff1) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp367 (by decide) h (m:=18190692641) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
  · have h1 := h0.step hp83 (by decide) h (m:=48037081) (by decide) (by decide)
    have hp48037081 := d.member h1 pr48037081 (by decide)
    rcases d.row hp48037081 with ⟨e48037081,i48037081,h⟩ | ⟨e48037081,i48037081,h⟩
    · have h2 := h1.step hp48037081 (by decide) h (m:=0x832b6f590eccb) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
    · have h2 := h1.step hp48037081 (by decide) h (m:=0x43357b3c4462c13ffef54e6cf5) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p83_97 (d : Small s 97 G) (hp83 : 83 ∈ s.primeFactors) : Allowed s 97 83 := by
  have h0 := start s 97
  rcases d.row hp83 with ⟨e83,i83,h⟩ | ⟨e83,i83,h⟩
  · have h1 := h0.step hp83 (by decide) h (m:=6973) (by decide) (by decide)
    have hp367 := d.member h1 pr367 (by decide)
    rcases d.row hp367 with ⟨e367,i367,h⟩ | ⟨e367,i367,h⟩
    · have h2 := h1.step hp367 (by decide) h (m:=135057) (by decide) (by decide)
      have hp3463 := d.member h2 pr3463 (by decide)
      rcases d.row hp3463 with ⟨e3463,i3463,h⟩ | ⟨e3463,i3463,h⟩
      · have h3 := h2.step hp3463 (by decide) h (m:=11995833) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp3463 (by decide) h (m:=0x82d6a827eff1) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp367 (by decide) h (m:=18190692641) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
  · have h1 := h0.step hp83 (by decide) h (m:=48037081) (by decide) (by decide)
    have hp48037081 := d.member h1 pr48037081 (by decide)
    rcases d.row hp48037081 with ⟨e48037081,i48037081,h⟩ | ⟨e48037081,i48037081,h⟩
    · have h2 := h1.step hp48037081 (by decide) h (m:=0x832b6f590eccb) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
    · have h2 := h1.step hp48037081 (by decide) h (m:=0x43357b3c4462c13ffef54e6cf5) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p89_13 (d : Small s 13 G) (hp89 : 89 ∈ s.primeFactors) : Allowed s 13 89 := by
  have h0 := start s 13
  rcases d.row hp89 with ⟨e89,i89,h⟩ | ⟨e89,i89,h⟩
  · have h1 := h0.step hp89 (by decide) h (m:=8011) (by decide) (by decide)
    have hp8011 := d.member h1 pr8011 (by decide)
    rcases d.row hp8011 with ⟨e8011,i8011,h⟩ | ⟨e8011,i8011,h⟩
    · have h2 := h1.step hp8011 (by decide) h (m:=4937241) (by decide) (by decide)
      have hp1645747 := d.member h2 pr1645747 (by decide)
      rcases d.row hp1645747 with ⟨e1645747,i1645747,h⟩ | ⟨e1645747,i1645747,h⟩
      · have h3 := h2.step hp1645747 (by decide) h (m:=2708484833757) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp1645747 (by decide) h (m:=0x6116f28416cf76e3a9a19) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp8011 (by decide) h (m:=0xea24a11e8c469) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
  · have h1 := h0.step hp89 (by decide) h (m:=63455221) (by decide) (by decide)
    have hp701 := d.member h1 pr701 (by decide)
    rcases d.row hp701 with ⟨e701,i701,h⟩ | ⟨e701,i701,h⟩
    · have h2 := h1.step hp701 (by decide) h (m:=492103) (by decide) (by decide)
      have hp492103 := d.member h2 pr492103 (by decide)
      rcases d.row hp492103 with ⟨e492103,i492103,h⟩ | ⟨e492103,i492103,h⟩
      · have h3 := h2.step hp492103 (by decide) h (m:=242165854713) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp492103 (by decide) h (m:=0xc6b1b83a3430f924671) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp701 (by decide) h (m:=241819907005) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p89_61 (d : Small s 61 G) (hp89 : 89 ∈ s.primeFactors) : Allowed s 61 89 := by
  have h0 := start s 61
  rcases d.row hp89 with ⟨e89,i89,h⟩ | ⟨e89,i89,h⟩
  · have h1 := h0.step hp89 (by decide) h (m:=8011) (by decide) (by decide)
    have hp8011 := d.member h1 pr8011 (by decide)
    rcases d.row hp8011 with ⟨e8011,i8011,h⟩ | ⟨e8011,i8011,h⟩
    · have h2 := h1.step hp8011 (by decide) h (m:=64184133) (by decide) (by decide)
      have hp1645747 := d.member h2 pr1645747 (by decide)
      rcases d.row hp1645747 with ⟨e1645747,i1645747,h⟩ | ⟨e1645747,i1645747,h⟩
      · have h3 := h2.step hp1645747 (by decide) h (m:=2708484833757) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp1645747 (by decide) h (m:=0x6116f28416cf76e3a9a19) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp8011 (by decide) h (m:=67526044027805) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
  · have h1 := h0.step hp89 (by decide) h (m:=63455221) (by decide) (by decide)
    have hp701 := d.member h1 pr701 (by decide)
    rcases d.row hp701 with ⟨e701,i701,h⟩ | ⟨e701,i701,h⟩
    · have h2 := h1.step hp701 (by decide) h (m:=492103) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
    · have h2 := h1.step hp701 (by decide) h (m:=241819907005) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p89_97 (d : Small s 97 G) (hp89 : 89 ∈ s.primeFactors) : Allowed s 97 89 := by
  have h0 := start s 97
  rcases d.row hp89 with ⟨e89,i89,h⟩ | ⟨e89,i89,h⟩
  · have h1 := h0.step hp89 (by decide) h (m:=8011) (by decide) (by decide)
    have hp8011 := d.member h1 pr8011 (by decide)
    rcases d.row hp8011 with ⟨e8011,i8011,h⟩ | ⟨e8011,i8011,h⟩
    · have h2 := h1.step hp8011 (by decide) h (m:=64184133) (by decide) (by decide)
      have hp1645747 := d.member h2 pr1645747 (by decide)
      rcases d.row hp1645747 with ⟨e1645747,i1645747,h⟩ | ⟨e1645747,i1645747,h⟩
      · have h3 := h2.step hp1645747 (by decide) h (m:=2708484833757) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
      · have h3 := h2.step hp1645747 (by decide) h (m:=0x6116f28416cf76e3a9a19) (by decide) (by decide)
        exact (d.fail h3 le_rfl (by decide)).elim
    · have h2 := h1.step hp8011 (by decide) h (m:=0xea24a11e8c469) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
  · have h1 := h0.step hp89 (by decide) h (m:=63455221) (by decide) (by decide)
    have hp701 := d.member h1 pr701 (by decide)
    rcases d.row hp701 with ⟨e701,i701,h⟩ | ⟨e701,i701,h⟩
    · have h2 := h1.step hp701 (by decide) h (m:=492103) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim
    · have h2 := h1.step hp701 (by decide) h (m:=241819907005) (by decide) (by decide)
      exact (d.fail h2 le_rfl (by decide)).elim


end Supply

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux.Empty.Grid.Rect
open PairBudget Packed Interpolation

variable {u : Exp} {l : List Test}

def idx (s : List ℕ) : List Index :=
  s.map fun t => ⟨t % 64,t / 64 % 32,t / 2048⟩

def poly (s : List ℕ) : List Term :=
  s.map fun t => ⟨t % 64,t / 64 % 32,t / 2048 % 8,
    if t / 16384 % 2 = 0 then (t / 32768 : ℕ) else -((t / 32768 : ℕ) : ℤ)⟩

def keep : List Exp → List ℕ → List Exp
  | [],_ => []
  | a::as,[] => a::as
  | a::as,n::ns => if n = 0 then a::keep as ns else keep as ns

def swap (b : Bool) (x y : Exp) : Row := if b then (x,y) else (y,x)

def check (l : List Test) (b : Bool) (ks : List Exp) : List Exp → List ℕ → Bool
  | [],_ => true
  | _::_,[] => true
  | a::as,n::ns =>
    (n == 0 || (decide ((n-1) % 32 < ks.length) &&
      conflict (rev (swap b a (lookup nil.a ks ((n-1) % 32)))::l) ((n-1)/32))) &&
      check l b ks as ns

lemma lookup_mem {w : Type} (x : w) (xs : List w) (j : ℕ) (hj : j < xs.length) :
    lookup x xs j ∈ xs := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
    cases j with
    | zero => exact List.mem_cons_self
    | succ j => exact List.mem_cons_of_mem _ (ih j (Nat.lt_of_succ_lt_succ hj))

lemma checked (hu : ∀ t, 0 < val u t) (h : Terms u l) (b : Bool)
    (ks xs : List Exp) (ns : List ℕ) (hk : ∀ x ∈ keep xs ns, x ∈ ks)
    (hc : check l b ks xs ns = true) {x : Exp} (hx : x ∈ xs) :
    ∃ y ∈ ks, cmp u (swap b x y).1 (swap b x y).2 := by
  induction xs generalizing ns with
  | nil => simp at hx
  | cons a xs ih =>
    cases ns with
    | nil =>
      refine ⟨x,hk x hx,?_⟩
      cases b <;> exact le_rfl
    | cons n ns =>
      obtain ⟨hn,hc⟩ := (Bool.and_eq_true _ _).mp hc
      rcases List.mem_cons.mp hx with rfl|hx
      · rcases (Bool.or_eq_true _ _).mp hn with hn|hn
        · have he : n=0 := by simpa using hn
          refine ⟨x,hk x (by simp [keep,he]),?_⟩
          cases b <;> exact le_rfl
        obtain ⟨hs,ht⟩ := (Bool.and_eq_true _ _).mp hn
        refine ⟨_,lookup_mem nil.a ks _ (of_decide_eq_true hs),?_⟩
        by_contra ht'
        exact conflict_ok hu (h.prepend (negative ht')) _ ht
      refine ih ns (fun z hz => hk z ?_) hc hx
      rw [keep]
      split
      · exact List.mem_cons_of_mem _ hz
      · exact hz

inductive Block
  | fixed (g : List Row)
  | rect (a b : List Exp)

def box (a b : List Exp) : List Row := a.flatMap fun x => b.map fun y => (x,y)

def Block.list : Block → List Row
  | .fixed g => g
  | .rect a b => box a b

def grid (O U : List Index) (k s : ℕ) : Block :=
  .rect (O.map fun o => ⟨0,0,o.u,o.v,o.h,0,0,0⟩)
    (U.map fun t => ⟨t.u,t.v,0,0,0,k-t.h,t.h,s⟩)

def valid (l : List Test) (p q r : List ℕ) : Block → Bool
  | .fixed g => casesOk l g r
  | .rect a b =>
    check l false (keep a p) a p && check l true (keep b q) b q &&
      casesOk l (box (keep a p) (keep b q)) r

lemma impossible (hu : ∀ t, 0 < val u t) (h : Terms u l) (g : Block)
    (hg : HoldsGroup u g.list) (p q r : List ℕ) (ht : valid l p q r g = true) : False := by
  obtain ⟨t,hm,hc⟩ := hg
  cases g with
  | fixed g => exact cases_sound hu h _ _ ht t hm hc
  | rect a b =>
    obtain ⟨x,hx,h'⟩ := List.mem_flatMap.mp hm
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h'
    simp only [valid,Bool.and_eq_true] at ht
    obtain ⟨x',hx',hs⟩ := checked hu h false _ _ _ (fun _ h => h) ht.1.1 hx
    obtain ⟨y',hy',hv⟩ := checked hu h true _ _ _ (fun _ h => h) ht.1.2 hy
    exact cases_sound hu h _ _ ht.2 (x',y')
      (List.mem_flatMap.mpr ⟨x',hx',List.mem_map.mpr ⟨y',hy',rfl⟩⟩)
      (le_trans hs (le_trans hc hv))

def Ready (u : Exp) (gs : List Block) := ∀ g ∈ gs, HoldsGroup u g.list

lemma cons {g : Block} {gs : List Block}
    (h : options u g.list) (hl : Ready u gs) : Ready u (g::gs) := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl|hw
  · exact from_options _ h
  exact hl _ hw

inductive Tree
  | done (g : ℕ) (p q r : List ℕ)
  | fork (g j : ℕ) (left right : Tree)

def atRow (gs : List Block) (g j : ℕ) :=
  lookup zeroRow (lookup (.fixed [zeroRow]) gs g).list j

def run (gs : List Block) (l : List Test) : Tree → Bool
  | .done g p q r => valid l p q r (lookup (.fixed [zeroRow]) gs g)
  | .fork g j a b =>
    let t := atRow gs g j
    run gs (weak t::l) a && run gs (rev t::l) b

lemma sound (hu : ∀ t, 0 < val u t) {gs : List Block} (hg : Ready u gs)
    (h : Terms u l) (t : Tree) (ht : run gs l t=true) : False := by
  induction t generalizing l with
  | done g p q r =>
    refine impossible hu h (lookup (.fixed [zeroRow]) gs g) ?_ p q r ht
    rcases pick (z:=Block.fixed [zeroRow]) gs g with hx|hx
    · exact hg _ hx
    rw [hx]
    exact ⟨zeroRow,List.mem_cons_self,le_rfl⟩
  | fork g j a b ih iv =>
    let t := atRow gs g j
    rw [run,Bool.and_eq_true] at ht
    by_cases hc : cmp u t.1 t.2
    · exact ih (h.prepend (positive hc)) ht.1
    exact iv (h.prepend (negative hc)) ht.2

lemma close {gs : List Block} {r : Row}
    (hu : ∀ t, 0 < val u t) (hg : Ready u gs) (hx : Terms u l)
    (p : Tree) (hc : run gs (rev r::l) p = true) : cmp u r.1 r.2 := by
  by_contra h
  exact sound hu hg (hx.prepend (negative h)) p hc

structure Branch where
  gs : List Block
  tests : List Test
  plan : Tree

namespace Branch

def ok (b : Branch) := run b.gs b.tests b.plan

def step (b : Branch) (side : Bool) : Branch :=
  match b.plan with
  | .done _ _ _ _ => b
  | .fork g j a t =>
    let x := atRow b.gs g j
    if side then ⟨b.gs,rev x::b.tests,t⟩ else ⟨b.gs,weak x::b.tests,a⟩

def part (b : Branch) : List Bool → Branch
  | [] => b
  | i::l => (part b l).step i

theorem join {b : Branch} (h : (b.step false).ok = true)
    (k : (b.step true).ok = true) : b.ok = true := by
  rcases b with ⟨gs,l,p⟩
  cases p with
  | done => exact h
  | fork g j a t =>
    change run gs l (.fork g j a t) = true
    rw [run]
    exact (Bool.and_eq_true _ _).mpr ⟨h,k⟩

theorem merge {b : Branch} {l : List Bool}
    (h : (b.part (false::l)).ok = true) (k : (b.part (true::l)).ok = true) :
    (b.part l).ok = true :=
  join (b:=b.part l) h k

end Branch
end RedBOneOutsideHighValuationAux.Empty.Grid.Rect

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Empty.Coupled

variable {a q s G p r X Y g h i L U M T k n : ℕ}

structure Supply (a q s G p r X Y g h i L U M T : ℕ) : Prop where
  d : Coupled a q s G p r X Y g h
  pq : q.Prime
  hl : 1 < L
  hlq : ¬ q ∣ L
  hs : s ∣ G*(U*M*T)
  ht : T ∣ q^i+L
  hw : weight q s ≤ q^i

def Low (X g G I L k : ℕ) : Prop :=
  X^(k+1) ≤ I ∨ X ≤ 2*G^2 ∨ X ≤ 2^(3*k+6)*L^2*g^(2*k-1)

def High (Y h G I L k : ℕ) : Prop :=
  Y^(k+1) ≤ I ∨ Y ≤ 2*G^4 ∨ Y ≤ 2^25*k^12*L^4*h^(4*k-1)

private lemma strip {A B : ℕ} (pp : p.Prime) (hd : p^(n+1) ∣ A*B)
    (hn : ¬ p^2 ∣ B) : p^n ∣ A := by
  by_cases he : p ∣ B
  · obtain ⟨v,rfl⟩ := he
    have hv : ¬ p ∣ v := fun h => hn (by rw [sq];exact mul_dvd_mul (dvd_refl _) h)
    rw [pow_succ',mul_left_comm] at hd
    exact ((pp.coprime_iff_not_dvd.mpr hv).pow_left _).dvd_of_dvd_mul_right
      ((Nat.dvd_of_mul_dvd_mul_left pp.pos) hd)
  exact ((pp.coprime_iff_not_dvd.mpr he).pow_left _).dvd_of_dvd_mul_right
    ((pow_dvd_pow p (Nat.le_succ n)).trans hd)

private lemma index {j : ℕ} (pq : q.Prime) (hi : q^j ≤ q^i)
    (hk : q^i < (q^j)^(k+1)) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ k ∧ (q^j)^n ≤ q^i ∧ q^i ≤ (q^j)^(n+1) ∧
      ∃ K : ℕ, K ∣ q^j ∧ q^i=(q^j)^n*K := by
  have hi' := (Nat.pow_le_pow_iff_right pq.one_lt).mp hi
  rw [← pow_mul] at hk
  have hk' := (Nat.pow_lt_pow_iff_right pq.one_lt).mp hk
  have hj : 0 < j := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at hk';omega)
  let n := i / j
  have hn : 1 ≤ n := (Nat.le_div_iff_mul_le hj).mpr (by simpa using hi')
  have hn' : n ≤ k := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hj).mpr (by
    rw [mul_comm];exact hk'))
  have he : j*n ≤ i := Nat.mul_div_le _ _
  have he' : i < j*(n+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hj).mp (Nat.lt_succ_self n)
  refine ⟨n,hn,hn',?_,?_,q^(i-j*n),pow_dvd_pow q ?_,?_⟩
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right pq.pos he
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right pq.pos he'.le
  · rw [mul_add,mul_one] at he'
    omega
  rw [← pow_mul,← pow_add,Nat.add_sub_of_le he]

private lemma square_cost (d : Cell a q s 2 p X g) (pq : q.Prime)
    (pp : p.Prime) (hx : ∃ j : ℕ, X=q^j) (hs : sig (p^2)=X*g)
    (hi : X ≤ q^i) (hk : q^i < X^(k+1)) (hl : 0<L) (hd : p^2 ∣ q^i+L) :
    X ≤ 2^(3*k+6)*L^2*g^(2*k-1) := by
  obtain ⟨j,rfl⟩ := hx
  obtain ⟨n,hn,hn',_,_,K,hK,he⟩ := index pq hi hk
  have h1 : 1≤k := hn.trans hn'
  have hg := d.hg
  by_cases hp : 11 ≤ p
  · have hrow : row p=q^j*g := by
      rw [← hs,sig_pp pp]
      simp [Finset.sum_range_succ,row]
      ring
    rw [he] at hd
    have h := Grid.shift_square hp hl hrow hK hd
    have hkp : 0<K := Nat.pos_of_ne_zero (by
      intro hz;rw [hz,mul_zero] at he;exact (pow_pos pq.pos i).ne' he)
    apply Nat.le_of_mul_le_mul_right _ hg
    calc
      _ ≤ 2*p^2 := d.val_le (by decide)
      _ ≤ 2*(K*p^2) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hkp)
      _ ≤ 2*(2^(3*n+5)*(L*g^n)^2) := Nat.mul_le_mul_left _ h
      _ ≤ 2*(2^(3*k+5)*(L*g^k)^2) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
          (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hg hn')) _))
      _ = _ := by
        rw [mul_pow L,←pow_mul g,mul_comm k 2,←mul_assoc,←pow_succ',
          mul_assoc _ (g^(2*k-1)) g,←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ 2*k)]
        ring
  have hz := (Nat.le_mul_of_pos_right _ hg).trans (d.val_le (by decide))
  have hp' := Nat.pow_le_pow_left (show p ≤ 10 by omega) 2
  calc
    _ ≤ 2^9 := by omega
    _ ≤ 2^(3*k+6) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := (Nat.le_mul_of_pos_right _ (pow_pos hl 2)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hg _))

private lemma fourth_cost (d : Cell a q s 4 r Y h) (pq : q.Prime) (pr : r.Prime)
    (hy : ∃ j : ℕ, Y=q^j) (hs : sig (r^4)=Y*h)
    (hi : Y ≤ q^i) (hk : q^i < Y^(k+1)) (hl : 1<L) (hlq : ¬ q ∣ L)
    (hd : r^2 ∣ q^i+L) : Y ≤ 2^25*k^12*L^4*h^(4*k-1) := by
  obtain ⟨j,rfl⟩ := hy
  obtain ⟨n,hn,hn',hu,hv,_⟩ := index pq hi hk
  have hh := d.hg
  have he : q^j*h=r^4+r^3+r^2+r+1 := by
    rw [← hs,sig_pp pr]
    simp [Finset.sum_range_succ]
    ring
  have h0 := row_remainder pr.two_le hn hl hh he pq hlq
    ⟨_,rfl⟩ ⟨_,rfl⟩ hu hv hd
  have h1 : r ≤ 64*k^3*h^k*L := h0.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn' _)) (Nat.pow_le_pow_right hh hn')))
  apply Nat.le_of_mul_le_mul_right _ hh
  calc
    _ ≤ 2*r^4 := d.val_le (by decide)
    _ ≤ 2*(64*k^3*h^k*L)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
    _ = _ := by
      rw [mul_assoc _ (h^(4*k-1)) h,←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ 4*k),
        mul_comm 4 k,pow_mul h]
      ring

namespace Supply
variable (v : Supply a q s G p r X Y g h i L U M T)
include v

lemma first (k : ℕ) :
    Low X g G (q^i) L k ∨ p.Prime ∧ s.factorization p=2 ∧ p ∣ U*M := by
  have d := v.d.left
  by_cases hu : X^(k+1) ≤ q^i
  · exact .inl (.inl hu)
  rcases d.src with ⟨_,hx,_⟩|⟨pp,_,_,hp,he,hs⟩
  · rw [hx,one_pow] at hu
    exact (hu (pow_pos v.pq.pos i)).elim
  by_cases hg : p ∣ G
  · have hG : 0<G := (Nat.mul_pos d.hg v.d.right.hg).trans_le v.d.budget
    exact .inl (.inr (.inl ((Nat.le_mul_of_pos_right _ d.hg).trans
      ((d.val_le (by decide)).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.le_of_dvd hG hg) _))))))
  by_cases ht : p^2 ∣ T
  · have hi := (Nat.le_mul_of_pos_right X v.d.right.hx).trans (v.d.cap.trans v.hw)
    exact .inl (.inr (.inr (square_cost d v.pq pp he hs hi (lt_of_not_ge hu)
      (Nat.zero_lt_of_lt v.hl) (ht.trans v.ht))))
  have hd : p^2 ∣ U*M*T := ((pp.coprime_iff_not_dvd.mpr hg).pow_left 2).dvd_of_dvd_mul_left
    (d.dvd.trans v.hs)
  have hw := strip (A:=U*M) (B:=T) (n:=1) pp hd ht
  rw [pow_one] at hw
  exact .inr ⟨pp,hp,hw⟩

lemma second (k : ℕ) :
    High Y h G (q^i) L k ∨ r.Prime ∧ s.factorization r=4 ∧ r^3 ∣ U*M := by
  have d := v.d.right
  by_cases hu : Y^(k+1) ≤ q^i
  · exact .inl (.inl hu)
  rcases d.src with ⟨_,hx,_⟩|⟨pr,_,_,hr,he,hs⟩
  · rw [hx,one_pow] at hu
    exact (hu (pow_pos v.pq.pos i)).elim
  by_cases hh : r ∣ G
  · have hG : 0<G := (Nat.mul_pos v.d.left.hg d.hg).trans_le v.d.budget
    exact .inl (.inr (.inl ((Nat.le_mul_of_pos_right _ d.hg).trans
      ((d.val_le (by decide)).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.le_of_dvd hG hh) _))))))
  by_cases ht : r^2 ∣ T
  · have hi := (Nat.le_mul_of_pos_left Y v.d.left.hx).trans (v.d.cap.trans v.hw)
    exact .inl (.inr (.inr (fourth_cost d v.pq pr he hs hi (lt_of_not_ge hu)
      v.hl v.hlq (ht.trans v.ht))))
  have hd : r^4 ∣ U*M*T := ((pr.coprime_iff_not_dvd.mpr hh).pow_left 4).dvd_of_dvd_mul_left
    (d.dvd.trans v.hs)
  exact .inr ⟨pr,hr,strip (A:=U*M) (B:=T) (n:=3) pr hd ht⟩

lemma square (hu : 0<U) (hm : 0<M) (k : ℕ) :
    Low X g G (q^i) L k ∨ X ≤ 2*U^2 ∨ X ≤ 2*M^2 := by
  rcases v.first k with h|⟨pp,_,hp⟩
  · exact .inl h
  have hs := (Nat.le_mul_of_pos_right _ v.d.left.hg).trans (v.d.left.val_le (by decide))
  right
  exact (pp.dvd_mul.mp hp).imp
    (fun h => hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_dvd hu h) _)))
    (fun h => hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_dvd hm h) _)))

lemma fourth (hu : 0<U) (hm : 0<M) (k : ℕ) :
    High Y h G (q^i) L k ∨ Y^3 ≤ 8*(U*M)^4 := by
  rcases v.second k with h|⟨_,_,hr⟩
  · exact .inl h
  have hs := (Nat.le_mul_of_pos_right _ v.d.right.hg).trans (v.d.right.val_le (by decide))
  right
  calc
    _ ≤ (2*r^4)^3 := Nat.pow_le_pow_left hs _
    _ = 8*(r^3)^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.mul_pos hu hm) hr) _)

lemma both (hu : 0<U) (hm : 0<M) (k n : ℕ) :
    Low X g G (q^i) L k ∨ High Y h G (q^i) L n ∨ X^2*Y^3 ≤ 32*(U*M)^4 := by
  rcases v.first k with h|⟨pp,hp,hu'⟩
  · exact .inl h
  rcases v.second n with h|⟨pr,hr,hm'⟩
  · exact .inr (.inl h)
  have he : p ≠ r := by intro h;rw [h] at hp;omega
  have hpr := (((Nat.coprime_primes pp pr).mpr he).pow_right 3).mul_dvd_of_dvd_of_dvd hu' hm'
  have hs := (Nat.le_mul_of_pos_right _ v.d.left.hg).trans (v.d.left.val_le (by decide))
  have ht := (Nat.le_mul_of_pos_right _ v.d.right.hg).trans (v.d.right.val_le (by decide))
  right;right
  calc
    _ ≤ (2*p^2)^2*(2*r^4)^3 := Nat.mul_le_mul (Nat.pow_le_pow_left hs _) (Nat.pow_le_pow_left ht _)
    _ = 32*(p*r^3)^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.mul_pos hu hm) hpr) _)

end Supply
end Empty.Coupled

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux.Empty.Grid.Packed

structure Branch where
  gs : List (List Row)
  tests : List Test
  plan : Plan

namespace Branch

def ok (b : Branch) := run b.gs b.tests b.plan

def step (b : Branch) (side : Bool) : Branch :=
  match b.plan with
  | .done _ _ => b
  | .fork g j a t =>
    let x := lookup zeroRow (lookup [zeroRow] b.gs g) j
    if side then ⟨b.gs,rev x::b.tests,t⟩ else ⟨b.gs,weak x::b.tests,a⟩

def part (b : Branch) : List Bool → Branch
  | [] => b
  | i::l => (part b l).step i

theorem join {b : Branch} (h : (b.step false).ok = true)
    (k : (b.step true).ok = true) : b.ok = true := by
  rcases b with ⟨gs,l,p⟩
  cases p with
  | done => exact h
  | fork g j a t =>
    change run gs l (.fork g j a t) = true
    rw [run]
    exact (Bool.and_eq_true _ _).mpr ⟨h,k⟩

theorem merge {b : Branch} {l : List Bool}
    (h : (b.part (false::l)).ok = true) (k : (b.part (true::l)).ok = true) :
    (b.part l).ok = true :=
  join (b:=b.part l) h k

end Branch
end RedBOneOutsideHighValuationAux.Empty.Grid.Packed
