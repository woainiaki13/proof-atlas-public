import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Base
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELGrid0
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELGrid1
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELGrid2
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELJoin
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreEmptyFourB
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreGridUp01
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CorePadOuter7
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreWheelBulk
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Tiers

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace SmallRows.Dual

variable {P N W y h g p a q i t : ℕ} {d z u : ℤ}

lemma produce (hpa : p<a) (hP : 0<P) (hN : N ∣ P)
    (hA : P*N ∣ row a) (hB : row p=P*g)
    (hr : (P ∣ a-p) ∨ (P ∣ p+a+1)) :
    ∃ y : ℕ, ∃ z : ℤ, 0<y ∧ P*y ≤ 2*a ∧ z^2+3=4*(P:ℤ)*g ∧
      z.natAbs=2*p+1 ∧ (N:ℤ) ∣ g+(y:ℤ)*z := by
  obtain ⟨m,hm⟩ := hA
  have hp' : (P:ℤ) ≠ 0 := by exact_mod_cast hP.ne'
  have hn : (N:ℤ) ∣ P := by exact_mod_cast hN
  have hv : (a:ℤ)^2+a+1=P*N*m := by unfold row at hm;exact_mod_cast hm
  have hw : (p:ℤ)^2+p+1=P*g := by unfold row at hB;exact_mod_cast hB
  rcases hr with ⟨y,hy⟩|⟨y,hy⟩
  · have he : (a:ℤ)=p+P*y := by exact_mod_cast (show a=p+P*y by omega)
    have h1 : g+(y:ℤ)*(2*p+1) = N*m-P*y^2 := by
      apply mul_left_cancel₀ hp'
      rw [he] at hv
      linear_combination hv-hw
    refine ⟨y,2*p+1,?_,by omega,?_,?_,?_⟩
    · by_contra! h0
      rw [show y=0 by omega,mul_zero] at hy
      omega
    · linear_combination 4*hw
    · exact_mod_cast Int.natAbs_natCast (2*p+1)
    rw [h1]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left hn _)
  have he : (p:ℤ)+a+1=P*y := by exact_mod_cast hy
  have h1 : g+(y:ℤ)*(-(2*p+1)) = N*m-P*y^2 := by
    apply mul_left_cancel₀ hp'
    rw [show (a:ℤ)=P*y-p-1 by linarith only [he]] at hv
    linear_combination hv-hw
  refine ⟨y,-(2*p+1),?_,by omega,?_,?_,?_⟩
  · by_contra! h0
    rw [show y=0 by omega,mul_zero] at hy
    omega
  · linear_combination 4*hw
  · rw [Int.natAbs_neg]
    exact_mod_cast Int.natAbs_natCast (2*p+1)
  rw [h1]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left hn _)

set_option maxHeartbeats 1800000 in
lemma restrict (hp : p.Prime) (op : Odd p) (oa : Odd a) (hpa : p<a)
    (pq : q.Prime) (hq : 7 ≤ q) (hr : row p=q^i*g) (h' : q^t ∣ row a) (hg : 0<g) :
    (q^t)^10 ≤ 2^56*a^11*g^14 ∨ q^t ≤ 2^12*a*g^4 ∨
      (q^i)^2 ≤ 8*a ∨ q^i ≤ 2^12*g^3 := by
  have hi : q^i ∣ row p := ⟨_,hr⟩
  have ha := lt_trans hp.pos hpa
  have hP := pow_pos pq.pos i
  have hc (h : q^t ≤ 8*a) : q^t ≤ 2^12*a*g^4 :=
    h.trans ((Nat.mul_le_mul_right a (by decide : 8 ≤ 2^12)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hg _)))
  rcases le_total t i with ht|ht
  · have h := common_row_sum hpa pq hq ((pow_dvd_pow q ht).trans hi) h'
    exact .inr (.inl (hc (by omega)))
  have hpg : p^2 ≤ q^i*g := by rw [← hr];unfold row;omega
  have hcub := cubic_small op oa hp.two_le hpa pq hq hi h' ht
  rcases le_total t (i*2) with ht2|ht2
  case inr =>
    have le : (q^i)^2 ≤ q^t := by rw [← pow_mul]; exact Nat.pow_le_pow_right pq.pos ht2
    have alt : (q^i)^2 ≤ 8*a ∨ (q^i)^2 ≤ 32*p^3 :=
      hcub.elim (fun h => h.imp le.trans le.trans) id
    rcases alt with hl|hl
    · exact .inr (.inr (.inl hl))
    refine .inr (.inr (.inr ?_))
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hP 3)
    linarith only [Nat.pow_le_pow_left hl 2,Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left hpg 3),
      Nat.zero_le ((q^i)^3*g^3)]
  have le : q^t ≤ (q^i)^2 := by rw [← pow_mul]; exact Nat.pow_le_pow_right pq.pos ht2
  have alt : q^t ≤ 8*a ∨ q^t ≤ 32*p^3 :=
    hcub.elim id (fun h => h.imp le.trans le.trans)
  rcases alt with h|h
  · exact .inr (.inl (hc h))
  let N := q^(t-i)
  have hn : 0<N := pow_pos pq.pos _
  have hN : N ∣ q^i := pow_dvd_pow _ (by omega)
  have het : q^t=q^i*N := by unfold N;rw [← pow_add,Nat.add_sub_of_le ht]
  have hr' := pair_cross_roots pq hq hpa hi ((pow_dvd_pow q ht).trans h')
  rw [het] at h h' ⊢
  obtain ⟨y,z,hy0,hya,hz,hs,hres⟩ := produce hpa hP hN h' hr hr'
  have hny : N ≤ 32*p*g := by
    apply Nat.le_of_mul_le_mul_left _ hP
    linarith only [h,Nat.mul_le_mul_left p hpg]
  rcases le_total g y with hy|hy
  case inr =>
    obtain ⟨h0,_,hh,he,_,_⟩ := residue hN hz hres hg
    have hng : N ≤ 4*g^2 := by linarith only [Nat.le_mul_of_pos_right N hh,he,Nat.pow_le_pow_left hy 2]
    have hp' := (Nat.le_mul_of_pos_right _ hy0).trans hya
    refine .inr (.inl ?_)
    linarith only [Nat.mul_le_mul hp' hng,Nat.mul_le_mul_left a (Nat.pow_le_pow_right hg (show 2 ≤ 4 by decide)),
      Nat.zero_le (a*g^4)]
  rcases le_total y (p*g) with hy'|hy'
  case inr =>
    have hp' : p^3 ≤ 2*a := by
      linarith only [Nat.mul_le_mul_left p hpg,Nat.mul_le_mul_left (q^i) hy',hya]
    refine .inr (.inl ?_)
    linarith only [h,hp',Nat.le_mul_of_pos_right a (pow_pos hg 4),Nat.zero_le a]
  have hcmp : q^i ∣ N^2 ∨ N^2 ∣ q^i := by
    unfold N
    rw [← pow_mul]
    exact (le_total _ _).imp (pow_dvd_pow q) (pow_dvd_pow q)
  have hcmp' (v : ℕ) (he : q^i=N^2*v) : N ∣ v ∨ v ∣ N := by
    have hle : (t-i)*2 ≤ i := by
      apply (Nat.pow_le_pow_iff_right pq.one_lt).mp
      rw [pow_mul]
      exact Nat.le_of_dvd hP ⟨v,he⟩
    have hv : v=q^(i-(t-i)*2) := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hn 2)
      rw [← he]
      unfold N
      rw [← pow_mul,← pow_add,Nat.add_sub_of_le hle]
    rw [hv]
    exact (le_total _ _).imp (pow_dvd_pow q) (pow_dvd_pow q)
  exact (lifted hp.pos ha hg hP hn hN hy hy' hya hpg hny hz hs hres hcmp hcmp').imp_right Or.inl

end SmallRows.Dual

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux PairBudget

namespace Empty.Coupled
open Outside

variable {a b c q e s G p r X Y g h i L U M T k n z α β j K : ℕ} {u v : Exp}

structure Inputs (a b q s α β i T L G j z U M p r X Y g h : ℕ) : Prop where
  d : Budget a b q s α β i L G j
  pay : Supply a q s G p r X Y g h i L U M T
  hu : 0<U
  hm : 0<M
  ht : 0<T
  hU : q^α*U ≤ a^2*2
  hM : a^z*(q^β)*M ≤ b^2*2

def extra (q G Y h X g U M : ℕ) : Exp := ⟨q,G,Y,h,X,g,U,M⟩

private lemma joined {A B : List Gate} (h : passed u v A) : passed u v (A++B) := by
  obtain ⟨t,ht,hd⟩ := h
  exact ⟨t,List.mem_append.mpr (.inl ht),hd⟩

private lemma lastTwo {A : List Gate} {m n : Gate}
    (h : Valid u v m.row ∨ Valid u v n.row) : passed u v (A++[m,n]) := by
  rcases h with h|h
  · exact ⟨m,List.mem_append.mpr (.inr (by simp)),h⟩
  exact ⟨n,List.mem_append.mpr (.inr (by simp)),h⟩

private lemma root {B t : ℕ} (d : Cell a q s 2 p X g)
    (ha : 0 < a) (hb : a ≤ B) (pb : B.Prime) (ob : Odd B)
    (pq : q.Prime) (hq : 7 ≤ q) (hB : q^t ∣ row B) :
    ((q^t)^10 ≤ 2^56*B^11*g^14 ∨ q^t ≤ 2^12*B*g^4 ∨ X^2 ≤ 8*B ∨ X ≤ 2^12*g^3) ∧
    ((q^t)^5 ≤ 2^125*B^6*g^15 ∨ X^19 ≤ 2^408*B^2*g^114) := by
  have hg := d.hg
  have hb0 := ha.trans_le hb
  rcases d.witness with h|⟨r,k,pr,hr,hra,he,hs,_⟩
  · rw [h,one_pow,one_pow]
    exact ⟨.inr (.inr (.inl (Nat.one_le_iff_ne_zero.mpr (by positivity)))),
      .inr (Nat.one_le_iff_ne_zero.mpr (by positivity))⟩
  rw [he] at hs ⊢
  have hv : row r=q^k*g := by
    rw [← hs,sig_pp pr]
    simp [Finset.sum_range_succ,row]
    ring
  exact ⟨SmallRows.Dual.restrict pr hr ob (hra.trans_le hb) pq hq hv hB hg,
    SmallRows.outer_square_refined pr hr pb ob (hra.trans_le hb) pq hq hs hB⟩

lemma divide_three (pr : r.Prime) (hu : 0<U) (hm : 0<M)
    (hd : r^3 ∣ U*M) (hn : n ≤ 2) : r^(n+1) ≤ U ∨ r^(3-n) ≤ M := by
  have he := (pr.pow_dvd_iff_le_factorization (Nat.mul_pos hu hm).ne').mp hd
  rw [Nat.factorization_mul hu.ne' hm.ne',Finsupp.add_apply] at he
  rcases le_or_gt (n+1) (U.factorization r) with h|h
  · exact .inl (Nat.le_of_dvd hu ((pr.pow_dvd_iff_le_factorization hu.ne').mpr h))
  exact .inr (Nat.le_of_dvd hm ((pr.pow_dvd_iff_le_factorization hm.ne').mpr (by omega)))

lemma fourth_power {V m : ℕ} (hb : Y ≤ 2*r^4) (hd : r^m ≤ V) :
    Y^m ≤ 2^m*V^4 := by
  calc
    _ ≤ (2*r^4)^m := Nat.pow_le_pow_left hb _
    _ = 2^m*(r^m)^4 := by rw [mul_pow,←pow_mul,←pow_mul,mul_comm 4 m]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)

private lemma here {A : List Gate} {m : Gate} (h : Valid u v m.row) : passed u v (m::A) :=
  ⟨m,List.mem_cons_self,h⟩

private lemma there {A : List Gate} {m : Gate} (h : passed u v A) : passed u v (m::A) := by
  obtain ⟨t,ht,hd⟩ := h
  exact ⟨t,List.mem_cons_of_mem _ ht,hd⟩

namespace Inputs

variable (w : Inputs a b q s α β i T L G j z U M p r X Y g h)
include w

private lemma one_cap : Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) capL := by
  simpa only [Valid,capL,empty,val,Grid.params,extra,pow_zero,pow_one,one_mul,mul_one,
    mul_comm,mul_left_comm,mul_assoc] using w.pay.d.left.total (by decide) w.d.h.pa.pos

private lemma two_cap : Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) capR := by
  simpa only [Valid,capR,empty,val,Grid.params,extra,pow_zero,pow_one,one_mul,mul_one,
    mul_comm,mul_left_comm,mul_assoc] using w.pay.d.right.total (by decide) w.d.h.pa.pos

private lemma lim : Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) drow := by
  have hv := (lt_of_not_ge w.d.limit).le
  rw [mul_pow (q^3) G,← pow_mul q 3 7] at hv
  simpa only [Valid,drow,empty,val,Grid.params,extra,pow_zero,pow_one,one_mul,mul_one,
    show (3:ℕ)*7=21 by decide,mul_comm,mul_left_comm,mul_assoc] using hv

lemma floor : Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) g7 := by
  apply w.lim.plus
  simp only [Valid,baseG,empty,val,Grid.params,extra,pow_zero,one_mul,mul_one]
  exact le_trans (by decide : 2^57 ≤ 7^21) (Nat.pow_le_pow_left w.d.h.hq _)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
lemma central : Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) paid := by
  have hx : Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) center := by
    simp only [Valid,center,val,Grid.params,extra,pow_zero,one_mul,mul_one]
    have he := w.pay.d.cost
    rw [w.d.hI]
    have hh := Nat.mul_le_mul_right ((q^α)^15*(q^β)^15) he
    simp only [weight,mul_pow] at hh ⊢
    generalize (2:ℕ)^2464 = v at hh ⊢
    convert hh using 1 <;> ring
  have hb : Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) baseQ := by
    simp only [Valid,baseQ,empty,val,Grid.params,extra,pow_zero,one_mul,mul_one]
    exact le_trans (by decide +kernel : 2^912 ≤ 7^329) (Nat.pow_le_pow_left w.d.h.hq _)
  exact (hx.byNat 7).plus ((w.lim.byNat 240).plus (hb.byNat 15))

private lemma gl : Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) xpay := by
  simp only [Valid,xpay,empty,val,Grid.params,extra,pow_zero,pow_one,one_mul,mul_one]
  exact (Nat.le_mul_of_pos_right g w.pay.d.right.hg).trans w.pay.d.budget

lemma gr : Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) cofac := by
  simp only [Valid,cofac,empty,val,Grid.params,extra,pow_zero,pow_one,one_mul,mul_one]
  exact (Nat.le_mul_of_pos_left h w.pay.d.left.hg).trans w.pay.d.budget

private lemma roots (side : Bool) :
    (Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) (compareRow side 10 11 56 14) ∨ Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) (compareRow side 1 1 12 4) ∨
      Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) (compareX side 2 1 3 0) ∨ Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) (compareX side 1 0 12 3)) ∧
    (Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) (compareRow side 5 6 125 15) ∨ Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) (compareX side 19 2 408 114)) := by
  have d := w.d.h
  cases side
  · simpa only [Valid,compareRow,compareX,ev,empty,val,Grid.params,extra,pow_zero,pow_one,
      one_mul,mul_one,Bool.false_eq_true,ite_false,show (2:ℕ)^3=8 by decide,
      mul_comm,mul_left_comm,mul_assoc] using
      root w.pay.d.left d.pa.pos le_rfl d.pa d.oa d.pq d.hq d.hA
  simpa only [Valid,compareRow,compareX,ev,empty,val,Grid.params,extra,pow_zero,pow_one,
    one_mul,mul_one,ite_true,show (2:ℕ)^3=8 by decide,mul_comm,mul_left_comm,mul_assoc] using
    root w.pay.d.left d.pa.pos d.hab.le d.pb d.ob d.pq d.hq d.hB

lemma direct_ok {x y m n e : ℕ} (he : X^x*Y^y ≤ 2^e*(U^m*M^n)) :
    Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) (direct z x y m n e) := by
  have hd : Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) (domain x y m n e) := by
    simpa only [Valid,domain,empty,val,Grid.params,extra,pow_zero,pow_one,one_mul,mul_one,
      mul_comm,mul_left_comm,mul_assoc] using he
  have hu : Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) boundU := by
    simpa only [Valid,boundU,empty,val,Grid.params,extra,pow_zero,pow_one,one_mul,mul_one] using w.hU
  have hm : Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) (boundM z) := by
    simpa only [Valid,boundM,empty,val,Grid.params,extra,pow_zero,pow_one,one_mul,mul_one] using w.hM
  exact hd.plus ((hu.byNat m).plus (hm.byNat n))


private lemma low_gate (hc : Low X g G (q^i) L k) : passed (Grid.params a b q α β i T L) (extra q G Y h X g U M) (xLow k) := by
  rcases hc with ht|ht|ht
  · have hv : Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) (xpow k) := by
      simpa only [Valid,xpow,empty,val,Grid.params,extra,pow_zero,pow_one,one_mul,mul_one] using ht
    apply here
    exact hv.byNat 119
  · have hv : Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) xtiny := by
      simpa only [Valid,xtiny,empty,val,Grid.params,extra,pow_zero,pow_one,one_mul,mul_one] using ht
    apply there
    apply here
    exact (hv.byNat 119).plus (w.floor.byNat 34)
  have hv : Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) (xdig k) := by
    simpa only [Valid,xdig,empty,val,Grid.params,extra,pow_zero,pow_one,one_mul,mul_one,
      mul_comm,mul_left_comm,mul_assoc] using ht
  apply there
  apply there
  apply here
  exact (hv.byNat 119).plus ((w.floor.plus (w.gl.byNat 7)).byNat (17*(2*k-1)-140))

lemma high_gate (hk : 2^25*k^12 ≤ 2^K) (hc : High Y h G (q^i) L k) :
    passed (Grid.params a b q α β i T L) (extra q G Y h X g U M) (yHigh k K) := by
  rcases hc with ht|ht|ht
  · have hv : Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) (powI (k+1)) := by
      simpa only [Valid,powI,empty,val,Grid.params,extra,pow_zero,pow_one,one_mul,mul_one] using ht
    apply here
    exact hv.byNat 119
  · have hv : Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) below := by
      simpa only [Valid,below,empty,val,Grid.params,extra,pow_zero,pow_one,one_mul,mul_one] using ht
    apply there
    apply here
    exact (hv.byNat 119).plus (w.floor.byNat 68)
  have hv : Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) (digit k K) := by
    simpa only [Valid,digit,empty,val,Grid.params,extra,pow_zero,pow_one,one_mul,mul_one,
      mul_comm,mul_left_comm,mul_assoc] using
      ht.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk))
  apply there
  apply there
  apply here
  exact (hv.byNat 119).plus ((w.floor.plus (w.gr.byNat 7)).byNat (17*(4*k-1)-226))

set_option maxHeartbeats 1500000 in
lemma one {A : List Gate} (ha : First z A) : passed (Grid.params a b q α β i T L) (extra q G Y h X g U M) A := by
  cases ha with
  | cap =>
    apply here
    exact w.one_cap.byNat 119
  | dual b =>
    rcases (w.roots b).1 with ht|ht|ht|ht
    · apply here
      exact (w.one_cap.byNat 119).plus (ht.byNat 70)
    · apply there
      apply here
      exact (w.one_cap.byNat 119).plus (ht.byNat 245)
    · apply there
      apply there
      apply here
      exact ht.byNat 119
    apply there
    apply there
    apply there
    apply here
    exact ht.byNat 119
  | clip b =>
    rcases (w.roots b).1 with ht|ht|ht|ht
    · apply here
      exact (ht.byNat 7).plus ((w.floor.plus (w.gl.byNat 7)).byNat 14)
    · apply there
      apply here
      exact (ht.byNat 7).plus ((w.floor.plus (w.gl.byNat 7)).byNat 4)
    · apply there
      apply there
      apply here
      exact ht.byNat 119
    apply there
    apply there
    apply there
    apply here
    exact ht.byNat 119
  | clipped b =>
    rcases (w.roots b).2 with ht|ht
    · apply here
      exact (ht.byNat 7).plus ((w.floor.plus (w.gl.byNat 7)).byNat 15)
    apply there
    apply here
    exact ht.byNat 119
  | strong b =>
    rcases (w.roots b).2 with ht|ht
    · apply here
      exact (w.one_cap.byNat 357).plus (ht.byNat 196)
    apply there
    apply here
    exact ht.byNat 119
  | side k =>
    rcases w.pay.square w.hu w.hm k with ht|ht
    · exact joined (B:=[selfGate 1 (direct z 1 0 2 0 1),selfGate 1 (direct z 1 0 0 2 1)])
        (w.low_gate ht)
    apply lastTwo (A:=xLow k) (m:=selfGate 1 (direct z 1 0 2 0 1))
      (n:=selfGate 1 (direct z 1 0 0 2 1))
    rcases ht with ht|ht
    · left
      exact (w.direct_ok (x:=1) (y:=0) (m:=2) (n:=0) (e:=1)
        (by simpa only [pow_zero,pow_one,mul_one] using ht)).byNat 119
    right
    exact (w.direct_ok (x:=1) (y:=0) (m:=0) (n:=2) (e:=1)
      (by simpa only [pow_zero,pow_one,one_mul,mul_one] using ht)).byNat 119

set_option maxHeartbeats 1500000 in
lemma two {B : List Gate} (hb : Second z B) : passed (Grid.params a b q α β i T L) (extra q G Y h X g U M) B := by
  cases hb with
  | cap =>
    apply here
    exact w.two_cap.byNat 119
  | side k K hk =>
    rcases w.pay.fourth w.hu w.hm k with ht|ht
    · exact joined (B:=[selfGate 3 (direct z 0 3 4 4 3)]) (w.high_gate hk ht)
    refine ⟨selfGate 3 (direct z 0 3 4 4 3),List.mem_append.mpr (.inr (by simp)),?_⟩
    exact (w.direct_ok (x:=0) (y:=3) (m:=4) (n:=4) (e:=3)
      (by simpa only [pow_zero,one_mul,mul_pow,show (2:ℕ)^3=8 by decide] using ht)).byNat 119
  | split k K m hk hm =>
    rcases w.pay.second k with ht|⟨pr,_,hd⟩
    · exact joined (B:=[selfGate (m+1) (direct z 0 (m+1) 4 0 (m+1)),
        selfGate (3-m) (direct z 0 (3-m) 0 4 (3-m))]) (w.high_gate hk ht)
    have hy := (Nat.le_mul_of_pos_right _ w.pay.d.right.hg).trans (w.pay.d.right.val_le (by decide))
    apply lastTwo (A:=yHigh k K) (m:=selfGate (m+1) (direct z 0 (m+1) 4 0 (m+1)))
      (n:=selfGate (3-m) (direct z 0 (3-m) 0 4 (3-m)))
    rcases divide_three pr w.hu w.hm hd hm with ht|ht
    · left
      exact (w.direct_ok (x:=0) (y:=m+1) (m:=4) (n:=0) (e:=m+1)
        (by simpa only [pow_zero,mul_one,one_mul] using fourth_power hy ht)).byNat 119
    right
    exact (w.direct_ok (x:=0) (y:=3-m) (m:=0) (n:=4) (e:=3-m)
      (by simpa only [pow_zero,one_mul] using fourth_power hy ht)).byNat 119

lemma close : Mixed (Grid.params a b q α β i T L) z := by
  refine ⟨(extra q G Y h X g U M),?_,?_,w.central,w.one,w.two,?_⟩
  · have ha := w.d.h.pa.pos
    have hb := w.d.h.pb.pos
    have hq := w.d.h.pq.pos
    have hl := Nat.zero_lt_of_lt w.pay.hl
    have ht := w.ht
    intro t
    simp only [val,Grid.params]
    positivity
  · have hq := w.d.h.pq.pos
    have hG := w.d.hg
    have hx := w.pay.d.left.hx
    have hg := w.pay.d.left.hg
    have hy := w.pay.d.right.hx
    have hh := w.pay.d.right.hg
    have hu := w.hu
    have hm := w.hm
    intro t
    simp only [val,extra]
    positivity
  intro k n K hk
  rcases w.pay.both w.hu w.hm k n with ht|ht|ht
  · exact .inl (w.low_gate ht)
  · exact .inr (.inl (w.high_gate hk ht))
  right
  right
  apply here
  exact (w.direct_ok (x:=2) (y:=3) (m:=4) (n:=4) (e:=5)
    (by simpa only [mul_pow,show (2:ℕ)^5=32 by decide] using ht)).byNat 119

end Inputs

lemma witness (d : Budget a b q s α β i L G j)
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

theorem obtain_mixed (d : Budget a b q s α β i L G j) (d0 : Data a b c q e s)
    (h3 : 3 ∣ q-1) (hz : z ≤ 2) (hb : a^z ∣ row b)
    (ds : Interpolation.Setup a b q α β i T L (2-z) 2) :
    Mixed (Grid.params a b q α β i T L) z := by
  obtain ⟨U,M,hu,hm,ht,hd,hU,hM⟩ := witness d hz hb ds.he
  obtain ⟨p,r,X,Y,g,h,hp⟩ := d0.coupled d.h.hq h3 d.hG
  have hs : s ∣ G*(U*M*T) := by rw [←hd]; exact ⟨_,d.hbal.trans (mul_comm _ _)⟩
  have hT : T ∣ q^i+L := by rw [ds.he]; exact dvd_mul_left _ _
  have hw : weight q s ≤ q^i := by
    rw [d.hI]
    exact (Nat.le_mul_of_pos_right _ (pow_pos d.h.pq.pos _)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos d.h.pq.pos _))
  have pay : Supply a q s G p r X Y g h i L U M T :=
    ⟨hp,d.h.pq,by have := d.h.hl; omega,d.h.hlq,hs,hT,hw⟩
  exact (show Inputs a b q s α β i T L G j z U M p r X Y g h from
    ⟨d,pay,hu,hm,ht,hU,hM⟩).close

end Empty.Coupled

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux.Empty.Wheel.Deep

variable {p r q i j X Y g h T m n k l e : ℕ}

structure Scene (p r q i j X Y g h T : ℕ) : Prop where
  pq : q.Prime
  hq : 7 ≤ q
  hj : 0<j
  hji : j ≤ i
  hp : 0<p
  hr : 0<r
  hT : 3≤T
  hX : X=q^i
  hY : Y=q^j
  hw : row p=X*g
  hz : row r=T
  ht : T=Y*h
  hh : 0<h

lemma split_abs {V W : ℤ} (pq : q.Prime) (hv : ¬q ∣ (2*V).natAbs)
    (hdv : (q:ℤ)^m ∣ V^2-W^2) (hne : V^2≠W^2) :
    q^m ≤ V.natAbs+W.natAbs := by
  have hd : q^m ∣ (V-W).natAbs*(V+W).natAbs := by
    rw [← Int.natAbs_mul,← Int.natCast_dvd_natCast,Int.dvd_natAbs,Nat.cast_pow,
      show (V-W)*(V+W)=V^2-W^2 by ring]
    exact hdv
  by_cases hc : q ∣ (V-W).natAbs
  · have hn : ¬q ∣ (V+W).natAbs := by
      intro h
      apply hv
      rw [← Int.natCast_dvd_natCast,Int.dvd_natAbs] at hc h ⊢
      rw [show 2*V=(V-W)+(V+W) by ring]
      exact dvd_add hc h
    have hz : V-W ≠ 0 := sub_ne_zero.mpr (fun h => hne (congrArg (fun t => t^2) h))
    apply (Nat.le_of_dvd (Int.natAbs_pos.mpr hz)
      ((pq.coprime_iff_not_dvd.mpr hn).pow_left m |>.dvd_of_dvd_mul_right hd)).trans
    rw [sub_eq_add_neg]
    simpa only [Int.natAbs_neg] using Int.natAbs_add_le V (-W)
  have hz : V+W ≠ 0 := by
    intro h
    apply hne
    rw [show V= -W by omega,neg_sq]
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hz)
    ((pq.coprime_iff_not_dvd.mpr hc).pow_left m |>.dvd_of_dvd_mul_left hd)).trans
      (Int.natAbs_add_le _ _)

lemma coprime_W (d : Scene p r q i j X Y g h T)
    {P : ℤ} (hm : m ∣ 30^10) (hP : (T:ℤ) ∣ P+m) :
    ¬q ∣ (2*((2*(p:ℤ)+1)*P)).natAbs := by
  have hq := d.hq
  have h2 : ¬q∣2 := fun h => by have := Nat.le_of_dvd (by decide : 0<2) h;omega
  have h3 : ¬q∣3 := fun h => by have := Nat.le_of_dvd (by decide : 0<3) h;omega
  have h5 : ¬q∣5 := fun h => by have := Nat.le_of_dvd (by decide : 0<5) h;omega
  have hA : ¬q ∣ 2*p+1 := by
    intro h
    have hx : q ∣ 4*row p := by
      rw [d.hw,d.hX]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
        (dvd_pow_self _ (d.hj.trans_le d.hji).ne') _) _
    rw [show 4*row p=(2*p+1)^2+3 by unfold row;ring] at hx
    exact h3 ((Nat.dvd_add_right (h.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))).mp hx)
  have hB : ¬q ∣ P.natAbs := by
    intro h
    have h0 : q∣T := by
      rw [d.ht,d.hY]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ d.hj.ne') _
    have he : q ∣ m := by
      rw [← Int.natCast_dvd_natCast,Int.dvd_natAbs] at h
      rw [← Int.natCast_dvd_natCast]
      exact (dvd_add_right h).mp ((Int.natCast_dvd_natCast.mpr h0).trans hP)
    have ht := d.pq.dvd_of_dvd_pow (he.trans hm)
    rw [show (30:ℕ)=2*3*5 by decide] at ht
    exact h3 ((d.pq.dvd_mul.mp ((d.pq.dvd_mul.mp ht).resolve_right h5)).resolve_left h2)
  rw [Int.natAbs_mul,Int.natAbs_mul,show (2*(p:ℤ)+1).natAbs=2*p+1 by omega]
  intro ht
  exact hB ((d.pq.dvd_mul.mp ((d.pq.dvd_mul.mp ht).resolve_left h2)).resolve_left hA)

def Test (p r X Y h n e k l : ℕ) :=
    Y ≤ 2^l ∨ X ≤ 2^k*p*Y*h ∨ X ≤ 2^k*r*(Y*h)^e ∨
    Y^n ≤ 2^k*p*Y*h ∨ Y^n ≤ 2^k*r*(Y*h)^e

set_option maxHeartbeats 1200000 in
lemma step (d : Scene p r q i j X Y g h T)
    (P Q : ℤ) (hm : m ∣ 30^10) (hP : (T:ℤ) ∣ P+m)
    (hp1 : 6*P.natAbs ≤ 2^k*T)
    (hq1 : 6*Q.natAbs ≤ 2^k*T^e)
    (hd : (T:ℤ)^n ∣ 3*P^2+(4*(T:ℤ)-3)*Q^2)
    (hc : P ∣ (4*(T:ℤ)-3)*Q → T ≤ 2^l)
    : Test p r X Y h n e k l := by
  let V := (2*(p:ℤ)+1)*P
  let W := (2*(r:ℤ)+1)*Q
  have hw : (2*(p:ℤ)+1)^2+3 = 4*(row p:ℤ) := by unfold row;push_cast;ring
  have hz : (2*(r:ℤ)+1)^2 = 4*(T:ℤ)-3 := by rw [← d.hz];unfold row;push_cast;ring
  by_cases he : V^2=W^2
  · left
    have hW : P ∣ W := by
      have h0 : (V-W)*(V+W)=0 := by linarith only [he]
      have hV : P ∣ V := dvd_mul_left _ _
      rcases mul_eq_zero.mp h0 with h|h
      · rw [← sub_eq_zero.mp h]; exact hV
      rw [show W= -V by omega];exact dvd_neg.mpr hV
    have he' : P ∣ (4*(T:ℤ)-3)*Q := by
      rw [← hz,sq,mul_assoc]
      exact dvd_mul_of_dvd_right hW _
    exact (Nat.le_mul_of_pos_right Y d.hh).trans (d.ht.ge.trans (hc he'))
  have hv : (q:ℤ)^(min i (j*n)) ∣ V^2-W^2 := by
    have hP' : (q:ℤ)^(min i (j*n)) ∣ (row p:ℤ) := by
      rw [d.hw,d.hX]
      exact_mod_cast dvd_mul_of_dvd_left (pow_dvd_pow q (min_le_left i (j*n))) g
    have ht : (q:ℤ)^(min i (j*n)) ∣ (T:ℤ)^n := by
      rw [d.ht,d.hY]
      push_cast
      rw [mul_pow,← pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right i (j*n))) _
    rw [show V^2-W^2=4*(row p:ℤ)*P^2-(3*P^2+(4*(T:ℤ)-3)*Q^2) by
      unfold V W;rw [mul_pow,mul_pow,hz,← hw];ring]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hP' _) _) (ht.trans hd)
  have hs := split_abs d.pq (coprime_W d hm hP) hv he
  have hv0 : 2*V.natAbs ≤ 2^k*p*Y*h := by
    unfold V
    rw [Int.natAbs_mul,show (2*(p:ℤ)+1).natAbs=2*p+1 by omega]
    have hp := d.hp
    linarith only [Nat.mul_le_mul_right P.natAbs (show 2*(2*p+1) ≤ 6*p by omega),
      Nat.mul_le_mul_left p hp1,congrArg (fun t => 2^k*p*t) d.ht]
  have hw0 : 2*W.natAbs ≤ 2^k*r*(Y*h)^e := by
    unfold W
    rw [Int.natAbs_mul,show (2*(r:ℤ)+1).natAbs=2*r+1 by omega,← d.ht]
    have hr := d.hr
    linarith only [Nat.mul_le_mul_right Q.natAbs (show 2*(2*r+1) ≤ 6*r by omega),
      Nat.mul_le_mul_left r hq1]
  right
  rcases le_total i (j*n) with h|h
  · rw [min_eq_left h,← d.hX] at hs
    omega
  rw [min_eq_right h,pow_mul,← d.hY] at hs
  omega

end RedBOneOutsideHighValuationAux.Empty.Wheel.Deep

namespace RedBOneOutsideHighValuationAux.Empty.Wheel.Deep
variable {p r q i j X Y g h T : ℕ}

private lemma trim {S n m : ℕ} (hm : 0<m) (hs : S ∣ 3^n*m) (hv : ¬9 ∣ S) :
    S ≤ 3*m := by
  have hp : Nat.Prime 3 := by decide
  have low {w : ℕ} (hw : w ∣ S) (hn : ¬3 ∣ w) : w ≤ m :=
    Nat.le_of_dvd hm (((hp.coprime_iff_not_dvd.mpr hn).symm.pow_right n).dvd_of_dvd_mul_left
      (hw.trans hs))
  by_cases h : 3 ∣ S
  · obtain ⟨w,hw⟩ := h
    have h1 : w ∣ S := by rw [hw];exact dvd_mul_left _ _
    rw [hw]
    refine Nat.mul_le_mul_left _ (low h1 ?_)
    intro h
    apply hv
    rw [hw]
    exact mul_dvd_mul (dvd_refl 3) h
  have := low (dvd_refl S) h
  omega

private lemma mod9 (r : ℕ) : row r % 9 ≠ 0 := by
  have h : ∀ v : Fin 9, row v.val % 9 ≠ 0 := by
    unfold row
    decide
  have he := h ⟨r % 9,Nat.mod_lt _ (by decide)⟩
  change row (r % 9) % 9 ≠ 0 at he
  have h0 : r % 9 ≡ r [MOD 9] := Nat.mod_mod _ _
  have h1 : row (r % 9) ≡ row r [MOD 9] :=
    ((h0.pow 2).add h0).add_right 1
  exact fun h => he ((show row (r % 9) % 9 = row r % 9 from h1).trans h)

private lemma mod5 (r : ℕ) : row r % 5 ≠ 0 := by
  have h : ∀ v : Fin 5, row v.val % 5 ≠ 0 := by
    unfold row
    decide
  have he := h ⟨r % 5,Nat.mod_lt _ (by decide)⟩
  change row (r % 5) % 5 ≠ 0 at he
  have h0 : r % 5 ≡ r [MOD 5] := Nat.mod_mod _ _
  have h1 : row (r % 5) ≡ row r [MOD 5] :=
    ((h0.pow 2).add h0).add_right 1
  exact fun h => he ((show row (r % 5) % 5 = row r % 5 from h1).trans h)

set_option maxHeartbeats 950000 in
lemma step4 (d : Scene p r q i j X Y g h T) :
    Test p r X Y h 4 2 8 2 := by
  have ht := d.hT
  apply step d (m:=27) (-27+30*(T:ℤ)) (-27+12*(T:ℤ)+2*(T:ℤ)^2) (by decide)
  · exact ⟨30,by ring⟩
  · norm_num
    omega
  · have h1 := pow_le_pow_right₀ (show (1:ℤ)≤T by omega) (show 1 ≤ 2 by decide)
    norm_num at *
    have hz : (T:ℤ)^2 = ((T^2 : ℕ):ℤ) := by simp
    omega
  · exact ⟨(180+16*(T:ℤ)),by ring⟩
  intro hP
  have he := dvd_mul_of_dvd_right hP (750:ℤ)
  rw [show (750:ℤ)*((4*(T:ℤ)-3)*(-27+12*(T:ℤ)+2*(T:ℤ)^2))=(-6561:ℤ)+(-27+30*(T:ℤ))*(-2493+1230*(T:ℤ)+200*(T:ℤ)^2) by ring] at he
  have hc : (-27+30*(T:ℤ)) ∣ (-6561:ℤ) := (dvd_add_left (dvd_mul_right _ _)).mp he
  let S := 10*T-9
  have hs : S ∣ 2187 := by
    refine Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) ?_
    rw [← Int.natCast_dvd_natCast]
    have heq : ((3*S:ℕ):ℤ)=(-27+30*(T:ℤ)) := by unfold S; omega
    rw [heq]
    exact dvd_neg.mp hc
  have hn : ¬9 ∣ S := by
    have hx := mod9 r
    rw [d.hz] at hx
    omega
  have h0 := trim (n:=7) (m:=1) (by decide) hs hn
  omega

set_option maxHeartbeats 950000 in
lemma step6 (d : Scene p r q i j X Y g h T) :
    Test p r X Y h 6 4 12 2 := by
  have ht := d.hT
  apply step d (m:=405) (-405+486*(T:ℤ)) (-405+216*(T:ℤ)+54*(T:ℤ)^2+24*(T:ℤ)^3+10*(T:ℤ)^4) (by decide)
  · exact ⟨486,by ring⟩
  · norm_num
    omega
  · have h1 := pow_le_pow_right₀ (show (1:ℤ)≤T by omega) (show 1 ≤ 2 by decide)
    have h2 := pow_le_pow_right₀ (show (1:ℤ)≤T by omega) (show 2 ≤ 3 by decide)
    have h3 := pow_le_pow_right₀ (show (1:ℤ)≤T by omega) (show 3 ≤ 4 by decide)
    norm_num at *
    have hz : (T:ℤ)^4 = ((T^4 : ℕ):ℤ) := by simp
    omega
  · exact ⟨(22680+5184*(T:ℤ)+1620*(T:ℤ)^2+400*(T:ℤ)^3),by ring⟩
  intro hP
  have he := dvd_mul_of_dvd_right hP (157464:ℤ)
  rw [show (157464:ℤ)*((4*(T:ℤ)-3)*(-405+216*(T:ℤ)+54*(T:ℤ)^2+24*(T:ℤ)^3+10*(T:ℤ)^4))=(-8859375:ℤ)+(-405+486*(T:ℤ))*(-494267+288678*(T:ℤ)+73476*(T:ℤ)^2+32184*(T:ℤ)^3+12960*(T:ℤ)^4) by ring] at he
  have hc : (-405+486*(T:ℤ)) ∣ (-8859375:ℤ) := (dvd_add_left (dvd_mul_right _ _)).mp he
  let S := 6*T-5
  have hs : S ∣ 109375 := by
    refine Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 81) ?_
    rw [← Int.natCast_dvd_natCast]
    have heq : ((81*S:ℕ):ℤ)=(-405+486*(T:ℤ)) := by unfold S; omega
    rw [heq]
    exact dvd_neg.mp hc
  have hn : ¬5 ∣ S := by
    have hx := mod5 r
    rw [d.hz] at hx
    omega
  have h0 : S ∣ 5^6*7 := by exact hs
  have h1 := Nat.le_of_dvd (by decide : 0<7)
    (((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr hn).symm.pow_right 6
      |>.dvd_of_dvd_mul_left h0)
  omega

set_option maxHeartbeats 950000 in
lemma step10 (d : Scene p r q i j X Y g h T) :
    Test p r X Y h 10 8 18 6 := by
  have ht := d.hT
  apply step d (m:=19683) (-19683+24786*(T:ℤ)) (-19683+11664*(T:ℤ)+3402*(T:ℤ)^2+1944*(T:ℤ)^3+1350*(T:ℤ)^4+1008*(T:ℤ)^5+756*(T:ℤ)^6+528*(T:ℤ)^7+286*(T:ℤ)^8) (by decide)
  · exact ⟨24786,by ring⟩
  · norm_num
    omega
  · have h1 := pow_le_pow_right₀ (show (1:ℤ)≤T by omega) (show 1 ≤ 2 by decide)
    have h2 := pow_le_pow_right₀ (show (1:ℤ)≤T by omega) (show 2 ≤ 3 by decide)
    have h3 := pow_le_pow_right₀ (show (1:ℤ)≤T by omega) (show 3 ≤ 4 by decide)
    have h4 := pow_le_pow_right₀ (show (1:ℤ)≤T by omega) (show 4 ≤ 5 by decide)
    have h5 := pow_le_pow_right₀ (show (1:ℤ)≤T by omega) (show 5 ≤ 6 by decide)
    have h6 := pow_le_pow_right₀ (show (1:ℤ)≤T by omega) (show 6 ≤ 7 by decide)
    have h7 := pow_le_pow_right₀ (show (1:ℤ)≤T by omega) (show 7 ≤ 8 by decide)
    norm_num at *
    have hz : (T:ℤ)^8 = ((T^8 : ℕ):ℤ) := by simp
    omega
  · exact ⟨(42532776+16039296*(T:ℤ)+9022104*(T:ℤ)^2+5508000*(T:ℤ)^3+3366000*(T:ℤ)^4+1938816*(T:ℤ)^5+962676*(T:ℤ)^6+327184*(T:ℤ)^7),by ring⟩
  intro hP
  have he := dvd_mul_of_dvd_right hP (0x27502b84b07480:ℤ)
  rw [show (0x27502b84b07480:ℤ)*((4*(T:ℤ)-3)*(-19683+11664*(T:ℤ)+3402*(T:ℤ)^2+1944*(T:ℤ)^3+1350*(T:ℤ)^4+1008*(T:ℤ)^5+756*(T:ℤ)^6+528*(T:ℤ)^7+286*(T:ℤ)^8))=(-0xa57b3700de3d24a3:ℤ)+(-19683+24786*(T:ℤ))*(-0x78177e00ba72c1+0x4bea82b1e152fa*(T:ℤ)+6416459028191196*(T:ℤ)^2+0xd2cbc4d8bd528*(T:ℤ)^3+0x925ff38baedf0*(T:ℤ)^4+0x6c64d58143fa0*(T:ℤ)^5+0x501faef7d37c0*(T:ℤ)^6+965431698996864*(T:ℤ)^7+510737056800256*(T:ℤ)^8) by ring] at he
  have hc : (-19683+24786*(T:ℤ)) ∣ (-0xa57b3700de3d24a3:ℤ) := (dvd_add_left (dvd_mul_right _ _)).mp he
  let S := 34*T-27
  have hs : S ∣ 0x3a1c8517d53ddb := by
    refine Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 729) ?_
    rw [← Int.natCast_dvd_natCast]
    have heq : ((729*S:ℕ):ℤ)=(-19683+24786*(T:ℤ)) := by unfold S; omega
    rw [heq]
    exact dvd_neg.mp hc
  have hn : ¬9 ∣ S := by
    have hx := mod9 r
    rw [d.hz] at hx
    omega
  have h0 := trim (n:=28) (m:=715) (by decide) hs hn
  omega

end RedBOneOutsideHighValuationAux.Empty.Wheel.Deep

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux SmallRows
namespace Empty.Wheel
namespace Deeper
open PairBudget Grid Grid.Packed

def groups : List (List Row) := [[(⟨10,0,0,0,0,0,0,0⟩,⟨0,0,0,14,11,0,0,56⟩),(⟨1,0,0,0,0,0,0,0⟩,⟨0,0,0,4,1,0,0,12⟩),(⟨0,2,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,3⟩),(⟨0,1,0,0,0,0,0,0⟩,⟨0,0,0,3,0,0,0,12⟩)],[(⟨0,1,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,2⟩),(⟨1,0,0,0,0,0,0,0⟩,⟨0,1,0,1,1,0,0,8⟩),(⟨1,0,0,0,0,0,0,0⟩,⟨0,2,0,2,0,1,0,8⟩),(⟨0,4,0,0,0,0,0,0⟩,⟨0,1,0,1,1,0,0,8⟩),(⟨0,4,0,0,0,0,0,0⟩,⟨0,2,0,2,0,1,0,8⟩)],[(⟨0,1,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,2⟩),(⟨1,0,0,0,0,0,0,0⟩,⟨0,1,0,1,1,0,0,12⟩),(⟨1,0,0,0,0,0,0,0⟩,⟨0,4,0,4,0,1,0,12⟩),(⟨0,6,0,0,0,0,0,0⟩,⟨0,1,0,1,1,0,0,12⟩),(⟨0,6,0,0,0,0,0,0⟩,⟨0,4,0,4,0,1,0,12⟩)],[(⟨0,1,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,6⟩),(⟨1,0,0,0,0,0,0,0⟩,⟨0,1,0,1,1,0,0,18⟩),(⟨1,0,0,0,0,0,0,0⟩,⟨0,8,0,8,0,1,0,18⟩),(⟨0,10,0,0,0,0,0,0⟩,⟨0,1,0,1,1,0,0,18⟩),(⟨0,10,0,0,0,0,0,0⟩,⟨0,8,0,8,0,1,0,18⟩)]]
def initialRows : List Test := [weak (⟨0,1,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,1⟩),weak (⟨0,0,0,0,2,0,0,0⟩,⟨1,0,1,0,0,0,0,0⟩),weak (⟨0,0,0,0,0,2,0,0⟩,⟨0,1,0,1,0,0,0,0⟩)]

set_option maxRecDepth 30000 in
def proof : Plan :=
  (.fork 0 2
(.fork 1 3
(.fork 2 3
(.done 3 [344075714627,0xc2b01a0fc084,0x414610681403c2086,163569975363,0x41483a82611a044])
(.done 2 [2750675370052,73461591425220,0x414a10a81603e20c6,8320,0x41441ca0d422a045]))
(.done 1 [2200651137092,2611827556548,0x410c0ec81703720c6,8320,0x410418a0d81f2045]))
(.done 0 [9114959047196998,0xdc05e160105,8320,1650627035204]))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
lemma check : run groups (rev (⟨0,17,0,0,0,0,0,0⟩,⟨1,0,18,60,0,0,0,230⟩)::initialRows) proof=true := by decide +kernel

set_option maxHeartbeats 1900000 in
lemma finish {p r q i j X Y g h T : ℕ} (d : Deep.Scene p r q i j X Y g h T)
    (hg : 0 < g) (hy : Y ≤ 2*p) (hp : p^2 ≤ X*g) (hr : r^2 ≤ Y*h)
    (hs : X^10 ≤ 2^56*p^11*h^14 ∨ X ≤ 2^12*p*h^4 ∨ Y^2 ≤ 8*p ∨ Y ≤ 2^12*h^3) :
    Y^17 ≤ 2^230*X*g^18*h^60 := by
  let u : Exp := ⟨X,Y,g,h,p,r,1,2⟩
  have hu : ∀ t, 0 < val u t := by
    have hx : 0<X := by rw [d.hX];exact pow_pos d.pq.pos _
    have hy0 : 0<Y := by rw [d.hY];exact pow_pos d.pq.pos _
    have hp0 := d.hp
    have hr0 := d.hr
    have hh := d.hh
    intro t
    simp only [u,val]
    positivity
  have hr0 : Ready u groups := by
    unfold groups
    refine groupCons ?_ (groupCons ?_ (groupCons ?_ (groupCons ?_ (by simp [Ready]))))
    · simpa only [u,Deep.Test,options,PairBudget.cmp,val,show (2:ℕ)^3=8 by decide,pow_zero,pow_one,mul_pow,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using hs
    · simpa only [u,Deep.Test,options,PairBudget.cmp,val,show (2:ℕ)^3=8 by decide,pow_zero,pow_one,mul_pow,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using Deep.step4 d
    · simpa only [u,Deep.Test,options,PairBudget.cmp,val,show (2:ℕ)^3=8 by decide,pow_zero,pow_one,mul_pow,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using Deep.step6 d
    · simpa only [u,Deep.Test,options,PairBudget.cmp,val,show (2:ℕ)^3=8 by decide,pow_zero,pow_one,mul_pow,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using Deep.step10 d
  have hr1 : Terms u initialRows := by
    unfold initialRows
    refine rowCons ?_ (rowCons ?_ (rowCons ?_ (by simp [Terms])))
    · simpa only [u,Deep.Test,options,PairBudget.cmp,val,show (2:ℕ)^3=8 by decide,pow_zero,pow_one,mul_pow,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using hy
    · simpa only [u,Deep.Test,options,PairBudget.cmp,val,show (2:ℕ)^3=8 by decide,pow_zero,pow_one,mul_pow,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using hp
    · simpa only [u,Deep.Test,options,PairBudget.cmp,val,show (2:ℕ)^3=8 by decide,pow_zero,pow_one,mul_pow,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using hr
  simpa only [u,Deep.Test,options,PairBudget.cmp,val,show (2:ℕ)^3=8 by decide,pow_zero,pow_one,mul_pow,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using (closeGrid hu hr0 hr1 proof check)

end Deeper

private lemma square_row {p : ℕ} (pp : p.Prime) : sig (p^2)=row p := by
  rw [sig_pp pp]
  simp [Finset.sum_range_succ,row]
  ring

lemma square_pair_deep {p r q i j g h : ℕ}
    (pp : p.Prime) (op : Odd p) (pr : r.Prime) (orr : Odd r) (hne : r ≠ p)
    (pq : q.Prime) (oq : Odd q) (hq : 7 ≤ q) (h3 : 3 ∣ q-1) (hji : j ≤ i)
    (hp : sig (p^2)=q^i*g) (hr : sig (r^2)=q^j*h) :
    (q^j)^17 ≤ 2^230*q^i*g^18*h^60 := by
  have hg : 0 < g := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hp;exact (sig_pos (pow_pos pp.pos _)).ne' hp)
  have hh : 0 < h := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hr;exact (sig_pos (pow_pos pr.pos _)).ne' hr)
  have hi := pow_pos pq.pos i
  have hj := pow_pos pq.pos j
  rcases lt_or_gt_of_ne hne with hl|hl
  · rw [square_row pp] at hp
    rw [square_row pr] at hr
    by_cases h0 : j=0
    · rw [h0,pow_zero,one_pow]
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hs := Dual.restrict pr orr op hl pq hq hr (show q^i ∣ row p from ⟨_,hp⟩) hh
    have hy : q^j ≤ 2*p := by
      rcases pair_cross_roots pq hq hl (show q^j ∣ row r from ⟨_,hr⟩)
        ((pow_dvd_pow q hji).trans (show q^i ∣ row p from ⟨_,hp⟩)) with h|h
      · exact (Nat.le_of_dvd (by omega) h).trans (by omega)
      exact (Nat.le_of_dvd (by omega) h).trans (by omega)
    have d : Deep.Scene p r q i j (q^i) (q^j) g h (row r) :=
      ⟨pq,hq,Nat.pos_of_ne_zero h0,hji,pp.pos,pr.pos,
        by unfold row;have := pr.two_le; omega,rfl,rfl,hp,rfl,hr,hh⟩
    exact Deeper.finish d hg hy (by rw [← hp];unfold row;omega)
      (by rw [← hr];unfold row;omega) hs
  have hd : q^j ∣ sig (p^2) := by
    rw [hp];exact dvd_mul_of_dvd_left (pow_dvd_pow q hji) _
  have hy := Nat.le_of_mul_le_mul_left
    (show q^j*q^j ≤ q^j*h^2 by
      rw [← sq];exact common_cost pp pr pq orr hq h3 oq (.inl rfl) hl hd hr le_rfl) hj
  calc
    _ ≤ (h^2)^17 := Nat.pow_le_pow_left hy _
    _ = h^34 := by ring
    _ ≤ h^60 := Nat.pow_le_pow_right hh (by decide)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

end Empty.Wheel

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux SmallRows
namespace Empty.Wheel

private lemma descend13 {T B X Y D K L h Z : ℕ} (hb : h ≤ B) (hZ : 0<Z)
    (hl : L^4 ≤ Z^3*h^54) (ht : T ≤ Y^2*B^2)
    (hi : T^13*Z ≤ D^4*Y^14*B^80) (hy : Y^17 ≤ D*X*K*L) :
    T^13 ≤ D^4*X*K*B^80 := by
  by_contra! he
  refine (Nat.pow_lt_pow_left he (by decide : 4 ≠ 0)).not_ge ?_
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hZ 3)
  calc
    _ = (T^13*Z)^3*T^13 := by ring
    _ ≤ (D^4*Y^14*B^80)^3*(Y^2*B^2)^13 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hi _) (Nat.pow_le_pow_left ht _)
    _ = D^12*(Y^17)^4*B^266 := by ring
    _ ≤ D^12*(D*X*K*L)^4*B^266 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy _))
    _ = L^4*(D^16*X^4*K^4*B^266) := by ring
    _ ≤ Z^3*B^54*(D^16*X^4*K^4*B^266) := Nat.mul_le_mul_right _
      (hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)))
    _ = _ := by ring

private lemma descend11 {T B X Y D K L h Z : ℕ} (hb : h ≤ B) (hZ : 0<Z)
    (hl : L^2 ≤ Z*h^58) (ht : T ≤ Y^2*B^2)
    (hi : T^11*Z ≤ D^2*Y^12*B^80) (hy : Y^17 ≤ D*X*K*L) :
    T^11 ≤ D^2*X*K*B^80 := by
  by_contra! he
  refine (Nat.pow_lt_pow_left he (by decide : 2 ≠ 0)).not_ge ?_
  apply Nat.le_of_mul_le_mul_right _ hZ
  calc
    _ = (T^11*Z)*T^11 := by ring
    _ ≤ (D^2*Y^12*B^80)*(Y^2*B^2)^11 := Nat.mul_le_mul hi (Nat.pow_le_pow_left ht _)
    _ = D^2*(Y^17)^2*B^102 := by ring
    _ ≤ D^2*(D*X*K*L)^2*B^102 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy _))
    _ = L^2*(D^4*X^2*K^2*B^102) := by ring
    _ ≤ Z*B^58*(D^4*X^2*K^2*B^102) := Nat.mul_le_mul_right _
      (hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)))
    _ = _ := by ring

variable {q a s k m n u d m0 n0 u0 A0 d0 : ℕ} {t f : ℕ → ℕ} {D : Finset ℕ}

private structure Deep (q k m n u d : ℕ) : Prop where
  hn : n*4 ≤ d*3+54
  hn' : n*2 ≤ d+58
  hd : d+m=80
  pair : ∀ (p r i j g h : ℕ), p.Prime → Odd p → r.Prime → Odd r → r ≠ p →
    j ≤ i → sig (p^k)=q^i*g → sig (r^k)=q^j*h →
    (q^j)^17 ≤ 2^u*q^i*g^m*h^n

set_option maxHeartbeats 1800000 in
private lemma Deep.selected (w : Deep q k m n u d) (z : Rule q k m0 n0 u0 A0 d0)
    (hf : ∀ r ∈ D, 0<f r)
    (hd : ∀ r ∈ D, r.Prime ∧ Odd r ∧ sig (r^k)=q^(t r)*f r) :
    ∀ p ∈ D, (∀ r ∈ D, t r ≤ t p) →
      (∏ r ∈ D, q^(t r))^13*(f p)^d ≤ (2^u)^4*(q^(t p))^14*(∏ r ∈ D, f r)^80 ∧
      (∏ r ∈ D, q^(t r))^11*(f p)^d ≤ (2^u)^2*(q^(t p))^12*(∏ r ∈ D, f r)^80 := by
  induction D using Finset.strongInductionOn with
  | _ I ih =>
    intro p hp hmax
    let E := I.erase p
    let X := q^(t p)
    let B := ∏ r ∈ E, f r
    let T := ∏ r ∈ E, q^(t r)
    have hs : E ⊆ I := Finset.erase_subset _ _
    have hd0 : ∀ r ∈ E, r.Prime ∧ Odd r ∧ sig (r^k)=q^(t r)*f r :=
      fun r hr => hd r (hs hr)
    have hf0 : ∀ r ∈ E, 0<f r := fun r hr => hf r (hs hr)
    have hu : 0<X := pow_pos z.pq.pos _
    have hv := hf p hp
    have h0 : 0<B := Finset.prod_pos hf0
    have ht : T^13 ≤ (2^u)^4*X*(f p)^m*B^80 ∧ T^11 ≤ (2^u)^2*X*(f p)^m*B^80 := by
      rcases E.eq_empty_or_nonempty with h|h
      · have he : T=1 := by unfold T;rw [h,Finset.prod_empty]
        rw [he,one_pow,one_pow]
        constructor <;> exact Nat.succ_le_of_lt (by positivity)
      obtain ⟨r,hr,hm⟩ := Finset.exists_max_image E t h
      have h1 : T ≤ (q^(t r))^2*B^2 := by
        obtain ⟨Y,hY,hy⟩ := row_product z.pq z.oq z.hq z.h3 z.hk t f E hd0
        have hle : Y ≤ q^(t r) := by
          rcases hY with rfl|⟨v,hv',rfl⟩
          · exact pow_pos z.pq.pos _
          exact Nat.pow_le_pow_right z.pq.pos (hm v hv')
        exact hy.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle _))
      have h2 := ih E (Finset.erase_ssubset hp) hf0 hd0 r hr hm
      obtain ⟨pp,op,hpp⟩ := hd p hp
      obtain ⟨pr,orr,hrr⟩ := hd0 r hr
      have h3 := w.pair _ _ _ _ _ _ pp op pr orr (Finset.mem_erase.mp hr).1 (hmax r (hs hr)) hpp hrr
      have hrp := hf0 r hr
      have hrb : f r ≤ B := Finset.single_le_prod hf0 hr
      constructor
      · refine descend13 hrb (pow_pos hrp d) ?_ h1 h2.1 h3
        rw [← pow_mul,← pow_mul,← pow_add]
        exact Nat.pow_le_pow_right hrp w.hn
      refine descend11 hrb (pow_pos hrp d) ?_ h1 h2.2 h3
      rw [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right hrp w.hn'
    rw [← Finset.mul_prod_erase I (fun r => q^(t r)) hp,← Finset.mul_prod_erase I f hp]
    constructor
    · calc
        _ = T^13*(X^13*(f p)^d) := by unfold T X E;ring
        _ ≤ (2^u)^4*X*(f p)^m*B^80*(X^13*(f p)^d) := Nat.mul_le_mul_right _ ht.1
        _ = (2^u)^4*X^14*((f p)^d*(f p)^m)*B^80 := by ring
        _ = _ := by rw [← pow_add,w.hd];unfold X B E;ring
    calc
      _ = T^11*(X^11*(f p)^d) := by unfold T X E;ring
      _ ≤ (2^u)^2*X*(f p)^m*B^80*(X^11*(f p)^d) := Nat.mul_le_mul_right _ ht.2
      _ = (2^u)^2*X^12*((f p)^d*(f p)^m)*B^80 := by ring
      _ = _ := by rw [← pow_add,w.hd];unfold X B E;ring

private lemma Deep.pick (w : Deep q k m n u d) (z : Rule q k m0 n0 u0 A0 d0)
    (hf : ∀ r ∈ D, 0<f r)
    (hd : ∀ r ∈ D, r.Prime ∧ Odd r ∧ r<a ∧ s.factorization r=k ∧
      sig (r^k)=q^(t r)*f r) :
    ∃ p X g : ℕ, Cell a q s k p X g ∧ g ≤ ∏ r ∈ D, f r ∧
      X ≤ ∏ r ∈ D, q^(t r) ∧
      (∏ r ∈ D, q^(t r))^15*g^(240-2*m0) ≤ 2^(u0+u0)*X^17*(∏ r ∈ D, f r)^240 ∧
      (∏ r ∈ D, q^(t r))^13*g^d ≤ (2^u)^4*X^14*(∏ r ∈ D, f r)^80 ∧
      (∏ r ∈ D, q^(t r))^11*g^d ≤ (2^u)^2*X^12*(∏ r ∈ D, f r)^80 := by
  rcases D.eq_empty_or_nonempty with h|h
  · subst D
    refine ⟨1,1,1,⟨by decide,by decide,.inl ⟨rfl,rfl,rfl⟩⟩,by simp,by simp,?_,?_,?_⟩ <;>
      simp only [Finset.prod_empty,one_pow,mul_one] <;> exact Nat.succ_le_of_lt (by positivity)
  obtain ⟨p,hp,hm⟩ := Finset.exists_max_image D t h
  obtain ⟨pp,op,hpa,hk',he⟩ := hd p hp
  refine ⟨p,q^(t p),f p,⟨pow_pos z.pq.pos _,hf p hp,.inr ⟨pp,op,hpa,hk',⟨_,rfl⟩,he⟩⟩,
    Finset.single_le_prod hf hp,Finset.single_le_prod (f:=fun r => q^(t r))
      (fun _ _ => pow_pos z.pq.pos _) hp,?_,?_⟩
  · exact z.short hf (fun r hr =>
      ⟨(hd r hr).1,(hd r hr).2.1,(hd r hr).2.2.2.2⟩) p hp hm
  exact w.selected z hf (fun r hr =>
    ⟨(hd r hr).1,(hd r hr).2.1,(hd r hr).2.2.2.2⟩) p hp hm

private lemma deep2 (pq : q.Prime) (oq : Odd q) (hq : 7 ≤ q) (h3 : 3 ∣ q-1) :
    Deep q 2 18 60 230 62 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro p r i j g h pp op pr orr hne hji hp hr
  exact square_pair_deep pp op pr orr hne pq oq hq h3 hji hp hr

private lemma deep4 (pq : q.Prime) (hq : 7 ≤ q) (h3 : 3 ∣ q-1) : Deep q 4 12 38 350 68 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro p r i j g h pp op pr orr hne hji hp hr
  exact (Nat.pow_le_pow_right (pow_pos pq.pos j) (by decide : 17≤19)).trans
    ((outer19 pr orr pp op hne pq hq h3 hji hr hp).trans_eq (by ring))

end Empty.Wheel
open RedBOneOutsideHighValuationAux.Empty Empty.Wheel

set_option maxHeartbeats 2400000 in
lemma Data.wheelDeep {a b c q e s G : ℕ} (d : Data a b c q e s)
    (hq : 7 ≤ q) (h3 : 3 ∣ q-1) (hG : sig s=tailQ q s*G) :
    ∃ p r X Y g h : ℕ, Coupled a q s G p r X Y g h ∧
      (weight q s)^13*g^62*h^68 ≤ 2^2320*q^13*(X*Y)^14*G^80 ∧
      (weight q s)^11*g^62*h^68 ≤ 2^1160*q^11*(X*Y)^12*G^80 := by
  let f := fun p : ℕ => sig (p^s.factorization p)
  let t := fun p : ℕ => (f p).factorization q
  let g := fun p : ℕ => f p/q^(t p)
  let D := s.primeFactors
  have hf : ∀ p ∈ D, f p ≠ 0 := fun p hp =>
    (sig_pos (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)).ne'
  have hg : ∀ p, f p = q^(t p)*g p := fun p =>
    (Nat.mul_div_cancel' (Nat.ordProj_dvd (f p) q)).symm
  have hg0 : ∀ p ∈ D, 0 < g p := by
    intro p hp
    exact Nat.pos_of_ne_zero (by intro h;apply hf p hp;rw [hg p,h,mul_zero])
  have hs : sig s = ∏ p ∈ D, f p := by
    have h := ArithmeticFunction.IsMultiplicative.multiplicative_factorization
      (ArithmeticFunction.sigma 1) ArithmeticFunction.isMultiplicative_sigma d.ps.ne'
    rw [Nat.prod_factorization_eq_prod_primeFactors] at h
    simpa [sig, f, D, ArithmeticFunction.sigma_one_apply] using h
  have ht : tailQ q s = ∏ p ∈ D, q^(t p) := by
    unfold tailQ
    rw [hs,Nat.factorization_prod_apply hf,Finset.prod_pow_eq_pow_sum]
  have hgp : G = ∏ p ∈ D, g p := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < tailQ q s from pow_pos d.pq.pos _)
    rw [← hG,hs,ht,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p _ => hg p)
  let F := fun p : ℕ => s.factorization p=2
  let I := D.filter F
  let J := D.filter (fun p => ¬ F p)
  have hi : I ⊆ D := Finset.filter_subset _ _
  have hJ : J ⊆ D := Finset.filter_subset _ _
  have hJ4 : ∀ p ∈ J, s.factorization p=4 := fun p hp =>
    (d.tail_even (hJ hp)).resolve_left (Finset.mem_filter.mp hp).2
  have hsplit : G=(∏ p ∈ I, g p)*(∏ p ∈ J, g p) := hgp.trans
    (Finset.prod_filter_mul_prod_filter_not D F g).symm
  have hweight : weight q s=q*(∏ p ∈ I, q^(t p))*(∏ p ∈ J, q^(t p)) := by
    unfold weight
    rw [ht,← Finset.prod_filter_mul_prod_filter_not D F,mul_assoc]
  obtain ⟨p,X,u,hp,hu,hX,hx0,hx13,hx11⟩ :=
    (deep2 d.pq d.oq hq h3).pick (rule2 d.pq d.oq hq h3) (a:=a) (s:=s) (D:=I) (t:=t) (f:=g)
      (fun p hp => hg0 p (hi hp)) (by
        intro p hp
        have he : s.factorization p=2 := (Finset.mem_filter.mp hp).2
        refine ⟨Nat.prime_of_mem_primeFactors (hi hp),d.odd_s.of_dvd_nat
          (Nat.dvd_of_mem_primeFactors (hi hp)),(d.small p (hi hp)).1,he,?_⟩
        rw [← he]
        exact hg p)
  obtain ⟨r,Y,v,hr,hv,hY,hy0,hy13,hy11⟩ :=
    (deep4 d.pq hq h3).pick (rule4 d.pq d.oq hq h3) (a:=a) (s:=s) (D:=J) (t:=t) (f:=g)
      (fun p hp => hg0 p (hJ hp)) (by
        intro p hp
        refine ⟨Nat.prime_of_mem_primeFactors (hJ hp),d.odd_s.of_dvd_nat
          (Nat.dvd_of_mem_primeFactors (hJ hp)),(d.small p (hJ hp)).1,hJ4 p hp,?_⟩
        rw [← hJ4 p hp]
        exact hg p)
  refine ⟨p,r,X,Y,u,v,⟨hp,hr,(Nat.mul_le_mul hu hv).trans_eq hsplit.symm,?_,?_⟩,?_,?_⟩
  · rw [hweight,mul_assoc]
    exact (Nat.mul_le_mul hX hY).trans (Nat.le_mul_of_pos_left _ d.pq.pos)
  · have hx1 : (∏ p ∈ I, q^(t p))^15*u^140 ≤ 2^1480*X^17*(∏ p ∈ I, g p)^240 := by
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.hg (by decide :
        140 ≤ 240-2*31))).trans (hx0.trans (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide)))))
    rw [hweight,hsplit]
    calc
      _ = q^15*(((∏ p ∈ I, q^(t p))^15*u^140)*((∏ p ∈ J, q^(t p))^15*v^226)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul hx1 hy0)
      _ = _ := by ring
  · rw [hweight,hsplit]
    calc
      _ = q^13*(((∏ p ∈ I, q^(t p))^13*u^62)*((∏ p ∈ J, q^(t p))^13*v^68)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul hx13 hy13)
      _ = _ := by
        generalize (2:ℕ) = base
        ring
  rw [hweight,hsplit]
  calc
    _ = q^11*(((∏ p ∈ I, q^(t p))^11*u^62)*((∏ p ∈ J, q^(t p))^11*v^68)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul hx11 hy11)
    _ = _ := by
      rw [← pow_mul (2:ℕ) 230 2, ← pow_mul (2:ℕ) 350 2, show 230*2=460 by decide,
        show 350*2=700 by decide]
      generalize (2:ℕ) = base
      ring

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux PairBudget

namespace Empty.Coupled
open Outside
variable {a b c q e s G p r X Y g h i L U M T z α β j : ℕ}
  {u v : Exp} {A B : List Gate}

namespace Deep

def centered : Mix :=
  ⟨⟨0,0,0,0,11,0,0,0⟩,⟨0,0,11,11,0,0,0,1160⟩,
   ⟨0,0,0,68,0,62,0,0⟩,⟨11,80,12,0,12,0,0,0⟩⟩

def floorQ : Mix := ⟨⟨0,0,0,0,0,0,0,642⟩,empty,empty,⟨229,0,0,0,0,0,0,0⟩⟩
def budget := join (times 7 centered) (join (times 80 drow) (times 7 floorQ))
def fees := join g7 (times 7 (⟨empty,empty,⟨0,0,0,1,0,1,0,0⟩,⟨0,1,0,0,0,0,0,0⟩⟩ : Mix))

def charge (t : Mix) := (max (t.j.h-t.i.h) (t.j.r-t.i.r)+6)/7
def cost (s t : Gate) : Mix :=
  let m := join (times (17*s.n*t.n) budget) (join (times (12*t.d) s.row) (times (12*s.n) t.row))
  join m (times (charge m) fees)

def pair (A B : List Gate) := A.flatMap fun s =>
  if s.n=0 then [s.row] else B.map (cost s)

inductive Choice (z : ℕ) : List Gate → Prop
  | basic {A : List Gate} (h : First z A) : Choice z A
  | extra {A : List Gate} (h : ∀ {a b q s α β i T L G j U M p r X Y g h : ℕ},
       Inputs a b q s α β i T L G j z U M p r X Y g h →
       passed (Grid.params a b q α β i T L) (Coupled.extra q G Y h X g U M) A) : Choice z A

structure Known (u v : Exp) (z : ℕ) : Prop where
  hu : ∀ t, 0 < val u t
  hv : ∀ t, 0 < val v t
  one : ∀ {A}, Choice z A → passed u v A
  two : ∀ {B}, Second z B → passed u v B
  hd : Valid u v budget
  hf : Valid u v fees

def Available (u : Exp) (z : ℕ) := ∃ v, Known u v z

private lemma ok {m : Mix} (h : test m=true) : Drops m := by
  rcases m with ⟨_,_,⟨_,_,_,_,_,_,_,_⟩,⟨_,_,_,_,_,_,_,_⟩⟩
  simp only [test,decide_eq_true_eq] at h
  simp only [Drops,add,slack]
  congr 1 <;> omega

lemma sealClaims {R : List Mix} (d : Known u v z)
    (hr : R.all test=true) (h : ∃ m ∈ R, Valid u v m) : conclusions u R := by
  obtain ⟨m,hm,hv⟩ := h
  exact Grid.option_of_mem (List.mem_map.mpr ⟨m,hm,rfl⟩)
    (hv.accept d.hu d.hv (ok (List.all_eq_true.mp hr m hm)))

lemma Available.get (d : Available u z) (ha : Choice z A) (hb : Second z B)
    (ht : (pair A B).all test=true) : conclusions u (pair A B) := by
  obtain ⟨v,hv⟩ := d
  apply sealClaims hv ht
  obtain ⟨s,hs,h1⟩ := hv.one ha
  obtain ⟨t,ht,h2⟩ := hv.two hb
  by_cases h : s.n=0
  · exact ⟨s.row,List.mem_flatMap.mpr ⟨s,hs,by simp [h]⟩,h1⟩
  refine ⟨cost s t,List.mem_flatMap.mpr ⟨s,hs,?_⟩,?_⟩
  · simp only [h,↓reduceIte]
    exact List.mem_map.mpr ⟨t,ht,rfl⟩
  exact ((hv.hd.byNat (17*s.n*t.n)).plus
    ((h1.byNat (12*t.d)).plus (h2.byNat (12*s.n)))).plus (hv.hf.byNat _)

variable (w : Inputs a b q s α β i T L G j z U M p r X Y g h)
include w

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
lemma pay (he : (weight q s)^11*g^62*h^68 ≤ 2^1160*q^11*(X*Y)^12*G^80) :
    Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) budget := by
  have hx : Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) centered := by
    simp only [Valid,centered,val,Grid.params,extra,pow_zero,one_mul,mul_one]
    rw [w.d.hI]
    have hh := Nat.mul_le_mul_right ((q^α)^11*(q^β)^11) he
    simp only [weight,mul_pow] at hh ⊢
    generalize (2:ℕ)^1160 = v at hh ⊢
    convert hh using 1 <;> ring
  have hb : Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) floorQ := by
    simp only [Valid,floorQ,empty,val,Grid.params,extra,pow_zero,one_mul,mul_one]
    exact le_trans (by decide +kernel : 2^642 ≤ 7^229) (Nat.pow_le_pow_left w.d.h.hq _)
  have hm : Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) drow := by
    have hv := (lt_of_not_ge w.d.limit).le
    rw [mul_pow (q^3) G,← pow_mul q 3 7] at hv
    simpa only [Valid,drow,empty,val,Grid.params,extra,pow_zero,one_mul,mul_one,
      show (3:ℕ)*7=21 by decide,mul_comm,mul_left_comm,mul_assoc] using hv
  exact (hx.byNat 7).plus ((hm.byNat 80).plus (hb.byNat 7))

lemma establish (he : (weight q s)^11*g^62*h^68 ≤ 2^1160*q^11*(X*Y)^12*G^80) :
    Available (Grid.params a b q α β i T L) z := by
  have hone : ∀ {A}, Choice z A → passed (Grid.params a b q α β i T L) (extra q G Y h X g U M) A := by
    intro B hb
    cases hb with
    | basic hh => exact w.one hh
    | extra hh => exact hh w
  refine ⟨(extra q G Y h X g U M),?_,?_,hone,w.two,pay w he,?_⟩
  · have ha := w.d.h.pa.pos
    have hb := w.d.h.pb.pos
    have hq := w.d.h.pq.pos
    have hl := Nat.zero_lt_of_lt w.pay.hl
    have ht := w.ht
    intro t
    simp only [val,Grid.params]
    positivity
  · have hq := w.d.h.pq.pos
    have hG := w.d.hg
    have hx := w.pay.d.left.hx
    have hg := w.pay.d.left.hg
    have hy := w.pay.d.right.hx
    have hh := w.pay.d.right.hg
    have hu := w.hu
    have hm := w.hm
    intro t
    simp only [val,extra]
    positivity
  apply w.floor.plus
  apply Valid.byNat
  simpa only [Valid,empty,val,Grid.params,extra,pow_zero,pow_one,one_mul,mul_one,
    mul_comm,mul_left_comm,mul_assoc] using w.pay.d.budget

omit w in
theorem obtain_deep (d : Budget a b q s α β i L G j) (d0 : Data a b c q e s)
    (h3 : 3 ∣ q-1) (hz : z ≤ 2) (hb : a^z ∣ row b)
    (ds : Interpolation.Setup a b q α β i T L (2-z) 2) :
    Available (Grid.params a b q α β i T L) z := by
  obtain ⟨U,M,hu,hm,ht,hd,hU,hM⟩ := witness d hz hb ds.he
  obtain ⟨p,r,X,Y,g,h,hp,_,he⟩ := d0.wheelDeep d.h.hq h3 d.hG
  have hs : s ∣ G*(U*M*T) := by rw [←hd]; exact ⟨_,d.hbal.trans (mul_comm _ _)⟩
  have hT : T ∣ q^i+L := by rw [ds.he]; exact dvd_mul_left _ _
  have hw : weight q s ≤ q^i := by
    rw [d.hI]
    exact (Nat.le_mul_of_pos_right _ (pow_pos d.h.pq.pos _)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos d.h.pq.pos _))
  have pay : Supply a q s G p r X Y g h i L U M T :=
    ⟨hp,d.h.pq,by have := d.h.hl; omega,d.h.hlq,hs,hT,hw⟩
  exact establish (show Inputs a b q s α β i T L G j z U M p r X Y g h from
    ⟨d,pay,hu,hm,ht,hU,hM⟩) he

end Deep
end Empty.Coupled

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux SmallRows
namespace Empty.Wheel
namespace Deep
variable {p r q i j X Y g h T : ℕ}

set_option maxHeartbeats 950000 in
lemma step5 (d : Scene p r q i j X Y g h T) :
    Test p r X Y h 5 3 10 12 := by
  have ht := d.hT
  apply step d (m:=108) (-108+126*(T:ℤ)) (-108+54*(T:ℤ)+12*(T:ℤ)^2+4*(T:ℤ)^3) (by decide)
  · exact ⟨126,by ring⟩
  · norm_num
    omega
  · have h1 := pow_le_pow_right₀ (show (1:ℤ)≤T by omega) (show 1 ≤ 2 by decide)
    have h2 := pow_le_pow_right₀ (show (1:ℤ)≤T by omega) (show 2 ≤ 3 by decide)
    norm_num at *
    have hz : (T:ℤ)^3 = ((T^3 : ℕ):ℤ) := by simp
    omega
  · exact ⟨(2016+336*(T:ℤ)+64*(T:ℤ)^2),by ring⟩
  intro hP
  have he := dvd_mul_of_dvd_right hP (21609:ℤ)
  rw [show (21609:ℤ)*((4*(T:ℤ)-3)*(-108+54*(T:ℤ)+12*(T:ℤ)^2+4*(T:ℤ)^3))=(-466560:ℤ)+(-108+126*(T:ℤ))*(-69147+38178*(T:ℤ)+8526*(T:ℤ)^2+2744*(T:ℤ)^3) by ring] at he
  have hc : (-108+126*(T:ℤ)) ∣ (-466560:ℤ) := (dvd_add_left (dvd_mul_right _ _)).mp he
  have hs : 126*T-108 ∣ 466560 := by
    rw [← Int.natCast_dvd_natCast,show ((126*T-108:ℕ):ℤ)=(-108+126*(T:ℤ)) by omega]
    exact dvd_neg.mp hc
  have ht1 := Nat.le_of_dvd (by decide : 0<466560) hs
  omega

set_option maxHeartbeats 950000 in
lemma step7 (d : Scene p r q i j X Y g h T) :
    Test p r X Y h 7 5 14 24 := by
  have ht := d.hT
  apply step d (m:=1458) (-1458+1782*(T:ℤ)) (-1458+810*(T:ℤ)+216*(T:ℤ)^2+108*(T:ℤ)^3+60*(T:ℤ)^4+28*(T:ℤ)^5) (by decide)
  · exact ⟨1782,by ring⟩
  · norm_num
    omega
  · have h1 := pow_le_pow_right₀ (show (1:ℤ)≤T by omega) (show 1 ≤ 2 by decide)
    have h2 := pow_le_pow_right₀ (show (1:ℤ)≤T by omega) (show 2 ≤ 3 by decide)
    have h3 := pow_le_pow_right₀ (show (1:ℤ)≤T by omega) (show 3 ≤ 4 by decide)
    have h4 := pow_le_pow_right₀ (show (1:ℤ)≤T by omega) (show 4 ≤ 5 by decide)
    norm_num at *
    have hz : (T:ℤ)^5 = ((T^5 : ℕ):ℤ) := by simp
    omega
  · exact ⟨(256608+71280*(T:ℤ)+28512*(T:ℤ)^2+11088*(T:ℤ)^3+3136*(T:ℤ)^4),by ring⟩
  intro hP
  have he := dvd_mul_of_dvd_right hP (143496441:ℤ)
  rw [show (143496441:ℤ)*((4*(T:ℤ)-3)*(-1458+810*(T:ℤ)+216*(T:ℤ)^2+108*(T:ℤ)^3+60*(T:ℤ)^4+28*(T:ℤ)^5))=(-21695547384:ℤ)+(-1458+1782*(T:ℤ))*(-445369671+268805790*(T:ℤ)+73435626*(T:ℤ)^2+36607824*(T:ℤ)^3+19941042*(T:ℤ)^4+9018856*(T:ℤ)^5) by ring] at he
  have hc : (-1458+1782*(T:ℤ)) ∣ (-21695547384:ℤ) := (dvd_add_left (dvd_mul_right _ _)).mp he
  have hs : 1782*T-1458 ∣ 21695547384 := by
    rw [← Int.natCast_dvd_natCast,show ((1782*T-1458:ℕ):ℤ)=(-1458+1782*(T:ℤ)) by omega]
    exact dvd_neg.mp hc
  have ht1 := Nat.le_of_dvd (by decide : 0<21695547384) hs
  omega


end Deep
namespace GateProof
open PairBudget Grid Grid.Packed

def groups : List (List Row) := [[(⟨0,0,0,0,0,5,0,0⟩,⟨0,0,0,0,1,0,0,2⟩),(⟨1,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,5,0,9⟩),(⟨0,0,0,0,0,1,0,0⟩,⟨0,0,0,3,0,0,0,9⟩)],[(⟨10,0,0,0,0,0,0,0⟩,⟨0,0,0,14,11,0,0,56⟩),(⟨0,2,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,3⟩),(⟨0,1,0,0,0,0,0,0⟩,⟨0,0,0,3,0,0,0,12⟩)],[(⟨0,1,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,12⟩),(⟨1,0,0,0,0,0,0,0⟩,⟨0,1,0,1,1,0,0,10⟩),(⟨1,0,0,0,0,0,0,0⟩,⟨0,3,0,3,0,1,0,10⟩),(⟨0,5,0,0,0,0,0,0⟩,⟨0,1,0,1,1,0,0,10⟩),(⟨0,5,0,0,0,0,0,0⟩,⟨0,3,0,3,0,1,0,10⟩)],[(⟨0,1,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,2⟩),(⟨1,0,0,0,0,0,0,0⟩,⟨0,1,0,1,1,0,0,12⟩),(⟨1,0,0,0,0,0,0,0⟩,⟨0,4,0,4,0,1,0,12⟩),(⟨0,6,0,0,0,0,0,0⟩,⟨0,1,0,1,1,0,0,12⟩),(⟨0,6,0,0,0,0,0,0⟩,⟨0,4,0,4,0,1,0,12⟩)],[(⟨0,1,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,24⟩),(⟨1,0,0,0,0,0,0,0⟩,⟨0,1,0,1,1,0,0,14⟩),(⟨1,0,0,0,0,0,0,0⟩,⟨0,5,0,5,0,1,0,14⟩),(⟨0,7,0,0,0,0,0,0⟩,⟨0,1,0,1,1,0,0,14⟩),(⟨0,7,0,0,0,0,0,0⟩,⟨0,5,0,5,0,1,0,14⟩)],[(⟨0,1,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,6⟩),(⟨1,0,0,0,0,0,0,0⟩,⟨0,1,0,1,1,0,0,18⟩),(⟨1,0,0,0,0,0,0,0⟩,⟨0,8,0,8,0,1,0,18⟩),(⟨0,10,0,0,0,0,0,0⟩,⟨0,1,0,1,1,0,0,18⟩),(⟨0,10,0,0,0,0,0,0⟩,⟨0,8,0,8,0,1,0,18⟩)],[(⟨0,0,0,0,0,13,0,0⟩,⟨0,0,0,0,1,0,0,2⟩),(⟨1,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,13,0,21⟩),(⟨0,0,0,0,0,1,0,0⟩,⟨0,0,0,7,0,0,0,21⟩)],[(⟨0,1,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,2⟩),(⟨1,0,0,0,0,0,0,0⟩,⟨0,1,0,1,1,0,0,8⟩),(⟨1,0,0,0,0,0,0,0⟩,⟨0,2,0,2,0,1,0,8⟩),(⟨0,4,0,0,0,0,0,0⟩,⟨0,1,0,1,1,0,0,8⟩),(⟨0,4,0,0,0,0,0,0⟩,⟨0,2,0,2,0,1,0,8⟩)]]
def initialRows : List Test := [weak (⟨0,1,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,1⟩),weak (⟨0,1,0,1,0,0,0,0⟩,⟨0,0,0,0,0,2,0,1⟩),weak (⟨0,0,0,0,0,2,0,0⟩,⟨0,1,0,1,0,0,0,0⟩),weak (⟨0,0,0,0,3,0,0,40⟩,⟨2,0,0,0,0,0,0,0⟩)]

set_option maxRecDepth 30000 in
def proof : Plan :=
  (.fork 1 1
(.fork 0 0
(.fork 2 3
(.fork 3 3
(.fork 4 3
(.fork 5 2
(.done 6 [0x2810c2030a3e31f82ce0c7,0x4021a20ec62c8b72059e0c8,0x20b0c2098c3a05382920c7])
(.done 5 [545488963,0xc420c90380c4,8320,218660931,0x8420b5072044]))
(.done 4 [478396483,0x83b0bc07a044,0x61cc28c2da0780c5,8320,0x83a83615a044]))
(.done 3 [1627848772,590448885112901,6901156219666628,8320,421125529667]))
(.done 2 [2784012230724,0x14b89320d781801c7,0x145c497814907401c8,8320,344075788355]))
(.fork 0 2
(.done 7 [0x20142c0442118a1f16089,0x50282c242d0220044403c4208a,0x584844142d0245046603ebe08a,0x8101a142c053c1e7a089,0x28142c045211c41fb8089])
(.done 0 [8384,0x14609320540480207,8320])))
(.done 1 [0x1831c06184941c7,8320,822722628]))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
lemma check : run groups (rev (⟨0,17,0,0,0,0,0,0⟩,⟨0,0,0,87,2,0,0,230⟩)::initialRows) proof=true := by decide +kernel

set_option maxHeartbeats 3000000 in
lemma finish {p r q i j X Y g h T : ℕ} (d : Deep.Scene p r q i j X Y g h T)
    (hg : 0<g) (hy : Y≤2*p) (hb : Y*h ≤ 2*r^2) (hr : r^2≤Y*h)
    (ha : 2^40*p^3 ≤ X^2)
    (hs : X^10 ≤ 2^56*p^11*h^14 ∨ Y^2 ≤ 2^3*p ∨ Y ≤ 2^12*h^3)
    (hc : r^5 ≤ 2^2*p ∨ X ≤ 2^9*r^5 ∨ r ≤ 2^9*h^3)
    (hz : r^13 ≤ 2^2*p ∨ X ≤ 2^21*r^13 ∨ r ≤ 2^21*h^7) :
    Y^17 ≤ 2^230*p^2*h^87 := by
  let u : Exp := ⟨X,Y,g,h,p,r,1,2⟩
  have hu : ∀ t, 0 < val u t := by
    have hx : 0<X := by rw [d.hX];exact pow_pos d.pq.pos _
    have hy0 : 0<Y := by rw [d.hY];exact pow_pos d.pq.pos _
    have hp0 := d.hp
    have hr0 := d.hr
    have hh := d.hh
    intro t
    simp only [u,val]
    positivity
  have hr0 : Ready u groups := by
    unfold groups
    refine groupCons ?_ (groupCons ?_ (groupCons ?_ (groupCons ?_ (groupCons ?_ (groupCons ?_ (groupCons ?_ (groupCons ?_ (by simp [Ready]))))))))
    · simpa only [u,Deep.Test,options,PairBudget.cmp,val,pow_zero,pow_one,mul_pow,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using hc
    · simpa only [u,Deep.Test,options,PairBudget.cmp,val,pow_zero,pow_one,mul_pow,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using hs
    · simpa only [u,Deep.Test,options,PairBudget.cmp,val,pow_zero,pow_one,mul_pow,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using Deep.step5 d
    · simpa only [u,Deep.Test,options,PairBudget.cmp,val,pow_zero,pow_one,mul_pow,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using Deep.step6 d
    · simpa only [u,Deep.Test,options,PairBudget.cmp,val,pow_zero,pow_one,mul_pow,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using Deep.step7 d
    · simpa only [u,Deep.Test,options,PairBudget.cmp,val,pow_zero,pow_one,mul_pow,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using Deep.step10 d
    · simpa only [u,Deep.Test,options,PairBudget.cmp,val,pow_zero,pow_one,mul_pow,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using hz
    · simpa only [u,Deep.Test,options,PairBudget.cmp,val,pow_zero,pow_one,mul_pow,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using Deep.step4 d
  have hr1 : Terms u initialRows := by
    unfold initialRows
    refine rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (by simp [Terms]))))
    · simpa only [u,Deep.Test,options,PairBudget.cmp,val,pow_zero,pow_one,mul_pow,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using hy
    · simpa only [u,Deep.Test,options,PairBudget.cmp,val,pow_zero,pow_one,mul_pow,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using hb
    · simpa only [u,Deep.Test,options,PairBudget.cmp,val,pow_zero,pow_one,mul_pow,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using hr
    · simpa only [u,Deep.Test,options,PairBudget.cmp,val,pow_zero,pow_one,mul_pow,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ha
  simpa only [u,Deep.Test,options,PairBudget.cmp,val,pow_zero,pow_one,mul_pow,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using (closeGrid hu hr0 hr1 proof check)

end GateProof
end Empty.Wheel

namespace Empty.Coupled
open PairBudget Outside

variable {a b q s G p r X Y g h i L U M T z α β j : ℕ} {u v : Exp}

def xDeep (b : Bool) : List Gate :=
  [clipRow b 2 3 40 0,clipRow b 1 1 12 4,selfGate 17 (compareX b 17 2 230 87),
    selfGate 1 (compareX b 1 0 12 3)]

set_option maxHeartbeats 2200000 in
private lemma rootDeep {B t : ℕ} (d : Cell a q s 2 p X g)
    (ha : 0<a) (hb : a ≤ B) (ob : Odd B)
    (pq : q.Prime) (hq : 7 ≤ q) (hB : q^t ∣ row B) :
    (q^t)^2 ≤ 2^40*B^3 ∨ q^t ≤ 2^12*B*g^4 ∨ X^17 ≤ 2^230*B^2*g^87 := by
  have hg := d.hg
  have hb0 := ha.trans_le hb
  rcases le_or_gt ((q^t)^2) (2^40*B^3) with hA|hA
  · exact .inl hA
  right
  rcases le_or_gt (q^t) (2^12*B*g^4) with hC|hC
  · exact .inl hC
  right
  rcases d.witness with h|⟨r,k,pr,hr,hra,he,hs,_⟩
  · rw [h,one_pow]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [he] at hs ⊢
  by_cases hk : k=0
  · rw [hk,pow_zero,one_pow]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hv : row r=q^k*g := by
    rw [← hs,sig_pp pr]
    simp [Finset.sum_range_succ,row]
    ring
  have hl := hra.trans_le hb
  have hd : q^k ∣ row r := ⟨_,hv⟩
  have hkt : k ≤ t := by
    by_contra! h
    have := common_row_sum hl pq hq ((pow_dvd_pow q h.le).trans hd) hB
    have := Nat.le_mul_of_pos_right (2^12*B) (pow_pos hg 4)
    omega
  have hy : q^k ≤ 2*B :=
    (common_row_sum hl pq hq hd ((pow_dvd_pow _ hkt).trans hB)).trans (by omega)
  have hr3 : 3 ≤ r := by
    obtain ⟨b,hb⟩ := hr
    have := pr.two_le
    omega
  have hdual := (Dual.restrict pr hr ob hl pq hq hv hB hg).imp_right
    (fun h => h.resolve_left hC.not_ge)
  obtain ⟨w,hw⟩ := hB
  have hw0 : 0<w := Nat.pos_of_ne_zero (by
    intro h
    rw [h,mul_zero] at hw
    unfold row at hw
    omega)
  have ds : Wheel.Deep.Scene B r q t k (q^t) (q^k) w g (row r) :=
    ⟨pq,hq,Nat.pos_of_ne_zero hk,hkt,hb0,pr.pos,by unfold row;omega,rfl,rfl,hw,rfl,hv,hg⟩
  exact Wheel.GateProof.finish ds hw0 hy (by rw [← hv];exact (row_bound hr3).le)
    (by rw [← hv];unfold row;omega) hA.le hdual
    (square_step_3 pq hq (show q^t ∣ row B from ⟨w,hw⟩) hb0 hr3 hv)
    (square_step_7 pq hq (show q^t ∣ row B from ⟨w,hw⟩) hb0 hr3 hv)

private lemma hereG {A : List Gate} {m : Gate} (h : Valid u v m.row) : passed u v (m::A) :=
  ⟨m,List.mem_cons_self,h⟩

private lemma thereG {A : List Gate} {m : Gate} (h : passed u v A) : passed u v (m::A) := by
  obtain ⟨t,ht,hd⟩ := h
  exact ⟨t,List.mem_cons_of_mem _ ht,hd⟩

namespace Inputs

variable (w : Inputs a b q s α β i T L G j z U M p r X Y g h)
include w

private lemma deepRoot (side : Bool) :
    Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) (compareRow side 2 3 40 0) ∨ Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) (compareRow side 1 1 12 4) ∨
      Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) (compareX side 17 2 230 87) := by
  have d := w.d.h
  cases side
  · simpa only [Valid,compareRow,compareX,ev,empty,val,Grid.params,extra,pow_zero,pow_one,
      one_mul,mul_one,Bool.false_eq_true,ite_false,mul_comm,mul_left_comm,mul_assoc] using
      rootDeep w.pay.d.left d.pa.pos le_rfl d.oa d.pq d.hq d.hA
  simpa only [Valid,compareRow,compareX,ev,empty,val,Grid.params,extra,pow_zero,pow_one,
    one_mul,mul_one,ite_true,mul_comm,mul_left_comm,mul_assoc] using
    rootDeep w.pay.d.left d.pa.pos d.hab.le d.ob d.pq d.hq d.hB

lemma deep_gate (side : Bool) : passed (Grid.params a b q α β i T L) (extra q G Y h X g U M) (xDeep side) := by
  have hv : Valid (Grid.params a b q α β i T L) (extra q G Y h X g U M) xpay := by
    simp only [Valid,xpay,empty,val,Grid.params,extra,pow_zero,pow_one,one_mul,mul_one]
    exact (Nat.le_mul_of_pos_right g w.pay.d.right.hg).trans w.pay.d.budget
  rcases w.deepRoot side with ht|ht|ht
  · apply hereG
    exact (ht.byNat 7).plus ((w.floor.plus (hv.byNat 7)).byNat 0)
  · apply thereG
    apply hereG
    exact (ht.byNat 7).plus ((w.floor.plus (hv.byNat 7)).byNat 4)
  apply thereG
  apply thereG
  apply hereG
  exact ht.byNat 119

end Inputs
end Empty.Coupled
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Empty.Grid.Single
variable {a b q α β i T L S K E j γ H I V D F X R Y M : ℕ}

private lemma inv_row (hd : M ∣ H) (hr : M ∣ row b) (he : b*D=1+H*L) :
    M ∣ row D := by
  apply (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd L) (b*D+D+1))).mp
  rw [show row D+H*L*(b*D+D+1) = row b*D^2 by
    unfold row
    linarith only [congrArg (fun t => t*(b*D+D+1)) he]]
  exact dvd_mul_of_dvd_left hr _

set_option maxHeartbeats 800000 in
private lemma lift_base (ha : M ∣ row a) (hi : M ∣ I)
    (he : a*F*(1+H*L)^2 = Y+D*I) :
    M ∣ Y^2+Y*F+F^2+2*H*L*(Y*F+2*F^2)+
      H^2*(Y*F*L^2+F^2*(6*L^2+4*H*L^3+H^2*L^4)) := by
  have hd : M ∣ (Y+D*I)^2+(Y+D*I)*F*(1+H*L)^2+F^2*(1+H*L)^4 := by
    rw [←he,show (a*F*(1+H*L)^2)^2+a*F*(1+H*L)^2*F*(1+H*L)^2+F^2*(1+H*L)^4 =
      row a*(F^2*(1+H*L)^4) by unfold row;ring]
    exact dvd_mul_of_dvd_left ha _
  apply (Nat.dvd_add_left
    (dvd_mul_of_dvd_left hi (D*(2*Y+D*I+F*(1+H*L)^2)))).mp
  convert hd using 1
  ring

private lemma first_digit (ha : M ∣ row a) (hi : M ∣ I)
    (hh : M ∣ H) (he : a*F*(1+H*L)^2 = Y+D*I) :
    M ∣ Y^2+Y*F+F^2 := by
  have ht := lift_base ha hi he
  have hu := (Nat.dvd_add_left
    (dvd_mul_of_dvd_left (hh.trans (dvd_pow_self H (by decide : (2:ℕ) ≠ 0))) _)).mp ht
  exact (Nat.dvd_add_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh 2) _) _)).mp hu

private lemma second_digit (hh : 0<H) (hf : 0<F) (hy : F ≤ D*L)
    (ha : H^2 ∣ row a) (hi : H^2 ∣ I)
    (he : a*F*(1+H*L)^2 = D*L+D*I) :
    H^2 ≤ 6*D^3*L^2 ∨ H ≤ 4*F^2*D*L := by
  have ht := lift_base ha hi he
  have hu := (Nat.dvd_add_left (dvd_mul_right (H^2) _)).mp ht
  have hz : H ∣ H^2 := dvd_pow_self H (by decide)
  obtain ⟨g,hg⟩ := first_digit (hz.trans ha) (hz.trans hi) (dvd_refl H) he
  rw [hg,show H*g+2*H*L*(D*L*F+2*F^2)=H*(g+2*L*(D*L*F+2*F^2)) by ring,sq H] at hu
  have hd := Nat.dvd_of_mul_dvd_mul_left hh hu
  have hm : H ∣ D*g+2*F^2*(D*L-F) := by
    apply (Nat.dvd_add_left (dvd_mul_right H (2*F*g))).mp
    rw [show D*g+2*F^2*(D*L-F)+H*(2*F*g) = D*(g+2*L*(D*L*F+2*F^2)) by
      linarith only [congrArg (fun t => 2*F*t) hg,
        congrArg (fun t => 2*F^2*t) (Nat.sub_add_cancel hy)]]
    exact dvd_mul_of_dvd_right hd D
  have hd0 : 0<D := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at hy;omega)
  have hg0 : 0<g := by
    have : 0<F^2 := by positivity
    by_contra! h
    rw [show g=0 by omega,mul_zero] at hg
    omega
  have hm' := Nat.le_of_dvd (show 0<D*g+2*F^2*(D*L-F) by positivity) hm
  by_cases h : H ≤ 2*D*g
  · left
    have hv : H*g ≤ 3*(D*L)^2 := by
      linarith only [hg,Nat.mul_le_mul_left (D*L) hy,Nat.pow_le_pow_left hy 2]
    linarith only [Nat.mul_le_mul_left H h,Nat.mul_le_mul_left D hv]
  right
  linarith only [h,hm',Nat.mul_le_mul_left (2*F^2) (Nat.sub_le (D*L) F)]

private lemma inverse_size (hd : 0<D) (hl : 0<L)
    (hr : R ∣ row b) (he : b*D=1+H*L) (hc : R ∣ H ∨ H ∣ R) :
    R ≤ 3*D^2 ∨ b ≤ 4*D*L := by
  have hrow : row D ≤ 3*D^2 := by unfold row;nlinarith
  rcases hc with hc|hc
  · exact .inl ((Nat.le_of_dvd (by unfold row;omega) (inv_row hc hr he)).trans hrow)
  right
  have hH := (Nat.le_of_dvd (by unfold row;omega) (inv_row (dvd_refl H) (hc.trans hr) he)).trans hrow
  apply Nat.le_of_mul_le_mul_right _ hd
  linarith only [he,Nat.mul_le_mul_right L hH,Nat.one_le_iff_ne_zero.mpr
    (show D^2*L ≠ 0 by positivity)]

set_option maxHeartbeats 1800000 in
private lemma geom_b (u : Single a b q α β i T L)
    (ht : T ≤ L) (hD : 0<D) (hT : T=D*F) (hg : 3*γ ≤ i)
    (he : b*D=1+q^γ*L) :
    (q^α ≤ 2^2*T^2*L^2 ∨ b ≤ 2^3*T*L^3) ∧
    (a ≤ 2^4*T^2*L ∨ q^α*L^2 ≤ b^2*T^2 ∨
      b^2 ≤ 2^8*T*L^4 ∨ b*q^β ≤ 2^5*T^2*L^2) := by
  have hl : 0<L := by have := u.h.hl;omega
  have ht0 : 0<T := by have := u.ht;omega
  have hf : 0<F := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hT;omega)
  have hdt := (Nat.le_mul_of_pos_right D hf).trans_eq hT.symm
  have hft := (Nat.le_mul_of_pos_left F hD).trans_eq hT.symm
  have hy : F ≤ D*L := (hft.trans ht).trans (Nat.le_mul_of_pos_left _ hD)
  have ha : a*F*(1+q^γ*L)^2=D*L+D*q^i := by
    rw [←he]
    have h := u.ds.he
    rw [pow_one,hT] at h
    linarith only [congrArg (fun t => D*t) h]
  have hq := u.h.pq.pos
  have hp := pow_pos hq γ
  have h1 : b*D ≤ 2*q^γ*L := by linarith only [he,(show 1 ≤ q^γ*L from Nat.mul_pos hp hl)]
  constructor
  · rcases le_total α γ with hx|hx
    · have hd := first_digit u.h.hA (pow_dvd_pow q (by omega : α ≤ i)) (pow_dvd_pow q hx) ha
      left
      have hs := Nat.le_of_dvd (by positivity) hd
      linarith only [hs,Nat.pow_le_pow_left hy 2,Nat.mul_le_mul_left (D*L) hy,
        Nat.mul_le_mul_right (L^2) (Nat.pow_le_pow_left hdt 2),Nat.zero_le (T^2*L^2)]
    have hd := first_digit ((pow_dvd_pow q hx).trans u.h.hA)
      (pow_dvd_pow q (by omega : γ ≤ i)) (dvd_refl _) ha
    right
    have hs := Nat.le_of_dvd (by positivity) hd
    have hh : q^γ ≤ 3*(D*L)^2 := by
      linarith only [hs,Nat.pow_le_pow_left hy 2,Nat.mul_le_mul_left (D*L) hy]
    apply Nat.le_of_mul_le_mul_right _ hD
    linarith only [h1,Nat.mul_le_mul_right L hh,Nat.mul_le_mul_right (D*L^3) hdt,
      Nat.zero_le (D*T*L^3)]
  rcases le_total α (γ*2) with hx|hx
  · right;left
    have h := Nat.mul_le_mul_right (L^2) (Nat.pow_le_pow_right hq hx)
    rw [pow_mul] at h
    linarith only [h,Nat.pow_le_pow_left (show q^γ*L ≤ b*D by omega) 2,
      Nat.mul_le_mul_left (b^2) (Nat.pow_le_pow_left hdt 2)]
  have h2 : (q^γ)^2 ∣ row a := by rw [←pow_mul];exact (pow_dvd_pow q hx).trans u.h.hA
  have h3 : (q^γ)^2 ∣ q^i := by rw [←pow_mul];exact pow_dvd_pow q (by omega)
  rcases second_digit hp hf hy h2 h3 ha with hv|hv
  · right;right;left
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hD 2)
    linarith only [Nat.pow_le_pow_left h1 2,Nat.mul_le_mul_right (L^2) hv,
      Nat.mul_le_mul_right (D^2*L^4) hdt,Nat.zero_le (T*L^4*D^2)]
  have hR := inverse_size hD hl u.h.hB he
    ((le_total β γ).imp (pow_dvd_pow q) (pow_dvd_pow q))
  rcases hR with hR|hR
  · right;right;right
    have hb : b ≤ 8*F^2*L^2 := by
      apply Nat.le_of_mul_le_mul_right _ hD
      linarith only [h1,Nat.mul_le_mul_right L hv]
    rw [hT]
    linarith only [Nat.mul_le_mul hb hR,Nat.zero_le (F^2*L^2*D^2)]
  left
  have hdt' := hdt.trans (by simpa using Nat.pow_le_pow_right ht0 (by decide : 1≤2))
  linarith only [u.h.hab,hR,Nat.mul_le_mul_right L hdt',Nat.zero_le (T^2*L)]

set_option maxHeartbeats 1600000 in
private lemma geom_base (u : Single a b q α β i T L) (ht : T ≤ L)
    (hg : 3*γ ≤ i) (hv : V=1+q^γ*L) (hd : V ∣ a*b*T) :
    (a ≤ 2^4*T^2*L ∨ q^α ≤ 2^2*T^2) ∨
    (q^α ≤ 2^2*T^2*L^2 ∨ b ≤ 2^3*T*L^3) ∧
    (a ≤ 2^4*T^2*L ∨ q^α*L^2 ≤ b^2*T^2 ∨
      b^2 ≤ 2^8*T*L^4 ∨ b*q^β ≤ 2^5*T^2*L^2) := by
  have ht0 : 0<T := by have := u.ht;omega
  have hl := ht0.trans_le ht
  have ha := u.h.pa.pos
  have hb := u.h.pb.pos
  have hq := u.h.pq.pos
  have hp := pow_pos hq γ
  have hv' : T<V := by have := Nat.le_mul_of_pos_left L hp;omega
  have hv0 := ht0.trans hv'
  have both (h : a*b ∣ V) : a ≤ 2^4*T^2*L := by
    have h1 : a*b ≤ 2*q^γ*L := by
      have hx := Nat.le_of_dvd hv0 h
      linarith only [hv,hx,(show 1 ≤ q^γ*L from Nat.mul_pos hp hl)]
    have h2 : (q^γ)^3 ≤ a*b^2*T := by
      have he := u.ds.he
      rw [pow_one] at he
      rw [←pow_mul,mul_comm γ]
      exact (Nat.pow_le_pow_right hq hg).trans (by omega)
    have h3 : a^3 ≤ 8*T*L^3 := by
      apply Nat.le_of_mul_le_mul_right _ (show 0<a*b^2 by positivity)
      linarith only [Nat.pow_le_pow_left h1 3,Nat.mul_le_mul_right (L^3) h2,
        Nat.mul_le_mul_left (a^3*b^2) u.h.hab.le]
    by_contra! hrev
    apply (Nat.pow_lt_pow_left hrev (by decide : 3 ≠ 0)).not_ge
    linarith only [h3,Nat.mul_le_mul_right (L^3)
      (show T ≤ T^6 by simpa using Nat.pow_le_pow_right ht0 (by decide : 1 ≤ 6)),
      Nat.zero_le (T^6*L^3)]
  by_cases hA : a ∣ V
  · left
    obtain ⟨D,hD⟩ := hA
    have hD0 : 0<D := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hD;omega)
    by_cases hB : b ∣ D
    · exact .inl (both (by rw [hD];exact mul_dvd_mul (dvd_refl a) hB))
    have hDT : D ∣ T := by
      rw [hD,mul_assoc] at hd
      exact (u.h.pb.coprime_iff_not_dvd.mpr hB).symm.dvd_of_dvd_mul_left
        (Nat.dvd_of_mul_dvd_mul_left ha hd)
    have hdt := Nat.le_of_dvd ht0 hDT
    have hv := inverse_size hD0 hl u.h.hA (hD.symm.trans hv)
      ((le_total α γ).imp (pow_dvd_pow q) (pow_dvd_pow q))
    rcases hv with hx|hx
    · right;linarith only [hx,Nat.pow_le_pow_left hdt 2,Nat.zero_le (T^2)]
    left
    linarith only [hx,Nat.mul_le_mul_right L (hdt.trans (Nat.le_mul_of_pos_right T ht0)),
      Nat.zero_le (T^2*L)]
  right
  rw [mul_assoc] at hd
  have hBT := (u.h.pa.coprime_iff_not_dvd.mpr hA).symm.dvd_of_dvd_mul_left hd
  have hB : b ∣ V := by
    by_contra hn
    have htv := (u.h.pb.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left hBT
    exact hv'.not_ge (Nat.le_of_dvd ht0 htv)
  obtain ⟨D,hD⟩ := hB
  have hD0 : 0<D := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hD;omega)
  rw [hD] at hBT
  obtain ⟨F,hF⟩ := Nat.dvd_of_mul_dvd_mul_left hb hBT
  exact geom_b u ht hD0 hF hg (hD.symm.trans hv)

lemma geom (u : Single a b q α β i T L) (d : Budget a b q S α β i L K j)
    (ht : T ≤ L) :
    (a ≤ 2^4*T^2*L ∨ q^α ≤ 2^2*T^2 ∨ q^α ≤ 2^2*T^2*L^2 ∨ b ≤ 2^3*T*L^3) ∧
    (a ≤ 2^4*T^2*L ∨ q^α ≤ 2^2*T^2 ∨ q^α*L^2 ≤ b^2*T^2 ∨
      b^2 ≤ 2^8*T*L^4 ∨ b*q^β ≤ 2^5*T^2*L^2) := by
  have hn : ¬ b ∣ row a := by
    intro h
    exact u.h.hrec h (by simpa using u.toSimpleOne.hrow)
  obtain ⟨γ,E,hg,hv,hE⟩ := d.shape
  obtain ⟨W,hW⟩ := hE hn
  have he := u.ds.he
  rw [pow_one] at he
  rw [hW] at hv
  have hd : 1+q^γ*L ∣ a*b*T := by
    refine ⟨W,Nat.eq_of_mul_eq_mul_left u.h.pb.pos ?_⟩
    linarith only [he,hv]
  rcases geom_base u ht hg rfl hd with (h|h)|⟨h1,h2⟩
  · exact ⟨.inl h,.inl h⟩
  · exact ⟨.inr (.inl h),.inr (.inl h)⟩
  refine ⟨.inr (.inr h1),?_⟩
  exact h2.imp_right Or.inr

end Empty.Grid.Single
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Empty.Grid
variable {a b q α β i T L U F K z P j : ℕ}

namespace Single

structure Side (a q α i L U : ℕ) : Prop where
  ha : 11 ≤ a
  pq : q.Prime
  hq : 7 ≤ q
  hl : 0<L
  ho : Odd L
  hu : 0<U
  hA : row a=q^α*U
  hi : a ∣ q^i+L

namespace Side

private lemma norm_aux (hA : U ∣ row a) (hu : U ∣ F) (hk : 0<K)
    (hz : a*z=K+F) : U ≤ 4*K^2 ∨ U ≤ 4*z^2 := by
  have hd : U ∣ K^2+K*z+z^2 := by
    apply (Nat.dvd_add_left (dvd_mul_of_dvd_left hu (2*K+F+z))).mp
    rw [show K^2+K*z+z^2+F*(2*K+F+z)=row a*z^2 by
      unfold row
      linarith only [congrArg (fun x => x^2) hz,congrArg (fun x => x*z) hz]]
    exact dvd_mul_of_dvd_left hA _
  have h := Nat.le_of_dvd (show 0<K^2+K*z+z^2 by positivity) hd
  rcases le_total K z with ht|ht
  · right
    linarith only [h,Nat.pow_le_pow_left ht 2,Nat.mul_le_mul_right z ht,Nat.zero_le (z^2)]
  left
  linarith only [h,Nat.pow_le_pow_left ht 2,Nat.mul_le_mul_left K ht,Nat.zero_le (K^2)]

private lemma norm_shift (ha : 11 ≤ a) (hA : U ∣ row a) (hu : U ∣ F)
    (hk : 0<K) (hf : 0<F) (hd : a ∣ K+F) :
    (a ≤ 2*K ∨ a ≤ 2*F) ∧ (U ≤ 4*K^2 ∨ a^2*U ≤ 16*F^2) := by
  obtain ⟨z,hz⟩ := hd
  have hz0 : 0<z := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hz;omega)
  have := Nat.le_mul_of_pos_right a hz0
  refine ⟨by omega,?_⟩
  rcases norm_aux hA hu hk hz.symm with ht|ht
  · exact .inl ht
  rcases le_total K F with h|h
  · right
    linarith only [Nat.pow_le_pow_left (show a*z ≤ 2*F by omega) 2,Nat.mul_le_mul_left (a^2) ht]
  left
  have hz1 : z ≤ K := by linarith only [hz,Nat.mul_le_mul_right z ha,h,Nat.zero_le z]
  linarith only [ht,Nat.pow_le_pow_left hz1 2]

variable (d : Side a q α i L U)
include d

lemma row_low : a^2 ≤ q^α*U := by rw [← d.hA];unfold row;omega

lemma row_high : q^α*U ≤ 2*a^2 := d.hA.symm.trans_le (row_bound (by have := d.ha;omega)).le

lemma bound (j : ℕ) : (q^α)^j*(L*U^j) ≤ 2^j*L*a^(2*j) := by
  calc
    _ = L*(q^α*U)^j := by rw [mul_pow];ring
    _ ≤ L*(2*a^2)^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left d.row_high _)
    _ = _ := by rw [mul_pow,pow_mul];ring

lemma shift_ge (hj : j*α ≤ i) :
    ∃ K : ℕ, 0<K ∧ q^i=K*(q^α)^j ∧ a ∣ K+L*U^j := by
  let K := q^(i-j*α)
  have h : q^i=K*(q^α)^j := by
    unfold K
    rw [←pow_mul,mul_comm α,←pow_add,Nat.sub_add_cancel hj]
  refine ⟨K,pow_pos d.pq.pos _,h,SourceTiers.shift d.hA ?_⟩
  rw [←h]
  exact d.hi

lemma shift_le (hj : i ≤ j*α) :
    ∃ K : ℕ, 0<K ∧ (q^α)^j=K*q^i ∧ a ∣ 1+K*(L*U^j) := by
  let K := q^(j*α-i)
  have h : (q^α)^j=K*q^i := by
    unfold K
    rw [←pow_mul,mul_comm α,←pow_add,Nat.sub_add_cancel hj]
  refine ⟨K,pow_pos d.pq.pos _,h,?_⟩
  rw [show 1+K*(L*U^j)=1+(K*L)*U^j by ring]
  apply SourceTiers.shift d.hA
  rw [one_mul,h,←mul_add]
  exact dvd_mul_of_dvd_right d.hi _

set_option maxHeartbeats 1200000 in
lemma shift (j : ℕ) (hj : 1 ≤ j) :
    (a*(q^α)^j ≤ 2*q^i ∨ a*(q^α)^j ≤ 2^(j+1)*L*a^(2*j) ∨
      a*q^i ≤ 2^(j+1)*L*a^(2*j)) ∧
    (a^2*((q^α)^j)^2 ≤ 2^4*q^α*(q^i)^2 ∨
      a^4*((q^α)^j)^2 ≤ 2^(2*j+4)*q^α*L^2*(a^(2*j))^2 ∨
      a^4*(q^i)^2 ≤ 2^(2*j+4)*q^α*L^2*(a^(2*j))^2) := by
  have ha := d.ha
  have hu := d.hu
  have hl := d.hl
  have ht := d.bound j
  have hd : U ∣ L*U^j := dvd_mul_of_dvd_right (dvd_pow_self U (by omega)) _
  have hh : U ∣ row a := ⟨q^α,d.hA.trans (mul_comm _ _)⟩
  rw [pow_succ (2:ℕ) j,show (2:ℕ)^(2*j+4)=(2^j)^2*2^4 by
    rw [pow_add,mul_comm 2 j,pow_mul]]
  rcases le_total (j*α) i with h|h
  · obtain ⟨K,hk,he,hm⟩ := d.shift_ge h
    obtain ⟨hs,hn⟩ := norm_shift ha hh hd hk (by positivity) hm
    rw [he]
    constructor
    · rcases hs with hs|hs
      · left;linarith only [Nat.mul_le_mul_right ((q^α)^j) hs]
      right;left;linarith only [Nat.mul_le_mul_left ((q^α)^j) hs,ht]
    rcases hn with hn|hn
    · left
      linarith only [Nat.mul_le_mul_right (((q^α)^j)^2) d.row_low,
        Nat.mul_le_mul_left (q^α*((q^α)^j)^2) hn,Nat.zero_le (K^2*q^α*((q^α)^j)^2)]
    right;left
    linarith only [Nat.mul_le_mul_left (a^2*((q^α)^j)^2) d.row_low,
      Nat.mul_le_mul_left (q^α*((q^α)^j)^2) hn,
      Nat.mul_le_mul_left (q^α) (Nat.pow_le_pow_left ht 2)]
  obtain ⟨K,hk,he,hm⟩ := d.shift_le h
  obtain ⟨hs,hn⟩ := norm_shift ha hh (dvd_mul_of_dvd_right hd K) (by decide : 0<1)
    (by positivity) hm
  have hs : a ≤ 2*(K*(L*U^j)) := hs.resolve_left (by omega)
  have hn : a^2*U ≤ 16*(K*(L*U^j))^2 := by
    rcases hn with hn|hn
    · linarith only [Nat.mul_le_mul_left (a^2) hn,Nat.pow_le_pow_left hs 2,Nat.zero_le (a^2)]
    exact hn
  rw [he] at ht
  constructor
  · right;right;linarith only [Nat.mul_le_mul_left (q^i) hs,ht]
  right;right
  linarith only [Nat.mul_le_mul_left (a^2*(q^i)^2) d.row_low,
    Nat.mul_le_mul_left (q^α*(q^i)^2) hn,
    Nat.mul_le_mul_left (q^α) (Nat.pow_le_pow_left ht 2)]

lemma interval {j : ℕ} (hj : j*α ≤ i) (hj' : i ≤ (j+1)*α) :
    ∃ K P : ℕ, 0<K ∧ 0<P ∧ K=q^(i-j*α) ∧ P=q^((j+1)*α-i) ∧
      q^i=K*(q^α)^j ∧ q^α=K*P ∧ a ∣ K+L*U^j := by
  let K := q^(i-j*α)
  let P := q^((j+1)*α-i)
  have h : q^i=K*(q^α)^j := by
    unfold K
    rw [←pow_mul,mul_comm α,←pow_add,Nat.sub_add_cancel hj]
  have hp : q^α=K*P := by
    unfold K P
    rw [←pow_add,show i-j*α+((j+1)*α-i)=α by rw [add_mul,one_mul] at hj' ⊢;omega]
  refine ⟨K,P,pow_pos d.pq.pos _,pow_pos d.pq.pos _,rfl,rfl,h,hp,SourceTiers.shift d.hA ?_⟩
  rw [←h]
  exact d.hi

set_option maxHeartbeats 1200000 in
lemma basics (j : ℕ) :
    (2*q^i ≤ (q^α)^j ∨ 2*(q^α)^(j+1) ≤ q^i ∨
      a^2*(q^α)^j ≤ 2^4*q^i ∨ q^i*(q^α)^j ≤ 2^(2*j+4)*L^2*(a^(2*j))^2) ∧
    (2*q^i ≤ (q^α)^j ∨ 2*(q^α)^(j+1) ≤ q^i ∨
      q^i ≤ 2^(j+5)*L*a^(2*j) ∨ (q^α)^(2*j+1) ≤ 2^(j+5)*q^i*L*a^(2*j)) := by
  have hp := d.pq.pos
  have hl := d.hl
  have hu := d.hu
  by_cases h : j*α ≤ i
  case neg =>
    have hk : 2*q^i ≤ (q^α)^j := by
      rw [←pow_mul,mul_comm α]
      exact (Nat.mul_le_mul_right _ d.pq.two_le).trans (by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right hp (by omega))
    exact ⟨.inl hk,.inl hk⟩
  by_cases ht : i ≤ (j+1)*α
  case neg =>
    have hk : 2*(q^α)^(j+1) ≤ q^i := by
      rw [←pow_mul,mul_comm α]
      exact (Nat.mul_le_mul_right _ d.pq.two_le).trans (by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right hp (by omega))
    exact ⟨.inr (.inl hk),.inr (.inl hk)⟩
  obtain ⟨K,P,hk,hp',e1,e2,hI,hX,hz⟩ := d.interval h ht
  have ha := d.ha
  obtain ⟨_,_,hb,hc,_⟩ := SourceTiers.tier (by omega : 7 ≤ a) hk hp' hu
    (show 0<L*U^j by positivity) (d.hA.trans (by rw [hX])) hz e1 e2
  have hv := d.bound j
  have he : (q^α)^(2*j+1) = K*P*((q^α)^j)^2 := by
    rw [pow_succ',mul_comm 2 j,pow_mul (q^α),←hX]
  rw [show (2:ℕ)^(2*j+4)=(2^j)^2*2^4 by rw [pow_add,mul_comm 2 j,pow_mul],
    pow_add (2:ℕ) j 5,hI,he]
  constructor
  · right;right
    rcases hb with hb|hb
    · left;linarith only [Nat.mul_le_mul_right ((q^α)^j) hb]
    right
    linarith only [Nat.mul_le_mul_right (((q^α)^j)^2) hb,Nat.pow_le_pow_left hv 2]
  right;right
  rcases hc with hc|hc
  · left;linarith only [Nat.mul_le_mul_right ((q^α)^j) hc,hv]
  right
  linarith only [Nat.mul_le_mul_right (K*((q^α)^j)^2) hc,Nat.mul_le_mul_left (K*(q^α)^j) hv]

end Side

lemma side (u : Single a b q α β i T L) : ∃ U : ℕ, Side a q α i L U := by
  obtain ⟨U,hU⟩ := u.h.hA
  have hu : 0<U := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hU;unfold row at hU;omega)
  refine ⟨U,u.h.ha,u.h.pq,u.h.hq,by have := u.h.hl;omega,u.h.ol,hu,hU,?_⟩
  rw [u.ds.he,pow_one]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

end Single
end Empty.Grid
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
namespace Empty.Wheel
variable {a b q α β i T L : ℕ}

structure Start (a b q α β i T L : ℕ) : Prop where
  xa : q^α ≤ a
  xb : b*q^α ≤ 2*a^2
  rb : q^β ≤ 2*b^2
  xr : q^α ≤ q^β
  yr : a*q^α*q^β ≤ q^i
  il : 16*a^2*L ≤ q^i
  it : a^2*b ≤ q^i
  lo : q^β ≤ q^i
  hi : q^i ≤ (q^β)^2
  Tlo : q^i ≤ a^2*b*T
  Thi : a^2*b*T ≤ 2*q^i
  same : q^α ∣ b-a → q^α ≤ T ∨ q^α ≤ L
  cross : q^α ∣ a+b+1 → q^α ≤ 2^2*T^2 ∨ q^α ≤ 2^2*L^2
  G2 : a*((q^α)^2*q^β) ≤ 4*q^i ∨ (q^α)^2*q^β ≤ 32*a^2*L
  G4 : b*q^β ≤ 2*q^i ∨ q^β ≤ 8*L*b
  lt : q^i ≤ 2*L*b^3
  G7 : (q^i)^2 ≤ 2^16*a^6*b*L^2 ∨ b^3 ≤ 2^16*a^4
  G8 : q^α*(q^i)^4 ≤ 2^35*a^12*b^2*L^4 ∨ q^α*b^6 ≤ 2^35*a^8
  G10 : q^α*a^8 ≤ 2^86*b^6 ∨ q^α*(q^i)^8 ≤ 2^86*a^20*b^6*L^8 ∨ q^α*b^10 ≤ 2^86*a^12

set_option maxHeartbeats 1200000 in
private lemma root_bounds (d : Input a b q α β i L) (hc : α ≤ β)
    (hi : α ≤ i) (ht : q^i+L=a^2*b*T) :
    (q^α ∣ b-a → q^α ≤ T ∨ q^α ≤ L) ∧
    (q^α ∣ a+b+1 → q^α ≤ 2^2*T^2 ∨ q^α ≤ 2^2*L^2) := by
  have hL := d.hl
  have ha : (a:ZMod (q^α))^2+a+1=0 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr d.hA
    unfold row at h
    push_cast at h
    exact h
  have hh : (a:ZMod (q^α))^2*b*T=L := by
    have he := congrArg (fun z : ℕ => (z:ZMod (q^α))) ht
    have hq := (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow q hi)
    rw [Nat.cast_add,hq,zero_add] at he
    push_cast at he
    exact he.symm
  have hrb := (pow_dvd_pow q hc).trans d.hB
  constructor
  · intro hr
    have hab := (ZMod.natCast_eq_zero_iff _ _).mpr hr
    rw [Nat.cast_sub d.hab.le] at hab
    rw [sub_eq_zero.mp hab] at hh
    have he : (T:ZMod (q^α))=L := by
      linear_combination hh - ((a:ZMod (q^α))-1)*T*ha
    by_contra! hf
    have heq := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
    have htl : T=L := by
      simpa only [Nat.ModEq,Nat.mod_eq_of_lt hf.1,Nat.mod_eq_of_lt hf.2] using heq
    rw [htl] at ht
    have hd : L ∣ q^i := (Nat.dvd_add_left (dvd_refl L)).mp (by rw [ht];exact dvd_mul_left L _)
    have hp := (d.pq.coprime_iff_not_dvd.mpr d.hlq).symm.pow_right i
    have := Nat.eq_one_of_dvd_one (hp.dvd_of_dvd_mul_left (by rw [mul_one];exact hd))
    omega
  intro hr
  have hab := (ZMod.natCast_eq_zero_iff _ _).mpr hr
  push_cast at hab
  have hb := (ZMod.natCast_eq_zero_iff _ _).mpr hrb
  unfold row at hb
  push_cast at hb
  have hd : q^α ∣ L^2+L*T+T^2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [← hh, show (a:ZMod (q^α))^2=b by linear_combination ha - hab]
    linear_combination ((b:ZMod (q^α))^2-b+1)*T^2*hb
  have hL0 : 0<L := by omega
  have h0 := Nat.le_of_dvd (show 0 < L^2+L*T+T^2 by positivity) hd
  rcases le_total L T with h|h
  · left
    linarith only [h0,Nat.pow_le_pow_left h 2,Nat.mul_le_mul_right T h,Nat.zero_le (T^2)]
  right
  linarith only [h0,Nat.pow_le_pow_left h 2,Nat.mul_le_mul_left L h,Nat.zero_le (L^2)]

lemma shift_b (d : Input a b q α β i L) (ht : q^i+L=a^2*b*T) :
    b*q^β ≤ 2*q^i ∨ q^β ≤ 8*L*b := by
  have hi := pow_pos d.pq.pos i
  have hir : q^β ∣ q^i := by
    apply pow_dvd_pow
    apply (Nat.pow_le_pow_iff_right d.pq.one_lt).mp
    exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos d.pa.pos (pow_pos d.pq.pos _))).trans d.hi
  have h0 : b ∣ q^i+L := by rw [ht]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have h1 : b*q^β ∣ q^i+L*row b := by
    have h2 : b*q^β ∣ b*(b+1)*q^i := mul_dvd_mul (dvd_mul_right _ _) hir
    apply (Nat.dvd_add_left h2).mp
    rw [show q^i+L*row b+b*(b+1)*q^i=(q^i+L)*row b by unfold row;ring]
    exact mul_dvd_mul h0 d.hB
  have hh := Nat.le_of_dvd (show 0<q^i+L*row b by omega) h1
  rcases le_total (L*row b) (q^i) with h|h
  · left;omega
  right
  apply Nat.le_of_mul_le_mul_left _ d.pb.pos
  have hb : 3 ≤ b := by have := d.hab; have := d.ha; omega
  linarith only [hh,h,Nat.mul_le_mul_left L (row_bound hb).le,Nat.zero_le (L*b^2)]

set_option maxHeartbeats 1800000 in
lemma Start.make (d : Input a b q α β i L) (hba : b ∣ row a)
    (hc : α ≤ β) (hi : i ≤ 2*β) (ds : Interpolation.Setup a b q α β i T L 2 1) :
    Start a b q α β i T L := by
  have ht : q^i+L=a^2*b*T := by simpa only [pow_one] using ds.he
  have hI := pow_pos d.pq.pos i
  have hT : 0 < T := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at ht;omega)
  have hL := d.hl
  have hLI := (Nat.le_mul_of_pos_left L d.pb.pos).trans d.hlb.le
  have hbq := (Nat.coprime_primes d.pb d.pq).mpr (d.hqa.trans d.hab).ne'
  obtain ⟨U,hA⟩ := (hbq.pow_right α).mul_dvd_of_dvd_of_dvd hba d.hA
  have hu : 0 < U := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hA;unfold row at hA;omega)
  obtain ⟨M,hB⟩ := d.hB
  have hx : q^α ≤ a := by
    by_contra! h
    have hh := Nat.mul_le_mul (show a+1 ≤ b from d.hab) (show a+1 ≤ q^α from h)
    unfold row at hA
    linarith only [hh,hA,d.ha,Nat.le_mul_of_pos_right (b*q^α) hu]
  have h2 : 2*α+β ≤ i := by
    apply (Nat.pow_le_pow_iff_right d.pq.one_lt).mp
    rw [pow_add,mul_comm 2 α,pow_mul,sq]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hx)).trans d.hi
  have hw : q^i=q^(i-(2*α+β))*(q^α)^2*q^β := by
    rw [← pow_mul,← pow_add,← pow_add,mul_comm α 2,add_assoc,Nat.sub_add_cancel h2]
  have hq := SmallReturn.quotient d.pa.pos d.hab hu (pow_pos d.pq.pos _) hw ht hA hB
  have h3a : 3≤a := by have := d.ha;omega
  have h3b := h3a.trans d.hab.le
  have hxb : b*q^α ≤ 2*a^2 := (Nat.le_mul_of_pos_right _ hu).trans (hA.symm.trans_le
    (row_bound h3a).le)
  have hrb := (Nat.le_of_dvd (show 0<row b by unfold row;omega) d.hB).trans (row_bound h3b).le
  have hT2 : 2 ≤ T := by obtain ⟨n,hn⟩ := ds.et;omega
  have hIT : a^2*b ≤ q^i := by linarith only [Nat.mul_le_mul_left (a^2*b) hT2,ht,hLI]
  have hhi : q^i ≤ (q^β)^2 := by rw [← pow_mul,mul_comm β 2];exact Nat.pow_le_pow_right d.pq.pos hi
  obtain ⟨hs,hc'⟩ := root_bounds d hc (by omega) ht
  obtain ⟨lt,h7,h8,_,h10⟩ := cost d hba hi hc ht
  exact ⟨hx,hxb,hrb,Nat.pow_le_pow_right d.pq.pos hc,d.hi,d.hla,hIT,
    Nat.pow_le_pow_right d.pq.pos (by omega),hhi,by omega,by omega,hs,hc',
    hq.2,shift_b d ht,lt,h7,h8,h10⟩

end Empty.Wheel
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
namespace Empty.Wheel
variable {a b s p h F R Y Z t : ℕ}

private lemma plus_carrier (t : ℕ) : ∃ d : ℕ, 61^t=3*d+1 := by
  induction t with
  | zero => exact ⟨0,by decide⟩
  | succ t ih =>
    obtain ⟨d,hd⟩ := ih
    exact ⟨61*d+20,by rw [pow_succ,hd];ring⟩

set_option maxHeartbeats 1350000 in
lemma square_fee_plus (w : AllSupport s 61) (hp : Cell a 61 s 4 p F h) (hp16 : 16 ≤ p)
    (pb : b.Prime) (hm : p ∣ row b) : 41 ≤ h := by
  rcases hp.src with hv|⟨pp,_,_,he,⟨t,hf⟩,hr⟩
  · have := hv.1;omega
  have h0 : p ∣ sig (b^2) := by
    rw [sig_pp pb]
    simpa [Finset.sum_range_succ,row,add_comm,add_left_comm,add_assoc] using hm
  have h3 := (prime_index pb pp (by decide) h0).resolve_left (by omega)
  obtain ⟨k,hk⟩ := h3
  have hp3 : p=3*k+1 := by omega
  have h1 : ¬ 2 ∣ h := by
    intro ht
    have hd : 2 ∣ sig (p^4) := hr.symm ▸ dvd_mul_of_dvd_right ht F
    exact (show ¬(2=4+1 ∨ 4+1 ∣ 2-1) by decide)
      (prime_index pp (by decide : Nat.Prime 2) (by decide) hd)
  have h2 : ¬ 5 ∣ h := by
    intro ht
    have hd : p ∣ s := by
      have hv := (pp.pow_dvd_iff_le_factorization w.ps.ne').mpr
        (show 1 ≤ s.factorization p by omega)
      simpa using hv
    have hv : p^4+p^3+p^2+p+1=F*h := by
      rw [← hr,sig_pp pp]
      simp [Finset.sum_range_succ]
      ring
    exact w.not5 (w.via4 (Nat.mem_primeFactors.mpr ⟨pp,hd,w.ps.ne'⟩)
      he (by decide) (by decide) (hv.symm ▸ dvd_mul_of_dvd_right ht F))
  have hm11 : h ≠ 11 := by
    intro ht
    have hd : p ∣ s := by
      have hv := (pp.pow_dvd_iff_le_factorization w.ps.ne').mpr
        (show 1 ≤ s.factorization p by omega)
      simpa using hv
    have hv : p^4+p^3+p^2+p+1=F*h := by
      rw [← hr,sig_pp pp]
      simp [Finset.sum_range_succ]
      ring
    exact w.not11 (w.via4 (Nat.mem_primeFactors.mpr ⟨pp,hd,w.ps.ne'⟩)
      he (by decide) (by decide) (by rw [hv,ht];exact dvd_mul_left 11 F))
  have hn : ∀ r : ℕ, r.Prime → ¬ (r=4+1 ∨ 4+1 ∣ r-1) → h ≠ r := by
    intro r pr hr' heq
    apply hr'
    exact prime_index pp pr (by decide) (by rw [hr,heq];exact dvd_mul_left r F)
  have hm17 := hn 17 (by decide) (by decide)
  have hm23 := hn 23 (by decide) (by decide)
  have hm29 := hn 29 (by decide) (by decide)
  obtain ⟨d,hd⟩ := plus_carrier t
  have hv : p^4+p^3+p^2+p+1=F*h := by
    rw [← hr,sig_pp pp]
    simp [Finset.sum_range_succ]
    ring
  rw [hp3,hf,hd] at hv
  ring_nf at hv
  omega

set_option maxHeartbeats 850000 in
private lemma plus_factor (hp : Cell a 61 s 4 p F h) (hp16 : 16 ≤ p)
    (hb : 16 ≤ b) (hm : p^2*R ∣ row b) : (F*h)*R^2 ≤ 2*b^4 := by
  have hs : 6*(F*h) ≤ 7*p^4 := by
    rcases hp.src with hv|⟨pp,_,_,_,_,hr⟩
    · have := hv.1;omega
    rw [← hr,sig_pp pp]
    simp [Finset.sum_range_succ]
    linarith only [hp16,Nat.mul_le_mul_left p hp16,Nat.mul_le_mul_left (p^2) hp16,
      Nat.mul_le_mul_left (p^3) hp16]
  have hr : 6*(p^2*R) ≤ 7*b^2 := by
    have ht := Nat.le_of_dvd (show 0<row b by unfold row;omega) hm
    unfold row at ht
    linarith only [ht,hb,Nat.mul_le_mul_left b hb]
  apply Nat.le_of_mul_le_mul_left _ (show 0<p^4 by positivity)
  linarith only [Nat.mul_le_mul hs (Nat.pow_le_pow_left hr 2),Nat.zero_le (p^4*b^4)]

set_option maxHeartbeats 850000 in
private lemma single_factor (hp : Cell a 61 s 4 p F h) (hp16 : 16 ≤ p)
    (hb : 16 ≤ b) (hm : p*R ∣ row b) : (F*h)*R^4 ≤ 2*b^8 := by
  have hs : 9*(F*h) ≤ 10*p^4 := by
    rcases hp.src with hv|⟨pp,_,_,_,_,hr⟩
    · have := hv.1;omega
    rw [← hr,sig_pp pp]
    simp [Finset.sum_range_succ]
    linarith only [hp16,Nat.mul_le_mul_left p hp16,Nat.mul_le_mul_left (p^2) hp16,
      Nat.mul_le_mul_left (p^3) hp16]
  have hr : 9*(p*R) ≤ 10*b^2 := by
    have ht := Nat.le_of_dvd (show 0<row b by unfold row;omega) hm
    unfold row at ht
    linarith only [ht,hb,Nat.mul_le_mul_left b hb]
  apply Nat.le_of_mul_le_mul_left _ (show 0<p^4 by positivity)
  linarith only [Nat.mul_le_mul hs (Nat.pow_le_pow_left hr 4),Nat.zero_le (p^4*b^8)]

set_option maxHeartbeats 1200000 in
private lemma plus_lift {d : ℕ} (hh : 0<h) (he : d^337 ≤ h^63)
    (hc : d^1113*Y^17*h^45 ≤ F^18*Z^57) (hm : (F*h)*R^2 ≤ d*b^4) :
    d^1432*Y^17*R^36 ≤ b^72*Z^57 := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hh 63)
  calc
    _ = (d^1113*Y^17*h^45)*(d^319*R^36*h^18) := by ring
    _ ≤ (F^18*Z^57)*(d^319*R^36*h^18) := Nat.mul_le_mul_right _ hc
    _ = ((F*h)*R^2)^18*(d^319*Z^57) := by ring
    _ ≤ (d*b^4)^18*(d^319*Z^57) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 18)
    _ = b^72*Z^57*d^337 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ he

lemma square_charge_plus (w : AllSupport s 61) (hp : Cell a 61 s 4 p F h) (hp16 : 16 ≤ p)
    (pb : b.Prime) (hb : 16 ≤ b) (hm : p^2*R ∣ row b)
    (hc : 2^1113*Y^17*h^45 ≤ F^18*Z^57) :
    2^1432*Y^17*R^36 ≤ b^72*Z^57 := by
  have hm0 : p ∣ row b :=
    dvd_trans (dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 2≠0)) R) hm
  have h41 := square_fee_plus w hp hp16 pb hm0
  have he : 2^337 ≤ h^63 :=
    (show (2:ℕ)^337 ≤ 41^63 by decide).trans (Nat.pow_le_pow_left h41 _)
  exact plus_lift hp.hg he hc (plus_factor hp hp16 hb hm)

lemma single_charge (w : AllSupport s 61) (hp : Cell a 61 s 4 p F h) (hp16 : 16 ≤ p)
    (pb : b.Prime) (hb : 16 ≤ b) (hm : p*R ∣ row b)
    (hc : 2^1113*Y^17*h^45 ≤ F^18*Z^57) :
    2^1432*Y^17*R^72 ≤ b^144*Z^57 := by
  have hm0 : p ∣ row b :=
    dvd_trans (dvd_mul_of_dvd_left (dvd_refl p) R) hm
  have h41 := square_fee_plus w hp hp16 pb hm0
  have he : 2^337 ≤ h^63 :=
    (show (2:ℕ)^337 ≤ 41^63 by decide).trans (Nat.pow_le_pow_left h41 _)
  have hk : (F*h)*(R^2)^2 ≤ 2*(b^2)^4 := by
    simpa only [← pow_mul, Nat.reduceMul] using single_factor hp hp16 hb hm
  simpa only [← pow_mul, Nat.reduceMul] using plus_lift hp.hg he hc hk

end Empty.Wheel
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux.Empty.Grid
open PairBudget Packed Interpolation

structure OneCert where
  f : List ℕ
  W : List ℕ
  O : List ℕ
  U : List ℕ
  Y : List ℕ
  Z : List ℕ
  k : ℕ
  r : ℕ
  z : ℕ
  P : ℕ
  R : ℕ

namespace OneCert

def idx (s : List ℕ) : List Index :=
  s.map fun t => ⟨t % 128,t / 128 % 128,t / 16384⟩

def poly (s : List ℕ) : List Term :=
  s.map fun t => ⟨t % 128,t / 128 % 128,t / 16384 % 16,
    if t / 262144 % 2 = 0 then (t / 524288 : ℕ) else -((t / 524288 : ℕ) : ℤ)⟩

def check (g : OneCert) (lo : Bool) (s : ℕ) (up : Bool) : Bool :=
  (valid (poly g.f) (idx g.W) (idx g.U) false up 1 2 1 g.k s g.r g.z g.P g.R &&
    ((idx g.W).all fun w => (idx g.O).any fun o => earlier lo o w) && !(idx g.O).isEmpty) &&
  ((idx g.O).all (span (beforeAny lo) (idx g.Y)) &&
    (idx g.U).all (span (afterAny up g.k) (idx g.Z)))

def block (g : OneCert) : Rect.Block :=
  .rect ((idx g.Y).map fun o => ⟨g.r,0,o.u,o.v,o.h,0,0,0⟩)
    ((idx g.Z).map fun t => ⟨t.u,t.v,0,0,0,g.k-t.h,t.h,g.z⟩)

private lemma block_rows (g : OneCert) :
    g.block.list = rows (idx g.Y) (idx g.Z) false g.k g.r g.z := by
  simp [block,Rect.Block.list,Rect.box,rows,List.flatMap_map,Function.comp_def]
  rfl

lemma useCert {a b q α β i T L s : ℕ} {lo up : Bool}
    (u : Single a b q α β i T L)
    (hl : if lo then α ≤ β else β ≤ α) (ht : if up then L ≤ T else T ≤ L)
    (hr : (s=1 ∧ q^(min α β) ∣ b-a) ∨ (s=2 ∧ q^(min α β) ∣ a+b+1))
    (g : OneCert) (hv : g.check lo s up = true) :
    options (params a b q α β i T L) g.block.list := by
  unfold check at hv
  obtain ⟨hw,hp⟩ := (Bool.and_eq_true _ _).mp hv
  rw [block_rows]
  exact pruneAny u.toSimpleOne (lo:=lo) hl (up:=up) ht _ _ _ _ _ _ _ hp
    (shorter u.toSimpleOne hr (up:=up) ht (lo:=lo) hl _ _ _ _ _ _ _ _ _ hw)

end OneCert
end RedBOneOutsideHighValuationAux.Empty.Grid

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux SmallRows
namespace Empty.PadOuter

private abbrev poly (p : ℕ) := p^4+p^3+p^2+p+1

private def step (Q v : ℕ) := (v*(6+Q^5-v^5)*((4*Q+1)/5)) % Q

private def root (Q u : ℕ) : ℕ → ℕ
  | 0 => u
  | j+1 => step Q (root Q u j)

private abbrev ok (k K u : ℕ) :=
  let v := root (61^k) u 6
  v < 61^k ∧ 61^K ≤ v^2 ∧ v % 61 = u ∧ v^5 % (61^k) = 1 ∧ ¬61 ∣ 5*v^4

private abbrev cert (k K : ℕ) :=
  ok k K 9 ∧ ok k K 20 ∧ ok k K 34 ∧ ok k K 58

private lemma lead {p : ℕ} (hd : 61 ∣ poly p) :
    p % 61 = 9 ∨ p % 61 = 20 ∨ p % 61 = 34 ∨ p % 61 = 58 := by
  have hl : ∀ x : Fin 61, 61 ∣ poly x.val →
      x.val=9 ∨ x.val=20 ∨ x.val=34 ∨ x.val=58 := by decide +kernel
  apply hl ⟨p % 61,Nat.mod_lt _ (by decide)⟩
  have h := Nat.mod_modEq p 61
  have hs : poly (p % 61) ≡ poly p [MOD 61] :=
    ((((h.pow 4).add (h.pow 3)).add (h.pow 2)).add h).add (Nat.ModEq.refl _)
  exact Nat.modEq_zero_iff_dvd.mp (hs.trans hd.modEq_zero_nat)

private lemma window {p i k K : ℕ}
    (h1 : 61 ∣ poly p) (h5 : p^5 ≡ 1 [MOD 61^i])
    (hl : k ≤ i) (hu : i ≤ K) (hc : cert k K) : 61^i ≤ p^2 := by
  have he : ok k K (p % 61) := by
    rcases lead h1 with h|h|h|h
    · rw [h];exact hc.1
    · rw [h];exact hc.2.1
    · rw [h];exact hc.2.2.1
    rw [h];exact hc.2.2.2
  let v := root (61^k) (p % 61) 6
  obtain ⟨hv0,hv1,hv2,hv3,hv4⟩ := he
  have hv : v ≤ p := by
    by_contra! h
    have hQ : 1 < 61^k := by
      have : v < 61^k := hv0
      omega
    have hh : p ≡ v [MOD 61] := Eq.symm hv2
    have hh5 : v^5 ≡ 1 [MOD 61^k] := by
      rw [Nat.ModEq,Nat.mod_eq_of_lt hQ]
      exact hv3
    let D := v^4+v^3*p+v^2*p^2+v*p^3+p^4
    have hc0 : ¬61 ∣ D := by
      intro hD
      apply hv4
      have hmod : D ≡ v^4+v^3*v+v^2*v^2+v*v^3+v^4 [MOD 61] :=
        ((((Nat.ModEq.refl _).add (hh.mul_left (v^3))).add
          ((hh.pow 2).mul_left (v^2))).add ((hh.pow 3).mul_left v)).add (hh.pow 4)
      have hmod' := hmod.symm.trans hD.modEq_zero_nat
      rw [show v^4+v^3*v+v^2*v^2+v*v^3+v^4=5*v^4 by ring] at hmod'
      exact Nat.modEq_zero_iff_dvd.mp hmod'
    have hd := ((h5.of_dvd (pow_dvd_pow 61 hl)).trans hh5.symm).dvd'
    have hev : v^5-p^5=D*(v-p) := by
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h.le
      unfold D
      rw [hd,Nat.add_sub_cancel_left]
      exact Nat.sub_eq_of_eq_add (by ring)
    rw [hev] at hd
    have hh' := (((show Nat.Prime 61 by decide).coprime_iff_not_dvd.mpr hc0).pow_left k).dvd_of_dvd_mul_left hd
    have := Nat.le_of_dvd (by omega) hh'
    have : v < 61^k := hv0
    omega
  exact (Nat.pow_le_pow_right (by decide : 0<61) hu).trans
    (hv1.trans (Nat.pow_le_pow_left hv 2))

private lemma moderate {p i : ℕ} (hp : p.Prime) (h : 61^i ∣ sig (p^4)) (hi : i≤59) :
    61^i ≤ p^2 := by
  by_cases hi0 : i=0
  · rw [hi0,pow_zero];exact pow_pos hp.pos _
  have h1 : 61 ∣ poly p := by
    have he : sig (p^4) = poly p := by
      rw [sig_pp hp]
      simp [Finset.sum_range_succ,poly]
      ring
    rw [← he]
    exact (dvd_pow_self _ hi0).trans h
  have h5 := five_mod hp h
  by_cases h : i ≤ 1
  · exact window (k:=1) h1 h5 (by omega) h (by decide +kernel)
  by_cases h : i ≤ 2
  · exact window (k:=2) h1 h5 (by omega) h (by decide +kernel)
  by_cases h : i ≤ 5
  · exact window (k:=3) h1 h5 (by omega) h (by decide +kernel)
  by_cases h : i ≤ 10
  · exact window (k:=6) h1 h5 (by omega) h (by decide +kernel)
  by_cases h : i ≤ 20
  · exact window (k:=11) h1 h5 (by omega) h (by decide +kernel)
  by_cases h : i ≤ 40
  · exact window (k:=21) h1 h5 (by omega) h (by decide +kernel)
  exact window (k:=41) h1 h5 (by omega) hi (by decide +kernel)

end Empty.PadOuter

lemma Empty.Wheel.outer61 {p r i t g h : ℕ}
    (hp : p.Prime) (op : Odd p) (hr : r.Prime) (orr : Odd r) (hne : p≠r)
    (hit : i≤t) (h1 : sig (p^4)=61^i*g) (h2 : sig (r^4)=61^t*h) :
    (61^i)^18 ≤ 61^t*g^38*h^12 := by
  by_cases hi : i ≤ 59
  · have hsmall := Empty.PadOuter.moderate hp (i:=i) ⟨_,h1⟩ hi
    have hp4 : p^4 ≤ 61^i*g := by
      rw [← h1,sig_pp hp]
      exact Finset.single_le_sum (f:=fun k => p^k) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by decide))
    have hs : 61^i ≤ g := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 61^i by positivity)
      rw [← sq]
      exact (Nat.pow_le_pow_left hsmall 2).trans (by rw [← pow_mul];exact hp4)
    have hg := lt_of_lt_of_le (show 0 < 61^i by positivity) hs
    have hh : 0<h := Nat.pos_of_ne_zero (by
      intro H
      rw [H,mul_zero] at h2
      exact (sig_pos (pow_pos hr.pos _)).ne' h2)
    exact ((Nat.pow_le_pow_left hs 18).trans (Nat.pow_le_pow_right hg (by decide : 18≤38))).trans
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have he := Empty.Wheel.outer19 hp op hr orr hne (by decide : Nat.Prime 61)
    (by decide) (by decide) hit h1 h2
  have hh : 2^350 ≤ 61^i := (by decide +kernel : 2^350 ≤ 61^60).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^350 by positivity)
  exact (Nat.mul_le_mul_right _ hh).trans (by
    rw [← pow_succ']
    exact he.trans_eq (by simp only [mul_assoc]))

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux.Pad61

lemma witness {a α : ℕ} (ha : 0 < a) (hα : 0 < α) (hd : 61^α ∣ row a) :
    ∃ t : ℤ, (61:ℤ) ∣ t-1 ∧ (61:ℤ)^α ∣ -243-t^2 ∧ t.natAbs ≤ 27*a := by
  let u : ℤ := 9*(2*(a:ℤ)+1)
  have hu : u.natAbs ≤ 27*a := by
    unfold u
    omega
  have hh : (61:ℤ)^α ∣ -243-u^2 := by
    have h : (61:ℤ)^α ∣ (row a:ℤ) := by exact_mod_cast hd
    rw [show -243-u^2 = -324*(row a:ℤ) by unfold row u;push_cast;ring]
    exact dvd_mul_of_dvd_right h _
  have ht : (61:ℤ) ∣ (u-1)*(u+1) := by
    rw [show (u-1)*(u+1) = -244 - (-243-u^2) by ring]
    exact dvd_sub (by decide) ((dvd_pow_self _ hα.ne').trans hh)
  have ht' : (61:ℕ) ∣ (u-1).natAbs*(u+1).natAbs := by
    rw [← Int.natAbs_mul,← Int.natCast_dvd_natCast,Int.dvd_natAbs]
    exact ht
  rcases (show Nat.Prime 61 by decide).dvd_mul.mp ht' with h|h
  · rw [← Int.natCast_dvd_natCast,Int.dvd_natAbs] at h
    exact ⟨u,h,hh,hu⟩
  rw [← Int.natCast_dvd_natCast,Int.dvd_natAbs] at h
  refine ⟨-u,?_,by simpa only [neg_sq] using hh,by simpa using hu⟩
  rw [show -u-1 = -(u+1) by ring]
  exact dvd_neg.mpr h

private lemma estimate {t : ℤ} {m r a : ℕ} (hm : 1 ≤ m)
    (ht : t.natAbs ≤ 27*a) (h1 : (61:ℤ) ∣ t-1)
    (hα : (61:ℤ)^(11*m+1) ∣ -243-t^2)
    (hr : r ≤ 9*m) (hr' : 9*m ≤ r+1) (he : err t r (2*m) ≠ 0) :
    61^(7*m) ≤ 29*a := by
  have hdiv : (61:ℕ)^(r+2*m+1) ∣ (err t r (2*m)).natAbs := by
    rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs, Nat.cast_pow]
    exact err_dvd t h1 r (2*m) _ le_rfl ((pow_dvd_pow _ (by omega : r+2*m+1 ≤ 11*m+1)).trans hα)
  have hsize := Nat.le_of_dvd (Int.natAbs_pos.mpr he) hdiv
  have hcomp : (err t r (2*m)).natAbs ≤ (num r (2*m)).natAbs + 27*a*61^(4*m) := by
    unfold err
    rw [sub_eq_add_neg]
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_neg,Int.natAbs_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul ht (den_estimate m r (by omega) hr)) _
  have hpow := Nat.mul_le_mul_right (61^(9*m-r)) (hsize.trans hcomp)
  rw [← pow_add,show r+2*m+1+(9*m-r)=11*m+1 by omega,pow_succ,add_mul] at hpow
  have hnum : (num r (2*m)).natAbs * 61^(9*m-r) ≤ 4*61^(11*m) :=
    (num_estimate m r hm hr).trans (Nat.mul_le_mul_right _ (by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9*m-r ≤ 1)
      omega))
  have hden : 27*a*61^(4*m)*61^(9*m-r) ≤ 27*a*61^(4*m)*61 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : 9*m-r ≤ 1))
  have h := hpow.trans (Nat.add_le_add hnum hden)
  rw [show 11*m=7*m+4*m by omega,pow_add] at h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 61^(4*m) by positivity)
  linarith only [h,Nat.zero_le (a*61^(4*m))]

theorem bound (a α : ℕ) (ha : 0 < a) (hd : 61^α ∣ row a) :
    (61^α)^7 ≤ 2^511*a^11 := by
  let m := (α-1)/11
  have hupper : α ≤ 11*m+11 := by unfold m;omega
  have hm : 61^(7*m) ≤ 29*a := by
    by_cases h : 1 ≤ m
    · have hlower : 11*m+1 ≤ α := by unfold m at *;omega
      obtain ⟨t,h1,hα,ht⟩ := witness ha (by omega) hd
      have hh := (pow_dvd_pow (61:ℤ) hlower).trans hα
      rcases adjacent t (9*m-1) (2*m) with he|he
      · exact estimate h ht h1 hh (by omega) (by omega) he
      exact estimate h ht h1 hh (by omega) (by omega) he
    rw [show m=0 by omega]
    simp
    omega
  calc
    _ ≤ (61^(11*m+11))^7 := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hupper) _
    _ = 61^77*(61^(7*m))^11 := by
      rw [← pow_mul,← pow_mul,← pow_add,show (11*m+11)*7=77+7*m*11 by omega]
    _ ≤ 61^77*(29*a)^11 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
    _ ≤ _ := by
      rw [mul_pow,← mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide +kernel)

end RedBOneOutsideHighValuationAux.Pad61

namespace RedBOneOutsideHighValuationAux.Pad61

/- Newton lifting of the root 13 modulo 61. Only the resulting congruence
   and size of each candidate are used below. -/
private def advance (M v : ℕ) : ℕ := (v + row v*(2*v+1)*((2*M+1)/3)) % M

private def lift (M : ℕ) : ℕ → ℕ
  | 0 => 13
  | j+1 => advance M (lift M j)

private def small (k : ℕ) :=
  let Q := 61^k
  let v := lift Q 13
  min v (Q-1-v)

private abbrev clean (k : ℕ) :=
  61^k ∣ row (small k) ∧ ¬ 61 ∣ 2*small k+1 ∧ 2*small k+1 ≤ 61^k

private lemma root_le {a α k : ℕ} (hd : 61^α ∣ row a) (hk : k ≤ α) (hc : clean k) :
    small k ≤ a := by
  obtain ⟨hu,hv,hw⟩ := hc
  by_contra! h
  have hmul : 61^k ∣ (small k-a)*(small k+a+1) := by
    have he : row (small k) = row a + (small k-a)*(small k+a+1) := by
      obtain ⟨d,hd'⟩ := Nat.exists_eq_add_of_le h.le
      rw [hd',Nat.add_sub_cancel_left]
      unfold row
      ring
    rw [he] at hu
    exact (Nat.dvd_add_right ((pow_dvd_pow _ hk).trans hd)).mp hu
  have hp : Nat.Prime 61 := by decide
  by_cases h1 : 61 ∣ small k-a
  · have h2 : ¬ 61 ∣ small k+a+1 := by
      intro hh
      apply hv
      rw [show 2*small k+1 = (small k-a)+(small k+a+1) by omega]
      exact dvd_add h1 hh
    have hh := ((hp.coprime_iff_not_dvd.mpr h2).pow_left k).dvd_of_dvd_mul_right hmul
    have := Nat.le_of_dvd (by omega) hh
    omega
  have hh := ((hp.coprime_iff_not_dvd.mpr h1).pow_left k).dvd_of_dvd_mul_left hmul
  have := Nat.le_of_dvd (by omega) hh
  omega

private lemma short {a α k K : ℕ} (hd : 61^α ∣ row a) (hk : k ≤ α) (hu : α ≤ K)
    (hc : clean k ∧ (61^K)^50 ≤ (small k)^77) : (61^α)^50 ≤ a^77 :=
  (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 61) hu) 50).trans
    (hc.2.trans (Nat.pow_le_pow_left (root_le hd hk hc.1) 77))

private lemma step {a α k K : ℕ} (hd : 61^α ∣ row a) (hk : k ≤ α) (hu : α ≤ K)
    (hc : clean k ∧ 61^(k-1) ≤ small k) (hp : 50*K ≤ 77*(k-1)) :
    (61^α)^50 ≤ a^77 := by
  apply (show (61^α)^50 ≤ (61^(k-1))^77 by
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)).trans
  exact Nat.pow_le_pow_left (hc.2.trans (root_le hd hk hc.1)) _

set_option maxHeartbeats 2000000 in
theorem tight_small {a α : ℕ} (ha : 61 < a) (hd : 61^α ∣ row a)
    (hα : α ≤ 5235) : (61^α)^50 ≤ a^77 := by
  by_cases h : α ≤ 1
  · apply (show (61^α)^50 ≤ 61^77 by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)).trans
    exact Nat.pow_le_pow_left ha.le 77
  by_cases h : α ≤ 2
  · exact short (k:=2) hd (by omega) h (by decide +kernel)
  by_cases h : α ≤ 4
  · exact short (k:=3) hd (by omega) h (by decide +kernel)
  by_cases h : α ≤ 7
  · exact short (k:=5) hd (by omega) h (by decide +kernel)
  by_cases h : α ≤ 11
  · exact short (k:=8) hd (by omega) h (by decide +kernel)
  by_cases h : α ≤ 18
  · exact short (k:=12) hd (by omega) h (by decide +kernel)
  by_cases h : α ≤ 27
  · exact step (k:=19) hd (by omega) h (by decide +kernel) (by decide)
  by_cases h : α ≤ 41
  · exact step (k:=28) hd (by omega) h (by decide +kernel) (by decide)
  by_cases h : α ≤ 63
  · exact step (k:=42) hd (by omega) h (by decide +kernel) (by decide)
  by_cases h : α ≤ 97
  · exact step (k:=64) hd (by omega) h (by decide +kernel) (by decide)
  by_cases h : α ≤ 149
  · exact step (k:=98) hd (by omega) h (by decide +kernel) (by decide)
  by_cases h : α ≤ 229
  · exact step (k:=150) hd (by omega) h (by decide +kernel) (by decide)
  by_cases h : α ≤ 352
  · exact step (k:=230) hd (by omega) h (by decide +kernel) (by decide)
  by_cases h : α ≤ 542
  · exact step (k:=353) hd (by omega) h (by decide +kernel) (by decide)
  by_cases h : α ≤ 834
  · exact step (k:=543) hd (by omega) h (by decide +kernel) (by decide)
  by_cases h : α ≤ 1284
  · exact step (k:=835) hd (by omega) h (by decide +kernel) (by decide)
  by_cases h : α ≤ 1977
  · exact step (k:=1285) hd (by omega) h (by decide +kernel) (by decide)
  by_cases h : α ≤ 3044
  · exact step (k:=1978) hd (by omega) h (by decide +kernel) (by decide)
  by_cases h : α ≤ 4687
  · exact step (k:=3045) hd (by omega) h (by decide +kernel) (by decide)
  exact step (k:=4688) hd (by omega) hα (by decide +kernel) (by decide)

end RedBOneOutsideHighValuationAux.Pad61

namespace RedBOneOutsideHighValuationAux.Pad61
open Finset

private lemma bin_ratio (M N k : ℕ) (hk : k ≤ N) (h : M+k ≤ 2*N) :
    M.choose k ≤ 2^k*N.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < k+1)
    rw [Nat.choose_succ_right_eq,mul_assoc,Nat.choose_succ_right_eq]
    calc
      _ ≤ (2^k*N.choose k)*(2*(N-k)) :=
          Nat.mul_le_mul (ih (by omega) (by omega)) (by omega)
      _ = _ := by ring

private lemma den_refined (r s R : ℕ) (h : s ≤ r) (hr : r ≤ R) (hs : 2*s ≤ R) :
    (den r s).natAbs ≤ R.choose s*246^s := by
  refine (sum_norm (part r s r) (s+1)).trans ?_
  rw [show (246:ℕ)=244+2 by decide,add_pow,mul_sum]
  refine sum_le_sum ?_
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [term_norm,Nat.cast_id]
  have he : (s+r-j).choose r = (r+s-j).choose (s-j) := by
    rw [add_comm s r]
    exact Nat.choose_symm_of_eq_add (by omega)
  rw [he]
  calc
    _ ≤ 4^j*R.choose j*(2^(s-j)*(R-j).choose (s-j))*61^j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul
        ((coeff_low (hj'.trans h)).trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose j hr)))
        (bin_ratio _ _ _ (by omega) (by omega)))
    _ = 4^j*(R.choose s*s.choose j)*2^(s-j)*61^j := by
      rw [Nat.choose_mul hj']
      ring
    _ = _ := by rw [show (244:ℕ)=4*61 by decide,mul_pow];ring

private lemma den_tight (m r : ℕ) (h : 2*m ≤ r) (hr : r ≤ 9*m) :
    (den r (2*m)).natAbs^25 ≤ 61^(96*m) := by
  have hd := den_refined r (2*m) (9*m) h hr (by omega)
  have hb := bin_upper 2 7 (9*m) (2*m) (by omega)
  rw [show 9*m-2*m=7*m by omega] at hb
  have he : (2^2*7^7)^m * (den r (2*m)).natAbs ≤ (9^9*246^2)^m := by
    rw [mul_pow,← pow_mul,← pow_mul,mul_pow,← pow_mul,← pow_mul]
    apply (Nat.mul_le_mul_left _ hd).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hb
  have hn := Nat.pow_le_pow_left (by decide +kernel :
    (9^9*246^2)^25 ≤ (2^2*7^7)^25 * 61^96) m
  apply Nat.le_of_mul_le_mul_left _ (show 0 < ((2^2*7^7)^m)^25 by positivity)
  rw [← mul_pow]
  apply (Nat.pow_le_pow_left he 25).trans
  rw [pow_right_comm _ m 25,pow_right_comm _ m 25, pow_mul 61,← mul_pow]
  exact hn

private lemma large_estimate {t : ℤ} {m r a : ℕ} (hm : 1 ≤ m)
    (ht : t.natAbs ≤ 27*a) (h1 : (61:ℤ) ∣ t-1)
    (hα : (61:ℤ)^(11*m+1) ∣ -243-t^2)
    (hr : r ≤ 9*m) (hr' : 9*m ≤ r+1) (he : err t r (2*m) ≠ 0) :
    61^(179*m-25) ≤ a^25 := by
  have hdiv : (61:ℕ)^(r+2*m+1) ∣ (err t r (2*m)).natAbs := by
    rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs, Nat.cast_pow]
    exact err_dvd t h1 r (2*m) _ le_rfl ((pow_dvd_pow _ (by omega : r+2*m+1 ≤ 11*m+1)).trans hα)
  have hsize := Nat.le_of_dvd (Int.natAbs_pos.mpr he) hdiv
  have hcomp : (err t r (2*m)).natAbs ≤ (num r (2*m)).natAbs + 27*a*(den r (2*m)).natAbs := by
    unfold err
    rw [sub_eq_add_neg]
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_neg,Int.natAbs_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _
  have hpow := Nat.mul_le_mul_right (61^(9*m-r)) (hsize.trans hcomp)
  rw [← pow_add,show r+2*m+1+(9*m-r)=11*m+1 by omega,pow_succ,add_mul] at hpow
  have hnum : (num r (2*m)).natAbs * 61^(9*m-r) ≤ 4*61^(11*m) :=
    (num_estimate m r hm hr).trans (Nat.mul_le_mul_right _ (by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9*m-r ≤ 1)
      omega))
  have hden : 27*a*(den r (2*m)).natAbs*61^(9*m-r) ≤ 27*a*(den r (2*m)).natAbs*61 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : 9*m-r ≤ 1))
  have h := hpow.trans (Nat.add_le_add hnum hden)
  have hb : 61^(11*m) ≤ 61*a*(den r (2*m)).natAbs := by
    linarith only [h,Nat.zero_le (a*(den r (2*m)).natAbs)]
  have hh := Nat.pow_le_pow_left hb 25
  rw [mul_pow,mul_pow] at hh
  have hv := hh.trans (Nat.mul_le_mul_left _ (den_tight m r (by omega) hr))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 61^25*61^(96*m) by positivity)
  rw [← mul_assoc,← pow_add,← pow_add]
  rw [← pow_mul] at hv
  rw [show 179*m-25+25+96*m=11*m*25 by omega]
  exact hv.trans_eq (by rw [mul_comm (61^25),mul_assoc])

theorem tight (a α : ℕ) (ha : 61 < a) (hd : 61^α ∣ row a) :
    (61^α)^50 ≤ a^77 := by
  by_cases h : α ≤ 5235
  · exact tight_small ha hd h
  let m := (α-1)/11
  have hlower : 11*m+1 ≤ α := by unfold m;omega
  have hupper : α ≤ 11*m+11 := by unfold m;omega
  have hm : 1 ≤ m := by omega
  obtain ⟨t,h1,hα,ht⟩ := witness (by omega) (by omega) hd
  have hh := (pow_dvd_pow (61:ℤ) hlower).trans hα
  have he : 61^(179*m-25) ≤ a^25 := by
    rcases adjacent t (9*m-1) (2*m) with he|he
    · exact large_estimate hm ht h1 hh (by omega) (by omega) he
    exact large_estimate hm ht h1 hh (by omega) (by omega) he
  by_contra! hs
  have hl := Nat.pow_lt_pow_left hs (by decide : 25 ≠ 0)
  rw [pow_right_comm a,← pow_mul (61^α),← pow_mul 61] at hl
  have hu := Nat.pow_le_pow_left he 77
  rw [← pow_mul] at hu
  have hsmall : α*(50*25) ≤ (179*m-25)*77 := by omega
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 61) hsmall)) (hu.trans_lt hl)

theorem squares (p t : ℕ) (pp : p.Prime) (hd : 61^t ∣ row p) : (61^t)^5 ≤ p^9 := by
  by_cases hp : 61 < p
  · by_contra! hs
    have h := Nat.pow_lt_pow_left hs (by decide : 10 ≠ 0)
    rw [← pow_mul p,← pow_mul (61^t)] at h
    exact (not_lt_of_ge ((tight p t hp hd).trans
      (Nat.pow_le_pow_right pp.pos (by decide)))) h
  by_cases ht : t = 0
  · simp only [ht,pow_zero,one_pow]
    exact Nat.one_le_pow _ _ pp.pos
  have h1 : 61 ∣ row p := (dvd_pow_self _ ht).trans hd
  have h2 : p < 61 := by
    by_contra! h
    rw [show p=61 by omega] at h1
    exact (by decide : ¬ 61 ∣ row 61) h1
  have h3 : t = 1 := by
    by_contra! hn
    have hh := Nat.le_of_dvd (show 0 < row p by unfold row;positivity)
      ((pow_dvd_pow 61 (by omega : 2 ≤ t)).trans hd)
    unfold row at hh
    have := Nat.pow_le_pow_left (show p ≤ 60 by omega) 2
    omega
  have h4 : 10 ≤ p := by
    by_contra! h
    unfold row at h1
    by_cases hp' : p ≤ 7
    · have := Nat.pow_le_pow_left hp' 2
      omega
    have := Nat.pow_le_pow_left (show 8 ≤ p by omega) 2
    have := Nat.pow_le_pow_left (show p ≤ 9 by omega) 2
    omega
  rw [h3]
  exact le_trans (by decide : (61^1)^5 ≤ 10^9) (Nat.pow_le_pow_left h4 _)

end RedBOneOutsideHighValuationAux.Pad61

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
namespace Empty.Wheel

variable {a b c q e s α β i L G j v t : ℕ}

private lemma three_row_of_edge {p r : ℕ} (pp : p.Prime) (pr : r.Prime)
    (hr : 5 ≤ r) (hd : r ∣ row p) : 3 ∣ row r := by
  have h1 : sig (p^2)=row p := by
    rw [sig_pp pp]
    simp [Finset.sum_range_succ,row]
    ring
  rw [← h1] at hd
  obtain ⟨k,hk⟩ := (prime_index pp pr (by decide) hd).resolve_left (by omega)
  exact ⟨3*k^2+3*k+1,by unfold row;rw [show r=3*k+1 by omega];ring⟩

lemma forced_support (d : Data a b c q e s) (u : Budget a b q s α β i L G j)
    (hd : b ∣ row a ∨ a ∣ row b) (h30 : 30 ∣ q-1) : Support s q := by
  have h3 : 3 ∣ row a*row b := by
    rcases hd with h|h
    · exact dvd_mul_of_dvd_right (three_row_of_edge d.pa d.pb (by have := d.b7;omega) h) _
    exact dvd_mul_of_dvd_left (three_row_of_edge d.pb d.pa d.a5 h) _
  refine u.support d h30 ?_ h3
  have h3n : 3 ∣ q^e*s*a^2*b^2*c := by
    rw [← d.bal,mul_assoc (sig (q^e)*sig s)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 _) _
  have hP : Nat.Prime 3 := by decide
  have hn : ∀ p : ℕ, p.Prime → 3 < p → ¬3 ∣ p :=
    fun _ hp ht h => ht.ne ((Nat.prime_dvd_prime_iff_eq hP hp).mp h)
  have ha := d.a5
  have hb := d.b7
  have hc := d.bc
  have hq := u.h.hq
  have h1 := (hP.dvd_mul.mp h3n).resolve_right (hn c d.pc (by omega))
  have h2 := (hP.dvd_mul.mp h1).resolve_right (fun h =>
    hn b d.pb (by omega) (hP.dvd_of_dvd_pow h))
  have h4 := (hP.dvd_mul.mp h2).resolve_right (fun h =>
    hn a d.pa (by omega) (hP.dvd_of_dvd_pow h))
  exact (hP.dvd_mul.mp h4).resolve_left (fun h => hn q d.pq (by omega) (hP.dvd_of_dvd_pow h))

private lemma one_four {p F h : ℕ} (pp : p.Prime) (pq : q.Prime) (oq : Odd q)
    (hq : 7 ≤ q) (h3 : 3 ∣ q-1) (hn : ¬30 ∣ q-1)
    (hf : F=q^t) (he : sig (p^4)=F*h) : F=1 := by
  rcases t with _|t
  · exact hf
  have hd : q ∣ sig (p^4) := by rw [he,hf];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have h5 := (prime_index pp pq (by decide : Nat.Prime (4+1)) hd).resolve_left (by omega)
  have h2 : 2 ∣ q-1 := by obtain ⟨k,hk⟩ := oq;exact ⟨k,by omega⟩
  have h6 := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  exact (hn ((show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd h6 h5)).elim

set_option maxHeartbeats 1100000 in
private lemma cost19 {d X W : ℕ} (hq : d^14 ≤ q^5) (hp : 0<q)
    (hX : X^19 ≤ d^408*v^2*G^114) (hw : W ≤ q*X^2*G^2) :
    d^1354*W^19 ≤ v^4*(q^3*G)^266 := by
  calc
    _ ≤ d^1354*(q*X^2*G^2)^19 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)
    _ = d^1354*(q^19*(X^19)^2*G^38) := by ring
    _ ≤ d^1354*(q^19*(d^408*v^2*G^114)^2*G^38) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left hX 2)))
    _ = (d^14)^155*(q^19*v^4*G^266) := by ring
    _ ≤ (q^5)^155*(q^19*v^4*G^266) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq _)
    _ ≤ (q^5)^155*(q^19*v^4*G^266)*q^4 := Nat.le_mul_of_pos_right _ (pow_pos hp 4)
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
lemma limit (d : Data a b c q e s) (u : Budget a b q s α β i L G j)
    (h3 : 3 ∣ q-1) (hd : b ∣ row a ∨ a ∣ row b)
    (pv : v.Prime) (ov : Odd v) (hv : a ≤ v) (ht : q^t ∣ row v) :
    q=61 ∨ 2*(q^t)^5 ≤ v^6*(q^3*G)^15 ∨ 2^1354*(weight q s)^19 ≤ v^4*(q^3*G)^266 := by
  by_cases h30 : 30 ∣ q-1
  · exact .inl (forced_support d u hd h30).eq61
  right
  have hq := u.h.hq
  have hq' : 2^14 ≤ q^5 := (by decide : (2:ℕ)^14 ≤ 7^5).trans (Nat.pow_le_pow_left hq 5)
  have hs : s ∣ G*(weight q s+j) := by rw [u.hbal];exact dvd_mul_left _ _
  obtain ⟨X,F,Y,g,h,z,_,_,_,hg,hh,hz,hgz,hw,hX,hY,hF,_⟩ :=
    d.cofactor_split hq h3 u.hj u.hjq u.hG hs
  have heF : F=1 := by
    rcases hF with h1|⟨r,t,pr,hF,he⟩
    · exact h1
    exact one_four pr d.pq d.oq hq h3 h30 hF he
  have heY : Y=1 := by
    rcases hY with h1|⟨p,r,i,t,pp,_,_,_,_,_,hy,_,he,_⟩
    · exact h1
    exact one_four pp d.pq d.oq hq h3 h30 hy he
  rw [heF,heY,mul_one,one_pow,mul_one] at hw
  have hgt : g ≤ G := (Nat.le_mul_of_pos_right _ hh).trans ((Nat.le_mul_of_pos_right _ hz).trans hgz)
  rcases hX with rfl|⟨p,m,pp,op,hpa,rfl,hr⟩
  · right
    apply cost19 hq' d.pq.pos _ hw
    rw [one_pow]
    have hpos := pv.pos
    have hg' := u.hg
    exact Nat.succ_le_of_lt (by positivity)
  rcases SmallRows.outer_square_refined pp op pv ov (hpa.trans_le hv) d.pq hq hr ht with h|h
  · left
    have h2 : 2*2^125 ≤ (q^3)^15 := by
      rw [← pow_mul,show 3*15=5*9 by decide,pow_mul]
      exact (by decide : (2:ℕ)*2^125 ≤ (2^14)^9).trans (Nat.pow_le_pow_left hq' 9)
    calc
      _ ≤ 2*(2^125*v^6*g^15) := Nat.mul_le_mul_left _ h
      _ = v^6*((2*2^125)*g^15) := by ring
      _ ≤ v^6*((q^3)^15*G^15) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 (Nat.pow_le_pow_left hgt 15))
      _ = _ := by rw [mul_pow]
  right
  exact cost19 hq' d.pq.pos (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgt 114))) hw

end Empty.Wheel
end RedBOneOutsideHighValuationAux
