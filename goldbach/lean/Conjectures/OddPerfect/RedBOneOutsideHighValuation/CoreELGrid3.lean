import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Base
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELJoin
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreVLast
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Pair

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace SmallRows

lemma combine {W G m j : ℕ} (hq : 7 ≤ q)
    (hbudget : W ≤ q^15*j^8*G^20) (hj : a*j ≤ 2*W)
    (h0 : a^2*W^7*m^5*G^7*q^21 ≤ 2^5*b^8) :
    a^96*W^91*m^100*2^725 ≤ b^160 := by
  have hc : 2^881 ≤ q^315 := by
    have h := (show 2^14 ≤ 7^5 by decide).trans (Nat.pow_le_pow_left hq _)
    calc
      _ ≤ 2^(14*63) := Nat.pow_le_pow_right (by decide) (by decide)
      _ = ((2:ℕ)^14)^63 := pow_mul _ _ _
      _ ≤ (q^5)^63 := Nat.pow_le_pow_left h 63
      _ = q^(5*63) := (pow_mul q 5 63).symm
  have h1 : a^56*W^7 ≤ q^105*(2*W)^56*G^140 := by
    calc
      _ ≤ a^56*(q^15*j^8*G^20)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbudget _)
      _ = q^105*(a*j)^56*G^140 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj _))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^156 by positivity)
  calc
    _ = a^96*W^91*m^100*2^881 := by
      rw [mul_assoc]
      exact congrArg (fun z => a^96*W^91*m^100*z) (pow_add 2 725 156).symm
    _ ≤ a^96*W^91*m^100*q^315 := Nat.mul_le_mul_left _ hc
    _ = a^40*W^84*m^100*q^315*(a^56*W^7) := by ring
    _ ≤ a^40*W^84*m^100*q^315*(q^105*(2*W)^56*G^140) := Nat.mul_le_mul_left _ h1
    _ = 2^56*(a^2*W^7*m^5*G^7*q^21)^20 := by ring
    _ ≤ 2^56*(2^5*b^8)^20 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h0 _)
    _ = _ := by ring

end SmallRows

lemma Data.middle_cost (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    {m j : ℕ} (hm : row b = c*m)
    (hj : 5 ≤ j) (hjq : ¬q ∣ j) (haj : a*j ≤ 2*weight q s)
    (he : weight q s * (row a * row b * (c+1)) * q^(e+1) =
      (weight q s+j)*(a^2*b^2*c)*q^(e+1)+weight q s*(row a*row b*(c+1))) :
    a^96*(weight q s)^91*m^100*2^725 ≤ b^160 ∧
      a^2*(weight q s)^7*m^5*2^52 < b^8 := by
  let G := sig s / tailQ q s
  let W := weight q s
  let P := row a*row b*(c+1)
  let M := a^2*b^2*c
  have hq := d.large_q bad
  have ha := d.pa.pos
  have hb := d.pb.pos
  have hc := d.pc.pos
  have hp : 0 < q := d.pq.pos
  have hG : sig s = tailQ q s*G := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hg : 0 < G := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hG;exact (sig_pos d.ps).ne' hG)
  have hw : 0 < W := d.weight_pos
  have hgw : G*W = q*sig s := by unfold W weight;rw [mul_left_comm, mul_comm G, ← hG]
  have hd : s ∣ G*(W+j) := by
    have hM : 0 < M := by unfold M;positivity
    have h := d.full
    change sig (q^e)*sig s*P = 2*q^e*s*M at h
    change W*P*q^(e+1) = (W+j)*M*q^(e+1)+W*P at he
    have h1 : G*(W+j)=2*(q-1)*s := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hM (pow_pos hp (e+1)))
      have hu : (G*W)*P*q^(e+1) = q*(q-1)*(sig (q^e)*sig s*P)+(G*W)*P := by
        rw [hgw,← d.geom];ring
      rw [h] at hu
      have h2 := congrArg (fun z => G*z) he
      rw [pow_succ q e] at hu h2 ⊢
      linarith only [hu,h2]
    rw [h1]
    exact dvd_mul_left _ _
  have hbudget := d.cofactor_budget hq (d.q_mod_three bad) hj hjq hG hd
  have hu : a^2*W^7*m^5*G^7*q^21 ≤ 2^5*b^8 := by
    have hgw' : G*W ≤ 2*q*s := by
      rw [hgw]
      linarith only [Nat.mul_le_mul_left q d.size_sig.le]
    have hc' : c*m ≤ 2*b^2 := hm.symm.le.trans (row_bound (show 3 ≤ b from le_trans (by decide) d.b7)).le
    have hbad : 2^7*a^2*b^2*(q^4*s)^7 ≤ c^5 := le_of_not_gt bad
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hb 2)
    calc
      _ = a^2*b^2*q^21*m^5*(G*W)^7 := by ring
      _ ≤ a^2*b^2*q^21*m^5*(2*q*s)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgw' _)
      _ = 2^7*a^2*b^2*(q^4*s)^7*m^5 := by ring
      _ ≤ c^5*m^5 := Nat.mul_le_mul_right _ hbad
      _ = (c*m)^5 := (mul_pow _ _ _).symm
      _ ≤ (2*b^2)^5 := Nat.pow_le_pow_left hc' _
      _ = _ := by ring
  refine ⟨SmallRows.combine hq hbudget haj hu,?_⟩
  have hc' : 2^57 < q^21 :=
    (show 2^57 < 7^21 by decide).trans_le (Nat.pow_le_pow_left hq _)
  have hm0 : 0 < m := by by_contra! h;rw [show m=0 by omega,mul_zero] at hm;unfold row at hm;omega
  change a^2*W^7*m^5*2^52 < b^8
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2:ℕ)^5 by decide)
  calc
    _ = a^2*W^7*m^5*2^57 := by ring
    _ < a^2*W^7*m^5*q^21 := Nat.mul_lt_mul_of_pos_left hc' (by positivity)
    _ ≤ a^2*W^7*m^5*G^7*q^21 :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos hg _))
    _ ≤ _ := hu

structure MiddleData (a b q W m V E H P x U j : ℕ) : Prop where
  pq : q.Prime
  hq : 7 ≤ q
  ha : 10 ≤ a
  hab : 5*a ≤ b
  hoa : Odd a
  hob : Odd b
  hm : 0 < m
  hmb : m < b
  hv : 2 ≤ V
  hv6 : 6 ≤ V
  hnm : ¬a ∣ m
  hev : Even V
  hae : a ∣ E
  hs : a ∣ V ∨ a^2 ∣ E
  hh : ∃ γ : ℕ, H=q^γ
  hp : ∃ δ : ℕ, P=q^δ
  hw : ∃ w : ℕ, W=q^w
  hx : ∃ i : ℕ, x=q^i
  hA : a^2+a+1=x*U
  hu : ¬q ∣ U
  hy : W*x=P*H
  hpow : W*x*H=1+b^2*V
  hne : W*x*H ≠ x^2
  hrow : b^2+b+1+m=H*E
  hj : 5 ≤ j
  haj : a*j ≤ 2*W
  hjo : Odd j
  hjq : ¬q ∣ j
  he : a^2*(W+j)=U*V*E
  ht : b*V < 2*(W*x) ∨ b^3*V ≤ 8*m*(W*x)^2
  tail : a^96*W^91*m^100*2^725 ≤ b^160
  bad : a^2*W^7*m^5*2^52 < b^8

set_option maxHeartbeats 1500000 in
theorem Data.middle_data (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hB : c ∣ row b) :
    ∃ m V E H P x U j : ℕ, row b=c*m ∧ b^2*V=sig (q^e)*(q-1) ∧
      MiddleData a b q (weight q s) m V E H P x U j := by
  have hq := d.large_q bad
  have hS := (d.middle_square bad hB).1
  obtain ⟨hat,hbt,hbS,_⟩ := d.row_precise bad hB
  have hct : ¬ c ∣ sig s := fun ht => bad (d.from_s ht)
  have haZ := d.ab.trans ((Nat.le_of_dvd (sig_pos (pow_pos d.pq.pos e)) hbS).trans_lt d.size_S)
  obtain ⟨ha,h5⟩ := d.bsq_size bad hB
  obtain ⟨j,_,ho,hn,hj0,haj,he⟩ := d.gap_strong_floor hat hbt hct haZ ha h5
  have hj : 5 ≤ j := by omega
  obtain ⟨m,hm⟩ := hB
  have hB : c ∣ row b := ⟨m,hm⟩
  obtain ⟨_,hm0,hmb,_⟩ := d.bsq_gap_input bad hm hS hat
  obtain ⟨htail,hbad⟩ := d.middle_cost bad hm hj hn haj he
  let W := weight q s
  let x := q^(row a).factorization q
  let F := (sig s*row a).factorization q
  let Y := q^(F+1)
  let H := q^(e-F)
  let P := q^(F+1-(e-F))
  let V := sig (q^e)/b^2*(q-1)
  let U := row a / x
  have ha0 : 0 < row a := by unfold row;omega
  have hW : W = q^((sig s).factorization q+1) := by unfold W weight tailQ;rw [pow_succ']
  have hy : Y = W*x := by
    unfold Y F x
    rw [hW,Nat.factorization_mul (sig_pos d.ps).ne' ha0.ne',Finsupp.add_apply,
      ← pow_add,Nat.add_right_comm]
  obtain ⟨_,E,_,_,_,hv,_,hrow,_⟩ := d.load_pair hm hS
  change row b+m = H*E at hrow
  change 2 ≤ V at hv
  obtain ⟨hf,hpow,h2⟩ := d.tight_pair bad hm hS
  change e-F < F+1 at hf
  change Y*H = 1+b^2*V at hpow
  have hyp : Y = P*H := by unfold Y P H;rw [← pow_add,Nat.sub_add_cancel hf.le]
  have hA : row a=x*U := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hu : ¬q ∣ U := d.pq.coprime_iff_not_dvd.mp (coprime_div_pow_factorization d.pq ha0.ne').symm
  have hev : Even V := by
    obtain ⟨t,ht⟩ := d.oq
    exact (show Even (q-1) from ⟨t,by omega⟩).mul_left _
  have hs : b^2*V=sig (q^e)*(q-1) := by
    unfold V
    rw [← mul_assoc,Nat.mul_div_cancel' hS]
  have hz : W*x*H=q^(e+1) := by rw [← hy,hpow,hs,add_comm,d.geom]
  have hne : W*x*H ≠ x^2 := by
    intro h
    rw [hz] at h
    unfold x at h
    rw [← pow_mul] at h
    have h1 := (Nat.pow_le_pow_iff_right d.pq.one_lt).mp h.le
    have h2' := (Nat.pow_le_pow_iff_right d.pq.one_lt).mp h.ge
    obtain ⟨i,hi⟩ := d.even
    omega
  have hc : (c+1)/2 ∣ H*E := by
    rw [← hrow,hm,show c*m+m=(c+1)*m by ring]
    exact dvd_mul_of_dvd_left
      (Nat.div_dvd_of_dvd (by obtain ⟨i,hi⟩ := d.oc;exact ⟨i+1,by omega⟩)) _
  have hcp : a.Coprime H := ((Nat.coprime_primes d.pa d.pq).mpr d.qa.ne').pow_right _
  have hae : a ∣ E := hcp.dvd_of_dvd_mul_left ((d.middle_return bad hB).2.trans hc)
  have hse : a ∣ V ∨ a^2 ∣ E := by
    by_cases h : a ∣ V
    · exact .inl h
    have hns : ¬a ∣ sig (q^e) := by
      intro h'
      have hd : a ∣ b^2*V := by rw [hs];exact dvd_mul_of_dvd_left h' _
      exact h ((((Nat.coprime_primes d.pa d.pb).mpr d.ab.ne).pow_right 2).dvd_of_dvd_mul_left hd)
    have hd := ((d.pa.coprime_iff_not_dvd.mpr hns).pow_left 2).dvd_of_dvd_mul_left
      (d.middle_source bad hB).2
    exact .inr ((hcp.pow_left 2).dvd_of_dvd_mul_left (hd.trans hc))
  have he' : W*row a*(row b+m)*q^(e+1) =
      (W+j)*a^2*b^2*q^(e+1)+W*row a*(row b+m) := by
    apply Nat.eq_of_mul_eq_mul_left d.pc.pos
    change W * (row a * row b * (c+1)) * q^(e+1) =
      (W+j)*(a^2*b^2*c)*q^(e+1)+W*(row a*row b*(c+1)) at he
    rw [hm] at he ⊢
    linarith only [he]
  have hwey : W*row a*(row b+m)=q^(e+1)*U*E := by rw [hA,hrow,← hz];ring
  have heq : a^2*(W+j)=U*V*E := by
    rw [hwey] at he'
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (pow_pos d.pb.pos 2) (pow_pos d.pq.pos (e+1)))
    have h0 := hz.symm.trans ((congrArg (fun t => t*H) hy.symm).trans hpow)
    linarith only [he',congrArg (fun t => q^(e+1)*U*E*t) h0]
  have hv6 : 6 ≤ V := by
    have hdiv : q-1 ∣ V := dvd_mul_left _ _
    exact (show 6 ≤ q-1 by omega).trans (Nat.le_of_dvd (by omega) hdiv)
  have hnm : ¬a ∣ m := by
    intro h
    apply (d.middle_source bad hB).1
    rw [hm]
    exact dvd_mul_of_dvd_right h _
  refine ⟨m,V,E,H,P,x,U,j,hm,hs,d.pq,hq,ha,h5,d.oa,d.ob,hm0,hmb,hv,hv6,hnm,hev,hae,hse,
    ⟨_,rfl⟩,⟨_,rfl⟩,⟨_,hW⟩,⟨_,rfl⟩,hA,hu,hy.symm.trans hyp,
    (by rw [← hy];exact hpow),hne,hrow,hj,haj,ho,hn,heq,?_,htail,hbad⟩
  rw [← hy]
  exact h2

theorem MiddleData.long {W m V E H P x U j : ℕ} (d : MiddleData a b q W m V E H P x U j) :
    ¬ a ∣ V ∧ a^2 ∣ E ∧ x < W := by
  obtain ⟨γ,hh⟩ := d.hh
  obtain ⟨δ,hp⟩ := d.hp
  obtain ⟨w,hw⟩ := d.hw
  obtain ⟨i,hx⟩ := d.hx
  have hn : ¬ a ∣ V := by
    intro h
    exact d.bad.not_ge (VReturn.cost d.pq d.hq d.ha d.hab d.hoa d.hob d.hm d.hmb d.hv
      d.hev h d.hae hh hp hw hx d.hA d.hu d.hy d.hpow d.hne d.hrow d.hj d.haj d.hjo
      d.hjq d.he d.ht d.tail)
  have h := d.hs.resolve_left hn
  refine ⟨hn,h,lt_of_not_ge ?_⟩
  intro h'
  exact d.bad.not_ge (EReturn.short d.pq d.ha d.hab d.hm d.hmb d.hv h hw hx d.hA
    d.hpow d.hrow d.hj d.haj d.he d.tail h')

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace ELong
namespace Grid

set_option maxRecDepth 4096 in
set_option maxHeartbeats 79650000 in
lemma Cell13.close {y : Point} (d : Cell13 y) : False := by
  rcases d.udiscSuper4 with ldiscSuper4|ldiscSuper4
  · rcases d.ulin9 with llin9|llin9|llin9
    · rcases d.udiscUV2 with ldiscUV2|ldiscUV2|ldiscUV2|ldiscUV2
      · rcases d.ugap_x with lgap_x|lgap_x
        · exact reject ⟨0,0,0,0,0,-27,-441,0,0,0,0,0,0,0,0,-4690⟩ d.nn
            (plus (plus (plus (times 111 d.h5) (times 69 d.h8)) (plus (times 207 d.h10) (times 24 d.z0))) (plus (plus (times 116 d.z2) (times 63 d.hbad)) (plus (times 45 ldiscUV2) (times 96 lgap_x)))) (by decide) rfl
        · rcases d.uDhi with lDhi|lDhi|lDhi|lDhi
          · exact reject ⟨0,0,0,0,0,-20436,-495508,0,0,0,0,0,0,0,0,-4624993⟩ d.nn
              (plus (plus (plus (plus (times 203172 d.h10) (times 52896 d.h12)) (times 52896 d.h14)) (plus (plus (times 168527 d.z2) (times 40 d.z3)) (times 96844 d.hbad))) (plus (plus (plus (times 52896 ldiscSuper4) (times 6460 llin9)) (times 32460 ldiscUV2)) (plus (times 46488 lgap_x) (times 98312 lDhi)))) (by decide) rfl
          · rcases d.uDeltan with lDeltan|lDeltan|lDeltan|lDeltan|lDeltan
            · exact reject ⟨0,0,0,0,-13,-9,-28,0,0,0,0,0,0,0,0,-353⟩ d.nn
                (plus (plus (plus (times 13 d.h10) (times 7 d.z2)) (times 4 d.hbad)) (plus (plus ldiscUV2 (times 4 lgap_x)) (times 10 lDeltan))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-78,0,-1344,0,0,0,0,0,0,0,0,-14393⟩ d.nn
                (plus (plus (plus (times 228 d.h8) (times 504 d.h10)) (plus (times 42 d.z0) (times 355 d.z2))) (plus (plus (times 192 d.hbad) (times 126 ldiscUV2)) (plus (times 444 lgap_x) (times 168 lDeltan)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-1081876,0,0,0,0,0,0,0,0,-11238969⟩ d.nn
                (plus (plus (plus (plus (times 817720 d.h10) (times 119624 d.h12)) (times 119624 d.h14)) (plus (plus (times 547299 d.z2) (times 248 d.z3)) (times 316108 d.hbad))) (plus (plus (plus (times 119624 ldiscSuper4) (times 40052 llin9)) (times 174524 ldiscUV2)) (plus (plus (times 378376 lgap_x) (times 192872 lDhi)) (times 54900 lDeltan)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-21676,0,0,0,0,0,0,0,0,-208119⟩ d.nn
                (plus (plus (plus (plus (times 15280 d.h10) (times 5984 d.h12)) (times 5984 d.h14)) (plus (plus (times 14349 d.z2) (times 8 d.z3)) (times 8308 d.hbad))) (plus (plus (plus (times 5984 ldiscSuper4) (times 1292 llin9)) (times 2324 ldiscUV2)) (plus (plus (times 9136 lgap_x) (times 3152 lDhi)) (times 3660 lDeltan)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,-2,-84,0,0,0,0,0,-8,0,0,-705⟩ d.nn
                (plus (plus (plus (times 18 d.h10) (times 8 d.h14)) (plus (times 4 d.z0) (times 21 d.z2))) (plus (plus (times 12 d.hbad) (times 4 ldiscUV2)) (plus (times 8 lDhi) (times 6 lDeltan)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-17,-11,-392,0,0,0,0,0,-20,0,0,-3762⟩ d.nn
              (plus (plus (plus (times 127 d.h10) (times 20 d.h14)) (plus (times 98 d.z2) (times 56 d.hbad))) (plus (plus (times 29 ldiscUV2) (times 36 lgap_x)) (times 40 lDhi))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-97,0,-1848,0,0,0,0,0,-26,0,0,-17460⟩ d.nn
              (plus (plus (plus (times 684 d.h10) (times 26 d.h14)) (plus (times 17 d.z0) (times 462 d.z2))) (plus (plus (times 264 d.hbad) (times 171 ldiscUV2)) (plus (times 444 lgap_x) (times 120 lDhi)))) (by decide) rfl
      · rcases d.uDhi with lDhi|lDhi|lDhi|lDhi
        · exact reject ⟨0,0,0,0,0,-1616,-13164,0,0,0,-5476,0,0,0,0,-207823⟩ d.nn
            (plus (plus (plus (plus (times 2872 d.h5) (times 22024 d.h10)) (times 5476 d.h12)) (plus (times 12221 d.z2) (times 8 d.z3))) (plus (plus (times 7092 d.hbad) (times 1292 llin9)) (plus (times 2364 ldiscUV2) (times 7960 lDhi)))) (by decide) rfl
        · rcases d.ugap_x with lgap_x|lgap_x
          · exact reject ⟨0,0,0,0,-36,-36,-168,0,0,0,0,0,0,0,0,-1841⟩ d.nn
              (plus (plus (plus (times 48 d.h5) (times 12 d.h8)) (plus (times 84 d.h10) (times 43 d.z2))) (plus (plus (times 24 d.hbad) (times 12 ldiscUV2)) (times 48 lgap_x))) (by decide) rfl
          · rcases d.uDeltan with lDeltan|lDeltan|lDeltan|lDeltan|lDeltan
            · exact reject ⟨0,0,0,0,-12,-6,-28,0,0,0,-4,0,0,0,0,-373⟩ d.nn
                (plus (plus (plus (times 14 d.h10) (times 4 d.h12)) (times 7 d.z2)) (plus (plus (times 4 d.hbad) (times 4 lgap_x)) (times 10 lDeltan))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-58,0,-336,0,0,0,-42,0,0,0,0,-3831⟩ d.nn
                (plus (plus (plus (times 36 d.h8) (times 140 d.h10)) (plus (times 42 d.h12) (times 87 d.z2))) (plus (plus (times 48 d.hbad) (times 14 ldiscUV2)) (plus (times 132 lgap_x) (times 56 lDeltan)))) (by decide) rfl
            · rcases d.uDel with lDel|lDel|lDel|lDel|lDel
              · exact reject ⟨0,0,0,0,-58,0,-336,0,0,0,-42,0,0,0,0,-3831⟩ d.nn
                  (plus (plus (plus (times 36 d.h8) (times 140 d.h10)) (plus (times 42 d.h12) (times 87 d.z2))) (plus (plus (times 48 d.hbad) (times 14 ldiscUV2)) (plus (times 132 lgap_x) (times 56 lDel)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,-6438,0,-43740,0,0,0,0,0,0,0,0,-318665⟩ d.nn
                  (plus (plus (plus (plus (times 29064 d.h10) (times 19865 d.z2)) (times 8 d.z3)) (plus (times 11460 d.hbad) (times 1292 llin9))) (plus (plus (times 7266 ldiscUV2) (times 4274 lDhi)) (plus (times 1496 lDeltan) (times 23294 lDel)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,-600,-298,-1820,0,0,0,0,0,-28,0,0,-17919⟩ d.nn
                  (plus (plus (plus (times 682 d.h10) (times 28 d.h14)) (plus (times 455 d.z2) (times 260 d.hbad))) (plus (plus (times 96 ldiscUV2) (times 10 lDeltan)) (times 440 lDel))) (by decide) rfl
              · exact reject ⟨0,0,0,0,-284,-204,-2184,0,0,0,0,0,0,0,0,-24151⟩ d.nn
                  (plus (plus (plus (times 516 d.h8) (times 796 d.h10)) (plus (times 589 d.z2) (times 312 d.hbad))) (plus (plus (times 148 ldiscUV2) (times 112 lDhi)) (times 240 lDel))) (by decide) rfl
              · exact reject ⟨0,0,0,0,-64,-24,-252,0,0,0,0,0,-27,0,0,-2530⟩ d.nn
                  (plus (plus (plus (times 56 d.h10) (times 27 d.h14)) (plus (times 63 d.z2) (times 36 d.hbad))) (plus (plus (times 8 ldiscUV2) (times 20 lDhi)) (times 33 lDel))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,-92258,-647820,0,0,0,0,0,0,0,0,-5108979⟩ d.nn
                (plus (plus (plus (plus (times 371586 d.h10) (times 251255 d.z2)) (times 80 d.z3)) (plus (times 144660 d.hbad) (times 12920 llin9))) (plus (plus (times 69832 ldiscUV2) (times 29892 lDhi)) (plus (times 69860 lgap_x) (times 117238 lDeltan)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-20,-18,-420,0,0,0,0,0,-48,0,0,-3629⟩ d.nn
                (plus (plus (plus (times 82 d.h10) (times 48 d.h14)) (plus (times 105 d.z2) (times 60 d.hbad))) (plus (plus (times 16 ldiscUV2) (times 40 lDhi)) (times 30 lDeltan))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-8,-4,-140,0,0,0,-24,0,0,0,0,-1481⟩ d.nn
            (plus (plus (plus (times 12 d.h5) (times 68 d.h10)) (plus (times 24 d.h12) (times 35 d.z2))) (plus (plus (times 20 d.hbad) (times 4 ldiscUV2)) (times 16 lDhi))) (by decide) rfl
        · rcases d.uDeltan with lDeltan|lDeltan|lDeltan|lDeltan|lDeltan
          · exact reject ⟨0,0,0,0,-12,-8,-28,0,0,0,-4,0,0,0,0,-377⟩ d.nn
              (plus (plus (plus (times 4 d.h5) (times 16 d.h10)) (times 4 d.h12)) (plus (plus (times 7 d.z2) (times 4 d.hbad)) (times 12 lDeltan))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,-20,-196,0,0,0,-28,0,0,0,0,-1835⟩ d.nn
              (plus (plus (plus (times 100 d.h5) (times 124 d.h10)) (plus (times 28 d.h12) (times 49 d.z2))) (plus (plus (times 28 d.hbad) (times 12 ldiscUV2)) (plus (times 12 lDhi) (times 36 lDeltan)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-117832,0,-225836,0,0,0,-620156,0,0,0,0,-10943467⟩ d.nn
              (plus (plus (plus (plus (times 1554024 d.h10) (times 620156 d.h12)) (times 654769 d.z2)) (plus (times 536 d.z3) (times 381428 d.hbad))) (plus (plus (times 86564 llin9) (times 78428 ldiscUV2)) (plus (times 213480 lDhi) (times 171392 lDeltan)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,-126428,-565788,0,0,0,0,0,0,0,0,-4586829⟩ d.nn
              (plus (plus (plus (plus (times 73756 d.h5) (times 405196 d.h10)) (times 248607 d.z2)) (plus (times 96 d.z3) (times 143364 d.hbad))) (plus (plus (times 15504 llin9) (times 69692 ldiscUV2)) (plus (times 31840 lDhi) (times 114488 lDeltan)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-780,-598,-5740,0,0,0,0,0,-608,0,0,-54159⟩ d.nn
              (plus (plus (plus (times 1302 d.h10) (times 608 d.h14)) (plus (times 1435 d.z2) (times 820 d.hbad))) (plus (plus (times 176 ldiscUV2) (times 440 lDhi)) (times 370 lDeltan))) (by decide) rfl
      · rcases d.uDhi with lDhi|lDhi|lDhi|lDhi
        · exact reject ⟨0,0,0,0,0,-28989,-189236,0,0,0,0,0,0,0,0,-2403773⟩ d.nn
            (plus (plus (plus (plus (times 32460 d.h5) (times 156687 d.h10)) (times 66954 d.h12)) (plus (plus (times 66954 d.h14) (times 136609 d.z2)) (times 80 d.z3))) (plus (plus (plus (times 79148 d.hbad) (times 66954 ldiscSuper4)) (times 12920 llin9)) (plus (times 7593 ldiscUV2) (times 88576 lDhi)))) (by decide) rfl
        · rcases d.ugap_x with lgap_x|lgap_x
          · exact reject ⟨0,0,0,0,0,-54,-882,0,0,0,0,0,0,0,0,-10820⟩ d.nn
              (plus (plus (plus (times 222 d.h5) (times 138 d.h8)) (plus (times 414 d.h10) (times 93 d.z0))) (plus (plus (times 232 d.z2) (times 126 d.hbad)) (plus (times 45 ldiscUV2) (times 192 lgap_x)))) (by decide) rfl
          · rcases d.uDeltan with lDeltan|lDeltan|lDeltan|lDeltan|lDeltan
            · exact reject ⟨0,0,0,0,-18,0,-182,0,0,0,0,0,-14,0,0,-2384⟩ d.nn
                (plus (plus (plus (times 30 d.h8) (times 56 d.h10)) (plus (times 14 d.h14) (times 48 d.z2))) (plus (plus (times 26 d.hbad) (times 7 ldiscUV2)) (plus (times 26 lgap_x) (times 35 lDeltan)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-78,0,-1344,0,0,0,0,0,0,0,0,-16409⟩ d.nn
                (plus (plus (plus (times 228 d.h8) (times 504 d.h10)) (plus (times 105 d.z0) (times 355 d.z2))) (plus (plus (times 192 d.hbad) (times 63 ldiscUV2)) (plus (times 444 lgap_x) (times 168 lDeltan)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-2216884,0,0,0,0,0,0,0,0,-23238705⟩ d.nn
                (plus (plus (plus (plus (times 1027160 d.h10) (times 329064 d.h12)) (times 329064 d.h14)) (plus (plus (times 768541 d.z2) (times 192 d.z3)) (times 441772 d.hbad))) (plus (plus (plus (times 329064 ldiscSuper4) (times 31008 llin9)) (times 87262 ldiscUV2)) (plus (plus (times 273176 lDhi) (times 416792 lgap_x)) (times 107246 lDeltan)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-655820,0,0,0,0,0,0,0,0,-6354735⟩ d.nn
                (plus (plus (plus (plus (times 333836 d.h10) (times 194396 d.h12)) (times 194396 d.h14)) (plus (plus (times 360415 d.z2) (times 176 d.z3)) (times 208340 d.hbad))) (plus (plus (plus (times 194396 ldiscSuper4) (times 28424 llin9)) (times 17430 ldiscUV2)) (plus (plus (times 71668 lDhi) (times 203316 lgap_x)) (times 107246 lDeltan)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,-2,-84,0,0,0,0,0,-8,0,0,-769⟩ d.nn
                (plus (plus (plus (times 18 d.h10) (times 8 d.h14)) (plus (times 6 d.z0) (times 21 d.z2))) (plus (plus (times 12 d.hbad) (times 2 ldiscUV2)) (plus (times 8 lDhi) (times 6 lDeltan)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,-13,-280,0,0,0,0,0,-14,0,0,-2968⟩ d.nn
            (plus (plus (plus (times 24 d.h5) (times 101 d.h10)) (plus (times 14 d.h14) (times 12 d.z0))) (plus (plus (times 70 d.z2) (times 40 d.hbad)) (plus (times 11 ldiscUV2) (times 32 lDhi)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,-64943,-450940,0,0,0,0,0,0,0,0,-5661615⟩ d.nn
            (plus (plus (plus (plus (times 266884 d.h5) (times 381013 d.h10)) (times 107022 d.h12)) (plus (plus (times 107022 d.h14) (times 237755 d.z2)) (times 112 d.z3))) (plus (plus (plus (times 137380 d.hbad) (times 107022 ldiscSuper4)) (times 18088 llin9)) (plus (times 26131 ldiscUV2) (times 88576 lDhi)))) (by decide) rfl
      · rcases d.ugap_x with lgap_x|lgap_x
        · exact reject ⟨0,0,0,0,0,-216,-3528,0,0,0,0,0,0,0,0,-45595⟩ d.nn
            (plus (plus (plus (times 768 d.h5) (times 852 d.h8)) (plus (times 1656 d.h10) (times 132 d.z0))) (plus (plus (times 953 d.z2) (times 504 d.hbad)) (plus (times 180 ldiscUV2) (times 528 lgap_x)))) (by decide) rfl
        · rcases d.uDhi with lDhi|lDhi|lDhi|lDhi
          · exact reject ⟨0,0,0,0,0,-36,-840,0,0,0,0,0,0,0,0,-9157⟩ d.nn
              (plus (plus (plus (times 60 d.h8) (times 324 d.h10)) (plus (times 24 d.z0) (times 215 d.z2))) (plus (plus (times 120 d.hbad) (times 36 ldiscUV2)) (plus (times 72 lgap_x) (times 96 lDhi)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-192,0,-5208,0,0,0,0,0,0,0,0,-58537⟩ d.nn
              (plus (plus (plus (times 348 d.h8) (times 2016 d.h10)) (plus (times 84 d.z0) (times 1331 d.z2))) (plus (plus (times 744 d.hbad) (times 252 ldiscUV2)) (plus (times 1248 lgap_x) (times 336 lDhi)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-178,-122,-1764,0,0,0,0,0,-90,0,0,-19249⟩ d.nn
              (plus (plus (plus (times 586 d.h10) (times 90 d.h14)) (plus (times 441 d.z2) (times 252 d.hbad))) (plus (plus (times 58 ldiscUV2) (times 162 lgap_x)) (times 180 lDhi))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-68,0,-1232,0,0,0,0,0,-28,0,0,-14593⟩ d.nn
              (plus (plus (plus (times 132 d.h8) (times 448 d.h10)) (plus (times 28 d.h14) (times 319 d.z2))) (plus (plus (times 176 d.hbad) (times 56 ldiscUV2)) (plus (times 260 lgap_x) (times 56 lDhi)))) (by decide) rfl
    · rcases d.udiscUV2 with ldiscUV2|ldiscUV2|ldiscUV2|ldiscUV2
      · rcases d.ugap_x with lgap_x|lgap_x
        · exact reject ⟨0,0,0,0,0,-27,-441,0,0,0,0,0,0,0,0,-4690⟩ d.nn
            (plus (plus (plus (times 111 d.h5) (times 69 d.h8)) (plus (times 207 d.h10) (times 24 d.z0))) (plus (plus (times 116 d.z2) (times 63 d.hbad)) (plus (times 45 ldiscUV2) (times 96 lgap_x)))) (by decide) rfl
        · rcases d.uDhi with lDhi|lDhi|lDhi|lDhi
          · exact reject ⟨0,0,0,0,0,-1383,-41167,0,0,0,0,0,0,0,0,-378135⟩ d.nn
              (plus (plus (plus (plus (times 14091 d.h10) (times 3648 d.h12)) (times 3648 d.h14)) (plus (plus (times 11731 d.z2) d.z3) (times 6717 d.hbad))) (plus (plus (plus (times 3648 ldiscSuper4) (times 323 llin9)) (times 2265 ldiscUV2)) (plus (times 3294 lgap_x) (times 6786 lDhi)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-465,0,-5383,0,0,0,0,0,0,0,0,-68721⟩ d.nn
              (plus (plus (plus (plus (times 4320 d.h10) (times 360 d.z0)) (times 2785 d.z2)) (plus d.z3 (times 1605 d.hbad))) (plus (plus (times 323 llin9) (times 1080 ldiscUV2)) (plus (times 2970 lgap_x) (times 930 lDhi)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-17,-11,-392,0,0,0,0,0,-20,0,0,-3762⟩ d.nn
              (plus (plus (plus (times 127 d.h10) (times 20 d.h14)) (plus (times 98 d.z2) (times 56 d.hbad))) (plus (plus (times 29 ldiscUV2) (times 36 lgap_x)) (times 40 lDhi))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-97,0,-1848,0,0,0,0,0,-26,0,0,-17460⟩ d.nn
              (plus (plus (plus (times 684 d.h10) (times 26 d.h14)) (plus (times 17 d.z0) (times 462 d.z2))) (plus (plus (times 264 d.hbad) (times 171 ldiscUV2)) (plus (times 444 lgap_x) (times 120 lDhi)))) (by decide) rfl
      · rcases d.uDhi with lDhi|lDhi|lDhi|lDhi
        · exact reject ⟨0,0,0,0,0,-2100,-42112,0,0,0,-7260,0,0,0,0,-485859⟩ d.nn
            (plus (plus (plus (plus (times 4020 d.h5) (times 29100 d.h10)) (times 7260 d.h12)) (plus (times 16285 d.z2) (times 4 d.z3))) (plus (plus (times 9360 d.hbad) (times 1292 llin9)) (plus (times 3120 ldiscUV2) (times 10440 lDhi)))) (by decide) rfl
        · rcases d.ugap_x with lgap_x|lgap_x
          · exact reject ⟨0,0,0,0,-36,-36,-168,0,0,0,0,0,0,0,0,-1841⟩ d.nn
              (plus (plus (plus (times 48 d.h5) (times 12 d.h8)) (plus (times 84 d.h10) (times 43 d.z2))) (plus (plus (times 24 d.hbad) (times 12 ldiscUV2)) (times 48 lgap_x))) (by decide) rfl
          · rcases d.uDeltan with lDeltan|lDeltan|lDeltan|lDeltan|lDeltan
            · exact reject ⟨0,0,0,0,-12,-6,-28,0,0,0,-4,0,0,0,0,-373⟩ d.nn
                (plus (plus (plus (times 14 d.h10) (times 4 d.h12)) (times 7 d.z2)) (plus (plus (times 4 d.hbad) (times 4 lgap_x)) (times 10 lDeltan))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-58,0,-336,0,0,0,-42,0,0,0,0,-3831⟩ d.nn
                (plus (plus (plus (times 36 d.h8) (times 140 d.h10)) (plus (times 42 d.h12) (times 87 d.z2))) (plus (plus (times 48 d.hbad) (times 14 ldiscUV2)) (plus (times 132 lgap_x) (times 56 lDeltan)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-40,0,-1183,0,0,0,-1425,0,0,0,0,-36406⟩ d.nn
                (plus (plus (plus (plus (times 4070 d.h10) (times 1425 d.h12)) (times 1735 d.z2)) (plus d.z3 (times 1005 d.hbad))) (plus (plus (times 323 llin9) (times 305 ldiscUV2)) (plus (times 710 lDhi) (times 510 lDeltan)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,-25182,-230804,0,0,0,0,0,0,0,0,-1849959⟩ d.nn
                (plus (plus (plus (plus (times 101694 d.h10) (times 69215 d.z2)) (times 8 d.z3)) (plus (times 39660 d.hbad) (times 2584 llin9))) (plus (plus (times 19128 ldiscUV2) (times 8028 lDhi)) (plus (times 19260 lgap_x) (times 32202 lDeltan)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-20,-18,-420,0,0,0,0,0,-48,0,0,-3629⟩ d.nn
                (plus (plus (plus (times 82 d.h10) (times 48 d.h14)) (plus (times 105 d.z2) (times 60 d.hbad))) (plus (plus (times 16 ldiscUV2) (times 40 lDhi)) (times 30 lDeltan))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-8,-4,-140,0,0,0,-24,0,0,0,0,-1481⟩ d.nn
            (plus (plus (plus (times 12 d.h5) (times 68 d.h10)) (plus (times 24 d.h12) (times 35 d.z2))) (plus (plus (times 20 d.hbad) (times 4 ldiscUV2)) (times 16 lDhi))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-144,0,-2359,0,0,0,-1737,0,0,0,0,-51642⟩ d.nn
            (plus (plus (plus (plus (times 2304 d.h5) (times 4758 d.h10)) (times 1737 d.h12)) (plus (times 2029 d.z2) d.z3)) (plus (plus (times 1173 d.hbad) (times 323 llin9)) (plus (times 321 ldiscUV2) (times 774 lDhi)))) (by decide) rfl
      · rcases d.ugap_x with lgap_x|lgap_x
        · exact reject ⟨0,0,0,0,0,-54,-882,0,0,0,0,0,0,0,0,-10820⟩ d.nn
            (plus (plus (plus (times 222 d.h5) (times 138 d.h8)) (plus (times 414 d.h10) (times 93 d.z0))) (plus (plus (times 232 d.z2) (times 126 d.hbad)) (plus (times 45 ldiscUV2) (times 192 lgap_x)))) (by decide) rfl
        · rcases d.uDhi with lDhi|lDhi|lDhi|lDhi
          · exact reject ⟨0,0,0,0,0,-1,-56,0,0,0,0,0,0,0,0,-520⟩ d.nn
              (plus (plus (plus (plus (times 15 d.h10) (times 6 d.h12)) (times 6 d.h14)) (plus (times 14 d.z2) (times 8 d.hbad))) (plus (plus (times 6 ldiscSuper4) ldiscUV2) (plus (times 4 lgap_x) (times 8 lDhi)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-465,0,-5383,0,0,0,0,0,0,0,0,-86001⟩ d.nn
              (plus (plus (plus (plus (times 4320 d.h10) (times 900 d.z0)) (times 2785 d.z2)) (plus d.z3 (times 1605 d.hbad))) (plus (plus (times 323 llin9) (times 540 ldiscUV2)) (plus (times 2970 lgap_x) (times 930 lDhi)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-58,0,-2352,0,0,0,0,0,-164,0,0,-25224⟩ d.nn
              (plus (plus (plus (times 696 d.h10) (times 164 d.h14)) (plus (times 65 d.z0) (times 588 d.z2))) (plus (plus (times 336 d.hbad) (times 87 ldiscUV2)) (plus (times 216 lgap_x) (times 240 lDhi)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-194,0,-3696,0,0,0,0,0,-52,0,0,-40392⟩ d.nn
              (plus (plus (plus (times 1368 d.h10) (times 52 d.h14)) (plus (times 205 d.z0) (times 924 d.z2))) (plus (plus (times 528 d.hbad) (times 171 ldiscUV2)) (plus (times 888 lgap_x) (times 240 lDhi)))) (by decide) rfl
      · rcases d.ugap_x with lgap_x|lgap_x
        · exact reject ⟨0,0,0,0,0,-216,-3528,0,0,0,0,0,0,0,0,-45595⟩ d.nn
            (plus (plus (plus (times 768 d.h5) (times 852 d.h8)) (plus (times 1656 d.h10) (times 132 d.z0))) (plus (plus (times 953 d.z2) (times 504 d.hbad)) (plus (times 180 ldiscUV2) (times 528 lgap_x)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-4920,0,-99008,0,0,0,0,0,0,0,0,-4153141⟩ d.nn
            (plus (plus (plus (plus (times 162060 d.h8) (times 171360 d.h10)) (times 7140 d.z0)) (plus (times 118855 d.z2) (times 56 d.z3))) (plus (plus (times 60960 d.hbad) (times 18088 llin9)) (plus (times 21420 ldiscUV2) (times 59280 lgap_x)))) (by decide) rfl
    · rcases d.udiscUV2 with ldiscUV2|ldiscUV2|ldiscUV2|ldiscUV2
      · rcases d.ugap_x with lgap_x|lgap_x
        · exact reject ⟨0,0,0,0,0,-27,-441,0,0,0,0,0,0,0,0,-4690⟩ d.nn
            (plus (plus (plus (times 111 d.h5) (times 69 d.h8)) (plus (times 207 d.h10) (times 24 d.z0))) (plus (plus (times 116 d.z2) (times 63 d.hbad)) (plus (times 45 ldiscUV2) (times 96 lgap_x)))) (by decide) rfl
        · rcases d.uDhi with lDhi|lDhi|lDhi|lDhi
          · exact reject ⟨0,0,0,0,0,-2657,-83586,0,0,0,0,0,0,0,0,-861586⟩ d.nn
              (plus (plus (plus (plus (times 45989 d.h10) (times 10792 d.h12)) (times 10792 d.h14)) (plus (plus (times 38044 d.z2) (times 15 d.z3)) (times 21943 d.hbad))) (plus (plus (plus (times 10792 ldiscSuper4) (times 1615 llin9)) (times 8135 ldiscUV2)) (plus (times 14526 lgap_x) (times 20394 lDhi)))) (by decide) rfl
          · rcases d.uDeltan with lDeltan|lDeltan|lDeltan|lDeltan|lDeltan
            · exact reject ⟨0,0,0,0,-13,-9,-28,0,0,0,0,0,0,0,0,-353⟩ d.nn
                (plus (plus (plus (times 13 d.h10) (times 7 d.z2)) (times 4 d.hbad)) (plus (plus ldiscUV2 (times 4 lgap_x)) (times 10 lDeltan))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-78,0,-1344,0,0,0,0,0,0,0,0,-14393⟩ d.nn
                (plus (plus (plus (times 228 d.h8) (times 504 d.h10)) (plus (times 42 d.z0) (times 355 d.z2))) (plus (plus (times 192 d.hbad) (times 126 ldiscUV2)) (plus (times 444 lgap_x) (times 168 lDeltan)))) (by decide) rfl
            · rcases d.udiscB2 with ldiscB2|ldiscB2|ldiscB2
              · rcases d.uDn with lDn|lDn|lDn|lDn|lDn|lDn
                · exact reject ⟨0,0,0,0,0,0,-1372,0,0,0,0,0,0,0,0,-12127⟩ d.nn
                    (plus (plus (plus (plus (times 560 d.h10) (times 38 d.z0)) (times 343 d.z2)) (plus (times 196 d.hbad) (times 140 ldiscUV2))) (plus (plus (times 404 lgap_x) (times 68 lDhi)) (plus (times 26 lDeltan) (times 84 lDn)))) (by decide) rfl
                · exact reject ⟨0,0,0,0,-13,-11,-28,0,0,0,0,0,0,0,0,-354⟩ d.nn
                    (plus (plus (plus (times 15 d.h10) (times 7 d.z2)) (times 4 d.hbad)) (plus (plus ldiscUV2 lDeltan) (times 11 lDn))) (by decide) rfl
                · exact reject ⟨0,0,0,0,0,0,-980,0,0,0,0,0,0,0,0,-7561⟩ d.nn
                    (plus (plus (plus (plus (times 392 d.h10) (times 18 d.z0)) (times 245 d.z2)) (plus (times 140 d.hbad) (times 100 ldiscUV2))) (plus (plus (times 136 lgap_x) (times 14 lDeltan)) (plus (times 8 ldiscB2) (times 104 lDn)))) (by decide) rfl
                · exact reject ⟨0,0,0,0,-35,0,-1512,0,0,0,0,0,-130,0,0,-12648⟩ d.nn
                    (plus (plus (plus (times 372 d.h10) (times 130 d.h14)) (plus (times 31 d.z0) (times 378 d.z2))) (plus (plus (times 216 d.hbad) (times 93 ldiscUV2)) (plus (times 120 lDhi) (times 132 lDn)))) (by decide) rfl
                · exact reject ⟨0,0,0,0,0,0,-245130,0,0,0,0,0,0,0,0,-1984712⟩ d.nn
                    (plus (plus (plus (plus (times 86695 d.h10) (times 10316 d.h12)) (times 10316 d.h14)) (plus (plus (times 64712 d.z2) (times 3 d.z3)) (times 37019 d.hbad))) (plus (plus (plus (times 10316 ldiscSuper4) (times 323 llin9)) (times 22021 ldiscUV2)) (plus (plus (times 33051 lgap_x) (times 20394 lDhi)) (times 11705 lDn)))) (by decide) rfl
                · exact reject ⟨0,0,0,0,0,-7,-168,0,0,0,0,0,0,0,0,-1280⟩ d.nn
                    (plus (plus (plus (times 63 d.h10) (times 7 d.z0)) (plus (times 42 d.z2) (times 24 d.hbad))) (plus (plus (times 14 ldiscUV2) (times 6 lDhi)) (times 22 lDn))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-429200,0,0,0,0,0,0,0,0,-4001855⟩ d.nn
                  (plus (plus (plus (plus (times 304576 d.h10) (times 169031 d.z2)) (times 54 d.z3)) (plus (times 97322 d.hbad) (times 5814 llin9))) (plus (plus (plus (times 60678 ldiscUV2) (times 74716 lgap_x)) (times 57580 lDhi)) (plus (times 29746 lDeltan) (times 30932 ldiscB2)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,-15,-12,-336,0,0,0,0,0,0,0,0,-4561⟩ d.nn
                  (plus (plus (plus (times 132 d.h8) (times 147 d.h10)) (times 95 d.z2)) (plus (plus (times 48 d.hbad) (times 12 lDeltan)) (times 45 ldiscB2))) (by decide) rfl
            · rcases d.udiscB2 with ldiscB2|ldiscB2|ldiscB2
              · rcases d.uDn with lDn|lDn|lDn|lDn|lDn|lDn
                · exact reject ⟨0,0,0,0,-4,0,-280,0,0,0,0,0,0,0,0,-2399⟩ d.nn
                    (plus (plus (plus (times 105 d.h10) (times 70 d.z2)) (plus (times 40 d.hbad) (times 28 ldiscUV2))) (plus (plus (times 95 lgap_x) (times 15 lDhi)) (plus (times 7 ldiscB2) (times 13 lDn)))) (by decide) rfl
                · exact reject ⟨0,0,0,0,-13,-9,-28,0,0,0,0,0,0,0,0,-353⟩ d.nn
                    (plus (plus (plus (times 13 d.h10) (times 7 d.z2)) (times 4 d.hbad)) (plus (plus ldiscUV2 (times 4 lgap_x)) (times 10 lDn))) (by decide) rfl
                · exact reject ⟨0,0,0,0,-4,0,-280,0,0,0,0,0,0,0,0,-2152⟩ d.nn
                    (plus (plus (plus (times 105 d.h10) (times 70 d.z2)) (plus (times 40 d.hbad) (times 28 ldiscUV2))) (plus (plus (times 56 lgap_x) (times 2 lDhi)) (plus (times 7 ldiscB2) (times 26 lDn)))) (by decide) rfl
                · exact reject ⟨0,0,0,0,-35,0,-1512,0,0,0,0,0,-130,0,0,-12648⟩ d.nn
                    (plus (plus (plus (times 372 d.h10) (times 130 d.h14)) (plus (times 31 d.z0) (times 378 d.z2))) (plus (plus (times 216 d.hbad) (times 93 ldiscUV2)) (plus (times 120 lDhi) (times 132 lDn)))) (by decide) rfl
                · exact reject ⟨0,0,0,0,0,0,-245130,0,0,0,0,0,0,0,0,-1984712⟩ d.nn
                    (plus (plus (plus (plus (times 86695 d.h10) (times 10316 d.h12)) (times 10316 d.h14)) (plus (plus (times 64712 d.z2) (times 3 d.z3)) (times 37019 d.hbad))) (plus (plus (plus (times 10316 ldiscSuper4) (times 323 llin9)) (times 22021 ldiscUV2)) (plus (plus (times 33051 lgap_x) (times 20394 lDhi)) (times 11705 lDn)))) (by decide) rfl
                · exact reject ⟨0,0,0,0,0,-7,-168,0,0,0,0,0,0,0,0,-1280⟩ d.nn
                    (plus (plus (plus (times 63 d.h10) (times 7 d.z0)) (plus (times 42 d.z2) (times 24 d.hbad))) (plus (plus (times 14 ldiscUV2) (times 6 lDhi)) (times 22 lDn))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-308,0,0,0,0,0,0,0,0,-1989⟩ d.nn
                  (plus (plus (plus (plus (times 104 d.h10) (times 6 d.z0)) (times 77 d.z2)) (plus (times 44 d.hbad) (times 8 ldiscUV2))) (plus (plus (times 4 lgap_x) (times 4 lDhi)) (plus (times 46 lDeltan) (times 36 ldiscB2)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,-15,0,-168,0,0,0,0,0,0,0,0,-2269⟩ d.nn
                  (plus (plus (plus (times 60 d.h8) (times 63 d.h10)) (times 47 d.z2)) (plus (plus (times 24 d.hbad) (times 24 lgap_x)) (times 21 ldiscB2))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,-2,-84,0,0,0,0,0,-8,0,0,-705⟩ d.nn
                (plus (plus (plus (times 18 d.h10) (times 8 d.h14)) (plus (times 4 d.z0) (times 21 d.z2))) (plus (plus (times 12 d.hbad) (times 4 ldiscUV2)) (plus (times 8 lDhi) (times 6 lDeltan)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-17,-11,-392,0,0,0,0,0,-20,0,0,-3762⟩ d.nn
              (plus (plus (plus (times 127 d.h10) (times 20 d.h14)) (plus (times 98 d.z2) (times 56 d.hbad))) (plus (plus (times 29 ldiscUV2) (times 36 lgap_x)) (times 40 lDhi))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-97,0,-1848,0,0,0,0,0,-26,0,0,-17460⟩ d.nn
              (plus (plus (plus (times 684 d.h10) (times 26 d.h14)) (plus (times 17 d.z0) (times 462 d.z2))) (plus (plus (times 264 d.hbad) (times 171 ldiscUV2)) (plus (times 444 lgap_x) (times 120 lDhi)))) (by decide) rfl
      · rcases d.uDhi with lDhi|lDhi|lDhi|lDhi
        · rcases d.ugap_x with lgap_x|lgap_x
          · exact reject ⟨0,0,0,0,0,-4,-252,0,0,0,-32,0,0,0,0,-2437⟩ d.nn
              (plus (plus (plus (times 28 d.h5) (times 116 d.h10)) (plus (times 32 d.h12) (times 63 d.z2))) (plus (plus (times 36 d.hbad) (times 12 ldiscUV2)) (plus (times 32 lDhi) (times 16 lgap_x)))) (by decide) rfl
          · rcases d.uDeltan with lDeltan|lDeltan|lDeltan|lDeltan|lDeltan
            · exact reject ⟨0,0,0,0,-12,-6,-28,0,0,0,-4,0,0,0,0,-373⟩ d.nn
                (plus (plus (plus (times 14 d.h10) (times 4 d.h12)) (times 7 d.z2)) (plus (plus (times 4 d.hbad) (times 4 lgap_x)) (times 10 lDeltan))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-11,0,-168,0,0,0,-21,0,0,0,0,-1665⟩ d.nn
                (plus (plus (plus (times 70 d.h10) (times 21 d.h12)) (plus (times 42 d.z2) (times 24 d.hbad))) (plus (plus (times 7 ldiscUV2) (times 18 lDhi)) (plus (times 30 lgap_x) (times 10 lDeltan)))) (by decide) rfl
            · rcases d.uDel with lDel|lDel|lDel|lDel|lDel
              · exact reject ⟨0,0,0,0,0,0,-504,0,0,0,-74,0,0,0,0,-4874⟩ d.nn
                  (plus (plus (plus (plus (times 232 d.h10) (times 74 d.h12)) (times 126 d.z2)) (plus (times 72 d.hbad) (times 21 ldiscUV2))) (plus (plus (times 65 lDhi) (times 24 lgap_x)) (plus (times 11 lDeltan) (times 19 lDel)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,-1,0,-28,0,0,0,-1,0,0,0,0,-225⟩ d.nn
                  (plus (plus (plus (times 10 d.h10) d.h12) (plus (times 7 d.z2) (times 4 d.hbad))) (plus (plus (times 2 ldiscUV2) (times 3 lDhi)) (times 5 lDel))) (by decide) rfl
              · exact reject ⟨0,0,0,0,-600,-298,-1820,0,0,0,0,0,-28,0,0,-17919⟩ d.nn
                  (plus (plus (plus (times 682 d.h10) (times 28 d.h14)) (plus (times 455 d.z2) (times 260 d.hbad))) (plus (plus (times 96 ldiscUV2) (times 10 lDeltan)) (times 440 lDel))) (by decide) rfl
              · exact reject ⟨0,0,0,0,-21,-30,-308,0,0,0,-11,0,0,0,0,-2830⟩ d.nn
                  (plus (plus (plus (times 120 d.h10) (times 11 d.h12)) (plus (times 77 d.z2) (times 44 d.hbad))) (plus (plus (times 17 ldiscUV2) (times 48 lDhi)) (times 10 lDel))) (by decide) rfl
              · exact reject ⟨0,0,0,0,-324,-252,-1512,0,0,0,0,0,0,0,0,-18919⟩ d.nn
                  (plus (plus (plus (times 420 d.h8) (times 588 d.h10)) (plus (times 120 d.z1) (times 413 d.z2))) (plus (plus (times 216 d.hbad) (times 84 ldiscUV2)) (times 168 lDel))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,-8170,-30620,0,0,0,0,0,0,0,0,-283429⟩ d.nn
                (plus (plus (plus (plus (times 31018 d.h10) (times 21373 d.z2)) (times 12 d.z3)) (plus (times 12376 d.hbad) (times 1292 llin9))) (plus (plus (times 5712 ldiscUV2) (times 3964 lDhi)) (plus (times 3652 lgap_x) (times 8966 lDeltan)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-148,-294,-1932,0,0,0,0,0,0,0,0,-17471⟩ d.nn
                (plus (plus (plus (times 742 d.h10) (times 32 d.z1)) (plus (times 483 d.z2) (times 276 d.hbad))) (plus (plus (times 112 ldiscUV2) (times 280 lDhi)) (times 42 lDeltan))) (by decide) rfl
        · rcases d.uDeltan with lDeltan|lDeltan|lDeltan|lDeltan|lDeltan
          · exact reject ⟨0,0,0,0,-12,-8,-28,0,0,0,-4,0,0,0,0,-377⟩ d.nn
              (plus (plus (plus (times 4 d.h5) (times 16 d.h10)) (times 4 d.h12)) (plus (plus (times 7 d.z2) (times 4 d.hbad)) (times 12 lDeltan))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,-28,-140,0,0,0,-8,0,0,0,0,-1391⟩ d.nn
              (plus (plus (plus (times 92 d.h5) (times 24 d.h8)) (plus (times 92 d.h10) (times 8 d.h12))) (plus (plus (times 37 d.z2) (times 20 d.hbad)) (plus (times 12 ldiscUV2) (times 48 lDeltan)))) (by decide) rfl
          · rcases d.uDel with lDel|lDel|lDel|lDel|lDel
            · exact reject ⟨0,0,0,0,0,-96,-2688,0,0,0,-540,0,0,0,0,-30953⟩ d.nn
                (plus (plus (plus (times 516 d.h8) (times 1656 d.h10)) (plus (times 540 d.h12) (times 715 d.z2))) (plus (plus (times 384 d.hbad) (times 120 ldiscUV2)) (plus (times 276 lDeltan) (times 480 lDel)))) (by decide) rfl
            · rcases d.uDn with lDn|lDn|lDn|lDn|lDn|lDn
              · exact reject ⟨0,0,0,0,0,0,-28,0,0,0,-3,0,0,0,0,-227⟩ d.nn
                  (plus (plus (plus (plus (times 14 d.h10) (times 3 d.h12)) (times 7 d.z2)) (plus (times 4 d.hbad) (times 2 ldiscUV2))) (plus (plus lDhi (times 2 lDeltan)) (plus (times 5 lDel) (times 2 lDn)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,-12,-8,-28,0,0,0,-4,0,0,0,0,-374⟩ d.nn
                  (plus (plus (plus (times 16 d.h10) (times 4 d.h12)) (times 7 d.z2)) (plus (plus (times 4 d.hbad) lDeltan) (times 11 lDn))) (by decide) rfl
              · rcases d.upv3 with lpv3|lpv3|lpv3|lpv3|lpv3|lpv3|lpv3|lpv3|lpv3|lpv3|lpv3
                · exact reject ⟨0,0,0,0,-79204,0,-577716,0,0,0,0,0,0,0,0,-3909833⟩ d.nn
                    (plus (plus (plus (plus (times 264992 d.h10) (times 189079 d.z2)) (times 40 d.z3)) (plus (times 108588 d.hbad) (times 66248 ldiscUV2))) (plus (plus (times 7480 lDeltan) (times 206224 lDel)) (plus (times 51288 lDn) (times 6460 lpv3)))) (by decide) rfl
                · exact reject ⟨0,0,0,0,-5307,0,-45031,0,0,0,0,0,0,0,0,-316005⟩ d.nn
                    (plus (plus (plus (plus (times 17736 d.h10) (times 12697 d.z2)) d.z3) (plus (times 7269 d.hbad) (times 4434 ldiscUV2))) (plus (plus (times 510 lDeltan) (times 13812 lDel)) (plus (times 3414 lDn) (times 323 lpv3)))) (by decide) rfl
                · exact reject ⟨0,0,0,0,-61459,0,-390221,0,0,0,0,0,0,0,0,-2390773⟩ d.nn
                    (plus (plus (plus (plus (times 252672 d.h10) (times 181274 d.z2)) (times 75 d.z3)) (plus (times 104603 d.hbad) (times 63168 ldiscUV2))) (plus (plus (times 5950 lDeltan) (times 205144 lDel)) (plus (times 48038 lDn) (times 4845 lpv3)))) (by decide) rfl
                · exact reject ⟨0,0,0,0,-13214,0,-114486,0,0,0,0,0,0,0,0,-617353⟩ d.nn
                    (plus (plus (plus (plus (times 87632 d.h10) (times 62109 d.z2)) (times 30 d.z3)) (plus (times 35898 d.hbad) (times 21908 ldiscUV2))) (plus (plus (times 2380 lDeltan) (times 68104 lDel)) (plus (times 17148 lDn) (times 3230 lpv3)))) (by decide) rfl
                · exact reject ⟨0,0,0,0,-17818,0,-130808,0,0,0,0,0,0,0,0,-816907⟩ d.nn
                    (plus (plus (plus (plus (times 61668 d.h10) (times 46097 d.z2)) (times 12 d.z3)) (plus (times 26504 d.hbad) (times 16386 ldiscUV2))) (plus (plus (times 952 lDeltan) (times 55924 lDel)) (plus (times 11252 lDn) (times 969 lpv3)))) (by decide) rfl
                · exact reject ⟨0,0,0,0,-94904,0,-871096,0,0,0,0,0,0,0,0,-5239583⟩ d.nn
                    (plus (plus (plus (plus (times 374232 d.h10) (times 284749 d.z2)) (times 60 d.z3)) (plus (times 163528 d.hbad) (times 103248 ldiscUV2))) (plus (plus (times 4760 lDeltan) (times 353264 lDel)) (plus (times 67888 lDn) (times 9690 lpv3)))) (by decide) rfl
                · exact reject ⟨0,0,0,0,-133049,0,-477361,0,0,0,0,0,0,0,0,-2822378⟩ d.nn
                    (plus (plus (plus (plus (times 481752 d.h10) (times 337009 d.z2)) (times 195 d.z3)) (plus (times 195223 d.hbad) (times 120438 ldiscUV2))) (plus (plus (times 15470 lDeltan) (times 357404 lDel)) (plus (times 102418 lDn) (times 4845 lpv3)))) (by decide) rfl
                · exact reject ⟨0,0,0,0,-46,0,-232,0,0,0,-58,0,0,0,0,-3540⟩ d.nn
                    (plus (plus (plus (plus (times 172 d.h10) (times 58 d.h12)) (times 91 d.z2)) (plus (times 52 d.hbad) (times 33 llin9))) (plus (plus (times 14 ldiscUV2) (times 24 lDeltan)) (plus (times 44 lDel) (times 9 lpv3)))) (by decide) rfl
                · exact reject ⟨0,0,0,0,-5307,0,-42447,0,0,0,0,0,0,0,0,-315036⟩ d.nn
                    (plus (plus (plus (plus (times 17736 d.h10) (times 12697 d.z2)) d.z3) (plus (times 7269 d.hbad) (times 4434 ldiscUV2))) (plus (plus (times 510 lDeltan) (times 13812 lDel)) (plus (times 3414 lDn) (times 323 lpv3)))) (by decide) rfl
                · exact reject ⟨0,0,0,0,-115282,0,-910358,0,0,0,0,0,0,0,0,-6260809⟩ d.nn
                    (plus (plus (plus (plus (times 371226 d.h10) (times 261077 d.z2)) (times 30 d.z3)) (plus (times 149594 d.hbad) (times 90384 ldiscUV2))) (plus (plus (times 12070 lDeltan) (times 273532 lDel)) (plus (times 72704 lDn) (times 9690 lpv3)))) (by decide) rfl
                · exact reject ⟨0,0,0,0,-450,-174,-540,0,0,0,0,0,-54,0,0,-11297⟩ d.nn
                    (plus (plus (plus (times 286 d.h10) (times 54 d.h14)) (plus (times 245 d.z2) (times 140 d.hbad))) (plus (plus (times 110 llin9) (times 28 ldiscUV2)) (plus (times 90 lDeltan) (times 330 lpv3)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,-84,-84,-504,0,0,0,0,0,0,0,0,-4851⟩ d.nn
                  (plus (plus (plus (times 36 d.h8) (times 196 d.h10)) (plus (times 129 d.z2) (times 72 d.hbad))) (plus (plus (times 28 ldiscUV2) (times 32 lDhi)) (times 40 lDn))) (by decide) rfl
              · rcases d.uDbHi with lDbHi|lDbHi|lDbHi|lDbHi|lDbHi|lDbHi
                · exact reject ⟨0,0,0,0,-41,0,-588,0,0,0,-123,0,0,0,0,-5860⟩ d.nn
                    (plus (plus (plus (times 96 d.h8) (times 256 d.h10)) (plus (times 123 d.h12) (times 155 d.z2))) (plus (plus (times 84 d.hbad) (times 19 ldiscUV2)) (plus (times 66 lDn) (times 76 lDbHi)))) (by decide) rfl
                · exact reject ⟨0,0,0,0,-12,-8,-28,0,0,0,-4,0,0,0,0,-374⟩ d.nn
                    (plus (plus (plus (times 16 d.h10) (times 4 d.h12)) (times 7 d.z2)) (plus (plus (times 4 d.hbad) lDeltan) (times 11 lDbHi))) (by decide) rfl
                · exact reject ⟨0,0,0,0,0,0,-112,0,0,0,-13,0,0,0,0,-806⟩ d.nn
                    (plus (plus (plus (plus (times 44 d.h10) (times 13 d.h12)) (times 28 d.z2)) (plus (times 16 d.hbad) (times 6 ldiscUV2))) (plus (plus lDhi (times 11 lDel)) (plus (times 6 lDn) (times 12 lDbHi)))) (by decide) rfl
                · exact reject ⟨0,0,0,0,-23511,0,-51306,0,0,0,0,0,0,0,0,-228158⟩ d.nn
                    (plus (plus (plus (plus (times 72928 d.h10) (times 57410 d.z2)) (times 39 d.z3)) (plus (times 33335 d.hbad) (times 4199 llin9))) (plus (plus (times 20452 ldiscUV2) (times 70236 lDel)) (plus (times 8880 lDn) (times 8478 lDbHi)))) (by decide) rfl
                · exact reject ⟨0,0,0,0,-68,-84,-504,0,0,0,0,0,0,0,0,-5381⟩ d.nn
                    (plus (plus (plus (times 108 d.h8) (times 196 d.h10)) (plus (times 135 d.z2) (times 72 d.hbad))) (plus (plus (times 28 ldiscUV2) (times 16 lDhi)) (times 48 lDbHi))) (by decide) rfl
                · exact reject ⟨0,0,0,0,-3715,0,-9192,0,0,0,0,0,0,0,0,-52292⟩ d.nn
                    (plus (plus (plus (plus (times 11632 d.h10) (times 9157 d.z2)) (times 6 d.z3)) (plus (times 5314 d.hbad) (times 646 llin9))) (plus (plus (times 3265 ldiscUV2) (times 1361 lDhi)) (plus (times 11223 lDel) (times 1428 lDbHi)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,-7,0,-168,0,0,0,-21,0,0,0,0,-1441⟩ d.nn
                  (plus (plus (plus (times 70 d.h10) (times 21 d.h12)) (plus (times 42 d.z2) (times 24 d.hbad))) (plus (plus (times 7 ldiscUV2) (times 6 lDhi)) (times 22 lDn))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-600,-298,-1820,0,0,0,0,0,-28,0,0,-17919⟩ d.nn
                (plus (plus (plus (times 682 d.h10) (times 28 d.h14)) (plus (times 455 d.z2) (times 260 d.hbad))) (plus (plus (times 96 ldiscUV2) (times 10 lDeltan)) (times 440 lDel))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-284,-204,-2184,0,0,0,0,0,0,0,0,-24151⟩ d.nn
                (plus (plus (plus (times 516 d.h8) (times 796 d.h10)) (plus (times 589 d.z2) (times 312 d.hbad))) (plus (plus (times 148 ldiscUV2) (times 112 lDhi)) (times 240 lDel))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-64,-24,-252,0,0,0,0,0,-27,0,0,-2530⟩ d.nn
                (plus (plus (plus (times 56 d.h10) (times 27 d.h14)) (plus (times 63 d.z2) (times 36 d.hbad))) (plus (plus (times 8 ldiscUV2) (times 20 lDhi)) (times 33 lDel))) (by decide) rfl
          · rcases d.ugap_x with lgap_x|lgap_x
            · exact reject ⟨0,0,0,0,0,-18,-168,0,0,0,0,0,0,0,0,-1427⟩ d.nn
                (plus (plus (plus (times 12 d.h5) (times 12 d.h8)) (plus (times 66 d.h10) (times 43 d.z2))) (plus (plus (times 24 d.hbad) (times 12 ldiscUV2)) (plus (times 18 lDeltan) (times 12 lgap_x)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,-59898,-167460,0,0,0,0,0,0,0,0,-1634189⟩ d.nn
                (plus (plus (plus (plus (times 256666 d.h10) (times 179045 d.z2)) (times 120 d.z3)) (plus (times 103940 d.hbad) (times 12920 llin9))) (plus (plus (times 49192 ldiscUV2) (times 11892 lDhi)) (plus (times 87678 lDeltan) (times 56340 lgap_x)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-20,-18,-420,0,0,0,0,0,-48,0,0,-3629⟩ d.nn
              (plus (plus (plus (times 82 d.h10) (times 48 d.h14)) (plus (times 105 d.z2) (times 60 d.hbad))) (plus (plus (times 16 ldiscUV2) (times 40 lDhi)) (times 30 lDeltan))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-8,-4,-140,0,0,0,-24,0,0,0,0,-1481⟩ d.nn
            (plus (plus (plus (times 12 d.h5) (times 68 d.h10)) (plus (times 24 d.h12) (times 35 d.z2))) (plus (plus (times 20 d.hbad) (times 4 ldiscUV2)) (times 16 lDhi))) (by decide) rfl
        · rcases d.uDeltan with lDeltan|lDeltan|lDeltan|lDeltan|lDeltan
          · exact reject ⟨0,0,0,0,-12,-8,-28,0,0,0,-4,0,0,0,0,-377⟩ d.nn
              (plus (plus (plus (times 4 d.h5) (times 16 d.h10)) (times 4 d.h12)) (plus (plus (times 7 d.z2) (times 4 d.hbad)) (times 12 lDeltan))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,-20,-196,0,0,0,-28,0,0,0,0,-1835⟩ d.nn
              (plus (plus (plus (times 100 d.h5) (times 124 d.h10)) (plus (times 28 d.h12) (times 49 d.z2))) (plus (plus (times 28 d.hbad) (times 12 ldiscUV2)) (plus (times 12 lDhi) (times 36 lDeltan)))) (by decide) rfl
          · rcases d.uDel with lDel|lDel|lDel|lDel|lDel
            · exact reject ⟨0,0,0,0,-20,0,-1092,0,0,0,-261,0,0,0,0,-11385⟩ d.nn
                (plus (plus (plus (times 658 d.h10) (times 261 d.h12)) (plus (times 273 d.z2) (times 156 d.hbad))) (plus (plus (times 34 ldiscUV2) (times 69 lDhi)) (plus (times 90 lDeltan) (times 67 lDel)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-23,0,-224,0,0,0,-2,0,0,0,0,-1686⟩ d.nn
                (plus (plus (plus (times 80 d.h10) (times 2 d.h12)) (plus (times 56 d.z2) (times 32 d.hbad))) (plus (plus (times 19 ldiscUV2) (times 9 lDhi)) (plus (times 3 lDeltan) (times 67 lDel)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-600,-298,-1820,0,0,0,0,0,-28,0,0,-17919⟩ d.nn
                (plus (plus (plus (times 682 d.h10) (times 28 d.h14)) (plus (times 455 d.z2) (times 260 d.hbad))) (plus (plus (times 96 ldiscUV2) (times 10 lDeltan)) (times 440 lDel))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-560,-158,-2660,0,0,0,0,0,-298,0,0,-25589⟩ d.nn
                (plus (plus (plus (times 542 d.h10) (times 298 d.h14)) (plus (times 665 d.z2) (times 380 d.hbad))) (plus (plus (times 96 ldiscUV2) (times 240 lDhi)) (times 370 lDel))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-96,-44,-308,0,0,0,0,0,-31,0,0,-3264⟩ d.nn
                (plus (plus (plus (times 76 d.h10) (times 31 d.h14)) (plus (times 77 d.z2) (times 44 d.hbad))) (plus (plus (times 8 ldiscUV2) (times 20 lDhi)) (times 37 lDel))) (by decide) rfl
          · rcases d.ugap_x with lgap_x|lgap_x
            · exact reject ⟨0,0,0,0,0,-18,-168,0,0,0,0,0,0,0,0,-1427⟩ d.nn
                (plus (plus (plus (times 12 d.h5) (times 12 d.h8)) (plus (times 66 d.h10) (times 43 d.z2))) (plus (plus (times 24 d.hbad) (times 12 ldiscUV2)) (plus (times 18 lDeltan) (times 12 lgap_x)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-1,0,-224,0,0,0,-23,0,0,0,0,-1977⟩ d.nn
                (plus (plus (plus (times 90 d.h10) (times 23 d.h12)) (plus (times 56 d.z2) (times 32 d.hbad))) (plus (plus (times 11 ldiscUV2) (times 8 lDhi)) (plus (times 18 lDeltan) (times 26 lgap_x)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-780,-598,-5740,0,0,0,0,0,-608,0,0,-54159⟩ d.nn
              (plus (plus (plus (times 1302 d.h10) (times 608 d.h14)) (plus (times 1435 d.z2) (times 820 d.hbad))) (plus (plus (times 176 ldiscUV2) (times 440 lDhi)) (times 370 lDeltan))) (by decide) rfl
      · rcases d.uDhi with lDhi|lDhi|lDhi|lDhi
        · rcases d.ugap_x with lgap_x|lgap_x
          · exact reject ⟨0,0,0,0,0,-39,-476,0,0,0,0,0,0,0,0,-4965⟩ d.nn
              (plus (plus (plus (times 76 d.h5) (times 207 d.h10)) (plus (times 48 d.z0) (times 119 d.z2))) (plus (plus (times 68 d.hbad) (times 21 ldiscUV2)) (plus (times 46 lDhi) (times 62 lgap_x)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,-1,-56,0,0,0,0,0,0,0,0,-520⟩ d.nn
              (plus (plus (plus (plus (times 15 d.h10) (times 6 d.h12)) (times 6 d.h14)) (plus (times 14 d.z2) (times 8 d.hbad))) (plus (plus (times 6 ldiscSuper4) ldiscUV2) (plus (times 8 lDhi) (times 4 lgap_x)))) (by decide) rfl
        · rcases d.ugap_x with lgap_x|lgap_x
          · exact reject ⟨0,0,0,0,0,-54,-882,0,0,0,0,0,0,0,0,-10820⟩ d.nn
              (plus (plus (plus (times 222 d.h5) (times 138 d.h8)) (plus (times 414 d.h10) (times 93 d.z0))) (plus (plus (times 232 d.z2) (times 126 d.hbad)) (plus (times 45 ldiscUV2) (times 192 lgap_x)))) (by decide) rfl
          · rcases d.uDeltan with lDeltan|lDeltan|lDeltan|lDeltan|lDeltan
            · exact reject ⟨0,0,0,0,-18,0,-182,0,0,0,0,0,-14,0,0,-2384⟩ d.nn
                (plus (plus (plus (times 30 d.h8) (times 56 d.h10)) (plus (times 14 d.h14) (times 48 d.z2))) (plus (plus (times 26 d.hbad) (times 7 ldiscUV2)) (plus (times 26 lgap_x) (times 35 lDeltan)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-78,0,-1344,0,0,0,0,0,0,0,0,-16409⟩ d.nn
                (plus (plus (plus (times 228 d.h8) (times 504 d.h10)) (plus (times 105 d.z0) (times 355 d.z2))) (plus (plus (times 192 d.hbad) (times 63 ldiscUV2)) (plus (times 444 lgap_x) (times 168 lDeltan)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-180140,0,0,0,0,0,0,0,0,-2895607⟩ d.nn
                (plus (plus (plus (plus (times 209960 d.h10) (times 65048 d.h12)) (times 65048 d.h14)) (plus (plus (times 154779 d.z2) (times 96 d.z3)) (times 89748 d.hbad))) (plus (plus (plus (times 65048 ldiscSuper4) (times 10336 llin9)) (times 18114 ldiscUV2)) (plus (plus (times 50024 lDhi) (times 80488 lgap_x)) (times 25522 lDeltan)))) (by decide) rfl
            · rcases d.udiscB2 with ldiscB2|ldiscB2|ldiscB2
              · exact reject ⟨0,0,0,0,0,0,-256908,0,0,0,0,0,0,0,0,-2517036⟩ d.nn
                  (plus (plus (plus (plus (times 96069 d.h10) (times 10446 d.h12)) (times 10446 d.h14)) (plus (plus (times 71086 d.z2) (times 6 d.z3)) (times 40702 d.hbad))) (plus (plus (plus (times 10446 ldiscSuper4) (times 646 llin9)) (times 12298 ldiscUV2)) (plus (plus (times 22268 lDhi) (times 75216 lgap_x)) (times 12761 ldiscB2)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-308,0,0,0,0,0,0,0,0,-2117⟩ d.nn
                  (plus (plus (plus (plus (times 104 d.h10) (times 10 d.z0)) (times 77 d.z2)) (plus (times 44 d.hbad) (times 4 ldiscUV2))) (plus (plus (times 4 lDhi) (times 4 lgap_x)) (plus (times 46 lDeltan) (times 36 ldiscB2)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,-15,0,-168,0,0,0,0,0,0,0,0,-2269⟩ d.nn
                  (plus (plus (plus (times 60 d.h8) (times 63 d.h10)) (times 47 d.z2)) (plus (plus (times 24 d.hbad) (times 24 lgap_x)) (times 21 ldiscB2))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,-2,-84,0,0,0,0,0,-8,0,0,-769⟩ d.nn
                (plus (plus (plus (times 18 d.h10) (times 8 d.h14)) (plus (times 6 d.z0) (times 21 d.z2))) (plus (plus (times 12 d.hbad) (times 2 ldiscUV2)) (plus (times 8 lDhi) (times 6 lDeltan)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,-13,-280,0,0,0,0,0,-14,0,0,-2968⟩ d.nn
            (plus (plus (plus (times 24 d.h5) (times 101 d.h10)) (plus (times 14 d.h14) (times 12 d.z0))) (plus (plus (times 70 d.z2) (times 40 d.hbad)) (plus (times 11 ldiscUV2) (times 32 lDhi)))) (by decide) rfl
        · rcases d.ugap_x with lgap_x|lgap_x
          · exact reject ⟨0,0,0,0,0,-54,-882,0,0,0,0,0,0,0,0,-10820⟩ d.nn
              (plus (plus (plus (times 222 d.h5) (times 138 d.h8)) (plus (times 414 d.h10) (times 93 d.z0))) (plus (plus (times 232 d.z2) (times 126 d.hbad)) (plus (times 45 ldiscUV2) (times 192 lgap_x)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-194,0,-3696,0,0,0,0,0,-52,0,0,-40392⟩ d.nn
              (plus (plus (plus (times 1368 d.h10) (times 52 d.h14)) (plus (times 205 d.z0) (times 924 d.z2))) (plus (plus (times 528 d.hbad) (times 171 ldiscUV2)) (plus (times 240 lDhi) (times 888 lgap_x)))) (by decide) rfl
      · rcases d.ugap_x with lgap_x|lgap_x
        · exact reject ⟨0,0,0,0,0,-216,-3528,0,0,0,0,0,0,0,0,-45595⟩ d.nn
            (plus (plus (plus (times 768 d.h5) (times 852 d.h8)) (plus (times 1656 d.h10) (times 132 d.z0))) (plus (plus (times 953 d.z2) (times 504 d.hbad)) (plus (times 180 ldiscUV2) (times 528 lgap_x)))) (by decide) rfl
        · rcases d.uDhi with lDhi|lDhi|lDhi|lDhi
          · exact reject ⟨0,0,0,0,0,-36,-840,0,0,0,0,0,0,0,0,-9157⟩ d.nn
              (plus (plus (plus (times 60 d.h8) (times 324 d.h10)) (plus (times 24 d.z0) (times 215 d.z2))) (plus (plus (times 120 d.hbad) (times 36 ldiscUV2)) (plus (times 72 lgap_x) (times 96 lDhi)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-192,0,-5208,0,0,0,0,0,0,0,0,-58537⟩ d.nn
              (plus (plus (plus (times 348 d.h8) (times 2016 d.h10)) (plus (times 84 d.z0) (times 1331 d.z2))) (plus (plus (times 744 d.hbad) (times 252 ldiscUV2)) (plus (times 1248 lgap_x) (times 336 lDhi)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-178,-122,-1764,0,0,0,0,0,-90,0,0,-19249⟩ d.nn
              (plus (plus (plus (times 586 d.h10) (times 90 d.h14)) (plus (times 441 d.z2) (times 252 d.hbad))) (plus (plus (times 58 ldiscUV2) (times 162 lgap_x)) (times 180 lDhi))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-68,0,-1232,0,0,0,0,0,-28,0,0,-14593⟩ d.nn
              (plus (plus (plus (times 132 d.h8) (times 448 d.h10)) (plus (times 28 d.h14) (times 319 d.z2))) (plus (plus (times 176 d.hbad) (times 56 ldiscUV2)) (plus (times 260 lgap_x) (times 56 lDhi)))) (by decide) rfl
  · rcases d.ulin9 with llin9|llin9|llin9
    · rcases d.uDhi with lDhi|lDhi|lDhi|lDhi
      · exact reject ⟨0,0,0,0,0,-8214,-252788,0,0,0,0,0,0,0,0,-2528837⟩ d.nn
          (plus (plus (plus (plus (times 18432 d.h5) (times 142644 d.h10)) (times 80658 d.h12)) (plus (times 11700 d.z0) (times 72127 d.z2))) (plus (plus (plus (times 8 d.z3) (times 41324 d.hbad)) (times 26886 ldiscSuper4)) (plus (times 1292 llin9) (times 45304 lDhi)))) (by decide) rfl
      · rcases d.ugap_x with lgap_x|lgap_x
        · exact reject ⟨0,0,0,0,-9,0,-315,0,0,0,0,0,0,0,0,-3929⟩ d.nn
            (plus (plus (plus (plus (times 69 d.h5) (times 75 d.h8)) (times 180 d.h10)) (plus (times 108 d.h12) (times 12 d.z0))) (plus (plus (times 85 d.z2) (times 45 d.hbad)) (plus (times 36 ldiscSuper4) (times 48 lgap_x)))) (by decide) rfl
        · rcases d.uDeltan with lDeltan|lDeltan|lDeltan|lDeltan|lDeltan
          · exact reject ⟨0,0,0,0,-12,-6,-28,0,0,0,-4,0,0,0,0,-373⟩ d.nn
              (plus (plus (plus (times 14 d.h10) (times 4 d.h12)) (times 7 d.z2)) (plus (plus (times 4 d.hbad) (times 4 lgap_x)) (times 10 lDeltan))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-204,0,-1344,0,0,0,0,0,0,0,0,-16157⟩ d.nn
              (plus (plus (plus (plus (times 228 d.h8) (times 630 d.h10)) (times 378 d.h12)) (plus (times 42 d.z0) (times 355 d.z2))) (plus (plus (times 192 d.hbad) (times 126 ldiscSuper4)) (plus (times 444 lgap_x) (times 168 lDeltan)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-882,0,0,0,0,0,0,0,0,-9055⟩ d.nn
              (plus (plus (plus (plus (times 42 d.h8) (times 525 d.h10)) (times 315 d.h12)) (plus (times 18 d.z0) (times 224 d.z2))) (plus (plus (plus (times 126 d.hbad) (times 105 ldiscSuper4)) (times 72 lDhi)) (plus (times 30 lgap_x) (times 51 lDeltan)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-23620,0,0,0,0,0,0,0,0,-235929⟩ d.nn
              (plus (plus (plus (plus (times 18685 d.h10) (times 11211 d.h12)) (times 2492 d.z0)) (plus (plus (times 10370 d.z2) (times 4 d.z3)) (times 5980 d.hbad))) (plus (plus (plus (times 3737 ldiscSuper4) (times 646 llin9)) (times 1742 lDhi)) (plus (times 4734 lgap_x) (times 3739 lDeltan)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-8,0,-252,0,0,0,0,0,-28,0,0,-2271⟩ d.nn
              (plus (plus (plus (plus (times 60 d.h10) (times 36 d.h12)) (times 28 d.h14)) (plus (times 10 d.z0) (times 63 d.z2))) (plus (plus (times 36 d.hbad) (times 12 ldiscSuper4)) (plus (times 24 lDhi) (times 18 lDeltan)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-20,0,-420,0,0,0,-20,0,-24,0,0,-4407⟩ d.nn
          (plus (plus (plus (times 36 d.h5) (times 180 d.h10)) (plus (times 104 d.h12) (times 24 d.h14))) (plus (plus (times 105 d.z2) (times 60 d.hbad)) (plus (times 28 ldiscSuper4) (times 48 lDhi)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,0,-9,-630,0,0,0,0,0,0,0,0,-6721⟩ d.nn
          (plus (plus (plus (plus (times 162 d.h5) (times 42 d.h8)) (times 384 d.h10)) (plus (times 225 d.h12) (times 12 d.z0))) (plus (plus (times 161 d.z2) (times 90 d.hbad)) (plus (times 75 ldiscSuper4) (times 48 lDhi)))) (by decide) rfl
    · rcases d.uDhi with lDhi|lDhi|lDhi|lDhi
      · exact reject ⟨0,0,0,0,0,-5445,-180446,0,0,0,0,0,0,0,0,-1786692⟩ d.nn
          (plus (plus (plus (plus (times 12360 d.h5) (times 94770 d.h10)) (times 53595 d.h12)) (plus (times 7770 d.z0) (times 47990 d.z2))) (plus (plus (plus (times 2 d.z3) (times 27450 d.hbad)) (times 17865 ldiscSuper4)) (plus (times 646 llin9) (times 30060 lDhi)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-142951⟩ d.nn
          (plus (plus (plus (plus (times 1262 d.h3) (times 11130 d.h5)) (times 258 d.h8)) (plus (plus (times 22162 d.h10) (times 12540 d.h12)) (times 1814 d.z0))) (plus (plus (plus (times 8657 d.z2) (times 6 d.z3)) (times 5016 d.hbad)) (plus (plus (times 4180 ldiscSuper4) (times 1938 llin9)) (times 4196 lDhi)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-20,0,-420,0,0,0,-20,0,-24,0,0,-4407⟩ d.nn
          (plus (plus (plus (times 36 d.h5) (times 180 d.h10)) (plus (times 104 d.h12) (times 24 d.h14))) (plus (plus (times 105 d.z2) (times 60 d.hbad)) (plus (times 28 ldiscSuper4) (times 48 lDhi)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,0,-9,-630,0,0,0,0,0,0,0,0,-6721⟩ d.nn
          (plus (plus (plus (plus (times 162 d.h5) (times 42 d.h8)) (times 384 d.h10)) (plus (times 225 d.h12) (times 12 d.z0))) (plus (plus (times 161 d.z2) (times 90 d.hbad)) (plus (times 75 ldiscSuper4) (times 48 lDhi)))) (by decide) rfl
    · rcases d.uDhi with lDhi|lDhi|lDhi|lDhi
      · exact reject ⟨0,0,0,0,0,-831,-5804,0,0,0,0,0,0,0,0,-131352⟩ d.nn
          (plus (plus (plus (plus (times 3488 d.h5) (times 16866 d.h10)) (times 9621 d.h12)) (plus (times 1346 d.z0) (times 8310 d.z2))) (plus (plus (plus (times 6 d.z3) (times 4830 d.hbad)) (times 3207 ldiscSuper4)) (plus (times 646 llin9) (times 4908 lDhi)))) (by decide) rfl
      · rcases d.ugap_x with lgap_x|lgap_x
        · exact reject ⟨0,0,0,0,-9,0,-315,0,0,0,0,0,0,0,0,-3929⟩ d.nn
            (plus (plus (plus (plus (times 69 d.h5) (times 75 d.h8)) (times 180 d.h10)) (plus (times 108 d.h12) (times 12 d.z0))) (plus (plus (times 85 d.z2) (times 45 d.hbad)) (plus (times 36 ldiscSuper4) (times 48 lgap_x)))) (by decide) rfl
        · rcases d.uDeltan with lDeltan|lDeltan|lDeltan|lDeltan|lDeltan
          · exact reject ⟨0,0,0,0,-12,-6,-28,0,0,0,-4,0,0,0,0,-373⟩ d.nn
              (plus (plus (plus (times 14 d.h10) (times 4 d.h12)) (times 7 d.z2)) (plus (plus (times 4 d.hbad) (times 4 lgap_x)) (times 10 lDeltan))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-204,0,-1344,0,0,0,0,0,0,0,0,-16157⟩ d.nn
              (plus (plus (plus (plus (times 228 d.h8) (times 630 d.h10)) (times 378 d.h12)) (plus (times 42 d.z0) (times 355 d.z2))) (plus (plus (times 192 d.hbad) (times 126 ldiscSuper4)) (plus (times 444 lgap_x) (times 168 lDeltan)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-882,0,0,0,0,0,0,0,0,-9055⟩ d.nn
              (plus (plus (plus (plus (times 42 d.h8) (times 525 d.h10)) (times 315 d.h12)) (plus (times 18 d.z0) (times 224 d.z2))) (plus (plus (plus (times 126 d.hbad) (times 105 ldiscSuper4)) (times 72 lDhi)) (plus (times 30 lgap_x) (times 51 lDeltan)))) (by decide) rfl
          · rcases d.udiscB2 with ldiscB2|ldiscB2|ldiscB2
            · exact reject ⟨0,0,0,0,-28,0,-700,0,0,0,0,0,0,0,0,-6347⟩ d.nn
                (plus (plus (plus (plus (times 326 d.h10) (times 210 d.h12)) (times 175 d.z2)) (plus (times 100 d.hbad) (times 70 ldiscSuper4))) (plus (plus (times 44 lDhi) (times 140 lgap_x)) (plus (times 26 lDeltan) (times 24 ldiscB2)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-42,0,-714,0,0,0,0,0,0,0,0,-4630⟩ d.nn
                (plus (plus (plus (plus (times 6 d.h8) (times 243 d.h10)) (times 9 d.h12)) (plus (times 179 d.z2) (times 102 d.hbad))) (plus (plus (times 3 ldiscSuper4) (times 6 lDhi)) (plus (times 111 lDeltan) (times 114 ldiscB2)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-15,0,-168,0,0,0,0,0,0,0,0,-2269⟩ d.nn
                (plus (plus (plus (times 60 d.h8) (times 63 d.h10)) (times 47 d.z2)) (plus (plus (times 24 d.hbad) (times 24 lgap_x)) (times 21 ldiscB2))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-8,0,-252,0,0,0,0,0,-28,0,0,-2271⟩ d.nn
              (plus (plus (plus (plus (times 60 d.h10) (times 36 d.h12)) (times 28 d.h14)) (plus (times 10 d.z0) (times 63 d.z2))) (plus (plus (times 36 d.hbad) (times 12 ldiscSuper4)) (plus (times 24 lDhi) (times 18 lDeltan)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-20,0,-420,0,0,0,-20,0,-24,0,0,-4407⟩ d.nn
          (plus (plus (plus (times 36 d.h5) (times 180 d.h10)) (plus (times 104 d.h12) (times 24 d.h14))) (plus (plus (times 105 d.z2) (times 60 d.hbad)) (plus (times 28 ldiscSuper4) (times 48 lDhi)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,0,-9,-630,0,0,0,0,0,0,0,0,-6721⟩ d.nn
          (plus (plus (plus (plus (times 162 d.h5) (times 42 d.h8)) (times 384 d.h10)) (plus (times 225 d.h12) (times 12 d.z0))) (plus (plus (times 161 d.z2) (times 90 d.hbad)) (plus (times 75 ldiscSuper4) (times 48 lDhi)))) (by decide) rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 40950000 in
lemma Cell14.close {y : Point} (d : Cell14 y) : False := by
  rcases d.udiscSuper4 with ldiscSuper4|ldiscSuper4
  · rcases d.ulin9 with llin9|llin9|llin9
    · rcases d.uDlo with lDlo|lDlo
      · rcases d.udiscUV2 with ldiscUV2|ldiscUV2|ldiscUV2|ldiscUV2
        · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
          · exact reject ⟨0,0,0,0,0,0,-354028,0,0,0,0,0,0,0,0,-3307703⟩ d.nn
              (plus (plus (plus (plus (times 27436 d.h3) (times 413052 d.h10)) (times 99072 d.h12)) (plus (plus (times 99072 d.h14) (times 329617 d.z2)) (times 216 d.z3))) (plus (plus (plus (times 191284 d.hbad) (times 99072 ldiscSuper4)) (times 34884 llin9)) (plus (plus (times 157752 lDlo) (times 71636 ldiscUV2)) (times 209576 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,-30,-336,0,0,0,0,0,0,0,0,-3599⟩ d.nn
              (plus (plus (plus (times 84 d.h8) (times 126 d.h10)) (plus (times 18 d.z0) (times 91 d.z2))) (plus (plus (times 48 d.hbad) (times 6 lDlo)) (plus (times 24 ldiscUV2) (times 66 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-24,0,-4536,0,0,0,0,0,-204,0,0,-41969⟩ d.nn
              (plus (plus (plus (times 300 d.h8) (times 1488 d.h10)) (plus (times 204 d.h14) (times 1159 d.z2))) (plus (plus (times 648 d.hbad) (times 408 lDlo)) (plus (times 372 ldiscUV2) (times 372 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-61,-45,-196,0,0,0,0,0,-24,0,0,-2153⟩ d.nn
              (plus (plus (plus (times 49 d.h10) (times 24 d.h14)) (plus (times 49 d.z2) (times 28 d.hbad))) (plus (plus (times 2 lDlo) ldiscUV2) (times 46 lLcost))) (by decide) rfl
        · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
          · rcases d.ug2b5 with lg2b5|lg2b5|lg2b5|lg2b5
            · exact reject ⟨0,0,0,0,0,-137516,-2049260,0,0,0,0,0,0,0,0,-16644063⟩ d.nn
                (plus (plus (plus (plus (times 1172604 d.h10) (times 753425 d.z2)) (times 216 d.z3)) (plus (times 433460 d.hbad) (times 34884 llin9))) (plus (plus (times 355896 lDlo) (times 258772 ldiscUV2)) (plus (times 462760 lLcost) (times 159700 lg2b5)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-3028,0,0,0,-1968,0,0,0,0,-62549⟩ d.nn
                (plus (plus (plus (plus (times 17168 d.h10) (times 6388 d.h12)) (times 9687 d.z2)) (plus (times 8 d.z3) (times 5644 d.hbad))) (plus (plus (plus (times 1292 llin9) (times 4664 lDlo)) (times 1540 ldiscUV2)) (plus (times 6256 lLcost) (times 884 lg2b5)))) (by decide) rfl
            · rcases d.ug2b6 with lg2b6|lg2b6|lg2b6|lg2b6
              · exact reject ⟨0,0,0,0,0,0,-26408,0,0,0,0,0,0,0,0,-221728⟩ d.nn
                  (plus (plus (plus (plus (times 68674 d.h10) (times 4361 d.h14)) (times 46787 d.z2)) (plus (plus (times 36 d.z3) (times 27224 d.hbad)) (times 5814 llin9))) (plus (plus (plus (times 22482 lDlo) (times 14988 ldiscUV2)) (times 30061 lLcost)) (plus (times 4361 lg2b5) (times 9865 lg2b6)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-272916,0,0,0,0,0,0,0,0,-3290017⟩ d.nn
                  (plus (plus (plus (plus (times 669172 d.h10) (times 260436 d.h12)) (times 5420 d.h14)) (plus (plus (times 380779 d.z2) (times 280 d.z3)) (times 221388 d.hbad))) (plus (plus (plus (times 45220 llin9) (times 182752 lDlo)) (times 56068 ldiscUV2)) (plus (plus (times 243892 lLcost) (times 5420 lg2b5)) (times 43406 lg2b6)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,-115388,0,-122220,0,0,0,-27464,0,0,0,0,-1265319⟩ d.nn
                  (plus (plus (plus (plus (times 137320 d.h10) (times 27464 d.h12)) (times 27464 d.h14)) (plus (times 93065 d.z2) (times 56 d.z3))) (plus (plus (plus (times 53940 d.hbad) (times 9044 llin9)) (times 44456 lDlo)) (plus (times 58880 lLcost) (times 27464 lg2b6)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-7335788,0,0,0,0,0,0,0,0,-64000323⟩ d.nn
                  (plus (plus (plus (plus (times 5675524 d.h10) (times 2170300 d.h12)) (times 49116 d.h14)) (plus (plus (times 3235957 d.z2) (times 1256 d.z3)) (times 1866164 d.hbad))) (plus (plus (plus (times 202844 llin9) (times 1534112 lDlo)) (times 417688 ldiscUV2)) (plus (plus (times 2006796 lLcost) (times 49116 lg2b5)) (times 434060 lg2b6)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,-23329,-531240,0,0,0,0,0,0,0,0,-4575822⟩ d.nn
                (plus (plus (plus (plus (times 440376 d.h10) (times 159700 d.h12)) (times 248900 d.z2)) (plus (times 104 d.z3) (times 143640 d.hbad))) (plus (plus (plus (times 16796 llin9) (times 118124 lDlo)) (times 34393 ldiscUV2)) (plus (times 154790 lLcost) (times 39925 lg2b5)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-156,-252,-1512,0,0,0,0,0,0,0,0,-16835⟩ d.nn
              (plus (plus (plus (times 372 d.h8) (times 588 d.h10)) (plus (times 409 d.z2) (times 216 d.hbad))) (plus (plus (times 24 lDlo) (times 84 ldiscUV2)) (times 312 lLcost))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-41,0,-448,0,0,0,-79,0,0,0,0,-4491⟩ d.nn
              (plus (plus (plus (times 202 d.h10) (times 79 d.h12)) (plus (times 112 d.z2) (times 64 d.hbad))) (plus (plus (times 44 lDlo) (times 11 ldiscUV2)) (times 46 lLcost))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-320,-242,-980,0,0,0,0,0,-112,0,0,-10821⟩ d.nn
              (plus (plus (plus (times 258 d.h10) (times 112 d.h14)) (plus (times 245 d.z2) (times 140 d.hbad))) (plus (plus (times 10 lDlo) (times 4 ldiscUV2)) (times 230 lLcost))) (by decide) rfl
        · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
          · exact reject ⟨0,0,0,0,0,-6845,-539712,0,0,0,0,0,0,0,0,-4897986⟩ d.nn
              (plus (plus (plus (plus (times 246507 d.h10) (times 96390 d.h12)) (times 96390 d.h14)) (plus (plus (times 224228 d.z2) (times 80 d.z3)) (times 129216 d.hbad))) (plus (plus (plus (times 96390 ldiscSuper4) (times 12920 llin9)) (times 106184 lDlo)) (plus (times 17909 ldiscUV2) (times 138644 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,-30,-336,0,0,0,0,0,0,0,0,-3983⟩ d.nn
              (plus (plus (plus (times 84 d.h8) (times 126 d.h10)) (plus (times 30 d.z0) (times 91 d.z2))) (plus (plus (times 48 d.hbad) (times 6 lDlo)) (plus (times 12 ldiscUV2) (times 66 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-134,0,-5376,0,0,0,0,0,-364,0,0,-53436⟩ d.nn
              (plus (plus (plus (times 1608 d.h10) (times 364 d.h14)) (plus (times 151 d.z0) (times 1344 d.z2))) (plus (plus (times 768 d.hbad) (times 528 lDlo)) (plus (times 201 ldiscUV2) (times 552 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-120,-87,-392,0,0,0,0,0,-50,0,0,-4332⟩ d.nn
              (plus (plus (plus (times 95 d.h10) (times 50 d.h14)) (plus (times 98 d.z2) (times 56 d.hbad))) (plus (plus (times 4 lDlo) ldiscUV2) (times 92 lLcost))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,-8892,-1022160,0,0,0,0,0,0,0,0,-24739087⟩ d.nn
            (plus (plus (plus (plus (times 1025340 d.h8) (times 1047348 d.h10)) (times 123288 d.h12)) (plus (plus (times 123288 d.h14) (times 823205 d.z2)) (times 432 d.z3))) (plus (plus (plus (times 427440 d.hbad) (times 123288 ldiscSuper4)) (times 69768 llin9)) (plus (times 165792 lDlo) (times 114396 ldiscUV2)))) (by decide) rfl
      · rcases d.udiscUV2 with ldiscUV2|ldiscUV2|ldiscUV2|ldiscUV2
        · exact reject ⟨0,0,0,0,0,-9060,-1455900,0,0,0,0,0,0,0,0,-17016857⟩ d.nn
            (plus (plus (plus (plus (times 427512 d.h8) (times 563580 d.h10)) (times 46824 d.h12)) (plus (plus (times 46824 d.h14) (times 426391 d.z2)) (times 24 d.z3))) (plus (plus (plus (times 223620 d.hbad) (times 46824 ldiscSuper4)) (times 3876 llin9)) (plus (times 89160 lDlo) (times 126924 ldiscUV2)))) (by decide) rfl
        · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
          · exact reject ⟨0,0,0,0,-68208,0,-725988,0,0,0,-133156,0,0,0,0,-7346089⟩ d.nn
              (plus (plus (plus (plus (times 343256 d.h10) (times 133156 d.h12)) (times 190427 d.z2)) (plus (times 8 d.z3) (times 108924 d.hbad))) (plus (plus (times 1292 llin9) (times 75448 lDlo)) (plus (times 19236 ldiscUV2) (times 79936 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-84,-120,-672,0,0,0,0,0,0,0,0,-7523⟩ d.nn
              (plus (plus (plus (times 156 d.h8) (times 264 d.h10)) (plus (times 181 d.z2) (times 96 d.hbad))) (plus (plus (times 12 lDlo) (times 36 ldiscUV2)) (times 132 lLcost))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-97,-44,-504,0,0,0,-71,0,0,0,0,-5381⟩ d.nn
              (plus (plus (plus (times 230 d.h10) (times 71 d.h12)) (plus (times 126 d.z2) (times 72 d.hbad))) (plus (plus (times 44 lDlo) (times 11 ldiscUV2)) (times 38 lLcost))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-140,-106,-420,0,0,0,0,0,-46,0,0,-4658⟩ d.nn
              (plus (plus (plus (times 114 d.h10) (times 46 d.h14)) (plus (times 105 d.z2) (times 60 d.hbad))) (plus (plus (times 5 lDlo) (times 2 ldiscUV2)) (times 95 lLcost))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,-3,-840,0,0,0,0,0,0,0,0,-10589⟩ d.nn
            (plus (plus (plus (plus (times 228 d.h8) (times 297 d.h10)) (times 30 d.h12)) (plus (times 30 d.h14) (times 30 d.z0))) (plus (plus (plus (times 229 d.z2) (times 120 d.hbad)) (times 30 ldiscSuper4)) (plus (times 48 lDlo) (times 33 ldiscUV2)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-24,-12,-840,0,0,0,0,0,-24,0,0,-10871⟩ d.nn
            (plus (plus (plus (times 228 d.h8) (times 300 d.h10)) (plus (times 24 d.h14) (times 229 d.z2))) (plus (plus (times 120 d.hbad) (times 48 lDlo)) (times 36 ldiscUV2))) (by decide) rfl
    · rcases d.uDlo with lDlo|lDlo
      · rcases d.udiscUV2 with ldiscUV2|ldiscUV2|ldiscUV2|ldiscUV2
        · exact reject ⟨0,0,0,0,0,0,-36554,0,0,0,0,0,0,0,0,-1804603⟩ d.nn
            (plus (plus (plus (plus (times 91860 d.h8) (times 88320 d.h10)) (times 12840 d.h12)) (plus (plus (times 12840 d.h14) (times 2010 d.z0)) (times 71485 d.z2))) (plus (plus (plus (times 38 d.z3) (times 36990 d.hbad)) (times 12840 ldiscSuper4)) (plus (plus (times 12274 llin9) (times 14340 lDlo)) (times 18870 ldiscUV2)))) (by decide) rfl
        · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
          · exact reject ⟨0,0,0,0,-8415,0,-88529,0,0,0,-28710,0,0,0,0,-1184913⟩ d.nn
              (plus (plus (plus (plus (times 95700 d.h10) (times 28710 d.h12)) (times 55235 d.z2)) (plus (times 23 d.z3) (times 31875 d.hbad))) (plus (plus (times 7429 llin9) (times 26550 lDlo)) (plus (times 9570 ldiscUV2) (times 35190 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-156,-252,-1512,0,0,0,0,0,0,0,0,-16835⟩ d.nn
              (plus (plus (plus (times 372 d.h8) (times 588 d.h10)) (plus (times 409 d.z2) (times 216 d.hbad))) (plus (plus (times 24 lDlo) (times 84 ldiscUV2)) (times 312 lLcost))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-41,0,-448,0,0,0,-79,0,0,0,0,-4491⟩ d.nn
              (plus (plus (plus (times 202 d.h10) (times 79 d.h12)) (plus (times 112 d.z2) (times 64 d.hbad))) (plus (plus (times 44 lDlo) (times 11 ldiscUV2)) (times 46 lLcost))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-320,-242,-980,0,0,0,0,0,-112,0,0,-10821⟩ d.nn
              (plus (plus (plus (times 258 d.h10) (times 112 d.h14)) (plus (times 245 d.z2) (times 140 d.hbad))) (plus (plus (times 10 lDlo) (times 4 ldiscUV2)) (times 230 lLcost))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-36554,0,0,0,0,0,0,0,0,-2106523⟩ d.nn
            (plus (plus (plus (plus (times 91860 d.h8) (times 88320 d.h10)) (times 12840 d.h12)) (plus (plus (times 12840 d.h14) (times 11445 d.z0)) (times 71485 d.z2))) (plus (plus (plus (times 38 d.z3) (times 36990 d.hbad)) (times 12840 ldiscSuper4)) (plus (plus (times 12274 llin9) (times 14340 lDlo)) (times 9435 ldiscUV2)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,-4800,-191128,0,0,0,0,0,0,0,0,-3246791⟩ d.nn
            (plus (plus (plus (plus (times 96420 d.h8) (times 111840 d.h10)) (times 6060 d.z0)) (plus (times 78845 d.z2) (times 16 d.z3))) (plus (plus (times 40680 d.hbad) (times 5168 llin9)) (plus (times 16080 lDlo) (times 13380 ldiscUV2)))) (by decide) rfl
      · rcases d.udiscUV2 with ldiscUV2|ldiscUV2|ldiscUV2|ldiscUV2
        · exact reject ⟨0,0,0,0,0,-2370,-401366,0,0,0,0,0,0,0,0,-4627857⟩ d.nn
            (plus (plus (plus (plus (times 112500 d.h8) (times 148710 d.h10)) (times 12300 d.h12)) (plus (plus (times 12300 d.h14) (times 112595 d.z2)) (times 2 d.z3))) (plus (plus (plus (times 59010 d.hbad) (times 12300 ldiscSuper4)) (times 646 llin9)) (plus (times 23580 lDlo) (times 33510 ldiscUV2)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-630,0,-343,0,0,0,-981,0,0,0,0,-47922⟩ d.nn
            (plus (plus (plus (plus (times 1872 d.h8) (times 2814 d.h10)) (times 981 d.h12)) (plus (times 1681 d.z2) d.z3)) (plus (plus (times 885 d.hbad) (times 323 llin9)) (plus (times 342 lDlo) (times 213 ldiscUV2)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,-3,-840,0,0,0,0,0,0,0,0,-10589⟩ d.nn
            (plus (plus (plus (plus (times 228 d.h8) (times 297 d.h10)) (times 30 d.h12)) (plus (times 30 d.h14) (times 30 d.z0))) (plus (plus (plus (times 229 d.z2) (times 120 d.hbad)) (times 30 ldiscSuper4)) (plus (times 48 lDlo) (times 33 ldiscUV2)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-24,-12,-840,0,0,0,0,0,-24,0,0,-10871⟩ d.nn
            (plus (plus (plus (times 228 d.h8) (times 300 d.h10)) (plus (times 24 d.h14) (times 229 d.z2))) (plus (plus (times 120 d.hbad) (times 48 lDlo)) (times 36 ldiscUV2))) (by decide) rfl
    · rcases d.uDlo with lDlo|lDlo
      · rcases d.udiscUV2 with ldiscUV2|ldiscUV2|ldiscUV2|ldiscUV2
        · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
          · exact reject ⟨0,0,0,0,0,-551,-20942,0,0,0,0,0,0,0,0,-199206⟩ d.nn
              (plus (plus (plus (plus (times 18987 d.h10) (times 4128 d.h12)) (times 4128 d.h14)) (plus (plus (times 15524 d.z2) (times 9 d.z3)) (times 8993 d.hbad))) (plus (plus (plus (times 4128 ldiscSuper4) (times 969 llin9)) (times 7542 lDlo)) (plus (times 3577 ldiscUV2) (times 8194 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,-30,-336,0,0,0,0,0,0,0,0,-3599⟩ d.nn
              (plus (plus (plus (times 84 d.h8) (times 126 d.h10)) (plus (times 18 d.z0) (times 91 d.z2))) (plus (plus (times 48 d.hbad) (times 6 lDlo)) (plus (times 24 ldiscUV2) (times 66 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-24,0,-4536,0,0,0,0,0,-204,0,0,-41969⟩ d.nn
              (plus (plus (plus (times 300 d.h8) (times 1488 d.h10)) (plus (times 204 d.h14) (times 1159 d.z2))) (plus (plus (times 648 d.hbad) (times 408 lDlo)) (plus (times 372 ldiscUV2) (times 372 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-61,-45,-196,0,0,0,0,0,-24,0,0,-2153⟩ d.nn
              (plus (plus (plus (times 49 d.h10) (times 24 d.h14)) (plus (times 49 d.z2) (times 28 d.hbad))) (plus (plus (times 2 lDlo) ldiscUV2) (times 46 lLcost))) (by decide) rfl
        · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
          · rcases d.ug2b5 with lg2b5|lg2b5|lg2b5|lg2b5
            · exact reject ⟨0,0,0,0,0,-15413,-274730,0,0,0,0,0,0,0,0,-2271522⟩ d.nn
                (plus (plus (plus (plus (times 151905 d.h10) (times 99548 d.z2)) (times 27 d.z3)) (plus (times 57251 d.hbad) (times 2907 llin9))) (plus (plus (times 47394 lDlo) (times 34123 ldiscUV2)) (plus (times 56230 lLcost) (times 21739 lg2b5)))) (by decide) rfl
            · rcases d.usq with lsq|lsq|lsq|lsq|lsq
              · exact reject ⟨0,0,0,0,-20,0,-140,0,0,0,-29,0,0,0,0,-1678⟩ d.nn
                  (plus (plus (plus (times 66 d.h10) (times 29 d.h12)) (plus (times 35 d.z2) (times 20 d.hbad))) (plus (plus (times 8 lDlo) (times 2 ldiscUV2)) (times 23 lsq))) (by decide) rfl
              · exact reject ⟨0,0,0,0,-60,-108,-840,0,0,0,0,0,-48,0,0,-12559⟩ d.nn
                  (plus (plus (plus (times 420 d.h8) (times 252 d.h10)) (plus (times 48 d.h14) (times 245 d.z2))) (plus (plus (times 120 d.hbad) (times 36 ldiscUV2)) (times 240 lsq))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-32524,0,0,0,-2697,0,0,0,0,-217473⟩ d.nn
                  (plus (plus (plus (plus (times 36938 d.h10) (times 14342 d.h12)) (times 21849 d.z2)) (plus (times 12 d.z3) (times 12648 d.hbad))) (plus (plus (plus (times 1292 llin9) (times 11960 lDlo)) (times 3228 ldiscUV2)) (plus (times 2329 lg2b5) (times 3757 lsq)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,-78,-126,-756,0,0,0,0,0,0,0,0,-8099⟩ d.nn
                  (plus (plus (plus (times 264 d.h8) (times 294 d.h10)) (plus (times 211 d.z2) (times 108 d.hbad))) (plus (plus (times 12 lDlo) (times 42 ldiscUV2)) (times 39 lsq))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-10794,0,0,0,0,0,0,0,0,-624824⟩ d.nn
                  (plus (plus (plus (plus (times 208116 d.h10) (times 86715 d.h12)) (times 122731 d.z2)) (plus (plus (times 105 d.z3) (times 71557 d.hbad)) (times 11305 llin9))) (plus (plus (plus (times 59130 lDlo) (times 17343 ldiscUV2)) (times 61588 lLcost)) (plus (times 17343 lg2b5) (times 1912 lsq)))) (by decide) rfl
            · rcases d.ug2b6 with lg2b6|lg2b6|lg2b6|lg2b6
              · rcases d.usq with lsq|lsq|lsq|lsq|lsq
                · exact reject ⟨0,0,0,0,-20,0,-140,0,0,0,-29,0,0,0,0,-1678⟩ d.nn
                    (plus (plus (plus (times 66 d.h10) (times 29 d.h12)) (plus (times 35 d.z2) (times 20 d.hbad))) (plus (plus (times 8 lDlo) (times 2 ldiscUV2)) (times 23 lsq))) (by decide) rfl
                · exact reject ⟨0,0,0,0,-60,-108,-840,0,0,0,0,0,-48,0,0,-12559⟩ d.nn
                    (plus (plus (plus (times 420 d.h8) (times 252 d.h10)) (plus (times 48 d.h14) (times 245 d.z2))) (plus (plus (times 120 d.hbad) (times 36 ldiscUV2)) (times 240 lsq))) (by decide) rfl
                · exact reject ⟨0,0,0,0,0,0,-2022648,0,0,0,0,0,0,0,0,-9367417⟩ d.nn
                    (plus (plus (plus (plus (times 2112224 d.h10) (times 115356 d.h14)) (times 1500217 d.z2)) (plus (plus (times 870 d.z3) (times 869074 d.hbad)) (times 93670 llin9))) (plus (plus (plus (times 822012 lDlo) (times 470378 ldiscUV2)) (times 115356 lg2b5)) (plus (times 305298 lg2b6) (times 256179 lsq)))) (by decide) rfl
                · exact reject ⟨0,0,0,0,-78,-126,-756,0,0,0,0,0,0,0,0,-8099⟩ d.nn
                    (plus (plus (plus (times 264 d.h8) (times 294 d.h10)) (plus (times 211 d.z2) (times 108 d.hbad))) (plus (plus (times 12 lDlo) (times 42 ldiscUV2)) (times 39 lsq))) (by decide) rfl
                · exact reject ⟨0,0,0,0,0,0,-84492,0,0,0,0,0,0,0,0,-341797⟩ d.nn
                    (plus (plus (plus (plus (times 42948 d.h10) (times 10362 d.h14)) (times 34841 d.z2)) (plus (plus (times 12 d.z3) (times 20072 d.hbad)) (times 1292 llin9))) (plus (plus (plus (times 5556 ldiscUV2) (times 28634 lLcost)) (times 10362 lg2b5)) (plus (times 5406 lg2b6) (times 20372 lsq)))) (by decide) rfl
              · rcases d.usq with lsq|lsq|lsq|lsq|lsq
                · exact reject ⟨0,0,0,0,-20,0,-140,0,0,0,-29,0,0,0,0,-1678⟩ d.nn
                    (plus (plus (plus (times 66 d.h10) (times 29 d.h12)) (plus (times 35 d.z2) (times 20 d.hbad))) (plus (plus (times 8 lDlo) (times 2 ldiscUV2)) (times 23 lsq))) (by decide) rfl
                · exact reject ⟨0,0,0,0,-60,-108,-840,0,0,0,0,0,-48,0,0,-12559⟩ d.nn
                    (plus (plus (plus (times 420 d.h8) (times 252 d.h10)) (plus (times 48 d.h14) (times 245 d.z2))) (plus (plus (times 120 d.hbad) (times 36 ldiscUV2)) (times 240 lsq))) (by decide) rfl
                · exact reject ⟨0,0,0,0,0,0,-2202924,0,0,0,0,0,0,0,0,-14533889⟩ d.nn
                    (plus (plus (plus (plus (times 2343562 d.h10) (times 915894 d.h12)) (times 4416 d.h14)) (plus (plus (times 1387529 d.z2) (times 732 d.z3)) (times 802808 d.hbad))) (plus (plus (plus (times 78812 llin9) (times 759000 lDlo)) (times 202060 ldiscUV2)) (plus (plus (times 4416 lg2b5) (times 152649 lg2b6)) (times 239757 lsq)))) (by decide) rfl
                · exact reject ⟨0,0,0,0,-78,-126,-756,0,0,0,0,0,0,0,0,-8099⟩ d.nn
                    (plus (plus (plus (times 264 d.h8) (times 294 d.h10)) (plus (times 211 d.z2) (times 108 d.hbad))) (plus (plus (times 12 lDlo) (times 42 ldiscUV2)) (times 39 lsq))) (by decide) rfl
                · exact reject ⟨0,0,0,0,0,0,-249072,0,0,0,0,0,0,0,0,-1247779⟩ d.nn
                    (plus (plus (plus (plus (times 139806 d.h10) (times 48654 d.h12)) (times 23202 d.h14)) (plus (plus (times 96563 d.z2) (times 30 d.z3)) (times 55586 d.hbad))) (plus (plus (plus (times 3230 llin9) (times 3078 ldiscUV2)) (times 79694 lLcost)) (plus (plus (times 23202 lg2b5) (times 8109 lg2b6)) (times 56336 lsq)))) (by decide) rfl
              · rcases d.usq with lsq|lsq|lsq|lsq|lsq
                · exact reject ⟨0,0,0,0,-38,-4,-140,0,0,0,-23,0,0,0,0,-1644⟩ d.nn
                    (plus (plus (plus (times 62 d.h10) (times 23 d.h12)) (plus (times 4 d.h14) (times 35 d.z2))) (plus (plus (times 20 d.hbad) (times 8 lDlo)) (plus (times 4 lg2b6) (times 23 lsq)))) (by decide) rfl
                · exact reject ⟨0,0,0,0,-60,-108,-840,0,0,0,0,0,-48,0,0,-12559⟩ d.nn
                    (plus (plus (plus (times 420 d.h8) (times 252 d.h10)) (plus (times 48 d.h14) (times 245 d.z2))) (plus (plus (times 120 d.hbad) (times 36 ldiscUV2)) (times 240 lsq))) (by decide) rfl
                · exact reject ⟨0,0,0,0,-77811,0,-163898,0,0,0,-18490,0,0,0,0,-1108141⟩ d.nn
                    (plus (plus (plus (plus (times 92450 d.h10) (times 18490 d.h12)) (times 18490 d.h14)) (plus (times 64981 d.z2) (times 21 d.z3))) (plus (plus (plus (times 37417 d.hbad) (times 2261 llin9)) (times 35314 lDlo)) (plus (times 18490 lg2b6) (times 11744 lsq)))) (by decide) rfl
                · exact reject ⟨0,0,0,0,-78,-126,-756,0,0,0,0,0,0,0,0,-8099⟩ d.nn
                    (plus (plus (plus (times 264 d.h8) (times 294 d.h10)) (plus (times 211 d.z2) (times 108 d.hbad))) (plus (plus (times 12 lDlo) (times 42 ldiscUV2)) (times 39 lsq))) (by decide) rfl
                · exact reject ⟨0,0,0,0,-4,0,-28,0,0,0,-2,0,0,0,0,-177⟩ d.nn
                    (plus (plus (plus (times 10 d.h10) (times 2 d.h12)) (plus (times 2 d.h14) (times 7 d.z2))) (plus (plus (times 4 d.hbad) (times 6 lLcost)) (plus (times 2 lg2b6) (times 4 lsq)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,-2743,0,-147006,0,0,0,0,0,0,0,0,-1545534⟩ d.nn
                  (plus (plus (plus (plus (times 175396 d.h10) (times 67460 d.h12)) (times 101912 d.z2)) (plus (times 57 d.z3) (times 59009 d.hbad))) (plus (plus (plus (times 6137 llin9) (times 49446 lDlo)) (times 13492 ldiscUV2)) (plus (times 54042 lLcost) (times 13492 lg2b6)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,-19005,-843372,0,0,0,0,0,0,0,0,-7508441⟩ d.nn
                (plus (plus (plus (plus (times 674776 d.h10) (times 260868 d.h12)) (times 389177 d.z2)) (plus (times 156 d.z3) (times 224504 d.hbad))) (plus (plus (plus (times 16796 llin9) (times 186876 lDlo)) (times 49813 ldiscUV2)) (plus (times 213774 lLcost) (times 65217 lg2b5)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-156,-252,-1512,0,0,0,0,0,0,0,0,-16835⟩ d.nn
              (plus (plus (plus (times 372 d.h8) (times 588 d.h10)) (plus (times 409 d.z2) (times 216 d.hbad))) (plus (plus (times 24 lDlo) (times 84 ldiscUV2)) (times 312 lLcost))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-41,0,-448,0,0,0,-79,0,0,0,0,-4491⟩ d.nn
              (plus (plus (plus (times 202 d.h10) (times 79 d.h12)) (plus (times 112 d.z2) (times 64 d.hbad))) (plus (plus (times 44 lDlo) (times 11 ldiscUV2)) (times 46 lLcost))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-320,-242,-980,0,0,0,0,0,-112,0,0,-10821⟩ d.nn
              (plus (plus (plus (times 258 d.h10) (times 112 d.h14)) (plus (times 245 d.z2) (times 140 d.hbad))) (plus (plus (times 10 lDlo) (times 4 ldiscUV2)) (times 230 lLcost))) (by decide) rfl
        · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
          · exact reject ⟨0,0,0,0,0,-1385,-1013704,0,0,0,0,0,0,0,0,-9294992⟩ d.nn
              (plus (plus (plus (plus (times 421279 d.h10) (times 162350 d.h12)) (times 162350 d.h14)) (plus (plus (times 390606 d.z2) (times 120 d.z3)) (times 224832 d.hbad))) (plus (plus (plus (times 162350 ldiscSuper4) (times 12920 llin9)) (times 186408 lDlo)) (plus (times 32193 ldiscUV2) (times 218948 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,-30,-336,0,0,0,0,0,0,0,0,-3983⟩ d.nn
              (plus (plus (plus (times 84 d.h8) (times 126 d.h10)) (plus (times 30 d.z0) (times 91 d.z2))) (plus (plus (times 48 d.hbad) (times 6 lDlo)) (plus (times 12 ldiscUV2) (times 66 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-134,0,-5376,0,0,0,0,0,-364,0,0,-53436⟩ d.nn
              (plus (plus (plus (times 1608 d.h10) (times 364 d.h14)) (plus (times 151 d.z0) (times 1344 d.z2))) (plus (plus (times 768 d.hbad) (times 528 lDlo)) (plus (times 201 ldiscUV2) (times 552 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-120,-87,-392,0,0,0,0,0,-50,0,0,-4332⟩ d.nn
              (plus (plus (plus (times 95 d.h10) (times 50 d.h14)) (plus (times 98 d.z2) (times 56 d.hbad))) (plus (plus (times 4 lDlo) ldiscUV2) (times 92 lLcost))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,-12192,-588360,0,0,0,0,0,0,0,0,-11479375⟩ d.nn
            (plus (plus (plus (plus (times 371652 d.h8) (times 479424 d.h10)) (times 23532 d.z0)) (plus (times 342677 d.z2) (times 144 d.z3))) (plus (plus (times 180072 d.hbad) (times 15504 llin9)) (plus (times 82704 lDlo) (times 58404 ldiscUV2)))) (by decide) rfl
      · rcases d.udiscUV2 with ldiscUV2|ldiscUV2|ldiscUV2|ldiscUV2
        · exact reject ⟨0,0,0,0,0,-4526,-795180,0,0,0,0,0,0,0,0,-9134179⟩ d.nn
            (plus (plus (plus (plus (times 221220 d.h8) (times 296258 d.h10)) (times 23980 d.h12)) (plus (plus (times 23980 d.h14) (times 224089 d.z2)) (times 6 d.z3))) (plus (plus (plus (times 117598 d.hbad) (times 23980 ldiscSuper4)) (times 646 llin9)) (plus (times 47484 lDlo) (times 66938 ldiscUV2)))) (by decide) rfl
        · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
          · exact reject ⟨0,0,0,0,-19764,0,-202962,0,0,0,-37821,0,0,0,0,-2070629⟩ d.nn
              (plus (plus (plus (plus (times 97390 d.h10) (times 37821 d.h12)) (times 54170 d.z2)) (plus (times 3 d.z3) (times 30995 d.hbad))) (plus (plus (times 323 llin9) (times 21510 lDlo)) (plus (times 5437 ldiscUV2) (times 22224 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-84,-120,-672,0,0,0,0,0,0,0,0,-7523⟩ d.nn
              (plus (plus (plus (times 156 d.h8) (times 264 d.h10)) (plus (times 181 d.z2) (times 96 d.hbad))) (plus (plus (times 12 lDlo) (times 36 ldiscUV2)) (times 132 lLcost))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-97,-44,-504,0,0,0,-71,0,0,0,0,-5381⟩ d.nn
              (plus (plus (plus (times 230 d.h10) (times 71 d.h12)) (plus (times 126 d.z2) (times 72 d.hbad))) (plus (plus (times 44 lDlo) (times 11 ldiscUV2)) (times 38 lLcost))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-140,-106,-420,0,0,0,0,0,-46,0,0,-4658⟩ d.nn
              (plus (plus (plus (times 114 d.h10) (times 46 d.h14)) (plus (times 105 d.z2) (times 60 d.hbad))) (plus (plus (times 5 lDlo) (times 2 ldiscUV2)) (times 95 lLcost))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,-3,-840,0,0,0,0,0,0,0,0,-10589⟩ d.nn
            (plus (plus (plus (plus (times 228 d.h8) (times 297 d.h10)) (times 30 d.h12)) (plus (times 30 d.h14) (times 30 d.z0))) (plus (plus (plus (times 229 d.z2) (times 120 d.hbad)) (times 30 ldiscSuper4)) (plus (times 48 lDlo) (times 33 ldiscUV2)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-32,-28,-990,0,0,-54,0,0,0,0,0,-12275⟩ d.nn
            (plus (plus (plus (times 180 d.h8) (times 380 d.h10)) (plus (times 267 d.z2) (times 144 d.hbad))) (plus (plus (times 18 llin9) (times 72 lDlo)) (times 44 ldiscUV2))) (by decide) rfl
  · rcases d.ulin9 with llin9|llin9|llin9
    · rcases d.uDlo with lDlo|lDlo
      · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
        · exact reject ⟨0,0,0,0,-27492,0,-691508,0,0,0,0,0,0,0,0,-6426025⟩ d.nn
            (plus (plus (plus (plus (times 411960 d.h10) (times 247176 d.h12)) (times 27464 d.z0)) (plus (times 217527 d.z2) (times 40 d.z3))) (plus (plus (plus (times 124844 d.hbad) (times 82392 ldiscSuper4)) (times 6460 llin9)) (plus (times 102376 lDlo) (times 132296 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-56,0,0,0,0,0,-6,0,0,-613⟩ d.nn
            (plus (plus (plus (plus (times 12 d.h8) (times 15 d.h10)) (times 9 d.h12)) (plus (times 6 d.h14) d.z0)) (plus (plus (times 15 d.z2) (times 8 d.hbad)) (plus (times 3 ldiscSuper4) (times 16 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-67,0,-672,0,0,0,-25,0,-33,0,0,-6654⟩ d.nn
            (plus (plus (plus (times 270 d.h10) (times 157 d.h12)) (plus (times 33 d.h14) (times 168 d.z2))) (plus (plus (times 96 d.hbad) (times 44 ldiscSuper4)) (plus (times 66 lDlo) (times 69 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-19,-14,-56,0,0,0,0,0,-7,0,0,-625⟩ d.nn
            (plus (plus (plus (times 14 d.h10) (times 7 d.h14)) d.z1) (plus (plus (times 14 d.z2) (times 8 d.hbad)) (times 14 lLcost))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-64,0,-840,0,0,0,0,0,-2,0,0,-10631⟩ d.nn
          (plus (plus (plus (plus (times 228 d.h8) (times 405 d.h10)) (times 243 d.h12)) (plus (times 2 d.h14) (times 11 d.z0))) (plus (plus (times 229 d.z2) (times 120 d.hbad)) (plus (times 81 ldiscSuper4) (times 48 lDlo)))) (by decide) rfl
    · rcases d.uDlo with lDlo|lDlo
      · exact reject ⟨0,0,0,0,-18870,0,-36554,0,0,0,0,0,0,0,0,-2145823⟩ d.nn
          (plus (plus (plus (plus (times 91860 d.h8) (times 126450 d.h10)) (times 75870 d.h12)) (plus (times 8430 d.z0) (times 71485 d.z2))) (plus (plus (plus (times 38 d.z3) (times 36990 d.hbad)) (times 25290 ldiscSuper4)) (plus (times 12274 llin9) (times 14340 lDlo)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-64,0,-840,0,0,0,0,0,-2,0,0,-10631⟩ d.nn
          (plus (plus (plus (plus (times 228 d.h8) (times 405 d.h10)) (times 243 d.h12)) (plus (times 2 d.h14) (times 11 d.z0))) (plus (plus (times 229 d.z2) (times 120 d.hbad)) (plus (times 81 ldiscSuper4) (times 48 lDlo)))) (by decide) rfl
    · rcases d.uDlo with lDlo|lDlo
      · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
        · exact reject ⟨0,0,0,0,-8533,0,-148042,0,0,0,0,0,0,0,0,-1455900⟩ d.nn
            (plus (plus (plus (plus (times 101190 d.h10) (times 60714 d.h12)) (times 6746 d.z0)) (plus (times 54158 d.z2) (times 15 d.z3))) (plus (plus (plus (times 31151 d.hbad) (times 20238 ldiscSuper4)) (times 1615 llin9)) (plus (times 25794 lDlo) (times 30554 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-56,0,0,0,0,0,-6,0,0,-613⟩ d.nn
            (plus (plus (plus (plus (times 12 d.h8) (times 15 d.h10)) (times 9 d.h12)) (plus (times 6 d.h14) d.z0)) (plus (plus (times 15 d.z2) (times 8 d.hbad)) (plus (times 3 ldiscSuper4) (times 16 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-67,0,-672,0,0,0,-25,0,-33,0,0,-6654⟩ d.nn
            (plus (plus (plus (times 270 d.h10) (times 157 d.h12)) (plus (times 33 d.h14) (times 168 d.z2))) (plus (plus (times 96 d.hbad) (times 44 ldiscSuper4)) (plus (times 66 lDlo) (times 69 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-19,-14,-56,0,0,0,0,0,-7,0,0,-625⟩ d.nn
            (plus (plus (plus (times 14 d.h10) (times 7 d.h14)) d.z1) (plus (plus (times 14 d.z2) (times 8 d.hbad)) (times 14 lLcost))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-64,0,-840,0,0,0,0,0,-2,0,0,-10631⟩ d.nn
          (plus (plus (plus (plus (times 228 d.h8) (times 405 d.h10)) (times 243 d.h12)) (plus (times 2 d.h14) (times 11 d.z0))) (plus (plus (times 229 d.z2) (times 120 d.hbad)) (plus (times 81 ldiscSuper4) (times 48 lDlo)))) (by decide) rfl


end Grid
end ELong

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace SmallRows

private lemma congr_bound {x y N : ℕ} (h : (x : ZMod N)=y) (hne : x≠y) : N ≤ x+y := by
  by_contra! hlt
  have he := (ZMod.natCast_eq_natCast_iff x y N).mp h
  exact hne (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt (show x<N by omega),
    Nat.mod_eq_of_lt (show y<N by omega)] using he)

private lemma square_zero {x y Q N : ℕ} (hn : N ∣ Q^2) (h : x ≡ y [MOD Q]) :
    ((x:ZMod N)-y)^2=0 := by
  have aux : ∀ u v : ℕ, u ≤ v → u ≡ v [MOD Q] → ((v:ZMod N)-u)^2=0 := by
    intro u v huv hu
    have hd : N ∣ (v-u)^2 := hn.trans (pow_dvd_pow_of_dvd ((Nat.modEq_iff_dvd' huv).mp hu) 2)
    have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rwa [Nat.cast_pow,Nat.cast_sub huv] at h0
  rcases le_total y x with h1|h1
  · exact aux _ _ h1 h.symm
  rw [← neg_sub (y:ZMod N) (x:ZMod N),neg_sq]
  exact aux _ _ h1 h

private lemma cubic_step {R : Type*} [CommRing R] {x y : R}
    (hy : y^2+y+1=0) (h : (y-x)^2=0) :
    3*y=2*x^3+3*x^2+6*x+1 := by
  linear_combination (4*(y-x)-(2*x+1))*hy+(-4*(y-x)-3*(2*x+1))*h

lemma cubic_small {p a q i t : ℕ} (op : Odd p) (oa : Odd a) (hp : 2 ≤ p)
    (hpa : p<a) (pq : q.Prime) (hq : 7 ≤ q)
    (h : q^i ∣ row p) (h' : q^t ∣ row a) (hit : i ≤ t) :
    (q^t ≤ 8*a ∨ q^t ≤ 32*p^3) ∨ (q^i)^2 ≤ 8*a ∨ (q^i)^2 ≤ 32*p^3 := by
  let N := q^(min (i*2) t)
  have hd : N ∣ (q^i)^2 := by rw [← pow_mul];exact pow_dvd_pow q (min_le_left _ _)
  have ha : N ∣ row a := (pow_dvd_pow q (min_le_right _ _)).trans h'
  have ha' : (a:ZMod N)^2+a+1=0 := by
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr ha
    unfold row at hh
    push_cast at hh
    exact hh
  let C := 2*p^3+3*p^2+6*p+1
  have hsize : N ≤ 3*a+C+3 := by
    rcases pair_cross_roots pq hq hpa h ((pow_dvd_pow q hit).trans h') with hr|hr
    · have hz := square_zero hd ((Nat.modEq_iff_dvd' hpa.le).mpr hr).symm
      have he : ((3*a:ℕ) : ZMod N)=C := by
        unfold C
        push_cast
        exact cubic_step ha' hz
      have hne : 3*a ≠ C := by
        obtain ⟨u,hu⟩ := oa
        obtain ⟨v,hv⟩ := (show Odd (p^2) from op.pow)
        unfold C
        omega
      exact (congr_bound he hne).trans (by omega)
    have hsq : N ∣ (p+a+1)^2 := hd.trans (pow_dvd_pow_of_dvd hr 2)
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hsq
    push_cast at hh
    have he := cubic_step (x := (p:ZMod N)) (y := -(a:ZMod N)-1)
      (by linear_combination ha') (by linear_combination hh)
    have hz : N ∣ 3*a+C+3 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      unfold C
      push_cast
      linear_combination -he
    exact Nat.le_of_dvd (by omega) hz
  have hcut : N ≤ 8*a ∨ N ≤ 32*p^3 := by
    unfold C at hsize
    have h1 := Nat.pow_le_pow_right (show 0 < p by omega) (by decide : 2 ≤ 3)
    by_cases h0 : N ≤ 8*a
    · exact .inl h0
    right
    linarith only [hsize,h1,show p ≤ p^2 by nlinarith,show 1 ≤ p^3 from pow_pos (by omega : 0 < p) 3,
      lt_of_not_ge h0]
  rcases le_total (i*2) t with h1|h1
  · unfold N at hcut
    rw [min_eq_left h1,pow_mul] at hcut
    exact .inr hcut
  unfold N at hcut
  rw [min_eq_right h1] at hcut
  exact .inl hcut

lemma k2_two {p a q i t g : ℕ} (hp : p.Prime) (op : Odd p) (ha : a.Prime) (oa : Odd a)
    (hpa : p < a) (pq : q.Prime) (hq : 7 ≤ q) (h : sig (p^2)=q^i*g)
    (h' : q^t ∣ row a) :
    (q^t)^2≤2^16*a^3*g^3 ∨ (q^i)^2≤8*a ∨ q^i≤2^12*g^3 := by
  have hrow : row p=q^i*g := by
    rw [← h,sig_pp hp]
    simp [row,Finset.sum_range_succ]
    ring
  have hp2 : p^2 ≤ q^i*g := by rw [← hrow];unfold row;omega
  have hg : 0 < g := by
    by_contra! hz
    rw [show g=0 by omega,mul_zero] at hrow
    unfold row at hrow;omega
  have h0 : q^t ≤ 8*a → (q^t)^2 ≤ 2^16*a^3*g^3 := by
    intro ht
    have h1 := Nat.pow_le_pow_right ha.pos (by decide : 2 ≤ 3)
    linarith only [Nat.pow_le_pow_left ht 2,h1,Nat.le_mul_of_pos_right (a^3) (pow_pos hg 3),
      Nat.zero_le (a^3)]
  have hi : q^i ∣ row p := ⟨_,hrow⟩
  rcases le_total i t with hit|hit
  · have hQ : q^i ≤ 2*a := by
      have := common_row_sum hpa pq hq hi ((pow_dvd_pow q hit).trans h')
      omega
    rcases cubic_small op oa hp.two_le hpa pq hq hi h' hit with (h1|h1)|h1|h1
    · exact .inl (h0 h1)
    · left
      have h2 := Nat.pow_le_pow_left (hp2.trans (Nat.mul_le_mul_right g hQ)) 3
      linarith only [Nat.pow_le_pow_left h1 2,h2,Nat.zero_le (a^3*g^3)]
    · exact .inr (.inl h1)
    right;right
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (pow_pos pq.pos i) 3)
    linarith only [Nat.pow_le_pow_left h1 2,Nat.pow_le_pow_left hp2 3,Nat.zero_le ((q^i)^3*g^3)]
  have := common_row_sum hpa pq hq ((pow_dvd_pow q hit).trans hi) h'
  exact .inl (h0 (by omega))

end SmallRows

namespace SmallRows

lemma five_mod {p q i : ℕ} (hp : p.Prime) (h : q^i ∣ sig (p^4)) :
    p^5 ≡ 1 [MOD q^i] := by
  rw [sig_pp hp] at h
  have hh := geom_sum_mul_add (p-1) (4+1)
  rw [Nat.sub_add_cancel (show 1 ≤ p from hp.pos)] at hh
  rw [← show (4:ℕ)+1=5 by decide,← hh]
  simpa using (dvd_mul_of_dvd_left h (p-1)).modEq_zero_nat.add_right 1

lemma fifth_relation {p r i : ℕ} (hp : p.Prime) (hr : r.Prime) (pq : q.Prime)
    (hq : 7 ≤ q) (hi : i ≠ 0) (h : q^i ∣ sig (p^4)) (h' : q^i ∣ sig (r^4)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 4 ∧ p^j ≡ r [MOD q^i] := by
  let _ : Fact q.Prime := ⟨pq⟩
  have hq1 := dvd_pow_self q hi
  have ep := five_mod hp h
  have er := five_mod hr h'
  let a : ZMod q := p
  let b : ZMod q := r
  have zero : ∀ x : ℕ, x.Prime → q ∣ sig (x^4) →
      (x : ZMod q)^4+x^3+x^2+x+1 = 0 := by
    intro x hx hd
    rw [sig_pp hx] at hd
    have hd1 := (ZMod.natCast_eq_zero_iff _ q).mpr hd
    push_cast at hd1
    simp [Finset.sum_range_succ] at hd1
    rw [← hd1]
    ring
  have e1 : a^4+a^3+a^2+a+1 = 0 := zero p hp (hq1.trans h)
  have e2 : b^4+b^3+b^2+b+1 = 0 := zero r hr (hq1.trans h')
  have he : (b-a)*(b-a^2)*(a*b-1)*(b^2-a) = 0 := by
    calc
      _ = (a*b+a^4)*(b^4+b^3+b^2+b+1)-(b^4+a*b)*(a^4+a^3+a^2+a+1) := by ring
      _ = 0 := by rw [e1,e2];ring
  have ea : a^5=1 := by
    have h0 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ep.of_dvd hq1)
    push_cast at h0
    exact h0
  have eb : b^5=1 := by
    have h0 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (er.of_dvd hq1)
    push_cast at h0
    exact h0
  have ex : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 4 ∧ a^j=b := by
    simp only [mul_eq_zero,sub_eq_zero] at he
    rcases he with ((h1|h1)|h1)|h1
    · exact ⟨1,by decide,by decide,by rwa [pow_one,eq_comm]⟩
    · exact ⟨2,by decide,by decide,h1.symm⟩
    · exact ⟨4,by decide,by decide,by linear_combination b*ea-a^4*h1⟩
    exact ⟨3,by decide,by decide,by rw [← h1];linear_combination b*eb⟩
  obtain ⟨j,hj,h4,he⟩ := ex
  refine ⟨j,hj,h4,lift_five pq hq hi ?_ er ?_⟩
  · rw [← pow_mul,mul_comm,pow_mul]
    simpa using ep.pow j
  push_cast
  exact he

private lemma fifth_step {R : Type*} [CommRing R] {x y : R} {j : ℕ}
    (hx : (x^5-1)^2=0) (hy : y^5=1) (hj : 1 ≤ j) (h4 : j ≤ 4)
    (hd : (x^j-y)^2=0) :
    5*y=5*x^j-j*x^j*(x^5-1) := by
  have h : (x^j)^5=1+j*(x^5-1) := by
    rw [← pow_mul,mul_comm,pow_mul]
    rcases (show j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl
    · push_cast;ring
    · push_cast;linear_combination hx
    · push_cast;linear_combination (x^5+2)*hx
    · push_cast;linear_combination ((x^5)^2+2*x^5+3)*hx
  let v := x^j
  change v^5=1+j*(x^5-1) at h
  change (v-y)^2=0 at hd
  change 5*y=5*v-j*v*(x^5-1)
  linear_combination (v^4+2*y*v^3+3*y^2*v^2+4*y^3*v+5*y^4)*hd+(6*v-5*y)*hy-v*h

end SmallRows

namespace SmallRows

set_option maxHeartbeats 1200000 in
private lemma fourth_small {p r q i t : ℕ} (hp : p.Prime) (hr : r.Prime)
    (op : Odd p) (orr : Odd r) (pq : q.Prime) (hq : 7 ≤ q)
    (hi : i ≠ 0) (hit : i ≤ t) (h : q^i ∣ sig (p^4)) (h' : q^t ∣ sig (r^4)) :
    q^(min (i*2) t) ≤ 5*r+95*p^7 := by
  let n := min (i*2) t
  let N := q^n
  have hd : N ∣ (q^i)^2 := by rw [← pow_mul];exact pow_dvd_pow q (min_le_left _ _)
  obtain ⟨j,hj,h4,hj'⟩ := fifth_relation hp hr pq hq hi h ((pow_dvd_pow q hit).trans h')
  have he := square_zero hd hj'
  have hx := square_zero hd (five_mod hp h)
  have hy := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    ((five_mod hr h').of_dvd (show N ∣ q^t from pow_dvd_pow q (min_le_right _ _)))
  push_cast at he hx hy
  have hf := fifth_step hx hy hj h4 he
  have hP : ((p:ZMod N)^4+p^3+p^2+p+1)^2=0 := by
    have hh : sig (p^4)=p^4+p^3+p^2+p+1 := by
      rw [sig_pp hp]
      simp [Finset.sum_range_succ];ring
    rw [hh] at h
    have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr (hd.trans (pow_dvd_pow_of_dvd h 2))
    push_cast at h0
    exact h0
  have h2 := hp.two_le
  have h1 : 1 ≤ p^7 := pow_pos hp.pos _
  have h3 : p ≤ p^7 := Nat.le_self_pow (by decide) _
  have h5 : p^2 ≤ p^7 := Nat.pow_le_pow_right hp.pos (by decide)
  have h6 : p^3 ≤ p^7 := Nat.pow_le_pow_right hp.pos (by decide)
  have h7 : p^4 ≤ p^7 := Nat.pow_le_pow_right hp.pos (by decide)
  have h8 : p^5 ≤ p^7 := Nat.pow_le_pow_right hp.pos (by decide)
  have h9 : p^6 ≤ p^7 := Nat.pow_le_pow_right hp.pos (by decide)
  have h32 : 32 ≤ p^5 := (show 32 ≤ 2^5 by decide).trans (Nat.pow_le_pow_left h2 _)
  change N ≤ _
  rcases (show j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl
  · have h0 : ((5*r+p^6:ℕ) : ZMod N)=↑(6*p:ℕ) := by push_cast at hf ⊢;linear_combination hf
    have hn : 5*r+p^6 ≠ 6*p := by
      linarith only [Nat.mul_le_mul_right p h32,h2,Nat.zero_le r]
    linarith only [congr_bound h0 hn,h3,h9,h1]
  · have h0 : ((5*r+2*p^7:ℕ) : ZMod N)=↑(7*p^2:ℕ) := by
      push_cast at hf ⊢;linear_combination hf
    have hn : 5*r+2*p^7 ≠ 7*p^2 := by
      linarith only [Nat.mul_le_mul_right (p^2) h32,pow_pos hp.pos 2,Nat.zero_le r]
    linarith only [congr_bound h0 hn,h5,h1]
  · let C := 6*p^7+9*p^6+12*p^5+15*p^4+20*p^3+9*p^2+6*p+3
    have h0 : ((5*r:ℕ) : ZMod N)=↑C := by
      unfold C; push_cast at hf ⊢
      linear_combination hf-3*hP
    have hn : 5*r ≠ C := by
      obtain ⟨u,hu⟩ := orr
      obtain ⟨v,hv⟩ := (show Odd (p^6) from op.pow)
      obtain ⟨w,hw⟩ := (show Odd (p^4) from op.pow)
      obtain ⟨z,hz⟩ := (show Odd (p^2) from op.pow)
      unfold C;omega
    have hh := congr_bound h0 hn
    unfold C at hh
    linarith only [hh,h1,h3,h5,h6,h7,h8,h9]
  let C := 4*p^7+8*p^6+12*p^5+15*p^4+20*p^3+16*p^2+12*p+8
  have h0 : N ∣ 5*r+C := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    unfold C
    push_cast at hf ⊢
    linear_combination hf-(4*(p:ZMod N)-8)*hP
  have hh := Nat.le_of_dvd (show 0 < 5*r+C by unfold C;omega) h0
  unfold C at hh
  linarith only [hh,h1,h3,h5,h6,h7,h8,h9]

end SmallRows

namespace SmallRows

lemma k2_four {p r q i t g h : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime) (orr : Odd r)
    (hne : p≠r) (pq : q.Prime) (hq : 7≤q) (h3 : 3∣q-1) (hit : i≤t)
    (h1 : sig (p^4)=q^i*g) (h2 : sig (r^4)=q^t*h) :
    (q^i)^2≤16*r ∨ q^i≤2^32*(g*h)^7 := by
  have hq0 := pq.pos
  have hi : 0 < q^i := pow_pos hq0 _
  have hr4 : r^4 ≤ q^t*h := by
    rw [← h2,sig_pp hr]
    exact Finset.single_le_sum (f:=fun j => r^j) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by decide))
  have hp4 : p^4 ≤ q^i*g := by
    rw [← h1,sig_pp hp]
    exact Finset.single_le_sum (f:=fun j => p^j) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by decide))
  have hg : 0 < g := by
    by_contra! hz
    rw [show g=0 by omega,mul_zero] at hp4
    exact (pow_pos hp.pos 4).not_ge hp4
  have hh : 0 < h := by
    by_contra! hz
    rw [show h=0 by omega,mul_zero] at hr4
    exact (pow_pos hr.pos 4).not_ge hr4
  have hgp : 0 < g*h := Nat.mul_pos hg hh
  have hd : q^i ∣ sig (p^4) := ⟨_,h1⟩
  have hd' : q^t ∣ sig (r^4) := ⟨_,h2⟩
  have hrd := (pow_dvd_pow q hit).trans hd'
  rcases lt_or_gt_of_ne hne with hpr|hrp
  · have hu := common_five hp hr pq hq hpr hd hrd
    by_cases hz : i=0
    · left;rw [hz,pow_zero,one_pow];have := hr.pos;omega
    have hx := fourth_small hp hr op orr pq hq hz hit hd hd'
    have hqg : g^7 ≤ (g*h)^7 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hh) _
    have hc : (256:ℕ)^4=2^32 := by decide
    rcases le_total (i*2) t with hle|hle
    · rw [min_eq_left hle,pow_mul] at hx
      rcases le_or_gt ((q^i)^2) (16*r) with hb|hb
      · exact .inl hb
      right
      have hv : (q^i)^2 ≤ 256*p^7 := by omega
      apply Nat.le_of_mul_le_mul_left _ (pow_pos hi 7)
      have hw := Nat.pow_le_pow_left hv 4
      rw [mul_pow,hc] at hw
      linarith only [hw,Nat.pow_le_pow_left hp4 7,Nat.mul_le_mul_left ((q^i)^7) hqg]
    rw [min_eq_right hle] at hx
    right
    rcases le_or_gt (q^t) (16*r) with ht|ht
    · have hr3 : r^3 ≤ 16*h := by
        apply Nat.le_of_mul_le_mul_left _ hr.pos
        linarith only [hr4,Nat.mul_le_mul_right h ht]
      have hh' := (Nat.le_mul_of_pos_left h hg).trans (Nat.le_self_pow (by decide : 7 ≠ 0) _)
      exact hu.trans ((Nat.pow_le_pow_right hr.pos (by decide : 2 ≤ 3)).trans
        (hr3.trans (Nat.mul_le_mul (by decide) hh')))
    have hv : r^4 ≤ 256*p^7*h := hr4.trans (Nat.mul_le_mul_right h (by omega))
    have hw := Nat.pow_le_pow_left hv 4
    rw [mul_pow,mul_pow,hc] at hw
    have hu' : p^4 ≤ r^2*g := hp4.trans (Nat.mul_le_mul_right _ hu)
    apply hu.trans
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hr.pos 14)
    linarith only [hw,Nat.mul_le_mul_right (h^4) (Nat.pow_le_pow_left hu' 7),
      Nat.mul_le_mul_left (r^14*g^7) (Nat.pow_le_pow_right hh (by decide : 4 ≤ 7))]
  right
  have oq : Odd q := pq.odd_of_ne_two (by omega)
  have hh' := common_cost hr hp pq op hq h3 oq (.inr rfl) hrp hrd h1 le_rfl
  have hqg : q^i ≤ g^2 := by
    apply Nat.le_of_mul_le_mul_left _ hi
    rw [← sq];exact hh'
  exact hqg.trans ((Nat.pow_le_pow_left (Nat.le_mul_of_pos_right g hh) 2).trans
    ((Nat.pow_le_pow_right hgp (by decide : 2 ≤ 7)).trans (Nat.le_mul_of_pos_left _ (by decide))))

end SmallRows

namespace SmallRows

private lemma small_fifth_root {p r q i : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) (pq : q.Prime) (hq : 7 ≤ q)
    (hi : i ≠ 0) (hd : q^i ∣ sig (p^4)) (hd' : q^i ∣ sig (r^4)) :
    q^i ≤ r+4*p^3 := by
  obtain ⟨j,hj,h4,he⟩ := fifth_relation hp hr pq hq hi hd hd'
  have hp3 : 1 ≤ p^3 := pow_pos hp.pos _
  have h2 : p^2 ≤ p^3 := Nat.pow_le_pow_right hp.pos (by decide)
  have h1 : p ≤ p^3 := Nat.le_self_pow (by decide) _
  by_cases hz : j=4
  · subst j
    have he' : q^i ∣ p^4+p^3+p^2+p+1 := by
      convert hd using 1
      rw [sig_pp hp]
      simp [Finset.sum_range_succ]
      ring
    have h0 : r+p^3+p^2+p+1 ≡ 0 [MOD q^i] :=
      ((((he.symm.add_right (p^3)).add_right (p^2)).add_right p).add_right 1).trans
        he'.modEq_zero_nat
    have h := Nat.le_of_dvd (by positivity) (Nat.modEq_zero_iff_dvd.mp h0)
    omega
  have hle : p^j ≤ p^3 := Nat.pow_le_pow_right hp.pos (by omega)
  by_contra! hgt
  change p^j % (q^i) = r % (q^i) at he
  rw [Nat.mod_eq_of_lt (by omega : p^j < q^i),Nat.mod_eq_of_lt (by omega : r < q^i)] at he
  apply hne
  exact (Nat.prime_dvd_prime_iff_eq hp hr).mp (by rw [← he];exact dvd_pow_self _ (by omega))

set_option maxHeartbeats 1600000 in
lemma k2_four_plus {p r q i t g h : ℕ} (hp : p.Prime) (op : Odd p)
    (hr : r.Prime) (orr : Odd r) (hne : p ≠ r) (pq : q.Prime) (hq : 7 ≤ q)
    (_h3 : 3 ∣ q-1) (hit : i ≤ t) (h1 : sig (p^4)=q^i*g) (h2 : sig (r^4)=q^t*h) :
    (q^i)^2 ≤ 16*r ∨ (q^i)^15 ≤ 2^492*q^t*(g^105*h^7) := by
  have hq0 := pq.pos
  have hi0 := pow_pos hq0 i
  have ht0 := pow_pos hq0 t
  have hr4 : r^4 ≤ q^t*h := by
    rw [← h2,sig_pp hr]
    exact Finset.single_le_sum (f:=fun j => r^j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by decide))
  have hp4 : p^4 ≤ q^i*g := by
    rw [← h1,sig_pp hp]
    exact Finset.single_le_sum (f:=fun j => p^j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by decide))
  have hg : 0 < g := by
    by_contra! hz
    rw [show g=0 by omega,mul_zero] at hp4
    exact (pow_pos hp.pos 4).not_ge hp4
  have hh : 0 < h := by
    by_contra! hz
    rw [show h=0 by omega,mul_zero] at hr4
    exact (pow_pos hr.pos 4).not_ge hr4
  have hd : q^i ∣ sig (p^4) := ⟨_,h1⟩
  have hd' : q^t ∣ sig (r^4) := ⟨_,h2⟩
  have big : q^i ≤ 2^32*g^7 → (q^i)^15 ≤ 2^492*q^t*(g^105*h^7) := by
    intro hu
    calc
      _ ≤ (2^32*g^7)^15 := Nat.pow_le_pow_left hu _
      _ = 2^480*g^105 := by rw [show (2:ℕ)^480 = 2^240 * 2^240 by rfl]; ring
      _ ≤ _ := Nat.mul_le_mul
        ((by decide : (2:ℕ)^480 ≤ 2^492).trans (Nat.le_mul_of_pos_right _ ht0))
        (Nat.le_mul_of_pos_right _ (pow_pos hh _))
  by_cases hi : i=0
  · left
    rw [hi,pow_zero,one_pow]
    have := hr.pos
    omega
  rcases le_total ((q^i)^2) (16*r) with hu|hu
  · exact .inl hu
  right
  rcases le_total (i*2) t with hle|hle
  · have hx := fourth_small hp hr op orr pq hq hi hit hd hd'
    rw [min_eq_left hle,pow_mul] at hx
    have hv : (q^i)^2 ≤ 256*p^7 := by omega
    apply big
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hi0 7)
    have hw := Nat.pow_le_pow_left hv 4
    rw [mul_pow,show (256:ℕ)^4=2^32 by decide] at hw
    linarith only [hw,Nat.pow_le_pow_left hp4 7]
  have hsmall := small_fifth_root hp hr hne pq hq hi hd ((pow_dvd_pow q hit).trans hd')
  rcases le_total (q^i) (8*p^3) with hle'|hle'
  · have hv : q^i ≤ 2^12*g^3 := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos hi0 3)
      linarith only [Nat.pow_le_pow_left hle' 4,Nat.pow_le_pow_left hp4 3]
    exact big (hv.trans (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hg (by decide))))
  have hx : q^i ≤ 2*r := by omega
  have hy : q^t ≤ (q^i)^2 := by rw [← pow_mul];exact Nat.pow_le_pow_right hq0 hle
  have hz : (q^i)^2 ≤ 16*h := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hi0 2)
    linarith only [Nat.pow_le_pow_left hx 4,hr4,Nat.mul_le_mul_right h hy]
  calc
    _ = q^i*((q^i)^2)^7 := by ring
    _ ≤ q^t*(16*h)^7 := Nat.mul_le_mul (Nat.pow_le_pow_right hq0 hit) (Nat.pow_le_pow_left hz 7)
    _ = 2^28*q^t*h^7 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide))
      (Nat.le_mul_of_pos_left _ (pow_pos hg _))

end SmallRows

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Supply

def charge (s q p : ℕ) : ℕ :=
  let r := sig (p^s.factorization p)
  r / q^(r.factorization q)

structure Small (s q G : ℕ) : Prop where
  pq : q.Prime
  hq : 7 ≤ q
  h6 : 6 ∣ q-1
  hg : 0 < G
  hgs : G ∣ s
  low : q^3*G < 2^60
  ps : 0 < s
  cop : s.Coprime q
  even : ∀ p ∈ s.primeFactors, s.factorization p=2 ∨ s.factorization p=4
  prod : G=∏ p ∈ s.primeFactors, charge s q p

variable {s q G p m n v t : ℕ} {S : List ℕ}

lemma charge_eq (s q p : ℕ) :
    sig (p^s.factorization p)=q^((sig (p^s.factorization p)).factorization q)*charge s q p :=
  (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm

lemma charge_pos (q : ℕ) (hp : p ∈ s.primeFactors) : 0 < charge s q p := by
  have h := charge_eq s q p
  have h1 := sig_pos (pow_pos (Nat.prime_of_mem_primeFactors hp).pos (s.factorization p))
  exact Nat.pos_of_ne_zero (by intro hu;rw [hu,mul_zero] at h;omega)

def Paid (s q : ℕ) (S : List ℕ) (v : ℕ) : Prop :=
  (∀ p ∈ S, p ∈ s.primeFactors) ∧ v ∣ ∏ p ∈ S.toFinset, charge s q p

lemma start (s q : ℕ) : Paid s q [] 1 := ⟨by simp,one_dvd _⟩

lemma Small.cover (d : Small s q G) (h : Paid s q S v) : v ∣ G := by
  rw [d.prod]
  exact h.2.trans (Finset.prod_dvd_prod_of_subset _ _ _ (by
    intro p hp
    exact h.1 p (List.mem_toFinset.mp hp)))

lemma Small.member (d : Small s q G) (h : Paid s q S v)
    (hp : p.Prime) (hd : p ∣ v) : p ∈ s.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hp,hd.trans ((d.cover h).trans d.hgs),d.ps.ne'⟩

lemma Small.cost (d : Small s q G) (h : Paid s q S v) : q^3*v < 2^60 :=
  (Nat.mul_le_mul_left _ (Nat.le_of_dvd d.hg (d.cover h))).trans_lt d.low

lemma Small.row (d : Small s q G) (hp : p ∈ s.primeFactors) :
    (s.factorization p=2 ∧ ∃ i : ℕ, p^2+p+1=q^i*charge s q p) ∨
    (s.factorization p=4 ∧ ∃ i : ℕ, p^4+p^3+p^2+p+1=q^i*charge s q p) := by
  have h := charge_eq s q p
  have pp := Nat.prime_of_mem_primeFactors hp
  rcases d.even p hp with he|he
  · left
    refine ⟨he,_,Eq.trans ?_ h⟩
    rw [he,sig_pp pp]
    simp [Finset.sum_range_succ]
    ring
  right
  refine ⟨he,_,Eq.trans ?_ h⟩
  rw [he,sig_pp pp]
  simp [Finset.sum_range_succ]
  ring

lemma Paid.step (h : Paid s q S v) (hp : p ∈ s.primeFactors)
    (hs : p ∉ S) (hn : n=q^t*charge s q p) (hm : m ∣ n)
    (hc : m.Coprime q) : Paid s q (p::S) (m*v) := by
  constructor
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|ht
    · exact hp
    exact h.1 _ ht
  rw [List.toFinset_cons,Finset.prod_insert (by simpa using hs)]
  exact mul_dvd_mul ((hc.pow_right t).dvd_of_dvd_mul_left (hn ▸ hm)) h.2

lemma charge_limit (_pq : q.Prime) (hn : n=q^t*m) (h : ¬q^4 ∣ n) : n ∣ q^3*m := by
  have ht : t ≤ 3 := by
    by_contra! ht
    exact h ((pow_dvd_pow q (by omega : 4 ≤ t)).trans ⟨m,hn⟩)
  rw [hn]
  exact mul_dvd_mul (pow_dvd_pow q ht) (dvd_refl _)

lemma Small.high (d : Small s q G) (h : Paid s q S v) (hp : p ∈ s.primeFactors)
    (hs : p ∉ S) (hn : n=q^t*charge s q p) (hb : 2^60 ≤ n*v) (hc : ¬ q^4 ∣ n) :
    False := by
  have hd : Paid s q (p::S) (charge s q p*v) := by
    refine ⟨?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|ht
      · exact hp
      exact h.1 _ ht
    rw [List.toFinset_cons,Finset.prod_insert (by simpa using hs)]
    exact mul_dvd_mul (dvd_refl _) h.2
  have h1 := Nat.le_of_dvd (Nat.mul_pos (pow_pos d.pq.pos 3) (charge_pos q hp))
    (charge_limit d.pq hn hc)
  apply (d.cost hd).not_ge
  rw [← mul_assoc]
  exact hb.trans (Nat.mul_le_mul_right _ h1)


def test (n N : ℕ) : Bool :=
  (List.range (N/128+1)).all fun i =>
    (List.range 128).all fun j => n % ((6*(128*i+j)+7)^4) != 0

lemma Small.no4 (d : Small s q G) (h : Paid s q S v) {N : ℕ} (hn : 0 < n)
    (hb : 2^60 ≤ (6*N+7)^3*v ∨ n < (6*N+7)^4) (ht : test n N = true) :
    ¬q^4 ∣ n := by
  intro hd
  have hq := d.hq
  have hu : q < 6*N+7 := by
    by_contra! hw
    rcases hb with hv|hv
    · exact (d.cost h).not_ge (hv.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw 3)))
    exact hv.not_ge ((Nat.pow_le_pow_left hw 4).trans (Nat.le_of_dvd hn hd))
  obtain ⟨k,hk⟩ := d.h6
  have h1 := List.all_eq_true.mp ht ((k-1)/128) (List.mem_range.mpr (by omega))
  have hh := List.all_eq_true.mp h1 ((k-1) % 128) (List.mem_range.mpr (by omega))
  rw [show 6*(128*((k-1)/128)+(k-1) % 128)+7=q by omega,Nat.mod_eq_zero_of_dvd hd] at hh
  simp at hh

lemma Small.skip (d : Small s q G) (h : ¬(7 ≤ p ∧ 6 ∣ p-1 ∧ p < 2^20)) : q ≠ p := by
  intro hq
  subst p
  refine h ⟨d.hq,d.h6,?_⟩
  by_contra! hh
  exact d.low.not_ge ((show 2^60 ≤ q^3 from (Nat.pow_le_pow_left hh 3)).trans
    (Nat.le_mul_of_pos_right _ d.hg))

lemma Small.apart (d : Small s q G) (hp : p.Prime) (h : q ≠ p) : p.Coprime q :=
  (Nat.coprime_primes hp d.pq).mpr h.symm

lemma cop (ha : n.Coprime q) (hb : m.Coprime q) : (n*m).Coprime q :=
  Nat.coprime_mul_iff_left.mpr ⟨ha,hb⟩

lemma Small.fail (d : Small s q G) (h : Paid s q S v) (hx : n ≤ q)
    (hb : 2^60 ≤ n^3*v) : False :=
  (d.cost h).not_ge (hb.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx _)))

lemma Small.excess (d : Small s q G) (h : Paid s q S v)
    (hp : p ∈ s.primeFactors) (he : s.factorization p=t) (hd : p^(t+1) ∣ v) : False := by
  have hh := (Nat.factorization_le_iff_dvd (pow_ne_zero (t+1)
    (Nat.prime_of_mem_primeFactors hp).ne_zero) d.ps.ne').mpr (hd.trans ((d.cover h).trans d.hgs))
  have ht := Finsupp.le_def.mp hh p
  rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors hp),Finsupp.single_eq_same,he] at ht
  omega

lemma Small.avoid (d : Small s q G) (hp : p ∈ s.primeFactors) (he : q=p) : False := by
  exact (d.pq.coprime_iff_not_dvd.mp d.cop.symm) (he.symm ▸ Nat.dvd_of_mem_primeFactors hp)


def Special (q : ℕ) : Prop := q=13 ∨ q=61 ∨ q=97

instance (q : ℕ) : Decidable (Special q) := by unfold Special; infer_instance

def lone (q : ℕ) : ℕ :=
  if q=31 then 5 else if q=307 ∨ q=88741 then 17 else if q=292561 then 23 else
    if q=732541 then 29 else 41

def Cycle (s q : ℕ) : Prop :=
  (q=19 ∨ q=127) ∧ s.factorization 3=4 ∧ s.factorization 7=2 ∧
    s.factorization 11=2 ∧ (q=19 ∨ s.factorization 19=2)

def Allowed (s q p : ℕ) : Prop :=
  (q=13 ∧ p=3 ∧ s.factorization p=2) ∨
  ((q=61 ∨ q=97) ∧ (p=3 ∨ p=13 ∨ p=61) ∧ s.factorization p=2) ∨
  ((31 ≤ q ∧ ¬Special q) ∧ p=lone q ∧ 5 ≤ p) ∨ Cycle s q

end Supply

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Empty

variable {b D k K L M N R : ℕ}

set_option maxHeartbeats 850000 in
private lemma row_first (b k : ℕ) :
    ((row b : ℕ) : ZMod (b^2))^k = 1+(k : ZMod (b^2))*b := by
  have hb : (b : ZMod (b^2))^2=0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ ((row b : ℕ) : ZMod (b^2)),ih]
    unfold row
    push_cast
    linear_combination (1+(k:ZMod (b^2))*b+k)*hb

lemma row_reduce (hB : row b=R*M) (hd : b^2 ∣ K*R^k+L) :
    b^2 ∣ K*(1+k*b)+L*M^k := by
  have h := dvd_mul_of_dvd_left hd (M^k)
  rw [add_mul,mul_assoc K,← mul_pow,← hB] at h
  apply (ZMod.natCast_eq_zero_iff _ (b^2)).mp
  have h1 := (ZMod.natCast_eq_zero_iff _ (b^2)).mpr h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one] at h1 ⊢
  have he := row_first b k
  unfold row at he
  push_cast at he
  rw [he] at h1
  exact h1

set_option maxHeartbeats 1200000 in
lemma row_digit_norm (hk : 0 < k) (hK : 0 < K) (hD : D ∣ row b) (hl : D ∣ L)
    (he : b^2*N=K*(1+k*b)+L) : D ≤ (N+k*K)^2 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hb := (ZMod.natCast_eq_zero_iff _ D).mpr hD
  have h1 := congrArg (fun x : ℕ => (x : ZMod D)) he
  have h2 := (ZMod.natCast_eq_zero_iff _ D).mpr hl
  unfold row at hb
  push_cast at hb h1
  rw [h2] at h1
  simp at h1
  have h3 : ((N:ZMod D)+K+t*K)*b+(N+K)=0 := by
    linear_combination (N:ZMod D)*hb - h1
  have hd : D ∣ (N+K)^2+(N+K)*(t*K)+(t*K)^2 := by
    apply (ZMod.natCast_eq_zero_iff _ D).mp
    push_cast
    linear_combination ((N:ZMod D)+K+t*K)^2*hb -
      (((N:ZMod D)+K+t*K)*b+t*K)*h3
  refine (Nat.le_of_dvd (by positivity) hd).trans ?_
  change (N+K)^2+(N+K)*(t*K)+(t*K)^2 ≤ (N+(t+1)*K)^2
  nlinarith only [Nat.zero_le (t*N*K),Nat.zero_le (t*K^2)]

set_option maxHeartbeats 1000000 in
lemma power_norm_aux (hb : 3 ≤ b) (hk : 0 < k) (hK : 0 < K)
    (hD : D ∣ row b) (hl : D ∣ L) (hd : b^2 ∣ K*(1+k*b)+L) :
    D ≤ (3*k*K)^2 ∨ D*b^4 ≤ 4*L^2 := by
  obtain ⟨N,hn⟩ := hd
  have h := row_digit_norm hk hK hD hl hn.symm
  have h1 : 2*K*(1+k*b) ≤ b^2*k*K := by
    have h2 : 2*(1+b) ≤ b^2 := by nlinarith only [hb]
    linarith only [Nat.mul_le_mul_right (k*K) h2, Nat.mul_le_mul_right K (show 1 ≤ k by omega)]
  rcases le_total (2*L) (3*b^2*k*K) with h2|h2
  · left
    have h3 : N+k*K ≤ 3*k*K := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos (show 0 < b by omega) 2)
      linarith only [hn,h1,h2]
    exact h.trans (Nat.pow_le_pow_left h3 _)
  right
  have h3 : b^2*(N+k*K) ≤ 2*L := by linarith only [hn,h1,h2]
  calc
    _ ≤ (N+k*K)^2*b^4 := Nat.mul_le_mul_right _ h
    _ = (b^2*(N+k*K))^2 := by ring
    _ ≤ (2*L)^2 := Nat.pow_le_pow_left h3 _
    _ = _ := by ring

lemma power_norm (hb : 3 ≤ b) (hk : 0 < k) (hK : 0 < K)
    (hB : row b=R*M) (hd : b^2 ∣ K*R^k+L) :
    M ≤ (3*k*K)^2 ∨ M*b^4 ≤ 4*(L*M^k)^2 := by
  have hm : M ∣ row b := by rw [hB];exact dvd_mul_left _ _
  exact power_norm_aux hb hk hK hm
    (dvd_mul_of_dvd_right (dvd_pow_self M hk.ne') L) (row_reduce hB hd)

lemma power_norm_rev (hb : 3 ≤ b) (hk : 0 < k) (hB : row b=R*M)
    (hKR : K ∣ R) (hd : b^2 ∣ R^k+K*L) :
    K*M ≤ (3*k)^2 ∨ K*M*b^4 ≤ 4*(K*L*M^k)^2 := by
  have hm : K*M ∣ row b := by rw [hB];exact mul_dvd_mul hKR (dvd_refl _)
  have hl : K*M ∣ K*L*M^k := mul_dvd_mul (dvd_mul_right K L) (dvd_pow_self M hk.ne')
  have hd' : b^2 ∣ 1*R^k+K*L := by rwa [one_mul]
  simpa only [mul_one] using
    power_norm_aux hb hk (by decide : 0 < 1) hm hl (row_reduce hB hd')

end Empty

end RedBOneOutsideHighValuationAux
