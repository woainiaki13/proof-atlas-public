import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELGrid3
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELJoin
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreVLast
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Pair

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace SmallRows

private lemma fourth_strong {p T M L : ℕ} (hp : 3 ≤ p) (ht : T < p^4)
    (hn : ¬ M ∣ T) (hL : L = p^4+p^3+p^2+p+1)
    (hd : p^4 ∣ T*L^1+M) : p^3 ≤ M := by
  have h : T+M ≡ 1*p*M [MOD p^4] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have h1 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [hL] at h1
    push_cast at h1 ⊢
    have h0 : (p:ZMod (p^4))^4=0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
    linear_combination (1-(p:ZMod (p^4)))*h1+T*(p:ZMod (p^4))*h0
  have h2 := first_digit hp ht (by decide) hn h
  have h3 : p^3 ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p by omega)
    linarith only [h2]
  exact h3

lemma largest_four {p X W g j i w : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (pp : p.Prime) (hp : 3 ≤ p) (hX : X=q^i) (hW : W=q^w)
    (hxw : X ≤ W) (hbig : W < X^2) (hL : sig (p^4)=X*g)
    (hj : 5 ≤ j) (hjq : ¬ q ∣ j) (hd : p^4 ∣ W+j) :
    X^3 ≤ 8*j^4*g := by
  have hp0 := pp.pos
  have hq0 := pq.pos
  have hg : 0 < g := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hL;exact (sig_pos (pow_pos hp0 _)).ne' hL)
  have h1 : i ≤ w := (Nat.pow_le_pow_iff_right pq.one_lt).mp (by rwa [← hX,← hW])
  have h2 : w < i*2 := (Nat.pow_lt_pow_iff_right pq.one_lt).mp
    (by rw [pow_mul,← hX,← hW];exact hbig)
  let T := q^(w-i)
  let M := j*g
  let L := sig (p^4)
  have hX' : q*T ≤ X := by
    rw [hX]
    unfold T
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hq0 (by omega)
  have hL' : L=X*g := hL
  have htW : T*X=W := by
    unfold T
    rw [hX,hW,← pow_add,Nat.sub_add_cancel h1]
  have ht : 0 < T := pow_pos hq0 _
  have hu : L ≤ 2*p^4 := by
    apply Nat.le_of_mul_le_mul_left _ hp0
    exact (sig_pp_bounds pp hp (by decide : 0 < 4)).2.trans (by
      linarith only [Nat.mul_le_mul_right (p^4) (show p+2 ≤ 2*p by omega)])
  have htp : T < p^4 := by
    linarith only [hu,hL',Nat.le_mul_of_pos_right X hg,hX',Nat.mul_le_mul_right T hq,ht]
  have hnd : ¬ M ∣ T := by
    intro h
    have hjt := (dvd_mul_right j g).trans h
    have cp := (pq.coprime_iff_not_dvd.mpr hjq).symm.pow_right (w-i)
    have := Nat.eq_one_of_dvd_one (cp.dvd_of_dvd_mul_left (by rw [mul_one];exact hjt))
    omega
  have hdm : p^4 ∣ T*L^1+M := by
    rw [pow_one,hL',← mul_assoc,htW]
    unfold M
    rw [← add_mul]
    exact dvd_mul_of_dvd_left hd _
  have hL4 : L = p^4+p^3+p^2+p+1 := by
    unfold L;rw [sig_pp pp];simp [Finset.sum_range_succ];ring
  have h3 := fourth_strong hp htp hnd hL4 hdm
  unfold M at h3
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hg 3)
  have hx2 := hL'.symm.le.trans hu
  linarith only [Nat.pow_le_pow_left hx2 3,Nat.pow_le_pow_left h3 4]

end SmallRows

open SmallRows

set_option maxHeartbeats 2200000 in
lemma Data.cofactor_split (d : Data a b c q e s) (hq : 7 ≤ q) (h3 : 3 ∣ q-1)
    {j G : ℕ} (hj : 5 ≤ j) (hjq : ¬q ∣ j) (hG : sig s = tailQ q s*G)
    (hd : s ∣ G*(weight q s+j)) : 
    ∃ X F Y g h z : ℕ, 0<X ∧ 0<F ∧ 0<Y ∧ 0<g ∧ 0<h ∧ 0<z ∧ g*h*z ≤ G ∧
      weight q s ≤ q*F*X^2*Y^2*G^2 ∧
      (X=1 ∨ ∃ p i : ℕ, p.Prime ∧ Odd p ∧ p<a ∧ X=q^i ∧ sig (p^2)=X*g) ∧
      (Y=1 ∨ ∃ p r i t : ℕ, p.Prime ∧ Odd p ∧ r.Prime ∧ Odd r ∧ p≠r ∧ i≤t ∧
        Y=q^i ∧ F=q^t ∧ sig (p^4)=Y*z ∧ sig (r^4)=F*h) ∧
      (F=1 ∨ ∃ r t : ℕ, r.Prime ∧ F=q^t ∧ sig (r^4)=F*h) ∧
      (F^2≤weight q s ∨ F^3≤8*j^4*h ∨ F≤2*G^4) ∧
      (F^2≤weight q s ∨ F≤2*G^4 ∨ ∃ p t : ℕ, p.Prime ∧ Odd p ∧ p<a ∧ F=q^t ∧
        sig (p^4)=F*h ∧ p^4 ∣ weight q s+j) := by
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
  have hG0 : 0 < G := hgp.symm ▸ Finset.prod_pos hg0
  have hw := d.weight_pos
  have hwq : weight q s = q^((sig s).factorization q+1) := by rw [pow_succ']
  let F := fun p : ℕ => s.factorization p=2
  let I := D.filter F
  let J := D.filter (fun p => ¬ F p)
  have hi : I ⊆ D := Finset.filter_subset _ _
  have hJ : J ⊆ D := Finset.filter_subset _ _
  have hJ4 : ∀ p ∈ J, s.factorization p=4 := fun p hp =>
    (d.tail_even (hJ hp)).resolve_left (Finset.mem_filter.mp hp).2
  have hrow : ∀ (K : Finset ℕ) (k : ℕ), K ⊆ D → (k=2 ∨ k=4) →
      (∀ p ∈ K, s.factorization p=k) →
      ∃ X u : ℕ, 0<X ∧ 0<u ∧ u ≤ ∏ p ∈ K, g p ∧
        (∏ p ∈ K, q^(t p)) ≤ X^2*(∏ p ∈ K, g p)^2 ∧
        (X=1 ∨ ∃ p ∈ K, X=q^(t p) ∧ sig (p^k)=X*u) := by
    intro K k hK hk he
    obtain ⟨X,hX,hb⟩ := row_product d.pq d.oq hq h3 hk t g K (by
      intro p hp
      refine ⟨Nat.prime_of_mem_primeFactors (hK hp),
        d.odd_s.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hK hp)),?_⟩
      rw [← he p hp]
      exact hg p)
    rcases hX with rfl|⟨p,hp,rfl⟩
    · exact ⟨1,1,by decide,by decide,Finset.prod_pos (fun p hp => hg0 p (hK hp)),hb,.inl rfl⟩
    exact ⟨_,g p,pow_pos d.pq.pos _,hg0 p (hK hp),
      Finset.single_le_prod (f:=g) (fun p hp => hg0 p (hK hp)) hp,hb,
      .inr ⟨p,hp,rfl,by rw [← he p hp];exact hg p⟩⟩
  obtain ⟨X,u,hx,hu,hu',hxb,hxc⟩ := hrow I 2 hi (.inl rfl) (fun _ hp => (Finset.mem_filter.mp hp).2)
  have hx' : X=1 ∨ ∃ p i : ℕ, p.Prime ∧ Odd p ∧ p<a ∧ X=q^i ∧ sig (p^2)=X*u := by
    rcases hxc with h|⟨p,hp,h1,h2⟩
    · exact .inl h
    exact .inr ⟨p,t p,Nat.prime_of_mem_primeFactors (hi hp),
      d.odd_s.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hi hp)),(d.small p (hi hp)).1,h1,h2⟩
  have hG' : G = (∏ p ∈ I, g p)*(∏ p ∈ J, g p) := hgp.trans
    (Finset.prod_filter_mul_prod_filter_not D F g).symm
  have hw' : weight q s=q*(∏ p ∈ I, q^(t p))*(∏ p ∈ J, q^(t p)) := by
    unfold weight
    rw [ht,← Finset.prod_filter_mul_prod_filter_not D F,mul_assoc]
  rcases J.eq_empty_or_nonempty with h0|h0
  · rw [h0,Finset.prod_empty,mul_one] at hG' hw'
    refine ⟨X,1,1,u,1,1,hx,by decide,by decide,hu,by decide,by decide,?_,?_,hx',.inl rfl,.inl rfl,
      .inl (by simpa only [one_pow] using (show 1 ≤ weight q s from hw)),.inl (by simpa only [one_pow] using (show 1 ≤ weight q s from hw))⟩
    · rw [mul_one,mul_one,hG'];exact hu'
    rw [hw',hG']
    exact (Nat.mul_le_mul_left q hxb).trans_eq (by ring)
  obtain ⟨r,hr,hmax⟩ := Finset.exists_max_image J t h0
  let K := J.erase r
  have hk : K ⊆ J := Finset.erase_subset _ _
  obtain ⟨Y,z,hy,hz,hz',hyb,hyc⟩ := hrow K 4 (hk.trans hJ) (.inr rfl) (fun p hp => hJ4 p (hk hp))
  have hr' := hJ hr
  have pr := Nat.prime_of_mem_primeFactors hr'
  have hor := d.odd_s.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr')
  have hr3 : 3 ≤ r := by have := pr.two_le;obtain ⟨l,hl⟩ := hor;omega
  have hr4 : sig (r^4)=q^(t r)*g r := by rw [← hJ4 r hr];exact hg r
  have hkG : G=(∏ p ∈ I, g p)*(g r*(∏ p ∈ K, g p)) := by
    unfold K;rw [Finset.mul_prod_erase _ _ hr,hG']
  refine ⟨X,q^(t r),Y,u,g r,z,hx,pow_pos d.pq.pos _,hy,hu,hg0 r hr',hz,?_,?_,hx',?_,.inr ⟨r,t r,pr,rfl,hr4⟩,?_⟩
  · rw [hkG, mul_assoc]
    exact Nat.mul_le_mul hu' (Nat.mul_le_mul_left _ hz')
  · have hkq : (∏ p ∈ J, q^(t p))=q^(t r)*(∏ p ∈ K, q^(t p)) :=
      (Finset.mul_prod_erase _ _ hr).symm
    rw [hw',hkq,hkG]
    have hh := Nat.mul_le_mul (Nat.mul_le_mul_left q hxb) (Nat.mul_le_mul_left (q^(t r)) hyb)
    exact hh.trans ((Nat.le_mul_of_pos_right _ (pow_pos (hg0 r hr') 2)).trans_eq (by ring))
  · rcases hyc with h|⟨p,hp,h1,h2⟩
    · exact .inl h
    exact .inr ⟨p,r,t p,t r,Nat.prime_of_mem_primeFactors (hJ (hk hp)),
      d.odd_s.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hJ (hk hp))),pr,hor,
      (Finset.mem_erase.mp hp).1,hmax p (hk hp),h1,rfl,h2,hr4⟩
  rcases le_or_gt ((q^(t r))^2) (weight q s) with h|h
  · exact ⟨.inl h,.inl h⟩
  by_cases hrg : r ∣ G
  · suffices hu : q^(t r) ≤ 2*G^4 from ⟨.inr (.inr hu),.inr (.inl hu)⟩
    have h4 : sig (r^4) ≤ 2*r^4 := by
      apply Nat.le_of_mul_le_mul_left _ pr.pos
      exact (sig_pp_bounds pr hr3 (by decide : 0 < 4)).2.trans (by
        linarith only [Nat.mul_le_mul_right (r^4) (show r+2 ≤ 2*r by omega)])
    apply le_trans (Nat.le_mul_of_pos_right _ (hg0 r hr'))
    rw [← hr4]
    exact h4.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_dvd hG0 hrg) 4))
  have hXW : q^(t r) ≤ weight q s := by
    unfold weight
    apply le_trans _ (Nat.le_mul_of_pos_left _ d.pq.pos)
    rw [ht]
    exact Finset.single_le_prod (f:=fun p => q^(t p)) (fun _ _ => pow_pos d.pq.pos _) hr'
  have h4 : r^4 ∣ weight q s+j := by
    apply ((pr.coprime_iff_not_dvd.mpr hrg).pow_left 4).dvd_of_dvd_mul_left
    rw [← hJ4 r hr]
    exact (Nat.ordProj_dvd s r).trans hd
  exact ⟨.inr (.inl (largest_four d.pq hq pr hr3 rfl hwq hXW h hr4 hj hjq h4)),
    .inr (.inr ⟨r,t r,pr,hor,(d.small r hr').1,rfl,hr4,h4⟩)⟩

namespace SmallRows

lemma v_parts {p F h W j T : ℕ} (hp : p.Prime)
    (hW : 0 < W) (hr : sig (p^4) = F*h) (ht : W = F*T) (hd : p^4 ∣ W+j) :
    ∃ v : ℕ, 0 < v ∧ T+v = h*((W+j)/p^4) ∧
      p^4*v = T*(p^3+p^2+p+1)+h*j ∧
      p^4*v ≤ 2*T*p^3+h*j ∧ F*h ≤ 2*p^4 := by
  have ht0 : 0 < T := Nat.pos_of_ne_zero (by intro hz; rw [ht,hz,mul_zero] at hW; omega)
  have hh : p^4+p^3+p^2+p+1 = F*h := by
    rw [← hr,sig_pp hp]
    simp [Finset.sum_range_succ]
    ring
  have hc : h*(W+j) = p^4*T+(T*(p^3+p^2+p+1)+h*j) := by
    rw [ht]
    linarith only [congrArg (fun x => x*T) hh]
  have hd' := dvd_mul_of_dvd_right hd h
  rw [hc] at hd'
  obtain ⟨v,hv⟩ := (Nat.dvd_add_right (dvd_mul_right (p^4) T)).mp hd'
  have hpos : 0 < T*(p^3+p^2+p+1)+h*j := by positivity
  have hp2 := hp.two_le
  have hu : p^3+p^2+p+1 ≤ 2*p^3 := by
    linarith only [hp2,Nat.mul_le_mul_left p hp2,Nat.mul_le_mul_left (p^2) hp2]
  refine ⟨v,Nat.pos_of_ne_zero (by intro h0; rw [h0,mul_zero] at hv; omega),?_,hv.symm,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 4)
    rw [mul_left_comm (p^4) h,Nat.mul_div_cancel' hd,hc,hv,mul_add (p^4)]
  · linarith only [hv,Nat.mul_le_mul_left T hu]
  · linarith only [hh,hu,Nat.mul_le_mul_left (p^3) hp2]

lemma v_bound {p F h W j T : ℕ} (hp : p.Prime) (_hF : 0 < F) (hh : 0 < h)
    (hW : 0 < W) (hr : sig (p^4) = F*h) (ht : W = F*T) (hd : p^4 ∣ W+j) :
    F^5 ≤ 2^12*W^4 ∨ F ≤ 4*j := by
  obtain ⟨v,hv,_,_,hs,hF4⟩ := v_parts hp hW hr ht hd
  have h0 := Nat.le_mul_of_pos_right (p^4) hv
  rcases le_or_gt (p^4) (2*h*j) with hr'|hr'
  · right
    apply Nat.le_of_mul_le_mul_right _ hh
    linarith only [hF4,hr']
  left
  have hp' : p ≤ 4*T := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos 3)
    linarith only [hs,h0,hr']
  rw [ht]
  linarith only [Nat.mul_le_mul_right (F^4)
    ((Nat.le_mul_of_pos_right F hh).trans (hF4.trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hp' 4)))),
    Nat.zero_le (F^4*T^4)]

end SmallRows

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace ELong
namespace Grid

set_option maxRecDepth 4096 in
set_option maxHeartbeats 69750000 in
lemma Cell11.close {y : Point} (d : Cell11 y) : False := by
  rcases d.ulin9 with llin9|llin9|llin9
  · rcases d.udiscB3 with ldiscB3|ldiscB3
    · rcases d.udisc with ldisc|ldisc
      · rcases d.ugap_x with lgap_x|lgap_x
        · exact reject ⟨0,0,0,0,0,0,-1344,0,0,0,0,0,0,0,0,-17101⟩ d.nn
            (plus (plus (plus (plus (times 312 d.h5) (times 276 d.h8)) (times 768 d.h10)) (plus (times 432 d.h12) (times 60 d.z0))) (plus (plus (plus (times 359 d.z4) (times 192 d.hbad)) (times 96 ldiscB3)) (plus (times 216 ldisc) (times 240 lgap_x)))) (by decide) rfl
        · rcases d.udiscOdd with ldiscOdd|ldiscOdd|ldiscOdd
          · rcases d.uDn with lDn|lDn|lDn|lDn|lDn|lDn
            · exact reject ⟨0,0,0,0,0,0,-2016,0,0,0,0,0,0,0,0,-24967⟩ d.nn
                (plus (plus (plus (plus (times 420 d.h8) (times 978 d.h10)) (times 612 d.h12)) (plus (times 539 d.z4) (times 288 d.hbad))) (plus (plus (plus (times 216 ldiscB3) (times 306 ldisc)) (times 588 lgap_x)) (plus (times 30 ldiscOdd) (times 120 lDn)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-12,-6,-28,0,0,0,0,0,-2,0,0,-365⟩ d.nn
                (plus (plus (plus (times 8 d.h10) (times 2 d.h12)) (plus (times 4 d.h14) (times 2 d.z2))) (plus (plus (times 7 d.z4) (times 4 d.hbad)) (plus (times 4 lgap_x) (times 10 lDn)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-2016,0,0,0,0,0,0,0,0,-22697⟩ d.nn
                (plus (plus (plus (plus (times 300 d.h8) (times 978 d.h10)) (times 612 d.h12)) (plus (times 529 d.z4) (times 288 d.hbad))) (plus (plus (plus (times 216 ldiscB3) (times 306 ldisc)) (times 348 lgap_x)) (plus (times 30 ldiscOdd) (times 120 lDn)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-336,0,0,0,0,0,0,0,0,-4329⟩ d.nn
                (plus (plus (plus (plus (times 108 d.h8) (times 158 d.h10)) (times 92 d.h12)) (plus (times 12 d.z3) (times 93 d.z4))) (plus (plus (plus (times 48 d.hbad) (times 16 ldiscB3)) (times 46 ldisc)) (plus (times 10 ldiscOdd) (times 20 lDn)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-42,0,0,0,0,0,0,0,0,-438⟩ d.nn
                (plus (plus (plus (plus (times 6 d.h8) (times 21 d.h10)) (times 14 d.h12)) (plus (times 9 d.z3) (times 11 d.z4))) (plus (plus (times 6 d.hbad) (times 2 ldiscB3)) (plus (times 7 ldisc) (times 5 lDn)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,0,0,0,-1777⟩ d.nn
                (plus (plus (plus (plus (times 24 d.h8) (times 79 d.h10)) (times 46 d.h12)) (plus (times 6 d.z3) (times 44 d.z4))) (plus (plus (plus (times 24 d.hbad) (times 8 ldiscB3)) (times 23 ldisc)) (plus (times 5 ldiscOdd) (times 20 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-8,0,-168,0,0,0,0,0,0,0,0,-2381⟩ d.nn
              (plus (plus (plus (times 60 d.h8) (times 84 d.h10)) (plus (times 56 d.h12) (times 47 d.z4))) (plus (plus (times 24 d.hbad) (times 24 lgap_x)) (times 28 ldiscOdd))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-46224,0,0,0,0,0,0,0,0,-1571615⟩ d.nn
              (plus (plus (plus (plus (times 99084 d.h8) (times 25128 d.h12)) (times 88848 d.h14)) (plus (plus (times 42180 d.z1) (times 73393 d.z4)) (times 48 d.z5))) (plus (plus (plus (times 37872 d.hbad) (times 7752 llin9)) (times 50256 ldiscB3)) (plus (plus (times 12564 ldisc) (times 36432 lgap_x)) (times 88848 ldiscOdd)))) (by decide) rfl
      · rcases d.ugap_x with lgap_x|lgap_x
        · exact reject ⟨0,0,0,0,-108,0,-420,0,0,0,0,0,0,0,0,-4399⟩ d.nn
            (plus (plus (plus (plus (times 132 d.h5) (times 72 d.h10)) (times 20 d.h12)) (plus (times 112 d.h14) (times 20 d.z2))) (plus (plus (plus (times 105 d.z4) (times 60 d.hbad)) (times 40 ldiscB3)) (plus (times 92 ldisc) (times 144 lgap_x)))) (by decide) rfl
        · rcases d.uDn with lDn|lDn|lDn|lDn|lDn|lDn
          · exact reject ⟨0,0,0,0,0,0,-840,0,0,0,0,0,0,0,0,-8201⟩ d.nn
              (plus (plus (plus (plus (times 60 d.h8) (times 48 d.h10)) (times 92 d.h12)) (plus (plus (times 232 d.h14) (times 92 d.z2)) (times 215 d.z4))) (plus (plus (plus (times 120 d.hbad) (times 184 ldiscB3)) (times 140 ldisc)) (plus (times 360 lgap_x) (times 96 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-12,-6,-28,0,0,0,0,0,-2,0,0,-365⟩ d.nn
              (plus (plus (plus (times 8 d.h10) (times 2 d.h12)) (plus (times 4 d.h14) (times 2 d.z2))) (plus (plus (times 7 d.z4) (times 4 d.hbad)) (plus (times 4 lgap_x) (times 10 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-634908,0,0,0,0,0,0,0,0,-5445103⟩ d.nn
              (plus (plus (plus (plus (times 56820 d.h10) (times 105200 d.h12)) (times 267220 d.h14)) (plus (plus (times 105200 d.z2) (times 239097 d.z4)) (times 72 d.z5))) (plus (plus (plus (times 137604 d.hbad) (times 11628 llin9)) (times 210400 ldiscB3)) (plus (plus (times 162020 ldisc) (times 185532 lgap_x)) (times 100176 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-18,0,-84,0,0,0,0,0,0,0,0,-759⟩ d.nn
              (plus (plus (plus (times 14 d.h10) (times 14 d.h14)) (plus (times 30 d.z3) (times 21 d.z4))) (plus (plus (times 12 d.hbad) (times 14 ldisc)) (times 14 lDn))) (by decide) rfl
          · rcases d.uDbHi with lDbHi|lDbHi|lDbHi|lDbHi|lDbHi|lDbHi
            · exact reject ⟨0,0,0,0,-56,0,-168,0,0,0,0,0,0,0,0,-1461⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h8) (times 16 d.h10)) (times 12 d.h12)) (plus (times 40 d.h14) (times 12 d.z2))) (plus (plus (plus (times 43 d.z4) (times 24 d.hbad)) (times 28 ldisc)) (plus (times 24 lDn) (times 32 lDbHi)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-12,-6,-28,0,0,0,0,0,-2,0,0,-365⟩ d.nn
                (plus (plus (plus (times 8 d.h10) (times 2 d.h12)) (plus (times 4 d.h14) (times 2 d.z2))) (plus (plus (times 7 d.z4) (times 4 d.hbad)) (plus (times 4 lgap_x) (times 10 lDbHi)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-84,0,0,0,0,0,0,0,0,-571⟩ d.nn
                (plus (plus (plus (plus (times 6 d.h10) (times 8 d.h12)) (times 22 d.h14)) (plus (times 8 d.z2) (times 21 d.z4))) (plus (plus (plus (times 12 d.hbad) (times 10 ldiscB3)) (times 14 ldisc)) (plus (times 6 lDn) (times 12 lDbHi)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-336,0,0,0,0,0,0,0,0,-2427⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h8) (times 12 d.h10)) (times 44 d.h12)) (plus (plus (times 100 d.h14) (times 44 d.z2)) (times 85 d.z4))) (plus (plus (plus (times 48 d.hbad) (times 52 ldiscB3)) (times 56 ldisc)) (plus (times 36 lDn) (times 24 lDbHi)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-108,0,-504,0,0,0,0,0,0,0,0,-5135⟩ d.nn
                (plus (plus (plus (times 84 d.h8) (times 84 d.h10)) (plus (times 84 d.h14) (times 96 d.z3))) (plus (plus (times 133 d.z4) (times 72 d.hbad)) (plus (times 84 ldisc) (times 84 lDbHi)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-47492,0,0,0,0,0,0,0,0,-240281⟩ d.nn
                (plus (plus (plus (plus (times 748 d.h10) (times 13412 d.h12)) (times 27572 d.h14)) (plus (plus (times 13412 d.z2) (times 30724 d.z3)) (times 20803 d.z4))) (plus (plus (plus (times 8 d.z5) (times 11996 d.hbad)) (times 1292 llin9)) (plus (plus (times 5584 ldiscB3) (times 14160 ldisc)) (times 21240 lDbHi)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-47492,0,0,0,0,0,0,0,0,-374801⟩ d.nn
              (plus (plus (plus (plus (times 7828 d.h10) (times 6332 d.h12)) (times 20492 d.h14)) (plus (plus (times 6332 d.z2) (times 9484 d.z3)) (times 20803 d.z4))) (plus (plus (plus (times 8 d.z5) (times 11996 d.hbad)) (times 1292 llin9)) (plus (plus (times 12664 ldiscB3) (times 14160 ldisc)) (times 14160 lDn)))) (by decide) rfl
    · rcases d.udisc with ldisc|ldisc
      · rcases d.udiscOdd with ldiscOdd|ldiscOdd|ldiscOdd
        · rcases d.ugap_x with lgap_x|lgap_x
          · exact reject ⟨0,0,0,0,0,0,-840,0,0,0,0,0,0,0,0,-10495⟩ d.nn
              (plus (plus (plus (plus (times 192 d.h5) (times 180 d.h8)) (times 452 d.h10)) (plus (times 216 d.h12) (times 225 d.z4))) (plus (plus (plus (times 120 d.hbad) (times 28 ldiscB3)) (times 108 ldisc)) (plus (times 64 ldiscOdd) (times 144 lgap_x)))) (by decide) rfl
          · rcases d.uDn with lDn|lDn|lDn|lDn|lDn|lDn
            · exact reject ⟨0,0,0,0,0,0,-504,0,0,0,0,0,0,0,0,-5485⟩ d.nn
                (plus (plus (plus (plus (times 60 d.h8) (times 204 d.h10)) (times 72 d.h12)) (plus (times 131 d.z4) (times 72 d.hbad))) (plus (plus (plus (times 36 ldiscB3) (times 36 ldisc)) (times 48 ldiscOdd)) (plus (times 192 lgap_x) (times 48 lDn)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-12,-7,-28,0,0,0,0,0,-2,0,0,-355⟩ d.nn
                (plus (plus (plus (times 10 d.h10) (times 2 d.h14)) (plus (times 7 d.z4) (times 4 d.hbad))) (plus (plus ldiscB3 (times 4 lgap_x)) (times 10 lDn))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-504,0,0,0,0,0,0,0,0,-4577⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h8) (times 204 d.h10)) (times 72 d.h12)) (plus (times 127 d.z4) (times 72 d.hbad))) (plus (plus (plus (times 36 ldiscB3) (times 36 ldisc)) (times 48 ldiscOdd)) (plus (times 96 lgap_x) (times 48 lDn)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-84,0,0,0,0,0,0,0,0,-1032⟩ d.nn
                (plus (plus (plus (plus (times 24 d.h8) (times 37 d.h10)) (times 18 d.h12)) (plus (times 6 d.z3) (times 23 d.z4))) (plus (plus (plus (times 12 d.hbad) (times 2 ldiscB3)) (times 9 ldisc)) (plus (times 5 ldiscOdd) (times 6 lDn)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,0,0,0,-1569⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h8) (times 80 d.h10)) (times 48 d.h12)) (plus (times 48 d.z3) (times 43 d.z4))) (plus (plus (plus (times 24 d.hbad) (times 4 ldiscB3)) (times 24 ldisc)) (plus (times 4 ldiscOdd) (times 24 lDn)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,0,0,0,-1599⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h8) (times 74 d.h10)) (times 36 d.h12)) (plus (times 12 d.z3) (times 43 d.z4))) (plus (plus (plus (times 24 d.hbad) (times 4 ldiscB3)) (times 18 ldisc)) (plus (times 10 ldiscOdd) (times 24 lDn)))) (by decide) rfl
        · rcases d.ugap_x with lgap_x|lgap_x
          · exact reject ⟨0,0,0,0,0,0,-504,0,0,0,0,0,-24,0,0,-6857⟩ d.nn
              (plus (plus (plus (plus (times 96 d.h5) (times 156 d.h8)) (times 252 d.h10)) (plus (times 168 d.h12) (times 24 d.h14))) (plus (plus (times 139 d.z4) (times 72 d.hbad)) (plus (times 84 ldiscOdd) (times 48 lgap_x)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-8,0,-168,0,0,0,0,0,0,0,0,-2381⟩ d.nn
              (plus (plus (plus (times 60 d.h8) (times 84 d.h10)) (plus (times 56 d.h12) (times 47 d.z4))) (plus (plus (times 24 d.hbad) (times 28 ldiscOdd)) (times 24 lgap_x))) (by decide) rfl
        · rcases d.uDn with lDn|lDn|lDn|lDn|lDn|lDn
          · exact reject ⟨0,0,0,0,0,0,-172764,0,0,0,0,0,0,0,0,-1104951⟩ d.nn
              (plus (plus (plus (plus (times 210232 d.h5) (times 19434 d.h10)) (times 110592 d.h14)) (plus (plus (times 30386 d.z1) (times 52121 d.z4)) (times 8 d.z5))) (plus (plus (plus (times 29892 d.hbad) (times 1292 llin9)) (times 6478 ldiscB3)) (plus (times 110592 ldiscOdd) (times 72232 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-12,-9,-28,0,0,0,0,0,-2,0,0,-359⟩ d.nn
              (plus (plus (plus (times 4 d.h5) (times 12 d.h10)) (plus (times 2 d.h14) (times 7 d.z4))) (plus (plus (times 4 d.hbad) ldiscB3) (times 12 lDn))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-71188,0,-615164,0,0,0,0,0,0,0,0,-4713439⟩ d.nn
              (plus (plus (plus (plus (times 135912 d.h5) (times 131424 d.h10)) (times 131424 d.h14)) (plus (times 162721 d.z4) (times 8 d.z5))) (plus (plus (plus (times 93092 d.hbad) (times 1292 llin9)) (times 43808 ldiscB3)) (plus (times 131424 ldiscOdd) (times 86120 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-13,0,-126,0,0,0,0,0,0,0,0,-1492⟩ d.nn
              (plus (plus (plus (plus (times 42 d.h8) (times 21 d.h10)) (times 21 d.h14)) (plus (times 3 d.z3) (times 35 d.z4))) (plus (plus (times 18 d.hbad) (times 7 ldiscB3)) (plus (times 21 ldiscOdd) (times 7 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-16,0,-336,0,0,0,0,0,0,0,0,-3393⟩ d.nn
              (plus (plus (plus (plus (times 84 d.h8) (times 56 d.h10)) (times 56 d.h14)) (plus (times 36 d.z3) (times 91 d.z4))) (plus (plus (times 48 d.hbad) (times 28 ldiscB3)) (plus (times 56 ldiscOdd) (times 28 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-52,0,-504,0,0,0,0,0,0,0,0,-4883⟩ d.nn
              (plus (plus (plus (plus (times 84 d.h8) (times 84 d.h10)) (times 84 d.h14)) (plus (times 12 d.z3) (times 133 d.z4))) (plus (plus (times 72 d.hbad) (times 28 ldiscB3)) (plus (times 84 ldiscOdd) (times 56 lDn)))) (by decide) rfl
      · rcases d.udiscOdd with ldiscOdd|ldiscOdd|ldiscOdd
        · rcases d.ugap_x with lgap_x|lgap_x
          · exact reject ⟨0,0,0,0,0,0,-672,0,0,0,0,0,0,0,0,-7163⟩ d.nn
              (plus (plus (plus (plus (times 168 d.h5) (times 108 d.h8)) (times 208 d.h10)) (plus (times 72 d.h14) (times 177 d.z4))) (plus (plus (plus (times 96 d.hbad) (times 68 ldiscB3)) (times 72 ldisc)) (plus (times 68 ldiscOdd) (times 144 lgap_x)))) (by decide) rfl
          · rcases d.uDbHi with lDbHi|lDbHi|lDbHi|lDbHi|lDbHi|lDbHi
            · exact reject ⟨0,0,0,0,0,0,-840,0,0,0,0,0,0,0,0,-8965⟩ d.nn
                (plus (plus (plus (plus (times 156 d.h8) (times 232 d.h10)) (times 48 d.h14)) (plus (times 223 d.z4) (times 120 d.hbad))) (plus (plus (plus (times 92 ldiscB3) (times 48 ldisc)) (times 92 ldiscOdd)) (plus (times 264 lgap_x) (times 96 lDbHi)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-12,-7,-28,0,0,0,0,0,-2,0,0,-355⟩ d.nn
                (plus (plus (plus (times 10 d.h10) (times 2 d.h14)) (plus (times 7 d.z4) (times 4 d.hbad))) (plus (plus ldiscB3 (times 4 lgap_x)) (times 10 lDbHi))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-41068,0,0,0,0,0,0,0,0,-432531⟩ d.nn
                (plus (plus (plus (plus (times 55700 d.h10) (times 20436 d.h14)) (times 54917 d.z4)) (plus (plus (times 40 d.z5) (times 31924 d.hbad)) (times 6460 llin9))) (plus (plus (plus (times 17632 ldiscB3) (times 20436 ldisc)) (times 17632 ldiscOdd)) (plus (times 47420 lgap_x) (times 33392 lDbHi)))) (by decide) rfl
            · rcases d.uDn with lDn|lDn|lDn|lDn|lDn|lDn
              · exact reject ⟨0,0,0,0,0,0,-840,0,0,0,0,0,0,0,0,-8109⟩ d.nn
                  (plus (plus (plus (plus (times 60 d.h8) (times 232 d.h10)) (times 48 d.h14)) (plus (times 215 d.z4) (times 120 d.hbad))) (plus (plus (plus (times 92 ldiscB3) (times 48 ldisc)) (times 92 ldiscOdd)) (plus (times 360 lgap_x) (times 96 lDn)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,-12,-7,-28,0,0,0,0,0,-2,0,0,-355⟩ d.nn
                  (plus (plus (plus (times 10 d.h10) (times 2 d.h14)) (plus (times 7 d.z4) (times 4 d.hbad))) (plus (plus ldiscB3 (times 4 lgap_x)) (times 10 lDn))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-634908,0,0,0,0,0,0,0,0,-5339903⟩ d.nn
                  (plus (plus (plus (plus (times 267220 d.h10) (times 56820 d.h14)) (times 239097 d.z4)) (plus (plus (times 72 d.z5) (times 137604 d.hbad)) (times 11628 llin9))) (plus (plus (plus (times 105200 ldiscB3) (times 56820 ldisc)) (times 105200 ldiscOdd)) (plus (times 185532 lgap_x) (times 100176 lDn)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-420,0,0,0,0,0,0,0,0,-4283⟩ d.nn
                  (plus (plus (plus (plus (times 96 d.h8) (times 104 d.h10)) (times 36 d.h14)) (plus (times 113 d.z4) (times 60 d.hbad))) (plus (plus (plus (times 34 ldiscB3) (times 36 ldisc)) (times 34 ldiscOdd)) (plus (times 12 lDbHi) (times 30 lDn)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-10920,0,0,0,0,0,0,0,0,-82033⟩ d.nn
                  (plus (plus (plus (plus (times 876 d.h8) (times 2584 d.h10)) (times 1056 d.h14)) (plus (times 2803 d.z4) (times 1560 d.hbad))) (plus (plus (plus (times 1124 ldiscB3) (times 1056 ldisc)) (times 764 ldiscOdd)) (plus (times 672 lDbHi) (times 1080 lDn)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-840,0,0,0,0,0,0,0,0,-6241⟩ d.nn
                  (plus (plus (plus (plus (times 12 d.h8) (times 208 d.h10)) (times 72 d.h14)) (plus (times 211 d.z4) (times 120 d.hbad))) (plus (plus (plus (times 68 ldiscB3) (times 72 ldisc)) (times 68 ldiscOdd)) (plus (times 24 lDbHi) (times 120 lDn)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-504,0,0,0,0,0,0,0,0,-5561⟩ d.nn
                (plus (plus (plus (plus (times 156 d.h8) (times 120 d.h10)) (times 48 d.h14)) (plus (times 24 d.z3) (times 139 d.z4))) (plus (plus (plus (times 72 d.hbad) (times 36 ldiscB3)) (times 48 ldisc)) (plus (times 36 ldiscOdd) (times 48 lDbHi)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,0,0,0,-1089⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h8) (times 32 d.h10)) (times 24 d.h14)) (plus (times 48 d.z3) (times 43 d.z4))) (plus (plus (plus (times 24 d.hbad) (times 16 ldiscB3)) (times 24 ldisc)) (plus (times 4 ldiscOdd) (times 36 lDbHi)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-1032,0,0,0,0,0,0,0,0,-1653845⟩ d.nn
            (plus (plus (plus (plus (times 29976 d.h5) (times 97932 d.h8)) (times 118932 d.h10)) (plus (plus (times 76296 d.h12) (times 4488 d.h14)) (times 61999 d.z4))) (plus (plus (plus (times 48 d.z5) (times 31416 d.hbad)) (times 7752 llin9)) (plus (times 4488 ldisc) (times 38148 ldiscOdd)))) (by decide) rfl
        · rcases d.uDn with lDn|lDn|lDn|lDn|lDn|lDn
          · exact reject ⟨0,0,0,0,0,0,-172764,0,0,0,0,0,0,0,0,-1104951⟩ d.nn
              (plus (plus (plus (plus (times 210232 d.h5) (times 19434 d.h10)) (times 110592 d.h14)) (plus (plus (times 30386 d.z1) (times 52121 d.z4)) (times 8 d.z5))) (plus (plus (plus (times 29892 d.hbad) (times 1292 llin9)) (times 6478 ldiscB3)) (plus (times 110592 ldiscOdd) (times 72232 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-12,-9,-28,0,0,0,0,0,-2,0,0,-359⟩ d.nn
              (plus (plus (plus (times 4 d.h5) (times 12 d.h10)) (plus (times 2 d.h14) (times 7 d.z4))) (plus (plus (times 4 d.hbad) ldiscB3) (times 12 lDn))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-71188,0,-615164,0,0,0,0,0,0,0,0,-4713439⟩ d.nn
              (plus (plus (plus (plus (times 135912 d.h5) (times 131424 d.h10)) (times 131424 d.h14)) (plus (times 162721 d.z4) (times 8 d.z5))) (plus (plus (plus (times 93092 d.hbad) (times 1292 llin9)) (times 43808 ldiscB3)) (plus (times 131424 ldiscOdd) (times 86120 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-13,0,-126,0,0,0,0,0,0,0,0,-1492⟩ d.nn
              (plus (plus (plus (plus (times 42 d.h8) (times 21 d.h10)) (times 21 d.h14)) (plus (times 3 d.z3) (times 35 d.z4))) (plus (plus (times 18 d.hbad) (times 7 ldiscB3)) (plus (times 21 ldiscOdd) (times 7 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-16,0,-336,0,0,0,0,0,0,0,0,-3393⟩ d.nn
              (plus (plus (plus (plus (times 84 d.h8) (times 56 d.h10)) (times 56 d.h14)) (plus (times 36 d.z3) (times 91 d.z4))) (plus (plus (times 48 d.hbad) (times 28 ldiscB3)) (plus (times 56 ldiscOdd) (times 28 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-52,0,-504,0,0,0,0,0,0,0,0,-4883⟩ d.nn
              (plus (plus (plus (plus (times 84 d.h8) (times 84 d.h10)) (times 84 d.h14)) (plus (times 12 d.z3) (times 133 d.z4))) (plus (plus (times 72 d.hbad) (times 28 ldiscB3)) (plus (times 84 ldiscOdd) (times 56 lDn)))) (by decide) rfl
  · rcases d.udiscB3 with ldiscB3|ldiscB3
    · rcases d.udisc with ldisc|ldisc
      · rcases d.ugap_x with lgap_x|lgap_x
        · exact reject ⟨0,0,0,0,0,0,-1344,0,0,0,0,0,0,0,0,-17101⟩ d.nn
            (plus (plus (plus (plus (times 312 d.h5) (times 276 d.h8)) (times 768 d.h10)) (plus (times 432 d.h12) (times 60 d.z0))) (plus (plus (plus (times 359 d.z4) (times 192 d.hbad)) (times 96 ldiscB3)) (plus (times 216 ldisc) (times 240 lgap_x)))) (by decide) rfl
        · rcases d.udiscOdd with ldiscOdd|ldiscOdd|ldiscOdd
          · exact reject ⟨0,0,0,0,0,0,-1442,0,0,0,0,0,0,0,0,-118014⟩ d.nn
              (plus (plus (plus (plus (times 5040 d.h8) (times 6603 d.h10)) (times 4062 d.h12)) (plus (plus (times 3659 d.z4) (times 2 d.z5)) (times 1878 d.hbad))) (plus (plus (plus (times 646 llin9) (times 1266 ldiscB3)) (times 2031 ldisc)) (plus (times 1818 lgap_x) (times 255 ldiscOdd)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-8,0,-168,0,0,0,0,0,0,0,0,-2381⟩ d.nn
              (plus (plus (plus (times 60 d.h8) (times 84 d.h10)) (plus (times 56 d.h12) (times 47 d.z4))) (plus (plus (times 24 d.hbad) (times 24 lgap_x)) (times 28 ldiscOdd))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-11452,0,0,0,0,0,0,0,0,-347769⟩ d.nn
              (plus (plus (plus (plus (times 13140 d.h8) (times 15960 d.h10)) (times 9960 d.h12)) (plus (plus (times 1020 d.h14) (times 9715 d.z4)) (times 4 d.z5))) (plus (plus (plus (times 4980 d.hbad) (times 1292 llin9)) (times 3960 ldiscB3)) (plus (plus (times 4980 ldisc) (times 4860 lgap_x)) (times 1020 ldiscOdd)))) (by decide) rfl
      · rcases d.ugap_x with lgap_x|lgap_x
        · exact reject ⟨0,0,0,0,-108,0,-420,0,0,0,0,0,0,0,0,-4399⟩ d.nn
            (plus (plus (plus (plus (times 132 d.h5) (times 72 d.h10)) (times 20 d.h12)) (plus (times 112 d.h14) (times 20 d.z2))) (plus (plus (plus (times 105 d.z4) (times 60 d.hbad)) (times 40 ldiscB3)) (plus (times 92 ldisc) (times 144 lgap_x)))) (by decide) rfl
        · rcases d.uDn with lDn|lDn|lDn|lDn|lDn|lDn
          · exact reject ⟨0,0,0,0,0,0,-840,0,0,0,0,0,0,0,0,-8201⟩ d.nn
              (plus (plus (plus (plus (times 60 d.h8) (times 48 d.h10)) (times 92 d.h12)) (plus (plus (times 232 d.h14) (times 92 d.z2)) (times 215 d.z4))) (plus (plus (plus (times 120 d.hbad) (times 184 ldiscB3)) (times 140 ldisc)) (plus (times 360 lgap_x) (times 96 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-12,-6,-28,0,0,0,0,0,-2,0,0,-365⟩ d.nn
              (plus (plus (plus (times 8 d.h10) (times 2 d.h12)) (plus (times 4 d.h14) (times 2 d.z2))) (plus (plus (times 7 d.z4) (times 4 d.hbad)) (plus (times 4 lgap_x) (times 10 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-183078,0,0,0,0,0,0,0,0,-1567651⟩ d.nn
              (plus (plus (plus (plus (times 12810 d.h10) (times 23840 d.h12)) (times 60490 d.h14)) (plus (plus (times 23840 d.z2) (times 54405 d.z4)) (times 6 d.z5))) (plus (plus (plus (times 31170 d.hbad) (times 1938 llin9)) (times 47680 ldiscB3)) (plus (plus (times 36650 ldisc) (times 42270 lgap_x)) (times 22560 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-18,0,-84,0,0,0,0,0,0,0,0,-759⟩ d.nn
              (plus (plus (plus (times 14 d.h10) (times 14 d.h14)) (plus (times 30 d.z3) (times 21 d.z4))) (plus (plus (times 12 d.hbad) (times 14 ldisc)) (times 14 lDn))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-516053⟩ d.nn
              (plus (plus (plus (plus (times 24540 d.h8) (times 6120 d.h10)) (plus (times 18428 d.h12) (times 42976 d.h14))) (plus (plus (times 18428 d.z2) (times 29760 d.z3)) (times 36587 d.z4))) (plus (plus (plus (times 24 d.z5) (times 20064 d.hbad)) (times 7752 llin9)) (plus (plus (times 20488 ldiscB3) (times 24548 ldisc)) (times 16368 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-23863,0,0,0,0,0,0,0,0,-191756⟩ d.nn
              (plus (plus (plus (plus (times 2755 d.h10) (times 2245 d.h12)) (times 7245 d.h14)) (plus (plus (times 2245 d.z2) (times 3285 d.z3)) (times 7405 d.z4))) (plus (plus (plus d.z5 (times 4245 d.hbad)) (times 323 llin9)) (plus (plus (times 4490 ldiscB3) (times 5000 ldisc)) (times 5000 lDn)))) (by decide) rfl
    · rcases d.udisc with ldisc|ldisc
      · rcases d.udiscOdd with ldiscOdd|ldiscOdd|ldiscOdd
        · rcases d.ugap_x with lgap_x|lgap_x
          · exact reject ⟨0,0,0,0,0,0,-840,0,0,0,0,0,0,0,0,-10495⟩ d.nn
              (plus (plus (plus (plus (times 192 d.h5) (times 180 d.h8)) (times 452 d.h10)) (plus (times 216 d.h12) (times 225 d.z4))) (plus (plus (plus (times 120 d.hbad) (times 28 ldiscB3)) (times 108 ldisc)) (plus (times 64 ldiscOdd) (times 144 lgap_x)))) (by decide) rfl
          · rcases d.uDn with lDn|lDn|lDn|lDn|lDn|lDn
            · exact reject ⟨0,0,0,0,0,0,-504,0,0,0,0,0,0,0,0,-5485⟩ d.nn
                (plus (plus (plus (plus (times 60 d.h8) (times 204 d.h10)) (times 72 d.h12)) (plus (times 131 d.z4) (times 72 d.hbad))) (plus (plus (plus (times 36 ldiscB3) (times 36 ldisc)) (times 48 ldiscOdd)) (plus (times 192 lgap_x) (times 48 lDn)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-12,-7,-28,0,0,0,0,0,-2,0,0,-355⟩ d.nn
                (plus (plus (plus (times 10 d.h10) (times 2 d.h14)) (plus (times 7 d.z4) (times 4 d.hbad))) (plus (plus ldiscB3 (times 4 lgap_x)) (times 10 lDn))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-504,0,0,0,0,0,0,0,0,-4577⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h8) (times 204 d.h10)) (times 72 d.h12)) (plus (times 127 d.z4) (times 72 d.hbad))) (plus (plus (plus (times 36 ldiscB3) (times 36 ldisc)) (times 48 ldiscOdd)) (plus (times 96 lgap_x) (times 48 lDn)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-84,0,0,0,0,0,0,0,0,-1032⟩ d.nn
                (plus (plus (plus (plus (times 24 d.h8) (times 37 d.h10)) (times 18 d.h12)) (plus (times 6 d.z3) (times 23 d.z4))) (plus (plus (plus (times 12 d.hbad) (times 2 ldiscB3)) (times 9 ldisc)) (plus (times 5 ldiscOdd) (times 6 lDn)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,0,0,0,-1569⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h8) (times 80 d.h10)) (times 48 d.h12)) (plus (times 48 d.z3) (times 43 d.z4))) (plus (plus (plus (times 24 d.hbad) (times 4 ldiscB3)) (times 24 ldisc)) (plus (times 4 ldiscOdd) (times 24 lDn)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,0,0,0,-1599⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h8) (times 74 d.h10)) (times 36 d.h12)) (plus (times 12 d.z3) (times 43 d.z4))) (plus (plus (plus (times 24 d.hbad) (times 4 ldiscB3)) (times 18 ldisc)) (plus (times 10 ldiscOdd) (times 24 lDn)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-10304,0,0,0,0,0,0,0,0,-579513⟩ d.nn
            (plus (plus (plus (plus (times 7920 d.h5) (times 25740 d.h8)) (times 32640 d.h10)) (plus (plus (times 20400 d.h12) (times 1020 d.z0)) (times 16235 d.z4))) (plus (plus (plus (times 8 d.z5) (times 8160 d.hbad)) (times 2584 llin9)) (plus (times 2040 ldisc) (times 8160 ldiscOdd)))) (by decide) rfl
        · rcases d.uDn with lDn|lDn|lDn|lDn|lDn|lDn
          · exact reject ⟨0,0,0,0,0,0,-23296,0,0,0,0,0,0,0,0,-478567⟩ d.nn
              (plus (plus (plus (plus (times 25545 d.h5) (times 20355 d.h8)) (times 15300 d.h10)) (plus (plus (times 15300 d.h14) (times 17595 d.z4)) (times 7 d.z5))) (plus (plus (plus (times 9180 d.hbad) (times 2261 llin9)) (times 5100 ldiscB3)) (plus (times 15300 ldiscOdd) (times 6630 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-12,-9,-28,0,0,0,0,0,-2,0,0,-359⟩ d.nn
              (plus (plus (plus (times 4 d.h5) (times 12 d.h10)) (plus (times 2 d.h14) (times 7 d.z4))) (plus (plus (times 4 d.hbad) ldiscB3) (times 12 lDn))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-47190,0,-420266,0,0,0,0,0,0,0,0,-3231267⟩ d.nn
              (plus (plus (plus (plus (times 90180 d.h5) (times 87120 d.h10)) (times 87120 d.h14)) (plus (times 107945 d.z4) (times 2 d.z5))) (plus (plus (plus (times 61710 d.hbad) (times 646 llin9)) (times 29040 ldiscB3)) (plus (times 87120 ldiscOdd) (times 57060 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-13,0,-126,0,0,0,0,0,0,0,0,-1492⟩ d.nn
              (plus (plus (plus (plus (times 42 d.h8) (times 21 d.h10)) (times 21 d.h14)) (plus (times 3 d.z3) (times 35 d.z4))) (plus (plus (times 18 d.hbad) (times 7 ldiscB3)) (plus (times 21 ldiscOdd) (times 7 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-16,0,-336,0,0,0,0,0,0,0,0,-3393⟩ d.nn
              (plus (plus (plus (plus (times 84 d.h8) (times 56 d.h10)) (times 56 d.h14)) (plus (times 36 d.z3) (times 91 d.z4))) (plus (plus (times 48 d.hbad) (times 28 ldiscB3)) (plus (times 56 ldiscOdd) (times 28 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-52,0,-504,0,0,0,0,0,0,0,0,-4883⟩ d.nn
              (plus (plus (plus (plus (times 84 d.h8) (times 84 d.h10)) (times 84 d.h14)) (plus (times 12 d.z3) (times 133 d.z4))) (plus (plus (times 72 d.hbad) (times 28 ldiscB3)) (plus (times 84 ldiscOdd) (times 56 lDn)))) (by decide) rfl
      · rcases d.udiscOdd with ldiscOdd|ldiscOdd|ldiscOdd
        · rcases d.ugap_x with lgap_x|lgap_x
          · exact reject ⟨0,0,0,0,0,0,-672,0,0,0,0,0,0,0,0,-7163⟩ d.nn
              (plus (plus (plus (plus (times 168 d.h5) (times 108 d.h8)) (times 208 d.h10)) (plus (times 72 d.h14) (times 177 d.z4))) (plus (plus (plus (times 96 d.hbad) (times 68 ldiscB3)) (times 72 ldisc)) (plus (times 68 ldiscOdd) (times 144 lgap_x)))) (by decide) rfl
          · rcases d.uDbHi with lDbHi|lDbHi|lDbHi|lDbHi|lDbHi|lDbHi
            · exact reject ⟨0,0,0,0,0,0,-840,0,0,0,0,0,0,0,0,-8965⟩ d.nn
                (plus (plus (plus (plus (times 156 d.h8) (times 232 d.h10)) (times 48 d.h14)) (plus (times 223 d.z4) (times 120 d.hbad))) (plus (plus (plus (times 92 ldiscB3) (times 48 ldisc)) (times 92 ldiscOdd)) (plus (times 264 lgap_x) (times 96 lDbHi)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-12,-7,-28,0,0,0,0,0,-2,0,0,-355⟩ d.nn
                (plus (plus (plus (times 10 d.h10) (times 2 d.h14)) (plus (times 7 d.z4) (times 4 d.hbad))) (plus (plus ldiscB3 (times 4 lgap_x)) (times 10 lDbHi))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-18914,0,0,0,0,0,0,0,0,-172193⟩ d.nn
                (plus (plus (plus (plus (times 7630 d.h10) (times 2766 d.h14)) (times 7607 d.z4)) (plus (plus (times 2 d.z5) (times 4374 d.hbad)) (times 646 llin9))) (plus (plus (plus (times 2432 ldiscB3) (times 2766 ldisc)) (times 2432 ldiscOdd)) (plus (times 6570 lgap_x) (times 4512 lDbHi)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-144886,0,0,0,0,0,0,0,0,-1560987⟩ d.nn
                (plus (plus (plus (plus (times 76410 d.h10) (times 16890 d.h14)) (times 67885 d.z4)) (plus (plus (times 22 d.z5) (times 39090 d.hbad)) (times 7106 llin9))) (plus (plus (plus (times 29760 ldiscB3) (times 16890 ldisc)) (times 29760 ldiscOdd)) (plus (times 94830 lgap_x) (times 22560 lDbHi)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-504,0,0,0,0,0,0,0,0,-5561⟩ d.nn
                (plus (plus (plus (plus (times 156 d.h8) (times 120 d.h10)) (times 48 d.h14)) (plus (times 24 d.z3) (times 139 d.z4))) (plus (plus (plus (times 72 d.hbad) (times 36 ldiscB3)) (times 48 ldisc)) (plus (times 36 ldiscOdd) (times 48 lDbHi)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,0,0,0,-1089⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h8) (times 32 d.h10)) (times 24 d.h14)) (plus (times 48 d.z3) (times 43 d.z4))) (plus (plus (plus (times 24 d.hbad) (times 16 ldiscB3)) (times 24 ldisc)) (plus (times 4 ldiscOdd) (times 36 lDbHi)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-53144,0,0,0,0,0,0,0,0,-1193553⟩ d.nn
            (plus (plus (plus (plus (times 14040 d.h5) (times 44100 d.h8)) (times 54060 d.h10)) (plus (plus (times 34680 d.h12) (times 2040 d.h14)) (times 28475 d.z4))) (plus (plus (plus (times 8 d.z5) (times 14280 d.hbad)) (times 2584 llin9)) (plus (times 2040 ldisc) (times 17340 ldiscOdd)))) (by decide) rfl
        · rcases d.uDn with lDn|lDn|lDn|lDn|lDn|lDn
          · exact reject ⟨0,0,0,0,0,0,-23296,0,0,0,0,0,0,0,0,-478567⟩ d.nn
              (plus (plus (plus (plus (times 25545 d.h5) (times 20355 d.h8)) (times 15300 d.h10)) (plus (plus (times 15300 d.h14) (times 17595 d.z4)) (times 7 d.z5))) (plus (plus (plus (times 9180 d.hbad) (times 2261 llin9)) (times 5100 ldiscB3)) (plus (times 15300 ldiscOdd) (times 6630 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-12,-9,-28,0,0,0,0,0,-2,0,0,-359⟩ d.nn
              (plus (plus (plus (times 4 d.h5) (times 12 d.h10)) (plus (times 2 d.h14) (times 7 d.z4))) (plus (plus (times 4 d.hbad) ldiscB3) (times 12 lDn))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-47190,0,-420266,0,0,0,0,0,0,0,0,-3231267⟩ d.nn
              (plus (plus (plus (plus (times 90180 d.h5) (times 87120 d.h10)) (times 87120 d.h14)) (plus (times 107945 d.z4) (times 2 d.z5))) (plus (plus (plus (times 61710 d.hbad) (times 646 llin9)) (times 29040 ldiscB3)) (plus (times 87120 ldiscOdd) (times 57060 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-13,0,-126,0,0,0,0,0,0,0,0,-1492⟩ d.nn
              (plus (plus (plus (plus (times 42 d.h8) (times 21 d.h10)) (times 21 d.h14)) (plus (times 3 d.z3) (times 35 d.z4))) (plus (plus (times 18 d.hbad) (times 7 ldiscB3)) (plus (times 21 ldiscOdd) (times 7 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-16,0,-336,0,0,0,0,0,0,0,0,-3393⟩ d.nn
              (plus (plus (plus (plus (times 84 d.h8) (times 56 d.h10)) (times 56 d.h14)) (plus (times 36 d.z3) (times 91 d.z4))) (plus (plus (times 48 d.hbad) (times 28 ldiscB3)) (plus (times 56 ldiscOdd) (times 28 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-52,0,-504,0,0,0,0,0,0,0,0,-4883⟩ d.nn
              (plus (plus (plus (plus (times 84 d.h8) (times 84 d.h10)) (times 84 d.h14)) (plus (times 12 d.z3) (times 133 d.z4))) (plus (plus (times 72 d.hbad) (times 28 ldiscB3)) (plus (times 84 ldiscOdd) (times 56 lDn)))) (by decide) rfl
  · rcases d.udiscB3 with ldiscB3|ldiscB3
    · rcases d.udisc with ldisc|ldisc
      · rcases d.ugap_x with lgap_x|lgap_x
        · exact reject ⟨0,0,0,0,0,0,-1344,0,0,0,0,0,0,0,0,-17101⟩ d.nn
            (plus (plus (plus (plus (times 312 d.h5) (times 276 d.h8)) (times 768 d.h10)) (plus (times 432 d.h12) (times 60 d.z0))) (plus (plus (plus (times 359 d.z4) (times 192 d.hbad)) (times 96 ldiscB3)) (plus (times 216 ldisc) (times 240 lgap_x)))) (by decide) rfl
        · rcases d.udiscOdd with ldiscOdd|ldiscOdd|ldiscOdd
          · rcases d.uDn with lDn|lDn|lDn|lDn|lDn|lDn
            · exact reject ⟨0,0,0,0,0,0,-2016,0,0,0,0,0,0,0,0,-24967⟩ d.nn
                (plus (plus (plus (plus (times 420 d.h8) (times 978 d.h10)) (times 612 d.h12)) (plus (times 539 d.z4) (times 288 d.hbad))) (plus (plus (plus (times 216 ldiscB3) (times 306 ldisc)) (times 588 lgap_x)) (plus (times 30 ldiscOdd) (times 120 lDn)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-12,-6,-28,0,0,0,0,0,-2,0,0,-365⟩ d.nn
                (plus (plus (plus (times 8 d.h10) (times 2 d.h12)) (plus (times 4 d.h14) (times 2 d.z2))) (plus (plus (times 7 d.z4) (times 4 d.hbad)) (plus (times 4 lgap_x) (times 10 lDn)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-2016,0,0,0,0,0,0,0,0,-22697⟩ d.nn
                (plus (plus (plus (plus (times 300 d.h8) (times 978 d.h10)) (times 612 d.h12)) (plus (times 529 d.z4) (times 288 d.hbad))) (plus (plus (plus (times 216 ldiscB3) (times 306 ldisc)) (times 348 lgap_x)) (plus (times 30 ldiscOdd) (times 120 lDn)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-336,0,0,0,0,0,0,0,0,-4329⟩ d.nn
                (plus (plus (plus (plus (times 108 d.h8) (times 158 d.h10)) (times 92 d.h12)) (plus (times 12 d.z3) (times 93 d.z4))) (plus (plus (plus (times 48 d.hbad) (times 16 ldiscB3)) (times 46 ldisc)) (plus (times 10 ldiscOdd) (times 20 lDn)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-42,0,0,0,0,0,0,0,0,-438⟩ d.nn
                (plus (plus (plus (plus (times 6 d.h8) (times 21 d.h10)) (times 14 d.h12)) (plus (times 9 d.z3) (times 11 d.z4))) (plus (plus (times 6 d.hbad) (times 2 ldiscB3)) (plus (times 7 ldisc) (times 5 lDn)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,0,0,0,-1777⟩ d.nn
                (plus (plus (plus (plus (times 24 d.h8) (times 79 d.h10)) (times 46 d.h12)) (plus (times 6 d.z3) (times 44 d.z4))) (plus (plus (plus (times 24 d.hbad) (times 8 ldiscB3)) (times 23 ldisc)) (plus (times 5 ldiscOdd) (times 20 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-8,0,-168,0,0,0,0,0,0,0,0,-2381⟩ d.nn
              (plus (plus (plus (times 60 d.h8) (times 84 d.h10)) (plus (times 56 d.h12) (times 47 d.z4))) (plus (plus (times 24 d.hbad) (times 24 lgap_x)) (times 28 ldiscOdd))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-30504,0,0,0,0,0,0,0,0,-449240⟩ d.nn
              (plus (plus (plus (plus (times 23574 d.h8) (times 16908 d.h11)) (times 34887 d.h14)) (plus (plus (times 17265 d.z1) (times 19879 d.z4)) (times 9 d.z5))) (plus (plus (plus (times 10359 d.hbad) (times 969 llin9)) (times 16908 ldiscB3)) (plus (times 12027 lgap_x) (times 34887 ldiscOdd)))) (by decide) rfl
      · rcases d.ugap_x with lgap_x|lgap_x
        · exact reject ⟨0,0,0,0,-108,0,-420,0,0,0,0,0,0,0,0,-4399⟩ d.nn
            (plus (plus (plus (plus (times 132 d.h5) (times 72 d.h10)) (times 20 d.h12)) (plus (times 112 d.h14) (times 20 d.z2))) (plus (plus (plus (times 105 d.z4) (times 60 d.hbad)) (times 40 ldiscB3)) (plus (times 92 ldisc) (times 144 lgap_x)))) (by decide) rfl
        · rcases d.uDn with lDn|lDn|lDn|lDn|lDn|lDn
          · exact reject ⟨0,0,0,0,0,0,-840,0,0,0,0,0,0,0,0,-8201⟩ d.nn
              (plus (plus (plus (plus (times 60 d.h8) (times 48 d.h10)) (times 92 d.h12)) (plus (plus (times 232 d.h14) (times 92 d.z2)) (times 215 d.z4))) (plus (plus (plus (times 120 d.hbad) (times 184 ldiscB3)) (times 140 ldisc)) (plus (times 360 lgap_x) (times 96 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-12,-6,-28,0,0,0,0,0,-2,0,0,-365⟩ d.nn
              (plus (plus (plus (times 8 d.h10) (times 2 d.h12)) (plus (times 4 d.h14) (times 2 d.z2))) (plus (plus (times 7 d.z4) (times 4 d.hbad)) (plus (times 4 lgap_x) (times 10 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-29472,0,0,0,0,0,0,0,0,-580973⟩ d.nn
              (plus (plus (plus (plus (times 14514 d.h10) (times 31096 d.h12)) (times 76706 d.h14)) (plus (plus (times 31096 d.z2) (times 69099 d.z4)) (times 54 d.z5))) (plus (plus (plus (times 40218 d.hbad) (times 5814 llin9)) (times 62192 ldiscB3)) (plus (plus (times 45610 ldisc) (times 62598 lgap_x)) (times 24744 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-18,0,-84,0,0,0,0,0,0,0,0,-759⟩ d.nn
              (plus (plus (plus (times 14 d.h10) (times 14 d.h14)) (plus (times 30 d.z3) (times 21 d.z4))) (plus (plus (times 12 d.hbad) (times 14 ldisc)) (times 14 lDn))) (by decide) rfl
          · rcases d.uDbHi with lDbHi|lDbHi|lDbHi|lDbHi|lDbHi|lDbHi
            · exact reject ⟨0,0,0,0,-56,0,-168,0,0,0,0,0,0,0,0,-1461⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h8) (times 16 d.h10)) (times 12 d.h12)) (plus (times 40 d.h14) (times 12 d.z2))) (plus (plus (plus (times 43 d.z4) (times 24 d.hbad)) (times 28 ldisc)) (plus (times 24 lDn) (times 32 lDbHi)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-12,-6,-28,0,0,0,0,0,-2,0,0,-365⟩ d.nn
                (plus (plus (plus (times 8 d.h10) (times 2 d.h12)) (plus (times 4 d.h14) (times 2 d.z2))) (plus (plus (times 7 d.z4) (times 4 d.hbad)) (plus (times 4 lgap_x) (times 10 lDbHi)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-84,0,0,0,0,0,0,0,0,-571⟩ d.nn
                (plus (plus (plus (plus (times 6 d.h10) (times 8 d.h12)) (times 22 d.h14)) (plus (times 8 d.z2) (times 21 d.z4))) (plus (plus (plus (times 12 d.hbad) (times 10 ldiscB3)) (times 14 ldisc)) (plus (times 6 lDn) (times 12 lDbHi)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-336,0,0,0,0,0,0,0,0,-2427⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h8) (times 12 d.h10)) (times 44 d.h12)) (plus (plus (times 100 d.h14) (times 44 d.z2)) (times 85 d.z4))) (plus (plus (plus (times 48 d.hbad) (times 52 ldiscB3)) (times 56 ldisc)) (plus (times 36 lDn) (times 24 lDbHi)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-108,0,-504,0,0,0,0,0,0,0,0,-5135⟩ d.nn
                (plus (plus (plus (times 84 d.h8) (times 84 d.h10)) (plus (times 84 d.h14) (times 96 d.z3))) (plus (plus (times 133 d.z4) (times 72 d.hbad)) (plus (times 84 ldisc) (times 84 lDbHi)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-35502,0,0,0,0,0,0,0,0,-174587⟩ d.nn
                (plus (plus (plus (plus (times 357 d.h10) (times 12343 d.h12)) (times 25043 d.h14)) (plus (plus (times 12343 d.z2) (times 25359 d.z3)) (times 19164 d.z4))) (plus (plus (plus (times 9 d.z5) (times 11073 d.hbad)) (times 969 llin9)) (plus (plus (times 5636 ldiscB3) (times 12700 ldisc)) (times 19050 lDbHi)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-35502,0,0,0,0,0,0,0,0,-295237⟩ d.nn
              (plus (plus (plus (plus (times 6707 d.h10) (times 5993 d.h12)) (times 18693 d.h14)) (plus (plus (times 5993 d.z2) (times 6309 d.z3)) (times 19164 d.z4))) (plus (plus (plus (times 9 d.z5) (times 11073 d.hbad)) (times 969 llin9)) (plus (plus (times 11986 ldiscB3) (times 12700 ldisc)) (times 12700 lDn)))) (by decide) rfl
    · rcases d.udisc with ldisc|ldisc
      · rcases d.udiscOdd with ldiscOdd|ldiscOdd|ldiscOdd
        · rcases d.ugap_x with lgap_x|lgap_x
          · exact reject ⟨0,0,0,0,0,0,-840,0,0,0,0,0,0,0,0,-10495⟩ d.nn
              (plus (plus (plus (plus (times 192 d.h5) (times 180 d.h8)) (times 452 d.h10)) (plus (times 216 d.h12) (times 225 d.z4))) (plus (plus (plus (times 120 d.hbad) (times 28 ldiscB3)) (times 108 ldisc)) (plus (times 64 ldiscOdd) (times 144 lgap_x)))) (by decide) rfl
          · rcases d.uDn with lDn|lDn|lDn|lDn|lDn|lDn
            · exact reject ⟨0,0,0,0,0,0,-504,0,0,0,0,0,0,0,0,-5485⟩ d.nn
                (plus (plus (plus (plus (times 60 d.h8) (times 204 d.h10)) (times 72 d.h12)) (plus (times 131 d.z4) (times 72 d.hbad))) (plus (plus (plus (times 36 ldiscB3) (times 36 ldisc)) (times 48 ldiscOdd)) (plus (times 192 lgap_x) (times 48 lDn)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-12,-7,-28,0,0,0,0,0,-2,0,0,-355⟩ d.nn
                (plus (plus (plus (times 10 d.h10) (times 2 d.h14)) (plus (times 7 d.z4) (times 4 d.hbad))) (plus (plus ldiscB3 (times 4 lgap_x)) (times 10 lDn))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-504,0,0,0,0,0,0,0,0,-4577⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h8) (times 204 d.h10)) (times 72 d.h12)) (plus (times 127 d.z4) (times 72 d.hbad))) (plus (plus (plus (times 36 ldiscB3) (times 36 ldisc)) (times 48 ldiscOdd)) (plus (times 96 lgap_x) (times 48 lDn)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-84,0,0,0,0,0,0,0,0,-1032⟩ d.nn
                (plus (plus (plus (plus (times 24 d.h8) (times 37 d.h10)) (times 18 d.h12)) (plus (times 6 d.z3) (times 23 d.z4))) (plus (plus (plus (times 12 d.hbad) (times 2 ldiscB3)) (times 9 ldisc)) (plus (times 5 ldiscOdd) (times 6 lDn)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,0,0,0,-1569⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h8) (times 80 d.h10)) (times 48 d.h12)) (plus (times 48 d.z3) (times 43 d.z4))) (plus (plus (plus (times 24 d.hbad) (times 4 ldiscB3)) (times 24 ldisc)) (plus (times 4 ldiscOdd) (times 24 lDn)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,0,0,0,-1599⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h8) (times 74 d.h10)) (times 36 d.h12)) (plus (times 12 d.z3) (times 43 d.z4))) (plus (plus (plus (times 24 d.hbad) (times 4 ldiscB3)) (times 18 ldisc)) (plus (times 10 ldiscOdd) (times 24 lDn)))) (by decide) rfl
        · rcases d.ugap_x with lgap_x|lgap_x
          · exact reject ⟨0,0,0,0,0,0,-504,0,0,0,0,0,-24,0,0,-6857⟩ d.nn
              (plus (plus (plus (plus (times 96 d.h5) (times 156 d.h8)) (times 252 d.h10)) (plus (times 168 d.h12) (times 24 d.h14))) (plus (plus (times 139 d.z4) (times 72 d.hbad)) (plus (times 84 ldiscOdd) (times 48 lgap_x)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-8,0,-168,0,0,0,0,0,0,0,0,-2381⟩ d.nn
              (plus (plus (plus (times 60 d.h8) (times 84 d.h10)) (plus (times 56 d.h12) (times 47 d.z4))) (plus (plus (times 24 d.hbad) (times 28 ldiscOdd)) (times 24 lgap_x))) (by decide) rfl
        · rcases d.uDn with lDn|lDn|lDn|lDn|lDn|lDn
          · exact reject ⟨0,0,0,0,0,0,-13616,0,0,0,0,0,0,0,0,-82341⟩ d.nn
              (plus (plus (plus (plus (times 40748 d.h5) (times 4401 d.h10)) (times 20928 d.h14)) (plus (plus (times 5509 d.z1) (times 10263 d.z4)) (times 6 d.z5))) (plus (plus (plus (times 5946 d.hbad) (times 646 llin9)) (times 1467 ldiscB3)) (plus (times 20928 ldiscOdd) (times 13476 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-12,-9,-28,0,0,0,0,0,-2,0,0,-359⟩ d.nn
              (plus (plus (plus (times 4 d.h5) (times 12 d.h10)) (plus (times 2 d.h14) (times 7 d.z4))) (plus (plus (times 4 d.hbad) ldiscB3) (times 12 lDn))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-7202,0,-37920,0,0,0,0,0,0,0,0,-311297⟩ d.nn
              (plus (plus (plus (plus (times 14724 d.h5) (times 13296 d.h10)) (times 13296 d.h14)) (plus (times 16339 d.z4) (times 6 d.z5))) (plus (plus (plus (times 9418 d.hbad) (times 646 llin9)) (times 4432 ldiscB3)) (plus (times 13296 ldiscOdd) (times 8388 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-13,0,-126,0,0,0,0,0,0,0,0,-1492⟩ d.nn
              (plus (plus (plus (plus (times 42 d.h8) (times 21 d.h10)) (times 21 d.h14)) (plus (times 3 d.z3) (times 35 d.z4))) (plus (plus (times 18 d.hbad) (times 7 ldiscB3)) (plus (times 21 ldiscOdd) (times 7 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-16,0,-336,0,0,0,0,0,0,0,0,-3393⟩ d.nn
              (plus (plus (plus (plus (times 84 d.h8) (times 56 d.h10)) (times 56 d.h14)) (plus (times 36 d.z3) (times 91 d.z4))) (plus (plus (times 48 d.hbad) (times 28 ldiscB3)) (plus (times 56 ldiscOdd) (times 28 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-52,0,-504,0,0,0,0,0,0,0,0,-4883⟩ d.nn
              (plus (plus (plus (plus (times 84 d.h8) (times 84 d.h10)) (times 84 d.h14)) (plus (times 12 d.z3) (times 133 d.z4))) (plus (plus (times 72 d.hbad) (times 28 ldiscB3)) (plus (times 84 ldiscOdd) (times 56 lDn)))) (by decide) rfl
      · rcases d.udiscOdd with ldiscOdd|ldiscOdd|ldiscOdd
        · rcases d.ugap_x with lgap_x|lgap_x
          · exact reject ⟨0,0,0,0,0,0,-672,0,0,0,0,0,0,0,0,-7163⟩ d.nn
              (plus (plus (plus (plus (times 168 d.h5) (times 108 d.h8)) (times 208 d.h10)) (plus (times 72 d.h14) (times 177 d.z4))) (plus (plus (plus (times 96 d.hbad) (times 68 ldiscB3)) (times 72 ldisc)) (plus (times 68 ldiscOdd) (times 144 lgap_x)))) (by decide) rfl
          · rcases d.uDbHi with lDbHi|lDbHi|lDbHi|lDbHi|lDbHi|lDbHi
            · exact reject ⟨0,0,0,0,0,0,-840,0,0,0,0,0,0,0,0,-8965⟩ d.nn
                (plus (plus (plus (plus (times 156 d.h8) (times 232 d.h10)) (times 48 d.h14)) (plus (times 223 d.z4) (times 120 d.hbad))) (plus (plus (plus (times 92 ldiscB3) (times 48 ldisc)) (times 92 ldiscOdd)) (plus (times 264 lgap_x) (times 96 lDbHi)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-12,-7,-28,0,0,0,0,0,-2,0,0,-355⟩ d.nn
                (plus (plus (plus (times 10 d.h10) (times 2 d.h14)) (plus (times 7 d.z4) (times 4 d.hbad))) (plus (plus ldiscB3 (times 4 lgap_x)) (times 10 lDbHi))) (by decide) rfl
            · rcases d.uDn with lDn|lDn|lDn|lDn|lDn|lDn
              · exact reject ⟨0,0,0,0,0,0,-840,0,0,0,0,0,0,0,0,-8109⟩ d.nn
                  (plus (plus (plus (plus (times 60 d.h8) (times 232 d.h10)) (times 48 d.h14)) (plus (times 215 d.z4) (times 120 d.hbad))) (plus (plus (plus (times 92 ldiscB3) (times 48 ldisc)) (times 92 ldiscOdd)) (plus (times 360 lgap_x) (times 96 lDn)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,-12,-7,-28,0,0,0,0,0,-2,0,0,-355⟩ d.nn
                  (plus (plus (plus (times 10 d.h10) (times 2 d.h14)) (plus (times 7 d.z4) (times 4 d.hbad))) (plus (plus ldiscB3 (times 4 lgap_x)) (times 10 lDn))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-29472,0,0,0,0,0,0,0,0,-549877⟩ d.nn
                  (plus (plus (plus (plus (times 76706 d.h10) (times 14514 d.h14)) (times 69099 d.z4)) (plus (plus (times 54 d.z5) (times 40218 d.hbad)) (times 5814 llin9))) (plus (plus (plus (times 31096 ldiscB3) (times 14514 ldisc)) (times 31096 ldiscOdd)) (plus (times 62598 lgap_x) (times 24744 lDn)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-336,0,0,0,0,0,0,0,0,-3187⟩ d.nn
                  (plus (plus (plus (plus (times 60 d.h8) (times 80 d.h10)) (times 32 d.h14)) (plus (times 89 d.z4) (times 48 d.hbad))) (plus (plus (plus (times 24 ldiscB3) (times 32 ldisc)) (times 24 ldiscOdd)) (plus (times 24 lDbHi) (times 20 lDn)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-5208,0,0,0,0,0,0,0,0,-36631⟩ d.nn
                  (plus (plus (plus (plus (times 180 d.h8) (times 1160 d.h10)) (times 576 d.h14)) (plus (times 1317 d.z4) (times 744 d.hbad))) (plus (plus (plus (times 412 ldiscB3) (times 576 ldisc)) (times 292 ldiscOdd)) (plus (times 672 lDbHi) (times 360 lDn)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-84,0,0,0,0,0,0,0,0,-603⟩ d.nn
                  (plus (plus (plus (plus (times 20 d.h10) (times 8 d.h14)) (times 21 d.z4)) (plus (times 12 d.hbad) (times 6 ldiscB3))) (plus (plus (times 8 ldisc) (times 6 ldiscOdd)) (plus (times 6 lDbHi) (times 10 lDn)))) (by decide) rfl
            · rcases d.uDn with lDn|lDn|lDn|lDn|lDn|lDn
              · exact reject ⟨0,0,0,0,0,0,-840,0,0,0,0,0,0,0,0,-8109⟩ d.nn
                  (plus (plus (plus (plus (times 60 d.h8) (times 232 d.h10)) (times 48 d.h14)) (plus (times 215 d.z4) (times 120 d.hbad))) (plus (plus (plus (times 92 ldiscB3) (times 48 ldisc)) (times 92 ldiscOdd)) (plus (times 360 lgap_x) (times 96 lDn)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,-12,-7,-28,0,0,0,0,0,-2,0,0,-355⟩ d.nn
                  (plus (plus (plus (times 10 d.h10) (times 2 d.h14)) (plus (times 7 d.z4) (times 4 d.hbad))) (plus (plus ldiscB3 (times 4 lgap_x)) (times 10 lDn))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-29472,0,0,0,0,0,0,0,0,-549877⟩ d.nn
                  (plus (plus (plus (plus (times 76706 d.h10) (times 14514 d.h14)) (times 69099 d.z4)) (plus (plus (times 54 d.z5) (times 40218 d.hbad)) (times 5814 llin9))) (plus (plus (plus (times 31096 ldiscB3) (times 14514 ldisc)) (times 31096 ldiscOdd)) (plus (times 62598 lgap_x) (times 24744 lDn)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-420,0,0,0,0,0,0,0,0,-4283⟩ d.nn
                  (plus (plus (plus (plus (times 96 d.h8) (times 104 d.h10)) (times 36 d.h14)) (plus (times 113 d.z4) (times 60 d.hbad))) (plus (plus (plus (times 34 ldiscB3) (times 36 ldisc)) (times 34 ldiscOdd)) (plus (times 12 lDbHi) (times 30 lDn)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-10920,0,0,0,0,0,0,0,0,-82033⟩ d.nn
                  (plus (plus (plus (plus (times 876 d.h8) (times 2584 d.h10)) (times 1056 d.h14)) (plus (times 2803 d.z4) (times 1560 d.hbad))) (plus (plus (plus (times 1124 ldiscB3) (times 1056 ldisc)) (times 764 ldiscOdd)) (plus (times 672 lDbHi) (times 1080 lDn)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-840,0,0,0,0,0,0,0,0,-6241⟩ d.nn
                  (plus (plus (plus (plus (times 12 d.h8) (times 208 d.h10)) (times 72 d.h14)) (plus (times 211 d.z4) (times 120 d.hbad))) (plus (plus (plus (times 68 ldiscB3) (times 72 ldisc)) (times 68 ldiscOdd)) (plus (times 24 lDbHi) (times 120 lDn)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-504,0,0,0,0,0,0,0,0,-5561⟩ d.nn
                (plus (plus (plus (plus (times 156 d.h8) (times 120 d.h10)) (times 48 d.h14)) (plus (times 24 d.z3) (times 139 d.z4))) (plus (plus (plus (times 72 d.hbad) (times 36 ldiscB3)) (times 48 ldisc)) (plus (times 36 ldiscOdd) (times 48 lDbHi)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,0,0,0,-1089⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h8) (times 32 d.h10)) (times 24 d.h14)) (plus (times 48 d.z3) (times 43 d.z4))) (plus (plus (plus (times 24 d.hbad) (times 16 ldiscB3)) (times 24 ldisc)) (plus (times 4 ldiscOdd) (times 36 lDbHi)))) (by decide) rfl
        · rcases d.ugap_x with lgap_x|lgap_x
          · exact reject ⟨0,0,0,0,0,0,-1176,0,0,0,0,0,0,0,0,-16577⟩ d.nn
              (plus (plus (plus (plus (times 192 d.h5) (times 444 d.h8)) (times 636 d.h10)) (plus (times 408 d.h12) (times 24 d.h14))) (plus (plus (plus (times 331 d.z4) (times 168 d.hbad)) (times 24 ldisc)) (plus (times 204 ldiscOdd) (times 48 lgap_x)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-8,0,-168,0,0,0,0,0,0,0,0,-2381⟩ d.nn
              (plus (plus (plus (times 60 d.h8) (times 84 d.h10)) (plus (times 56 d.h12) (times 47 d.z4))) (plus (plus (times 24 d.hbad) (times 28 ldiscOdd)) (times 24 lgap_x))) (by decide) rfl
        · rcases d.uDn with lDn|lDn|lDn|lDn|lDn|lDn
          · exact reject ⟨0,0,0,0,0,0,-13616,0,0,0,0,0,0,0,0,-82341⟩ d.nn
              (plus (plus (plus (plus (times 40748 d.h5) (times 4401 d.h10)) (times 20928 d.h14)) (plus (plus (times 5509 d.z1) (times 10263 d.z4)) (times 6 d.z5))) (plus (plus (plus (times 5946 d.hbad) (times 646 llin9)) (times 1467 ldiscB3)) (plus (times 20928 ldiscOdd) (times 13476 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-12,-9,-28,0,0,0,0,0,-2,0,0,-359⟩ d.nn
              (plus (plus (plus (times 4 d.h5) (times 12 d.h10)) (plus (times 2 d.h14) (times 7 d.z4))) (plus (plus (times 4 d.hbad) ldiscB3) (times 12 lDn))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-7202,0,-37920,0,0,0,0,0,0,0,0,-311297⟩ d.nn
              (plus (plus (plus (plus (times 14724 d.h5) (times 13296 d.h10)) (times 13296 d.h14)) (plus (times 16339 d.z4) (times 6 d.z5))) (plus (plus (plus (times 9418 d.hbad) (times 646 llin9)) (times 4432 ldiscB3)) (plus (times 13296 ldiscOdd) (times 8388 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-13,0,-126,0,0,0,0,0,0,0,0,-1492⟩ d.nn
              (plus (plus (plus (plus (times 42 d.h8) (times 21 d.h10)) (times 21 d.h14)) (plus (times 3 d.z3) (times 35 d.z4))) (plus (plus (times 18 d.hbad) (times 7 ldiscB3)) (plus (times 21 ldiscOdd) (times 7 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-16,0,-336,0,0,0,0,0,0,0,0,-3393⟩ d.nn
              (plus (plus (plus (plus (times 84 d.h8) (times 56 d.h10)) (times 56 d.h14)) (plus (times 36 d.z3) (times 91 d.z4))) (plus (plus (times 48 d.hbad) (times 28 ldiscB3)) (plus (times 56 ldiscOdd) (times 28 lDn)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-52,0,-504,0,0,0,0,0,0,0,0,-4883⟩ d.nn
              (plus (plus (plus (plus (times 84 d.h8) (times 84 d.h10)) (times 84 d.h14)) (plus (times 12 d.z3) (times 133 d.z4))) (plus (plus (times 72 d.hbad) (times 28 ldiscB3)) (plus (times 84 ldiscOdd) (times 56 lDn)))) (by decide) rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 41850000 in
lemma Cell12.close {y : Point} (d : Cell12 y) : False := by
  rcases d.ulin9 with llin9|llin9|llin9
  · rcases d.udiscOdd with ldiscOdd|ldiscOdd|ldiscOdd
    · rcases d.udisc with ldisc|ldisc
      · rcases d.uDbLo with lDbLo|lDbLo|lDbLo|lDbLo
        · exact reject ⟨0,0,0,0,-20,-14,-28,0,0,0,0,0,0,0,0,-393⟩ d.nn
            (plus (plus (plus (times 14 d.h10) (times 4 d.z3)) (times 7 d.z4)) (plus (times 4 d.hbad) (times 14 lDbLo))) (by decide) rfl
        · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
          · exact reject ⟨0,0,0,0,-48,0,-1008,0,0,0,0,0,0,0,0,-8701⟩ d.nn
              (plus (plus (plus (plus (times 60 d.h8) (times 462 d.h10)) (times 252 d.h12)) (plus (times 257 d.z4) (times 144 d.hbad))) (plus (plus (times 42 ldiscOdd) (times 126 ldisc)) (plus (times 168 lDbLo) (times 108 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-2,0,-112,0,0,0,0,0,-10,0,0,-1271⟩ d.nn
              (plus (plus (plus (plus (times 24 d.h8) (times 33 d.h10)) (times 18 d.h12)) (plus (times 10 d.h14) (times 30 d.z4))) (plus (plus (times 16 d.hbad) (times 3 ldiscOdd)) (plus (times 9 ldisc) (times 32 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-72,0,-336,0,0,0,0,0,0,0,0,-4415⟩ d.nn
              (plus (plus (plus (times 84 d.h8) (times 168 d.h10)) (plus (times 84 d.h12) (times 90 d.z3))) (plus (plus (times 91 d.z4) (times 48 d.hbad)) (plus (times 42 ldisc) (times 42 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-19,-14,-56,0,0,0,0,0,-7,0,0,-625⟩ d.nn
              (plus (plus (plus (times 14 d.h10) (times 7 d.h14)) d.z3) (plus (plus (times 14 d.z4) (times 8 d.hbad)) (times 14 lLcost))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,0,-12,0,-2033⟩ d.nn
            (plus (plus (plus (plus (times 48 d.h8) (times 69 d.h10)) (times 42 d.h12)) (plus (times 12 d.h15) (times 46 d.z4))) (plus (plus (times 24 d.hbad) (times 3 ldiscOdd)) (plus (times 21 ldisc) (times 18 lDbLo)))) (by decide) rfl
        · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
          · exact reject ⟨0,0,0,0,-11996,0,-197852,0,0,0,0,0,0,0,0,-1505601⟩ d.nn
              (plus (plus (plus (plus (times 117286 d.h10) (times 77692 d.h12)) (times 58393 d.z4)) (plus (times 8 d.z5) (times 33476 d.hbad))) (plus (plus (plus (times 1292 llin9) (times 374 ldiscOdd)) (times 38846 ldisc)) (plus (times 37724 lDbLo) (times 42212 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-2,0,-112,0,0,0,0,0,-10,0,0,-1271⟩ d.nn
              (plus (plus (plus (plus (times 24 d.h8) (times 33 d.h10)) (times 18 d.h12)) (plus (times 10 d.h14) (times 30 d.z4))) (plus (plus (times 16 d.hbad) (times 3 ldiscOdd)) (plus (times 9 ldisc) (times 32 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-72,0,-336,0,0,0,0,0,0,0,0,-4415⟩ d.nn
              (plus (plus (plus (times 84 d.h8) (times 168 d.h10)) (plus (times 84 d.h12) (times 90 d.z3))) (plus (plus (times 91 d.z4) (times 48 d.hbad)) (plus (times 42 ldisc) (times 42 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-19,-14,-56,0,0,0,0,0,-7,0,0,-625⟩ d.nn
              (plus (plus (plus (times 14 d.h10) (times 7 d.h14)) d.z3) (plus (plus (times 14 d.z4) (times 8 d.hbad)) (times 14 lLcost))) (by decide) rfl
      · rcases d.usPos with lsPos|lsPos
        · rcases d.uDbLo with lDbLo|lDbLo|lDbLo|lDbLo
          · exact reject ⟨0,0,0,0,-20,-14,-28,0,0,0,0,0,0,0,0,-393⟩ d.nn
              (plus (plus (plus (times 14 d.h10) (times 4 d.z3)) (times 7 d.z4)) (plus (times 4 d.hbad) (times 14 lDbLo))) (by decide) rfl
          · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
            · exact reject ⟨0,0,0,0,0,0,-1008,0,0,0,0,0,0,0,0,-5731⟩ d.nn
                (plus (plus (plus (plus (times 60 d.h8) (times 288 d.h10)) (times 48 d.h12)) (plus (plus (times 48 d.h14) (times 48 d.z2)) (times 257 d.z4))) (plus (plus (plus (times 144 d.hbad) (times 168 ldiscOdd)) (times 204 lsPos)) (plus (times 168 lDbLo) (times 108 lLcost)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-144,0,-840,0,0,0,0,0,0,-24,0,-8659⟩ d.nn
                (plus (plus (plus (plus (times 132 d.h8) (times 120 d.h10)) (times 12 d.h12)) (plus (times 144 d.h14) (times 24 d.h15))) (plus (plus (plus (times 12 d.z2) (times 221 d.z4)) (times 120 d.hbad)) (plus (times 132 ldisc) (times 288 lLcost)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-31,0,-112,0,0,0,0,0,0,0,0,-991⟩ d.nn
                (plus (plus (plus (plus (times 21 d.h10) (times 7 d.h12)) (times 21 d.h14)) (plus (times 7 d.z2) (times 9 d.z3))) (plus (plus (plus (times 28 d.z4) (times 16 d.hbad)) (times 14 ldisc)) (plus (times 14 lDbLo) (times 14 lLcost)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-19,-14,-56,0,0,0,0,0,-7,0,0,-625⟩ d.nn
                (plus (plus (plus (times 14 d.h10) (times 7 d.h14)) d.z3) (plus (plus (times 14 d.z4) (times 8 d.hbad)) (times 14 lLcost))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-84,0,0,0,0,0,0,-6,0,-733⟩ d.nn
              (plus (plus (plus (times 24 d.h8) (times 24 d.h10)) (plus (times 6 d.h15) (times 23 d.z4))) (plus (plus (times 12 d.hbad) (times 12 ldiscOdd)) (plus (times 21 lsPos) (times 9 lDbLo)))) (by decide) rfl
          · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
            · exact reject ⟨0,0,0,0,0,0,-197852,0,0,0,0,0,0,0,0,-564723⟩ d.nn
                (plus (plus (plus (plus (times 66444 d.h10) (times 11996 d.h12)) (times 11996 d.h14)) (plus (plus (times 11996 d.z2) (times 58393 d.z4)) (times 8 d.z5))) (plus (plus (plus (times 33476 d.hbad) (times 1292 llin9)) (times 39220 ldiscOdd)) (plus (plus (times 65696 lsPos) (times 37724 lDbLo)) (times 42212 lLcost)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-144,0,-840,0,0,0,0,0,0,-24,0,-8659⟩ d.nn
                (plus (plus (plus (plus (times 132 d.h8) (times 120 d.h10)) (times 12 d.h12)) (plus (times 144 d.h14) (times 24 d.h15))) (plus (plus (plus (times 12 d.z2) (times 221 d.z4)) (times 120 d.hbad)) (plus (times 132 ldisc) (times 288 lLcost)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-264,0,-840,0,0,0,0,0,0,0,0,-9431⟩ d.nn
                (plus (plus (plus (plus (times 84 d.h8) (times 168 d.h10)) (times 84 d.h12)) (plus (times 168 d.h14) (times 84 d.z2))) (plus (plus (plus (times 288 d.z3) (times 217 d.z4)) (times 120 d.hbad)) (plus (times 84 ldisc) (times 168 lLcost)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-19,-14,-56,0,0,0,0,0,-7,0,0,-625⟩ d.nn
                (plus (plus (plus (times 14 d.h10) (times 7 d.h14)) d.z3) (plus (plus (times 14 d.z4) (times 8 d.hbad)) (times 14 lLcost))) (by decide) rfl
        · rcases d.uDbLo with lDbLo|lDbLo|lDbLo|lDbLo
          · exact reject ⟨0,0,0,0,-18,0,-84,0,0,0,0,0,-12,0,0,-1165⟩ d.nn
              (plus (plus (plus (times 24 d.h8) (times 18 d.h10)) (plus (times 12 d.h14) (times 12 d.z3))) (plus (plus (times 23 d.z4) (times 12 d.hbad)) (plus (times 6 lsPos) (times 18 lDbLo)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-107739,0,0,0,0,0,0,0,0,-1540633⟩ d.nn
              (plus (plus (plus (plus (times 60585 d.h8) (times 53472 d.h10)) (times 10542 d.h14)) (plus (plus (times 52076 d.z4) (times 18 d.z5)) (times 27117 d.hbad))) (plus (plus (plus (times 2907 llin9) (times 21465 ldiscOdd)) (times 10542 ldisc)) (plus (times 21465 lsPos) (times 17718 lDbLo)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-840,0,0,0,0,0,-12,0,0,-10109⟩ d.nn
              (plus (plus (plus (plus (times 300 d.h8) (times 216 d.h10)) (times 60 d.h14)) (plus (times 235 d.z4) (times 120 d.hbad))) (plus (plus (times 84 ldiscOdd) (times 48 ldisc)) (plus (times 84 lsPos) (times 60 lDbLo)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-78504,0,0,0,0,0,0,0,0,-2929855⟩ d.nn
              (plus (plus (plus (plus (times 193188 d.h8) (times 143440 d.h10)) (times 32600 d.h14)) (plus (plus (times 142885 d.z4) (times 96 d.z5)) (times 73752 d.hbad))) (plus (plus (plus (times 15504 llin9) (times 55420 ldiscOdd)) (times 32600 ldisc)) (plus (times 67232 lsPos) (times 35436 lDbLo)))) (by decide) rfl
    · exact reject ⟨0,0,0,0,-8,0,-168,0,0,0,0,0,0,0,0,-2547⟩ d.nn
        (plus (plus (plus (times 84 d.h8) (times 84 d.h10)) (plus (times 56 d.h12) (times 24 d.z3))) (plus (plus (times 49 d.z4) (times 24 d.hbad)) (times 28 ldiscOdd))) (by decide) rfl
    · rcases d.uDbLo with lDbLo|lDbLo|lDbLo|lDbLo
      · exact reject ⟨0,0,0,0,-20,-14,-28,0,0,0,0,0,0,0,0,-393⟩ d.nn
          (plus (plus (plus (times 14 d.h10) (times 4 d.z3)) (times 7 d.z4)) (plus (times 4 d.hbad) (times 14 lDbLo))) (by decide) rfl
      · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
        · exact reject ⟨0,0,0,0,-132,0,-1008,0,0,0,0,0,0,0,0,-7903⟩ d.nn
            (plus (plus (plus (plus (times 60 d.h8) (times 84 d.h10)) (times 84 d.h12)) (plus (times 252 d.h14) (times 84 d.z2))) (plus (plus (plus (times 257 d.z4) (times 144 d.hbad)) (times 168 ldiscOdd)) (plus (times 168 lDbLo) (times 108 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-4,0,-56,0,0,0,0,0,-5,0,0,-607⟩ d.nn
            (plus (plus (plus (plus (times 12 d.h8) (times 3 d.h10)) (times 3 d.h12)) (plus (times 14 d.h14) (times 3 d.z2))) (plus (plus (times 15 d.z4) (times 8 d.hbad)) (plus (times 6 ldiscOdd) (times 16 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-39,0,-252,0,0,0,0,0,0,0,0,-2582⟩ d.nn
            (plus (plus (plus (plus (times 48 d.h8) (times 24 d.h10)) (times 24 d.h12)) (plus (times 63 d.h14) (times 24 d.z2))) (plus (plus (plus (times 67 d.z4) (times 36 d.hbad)) (times 39 ldiscOdd)) (plus (times 30 lDbLo) (times 9 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-19,-14,-56,0,0,0,0,0,-7,0,0,-625⟩ d.nn
            (plus (plus (plus (times 14 d.h10) (times 7 d.h14)) d.z3) (plus (plus (times 14 d.z4) (times 8 d.hbad)) (times 14 lLcost))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-3,0,-84,0,0,0,0,0,0,-6,0,-946⟩ d.nn
          (plus (plus (plus (plus (times 24 d.h8) (times 3 d.h10)) (times 9 d.h12)) (plus (times 21 d.h14) (times 6 d.h15))) (plus (plus (plus (times 9 d.z2) (times 23 d.z4)) (times 12 d.hbad)) (plus (times 12 ldiscOdd) (times 9 lDbLo)))) (by decide) rfl
      · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
        · exact reject ⟨0,0,0,0,-12744,0,-197852,0,0,0,0,0,0,0,0,-1234427⟩ d.nn
            (plus (plus (plus (plus (times 748 d.h10) (times 38472 d.h12)) (times 77692 d.h14)) (plus (plus (times 38472 d.z2) (times 58393 d.z4)) (times 8 d.z5))) (plus (plus (plus (times 33476 d.hbad) (times 1292 llin9)) (times 39220 ldiscOdd)) (plus (times 37724 lDbLo) (times 42212 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-4,0,-56,0,0,0,0,0,-5,0,0,-607⟩ d.nn
            (plus (plus (plus (plus (times 12 d.h8) (times 3 d.h10)) (times 3 d.h12)) (plus (times 14 d.h14) (times 3 d.z2))) (plus (plus (times 15 d.z4) (times 8 d.hbad)) (plus (times 6 ldiscOdd) (times 16 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-72,0,-336,0,0,0,0,0,0,0,0,-4121⟩ d.nn
            (plus (plus (plus (plus (times 84 d.h8) (times 42 d.h10)) (times 42 d.h12)) (plus (times 84 d.h14) (times 42 d.z2))) (plus (plus (plus (times 90 d.z3) (times 91 d.z4)) (times 48 d.hbad)) (plus (times 42 ldiscOdd) (times 42 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-19,-14,-56,0,0,0,0,0,-7,0,0,-625⟩ d.nn
            (plus (plus (plus (times 14 d.h10) (times 7 d.h14)) d.z3) (plus (plus (times 14 d.z4) (times 8 d.hbad)) (times 14 lLcost))) (by decide) rfl
  · rcases d.udiscOdd with ldiscOdd|ldiscOdd|ldiscOdd
    · rcases d.udisc with ldisc|ldisc
      · rcases d.uDbLo with lDbLo|lDbLo|lDbLo|lDbLo
        · exact reject ⟨0,0,0,0,-20,-14,-28,0,0,0,0,0,0,0,0,-393⟩ d.nn
            (plus (plus (plus (times 14 d.h10) (times 4 d.z3)) (times 7 d.z4)) (plus (times 4 d.hbad) (times 14 lDbLo))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-615,0,-343,0,0,0,0,0,0,0,0,-45866⟩ d.nn
            (plus (plus (plus (plus (times 2100 d.h8) (times 2970 d.h10)) (times 1620 d.h12)) (plus (times 1700 d.z4) d.z5)) (plus (plus (plus (times 885 d.hbad) (times 323 llin9)) (times 270 ldiscOdd)) (plus (times 810 ldisc) (times 570 lDbLo)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,0,-12,0,-2033⟩ d.nn
            (plus (plus (plus (plus (times 48 d.h8) (times 69 d.h10)) (times 42 d.h12)) (plus (times 12 d.h15) (times 46 d.z4))) (plus (plus (times 24 d.hbad) (times 3 ldiscOdd)) (plus (times 21 ldisc) (times 18 lDbLo)))) (by decide) rfl
        · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
          · exact reject ⟨0,0,0,0,-8490,0,-153146,0,0,0,0,0,0,0,0,-1176552⟩ d.nn
              (plus (plus (plus (plus (times 82455 d.h10) (times 54630 d.h12)) (times 41165 d.z4)) (plus (times 2 d.z5) (times 23550 d.hbad))) (plus (plus (plus (times 646 llin9) (times 255 ldiscOdd)) (times 27315 ldisc)) (plus (times 26550 lDbLo) (times 29610 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-2,0,-112,0,0,0,0,0,-10,0,0,-1271⟩ d.nn
              (plus (plus (plus (plus (times 24 d.h8) (times 33 d.h10)) (times 18 d.h12)) (plus (times 10 d.h14) (times 30 d.z4))) (plus (plus (times 16 d.hbad) (times 3 ldiscOdd)) (plus (times 9 ldisc) (times 32 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-72,0,-336,0,0,0,0,0,0,0,0,-4415⟩ d.nn
              (plus (plus (plus (times 84 d.h8) (times 168 d.h10)) (plus (times 84 d.h12) (times 90 d.z3))) (plus (plus (times 91 d.z4) (times 48 d.hbad)) (plus (times 42 ldisc) (times 42 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-19,-14,-56,0,0,0,0,0,-7,0,0,-625⟩ d.nn
              (plus (plus (plus (times 14 d.h10) (times 7 d.h14)) d.z3) (plus (plus (times 14 d.z4) (times 8 d.hbad)) (times 14 lLcost))) (by decide) rfl
      · rcases d.usPos with lsPos|lsPos
        · rcases d.uDbLo with lDbLo|lDbLo|lDbLo|lDbLo
          · exact reject ⟨0,0,0,0,-20,-14,-28,0,0,0,0,0,0,0,0,-393⟩ d.nn
              (plus (plus (plus (times 14 d.h10) (times 4 d.z3)) (times 7 d.z4)) (plus (times 4 d.hbad) (times 14 lDbLo))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-343,0,0,0,0,0,0,0,0,-29531⟩ d.nn
              (plus (plus (plus (plus (times 2100 d.h8) (times 1545 d.h10)) (times 615 d.h12)) (plus (plus (times 615 d.h14) (times 615 d.z2)) (times 1700 d.z4))) (plus (plus (plus d.z5 (times 885 d.hbad)) (times 323 llin9)) (plus (plus (times 1080 ldiscOdd) (times 1005 lsPos)) (times 570 lDbLo)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-84,0,0,0,0,0,0,-6,0,-733⟩ d.nn
              (plus (plus (plus (times 24 d.h8) (times 24 d.h10)) (plus (times 6 d.h15) (times 23 d.z4))) (plus (plus (times 12 d.hbad) (times 12 ldiscOdd)) (plus (times 21 lsPos) (times 9 lDbLo)))) (by decide) rfl
          · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
            · exact reject ⟨0,0,0,0,0,0,-153146,0,0,0,0,0,0,0,0,-515457⟩ d.nn
                (plus (plus (plus (plus (times 46650 d.h10) (times 8490 d.h12)) (times 8490 d.h14)) (plus (plus (times 8490 d.z2) (times 41165 d.z4)) (times 2 d.z5))) (plus (plus (plus (times 23550 d.hbad) (times 646 llin9)) (times 27570 ldiscOdd)) (plus (plus (times 46140 lsPos) (times 26550 lDbLo)) (times 29610 lLcost)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-144,0,-840,0,0,0,0,0,0,-24,0,-8659⟩ d.nn
                (plus (plus (plus (plus (times 132 d.h8) (times 120 d.h10)) (times 12 d.h12)) (plus (times 144 d.h14) (times 24 d.h15))) (plus (plus (plus (times 12 d.z2) (times 221 d.z4)) (times 120 d.hbad)) (plus (times 132 ldisc) (times 288 lLcost)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-264,0,-840,0,0,0,0,0,0,0,0,-9431⟩ d.nn
                (plus (plus (plus (plus (times 84 d.h8) (times 168 d.h10)) (times 84 d.h12)) (plus (times 168 d.h14) (times 84 d.z2))) (plus (plus (plus (times 288 d.z3) (times 217 d.z4)) (times 120 d.hbad)) (plus (times 84 ldisc) (times 168 lLcost)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-19,-14,-56,0,0,0,0,0,-7,0,0,-625⟩ d.nn
                (plus (plus (plus (times 14 d.h10) (times 7 d.h14)) d.z3) (plus (plus (times 14 d.z4) (times 8 d.hbad)) (times 14 lLcost))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-2884,0,0,0,0,0,0,0,0,-235767⟩ d.nn
            (plus (plus (plus (plus (times 13716 d.h8) (times 8124 d.h10)) (times 1020 d.h14)) (plus (plus (times 3636 d.z3) (times 7621 d.z4)) (times 4 d.z5))) (plus (plus (plus (times 3756 d.hbad) (times 1292 llin9)) (times 3552 ldiscOdd)) (plus (times 1020 ldisc) (times 3552 lsPos)))) (by decide) rfl
    · exact reject ⟨0,0,0,0,-8,0,-168,0,0,0,0,0,0,0,0,-2547⟩ d.nn
        (plus (plus (plus (times 84 d.h8) (times 84 d.h10)) (plus (times 56 d.h12) (times 24 d.z3))) (plus (plus (times 49 d.z4) (times 24 d.hbad)) (times 28 ldiscOdd))) (by decide) rfl
    · rcases d.uDbLo with lDbLo|lDbLo|lDbLo|lDbLo
      · exact reject ⟨0,0,0,0,-20,-14,-28,0,0,0,0,0,0,0,0,-393⟩ d.nn
          (plus (plus (plus (times 14 d.h10) (times 4 d.z3)) (times 7 d.z4)) (plus (times 4 d.hbad) (times 14 lDbLo))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-1155,0,-343,0,0,0,0,0,0,0,0,-40736⟩ d.nn
          (plus (plus (plus (plus (times 2100 d.h8) (times 540 d.h10)) (times 540 d.h12)) (plus (plus (times 1620 d.h14) (times 540 d.z2)) (times 1700 d.z4))) (plus (plus (plus d.z5 (times 885 d.hbad)) (times 323 llin9)) (plus (times 1080 ldiscOdd) (times 570 lDbLo)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-3,0,-84,0,0,0,0,0,0,-6,0,-946⟩ d.nn
          (plus (plus (plus (plus (times 24 d.h8) (times 3 d.h10)) (times 9 d.h12)) (plus (times 21 d.h14) (times 6 d.h15))) (plus (plus (plus (times 9 d.z2) (times 23 d.z4)) (times 12 d.hbad)) (plus (times 12 ldiscOdd) (times 9 lDbLo)))) (by decide) rfl
      · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
        · exact reject ⟨0,0,0,0,-9000,0,-153146,0,0,0,0,0,0,0,0,-985857⟩ d.nn
            (plus (plus (plus (plus (times 510 d.h10) (times 27060 d.h12)) (times 54630 d.h14)) (plus (plus (times 27060 d.z2) (times 41165 d.z4)) (times 2 d.z5))) (plus (plus (plus (times 23550 d.hbad) (times 646 llin9)) (times 27570 ldiscOdd)) (plus (times 26550 lDbLo) (times 29610 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-4,0,-56,0,0,0,0,0,-5,0,0,-607⟩ d.nn
            (plus (plus (plus (plus (times 12 d.h8) (times 3 d.h10)) (times 3 d.h12)) (plus (times 14 d.h14) (times 3 d.z2))) (plus (plus (times 15 d.z4) (times 8 d.hbad)) (plus (times 6 ldiscOdd) (times 16 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-72,0,-336,0,0,0,0,0,0,0,0,-4121⟩ d.nn
            (plus (plus (plus (plus (times 84 d.h8) (times 42 d.h10)) (times 42 d.h12)) (plus (times 84 d.h14) (times 42 d.z2))) (plus (plus (plus (times 90 d.z3) (times 91 d.z4)) (times 48 d.hbad)) (plus (times 42 ldiscOdd) (times 42 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-19,-14,-56,0,0,0,0,0,-7,0,0,-625⟩ d.nn
            (plus (plus (plus (times 14 d.h10) (times 7 d.h14)) d.z3) (plus (plus (times 14 d.z4) (times 8 d.hbad)) (times 14 lLcost))) (by decide) rfl
  · rcases d.udiscOdd with ldiscOdd|ldiscOdd|ldiscOdd
    · rcases d.udisc with ldisc|ldisc
      · rcases d.uDbLo with lDbLo|lDbLo|lDbLo|lDbLo
        · exact reject ⟨0,0,0,0,-20,-14,-28,0,0,0,0,0,0,0,0,-393⟩ d.nn
            (plus (plus (plus (times 14 d.h10) (times 4 d.z3)) (times 7 d.z4)) (plus (times 4 d.hbad) (times 14 lDbLo))) (by decide) rfl
        · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
          · exact reject ⟨0,0,0,0,-48,0,-1008,0,0,0,0,0,0,0,0,-8701⟩ d.nn
              (plus (plus (plus (plus (times 60 d.h8) (times 462 d.h10)) (times 252 d.h12)) (plus (times 257 d.z4) (times 144 d.hbad))) (plus (plus (times 42 ldiscOdd) (times 126 ldisc)) (plus (times 168 lDbLo) (times 108 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-2,0,-112,0,0,0,0,0,-10,0,0,-1271⟩ d.nn
              (plus (plus (plus (plus (times 24 d.h8) (times 33 d.h10)) (times 18 d.h12)) (plus (times 10 d.h14) (times 30 d.z4))) (plus (plus (times 16 d.hbad) (times 3 ldiscOdd)) (plus (times 9 ldisc) (times 32 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-72,0,-336,0,0,0,0,0,0,0,0,-4415⟩ d.nn
              (plus (plus (plus (times 84 d.h8) (times 168 d.h10)) (plus (times 84 d.h12) (times 90 d.z3))) (plus (plus (times 91 d.z4) (times 48 d.hbad)) (plus (times 42 ldisc) (times 42 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-19,-14,-56,0,0,0,0,0,-7,0,0,-625⟩ d.nn
              (plus (plus (plus (times 14 d.h10) (times 7 d.h14)) d.z3) (plus (plus (times 14 d.z4) (times 8 d.hbad)) (times 14 lLcost))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,0,-12,0,-2033⟩ d.nn
            (plus (plus (plus (plus (times 48 d.h8) (times 69 d.h10)) (times 42 d.h12)) (plus (times 12 d.h15) (times 46 d.z4))) (plus (plus (times 24 d.hbad) (times 3 ldiscOdd)) (plus (times 21 ldisc) (times 18 lDbLo)))) (by decide) rfl
        · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
          · exact reject ⟨0,0,0,0,-7382,0,-104784,0,0,0,0,0,0,0,0,-809350⟩ d.nn
              (plus (plus (plus (plus (times 65839 d.h10) (times 43734 d.h12)) (times 33055 d.z4)) (plus (times 6 d.z5) (times 18970 d.hbad))) (plus (plus (plus (times 646 llin9) (times 119 ldiscOdd)) (times 21867 ldisc)) (plus (times 21510 lDbLo) (times 22938 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-2,0,-112,0,0,0,0,0,-10,0,0,-1271⟩ d.nn
              (plus (plus (plus (plus (times 24 d.h8) (times 33 d.h10)) (times 18 d.h12)) (plus (times 10 d.h14) (times 30 d.z4))) (plus (plus (times 16 d.hbad) (times 3 ldiscOdd)) (plus (times 9 ldisc) (times 32 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-72,0,-336,0,0,0,0,0,0,0,0,-4415⟩ d.nn
              (plus (plus (plus (times 84 d.h8) (times 168 d.h10)) (plus (times 84 d.h12) (times 90 d.z3))) (plus (plus (times 91 d.z4) (times 48 d.hbad)) (plus (times 42 ldisc) (times 42 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-19,-14,-56,0,0,0,0,0,-7,0,0,-625⟩ d.nn
              (plus (plus (plus (times 14 d.h10) (times 7 d.h14)) d.z3) (plus (plus (times 14 d.z4) (times 8 d.hbad)) (times 14 lLcost))) (by decide) rfl
      · rcases d.usPos with lsPos|lsPos
        · rcases d.uDbLo with lDbLo|lDbLo|lDbLo|lDbLo
          · exact reject ⟨0,0,0,0,-20,-14,-28,0,0,0,0,0,0,0,0,-393⟩ d.nn
              (plus (plus (plus (times 14 d.h10) (times 4 d.z3)) (times 7 d.z4)) (plus (times 4 d.hbad) (times 14 lDbLo))) (by decide) rfl
          · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
            · exact reject ⟨0,0,0,0,0,0,-1008,0,0,0,0,0,0,0,0,-5731⟩ d.nn
                (plus (plus (plus (plus (times 60 d.h8) (times 288 d.h10)) (times 48 d.h12)) (plus (plus (times 48 d.h14) (times 48 d.z2)) (times 257 d.z4))) (plus (plus (plus (times 144 d.hbad) (times 168 ldiscOdd)) (times 204 lsPos)) (plus (times 168 lDbLo) (times 108 lLcost)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-144,0,-840,0,0,0,0,0,0,-24,0,-8659⟩ d.nn
                (plus (plus (plus (plus (times 132 d.h8) (times 120 d.h10)) (times 12 d.h12)) (plus (times 144 d.h14) (times 24 d.h15))) (plus (plus (plus (times 12 d.z2) (times 221 d.z4)) (times 120 d.hbad)) (plus (times 132 ldisc) (times 288 lLcost)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-31,0,-112,0,0,0,0,0,0,0,0,-991⟩ d.nn
                (plus (plus (plus (plus (times 21 d.h10) (times 7 d.h12)) (times 21 d.h14)) (plus (times 7 d.z2) (times 9 d.z3))) (plus (plus (plus (times 28 d.z4) (times 16 d.hbad)) (times 14 ldisc)) (plus (times 14 lDbLo) (times 14 lLcost)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-19,-14,-56,0,0,0,0,0,-7,0,0,-625⟩ d.nn
                (plus (plus (plus (times 14 d.h10) (times 7 d.h14)) d.z3) (plus (plus (times 14 d.z4) (times 8 d.hbad)) (times 14 lLcost))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-84,0,0,0,0,0,0,-6,0,-733⟩ d.nn
              (plus (plus (plus (times 24 d.h8) (times 24 d.h10)) (plus (times 6 d.h15) (times 23 d.z4))) (plus (plus (times 12 d.hbad) (times 12 ldiscOdd)) (plus (times 21 lsPos) (times 9 lDbLo)))) (by decide) rfl
          · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
            · exact reject ⟨0,0,0,0,0,0,-104784,0,0,0,0,0,0,0,0,-285379⟩ d.nn
                (plus (plus (plus (plus (times 36590 d.h10) (times 7382 d.h12)) (times 7382 d.h14)) (plus (plus (times 7382 d.z2) (times 33055 d.z4)) (times 6 d.z5))) (plus (plus (plus (times 18970 d.hbad) (times 646 llin9)) (times 21986 ldiscOdd)) (plus (plus (times 36352 lsPos) (times 21510 lDbLo)) (times 22938 lLcost)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-144,0,-840,0,0,0,0,0,0,-24,0,-8659⟩ d.nn
                (plus (plus (plus (plus (times 132 d.h8) (times 120 d.h10)) (times 12 d.h12)) (plus (times 144 d.h14) (times 24 d.h15))) (plus (plus (plus (times 12 d.z2) (times 221 d.z4)) (times 120 d.hbad)) (plus (times 132 ldisc) (times 288 lLcost)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-264,0,-840,0,0,0,0,0,0,0,0,-9431⟩ d.nn
                (plus (plus (plus (plus (times 84 d.h8) (times 168 d.h10)) (times 84 d.h12)) (plus (times 168 d.h14) (times 84 d.z2))) (plus (plus (plus (times 288 d.z3) (times 217 d.z4)) (times 120 d.hbad)) (plus (times 84 ldisc) (times 168 lLcost)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-19,-14,-56,0,0,0,0,0,-7,0,0,-625⟩ d.nn
                (plus (plus (plus (times 14 d.h10) (times 7 d.h14)) d.z3) (plus (plus (times 14 d.z4) (times 8 d.hbad)) (times 14 lLcost))) (by decide) rfl
        · rcases d.uDbLo with lDbLo|lDbLo|lDbLo|lDbLo
          · exact reject ⟨0,0,0,0,-18,0,-84,0,0,0,0,0,-12,0,0,-1165⟩ d.nn
              (plus (plus (plus (times 24 d.h8) (times 18 d.h10)) (plus (times 12 d.h14) (times 12 d.z3))) (plus (plus (times 23 d.z4) (times 12 d.hbad)) (plus (times 6 lsPos) (times 18 lDbLo)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-147408,0,0,0,0,0,0,0,0,-1815747⟩ d.nn
              (plus (plus (plus (plus (times 59124 d.h8) (times 56320 d.h10)) (times 10904 d.h14)) (plus (plus (times 55497 d.z4) (times 12 d.z5)) (times 29060 d.hbad))) (plus (plus (plus (times 1292 llin9) (times 22708 ldiscOdd)) (times 10904 ldisc)) (plus (times 22708 lsPos) (times 20856 lDbLo)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-840,0,0,0,0,0,-12,0,0,-10109⟩ d.nn
              (plus (plus (plus (plus (times 300 d.h8) (times 216 d.h10)) (times 60 d.h14)) (plus (times 235 d.z4) (times 120 d.hbad))) (plus (plus (times 84 ldiscOdd) (times 48 ldisc)) (plus (times 84 lsPos) (times 60 lDbLo)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-151656,0,0,0,0,0,0,0,0,-2595589⟩ d.nn
              (plus (plus (plus (plus (times 121788 d.h8) (times 100144 d.h10)) (times 22760 d.h14)) (plus (plus (times 102935 d.z4) (times 48 d.z5)) (times 53672 d.hbad))) (plus (plus (plus (times 5168 llin9) (times 38692 ldiscOdd)) (times 22760 ldisc)) (plus (times 49120 lsPos) (times 31284 lDbLo)))) (by decide) rfl
    · exact reject ⟨0,0,0,0,-8,0,-168,0,0,0,0,0,0,0,0,-2547⟩ d.nn
        (plus (plus (plus (times 84 d.h8) (times 84 d.h10)) (plus (times 56 d.h12) (times 24 d.z3))) (plus (plus (times 49 d.z4) (times 24 d.hbad)) (times 28 ldiscOdd))) (by decide) rfl
    · rcases d.uDbLo with lDbLo|lDbLo|lDbLo|lDbLo
      · exact reject ⟨0,0,0,0,-20,-14,-28,0,0,0,0,0,0,0,0,-393⟩ d.nn
          (plus (plus (plus (times 14 d.h10) (times 4 d.z3)) (times 7 d.z4)) (plus (times 4 d.hbad) (times 14 lDbLo))) (by decide) rfl
      · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
        · exact reject ⟨0,0,0,0,-132,0,-1008,0,0,0,0,0,0,0,0,-7903⟩ d.nn
            (plus (plus (plus (plus (times 60 d.h8) (times 84 d.h10)) (times 84 d.h12)) (plus (times 252 d.h14) (times 84 d.z2))) (plus (plus (plus (times 257 d.z4) (times 144 d.hbad)) (times 168 ldiscOdd)) (plus (times 168 lDbLo) (times 108 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-4,0,-56,0,0,0,0,0,-5,0,0,-607⟩ d.nn
            (plus (plus (plus (plus (times 12 d.h8) (times 3 d.h10)) (times 3 d.h12)) (plus (times 14 d.h14) (times 3 d.z2))) (plus (plus (times 15 d.z4) (times 8 d.hbad)) (plus (times 6 ldiscOdd) (times 16 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-39,0,-252,0,0,0,0,0,0,0,0,-2582⟩ d.nn
            (plus (plus (plus (plus (times 48 d.h8) (times 24 d.h10)) (times 24 d.h12)) (plus (times 63 d.h14) (times 24 d.z2))) (plus (plus (plus (times 67 d.z4) (times 36 d.hbad)) (times 39 ldiscOdd)) (plus (times 30 lDbLo) (times 9 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-19,-14,-56,0,0,0,0,0,-7,0,0,-625⟩ d.nn
            (plus (plus (plus (times 14 d.h10) (times 7 d.h14)) d.z3) (plus (plus (times 14 d.z4) (times 8 d.hbad)) (times 14 lLcost))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-3,0,-84,0,0,0,0,0,0,-6,0,-946⟩ d.nn
          (plus (plus (plus (plus (times 24 d.h8) (times 3 d.h10)) (times 9 d.h12)) (plus (times 21 d.h14) (times 6 d.h15))) (plus (plus (plus (times 9 d.z2) (times 23 d.z4)) (times 12 d.hbad)) (plus (times 12 ldiscOdd) (times 9 lDbLo)))) (by decide) rfl
      · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
        · exact reject ⟨0,0,0,0,-7620,0,-104784,0,0,0,0,0,0,0,0,-656519⟩ d.nn
            (plus (plus (plus (plus (times 238 d.h10) (times 21748 d.h12)) (times 43734 d.h14)) (plus (plus (times 21748 d.z2) (times 33055 d.z4)) (times 6 d.z5))) (plus (plus (plus (times 18970 d.hbad) (times 646 llin9)) (times 21986 ldiscOdd)) (plus (times 21510 lDbLo) (times 22938 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-4,0,-56,0,0,0,0,0,-5,0,0,-607⟩ d.nn
            (plus (plus (plus (plus (times 12 d.h8) (times 3 d.h10)) (times 3 d.h12)) (plus (times 14 d.h14) (times 3 d.z2))) (plus (plus (times 15 d.z4) (times 8 d.hbad)) (plus (times 6 ldiscOdd) (times 16 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-72,0,-336,0,0,0,0,0,0,0,0,-4121⟩ d.nn
            (plus (plus (plus (plus (times 84 d.h8) (times 42 d.h10)) (times 42 d.h12)) (plus (times 84 d.h14) (times 42 d.z2))) (plus (plus (plus (times 90 d.z3) (times 91 d.z4)) (times 48 d.hbad)) (plus (times 42 ldiscOdd) (times 42 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-19,-14,-56,0,0,0,0,0,-7,0,0,-625⟩ d.nn
            (plus (plus (plus (times 14 d.h10) (times 7 d.h14)) d.z3) (plus (plus (times 14 d.z4) (times 8 d.hbad)) (times 14 lLcost))) (by decide) rfl


end Grid
end ELong

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Empty.SmallReturn

lemma finish_b {b q : ℕ} (pq : q.Prime) (pb : b.Prime) (hqb : q < b)
    {P Q e z M : ℕ} (hp : (q:ℤ)^e ∣ (P:ℤ)-Q)
    (hb : (b:ℤ)^z ∣ (P:ℤ)-Q) (hn : P ≠ Q)
    (hs : P+Q ≤ M) : b^z*q^e ≤ M := by
  have h1 := ((Nat.coprime_primes pb pq).mpr hqb.ne').pow_left z
  have h2 := h1.pow_right e
  have hd : b^z*q^e ∣ ((P:ℤ)-Q).natAbs := by
    apply h2.mul_dvd_of_dvd_of_dvd
    · rw [← Int.natCast_dvd_natCast,Int.dvd_natAbs,Nat.cast_pow]
      exact hb
    · rw [← Int.natCast_dvd_natCast,Int.dvd_natAbs,Nat.cast_pow]
      exact hp
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega : (P:ℤ)-Q ≠ 0)) hd
  omega

set_option maxHeartbeats 3500000 in
lemma same {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 2 1)
    (hr : q^(min α β) ∣ b-a) (hc : β ≤ α) (hb : b ∣ row a) (pb : b.Prime) :
    b^2*(min ((q^i)) ((q^α)^2*(q^β)^2)) ≤ 2^8*(max (a*b^3*T) (a^3*b^2*L)) := by
  let e := min (i) (α*2+β*2)
  have hqe : q^e = min ((q^i)) ((q^α)^2*(q^β)^2) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine finish_b d.pq pb (d.hqa.trans d.hab) (P:=2*b^2*L+a*L+3*a*b^2*L+a*b^3*T+2*a^2*L+2*a^2*b^2*L+3*a^3*L+a^3*b^2*L+2*a^4*L+a^5*L)
    (Q:=2*b*L+4*a*b*L+6*a^2*b*L+4*a^3*b*L+2*a^4*b*L) ?_ ?_ ?_ ?_
  · let W := (b:ℤ)-a
    let S := (a:ℤ)^2+a+1
    have hw : (q:ℤ)^β ∣ W := by
      rw [min_eq_right hc] at hr
      unfold W
      rw [← Nat.cast_sub d.hab.le]
      exact_mod_cast hr
    have hs : (q:ℤ)^α ∣ S := by
      have h := d.hA
      unfold row at h
      unfold S
      exact_mod_cast h
    have he : (L:ℤ)=(a:ℤ)^2*(b:ℤ)^1*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^2*(b:ℤ)^1*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 0 1 i e
        ((a:ℤ)+2*W-W^2-W^2*(a:ℤ)-S*W^2-S*W^2*(a:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 2 2 0 i e
        (-(T:ℤ)-(T:ℤ)*(a:ℤ)+W*(T:ℤ)*(a:ℤ)+S*(T:ℤ)) (by unfold e;omega)) using 1
    unfold S W
    ring
  · have hB : (b:ℤ) ∣ (a:ℤ)^2+a+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 2 0 ((a:ℤ)*(L:ℤ))) (dvd_add (Interpolation.extra hB 2 1 (-2*(L:ℤ)-2*(a:ℤ)*(L:ℤ)-2*(a:ℤ)^2*(L:ℤ))) (dvd_mul_right ((b:ℤ)^2) (2*(L:ℤ)+3*(a:ℤ)*(L:ℤ)+2*(a:ℤ)^2*(L:ℤ)+(a:ℤ)^3*(L:ℤ)+(b:ℤ)*(a:ℤ)*(T:ℤ)))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      2*b^2*L+a*L+3*a*b^2*L+a*b^3*T+2*a^2*L+2*a^2*b^2*L+3*a^3*L+a^3*b^2*L+2*a^4*L+a^5*L ≠
      2*b*L+4*a*b*L+6*a^2*b*L+4*a^3*b*L+2*a^4*b*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (a*b^3*T) (a^3*b^2*L)
    change (2*b^2*L+a*L+3*a*b^2*L+a*b^3*T+2*a^2*L+2*a^2*b^2*L+3*a^3*L+a^3*b^2*L+2*a^4*L+a^5*L)+(2*b*L+4*a*b*L+6*a^2*b*L+4*a^3*b*L+2*a^4*b*L) ≤ _*M
    have r0 : a*b^3*T ≤ M := (le_max_left _ _)
    have r1 : a^3*b^2*L ≤ M := (le_max_right _ _)
    have r2 : b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 1 0 3 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r3 : b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 2 0 3 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : a*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 0 3 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : a*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 1 0 3 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : a*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 2 0 3 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : a^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 0 0 3 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : a^2*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 1 0 3 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : a^2*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 2 0 3 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : a^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 0 0 3 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : a^3*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 1 0 3 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : a^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 0 0 3 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a^4*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 1 0 3 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r14 : a^5*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 5 0 0 3 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma cross {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 2 1)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (hb : b ∣ row a) (pb : b.Prime) :
    b^2*(min ((q^i)) ((q^α)^2*(q^β)^2)) ≤ 2^8*(max (a*b^3*T) (a^3*b^2*L)) := by
  let e := min (i) (α*2+β*2)
  have hqe : q^e = min ((q^i)) ((q^α)^2*(q^β)^2) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine finish_b d.pq pb (d.hqa.trans d.hab) (P:=6*L+T+7*b*L+16*a*L+2*a*T+16*a*b*L+2*a*b^2*L+26*a^2*L+3*a^2*T+23*a^2*b*L+2*a^2*b^2*L+24*a^3*L+2*a^3*T+16*a^3*b*L+2*a^3*b^2*L+14*a^4*L+a^4*T+7*a^4*b*L+4*a^5*L)
    (Q:=2*b^2*L+2*b^2*T+2*b^3*T+2*a*b^2*T+2*a*b^3*T+2*a^2*b^2*T) ?_ ?_ ?_ ?_
  · let W := (a:ℤ)+b+1
    let S := (a:ℤ)^2+a+1
    have hw : (q:ℤ)^β ∣ W := by
      rw [min_eq_right hc] at hr
      unfold W
      exact_mod_cast hr
    have hs : (q:ℤ)^α ∣ S := by
      have h := d.hA
      unfold row at h
      unfold S
      exact_mod_cast h
    have he : (L:ℤ)=(a:ℤ)^2*(b:ℤ)^1*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^2*(b:ℤ)^1*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 0 1 i e
        (2*(a:ℤ)-4*W-4*W*(a:ℤ)+2*W^2+2*S+2*S*(a:ℤ)-4*S*W-2*S*W*(a:ℤ)-2*S*W^2*(a:ℤ)+S^2+S^2*(a:ℤ)-3*S^2*W) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 2 2 0 i e
        (3*(T:ℤ)+(T:ℤ)*(a:ℤ)-2*W*(T:ℤ)+2*W*(T:ℤ)*(a:ℤ)+S*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 3 1 0 i e
        (-2*(T:ℤ)-4*(T:ℤ)*(a:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 4 0 0 i e
        ((T:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (b:ℤ) ∣ (a:ℤ)^2+a+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 2 0 (6*(L:ℤ)+(T:ℤ)+4*(a:ℤ)*(L:ℤ))) (dvd_add (Interpolation.extra hB 2 1 (7*(L:ℤ)+9*(a:ℤ)*(L:ℤ)+7*(a:ℤ)^2*(L:ℤ))) (dvd_mul_right ((b:ℤ)^2) (-2*(L:ℤ)-2*(T:ℤ)+2*(a:ℤ)*(L:ℤ)-2*(a:ℤ)*(T:ℤ)+2*(a:ℤ)^2*(L:ℤ)-2*(a:ℤ)^2*(T:ℤ)+2*(a:ℤ)^3*(L:ℤ)-2*(b:ℤ)*(T:ℤ)-2*(b:ℤ)*(a:ℤ)*(T:ℤ)))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      6*L+T+7*b*L+16*a*L+2*a*T+16*a*b*L+2*a*b^2*L+26*a^2*L+3*a^2*T+23*a^2*b*L+2*a^2*b^2*L+24*a^3*L+2*a^3*T+16*a^3*b*L+2*a^3*b^2*L+14*a^4*L+a^4*T+7*a^4*b*L+4*a^5*L ≠
      2*b^2*L+2*b^2*T+2*b^3*T+2*a*b^2*T+2*a*b^3*T+2*a^2*b^2*T by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (a*b^3*T) (a^3*b^2*L)
    change (6*L+T+7*b*L+16*a*L+2*a*T+16*a*b*L+2*a*b^2*L+26*a^2*L+3*a^2*T+23*a^2*b*L+2*a^2*b^2*L+24*a^3*L+2*a^3*T+16*a^3*b*L+2*a^3*b^2*L+14*a^4*L+a^4*T+7*a^4*b*L+4*a^5*L)+(2*b^2*L+2*b^2*T+2*b^3*T+2*a*b^2*T+2*a*b^3*T+2*a^2*b^2*T) ≤ _*M
    have r0 : a*b^3*T ≤ M := (le_max_left _ _)
    have r1 : a^3*b^2*L ≤ M := (le_max_right _ _)
    have r2 : L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 0 0 3 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r3 : T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 1 1 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 1 0 3 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 2 0 3 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 1 1 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : b^3*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 3 1 1 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : a*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 0 3 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : a*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 1 1 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : a*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 1 0 3 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : a*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 2 0 3 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : a*b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 2 1 1 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 0 0 3 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r14 : a^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 1 1 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r15 : a^2*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 1 0 3 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r16 : a^2*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 2 0 3 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r17 : a^2*b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 2 1 1 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r18 : a^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 0 0 3 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r19 : a^3*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 0 1 1 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r20 : a^3*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 1 0 3 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r21 : a^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 0 0 3 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r22 : a^4*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 4 0 1 1 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r23 : a^4*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 1 0 3 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r24 : a^5*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 5 0 0 3 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,Nat.zero_le M]

lemma pair {a b q α β i T L : ℕ} (d : Input a b q α β i L)
    (h : Interpolation.Setup a b q α β i T L 2 1) (hb : b ∣ row a) (hc : β ≤ α) :
    min (q^i) ((q^α)^2*(q^β)^2) ≤ 256*max (a*b*T) (a^3*L) := by
  have hp := pair_cross_roots d.pq d.hq d.hab
    ((pow_dvd_pow q (min_le_left α β)).trans d.hA)
    ((pow_dvd_pow q (min_le_right α β)).trans d.hB)
  have hh : b^2*min (q^i) ((q^α)^2*(q^β)^2) ≤ 2^8*max (a*b^3*T) (a^3*b^2*L) := by
    rcases hp with hp|hp
    · exact same h hp hc hb d.pb
    exact cross h hp hc hb d.pb
  apply Nat.le_of_mul_le_mul_left _ (pow_pos d.pb.pos 2)
  refine hh.trans ?_
  rcases max_choice (a*b^3*T) (a^3*b^2*L) with hi|hi
  · rw [hi]
    linarith only [Nat.mul_le_mul_left (b^2) (le_max_left (a*b*T) (a^3*L))]
  rw [hi]
  linarith only [Nat.mul_le_mul_left (b^2) (le_max_right (a*b*T) (a^3*L))]

end Empty.SmallReturn

namespace Empty.SmallReturn

set_option maxHeartbeats 800000 in
lemma quotient {a b X R U M T L I w : ℕ}
    (ha : 0 < a) (hab : a < b) (hU : 0 < U)
    (hw : 0 < w) (hI : I=w*X^2*R) (hT : I+L=a^2*b*T)
    (hA : row a=b*X*U) (hB : row b=R*M) :
    X ≤ a ∧ (a*(X^2*R) ≤ 4*I ∨ X^2*R ≤ 32*a^2*L) := by
  have hb := ha.trans hab
  have hu : X*U ≤ a := by
    by_contra! hh
    have h := Nat.mul_le_mul (show a+1 ≤ b from hab) (show a+1 ≤ X*U from hh)
    unfold row at hA
    linarith only [hA,h,ha]
  refine ⟨(Nat.le_mul_of_pos_right _ hU).trans hu,?_⟩
  let A := b*U^2*M*T
  let D := U^2*M*T+w*(b*(X*U)+a+2)
  have h1 : a^2*b*U^2*M*T=w*(X*U)^2*(b^2+b+1)+L*M*U^2 := by
    unfold row at hB
    rw [hB]
    linarith only [congrArg (fun z => z*U^2*M) hT,congrArg (fun z => z*U^2*M) hI]
  have he : b*a^2*A+w*(X*U)^2+L*M*U^2 =
      b*a^2*D+w*b*(1+2*a)+b*L*M*U^2 := by
    unfold A D
    unfold row at hA
    linarith only [h1,congrArg (fun z => b*z) h1,congrArg
      (fun z => b*w*(a+b*(X*U)+1)*z) hA]
  have h2 : D < A := by
    by_contra! h
    have h3 := (Nat.pow_le_pow_left hu 2).trans (show a^2 ≤ b*a by rw [sq];exact Nat.mul_le_mul_right a hab.le)
    linarith only [he,Nat.mul_le_mul_left (b*a^2) h,Nat.mul_le_mul_left w h3,
      Nat.le_mul_of_pos_left (L*M*U^2) hb,Nat.mul_pos hw hb,Nat.zero_le (w*b*a)]
  have h3 : a^2 ≤ w*(1+2*a)+L*M*U^2 := by
    apply Nat.le_of_mul_le_mul_left _ hb
    linarith only [he,Nat.mul_le_mul_left (b*a^2) (show D+1 ≤ A from h2),
      Nat.zero_le (w*(X*U)^2),Nat.zero_le (L*M*U^2)]
  rcases le_or_gt a (4*w) with h|h
  · left
    rw [hI]
    linarith only [Nat.mul_le_mul_right (X^2*R) h]
  right
  have h4 : a^2 ≤ 4*L*M*U^2 := by
    linarith only [h3,Nat.mul_le_mul_left a h.le,Nat.mul_le_mul_left w ha]
  have h5 : a^2+a+1 ≤ 2*a^2 := by
    linarith only [Nat.mul_le_mul_left a (show 2 ≤ a by omega),h,hw]
  have h6 : b^2+b+1 ≤ 2*b^2 := by
    linarith only [Nat.mul_le_mul_left b (show 2 ≤ b by omega),hab,ha]
  have h7 : b*X*U ≤ 2*a^2 := by rw [← hA];exact h5
  have h8 : R*M ≤ 2*b^2 := by rw [← hB];exact h6
  apply Nat.le_of_mul_le_mul_right _ (show 0 < a^2*b^2 by positivity)
  calc
    _ = (X^2*R*b^2)*a^2 := by ring
    _ ≤ (X^2*R*b^2)*(4*L*M*U^2) := Nat.mul_le_mul_left _ h4
    _ = 4*L*((R*M)*(b*X*U)^2) := by ring
    _ ≤ 4*L*((2*b^2)*(2*a^2)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h8 (Nat.pow_le_pow_left h7 2))
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
lemma collapse {a b X R I L T : ℕ} (ha : 0 < a) (hab : a < b) (hR : 0 < R)
    (hI : 0 < I) (ht : 0 < T) (hl : 0 < L) (hlI : L ≤ I) (hT : I+L=a^2*b*T)
    (hX : X ≤ a) (hr : R ≤ X)
    (hq : a*(X^2*R) ≤ 4*I ∨ X^2*R ≤ 32*a^2*L)
    (hp : min I (X^2*R^2) ≤ 256*max (a*b*T) (a^3*L)) :
    X^7*R^7 ≤ 2^58*a^2*b^2*I^2*L^5 := by
  have hT' : a^2*b*T ≤ 2*I := by omega
  have hbig : a^10 ≤ 4*a^2*b^2*I^2 := by
    have h : a^3 ≤ 2*I := by
      linarith only [Nat.mul_le_mul_left (a^2) hab.le,Nat.le_mul_of_pos_right (a^2*b) ht,hT']
    calc
      _ = a^4*(a^3)^2 := by ring
      _ ≤ (a^2*b^2)*(2*I)^2 := Nat.mul_le_mul
        (by rw [show a^4=a^2*a^2 by ring];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab.le _))
        (Nat.pow_le_pow_left h 2)
      _ = _ := by ring
  have hxr : X*R ≤ a^2 := by
    rw [sq]
    exact Nat.mul_le_mul hX (hr.trans hX)
  have hz : (X*R)^7 ≤ (X^2*R)^5 := by
    have h := Nat.pow_le_pow_left hr 2
    have h' := h.trans (Nat.pow_le_pow_right (hR.trans_le hr) (by decide : 2 ≤ 3))
    linarith only [Nat.mul_le_mul_left (X^7*R^5) h']
  have hsmall : X^2*R ≤ 1024*a^2*L → X^7*R^7 ≤ 2^58*a^2*b^2*I^2*L^5 := by
    intro hh
    calc
      _ = (X*R)^7 := (mul_pow _ _ _).symm
      _ ≤ (X^2*R)^5 := hz
      _ ≤ (1024*a^2*L)^5 := Nat.pow_le_pow_left hh _
      _ = 2^50*L^5*a^10 := by ring
      _ ≤ 2^50*L^5*(4*a^2*b^2*I^2) := Nat.mul_le_mul_left _ hbig
      _ ≤ _ := by linarith only [Nat.zero_le (a^2*b^2*I^2*L^5)]
  rcases hq with hq|hq
  case inr => exact hsmall (hq.trans (by linarith only [Nat.zero_le (a^2*L)]))
  rcases min_choice I (X^2*R^2) with h|h <;> rw [h] at hp <;>
    rcases max_choice (a*b*T) (a^3*L) with h'|h' <;> rw [h'] at hp
  · have ha' : a ≤ 512 := by
      apply Nat.le_of_mul_le_mul_right _ hI
      linarith only [Nat.mul_le_mul_left a hp,hT']
    calc
      _ = (X*R)^7 := (mul_pow _ _ _).symm
      _ ≤ (a^2)^7 := Nat.pow_le_pow_left hxr _
      _ = a^4*a^10 := by ring
      _ ≤ 512^4*(4*a^2*b^2*I^2) := Nat.mul_le_mul (Nat.pow_le_pow_left ha' _) hbig
      _ ≤ _ := by
        linarith only [Nat.le_mul_of_pos_right (a^2*b^2*I^2) (pow_pos hl 5),Nat.zero_le (a^2*b^2*I^2)]
  · apply hsmall
    apply Nat.le_of_mul_le_mul_left _ ha
    linarith only [hq,hp]
  · have h1 : a*(X^2*R^2) ≤ 512*I := by
      linarith only [Nat.mul_le_mul_left a hp,hT']
    apply Nat.le_of_mul_le_mul_left _ (pow_pos ha 2)
    calc
      _ = (a*(X^2*R^2))^2*(X*R)^3 := by ring
      _ ≤ (512*I)^2*(a^2)^3 := Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) (Nat.pow_le_pow_left hxr _)
      _ ≤ _ := by
        linarith only [Nat.mul_le_mul_left (a^4*I^2) (Nat.pow_le_pow_left hab.le 2),
          Nat.le_mul_of_pos_right (a^4*b^2*I^2) (pow_pos hl 5),Nat.zero_le (a^4*b^2*I^2)]
  · apply Nat.le_of_mul_le_mul_left _ (pow_pos ha 2)
    calc
      _ ≤ (a*(X^2*R))^2*(X^2*R^2)^2 := by
        linarith only [Nat.mul_le_mul_left (a^2*X^7*R^6) hr]
      _ ≤ (4*I)^2*(256*(a^3*L))^2 := Nat.mul_le_mul (Nat.pow_le_pow_left hq _) (Nat.pow_le_pow_left hp _)
      _ ≤ _ := by
        linarith only [Nat.mul_le_mul_left (a^4*I^2*L^2) (Nat.pow_le_pow_left hab.le 2),
          Nat.mul_le_mul_left (a^4*b^2*I^2) (Nat.pow_le_pow_right hl (by decide : 2 ≤ 5)),
          Nat.zero_le (a^4*b^2*I^2*L^5)]

end Empty.SmallReturn

set_option maxHeartbeats 800000 in
lemma Empty.Input.small_return {a b q α β i L : ℕ} (d : Empty.Input a b q α β i L)
    (hba : b ∣ row a) (hc : β ≤ α) : False := by
  obtain ⟨_,T,dt⟩ := d.split.resolve_right (fun h => h.1 hba)
  have ht : q^i+L=a^2*b*T := by simpa only [pow_one] using dt.he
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
  have hq := Empty.SmallReturn.quotient d.pa.pos d.hab hu (pow_pos d.pq.pos _) hw ht hA hB
  exact d.hbad (Empty.SmallReturn.collapse d.pa.pos d.hab (pow_pos d.pq.pos β) hI hT
    (by omega) hLI ht hx (Nat.pow_le_pow_right d.pq.pos hc) hq.2
    (Empty.SmallReturn.pair d dt hba hc))

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Empty.Two

section
variable {A : Type*} [CommRing A] {b K E M N C : A}

private def poly (b : A) := 112*b^4+168*b^3+99*b^2+27*b+3

set_option maxHeartbeats 1000000 in
private lemma expand_c (hB : b^2+b+1=K*E*M)
    (hN : b^2*N=K*(1+2*b)) (hC : C+2*(2*b+1)*N=E*M*N^2+4*K) :
    b^4*C=K*(7*b^2+5*b+1) := by
  linear_combination b^4*hC+(E*M*(b^2*N+K*(1+2*b))-2*(2*b+1)*b^2)*hN-
    K*(1+2*b)^2*hB

set_option maxHeartbeats 1200000 in
private lemma expand_first (hB : b^2+b+1=K*E*M)
    (hN : b^2*N=K*(1+2*b)) (hC : C+2*(2*b+1)*N=E*M*N^2+4*K) :
    b^8*(3*C^2+12*C*N+28*N^2)=M*E*K^3*poly b := by
  have hc := expand_c hB hN hC
  calc
    _ = 3*(b^4*C)^2+12*(b^4*C)*(b^2*N)*b^2+28*(b^2*N)^2*b^4 := by ring
    _ = _ := by
      rw [hc,hN]
      unfold poly
      linear_combination K^2*(112*b^4+168*b^3+99*b^2+27*b+3)*hB

set_option maxHeartbeats 1400000 in
private lemma expand_second (hB : b^2+b+1=K*E*M)
    (hN : b^2*N=K*(1+2*b)) (hC : C+2*(2*b+1)*N=E*M*N^2+4*K) (hm : M^2=0) :
    b^8*(M*(E*N^2*(14*C+12*N)))=b^8*(3*(3*C^2+12*C*N+28*N^2)) := by
  have hc := expand_c hB hN hC
  calc
    _ = M*E*(b^2*N)^2*(14*(b^4*C)+12*b^2*(b^2*N)) := by ring
    _ = 3*(M*E*K^3*poly b) := by
      rw [hc,hN]
      unfold poly
      linear_combination M*E*K^3*(96*b^3+104*b^2+40*b+5)*hB+
        E^2*K^4*(96*b^3+104*b^2+40*b+5)*hm
    _ = _ := by rw [← expand_first hB hN hC];ring

end

variable {b K E M L N P C U : ℕ}

private lemma digits (hb : 0 < b) (hK : 0 < K)
    (hB : row b=K*E*M) (hn : b^2*N=K*(1+2*b)+L*M^2) :
    ∃ P C : ℕ, 0 < P ∧ 0 < C ∧ b*P=K+L*M^2 ∧ b*N=P+2*K ∧
      K*C=P^2+P*N+N^2 ∧ C+2*(2*b+1)*N=E*M*N^2+4*K := by
  have hu : 2*K ≤ b*N := by
    apply Nat.le_of_mul_le_mul_left _ hb
    linarith only [hn,Nat.zero_le (L*M^2),hK]
  obtain ⟨P,hP⟩ := Nat.exists_eq_add_of_le hu
  have hp : b*P=K+L*M^2 := by linarith only [hn,congrArg (fun x => b*x) hP]
  have hp0 : 0 < P := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hp;omega)
  have hm : P^2+P*N+N^2+K*(2*(2*b+1)*N)=K*(E*M*N^2+4*K) := by
    unfold row at hB
    linear_combination N^2*hB-(P+b*N+N)*hP+2*K*hP
  have hd := (Nat.dvd_add_left (dvd_mul_right K (2*(2*b+1)*N))).mp
    (show K ∣ P^2+P*N+N^2+K*(2*(2*b+1)*N) from ⟨_,hm⟩)
  obtain ⟨C,hC⟩ := hd
  have hc : 0 < C := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hC;have h1 := pow_pos hp0 2;omega)
  refine ⟨P,C,hp0,hc,hp,by omega,hC.symm,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hK
  rw [mul_add K C,← hC,hm]

private lemma first (pb : b.Prime) (hB : row b=K*E*M) (hn : b^2*N=K*(1+2*b)+L*M^2)
    (hc : C+2*(2*b+1)*N=E*M*N^2+4*K) :
    M ∣ 3*C^2+12*C*N+28*N^2 := by
  have cop := (pb.coprime_iff_not_dvd.mpr (show ¬ b ∣ M from fun h =>
    not_dvd_sq_add_self_add_one pb (h.trans (show M ∣ row b by rw [hB];exact dvd_mul_left _ _)))).symm
  apply (cop.pow_right 8).dvd_of_dvd_mul_left
  apply (ZMod.natCast_eq_zero_iff _ M).mp
  have h1 := congrArg (fun n : ℕ => (n : ZMod M)) hB
  have h2 := congrArg (fun n : ℕ => (n : ZMod M)) hn
  have h3 := congrArg (fun n : ℕ => (n : ZMod M)) hc
  unfold row at h1
  push_cast at h1 h2 h3 ⊢
  have hm : (M : ZMod M)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
  have ht : (b : ZMod M)^2*N=K*(1+2*(b : ZMod M)) := by
    rw [h2,hm];ring
  rw [expand_first h1 ht h3,hm];ring

private lemma second (pb : b.Prime) (hB : row b=K*E*M) (hn : b^2*N=K*(1+2*b)+L*M^2)
    (hc : C+2*(2*b+1)*N=E*M*N^2+4*K)
    (hu : 3*C^2+12*C*N+28*N^2=M*U)
    (hm : 0 < M) (hle : 3*U ≤ E*N^2*(14*C+12*N)) :
    ∃ V : ℕ, E*N^2*(14*C+12*N)=3*U+M*V := by
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hle
  have cop := (pb.coprime_iff_not_dvd.mpr (show ¬ b ∣ M from fun h =>
    not_dvd_sq_add_self_add_one pb (h.trans (show M ∣ row b by rw [hB];exact dvd_mul_left _ _)))).symm
  have hd : M^2 ∣ M*v := by
    apply ((cop.pow_left 2).pow_right 8).dvd_of_dvd_mul_left
    apply (ZMod.natCast_eq_zero_iff _ (M^2)).mp
    have h1 := congrArg (fun n : ℕ => (n : ZMod (M^2))) hB
    have h2 := congrArg (fun n : ℕ => (n : ZMod (M^2))) hn
    have h3 := congrArg (fun n : ℕ => (n : ZMod (M^2))) hc
    have h4 := congrArg (fun n : ℕ => (n : ZMod (M^2))) hu
    have h5 := congrArg (fun n : ℕ => (n : ZMod (M^2))) hv
    have h0 : (M : ZMod (M^2))^2=0 := by
      rw [← Nat.cast_pow];exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
    unfold row at h1
    push_cast at h1 h2 h3 h4 h5 ⊢
    have ht : (b : ZMod (M^2))^2*N=K*(1+2*(b : ZMod (M^2))) := by
      rw [h2,h0];ring
    have he := expand_second h1 ht h3 h0
    rw [h5,h4] at he
    linear_combination he
  rw [sq] at hd
  obtain ⟨V,hV⟩ := Nat.dvd_of_mul_dvd_mul_left hm hd
  exact ⟨V,hv.trans (by rw [hV])⟩

end Empty.Two

namespace Empty.Two

variable {b K E M L N P C U V : ℕ}

private lemma lift (hc : 0 < C) (hu : 0 < U)
    (hf : 3*C^2+12*C*N+28*N^2=M*U)
    (hv : E*N^2*(14*C+12*N)=3*U+M*V) :
    C ≤ 42*U^2 ∨ M ≤ 3904*E*N^4 := by
  have hd : 7*C+6*N ∣ 147*U^2+976*V*N^2 := by
    apply (Nat.dvd_add_left (dvd_mul_right (7*C+6*N) ((21*C+66*N)*V))).mp
    refine ⟨98*E*N^2*U,?_⟩
    linear_combination 49*V*hf - 49*U*hv
  have he := Nat.le_of_dvd (by positivity : 0 < 147*U^2+976*V*N^2) hd
  rcases le_total (7*C+6*N) (294*U^2) with h|h
  · left;omega
  right
  have h1 : 7*C+6*N ≤ 1952*V*N^2 := by linarith only [h,he]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 7*C+6*N by positivity)
  linarith only [Nat.mul_le_mul_left M h1,congrArg (fun t => 1952*N^2*t) hv,
    Nat.zero_le (U*N^2)]

private lemma cost (hc : 0 < C) (hn : 0 < N) (he : 0 < E) (_hm : 0 < M)
    (hf : 3*C^2+12*C*N+28*N^2=M*U)
    (hv : 3*U ≤ E*N^2*(14*C+12*N) → ∃ V : ℕ, E*N^2*(14*C+12*N)=3*U+M*V) :
    M ≤ 43*N^2 ∨ M^2 ≤ 2^17*C^3 ∨ M ≤ 3904*E*N^4 := by
  have hu : 0 < U := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hf;have := pow_pos hc 2;omega)
  rcases le_total C N with h|h
  · left
    have h0 := Nat.le_mul_of_pos_right M hu
    nlinarith only [hf,h0,Nat.pow_le_pow_left h 2,Nat.mul_le_mul_right N h]
  right
  have h1 : C ≤ 42*U^2 ∨ M ≤ 3904*E*N^4 := by
    rcases le_total (3*U) (E*N^2*(14*C+12*N)) with h'|h'
    · obtain ⟨V,hV⟩ := hv h'
      exact lift hc hu hf hV
    left
    have h2 := Nat.le_mul_of_pos_left (14*C+12*N) (Nat.mul_pos he (pow_pos hn 2))
    nlinarith only [h',h2,hu]
  refine h1.imp_left (fun h' => ?_)
  have hU : M*U ≤ 43*C^2 := by
    nlinarith only [hf,Nat.pow_le_pow_left h 2,Nat.mul_le_mul_left C h]
  apply Nat.le_of_mul_le_mul_right _ hc
  calc
    _ ≤ M^2*(42*U^2) := Nat.mul_le_mul_left _ h'
    _ = 42*(M*U)^2 := by ring
    _ ≤ 42*(43*C^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU _)
    _ ≤ 2^17*C^3*C := by linarith only [Nat.zero_le (C^4)]

set_option maxHeartbeats 1200000 in
lemma estimate (pb : b.Prime) (hK : 0 < K)
    (hB : row b=K*E*M) (hd : b^2 ∣ K*(K*E)^2+L) :
    ∃ N C : ℕ, 0 < N ∧ 0 < C ∧ b^2*N=K*(1+2*b)+L*M^2 ∧
      K*b^2*C ≤ 16*(K+L*M^2)^2 ∧ M ≤ 43*(max C N)^2 ∧
      (M ≤ 43*N^2 ∨ M^2 ≤ 2^17*C^3 ∨ M ≤ 3904*E*N^4) := by
  obtain ⟨N,hn'⟩ := row_reduce hB hd
  have hn := hn'.symm
  have hb := pb.pos
  have hm : 0 < M := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hB;unfold row at hB;omega)
  have he : 0 < E := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero,zero_mul] at hB;unfold row at hB;omega)
  obtain ⟨P,C,hp,hc,hP,hN,hC,hD⟩ := digits hb hK hB hn
  obtain ⟨U,hU⟩ := first pb hB hn hD
  have hn0 : 0 < N := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hN;omega)
  refine ⟨N,C,hn0,hc,hn,?_,?_,cost hc hn0 he hm hU (second pb hB hn hD hU hm)⟩
  · have h1 : b*P ≤ K+L*M^2 := hP.le
    have h2 : b*N ≤ 3*(K+L*M^2) := by
      have h3 : 2*P ≤ K+L*M^2 := (Nat.mul_le_mul_right _ pb.two_le).trans_eq hP
      omega
    linarith only [congrArg (fun t => b^2*t) hC,Nat.pow_le_pow_left h1 2,
      Nat.pow_le_pow_left h2 2,Nat.mul_le_mul h1 h2,Nat.zero_le ((K+L*M^2)^2)]
  have hu : 0 < U := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hU;have := pow_pos hc 2;omega)
  have h0 := Nat.le_mul_of_pos_right M hu
  have h1 := le_max_left C N
  have h2 := le_max_right C N
  linarith only [hU,h0,Nat.pow_le_pow_left h1 2,Nat.pow_le_pow_left h2 2,Nat.mul_le_mul h1 h2]

end Empty.Two

end RedBOneOutsideHighValuationAux
