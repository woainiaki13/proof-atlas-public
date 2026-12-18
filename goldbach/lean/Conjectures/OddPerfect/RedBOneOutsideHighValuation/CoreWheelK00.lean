import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreWheelCap61
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreWheelK01

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
namespace Empty.Wheel
variable {a b c e s α β i L G j F h p Y I D E X R U M T Z : ℕ}

set_option maxHeartbeats 950000 in
private lemma cube_short (hr : p^4+p^3+p^2+p+1=F*h) :
    ∃ V, (F*h)^3=1+3*p+p^2*V := by
  refine ⟨6+10*p+15*p^2+18*p^3+19*p^4+18*p^5+15*p^6+10*p^7+6*p^8+3*p^9+p^10,?_⟩
  rw [← hr]
  ring

set_option maxHeartbeats 1100000 in
private lemma upper_square (hp : 16 ≤ p) (hr : p^4+p^3+p^2+p+1=F*h)
    (hf : F*h ≤ 2*p^4) (ht : p^2 ∣ I+L) (he : F^3=I*E) (h0 : 0<F) (hh : 0<h) :
    I^2 ≤ 2^3*(F*h)^5*L^2 := by
  obtain ⟨V,hV⟩ := cube_short hr
  have hv : p^2 ∣ 1+3*p+L*E*h^3 := by
    apply (Nat.dvd_add_left (dvd_mul_right (p^2) V)).mp
    rw [show 1+3*p+L*E*h^3+p^2*V=(I+L)*E*h^3 by
      rw [mul_pow,he] at hV
      linarith only [hV]]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht _) _
  have h1 := Nat.le_of_dvd (show 0<1+3*p+L*E*h^3 by omega) hv
  have h2 : p^2 ≤ 2*L*E*h^3 := by
    linarith only [h1,hp,Nat.mul_le_mul_left p hp]
  apply Nat.le_of_mul_le_mul_left _ (show 0<F*h by positivity)
  calc
    _ ≤ (2*p^4)*I^2 := Nat.mul_le_mul_right _ hf
    _ = 2*(p^2)^2*I^2 := by ring
    _ ≤ 2*(2*L*E*h^3)^2*I^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left h2 _))
    _ = 2^3*(I*E)^2*h^6*L^2 := by ring
    _ = _ := by rw [← he];ring

set_option maxHeartbeats 1300000 in
private lemma rect_last {d : ℕ} (hd : 0<d) (hy : 0<Y) (hh : 0<h) (hf : 0<F)
    (hc : d^1113*Y^17*h^45 ≤ F^18*Z^57)
    (hs : I^2 ≤ d^3*(F*h)^5*L^2)
    (hb : F^11 ≤ d^55*Y^8 ∨ F^5*a^12 ≤ d^52*Y^8*h^3) :
    d^4629*a^216 ≤ Y^59*Z^285 ∨ d^8481*I^198 ≤ Y^317*Z^627*L^198 := by
  rcases hb with hbig|hsmall
  · right
    apply Nat.le_of_mul_le_mul_right _ (show 0<d^3762*Y^187*F^198 by positivity)
    calc
      _ = d^12243*Y^187*F^198*(I^2)^99 := by ring
      _ ≤ d^12243*Y^187*F^198*(d^3*(F*h)^5*L^2)^99 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
      _ = d^297*(d^1113*Y^17*h^45)^11*(F^11)^63*L^198 := by ring
      _ ≤ d^297*(F^18*Z^57)^11*(d^55*Y^8)^63*L^198 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _))
          (Nat.pow_le_pow_left hbig _))
      _ = _ := by ring
  left
  apply Nat.le_of_mul_le_mul_right _ (show 0<d^936*Y^85*h^225 by positivity)
  calc
    _ = (d^1113*Y^17*h^45)^5*a^216 := by ring
    _ ≤ (F^18*Z^57)^5*a^216 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _)
    _ = (F^5*a^12)^18*Z^285 := by ring
    _ ≤ (d^52*Y^8*h^3)^18*Z^285 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsmall _)
    _ = d^936*Y^144*h^54*Z^285 := by ring
    _ ≤ d^936*Y^144*h^225*Z^285 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hh (by decide)))
    _ = _ := by ring

private lemma pay_g {d : ℕ}
    (hc : d^1113*Y^17 ≤ F^18*Z^57) (hf : d^67*F ≤ Z^4) :
    d^2319*Y^17 ≤ Z^129 := by
  calc
    _ = d^1206*(d^1113*Y^17) := by ring
    _ ≤ d^1206*(F^18*Z^57) := Nat.mul_le_mul_left _ hc
    _ = (d^67*F)^18*Z^57 := by ring
    _ ≤ (Z^4)^18*Z^57 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hf _)
    _ = _ := by ring

private lemma slot2 (pp : p.Prime) (h0 : G<p)
    (hg : 0<G) (hu : 0<U) (hm : 0<M) (ht : 0<T)
    (hp : p^4 ∣ G*(U*M*T)) (h1 : ¬p^2 ∣ U) (h2 : ¬p^2 ∣ M) :
    p^2 ∣ T ∧ (p ∣ U ∨ p^3 ∣ T) := by
  have hv := (pp.pow_dvd_iff_le_factorization (show G*(U*M*T)≠0 by positivity)).mp hp
  rw [Nat.factorization_mul hg.ne' (show U*M*T≠0 by positivity),
    Nat.factorization_mul (show U*M≠0 by positivity) ht.ne',
    Nat.factorization_mul hu.ne' hm.ne',Finsupp.add_apply,Finsupp.add_apply,
    Finsupp.add_apply] at hv
  have hG1 : ¬1 ≤ G.factorization p := by
    intro h
    have := Nat.le_of_dvd hg ((pp.pow_dvd_iff_le_factorization hg.ne').mpr h)
    rw [pow_one] at this
    omega
  have hU : ¬2 ≤ U.factorization p :=
    fun h => h1 ((pp.pow_dvd_iff_le_factorization hu.ne').mpr h)
  have hM : ¬2 ≤ M.factorization p :=
    fun h => h2 ((pp.pow_dvd_iff_le_factorization hm.ne').mpr h)
  refine ⟨(pp.pow_dvd_iff_le_factorization ht.ne').mpr (by omega),?_⟩
  by_cases h : 1 ≤ U.factorization p
  · left
    simpa using (pp.pow_dvd_iff_le_factorization hu.ne').mpr h
  exact .inr ((pp.pow_dvd_iff_le_factorization ht.ne').mpr (by omega))

def SqFill (A B Y Z I L : ℕ) : Prop :=
  2^3213*Y^51*B^72 ≤ A^144*Z^171 ∨
  2^3736*Y^51 ≤ I^16*Z^171 ∨
  2^2069*Y^34*B^65 ≤ Z^114*A^130*L^42 ∨
  2^6498*I^168*Y^136*B^1170 ≤ Z^456*A^2340*L^336

def SqLink (a A B Y Z I L : ℕ) : Prop :=
  2^3213*Y^51*B^72 ≤ A^144*Z^171 ∨
  2^3736*Y^51 ≤ I^16*Z^171 ∨
  2^2069*Y^34*B^65 ≤ Z^114*A^130*L^42 ∨
  2^3177*Y^15 ≤ Z^171*L^36 ∨
  I*B^5 ≤ 2^12*A^10*L ∨
  a*B ≤ 2*A^2

def SqPart (A B Y Z : ℕ) : Prop :=
  2^1432*Y^17*B^36 ≤ A^72*Z^57

def SqB (A B Y Z : ℕ) : Prop :=
  2^1489*Y^17*B^36 ≤ A^72*Z^57

def SqGate (Y Z : ℕ) : Prop :=
  2^2319*Y^17 ≤ Z^129

def SqLow (Y Z I L : ℕ) : Prop :=
  2^4246*Y^68 ≤ I^17*Z^228*L^67 ∨
  2^2172*Y^34 ≤ I^6*Z^114*L^36 ∨
  2^14718*Y^187 ≤ I^54*Z^627 ∨
  2^4434*Y^68 ≤ I^18*Z^228 ∨
  2^19364*Y^306 ≤ I^82*Z^1026*L^296

def SqHigh (a Y Z I L : ℕ) : Prop :=
  2^4629*a^216 ≤ Y^59*Z^285 ∨
  2^8481*I^198 ≤ Y^317*Z^627*L^198

def SqSingle (A B Y Z : ℕ) : Prop :=
  2^1432*Y^17*B^72 ≤ A^144*Z^57

def SqOver (Y Z I L : ℕ) : Prop :=
  2^11139*I^243 ≤ Y^355*Z^741*L^324


private lemma slot3 (pp : p.Prime) (h0 : G<p)
    (hg : 0<G) (hu : 0<U) (hm : 0<M) (ht : 0<T)
    (hp : p^4 ∣ G*(U*M*T)) (h1 : ¬p ∣ U) (h2 : ¬p^3 ∣ M) :
    p^2 ∣ T := by
  have hv := (pp.pow_dvd_iff_le_factorization (show G*(U*M*T)≠0 by positivity)).mp hp
  rw [Nat.factorization_mul hg.ne' (show U*M*T≠0 by positivity),
    Nat.factorization_mul (show U*M≠0 by positivity) ht.ne',
    Nat.factorization_mul hu.ne' hm.ne',Finsupp.add_apply,Finsupp.add_apply,
    Finsupp.add_apply] at hv
  have hG1 : ¬1 ≤ G.factorization p := by
    intro h
    have := Nat.le_of_dvd hg ((pp.pow_dvd_iff_le_factorization hg.ne').mpr h)
    rw [pow_one] at this
    omega
  have hU : ¬1 ≤ U.factorization p := by
    intro h
    exact h1 (by simpa using (pp.pow_dvd_iff_le_factorization hu.ne').mpr h)
  have hM : ¬3 ≤ M.factorization p :=
    fun h => h2 ((pp.pow_dvd_iff_le_factorization hm.ne').mpr h)
  exact (pp.pow_dvd_iff_le_factorization ht.ne').mpr (by omega)

def SqBig (A B Y Z : ℕ) : Prop :=
  2^3213*Y^51*B^72 ≤ A^144*Z^171

def SqTurn (a Y Z : ℕ) : Prop :=
  2^2658*Y^16 ≤ Z^114 ∨ 2^1242*a^24 ≤ Y^7*Z^57

def SqTotal (a b X R Y Z I L : ℕ) : Prop :=
  SqGate Y Z ∨
  ((SqPart a (b*X) Y Z ∧ SqSingle a (b*X) Y Z ∧
    (SqB b R Y Z ∨ SqFill a (b*X) Y Z I L)) ∨
  (SqB b R Y Z ∧ SqFill b R Y Z I L ∧ SqLink a b R Y Z I L ∧
    (SqSingle a (b*X) Y Z ∨ SqBig b R Y Z ∨ SqLow Y Z I L ∨ SqHigh a Y Z I L)) ∨
  SqLow Y Z I L ∨
  (SqHigh a Y Z I L ∧ (SqSingle a (b*X) Y Z ∨ SqOver Y Z I L))) ∧
  (SqTurn a Y Z ∨ SqLow Y Z I L ∨ SqOver Y Z I L)

set_option maxHeartbeats 1200000 in
private lemma over_high {t : ℕ} (d : Data a b c 61 e s) (u : Budget a b 61 s α β i L G j)
    (pp : p.Prime) (hpa : p<a) (hp : 16≤p) (hx : F=61^t)
    (hF : F ≤ weight 61 s) (hpg : ¬ p ∣ G) (hdv : p^4 ∣ s) (h0 : 0<F) (hh : 0<h)
    (hr : sig (p^4)=F*h) (hv : F*h ≤ 2*p^4)
    (hc : 2^1113*(weight 61 s)^17*h^45 ≤ F^18*Z^57)
    (hu : I+L=a^2*b*T) (hi : I=61^i) (he' : F^3=I*E) (ht : p^2 ∣ T) :
    SqHigh a (weight 61 s) Z I L ∧
      (p^3 ∣ T → SqOver (weight 61 s) Z I L) := by
  let w := (sig s).factorization 61+1
  have hw : weight 61 s=61^w := by unfold w;rw [pow_succ']
  have htw : t ≤ w := (Nat.pow_le_pow_iff_right d.pq.one_lt).mp (by rwa [← hx,← hw])
  let D := 61^(w-t)
  have hD : weight 61 s=F*D := by unfold D;rw [hw,hx,← pow_add,Nat.add_sub_of_le htw]
  have hd0 : 0<D := pow_pos d.pq.pos _
  have he : p^4 ∣ weight 61 s+j := by
    apply ((pp.coprime_iff_not_dvd.mpr hpg).pow_left 4).dvd_of_dvd_mul_left
    rw [u.hbal]
    exact dvd_mul_of_dvd_right hdv _
  have hs' : p^4+p^3+p^2+p+1=F*h := by
    rw [← hr,sig_pp pp]
    simp [Finset.sum_range_succ]
    ring
  constructor
  · have ht2 : p^2 ∣ I+L := by rw [hu];exact dvd_mul_of_dvd_right ht _
    have hsquare := upper_square hp hs' hv ht2 he' h0 hh
    apply rect_last (by decide) d.weight_pos hh h0 hc hsquare
    rcases le_total t ((w-t)*2) with hle|hle
    · left
      have h2 : F ≤ D^2 := by unfold D;rw [hx,← pow_mul];exact Nat.pow_le_pow_right d.pq.pos hle
      calc
        _ = F^8*F^3 := by ring
        _ ≤ F^8*(D^2)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
        _ ≤ F^8*D^8 := Nat.mul_le_mul_left _ (by
          rw [← pow_mul];exact Nat.pow_le_pow_right hd0 (by decide))
        _ ≤ _ := by rw [hD,mul_pow];exact Nat.le_mul_of_pos_left _ (by positivity)
    have hdf : D^2 ∣ F := by unfold D;rw [hx,← pow_mul];exact pow_dvd_pow _ hle
    exact norm_local pp hpa hh hd0 hdf hs' hv hD he u.haj
  intro ht3
  have htI : p^3 ∣ I+L := by rw [hu];exact dvd_mul_of_dvd_right ht3 _
  have hl : 0<L := Nat.lt_of_lt_of_le (by decide : 0<4) u.h.hl
  have hif : I≤F^3 := Nat.le_of_dvd (pow_pos h0 _) ⟨E,he'⟩
  exact over243 hp hh d.weight_pos hl hx hi hs' hv htI hif hc
    (local_power pp hpa hd0 hr hv hD he u.haj)

set_option maxHeartbeats 1500000 in
lemma rect61 (d : Data a b c 61 e s) (u : Budget a b 61 s α β i L G j)
    (hba : b ∣ row a) (ds : Interpolation.Setup a b 61 α β i T L 2 1)
    (hz : 2^60 ≤ 61^3*G) :
    let Y:=weight 61 s
    let Z:=61^3*G
    let X:=61^α
    let R:=61^β
    let I:=61^i
    SqTotal a b X R Y Z I L := by
  intro Y Z X R I
  unfold SqTotal
  obtain ⟨p,F,h,hp,hF,hcost⟩ := peak61 d u (.inl hba)
  have hf : F ≤ 2*p^4 := (Nat.le_mul_of_pos_right _ hp.hg).trans (hp.val_le (by decide))
  have hc : 2^1113*Y^17 ≤ F^18*Z^57 :=
    (Nat.le_mul_of_pos_right _ (pow_pos hp.hg 45)).trans hcost
  by_cases h0 : p≤G
  · left
    unfold SqGate
    apply pay_g hc
    calc
      _ ≤ 2^67*(2*p^4) := Nat.mul_le_mul_left _ hf
      _ = (2^67*2)*p^4 := by ring
      _ ≤ ((61:ℕ)^3)^4*G^4 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left h0 _)
      _ = _ := by unfold Z;rw [mul_pow]
  right
  have h16 : 16 ≤ p := by omega
  rcases hp.src with hv|⟨pp,op,hpa,_,⟨t,hx⟩,hr⟩
  · have :=hv.1;omega
  have ht : I+L=a^2*b*T := by simpa only [pow_one] using ds.he
  have hi : 0<I := pow_pos d.pq.pos _
  have hT : 0<T := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at ht;omega)
  have hbq := (Nat.coprime_primes d.pb d.pq).mpr (d.qa.trans d.ab).ne'
  obtain ⟨U,hA⟩ := (hbq.pow_right α).mul_dvd_of_dvd_of_dvd hba u.h.hA
  obtain ⟨M,hB⟩ := u.h.hB
  change row a=b*X*U at hA
  change row b=R*M at hB
  have hu : 0 < U := Nat.pos_of_ne_zero (by
    intro h
    rw [h,mul_zero] at hA
    unfold row at hA;omega)
  have hm : 0 < M := Nat.pos_of_ne_zero (by
    intro h
    rw [h,mul_zero] at hB
    unfold row at hB;omega)
  have h3a : 3 ≤ a := by have := d.qa;omega
  have h16a : 16 ≤ a := by have := d.qa;omega
  have wall := all_support d u (.inl hba) (by decide)
  have h3b : 3 ≤ b := h3a.trans d.ab.le
  have hW : Y+j=U*M*T := by
    have he : (Y+j)*a^2*b^2*(X*R) = row a*row b*(I+L) := u.he
    rw [hA,hB,ht] at he
    have ha := d.pa.pos
    have hb := d.pb.pos
    have hX : 0<X := pow_pos d.pq.pos _
    have hR : 0<R := pow_pos d.pq.pos _
    apply Nat.eq_of_mul_eq_mul_left (show 0<a^2*b^2*(X*R) by positivity)
    linarith only [he]
  have hs : s ∣ G*(U*M*T) := by
    rw [← hW]
    change s ∣ G*(weight 61 s+j)
    rw [u.hbal]
    exact dvd_mul_left _ _
  have hs' : p^4+p^3+p^2+p+1=F*h := by
    rw [← hr,sig_pp pp]
    simp [Finset.sum_range_succ]
    ring
  have htd : T ∣ I+L := by rw [ht];exact dvd_mul_left _ _
  have hl : 0<L := Nat.lt_of_lt_of_le (by decide : 0<4) u.h.hl
  have hAu : b*X*U ≤ 2*a^2 := hA.symm.trans_le (row_bound h3a).le
  have hBm : R*M ≤ 2*b^2 := hB.symm.trans_le (row_bound h3b).le
  have hu1 : p ∣ U → SqSingle a (b*X) Y Z := by
    intro hd
    refine single_charge wall hp h16 d.pa h16a ?_ hcost
    rw [hA,mul_comm p]
    exact Nat.mul_dvd_mul_left _ hd
  have hm2 : p^2 ∣ M → SqB b R Y Z := by
    intro hd
    refine square_charge_b d u hba hp h16 ?_ hcost
    change p^2*R ∣ row b
    rw [hB,mul_comm (p^2)]
    exact Nat.mul_dvd_mul_left _ hd
  have ht4 : 2^5 ≤ h ∨ p^4 ∣ T := by
    by_cases hpu : p ∣ U
    · left
      have hpa' : p ∣ row a := by rw [hA];exact dvd_mul_of_dvd_right hpu _
      exact (by decide : 2^5 ≤ 41).trans (square_fee_plus wall hp h16 d.pa hpa')
    by_cases hpm : p ∣ M
    · left
      have hpb' : p ∣ row b := by rw [hB];exact dvd_mul_of_dvd_right hpm _
      exact (by decide : 2^5 ≤ 41).trans (square_fee_plus wall hp h16 d.pb hpb')
    right
    have hgp : ¬p ∣ G := fun hd => h0 (Nat.le_of_dvd u.hg hd)
    have hcop := (pp.coprime_iff_not_dvd.mpr hpu).mul_right (pp.coprime_iff_not_dvd.mpr hpm)
    apply (hcop.pow_left 4).dvd_of_dvd_mul_left
    apply ((pp.coprime_iff_not_dvd.mpr hgp).pow_left 4).dvd_of_dvd_mul_left
    exact hp.dvd.trans hs
  have two : p^2 ∣ T → SqLow Y Z I L ∨ (SqHigh a Y Z I L ∧ (p^3 ∣ T → SqOver Y Z I L)) := by
    intro ht2
    by_cases h1 : F^3≤I
    · exact .inl (cubic61 (ht2.trans htd) h1 (show I=61^i from rfl) hx pp op
        (ht4.imp_right fun hd => hd.trans htd) hs' h16
        (hp.val_le (by decide)) hp.hg u.h.hl u.h.hlq hcost)
    right
    have hid : I ∣ F^3 := by
      unfold I at h1 ⊢
      rw [hx,← pow_mul] at h1 ⊢
      exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right d.pq.one_lt).mp (le_of_not_ge h1))
    obtain ⟨E,hE⟩ := hid
    exact over_high d u pp hpa h16 hx hF (fun h => h0 (Nat.le_of_dvd u.hg h)) hp.dvd hp.hx
      hp.hg hr (hp.val_le (by decide)) hcost ht (show I=61^i from rfl) hE ht2
  constructor
  case right =>
    rcases ht4 with h32|ht4
    · exact .inl (turn_plus d u hp pp op (fun hd => h0 (Nat.le_of_dvd u.hg hd)) hx hr hF hcost h32)
    right
    rcases two ((pow_dvd_pow p (by decide : 2≤4)).trans ht4) with hlo|hhi
    · exact .inl hlo
    exact .inr (hhi.2 ((pow_dvd_pow p (by decide : 3≤4)).trans ht4))
  by_cases hu' : p^2 ∣ U
  · left
    refine ⟨?_,hu1 ((dvd_pow_self p (by decide : 2≠0)).trans hu'),?_⟩
    · refine square_charge_plus wall hp h16 d.pa h16a ?_ hcost
      rw [hA,mul_comm (p^2)]
      exact Nat.mul_dvd_mul_left _ hu'
    by_cases hm' : p^2 ∣ M
    · exact .inl (hm2 hm')
    have he : p^4 ∣ G*(M*U*T) := by rw [mul_comm M U];exact hp.dvd.trans hs
    have h11 : 11 ≤ h := by
      apply le_trans (by decide : 11≤41)
      apply square_fee_plus wall hp h16 d.pa
      rw [hA]
      exact dvd_mul_of_dvd_right ((dvd_pow_self p (by decide : 2≠0)).trans hu') _
    exact .inr (slot_more pp (lt_of_not_ge h0) u.hg hm hu hT he hm' hu'
      hAu (show I=61^i from rfl) hx hp.hg hl htd hs' (hp.val_le (by decide)) hcost h11)
  right
  by_cases hm' : p^2 ∣ M
  · left
    have h11 : 11 ≤ h := by
      apply le_trans (by decide : 11≤41)
      apply square_fee_plus wall hp h16 d.pb
      rw [hB]
      exact dvd_mul_of_dvd_right ((dvd_pow_self p (by decide : 2≠0)).trans hm') _
    have hw : Y=61^((sig s).factorization 61+1) := by rw [pow_succ']
    have he : p^4 ∣ Y+j := by
      have hpg : ¬p ∣ G := fun hd => h0 (Nat.le_of_dvd u.hg hd)
      apply ((pp.coprime_iff_not_dvd.mpr hpg).pow_left 4).dvd_of_dvd_mul_left
      change p^4 ∣ G*(weight 61 s+j)
      rw [u.hbal]
      exact dvd_mul_of_dvd_right hp.dvd _
    refine ⟨hm2 hm',slot_more pp (lt_of_not_ge h0) u.hg hu hm hT (hp.dvd.trans hs)
      hu' hm' hBm (show I=61^i from rfl) hx hp.hg hl htd hs' (hp.val_le (by decide)) hcost h11,
      slot_link pp (lt_of_not_ge h0) u.hg hu hm hT (hp.dvd.trans hs) hu' hm' hBm
        (show I=61^i from rfl) hx hp.hg hl htd hs' (hp.val_le (by decide)) hcost h11 op hw hF
        he u.haj,?_⟩
    by_cases h1 : p ∣ U
    · exact .inl (hu1 h1)
    right
    by_cases h2 : p^3 ∣ M
    · left
      unfold SqBig
      apply slotMore_pay3 (by decide) hf hc
      rw [mul_comm (p^3)]
      exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd hm h2)).trans hBm
    right
    exact (two (slot3 pp (lt_of_not_ge h0) u.hg hu hm hT (hp.dvd.trans hs) h1 h2)).imp_right And.left
  right
  obtain ⟨ht2,ht3⟩ := slot2 pp (lt_of_not_ge h0) u.hg hu hm hT (hp.dvd.trans hs) hu' hm'
  rcases two ht2 with hlo|⟨hhi,hover⟩
  · exact .inl hlo
  exact .inr ⟨hhi,ht3.imp hu1 hover⟩

lemma SqTotal.sq (d : SqTotal a b X R Y Z I L) :
    SqGate Y Z ∨ SqPart a (b*X) Y Z ∨ SqB b R Y Z ∨
      SqLow Y Z I L ∨ SqHigh a Y Z I L := by
  unfold SqTotal at d
  rcases d.imp_right And.left with hg|ha|hb|hl|hh
  · exact .inl hg
  · exact .inr (.inl ha.1)
  · exact .inr (.inr (.inl hb.1))
  · exact .inr (.inr (.inr (.inl hl)))
  · exact .inr (.inr (.inr (.inr hh.1)))

lemma SqTotal.gu (d : SqTotal a b X R Y Z I L) :
    SqGate Y Z ∨ SqPart a (b*X) Y Z ∨ SqLow Y Z I L ∨
      SqHigh a Y Z I L ∨ SqFill b R Y Z I L := by
  unfold SqTotal at d
  rcases d.imp_right And.left with hg|ha|hb|hl|hh
  · exact .inl hg
  · exact .inr (.inl ha.1)
  · exact .inr (.inr (.inr (.inr hb.2.1)))
  · exact .inr (.inr (.inl hl))
  · exact .inr (.inr (.inr (.inl hh.1)))

lemma SqTotal.guLink (d : SqTotal a b X R Y Z I L) :
    SqGate Y Z ∨ SqPart a (b*X) Y Z ∨ SqLow Y Z I L ∨
      SqHigh a Y Z I L ∨ SqLink a b R Y Z I L := by
  unfold SqTotal at d
  rcases d.imp_right And.left with hg|ha|hb|hl|hh
  · exact .inl hg
  · exact .inr (.inl ha.1)
  · exact .inr (.inr (.inr (.inr hb.2.2.1)))
  · exact .inr (.inr (.inl hl))
  · exact .inr (.inr (.inr (.inl hh.1)))

lemma SqTotal.gm (d : SqTotal a b X R Y Z I L) :
    SqGate Y Z ∨ SqB b R Y Z ∨ SqLow Y Z I L ∨
      SqHigh a Y Z I L ∨ SqFill a (b*X) Y Z I L := by
  unfold SqTotal at d
  rcases d.imp_right And.left with hg|ha|hb|hl|hh
  · exact .inl hg
  · rcases ha.2.2 with hb|hf
    · exact .inr (.inl hb)
    exact .inr (.inr (.inr (.inr hf)))
  · exact .inr (.inl hb.1)
  · exact .inr (.inr (.inl hl))
  · exact .inr (.inr (.inr (.inl hh.1)))

lemma SqTotal.sq3 (d : SqTotal a b X R Y Z I L) :
    SqGate Y Z ∨ SqSingle a (b*X) Y Z ∨ SqB b R Y Z ∨
      SqLow Y Z I L ∨ SqOver Y Z I L := by
  unfold SqTotal at d
  rcases d.imp_right And.left with hg|ha|hb|hl|hh
  · exact .inl hg
  · exact .inr (.inl ha.2.1)
  · exact .inr (.inr (.inl hb.1))
  · exact .inr (.inr (.inr (.inl hl)))
  · rcases hh.2 with hs|ht
    · exact .inr (.inl hs)
    exact .inr (.inr (.inr (.inr ht)))

lemma SqTotal.gum (d : SqTotal a b X R Y Z I L) :
    SqGate Y Z ∨ SqSingle a (b*X) Y Z ∨ SqBig b R Y Z ∨
      SqLow Y Z I L ∨ SqHigh a Y Z I L := by
  unfold SqTotal at d
  rcases d.imp_right And.left with hg|ha|hb|hl|hh
  · exact .inl hg
  · exact .inr (.inl ha.2.1)
  · exact .inr hb.2.2.2
  · exact .inr (.inr (.inr (.inl hl)))
  · exact .inr (.inr (.inr (.inr hh.1)))

lemma SqTotal.tur (d : SqTotal a b X R Y Z I L) :
    SqGate Y Z ∨ SqTurn a Y Z ∨ SqLow Y Z I L ∨ SqOver Y Z I L := by
  unfold SqTotal at d
  exact d.imp_right And.right

end Empty.Wheel
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux Interpolation PairBudget
namespace Empty.Grid

open Extension
variable {a b c e s α β i T L G j : ℕ}

set_option maxRecDepth 7000 in
set_option maxHeartbeats 4000000 in
lemma wheelExtra (d : Data a b c 61 e s) (u : Budget a b 61 s α β i L G j)
    (hf : b ∣ row a) (ds : Setup a b 61 α β i T L 2 1) :
    Extra (params a b 61 α β i (61^3*G) L) := by
  have hz := u.large60 d (by decide)
  have hr := Wheel.rect61 d u hf ds hz
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · have h := hr.sq
    simp only [Wheel.SqGate,Wheel.SqPart,Wheel.SqLow,Wheel.SqHigh,Wheel.SqB,or_assoc] at h
    simp only [options,row_sq]
    rcases h with h|h|h|h|h|h|h|h|h|h
    · exact Or.inl (move_gate u.hI h)
    · exact Or.inr (Or.inl (move_pu u.hI h))
    · exact Or.inr (Or.inr (Or.inl (move_pm u.hI h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (move_l1 u.hI h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_l2 u.hI h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_l3 u.hI h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_l5 u.hI h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_l4 u.hI h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_h1 u.hI h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (move_h2 u.hI h)))))))))
  · have h := Wheel.turn61 d u (.inl hf) hz
    simp only [options,row_turn]
    rcases h with h|h|h
    · exact Or.inl (move_gate u.hI h)
    · exact Or.inr (Or.inl (move_turn1 u.hI h))
    · exact Or.inr (Or.inr (move_turn2 u.hI h))
  · have h := hr.gu
    simp only [Wheel.SqGate,Wheel.SqPart,Wheel.SqLow,Wheel.SqHigh,Wheel.SqFill,or_assoc] at h
    simp only [options,row_gu]
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h
    · exact Or.inl (move_gate u.hI h)
    · exact Or.inr (Or.inl (move_pu u.hI h))
    · exact Or.inr (Or.inr (Or.inl (move_l1 u.hI h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (move_l2 u.hI h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_l3 u.hI h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_l5 u.hI h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_l4 u.hI h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_h1 u.hI h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_h2 u.hI h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_mm0 u.hI h))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_mm1 u.hI h)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_mm2 u.hI h))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (move_mm3 u.hI h))))))))))))
  · have h := hr.gm
    simp only [Wheel.SqGate,Wheel.SqLow,Wheel.SqHigh,Wheel.SqFill,Wheel.SqB,or_assoc] at h
    simp only [options,row_gm]
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h
    · exact Or.inl (move_gate u.hI h)
    · exact Or.inr (Or.inl (move_pm u.hI h))
    · exact Or.inr (Or.inr (Or.inl (move_l1 u.hI h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (move_l2 u.hI h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_l3 u.hI h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_l5 u.hI h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_l4 u.hI h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_h1 u.hI h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_h2 u.hI h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_mu0 u.hI h))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_mu1 u.hI h)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_mu2 u.hI h))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (move_mu3 u.hI h))))))))))))
  · have h := Wheel.norm_strong61 d u (.inl hf) hz
    simp only [options,row_strong]
    rcases h with h|h|h|h
    · exact Or.inl (move_s1 u.hI h)
    · exact Or.inr (Or.inl (move_s2 u.hI h))
    · exact Or.inr (Or.inr (Or.inl (move_s3 u.hI h)))
    · exact Or.inr (Or.inr (Or.inr (move_s4 u.hI h)))
  · have h := hr.sq3
    simp only [Wheel.SqGate,Wheel.SqLow,Wheel.SqSingle,Wheel.SqOver,Wheel.SqB,or_assoc] at h
    simp only [options,row_sq3]
    rcases h with h|h|h|h|h|h|h|h|h
    · exact Or.inl (move_gate u.hI h)
    · exact Or.inr (Or.inl (move_single u.hI h))
    · exact Or.inr (Or.inr (Or.inl (move_pm u.hI h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (move_l1 u.hI h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_l2 u.hI h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_l3 u.hI h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_l5 u.hI h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_l4 u.hI h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (move_over u.hI h))))))))
  · have h := hr.gum
    simp only [Wheel.SqGate,Wheel.SqLow,Wheel.SqHigh,Wheel.SqSingle,Wheel.SqBig,or_assoc] at h
    simp only [options,row_gum]
    rcases h with h|h|h|h|h|h|h|h|h|h
    · exact Or.inl (move_gate u.hI h)
    · exact Or.inr (Or.inl (move_single u.hI h))
    · exact Or.inr (Or.inr (Or.inl (move_mm0 u.hI h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (move_l1 u.hI h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_l2 u.hI h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_l3 u.hI h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_l5 u.hI h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_l4 u.hI h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_h1 u.hI h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (move_h2 u.hI h)))))))))
  · have h := hr.tur
    simp only [Wheel.SqGate,Wheel.SqLow,Wheel.SqOver,Wheel.SqTurn,or_assoc] at h
    simp only [options,row_tur]
    rcases h with h|h|h|h|h|h|h|h|h
    · exact Or.inl (move_gate u.hI h)
    · exact Or.inr (Or.inl (move_tx1 u.hI h))
    · exact Or.inr (Or.inr (Or.inl (move_tx2 u.hI h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (move_l1 u.hI h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_l2 u.hI h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_l3 u.hI h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_l5 u.hI h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_l4 u.hI h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (move_over u.hI h))))))))
  · have h := hr.guLink
    simp only [Wheel.SqGate,Wheel.SqPart,Wheel.SqLow,Wheel.SqHigh,Wheel.SqLink,or_assoc] at h
    simp only [options,row_guLink]
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · exact Or.inl (move_gate u.hI h)
    · exact Or.inr (Or.inl (move_pu u.hI h))
    · exact Or.inr (Or.inr (Or.inl (move_l1 u.hI h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (move_l2 u.hI h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_l3 u.hI h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_l5 u.hI h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_l4 u.hI h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_h1 u.hI h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_h2 u.hI h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_mm0 u.hI h))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_mm1 u.hI h)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_mm2 u.hI h))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_link1 u.hI h)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (move_link2 u.hI h))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (move_link3 u.hI (by simpa only [pow_one] using h)))))))))))))))

end Empty.Grid
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux.Empty.Grid.WheelK00
open PairBudget Interpolation Packed

def g22 := onWheel (Rect.idx [196,2178,4096]) (Rect.idx [260,2371,4482,2309]) 2 3 12

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply22 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g22.list := by
  exact moveWheel u.ctx (Rect.idx [196,2178,4096]) (Rect.idx [260,2371,4482,2309])
    2 3 12 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [135429,723136,592000,721089,461056,2820227,1708226,1249538,2361539,854275,528706,659653,264452,721090,360640,295168,2232451,2820226,1443908,1706050,1837123,2035907,1968321,1509634,1446084,1640577,1184003,528518,36936,1380419,786562,393344,655489,1478724,331782,528387,528389,626692,2754754,393473,1118277,1902724,327875,135175,393347,327938,593990,723077,98500,98372,196673,294978,98368,196675,198726,1181892,200775,1247489,233664,200832,102464,200960,526657,131331,37248,133254,131204,33028,36872,1642626,921666,331778,2035844,198976,919617,329792,1314949,594180,330050,395461,135303,133443,67782,67590,67584,460803,198661,395266,198657,395268,657477,102598,36864,135553,790657,397377,135169,921793,397633,790785,332099,135554,67845,102720])
      (Rect.idx [196,2178,4096]) (Rect.idx [196,2178,4096]) (Rect.idx [260,2371,4482,2309])
      2 3 12 8 6 (by decide +kernel))

def g25 := onWheel (Rect.idx [192,2114,4096]) (Rect.idx [512,387,6218,2310]) 3 5 27

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply25 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g25.list := by
  exact moveWheel u.ctx (Rect.idx [192,2114,4096]) (Rect.idx [512,387,6218,2310])
    3 5 27 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [17289314624,10716531008,638161216,27004475712,8292532480,8784445697,9467461890,2498021632,10440853761,3642657026,18389340416,8150323457,778981634,29520697600,80495253761,126628534530,4600529217,6571247937,34444661057,437059776,874119361,1311178946,874119363,437059780,5802100928,10131409089,14670104770,7604603075,3484682436,15900774592,26248941761,41387462850,23802548419,17322840260,23110981824,72462833857,142686689474,169866664131,144564885700,21909307776,5706369408,8949715328,16682391936,1174929667,7905413379,32262902019,116141070595,191105152,573311105,1146620034,1337723011,1146620036,573311109,191105158,7928877184,22208843905,42721349762,45679775875,35817459844,13490065541,2484211846,11815524480,40898402433,93088684162,132939815043,144096270468,109037918341,63211313286,9967829314,25623923010,55971565890,64995662145,72797559106,1054034117,1262424261,77519100101,629932417,4167403905,646451264,2585792577,6464475202,10343157827,12282499140,10343157829,6464475206,2585792583,646451272,38484758913,3862960192,15499597889,39257708610,64033265731,78531139652,69707962437,47698090054,22922532935,8424659016,31564437889,683016452,16467560708,19872207108,65166514436,4324295104,12061608384,1933463687,12084728256,22971979911,6783080896,1090584899,5391878467,42644459843,373364736,1866799105,5600385026,11200763907,16801142788,19041294341,16801142790,11200763911,5600385032,1866799113,373364746,47234521411,209389766,2946568390,27228149958,2045378946,15385823618,19300929922,1796020297,17599175042,2384070917,10942927109,19033233669,2420654529,12262115777,118575240,22971929025,5840050312,9899219393,455344452,5923408196,1427493188,7801903428,1441432064,2420640256,921915591,1615974912,3178076359,1346738688,569196931,2701003139,5128835459,437065802,893114755,619317510,2151682310])
      (Rect.idx [192,2176,2114,4096]) (Rect.idx [192,2114,4096]) (Rect.idx [512,387,6218,2310])
      3 5 27 10 11 (by decide +kernel))

def g49 := onWheel (Rect.idx [130,2048]) (Rect.idx [194,2180,2305,4166,4291,4416]) 2 3 10

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply49 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g49.list := by
  exact moveWheel u.ctx (Rect.idx [130,2048]) (Rect.idx [194,2180,2305,4166,4291,4416])
    2 3 10 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [723136,114880,690304,821377,1280130,364608,790593,1544258,1577027,1478724,262272,262273,262274,526400,1050689,1574978,1050691,526404,395457,135168,397313,790530,921603,790532,397317,135174,332032,82113,592003,51456,725061,561344,790721,790722,329922,594048,1183873,1773698,1183875,594052,397569,65730,460932,280833,331846,233667,102720])
      (Rect.idx [130,2048]) (Rect.idx [130,2048]) (Rect.idx [194,2180,2305,4166,4291,4416])
      2 3 10 6 5 (by decide +kernel))

def g32 := onWheel (Rect.idx [195,2112]) (Rect.idx [2369,258,4481,2307,4293]) 2 3 10

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply32 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g32.list := by
  exact moveWheel u.ctx (Rect.idx [195,2112]) (Rect.idx [2369,258,4481,2307,4293])
    2 3 10 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [393408,200960,395392,657537,886914,886977,493824,98432,98433,98434,196801,233664,692417,987330,100416,198721,297026,198723,100420,196864,493699,36864,102401,200706,233475,200708,102405,36870,592064,1083586,690433,200832,594049,1085570,1183875,888964,198976,98498,954563,98561,594177,594178,231556,299329,493763,37248,102464,299073,593986,692291,593988,299077,102470,198914,397445,231745,495812,33026,495875,102720,102722,100548,102785,100611,102534,200901])
      (Rect.idx [195,2112,4096]) (Rect.idx [195,2112]) (Rect.idx [2369,258,4481,2307,4293])
      2 3 10 6 6 (by decide +kernel))

def g48 := onWheel (Rect.idx [64]) (Rect.idx [4102,193,2179]) 2 3 7

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply48 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g48.list := by
  exact moveWheel u.ctx (Rect.idx [64]) (Rect.idx [4102,193,2179])
    2 3 7 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [51392,37056,32896,32897,32898,51328,116865,116866,69760,135297,135298,34880,67649,100418,67651,34884,69696,135233,200770,135235,69700,36864,102401,200706,233475,200708,102405,36870,49345,37057,84099,69763])
      (Rect.idx [64,2048]) (Rect.idx [64]) (Rect.idx [4102,193,2179])
      2 3 7 6 5 (by decide +kernel))

def g23 := onWheel (Rect.idx [194,2113]) (Rect.idx [322,2433,4293]) 2 3 10

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply23 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g23.list := by
  exact moveWheel u.ctx (Rect.idx [194,2113]) (Rect.idx [322,2433,4293])
    2 3 10 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [102785,692417,233664,987266,200832,594049,559297,428224,297216,495684,299073,561218,102464,626755,987267,493698,297088,460929,114944,200960,493762,36870,36864,233475,102405,200706,102401,200708,198787,114945,889026,297217,115008,594177,594052,102720,82178,757955,528642,35137,299329,233541,133315,82241,51396,114881,114882,100420,198721,297026,100416,198723,69702,51584,34948,299204,37248,49474,364803,102722,84353,102597,100672,200837])
      (Rect.idx [194,2176,2113,4096]) (Rect.idx [194,2113]) (Rect.idx [322,2433,4293])
      2 3 10 6 7 (by decide +kernel))

def g27 := onWheel (Rect.idx [195,2176,2118,4096]) (Rect.idx [514,389,6220,2312,2625]) 3 6 61

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply27 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g27.list := by
  exact moveWheel u.ctx (Rect.idx [195,2176,2118,4096]) (Rect.idx [514,389,6220,2312,2625])
    3 6 61 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [0x6a17dbb929b1d4180,0x889017bd823e08980,0x800b505528d6d180,0x43813049acd398140,0x7051cd3ff382d8141,0x59ea3a5424a160142,0x3010c230db5b80940,0x3a5aa210112e10941,0x805f145e67fac0942,0x1c3e6c2952f2b9140,0x14d97c1996688d1141,0x28a72adc6f92819142,0x6e7f0cb80f0734181,0xc5a46c82527f58981,0x4a7588fdc54371181,0x21ead0b26b9264100,0x4cf3ca79601c54101,0x78e70ddf20dcd4102,0x6104afe00a7894103,0x36e5ffb7e22534104,0x9bf1dedc04d130900,0x1aa3486803e9a90901,0x28394002b1e8e90902,0x2111316c724f6a8903,0xb64a5d0cb64cd0904,0x26930f73cc9c25100,0x1431979c032571101,0xdf8ece4c15e969102,0x2735e093625e469103,0x3447dd718fd2409104,0x19214622ee9a2c1c0,0x686ae74e3f48f5900,0x166256fce45a975901,0x2ee7f7085c3af7d902,0x3d2e85c844af245903,0x38cb2061f4405ed904,0xccf3e998a13649c0,0x1be863a4f730211c0,0x12d59779b44298143,0xb0dc41f3007319c0,0x7d9aa4f6495f28943,0x357864f71c2d879143,0x3a4caeb7845380c0,0xaee60c268cfa80c1,0x15dcc184d19f500c2,0x19818c7049e4880c3,0x15dcc184d19f500c4,0xaee60c268cfa80c5,0x3a4caeb7845380c6,0x281bbc95199a0c8c0,0x8527821a02c4ec8c1,0x113306d18ff293c8c2,0x159e347d2c1f8e48c3,0x132c32d37294f748c4,0xa9a8c7a76a33248c5,0x36e74ce2d1720c8c6,0x44f26e4b32f150c0,0x55321dc4bcd7210c1,0xf06e8b3b0b9d290c2,0x1d0fd0877f2f5890c3,0x1d07ede22efb3510c4,0x14333d47fcf36b90c5,0x38321ffd9722a10c6,0x3d469ce3c7ba8c182,0x55abf34f6e638d8c0,0x14663493dc297b58c1,0x30342eaec92bf2d8c2,0x46944c1be588f7d8c3,0x4a84a7fc4adc15d8c4,0x32cfd699acfecbd8c5,0x15e680f3cbb9bd58c6,0x7d8c20acb5d208982,0xaf0c9bbf270c71182,0xaf2bc522164b4105,0x1a7dd44cd1570d980,0x72cd83a0311545981,0x93d2c0c36dca05982,0x3ab800bb04b24c905,0x2f46c85bb4e5ed9105,0xcd61d0ded17901c1,0x2313cbf4b4dce85905,0x833df75bcc100880,0x20cf7dd6f30400881,0x5206ba995f8a00882,0x833df75bcc1000883,0x9bd995bd025300884,0x833df75bcc1000885,0x5206ba995f8a00886,0x20cf7dd6f30400887,0x833df75bcc100888,0xaf862676f6ef2c9c1,0x1ac0e6e2557fc5080,0x6831f277a9c4f5081,0xf63b61b7e3c37d082,0x167c1d811947045083,0x16af09d39fda875084,0xd60ef4496a9055085,0x1fe989a6274aad086,0x519cecb3896221087,0x54cbb1dbf29a51088,0x84139776ee1e591c1,0x1a9736911a910c144,0x29069631a9c095880,0x9c71a282dbbb75881,0x18c37cd099a4435882,0x28635651542ac25883,0x336e993045f5fd5884,0x308705e94e36495885,0x25b0d54aebc4315886,0x1610fbca313db25887,0xb05b8eb3f72775888,0x1a4d23f72af4759c1,0x69d6fd1d4a5838944,0x23e0b9311dd9271144,0x20107aeeee561c200,0x4e60ba25d26515940,0x1251330886d45f5941,0x21d77057ce73ac5942,0x279196625bc6575943,0x1c4184e55009885944,0xfba1f980f09c8c7,0x1ff4ba3f458ba8a00,0x2a27880b355c0d0c7,0x49082b49e425d200,0x4b71c4db2528183,0xca8be98d715ed8c7,0xf5f5715e7a9e1a00,0x1a5ba74dd79b10983,0x797ae61349ca1040,0x25f667e6070f21041,0x71e337b2152d61042,0xe3c66f642a5ac1043,0x155a9a7163f8821044,0x18337bd5d7b33e1045,0x155a9a7163f8821046,0xe3c66f642a5ac1047,0x71e337b2152d61048,0x25f667e6070f21049,0x797ae61349ca104a,0x124fd6516fe95a1183,0xea499ecc3694106,0xaaad612853a05840,0x3349367f2af1c5841,0x921ce8d72a2f8d842,0x10f0a9998bf9e2d843,0x16bdab182577c3d844,0x156714c2be6f635845,0xd37a94c0206a6d846,0x29e917561b869d847,0x417a2c415d6c59848,0x56bc1f3501ce51849,0x363de50cb2c58984a,0xc383c9cfda210d983,0x67cf34f91b0d24906,0x187305a450afff9106,0x724b3c5ebce401c2,0xe468ebfe8742cd906,0x66dc5f2f11a58c9c2,0x2aeda474b58131089,0x52f3746b907f311c2,0x42fa3a54baf94145,0x3aba6a5ccc2075889,0x35fc93a5e43959c2,0x23d28acef38b88945,0x10130a6e44af329145,0x156051f49ee414201,0xe8d5c4395a39800,0x5750299581d51801,0x13198918b46699802,0x2d79c053339ef1803,0x51db26fc29b7b1804,0x729936943a6791805,0x803dbd1396b0d9806,0x729936943a6791807,0x51db26fc29b7b1808,0x2d79c053339ef1809,0x13198918b4669980a,0x5750299581d5180b,0xe8d5c4395a3980c,0xcbb4796086a3b5945,0x3f2e375bc57688c8,0x1c69450ae1e7e0a01,0x3818ebde63a57d0c8,0x272a3828c470fd201,0x626db6a5a429c184,0x34e9ccec1b3cf18c8,0xdc908c6ad71c1a01,0x3b5ad1c9f314f4984,0xe1756ed84cfb31184,0x1444ee76c88a5984b,0x6b341a7c7a62d5984,0x1b4922e2e62cac907,0xab028fa4f720ca40,0x7b4be55263fec9107,0x93cde7c64ed19240,0xd8d7dbb96e3181c3,0x2ce4b9e387cea5907,0x738f89671e499a40,0xc96342ba27b149c3,0xa06fed8c251c908a,0x37c38df10bd3211c3,0x9c3114882464146,0x1098c82825d9d588a,0x1d5bd51df4812d9c3,0x979c7f9c93464946,0x17de99102e5011146,0xab028fa4f720c202,0x21b15e91df13f5946,0x19caaf7e1421f0a02,0x9568db45fbab50c9,0x628eadce1ce65d202,0xc33d59aa2d78185,0x22023caf3b1fe18c9,0x25b2afef355c61a02,0xd56d2fbf3d03c985,0x84dd6f0f51aca9185,0x3a4caeb78453984c,0x4a2edd593dae15985,0x3a63ec60b2194908,0x156051f49ee414a41,0x1e93f036763859241])
      (Rect.idx [258,195,2176,2118,4096]) (Rect.idx [195,2176,2118,4096]) (Rect.idx [514,389,6220,2312,2625])
      3 6 61 12 11 (by decide +kernel))

def g41 := onWheel (Rect.idx [195,2114,4096]) (Rect.idx [258,2370,4482]) 2 3 10

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply41 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g41.list := by
  exact moveWheel u.ctx (Rect.idx [195,2114,4096]) (Rect.idx [258,2370,4482])
    2 3 10 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [196800,297088,559233,788610,233664,692417,1085634,102720,98432,98433,98434,196801,98560,100416,198721,297026,198723,100420,493699,395456,788673,886978,592129,36864,102401,200706,233475,200708,102405,36870,200832,594049,1085570,1183875,888964,1052867,37248,98498,98561,231556,493763,297216,395522,231745,102464,299073,593986,692291,593988,299077,102470,397445,594116,594177,790786,594179,299329,299330,33026,100548,100611,100672,100674,102534,200901,200960,200964,102723,102785,102786])
      (Rect.idx [195,2177,2114,4096]) (Rect.idx [195,2114,4096]) (Rect.idx [258,2370,4482])
      2 3 10 6 6 (by decide +kernel))

def g19 := onWheel (Rect.idx [192,2113]) (Rect.idx [448]) 2 3 9

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply19 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g19.list := by
  exact moveWheel u.ctx (Rect.idx [192,2113]) (Rect.idx [448])
    2 3 9 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [53696,413764,315457,544834,151616,512067,446656,84160,872578,315520,610433,708801,100545,166144,610435,116866,116864,84097,446720,98560,100546,807106,98561,610561,315712,53254,53248,249859,118789,217090,217092,315524,381123,65794,479490,362817,493825,51332,184389,133315,33089,166272,151936,315713,198976,35012,196801,116804,215105,313410,116800,215107,98498,86086,151748,67843,53381,119043,33090,151874,199041,119169,118785,49600,115072,35264,49537,196800,198914,67906])
      (Rect.idx [192,2176,2113,4096]) (Rect.idx [192,2113]) (Rect.idx [448])
      2 3 9 6 9 (by decide +kernel))

def g50 := onWheel (Rect.idx [128,2053]) (Rect.idx [200,387,2186,325,512,4172]) 2 6 37

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply50 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g50.list := by
  exact moveWheel u.ctx (Rect.idx [128,2053]) (Rect.idx [200,387,2186,325,512,4172])
    2 6 37 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [42433988282752,0x98adc470180,21853914337600,0xf73f3eb1141,1618009067842,31351929948480,40464618899777,34743467395394,5684993048896,5069492044097,9223543800130,0xb07a5001100,0xaa0a2a79101,9604959080706,0xf37444ed103,17925282517252,0xbeb87a64900,33642335848705,62431975000322,65009172105475,52726581643524,150985457920,2665739419905,6325974335746,0x95b67528103,8314965328132,1775775715520,517976707265,0xa4d71a250c2,35980826988739,56941340545220,60869841866949,42439003820230,0xd805d939181,2970376915136,5515377854657,6852938221762,1928072693955,0x9ad690a88c4,0xf67a5dc88c5,0xad4d7c508c6,53825183893889,502190555328,1835316101313,3670632186050,4501567193283,3341887717572,1177827164357,484042866886,26239128994177,120871800960,1281245941889,6260236816514,0xfc86b831083,30039388917892,38156337713285,34817436356742,23724201545863,0xa0a0d031088,36443593593155,50555193472,859709704321,5436718942338,0xf1656a80883,34492484421764,50120553334917,54748389214342,43596490606727,25692623734920,8504389044547,1314977874048,5259911495809,0xbf5abe40082,21039645982851,24984579604612,21039645982853,0xbf5abe40086,5259911495815,1314977874056,3997316038979,112000634944,888747626561,4967454150722,0xf03fca01043,39558197579844,69817203527749,95773501689926,0x5cc0d9ea1047,85509848928328,54802840457289,26411558113354,0xe693f9dd105,0xe22cefb11c0,2629955749952,0xbf5abe40841,39449336219714,78898672437315,0x6ba30b040844,0x79fd0c7c0845,0x6ba30b040846,78898672437319,39449336219720,0xbf5abe40849,2629955749962,23936942491909,28233932556736,4654730412293,0xb8aea8a01c0,657488941056,3944933625857,0xc8ec1491002,32874446852099,59174004330500,82843606061061,92705940115462,82843606061063,59174004330504,32874446852105,0xc8ec149100a,3944933625867,657488941068,19184737865927,25348861137280,8499342774658,5741946702023,31289397660034,657488937159,0xadaa83f0182,3404822581385,31580367180100,9862334056585,17617077995844,4612817043780,8547356184651,1637659889926,5698146308545,8253524363526,19978128640449,843510055174,0x98eec2e01c1,4446478029000,0xf53158ed183,782064617672,4151468624259,328744468680,6550093136259,410022383754,0xebda5815145,6049083232768,2301211281546,0xad1bc790945,0x98eec2e4a00,458765287749,6345634152960,1643722346572])
      (Rect.idx [128,2112,2053,4096]) (Rect.idx [128,2053]) (Rect.idx [200,387,2186,325,512,4172])
      2 6 37 12 10 (by decide +kernel))

def g42 := onWheel (Rect.idx [194,2112]) (Rect.idx [256,6592,2369,4481]) 3 3 12

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply42 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g42.list := by
  exact moveWheel u.ctx (Rect.idx [194,2112]) (Rect.idx [256,6592,2369,4481])
    3 3 12 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [3166400,2087168,2183296,3625089,4640898,4051137,1888512,809024,2086977,3954754,4249667,3561540,2218176,4839617,6314178,409792,4151553,1300800,903296,903297,903298,395457,395520,1101888,2183233,3264578,2183235,1101892,2478211,3264706,1298689,251904,710657,1398786,1628163,1398788,710661,251910,807232,1693765,1693824,4151425,6609026,5724291,3266692,4118723,3758338,98560,2087233,547200,116930,493825,592192,1036420,512195,610562,168257,612422,201088,809093,1497284,1497347,1104194,711041,121280,461058,395585,200900,119043,594305])
      (Rect.idx [194,2112,4096]) (Rect.idx [194,2112]) (Rect.idx [256,6592,2369,4481])
      3 3 12 6 7 (by decide +kernel))

def g40 := onWheel (Rect.idx [257,197,2176,2120,4096]) (Rect.idx [2624,513,6658,6344,2373,4547]) 3 5 45

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply40 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g40.list := by
  exact moveWheel u.ctx (Rect.idx [257,197,2176,2120,4096]) (Rect.idx [2624,513,6658,6344,2373,4547])
    3 5 45 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [0x2580eceb715140,7686872276257088,772195566934272,6317643233220865,0x33a1564388d902,0x66f0d60c54140,6858730245148928,0x3cabac9f65d101,0x6849f864535102,454394855020928,0x578943983c5141,8749506096777472,0x2b2a6912634901,0x3be370fbedc902,8780969177862528,0xdf7a38c858c0,0x7ff6222ce58c1,5966869734185154,0x23eb658bd658c3,0x2860d684bcd8c4,9392835876473153,0x4976a54454100,0x488b2f6dcc101,0x489423c004102,0x4bc6cdde7fd903,6281716642007424,0xb31725415d0c0,8378240270028993,0x396db9a446d0c2,0x3e8a8f9a1650c3,0x34e540b9f5d0c4,0xafe58f38141,670871694334272,8154697171622209,0x3de88fcf81d942,0x5bb460d4945103,0xa8f320bc98180,7776682376747393,0x68baaa9fcc8c0,0xcf2edaf1348c1,5449249085114562,0xcaddd54f948c3,0x64879c7bbc8c4,0x67a1292e2ed142,0x8a79951299c0,50392948529280,397213153220737,0x3b499b6efd882,0x67aa175f6d883,0x71c0da771d884,0x591f27e7c5885,713537582946438,8086375425165571,0x3f590fadb4d181,2264413487296,4528826958017,6793240428738,4528826958019,2264413487300,9199817153665221,7653947436321090,5456019901469120,0xbdf89e675080,597622301806721,0x4288fe83a5082,0x49f2420da5083,0x3d268a97b5084,482407654510725,0x8611da445086,0xe2818450103,0x41c878d34e5904,0xa5de01ab44981,7056073821868229,0x504fd2bc4c142,0x524f62bb885943,0xa4794f0249c0,3913486682240,0xaad89f2c881,23480920000642,27394406664323,23480920000644,0xaad89f2c885,3913486682246,0x4095426098d104,0x971ba347c8181,0x32c6b351205982,88793528145984,356360504121409,890416434157634,0x50eab0d7b1843,0x5fb0ea2e91844,0x4ffaa68c79845,863893690357830,330807412594759,70894959663176,35908966680773,0x3fce4980085143,0x5d005e4e501c0,0xe76d84bc2d9c1,0xa0636504d887,4685137599678724,0x3db2ef79a45182,0xace928231a00,4323713536064,0xfbac5a25041,43237135175746,69179416268867,82150556815428,69179416268869,43237135175750,0xfbac5a25047,4323713536072,5441356918544582,0xc63ef2ed4943,9114536322814401,0xec2d8f81087,615340294404,0x2498ff80815905,0xb7f5c3d358982,0x5853c5b8cd200,0x8c32debc450c6,6435468362051,0x37b8e2d465d944,0xf58d26cd209c1,959917938688,4799589603329,0xd18797f5802,28797537507331,43196306249732,48955813746693,43196306249734,28797537507335,0xd18797f5808,4799589603337,959917938698,5901038568296709,288437853438338,0x34c46db2aad983,356345573575168,7871262349385,2059300063430,0xa2af365c75144,0x48bedb99081c1,6631291550587330,36111079446664,21905661790469,0x8679f5e015183,0x542aece2c5a01,0x7bf89bf4d58c7,0x7b7782a07c944,0x8a051349ed1c2,0x9a8b69949a40,4258064322696,0x9b5391b13d906,0x97f4f97400983,972218990973441,46213632692423,410226868548,6413427317561669,311325042805186,387512831726144,0x92e93978b5106,3746065039747,7020116578195844,0x6da3395d58a01,2264413493322,0x41cdbab1a9145,94846496637378,5086209264736707,63006877403712,0xbb774909889,689155279110,0x3e20da8c09184,63006877385217,0x66978631b5a02,630831617530056,0xf8ed15bc945,0xe844c92a611c3])
      (Rect.idx [257,197,2176,2120,4096]) (Rect.idx [257,197,2176,2120,4096]) (Rect.idx [2624,513,6658,6344,2373,4547])
      3 5 45 10 11 (by decide +kernel))

def g24 := onWheel (Rect.idx [192,134,2112,2056]) (Rect.idx [576,451,2186,326]) 2 6 52

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply24 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g24.list := by
  exact moveWheel u.ctx (Rect.idx [192,134,2112,2056]) (Rect.idx [576,451,2186,326])
    2 6 52 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [0x2bb456fc5f6a0180,0x4414a66ef6e4980,0x1d98084d9fd25180,0x3cb9cac4abb4140,0x2a2b69eb7e74141,0x351edbcfd2d4142,0x112386c55588c940,0x1280daa5bf614941,0x22be58e36fee4942,0x1d26a11f71275140,0x3bb481f09497d141,0x5a3b2faa5242d142,0x22944161a5790181,0x10cef12b3bb60981,0x844cb4b556c100,0xbf2f85fbec4101,74397220323082498,0x4abc8fd71c4103,9003925853716740,0x2d2db78573a95181,0x121ac50ab7b54900,0x23a8270180374901,0x34382469bbb34902,0x2025c0d521724903,0xd2e236865974904,0x10931736bbbc5100,0x29ea0561b3295101,0x54d3a61cf3b15102,0x604d40e577c4d103,0x5a3f2dc584765104,0x2838e926dbfc81c0,0xe125831d15e89c0,0x73c5afe6288143,0x182a075cba3ad1c0,0x1551c2b74d924943,6750846358208704,0x469f8ecfa1c0c1,0x8a6680d799c0c2,0x9b5d1e49ae40c3,0x7d7f75d6ffc0c4,0x355b4f256a40c5,0xae43dea44c0c6,0x3e6d680dc7da5143,0x2b65e90026c8c0,0x3b48e5bc9448c1,0x394d91f63048c2,0x5cbdcd537908c3,0xb21eb854c888c4,0xe3c302507508c5,0x6f78f0460b08c6,0x7335d3905ffd0c0,0x14dde3f27f64d0c1,0x29309dbbed3cd0c2,0x2e9172ea3d8950c3,0x2734fea7281850c4,0x1288244429c150c5,0x624fb6c5482d0c6,0x85f83467b170182,0x354f7ca913b10982,0x273d97012d0105,0x37c2519bcaa3d182,0x3ceb0e73c380905,640894263754880,0x91b8f4bb80081,6408942637547650,0x246e3d2ee00083,0x2b42e8a7aa0084,0x246e3d2ee00085,6408942637547654,0x91b8f4bb80087,640894263754888,0x310bb584fef1d105,0x2379ba709e9c01c1,0x26b5332359c880,0x96d8bddc45c881,0x1701a94d9154882,0x23755e03ab34883,0x2815602e68cc884,0x1ef0b1ed1aec885,74771776160090246,0x42693d63a14887,0x796e548388888,0x34db3af9e4e089c1,0x9eb148cbdd5080,0x29ea1ddce3b5081,0x6dd4052466bd082,0xbbd3616444c5083,0xf11b9af5c9e5084,0xe427f63d16d5085,0xa6f632eabf2d086,0x58f6d6aae125087,0x23ae9d195c05088,0xc5885ba5624144,0x17a4f543404ad1c1,0x13f46ed6e3b9c944,0x5e1cc8b9180c7,0x1fdf873ca469d144,0x22d7577799a4200,0x29fb02012908c7,0xd2d010167398a00,0x29170a0f7190c7,0xf5b17d33ffc183,0xb11bf6f24965200,0xc24bf0fa0840,0x3cb7bb4e20841,0xb62731ea60842,6408942637549635,9613413956323396,0x26b52101ce0845,9613413956323398,6408942637549639,0xb62731ea60848,0x3cb7bb4e20849,0xc24bf0fa084a,0x2fe31390763f0983,7304347459506240,0x812e9aa5765041,0x182685e06eb5042,0x301f81f462cd043,0x47eaf43bdc4d044,0x511d904ec9d5045,0x472bb17aa635046,0x2f0e4729833d047,0x1742d4e209bd048,0x79367d43355049,6503229629812810,5076467264438534,0x1b410409e79ed183,0x1d7125d59ac0906,0x14ff0385bf225106,0xe67d182780281c2,4539667701598345,0x8f9e94bcc7409c2,0x8f5ef9f17d5089,6281773534953797,0xab311907d03d1c2,0x3b6f099332cc945,0xc24bf0fa5000,0x48dc7a5dc5001,0xff03ac4825002,0x25f2d510d45003,0x444eb2b7e45004,0x5fa1609b0c5005,0x6b03d3b9b25006,0x5fa1609b0c5007,0x444eb2b7e45008,0x25f2d510d45009,0xff03ac482500a,0x48dc7a5dc500b,0xc24bf0fa500c,427262842503368,97066548228706629,0xc104e9e3a38201,0x9a49bc0e7c8c8,0x241c5e7cdf078a01,0x31098f810dd0c8,0xdfca4021274184,0x3bd057136175201,0xc548643c2838984,0x91b8f4bb904b,534078553145607,0xbab54d213c7d184,78455359014781504,0x6cd6e766530907,0x55b5d1d9298a40,0x1b6287abb03d107,0x2fc2ca079d801c3,0x40aea04caced240,854525685008522,0x5a65fb11c1809c3,7565257747583114,4617940124483910,0x19c7d20f4c3491c3])
      (Rect.idx [192,134,2112,2056,4096]) (Rect.idx [192,134,2112,2056]) (Rect.idx [576,451,2186,326])
      2 6 52 12 11 (by decide +kernel))

def g51 := onWheel (Rect.idx [128,70,2048]) (Rect.idx [2245,134,4481,2370,259,4169,384,4294,2183,4419]) 2 5 27

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply51 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g51.list := by
  exact moveWheel u.ctx (Rect.idx [128,70,2048]) (Rect.idx [2245,134,4481,2370,259,4169,384,4294,2183,4419])
    2 5 27 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [72089768256,106503147776,214040252673,321060376834,110905985344,67504607424,139526115521,269433180354,264331038915,250195087556,120929521985,4766337280,24038803713,24038803714,66110144832,35950497920,99243167873,189878014082,200003555459,155444744324,56201580677,10125545606,214557233411,22746859712,33827195073,44907530434,10494150851,586205380,40551682432,4244179265,42145825024,52259209473,52259209474,1537118272,6132437057,15307051074,24433594435,28948795460,24289382469,15114768454,5988225095,1473024072,120288022725,1569163392,4723509377,9463040130,11080272003,9527134340,4803627141,1617234054,187039650114,19272468739,1537114304,3074228417,4611342530,3074228419,1537114308,16044032,80138241,240373762,480727043,721080324,817221637,721080326,480727047,240373768,80138249,16044042,22553692544,43556438337,8608338055,16042048,64112705,160254018,256395331,304465988,256395333,160254022,64112711,16042056,107020128516,11666540741,16040064,48087169,96157826,112181379,96157828,48087173,16040070,80726692225,102040979778,10113401091,16044105,66110144896,57885561030,16025735,48839758147])
      (Rect.idx [128,70,2048]) (Rect.idx [128,70,2048]) (Rect.idx [2245,134,4481,2370,259,4169,384,4294,2183,4419])
      2 5 27 10 8 (by decide +kernel))

def g53 := onWheel (Rect.idx [128,2056]) (Rect.idx [2186,325,512,4172,263,450]) 2 6 40

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply53 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g53.list := by
  exact moveWheel u.ctx (Rect.idx [128,2056]) (Rect.idx [2186,325,512,4172,263,450])
    2 6 40 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [806165453556096,0x752f7c080180,478029809520960,851516507623745,902980356280642,451798679734592,681663486708033,982440511523138,0xcbd23fad4140,390272496714049,436242393416002,321996221911296,705063904153857,0x422245bfe9102,933083032588547,580583680086276,39176267139328,49547708123393,0x69793cc34902,297022909499651,0xca28a43b4904,6048587481344,0xa4516d94101,24389001134338,49319202472195,27471349203204,0x75f4532410c0,389150801596609,832771021574338,0x3ce807e9990c3,0x3ed081ab810c4,770288491139269,456286378922182,541920437473665,92940670372032,0xfdc6674088c1,567482012272834,679478963177667,614399730780356,344589443631301,0x8765863188c6,943535037794689,5954102395072,17635119792321,34874055983298,39808603783363,33120325370052,0xdee153800c5,4258562965702,0x8048d2978181,0xfcee1df9080,80696245751937,0xc92cdf9d1082,400600794927235,535954183590020,533506198212741,403795666866310,0xcc14bcd21087,89036050632840,529100143530307,4825198692480,18830741145729,46245288577154,71996707440771,82893078661252,66248418592901,38327935731846,0xb7032d20887,1680145647752,670686789617987,147740049536,590960148609,1477400346754,2363840544899,2807060643972,2363840544901,1477400346758,590960148615,147740049544,0xd4db726fc143,281861967936,1446244765761,4201095712834,7952340766787,0x9a87a35d044,9691777912901,5049587880006,669002764359,4181905739848,4381921939529,2706091413578,77468571537669,232764737600,1163823679553,3491471034434,6982942066755,0x986c3ac0844,0xacbeed40845,0x986c3ac0846,6982942066759,3491471034440,1163823679561,232764737610,0xe5864a7811c0,0xaebe8b10c905,752483922954688,0xcd542304105,567176004043200,190252388352,1141514309633,3995300073474,9512619216899,0xf92b1521004,23971800420357,26825586184198,23971800420359,0xf92b1521008,9512619216905,3995300073482,1141514309643,190252388364,0x947bef4290c7,444196817998208,286664970768770,27861437974727,409254260590978,734176035015,69409102479746,21959127208073,0x8d8794231144,975989065865,440821982644548,67870358028612,0xeda0f7104b,0xce37e72d106,0xcfe7f15f91c1,50256189180166,620692822346177,4771535847686,322022849446337,54395298812104,0x8f463dcbd183,9218290485448,0x8857631f0983,168996225224,19819569725827,2696947568778,0x5eb937b81145,126483875978,78668261003776,0x7f5ec1f6c945,0xf1576c254a00,21900461326661,0xe8274b6b8200,211508564044,44739548303623,34913553011138,36279220586759,45305501223362,264122401031,56665070633410])
      (Rect.idx [128,2112,2056,4096]) (Rect.idx [128,2056]) (Rect.idx [2186,325,512,4172,263,450])
      2 6 40 12 10 (by decide +kernel))

def g39 := onWheel (Rect.idx [194,2176,2117,4096]) (Rect.idx [385,4608,4294,6468,2497]) 3 4 33

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply39 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g39.list := by
  exact moveWheel u.ctx (Rect.idx [194,2176,2117,4096]) (Rect.idx [385,4608,4294,6468,2497])
    3 4 33 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [3856065581312,1509253466368,815181611264,2125438800064,4568157016257,9148499316930,498864200000,7160002826497,2872037591232,4067936585921,6051940387010,3173398729024,1325106763904,3779605960833,6903002634370,7374277613699,5586767714436,2256434940161,665923403968,665923403969,665923403970,557813057856,954114560128,2603231694977,4934757208194,5358053642371,4391344885892,88847597825,1285528885504,3590949837057,4414927968514,7996521238723,147973865792,1677564844353,622453704832,1244907391105,1867361077378,1244907391107,622453704836,0x92e7272d102,172726245760,650477180992,1913384998977,4055526938690,5125471475779,5237358204996,3590776690757,2137158457414,3179902814403,3827191402817,2461462861957,3565572016386,2104948937088,148253413440,444760232001,889520459842,0xf1a0249043,889520459844,444760232005,148253413446,1697130584256,4291630209217,6570845706434,5455800047811,2546016295108,75124394305,2059819372677,709393105154,2944393943299,385444776320,6486529888452,733556048193,1567452272962,163379091456,653516347393,1633790859266,2614065371139,3104202627076,2614065371141,1633790859270,653516347399,163379091464,7145677738243,308623344000,512024254849,762363910215,1984003819716,6431243227458,248222636480,665081124998,137017215235,1862266081665,266800797893,36203891010,522575565248,682408398982,638972991748,1803596138881,1906187587781,162019787074,695587805507,102874450368,3468740219140,205748896129,265818347906,266803484744,1588656853315,47164053953,1908201607,812817500420,2669725667714,136187533824,315284150470,474083920195,284819526081,185005168901,822394947970,102874468864,932726886598,0xecbbc65944,411497793985])
      (Rect.idx [194,2176,2117,4096]) (Rect.idx [194,2176,2117,4096]) (Rect.idx [385,4608,4294,6468,2497])
      3 4 33 8 9 (by decide +kernel))

def g35 := onWheel (Rect.idx [194,2176,2114,4096]) (Rect.idx [4544,2433,322,4419]) 2 3 11

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply35 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g35.list := by
  exact moveWheel u.ctx (Rect.idx [194,2176,2114,4096]) (Rect.idx [4544,2433,322,4419])
    2 3 11 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [706752,114880,2216192,313472,116865,1591426,526529,313600,544832,905281,1691714,1429571,1495108,704640,704641,704642,409793,2085056,2085057,3264706,295168,313408,608321,903234,608323,313412,1790209,1296515,1691968,215234,118784,315393,610306,708611,610308,315397,118790,1771777,708677,313664,1298560,1790081,2969730,1593475,1790084,1097922,807107,295169,2183426,295232,1493124,297155,807296,100610,446534,1280321,610437,100736,807108,508162,86275,196929,905537,905538,837828,315777,690435,250304,708742,657793,397509,610564,147778,102723])
      (Rect.idx [194,2176,2114,4096]) (Rect.idx [194,2176,2114,4096]) (Rect.idx [4544,2433,322,4419])
      2 3 11 6 7 (by decide +kernel))

def g46 := onWheel (Rect.idx [128,69,2048]) (Rect.idx [256]) 2 2 15

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply46 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g46.list := by
  exact moveWheel u.ctx (Rect.idx [128,69,2048]) (Rect.idx [256])
    2 2 15 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [104415360,1198208,118912,37111872,37963841,37963842,1855552,15749185,15749186,1065089,35801217,15749249,64897216,10782912,987328,526336,1050625,1574914,1050627,526340,1101824,2183169,3264514,2183171,1101828,870467,13914179,540802,68438146,15831170,852161,25118913,13586625,33341696,16845056,1741056])
      (Rect.idx [128,69,2048]) (Rect.idx [128,69,2048]) (Rect.idx [256])
      2 2 15 6 6 (by decide +kernel))

def g21 := onWheel (Rect.idx [128,2048]) (Rect.idx [320,2180]) 2 3 22

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply21 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g21.list := by
  exact moveWheel u.ctx (Rect.idx [128,2048]) (Rect.idx [320,2180])
    2 3 22 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [208212100,2914926784,1700368576,2706706562,1596264576,2325006592,520523844,1665667137,2394394690,936939584,1249251395,2290305216,2498498689,69419264,1665667265,1110446211,5135812738,2567915648,4025370753,1041043712,555237570,485834945,277628996,555239489,832849986,277628992,555239491,3192539330,694026497,2567915651,3331344577,1700368578,2637318401,34718016,277614598,277614592,1943277571,832835589,1665667074,832835585,1665667076,832848002,832848000,832848001,832835841,694044992,208228421,1110460548,381718848])
      (Rect.idx [128,2048]) (Rect.idx [128,2048]) (Rect.idx [320,2180])
      2 3 22 6 7 (by decide +kernel))

def g47 := onWheel (Rect.idx [65]) (Rect.idx [130,4352,2241,4165,4290,2179]) 2 3 7

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply47 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g47.list := by
  exact moveWheel u.ctx (Rect.idx [65]) (Rect.idx [130,4352,2241,4165,4290,2179])
    2 3 7 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [36992,53377,53378,67712,100481,100482,53248,118785,217090,249859,217092,118789,53254,51264,84033,116802,84035,51268,86147,49280,49281,49282,37120,51393,53313,86082,118851,86084,53317,69824,69825,69826,34947])
      (Rect.idx [65,2048]) (Rect.idx [65]) (Rect.idx [130,4352,2241,4165,4290,2179])
      2 3 7 6 4 (by decide +kernel))

def g52 := onWheel (Rect.idx [192,137,2112]) (Rect.idx [576,389,4236,514,327,6222,2500,2313,6721]) 3 7 75

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply52 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g52.list := by
  exact moveWheel u.ctx (Rect.idx [192,137,2112]) (Rect.idx [576,389,4236,514,327,6222,2500,2313,6721])
    3 7 75 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [0x63f4654ebd56973411c0,0xea82ceb81d872a7009c0,0x16072c724362e045d5980,0x3e297b2aad72315a35981,0x6e1955964484fbf06d982,0x30db428ab449d51841c0,0x1cba9c3a659441d9d180,0x31bac77952220c231181,0x16e950455c62e6ecb9182,0x118635fb18169a6dd0980,0x21e9c809955d883e28981,0x3a93977eb2581b52f0982,0x1a8e9ada4e77deb3d5940,0x585cfc37bb8a8c92ed941,0xbebbe021148f5ae24d942,0x10168b108210ade8fcd943,0xfd95f4e8f050c3e6bd944,0x36f73213628806174180,0xe362c072104a5c1c181,0x73ad11b73fe900b7c182,0x10337770340537683d140,0x25b85cd7e5dd6ddd7d141,0x2b74dd019663ceb945142,0x1d11eed0e19eb62b9143,0x39b9f6caae3da398c1144,0x5333ffe9dd7b0e908940,0x13ff2245f91eb1cca8941,0x15bb687ad2b77542a8942,0xf72a67d80373875b8943,0xa0760114d27a44c6c944,0x1a2a38641ac76e5f1d9c1,0x17140ebe22941f6e3d900,0x587a88c3484a1a2bcd901,0xd9c7deb890de4fdddd902,0x1570ad0de6a4cc71195903,0x19688499a32ec4c2395904,0x15782f6f08b87c02465905,0xdb563fab5ab252d73d906,0x6c169860736ad624c140,0xc08ff02f0d8a57244141,0x122249dd7302cedc04142,0xac45dbb2cf3612db4143,0x65a19ab220d5e2404144,0x12c0e7ca8a3008f0511c1,0x12e7d5228206938cd5100,0x3b0b228adb9c6d2285101,0x85058ac15e0069c00d102,0xb59949ec410141c0cd103,0xc5cb76a18404ddb095104,0x8fc92948334ea6927d105,0x53dcae9e9b4afe0785106,0x3febb67cbc66b33209c1,0x776fcbe705f63637c900,0x11de9f5f92f6658c24901,0x216f761ae7215ecb6c902,0x1fc0f53f16187bad94903,0x1a66215f5a530a0d74904,0xab54fd535bc00f6bc905,0x71e373e0a6e866fdc906,0x6c9dcd531247cb1265983,0x254db4025a3ba42881c1,0xd990b21d6d912437d8c0,0x3afc4368d79cae76258c1,0xa51b9e1a8f476802e58c2,0x13284e3f52f718946c58c3,0x1b7658230f8d1c6fdcd8c4,0x1dce798fd447266e7458c5,0x19dcb8b5474741c57458c6,0x110624579d449fb13658c7,0x8b81a73e0ae9bd5c5d8c8,0x183779f03dc989544100,0x4850d218b39b82854101,0x90b02db5bef10ce44102,0xa8af1ef6a66d8c754103,0x914e79037b544d9d4104,0x4961cc272533ec694105,0x198f86325d6904d54106,0x15a6c00517e5ecfeb9183,0xb853d23a064e9c47d0c0,0x2bab8f938bc51aff650c1,0x6bc68202b6dc81e3ad0c2,0xa914aa9594d36592650c3,0xca7a335c700c3d769d0c4,0xadfc7c3e6a533ef7850c5,0x76c053f867d21a171d0c6,0x39722b6589db3668650c7,0x180ca29eaea25e842d0c8,0x3f4e1ffca1673a8700983,0x24b8966b61ce6ac1c8c0,0x90b516d05d84faae48c1,0x16773ed11e914398cc8c2,0x239912b657333061e48c3,0x2a05def75116b0083c8c4,0x2315ef597e1ea8b6848c5,0x15e6c80a94db689ffc8c6,0x8c4f4255c397bd6e48c7,0x25827e46255fc308c8c8,0x47be23b3fc02b6175a00,0xa8a233b1e7b2685d1d945,0x39e034372bb95528c183,0x54b1453962d6356bd880,0x19ec075f288f29566d881,0x4e41c701b7725b260d882,0x9e87fef2ee871b0fb5883,0xf58ff011048389488d884,0x124da4d4fc7059eb2dd885,0x1198606fc78590e413d886,0xd6de9c2210317b66b5887,0x862860ab23e6c4929d888,0x41b1b21e08af21cd6d889,0x1a44a63892e4ee489d88a,0x8ef318605bae0cc0c0,0x23bcc61816eb83240c1,0x5957ef3c394cc7d40c2,0x8ef318605bae0c840c3,0xa9c0acf26cdeaedc0c4,0x8ef318605bae0c840c5,0x5957ef3c394cc7d40c6,0x23bcc61816eb83240c7,0x8ef318605bae0cc0c8,0x5f4d513ebabcde671200,0x5212042c4bbdb09bd9145,0x2758880940b84444d080,0xc3807da5d7bb745c5081,0x249003c356d4d6a7cd082,0x48eb6ecbef8c9de2d5083,0x6d3fd5a9adbf9c92a5084,0x7bbe679cb2de15a925085,0x6d6b4b75841f2a192d086,0x495944ffc7162c39f5087,0x2541a4373858e16185088,0xcecf041e30c5739e5089,0x2f74205644f905dad08a,0x78fe10e758931b7e8a00,0x9622e7b172a06334c945,0xb9c0f4633c3ac84880,0x3a0c4c5f02d25e84881,0xae24e51d08771b84882,0x15c49ca3a10ee3704883,0x20a6eaf5719655284884,0x250170afc4ffb5d84885,0x20a6eaf5719655284886,0x15c49ca3a10ee3704887,0xae24e51d08771b84888,0x3a0c4c5f02d25e84889,0xb9c0f4633c3ac8488a,0xc476b30311847eb959c0,0x25965746eb0892883d9c2,0x349f2b09814b7e20c200,0x5bbd3965421537df7d907,0x4c6adfe616f866c4145,0xfa177ad0b9061235840,0x5caae7dd84aaeab95841,0x1421a5f25cee77d55d842,0x2f96f305eb54e7f145843,0x552a70e5054777072d844,0x768e174cac2816ce15845,0x8417914e264815c5e5846,0x75a5cc450f931bf9c5847,0x540c8ab444901aee2d848,0x2ef6218a7eedc42335849,0x142a9523e2f432b62584a,0x624066d1483fb736584b,0x14a803886ec97f93d84c,0x275529572adb037ae91c2,0x1900f00ebc93fb83dd107,0xb9c0f4633c3ac85040,0x45a85ba536960b05041,0xf3cd40c23f0d2685042,0x2447afbb61c37b105043,0x414dd5eae32caa505044,0x5b6cf848d7a4ee705045,0x664f469aa82c60285046,0x5b6cf848d7a4ee705047,0x414dd5eae32caa505048,0x2447afbb61c37b105049,0xf3cd40c23f0d268504a,0x45a85ba536960b0504b,0xb9c0f4633c3ac8504c,0x60906c12e8a0ddbfc9c2,0x20dd3069df34c9dfc907,0x447b7e9aa83879fe05984,0x69840fa380bc6c7501c2,0x2f9b63ea63e4d465058c9,0xd6d3fd12b04a7c4107,0x2acddc02e08cbbd800,0x12ba1041423d920d801,0x4ae8410508f64825802,0xcdfeb2cdd8a5465d803,0x1aeb775dcf3881ebd804,0x2c79e69afd523ad35805,0x3bb113d003244179d806,0x41b606c06ab80bd7d807,0x3bb113d003244179d808,0x2c79e69afd523ad35809,0x1aeb775dcf3881ebd80a,0xcdfeb2cdd8a5465d80b,0x4ae8410508f6482580c,0x12ba1041423d920d80d,0x2acddc02e08cbbd80e,0x10bf69c9dc6a881ef1184,0x675652e32c7b5f1650c9,0x2eea8dee24204cb6a8984,0x19f1e75cda68d1e48c9,0x6266c0e5742814d25a01,0x4b66c7f08cbf05fbcd946,0x62a13a436d3cb57e4184,0x75ac4ce2dca5de2c588b,0x96081964cb62ae609201,0x34ff7faddb452de819146,0x3854f1f49542bd9508b,0x484d3676c718942a0a01,0x84cac7c62817a4f64946,0x194eec16b9f04a9cad9c3,0x869e7bcfe3c05905c201,0x19753619a0e58e2c9d908,0xe8ed7c24efb8b2cc146,0x23bcc61816eb832584d,0x2346bfe068406119211c3,0x508d5318ae636046d108,0x179572fee3ebf2187c9c3,0x22dcdd56e5f5c756c908,0xb2acf749fb7216fda40,0x148ba42f1125af67cd985,0x7ed709365b87d40e81c3,0xac0d34239eb1bbf358ca,0x64253c5d7b21514108,0x9cbc0a6a59401c01240,0x30e3a03ead63e0b9d185,0x237b28a4a259080fd0ca,0x26056e038a8d76d10a40,0x1640be790725b9a1e0985,0xf31854bdd6cf5dc8ca,0x68234cf0cd3a4331da02,0xea8a0eb9d4d215c0240,0x116b22b2506672c5c5947,0x2d5ab6cb1a7a5780185,0x1946d69ca6c6dd93588c,0x63458a90a2729cbe9202,0x129b8d37ecf9ac2751147,0xf31854bdd6cf5dd08c,0x999b22d81e12677c8a02,0x26177cb0f96618f20947,0xc56a8f18a15f63ee59c4,0x51f06ce0bbe5c0d8c202,0x14aec7ad5b864d7d5909,0xb9c0f4633c3ac84147,0x8ef318605bae0cd84e,0x15a955e5b6a71ae0291c4,0x2864472421d8cfe31109,0x923d6bb56eb3251fc9c4,0x3957605a9a94958909,0xc908fe8af4e62be9a41])
      (Rect.idx [192,137,2112,4096]) (Rect.idx [192,137,2112]) (Rect.idx [576,389,4236,514,327,6222,2500,2313,6721])
      3 7 75 14 12 (by decide +kernel))

def g29 := onWheel (Rect.idx [64]) (Rect.idx [128,2240,4163]) 2 2 5

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply29 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g29.list := by
  exact moveWheel u.ctx (Rect.idx [64]) (Rect.idx [128,2240,4163])
    2 2 5 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [36992,84096,36928,69697,69698,32896,69761,34880,34881,34882,36864,69633,102402,69635,36868,51329,51392,36931])
      (Rect.idx [64,2048]) (Rect.idx [64]) (Rect.idx [128,2240,4163])
      2 2 5 4 4 (by decide +kernel))

def g44 := onWheel (Rect.idx [193,2114,4096]) (Rect.idx [384,2496,6342,4608,322]) 3 4 22

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply44 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g44.list := by
  exact moveWheel u.ctx (Rect.idx [193,2114,4096]) (Rect.idx [384,2496,6342,4608,322])
    3 4 22 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [476254464,417994944,1349916865,2532415682,84547904,297216,903811264,1565200577,2323910850,136450305,329421120,414259328,1492850817,3263600770,4410316931,4228356228,351535360,306518272,866064641,1362303234,41294145,2578816,134088896,124930241,11405506,256002305,123668800,650580096,1505628289,2606043266,2405306499,1795625092,1338314947,692482,278614337,220403776,824776769,1976703042,3014989891,3448903748,2787711045,1692604486,134582656,163578048,163578049,163578050,2662078597,40894721,2762152131,2080807108,451510592,1055791363,75405634,245368960,490735745,736102530,490735747,245368964,142956929,122702019,29710784,437848322,165955905,299896896,899682369,1799360578,2099253315,1799360580,899682373,299896902,518162816,695210117,676925636,509694211,81795072,327161857,817895426,1308628995,1553995780,1308628997,817895430,327161863,81795080,381129026,338186625,1101109382,262246848,81789186,898308293,122683713,496244996,58392960,339564867,11327874,136317124,156719553,81807619,1595904,66750786,324077953,245371014,58395072,81809605,160534788,94572867,654317639,163584072,42570114,204478599,190910913,250583238,58397184,54526274])
      (Rect.idx [193,2176,2114,4096]) (Rect.idx [193,2114,4096]) (Rect.idx [384,2496,6342,4608,322])
      3 4 22 8 9 (by decide +kernel))

set_option maxRecDepth 20000 in
def p0 : Rect.Tree :=
  (.fork 9 4
(.fork 13 1
(.fork 3 0
(.fork 1 0
(.fork 0 8
(.done 4 [] [] [0xc0cd809001d140754178e109,0xc0c090a40075e024f404a])
(.fork 0 11
(.fork 4 0
(.fork 5 6
(.done 25 [0] [34613249,0x2b8305a110326050d9206bad40d0980fa04021e1,0x300c0e18507570a6fc41a05209192409e1,0x306c0840c2708226485156804fc4090850897b039c1,0x2660d80c150c37ae4510732104598419dfe104b9c503df6160998dac0a61,0] [0xbc360768621a009a000d12114a1f087200172501ce])
(.done 5 [0x18320022004a0057e40921,0] [0,0,0,0,0,0] [8320,0x18360420617481132428ab4027e204842844bd81ce,0xbc360768644845287c2156906e400493a40f2501ce,0x189b01e008084861568049928a3f121210a8897b21cf,0x18360420617481132428ab402d3c84842844bd81ce,0x5e1b01da188908a287c20ab48349d205c940782d410f]))
(.done 4 [] [] [8320,4982716301380]))
(.fork 0 9
(.done 4 [] [] [0x1721446544c3b981a1d407f384090,612614211])
(.fork 0 10
(.done 4 [] [] [0x306200511404ed0e94826586d0820a,0x1c105c10c8a24076a048])
(.fork 0 2
(.fork 7 2
(.done 17 [311298,0,0,0x11080d7082a00480c11420c354067fe3ea505181] [0,0x1410364b11d1660861dc30ad81bc1039c05161,0x610229612418922880184f01b545941,0x1410364b11d1660861dc307800ab6079c05161] [0xa4401c04150025e208bc419828c4451f31228c,0x110821424b18450831b98f73409cd038fc04b])
(.done 7 [0] [34099202,0,0] [0xc208a288a3cc40900316211da0ea0049,8320]))
(.fork 0 3
(.fork 10 4
(.done 7 [0] [0xa44886084540a6016b9c1b051b33c1161,0,0xad048e3114546cba0a4028d345a56508c7886ba8107788411e1] [0x189641ea02a837281ca0c7])
(.done 10 [0,457741655625793,0,34355201] [276483,0,0x6121003474418e88420c04556068906182,0,0] [0x6c4c0636340f6e81eb8575c2ca,0x689160193c04c618808d7e454a42ca,8320,0x180911a024901ce1869e617553075b42cc,0xc48ec0476064c0d3f83d2c2ca,0xf82030121c804e186a58975bc0746a2cc]))
(.done 0 [0,1140321175681,0] [272386,270338,0,0] [8384,8320,8448,8576])))))))
(.fork 1 1
(.done 29 [] [] [0x228103940c6bf0ea1f8a6bfc2437e14e])
(.done 1 [] [] [8384,8320,0xd40c2f0048921d126259ba2aae214d,0x6045ce18f401d2e2533941739428d])))
(.fork 3 1
(.fork 8 0
(.fork 4 0
(.fork 6 7
(.fork 18 25
(.done 5 [0x182a0052143a3c1c5435b80921,0] [0x4a66c09050a0c01841717808e8ce08a64915092583a1acc3241,0x4a4d8120828300420e8cc114c905171780c24941d0d643221,0x658d80ff4287f94212644513df41171780b0ff01c4de83221,0,0x78828085cd88b105108542114a039a2bc12b7603539380a21,0xf142810bcd916245210ac2229443b457c1539380d6ec43221] [0x18360420503c0107e004992144f88784281dfbc18e])
(.done 18 [0x1828b0119819c8a200532c0ff83122,0,0] [0xc142005142062840e7fa123f40984,0x450a1b209424554001a8909d601be281984,0xc142005142062840e7fa123f40985,0x450a1b209424554001a8909d601be281985,0x220a0d80885c3142032841550007f142184,0,0,0,0,0] [0x1786c03c21007521449d204870a296ba41e5ee40ea33a191,0x41b03614e0814062a0884bc41f4786f680cb,0x20d80d8508d083820480c53d2079760742618c,0x20d80d8508d083820480c52f1078510d2ec0cc,0x103c6c051c85127e4205e3a8a1d71a10cb0681634b419bb6e83acf821d3,8320,0x1786c07521444541c49d204870a28976a1181680e0f92191,0x1786c03c21007521449d204870a288e281dcb3c0ea33a191,0x1786c03c21007521444541c49d204870a29cb3c0e5966191,0x20d80d8508d083820480c512f075f20742618c]))
(.fork 6 8
(.done 11 [0x140a13944c883042996138781c3c3141,0,0xc142005142094ff029fe0ede08181] [0x3429011480c5a8403fec8161,0x1829002901174201ff48141,0] [0x1cd0a147210cb945210f03bc5e03fcfa090])
(.fork 6 9
(.done 11 [0x5030272a4c8198216658530f0f1080961,0,0x8080e8981841] [2479021627489,276095834177,0] [0xc186024b005002dee1e3e0ab6289])
(.done 6 [34357249,0] [2153252930,0x3061b019002cf70b7881dc88942,0,0,0] [8448,8384,8320]))))
(.done 4 [] [] [8320,0x20cc101182089301de3004c]))
(.fork 8 1
(.done 29 [] [] [0x42041e40c6bc38d7886bf090de38c])
(.done 8 [] [] [8384,8320,0x1bc0c51c0498e20f9a16fce10d,0x20460c13011ae221b8486e14b])))
(.done 3 [] [] [8384,8320])))
(.fork 13 0
(.fork 1 0
(.fork 5 11
(.fork 0 2
(.fork 7 2
(.fork 2 4
(.fork 14 11
(.fork 19 1
(.fork 20 10
(.done 26 [0x1e3d0651bd6e8d2c22ce0127c2ada0565467e0afedbad07e15faa45b41,0,0x9600643957014a92b4841959880d4c0f9404ac418a066094803b01] [0x34192eb46a5b303a5b3043273c0b8c245de7585222,0x33206452d08693ed3716ac273023665bc0f91d8cc0ae1,0x6060c486897586949807446a22db361647140a01,0x140634d9041a6c838e30834dc5502ada11a92ed05241,36198401,0x8bc1815928f2f4cbc6b8cc58d3c8ad03e6166c0fff5682aa1,0x3f606033358f02469d34361bb008f22b40455bb18698df480ba7cbc852e1,0,0] [0x7881833199e31b1b028c3622a1e1603cdd4805a32f21bf31a6194,0x2040180d9d99e01b4560e0fda36044a6d8c115cd600d3c44fe0b6a6e22298])
(.done 20 [0,0] [0x22060624822a458397a643599ad23278705c8a640a41,0x20208235481a480c1,0x20208235481a480c2,0xf818ac9504552386a7b740ec39f40b280a0b29344d261,0,0] [0x340305dd412f706198c45031bcc0d8ebc82f3e001d2,0xe8324b808bcda19b8a82d68f0ddc5503e2a21d0,8320,0x14f0600f7a07011c00f0172be10451c40238c278d23c8042c2bf98296]))
(.done 19 [] [] [0x23941004de80500d3706a51a38c8995dc264e55e196,8320,0x23581004de8053307706c56038ca47adc2789e5e196,0x24f012f840d20d0f4b4031eb184bb0a18f,0x3501001fa200b278303e261087118c469f61961cf899d2ee653,0xc040442032e1d582323da124a62670a18d,0x1808b0e0d0510883c8c596c342d614e,0x7380406e1a201880e74776e618f96be0d456c6321e5f612abb7e255,0x3080401979d02484217a9d0c89d581a770604dbfca253,0x401034438e8e0d4c608a660c6e103535614e,0x728104de80522b706bae38c9bbdc27235e192,0x11021c8402560e30b2282164510518633b45a3d0,0x35604061482023a5e0c7ace0109e74018b787431cb80226253a6655]))
(.fork 14 9
(.done 29 [] [] [0x6a1d015d0204cef86175b46464870c1ab7a0ccc9b828834e253])
(.done 14 [0,0] [0x401cb431e833e09782bbc0901,0x308020060508643fd13db50ff79409c1,35934211,0,0,0] [0x510a815d80bb04871996188,0x18080d638cb045ce15c30c8fc1a7d01cb63cb,0x20880650a2c80d2940ab00c7d50d1a810c,8320,0xb080810804d0e8680652a418ec2817b1c2f10e24e,8384])))
(.fork 2 0
(.done 17 [309250,0,0,34084865] [0,0x140e254b902045183182167702c85155d40961,0x760e1330309982899a188901668281fc3c51c1,0x140e254b902045183182167702aba032145161] [0x18389034702e016005c1848d055e388,0x1580814420e0b8603231506aeac82e3b9d0b20c10e94aa8253b6c052])
(.done 2 [0,0,0x6c3820316182c18ab804717c6b6560bb35409e2] [0,0,0x30720059d0398702cb18ff45143,0] [8320,0xa0712a5ca3063042cee058e40a428aaea04b,0xdc38490633b1c80e2d190ba7b855a9031a628c,8384,0xa0715218c3033942dd30590604b,0xc1c1c3c740d002d3c15d006c6289])))
(.fork 7 0
(.done 29 [] [] [0x4243009e9b1325144bd811f0dc2c1e4029bf707f76a5d0])
(.done 7 [0] [0xfcd80978a021308109e6518183a839025f060b651a06e1f4ba01,35405825,0] [8384])))
(.fork 0 3
(.done 2 [0,0,0x7c0288f1848a17c3225003a843c23ba64153de80a22] [0,0,0xae0a061e1c4a6c4923702246e0655440643c84203,0] [0x68509c40800ca60280894f4246a08a,0x2d050ab067d2053b4434609812098d208c,0x44147a8329a0542096341226889be08b,0x8a68184054cb411bf7097f7c06c3682c8d818f,0x3c680c2143360ccc804e1a25c461202c08d,0xe49a071b0afefa060c0c4d63604bda011a4ec090])
(.done 0 [0,0x502860848b085a4280a4bc62a343b5d43487041a1,0] [0x18282004ade8431f00b7d4355c839a2,0x180d10d23280882,0,0] [8384,8320,0x34cc008305130c1245da20f148b39f18673e3191764050,0x27e140b149a09a88246ef8862f7446119110c600041e2a1984904b6053])))
(.fork 5 10
(.fork 0 11
(.done 3 [] [] [0xd505037c6839e063d7825b3788ae9a0ef4501c68008f,0x3c41410b9a0624091620975b02345783dfd804f])
(.fork 0 3
(.done 2 [0,0,270272546] [34613249,0,0x2861d85152058608c305e984942,0] [0x36181e031f205018a57011768287e24b,0x6860c828d8050114a3025c025be24a,0x14b1b03350c651005077c5277a0262cf133bd2110,0x10f9b02dc0c651004ded811d9d8a6f6d0916c4250])
(.done 0 [0,0xa88640c00e809785cc48c1,0] [138177943585,539756577,4430542849,0] [8320,8384])))
(.fork 5 9
(.fork 3 0
(.fork 0 11
(.done 6 [0x20201839002ce31279059c00941,0] [0x300e070c2c1b1c2a1810a545f02caec0e321c4a01,34766866466,0,35670018,0] [0x18380420703c028ba410992170850197b01dfbc08e,0xc1d002dee0a1606c80f18289])
(.fork 0 3
(.fork 2 5
(.done 6 [0x184824217c12006f380921,0] [270337,794657,0,3893895233,0x6122c021603900362a093801e906141] [0x79e053024aa787410c197ef0d73a00a0f383f13004f])
(.fork 2 1
(.done 10 [0,0x4388c410a0603081,34084865,34613249] [35405825,0,0x22141d00861808c9872841c574124246982,0,0] [0x3450b020a81a808e9c00e9414a,0x12428214086401152839b3805c5c17cf434d,0x53140b2088343ad10460b1d3f404c])
(.fork 2 3
(.done 10 [0,288633092573281,0x1591628d8248ee87b08084756e030e920b1c607201,34877441] [274434,34084865,0x30b20079b2059610e889ff47141,0,0] [0x5022c58a40466da3cca5408ca540e1b54391,0x12dc2c549424b61821234c155bb03e734e051])
(.fork 2 0
(.done 29 [] [] [0x34314b0452c417e039f41a7d09e7808b])
(.done 2 [0,0,0x4210330b21a80882] [35934209,0,0x30c20081b2059612e88aff47942,0] [8448,8384,8512,0x22a101aa182608287af08366c858d8a038a503d0])))))
(.done 0 [0,0x180510d606c2081,0] [172671899681,674498593,4464363521,0] [8320,8384])))
(.fork 3 1
(.done 6 [0x60e0400b03dc2b348299ae06e0f81d0dc49c1,0] [0x610e0e1a2c363c2a1a4016576110c0a2ace604a01,0x140e03042c0b9c2a1950a4348031bc82314544a02,0,35670018,0] [0x18380420703c028ba410992164f88384280dfbc08e,0x41c8624862cec09740640289])
(.done 3 [] [] [8384,8320])))
(.done 5 [0x204018290024d90e76839ac0941,0] [204748833,35141633,35141634,0,0,0] [8320,8384,8448]))))
(.fork 1 1
(.done 29 [] [] [0x18021ac28d61cbc074386d7c4f9610a])
(.fork 1 2
(.done 29 [] [] [0x8820c2089810bc87608ae882ca])
(.done 1 [] [] [8448,8384,8320,0x1d80805141006a40a380e08526c45c6120552]))))
(.done 13 [] [] [8320,8384])))
(.fork 9 3
(.fork 3 1
(.fork 11 5
(.fork 8 0
(.fork 21 14
(.done 27 [0] [0x1081886410b9ac3d86403b68421e1,0,0] [0x600c0da6470c2075a18af814efc09bf8070601cd,0x14001829e190af30ea0200970d842f19067b7e0b6bb0050])
(.done 21 [0,303107,0,0] [0x341840440bd8393c013b840c74c21a2,35141634,0,0x943205041949e125cb441d190874649437c03f5bc31e2,0] [0xd8307415018851c05d2068d410b,0x1802053066ce1182c44dd07b9f0bc8604c,0x35830610e286594c8c45170686b439703e3d02494,8320,0x606390c200410e14a9048c864700d2410a,0x23c0c0ab9929502219781865e1712107ff2038f]))
(.fork 8 1
(.done 29 [] [] [0x1c8020d7e206e80335fe1de5f8586fe10f])
(.done 8 [] [] [8384,8320,0xa20c7e01448191208cdc14b,0x4502068804287844b161940988fa9614f])))
(.done 11 [299009,0,8899849893921] [346429339713,35037394977,0] [8320]))
(.done 3 [] [] [136339712,8320]))
(.fork 9 5
(.fork 1 0
(.fork 22 11
(.fork 23 1
(.fork 24 3
(.fork 15 5
(.fork 12 0
(.done 16 [0x34388a044045af10cdf00c070b06c5161,0,0x183824120022005bb42de00922,0x1143942459f9c22c784af6c0bdd844f0c11a1,0] [0x10018c3244400c448a1,0x1839c011c01a005bd04cb80da8470c3121,0,0,0x1bc38094c180d903017a828203c5820f81778784f90700fe6744222,0xc1c16082205158c0b60880166a01a904142] [0x18073c41525044fc059a9870c2e1682c0e20b,0x7c1c5d035b411b105818065b0bdf008b,0x2e73806690714ba008c48810ec54167e74854831c14bf86212,0x2701be1d30a0586419f2c1603e2f1700b2cc20d])
(.fork 12 1
(.done 28 [34084865,0,0x7c2048818aed81576c3b3602a67a175ea09e11011c1] [34632126498,0x38128130305062,0,0,283964452393058] [0x2dd3a086a21366464309098f5b038400090,0x16e9d018d22047ad811c98a30fa2002802f4253])
(.done 12 [0,0] [0] [8384,8320])))
(.fork 15 7
(.fork 16 9
(.done 12 [0,0x5641004041d19cc461097c048843047b7b0480fe41a41] [0] [0x1d0215821973c122200a35232bf406dae0cd])
(.done 16 [0xe143c11b848603361a7c5101,0,0x178203b5085748236686225629e8e0b1f386fb0009c2,0x29c4009e4e821b020305c60f1dc191f20096e1815485c4a21,0] [0x10a1821419a10e02a8aa448c1,0xa0820818c10e02c8a8c48c1,0x5584062c06099601127c429edd0231dc40ec8744a21,0,0x520e8017e420082f8200619d030370d06030cea1e61b6e153f02a81a77c604ac1,0x3b71022438c1dcf850f1281078940ae64801c3b0c4a41] [8320,0x3c104201ebfa9d1672bc1ca28d903452e4831928cb868b17d4057]))
(.done 15 [0x18384c18b412005a842f380921,0] [0x601c09c0101c30b7901130616065d903202,0,0x1838123080174201ff43142,0] [8384,8320])))
(.done 24 [305153,0] [35143681,0] [8320]))
(.done 23 [303106,0,0] [0] [8320,0xd80806c991c2450e181cf9e111c483aa4c0e96014e]))
(.done 22 [301057,4600403969,0,35940353] [4363143169,0xd060404390820c9bf42bf7c098e2009e1,34899509281,0] [8320]))
(.fork 1 1
(.done 29 [] [] [0x104020d7c38fd00d0df1286f8b947c25e7e20e])
(.done 1 [] [] [8384,8320,0x378325804c1073ee2ecb14d0028b,0x22c0802f210030806418c0761958551ef8512])))
(.done 9 [296961,0] [0,0,0] [8384,8448,8320]))))

def groups : List Rect.Block := [g22,.fixed Wheel.row13,g25,.fixed [(⟨1,0,2,1,0,0,0,0⟩,⟨0,0,0,0,1,0,0,2⟩),(⟨0,0,2,1,0,0,0,0⟩,⟨2,0,0,0,0,1,0,5⟩)],.fixed Wheel.row14,g49,g32,g48,.fixed Wheel.row12,g23,g27,g41,g19,.fixed [(⟨0,1,0,1,0,0,0,0⟩,⟨0,0,0,0,1,0,0,1⟩),(⟨0,0,0,1,0,0,0,0⟩,⟨0,1,0,0,0,1,0,3⟩)],g50,g42,g40,g24,g51,.fixed Wheel.row16,g53,g39,g35,g46,g21,g47,g52,g29,g44]
def initialRows : List Test := [weak (⟨1,0,0,0,0,0,0,0⟩,⟨0,1,0,0,0,0,0,0⟩),weak (⟨0,0,1,0,0,0,0,0⟩,⟨1,0,0,0,0,0,0,0⟩),weak (⟨0,1,1,0,0,0,0,0⟩,⟨2,0,0,0,0,0,0,1⟩),weak (⟨0,0,0,1,0,0,0,0⟩,⟨0,2,0,0,0,0,0,1⟩),weak (⟨0,0,1,0,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩),weak (⟨1,0,1,1,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨2,0,0,0,0,1,0,4⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,0,0,0,0,2⟩,⟨0,0,0,0,0,1,0,0⟩),weak (⟨0,0,0,0,0,0,0,3⟩,⟨1,0,0,0,0,0,0,0⟩),weak (⟨2,1,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,0,1,0,0,0⟩,⟨0,0,0,2,0,0,0,0⟩),weak (⟨0,0,0,0,1,0,0,0⟩,⟨2,1,0,0,0,1,0,0⟩),weak (⟨0,0,1,0,0,0,0,0⟩,⟨0,0,0,0,0,1,0,0⟩),weak (⟨0,0,0,0,0,0,0,60⟩,⟨0,0,0,0,0,0,1,0⟩),weak (⟨0,0,0,0,1,0,0,0⟩,⟨0,3,0,0,0,1,0,1⟩),weak (⟨0,0,0,50,0,0,0,0⟩,⟨0,77,0,0,0,0,0,0⟩),weak (⟨0,0,0,0,0,0,0,3⟩,⟨0,0,0,0,0,1,0,0⟩)]
def topNode : Rect.Branch := ⟨groups,rev (⟨0,0,7,7,0,0,0,0⟩,⟨2,2,0,0,2,5,7,0⟩)::initialRows,p0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part0 : (topNode.part []).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
lemma check : Rect.run groups (rev (⟨0,0,7,7,0,0,0,0⟩,⟨2,2,0,0,2,5,7,0⟩)::initialRows) p0=true := by
  change (topNode.part []).ok=true
  exact part0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem finish {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) : False := by
  have hr0 : Rect.Ready (params a b q α β i H L) groups := by
    unfold groups
    refine Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (by simp [Rect.Ready])))))))))))))))))))))))))))))
    · exact supply22 u ht hr
    · exact u.paid.p13
    · exact supply25 u ht hr
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc,Nat.reducePow] using u.st.G2
    · exact u.paid.p14
    · exact supply49 u ht hr
    · exact supply32 u ht hr
    · exact supply48 u ht hr
    · exact u.paid.p12
    · exact supply23 u ht hr
    · exact supply27 u ht hr
    · exact supply41 u ht hr
    · exact supply19 u ht hr
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc,Nat.reducePow] using u.st.G4
    · exact supply50 u ht hr
    · exact supply42 u ht hr
    · exact supply40 u ht hr
    · exact supply24 u ht hr
    · exact supply51 u ht hr
    · exact u.paid.p16
    · exact supply53 u ht hr
    · exact supply39 u ht hr
    · exact supply35 u ht hr
    · exact supply46 u ht hr
    · exact supply21 u ht hr
    · exact supply47 u ht hr
    · exact supply52 u ht hr
    · exact supply29 u ht hr
    · exact supply44 u ht hr
  have ht0 : Terms (params a b q α β i H L) initialRows := by
    unfold initialRows
    refine rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (by simp [Terms]))))))))))))))))))
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.ctx.h.hab.le
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.st.xa
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.st.xb
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.st.rb
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.st.xr
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.st.yr
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc,Nat.reducePow] using u.st.il
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc,Nat.reducePow] using u.ctx.h.hl
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc,Nat.reducePow] using (show 8 ≤ a by have := u.ctx.h.ha;omega)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.st.it
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.st.lo
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.st.hi
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (u.down ht)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (u.sameDown ht hr)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.bound
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.st.lt
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.tight
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.large
  apply u.bad
  simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Rect.close u.hu hr0 ht0 p0 check)

end RedBOneOutsideHighValuationAux.Empty.Grid.WheelK00
