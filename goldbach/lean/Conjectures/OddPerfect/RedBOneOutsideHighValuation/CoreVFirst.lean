import Conjectures.OddPerfect.RedBOneOutsideHighValuation.AtReturn
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.BCCases3
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Middle
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.VProducts

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace AtBC

private lemma cost1 {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (bk : AtCC.B1 b (q^β) (q^i) L)
    (_hr : q^(min α β) ∣ b-a ∨ q^(min α β) ∣ a+b+1)
    (hk0 : 1*β ≤ i) (hk1 : i ≤ 2*β) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  rcases le_total α β with hc|hc
  · exact stage1010.result d bk hc hk0 hk1
  exact stage0010.result d bk hc hk0 hk1

private lemma cost2 {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (bk : AtCC.B2 b (q^β) (q^i) L)
    (hr : q^(min α β) ∣ b-a ∨ q^(min α β) ∣ a+b+1)
    (hk0 : 2*β ≤ i) (hk1 : i ≤ 3*β) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  rcases le_total α β with hc|hc
  · rcases hr with hr|hr
    · exact stage1020.result d bk hc hr hk0 hk1
    exact stage1120.result d bk hc hr hk0 hk1
  have hj0 : 1*β ≤ α := by omega
  rcases le_total α (2*β) with hj1|hj0
  · rcases hr with hr|hr
    · exact stage0021.result d bk hc hr hk0 hk1 hj0 hj1
    exact stage0121.result d bk hc hr hk0 hk1 hj0 hj1
  rcases le_total α (3*β) with hj1|hj0
  · exact stage0022.result d bk hc hk0 hk1 hj0 hj1
  rcases le_total α (4*β) with hj1|hj0
  · exact stage0023.result d bk hc hk0 hk1 hj0 hj1
  exact stage0024.result d bk hc hk0 hk1 hj0

private lemma cost3 {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (bk : AtCC.B3 b (q^β) (q^i) L)
    (hr : q^(min α β) ∣ b-a ∨ q^(min α β) ∣ a+b+1)
    (hk0 : 3*β ≤ i) (hk1 : i ≤ 4*β) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  rcases le_total α β with hc|hc
  · rcases hr with hr|hr
    · exact stage1030.result d bk hc hr hk0 hk1
    exact stage1130.result d bk hc hr hk0 hk1
  have hj0 : 1*β ≤ α := by omega
  rcases le_total α (2*β) with hj1|hj0
  · rcases hr with hr|hr
    · exact stage0031.result d bk hc hr hk0 hk1 hj0 hj1
    exact stage0131.result d bk hc hr hk0 hk1 hj0 hj1
  rcases le_total α (3*β) with hj1|hj0
  · rcases hr with hr|hr
    · exact stage0032.result d bk hc hr hk0 hk1 hj0 hj1
    exact stage0132.result d bk hc hr hk0 hk1 hj0 hj1
  rcases le_total α (4*β) with hj1|hj0
  · rcases hr with hr|hr
    · exact stage0033.result d bk hc hr hk0 hk1 hj0 hj1
    exact stage0133.result d bk hc hr hk0 hk1 hj0 hj1
  exact stage0034.result d bk hc hk0 hk1 hj0

private lemma cost4 {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (bk : AtCC.B4 b (q^β) (q^i) L)
    (hr : q^(min α β) ∣ b-a ∨ q^(min α β) ∣ a+b+1)
    (hk0 : 4*β ≤ i) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  rcases le_total α β with hc|hc
  · exact stage1040.result d bk hc hk0
  have hj0 : 1*β ≤ α := by omega
  rcases le_total α (2*β) with hj1|hj0
  · rcases hr with hr|hr
    · exact stage0041.result d bk hc hr hk0 hj0 hj1
    exact stage0141.result d bk hc hr hk0 hj0 hj1
  rcases le_total α (3*β) with hj1|hj0
  · rcases hr with hr|hr
    · exact stage0042.result d bk hc hr hk0 hj0 hj1
    exact stage0142.result d bk hc hr hk0 hj0 hj1
  rcases le_total α (4*β) with hj1|hj0
  · rcases hr with hr|hr
    · exact stage0043.result d bk hc hr hk0 hj0 hj1
    exact stage0143.result d bk hc hr hk0 hj0 hj1
  rcases hr with hr|hr
  · exact stage0044.result d bk hc hr hk0 hj0
  exact stage0144.result d bk hc hr hk0 hj0

lemma cost {a b q α β i T L : ℕ}
    (ds : Interpolation.Setup a b q α β i T L 0 2)
    (hq : 7 ≤ q) (ha : 11 ≤ a) (hb : 13 ≤ b) (h1 : a % 3 = 1)
    (hbA : a ∣ row b) (hl : 4 ≤ L) (ht : L ≤ T)
    (h3 : q^α*q^β*2^2 ≤ q^i) (h7 : a^9*2^33 ≤ (q^α)^7) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have d : Base a b q α β i T L := ⟨ds,hq,ha,hb,h1,hbA,hl,ht,h3,h7⟩
  have hp := ds.pq.pos
  have hi := d.index
  have hr : q^(min α β) ∣ b-a ∨ q^(min α β) ∣ a+b+1 :=
    pair_cross_roots ds.pq hq ds.hab ((pow_dvd_pow q (min_le_left _ _)).trans ds.hA)
      ((pow_dvd_pow q (min_le_right _ _)).trans ds.hB)
  rcases le_total i (2*β) with h|h2
  · exact cost1 d (d.interp.first hp (by omega) h) hr (by omega) h
  rcases le_total i (3*β) with h|h3
  · exact cost2 d (d.interp.second hp h2 h) hr h2 h
  rcases le_total i (4*β) with h|h4
  · exact cost3 d (d.interp.third hp h3 h) hr h3 h
  refine cost4 d ⟨?_⟩ hr h4
  rw [← pow_mul,mul_comm β 4]
  exact Nat.pow_le_pow_right hp h4

end AtBC

theorem Data.tail_no_a (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) (ht : a ∣ sig s) : False := by
  have hbA := d.tail_at_B bad hc ht
  obtain ⟨α,β,i,T,L,d',hl,hlt,h3,h7,hnot⟩ :=
    ((d.at_choice bad hc ht).resolve_left (fun u => u.1 hbA)).2
  have ha := d.tail_eleven bad
  have hb : 13 ≤ b := by have := odd_lt_add_two d.oa d.ob d.ab;omega
  have h1 : a % 3=1 := by
    have heq : sig (b^2) = row b := by
      rw [sig_pp d.pb]
      simp [Finset.sum_range_succ,row]
      ring
    have ha3 := (prime_index d.pb d.pa (by decide)
      (heq.symm ▸ hbA : a ∣ sig (b^2))).resolve_left (by omega)
    omega
  exact hnot (AtBC.cost d' (d.large_q bad) ha hb h1 hbA hl hlt h3 h7)

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace VReturn

set_option maxHeartbeats 2500000 in
lemma quotients {a m V v N M : ℕ}
    (ha : 10 ≤ a) (hoa : Odd a) (hm : 0 < m)
    (hV : V = a*v) (hv : 2 ≤ v) (hev : Even v) (hn : 0 < N)
    (hA : N ∣ a^2+a+1) (hM : M+1 = V*(1+m)) (hJ : N ∣ M^2+V) :
    (a^2*N ≤ m^2*V^2*2^4 ∨ N ≤ m*V*2^4) ∧
    a^4*N ≤ m^4*V^4*2^6 ∧
    (a^3*N ≤ m^5*V^3*2^10 ∨ N ≤ a*m^2*2^10) ∧
    (a^3*N ≤ m^3*V^3*2^8 ∨ a*N ≤ V^2*2^5) ∧
    (N ≤ V*2^8 ∨ N ≤ a*m*2^8 ∨ a^2*N ≤ m*V^2*2^8 ∨
      a*N ≤ m^2*V*2^8 ∨ a^3*N ≤ m^4*V^3*2^10) ∧
    (∃ y : ℤ, 0 < y*(N:ℤ)-V ∧
      (y*(N:ℤ)-V)*m*v ≤
        15*(a:ℤ)*m^2*v+12*(m:ℤ)^3*v^2+192*(m:ℤ)^5*v^4+
        (a:ℤ)*v+8*(m:ℤ)^2*v^3) := by
  obtain ⟨a₀,ha₀⟩ := hoa
  obtain ⟨v₀,hv₀⟩ := hev
  zify at ha hm hV hv hn hA hM hJ ha₀ hv₀ ⊢
  let A : ℤ := a
  let b : ℤ := ((m:ℤ)+1)^2*v^2-1
  let t : ℤ := 2*(m:ℤ)+1
  let c : ℤ := t*v+1
  have ha' : 10 ≤ A := ha
  have hm' : 1 ≤ (m:ℤ) := by omega
  have hv' : 2 ≤ (v:ℤ) := by omega
  have hb : 0 < b := by
    dsimp [b]
    have : 1 ≤ ((m:ℤ)+1)^2 := by nlinarith only [hm']
    nlinarith only [hv',mul_le_mul_of_nonneg_right this (sq_nonneg (v:ℤ))]
  have hc : 0 < c := by unfold c t; positivity
  obtain ⟨u,hu⟩ := hA
  obtain ⟨j,hj⟩ := hJ
  have hM' : (M:ℤ) = A*v*(1+(m:ℤ))-1 := by unfold A; rw [hV] at hM; omega
  have hb0 : A*(A*b-c) = (N:ℤ)*(j-u) := by
    unfold b c t A
    rw [mul_sub (N:ℤ),← hj,← hu,hM',hV]
    unfold A
    ring
  let p := u*(A*b-c)-(A+1)*(j-u)
  have hp : A*b-c = (N:ℤ)*p := by
    unfold p
    change A^2+A+1 = _ at hu
    linarith only [congrArg (fun z => z*(A*b-c)) hu,congrArg (fun z => z*(A+1)) hb0]
  let r := u*b-(A+1)*p
  have hr : r*N=b+(A+1)*c := by
    unfold r
    change A^2+A+1 = _ at hu
    linarith only [congrArg (fun z => z*b) hu,congrArg (fun z => z*(A+1)) hp]
  let L := b*r-c*p
  have hL : L*N=b^2+b*c+c^2 := by
    unfold L
    linarith only [congrArg (fun z => z*b) hr,congrArg (fun z => z*c) hp]
  have hrp : 0 < r := pos_of_mul_pos_left (hr.symm ▸ show 0 < b+(A+1)*c by positivity)
    (by omega : (0:ℤ) ≤ N)
  have hLp : 0 < L := pos_of_mul_pos_left (hL.symm ▸ show 0 < b^2+b*c+c^2 by positivity)
    (by omega : (0:ℤ) ≤ N)
  have hmv : 2 ≤ (m:ℤ)*v := by nlinarith only [hm',hv']
  have hmc : 2*(m:ℤ)*v ≤ c ∧ c ≤ 4*(m:ℤ)*v := by
    unfold c t
    constructor <;> nlinarith only [hm',hv']
  have hmb : b ≤ 4*(m:ℤ)^2*v^2 := by
    unfold b
    nlinarith only [mul_le_mul_of_nonneg_right
      (show ((m:ℤ)+1)^2 ≤ 4*(m:ℤ)^2 by nlinarith only [hm']) (sq_nonneg (v:ℤ))]
  have hrb : r*N ≤ 4*(m:ℤ)^2*v^2+5*A*m*v := by
    rw [hr]
    linarith only [hmb,mul_le_mul_of_nonneg_left hmc.2 (show 0 ≤ A+1 by omega),
      mul_le_mul_of_nonneg_right (show 4 ≤ A by omega) (by positivity : 0 ≤ (m:ℤ)*v)]
  have hLb : L*N ≤ 48*(m:ℤ)^4*v^4 := by
    have hc' : c ≤ 4*(m:ℤ)^2*v^2 := by
      linarith only [hmc.2,mul_le_mul_of_nonneg_left (show 1 ≤ (m:ℤ)*v by omega)
        (show 0 ≤ (m:ℤ)*v by positivity)]
    rw [hL]
    linarith only [pow_le_pow_left₀ hb.le hmb 2,pow_le_pow_left₀ hc.le hc' 2,
      mul_le_mul hmb hc' hc.le (by positivity)]
  have hrl : (N:ℤ) ≤ r*N := by
    simpa using mul_le_mul_of_nonneg_right (show 1 ≤ r by omega) hn.le
  have hLl : (N:ℤ) ≤ L*N := by
    simpa using mul_le_mul_of_nonneg_right (show 1 ≤ L by omega) hn.le
  have hp1 : c ∣ t^2*L+(t^2-((m:ℤ)+1)^2)*r := by
    refine ⟨((m:ℤ)+1)^2*(c-2)*r-t^2*p,?_⟩
    unfold L b c t
    ring
  have hts : 0 < t^2-((m:ℤ)+1)^2 := by unfold t; nlinarith only [hm']
  have hp1' := Int.le_of_dvd (show 0 < t^2*L+(t^2-((m:ℤ)+1)^2)*r by positivity) hp1
  have htb : t^2 ≤ 9*(m:ℤ)^2 := by unfold t; nlinarith only [hm']
  have hrc : c ≤ 9*(m:ℤ)^2*(L+r) := by
    linarith only [hp1',mul_le_mul_of_nonneg_right htb (by positivity : 0 ≤ L+r),
      show 0 ≤ ((m:ℤ)+1)^2*r by positivity]
  let h := 4*p-(c+2*((v:ℤ)-1))*r
  have hd : ((v:ℤ)-3)*(v+1)*r-4*L=c*h := by
    unfold h L b c t
    ring
  have hr2 : ¬ (2:ℤ) ∣ r := by
    intro h₂
    have he : (2:ℤ) ∣ b+(A+1)*c := by rw [← hr];exact dvd_mul_of_dvd_left h₂ _
    have hbb : (2:ℤ) ∣ b+1 := by
      refine ⟨((m:ℤ)+1)^2*v*v₀,?_⟩
      unfold b
      linarith only [congrArg (fun z => z*((m:ℤ)+1)^2*v) hv₀]
    have hca : (2:ℤ) ∣ A+1 := ⟨(a₀:ℤ)+1,by unfold A;omega⟩
    have hx := dvd_sub (dvd_add hbb (dvd_mul_of_dvd_left hca c)) he
    ring_nf at hx
    omega
  have hdn : ((v:ℤ)-3)*(v+1)*r-4*L ≠ 0 := by
    intro he
    have hdv : (2:ℤ) ∣ ((v:ℤ)-3)*(v+1)+3 := by
      refine ⟨(v₀:ℤ)*((v:ℤ)-2),?_⟩
      linarith only [congrArg (fun z => z*((v:ℤ)-2)) hv₀]
    have he' := dvd_mul_of_dvd_left hdv r
    rw [show (((v:ℤ)-3)*(v+1)+3)*r=4*L+3*r by linarith only [he]] at he'
    exact hr2 (by omega)
  have hdle : c ≤ 2*(v:ℤ)^2*r+4*L := by
    have hi := Int.le_of_dvd (abs_pos.mpr hdn)
      (show c ∣ |((v:ℤ)-3)*(v+1)*r-4*L| by rw [hd,abs_mul,abs_of_pos hc];exact dvd_mul_right _ _)
    apply hi.trans
    rw [abs_le]
    constructor
    · linarith only [mul_le_mul_of_nonneg_right
        (show -(2*(v:ℤ)^2) ≤ ((v:ℤ)-3)*(v+1) by nlinarith only [hv']) hrp.le]
    · linarith only [mul_le_mul_of_nonneg_right
        (show ((v:ℤ)-3)*(v+1) ≤ 2*(v:ℤ)^2 by nlinarith only [hv']) hrp.le,hLp]
  let y := ((v:ℤ)-2)*r-t*h
  have hy : c*y=((v:ℤ)-2+3*t)*r+4*t*L := by
    unfold y
    have hh := congrArg (fun z => z*t) hd
    unfold c at hh ⊢
    linarith only [hh]
  have hyt : c*(t*y-r)=(3*t^2-2*t-1)*r+4*t^2*L := by
    have hh := congrArg (fun z => z*t) hy
    unfold c at hh ⊢
    linarith only [hh]
  have ht : 3 ≤ t := by unfold t; omega
  have hy0 : 0 < t*y-r := by
    apply pos_of_mul_pos_right _ hc.le
    rw [hyt]
    have : 0 < 3*t^2-2*t-1 := by nlinarith only [ht]
    positivity
  have hyp : 1 ≤ y := by
    by_contra! hy'
    have := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ t) (by omega : y ≤ 0)
    omega
  have hmc₂ : (m:ℤ)^2*v^2 ≤ (m:ℤ)^4*v^4 := by
    linarith only [show ((m:ℤ)*v)^2 ≤ ((m:ℤ)*v)^4 from
      pow_le_pow_right₀ (by omega : 1 ≤ (m:ℤ)*v) (by decide : 2 ≤ 4)]
  have hmc₁ : (m:ℤ)^2*v^4 ≤ (m:ℤ)^4*v^4 := by
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm' (by decide)) (by positivity)
  rw [hV]
  change (A^2*N ≤ (m:ℤ)^2*(A*v)^2*2^4 ∨ (N:ℤ) ≤ m*(A*v)*2^4) ∧ _
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rcases show (N:ℤ) ≤ 16*(m:ℤ)^2*v^2 ∨ (N:ℤ) ≤ 16*A*m*v by
      by_contra! h
      linarith only [hrl,hrb,h.1,h.2,hn]
    with h|h
    · left
      linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg A)]
    · right; linarith only [h]
  · linarith only [mul_le_mul_of_nonneg_left (hLl.trans hLb)
      (show (0:ℤ) ≤ (a:ℤ)^4 by positivity),show (0:ℤ) ≤ (m:ℤ)^4*(a:ℤ)^4*v^4 by positivity]
  · have h1 := mul_le_mul_of_nonneg_right (hmc.1.trans hrc) hn.le
    have h2 : (N:ℤ) ≤ 1024*(m:ℤ)^5*v^3 ∨ (N:ℤ) ≤ 1024*A*m^2 := by
      by_contra! h
      linarith only [h1,show 0 ≤ (m:ℤ)*v*N by positivity,
        mul_le_mul_of_nonneg_left hLb (sq_nonneg (m:ℤ)),
        mul_le_mul_of_nonneg_left hrb (sq_nonneg (m:ℤ)),
        mul_le_mul_of_nonneg_left hmc₂ (sq_nonneg (m:ℤ)),
        mul_lt_mul_of_pos_left h.1 (by positivity : 0 < (m:ℤ)*v),
        mul_lt_mul_of_pos_left h.2 (by positivity : 0 < (m:ℤ)*v)]
    rcases h2 with h|h
    · left
      linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (a:ℤ)^3 by positivity)]
    · right; unfold A at h; linarith only [h]
  · have h1 := mul_le_mul_of_nonneg_right (hmc.1.trans hdle) hn.le
    have h2 : (N:ℤ) ≤ 256*(m:ℤ)^3*v^3 ∨ (N:ℤ) ≤ 32*A*v^2 := by
      by_contra! h
      linarith only [h1,hLb,hmc₁,show 0 ≤ (m:ℤ)*v*N by positivity,
        mul_le_mul_of_nonneg_left hrb (sq_nonneg (v:ℤ)),
        mul_lt_mul_of_pos_left h.1 (by positivity : 0 < (m:ℤ)*v),
        mul_lt_mul_of_pos_left h.2 (by positivity : 0 < (m:ℤ)*v)]
    rcases h2 with h|h
    · left
      linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (a:ℤ)^3 by positivity)]
    · right; unfold A at h
      linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (a:ℤ) by positivity)]
  · have htt : t ≤ 3*(m:ℤ) := by unfold t; omega
    have h1 : 2*(m:ℤ)*v ≤ ((v:ℤ)+9*m)*r+12*m*L := by
      linarith only [hmc.1,hy,mul_le_mul_of_nonneg_left hyp hc.le,
        mul_le_mul_of_nonneg_right htt hrp.le,mul_le_mul_of_nonneg_right htt hLp.le,hrp]
    by_contra! h
    rcases h with ⟨h₁,h₂,h₃,h₄,h₅⟩
    have h₃' : 256*(m:ℤ)*v^2 < N := by
      apply lt_of_mul_lt_mul_left _ (sq_nonneg (a:ℤ))
      linarith only [h₃]
    have h₄' : 256*(m:ℤ)^2*v < N := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ (a:ℤ) by positivity)
      linarith only [h₄]
    have h₅' : 1024*(m:ℤ)^4*v^3 < N := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ (a:ℤ)^3 by positivity)
      linarith only [h₅]
    unfold A at hrb
    have hmv' : (0:ℤ) < (m:ℤ)*v := by positivity
    linarith only [mul_le_mul_of_nonneg_right h1 hn.le,show 0 ≤ (m:ℤ)*v*N by positivity,
      mul_le_mul_of_nonneg_left hrb (show (0:ℤ) ≤ (v:ℤ)+9*m by positivity),
      mul_le_mul_of_nonneg_left hLb (show (0:ℤ) ≤ (m:ℤ) by positivity),
      mul_lt_mul_of_pos_right h₁ hmv',mul_lt_mul_of_pos_right h₂ hmv',
      mul_lt_mul_of_pos_right h₃' hmv',mul_lt_mul_of_pos_right h₄' hmv',
      mul_lt_mul_of_pos_right h₅' hmv']
  · have he : (t*y-r)*v ≤ t*(3*r+4*L) := by
      apply le_of_mul_le_mul_left _ (by omega : 0 < t)
      have h' := hyt
      unfold c at h'
      linarith only [h',hy0,hrp,show 0 ≤ t*r by positivity]
    have hr' : r*N=t*(a:ℤ)*v+(a:ℤ)+b+c := by
      rw [hr]
      unfold c A
      ring
    have h' : 0 < y*(N:ℤ)-(a:ℤ)*v := by
      apply pos_of_mul_pos_right _ (by omega : 0 ≤ t)
      linarith only [hr',mul_pos hy0 hn,hb,hc,show (0:ℤ) ≤ a by positivity]
    refine ⟨y,h',?_⟩
    have hp' : (m:ℤ)*v*(y*N-(a:ℤ)*v) ≤ m*(3*r+4*L)*N+v*((a:ℤ)+b+c) := by
      apply le_of_mul_le_mul_left _ (by omega : 0 < t)
      have h₀ := mul_le_mul_of_nonneg_right
        (show (m:ℤ) ≤ t by unfold t;omega)
        (show 0 ≤ (v:ℤ)*((a:ℤ)+b+c) by positivity)
      linarith only [h₀,congrArg (fun z => z*(m:ℤ)*v) hr',
        mul_le_mul_of_nonneg_right he (show (0:ℤ) ≤ (m:ℤ)*N by positivity)]
    unfold A at hrb
    have hmc₃ : c ≤ 4*(m:ℤ)^2*v^2 := by
      linarith only [hmc.2,mul_le_mul_of_nonneg_left (show 1 ≤ (m:ℤ)*v by omega)
        (show 0 ≤ (m:ℤ)*v by positivity)]
    linarith only [hp',mul_le_mul_of_nonneg_left hmb (show (0:ℤ) ≤ v by positivity),
      mul_le_mul_of_nonneg_left hmc₃ (show (0:ℤ) ≤ v by positivity),
      mul_le_mul_of_nonneg_left hrb (show (0:ℤ) ≤ m by positivity),
      mul_le_mul_of_nonneg_left hLb (show (0:ℤ) ≤ m by positivity)]

end VReturn

namespace VReturn

set_option maxHeartbeats 1500000 in
lemma digit {a b m V v H P D N M J n j E : ℤ}
    (hm : 0 < m) (hb : m < b) (hv : 2 ≤ V) (hd : 0 < D) (_hh : 0 < H)
    (hP : P=D*N) (hpow : P*H^2=1+b^2*V)
    (hV : V=a*v) (hM : M+1=V*(1+m))
    (hJ : J*H=M^2+V) (hn : n*H^2+V=2*b*V*M+M^2)
    (hrow : b^2+b+1+m=H*(a*E))
    (hj : J^2+4*V*n=N*j) :
    ∃ s r : ℤ, j=D+s*V ∧
      (V ∣ s+D*(b^2+4*m-2)) ∧ (a ∣ s-D*(b-3*m+3)) ∧
      P=n+r*V ∧ r*H^2=b^2-2*b*M-(1+m)^2*V+2*(1+m)+1 ∧
      0 < j ∧ |s| *b^2 ≤ 48*D*max (b^2) (m^4*V^2) ∧
      s*b^2 ≤ D*(16*m^4*V^2+32*b*m*V) := by
  let d := 1+m
  let L := d^2*V-2*d+1
  let T := 2*b*M+d^2*V-2*d-1
  have hm1 : 1 ≤ m := by omega
  have hv0 : 0 < V := by omega
  have hbp : 0 < b := by omega
  have hM' : M=d*V-1 := by unfold d;linarith only [hM]
  have hL : M^2+V=1+V*L := by rw [hM'];unfold L;ring
  have hT : n*H^2=1+V*T := by
    unfold T
    rw [hM'] at hn ⊢
    linarith only [hn]
  have hr' : (n*b^2-P*T)*H^2=b^2-T := by
    linarith only [congrArg (fun z => z*b^2) hT,congrArg (fun z => z*T) hpow]
  have hr : P=n+(n*b^2-P*T)*V := by
    linarith only [congrArg (fun z => z*P) hT,congrArg (fun z => z*n) hpow]
  have he : j*(1+b^2*V)=D*((M^2+V)^2+4*V*(n*H^2)) := by
    linarith only [congrArg (fun z => z*j) hpow,congrArg (fun z => z*j*H^2) hP,
      congrArg (fun z => z*D*H^2) hj,congrArg (fun z => z^2*D) hJ]
  let s := D*(2*L+4+V*(L^2+4*T))-j*b^2
  have hs : j=D+s*V := by
    rw [hL,hT] at he
    unfold s
    linarith only [he]
  have hsV : V ∣ s+D*(b^2+4*m-2) := by
    refine ⟨D*(2*d^2+L^2+4*T)-s*b^2,?_⟩
    have h1 : s=D*(2*L+4+V*(L^2+4*T))-j*b^2 := rfl
    have h2 : L=d^2*V-2*(1+m)+1 := rfl
    linarith only [h1,congrArg (fun z => z*(2*D)) h2,congrArg (fun z => z*b^2) hs]
  have hsa : a ∣ s-D*(b-3*m+3) := by
    have h1 : a ∣ s+D*(b^2+4*m-2) := (show a ∣ V from ⟨v,hV⟩).trans hsV
    have h2 : a ∣ D*(b^2+b+1+m) := by rw [hrow]; exact ⟨D*H*E,by ring⟩
    convert dvd_sub h1 h2 using 1
    ring
  have hMlo : m*V ≤ M := by linarith only [hM,hv]
  have hMhi : M ≤ 2*m*V := by
    linarith only [hM,mul_le_mul_of_nonneg_right hm1 hv0.le]
  have hMs : V ≤ M^2 := by
    have h1 : V ≤ M := by nlinarith only [hMlo,hm1,hv]
    nlinarith only [h1,hv]
  have hM2 : M^2 ≤ 4*m^2*V^2 := by
    have hm0 : 0 ≤ M := by nlinarith only [hMlo,hm1,hv]
    linarith only [pow_le_pow_left₀ hm0 hMhi 2]
  have hJhi : M^2+V ≤ 4*m^2*V^2 := by
    have h1 : M+1 ≤ 2*m*V := by
      linarith only [hM,mul_le_mul_of_nonneg_right hm1 hv0.le]
    have hm0 : 0 ≤ M+1 := by nlinarith only [hMlo,hm1,hv]
    linarith only [pow_le_pow_left₀ hm0 h1 2,hMlo,mul_le_mul_of_nonneg_right hm1 hv0.le,hv]
  have hnlo : 0 < n*H^2 := by
    have hp : 0 < M := lt_of_lt_of_le (by positivity) hMlo
    linarith only [hn,hMs,show 0 < b*V*M by positivity]
  have hnhi : n*H^2 ≤ 8*b*m*V^2 := by
    linarith only [hn,hM2,mul_le_mul_of_nonneg_left hMhi (show 0 ≤ b*V by positivity),
      mul_le_mul_of_nonneg_right hb.le (show 0 ≤ m*V^2 by positivity),hv]
  have hjp : 0 < j := by
    apply pos_of_mul_pos_left _ (by positivity : 0 ≤ 1+b^2*V)
    rw [he]
    positivity
  have hshi : s*b^2 ≤ D*(16*m^4*V^2+32*b*m*V) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < V^2)
    linarith only [he,congrArg (fun z => z*(b^2*V)) hs,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0 ≤ M^2+V by positivity) hJhi 2) hd.le,
      mul_le_mul_of_nonneg_left hnhi (show 0 ≤ D*V by positivity),hjp,
      show 0 ≤ D*b^2*V by positivity]
  refine ⟨s,n*b^2-P*T,hs,hsV,hsa,hr,?_,hjp,?_,hshi⟩
  · unfold T d at hr' ⊢
    linarith only [hr']
  · let Z := max (b^2) (m^4*V^2)
    have h₁ : b^2 ≤ Z := le_max_left _ _
    have h₂ : m^4*V^2 ≤ Z := le_max_right _ _
    have h₃ : b*m*V ≤ Z := by
      have h1 : m^2*V^2 ≤ m^4*V^2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm1 (by decide)) (sq_nonneg V)
      nlinarith only [h₁,h₂,h1,sq_nonneg (b-m*V)]
    rw [show |s| *b^2=|s*b^2| by rw [abs_mul,abs_of_nonneg (sq_nonneg b)],abs_le]
    constructor
    · have hs' : -D ≤ s := by
        by_contra! hs'
        linarith only [hs,hjp,mul_lt_mul_of_pos_right hs' hv0,
          mul_le_mul_of_nonneg_left hv hd.le,hd]
      change -(48*D*Z) ≤ s*b^2
      linarith only [mul_le_mul_of_nonneg_right hs' (sq_nonneg b),
        mul_le_mul_of_nonneg_left h₁ hd.le,show 0 ≤ D*b^2 by positivity]
    · change s*b^2 ≤ 48*D*Z
      linarith only [hshi,mul_le_mul_of_nonneg_left h₂ hd.le,mul_le_mul_of_nonneg_left h₃ hd.le]

lemma disc2 {a b m V D s : ℤ} (_ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (hd : 0 < D) (hs : |s| *b^2 ≤ 48*D*max (b^2) (m^4*V^2))
    (hsa : a ∣ s-D*(b-3*m+3)) (he : a ∣ b^2+b+1+m) :
    a ≤ 4096*D^2*m^2 ∨ a*b^4 ≤ 4096*D^2*m^8*V^4 := by
  let t := s+D*(3*m-3)
  have ht : a ∣ t-D*b := by
    rwa [show t-D*b=s-D*(b-3*m+3) by unfold t;ring]
  have ht' : a ∣ t^2+D*t+(1+m)*D^2 := by
    convert dvd_add (dvd_mul_of_dvd_right he (D^2))
      (dvd_mul_of_dvd_left ht (t+D*b+D)) using 1
    ring
  have ht0 : 0 < t^2+D*t+(1+m)*D^2 := by
    nlinarith only [sq_nonneg (2*t+D),show 0 < D^2 by positivity,
      show 0 < m*D^2 by positivity]
  have hle := Int.le_of_dvd ht0 ht'
  let Z := max (m*b^2) (m^4*V^2)
  have hm1 : 1 ≤ m := by omega
  have hz : m*b^2 ≤ Z := le_max_left _ _
  have hbz : b^2 ≤ Z := by
    simpa using le_trans (mul_le_mul_of_nonneg_right hm1 (sq_nonneg b)) hz
  have hZ : 0 < Z := lt_of_lt_of_le (by positivity) hbz
  have hsz : |s| *b^2 ≤ 48*D*Z :=
    hs.trans (mul_le_mul_of_nonneg_left (max_le hbz (le_max_right _ _)) (by positivity))
  have htz : |t*b^2| ≤ 51*D*Z := by
    rw [abs_le]
    have h₁ := mul_le_mul_of_nonneg_left hz hd.le
    have h₂ := mul_le_mul_of_nonneg_left hbz hd.le
    have h₃ := mul_le_mul_of_nonneg_right (le_abs_self s) (sq_nonneg b)
    have h₄ := mul_le_mul_of_nonneg_right (neg_le_abs s) (sq_nonneg b)
    unfold t
    constructor <;> linarith only [hsz,h₁,h₂,h₃,h₄,show 0 ≤ m*D*b^2 by positivity,show 0 ≤ D*b^2 by positivity]
  have hbd : D*b^2 ≤ D*Z := mul_le_mul_of_nonneg_left hbz hd.le
  have hmd : m*D*b^2 ≤ D*Z := by linarith only [mul_le_mul_of_nonneg_left hz hd.le]
  have htot : a*b^4 ≤ 4096*D^2*Z^2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) htz 2
    rw [sq_abs] at h1
    linarith only [mul_le_mul_of_nonneg_right hle (show 0 ≤ b^4 by positivity),
      h1,mul_le_mul hbd htz (abs_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_left (le_abs_self (t*b^2)) (show 0 ≤ D*b^2 by positivity),
      pow_le_pow_left₀ (show 0 ≤ D*b^2 by positivity) hbd 2,
      mul_le_mul hmd hbd (by positivity) (by positivity),show 0 ≤ D^2*Z^2 by positivity]
  unfold Z at htot
  rcases le_total (m*b^2) (m^4*V^2) with h|h
  · right; rw [max_eq_right h] at htot; linarith only [htot]
  · left; rw [max_eq_left h] at htot
    apply le_of_mul_le_mul_right _ (by positivity : 0 < b^4)
    linarith only [htot]

lemma discNorm {a b m V v s N : ℤ} (hb : 0 < b) (hv : 2 ≤ v)
    (_hn : 0 < N) (hV : V=a*v) (hA : N ∣ a^2+a+1)
    (hd : N ∣ 1+s*V+4*V^2)
    (hs : |s| *b^2 ≤ 48*1*max (b^2) (m^4*V^2)) :
    a^4*N ≤ 8192*V^4 ∨ a^2*b^4*N ≤ 8192*m^8*V^6 := by
  let x := 4*v^2-s*v
  let y := 1-s*v
  have hv0 : 0 < v := by omega
  have hxy : N ∣ x+a*y := by
    rw [hV] at hd
    convert dvd_sub (dvd_mul_of_dvd_left hd a)
      (dvd_mul_of_dvd_left hA (s*v+4*v^2*(a-1))) using 1
    unfold x y
    ring
  have hz : N ∣ x^2-x*y+y^2 := by
    convert dvd_add (dvd_mul_of_dvd_left hxy (x-(a+1)*y))
      (dvd_mul_of_dvd_left hA (y^2)) using 1
    ring
  have hz0 : 0 < x^2-x*y+y^2 := by
    have h : 0 < (x-y)^2 := sq_pos_of_pos (by unfold x y;nlinarith only [hv])
    nlinarith only [h,sq_nonneg x,sq_nonneg y]
  let T := max (b^2*v^2) (m^4*V^2*v)
  have hb2 : b^2 ≤ b^2*v^2 := by
    linarith only [mul_le_mul_of_nonneg_left (show 1 ≤ v^2 by nlinarith only [hv]) (sq_nonneg b)]
  have ht1 : b^2*v^2 ≤ T := le_max_left _ _
  have ht2 : max (b^2) (m^4*V^2)*v ≤ T := by
    rcases le_total (b^2) (m^4*V^2) with h|h
    · rw [max_eq_right h];exact le_max_right _ _
    · rw [max_eq_left h]
      exact le_trans (mul_le_mul_of_nonneg_left (show v ≤ v^2 by nlinarith only [hv]) (sq_nonneg b)) ht1
  have hs1 : |s| *b^2*v ≤ 48*T := by
    linarith only [mul_le_mul_of_nonneg_right hs hv0.le,ht2]
  have hs2 := mul_le_mul_of_nonneg_right (le_abs_self s) (show 0 ≤ b^2*v by positivity)
  have hs3 := mul_le_mul_of_nonneg_right (neg_le_abs s) (show 0 ≤ b^2*v by positivity)
  have hx : |x*b^2| ≤ 52*T := by
    rw [abs_le]; unfold x
    constructor <;> linarith only [hs1,hs2,hs3,ht1,show 0 ≤ b^2*v^2 by positivity]
  have hy : |y*b^2| ≤ 52*T := by
    rw [abs_le]; unfold y
    constructor <;> linarith only [hs1,hs2,hs3,ht1,hb2,sq_nonneg b]
  have hbd : N*b^4 ≤ 8192*T^2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hx 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs] at h1 h2
    linarith only [mul_le_mul_of_nonneg_right (Int.le_of_dvd hz0 hz) (show 0 ≤ b^4 by positivity),
      h1,h2,sq_nonneg (x*b^2+y*b^2),sq_nonneg T]
  unfold T at hbd
  rcases le_total (b^2*v^2) (m^4*V^2*v) with h|h
  · right
    rw [max_eq_right h] at hbd
    rw [hV] at hbd ⊢
    linarith only [mul_le_mul_of_nonneg_left hbd (sq_nonneg a)]
  · left
    rw [max_eq_left h] at hbd
    rw [hV]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < b^4)
    linarith only [mul_le_mul_of_nonneg_left hbd (show 0 ≤ a^4 by positivity)]

set_option maxHeartbeats 2000000 in
lemma digitR {a b m V v H P D N M n s r U : ℤ}
    (ha : 10 ≤ a) (hm : 0 < m) (hb : m < b) (hv : 2 ≤ V)
    (hd : 0 < D) (hn0 : 0 < n) (hh : 0 < H) (hnp : 0 < N)
    (hP : P=D*N) (hpow : P*H^2=1+b^2*V)
    (hV : V=a*v) (hM : M+1=V*(1+m))
    (hn : n*H^2+V=2*b*V*M+M^2) (hns : n*b^3 ≤ 8*m*(P*H)^2)
    (he : a ∣ b^2+b+1+m) (hu : a^2+a+1=N*U)
    (hsa : a ∣ s-D*(b-3*m+3))
    (hr : P=n+r*V) (hrh : r*H^2=b^2-2*b*M-(1+m)^2*V+2*(1+m)+1)
    (hj : 0 < D+s*V) (hs : |s| *b^2 ≤ 48*D*max (b^2) (m^4*V^2)) :
    V ≤ 4*D*a ∨ b^3*V ≤ 32*D*a*m*(P*H^2) ∨
    a ≤ 128*D*m ∨ a*b^2 ≤ 128*D*m^4*V^2 ∨
    (V ≤ P ∧ m*V ≤ b ∧ (a^2 ≤ 64*P*m ∨ a^2*b^2 ≤ 64*P*m^4*V^2)) := by
  have hp : 0 < P := hP.symm ▸ mul_pos hd hnp
  have hb0 : 0 < b := by omega
  have hv0 : 0 < V := by omega
  have ha0 : 0 < a := by omega
  have hu0 : 0 < U := pos_of_mul_pos_right (hu ▸ show 0 < a^2+a+1 by positivity) hnp.le
  have hu2 : N*U ≤ 2*a^2 := by nlinarith only [ha,hu]
  have hvd : a ∣ U-D*H^2 := by
    refine ⟨(a+1)*D*H^2-U*b^2*v,?_⟩
    rw [hP,hV] at hpow
    linarith only [congrArg (fun z => z*D*H^2) hu,congrArg (fun z => z*U) hpow]
  have hrd : a ∣ r*H^2-(b+m+2) := by
    have hM' : M=a*v*(1+m)-1 := by rw [hV] at hM;linarith only [hM]
    rw [hrh,hM',hV]
    convert dvd_sub he (dvd_mul_right a (v*(2*b*(1+m)+(1+m)^2))) using 1
    ring
  have hdiv : a ∣ r*U-s-D*(4*m-1) := by
    convert dvd_sub (dvd_add (dvd_mul_of_dvd_right hvd r)
      (dvd_mul_of_dvd_right hrd D)) hsa using 1
    ring
  let Z := max (m*b^2) (m^4*V^2)
  have hmz : m*b^2 ≤ Z := le_max_left _ _
  have hbz : b^2 ≤ Z := by
    simpa using le_trans (mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) (sq_nonneg b)) hmz
  have hsz : |s| *b^2 ≤ 48*D*Z :=
    hs.trans (mul_le_mul_of_nonneg_left (max_le hbz (le_max_right _ _)) (by positivity))
  have htb : (s+D*(4*m-1))*b^2 ≤ 52*D*Z := by
    linarith only [hsz,mul_le_mul_of_nonneg_left hmz hd.le,
      mul_le_mul_of_nonneg_right (le_abs_self s) (sq_nonneg b),show 0 ≤ D*b^2 by positivity]
  have ht0 : 0 < s+D*(4*m-1) := by
    have h : -D < s := by
      by_contra! h
      linarith only [hj,mul_le_mul_of_nonneg_right h hv0.le,mul_le_mul_of_nonneg_left hv hd.le,hd]
    nlinarith only [h,hd,show 1 ≤ m by omega]
  by_cases h : r*U-s-D*(4*m-1)=0
  · right; right; right; right
    have hr1 : 1 ≤ r := by
      have h0 : 0 < r*U := by linarith only [ht0,h]
      have := pos_of_mul_pos_left h0 hu0.le
      omega
    have hlt : n < P := by
      linarith only [hr,mul_le_mul_of_nonneg_right hr1 hv0.le,hv]
    have h1 : V ≤ P := by linarith only [hr,hn0,mul_le_mul_of_nonneg_right hr1 hv0.le]
    have h2 : m*V ≤ b := by
      have hlo : m*V ≤ M := by linarith only [hM,hv]
      have hs' : V ≤ M^2 := by
        have hh : V ≤ M := by nlinarith only [hlo,hv,show 1 ≤ m by omega]
        nlinarith only [hh,hv]
      apply le_of_mul_le_mul_left _ (show 0 < b*V by positivity)
      linarith only [hn,hs',hpow,mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hh),
        mul_le_mul_of_nonneg_left hlo (show 0 ≤ b*V by positivity),
        show 1 ≤ b^2*V by nlinarith only [hb0,mul_le_mul_of_nonneg_left hv (sq_nonneg b)]]
    refine ⟨h1,h2,?_⟩
    have hc : a^2*b^2 ≤ 64*P*Z := by
      have h0 : 0 < Z := lt_of_lt_of_le (by positivity) hbz
      linarith only [mul_le_mul_of_nonneg_right htb hnp.le,
        congrArg (fun z => z*b^2*N) h,congrArg (fun z => z*Z) hP,
        mul_le_mul_of_nonneg_right hr1 (show 0 ≤ U*b^2*N by positivity),
        congrArg (fun z => z*b^2) hu,show 0 ≤ P*Z by positivity,
        show 0 ≤ a*b^2 by positivity,sq_nonneg b]
    unfold Z at hc
    rcases le_total (m*b^2) (m^4*V^2) with h'|h'
    · right;rw [max_eq_right h'] at hc;linarith only [hc]
    · left;rw [max_eq_left h'] at hc
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hb0)
      linarith only [hc]
  have hle := Int.le_of_dvd (abs_pos.mpr h) (show a ∣ |r*U-s-D*(4*m-1)| by
    rcases le_total 0 (r*U-s-D*(4*m-1)) with hx|hx
    · rwa [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx];exact dvd_neg.mpr hdiv)
  by_cases hr' : a ≤ 2* |r| *U
  · have h1 : V ≤ 4*D*a ∨ b^3*V ≤ 32*D*a*m*(P*H^2) := by
      have hh1 : N ≤ 4* |r| *a := by
        apply le_of_mul_le_mul_right _ ha0
        linarith only [mul_le_mul_of_nonneg_left hr' hnp.le,
          mul_le_mul_of_nonneg_left hu2 (abs_nonneg r)]
      have hrb : |r| *V ≤ P ∨ |r| *V ≤ n := by
        rcases le_total 0 r with h0|h0
        · left;rw [abs_of_nonneg h0];linarith only [hr,hn0]
        · right;rw [abs_of_nonpos h0];linarith only [hr,hp]
      rcases hrb with h0|h0
      · left
        apply le_of_mul_le_mul_right _ hnp
        linarith only [mul_le_mul_of_nonneg_right hh1 hv0.le,
          mul_le_mul_of_nonneg_right h0 ha0.le,congrArg (fun z => z*a) hP]
      · right
        apply le_of_mul_le_mul_right _ hnp
        linarith only [mul_le_mul_of_nonneg_right hh1 (show 0 ≤ V*b^3 by positivity),
          mul_le_mul_of_nonneg_right h0 (show 0 ≤ a*b^3 by positivity),
          mul_le_mul_of_nonneg_right hns ha0.le,congrArg (fun z => z*a*m*P*H^2) hP]
    exact h1.imp_right Or.inl
  right;right
  have ha' : a ≤ 2*(s+D*(4*m-1)) := by
    rcases le_total 0 (r*U-s-D*(4*m-1)) with h0|h0
    · rw [abs_of_nonneg h0] at hle
      linarith only [hle,hr',ht0,mul_le_mul_of_nonneg_right (le_abs_self r) hu0.le]
    · rw [abs_of_nonpos h0] at hle
      linarith only [hle,hr',mul_le_mul_of_nonneg_right (neg_le_abs r) hu0.le]
  have hc : a*b^2 ≤ 128*D*Z := by
    have h0 : 0 < Z := lt_of_lt_of_le (by positivity) hbz
    linarith only [mul_le_mul_of_nonneg_right ha' (sq_nonneg b),htb,show 0 < D*Z by positivity]
  unfold Z at hc
  rcases le_total (m*b^2) (m^4*V^2) with h'|h'
  · right;left;rw [max_eq_right h'] at hc;linarith only [hc]
  · left;rw [max_eq_left h'] at hc
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hb0)
    linarith only [hc]

end VReturn

namespace VReturn

structure Sheet (a b m V v H P M J n : ℕ) : Prop where
  ha : 10 ≤ a
  hm : 0 < m
  hmb : m < b
  ho : Odd b
  hv : 2 ≤ V
  he : Even V
  hh : 0 < H
  hp : 0 < P
  hn : 0 < n
  hV : V=a*v
  hv₂ : 2 ≤ v
  hM : M+1=V*(1+m)
  hJ : J*H=M^2+V
  hpow : P*H^2=1+b^2*V
  hrow : ∃ E : ℕ, b^2+b+1+m=H*(a*E)
  hnH : n*H^2+V=2*b*V*M+M^2
  hns : n*b^3≤8*m*(P*H)^2
  hid : J^2+4*V*n+n^2*H^2+4*P*V^2=H*(2*J*n+4*P*V*J)

variable {a b m V v H P M J n : ℕ}

set_option maxHeartbeats 1500000 in
lemma Sheet.applyDigit (d : Sheet a b m V v H P M J n) {N D T : ℕ}
    (hp : P=D*N) (hh : H=N*T) :
    (a ≤ 4096*D^2*m^2 ∨ a*b^4 ≤ 4096*D^2*m^8*V^4) ∧
    (D=1 → b ≤ 64*m^2*V) ∧
    (D=1 → ∀ L : ℕ, 0 < L → L ∣ a^2+a+1 → L ∣ T →
      a^4*L ≤ 8192*V^4 ∨ a^2*b^4*L ≤ 8192*m^8*V^6) ∧
    (N ∣ a^2+a+1 → V ≤ 4*D*a ∨ b^3*V ≤ 32*D*a*m*(P*H^2) ∨
      a ≤ 128*D*m ∨ a*b^2 ≤ 128*D*m^4*V^2 ∨
      (V ≤ P ∧ m*V ≤ b ∧ (a^2 ≤ 64*P*m ∨ a^2*b^2 ≤ 64*P*m^4*V^2))) := by
  obtain ⟨ha,hm,hmb,ho,hv,hev,hh0,hp0,hn,hV,hv₂,hM,hJ,hZ,⟨E,hrow⟩,hnH,hns,hid⟩ := d
  obtain ⟨B,hB⟩ := ho
  obtain ⟨C,hC⟩ := hev
  have hN : 0 < N := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at hp;omega)
  have hD : 0 < D := Nat.pos_of_ne_zero (by intro e;rw [e,zero_mul] at hp;omega)
  have hj : N ∣ J^2+4*V*n := by
    apply (Nat.dvd_add_left (show N ∣ n^2*H^2 from
      dvd_mul_of_dvd_right ((show N ∣ H from ⟨T,hh⟩).trans (dvd_pow_self _ (by decide))) _)).mp
    apply (Nat.dvd_add_left (show N ∣ 4*P*V^2 from
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (show N ∣ P from ⟨D,by rw [hp,mul_comm]⟩) _) _)).mp
    rw [hid]
    exact dvd_mul_of_dvd_left (show N ∣ H from ⟨T,hh⟩) _
  obtain ⟨j,hj⟩ := hj
  zify at ha hm hmb hv hh0 hp0 hn hV hv₂ hM hJ hZ hrow hnH hns hid hp hh hN hD hj hB hC
  have hb0 : 0 < (b:ℤ) := by omega
  have ha0 : 0 < (a:ℤ) := by omega
  have he : (a:ℤ) ∣ (b:ℤ)^2+b+1+m := ⟨H* (E:ℤ),by rw [hrow];ring⟩
  obtain ⟨s,r,hs,hsV,hsa,hr,hrh,hjpos,hsb,hst⟩ :=
    digit hm hmb hv hD hh0 hp hZ hV hM hJ hnH hrow hj
  refine ⟨?_,?_,?_,?_⟩
  · zify
    exact disc2 ha0 hb0 hm hD hsb hsa he
  · intro hd
    zify at hd ⊢
    rw [hd] at hs hsV hst
    have hs0 : s ≠ 0 := by
      intro hs0
      obtain ⟨y,hy⟩ := hsV
      rw [hs0,hB,hC] at hy
      have hf : 1=2*((C:ℤ)*y-2*(B:ℤ)^2-2*B-2*m+1) := by
        linarith only [hy]
      omega
    have hsp : 1 ≤ s := by
      by_contra! h
      linarith only [hjpos,hs,mul_le_mul_of_nonneg_right (show s ≤ -1 by omega)
        (show 0 ≤ (V:ℤ) by omega),hv]
    have h1 := mul_le_mul_of_nonneg_right hsp (sq_nonneg (b:ℤ))
    by_contra! h
    have hv0 : 0 < (V:ℤ) := by omega
    linarith only [h1,hst,sq_nonneg (b:ℤ),mul_lt_mul_of_pos_left h hb0,
      mul_lt_mul_of_pos_left h (show 0 < (m:ℤ)^2*V by positivity),
      mul_le_mul_of_nonneg_right (show (m:ℤ) ≤ (m:ℤ)^2 by nlinarith only [show 1 ≤ (m:ℤ) by omega])
        (show 0 ≤ (b:ℤ)*V by positivity)]
  · intro hd L hl hla hlt
    zify at hd hl hla hlt ⊢
    rw [hd] at hs hsb hp
    have ht : (T:ℤ) ∣ (j:ℤ)+4*(V:ℤ)^2 := by
      refine ⟨2*(J:ℤ)*n+4*(P:ℤ)*V*J-(n:ℤ)^2*H,?_⟩
      apply mul_left_cancel₀ (ne_of_gt hN)
      linarith only [hid,hj,congrArg (fun z => z*(4*(V:ℤ)^2)) hp,
        congrArg (fun z => z*(2*(J:ℤ)*n+4*(P:ℤ)*V*J-(n:ℤ)^2*H)) hh]
    rw [hs] at ht
    exact discNorm hb0 hv₂ hl hV hla (hlt.trans ht) hsb
  · intro hna
    zify at hna ⊢
    obtain ⟨U,hu⟩ := hna
    rw [hs] at hjpos
    exact digitR ha hm hmb hv hD hn hh0 hN hp hZ hV hM hnH hns he hu hsa hr hrh hjpos hsb

lemma Sheet.left (d : Sheet a b m V v H P M J n) {x W : ℕ}
    (hy : W*x=P*H) (hph : P ∣ H) (hx : 0 < x)
    (hc : ∀ t, H=P*t → t ∣ x ∨ x ∣ t)
    (hA : x ∣ a^2+a+1) :
    (a ≤ m^2*2^12 ∨ a*b^4 ≤ m^8*V^4*2^12) ∧
    b ≤ m^2*V*2^6 ∧
    (a^4*H^2 ≤ W*x*V^4*2^13 ∨ a^4*x ≤ V^4*2^13 ∨
      a^2*b^4*H^2 ≤ W*x*m^8*V^6*2^13 ∨ a^2*b^4*x ≤ m^8*V^6*2^13) ∧
    (P ∣ x → V ≤ a*2^2 ∨ b^3*V ≤ a*W*x*m*H*2^5 ∨ a ≤ m*2^7 ∨
      a*b^2 ≤ m^4*V^2*2^7 ∨
      (V*H ≤ W*x ∧ (a^2*H ≤ W*x*m*2^6 ∨ a^2*b^2*H ≤ W*x*m^4*V^2*2^6))) := by
  obtain ⟨t,ht⟩ := hph
  obtain ⟨h1,h2,h3,h4⟩ := d.applyDigit (show P=1*P by ring) ht
  have hh := d.hh
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at ht;omega)
  have hw : H^2=W*x*t := by rw [hy,ht];ring
  refine ⟨?_,?_,?_,?_⟩
  · rcases h1 with h|h
    · left; linarith only [h]
    · right; linarith only [h]
  · linarith only [h2 rfl]
  · rcases hc t ht with h|h
    · rcases h3 rfl t ht0 (h.trans hA) (dvd_refl _) with g|g
      · left; rw [hw];linarith only [Nat.mul_le_mul_left (W*x) g]
      · right;right;left;rw [hw];linarith only [Nat.mul_le_mul_left (W*x) g]
    · rcases h3 rfl x hx hA h with g|g
      · right;left;linarith only [g]
      · right;right;right;linarith only [g]
  · intro hp
    rcases h4 (hp.trans hA) with g|g|g|g|⟨g,_,h⟩
    · left; linarith only [g]
    · right;left
      linarith only [g,congrArg (fun z => z*(a*m*H)) hy]
    · right;right;left; linarith only [g]
    · right;right;right;left;linarith only [g]
    · right;right;right;right
      rw [hy]
      refine ⟨Nat.mul_le_mul_right _ g,?_⟩
      rcases h with h|h
      · left;linarith only [Nat.mul_le_mul_right H h]
      · right;linarith only [Nat.mul_le_mul_right H h]

lemma Sheet.right (d : Sheet a b m V v H P M J n) {x W : ℕ}
    (hy : W*x=P*H) (hhp : H ∣ P) (hA : H ∣ a^2+a+1) :
    (a*H^4 ≤ W^2*x^2*m^2*2^12 ∨ a*b^4*H^4 ≤ W^2*x^2*m^8*V^4*2^12) ∧
    (V*H^2 ≤ a*W*x*2^2 ∨ b*H^2 ≤ a*W*x*m*2^6 ∨ a*H^2 ≤ W*x*m*2^7 ∨
      a*b^2*H^2 ≤ W*x*m^4*V^2*2^7 ∨ m*V ≤ b) := by
  obtain ⟨D,hD⟩ := hhp
  have hp : P=D*H := by rw [hD,mul_comm]
  obtain ⟨h1,_,_,h4⟩ := d.applyDigit hp (show H=H*1 by ring)
  have hZ := d.hpow
  have hY : W*x=D*H^2 := by rw [hy,hp];ring
  constructor
  · simp only [show W^2*x^2=D^2*H^4 by rw [← mul_pow,hY];ring]
    rcases h1 with g|g
    · left;linarith only [Nat.mul_le_mul_right (H^4) g]
    · right;linarith only [Nat.mul_le_mul_right (H^4) g]
  · rcases h4 hA with g|g|g|g|⟨_,h,_⟩
    · left;linarith only [Nat.mul_le_mul_right (H^2) g,congrArg (fun z => a*z) hY]
    · right;left
      have hb : 0 < b := lt_trans d.hm d.hmb
      have hv : 0 < V := lt_of_lt_of_le (by decide) d.hv
      have hu : P*H^2 ≤ 2*b^2*V := by
        linarith only [hZ,show 1 ≤ b^2*V from (by positivity : 0 < b^2*V)]
      have g' : b ≤ 64*D*a*m := by
        apply Nat.le_of_mul_le_mul_right _ (show 0 < b^2*V by positivity)
        linarith only [g,Nat.mul_le_mul_left (32*D*a*m) hu]
      linarith only [Nat.mul_le_mul_right (H^2) g',congrArg (fun z => a*z*m) hY]
    · right;right;left
      linarith only [Nat.mul_le_mul_right (H^2) g,congrArg (fun z => z*m) hY]
    · right;right;right;left
      linarith only [Nat.mul_le_mul_right (H^2) g,congrArg (fun z => z*m^4*V^2) hY]
    · exact .inr (.inr (.inr (.inr h)))

end VReturn

namespace VReturn

structure Frame (a b m V v H P M J n W x U j q : ℕ) : Prop extends
    Sheet a b m V v H P M J n where
  pq : q.Prime
  hq : 7 ≤ q
  hao : Odd a
  hve : Even v
  hab : 5*a ≤ b
  hy : W*x=P*H
  hxq : ∃ i : ℕ, x=q^i
  hwq : ∃ i : ℕ, W=q^i
  hhq : ∃ i : ℕ, H=q^i
  hpq : ∃ i : ℕ, P=q^i
  hA : a^2+a+1=x*U
  hU : ¬ q ∣ U
  hj : 5 ≤ j
  hjo : Odd j
  hjq : ¬ q ∣ j
  haj : a*j ≤ 2*W
  hu : U ∣ W+j
  hgap : ∃ K : ℕ, 0 < K ∧ a^2*j=W*(a+1)+K*U ∧ K*b ≤ 2*(W*x) ∧ K*H=b*V+M
  ht : b*V ≤ W*x*2 ∨ b^3*V ≤ W^2*x^2*m*2^3
  tail : a^96*W^91*m^100*2^725 ≤ b^160

variable {a b m V v H P M J n W x U j q : ℕ}

lemma qcmp {q x y : ℕ} (hq : 2 ≤ q) (hx : ∃ i : ℕ, x=q^i)
    (hy : ∃ i : ℕ, y=q^i) (h : x ≤ y) : x ∣ y := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨k,rfl⟩ := hy
  exact pow_dvd_pow _ ((pow_le_pow_iff_right₀ (by omega : 1 < q)).mp h)

lemma qgap {q x y : ℕ} (hq : 2 ≤ q) (hx : ∃ i : ℕ, x=q^i)
    (hy : ∃ i : ℕ, y=q^i) (h : x < y) : x*q ≤ y := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨k,rfl⟩ := hy
  rw [← pow_succ]
  exact Nat.pow_le_pow_right (by omega) ((pow_lt_pow_iff_right₀ (by omega : 1 < q)).mp h)

lemma qquot {q x y z : ℕ} (hq : 2 ≤ q) (hx : ∃ i : ℕ, x=q^i)
    (hy : ∃ i : ℕ, y=q^i) (h : y=x*z) : ∃ i : ℕ, z=q^i := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨k,rfl⟩ := hy
  have hy0 : 0 < q^k := pow_pos (by omega) _
  have hz : 0 < z := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at h;omega)
  have hik : i ≤ k := (pow_le_pow_iff_right₀ (by omega : 1 < q)).mp
    (by rw [h];exact Nat.le_mul_of_pos_right _ hz)
  refine ⟨k-i, Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < q) i) ?_⟩
  rw [← h,← pow_add,Nat.add_sub_of_le hik]

lemma Frame.basic (d : Frame a b m V v H P M J n W x U j q) :
    0 < a ∧ 0 < b ∧ 0 < W ∧ 0 < x ∧ 0 < U ∧
    a*2 ≤ W ∧ a*2 ≤ V ∧ x ≤ a^2*2 ∧
    b^2*V ≤ W*x*H ∧ W*x*H ≤ b^2*V*2 ∧ x ≤ W^2 ∧
    x ∣ a^2+a+1 ∧ (∀ t, H=P*t → t ∣ x ∨ x ∣ t) := by
  have ha := d.ha
  have ha' : 0 < a := by omega
  have hb : 0 < b := lt_trans d.hm d.hmb
  obtain ⟨i,hi⟩ := d.hxq
  obtain ⟨k,hk⟩ := d.hwq
  have hx : 0 < x := hi.symm ▸ pow_pos d.pq.pos _
  have hw : 0 < W := hk.symm ▸ pow_pos d.pq.pos _
  have hU : 0 < U := Nat.pos_of_ne_zero (fun e => d.hU (by rw [e];exact dvd_zero _))
  have h₁ : a*2 ≤ W := by
    linarith only [d.haj,Nat.mul_le_mul_left a d.hj,Nat.zero_le a]
  have h₂ : a*2 ≤ V := by rw [d.hV];exact Nat.mul_le_mul_left _ d.hv₂
  have h₃ : x ≤ a^2*2 := by nlinarith only [d.ha,d.hA,Nat.le_mul_of_pos_right x hU]
  have h₄ : W*x*H=1+b^2*V := by rw [d.hy,← d.hpow];ring
  have hv0 : 0 < V := by omega
  have h₅ : 0 < b^2*V := by positivity
  refine ⟨ha',hb,hw,hx,hU,h₁,h₂,h₃,by omega,by omega,?_,⟨U,d.hA⟩,?_⟩
  · nlinarith only [Nat.pow_le_pow_left h₁ 2,h₃,Nat.zero_le (a^2)]
  · intro t ht
    have ht' := qquot (show 2 ≤ q by have := d.hq;omega) d.hpq d.hhq ht
    rcases le_total t x with h|h
    · exact .inl (qcmp (by have := d.hq;omega) ht' d.hxq h)
    · exact .inr (qcmp (by have := d.hq;omega) d.hxq ht' h)

lemma Frame.quot (d : Frame a b m V v H P M J n W x U j q) {N : ℕ}
    (hn : 0 < N) (h₁ : N ∣ H) (h₂ : N ∣ x) :
    (a^2*N ≤ m^2*V^2*2^4 ∨ N ≤ m*V*2^4) ∧
    a^4*N ≤ m^4*V^4*2^6 ∧
    (a^3*N ≤ m^5*V^3*2^10 ∨ N ≤ a*m^2*2^10) ∧
    (a^3*N ≤ m^3*V^3*2^8 ∨ a*N ≤ V^2*2^5) ∧
    (N ≤ V*2^8 ∨ N ≤ a*m*2^8 ∨ a^2*N ≤ m*V^2*2^8 ∨
      a*N ≤ m^2*V*2^8 ∨ a^3*N ≤ m^4*V^3*2^10) ∧
    (∃ y : ℤ, 0 < y*(N:ℤ)-V ∧
      (y*(N:ℤ)-V)*m*v ≤
        15*(a:ℤ)*m^2*v+12*(m:ℤ)^3*v^2+192*(m:ℤ)^5*v^4+
        (a:ℤ)*v+8*(m:ℤ)^2*v^3) := by
  exact quotients d.ha d.hao d.hm d.hV d.hv₂ d.hve hn
    (h₂.trans ⟨U,d.hA⟩) d.hM (by rw [← d.hJ];exact dvd_mul_of_dvd_right h₁ _)

set_option maxHeartbeats 1500000 in
lemma Frame.base (d : Frame a b m V v H P M J n W x U j q)
    (hxw : x ≤ W) : b^8 ≤ a^2*W^7*m^5*2^52 := by
  obtain ⟨ha,hb,hw,hx,_,_,hv₂,hx₂,hb₂,_,_,hA,hc⟩ := d.basic
  have hh := d.hh
  have hv : 0 < V := by omega
  have hq : 2 ≤ q := by have := d.hq;omega
  have hd := qcmp hq d.hxq d.hwq hxw
  obtain ⟨K,_,hK,hbK,_⟩ := d.hgap
  have hR : K*U*b ≤ 2*W*row a := by
    change K*U*b ≤ 2*W*(a^2+a+1)
    rw [d.hA]
    linarith only [Nat.mul_le_mul_right U hbK]
  have gx : a*x ≤ W*2^4 ∨ b*x ≤ a^2*W*2^2 := by
    rcases (gap_square_div d.ha hw hx hK hR hA).2 hd with h|h
    · left;linarith only [h,hw]
    · right;linarith only [h]
  have gs : a^2*x ≤ W^2*2^5 ∨ b^2*x ≤ a^2*W^2*2^8 := by
    have h := gap_square_norm d.ha (show 0 < j by have := d.hj;omega)
      d.haj hK hR hd hA
    rcases le_total (a^2) b with h'|h'
    · left;linarith only [h.2 h',Nat.zero_le (W^2)]
    · right;linarith only [h.1 (by omega),Nat.zero_le (W^2*a^2)]
  have g3 : a ≤ 2^6 ∨ b ≤ a^3*2^6 ∨ a*x^3 ≤ W^2*2^6 ∨ b*x^3 ≤ a^3*W^2*2^6 := by
    obtain ⟨i,hi⟩ := d.hxq
    obtain ⟨k,hk⟩ := d.hwq
    have hik : i ≤ k := (pow_le_pow_iff_right₀ (by omega : 1 < q)).mp
      (by rw [← hi,← hk];exact hxw)
    rcases gap_cube_div d.ha d.pq.pos hk hi hik hK hR hA with h|h|h|h
    · left;exact h
    · right;left;linarith only [h]
    · right;right;left;linarith only [h]
    · right;right;right;linarith only [h]
  have vs : a^2*H ≤ m^2*V^2*2^4 ∨ a^2*x ≤ m^2*V^2*2^4 ∨ H ≤ m*V*2^4 ∨ x ≤ m*V*2^4 := by
    rcases le_total H x with h|h
    · rcases (d.quot hh (dvd_refl _) (qcmp hq d.hhq d.hxq h)).1 with g|g
      · exact .inl g
      · exact .inr (.inr (.inl g))
    · rcases (d.quot hx (qcmp hq d.hxq d.hhq h) (dvd_refl _)).1 with g|g
      · exact .inr (.inl g)
      · exact .inr (.inr (.inr g))
  have bud := PairBudget.v_base ha hb hw hx d.hm hv hh hxw (by omega) hx₂ hb₂ d.ht
  rcases le_total P H with h|h
  · obtain ⟨dc,ho,dn,dr⟩ := d.toSheet.left d.hy (qcmp hq d.hpq d.hhq h) hx hc hA
    refine bud (dc.imp_right (fun h => Or.inr (Or.inl h))) vs gs gx g3 dn (.inr ho) ?_
    right
    by_cases h' : H ≤ W
    · exact .inl h'
    right
    have hp : P ≤ x := Nat.le_of_mul_le_mul_right
      (show P*W ≤ x*W by linarith only [d.hy,Nat.mul_le_mul_left P (le_of_not_ge h')]) hw
    rcases dr (qcmp hq d.hpq d.hxq hp) with g|g|g|g|⟨_,g⟩
    · exact .inl g
    · exact .inr (.inl g)
    · exact .inr (.inr (.inl g))
    · exact .inr (.inr (.inr (.inl g)))
    · exact .inr (.inr (.inr (.inr g)))
  · have h' : H^2 ≤ W*x := by linarith only [d.hy,Nat.mul_le_mul_right H h]
    refine bud ?_ vs gs gx g3 (.inl ?_) (.inl h') (.inl h')
    · obtain ⟨D,hD⟩ := qcmp hq d.hhq d.hpq h
      have hY : W*x=D*H^2 := by rw [d.hy,hD];ring
      have hd' := d.toSheet.applyDigit (show P = D*H by rw [hD,mul_comm]) (show H=H*1 by ring)
      rcases hd'.1 with g|g
      · right;left
        linarith only [Nat.mul_le_mul_right (H^4) g,congrArg (fun z => z^2*m^2) hY]
      · right;right;right
        linarith only [Nat.mul_le_mul_right (H^4) g,congrArg (fun z => z^2*m^8*V^4) hY]
    · linarith only [Nat.mul_le_mul_right (V^4*2^13) h',
        Nat.mul_le_mul_right (H^2) (Nat.pow_le_pow_left (show a ≤ V by omega) 4),
        Nat.zero_le (H^2*V^4)]

end VReturn

namespace VReturn

variable {a b m V v H P M J n W x U j q : ℕ}

structure Gap (a b m V v H P M J n W x U j q f z G K : ℕ) : Prop extends
    Frame a b m V v H P M J n W x U j q where
  hwx : W < x
  hf : x=W*f
  hzf : a*j=W+z
  hzk : a*z=W+K*U
  hzb : z*b ≤ 7*W*a
  hG : G*W=z^2+z*j+j^2
  hG' : G+(2*a+1)*j=f*U*j^2+W
  hGb : G*b^2 ≤ 169*W*a^2
  hG₀ : 0 < G
  hGO : Odd G
  hGU : U ∣ G+2*(a+1)*j
  hK : K*H=b*V+M
  hb4 : b ≤ 4*a^2

set_option maxHeartbeats 1500000 in
lemma Frame.gap (d : Frame a b m V v H P M J n W x U j q)
    (hwx : W < x) : ∃ f z G K : ℕ, Gap a b m V v H P M J n W x U j q f z G K := by
  obtain ⟨ha,hb,hw,hx,_,_,_,_,_,_,_,hA,_⟩ := d.basic
  obtain ⟨K,_,hK,hKb,hKH⟩ := d.hgap
  have hq : 2 ≤ q := by have := d.hq;omega
  have hd := qcmp hq d.hwq d.hxq hwx.le
  have hR : K*U*b ≤ 2*W*row a := by
    change K*U*b ≤ 2*W*(a^2+a+1)
    rw [d.hA]
    linarith only [Nat.mul_le_mul_right U hKb]
  have hb4 := (gap_square_div d.ha hw hx hK hR hA).1 hd
  obtain ⟨f,hf⟩ := hd
  have haj : W ≤ a*j := by
    apply Nat.le_of_mul_le_mul_left _ ha
    linarith only [hK,Nat.zero_le W,Nat.zero_le (K*U)]
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le haj
  have hzk : a*z=W+K*U := by
    linarith only [hK,congrArg (fun t => t*a) hz]
  have hzb : z*b ≤ 7*W*a := by
    apply Nat.le_of_mul_le_mul_left _ ha
    have h1 : 2*(a^2+a+1) ≤ 3*a^2 := by nlinarith only [d.ha]
    linarith only [congrArg (fun t => t*b) hzk,Nat.mul_le_mul_left W hb4,
      Nat.mul_le_mul_right U hKb,Nat.mul_le_mul_left W h1,
      congrArg (fun t => t*W) d.hA]
  have hjb : j*b ≤ 8*W*a := by
    apply Nat.le_of_mul_le_mul_left _ ha
    linarith only [Nat.mul_le_mul_right b d.haj,Nat.mul_le_mul_left W hb4]
  have hdiv : W ∣ z^2+z*j+j^2 := by
    apply (Nat.dvd_add_right (dvd_mul_right W (W+2*z+j))).mp
    rw [show W*(W+2*z+j)+(z^2+z*j+j^2)=(a^2+a+1)*j^2 by
      linarith only [congrArg (fun t => t^2) hz,congrArg (fun t => t*j) hz]]
    exact dvd_mul_of_dvd_left ((show W ∣ x from ⟨f,hf⟩).trans hA) _
  obtain ⟨G,hG⟩ := hdiv
  have hG' : G+(2*a+1)*j=f*U*j^2+W := by
    apply Nat.eq_of_mul_eq_mul_left hw
    have h' := d.hA
    rw [hf] at h'
    linarith only [hG,congrArg (fun t => t^2) hz,congrArg (fun t => t*j) hz,
      congrArg (fun t => t*W) hz,congrArg (fun t => t*j^2) h']
  have hGb : G*b^2 ≤ 169*W*a^2 := by
    apply Nat.le_of_mul_le_mul_left _ hw
    linarith only [congrArg (fun t => t*b^2) hG,Nat.pow_le_pow_left hzb 2,
      Nat.pow_le_pow_left hjb 2,Nat.mul_le_mul hzb hjb]
  have hj : 0 < j := by have := d.hj;omega
  have hG₀ : 0 < G := Nat.pos_of_ne_zero (by
    intro h
    rw [h,mul_zero] at hG
    exact (by positivity : 0 < z^2+z*j+j^2).ne hG.symm)
  have hGO : Odd G := by
    have h0 : Odd (W*G) := by
      rw [← hG]
      obtain ⟨i,hi⟩ := d.hjo
      rcases Nat.even_or_odd z with ⟨k,hk⟩|⟨k,hk⟩
      · exact ⟨2*k^2+2*k*i+k+2*i^2+2*i,by rw [hk,hi];ring⟩
      · exact ⟨2*k^2+3*k+2*k*i+2*i^2+3*i+1,by rw [hk,hi];ring⟩
    exact h0.of_dvd_nat (dvd_mul_left _ _)
  have hGU : U ∣ G+2*(a+1)*j := by
    rw [show G+2*(a+1)*j=(W+j)+f*U*j^2 by linarith only [hG']]
    exact dvd_add d.hu (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  exact ⟨f,z,G,K,d,hwx,hf,hz,hzk,hzb,by rw [hG,mul_comm],hG',hGb,hG₀,hGO,hGU,hKH,hb4⟩

variable {f z G K : ℕ}

lemma Gap.sizes (d : Gap a b m V v H P M J n W x U j q f z G K) :
    b^2 ≤ a^2*W*2^8 ∧ 0 < z ∧ U^2*x^2*4 ≤ 5*a^4 := by
  have hw := d.toFrame.basic.2.2.1
  have h₁ := d.ha
  refine ⟨?_,?_,?_⟩
  · linarith only [d.hGb,Nat.le_mul_of_pos_left (b^2) d.hG₀,Nat.zero_le (W*a^2)]
  · exact Nat.pos_of_ne_zero (by intro h;have := d.hzk;rw [h,mul_zero] at this;omega)
  · have h₃ : 100*(a^2+a+1) ≤ 111*a^2 := by nlinarith only [h₁]
    linarith only [Nat.pow_le_pow_left h₃ 2,congrArg (fun t => t^2) d.hA,Nat.zero_le (a^4)]

lemma Gap.ures (d : Gap a b m V v H P M J n W x U j q f z G K) :
    b^4 ≤ a^2*W^2*x*2^18 ∨ a^4 ≤ W^2*x*2^5 := by
  have h₁ := d.hGU
  have h₂ : U ∣ a^2+a+1 := ⟨x,by rw [d.hA,mul_comm]⟩
  have hd : U ∣ G^2+2*G*j+4*j^2 := by
    zify at h₁ h₂ ⊢
    convert dvd_add (dvd_mul_of_dvd_left h₁ ((G:ℤ)-2*a*j))
      (dvd_mul_of_dvd_left h₂ (4*(j:ℤ)^2)) using 1
    ring
  have h₃ : U ≤ G^2+2*G*j+4*j^2 := Nat.le_of_dvd (by have := d.hG₀;positivity) hd
  have h₄ : U ≤ 6*G^2 ∨ U ≤ 8*j^2 := by
    by_contra! h
    nlinarith only [h₃,h.1,h.2]
  have hA := d.hA
  rcases h₄ with h|h
  · left
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a^2 by have := d.ha;positivity)
    linarith only [Nat.mul_le_mul_right (x*b^4) h,
      congrArg (fun t => t*b^4) hA,Nat.mul_le_mul_left x (Nat.pow_le_pow_left d.hGb 2),
      Nat.zero_le (x*W^2*a^4),Nat.zero_le (a*b^4),Nat.zero_le (b^4)]
  · right
    linarith only [Nat.mul_le_mul_right (x*a^2) h,congrArg (fun t => t*a^2) hA,
      Nat.mul_le_mul_left x (Nat.pow_le_pow_left d.haj 2),Nat.zero_le (a^3),Nat.zero_le (a^2)]

lemma Frame.lift (d : Frame a b m V v H P M J n W x U j q)
    (hne : W*x*H ≠ x^2) :
    ∃ R : ℕ, W*H=R*x ∧ 1 < R ∧ (∃ i : ℕ, R=q^i) ∧
      ∃ l : ℤ, l ≠ 0 ∧ Even l ∧ (a:ℤ)*l=R-(U:ℤ)^2 := by
  obtain ⟨ha,hb,hw,hx,hU,_,hv,_,_,_,_,_,_⟩ := d.basic
  have hz : W*x*H=1+b^2*V := by rw [d.hy,← d.hpow];ring
  have hq : 2 ≤ q := by have := d.hq;omega
  obtain ⟨i,hi⟩ := d.hwq
  obtain ⟨k,hk⟩ := d.hxq
  obtain ⟨g,hg⟩ := d.hhq
  have hwh : ∃ r, W*H=q^r := ⟨i+g,by rw [hi,hg,pow_add]⟩
  have hxl : x < W*H := by
    by_contra! h
    have hlt : W*H < x := lt_of_le_of_ne h (by intro h;apply hne;linarith only [congrArg (fun t => t*x) h])
    obtain ⟨T,hT⟩ := qcmp hq hwh d.hxq h
    have hT1 : 1 < T := by
      by_contra! he
      linarith only [hlt,hT,Nat.mul_le_mul_left (W*H) he]
    have h₁ : (a^2+a+1)^2=(1+b^2*V)*(T*U^2) := by
      rw [← hz,d.hA]
      linarith only [congrArg (fun t => t*x*U^2) hT]
    have hvd : a ∣ T*U^2-1 := by
      have hc : 1 ≤ T*U^2 := by have := Nat.le_mul_of_pos_right T (pow_pos hU 2);omega
      apply (Nat.dvd_add_right (dvd_mul_right a (b^2*v*(T*U^2)))).mp
      rw [show a*(b^2*v*(T*U^2))+(T*U^2-1)=a*((a+1)*(a^2+a+2)) by
        rw [d.hV] at h₁
        linarith only [h₁,Nat.sub_add_cancel hc]]
      exact dvd_mul_right _ _
    have h₀ : 0 < T*U^2-1 := by
      have hh := Nat.le_mul_of_pos_right T (pow_pos hU 2)
      omega
    have h₂ : a ≤ T*U^2 := (Nat.le_of_dvd h₀ hvd).trans (Nat.sub_le _ _)
    have h₃ : a^2+a+1 ≤ 2*a^2 := by nlinarith only [d.ha]
    have h₄ := Nat.mul_le_mul (Nat.pow_le_pow_left d.hab 2) hv
    linarith only [h₁,Nat.pow_le_pow_left h₃ 2,Nat.mul_le_mul h₄ h₂,
      Nat.zero_le (T*U^2),show 0 < a^4 by positivity]
  obtain ⟨R,hR⟩ := qcmp hq d.hxq hwh hxl.le
  have hr : 1 < R := by
    by_contra! h
    linarith only [hxl,hR,Nat.mul_le_mul_left x h]
  have hRq := qquot hq d.hxq hwh hR
  have hrne : R ≠ U^2 := by
    have hqr : q ∣ R := qcmp hq ⟨1,(pow_one _).symm⟩ hRq
      (by simpa using qgap hq (show ∃ i, 1=q^i from ⟨0,by simp⟩) hRq hr)
    intro he
    rw [he] at hqr
    exact d.hU (d.pq.dvd_of_dvd_pow hqr)
  refine ⟨R,by rw [hR,mul_comm],hr,hRq,?_⟩
  have he : R*(a^2+a+1)^2=(1+b^2*(a*v))*U^2 := by
    rw [← d.hV,← hz,d.hA]
    linarith only [congrArg (fun t => t*x*U^2) hR]
  have hrₒ : Odd R := by
    obtain ⟨r,hr⟩ := hRq
    rw [hr]
    exact (d.pq.odd_of_ne_two (by have := d.hq;omega)).pow
  have huₒ : Odd U := by
    have hA : Odd (a^2+a+1) := by
      obtain ⟨r,hr⟩ := d.hao
      exact ⟨2*r^2+3*r+1,by rw [hr];ring⟩
    exact hA.of_dvd_nat ⟨x,by rw [d.hA,mul_comm]⟩
  obtain ⟨r,hrₒ⟩ := hrₒ
  obtain ⟨u,huₒ⟩ := (show Odd (U^2) from huₒ.pow)
  obtain ⟨t,ht⟩ := d.hao
  zify at he hrne hrₒ huₒ ht
  let l := (b:ℤ)^2*v*U^2-(R:ℤ)*(a+1)*((a:ℤ)^2+a+2)
  have hl : (a:ℤ)*l=R-(U:ℤ)^2 := by unfold l;linarith only [he]
  refine ⟨l,?_,?_,hl⟩
  · intro h
    rw [h,mul_zero] at hl
    exact hrne (by linarith)
  · refine ⟨(r:ℤ)-u-t*l,?_⟩
    linarith only [hl,hrₒ,huₒ,congrArg (fun z => z*l) ht]

end VReturn

namespace VReturn

variable {a b m V v H P M J n W x U j q f z G K : ℕ}

lemma Frame.midLeft (d : Frame a b m V v H P M J n W x U j q)
    (hp : P ≤ H) (hp' : P ≤ x) :
    (a ≤ m^2*2^12 ∨ a*b^4 ≤ m^8*V^4*2^12) ∧ b ≤ m^2*V*2^6 ∧
    (V ≤ a*2^2 ∨ b ≤ a*m*2^6 ∨ a ≤ m*2^7 ∨ a*b^2 ≤ m^4*V^2*2^7 ∨
      ((a^2*H ≤ W*x*m*2^6 ∨ a^2*b^2*H ≤ W*x*m^4*V^2*2^6) ∧ V*H ≤ W*x)) := by
  obtain ⟨_,hb,_,hx,_,_,_,_,_,hV,_,hA,hc⟩ := d.basic
  have hq : 2 ≤ q := by have := d.hq;omega
  obtain ⟨hd,ho,_,hr⟩ := d.toSheet.left d.hy (qcmp hq d.hpq d.hhq hp) hx hc hA
  refine ⟨hd,ho,?_⟩
  rcases hr (qcmp hq d.hpq d.hxq hp') with g|g|g|g|⟨g,h⟩
  · exact .inl g
  · right;left
    have hv : 0 < V := by have := d.hv;omega
    apply Nat.le_of_mul_le_mul_right _ (show 0 < b^2*V by positivity)
    linarith only [g,Nat.mul_le_mul_right (a*m*2^5) hV]
  · exact .inr (.inr (.inl g))
  · exact .inr (.inr (.inr (.inl g)))
  · exact .inr (.inr (.inr (.inr ⟨h,g⟩)))

lemma signed_norm {a U l y : ℤ}
    (hA : U ∣ a^2+a+1) (hl : U ∣ a*l+y)
    (hne : l ≠ 0) :
    a^2*U ≤ 3*(a*l)^2 ∨ a^2*U ≤ 3*(a*y)^2 := by
  have h1 : U ∣ l-(a+1)*y := by
    convert dvd_sub (dvd_mul_of_dvd_left hA l) (dvd_mul_of_dvd_right hl (a+1)) using 1
    ring
  have h2 : U ∣ l^2-l*y+y^2 := by
    convert dvd_add (dvd_mul_of_dvd_left h1 (l+a*y)) (dvd_mul_of_dvd_left hA (y^2)) using 1
    ring
  have hp : 0 < l^2-l*y+y^2 := by
    nlinarith only [sq_pos_of_ne_zero hne,sq_nonneg y,sq_nonneg (l-y)]
  have h3 : U ≤ 3*l^2 ∨ U ≤ 3*y^2 := by
    by_contra! h
    linarith only [h.1,h.2,Int.le_of_dvd hp h2,sq_nonneg (l+y)]
  rcases h3 with h|h
  · left;linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg a)]
  · right;linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg a)]

set_option maxHeartbeats 1200000 in
lemma high_norm {a b x U W j z h R l : ℤ}
    (ha : 10 ≤ a) (hb : 0 < b) (hx : 0 < x)
    (hu : 0 < U) (hw : 0 < W) (hj : 0 < j) (hz : 0 < z)
    (hh : 0 < h) (hw' : a*2 ≤ W)
    (hA : a^2+a+1=x*U) (hR : R=W*h)
    (hL : a*l=R-U^2) (hne : l ≠ 0)
    (huj : U ∣ W+j) (haj : a*j ≤ 2*W) (hzj : a*j=W+z)
    (hzb : z*b ≤ 7*W*a) (hux : U^2*x^2*4 ≤ 5*a^4) :
    (a^4*x ≤ W^2*(x*h)^2*2^4 ∨ x^3 ≤ a^4*2^5) ∧
    (x^2 ≤ a^3*2^2 ∨ b*x ≤ W*(x*h)*2^5) := by
  have ha' : 0 < a := by omega
  have hR0 : 0 < R := hR.symm ▸ mul_pos hw hh
  have hu₁ : U ∣ a^2+a+1 := ⟨x,by rw [hA,mul_comm]⟩
  have hu₂ : U ∣ a*l+h*j := by
    convert dvd_sub (dvd_mul_of_dvd_right huj h) (dvd_mul_right U U) using 1
    linarith only [hL,hR]
  have hnorm := signed_norm hu₁ hu₂ hne
  have hhj : a*(h*j) ≤ 2*R := by
    linarith only [hR,mul_le_mul_of_nonneg_left haj hh.le]
  have h₁ : a^2*U ≤ 12*R^2 ∨ a^2*U ≤ 3*U^4 := by
    rcases hnorm with h₀|h₀
    · rcases le_total R (U^2) with hl|hl
      · right
        linarith only [h₀,congrArg (fun z => z^2) hL,mul_le_mul_of_nonneg_left hl hR0.le,
          show 0 ≤ R*U^2 by positivity]
      · left
        linarith only [h₀,congrArg (fun z => z^2) hL,mul_le_mul_of_nonneg_left hl (sq_nonneg U),
          show 0 ≤ R*U^2 by positivity,sq_nonneg R]
    · left
      linarith only [h₀,pow_le_pow_left₀ (show 0 ≤ a*(h*j) by positivity) hhj 2]
  constructor
  · rcases h₁ with h₀|h₀
    · left
      rw [hR] at h₀
      linarith only [mul_le_mul_of_nonneg_right h₀ (sq_nonneg x),
        congrArg (fun z => z*a^2*x) hA,show 0 ≤ a^3*x by positivity,
        show 0 ≤ a^2*x by positivity,show 0 ≤ W^2*x^2*h^2 by positivity]
    · right
      have h₂ : a^2 ≤ 3*U^3 := by
        apply le_of_mul_le_mul_right _ hu
        linarith only [h₀]
      have h₃ : U*x ≤ 2*a^2 := by nlinarith only [hA,ha]
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha')
      linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ x^3 by positivity),
        pow_le_pow_left₀ (show 0 ≤ U*x by positivity) h₃ 3,show 0 ≤ a^6 by positivity]
  · by_cases hsmall : a ≤ 3*U^2
    · left
      apply le_of_mul_le_mul_left _ ha'
      linarith only [mul_le_mul_of_nonneg_right hsmall (sq_nonneg x),hux,show 0 ≤ a^4 by positivity]
    right
    have hwa : a ≤ R := by
      linarith only [hw',hR,mul_le_mul_of_nonneg_left (show 1 ≤ h by omega) hw.le,hw]
    have hl : 0 < l := by
      apply pos_of_mul_pos_right _ ha'.le
      omega
    have h₀ : W ∣ l*z+U^2*j := by
      refine ⟨h*j-l,?_⟩
      linarith only [congrArg (fun x => x*l) hzj,congrArg (fun x => x*j) hL,
        congrArg (fun x => x*j) hR]
    have hh₀ := Int.le_of_dvd (show 0 < l*z+U^2*j by positivity) h₀
    have hzc : l*z*b ≤ 7*W*R := by
      linarith only [mul_le_mul_of_nonneg_left hzb hl.le,
        congrArg (fun x => x*W) hL,show 0 ≤ W*U^2 by positivity]
    have hjc : 3*U^2*j ≤ 2*W := by
      linarith only [haj,mul_le_mul_of_nonneg_right (le_of_not_ge hsmall) hj.le]
    have hbc : b ≤ 32*R := by
      apply le_of_mul_le_mul_left _ hw
      linarith only [mul_le_mul_of_nonneg_right hh₀ hb.le,
        mul_le_mul_of_nonneg_right hjc hb.le,hzc,show 0 < W*R by positivity]
    rw [hR] at hbc
    linarith only [mul_le_mul_of_nonneg_right hbc hx.le]


set_option maxHeartbeats 1200000 in
lemma Gap.high (d : Gap a b m V v H P M J n W x U j q f z G K)
    (hne : W*x*H ≠ x^2) (hxH : x ≤ H) : b^8 ≤ a^2*W^7*m^5*2^52 := by
  obtain ⟨ha,hb,hw,hx,hu,hw',hv',hx',hl,hr,hx₂,_,_⟩ := d.toFrame.basic
  obtain ⟨hbb,hz,hux⟩ := d.sizes
  have hq : 2 ≤ q := by have := d.hq;omega
  have hd := qcmp hq d.hxq d.hhq hxH
  obtain ⟨h,hh⟩ := hd
  have hh0 := d.hh
  have hh' : 0 < h := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at hh;omega)
  have hp' : P ≤ x := by
    apply Nat.le_of_mul_le_mul_right _ hh0
    linarith only [d.hy,Nat.mul_le_mul_right x (d.hwx.le.trans hxH)]
  obtain ⟨dc,ho,dr⟩ := d.toFrame.midLeft (hp'.trans hxH) hp'
  obtain ⟨vs,_,_,hq₂,_⟩ := d.toFrame.quot hx ⟨h,hh⟩ (dvd_refl _)
  obtain ⟨R,hR,_,_,l,hn,_,hL⟩ := d.toFrame.lift hne
  have hR' : R=W*h := by
    apply Nat.eq_of_mul_eq_mul_right hx
    rw [hh] at hR
    linarith only [hR]
  have hnorm :
      (a^4*x ≤ W^2*H^2*2^4 ∨ x^3 ≤ a^4*2^5) ∧
      (x^2 ≤ a^3*2^2 ∨ b*x ≤ W*H*2^5) := by
    have ha₀ := d.ha
    have hj : 0 < j := by have := d.hj;omega
    have hA := d.hA
    have huj := d.hu
    have haj := d.haj
    have hzj := d.hzf
    have hzb := d.hzb
    rw [hh]
    zify at ha₀ hb hx hu hw hj hz hh' hw' hA hR' huj haj hzj hzb hux ⊢
    exact high_norm ha₀ hb hx hu hw hj hz hh' hw' hA hR' hL hn huj haj hzj hzb hux
  refine PairBudget.v_high ha hb hw hx d.hm (by have := d.hv;omega) hh0 hw' hv' hxH hx'
    hl hr hx₂ hbb ho vs d.ht dc hnorm.1 hnorm.2 ?_ d.ures ?_
  · exact dr.imp_right (fun h => h.imp_right (fun h => h.imp_right (fun h =>
      h.imp_right And.left)))
  · exact hq₂.imp_right (fun h => by linarith only [h,Nat.zero_le (V^2)])

end VReturn

namespace VReturn

structure Ribbon (a b W x H U G j z g R l e p : ℤ) : Prop where
  ha : 10 ≤ a
  hb : 0 < b
  hw : 0 < W
  hx : 0 < x
  hh : 0 < H
  hu : 0 < U
  hG : 0 < G
  hj : 0 < j
  hz : 0 < z
  hg : 0 < g
  hR : 0 < R
  he : 0 < e
  hl : l ≠ 0
  hlo : 2 ∣ l
  hpo : ¬ 2 ∣ p
  heo : ¬ 2 ∣ e
  ha2 : a*5 ≤ 2*W
  hA : a^2+a+1=x*U
  hGH : x=H*g
  hWR : W=R*g
  haj : a*j ≤ 2*W
  hzb : z*b ≤ 7*W*a
  hGb : G*b^2 ≤ 169*W*a^2
  hux : U^2*x^2*4 ≤ 5*a^4
  hal : a*l=R-U^2
  he1 : e=j-g*l
  he2 : a*e=z+g*U^2
  hp : p*U=G+2*g*l
  huj : U ∣ W+j
  hg₁ : g ∣ x
  hrx : R ∣ x
  hrel : W ≤ H → g ∣ p*U+(2*a+1)*j

variable {a b W x H U G j z g R l e p : ℤ}

lemma Ribbon.sizes (d : Ribbon a b W x H U G j z g R l e p) :
    (a*x ≤ W*H ∨ x^2 ≤ a^3*2^2) ∧
    (b ≤ W*2^4 ∨ x*H ≤ a^3*4) ∧
    (a^4 ≤ W^2*x*2^6 ∨ x*H^2 ≤ a^4*2^6) ∧
    (|l| *a*x ≤ W*H ∨ 4* |l| *x^2 ≤ 5*a^3) ∧
    (e*b ≤ 11*W ∨ e*x*H ≤ 4*a^3) := by
  have h₀ := d.ha
  have ha : 0 < a := by omega
  have hx := d.hx
  have hb := d.hb
  have hw := d.hw
  have hh := d.hh
  have hg := d.hg
  have hR := d.hR
  have he := d.he
  have he₁ : 1 ≤ e := by omega
  have hl₁ : 1 ≤ |l| := by have := abs_pos.mpr d.hl;omega
  have hal : a* |l| ≤ R ∨ a* |l| ≤ U^2 := by
    rw [← abs_of_pos ha,← abs_mul,d.hal]
    rcases le_total R (U^2) with h|h
    · right;rw [abs_of_nonpos (sub_nonpos.mpr h)];linarith only [hR]
    · left;rw [abs_of_nonneg (sub_nonneg.mpr h)];linarith only [sq_nonneg U]
  have hr : R*x=W*H := by rw [d.hGH,d.hWR];ring
  have hU : U^2*x^2*4 ≤ 5*a^4 := d.hux
  refine ⟨?_,?_,?_,?_,?_⟩
  · rcases hal with h|h
    · left
      linarith only [hr,mul_le_mul_of_nonneg_right h hx.le,
        mul_le_mul_of_nonneg_left hl₁ (show 0 ≤ a*x by positivity)]
    · right
      apply le_of_mul_le_mul_left _ ha
      linarith only [hU,mul_le_mul_of_nonneg_right h (sq_nonneg x),
        mul_le_mul_of_nonneg_left hl₁ (show 0 ≤ a*x^2 by positivity),show 0 ≤ a^4 by positivity]
  · by_cases h : 16*z ≤ 7*a
    · right
      have h1 : 9*a ≤ 16*g*U^2 := by
        linarith only [h,d.he2,mul_le_mul_of_nonneg_left he₁ ha.le]
      apply le_of_mul_le_mul_left _ (show 0 < a*x by positivity)
      linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ x^2*H by positivity),
        congrArg (fun t => t*U^2*x^2) d.hGH,mul_le_mul_of_nonneg_right hU hx.le,
        show 0 ≤ a^4*x by positivity]
    · left
      apply le_of_mul_le_mul_left _ (show 0 < 7*a by positivity)
      linarith only [d.hzb,mul_lt_mul_of_pos_right (lt_of_not_ge h) hb]
  · have hua : U ∣ a^2+a+1 := ⟨x,by rw [d.hA,mul_comm]⟩
    have huu : U ∣ a*(g*l)+j := by
      convert dvd_sub d.huj (dvd_mul_right U (g*U)) using 1
      linarith only [d.hWR,congrArg (fun t => g*t) d.hal]
    have hn := signed_norm hua huu (mul_ne_zero hg.ne' d.hl)
    have hle : a^2*U ≤ 12*W^2 ∨ a^2*U ≤ 3*g^2*U^4 := by
      rcases hn with h|h
      · have h1 : a*(g*l)=W-g*U^2 := by
          linarith only [d.hWR,congrArg (fun t => g*t) d.hal]
        rw [h1] at h
        rcases le_total W (g*U^2) with h2|h2
        · right;linarith only [h,mul_le_mul_of_nonneg_left h2 hw.le,
            show 0 ≤ W*g*U^2 by positivity]
        · left;linarith only [h,mul_le_mul_of_nonneg_left h2 (show 0 ≤ g*U^2 by positivity),
            show 0 ≤ W*g*U^2 by positivity,sq_nonneg W]
      · left;linarith only [h,pow_le_pow_left₀ (show 0 ≤ a*j by have := d.hj;positivity) d.haj 2]
    rcases hle with h|h
    · left
      linarith only [mul_le_mul_of_nonneg_right h hx.le,congrArg (fun t => t*a^2) d.hA,
        show 0 ≤ a^3 by positivity,sq_nonneg a,show 0 ≤ W^2*x by positivity]
    · right
      have hu := d.hu
      have h1 : a^2 ≤ 3*g^2*U^3 := by
        apply le_of_mul_le_mul_right _ hu
        linarith only [h]
      have h2 : U*x ≤ 2*a^2 := by nlinarith only [d.hA,d.ha]
      apply le_of_mul_le_mul_left _ (show 0 < a^2*x^2 by positivity)
      linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ x^3*H^2 by positivity),
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (show 0 ≤ U*x by positivity) h2 3) (sq_nonneg x),
        congrArg (fun t => t^2*U^3*x^3) d.hGH,show 0 ≤ a^6*x^2 by positivity]
  · rcases hal with h|h
    · left;linarith only [hr,mul_le_mul_of_nonneg_right h hx.le]
    · right
      apply le_of_mul_le_mul_left _ ha
      linarith only [hU,mul_le_mul_of_nonneg_right h (sq_nonneg x)]
  · by_cases h : a*e ≤ 3*g*U^2
    · right
      apply le_of_mul_le_mul_left _ (show 0 < a*x by positivity)
      linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ x^2*H by positivity),
        congrArg (fun t => t*U^2*x^2) d.hGH,mul_le_mul_of_nonneg_right hU hx.le,
        show 0 ≤ a^4*x by positivity]
    · left
      apply le_of_mul_le_mul_left _ ha
      have h1 : 2*a*e ≤ 3*z := by linarith only [h,d.he2]
      linarith only [mul_le_mul_of_nonneg_right h1 hb.le,d.hzb,show 0 ≤ W*a by positivity]

lemma Ribbon.narrow (d : Ribbon a b W x H U G j z g R l e p) :
    b ≤ W*2^7 ∨ x*H ≤ a^3*2 := by
  have ha : 0 < a := by have := d.ha;omega
  have hh := d.hh
  have hb := d.hb
  have hx := d.hx
  have he₁ : 1 ≤ e := by have := d.he;omega
  by_cases h : 128*z ≤ 7*a
  · right
    have h1 : 121*a ≤ 128*g*U^2 := by
      linarith only [h,d.he2,mul_le_mul_of_nonneg_left he₁ ha.le]
    apply le_of_mul_le_mul_left _ (show 0 < a*x by positivity)
    linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ x^2*H by positivity),
      congrArg (fun t => t*U^2*x^2) d.hGH,mul_le_mul_of_nonneg_right d.hux hx.le,
      show 0 ≤ a^4*x by positivity]
  · left
    apply le_of_mul_le_mul_left _ (show 0 < 7*a by positivity)
    linarith only [d.hzb,mul_lt_mul_of_pos_right (lt_of_not_ge h) hb]

lemma Ribbon.pos (d : Ribbon a b W x H U G j z g R l e p) (h : W ≤ H) :
    1 ≤ p ∧ (p*b^2 ≤ 507*W*x ∨ p*a^3 ≤ 6*W*x) := by
  have hu := d.hu
  have hG := d.hG
  have hx := d.hx
  have hh := d.hh
  have ha : 0 < a := by have := d.ha;omega
  have h₁ : 2*g*U ≤ a := by
    apply le_of_mul_le_mul_left _ hh
    have hw := d.ha2
    have h₇ : 4*(a^2+a+1) ≤ 5*a^2 := by nlinarith only [d.ha]
    linarith only [h₇,d.hA,congrArg (fun t => t*U) d.hGH,
      mul_le_mul_of_nonneg_right hw ha.le,mul_le_mul_of_nonneg_right h ha.le]
  have hp₁ : 1 ≤ p := by
    have hp₂ : -U < p*U := by
      apply lt_of_mul_lt_mul_left _ ha.le
      linarith only [congrArg (fun t => t*a) d.hp,congrArg (fun t => t*g) d.hal,
        mul_le_mul_of_nonneg_right h₁ hu.le,show 0 < a*G by positivity,
        show 0 < R*g by have := d.hg;have := d.hR;positivity]
    have hp₃ : -1 < p := lt_of_mul_lt_mul_right (by simpa using hp₂ : -1*U < p*U) hu.le
    have := d.hpo
    omega
  refine ⟨hp₁,?_⟩
  have hu₁ : a^2 ≤ x*U := by linarith only [d.hA,ha]
  have hp₂ : p*U ≤ 3*G ∨ p*U ≤ 3*j := by
    by_contra! h
    linarith only [d.hp,d.he1,d.he,h.1,h.2]
  rcases hp₂ with h'|h'
  · left
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
    linarith only [mul_le_mul_of_nonneg_right h' (show 0 ≤ x*b^2 by positivity),
      mul_le_mul_of_nonneg_right d.hGb hx.le,
      mul_le_mul_of_nonneg_right hu₁ (show 0 ≤ p*b^2 by positivity)]
  · right
    linarith only [mul_le_mul_of_nonneg_right h' (show 0 ≤ x*a by positivity),
      mul_le_mul_of_nonneg_right d.haj hx.le,
      mul_le_mul_of_nonneg_right hu₁ (show 0 ≤ p*a by positivity)]

lemma Ribbon.rel (d : Ribbon a b W x H U G j z g R l e p)
    (h : W ≤ H) {N y : ℤ} (hN : N ∣ g) (hy : y=e ∨ y=j) :
    N ∣ p*U+(2*a+1)*y := by
  have h₀ := hN.trans (d.hrel h)
  rcases hy with rfl|rfl
  · convert dvd_sub h₀ (dvd_mul_of_dvd_left hN ((2*a+1)*l)) using 1
    rw [d.he1];ring
  · exact h₀

lemma Ribbon.square (d : Ribbon a b W x H U G j z g R l e p)
    (h : W ≤ H) {N y : ℤ} (hN : N ∣ g) (hy : y=e ∨ y=j) :
    N ∣ p^2*U^2+3*y^2 := by
  have hd : N ∣ a^2+a+1 := by
    rw [d.hA];exact dvd_mul_of_dvd_left (hN.trans d.hg₁) _
  convert dvd_add (dvd_mul_of_dvd_left (d.rel h hN hy) (p*U-(2*a+1)*y))
    (dvd_mul_of_dvd_left hd (4*y^2)) using 1
  ring

lemma Ribbon.residue (d : Ribbon a b W x H U G j z g R l e p) :
    R ∣ U^4-l*U^2+l^2 := by
  have hA : R ∣ a^2+a+1 := by rw [d.hA];exact dvd_mul_of_dvd_left d.hrx _
  have hl : R ∣ a*l+U^2 := by rw [d.hal,sub_add_cancel]
  convert dvd_sub (dvd_mul_of_dvd_left hA (l^2))
    (dvd_mul_of_dvd_left hl (a*l+l-U^2)) using 1
  ring

lemma Ribbon.fourth (d : Ribbon a b W x H U G j z g R l e p)
    (h : W ≤ H) {y : ℤ} (hy : y=e ∨ y=j) (hR : g ∣ R) :
    g ≤ 13*y^4 ∨ g ≤ 13*l^2*p^4 := by
  have hd := d.square h (dvd_refl g) hy
  have h₁ : g ∣ 9*y^4+3*l*p^2*y^2+l^2*p^4 := by
    convert dvd_add (dvd_mul_of_dvd_left (hR.trans d.residue) (p^4))
      (dvd_mul_of_dvd_left hd (3*y^2-p^2*U^2+l*p^2)) using 1
    ring
  have hy0 : 0 < y := hy.elim (fun h => h.symm ▸ d.he) (fun h => h.symm ▸ d.hj)
  have h₂ : 0 < 9*y^4+3*l*p^2*y^2+l^2*p^4 := by
    linarith only [sq_nonneg (2*l*p^2+3*y^2),show 0 < y^4 by positivity]
  by_contra! h'
  linarith only [Int.le_of_dvd h₂ h₁,h'.1,h'.2,sq_nonneg (l*p^2-y^2)]

lemma Ribbon.joint (d : Ribbon a b W x H U G j z g R l e p) (h : W ≤ H) :
    b^2 ≤ W*x*2^9 ∨ a^3 ≤ W*x*2^3 := by
  obtain ⟨h₀,h₁⟩ := d.pos h
  have hw := d.hw
  have hx := d.hx
  have ha : 0 < a := by have := d.ha;omega
  rcases h₁ with h₁|h₁
  · left
    linarith only [h₁,mul_le_mul_of_nonneg_right h₀ (sq_nonneg b),show 0 ≤ W*x by positivity]
  · right
    linarith only [h₁,mul_le_mul_of_nonneg_right h₀ (show 0 ≤ a^3 by positivity),
      show 0 ≤ W*x by positivity]

lemma norm_cost {x H g l p B C D E : ℤ}
    (hh : 0 < H) (hx : x=H*g) (hg : g ≤ 13*l^2*p^4)
    (hb : 0 ≤ B) (hd : 0 ≤ D) (hp : 0 ≤ p)
    (h₁ : |l| * B ≤ C) (h₂ : p*D ≤ E) :
    x*B^2*D^4 ≤ 13*H*C^2*E^4 := by
  have hl := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hb) h₁ 2
  have hq := pow_le_pow_left₀ (mul_nonneg hp hd) h₂ 4
  rw [mul_pow,sq_abs] at hl
  rw [hx]
  linarith only [mul_le_mul_of_nonneg_right hg (show 0 ≤ H*B^2*D^4 by positivity),
    mul_le_mul_of_nonneg_left (mul_le_mul hl hq (by positivity) (sq_nonneg _)) hh.le]

set_option maxHeartbeats 1500000 in
lemma Ribbon.joint2 (d : Ribbon a b W x H U G j z g R l e p) (h : W ≤ H)
    {y : ℤ} (hy : y=e ∨ y=j) (hR : g ∣ R) :
    a^2*b^8 ≤ W^6*x*H^3*2^42 ∨ a^14 ≤ W^6*x*H^3*2^15 ∨
    b^8*x ≤ a^6*W^4*H*2^42 ∨ a^6*x ≤ W^4*H*2^15 ∨ g ≤ 13*y^4 := by
  obtain ⟨hp,hp'⟩ := d.pos h
  obtain ⟨_,_,_,hl,_⟩ := d.sizes
  have ha : 0 < a := by have := d.ha;omega
  have hw := d.hw
  have hx := d.hx
  have hh := d.hh
  rcases d.fourth h hy hR with h₀|h₀
  · exact .inr (.inr (.inr (.inr h₀)))
  have h₁ : 0 ≤ p := by omega
  rcases hl with h₂|h₂
  · rw [mul_assoc] at h₂
    rcases hp' with h₃|h₃
    · left
      apply le_of_mul_le_mul_right _ (show 0 < x^3 by positivity)
      linarith only [norm_cost hh d.hGH h₀ (by positivity) (by positivity) h₁ h₂ h₃,
        show 0 ≤ W^6*H^3*x^4 by positivity]
    · right;left
      apply le_of_mul_le_mul_right _ (show 0 < x^3 by positivity)
      linarith only [norm_cost hh d.hGH h₀ (by positivity) (by positivity) h₁ h₂ h₃,
        show 0 ≤ W^6*H^3*x^4 by positivity]
  · rw [mul_comm 4,mul_assoc] at h₂
    rcases hp' with h₃|h₃
    · right;right;left
      apply le_of_mul_le_mul_right _ (show 0 < x^4 by positivity)
      linarith only [norm_cost hh d.hGH h₀ (by positivity) (by positivity) h₁ h₂ h₃,
        show 0 ≤ a^6*W^4*H*x^4 by positivity]
    · right;right;right;left
      apply le_of_mul_le_mul_right _ (show 0 < a^6*x^4 by positivity)
      linarith only [norm_cost hh d.hGH h₀ (by positivity) (by positivity) h₁ h₂ h₃,
        show 0 ≤ a^6*W^4*H*x^4 by positivity]

lemma Ribbon.eBound (d : Ribbon a b W x H U G j z g R l e p) (h : g ≤ 13*e^4) :
    b^4*x ≤ W^4*H*2^18 ∨ x^5*H^3 ≤ a^12*2^18 := by
  have he := d.he
  have hb := d.hb
  have hx := d.hx
  have hh := d.hh
  have hw := d.hw
  have hg := d.hGH
  rcases d.sizes.2.2.2.2 with h₁|h₁
  · left
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ b^4*H by positivity),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (show 0 ≤ e*b by positivity) h₁ 4) hh.le,
      congrArg (fun z => z*b^4) hg,show 0 ≤ W^4*H by positivity]
  · right
    apply le_of_mul_le_mul_right _ hh
    have ha : 0 < a := by have := d.ha;omega
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ x^4*H^5 by positivity),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (show 0 ≤ e*x*H by positivity) h₁ 4) hh.le,
      congrArg (fun z => z*x^4*H^4) hg,show 0 ≤ a^12*H by positivity]

end VReturn

namespace VReturn

variable {a b m V v H P M J n W x U j q f z G K : ℕ}

set_option maxHeartbeats 1800000 in
lemma Gap.ribbon (d : Gap a b m V v H P M J n W x U j q f z G K)
    (hne : W*x*H ≠ x^2) (hxH : H < x) :
    ∃ g R : ℕ, x=H*g ∧ W=R*g ∧ (∃ i : ℕ, g=q^i) ∧
      (∃ i : ℕ, R=q^i) ∧ ∃ l e p : ℤ,
      Ribbon a b W x H U G j z g R l e p ∧ ¬ (q:ℤ) ∣ e := by
  obtain ⟨_,hb,hw,hx,hu,_,_,_,_,_,hx₂,_,_⟩ := d.toFrame.basic
  obtain ⟨_,hz,hux⟩ := d.sizes
  have hq : 2 ≤ q := by have := d.hq;omega
  have hxh := qcmp hq d.hhq d.hxq hxH.le
  obtain ⟨g,hg⟩ := hxh
  have hg₀ : 0 < g := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hg;omega)
  have hg₁ : 1 < g := by
    by_contra! h
    linarith only [hxH,hg,Nat.mul_le_mul_left H h]
  have hgq := qquot hq d.hhq d.hxq hg
  have hqg : q ∣ g := by
    obtain ⟨i,hi⟩ := hgq
    have hi₀ : i ≠ 0 := by intro h;rw [h,pow_zero] at hi;omega
    rw [hi]
    exact dvd_pow_self _ hi₀
  obtain ⟨R,hR,hr,hRq,l,hl,hlo,hal⟩ := d.toFrame.lift hne
  have hh := d.hh
  have hwr : W=R*g := by
    apply Nat.eq_of_mul_eq_mul_right hh
    rw [hg] at hR
    linarith only [hR]
  have hrx : R ∣ x := qcmp hq hRq d.hxq
    (le_trans (by rw [hwr];exact Nat.le_mul_of_pos_right _ hg₀) d.hwx.le)
  have hfg : W ≤ H → g ∣ f ∧ g ∣ W := by
    intro h
    have h₁ := qquot hq d.hwq d.hxq d.hf
    have h₂ : g ≤ f := by
      apply Nat.le_of_mul_le_mul_left _ hw
      linarith only [hg,d.hf,Nat.mul_le_mul_right g h]
    exact ⟨qcmp hq hgq h₁ h₂,⟨R,by rw [hwr,mul_comm]⟩⟩
  refine ⟨g,R,hg,hwr,hgq,hRq,?_⟩
  obtain ⟨l₀,hl₀⟩ := hlo
  obtain ⟨j₀,hj₀⟩ := d.hjo
  obtain ⟨G₀,hG₀⟩ := d.hGO
  have hG := d.hG₀
  have hj : 0 < j := by have := d.hj;omega
  have ha := d.ha
  have hG' := d.hG'
  have hA := d.hA
  have hzf := d.hzf
  have hzb := d.hzb
  have hGb := d.hGb
  have hGU := d.hGU
  have huj := d.hu
  have hjq := d.hjq
  have haj := d.haj
  have h5 : a*5 ≤ 2*W := (Nat.mul_le_mul_left _ d.hj).trans haj
  have hgx : g ∣ x := ⟨H,by rw [hg,mul_comm]⟩
  zify at hb hw hx hu hz hux hg₀ hg hqg hr hh hwr hrx hj₀ hG₀ hG hj ha hG' hA hzf
  zify at hzb hGb hGU huj hjq haj h5 hgx
  let e := (j:ℤ)-g*l
  have he : (a:ℤ)*e=z+(g:ℤ)*U^2 := by
    unfold e
    linarith only [hzf,hwr,congrArg (fun t => t*(g:ℤ)) hal]
  have hgp : (U:ℤ) ∣ (a:ℤ)*((g:ℤ)*l)+j := by
    convert dvd_sub huj (dvd_mul_right (U:ℤ) ((g:ℤ)*U)) using 1
    linarith only [hwr,congrArg (fun t => t*(g:ℤ)) hal]
  have hgp' : (U:ℤ) ∣ (g:ℤ)*l-((a:ℤ)+1)*j := by
    have h₁ : (U:ℤ) ∣ (a:ℤ)^2+a+1 := ⟨x,by rw [hA,mul_comm]⟩
    convert dvd_sub (dvd_mul_of_dvd_left h₁ ((g:ℤ)*l))
      (dvd_mul_of_dvd_right hgp ((a:ℤ)+1)) using 1
    ring
  have hp : (U:ℤ) ∣ (G:ℤ)+2*g*l := by
    convert dvd_add hGU (dvd_mul_of_dvd_right hgp' 2) using 1
    ring
  obtain ⟨p,hp⟩ := hp
  refine ⟨l,e,p,⟨ha,hb,hw,hx,hh,hu,hG,hj,hz,hg₀,by omega,?_,hl,?_,?_,?_,h5,hA,hg,hwr,
    haj,hzb,hGb,hux,hal,rfl,he,by rw [hp,mul_comm],huj,hgx,hrx,?_⟩,?_⟩
  · apply pos_of_mul_pos_right _ (show 0 ≤ (a:ℤ) by omega)
    rw [he]
    positivity
  · exact ⟨l₀,by omega⟩
  · intro h
    have h₂ := dvd_mul_of_dvd_right h (U:ℤ)
    rw [← hp] at h₂
    have h₃ := dvd_mul_right (2:ℤ) ((g:ℤ)*l)
    rw [← mul_assoc] at h₃
    omega
  · intro h
    have h₁ : (2:ℤ) ∣ (g:ℤ)*l := ⟨(g:ℤ)*l₀,by rw [hl₀];ring⟩
    unfold e at h
    omega
  · intro h
    have h' : W ≤ H := by exact_mod_cast h
    obtain ⟨h₁,h₂⟩ := hfg h'
    zify at h₁ h₂
    convert dvd_add (dvd_add (dvd_mul_of_dvd_left h₁ ((U:ℤ)*(j:ℤ)^2)) h₂)
      (dvd_mul_right (g:ℤ) (2*l)) using 1
    linarith only [hG',hp,mul_comm (U:ℤ) p]
  · intro h
    apply hjq
    convert dvd_add h (dvd_mul_of_dvd_left hqg l) using 1
    unfold e
    ring

set_option maxHeartbeats 1200000 in
lemma Gap.mid (d : Gap a b m V v H P M J n W x U j q f z G K)
    (hne : W*x*H ≠ x^2) (hxH : H < x) (hph : P ≤ H) :
    b^8 ≤ a^2*W^7*m^5*2^52 := by
  obtain ⟨ha,hb,hw,hx,_,hw₂,hv₂,_,hl,_,hx₂,_,_⟩ := d.toFrame.basic
  have hh := d.hh
  have hq : 2 ≤ q := by have := d.hq;omega
  have h4 : H*2^2 ≤ x := (Nat.mul_le_mul_left H (show 2^2 ≤ q by have := d.hq;omega)).trans
    (qgap hq d.hhq d.hxq hxH)
  have h₁ : W*x ≤ H^2 := by linarith only [d.hy,Nat.mul_le_mul_right H hph]
  have hwh : W ≤ H := by
    apply Nat.le_of_mul_le_mul_right _ hx
    linarith only [h₁,Nat.mul_le_mul_left H hxH.le]
  obtain ⟨dc,_,dr⟩ := d.toFrame.midLeft hph (hph.trans hxH.le)
  obtain ⟨g,R,hg,hR,hgq,hRq,l,e,p,r,_⟩ := d.ribbon hne hxH
  have hgr : g ∣ R := by
    apply qcmp hq hgq hRq
    apply Nat.le_of_mul_le_mul_right _ hx
    have h₂ : x^2 ≤ W*H^2 := by
      apply Nat.le_of_mul_le_mul_left _ hw
      linarith only [Nat.mul_le_mul_left x h₁,Nat.mul_le_mul_right (H^2) hx₂]
    apply Nat.le_of_mul_le_mul_left _ hh
    rw [hg,hR] at h₂
    rw [hg]
    linarith only [h₂]
  have h' : (W:ℤ) ≤ H := by exact_mod_cast hwh
  obtain ⟨_,hr,hs,_,_⟩ := r.sizes
  refine PairBudget.v_mid ha hb hw hx d.hm (by have := d.hv;omega) hh hw₂ hv₂ hl hx₂
    d.sizes.1 h4 h₁ dc ?_ ?_ ?_ ?_ ?_ ?_ d.tail
  · exact_mod_cast hs
  · zify
    exact hr.imp_right (fun h => by
      have hp : 0 ≤ (a:ℤ)^3 := by positivity
      linarith only [h,hp])
  · exact dr.imp_right (fun h => h.imp_right (fun h => h.imp_right (fun h => h.imp_right And.left)))
  · exact dr.imp_right (fun h => h.imp_right (fun h => h.imp_right (fun h => h.imp_right And.right)))
  · zify
    rcases r.joint h' with h|h
    · exact .inl h
    · right;left;linarith only [h,show 0 ≤ (W:ℤ)*x by positivity]
  · zify at hgr ⊢
    have hh' := r.hh
    have hx' := r.hx
    have hw' := r.hw
    rcases r.joint2 h' (Or.inl rfl) hgr with h|h|h|h|h
    · exact .inr (.inr (.inl h))
    · right;right;right;right;left
      linarith only [h,show 0 ≤ (W:ℤ)^6*x*H^3 by positivity]
    · exact .inr (.inr (.inr (.inl h)))
    · have ha₀ : 0 < (a:ℤ) := by exact_mod_cast ha
      rcases le_total ((W:ℤ)*x*H) (2*(a:ℤ)^4) with h₀|h₀
      · right;right;right;right;right
        apply le_of_mul_le_mul_left _ (show 0 < (a:ℤ)^6*H by positivity)
        linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (x:ℤ)^4*H^4 by positivity),
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (show 0 ≤ (W:ℤ)*x*H by positivity) h₀ 4) hh'.le,
          show 0 ≤ (a:ℤ)^16*H by positivity]
      · right;right;right;right;left
        apply le_of_mul_le_mul_right _ hx'
        linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (a:ℤ)^8 by positivity),
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (show 0 ≤ 2*(a:ℤ)^4 by positivity) h₀ 2)
              (show 0 ≤ (W:ℤ)^4*H by positivity),
          show 0 ≤ (W:ℤ)^6*x^2*H^3 by positivity]
    · rcases r.eBound h with h|h
      · exact .inl h
      · exact .inr (.inl h)

end VReturn

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace ELong

structure SIn (b m V q H P J K M n E : ℕ) : Prop where
  pq : q.Prime
  hq : 7 ≤ q
  hb : 5 ≤ b
  ob : Odd b
  om : Odd m
  hm : 0 < m
  hmb : m < b
  ev : Even V
  hv : 6 ≤ V
  nv : ¬q ∣ V
  hH : 0 < H
  hP : 0 < P
  powH : ∃ i : ℕ, H=q^i
  powP : ∃ i : ℕ, P=q^i
  hz : P*H^2=1+b^2*V
  hE : V*E=P*H+K
  hM : M+1 = V*(1+m)
  hK : K*H=b*V+M
  hJ : J*H=M^2+V
  hJ0 : 0 < J
  hn : 0 < n
  hnH : n*H+J=2*K*M
  hK2 : K^2 = P*V+n
  hd : J^2+4*V*n+n^2*H^2+4*P*V^2=H*(2*J*n+4*P*V*J)

variable {b m V q H P J K M n E : ℕ}

namespace SIn

variable (dta : SIn b m V q H P J K M n E)

lemma cmp_pow {X Y : ℕ} (pq : q.Prime)
    (hx : ∃ i : ℕ, X=q^i) (hy : ∃ i : ℕ, Y=q^i) (hl : X ≤ Y) : X ∣ Y := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact pow_dvd_pow q ((Nat.pow_le_pow_iff_right pq.one_lt).mp hl)

private lemma step_gap {x y U V : ℕ} (h : x ≡ y [MOD V]) (hx : U ∣ x) (hy : U ∣ y)
    (hc : U.Coprime V) (hl : x < y) : x+U*V ≤ y := by
  have hv := (Nat.modEq_iff_dvd' hl.le).mp h
  have hh := hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub hy hx) hv
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) hh
  omega

include dta

lemma msize : V*m ≤ M ∧ M ≤ 2*V*m := by
  have h := dta.hM
  have hv := dta.hv
  have h1 := Nat.le_mul_of_pos_right V dta.hm
  rw [mul_add,mul_one] at h
  constructor <;> linarith only [h,hv,h1]

lemma large_j : 8*V ≤ H*J ∧ J < n*H := by
  have h0 : 2*V ≤ M+1 := by
    rw [dta.hM]
    have hm := dta.hm
    nlinarith
  have hv := dta.hv
  have hm : V ≤ M := by omega
  have h1 := dta.hJ
  constructor
  · nlinarith only [h0,hv,hm,h1]
  have h2 : V < b*V*M := by
    have hm' : 2 ≤ M := by omega
    have hb := dta.hb
    linarith only [hv,Nat.mul_le_mul_right V hb,Nat.mul_le_mul_left (b*V) hm']
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le H)
  linarith only [congrArg (fun z => z*H) dta.hnH,congrArg (fun z => z*M) dta.hK,
    h1,h2]

lemma hcop : V.Coprime H := by
  obtain ⟨i,h⟩ := dta.powH
  rw [h]
  exact (dta.pq.coprime_iff_not_dvd.mpr dta.nv).symm.pow_right _

lemma pm : P*H^2 ≡ 1 [MOD V] := by
  rw [dta.hz]
  simpa only [add_zero] using (dvd_mul_left V (b^2)).modEq_zero_nat.add_left 1

lemma jm : J*H ≡ 1 [MOD V] := by
  have h : M+1 ≡ 0 [MOD V] := by
    rw [dta.hM]
    exact (dvd_mul_right _ _).modEq_zero_nat
  have hh := h.mul_right M
  rw [add_mul,one_mul,zero_mul,← sq] at hh
  have ht := hh.trans h.symm
  rw [add_comm M 1] at ht
  rw [dta.hJ]
  simpa only [add_zero] using (Nat.ModEq.add_right_cancel' M ht).add
    (dvd_refl V).modEq_zero_nat

lemma nm : n*H^2 ≡ 1 [MOD V] := by
  have h1 : n*H^2+J*H+2*V = 2*(b*V*M+J*H) := by
    linarith only [congrArg (fun z => z*H) dta.hnH,congrArg (fun z => z*M) dta.hK,dta.hJ]
  have hm : V ∣ b*V*M := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have h' : V ∣ 2*V := dvd_mul_left _ _
  have h : n*H^2+J*H+2*V ≡ 1+1+0 [MOD V] := by
    rw [h1]
    simpa only [zero_add,add_zero,show (1:ℕ)+1=2 by decide,mul_one] using
      (hm.modEq_zero_nat.add dta.jm).mul_left 2
  exact dta.jm.add_right_cancel (h'.modEq_zero_nat.add_right_cancel h)

lemma dmod : (J^2+4*V*n)*H^2 ≡ 1 [MOD 2*V] := by
  have hv := dta.hv
  have h0 : 0 < J*H := Nat.mul_pos dta.hJ0 dta.hH
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' (show 1 ≤ J*H from h0)).mp dta.jm.symm
  obtain ⟨w,hw⟩ := dta.ev
  have hh : J*H=1+V*u := by omega
  have ht : (J^2+4*V*n)*H^2 = 1+2*V*(u+w*u^2+2*n*H^2) := by
    linarith only [congrArg (fun z => z^2) hh,congrArg (fun z => z*(V*u^2)) hw]
  rw [ht]
  simpa only [add_zero] using (dvd_mul_right (2*V) (u+w*u^2+2*n*H^2)).modEq_zero_nat.add_left 1

lemma drem : ∃ D : ℕ, 0 < D ∧ D+(J^2+4*V*n)=2*H*J*n ∧ D*H^2 ≡ 1 [MOD 2*V] := by
  obtain ⟨h1,h2⟩ := dta.large_j
  have h3 : J^2+4*V*n < 2*H*J*n := by
    linarith only [Nat.mul_lt_mul_of_pos_left h2 dta.hJ0,Nat.mul_le_mul_right n h1,
      Nat.zero_le (V*n)]
  obtain ⟨D,hd⟩ := Nat.exists_eq_add_of_le h3.le
  refine ⟨D,by omega,by omega,?_⟩
  apply dta.dmod.add_right_cancel
  rw [← add_mul,add_comm D,← hd,show 2*H*J*n*H^2=2*(J*H*(n*H^2)) by ring]
  simpa only [mul_one,show (1:ℕ)+1=2 by decide] using (dta.jm.mul dta.nm).mul_left' 2

private lemma pcompare {D : ℕ} (h : D*H^2 ≡ 1 [MOD 2*V]) :
    D ≡ P [MOD V] ∧ D ≠ P := by
  have hv := dta.hv
  refine ⟨Nat.ModEq.cancel_right_of_coprime (dta.hcop.pow_right 2)
    ((h.of_dvd (dvd_mul_left _ _)).trans dta.pm.symm),?_⟩
  intro he
  rw [he,dta.hz] at h
  have he2 : 2*V ∣ b^2*V := by
    have h1 := (Nat.modEq_iff_dvd' (show 1 ≤ 1+b^2*V by omega)).mp h.symm
    simpa using h1
  exact (Nat.not_even_iff_odd.mpr (dta.ob.pow : Odd (b^2)))
    (even_iff_two_dvd.mpr (Nat.dvd_of_mul_dvd_mul_right (by omega : 0<V) he2))

lemma delta_dvd : H ∣ J^2+4*V*n+4*P*V^2 := by
  apply (Nat.dvd_add_left (show H ∣ n^2*H^2 by
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _)).mp
  rw [add_right_comm, dta.hd]
  exact dvd_mul_right _ _

lemma one_delta {D : ℕ} (h : D*H^2 ≡ 1 [MOD 2*V]) (hd : 0 < D)
    (hp : P ∣ D) : P+P*V ≤ D := by
  obtain ⟨hv,hn⟩ := dta.pcompare h
  obtain ⟨i,hi⟩ := dta.powP
  have hc : P.Coprime V := by rw [hi];exact (dta.pq.coprime_iff_not_dvd.mpr dta.nv).pow_left i
  exact step_gap hv.symm (dvd_refl _) hp hc ((Nat.le_of_dvd hd hp).lt_of_ne hn.symm)

lemma low_start (hl : P ≤ H) : ∃ v u : ℕ, 0<v ∧
    J^2+4*V*n=P*(1+v*V) ∧ J^2+4*V*n+4*P*V^2=H*u ∧ Odd u := by
  have hph := cmp_pow dta.pq dta.powP dta.powH hl
  have hD := (Nat.dvd_add_left (show P ∣ 4*P*V^2 from
    dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).mp (hph.trans dta.delta_dvd)
  have h0 := dta.hJ0
  have hp := dta.hP
  have hv := dta.hv
  have h1 := dta.one_delta dta.dmod (by positivity) hD
  have hv' := ((dta.pcompare dta.dmod).1).symm
  have hc : P.Coprime V := (dta.hcop.symm).of_dvd_left hph
  obtain ⟨v,hv1⟩ := hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub hD (dvd_refl P))
    ((Nat.modEq_iff_dvd' (show P ≤ J^2+4*V*n by omega)).mp hv')
  have he : J^2+4*V*n=P*(1+v*V) := by
    have := Nat.sub_add_cancel (by omega : P ≤ J^2+4*V*n)
    linarith only [this,hv1]
  obtain ⟨u,hu⟩ := dta.delta_dvd
  refine ⟨v,u,?_,he,hu,?_⟩
  · by_contra! h
    rw [show v=0 by omega,zero_mul,add_zero,mul_one] at he
    have := Nat.mul_pos hp (show 0<V by omega)
    omega
  have hJ : Odd J := by
    have hm : Odd M := by
      obtain ⟨r,hr⟩ := dta.ev.mul_right (1+m)
      have := dta.hM
      exact ⟨r-1,by omega⟩
    have ho := (hm.pow : Odd (M^2)).add_even dta.ev
    rw [← dta.hJ] at ho
    exact ho.of_dvd_nat (dvd_mul_right _ _)
  have ho := ((hJ.pow : Odd (J^2)).add_even
    (((by decide : Even 4).mul_right V).mul_right n)).add_even
      (((by decide : Even 4).mul_right P).mul_right (V^2))
  exact (hu ▸ ho : Odd (H*u)).of_dvd_nat (dvd_mul_left _ _)

lemma mid_start (hl : H ≤ P) : H ∣ J^2+4*V*n ∧ H ≤ J^2+4*V*n ∧
    V*H ≤ P+J^2+4*V*n := by
  have hh := cmp_pow dta.pq dta.powH dta.powP hl
  have hD := (Nat.dvd_add_left (show H ∣ 4*P*V^2 from
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh _) _)).mp dta.delta_dvd
  have h0 := dta.hJ0
  refine ⟨hD,Nat.le_of_dvd (by positivity) hD,?_⟩
  obtain ⟨hm,hn⟩ := dta.pcompare dta.dmod
  rcases lt_or_gt_of_ne hn with ht|ht
  · linarith only [step_gap hm hD hh dta.hcop.symm ht,Nat.zero_le J,Nat.zero_le (V*n),
      Nat.zero_le (J^2)]
  linarith only [step_gap hm.symm hh hD dta.hcop.symm ht,Nat.zero_le P]

lemma middle_size (hu : P ≤ H^2) : V*P ≤ 2*H*J*n := by
  obtain ⟨D,hd,he,hdm⟩ := dta.drem
  have hp : P ∣ H^2 := by
    obtain ⟨i,hi⟩ := dta.powH
    exact cmp_pow dta.pq dta.powP ⟨i*2,by rw [pow_mul,hi]⟩ hu
  have hpd : P ∣ D := by
    have h : D+4*P*V*(H*J) = n^2*H^2+4*P*V^2 := by linarith only [he,dta.hd]
    have hp4 := dvd_mul_left P 4
    apply (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp4 V) (H*J))).mp
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_of_dvd_left hp4 _)
  linarith only [dta.one_delta hdm hd hpd,he,Nat.zero_le P,Nat.zero_le (J^2),Nat.zero_le (V*n)]

end SIn

end ELong

namespace ELong.SIn

variable {b m V q H P J K M n E : ℕ} (dta : SIn b m V q H P J K M n E)
include dta

lemma gfour (hl : H^2 ≤ P) :
    ∃ g₃ g₄ t : ℕ, H*g₃=J^2+4*V*n ∧ H*g₄=J^3+2*V*g₃ ∧
      H*t+g₃=2*J*n ∧ t*H^4 ≡ 1 [MOD 2*V] ∧ 0<t := by
  have hp := dta.hH
  have hh : H ≤ P := le_trans (by nlinarith) hl
  obtain ⟨g,hg⟩ := (dta.mid_start hh).1
  obtain ⟨D,hd,he,hm⟩ := dta.drem
  have hp2 : H^2 ∣ P := by
    obtain ⟨i,hi⟩ := dta.powH
    exact cmp_pow dta.pq ⟨i*2,by rw [pow_mul,hi]⟩ dta.powP hl
  have hD : H^2 ∣ D := by
    have h : D+4*P*V*M^2=n^2*H^2 := by
      linarith only [he,dta.hd,congrArg (fun z => 4*P*V*z) dta.hJ]
    apply (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right hp2 4) V) (M^2))).mp
    rw [h]
    exact dvd_mul_left _ _
  obtain ⟨t,ht⟩ := hD
  have hgt : H*t+g=2*J*n := by
    apply Nat.eq_of_mul_eq_mul_left hp
    linarith only [ht,hg,he]
  have h4 : H*(J*g)=J^3+2*V*g+H*(2*V*t) := by
    linarith only [congrArg (fun z => J*z) hg,congrArg (fun z => 2*V*z) hgt]
  have h4d : H ∣ J^3+2*V*g := (Nat.dvd_add_left (dvd_mul_right H (2*V*t))).mp
    (h4 ▸ dvd_mul_right H (J*g))
  obtain ⟨g',hg'⟩ := h4d
  refine ⟨g,g',t,hg.symm,hg'.symm,hgt,?_,?_⟩
  · rw [show t*H^4=D*H^2 by rw [ht];ring];exact hm
  · exact Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at ht;omega)

lemma hfast (hl : H^2 ≤ P) : H*V ≤ 2^8*(J*n+J^3) := by
  obtain ⟨g,w,t,hg,hw,ht,hm,ht0⟩ := dta.gfour hl
  have hh := dta.hH
  have hv := dta.hv
  have h1 : M^2 ≡ 1 [MOD 2*V] := by
    obtain ⟨j,hj⟩ := dta.om
    have hd : 2*V ∣ M+1 := ⟨j+1,by rw [dta.hM,hj];ring⟩
    have h := hd.modEq_zero_nat
    have u := h.mul_right M
    rw [add_mul,one_mul,zero_mul,← sq] at u
    have h' := u.trans h.symm
    rw [add_comm M 1] at h'
    exact Nat.ModEq.add_right_cancel' M h'
  have h2 : J*H ≡ 1+V [MOD 2*V] := by rw [dta.hJ];exact h1.add_right _
  have h3 : (J*H)^2 ≡ 1 [MOD 2*V] := by
    have h0 : 2*V ∣ 4*V*n*H^2 := ⟨2*n*H^2,by ring⟩
    apply Nat.ModEq.add_right_cancel h0.modEq_zero_nat
    rw [add_zero, mul_pow,← add_mul]
    exact dta.dmod
  have h4 : w*H^4 ≡ 1+V [MOD 2*V] := by
    have hg' : 2*V ∣ 2*V*g*H^3 := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    rw [show w*H^4=(J*H)^2*(J*H)+2*V*g*H^3 by
      linarith only [congrArg (fun z => z*H^3) hw]]
    simpa only [one_mul,add_zero] using (h3.mul h2).add hg'.modEq_zero_nat
  have he : w ≠ t := by
    intro h
    rw [h] at h4
    have h0 := (Nat.modEq_iff_dvd' (show 1 ≤ 1+V by omega)).mp (hm.symm.trans h4)
    have := Nat.le_of_dvd (by omega : 0 < 1+V-1) h0
    omega
  have hvw : w ≡ t [MOD V] := by
    apply Nat.ModEq.cancel_right_of_coprime (dta.hcop.pow_right 4)
    have h0 : 1+V ≡ 1 [MOD V] := by simp
    exact ((h4.of_dvd (dvd_mul_left _ _)).trans h0).trans (hm.of_dvd (dvd_mul_left _ _)).symm
  have h5 : V ≤ w+t := by
    rcases lt_or_gt_of_ne he with h|h
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp hvw)
      omega
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp hvw.symm)
    omega
  have h6 : V^2 ≤ H*J := by
    have hu : V ≤ M := (Nat.le_mul_of_pos_right V dta.hm).trans dta.msize.1
    linarith only [Nat.pow_le_pow_left hu 2,dta.hJ,Nat.zero_le V]
  have h7 : V*g ≤ J^3+4*J*n := by
    apply Nat.le_of_mul_le_mul_left _ hh
    linarith only [congrArg (fun z => V*z) hg,
      Nat.mul_le_mul_right n h6,Nat.mul_le_mul_right (J^2) dta.large_j.1,
      Nat.zero_le (H*J^3)]
  linarith only [Nat.mul_le_mul_left H h5,hw,ht,h7,Nat.zero_le g,
    Nat.zero_le (J*n),Nat.zero_le (J^3)]

end ELong.SIn

namespace ELong.SIn

variable {b m V q H P J K M n E : ℕ}

private lemma near_bound {x y D : ℕ} (he : (x : ZMod D) = y) (hn : x ≠ y) : D ≤ x+y := by
  have h := (ZMod.natCast_eq_natCast_iff x y D).mp he
  rcases lt_or_gt_of_ne hn with hxy|hxy
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) ((Nat.modEq_iff_dvd' hxy.le).mp h)
    omega
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) ((Nat.modEq_iff_dvd' hxy.le).mp h.symm)
  omega

private lemma min_pow {X Y : ℕ} (pq : q.Prime)
    (hx : ∃ i : ℕ, X=q^i) (hy : ∃ i : ℕ, Y=q^i) :
    min X Y ∣ X ∧ min X Y ∣ Y ∧ ∃ i : ℕ, min X Y=q^i := by
  rcases le_total X Y with h|h
  · rw [min_eq_left h]
    exact ⟨dvd_refl _,cmp_pow pq hx hy h,hx⟩
  rw [min_eq_right h]
  exact ⟨cmp_pow pq hy hx h,dvd_refl _,hy⟩

lemma pow_div {X Y : ℕ} (pq : q.Prime)
    (hx : ∃ i : ℕ, X=q^i) (hy : ∃ i : ℕ, Y=q^i) (hl : Y ≤ X) :
    ∃ i : ℕ, X/Y=q^i := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  refine ⟨i-j,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (pow_pos pq.pos j)
  rw [Nat.div_mul_cancel
    (pow_dvd_pow q ((Nat.pow_le_pow_iff_right pq.one_lt).mp hl)),← pow_add,
    Nat.sub_add_cancel ((Nat.pow_le_pow_iff_right pq.one_lt).mp hl)]

private lemma low_v {R : Type*} [CommRing R] {V v : R}
    (hf : V^2-V+1=0) (hv : 1+v*V+4*V^2=0) : v = -1-3*V := by
  have he : (v+4)*V=3 := by linear_combination hv - 4*hf
  linear_combination (1-V)*he + (v+4)*hf

private lemma low_k {R : Type*} [CommRing R] {V k K J n : R}
    (hf : V^2-V+1=0) (hK : K^2=n) (hJ : J=2*K*(V-1))
    (hk : V*k=K+J) : k^2*V+3*n=3*(n*V) := by
  have h1 : V*k=(2*V-1)*K := by linear_combination hk + hJ
  have h2 : (V*k)^2= -3*n := by
    linear_combination (V*k+(2*V-1)*K)*h1 + 4*K^2*hf - 3*hK
  linear_combination (1-V)*h2 + V*k^2*hf

private lemma low_uv {R : Type*} [CommRing R] {V k K J n u v : R}
    (hf : V^2-V+1=0) (hJ : J=2*K*(V-1)) (hk : V*k=K+J)
    (hu : u=2*J*n) (hv : 1+v*V+4*V^2=0) : (2*v+5)*u=12*k*n := by
  have h1 : (2*V-1)*J= -2*k := by
    linear_combination hJ + 2*(1-V)*hk + 2*k*hf
  rw [hu,low_v hf hv]
  linear_combination -6*n*h1

variable (dta : SIn b m V q H P J K M n E)
include dta

private lemma shape_mod {D : ℕ} (hm : D ∣ m) (hh : D ∣ H) :
    (M : ZMod D)=V-1 ∧ (V : ZMod D)^2-V+1=0 := by
  have h1 := congrArg (Nat.cast : ℕ → ZMod D) dta.hM
  have h2 := congrArg (Nat.cast : ℕ → ZMod D) dta.hJ
  push_cast at h1 h2
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hm] at h1
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hh] at h2
  have h : (M : ZMod D)=V-1 := by linear_combination h1
  rw [h] at h2
  exact ⟨h,by linear_combination -h2⟩

private lemma kj_mod {D k : ℕ} (hm : D ∣ m) (hh : D ∣ H) (hk : K+J=V*k) :
    (J : ZMod D)=2*K*(V-1) ∧ (V : ZMod D)*k=K+J := by
  have h1 := congrArg (Nat.cast : ℕ → ZMod D) dta.hnH
  have h2 := congrArg (Nat.cast : ℕ → ZMod D) hk.symm
  push_cast at h1 h2
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hh,(dta.shape_mod hm hh).1, mul_zero,zero_add] at h1
  exact ⟨h1,h2⟩

private lemma k_even : ∃ k : ℕ, K+J=V*k ∧ Even k := by
  have h1 : (K+J)*H = V*(b+1+M*(1+m)) := by
    linarith only [dta.hK,dta.hJ,congrArg (fun z => z*M) dta.hM]
  obtain ⟨k,hk⟩ := dta.hcop.dvd_of_dvd_mul_right
    (show V ∣ (K+J)*H by rw [h1];exact dvd_mul_right _ _)
  have h2 : k*H=b+1+M*(1+m) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<V from lt_of_lt_of_le (by decide) dta.hv)
    rw [← mul_assoc,← hk,h1]
  have he : Even (k*H) := by
    rw [h2]
    exact (dta.ob.add_odd (by decide : Odd (1:ℕ))).add
      (((by decide : Odd (1:ℕ)).add_odd dta.om).mul_left M)
  have hodd : Odd H := by
    obtain ⟨i,hi⟩ := dta.powH
    rw [hi]
    exact (dta.pq.odd_of_ne_two (by have := dta.hq;omega)).pow
  exact ⟨k,hk,(Nat.even_mul.mp he).resolve_right (Nat.not_even_iff_odd.mpr hodd)⟩

private lemma k_ne {k : ℕ} (he : Even k) :
    k^2*V+3*n ≠ 3*(n*V+P) := by
  have hp : Odd P := by
    obtain ⟨i,hi⟩ := dta.powP
    rw [hi]
    exact (dta.pq.odd_of_ne_two (by have := dta.hq;omega)).pow
  have ht : n+2*V*E*(P*H)+P*V = P+b^2*P*V+V^2*E^2 := by
    have h1 : K+P*H=V*E := by rw [add_comm,← dta.hE]
    linarith only [congrArg (fun z => z^2) h1,dta.hK2,
      congrArg (fun z => z*P) dta.hz,congrArg (fun z => z*(2*P*H)) h1]
  obtain ⟨r,hr⟩ := (dta.ob.pow : Odd (b^2))
  obtain ⟨w,hw⟩ := dta.ev
  have h : n+V*(2*E*(P*H))=P+V*(2*r*P+2*w*E^2) := by
    linarith only [ht,congrArg (fun z => z*(P*V)) hr,congrArg (fun z => z*(V*E^2)) hw]
  have hn : Odd n := by
    have he1 : Odd (n+V*(2*E*(P*H))) := by rw [h];exact hp.add_even (dta.ev.mul_right _)
    exact Nat.not_even_iff_odd.mp (fun hh => Nat.not_even_iff_odd.mpr he1
      (hh.add (dta.ev.mul_right _)))
  intro ha
  have hu : k^2+3*(2*r*P+2*w*E^2) = 3*n+3*(2*E*(P*H)) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<V from lt_of_lt_of_le (by decide) dta.hv)
    linarith only [ha,h]
  obtain ⟨i,hi⟩ := he
  obtain ⟨j,hj⟩ := hn
  have hi2 := congrArg (fun z => z*k) hi
  have ht' : 2*(i*k + 3*(r*P+w*E^2)) = 2*(3*j+3*(E*(P*H))+1)+1 := by
    linarith only [hu,hi2,hj]
  omega

set_option maxHeartbeats 1200000 in
lemma low
    (hl : P ≤ H) {R : ℕ} (powR : ∃ i : ℕ, R=q^i) (hR : R ∣ m) (hRH : R ∣ H) :
    P*V ≤ J^2+4*V*n ∧
    min (H/P) R * P^2 * V^2 ≤ 2^9 * (J^2+V*n)^2 ∧
    min P R * V^2 ≤ 16*((K+J)^2+n*V^2+P*V) ∧
    min P (min (H/P) R) * P*V*H ≤ 2^7 *
      ((J^2+V*n)*(J^2+V*n+P*V^2)+(K+J)*n*P*H) := by
  obtain ⟨v,u,hv,he,hu,ou⟩ := dta.low_start hl
  obtain ⟨k,hk,ek⟩ := dta.k_even
  have hph := cmp_pow dta.pq dta.powP dta.powH hl
  have h1 : 1+v*V+4*V^2=H/P*u := by
    apply Nat.eq_of_mul_eq_mul_left dta.hP
    rw [← mul_assoc P (H/P),Nat.mul_div_cancel' hph]
    linarith only [he,hu]
  let D := min (H/P) R
  let B := min P R
  let N := min P D
  obtain ⟨hd,hd',powD⟩ := min_pow dta.pq (pow_div dta.pq dta.powH dta.powP hl) powR
  obtain ⟨hb,hb',_⟩ := min_pow dta.pq dta.powP powR
  obtain ⟨hn,hn',_⟩ := min_pow dta.pq dta.powP powD
  have hmD : D ∣ m := hd'.trans hR
  have hhD : D ∣ H := hd'.trans hRH
  have hD : D ∣ 1+v*V+4*V^2 := h1.symm ▸ dvd_mul_of_dvd_left hd u
  have hv' : D ≤ 19*v^2 := by
    have hx := (ZMod.natCast_eq_zero_iff _ _).mpr hD
    push_cast at hx
    have hf := (dta.shape_mod hmD hhD).2
    have h2 : D ∣ v^2+5*v+13 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [low_v hf hx]
      linear_combination 9*hf
    exact (Nat.le_of_dvd (by positivity) h2).trans (by nlinarith)
  have hk' : B*V ≤ k^2*V+3*n+3*(n*V+P) := by
    apply near_bound _ (dta.k_ne ek)
    have hcv : B.Coprime V := dta.hcop.symm.of_dvd_left (hb'.trans hRH)
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    apply (Nat.modEq_and_modEq_iff_modEq_mul hcv).mp
    have heV : n ≡ P [MOD V] := Nat.ModEq.cancel_right_of_coprime
      (dta.hcop.pow_right 2) (dta.nm.trans dta.pm.symm)
    have heV' : k^2*V+3*n ≡ 3*(n*V+P) [MOD V] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      have heVP := (ZMod.natCast_eq_natCast_iff _ _ _).mpr heV
      push_cast
      rw [ZMod.natCast_self,mul_zero,mul_zero,zero_add,zero_add,heVP]
    refine ⟨(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_,heV'⟩
    have hf := (dta.shape_mod (hb'.trans hR) (hb'.trans hRH)).2
    obtain ⟨hj,hk1⟩ := dta.kj_mod (hb'.trans hR) (hb'.trans hRH) hk
    have hx := congrArg (Nat.cast : ℕ → ZMod B) dta.hK2
    push_cast at hx ⊢
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hb,zero_mul,zero_add] at hx
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hb,add_zero]
    exact low_k hf hx hj hk1
  have hu' : N ≤ (2*v+5)*u+12*k*n := by
    have hnH : N ∣ H := hn'.trans hhD
    have hf := (dta.shape_mod (hn'.trans hmD) hnH).2
    obtain ⟨hj,hk1⟩ := dta.kj_mod (hn'.trans hmD) hnH hk
    have hvn := (ZMod.natCast_eq_zero_iff _ _).mpr (hn'.trans hD)
    have h2 : u+n^2*H=2*J*n+4*P*V*J := by
      apply Nat.eq_of_mul_eq_mul_left dta.hH
      linarith only [dta.hd,hu]
    have hu2 := congrArg (Nat.cast : ℕ → ZMod N) h2
    push_cast at hu2 hvn
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hnH,(ZMod.natCast_eq_zero_iff _ _).mpr hn,
      mul_zero,add_zero,mul_zero,zero_mul,zero_mul,add_zero] at hu2
    apply near_bound
    · push_cast
      exact low_uv hf hj hk1 hu2 hvn
    have hodd : Odd ((2*v+5)*u) := (show Odd (2*v+5) from ⟨v+2,by omega⟩).mul ou
    exact fun h => (Nat.not_even_iff_odd.mpr hodd)
      (h.symm ▸ (((by decide : Even 12).mul_right k).mul_right n))
  have hh := dta.hH
  have hV : 0<V := lt_of_lt_of_le (by decide) dta.hv
  have hP := dta.hP
  have h2 : v*(P*V) ≤ 4*(J^2+V*n) := by linarith only [he,Nat.zero_le P,Nat.zero_le (J^2)]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [he,Nat.mul_le_mul_right (P*V) (show 1 ≤ v from hv),Nat.zero_le P]
  · change D*P^2*V^2 ≤ _
    linarith only [Nat.mul_le_mul_right (P^2*V^2) hv',Nat.pow_le_pow_left h2 2,
      Nat.zero_le ((J^2+V*n)^2)]
  · change B*V^2 ≤ _
    rw [hk]
    linarith only [Nat.mul_le_mul_right V hk',Nat.mul_le_mul_left (n*V) (show 1 ≤ V from hV),
      Nat.zero_le (k^2*V^2),Nat.zero_le (n*V^2),Nat.zero_le (P*V)]
  change N*P*V*H ≤ _
  have h3 : (2*v+5)*(P*V) ≤ 28*(J^2+V*n) := by
    linarith only [h2,Nat.mul_le_mul_right (P*V) (show 1 ≤ v from hv)]
  have h4 : u*H ≤ 4*(J^2+V*n+P*V^2) := by linarith only [hu,Nat.zero_le (J^2)]
  rw [hk]
  linarith only [Nat.mul_le_mul_right (P*V*H) hu',Nat.mul_le_mul h3 h4,
    Nat.zero_le ((J^2+V*n)*(J^2+V*n+P*V^2)),Nat.zero_le (V*k*n*P*H)]

end ELong.SIn

namespace ELong.SIn

variable {b m V q H P J K M n E Q t r u v : ℕ}

structure Approx (b m V M Q t r : ℕ) : Prop where
  hQ : 0<Q
  ht : 0<t
  hV : 6 ≤ V
  hb : 5 ≤ b
  hm : 0<m
  hM : M+1=V*(1+m)
  mb : M ≤ b*V
  size : V ≤ M
  up : M ≤ 2*V*m
  rt : r+4*Q*M^3=b*t+4*Q*M*V
  rr : t+b*V*r+6*Q*V*M^2=Q*(M^4+V^2)
  bt : b*t ≤ 8*Q*M^3
  br : b*V*r ≤ Q*M^4
  tm : t ≡ Q [MOD V]

variable (dta : SIn b m V q H P J K M n E)

include dta in
set_option maxHeartbeats 1600000 in
lemma approx (hQ : 0<Q) (hl : P ∣ Q*H^2) : ∃ t r, Approx b m V M Q t r := by
  obtain ⟨D,hd,he,hdm⟩ := dta.drem
  have hP := dta.hP
  have hb := dta.hb
  have hv := dta.hv
  have hu : V ≤ M := (Nat.le_mul_of_pos_right V dta.hm).trans dta.msize.1
  have hM := dta.hM
  have hm : M < b*V := by
    have h := Nat.mul_le_mul_left V (show 1+m ≤ b by have := dta.hmb;omega)
    linarith only [h,hM]
  have hM2 : 5*V ≤ M^2 := by nlinarith only [hv,hu]
  have hM0 : 0<M := by omega
  have hD : D+4*P*V*M^2=n^2*H^2 := by
    linarith only [he,dta.hd,congrArg (fun z => 4*P*V*z) dta.hJ]
  have hdiv : P ∣ Q*D := by
    apply (Nat.dvd_add_left (show P ∣ Q*(4*P*V*M^2) from
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)).mp
    rw [← mul_add,hD,mul_left_comm]
    exact dvd_mul_of_dvd_right hl _
  obtain ⟨t,ht⟩ := hdiv
  have ht0 : 0<t := Nat.pos_of_ne_zero (by
    intro h
    rw [h,mul_zero] at ht
    exact (Nat.mul_pos hQ hd).ne' ht)
  have htm : t ≡ Q [MOD V] := by
    have hz : t*(P*H^2)=Q*(D*H^2) := by rw [← mul_assoc, mul_comm t,← ht,mul_assoc]
    have h1 := (dta.pm.mul_left t).symm
    have h2 := (hdm.of_dvd (dvd_mul_left V 2)).mul_left Q
    rw [hz] at h1
    simpa only [mul_one] using h1.trans h2
  have hn2 : n*H^2+V=2*b*V*M+M^2 := by
    linarith only [congrArg (fun z => z*H) dta.hnH,congrArg (fun z => z*M) dta.hK,dta.hJ]
  have h1 : D*H^2+4*b*V^2*M+6*V*M^2=4*b*V*M^3+M^4+V^2 := by
    linarith only [congrArg (fun z => z*H^2) hD,
      congrArg (fun z => z*(4*V*M^2)) dta.hz,congrArg (fun z => z^2) hn2,
      congrArg (fun z => z*(2*V)) hn2]
  have h2 : (1+b^2*V)*t+4*Q*b*V^2*M+6*Q*V*M^2=4*Q*b*V*M^3+Q*M^4+Q*V^2 := by
    linarith only [congrArg (fun z => z*Q) h1,congrArg (fun z => z*H^2) ht,
      congrArg (fun z => z*t) dta.hz]
  have hM12 : 12*V ≤ M^2 := by
    have h3 := Nat.mul_le_mul_left V (show 2 ≤ 1+m by have := dta.hm;omega)
    nlinarith only [h3,hM,hv]
  have hr0 : 4*Q*M^3 ≤ b*t+4*Q*M*V := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<1+b^2*V by omega)
    have h3 : 8*M^3 ≤ b*M^4 := by
      linarith only [Nat.mul_le_mul_right (M^3) (show 8 ≤ b*M by nlinarith)]
    linarith only [congrArg (fun z => z*b) h2,Nat.mul_le_mul_right (Q*b*M^2) hM12,
      Nat.mul_le_mul_left Q h3,Nat.zero_le (Q*M*V),Nat.zero_le (Q*b*V^2)]
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hr0
  have h3 : t+b*V*r+6*Q*V*M^2=Q*(M^4+V^2) := by
    linarith only [h2,congrArg (fun z => z*(b*V)) hr]
  have h4 : b*V*r ≤ Q*M^4 := by
    linarith only [h3,Nat.mul_le_mul_left (Q*V) hM2,Nat.zero_le (Q*V^2),Nat.zero_le t]
  refine ⟨t,r,hQ,ht0,hv,hb,dta.hm,hM,hm.le,hu,dta.msize.2,by omega,h3,?_,h4,htm⟩
  have hr1 : r ≤ Q*M^3 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<b*V)
    linarith only [h4,Nat.mul_le_mul_left (Q*M^3) hm.le]
  linarith only [hr,hr1,Nat.zero_le (Q*M^3),Nat.zero_le (Q*M*V)]

namespace Approx

variable (d : Approx b m V M Q t r)
include d

lemma uv : ∃ u v : ℕ, u+4*r=(1+m)*t ∧ v+(1+m+5)*t=(1+m)*V*u ∧
    b*V*u+4*Q*V^2=b*t+20*Q*V*M^2+4*t+M*r ∧
    b*v+4*Q*V+5*r=20*Q*M^2+16*Q*M*V+4*(1+m)*t+(1+m)*M*r ∧ 0<u ∧ 0<v := by
  have hs := d.size
  have hv := d.hV
  have hq := d.hQ
  have hM := d.hM
  have hp := d.ht
  have h1 : 4*Q*V^2 < 20*Q*V*M^2 := by
    have h : V < 5*M^2 := by nlinarith
    linarith only [Nat.mul_lt_mul_of_pos_left h (show 0<Q*V by positivity)]
  have h2 : b*V*((1+m)*t)+4*Q*V^2=b*V*(4*r)+b*t+20*Q*V*M^2+4*t+M*r := by
    linarith only [congrArg (fun z => z*M) d.rt, d.rr,
      congrArg (fun z => z*(b*t)) hM]
  have hue : 4*r < (1+m)*t := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (b*V))
    linarith only [h1,h2,Nat.zero_le (b*t),Nat.zero_le (M*r),hp]
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hue.le
  have hu1 : b*V*u+4*Q*V^2=b*t+20*Q*V*M^2+4*t+M*r := by
    linarith only [h2,congrArg (fun z => z*(b*V)) hu]
  have h3 : b*((1+m)*V*u)+4*Q*V+5*r =
      b*((1+m+5)*t)+20*Q*M^2+16*Q*M*V+4*(1+m)*t+(1+m)*M*r := by
    linarith only [congrArg (fun z => z*(1+m)) hu1,
      congrArg (fun z => z*(20*Q*M^2)) hM,congrArg (fun z => z*(4*Q*V)) hM,d.rt]
  have hv0 : (1+m+5)*t < (1+m)*V*u := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le b)
    have h4 : 5 ≤ (1+m)*M := by nlinarith
    have h5 : 4*Q*V ≤ 16*Q*M*V := by
      linarith only [Nat.mul_le_mul_left (Q*V) (show 4 ≤ 16*M by omega)]
    linarith only [h3,h5,Nat.mul_le_mul_right r h4,Nat.zero_le (Q*M^2),
      Nat.zero_le (m*t),hp]
  obtain ⟨v,hv1⟩ := Nat.exists_eq_add_of_le hv0.le
  refine ⟨u,v,by omega,by omega,hu1,?_,by omega,by omega⟩
  linarith only [h3,congrArg (fun z => z*b) hv1]

lemma next_digit :
    ∃ S : ℕ, 0<S ∧ b*V*S+4*Q*V^2=b*Q+20*Q*V*M^2+4*t+M*r ∧
      b^2*V*S ≤ b^2*Q+52*b*Q*V*M^2+Q*M^5 := by
  obtain ⟨u,v,_,_,hu,_,_,_⟩ := d.uv
  have hs := d.size
  have hv := d.hV
  have hq := d.hQ
  have hb := d.hb
  have h1 : 4*Q*V^2 < 20*Q*V*M^2 := by
    have h : V < 5*M^2 := by nlinarith
    linarith only [Nat.mul_lt_mul_of_pos_left h (show 0<Q*V by positivity)]
  have h2 : t < V*u+Q := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le b)
    linarith only [h1,hu,Nat.zero_le (b*Q),Nat.zero_le (M*r),Nat.zero_le t]
  have h3 : t ≡ V*u+Q [MOD V] := by
    simpa only [zero_add] using (dvd_mul_right V u).modEq_zero_nat.symm.add d.tm
  obtain ⟨S,hS⟩ := (Nat.modEq_iff_dvd' h2.le).mp h3
  have h4 : b*V*S+4*Q*V^2=b*Q+20*Q*V*M^2+4*t+M*r := by
    linarith only [hu,congrArg (fun z => z*b) (show V*u+Q=t+V*S by omega)]
  have h5 : b*M*r ≤ Q*M^5 := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<V)
    linarith only [Nat.mul_le_mul_left M d.br,
      Nat.mul_le_mul_left (Q*M^5) (by omega : 1 ≤ V)]
  refine ⟨S,Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hS;omega),h4,?_⟩
  have hm : M ≤ b*V := d.mb
  linarith only [congrArg (fun z => z*b) h4,h5,d.bt,Nat.mul_le_mul_left (Q*M^2) hm,
    Nat.zero_le (b*Q*V^2)]

lemma second (h : 4*Q ≤ V) :
    b ≤ 2^16*Q*m^2*V^2 ∨ b^2 ≤ 2^16*Q*m^5*V^3 := by
  have hq := d.hQ
  have hm := d.hm
  have hv := d.hV
  have hb := d.hb
  have h3 : b^2*V^2 ≤ 4*b*Q*V^2*36*M^2+4*Q*M^5 := by
    obtain ⟨S',hS',he,_⟩ := d.next_digit
    linarith only [congrArg (fun z => z*(b*V)) he,Nat.le_mul_of_pos_right (b^2*V^2) hS',
      Nat.mul_le_mul_left (b^2*V) h,Nat.mul_le_mul_left V d.bt,
      Nat.mul_le_mul_left M d.br,Nat.mul_le_mul_left (Q*V*M^2) d.mb,
      Nat.zero_le (b*Q*V^3),Nat.zero_le (b*Q*V^2*M^2),Nat.zero_le (Q*M^5)]
  by_contra! hbad
  have h4 : 2^16*Q*m^2*V^2*(b*V^2) < b*(b*V^2) := Nat.mul_lt_mul_of_pos_right hbad.1 (by positivity)
  have h5 := Nat.mul_lt_mul_of_pos_right hbad.2 (show 0<V^2 by positivity)
  linarith only [h3,h4,h5,Nat.mul_le_mul_left (b*Q*V^2) (Nat.pow_le_pow_left d.up 2),
    Nat.mul_le_mul_left Q (Nat.pow_le_pow_left d.up 5),Nat.zero_le (b*Q*m^2*V^4),
    Nat.zero_le (Q*m^5*V^5)]

end Approx

set_option maxHeartbeats 1400000 in
lemma Approx.middle (d : Approx b m V M 1 t r) : V ≤ 2^6*m ∨ b^2 ≤ 2^24*m^6*V^3 := by
  obtain ⟨S,hS,he,hs⟩ := d.next_digit
  have hV := d.hV
  have hm := d.hm
  have hb := d.hb
  have hM := d.size
  have hM0 : 0<M := by omega
  have h1 : b*V*(M*S)+5*V*r = b*V*(5*t)+b*M+16*M*V^2+4*M*t+M^2*r := by
    linarith only [congrArg (fun z => z*M) he,congrArg (fun z => z*(5*V)) d.rt]
  have h2 : 5*t < M*S := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (b*V))
    linarith only [h1,Nat.mul_le_mul_right r (show 5*V ≤ M^2 by nlinarith),
      Nat.mul_pos (show 0<b by omega) hM0,Nat.zero_le (M*V^2),Nat.zero_le (M*t)]
  have h3 : 5*t ≡ M*S+S+5 [MOD V] := by
    have hdv : V ∣ M*S+S := ⟨(1+m)*S,by linarith only [congrArg (fun z => z*S) d.hM]⟩
    simpa only [zero_add,mul_one] using hdv.modEq_zero_nat.symm.add (d.tm.mul_left 5)
  have h4 : V+5*t ≤ M*S+S+5 := by
    have := Nat.le_of_dvd (by omega : 0<M*S+S+5-5*t)
      ((Nat.modEq_iff_dvd' (by omega : 5*t ≤ M*S+S+5)).mp h3)
    omega
  have h5 : b^2*V^3 ≤ b^2*M*V + 16*b*M*V^3 + 32*M^4*V + M^6 +
      b^2*V + 52*b*V^2*M^2 + M^5*V + 5*b^2*V^2 := by
    linarith only [Nat.mul_le_mul_left (b^2*V^2) h4,congrArg (fun z => z*(b*V)) h1,
      Nat.mul_le_mul_left (M*V) d.bt,Nat.mul_le_mul_left (M^2) d.br,
      Nat.mul_le_mul_left V hs,Nat.zero_le (b*V^2*r)]
  have h6 : b^2*V^3 ≤ 8*b^2*m*V^2+68*b*M^2*V^2+34*M^6 := by
    linarith only [h5,Nat.mul_le_mul_left (b^2*V) d.up,
      Nat.mul_le_mul_left (b*M*V^2) hM,Nat.mul_le_mul_left (M^4) (show V ≤ M^2 by nlinarith),
      Nat.mul_le_mul_left (M^5) hM,Nat.mul_le_mul_left (b^2*V) (show 1 ≤ V by omega),
      Nat.mul_le_mul_left (b^2*V^2) (show 1 ≤ m from hm)]
  have h7 : 136*b*M^2*V^2 ≤ b^2*V^3+4624*M^6 := by
    have hh : 136*b*M^2*V ≤ b^2*V^2+4624*M^4 := by
      have hhi : 136*(b:ℤ)*M^2*V ≤ (b:ℤ)^2*V^2+4624*M^4 := by
        linarith only [sq_nonneg ((b:ℤ)*V-68*M^2)]
      exact_mod_cast hhi
    linarith only [Nat.mul_le_mul_right V hh,
      Nat.mul_le_mul_left (M^4) (show V ≤ M^2 by nlinarith)]
  rcases le_or_gt V (2^6*m) with ht|ht
  · exact Or.inl ht
  right
  apply Nat.le_of_mul_le_mul_right _ (show 0<V^3 by positivity)
  linarith only [h6,h7,Nat.mul_le_mul_left (b^2*V^2) ht.le,Nat.pow_le_pow_left d.up 6,
    Nat.zero_le (m^6*V^6)]

include dta in
lemma mid (hl : H ≤ P) (hu : P ≤ H^2) :
    H ≤ J^2+4*V*n ∧
    V*H ≤ P+J^2+4*V*n ∧
    V*P ≤ 2*H*J*n ∧
    (V ≤ 2^6*m ∨ b^2 ≤ 2^24*m^6*V^3) ∧
    (b ≤ 2^16*m^2*V^2 ∨ b^2 ≤ 2^16*m^5*V^3) := by
  obtain ⟨_,h1,h2⟩ := dta.mid_start hl
  have hd : P ∣ 1*H^2 := by
    rw [one_mul]
    obtain ⟨i,hi⟩ := dta.powH
    exact cmp_pow dta.pq dta.powP ⟨i*2,by rw [pow_mul,hi]⟩ hu
  obtain ⟨t,r,h⟩ := dta.approx (by decide : 0<1) hd
  refine ⟨h1,h2,dta.middle_size hu,h.middle,?_⟩
  simpa only [mul_one] using h.second (by have := dta.hv;omega)

end ELong.SIn

namespace ELong.SIn

variable {b m V q H P J K M n E Q t r u v : ℕ}

private lemma norm_ring {R : Type*} [CommRing R] {d M b V r u v t : R}
    (hM : M+1=V*d) (hJ : M^2+V=0) (hK : b*V+M=0)
    (hr : r=b*t) (hu : u+4*r=d*t) (hv : v+(d+5)*t=d*V*u) :
    V^2*(25*(d+2)*u^2+40*u*v+d*(d+20)*v^2)=V^2*(25*d*u*v) := by
  have hf : d^2*V^2-(2*d-1)*V+1=0 := by
    linear_combination hJ - (M + (V*d-1))*hM
  have h1 : V*u=(5*d*V-4)*t := by
    linear_combination V*hu - 4*V*hr - 4*t*hK + 4*t*hM
  have h2 : V*v=5*((d-2)*V-1)*t := by
    linear_combination V*hv + (V*d)*h1 + 5*t*hf
  have h3 : 25*(d+2)*(V*u)^2+40*(V*u)*(V*v)+d*(d+20)*(V*v)^2=25*d*(V*u)*(V*v) := by
    rw [h1,h2]
    linear_combination (25*(d+8)^2*t^2)*hf
  linear_combination h3

private lemma am (x y : ℕ) : 2*x*y ≤ x^2+y^2 := by
  have h : 2*(x:ℤ)*y ≤ (x:ℤ)^2+y^2 := by
    linarith only [sq_nonneg ((x:ℤ)-y)]
  exact_mod_cast h

private lemma norm_height {D d : ℕ} (hd : d=1+m) (hm : 0<m) (hu : 0<u)
    (he : ((25*(d+2)*u^2+40*u*v+d*(d+20)*v^2 : ℕ) : ZMod D) = ((25*d*u*v : ℕ) : ZMod D)) :
    D ≤ 300*m*u^2+132*m^2*v^2 := by
  have hne : 25*(d+2)*u^2+40*u*v+d*(d+20)*v^2 ≠ 25*d*u*v := by
    have h1 : 13*d ≤ d*(d+20) := by nlinarith
    linarith only [Nat.mul_le_mul_left d (am u v),Nat.mul_le_mul_right (v^2) h1,
      Nat.zero_le (d*u^2),Nat.zero_le (d*v^2),Nat.zero_le (u*v),pow_pos hu 2]
  have h1 : 25*(d+2) ≤ 100*m := by omega
  have h2 : d*(d+20) ≤ 44*m^2 := by rw [hd];nlinarith
  have h3 : 40+25*d ≤ 100*m := by omega
  have h4 : 40+25*d ≤ 90*m^2 := by rw [hd];nlinarith
  linarith only [near_bound he hne,Nat.mul_le_mul_left (40+25*d) (am u v),
    Nat.mul_le_mul_right (u^2) h1,Nat.mul_le_mul_right (v^2) h2,
    Nat.mul_le_mul_right (u^2) h3,Nat.mul_le_mul_right (v^2) h4,
    Nat.zero_le (m*u^2),Nat.zero_le (m^2*v^2)]

lemma norm_bound (dta : SIn b m V q H P J K M n E)
    (d : Approx b m V M Q t r)
    (hu : u+4*r=(1+m)*t) (hv : v+(1+m+5)*t=(1+m)*V*u) (hu0 : 0<u)
    (powQ : ∃ i : ℕ, Q=q^i) : min H Q ≤ 300*m*u^2+132*m^2*v^2 := by
  let D := min H Q
  obtain ⟨hh,hq,_⟩ := min_pow dta.pq dta.powH powQ
  have h1 := congrArg (Nat.cast : ℕ → ZMod D) dta.hM
  have h2 := congrArg (Nat.cast : ℕ → ZMod D) dta.hJ.symm
  have h3 := congrArg (Nat.cast : ℕ → ZMod D) dta.hK.symm
  have h4 := congrArg (Nat.cast : ℕ → ZMod D) d.rt
  have h5 := congrArg (Nat.cast : ℕ → ZMod D) hu
  have h6 := congrArg (Nat.cast : ℕ → ZMod D) hv
  push_cast at h1 h2 h3 h4 h5 h6
  simp only [(ZMod.natCast_eq_zero_iff _ _).mpr hh, mul_zero] at h2 h3
  simp only [(ZMod.natCast_eq_zero_iff _ _).mpr hq, mul_zero,zero_mul,add_zero] at h4
  apply norm_height (d:=1+m) rfl dta.hm hu0
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  have hc : D.Coprime V := dta.hcop.symm.of_dvd_left hh
  apply Nat.ModEq.cancel_left_of_coprime (hc.pow_right 2)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact norm_ring h1 h2 h3 h4 h5 h6

lemma Approx.norm_size (d : Approx b m V M Q t r)
    (heu : b*V*u+4*Q*V^2=b*t+20*Q*V*M^2+4*t+M*r)
    (hev : b*v+4*Q*V+5*r=20*Q*M^2+16*Q*M*V+4*(1+m)*t+(1+m)*M*r) :
    b^2*u ≤ 208*Q*b*m^3*V^2+32*Q*m^5*V^4 ∧
    b^2*v ≤ 144*Q*b*m^2*V^2+576*Q*m^6*V^4 := by
  have hb := d.hb
  have hm := d.hm
  have hV := d.hV
  have hb4 : 4*t ≤ b*t := Nat.mul_le_mul_right _ (by omega)
  have h3 : b*M*r*V ≤ Q*M^5 := by linarith only [Nat.mul_le_mul_left M d.br]
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (by omega : 0<V)
    linarith only [congrArg (fun z => z*b) heu,Nat.mul_le_mul_left b hb4,Nat.mul_le_mul_left b d.bt,h3,
      Nat.mul_le_mul_left (b*M*r) (by omega : 1 ≤ V),
      Nat.mul_le_mul_left (b*Q) (Nat.pow_le_pow_left d.up 3),
      Nat.mul_le_mul_left (Q*b*V^3) (Nat.pow_le_pow_right hm (by decide : 2 ≤ 3)),
      Nat.mul_le_mul_left (b*Q*V) (Nat.pow_le_pow_left d.up 2),
      Nat.mul_le_mul_left Q (Nat.pow_le_pow_left d.up 5),Nat.zero_le (Q*b*V^2)]
  have h4 : b*(1+m)*t ≤ 16*Q*m*M^3 := by
    linarith only [Nat.mul_le_mul_left (1+m) d.bt,
      Nat.mul_le_mul_left (Q*M^3) (by omega : 1+m ≤ 2*m)]
  have h5 : b*(1+m)*M*r*V ≤ 2*Q*m*M^5 := by
    linarith only [Nat.mul_le_mul_left (1+m) h3,Nat.mul_le_mul_left (Q*M^5) (by omega : 1+m ≤ 2*m)]
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<V)
  have h6 : m^4 ≤ m^6 := Nat.pow_le_pow_right hm (by decide)
  linarith only [congrArg (fun z => z*(b*V)) hev,Nat.mul_le_mul_right V h4,h5,
    Nat.mul_le_mul_left (b*Q*V*M) d.size,Nat.mul_le_mul_left (b*Q*V) (Nat.pow_le_pow_left d.up 2),
    Nat.mul_le_mul_left (Q*m*V) (Nat.pow_le_pow_left d.up 3),
    Nat.mul_le_mul_left (Q*m) (Nat.pow_le_pow_left d.up 5),
    Nat.mul_le_mul_left (Q*V^4) h6,Nat.mul_le_mul_left (Q*m^6*V^4) (by omega : 1 ≤ V),
    Nat.zero_le (b*V*r),Nat.zero_le (Q*b*V^2)]

private lemma sq_total {x y z : ℕ} (h : x ≤ y+z) : x^2 ≤ 2*y^2+2*z^2 := by
  linarith only [Nat.pow_le_pow_left h 2,am y z]

set_option maxHeartbeats 1000000 in
lemma high_norm (dta : SIn b m V q H P J K M n E)
    (d : Approx b m V M Q t r) (powQ : ∃ i : ℕ, Q=q^i) :
    min H Q*b^4 ≤ 2^31*Q^2*(m^7*V^4*b^2+m^14*V^8) := by
  obtain ⟨u,v,hu,hv,heu,hev,hu0,_⟩ := d.uv
  obtain ⟨h1,h2⟩ := d.norm_size heu hev
  have h3 := dta.norm_bound d hu hv hu0 powQ
  have hm := d.hm
  linarith only [Nat.mul_le_mul_right (b^4) h3,Nat.mul_le_mul_left m (sq_total h1),
    Nat.mul_le_mul_left (m^2) (sq_total h2),
    Nat.mul_le_mul_left (Q^2*V^4*b^2) (Nat.pow_le_pow_right hm (by decide : 6 ≤ 7)),
    Nat.mul_le_mul_left (Q^2*V^8) (Nat.pow_le_pow_right hm (by decide : 11 ≤ 14)),
    Nat.zero_le (Q^2*m^7*V^4*b^2),Nat.zero_le (Q^2*m^14*V^8)]

end ELong.SIn

namespace ELong.SIn

variable {b m V q H P J K M n E Q : ℕ}

private lemma lift_five {g w t : ℕ}
    (h3 : H*g=J^2+4*V*n) (h4 : H*w=J^3+2*V*g)
    (ht : H*t+g=2*J*n) (hh : 0<H) (hn : t+4*Q*V*M^2=n^2)
    (hd : H ∣ Q) : ∃ x, H*x=5*J^4+8*V*w ∧
      x+4*V*n*g+8*V*J*t=5*J^2*g+64*V^3*(Q/H)*M^2 := by
  have hw : w+2*V*t=J*g := by
    apply Nat.eq_of_mul_eq_mul_left hh
    linarith only [h4,congrArg (fun z => z*J) h3,congrArg (fun z => z*(2*V)) ht]
  have he : 5*J^4+8*V*w+H*(4*V*n*g+8*V*J*t)=H*(5*J^2*g+64*V^3*(Q/H)*M^2) := by
    linarith only [congrArg (fun z => z*(5*J^2)) h3,congrArg (fun z => z*(4*V*n)) h3,
      congrArg (fun z => z*(8*V*J)) ht,congrArg (fun z => z*(8*V)) hw,
      congrArg (fun z => z*(16*V^2)) hn,congrArg (fun z => z*(64*V^3*M^2)) (Nat.mul_div_cancel' hd)]
  have hd' : H ∣ 5*J^4+8*V*w := by
    apply (Nat.dvd_add_left (dvd_mul_right H (4*V*n*g+8*V*J*t))).mp
    rw [he]
    exact dvd_mul_right _ _
  obtain ⟨x,hx⟩ := hd'
  refine ⟨x,hx.symm,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hh
  linarith only [he,hx]

private lemma lift_six {g t x : ℕ}
    (h3 : H*g=J^2+4*V*n) (ht : H*t+g=2*J*n)
    (hn : t+4*Q*V*M^2=n^2) (hd : H^2 ∣ Q) (hh : 0<H)
    (hx : x+4*V*n*g+8*V*J*t=5*J^2*g+64*V^3*(Q/H)*M^2) :
    ∃ y, H*y=7*J^5+2*V*x := by
  have hd1 : H ∣ Q/H := by
    obtain ⟨w,hw⟩ := id hd
    exact ⟨w,Nat.eq_of_mul_eq_mul_left hh (by
      rw [Nat.mul_div_cancel' ((dvd_pow_self H (by decide : 2 ≠ 0)).trans hd)]
      rw [hw];ring)⟩
  have hd2 := (dvd_pow_self H (by decide : 2 ≠ 0)).trans hd
  have h1 := congrArg (Nat.cast : ℕ → ZMod H) h3.symm
  have h2 := congrArg (Nat.cast : ℕ → ZMod H) ht
  have h3' := congrArg (Nat.cast : ℕ → ZMod H) hn
  have h4 := congrArg (Nat.cast : ℕ → ZMod H) hx
  have hd' : H ∣ 7*J^5+2*V*x := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast at h1 h2 h3' h4 ⊢
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd1] at h4
    simp only [ZMod.natCast_self,zero_mul,zero_add,(ZMod.natCast_eq_zero_iff _ _).mpr hd2,
      mul_zero,add_zero] at h1 h2 h3' h4
    rw [h2,h3'] at h4
    linear_combination (2*(V:ZMod H))*h4+(7*(J:ZMod H)^3-8*V*J*n)*h1
  obtain ⟨y,hy⟩ := hd'
  exact ⟨y,hy.symm⟩

variable (dta : SIn b m V q H P J K M n E)

include dta in
private lemma n_relation {g t : ℕ} (hP : P=H^2*Q) (hg : H*g=J^2+4*V*n)
    (ht : H*t+g=2*J*n) : t+4*Q*V*M^2=n^2 := by
  apply Nat.eq_of_mul_eq_mul_left (pow_pos dta.hH 2)
  have h := dta.hd
  rw [hP] at h
  linarith only [h,congrArg (fun z => z*H) ht,hg,
    congrArg (fun z => z*(4*H^2*Q*V)) dta.hJ]

include dta in
private lemma first_digit {g z c A : ℕ} (hg : H*g=c*z+A*V) :
    g ≡ c*z*J [MOD V] := by
  have h : H*g ≡ c*z [MOD V] := by
    rw [hg]
    simpa only [add_zero] using (dvd_mul_left V A).modEq_zero_nat.add_left (c*z)
  apply Nat.ModEq.cancel_right_of_coprime dta.hcop
  rw [mul_comm g, mul_assoc (c*z)]
  exact h.trans (by simpa only [mul_one] using dta.jm.symm.mul_left (c*z))

include dta in
set_option maxHeartbeats 900000 in
private lemma next_bound {g w z c A p : ℕ}
    (hg : H*g=c*z+A*V*w) (hw : w ≡ p*z [MOD V])
    (hc : 0<c) (hz : 0<z) :
    V^2 ≤ (A*p+(1+2*m)*c)*V*g+c^2*(z*J) := by
  let L := A*p+(1+2*m)*c
  have h0 : g ≡ c*z*J [MOD V] := dta.first_digit (A:=A*w) (by linarith only [hg])
  have h1 : J*H+(1+2*m)*V=1+V^2*(1+m)^2 := by
    linarith only [dta.hJ,dta.hM,congrArg (fun z => z^2) dta.hM]
  have h2 : L*V*g+c^2*(z*J) ≡ c*g [MOD V^2] := by
    have he : J*H*g=c*z*J+A*V*w*J := by linarith only [congrArg (fun z => z*J) hg]
    have h3 := congrArg (Nat.cast : ℕ → ZMod (V^2)) h1
    have h4 := congrArg (Nat.cast : ℕ → ZMod (V^2)) he
    have h5 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hw.mul_left' V)
    have h6 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h0.mul_left' V)
    rw [← sq] at h5 h6
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    unfold L
    have h7 : (↑V : ZMod (V^2))^2=0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
    push_cast at h3 h4 h5 h6 ⊢
    rw [h7] at h3
    linear_combination (c:ZMod (V^2))*g*h3 - c*h4 - c*A*J*h5 + A*p*h6
  have h3 : c*g < L*V*g+c^2*(z*J) := by
    have hm := dta.hm
    have hv := dta.hv
    have h4 : c ≤ L*V := (show c ≤ L by unfold L;nlinarith).trans
      (Nat.le_mul_of_pos_right _ (by omega))
    exact lt_of_le_of_lt (Nat.mul_le_mul_right g h4)
      (Nat.lt_add_of_pos_right (Nat.mul_pos (pow_pos hc _) (Nat.mul_pos hz dta.hJ0)))
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h3) ((Nat.modEq_iff_dvd' h3.le).mp h2.symm)
  change V^2 ≤ L*V*g+c^2*(z*J)
  omega

include dta in
set_option maxHeartbeats 1300000 in
private lemma lift_both (hp : P=H^2*Q) (pq' : ∃ i : ℕ, Q=q^i) (hl : H^2 ≤ P)
    (hQ : H ≤ Q) :
    V^2*H^3 ≤ 2^24*(J^5*H^3+m*V*(n*V^3+J^4*H^2)) ∧
    (H^2 ≤ Q → V^2*H^4 ≤ 2^24*(J^6*H^4+m*V*(n*V^4+J^5*H^3))) := by
  obtain ⟨g,w,t,h3,h4,ht,_,_⟩ := dta.gfour hl
  have hh := dta.hH
  have hm := dta.hm
  have hj := dta.hJ0
  have hV : V ≤ H*J := le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 8)) dta.large_j.1
  have hn := dta.n_relation hp h3 ht
  obtain ⟨x,hx,hx'⟩ := lift_five h3 h4 ht hh hn (cmp_pow dta.pq dta.powH pq' hQ)
  have hs : H^2*w ≤ 3*H*J^3+8*V^2*n := by
    linarith only [congrArg (fun z => z*H) h4,congrArg (fun z => z*(2*V)) h3,
      Nat.mul_le_mul_right (J^2) hV]
  have hs5 : H^3*x ≤ 29*H^2*J^4+64*V^3*n := by
    linarith only [congrArg (fun z => z*H^2) hx,Nat.mul_le_mul_left (8*V) hs,
      Nat.mul_le_mul_right (H*J^3) hV]
  constructor
  · have hw0 : w ≡ 1*J^4 [MOD V] := by
      have h := dta.first_digit (c:=1) (z:=J^3) (A:=2*g) (g:=w) (by linarith only [h4])
      rwa [mul_assoc,← pow_succ] at h
    have h := dta.next_bound hx hw0 (by decide) (pow_pos hj _)
    have hh1 : 8*1+(1+2*m)*5 ≤ 23*m := by omega
    linarith only [Nat.mul_le_mul_right (H^3) h,Nat.mul_le_mul_left (23*m*V) hs5,
      Nat.mul_le_mul_right (V*x*H^3) hh1,Nat.zero_le (J^5*H^3),Nat.zero_le (m*n*V^4),
      Nat.zero_le (m*V*J^4*H^2)]
  intro hQ2
  obtain ⟨i,hi⟩ := dta.powH
  have hd := cmp_pow dta.pq (show ∃ k : ℕ, H^2=q^k from ⟨i*2,by rw [pow_mul,hi]⟩) pq' hQ2
  obtain ⟨y,hy⟩ := lift_six h3 ht hn hd hh hx'
  have hs6 : H^4*y ≤ 65*H^3*J^5+128*V^4*n := by
    linarith only [congrArg (fun z => z*H^3) hy,Nat.mul_le_mul_left (2*V) hs5,
      Nat.mul_le_mul_right (H^2*J^4) hV]
  have hx0 : x ≡ 5*J^5 [MOD V] := by
    have h := dta.first_digit (c:=5) (z:=J^4) (A:=8*w) (g:=x) (by linarith only [hx])
    rwa [mul_assoc,← pow_succ] at h
  have h := dta.next_bound hy hx0 (by decide) (pow_pos hj _)
  have hh1 : 2*5+(1+2*m)*7 ≤ 31*m := by omega
  linarith only [Nat.mul_le_mul_right (H^4) h,Nat.mul_le_mul_left (31*m*V) hs6,
    Nat.mul_le_mul_right (V*y*H^4) hh1,Nat.zero_le (J^6*H^4),Nat.zero_le (m*n*V^5),
    Nat.zero_le (m*V*J^5*H^3)]

include dta in
lemma high (hl : H^2 ≤ P) :
    let Q := P/H^2
    H*V ≤ 2^8*(J*n+J^3) ∧
    (V ≤ 2^16*Q ∨ b ≤ 2^16*Q*m^2*V^2 ∨ b^2 ≤ 2^16*Q*m^5*V^3) ∧
    min H Q*b^4 ≤ 2^31*Q^2*(m^7*V^4*b^2+m^14*V^8) ∧
    (H ≤ Q → V^2*H^3 ≤ 2^24*(J^5*H^3+m*V*(n*V^3+J^4*H^2))) ∧
    (H^2 ≤ Q → V^2*H^4 ≤ 2^24*(J^6*H^4+m*V*(n*V^4+J^5*H^3))) := by
  let Q := P/H^2
  obtain ⟨i,hi⟩ := dta.powH
  have hH : ∃ k : ℕ, H^2=q^k := ⟨i*2,by rw [pow_mul,hi]⟩
  have hP : P=H^2*Q := (Nat.mul_div_cancel' (cmp_pow dta.pq hH dta.powP hl)).symm
  have pQ := pow_div dta.pq dta.powP hH hl
  have hQ : 0<Q := Nat.div_pos hl (pow_pos dta.hH _)
  obtain ⟨t,r,d⟩ := dta.approx hQ (by rw [mul_comm,← hP])
  refine ⟨dta.hfast hl,?_,dta.high_norm d pQ,fun h => (dta.lift_both hP pQ hl h).1,?_⟩
  · rcases le_or_gt (4*Q) V with h|h
    · exact Or.inr (d.second h)
    exact Or.inl (by change V ≤ 2^16*Q;omega)
  intro h
  exact (dta.lift_both hP pQ hl ((Nat.le_self_pow (by decide : 2 ≠ 0) H).trans h)).2 h

end ELong.SIn

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux.Empty.Grid
open RedBEulerTopThreeProductAux

private lemma shift_growth (j : ℕ) : (j+1)^2 ≤ 2^(3*j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    change (j+1+1)^2 ≤ 2^(3*(j+1))
    rw [mul_add 3 j, mul_one, pow_add]
    linarith only [ih,Nat.zero_le j,Nat.zero_le (j^2)]

private lemma shift_growth_four {j : ℕ} (hj : 3 ≤ j) : (j+1)^4 ≤ 2^(3*j) := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    change (j+1+1)^4 ≤ 2^(3*(j+1))
    rw [mul_add 3 j, mul_one, pow_add]
    linarith only [ih,hj,Nat.pow_le_pow_left hj 2,Nat.zero_le (j^3),Nat.zero_le (j^4)]

set_option maxHeartbeats 1500000 in
lemma shift_step {b K P F j : ℕ} (hb : 11 ≤ b) (hf : 0 < F)
    (hB : row b=K*P) (hd : b^2 ∣ K*(j*b+1)+F) :
    K*b^2 ≤ 2^(3*j+5)*F^2 := by
  have hb0 : 0 < b := by omega
  have hp : 0 < P := by
    by_contra! hz
    rw [show P=0 by omega,mul_zero] at hB
    unfold row at hB
    omega
  have h2 : K*P ≤ 2*b^2 := by rw [← hB];unfold row;nlinarith
  rw [pow_add]
  by_cases hj : 2*(j+1)+1 ≤ b
  · obtain ⟨U,hU⟩ := hd
    have he : b^2*(U*P)=b^2*(j*b+j+1)+((j+1)*b+1+P*F) := by
      unfold row at hB
      linarith only [congrArg (fun x => x*P) hU,congrArg (fun x => x*(j*b+1)) hB]
    have hu : j*b+j+1 ≤ U*P := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos hb0 2)
      linarith only [he,Nat.zero_le ((j+1)*b+1+P*F)]
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hu
    rw [ht] at he
    have ht1 : b^2*t=(j+1)*b+1+P*F := by linarith only [he]
    have ht0 : 1 ≤ t := by
      by_contra! hn
      rw [show t=0 by omega,mul_zero] at ht1
      omega
    have hx : b^2*(t+1) ≤ 4*P*F := by
      linarith only [ht1,Nat.mul_le_mul_left b hj,hb,Nat.le_mul_of_pos_right (b^2) ht0]
    have hp1 : P ∣ (t+1)^2+j*(t+1)+j^2 := by
      have h : P ∣ row b*j^2+U*P*(2*(t+1)+j) :=
        dvd_add (dvd_mul_of_dvd_left ⟨K,hB.trans (mul_comm _ _)⟩ _)
          (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      rw [show row b*j^2+U*P*(2*(t+1)+j)=(t+1)^2+j*(t+1)+j^2+(U*P)^2 by
        unfold row
        rw [ht]
        ring] at h
      exact (Nat.dvd_add_left ((dvd_mul_left P U).trans (dvd_pow_self (U*P)
        (by decide : 2 ≠ 0)))).mp h
    have hp2 : P ≤ 2^(3*j)*(t+1)^2 := by
      refine (Nat.le_of_dvd (by positivity) hp1).trans (le_trans ?_
        (Nat.mul_le_mul_right _ (shift_growth j)))
      linarith only [Nat.zero_le j,Nat.zero_le (j*t),Nat.zero_le (j*t^2),
        Nat.zero_le (j^2*t),Nat.zero_le (j^2*t^2)]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b^2*P by positivity)
    linarith only [Nat.mul_le_mul_right (K*b^4) hp2,
      Nat.mul_le_mul_left (K*2^(3*j)) (Nat.pow_le_pow_left hx 2),
      Nat.mul_le_mul_right (2^(3*j)*P*F^2) h2]
  have hb2 : b ≤ 2*(j+1) := by omega
  have hk : K ≤ 2*b^2 := (Nat.le_mul_of_pos_right K hp).trans h2
  have hw := shift_growth_four (show 3 ≤ j by omega)
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (pow_pos hf 2))
  linarith only [Nat.mul_le_mul_right (b^2) hk,Nat.pow_le_pow_left hb2 4,hw]

lemma shift_square {b R M K L j : ℕ} (hb : 11 ≤ b) (hl : 0 < L)
    (hB : row b=R*M) (hk : K ∣ R) (hd : b^2 ∣ R^j*K+L) :
    K*b^2 ≤ 2^(3*j+5)*(L*M^j)^2 := by
  have hm : 0 < M := by
    by_contra! hz
    rw [show M=0 by omega,mul_zero] at hB
    unfold row at hB
    omega
  obtain ⟨P,hp⟩ := hk
  have hB' : row b=K*(P*M) := by rw [hB,hp,mul_assoc]
  rw [mul_comm (R^j) K] at hd
  exact shift_step hb (Nat.mul_pos hl (pow_pos hm j)) hB' (ScBounds.sq_shift hB hd)

end RedBOneOutsideHighValuationAux.Empty.Grid
