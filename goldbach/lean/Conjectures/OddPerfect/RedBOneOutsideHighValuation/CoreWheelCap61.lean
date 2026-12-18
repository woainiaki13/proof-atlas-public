import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreCoupledMix
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELGrid1
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELJoin
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreGridUp01
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreWheelBulk

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux SmallRows
namespace Empty.Wheel
variable {a b c e s α β i L G j : ℕ}

def Two61 : Prop := ∀ p t : ℕ, 61<p → 61^t ∣ row p → (61^t)^50 ≤ p^77

def Four61 : Prop := ∀ p r i t g h : ℕ, p.Prime → Odd p → r.Prime → Odd r →
  p≠r → i ≤ t → sig (p^4)=61^i*g → sig (r^4)=61^t*h →
    (61^i)^18 ≤ 61^t*g^38*h^12

private lemma square61 {p t g : ℕ} (pp : p.Prime) (hp : p≠13)
    (hs : sig (p^2)=61^t*g) (ht : 0<g)
    (pad : Two61) : (61^t)^17 ≤ g^57 := by
  have hrow : p^2+p+1=61^t*g := by
    rw [← hs,sig_pp pp]
    simp [Finset.sum_range_succ]
    ring
  by_cases hl : 61<p
  · have hv := pad p t hl ⟨g,hrow⟩
    have hu : (61^t)^23 ≤ g^77 := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos (pow_pos (show 0<61 by decide) t) 77)
      calc
        _ = ((61^t)^50)^2 := by ring
        _ ≤ (p^77)^2 := Nat.pow_le_pow_left hv _
        _ = (p^2)^77 := by ring
        _ ≤ (61^t*g)^77 := Nat.pow_le_pow_left (by omega) _
        _ = _ := by rw [mul_pow]
    by_contra! he
    refine (Nat.pow_lt_pow_left he (by decide : 23≠0)).not_ge ?_
    rw [pow_right_comm (61^t)]
    exact (Nat.pow_le_pow_left hu 17).trans (by
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right ht (by decide))
  by_cases h0 : t=0
  · rw [h0,pow_zero,one_pow]
    exact pow_pos ht _
  have hp' : p<61 := by
    by_contra! hv
    have he : 61∣p^2+p+1 := (dvd_pow_self _ h0).trans ⟨_,hrow⟩
    rw [show p=61 by omega] at he
    exact (by decide : ¬61 ∣ 61^2+61+1) he
  have h1 : t=1 := by
    by_contra! hc
    have he := Nat.le_of_dvd (show 0<p^2+p+1 by omega)
      ((pow_dvd_pow 61 (show 2 ≤ t by omega)).trans ⟨_,hrow⟩)
    have := Nat.pow_le_pow_left (show p≤60 by omega) 2
    omega
  rw [h1,pow_one] at hrow ⊢
  have hl' : 4 ≤ g := by
    by_contra! hc
    have h13 : p≤13 := by
      by_contra! he
      have := Nat.pow_le_pow_left (show 14≤p by omega) 2
      omega
    interval_cases p <;> omega
  exact (by decide : (61:ℕ)^17 ≤ 4^57).trans (Nat.pow_le_pow_left hl' _)

private lemma fourth61 {t f : ℕ → ℕ} {D : Finset ℕ} (hfour : Four61)
    (hf : ∀ r ∈ D, 0<f r)
    (hd : ∀ r ∈ D, r.Prime ∧ Odd r ∧ sig (r^4)=61^(t r)*f r) :
    ∀ p ∈ D, (∀ r ∈ D, t r ≤ t p) →
      (∏ r ∈ D, 61^(t r))^17*(f p)^38 ≤ (61^(t p))^18*(∏ r ∈ D, f r)^50 := by
  induction D using Finset.strongInductionOn with
  | _ I ih =>
    intro p hp hmax
    let E := I.erase p
    let X := 61^(t p)
    let B := ∏ r ∈ E, f r
    let T := ∏ r ∈ E, 61^(t r)
    have he : E ⊆ I := Finset.erase_subset _ _
    have hd0 : ∀ r ∈ E, r.Prime ∧ Odd r ∧ sig (r^4)=61^(t r)*f r :=
      fun r hr => hd r (he hr)
    have hf0 : ∀ r ∈ E, 0<f r := fun r hr => hf r (he hr)
    have hx : 0<X := by unfold X;positivity
    have hv := hf p hp
    have h0 : 0<B := Finset.prod_pos hf0
    have ht : T^17 ≤ X*(f p)^12*B^50 := by
      rcases E.eq_empty_or_nonempty with h|h
      · have he' : T=1 := by unfold T;rw [h,Finset.prod_empty]
        rw [he',one_pow]
        exact Nat.succ_le_of_lt (by positivity)
      obtain ⟨r,hr,hm⟩ := Finset.exists_max_image E t h
      have h2 : T^17*(f r)^38 ≤ (61^(t r))^18*B^50 :=
        ih E (Finset.erase_ssubset hp) hf0 hd0 r hr hm
      obtain ⟨pp,op,hpp⟩ := hd p hp
      obtain ⟨pr,orr,hrr⟩ := hd0 r hr
      have h3 := hfour _ _ _ _ _ _ pr orr pp op (Finset.mem_erase.mp hr).1
        (hmax r (he hr)) hrr hpp
      apply Nat.le_of_mul_le_mul_right _ (pow_pos (hf0 r hr) 38)
      calc
        _ ≤ (61^(t r))^18*B^50 := h2
        _ ≤ X*(f r)^38*(f p)^12*B^50 := Nat.mul_le_mul_right _ h3
        _ = _ := by ring
    rw [← Finset.mul_prod_erase I (fun r => 61^(t r)) hp,← Finset.mul_prod_erase I f hp]
    calc
      _ = T^17*(X^17*(f p)^38) := by unfold T X E;ring
      _ ≤ X*(f p)^12*B^50*(X^17*(f p)^38) := Nat.mul_le_mul_right _ ht
      _ = _ := by unfold X B E;ring

private lemma cell61 {t f : ℕ → ℕ} {D : Finset ℕ} (hfour : Four61)
    (hf : ∀ r ∈ D, 0<f r)
    (hd : ∀ r ∈ D, r.Prime ∧ Odd r ∧ r<a ∧ s.factorization r=4 ∧
      sig (r^4)=61^(t r)*f r) :
    ∃ p F h, Cell a 61 s 4 p F h ∧ F ≤ ∏ r ∈ D, 61^(t r) ∧ h ≤ ∏ r ∈ D, f r ∧
      (∏ r ∈ D, 61^(t r))^17*h^38 ≤ F^18*(∏ r ∈ D, f r)^50 := by
  rcases D.eq_empty_or_nonempty with h|h
  · subst D
    exact ⟨1,1,1,⟨by decide,by decide,.inl ⟨rfl,rfl,rfl⟩⟩,by simp,by simp,by simp⟩
  obtain ⟨p,hp,hm⟩ := Finset.exists_max_image D t h
  obtain ⟨pp,op,hpa,hk',he⟩ := hd p hp
  refine ⟨p,61^(t p),f p,⟨by positivity,hf p hp,.inr ⟨pp,op,hpa,hk',⟨_,rfl⟩,he⟩⟩,
    Finset.single_le_prod (f:=fun r => 61^(t r))
      (fun _ _ => Nat.succ_le_of_lt (pow_pos (show 0<61 by decide) _)) hp,Finset.single_le_prod (f:=f)
      (fun r hr => Nat.succ_le_of_lt (hf r hr)) hp,?_⟩
  exact fourth61 hfour hf (fun r hr =>
    ⟨(hd r hr).1,(hd r hr).2.1,(hd r hr).2.2.2.2⟩) p hp hm

private lemma paid61 {A B U F h v w : ℕ} (hU : U^17*v ≤ A^57*w)
    (hB : B^17*h ≤ F^18*G^57) :
    2^1113*(61^2*(U*B))^17*h*v ≤ F^18*(61^3*(39*(A*G)))^57*w := by
  have h0 : 2^1113*(61:ℕ)^34 ≤ (61^3*39)^57 := by
    rw [show (1113:ℕ)=7*159 by decide,pow_mul 2 7 159]
    decide
  calc
    _ = 2^1113*61^34*(U^17*v)*(B^17*h) := by ring
    _ ≤ 2^1113*61^34*(A^57*w)*(F^18*G^57) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hU) hB
    _ = 2^1113*61^34*(F^18*(A*G)^57*w) := by ring
    _ ≤ (61^3*39)^57*(F^18*(A*G)^57*w) := Nat.mul_le_mul_right _ h0
    _ = _ := by ring

private lemma small61 {A B U F h : ℕ} (hU : U^17 ≤ A^57)
    (hB : B^17*h ≤ F^18*G^57) :
    2^1113*(61^2*(U*B))^17*h ≤ F^18*(61^3*(39*(A*G)))^57 := by
  simpa only [mul_one] using paid61 (v:=1) (w:=1) (by simpa only [mul_one] using hU :
    U^17*1 ≤ A^57*1) hB

def Origin61 (s p F G : ℕ) : Prop :=
  p.Prime → p ∣ G → p ≤ 13 ∨ 2^1113*(weight 61 s)^17*p^7 ≤ F^18*(61^3*G)^57 ∨
    ∃ r, Nat.Prime r ∧ r≠p ∧ r^2 ∣ s ∧
      2^1113*(weight 61 s)^17*p^74 ≤ F^18*(61^3*G)^57*(2*r^2)^17

private lemma remove61 {r p X g T H : ℕ} (hp : p ≤ g)
    (hr : X*g ≤ 2*r^2) (hT : T^17 ≤ H^57) :
    (X*T)^17*p^74 ≤ (g*H)^57*(2*r^2)^17 := by
  calc
    _ ≤ (X*T)^17*g^74 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)
    _ = g^57*T^17*(X*g)^17 := by ring
    _ ≤ g^57*H^57*(2*r^2)^17 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hT) (Nat.pow_le_pow_left hr _)
    _ = _ := by rw [mul_pow g H]

set_option maxHeartbeats 2800000 in
lemma origin61 (d : Data a b c 61 e s) (u : Budget a b 61 s α β i L G j)
    (hd : b ∣ row a ∨ a ∣ row b)
    :
    ∃ p F h, Cell a 61 s 4 p F h ∧ F ≤ weight 61 s ∧ Origin61 s p F G ∧
      2^1113*(weight 61 s)^17*h^45 ≤ F^18*(61^3*G)^57 := by
  have pad : Two61 := Pad61.tight
  have hfour : Four61 := fun _ _ _ _ _ _ hp op hr orr hne hle h1 h2 =>
    outer61 hp op hr orr hne hle h1 h2
  have v := forced_support d u hd (by decide)
  let f := fun p : ℕ => sig (p^s.factorization p)
  let t := fun p : ℕ => (f p).factorization 61
  let g := fun p : ℕ => f p/61^(t p)
  let D := s.primeFactors
  have hf : ∀ p ∈ D, f p ≠ 0 := fun p hp =>
    (sig_pos (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)).ne'
  have hg : ∀ p, f p = 61^(t p)*g p := fun p =>
    (Nat.mul_div_cancel' (Nat.ordProj_dvd (f p) 61)).symm
  have hg0 : ∀ p ∈ D, 0 < g p := by
    intro p hp
    exact Nat.pos_of_ne_zero (by intro h;apply hf p hp;rw [hg p,h,mul_zero])
  have hs : sig s = ∏ p ∈ D, f p := v.prod_eq
  have ht : tailQ 61 s = ∏ p ∈ D, 61^(t p) := by
    unfold tailQ
    rw [hs,Nat.factorization_prod_apply hf,Finset.prod_pow_eq_pow_sum]
  have hgp : G = ∏ p ∈ D, g p := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < tailQ 61 s from pow_pos d.pq.pos _)
    rw [← u.hG,hs,ht,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p _ => hg p)
  have h3m : 3 ∈ D := v.h3
  have h13m : 13 ∈ D.erase 3 := Finset.mem_erase.mpr ⟨by decide,v.mem13⟩
  have h03 : f 3=13 := by
    unfold f
    rw [v.three_sq,sig_pp (by decide : Nat.Prime 3)]
    norm_num [Finset.sum_range_succ]
  have h13 : f 13=183 := by
    unfold f
    rw [v.thirteen_sq,sig_pp (by decide : Nat.Prime 13)]
    norm_num [Finset.sum_range_succ]
  have ht3 : t 3=0 := by
    by_contra he
    have h0 := (dvd_pow_self 61 he).trans (show 61^(t 3) ∣ f 3 from ⟨_,hg _⟩)
    rw [h03] at h0
    exact (by decide : ¬61 ∣ 13) h0
  have ht13 : t 13=1 := by
    have hh : t 13 ≤ 1 := by
      by_contra! he
      have h0 := (pow_dvd_pow 61 (show 2 ≤ t 13 by omega)).trans
        (show 61^(t 13) ∣ f 13 from ⟨_,hg _⟩)
      rw [h13] at h0
      exact (by decide : ¬61^2 ∣ 183) h0
    have he : 0 < t 13 := by
      unfold t
      rw [h13]
      exact (d.pq.pow_dvd_iff_le_factorization (by decide : (183:ℕ)≠0)).mp (by decide : 61^1 ∣ 183)
    omega
  have hg3 : g 3=13 := by unfold g;rw [ht3,h03];decide
  have hg13 : g 13=3 := by unfold g;rw [ht13,h13];decide
  let A := (D.erase 3).erase 13
  have ha : A ⊆ D := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  let P := fun p : ℕ => s.factorization p=2
  let I := A.filter P
  let J := A.filter (fun p => ¬ P p)
  have hi : I ⊆ D := (Finset.filter_subset _ _).trans ha
  have hJ : J ⊆ D := (Finset.filter_subset _ _).trans ha
  have hJ4 : ∀ p ∈ J, s.factorization p=4 := fun p hp =>
    (d.tail_even (hJ hp)).resolve_left (Finset.mem_filter.mp hp).2
  have hsplit : G=39*((∏ p ∈ I, g p)*(∏ p ∈ J, g p)) := by
    rw [hgp,← Finset.mul_prod_erase D g h3m,← Finset.mul_prod_erase _ g h13m,
      ← Finset.prod_filter_mul_prod_filter_not A P,hg3,hg13]
    ring
  have hweight : weight 61 s=61^2*((∏ p ∈ I, 61^(t p))*(∏ p ∈ J, 61^(t p))) := by
    unfold weight
    rw [ht,← Finset.mul_prod_erase D (fun p => 61^(t p)) h3m,
      ← Finset.mul_prod_erase _ (fun p => 61^(t p)) h13m,ht3,ht13,pow_zero,pow_one,
      ← Finset.prod_filter_mul_prod_filter_not A P]
    ring
  have hu' : ∀ E : Finset ℕ, E ⊆ I → (∏ p ∈ E, 61^(t p))^17 ≤ (∏ p ∈ E, g p)^57 := by
    intro E hE
    rw [← Finset.prod_pow,← Finset.prod_pow]
    apply Finset.prod_le_prod
    intro p hp'
    have hp := hE hp'
    have pp := Nat.prime_of_mem_primeFactors (hi hp)
    have he : s.factorization p=2 := (Finset.mem_filter.mp hp).2
    have h1 : sig (p^2)=61^(t p)*g p := by rw [← he];exact hg p
    have hp13 : p≠13 := (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).1
    exact square61 pp hp13 h1 (hg0 p (hi hp)) pad
  have hu := hu' I (Finset.Subset.refl I)
  obtain ⟨p,F,h,hp,hF,hh,hc⟩ := cell61 (a:=a) (s:=s) (D:=J) (t:=t) (f:=g)
    hfour (fun p hp => hg0 p (hJ hp)) (by
      intro p hp
      refine ⟨Nat.prime_of_mem_primeFactors (hJ hp),d.odd_s.of_dvd_nat
        (Nat.dvd_of_mem_primeFactors (hJ hp)),(d.small p (hJ hp)).1,hJ4 p hp,?_⟩
      rw [← hJ4 p hp]
      exact hg p)
  let H := ∏ r ∈ J, g r
  let B := ∏ r ∈ J, 61^(t r)
  have hcc : B^17*h^45 ≤ F^18*H^57 := by
    calc
      _ = B^17*h^38*h^7 := by ring
      _ ≤ F^18*H^50*H^7 := Nat.mul_le_mul hc (Nat.pow_le_pow_left hh _)
      _ = _ := by ring
  refine ⟨p,F,h,hp,?_,?_,?_⟩
  · rw [hweight]
    have hpos : 0<∏ p ∈ I, 61^(t p) := Finset.prod_pos (fun _ _ => pow_pos d.pq.pos _)
    exact (hF.trans (Nat.le_mul_of_pos_left _ hpos)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  · intro pp hd'
    rw [hsplit] at hd'
    rcases pp.dvd_mul.mp hd' with h39|hpG
    · left
      rw [show (39:ℕ) = 3*13 by decide] at h39
      rcases pp.dvd_mul.mp h39 with h3|h13
      · exact (Nat.le_of_dvd (by decide) h3).trans (by decide)
      exact Nat.le_of_dvd (by decide) h13
    right
    rcases pp.dvd_mul.mp hpG with hd2|hd4
    · right
      obtain ⟨r,hr,hpr⟩ := (pp.prime.dvd_finsetProd_iff _).mp hd2
      have hrd : r ∈ D := hi hr
      have pr := Nat.prime_of_mem_primeFactors hrd
      have he : s.factorization r=2 := (Finset.mem_filter.mp hr).2
      have h1 : sig (r^2)=61^(t r)*g r := by rw [← he];exact hg r
      have hr' : Cell a 61 s 2 r (61^(t r)) (g r) :=
        ⟨pow_pos d.pq.pos _,hg0 r hrd,.inr ⟨pr,d.odd_s.of_dvd_nat
          (Nat.dvd_of_mem_primeFactors hrd),(d.small r hrd).1,he,⟨_,rfl⟩,h1⟩⟩
      have hne : r≠p := by
        intro h0
        subst r
        rcases hp.src with hh0|hh0
        · exact pp.ne_one hh0.1
        have := hh0.2.2.2.1
        omega
      refine ⟨r,pr,hne,hr'.dvd,?_⟩
      have h1' := remove61 (Nat.le_of_dvd (hg0 r hrd) hpr) (hr'.val_le (by decide))
        (hu' (I.erase r) (Finset.erase_subset _ _))
      rw [Finset.mul_prod_erase I (fun r => 61^(t r)) hr,Finset.mul_prod_erase I g hr] at h1'
      rw [hweight,hsplit]
      have h2 := paid61 h1' hcc
      apply le_trans _ h2
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos hp.hg _))
    left
    have hH := Nat.le_of_dvd (hp.hg.trans_le hh) hd4
    have hcc' : B^17*p^7 ≤ F^18*H^57 := by
      calc
        _ ≤ B^17*h^38*H^7 := Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (pow_pos hp.hg _))
          (Nat.pow_le_pow_left hH _)
        _ ≤ F^18*H^50*H^7 := Nat.mul_le_mul_right _ hc
        _ = _ := by ring
    rw [hweight,hsplit]
    exact small61 hu hcc'
  rw [hweight,hsplit]
  exact small61 hu hcc

lemma peak61 (d : Data a b c 61 e s) (u : Budget a b 61 s α β i L G j)
    (hd : b ∣ row a ∨ a ∣ row b)
    :
    ∃ p F h, Cell a 61 s 4 p F h ∧ F ≤ weight 61 s ∧
      2^1113*(weight 61 s)^17*h^45 ≤ F^18*(61^3*G)^57 := by
  obtain ⟨p,F,h,hp,hF,_,hc⟩ := origin61 d u hd
  exact ⟨p,F,h,hp,hF,hc⟩

end Empty.Wheel
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
namespace Empty.Wheel
variable {a b c e s α β i L G j F h p Y D Z : ℕ}

set_option maxHeartbeats 950000 in
lemma local_power (hp : p.Prime) (hpa : p<a) (hd : 0<D)
    (hr : sig (p^4)=F*h) (hf : F*h ≤ 2*p^4) (hw : Y=F*D)
    (he : p^4 ∣ Y+j) (haj : 2*a*j ≤ 5*Y) : F^5*h ≤ 2^13*Y^4 := by
  have hs : p^4+p^3+p^2+p+1=F*h := by
    rw [← hr,sig_pp hp]
    simp [Finset.sum_range_succ]
    ring
  have hv : p^4 ∣ (p^3+p^2+p+1)*D+h*j := by
    apply (Nat.dvd_add_right (dvd_mul_right (p^4) D)).mp
    rw [show p^4*D+((p^3+p^2+p+1)*D+h*j)=h*(Y+j) by rw [hw];linarith only [congrArg (fun x => x*D) hs]]
    exact dvd_mul_of_dvd_right he _
  have hpos := hp.pos
  have hpd : h*j ≤ 5*p^3*D := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<2*p by positivity)
    rw [hw] at haj
    linarith only [Nat.mul_le_mul_right h haj,Nat.mul_le_mul_right (5*D) hf,
      Nat.mul_le_mul_right (2*h*j) hpa.le]
  have ht : p^3+p^2+p+1 ≤ 2*p^3 := by
    have h0 := hp.two_le
    linarith only [h0,Nat.mul_le_mul_left p h0,Nat.mul_le_mul_left (p^2) h0]
  have h1 := Nat.le_of_dvd (show 0<(p^3+p^2+p+1)*D+h*j by positivity) hv
  have h2 : p ≤ 8*D := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hpos 3)
    linarith only [h1,hpd,Nat.mul_le_mul_right D ht,Nat.zero_le (p^3*D)]
  calc
    _ = F*h*F^4 := by ring
    _ ≤ (2*p^4)*F^4 := Nat.mul_le_mul_right _ hf
    _ ≤ (2*(8*D)^4)*F^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _))
    _ = _ := by rw [hw];ring

private lemma full_power {d : ℕ} (hy : 0<Y) (hd : 0<d)
    (hz : d^28 ≤ Z) (hf : F ≤ Z^4 ∨ F^5 ≤ d^13*Y^4)
    (hc : d^1113*Y^17 ≤ F^18*Z^57) :
    d^5331*Y^13 ≤ Z^285 := by
  rcases hf with h|h
  · calc
      _ ≤ d^4218*(d^1113*Y^17) := by
        rw [← mul_assoc,← pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy (by decide))
      _ ≤ Z^156*((Z^4)^18*Z^57) := Nat.mul_le_mul
        ((Nat.pow_le_pow_right hd (by decide : 4218 ≤ 28*156)).trans (by
          rw [pow_mul];exact Nat.pow_le_pow_left hz _))
        (hc.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)))
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ (show 0<d^234*Y^72 by positivity)
  calc
    _ = (d^1113*Y^17)^5 := by ring
    _ ≤ (F^18*Z^57)^5 := Nat.pow_le_pow_left hc _
    _ = (F^5)^18*Z^285 := by ring
    _ ≤ (d^13*Y^4)^18*Z^285 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
    _ = _ := by ring

set_option maxHeartbeats 1400000 in
lemma power61 (d : Data a b c 61 e s) (u : Budget a b 61 s α β i L G j)
    (hd : b ∣ row a ∨ a ∣ row b) (hz : 2^60 ≤ 61^3*G) :
    2^5331*(weight 61 s)^13 ≤ (61^3*G)^285 := by
  obtain ⟨p,F,h,hp,hF,hcost⟩ := peak61 d u hd
  apply full_power d.weight_pos (by decide) ((by decide : (2:ℕ)^28 ≤ 2^60).trans hz) _
    ((Nat.le_mul_of_pos_right _ (pow_pos hp.hg _)).trans hcost)
  rcases hp.src with hv|⟨pp,_,hpa,_,⟨t,hx⟩,hr⟩
  · left
    rw [hv.2.1]
    exact Nat.succ_le_of_lt (pow_pos (by omega) _)
  by_cases h : p ∣ G
  · left
    apply ((Nat.le_mul_of_pos_right _ hp.hg).trans (hp.val_le (by decide))).trans
    rw [mul_pow]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (Nat.le_of_dvd u.hg h) _)
  right
  have hw : weight 61 s=61^((sig s).factorization 61+1) := by rw [pow_succ']
  have hf : F ∣ weight 61 s := by
    rw [hw,hx] at hF ⊢
    exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right d.pq.one_lt).mp hF)
  obtain ⟨D,hD⟩ := hf
  have h0 := d.weight_pos
  have hd : 0<D := Nat.pos_of_ne_zero (by intro h;rw [hD,h,mul_zero] at h0;omega)
  have he : p^4 ∣ weight 61 s+j := by
    apply ((pp.coprime_iff_not_dvd.mpr h).pow_left 4).dvd_of_dvd_mul_left
    rw [u.hbal]
    exact dvd_mul_of_dvd_right hp.dvd _
  exact (Nat.le_mul_of_pos_right _ hp.hg).trans
    (local_power pp hpa hd hr (hp.val_le (by decide)) hD he u.haj)

end Empty.Wheel
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux SmallRows
namespace Empty.Wheel
variable {a b c e s α β i L G j : ℕ}

set_option maxHeartbeats 1000000 in
lemma gate61 (d : Data a b c 61 e s) (u : Budget a b 61 s α β i L G j)
    (hd : b ∣ row a ∨ a ∣ row b) (hz : 2^60 ≤ 61^3*G) :
    ∃ F h, 0<F ∧ 0<h ∧ 2^1113*(weight 61 s)^17*h^45 ≤ F^18*(61^3*G)^57 ∧
      (2^67*F ≤ (61^3*G)^4 ∨ F^9 ≤ 2^19*(weight 61 s)^4 ∨ F*a ≤ 16*weight 61 s*h ∨
      F^3*a^4 ≤ 2^9*(weight 61 s)^4*h ∧ a^20 ≤ 2^99*(weight 61 s)^11*h^14) := by
  obtain ⟨p,F,h,hp,hF,hcost⟩ := peak61 d u hd
  refine ⟨F,h,hp.hx,hp.hg,hcost,?_⟩
  by_cases hv : F ≤ 2^15
  · exact .inl ((Nat.mul_le_mul_left _ hv).trans ((by decide : (2:ℕ)^67*2^15 ≤ (2^60)^4).trans
      (Nat.pow_le_pow_left hz _)))
  rcases hp.src with h0|⟨pp,_,_,_,⟨i,hi⟩,hr⟩
  · have := h0.2.1
    omega
  by_cases hd' : p ∣ G
  · left
    have ht := (Nat.le_mul_of_pos_right _ hp.hg).trans (hp.val_le (by decide))
    calc
      _ ≤ 2^67*(2*p^4) := Nat.mul_le_mul_left _ ht
      _ = (2^67*2)*p^4 := by ring
      _ ≤ ((61:ℕ)^3)^4*G^4 := Nat.mul_le_mul (by decide)
        (Nat.pow_le_pow_left (Nat.le_of_dvd u.hg hd') _)
      _ = _ := by rw [mul_pow]
  right
  have he : p^4 ∣ weight 61 s+j := by
    apply ((pp.coprime_iff_not_dvd.mpr hd').pow_left 4).dvd_of_dvd_mul_left
    rw [u.hbal]
    exact dvd_mul_of_dvd_right hp.dvd _
  have hw : weight 61 s=61^((sig s).factorization 61+1) := by rw [pow_succ']
  exact half_four d.pq u.h.hq pp hp.hg hr hi hw hF (lt_of_not_ge hv)
    he u.haj u.hj u.hjq

end Empty.Wheel
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux PairBudget
namespace Empty.Wheel.Cap
open Outside Grid

variable {u v : Exp}

private lemma project {s : Mix} {p t : Exp} (hu : ∀ r, 0 < val u r)
    (hv : ∀ r, 0 < val v r) (d : ℕ) (h : Valid u v s) (h1 : Drops s)
    (h2 : enough p t s.p s.t d) : PairBudget.cmp u p t := by
  apply PairBudget.finish (d+1) _ hu (i:=s.p) (j:=s.t) _ (Nat.succ_pos d) h2
  apply Nat.le_of_mul_le_mul_right _ (hv s.j)
  have he := congrArg (val v) h1
  rw [val_add] at he
  exact (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_right _ (hv _)).trans_eq he.symm)).trans h


def rowOne : List Packed.Row := [(⟨258,258,0,0,377,645,0,16233⟩,⟨0,0,1022,1022,0,0,0,0⟩),
  (⟨1026,1026,0,0,1593,2565,0,67725⟩,⟨0,0,4158,4158,0,0,0,0⟩),
  (⟨240,114,0,0,107,285,0,7287⟩,⟨0,0,392,392,0,0,0,0⟩),
  (⟨846,342,0,0,195,855,0,22239⟩,⟨0,0,1050,1050,0,0,0,0⟩)]
def rowTwo : List Packed.Row := [(⟨258,258,0,0,377,645,0,16233⟩,⟨0,0,1022,1022,0,0,0,0⟩),
  (⟨1026,1026,0,0,1593,2565,0,67725⟩,⟨0,0,4158,4158,0,0,0,0⟩),
  (⟨240,114,0,0,107,285,0,7287⟩,⟨0,0,392,392,0,0,0,0⟩),
  (⟨28224,4788,0,0,0,11970,0,230265⟩,⟨0,0,5691,5691,6279,0,0,0⟩)]

structure Claim (u : Exp) : Prop where
  one : options u rowOne
  two : options u rowTwo

variable {a b c e q s α β i L G j T : ℕ}

def aux (q G F h : ℕ) : Exp := ⟨q,G,F,h,1,1,1,1⟩

private lemma price {F h : ℕ} (d : Budget a b q s α β i L G j) :
    Valid (Grid.params a b q α β i T L) (aux q G F h) drow := by
  have hm := (lt_of_not_ge d.limit).le
  rw [mul_pow (q^3) G,← pow_mul q 3 7] at hm
  simpa only [Valid,drow,empty,val,Grid.params,aux,pow_zero,pow_one,one_mul,mul_one,
    show (3:ℕ)*7=21 by decide,mul_comm,mul_left_comm,mul_assoc] using hm

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma claim13 (u : Budget a b 13 s α β i L G j)
    (hc : (weight 13 s)^23 ≤ 13^46*G^77)
    (hu : ∀ t, 0 < val (Grid.params a b 13 α β i T L) t)
    (bad : ¬ (13^α)^7*(13^β)^7 ≤ 2^420*a^2*b^2*(13^i)^2*L^5) :
    Claim (Grid.params a b 13 α β i T L) := by
  let P := Grid.params a b 13 α β i T L
  let Q := aux 13 G 1 1
  have hv : ∀ t, 0 < val Q t := by
    intro t
    have := u.hg
    simp only [Q,aux,val]
    positivity
  have hx : Valid P Q ⟨⟨0,0,0,0,23,0,0,0⟩,⟨0,0,23,23,0,0,0,0⟩,
      empty,⟨46,77,0,0,0,0,0,0⟩⟩ := by
    have hm := Nat.mul_le_mul_right ((13^α)^23*(13^β)^23) hc
    simpa only [Valid,empty,P,Q,Grid.params,aux,val,pow_zero,one_mul,mul_one,u.hI,mul_pow,
      mul_assoc,mul_comm,mul_left_comm] using hm
  have hb : Valid P Q ⟨⟨2,2,0,0,2,5,0,420⟩,⟨0,0,7,7,0,0,0,0⟩,empty,empty⟩ := by
    simpa only [Valid,empty,P,Q,Grid.params,aux,val,pow_zero,one_mul,mul_one,
      mul_assoc,mul_comm,mul_left_comm] using (lt_of_not_ge bad).le
  have hd : Valid P Q drow := price u
  have ht : PairBudget.cmp P ⟨258,258,0,0,377,645,0,16233⟩ ⟨0,0,1022,1022,0,0,0,0⟩ :=
    project hu hv 22 (((hx.byNat 119).plus (hd.byNat 1309)).plus (hb.byNat 1658)) rfl rfl
  exact ⟨.inl ht,.inl ht⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3800000 in
lemma claim61 (d : Data a b c 61 e s) (u : Budget a b 61 s α β i L G j)
    (hd : b ∣ row a ∨ a ∣ row b) (hz : 2^60 ≤ 61^3*G)
    (hu : ∀ t, 0 < val (Grid.params a b 61 α β i T L) t)
    (bad : ¬ (61^α)^7*(61^β)^7 ≤ 2^420*a^2*b^2*(61^i)^2*L^5) :
    Claim (Grid.params a b 61 α β i T L) := by
  obtain ⟨F,h,hF,hh,hcost,opts⟩ := gate61 d u hd hz
  let P := Grid.params a b 61 α β i T L
  let Q := aux 61 G F h
  have hv : ∀ t, 0 < val Q t := by
    intro t
    have := u.hg
    simp only [Q,aux,val]
    positivity
  have hcost' : Valid P Q ⟨⟨0,0,0,0,17,0,0,1113⟩,⟨0,0,17,17,0,0,0,0⟩,
      ⟨0,0,0,45,0,0,0,0⟩,⟨171,57,18,0,0,0,0,0⟩⟩ := by
    have hm := Nat.mul_le_mul_right ((61^α)^17*(61^β)^17) hcost
    simpa only [Valid,empty,P,Q,Grid.params,aux,val,pow_zero,one_mul,mul_one,u.hI,mul_pow,
      ← pow_mul 61 3 57,show (3:ℕ)*57=171 by decide,
      mul_assoc,mul_comm,mul_left_comm] using hm
  have hp : Valid P Q drow := price u
  have hc := (hcost'.byNat 7).plus (hp.byNat 57)
  rcases opts with hs|hs|hs|⟨hs,hl⟩
  · have hv1 : Valid P Q ⟨⟨0,0,0,0,0,0,0,67⟩,empty,
        ⟨0,0,1,0,0,0,0,0⟩,⟨12,4,0,0,0,0,0,0⟩⟩ := by
      simpa only [Valid,empty,P,Q,Grid.params,aux,val,pow_zero,pow_one,one_mul,mul_one,mul_pow,
        ← pow_mul 61 3 4,show (3:ℕ)*4=12 by decide,
        mul_assoc,mul_comm,mul_left_comm] using hs
    have ht : PairBudget.cmp P ⟨258,258,0,0,377,645,0,16233⟩ ⟨0,0,1022,1022,0,0,0,0⟩ :=
      project hu hv 0 ((hc.plus (hv1.byNat 126)).plus (hp.byNat 72)) rfl rfl
    exact ⟨.inl ht,.inl ht⟩
  · have hv1 : Valid P Q ⟨⟨0,0,4,4,0,0,0,0⟩,⟨0,0,0,0,4,0,0,19⟩,⟨0,0,9,0,0,0,0,0⟩,empty⟩ := by
      have hm := Nat.mul_le_mul_right ((61^α)^4*(61^β)^4) hs
      simpa only [Valid,empty,P,Q,Grid.params,aux,val,pow_zero,one_mul,mul_one,u.hI,mul_pow,
        mul_assoc,mul_comm,mul_left_comm] using hm
    have ht : PairBudget.cmp P ⟨1026,1026,0,0,1593,2565,0,67725⟩ ⟨0,0,4158,4158,0,0,0,0⟩ :=
      project hu hv 0 ((hc.byNat 9).plus (hv1.byNat 126)) rfl rfl
    exact ⟨.inr (.inl ht),.inr (.inl ht)⟩
  · have hv1 : Valid P Q ⟨⟨1,0,1,1,0,0,0,0⟩,⟨0,0,0,0,1,0,0,4⟩,
        ⟨0,0,1,0,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩⟩ := by
      have hm := Nat.mul_le_mul_right (61^α*61^β) hs
      simpa only [Valid,empty,P,Q,Grid.params,aux,val,pow_zero,pow_one,one_mul,mul_one,u.hI,
        show (2:ℕ)^4=16 by decide,mul_assoc,mul_comm,mul_left_comm] using hm
    have ht : PairBudget.cmp P ⟨240,114,0,0,107,285,0,7287⟩ ⟨0,0,392,392,0,0,0,0⟩ :=
      project hu hv 0 (hc.plus (hv1.byNat 126)) rfl rfl
    exact ⟨.inr (.inr (.inl ht)),.inr (.inr (.inl ht))⟩
  have hv1 : Valid P Q ⟨⟨4,0,4,4,0,0,0,0⟩,⟨0,0,0,0,4,0,0,9⟩,
      ⟨0,0,3,0,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩⟩ := by
    have hm := Nat.mul_le_mul_right ((61^α)^4*(61^β)^4) hs
    simpa only [Valid,empty,P,Q,Grid.params,aux,val,pow_zero,pow_one,one_mul,mul_one,u.hI,mul_pow,
      mul_assoc,mul_comm,mul_left_comm] using hm
  have hv2 : Valid P Q ⟨⟨20,0,11,11,0,0,0,0⟩,⟨0,0,0,0,11,0,0,99⟩,
      empty,⟨0,0,0,14,0,0,0,0⟩⟩ := by
    have hm := Nat.mul_le_mul_right ((61^α)^11*(61^β)^11) hl
    simpa only [Valid,empty,P,Q,Grid.params,aux,val,pow_zero,one_mul,mul_one,u.hI,mul_pow,
      mul_assoc,mul_comm,mul_left_comm] using hm
  have ht := (hc.byNat 3).plus (hv1.byNat 126)
  exact ⟨.inr (.inr (.inr (project hu hv 0 ht rfl rfl))),
    .inr (.inr (.inr (project hu hv 0 ((ht.byNat 14).plus (hv2.byNat 819)) rfl rfl)))⟩

end Empty.Wheel.Cap
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
namespace Empty.Wheel
variable {a b c e s α β i L G j F h p Y D X R U M T Z m n : ℕ}

private lemma poly4_le {x y B : ℕ} (hx : x ≤ B) (hy : y ≤ B) :
    x^4+x^3*y+x^2*y^2+x*y^3+y^4 ≤ 5*B^4 := by
  linarith only [Nat.pow_le_pow_left hx 4,Nat.pow_le_pow_left hy 4,
    Nat.mul_le_mul (Nat.pow_le_pow_left hx 3) hy,Nat.mul_le_mul hx (Nat.pow_le_pow_left hy 3),
    Nat.mul_le_mul (Nat.pow_le_pow_left hx 2) (Nat.pow_le_pow_left hy 2)]

set_option maxHeartbeats 1400000 in
lemma small_norm {h' : ℕ} (hd : 0<D) (hdv : D^2 ∣ F) (hm : 0<m)
    (h : m*p=D+n) (hr : p^4+p^3+p^2+p+1 = F*h') {B : ℕ} (hn : n ≤ B) (hm' : m ≤ B) :
    D ≤ 15*B^3 := by
  let C := n^4+n^3*m+n^2*m^2+n*m^3+m^4
  let E := 4*n^3+3*n^2*m+2*n*m^2+m^3
  have ht : D^2 ∣ C+D*E := by
    have h1 := dvd_mul_of_dvd_left (hdv.trans (dvd_mul_right _ h')) (m^4)
    apply (Nat.dvd_add_left (dvd_mul_right (D^2)
      (D^2+4*D*n+6*n^2+D*m+3*n*m+m^2))).mp
    rw [show C+D*E+D^2*(D^2+4*D*n+6*n^2+D*m+3*n*m+m^2)=F*h'*m^4 by
      unfold C E
      rw [← hr]
      calc
        _ = (D+n)^4+(D+n)^3*m+(D+n)^2*m^2+(D+n)*m^3+m^4 := by ring
        _ = _ := by rw [← h];ring]
    exact h1
  have hc : D ∣ C := (Nat.dvd_add_left (dvd_mul_right _ _)).mp
    ((dvd_pow_self D (by decide : 2≠0)).trans ht)
  obtain ⟨V,hV⟩ := hc
  have hd' : D ∣ V+E := by
    rw [hV,← mul_add,sq] at ht
    exact (Nat.mul_dvd_mul_iff_left hd).mp ht
  have hB := hm.trans_le hm'
  rcases le_total D B with h0|h0
  · exact h0.trans ((show B ≤ B^3 by
      simpa using Nat.pow_le_pow_right hB (by decide : 1 ≤ 3)).trans (Nat.le_mul_of_pos_left _ (by decide)))
  have hV' : V ≤ 5*B^3 := by
    apply Nat.le_of_mul_le_mul_left _ hB
    have hC : C ≤ 5*B^4 := poly4_le hn hm'
    linarith only [Nat.mul_le_mul_right V h0,hV,hC]
  have hE : E ≤ 10*B^3 := by
    unfold E
    linarith only [Nat.pow_le_pow_left hn 3,Nat.pow_le_pow_left hm' 3,
      Nat.mul_le_mul (Nat.pow_le_pow_left hn 2) hm',Nat.mul_le_mul hn (Nat.pow_le_pow_left hm' 2)]
  have h0 := Nat.le_of_dvd (show 0<V+E by unfold E;positivity) hd'
  omega

set_option maxHeartbeats 1100000 in
private lemma norm_coeffs (pp : p.Prime) (hpa : p<a) (hd : 0<D)
    (hr : p^4+p^3+p^2+p+1=F*h) (hf : F*h ≤ 2*p^4) (hw : Y=F*D)
    (he : p^4 ∣ Y+j) (haj : 2*a*j ≤ 5*Y) :
    ∃ m n, 0<m ∧ m*p=D+n ∧ m*p ≤ 8*D ∧ n*p*a ≤ 2*D*a+5*D*p^2 := by
  have hp := pp.pos
  have h2 := pp.two_le
  have hv : p^4 ∣ (p^3+p^2+p+1)*D+h*j := by
    apply (Nat.dvd_add_right (dvd_mul_right (p^4) D)).mp
    rw [show p^4*D+((p^3+p^2+p+1)*D+h*j)=h*(Y+j) by
      rw [hw];linarith only [congrArg (fun x => x*D) hr]]
    exact dvd_mul_of_dvd_right he _
  obtain ⟨m,hm⟩ := hv
  have hm0 : 0<m := Nat.pos_of_ne_zero (by
    intro he0
    have : 0<(p^3+p^2+p+1)*D+h*j := by positivity
    rw [hm,he0,mul_zero] at this
    omega)
  have hh : h*j*a ≤ 5*D*p^4 := by
    rw [hw] at haj
    linarith only [Nat.mul_le_mul_right h haj,Nat.mul_le_mul_right (5*D) hf]
  have hv : D ≤ m*p := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hp 3)
    linarith only [hm,Nat.zero_le ((p^2+p+1)*D+h*j)]
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hv
  refine ⟨m,n,hm0,hn,?_,?_⟩
  · have ht : p^3+p^2+p+1 ≤ 2*p^3 := by
      linarith only [h2,Nat.mul_le_mul_left p h2,Nat.mul_le_mul_left (p^2) h2]
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hp 4)
    linarith only [congrArg (fun x => x*p) hm,Nat.mul_le_mul_right (D*p) ht,
      hh,Nat.mul_le_mul_right (h*j) hpa.le,Nat.zero_le (p^4*D)]
  have ht : p^2+p+1 ≤ 2*p^2 := by linarith only [h2,Nat.mul_le_mul_left p h2]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hp 2)
  linarith only [congrArg (fun x => x*a) hm,congrArg (fun x => x*(a*p^3)) hn,
    Nat.mul_le_mul_right (D*a) ht,hh]

set_option maxHeartbeats 1300000 in
lemma norm_local (pp : p.Prime) (hpa : p<a) (hh : 0<h) (hd : 0<D) (hdf : D^2 ∣ F)
    (hr : p^4+p^3+p^2+p+1=F*h) (hf : F*h ≤ 2*p^4) (hw : Y=F*D)
    (he : p^4 ∣ Y+j) (haj : 2*a*j ≤ 5*Y) :
    F^11 ≤ 2^55*Y^8 ∨ F^5*a^12 ≤ 2^52*Y^8*h^3 := by
  have hp := pp.pos
  obtain ⟨m,n,hm,hn,hm',hn'⟩ := norm_coeffs pp hpa hd hr hf hw he haj
  let B := max n m
  have hB : D ≤ 15*B^3 := small_norm hd hdf hm hn hr (le_max_left _ _) (le_max_right _ _)
  rcases le_total (p^2) a with h|hpa2
  · left
    have hb : B*p ≤ 8*D := by
      rcases le_total n m with hnm|hnm
      · unfold B;rw [max_eq_right hnm];exact hm'
      unfold B;rw [max_eq_left hnm]
      apply Nat.le_of_mul_le_mul_right _ (hp.trans hpa)
      linarith only [hn',Nat.mul_le_mul_left (5*D) h,Nat.zero_le (D*a)]
    have h3 : p^3 ≤ 2^13*D^2 := by
      apply Nat.le_of_mul_le_mul_left _ hd
      linarith only [Nat.mul_le_mul_right (p^3) hB,Nat.pow_le_pow_left hb 3,Nat.zero_le (D^3)]
    calc
      _ = F^8*F^3 := by ring
      _ ≤ F^8*(2*p^4)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        ((Nat.le_mul_of_pos_right _ hh).trans hf) _)
      _ = 8*F^8*(p^3)^4 := by ring
      _ ≤ 8*F^8*(2^13*D^2)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)
      _ = _ := by rw [hw];ring
  right
  have hb : B*a ≤ 8*D*p := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rcases le_total n m with hnm|hnm
    · unfold B;rw [max_eq_right hnm]
      linarith only [Nat.mul_le_mul_right a hm',Nat.mul_le_mul_left (8*D) hpa2]
    unfold B;rw [max_eq_left hnm]
    linarith only [hn',Nat.mul_le_mul_left (2*D) hpa2,Nat.zero_le (D*p^2)]
  have h3 : a^3 ≤ 2^13*D^2*p^3 := by
    apply Nat.le_of_mul_le_mul_left _ hd
    linarith only [Nat.mul_le_mul_right (a^3) hB,Nat.pow_le_pow_left hb 3,Nat.zero_le (D^3*p^3)]
  have h4 : p^4 ≤ F*h := by omega
  calc
    _ = F^5*(a^3)^4 := by ring
    _ ≤ F^5*(2^13*D^2*p^3)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)
    _ = 2^52*F^5*D^8*(p^4)^3 := by ring
    _ ≤ 2^52*F^5*D^8*(F*h)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 _)
    _ = _ := by rw [hw];ring

set_option maxHeartbeats 1300000 in
private lemma norm_total {d : ℕ} (hd : 0<d) (hy : 0<Y) (hh : 0<h)
    (hz : d^60 ≤ Z) (hcost : d^1113*Y^17*h^45 ≤ F^18*Z^57)
    (hb : F ≤ Z^4 ∨ F^11 ≤ d^55*Y^8 ∨ F^5*a^12 ≤ d^52*Y^8*h^3) :
    d^11253*Y^43 ≤ Z^627 ∨ d^4629*a^216 ≤ Y^59*Z^285 := by
  have hc := (Nat.le_mul_of_pos_right _ (pow_pos hh 45)).trans hcost
  rcases hb with h|h|hsmall
  · left
    calc
      _ ≤ d^7914*(d^1113*Y^17)^3 := by
        rw [mul_pow,← pow_mul,← pow_mul,← mul_assoc,← pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy (by decide))
      _ ≤ Z^240*(F^18*Z^57)^3 := Nat.mul_le_mul
        ((Nat.pow_le_pow_right hd (by decide : 7914 ≤ 60*240)).trans (by
          rw [pow_mul];exact Nat.pow_le_pow_left hz _)) (Nat.pow_le_pow_left hc _)
      _ ≤ Z^240*((Z^4)^18*Z^57)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)) _)
      _ = _ := by ring
  · left
    apply Nat.le_of_mul_le_mul_right _ (show 0<d^990*Y^144 by positivity)
    calc
      _ = (d^1113*Y^17)^11 := by ring
      _ ≤ (F^18*Z^57)^11 := Nat.pow_le_pow_left hc _
      _ = (F^11)^18*Z^627 := by ring
      _ ≤ (d^55*Y^8)^18*Z^627 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
      _ = _ := by ring
  right
  apply Nat.le_of_mul_le_mul_right _ (show 0<d^936*Y^85*h^225 by positivity)
  calc
    _ = (d^1113*Y^17*h^45)^5*a^216 := by ring
    _ ≤ (F^18*Z^57)^5*a^216 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcost _)
    _ = (F^5*a^12)^18*Z^285 := by ring
    _ ≤ (d^52*Y^8*h^3)^18*Z^285 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsmall _)
    _ = d^936*Y^144*h^54*Z^285 := by ring
    _ ≤ d^936*Y^144*h^225*Z^285 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hh (by decide)))
    _ = _ := by ring

set_option maxHeartbeats 1300000 in
lemma norm61 (d : Data a b c 61 e s) (u : Budget a b 61 s α β i L G j)
    (hd : b ∣ row a ∨ a ∣ row b) (hz : 2^60 ≤ 61^3*G) :
    2^11253*(weight 61 s)^43 ≤ (61^3*G)^627 ∨
    2^4629*a^216 ≤ (weight 61 s)^59*(61^3*G)^285 := by
  obtain ⟨p,F,h,hp,hF,hcost⟩ := peak61 d u hd
  apply norm_total (by decide) d.weight_pos hp.hg hz hcost
  rcases hp.src with hv|⟨pp,_,hpa,_,⟨t,hx⟩,hr⟩
  · left
    rw [hv.2.1]
    exact Nat.succ_le_of_lt (pow_pos (by omega) _)
  by_cases hpg : p ∣ G
  · left
    apply ((Nat.le_mul_of_pos_right _ hp.hg).trans (hp.val_le (by decide))).trans
    rw [mul_pow]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (Nat.le_of_dvd u.hg hpg) _)
  right
  let w := (sig s).factorization 61+1
  have hw : weight 61 s=61^w := by unfold w;rw [pow_succ']
  have htw : t ≤ w := (Nat.pow_le_pow_iff_right d.pq.one_lt).mp (by rwa [← hx,← hw])
  let D := 61^(w-t)
  have hD : weight 61 s=F*D := by unfold D;rw [hw,hx,← pow_add,Nat.add_sub_of_le htw]
  have hd0 : 0<D := pow_pos d.pq.pos _
  rcases le_total t ((w-t)*2) with ht|ht
  · left
    have h2 : F ≤ D^2 := by unfold D;rw [hx,← pow_mul];exact Nat.pow_le_pow_right d.pq.pos ht
    calc
      _ = F^8*F^3 := by ring
      _ ≤ F^8*(D^2)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
      _ ≤ F^8*D^8 := Nat.mul_le_mul_left _ (by
        rw [← pow_mul];exact Nat.pow_le_pow_right hd0 (by decide))
      _ ≤ _ := by rw [hD,mul_pow];exact Nat.le_mul_of_pos_left _ (by positivity)
  have hdf : D^2 ∣ F := by unfold D;rw [hx,← pow_mul];exact pow_dvd_pow _ ht
  have he : p^4 ∣ weight 61 s+j := by
    apply ((pp.coprime_iff_not_dvd.mpr hpg).pow_left 4).dvd_of_dvd_mul_left
    rw [u.hbal]
    exact dvd_mul_of_dvd_right hp.dvd _
  have hs : p^4+p^3+p^2+p+1=F*h := by
    rw [← hr,sig_pp pp]
    simp [Finset.sum_range_succ]
    ring
  exact norm_local pp hpa hp.hg hd0 hdf hs (hp.val_le (by decide)) hD he u.haj

end Empty.Wheel
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux.Empty.Wheel
variable {p F h U M I A B Y Z G T L i t E N K d : ℕ}

private lemma slotMore_one (pp : p.Prime) (h0 : G < p)
    (hg : 0<G) (hu : 0<U) (hm : 0<M) (ht : 0<T)
    (hp : p^4 ∣ G*(U*M*T)) (h1 : ¬ p^2 ∣ U) (h2 : ¬ p^3 ∣ M) :
    p ∣ T := by
  have hv := (pp.pow_dvd_iff_le_factorization (show G*(U*M*T)≠0 by positivity)).mp hp
  rw [Nat.factorization_mul hg.ne' (show U*M*T≠0 by positivity),
    Nat.factorization_mul (show U*M≠0 by positivity) ht.ne',
    Nat.factorization_mul hu.ne' hm.ne',Finsupp.add_apply,Finsupp.add_apply,
    Finsupp.add_apply] at hv
  have hG : ¬1 ≤ G.factorization p := by
    intro h
    have := Nat.le_of_dvd hg ((pp.pow_dvd_iff_le_factorization hg.ne').mpr h)
    rw [pow_one] at this
    omega
  have hU : ¬2 ≤ U.factorization p :=
    fun h => h1 ((pp.pow_dvd_iff_le_factorization hu.ne').mpr h)
  have hM : ¬3 ≤ M.factorization p :=
    fun h => h2 ((pp.pow_dvd_iff_le_factorization hm.ne').mpr h)
  simpa only [pow_one] using
    ((pp.pow_dvd_iff_le_factorization ht.ne').mpr (by omega : 1 ≤ T.factorization p))

lemma slotMore_cube (hr : p^4+p^3+p^2+p+1=F*h) :
    ∃ v, (F*h)^3=1+p*v := by
  let W := p^3+p^2+p+1
  have hw : F*h=1+p*W := by rw [← hr];unfold W;ring
  exact ⟨3*W+3*p*W^2+p^2*W^3,by rw [hw];ring⟩

set_option maxHeartbeats 1100000 in
private lemma slotMore_norm {V : ℕ} (he : E^2 ∣ F)
    (hr : p^4+p^3+p^2+p+1=F*h) (hk : 1+E*V=p*K) (hv : 0<V) (hE : 0<E) :
    E ≤ 15*V*K^3 := by
  let A := K^4+K^3+K^2+K+1
  let B := K^3+2*K^2+3*K+4
  let W := 6+4*E*V+(E*V)^2+K*(3+E*V)+K^2
  have hK : 0<K := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hk;omega)
  have hx : E^2 ∣ A+E*V*B := by
    apply (Nat.dvd_add_left (dvd_mul_right (E^2) (V^2*W))).mp
    rw [show A+E*V*B+E^2*(V^2*W)=F*h*K^4 by
      rw [← hr]
      unfold A B W
      calc
        _ = (1+E*V)^4+(1+E*V)^3*K+(1+E*V)^2*K^2+(1+E*V)*K^3+K^4 := by ring
        _ = _ := by rw [hk];ring]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left he _) _
  have h1 : E ∣ A := (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right E V) B)).mp
    ((dvd_pow_self E (by decide : 2 ≠ 0)).trans hx)
  obtain ⟨R,hR⟩ := h1
  have h2 : E ∣ R+V*B := by
    rw [hR,mul_assoc E V B,← mul_add,sq] at hx
    exact (Nat.mul_dvd_mul_iff_left hE).mp hx
  have ha : A ≤ 5*K^4 := by
    unfold A
    have hu := Nat.pow_le_pow_right hK (by decide : 1 ≤ 4)
    rw [pow_one] at hu
    linarith only [hu,hK,Nat.pow_le_pow_right hK (by decide : 3 ≤ 4),
      Nat.pow_le_pow_right hK (by decide : 2 ≤ 4)]
  have hb : B ≤ 10*K^3 := by
    unfold B
    have hu := Nat.pow_le_pow_right hK (by decide : 1 ≤ 3)
    rw [pow_one] at hu
    linarith only [hu,hK,Nat.pow_le_pow_right hK (by decide : 2 ≤ 3)]
  rcases le_total E K with h|h
  · apply h.trans
    apply le_trans _ (Nat.le_mul_of_pos_left _ (show 0<15*V by positivity))
    simpa only [pow_one] using Nat.pow_le_pow_right hK (show 1 ≤ 3 by decide)
  have h3 : R ≤ 5*K^3 := by
    apply Nat.le_of_mul_le_mul_left _ hK
    linarith only [ha,hR,Nat.mul_le_mul_right R h]
  have h4 := Nat.le_of_dvd (show 0<R+V*B by unfold B;positivity) h2
  linarith only [h4,Nat.mul_le_mul_left V hb,h3,Nat.le_mul_of_pos_left (K^3) hv]

set_option maxHeartbeats 1300000 in
private lemma slotMore_upper (he : F^3=I*E) (he' : E^2 ∣ F)
    (hh : 0<h) (hl : 0<L) (hf : 0<F) (hE : 0<E)
    (ht : p ∣ I+L) (hr : p^4+p^3+p^2+p+1=F*h) (hv : F*h ≤ 2*p^4) :
    I^8 ≤ 2^31*F^21*h^45*L^16 := by
  obtain ⟨v,hv'⟩ := slotMore_cube hr
  have hp : p ∣ 1+E*(L*h^3) := by
    apply (Nat.dvd_add_left (dvd_mul_right p v)).mp
    rw [show 1+E*(L*h^3)+p*v=(I+L)*E*h^3 by
      rw [mul_pow,he] at hv'
      linarith only [hv']]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht _) _
  obtain ⟨K,hK⟩ := hp
  have hk : p*K ≤ 2*E*(L*h^3) := by
    have : 0 < E*(L*h^3) := by positivity
    linarith only [this,hK]
  have heK := slotMore_norm he' hr hK (by positivity) hE
  have h3 : p^3 ≤ 128*E^2*(L*h^3)^4 := by
    apply Nat.le_of_mul_le_mul_left _ hE
    calc
      _ ≤ 15*(L*h^3)*K^3*p^3 := Nat.mul_le_mul_right _ heK
      _ = 15*(L*h^3)*(p*K)^3 := by ring
      _ ≤ 16*(L*h^3)*(2*E*(L*h^3))^3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (Nat.pow_le_pow_left hk _)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (F*h)^3 by positivity)
  calc
    _ ≤ I^8*(2*p^4)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv _)
    _ = 8*I^8*(p^3)^4 := by ring
    _ ≤ 8*I^8*(128*E^2*(L*h^3)^4)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)
    _ = 2^31*(I*E)^8*h^48*L^16 := by ring
    _ = _ := by rw [← he];ring

set_option maxHeartbeats 1400000 in
private lemma slotMore_lower (he : I=F^3*N) (hn : 0<N) (hN : N^2 ∣ F)
    (hh : 0<h) (hl : 0<L) (ht : p ∣ I+L) (hp : 2 ≤ p)
    (hr : p^4+p^3+p^2+p+1=F*h) (hv : F*h ≤ 2*p^4) :
    F^27 ≤ 2^31*I^8 ∨ F ≤ 2^17*L^12*h^35 := by
  obtain ⟨v,hv'⟩ := slotMore_cube hr
  have h1 : p ∣ N+L*h^3 := by
    apply (Nat.dvd_add_left (dvd_mul_right p (v*N))).mp
    rw [show N+L*h^3+p*(v*N)=(I+L)*h^3 by
      rw [mul_pow] at hv'
      rw [he]
      linarith only [congrArg (fun n => n*N) hv']]
    exact dvd_mul_of_dvd_left ht _
  obtain ⟨K,hK⟩ := h1
  have hk' : 0<K := Nat.pos_of_ne_zero (by intro hzero;rw [hzero,mul_zero] at hK;omega)
  have hkn : K*p=N+L*h^3 := by rw [mul_comm,hK]
  have hk := small_norm hn hN hk' hkn hr (le_max_right K (L*h^3)) (le_max_left _ _)
  rcases le_total (L*h^3) K with hkm|hkm
  · left
    rw [max_eq_left hkm] at hk
    have h2 : p*K ≤ 2*N := by linarith only [hkm,hK,Nat.mul_le_mul_right K hp]
    have h3 : p^3 ≤ 120*N^2 := by
      apply Nat.le_of_mul_le_mul_right _ hn
      linarith only [Nat.mul_le_mul_left (p^3) hk,Nat.pow_le_pow_left h2 3]
    calc
      _ = F^3*F^24 := by ring
      _ ≤ (2*p^4)^3*F^24 := Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left ((Nat.le_mul_of_pos_right _ hh).trans hv) _)
      _ = 8*(p^3)^4*F^24 := by ring
      _ ≤ 8*(120*N^2)^4*F^24 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _))
      _ = 8*120^4*I^8 := by rw [he];ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  right
  rw [max_eq_right hkm] at hk
  have h3 : L*h^3 ≤ (L*h^3)^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right
      (show 0<L*h^3 by positivity) (show 1 ≤ 3 by decide)
  have h4 : p ≤ 16*(L*h^3)^3 := by
    linarith only [hK,hk,h3,Nat.le_mul_of_pos_right p hk']
  apply Nat.le_of_mul_le_mul_right _ hh
  calc
    _ ≤ 2*p^4 := hv
    _ ≤ 2*(16*(L*h^3)^3)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 _)
    _ = _ := by ring

private lemma slotMore_payL (hd : 0<d)
    (hc : d^1266*Y^17 ≤ F^18*Z^57)
    (hL : F^27 ≤ d^31*I^8) :
    d^3736*Y^51 ≤ I^16*Z^171 := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hd 62)
  calc
    _ = (d^1266*Y^17)^3 := by ring
    _ ≤ (F^18*Z^57)^3 := Nat.pow_le_pow_left hc _
    _ = (F^27)^2*Z^171 := by ring
    _ ≤ (d^31*I^8)^2*Z^171 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hL _)
    _ = _ := by ring

set_option maxHeartbeats 950000 in
private lemma slotMore_payLV (hd : 0<d) (hh : 0<h)
    (hc : d^1113*Y^17*h^45 ≤ F^18*Z^57)
    (hl : F ≤ d^17*L^12*h^35) (hP : F*h*B^2 ≤ d^3*A^4) :
    d^2069*Y^34*B^65 ≤ Z^114*A^130*L^42 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  apply Nat.le_of_mul_le_mul_right _ (show 0<d^314*h^245 by positivity)
  calc
    _ = (d^1113*Y^17*h^45)^4*B^130*h^65 := by ring
    _ ≤ (F^18*Z^57)^4*B^130*h^65 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _))
    _ = (F*h*B^2)^65*F^7*Z^228 := by ring
    _ ≤ (d^3*A^4)^65*(d^17*L^12*h^35)^7*Z^228 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left hP _) (Nat.pow_le_pow_left hl _))
    _ = _ := by ring

lemma slotMore_pay3 (hd : 0<d) (hf : F ≤ d*p^4)
    (hc : d^1113*Y^17 ≤ F^18*Z^57) (h3 : p^3*B ≤ d*A^2) :
    d^3213*Y^51*B^72 ≤ A^144*Z^171 := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hd 126)
  calc
    _ = (d^1113*Y^17)^3*B^72 := by ring
    _ ≤ (F^18*Z^57)^3*B^72 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _)
    _ = F^54*B^72*Z^171 := by ring
    _ ≤ (d*p^4)^54*B^72*Z^171 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hf _))
    _ = d^54*(p^3*B)^72*Z^171 := by ring
    _ ≤ d^54*(d*A^2)^72*Z^171 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _))
    _ = _ := by ring

private lemma slotMore_payU (hd : 0<d) (hh : 0<h)
    (hc : d^1113*Y^17*h^45 ≤ F^18*Z^57)
    (hs : I^8 ≤ d^31*F^21*h^45*L^16) (hP : F*h*B^2 ≤ d^3*A^4) :
    d^6498*I^168*Y^136*B^1170 ≤ Z^456*A^2340*L^336 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < d^2406*h^360 by positivity)
  calc
    _ = (I^8)^21*(d^1113*Y^17*h^45)^8*B^1170 := by ring
    _ ≤ (d^31*F^21*h^45*L^16)^21*(F^18*Z^57)^8*B^1170 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left hs _) (Nat.pow_le_pow_left hc _))
    _ = d^651*h^360*(F*h*B^2)^585*Z^456*L^336 := by ring
    _ ≤ d^651*h^360*(d^3*A^4)^585*Z^456*L^336 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP _)))
    _ = _ := by ring

set_option maxHeartbeats 1400000 in
lemma slot_more_split (pp : p.Prime) (h0 : G<p)
    (hg : 0<G) (hu : 0<U) (hm : 0<M) (ht : 0<T)
    (hp : p^4 ∣ G*(U*M*T)) (h1 : ¬ p^2 ∣ U) (h2 : p^2 ∣ M)
    (h3 : B*M ≤ 2*A^2) (hi : I=61^i) (hf : F=61^t) (hh : 0<h)
    (hl : 0<L) (htd : T ∣ I+L) (hr : p^4+p^3+p^2+p+1=F*h)
    (hv : F*h ≤ 2*p^4) (hc : 2^1113*Y^17*h^45 ≤ F^18*Z^57) (h11 : 11 ≤ h) :
    2^3213*Y^51*B^72 ≤ A^144*Z^171 ∨
    2^3736*Y^51 ≤ I^16*Z^171 ∨
    2^2069*Y^34*B^65 ≤ Z^114*A^130*L^42 ∨
    (i < 3*t ∧ p ∣ I+L ∧ 2^6498*I^168*Y^136*B^1170 ≤ Z^456*A^2340*L^336) := by
  by_cases hM : p^3 ∣ M
  · left
    apply slotMore_pay3 (by decide) ((Nat.le_mul_of_pos_right _ hh).trans hv)
      ((Nat.le_mul_of_pos_right _ (pow_pos hh 45)).trans hc)
    rw [mul_comm (p^3)]
    exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd hm hM)).trans h3
  right
  have hpt := (slotMore_one pp h0 hg hu hm ht hp h1 hM).trans htd
  have hfi : 0 < F := by rw [hf];positivity
  have hP : F*h*B^2 ≤ 2^3*A^4 := by
    have hp2 : p^2*B ≤ 2*A^2 := by
      rw [mul_comm]
      exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd hm h2)).trans h3
    calc
      _ ≤ (2*p^4)*B^2 := Nat.mul_le_mul_right _ hv
      _ = 2*(p^2*B)^2 := by ring
      _ ≤ 2*(2*A^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp2 _)
      _ = _ := by ring
  by_cases hi3 : 3*t ≤ i
  · have hc0 : 2^1266*Y^17 ≤ F^18*Z^57 := by
      have h11' : 2^153 ≤ h^45 :=
        (by decide +kernel : (2:ℕ)^153 ≤ 11^45).trans (Nat.pow_le_pow_left h11 _)
      apply le_trans _ hc
      rw [show 1266=1113+153 by decide,pow_add,mul_right_comm]
      exact Nat.mul_le_mul_left _ h11'
    have he : I=F^3*61^(i-3*t) := by
      rw [hi,hf,← pow_mul,← pow_add,show t*3+(i-3*t)=i by omega]
    by_cases hi4 : 2*i ≤ 7*t
    · have hN : (61^(i-3*t))^2 ∣ F := by rw [hf,← pow_mul];exact pow_dvd_pow _ (by omega)
      rcases slotMore_lower he (by positivity) hN hh hl hpt pp.two_le hr hv with hL|hL
      · exact .inl (slotMore_payL (by decide) hc0 hL)
      exact .inr (.inl (slotMore_payLV (by decide) hh hc hL hP))
    left
    apply slotMore_payL (by decide) hc0
    apply le_trans _ (Nat.le_mul_of_pos_left _ (show 0<2^31 by positivity))
    rw [hf,hi,← pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  right
  right
  refine ⟨lt_of_not_ge hi3,hpt,?_⟩
  refine slotMore_payU (by decide) hh hc ?_ hP
  · by_cases hi2 : 5*t ≤ 2*i
    · have he : F^3=I*61^(3*t-i) := by
        rw [hi,hf,← pow_mul,← pow_add,show i+(3*t-i)=t*3 by omega]
      have he' : (61^(3*t-i))^2 ∣ F := by rw [hf,← pow_mul];exact pow_dvd_pow _ (by omega)
      exact slotMore_upper he he' hh hl hfi (by positivity) hpt hr hv
    have hle : I^8 ≤ F^21 := by
      rw [hi,hf,← pow_mul,←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact hle.trans ((Nat.le_mul_of_pos_left _ (show 0<2^31 by positivity)).trans
      ((Nat.le_mul_of_pos_right _ (pow_pos hh 45)).trans
        (Nat.le_mul_of_pos_right _ (pow_pos hl 16))))

lemma slot_more (pp : p.Prime) (h0 : G<p)
    (hg : 0<G) (hu : 0<U) (hm : 0<M) (ht : 0<T)
    (hp : p^4 ∣ G*(U*M*T)) (h1 : ¬ p^2 ∣ U) (h2 : p^2 ∣ M)
    (h3 : B*M ≤ 2*A^2) (hi : I=61^i) (hf : F=61^t) (hh : 0<h)
    (hl : 0<L) (htd : T ∣ I+L) (hr : p^4+p^3+p^2+p+1=F*h)
    (hv : F*h ≤ 2*p^4) (hc : 2^1113*Y^17*h^45 ≤ F^18*Z^57) (h11 : 11 ≤ h) :
    2^3213*Y^51*B^72 ≤ A^144*Z^171 ∨
    2^3736*Y^51 ≤ I^16*Z^171 ∨
    2^2069*Y^34*B^65 ≤ Z^114*A^130*L^42 ∨
    2^6498*I^168*Y^136*B^1170 ≤ Z^456*A^2340*L^336 := by
  rcases slot_more_split pp h0 hg hu hm ht hp h1 h2 h3 hi hf hh hl htd hr hv hc h11 with
    h|h|h|⟨_,_,h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  exact .inr (.inr (.inr h))

end RedBOneOutsideHighValuationAux.Empty.Wheel

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
namespace Empty.Wheel
variable {a b c e s α β i L G j F h p Y I D E X R U M T Z : ℕ}

set_option maxHeartbeats 1000000 in
private lemma turn_local (pp : p.Prime) (op : Odd p) (od : Odd D)
    (hf : 0<F) (hh : 0<h)
    (hr : p^4+p^3+p^2+p+1=F*h) (hv : F*h ≤ 2*p^4) (hw : Y=F*D)
    (he : p^4 ∣ Y+j) (haj : 2*a*j ≤ 5*Y) :
    F^2 ≤ 2*Y ∨ F^3*a^4 ≤ 2^11*Y^4*h := by
  have hp := pp.pos
  obtain ⟨k,hk⟩ := he
  have h0 : D+p^4*((p-1)*h*k)=(p-1)*h*j+p^4*(D*p) := by
    have h1 : (p-1)*(p^4+p^3+p^2+p+1)+1=p^5 := by
      have h2 : p-1+1=p := Nat.sub_add_cancel hp
      linarith only [congrArg (fun x => x*(p^4+p^3+p^2+p+1)) h2]
    rw [hr] at h1
    rw [hw] at hk
    linarith only [congrArg (fun x => x*D) h1,congrArg (fun x => x*((p-1)*h)) hk]
  by_cases hd' : p^4 ≤ D
  · left
    have h1 := ((Nat.le_mul_of_pos_right _ hh).trans hv).trans (Nat.mul_le_mul_left _ hd')
    rw [hw]
    linarith only [Nat.mul_le_mul_left F h1]
  right
  have h2 : p^4 ≤ (p-1)*h*j := by
    by_contra! ht
    have heq : D=(p-1)*h*j := by
      have hmod : (D+p^4*((p-1)*h*k)) % p^4=((p-1)*h*j+p^4*(D*p)) % p^4 :=
        congrArg (fun x => x % p^4) h0
      rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (lt_of_not_ge hd'),Nat.mod_eq_of_lt ht] at hmod
      exact hmod
    obtain ⟨r,hr⟩ := op
    obtain ⟨s,hs⟩ := od
    rw [show p-1=2*r by omega] at heq
    have h4 : 2*(r*h*j)=2*s+1 := by linarith only [heq,hs]
    omega
  have hw' : a ≤ 5*D*p := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<2*p^4 by positivity)
    rw [hw] at haj
    linarith only [Nat.mul_le_mul_left (2*a) h2,Nat.mul_le_mul_right (2*a*h*j) (Nat.sub_le p 1),
      Nat.mul_le_mul_left (p*h) haj,Nat.mul_le_mul_left (5*p*D) hv]
  apply Nat.le_of_mul_le_mul_right _ hf
  calc
    _ ≤ F^3*(5*D*p)^4*F := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left hw' _))
    _ = 625*Y^4*p^4 := by rw [hw];ring
    _ ≤ 625*Y^4*(F*h) := Nat.mul_le_mul_left _ (by omega)
    _ = 625*(Y^4*h*F) := by ring
    _ ≤ 2^11*(Y^4*h*F) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

private lemma turn_g {d : ℕ}
    (hc : d^1113*Y^17 ≤ F^18*Z^57) (hf : d^67*F ≤ Z^4) :
    d^2319*Y^17 ≤ Z^129 := by
  calc
    _ = d^1206*(d^1113*Y^17) := by ring
    _ ≤ d^1206*(F^18*Z^57) := Nat.mul_le_mul_left _ hc
    _ = (d^67*F)^18*Z^57 := by ring
    _ ≤ (Z^4)^18*Z^57 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hf _)
    _ = _ := by ring


set_option maxHeartbeats 1200000 in
private lemma turn_bound {d : ℕ} (hd : 0<d) (hy : 0<Y) (hh : 0<h)
    (hc : d^1113*Y^17*h^45 ≤ F^18*Z^57)
    (ht : F^2 ≤ d*Y ∨ F^3*a^4 ≤ d^11*Y^4*h) :
    d^2208*Y^16 ≤ Z^114 ∨ d^1047*a^24 ≤ Y^7*Z^57 := by
  rcases ht with ht|ht
  · left
    apply Nat.le_of_mul_le_mul_right _ (show 0<d^18*Y^18 by positivity)
    calc
      _ = (d^1113*Y^17)^2 := by ring
      _ ≤ (F^18*Z^57)^2 := Nat.pow_le_pow_left
        ((Nat.le_mul_of_pos_right _ (pow_pos hh 45)).trans hc) _
      _ = (F^2)^18*Z^114 := by ring
      _ ≤ (d*Y)^18*Z^114 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht _)
      _ = _ := by ring
  right
  apply Nat.le_of_mul_le_mul_right _ (show 0<d^66*Y^17*h^45 by positivity)
  calc
    _ = (d^1113*Y^17*h^45)*a^24 := by ring
    _ ≤ (F^18*Z^57)*a^24 := Nat.mul_le_mul_right _ hc
    _ = (F^3*a^4)^6*Z^57 := by ring
    _ ≤ (d^11*Y^4*h)^6*Z^57 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht _)
    _ = d^66*Y^24*h^6*Z^57 := by ring
    _ ≤ d^66*Y^24*h^45*Z^57 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hh (by decide)))
    _ = _ := by ring

set_option maxHeartbeats 900000 in
lemma turn61 (d : Data a b c 61 e s) (u : Budget a b 61 s α β i L G j)
    (hd : b ∣ row a ∨ a ∣ row b) (hz : 2^60 ≤ 61^3*G) :
    let Y:=weight 61 s
    let Z:=61^3*G
    2^2319*Y^17 ≤ Z^129 ∨
    2^2208*Y^16 ≤ Z^114 ∨
    2^1047*a^24 ≤ Y^7*Z^57 := by
  intro Y Z
  obtain ⟨p,F,h,hp,hF,hcost⟩ := peak61 d u hd
  have hf : F ≤ 2*p^4 := (Nat.le_mul_of_pos_right _ hp.hg).trans (hp.val_le (by decide))
  have hc : 2^1113*Y^17 ≤ F^18*Z^57 :=
    (Nat.le_mul_of_pos_right _ (pow_pos hp.hg 45)).trans hcost
  by_cases h0 : p≤G
  · left
    apply turn_g hc
    calc
      _ ≤ 2^67*(2*p^4) := Nat.mul_le_mul_left _ hf
      _ = (2^67*2)*p^4 := by ring
      _ ≤ ((61:ℕ)^3)^4*G^4 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left h0 _)
      _ = _ := by unfold Z;rw [mul_pow]
  right
  have h16 : 16 ≤ p := by omega
  rcases hp.src with hv|⟨pp,op,_,_,⟨t,hx⟩,hr⟩
  · have :=hv.1;omega
  have hpg : ¬ p ∣ G := fun h => h0 (Nat.le_of_dvd u.hg h)
  let w := (sig s).factorization 61+1
  have hw : weight 61 s=61^w := by unfold w;rw [pow_succ']
  have htw : t ≤ w := (Nat.pow_le_pow_iff_right d.pq.one_lt).mp (by rwa [← hx,← hw])
  let D := 61^(w-t)
  have hD : weight 61 s=F*D := by unfold D;rw [hw,hx,← pow_add,Nat.add_sub_of_le htw]
  have od : Odd D := d.oq.pow
  have he : p^4 ∣ weight 61 s+j := by
    apply ((pp.coprime_iff_not_dvd.mpr hpg).pow_left 4).dvd_of_dvd_mul_left
    rw [u.hbal]
    exact dvd_mul_of_dvd_right hp.dvd _
  have hs : p^4+p^3+p^2+p+1=F*h := by
    rw [← hr,sig_pp pp]
    simp [Finset.sum_range_succ]
    ring
  exact turn_bound (by decide) d.weight_pos hp.hg hcost
    (turn_local pp op od hp.hx hp.hg hs (hp.val_le (by decide)) hD he u.haj)


set_option maxHeartbeats 1100000 in
private lemma turn_bound_plus {d : ℕ} (hd : 0<d) (hy : 0<Y) (hh : 0<h) (h32 : d^5 ≤ h)
    (hc : d^1113*Y^17*h^45 ≤ F^18*Z^57)
    (ht : F^2 ≤ d*Y ∨ F^3*a^4 ≤ d^11*Y^4*h) :
    d^2658*Y^16 ≤ Z^114 ∨ d^1242*a^24 ≤ Y^7*Z^57 := by
  rcases ht with ht|ht
  · left
    apply Nat.le_of_mul_le_mul_right _ (show 0<d^18*Y^18 by positivity)
    calc
      _ = (d^1113*Y^17*(d^5)^45)^2 := by ring
      _ ≤ (d^1113*Y^17*h^45)^2 := Nat.pow_le_pow_left
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h32 _)) _
      _ ≤ (F^18*Z^57)^2 := Nat.pow_le_pow_left hc _
      _ = (F^2)^18*Z^114 := by ring
      _ ≤ (d*Y)^18*Z^114 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht _)
      _ = _ := by ring
  right
  apply Nat.le_of_mul_le_mul_right _ (show 0<d^66*Y^17*h^6 by positivity)
  calc
    _ = d^1113*Y^17*(d^5)^39*h^6*a^24 := by ring
    _ ≤ d^1113*Y^17*h^39*h^6*a^24 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h32 _)))
    _ = (d^1113*Y^17*h^45)*a^24 := by ring
    _ ≤ (F^18*Z^57)*a^24 := Nat.mul_le_mul_right _ hc
    _ = (F^3*a^4)^6*Z^57 := by ring
    _ ≤ (d^11*Y^4*h)^6*Z^57 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht _)
    _ = _ := by ring

set_option maxHeartbeats 750000 in
lemma turn_plus {t : ℕ} (d : Data a b c 61 e s) (u : Budget a b 61 s α β i L G j)
    (hp : Cell a 61 s 4 p F h) (pp : p.Prime) (op : Odd p) (hpg : ¬p∣G)
    (hx : F=61^t) (hr : sig (p^4)=F*h) (hF : F ≤ weight 61 s)
    (hcost : 2^1113*(weight 61 s)^17*h^45 ≤ F^18*Z^57) (h32 : 2^5 ≤ h) :
    2^2658*(weight 61 s)^16 ≤ Z^114 ∨ 2^1242*a^24 ≤ (weight 61 s)^7*Z^57 := by
  let w := (sig s).factorization 61+1
  have hw : weight 61 s=61^w := by unfold w;rw [pow_succ']
  have htw : t ≤ w := (Nat.pow_le_pow_iff_right d.pq.one_lt).mp (by rwa [← hx,← hw])
  let D := 61^(w-t)
  have hD : weight 61 s=F*D := by unfold D;rw [hw,hx,← pow_add,Nat.add_sub_of_le htw]
  have od : Odd D := d.oq.pow
  have he : p^4 ∣ weight 61 s+j := by
    apply ((pp.coprime_iff_not_dvd.mpr hpg).pow_left 4).dvd_of_dvd_mul_left
    rw [u.hbal]
    exact dvd_mul_of_dvd_right hp.dvd _
  have hs : p^4+p^3+p^2+p+1=F*h := by
    rw [← hr,sig_pp pp]
    simp [Finset.sum_range_succ]
    ring
  exact turn_bound_plus (by decide) d.weight_pos hp.hg h32 hcost
    (turn_local pp op od hp.hx hp.hg hs (hp.val_le (by decide)) hD he u.haj)

end Empty.Wheel
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux.Empty.Wheel

variable {p F V N d h I L i t : ℕ}

set_option maxHeartbeats 2700000 in
private lemma slot_lift (hN : N+V=d*p^2+3*p*V)
    (hw : N ∣ p^4+p^3+p^2+p+1)
    (ha : 2*d^3*V ≤ d^4+4*d^2*V^2+7*d*V^3+121*V^4) :
    N ∣ (d^4+4*d^2*V^2+7*d*V^3+121*V^4)-2*d^3*V := by
  obtain ⟨w,hw⟩ := hw
  have hm : (p:ℤ)^4+p^3+p^2+p+1 = N*(w:ℤ) := by exact_mod_cast hw
  have hn : (N:ℤ)+V=(d:ℤ)*p^2+3*p*V := by exact_mod_cast hN
  have hn' : (N:ℤ)=(d:ℤ)*p^2+3*p*V-V := by linarith only [hn]
  rw [← Int.natCast_dvd_natCast,Int.ofNat_sub ha]
  push_cast
  let P : ℤ := (p:ℤ)^3*((d:ℤ)^3-2*d^2*V+3*d*V^2-27*V^3)
    +(p:ℤ)^2*(-3*d^2*V+5*d*V^2-36*V^3)
    +(p:ℤ)*(d^2*V+6*d*V^2-39*V^3)-7*d*V^2-40*V^3
  let Q : ℤ := -(d:ℤ)^4+2*d^3*V-4*d^2*V^2-81*V^4
    +(p:ℤ)*(d^4-2*d^3*V+3*d^2*V^2-27*d*V^3)
  refine ⟨P-(w:ℤ)*Q,?_⟩
  rw [mul_sub,← mul_assoc (N:ℤ) (w:ℤ),← hm,hn']
  unfold P Q
  ring

set_option maxHeartbeats 1400000 in
private lemma slot_bound (hd : 0<d) (hv : 0<V) (hN : N+V=d*p^2+3*p*V)
    (hw : N ∣ p^4+p^3+p^2+p+1) :
    N ≤ 2^8*(max d V)^4 := by
  have ha : 2*d^3*V ≤ d^4+4*d^2*V^2 := by
    rcases le_total d (2*V) with hh|hh
    · linarith only [Nat.mul_le_mul_left (2*d^2*V) hh,Nat.zero_le (d^4)]
    linarith only [Nat.mul_le_mul_left (d^3) hh,Nat.zero_le (d^2*V^2)]
  have hb : 2*d^3*V < d^4+4*d^2*V^2+7*d*V^3+121*V^4 :=
    ha.trans_lt (by
      have : 0 < 121*V^4 := by positivity
      omega)
  have hl := Nat.le_of_dvd (Nat.sub_pos_of_lt hb) (slot_lift hN hw hb.le)
  refine hl.trans ((Nat.sub_le _ _).trans ?_)
  let W := max d V
  have hu : d ≤ W := le_max_left _ _
  have hy : V ≤ W := le_max_right _ _
  calc
    _ ≤ W^4+4*W^2*W^2+7*W*W^3+121*W^4 := by gcongr
    _ ≤ 2^8*W^4 := by linarith only [Nat.zero_le (W^4)]

set_option maxHeartbeats 1400000 in
private lemma slot_digit (hp : 16≤p) (hv : 4*V<p) (hl : ¬ L ∣ N) (hlv : L ∣ V)
    (hr : p^2 ∣ N+V+3*p*N) : ∃ d, 0<d ∧ N+V=d*p^2+3*p*V ∧ d*p^2≤N := by
  have h0 : p ∣ N+V := by
    apply (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_left p 3) N)).mp
    exact (dvd_pow_self p (by decide : 2≠0)).trans hr
  have h1 : p^2 ∣ 3*p*V+3*p*N := by
    obtain ⟨z,hz⟩ := h0
    refine ⟨3*z,?_⟩
    linarith only [congrArg (fun x => p*x) hz]
  have h2 : 3*p*V≤N+V := by
    by_contra! h
    have hd := Nat.dvd_sub h1 hr
    rw [Nat.add_sub_add_right] at hd
    have hw := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd
    have hx : 3*p*V<p^2 := by
      have hz : 3*V<p := by omega
      simpa only [sq,mul_assoc,mul_left_comm,mul_comm] using Nat.mul_lt_mul_of_pos_left hz (show 0<p by omega)
    omega
  have hw := Nat.dvd_sub hr h1
  rw [Nat.add_sub_add_right] at hw
  obtain ⟨d,hd⟩ := hw
  have he : N+V=d*p^2+3*p*V := by rw [mul_comm d,← hd,Nat.sub_add_cancel h2]
  have hd' : 0<d := by
    by_contra! h
    have hd0 : d=0 := by omega
    rw [hd0,zero_mul,zero_add] at he
    exact hl ((Nat.dvd_add_left hlv).mp (he.symm ▸ dvd_mul_of_dvd_right hlv (3*p)))
  have hm : V ≤ 3*p*V := Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨d,hd',he,by omega⟩

set_option maxHeartbeats 950000 in
private lemma slot_div (he : p^4+p^3+p^2+p+1=F*h) (hI : I=F^3*N)
    (ht : p^2 ∣ I+L) : p^2 ∣ N+L*h^3+3*p*N := by
  let K := 6+10*p+15*p^2+18*p^3+19*p^4+18*p^5+15*p^6+10*p^7+6*p^8+3*p^9+p^10
  have hK : (F*h)^3=1+3*p+p^2*K := by unfold K;rw [← he];ring
  apply (Nat.dvd_add_left (dvd_mul_right (p^2) (K*N))).mp
  rw [show N+L*h^3+3*p*N+p^2*(K*N)=(I+L)*h^3 by
    rw [mul_pow] at hK
    rw [hI]
    linarith only [congrArg (fun z => z*N) hK]]
  exact dvd_mul_of_dvd_left ht _

set_option maxHeartbeats 1600000 in
lemma triple_slot (hF : F=61^t) (hI : I=61^i) (hc : F^3≤I)
    (hdiv : p^2∣I+L) (he : p^4+p^3+p^2+p+1=F*h)
    (hp : 16≤p) (hh : 0<h) (hl : 4≤L) (hL : ¬61∣L) :
    p ≤ 4*L*h^3 ∨ (p^2*F^3 ≤ I ∧ (p^8*F^9 ≤ 2^8*I^3 ∨ p^2 ≤ 2^8*(L*h^3)^4)) := by
  by_cases ht : p ≤ 4*L*h^3
  · exact .inl ht
  right
  let V := L*h^3
  have hv : 4*V<p := by unfold V;rw [← mul_assoc];omega
  have hv0 : 0<V := by unfold V;positivity
  let N := 61^(i-t*3)
  have hN : I=F^3*N := by
    rw [hF,hI,← pow_mul] at hc
    rw [hF,hI,← pow_mul]
    have hw := (Nat.pow_le_pow_iff_right (by decide : 1<61)).mp hc
    unfold N
    rw [← pow_add,Nat.add_sub_of_le hw]
  have hn : 0<N := by unfold N; positivity
  have hnl : ¬L∣N := by
    intro hm
    have co := ((show Nat.Prime 61 by decide).coprime_iff_not_dvd.mpr hL).symm.pow_right (i-t*3)
    have heq := Nat.eq_one_of_dvd_one (co.dvd_of_dvd_mul_left (by rw [mul_one];exact hm))
    omega
  obtain ⟨d,hd,hm,hb⟩ := slot_digit hp hv hnl (dvd_mul_right L (h^3)) (slot_div he hN hdiv)
  have hs : p^2 ≤ N := (Nat.le_mul_of_pos_left _ hd).trans hb
  refine ⟨by rw [hN,mul_comm (F^3)];exact Nat.mul_le_mul_right _ hs,?_⟩
  suffices hres : p^8 ≤ 2^8*N^3 ∨ p^2 ≤ 2^8*V^4 by
    rcases hres with hr|hr
    · exact .inl ((Nat.mul_le_mul_right (F^9) hr).trans_eq (by rw [hN];ring))
    exact .inr hr
  rcases le_total (i-t*3) t with hq|hq
  · have hw : N ∣ p^4+p^3+p^2+p+1 := by
      rw [he,hF]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 61 hq) _
    have hx := slot_bound hd hv0 hm hw
    rcases le_total d V with hy|hy
    · rw [max_eq_right hy] at hx
      exact .inr (hs.trans hx)
    rw [max_eq_left hy] at hx
    left
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      _ ≤ (2^8*d^4)*p^8 := Nat.mul_le_mul_right _ hx
      _ = 2^8*(d*p^2)^4 := by ring
      _ ≤ 2^8*N^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 4)
      _ = _ := by ring
  have hf : F ≤ N := by
    rw [hF]
    exact Nat.pow_le_pow_right (by decide) hq
  have hsmall : h ≤ p := by
    have hh1 : h ≤ V := by
      apply le_trans _ (Nat.le_mul_of_pos_left (h^3) (by omega : 0<L))
      simpa using Nat.pow_le_pow_right hh (by decide : 1≤3)
    omega
  have hz : p^4 ≤ N*h := by
    apply le_trans _ (Nat.mul_le_mul_right _ hf)
    omega
  left
  calc
    _ = (p^4)^2 := by ring
    _ ≤ (N*h)^2 := Nat.pow_le_pow_left hz _
    _ = N^2*h^2 := by ring
    _ ≤ N^2*N := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hsmall 2).trans hs)
    _ = N^3 := by ring
    _ ≤ 2^8*N^3 := Nat.le_mul_of_pos_left _ (by decide)

end RedBOneOutsideHighValuationAux.Empty.Wheel

namespace RedBOneOutsideHighValuationAux.Empty.Wheel
variable {p F h U M I A B Y Z G T L i t E D V K d n m a j w : ℕ}

set_option maxHeartbeats 1400000 in
private lemma link_coeff (hp : 0<p) (op : Odd p) (hd : 0<D) (od : Odd D)
    (hr : p^4+p^3+p^2+p+1=F*h) (hf : F*h ≤ 2*p^4) (hw : Y=F*D)
    (he : p^4 ∣ Y+j) (haj : 2*a*j ≤ 5*Y) (ha : p^2 ≤ a)
    (hsmall : D < p^4) :
    ∃ m n, m < n ∧ m*p=D+n ∧ n*p ≤ 7*D := by
  have hv : p^4 ∣ (p^3+p^2+p+1)*D+h*j := by
    apply (Nat.dvd_add_right (dvd_mul_right (p^4) D)).mp
    rw [show p^4*D+((p^3+p^2+p+1)*D+h*j)=h*(Y+j) by
      rw [hw];linarith only [congrArg (fun x => x*D) hr]]
    exact dvd_mul_of_dvd_right he _
  obtain ⟨m,hm⟩ := hv
  have h0 : D+m < m*p := by
    have hh : p^4*(D+m)+h*j*p=p^4*(m*p)+D+h*j := by
      linarith only [hm,congrArg (fun x => x*p) hm]
    by_contra! hn
    have h1 := Nat.le_mul_of_pos_right (h*j) hp
    have h2 : D+m=m*p := by
      by_contra he
      have h2 : m*p+1 ≤ D+m := by omega
      linarith only [h1,hh,hsmall,Nat.mul_le_mul_left (p^4) h2]
    rw [h2] at hh
    obtain ⟨r,hr⟩ := op
    obtain ⟨d,hd⟩ := od
    have he : 2*(h*j*r)=D := by
      rw [hr] at hh
      linarith only [hh]
    omega
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show D ≤ m*p by omega)
  refine ⟨m,n,by omega,hn,?_⟩
  have hh : h*j ≤ 5*D*p^2 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 2)
    rw [hw] at haj
    linarith only [Nat.mul_le_mul_right h haj,Nat.mul_le_mul_right (5*D) hf,
      Nat.mul_le_mul_left (h*j) ha]
  have hp' : 2 ≤ p := by
    by_contra! h
    rw [show p=1 by omega] at hsmall
    omega
  have hy : p^2+p+1 ≤ 2*p^2 := by
    linarith only [hp',Nat.mul_le_mul_left p hp']
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 2)
  linarith only [hm,congrArg (fun x => x*p^3) hn,hh,Nat.mul_le_mul_right D hy]

private lemma link_min (hD : 0<D) (hE : 0<E) (hV : 0<V)
    (hde : D ∣ E ∨ E ∣ D) (hm : m < n) (hn : m*p=D+n)
    (hb : n*p ≤ 7*D) (hk : 1+E*V=p*K) :
    p^2 ≤ 16*D*V ∨ p^2 ≤ 16*E*V := by
  have hK : 0 < K := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hk;omega)
  have hx : m < n*K := hm.trans_le (Nat.le_mul_of_pos_right n hK)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hx.le
  have her : m*E*V=D*K+r := by
    linarith only [congrArg (fun x => x*K) hn,congrArg (fun x => x*m) hk,hr]
  have hR : 0<r := by omega
  have hy : r*p^2 ≤ 16*D*E*V := by
    have hk' : p*K ≤ 2*E*V := by
      have : 0 < E*V := by positivity
      linarith only [this,hk]
    calc
      _ ≤ n*K*p^2 := Nat.mul_le_mul_right _ (by omega)
      _ = (n*p)*(p*K) := by ring
      _ ≤ 7*D*(2*E*V) := Nat.mul_le_mul hb hk'
      _ ≤ _ := by linarith only [Nat.zero_le (D*E*V)]
  rcases hde with hde|hde
  · right
    have hd : D ∣ r := by
      apply (Nat.dvd_add_right (dvd_mul_right D K)).mp
      rw [← her]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hde _) _
    apply Nat.le_of_mul_le_mul_left _ hD
    linarith only [hy,Nat.mul_le_mul_right (p^2) (Nat.le_of_dvd hR hd)]
  left
  have he : E ∣ r := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left hde K)).mp
    rw [← her]
    exact dvd_mul_of_dvd_left (dvd_mul_left E m) _
  apply Nat.le_of_mul_le_mul_left _ hE
  linarith only [hy,Nat.mul_le_mul_right (p^2) (Nat.le_of_dvd hR he)]

private lemma link_cost (hd : 0<d) (hh : 0<h) (hY : 0<Y)
    (hc : d^1113*Y^17*h^45 ≤ F^18*Z^57)
    (hs : F^3 ≤ d^9*Y^2*h^5*L^2) :
    d^3177*Y^15 ≤ Z^171*L^36 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0<d^162*Y^36*h^135 by positivity)
  calc
    _ = (d^1113*Y^17*h^45)^3 := by ring
    _ ≤ (F^18*Z^57)^3 := Nat.pow_le_pow_left hc _
    _ = (F^3)^18*Z^171 := by ring
    _ ≤ (d^9*Y^2*h^5*L^2)^18*Z^171 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs _)
    _ = Z^171*L^36*(d^162*Y^36*h^90) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hh (by decide)))

private lemma link_left (hh : 0<h) (hw : Y=F*D)
    (hv : F*h ≤ 2*p^4) (he : p^2 ≤ 16*D*(L*h^3)) :
    F^3 ≤ 2^9*Y^2*h^5*L^2 := by
  apply Nat.le_of_mul_le_mul_right _ hh
  calc
    _ = F*h*F^2 := by ring
    _ ≤ (2*p^4)*F^2 := Nat.mul_le_mul_right _ hv
    _ = 2*(p^2)^2*F^2 := by ring
    _ ≤ 2*(16*D*(L*h^3))^2*F^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _))
    _ = _ := by rw [hw];ring

private lemma link_right (hp : 0<p) (hE : F^3=I*E)
    (hv : F*h ≤ 2*p^4) (hp2 : p^2*B ≤ 2*A^2)
    (he : p^2 ≤ 16*E*(L*h^3)) : I*B^5 ≤ 2^12*A^10*L := by
  have hk : I ≤ 128*(p^2)^5*L := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 2)
    calc
      _ ≤ I*(16*E*(L*h^3)) := Nat.mul_le_mul_left _ he
      _ = 16*(I*E*h^3)*L := by ring
      _ = 16*(F*h)^3*L := by rw [← hE,mul_pow]
      _ ≤ 16*(2*p^4)^3*L := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv _))
      _ = _ := by ring
  calc
    _ ≤ 128*(p^2)^5*L*B^5 := Nat.mul_le_mul_right _ hk
    _ = 128*(p^2*B)^5*L := by ring
    _ ≤ 128*(2*A^2)^5*L := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp2 _))
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
lemma slot_link (pp : p.Prime) (h0 : G<p)
    (hg : 0<G) (hu : 0<U) (hm : 0<M) (ht : 0<T)
    (hp : p^4 ∣ G*(U*M*T)) (h1 : ¬ p^2 ∣ U) (h2 : p^2 ∣ M)
    (h3 : B*M ≤ 2*A^2) (hi : I=61^i) (hf : F=61^t) (hh : 0<h)
    (hl : 0<L) (htd : T ∣ I+L) (hr : p^4+p^3+p^2+p+1=F*h)
    (hv : F*h ≤ 2*p^4) (hc : 2^1113*Y^17*h^45 ≤ F^18*Z^57) (h11 : 11 ≤ h)
    (op : Odd p) (hw : Y=61^w) (hFY : F ≤ Y) (he : p^4 ∣ Y+j) (haj : 2*a*j ≤ 5*Y) :
    2^3213*Y^51*B^72 ≤ A^144*Z^171 ∨
    2^3736*Y^51 ≤ I^16*Z^171 ∨
    2^2069*Y^34*B^65 ≤ Z^114*A^130*L^42 ∨
    2^3177*Y^15 ≤ Z^171*L^36 ∨
    I*B^5 ≤ 2^12*A^10*L ∨
    a*B ≤ 2*A^2 := by
  rcases slot_more_split pp h0 hg hu hm ht hp h1 h2 h3 hi hf hh hl htd hr hv hc h11 with
    h|h|h|⟨h3t,hpt,_⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  right
  right
  right
  have hp2 : p^2*B ≤ 2*A^2 := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd hm h2)).trans h3
  rcases le_total a (p^2) with ha|ha
  · exact .inr (.inr ((Nat.mul_le_mul_right _ ha).trans hp2))
  have htw : t ≤ w := by
    rw [hf,hw] at hFY
    exact (Nat.pow_le_pow_iff_right (by decide : 1<61)).mp hFY
  let D := 61^(w-t)
  let E := 61^(3*t-i)
  have hd : 0<D := by unfold D;positivity
  have hE : 0<E := by unfold E;positivity
  have od : Odd D := (by decide : Odd (61:ℕ)).pow
  have hD : Y=F*D := by unfold D;rw [hw,hf,← pow_add,Nat.add_sub_of_le htw]
  have hE' : F^3=I*E := by
    unfold E
    rw [hf,hi,← pow_mul,←pow_add,show i+(3*t-i)=t*3 by omega]
  have hy : 0<Y := by rw [hw];positivity
  by_cases hsmall : p^4 ≤ D
  · left
    apply link_cost (by decide) hh hy hc
    have hF := ((Nat.le_mul_of_pos_right _ hh).trans hv).trans (Nat.mul_le_mul_left 2 hsmall)
    calc
      _ = F*F^2 := by ring
      _ ≤ 2*D*F^2 := Nat.mul_le_mul_right _ hF
      _ ≤ 2^9*D^2*F^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide)
        (by simpa only [pow_one] using Nat.pow_le_pow_right hd (by decide : 1 ≤ 2)))
      _ = 2^9*Y^2 := by rw [hD];ring
      _ ≤ _ := (Nat.le_mul_of_pos_right _ (pow_pos hh _)).trans
        (Nat.le_mul_of_pos_right _ (pow_pos hl _))
  obtain ⟨m,n,hmn,hn,hb⟩ := link_coeff pp.pos op hd od hr hv hD he haj ha (lt_of_not_ge hsmall)
  obtain ⟨v,hv'⟩ := slotMore_cube hr
  have hdK : p ∣ 1+E*(L*h^3) := by
    apply (Nat.dvd_add_left (dvd_mul_right p v)).mp
    rw [show 1+E*(L*h^3)+p*v=(I+L)*E*h^3 by
      rw [mul_pow,hE'] at hv'
      linarith only [hv']]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpt _) _
  obtain ⟨K,hK⟩ := hdK
  have hde : D ∣ E ∨ E ∣ D := by
    rcases le_total (w-t) (3*t-i) with h|h
    · exact .inl (pow_dvd_pow _ h)
    exact .inr (pow_dvd_pow _ h)
  rcases link_min hd hE (by positivity : 0<L*h^3) hde hmn hn hb hK with h|h
  · exact .inl (link_cost (by decide) hh hy hc (link_left hh hD hv h))
  exact .inr (.inl (link_right pp.pos hE' hv hp2 h))

end RedBOneOutsideHighValuationAux.Empty.Wheel

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
namespace Empty.Wheel
variable {a b c e s α β i L G j F h p Y D m v H K Z : ℕ}

namespace Strong
def A (m v : ℕ) := 5*m^4+10*m^3*v+10*m^2*v^2+5*m*v^3+v^4
def B (m v : ℕ) := 10*m^3+20*m^2*v+15*m*v^2+4*v^3
def C (m v : ℕ) := 5*m^2*v^2+6*m*v^3+2*v^4

set_option maxHeartbeats 1800000 in
lemma coeffs (hp : 16≤p) (hpa : p<a) (hh : 0<h) (hd : 0<D) (hdf : D^2 ∣ F)
    (hr : p^4+p^3+p^2+p+1=F*h) (hf : F*h ≤ 2*p^4) (hw : Y=F*D)
    (he : p^4 ∣ Y+j) (haj : 2*a*j ≤ 5*Y) :
    ∃ m v, 0<m ∧ m*p=D+m+v ∧ m*p≤8*D ∧ v*a≤5*D*p := by
  have hp0 : 0<p := by omega
  have hp4 : 2<p^4 := lt_of_lt_of_le (by decide : 2<16^4) (Nat.pow_le_pow_left hp _)
  have hf0 : 0<F := Nat.pos_of_ne_zero (by intro h0;rw [h0,zero_mul] at hr;omega)
  have hd4 : D<p^4 := by
    by_contra! h0
    have h1 := (Nat.le_of_dvd hf0 hdf).trans ((Nat.le_mul_of_pos_right _ hh).trans hf)
    have h2 := Nat.mul_lt_mul_of_pos_right hp4 (show 0<p^4 by positivity)
    linarith only [h1,h2,Nat.pow_le_pow_left h0 2]
  have hv : p^4 ∣ (p^3+p^2+p+1)*D+h*j := by
    apply (Nat.dvd_add_right (dvd_mul_right (p^4) D)).mp
    rw [show p^4*D+((p^3+p^2+p+1)*D+h*j)=h*(Y+j) by
      rw [hw];linarith only [congrArg (fun x => x*D) hr]]
    exact dvd_mul_of_dvd_right he _
  obtain ⟨m,hm⟩ := hv
  have hu : m*p ≥ D+m := by
    by_contra! h0
    have h1 := Nat.mul_le_mul_left (p^4) (Nat.succ_le_of_lt h0)
    have h2 : h*j ≤ p*(h*j) := Nat.le_mul_of_pos_left _ hp0
    linarith only [h1,h2,hm,congrArg (fun x => p*x) hm,hd4]
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hu
  have hv1 : p^4*v + D + h*j = p*(h*j) := by
    linarith only [hm,congrArg (fun x => p*x) hm,congrArg (fun x => x*p^4) hv]
  have hv2 : v*a ≤ 5*D*p := by
    rw [hw] at haj
    have h1 : h*j*a ≤ 5*D*p^4 := by
      linarith only [Nat.mul_le_mul_right h haj,Nat.mul_le_mul_right (5*D) hf]
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hp0 4)
    linarith only [congrArg (fun x => x*a) hv1,Nat.mul_le_mul_left p h1,
      Nat.zero_le (D*a),Nat.zero_le (h*j*a)]
  have hv3 : v≤5*D := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left v hpa.le).trans hv2) hp0
  have hm0 : 0<m := Nat.pos_of_ne_zero (by intro h0;rw [h0,zero_mul] at hv;omega)
  exact ⟨m,v,hm0,hv,by linarith only [hv,hv3,Nat.mul_le_mul_left m hp,Nat.zero_le D],hv2⟩

set_option maxHeartbeats 1500000 in
lemma carries (hd : 0<D) (hdf : D^2 ∣ F) (hr : p^4+p^3+p^2+p+1=F*h)
    (hm : m*p=D+m+v) :
    ∃ H K, A m v = D*H ∧ H+B m v = D*K := by
  let n := m+v
  have hn : m*p=D+n := by unfold n;omega
  have ht : D^2 ∣ A m v+D*B m v := by
    have h1 := dvd_mul_of_dvd_left (hdf.trans (dvd_mul_right _ h)) (m^4)
    apply (Nat.dvd_add_left (dvd_mul_right (D^2)
      (D^2+4*D*n+6*n^2+D*m+3*n*m+m^2))).mp
    rw [show A m v+D*B m v+D^2*(D^2+4*D*n+6*n^2+D*m+3*n*m+m^2)=F*h*m^4 by
      rw [← hr]
      calc
        _ = (D+n)^4+(D+n)^3*m+(D+n)^2*m^2+(D+n)*m^3+m^4 := by unfold n A B;ring
        _ = _ := by rw [← hn];ring]
    exact h1
  have hc : D ∣ A m v := (Nat.dvd_add_left (dvd_mul_right _ _)).mp
    ((dvd_pow_self D (by decide : 2≠0)).trans ht)
  obtain ⟨H,hH⟩ := hc
  rw [hH,← mul_add,sq] at ht
  obtain ⟨K,hK⟩ := (Nat.mul_dvd_mul_iff_left hd).mp ht
  exact ⟨H,K,hH,hK⟩

lemma common {W : ℕ} (hm : m≤W) (hv : v≤W) (h0 : 0<m)
    (hH : A m v = D*H) (hK : H+B m v = D*K) :
    D ≤ 80*W^3 ∧ D*H≤31*W^4 ∧ (W≤D → D*K≤80*W^3) := by
  have hw := h0.trans_le hm
  have ha : D*H ≤ 31*W^4 := by
    rw [← hH]
    unfold A
    calc
      _ ≤ 5*W^4+10*W^3*W+10*W^2*W^2+5*W*W^3+W^4 := by gcongr
      _ = _ := by ring
  have hb : B m v ≤ 49*W^3 := by
    unfold B
    calc
      _ ≤ 10*W^3+20*W^2*W+15*W*W^2+4*W^3 := by gcongr
      _ = _ := by ring
  have hk : W≤D → D*K≤80*W^3 := by
    intro h
    have h1 : H ≤ 31*W^3 := by
      apply Nat.le_of_mul_le_mul_left _ hw
      linarith only [ha,Nat.mul_le_mul_right H h]
    omega
  refine ⟨?_,ha,hk⟩
  rcases le_total W D with h|h
  · have hk0 : 0<K := Nat.pos_of_ne_zero (by
      intro ht
      have hx : 0<B m v := by unfold B;positivity
      rw [ht,mul_zero] at hK
      omega)
    exact (Nat.le_mul_of_pos_right _ hk0).trans (hk h)
  exact h.trans ((show W≤W^3 by simpa using Nat.pow_le_pow_right hw (by decide : 1≤3)).trans
    (Nat.le_mul_of_pos_left _ (by decide)))

set_option maxHeartbeats 1600000 in
lemma residual (hm : 0<m) (hv : v≤m)
    (hH : A m v = D*H) (hK : H+B m v = D*K) :
    B m v ≤ 2*H^2 ∨ B m v ≤ K*C m v ∨ m ≤ 16*v^3 := by
  have hi : 2*H^2+2*H*B m v = K*C m v+K*m*B m v := by
    have he : 2*A m v = C m v + m*B m v := by unfold A B C;ring
    linarith only [congrArg (fun x => x*H) hK,congrArg (fun x => x*K) hH,congrArg (fun x => x*K) he]
  by_cases hx : B m v ≤ 2*H^2
  · exact .inl hx
  right
  by_cases hy : B m v ≤ K*C m v
  · exact .inl hy
  right
  have h : 2*H=K*m := by
    rcases lt_trichotomy (2*H) (K*m) with h|h|h
    · linarith only [hi,lt_of_not_ge hx,Nat.mul_le_mul_right (B m v) (Nat.succ_le_of_lt h),
        Nat.zero_le (K*C m v)]
    · exact h
    linarith only [hi,lt_of_not_ge hy,Nat.mul_le_mul_right (B m v) (Nat.succ_le_of_lt h),
      Nat.zero_le (H^2)]
  have hk : 0<K := Nat.pos_of_ne_zero (by
    intro ht
    have hx : 0<B m v := by unfold B;positivity
    rw [ht,mul_zero] at hK
    omega)
  have he : K*m^2=10*m^2*v^2+12*m*v^3+4*v^4 := by
    apply Nat.eq_of_mul_eq_mul_left hk
    unfold C at hi
    linarith only [hi,congrArg (fun x => x*B m v) h,congrArg (fun x => x^2) h]
  have hv0 : 0<v := Nat.pos_of_ne_zero (by
    intro ht
    rw [ht] at he
    norm_num only [zero_pow,OfNat.ofNat_ne_zero,mul_zero,zero_add] at he
    exact (show 0<K*m^2 by positivity).ne' he)
  have hh : 10*v^2 < K := by
    by_contra! hx
    linarith only [he,Nat.mul_le_mul_right (m^2) hx,
      show 0<12*m*v^3 by positivity,Nat.zero_le (v^4)]
  apply Nat.le_of_mul_le_mul_left _ hm
  linarith only [he,Nat.mul_le_mul_right (m^2) (Nat.succ_le_of_lt hh),Nat.mul_le_mul_right (v^3) hv]

set_option maxHeartbeats 1400000 in
lemma local_d (hd : 0<D) (hm : 0<m) (h1 : D≤m*p) (h2 : m*p≤8*D)
    (ha : v*a≤5*D*p) (hmd : m≤D) (hH : A m v = D*H) (hK : H+B m v = D*K) :
    p^5 ≤ 2^23*D^3 ∨ a^2 ≤ 2^23*D^3 ∨ a^3 ≤ 2^11*D^2*p^4 ∨
    a^3 ≤ 2^16*D^2*p^3 := by
  rcases le_total m v with hv|hv
  · have hD := (common hv le_rfl hm hH hK).1
    right;right;right
    apply Nat.le_of_mul_le_mul_left _ hd
    linarith only [Nat.mul_le_mul_right (a^3) hD,Nat.pow_le_pow_left ha 3,
      Nat.zero_le (D^3*p^3)]
  obtain ⟨_,hA,hB⟩ := common le_rfl hv hm hH hK
  have hb : 10*m^3 ≤ B m v := by unfold B;omega
  rcases residual hm hv hH hK with hs|hs|hs
  · left
    have hD : D^2 ≤ 193*m^5 := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos hm 3)
      linarith only [Nat.mul_le_mul_left (D^2) (hb.trans hs),Nat.pow_le_pow_left hA 2,
        Nat.zero_le (m^8)]
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hd 2)
    linarith only [Nat.mul_le_mul_right (p^5) hD,Nat.pow_le_pow_left h2 5,Nat.zero_le (D^5)]
  · right;left
    have hC : C m v ≤ 13*m^2*v^2 := by
      unfold C
      linarith only [Nat.mul_le_mul_left (m*v^2) hv,Nat.mul_le_mul_right (v^2) (Nat.pow_le_pow_left hv 2)]
    have hD : D ≤ 104*m^2*v^2 := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos hm 3)
      linarith only [Nat.mul_le_mul_left D (hb.trans hs),Nat.mul_le_mul (hB hmd) hC]
    have hp0 : 0<p := Nat.pos_of_ne_zero (by intro hx;rw [hx,mul_zero] at h1;omega)
    apply Nat.le_of_mul_le_mul_left _ (show 0<D*p^2 by positivity)
    linarith only [Nat.mul_le_mul_right (p^2*a^2) hD,Nat.pow_le_pow_left (Nat.mul_le_mul h2 ha) 2,
      Nat.zero_le (D^4*p^2)]
  right;right;left
  have hD := h1.trans (Nat.mul_le_mul_right p hs)
  apply Nat.le_of_mul_le_mul_left _ hd
  linarith only [Nat.mul_le_mul_right (a^3) hD,Nat.mul_le_mul_left p (Nat.pow_le_pow_left ha 3),
    Nat.zero_le (D^3*p^4)]

end Strong

set_option maxHeartbeats 1500000 in
lemma norm_strong (pp : p.Prime) (hp16 : 16≤p) (hpa : p<a) (hh : 0<h)
    (hd : 0<D) (hdf : D^2 ∣ F) (hr : p^4+p^3+p^2+p+1=F*h)
    (hf : F*h ≤ 2*p^4) (hw : Y=F*D) (he : p^4 ∣ Y+j) (haj : 2*a*j ≤ 5*Y) :
    F^17 ≤ 2^97*Y^12 ∨ F^3*a^2 ≤ 2^23*Y^3 ∨ F*a^3 ≤ 2^11*Y^2*h ∨
      F^5*a^12 ≤ 2^64*Y^8*h^3 := by
  obtain ⟨m,v,hm,hmp,hm8,hv⟩ := Strong.coeffs hp16 hpa hh hd hdf hr hf hw he haj
  obtain ⟨H,K,hH,hK⟩ := Strong.carries hd hdf hr hmp
  have hmd : m≤D := by linarith only [hm8,Nat.mul_le_mul_left m hp16,Nat.zero_le D]
  have h4 : p^4 ≤ F*h := by omega
  rcases Strong.local_d hd hm (by omega : D≤m*p) hm8 hv hmd hH hK with hs|hs|hs|hs
  · left
    calc
      _ = F^12*F^5 := by ring
      _ ≤ F^12*(2*p^4)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        ((Nat.le_mul_of_pos_right _ hh).trans hf) _)
      _ = 32*F^12*(p^5)^4 := by ring
      _ ≤ 32*F^12*(2^23*D^3)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 4)
      _ = _ := by rw [hw];ring
  · exact .inr (.inl ((Nat.mul_le_mul_left (F^3) hs).trans_eq (by rw [hw];ring)))
  · right;right;left
    calc
      _ ≤ F*(2^11*D^2*p^4) := Nat.mul_le_mul_left _ hs
      _ ≤ F*(2^11*D^2*(F*h)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4)
      _ = _ := by rw [hw];ring
  right;right;right
  calc
    _ = F^5*(a^3)^4 := by ring
    _ ≤ F^5*(2^16*D^2*p^3)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 4)
    _ = 2^64*F^5*D^8*(p^4)^3 := by ring
    _ ≤ 2^64*F^5*D^8*(F*h)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 _)
    _ = _ := by rw [hw];ring

end Empty.Wheel
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
namespace Empty.Wheel

variable {a b c e s α β i L G j : ℕ}

lemma tight {p q t : ℕ} (hq : q=13 ∨ q=61) (hp : q<p)
    (op : Odd p) (hd : q^t ∣ row p) : (q^t)^50 ≤ p^77 := by
  rcases hq with rfl|rfl
  · exact Pad13.tight p t hp op hd
  exact Pad61.tight p t hp hd

private lemma sq13 {p t g : ℕ} (pp : p.Prime) (op : Odd p) (hp : p≠3)
    (hs : sig (p^2)=13^t*g) (ht : 0<g) : (13^t)^23 ≤ g^77 := by
  have hrow : row p=13^t*g := by
    rw [← hs,sig_pp pp]
    simp [Finset.sum_range_succ,row]
    ring
  by_cases hl : 13<p
  · have hv := Pad13.tight p t hl op ⟨g,hrow⟩
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (pow_pos (show 0<13 by decide) t) 77)
    calc
      _ = ((13^t)^50)^2 := by ring
      _ ≤ (p^77)^2 := Nat.pow_le_pow_left hv _
      _ = (p^2)^77 := by ring
      _ ≤ (13^t*g)^77 := Nat.pow_le_pow_left (by unfold row at hrow;omega) _
      _ = _ := by rw [mul_pow]
  have hn : ¬13 ∣ row p := by
    exact (show ∀ p : Fin 14, Nat.Prime p.val → p.val≠3 → ¬13 ∣ row p.val
      by decide +kernel) ⟨p,by omega⟩ pp hp
  have h0 : t=0 := by
    by_contra h
    exact hn ((dvd_pow_self 13 h).trans (show 13^t ∣ row p from ⟨g,hrow⟩))
  rw [h0,pow_zero,one_pow]
  exact Nat.one_le_pow _ _ ht

set_option maxHeartbeats 1300000 in
lemma cost13 (d : Data a b c 13 e s) (u : Budget a b 13 s α β i L G j)
    (hd : b ∣ row a ∨ a ∣ row b) : (weight 13 s)^23 ≤ 13^46*G^77 := by
  have v := all_support d u hd (by decide)
  let f := fun p : ℕ => sig (p^s.factorization p)
  let t := fun p : ℕ => (f p).factorization 13
  let g := fun p : ℕ => f p/13^(t p)
  let D := s.primeFactors
  have hf : ∀ p ∈ D, f p ≠ 0 := fun p hp =>
    (sig_pos (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)).ne'
  have hg : ∀ p, f p = 13^(t p)*g p := fun p =>
    (Nat.mul_div_cancel' (Nat.ordProj_dvd (f p) 13)).symm
  have hg0 : ∀ p ∈ D, 0 < g p := by
    intro p hp
    exact Nat.pos_of_ne_zero (by intro h;apply hf p hp;rw [hg p,h,mul_zero])
  have hs : sig s = ∏ p ∈ D, f p := v.prod_eq
  have ht : tailQ 13 s = ∏ p ∈ D, 13^(t p) := by
    unfold tailQ
    rw [hs,Nat.factorization_prod_apply hf,Finset.prod_pow_eq_pow_sum]
  have hgp : G = ∏ p ∈ D, g p := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < tailQ 13 s from pow_pos d.pq.pos _)
    rw [← u.hG,hs,ht,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p _ => hg p)
  have h3m : 3 ∈ D := v.h3
  have h03 : f 3=13 := by
    unfold f
    rw [v.three_sq,sig_pp (by decide : Nat.Prime 3)]
    norm_num [Finset.sum_range_succ]
  have ha : 13^(t 3) ≤ 13 := by
    exact (Nat.le_of_dvd (by rw [h03];decide) (show 13^(t 3) ∣ f 3 from ⟨_,hg _⟩)).trans_eq h03
  have hb : (∏ p ∈ D.erase 3, 13^(t p))^23 ≤ (∏ p ∈ D.erase 3, g p)^77 := by
    rw [← Finset.prod_pow,← Finset.prod_pow]
    refine Finset.prod_le_prod ?_
    intro p hp
    obtain ⟨h3,hp'⟩ := Finset.mem_erase.mp hp
    have pp := Nat.prime_of_mem_primeFactors hp'
    have he := hg p
    unfold f at he
    rcases d.tail_even hp' with h|h
    · rw [h] at he
      exact sq13 pp (d.odd_s.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp')) h3 he (hg0 p hp')
    have h0 : t p=0 := by
      by_contra hn
      rw [h] at he
      have hv : 13 ∣ sig (p^4) := (dvd_pow_self 13 hn).trans ⟨_,he⟩
      exact (show ¬ (13=4+1 ∨ 4+1 ∣ 13-1) by decide) (prime_index pp d.pq (by decide) hv)
    rw [h0,pow_zero,one_pow]
    exact Nat.one_le_pow _ _ (hg0 p hp')
  unfold weight
  rw [ht,hgp,← Finset.mul_prod_erase D (fun p => 13^(t p)) h3m,← Finset.mul_prod_erase D g h3m]
  rw [← mul_assoc,mul_pow,show (46:ℕ)=2*23 by decide,pow_mul]
  apply Nat.mul_le_mul (Nat.pow_le_pow_left (by rw [sq];exact Nat.mul_le_mul_left _ ha) _)
  exact hb.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (hg0 3 h3m)) _)

end Empty.Wheel
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
namespace Empty.Grid
variable {a b c q e s α β i L G j : ℕ}

structure ForceOne (a b q α β i L : ℕ) : Prop where
  a50 : (q^α)^50 ≤ a^77
  b50 : (q^β)^50 ≤ b^77
  l3 : 2^3 ≤ L
  cost : a^570*b^570*(q^i)^661*L^1425*2^37317 ≤ (q^α)^2086*(q^β)^2086

set_option maxHeartbeats 2000000 in
private lemma price_one {I W Z X R v : ℕ}
    (h : v^5331*W^13 ≤ Z^285)
    (hI : I=W*X*R)
    (hd : Z^7*a^2*b^2*I^2*L^5 ≤ X^7*R^7) :
    a^570*b^570*I^661*L^1425*v^37317 ≤ X^2086*R^2086 := by
  calc
    _ = (v^5331*W^13)^7*(X^91*R^91*a^570*b^570*I^570*L^1425) := by rw [hI];ring
    _ ≤ (Z^285)^7*(X^91*R^91*a^570*b^570*I^570*L^1425) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 7)
    _ = (Z^7*a^2*b^2*I^2*L^5)^285*(X^91*R^91) := by ring
    _ ≤ (X^7*R^7)^285*(X^91*R^91) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd 285)
    _ = _ := by ring

lemma force_one (d : Budget a b q s α β i L G j) (d0 : Data a b c q e s)
    (h3 : 3 ∣ q-1) (hd : a ∣ row b) : ForceOne a b q α β i L := by
  have hq := Wheel.primes d0 d (.inr hd) h3
  have hZ := d.large60 d0 h3
  refine ⟨Wheel.tight hq d.h.hqa d.h.oa d.h.hA,
    Wheel.tight hq (d.h.hqa.trans d.h.hab) d.h.ob d.h.hB,?_,
    price_one ?_ d.hI (lt_of_not_ge d.limit).le⟩
  · have := d.h.hLq
    omega
  rcases hq with rfl|rfl
  · have hh : 2^5331 ≤ (13^3*G)^208 := by
      calc
        _ ≤ 2^(60*208) := Nat.pow_le_pow_right (by decide) (by decide)
        _ ≤ _ := by rw [pow_mul];exact Nat.pow_le_pow_left hZ _
    have hw : (weight 13 s)^13 ≤ (13^3*G)^77 := by
      refine (Nat.pow_le_pow_right d0.weight_pos (by decide : 13 ≤ 23)).trans ?_
      refine (Wheel.cost13 d0 d (.inr hd)).trans ?_
      rw [mul_pow,← pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide))
    exact (Nat.mul_le_mul hh hw).trans_eq (pow_add _ 208 77).symm
  exact Wheel.power61 d0 d (.inr hd) hZ

end Empty.Grid
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux SmallRows
namespace Empty.Wheel
variable {p r G U M T F h s : ℕ}

private lemma combined {k n : ℕ} (pp : p.Prime) (pr : r.Prime) (hne : r≠p)
    (h0 : 0<n) (hr : 1 ≤ n.factorization r) (hp : k ≤ n.factorization p) :
    r*p^k ≤ n :=
  Nat.le_of_dvd h0 ((((Nat.coprime_primes pr pp).mpr hne).pow_right k).mul_dvd_of_dvd_of_dvd (by
      simpa only [pow_one] using (pr.pow_dvd_iff_le_factorization h0.ne').mpr hr)
      ((pp.pow_dvd_iff_le_factorization h0.ne').mpr hp))

private lemma split61 (pp : p.Prime) (pr : r.Prime) (hne : r≠p)
    (hu : 0<U) (hm : 0<M) (ht : 0<T) (hg : 0<G)
    (hp : p^4 ∣ G*(U*M*T)) (hr : r^2 ∣ G*(U*M*T))
    (h1 : G < p^2) (h2 : G < r) :
    r ≤ U ∨ r^2 ≤ M ∨ r*p^2 ≤ M ∨ r^2 ≤ T ∨
      (r*p ≤ T ∨ p^2 ≤ U) ∧ (r*p^2 ≤ T ∨ p ≤ U) := by
  by_cases hU : r ≤ U
  · exact .inl hU
  right
  by_cases hM : r^2 ≤ M
  · exact .inl hM
  right
  by_cases hM' : r*p^2 ≤ M
  · exact .inl hM'
  right
  have h0 : G*(U*M*T)≠0 := by positivity
  have hpf := (pp.pow_dvd_iff_le_factorization h0).mp hp
  have hrf := (pr.pow_dvd_iff_le_factorization h0).mp hr
  rw [Nat.factorization_mul hg.ne' (show U*M*T≠0 by positivity),
    Nat.factorization_mul (show U*M≠0 by positivity) ht.ne',
    Nat.factorization_mul hu.ne' hm.ne',Finsupp.add_apply,Finsupp.add_apply,
    Finsupp.add_apply] at hpf hrf
  have hG1 : ¬2 ≤ G.factorization p :=
    fun h => h1.not_ge (Nat.le_of_dvd hg ((pp.pow_dvd_iff_le_factorization hg.ne').mpr h))
  have hG2 : ¬1 ≤ G.factorization r := by
    intro h
    have := Nat.le_of_dvd hg ((pr.pow_dvd_iff_le_factorization hg.ne').mpr h)
    rw [pow_one] at this
    omega
  have hU1 : ¬1 ≤ U.factorization r := by
    intro h
    have := Nat.le_of_dvd hu ((pr.pow_dvd_iff_le_factorization hu.ne').mpr h)
    rw [pow_one] at this
    omega
  have hM2 : ¬2 ≤ M.factorization r :=
    fun h => hM (Nat.le_of_dvd hm ((pr.pow_dvd_iff_le_factorization hm.ne').mpr h))
  have hT1 : 1 ≤ T.factorization r := by omega
  by_cases hT : 2 ≤ T.factorization r
  · exact .inl (Nat.le_of_dvd ht ((pr.pow_dvd_iff_le_factorization ht.ne').mpr hT))
  right
  have hm1 : 1 ≤ M.factorization r := by omega
  have hm2 : ¬2 ≤ M.factorization p := fun h => hM' (combined pp pr hne hm hm1 h)
  constructor
  · by_cases h : 1 ≤ T.factorization p
    · left
      simpa only [pow_one] using combined pp pr hne ht hT1 h
    right
    exact Nat.le_of_dvd hu ((pp.pow_dvd_iff_le_factorization hu.ne').mpr (by omega))
  by_cases h : 2 ≤ T.factorization p
  · exact .inl (combined pp pr hne ht hT1 h)
  right
  simpa only [pow_one] using Nat.le_of_dvd hu ((pp.pow_dvd_iff_le_factorization hu.ne').mpr
    (show 1 ≤ U.factorization p by omega))

def Capacity61 (s G U M T p F : ℕ) : Prop :=
  F ≤ 2^16 ∨
    (p ≤ G ∧ (2^1113*(weight 61 s)^17*p^7 ≤ F^18*(61^3*G)^57 ∨
      ∃ r, 0<r ∧ 2^1113*(weight 61 s)^17*p^74 ≤ F^18*(61^3*G)^57*(2*r^2)^17 ∧
        (p^2 ≤ G ∨ r ≤ G ∨ r ≤ U ∨ r^2 ≤ M ∨ r*p^2 ≤ M ∨ r^2 ≤ T ∨
          (r*p ≤ T ∨ p^2 ≤ U) ∧ (r*p^2 ≤ T ∨ p ≤ U))))

set_option maxHeartbeats 1200000 in
lemma packing61 {a b c e α β i L j : ℕ} (d : Data a b c 61 e s)
    (u : Budget a b 61 s α β i L G j) (hd : b ∣ row a ∨ a ∣ row b)
    (hu : 0<U) (hm : 0<M) (ht : 0<T) (hW : weight 61 s+j=U*M*T) :
    ∃ p F h, 0<p ∧ 0<F ∧ 0<h ∧ F ≤ 2*p^4 ∧
      2^1113*(weight 61 s)^17*h^45 ≤ F^18*(61^3*G)^57 ∧
      (Capacity61 s G U M T p F ∨ F^9 ≤ 2^19*(weight 61 s)^4 ∨ F*a ≤ 16*weight 61 s*h ∨
      F^3*a^4 ≤ 2^9*(weight 61 s)^4*h ∧ a^20 ≤ 2^99*(weight 61 s)^11*h^14) := by
  obtain ⟨p,F,h,hp,hF,h0,hcost⟩ := origin61 d u hd
  have hf := (Nat.le_mul_of_pos_right _ hp.hg).trans (hp.val_le (by decide))
  refine ⟨p,F,h,hp.hp,hp.hx,hp.hg,hf,hcost,?_⟩
  by_cases hv : F ≤ 2^16
  · exact .inl (.inl hv)
  rcases hp.src with h1|⟨pp,_,_,_,⟨t,hi⟩,hr⟩
  · have := h1.2.1
    omega
  by_cases hd' : p ∣ G
  · left
    rcases h0 pp hd' with h13|h7|⟨r,pr,hne,hrs,h2⟩
    · exact .inl (hf.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h13 _)).trans (by decide)))
    · exact .inr ⟨Nat.le_of_dvd u.hg hd',.inl h7⟩
    refine .inr ⟨Nat.le_of_dvd u.hg hd',.inr ⟨r,pr.pos,h2,?_⟩⟩
    by_cases hg1 : p^2 ≤ G
    · exact .inl hg1
    right
    by_cases hg2 : r ≤ G
    · exact .inl hg2
    have hs : s ∣ G*(U*M*T) := by rw [← hW,u.hbal];exact dvd_mul_left _ _
    exact .inr (split61 pp pr hne hu hm ht u.hg (hp.dvd.trans hs) (hrs.trans hs)
      (lt_of_not_ge hg1) (lt_of_not_ge hg2))
  right
  have he : p^4 ∣ weight 61 s+j := by
    apply ((pp.coprime_iff_not_dvd.mpr hd').pow_left 4).dvd_of_dvd_mul_left
    rw [u.hbal]
    exact dvd_mul_of_dvd_right hp.dvd _
  have hw : weight 61 s=61^((sig s).factorization 61+1) := by rw [pow_succ']
  exact half_four d.pq u.h.hq pp hp.hg hr hi hw hF (by omega)
    he u.haj u.hj u.hjq

end Empty.Wheel
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
namespace Empty.Wheel
variable {a b q s α β i L G j u W I : ℕ}

set_option maxHeartbeats 900000 in
private lemma gap_aux (ha : 11 ≤ a) (hab : a+2 ≤ b)
    (hA : row a = b*u) (hi : 0<I)
    (he : j*(a^2*b*I)=W*(a+1+u)*b*I+W*u*I+W*L*u*row b)
    (hn : j*a ≠ W+j*(u+1)) :
    b^2 ≤ 2^4*W*a^2 ∨ I ≤ 2^2*W*a*L := by
  have hu : u+1 ≤ a := by
    unfold row at hA
    by_contra! ht
    have hw := Nat.mul_le_mul hab (show a ≤ u by omega)
    linarith only [hw,hA,ha]
  have ha0 : 0<a := by omega
  have hb0 : 0<b := by omega
  have hA0 : 0<u := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hA;unfold row at hA;omega)
  have hA2 : b*u ≤ 2*a^2 := by
    rw [← hA]
    unfold row
    nlinarith only [ha]
  have hB2 : row b ≤ 2*b^2 := by
    unfold row
    nlinarith only [ha,hab]
  rcases lt_or_gt_of_ne hn with h|h
  · left
    have ht : a^2 ≤ W*(u+1)^2 := by
      apply Nat.le_of_mul_le_mul_right _ (show 0<b*I by positivity)
      linarith only [Nat.mul_le_mul_right (a^2*b*I) (show j*a+1 ≤ W+j*(u+1) by omega),
        congrArg (fun x => x*a) he,congrArg (fun x => x*(u+1)) he,
        Nat.mul_le_mul_left (W*u*I+W*L*u*row b) hu]
    have hu' : b*(u+1) ≤ 4*a^2 := by
      linarith only [hA2,Nat.mul_le_mul_left b hA0]
    apply Nat.le_of_mul_le_mul_left _ (pow_pos ha0 2)
    calc
      _ ≤ W*(u+1)^2*b^2 := Nat.mul_le_mul_right _ ht
      _ = W*(b*(u+1))^2 := by ring
      _ ≤ W*(4*a^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu' _)
      _ = _ := by ring
  right
  have hlow : u*a ≤ b*(u+1)^2 := by
    exact (Nat.mul_le_mul_left u (show a≤b by omega)).trans (by
      rw [mul_comm u b]
      exact Nat.mul_le_mul_left _ (by nlinarith))
  have ht : a^2*b*I ≤ W*L*u*row b*a := by
    linarith only [Nat.mul_le_mul_right (a^2*b*I) (show W+j*(u+1)+1 ≤ j*a by omega),
      congrArg (fun x => x*a) he,congrArg (fun x => x*(u+1)) he,
      Nat.mul_le_mul_left (W*I) hlow,Nat.zero_le ((W*u*I+W*L*u*row b)*(u+1))]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < b*(a^2*b) by positivity)
  calc
    _ = b*(a^2*b*I) := by ring
    _ ≤ b*(W*L*u*row b*a) := Nat.mul_le_mul_left _ ht
    _ = W*L*a*(b*u*row b) := by ring
    _ ≤ W*L*a*(2*a^2*(2*b^2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hA2 hB2)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
lemma gap (d : Budget a b q s α β i L G j) (hf : b ∣ row a) :
    b^2 ≤ 2^4*weight q s*a^2 ∨ q^i ≤ 2^2*weight q s*a*L := by
  obtain ⟨u,hA⟩ := hf
  have hw : weight q s = q^((sig s).factorization q+1) := by rw [pow_succ']
  have hn : j*a ≠ weight q s+j*(u+1) := by
    intro h
    have hd : j ∣ weight q s := by
      apply (Nat.dvd_add_left (dvd_mul_right j (u+1))).mp
      rw [← h]
      exact dvd_mul_right _ _
    have hc : Nat.Coprime j (weight q s) := by
      rw [hw]
      exact (d.h.pq.coprime_iff_not_dvd.mpr d.hjq).symm.pow_right _
    have := Nat.eq_one_of_dvd_one (hc.dvd_of_dvd_mul_left (by rw [mul_one];exact hd))
    have := d.hj
    omega
  refine gap_aux d.h.ha (odd_lt_add_two d.h.oa d.h.ob d.h.hab) hA (pow_pos d.h.pq.pos _) ?_ hn
  have h0 : (weight q s+j)*a^2*b^2*q^i=weight q s*(row a*row b)*(q^i+L) := by
    have hx := congrArg (fun x => weight q s*x) d.he
    rw [d.hI] at hx ⊢
    linarith only [hx]
  apply Nat.eq_of_mul_eq_mul_left d.h.pb.pos
  have h1 : row a*row b=b*((a^2*b+(a+1+u)*b+u)) := by
    unfold row at hA ⊢
    linarith only [congrArg (fun x => x*(b+1)) hA]
  have h2 : row a*row b=b*u*row b := by rw [hA]
  rw [mul_add] at h0
  linarith only [h0,congrArg (fun x => weight q s*x*q^i) h1,
    congrArg (fun x => weight q s*x*L) h2]

end Empty.Wheel
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
namespace Empty.Wheel
variable {a b q α β i T L : ℕ}

structure StartCore (a b q α β i T L : ℕ) : Prop where
  xa : q^α ≤ a
  xb : b*q^α ≤ 2*a^2
  rb : q^β ≤ 2*b^2
  xr : q^α ≤ q^β
  yr : a*q^α*q^β ≤ q^i
  il : 16*a^2*L ≤ q^i
  it : a^2*b ≤ q^i
  lo : q^β ≤ q^i
  Tlo : q^i ≤ a^2*b*T
  Thi : a^2*b*T ≤ 2*q^i
  same : q^α ∣ b-a → q^α ≤ T ∨ q^α ≤ L
  cross : q^α ∣ a+b+1 → q^α ≤ 2^2*T^2 ∨ q^α ≤ 2^2*L^2
  G2 : a*((q^α)^2*q^β) ≤ 4*q^i ∨ (q^α)^2*q^β ≤ 32*a^2*L
  G4 : b*q^β ≤ 2*q^i ∨ q^β ≤ 8*L*b

set_option maxHeartbeats 1200000 in
private lemma core_roots (d : Input a b q α β i L) (hc : α ≤ β)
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

set_option maxHeartbeats 1800000 in
lemma StartCore.make (d : Input a b q α β i L) (hba : b ∣ row a)
    (hc : α ≤ β) (ds : Interpolation.Setup a b q α β i T L 2 1) :
    StartCore a b q α β i T L := by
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
  obtain ⟨hs,hc'⟩ := core_roots d hc (by omega) ht
  exact ⟨hx,hxb,hrb,Nat.pow_le_pow_right d.pq.pos hc,d.hi,d.hla,hIT,
    Nat.pow_le_pow_right d.pq.pos (by omega),by omega,by omega,hs,hc',
    hq.2,shift_b d ht⟩

end Empty.Wheel
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux.Empty.Wheel
open RedBEulerTopThreeProductAux

variable {a b c e s α β i L G j p F h Y Z : ℕ}

set_option maxHeartbeats 1250000 in
lemma square_charge_b (d : Data a b c 61 e s) (u : Budget a b 61 s α β i L G j)
    (hba : b ∣ row a) (hp : Cell a 61 s 4 p F h) (hp16 : 16 ≤ p)
    (hm : p^2*61^β ∣ row b) (hc : 2^1113*Y^17*h^45 ≤ F^18*Z^57) :
    2^1489*Y^17*(61^β)^36 ≤ b^72*Z^57 := by
  have hb := d.b7
  have ha := d.qa
  have hab := u.h.hab
  have h3 : 3 ∣ row b := by
    have he : sig (a^2) = row a := by
      rw [sig_pp d.pa]
      simp [Finset.sum_range_succ,row]
      ring
    obtain ⟨k,hk⟩ := (prime_index d.pa d.pb (by decide)
      (he.symm ▸ hba : b ∣ sig (a^2))).resolve_left (by omega)
    exact ⟨3*k^2+3*k+1,by unfold row;rw [show b=3*k+1 by omega];ring⟩
  have pp : p.Prime := by
    rcases hp.src with hh|hh
    · have := hh.1;omega
    exact hh.1
  have hp3 : Nat.Coprime p 3 :=
    (Nat.coprime_primes pp (by decide : Nat.Prime 3)).mpr (by omega)
  have hm' : p^2*(3*61^β) ∣ row b := by
    rw [mul_left_comm]
    exact ((hp3.symm.pow_right 2).mul_right
      ((show Nat.Coprime 3 61 by decide).pow_right β)).mul_dvd_of_dvd_of_dvd h3 hm
  have hx := square_charge_plus (all_support d u (.inl hba) (by decide))
    hp hp16 d.pb (by omega) hm' hc
  apply le_trans _ hx
  rw [show (1489:ℕ)=1432+57 by decide,pow_add,mul_pow]
  calc
    _ = 2^1432*Y^17*(2^57*(61^β)^36) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))

end RedBOneOutsideHighValuationAux.Empty.Wheel

namespace RedBOneOutsideHighValuationAux.Empty.Wheel

set_option maxHeartbeats 1200000 in
lemma fourth_slot {I F p L h N : ℕ} (pp : Nat.Prime p) (op : Odd p) (hN : Odd N)
    (he : I=F^3*N) (ht : p^4 ∣ I+L) (hr : p^4+p^3+p^2+p+1=F*h) :
    p^4≤N ∨ p≤L*h^3 := by
  by_contra! hsmall
  obtain ⟨k,hk⟩ := op
  let V := L*h^3*(2*k)^3
  have hV : V<p^4 := by
    calc
      _ < p*(2*k)^3 := Nat.mul_lt_mul_of_pos_right hsmall.2 (pow_pos (by have := pp.two_le;omega) _)
      _ ≤ p*p^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring
  let W := F*h*(2*k)
  have hW : W+1=p^5 := by unfold W;rw [← hr,hk];ring
  have hw : p^4 ∣ W^3+1 := by
    have hu : W≤W^2+1 := by nlinarith
    refine ⟨p*(W^2+1-W),?_⟩
    rw [← mul_assoc,← pow_succ,← hW]
    have hs := Nat.sub_add_cancel hu
    linarith only [congrArg (fun x => (W+1)*x) hs]
  have ha : p^4 ∣ N*W^3+V := by
    rw [show N*W^3+V=(I+L)*h^3*(2*k)^3 by unfold W V;rw [he];ring]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht _) _
  have hb : p^4 ∣ N*W^3+N := by
    simpa only [mul_add, mul_one] using dvd_mul_of_dvd_right hw N
  have heq : N=V := by
    rcases le_total N V with h|h
    · have hd := Nat.dvd_sub ha hb
      rw [Nat.add_sub_add_left] at hd
      by_contra hn
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt (lt_of_le_of_ne h hn)) hd
      omega
    have hd := Nat.dvd_sub hb ha
    rw [Nat.add_sub_add_left] at hd
    by_contra hn
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt (lt_of_le_of_ne h (Ne.symm hn))) hd
    omega
  have h2 : 2 ∣ N := by
    rw [heq]
    exact dvd_mul_of_dvd_right ((dvd_mul_right 2 k).trans (dvd_pow_self _ (by decide : 3≠0))) _
  obtain ⟨d,hd⟩ := hN
  omega

end RedBOneOutsideHighValuationAux.Empty.Wheel

namespace RedBOneOutsideHighValuationAux

namespace Empty.Wheel
variable {a b c e s α β i L G j F h p Y I D E X R U M T Z : ℕ}

set_option maxHeartbeats 950000 in
private lemma cube_short (hr : p^4+p^3+p^2+p+1=F*h) :
    ∃ V, (F*h)^3=1+3*p+p^2*V := by
  refine ⟨6+10*p+15*p^2+18*p^3+19*p^4+18*p^5+15*p^6+10*p^7+6*p^8+3*p^9+p^10,?_⟩
  rw [← hr]
  ring


set_option maxHeartbeats 1100000 in
private lemma cubic_low {N : ℕ} (hn : 0<N) (hh : 0<h)
    (hr : p^4+p^3+p^2+p+1=F*h) (hp : 16≤p)
    (hf : F*h ≤ 2*p^4) (ht : p^2 ∣ I+L) (he : I=F^3*N)
    (hg : p ≤ 4*L*h^3) :
    F^72 ≤ 2^206*h^180*I^17*L^67 ∨ F ≤ 2^3*h^5*L^2 := by
  obtain ⟨V,hV⟩ := cube_short hr
  have hv : p^2 ∣ (1+3*p)*N+L*h^3 := by
    apply (Nat.dvd_add_left (dvd_mul_right (p^2) (V*N))).mp
    rw [show (1+3*p)*N+L*h^3+p^2*(V*N)=(I+L)*h^3 by
      rw [mul_pow] at hV
      rw [he]
      linarith only [congrArg (fun x => x*N) hV]]
    exact dvd_mul_of_dvd_left ht _
  have h1 := Nat.le_of_dvd (show 0<(1+3*p)*N+L*h^3 by positivity) hv
  by_cases h0 : p ≤ 8*N
  · left
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hh 21)
    calc
      _ = (F*h)^21*F^51 := by ring
      _ ≤ (2*p^4)^21*F^51 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hf _)
      _ = 2^21*F^51*(p^17*p^67) := by ring
      _ ≤ 2^21*F^51*((8*N)^17*(4*L*h^3)^67) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul (Nat.pow_le_pow_left h0 _) (Nat.pow_le_pow_left hg _))
      _ = _ := by rw [he];ring
  right
  have h2 : p^2 ≤ 2*L*h^3 := by
    linarith only [h1,h0,Nat.mul_le_mul_right p (le_of_not_ge h0),hp,Nat.mul_le_mul_left p hp]
  apply Nat.le_of_mul_le_mul_right _ hh
  calc
    _ ≤ 2*p^4 := hf
    _ = 2*(p^2)^2 := by ring
    _ ≤ 2*(2*L*h^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
    _ = _ := by ring

set_option maxHeartbeats 1100000 in
private lemma cubic_high (h32 : 2^5 ≤ h) (hh : 0<h) (hf : F*h ≤ 2*p^4)
    (ht : p^2*F^3 ≤ I)
    (hg : p^8*F^9 ≤ 2^8*I^3 ∨ p^2 ≤ 2^8*(L*h^3)^4) :
    F^11 ≤ I^3 ∨ F^324 ≤ 2^670*h^810*I^82*L^296 := by
  rcases hg with hg|hg
  · left
    apply Nat.le_of_mul_le_mul_left _ (show 0<2^10 by positivity)
    calc
      _ ≤ h^2*F^11 := Nat.mul_le_mul_right _ (by
        rw [show (2:ℕ)^10=(2^5)^2 by decide]
        exact Nat.pow_le_pow_left h32 _)
      _ = (F*h)^2*F^9 := by ring
      _ ≤ (2*p^4)^2*F^9 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hf _)
      _ = 2^2*(p^8*F^9) := by ring
      _ ≤ 2^2*(2^8*I^3) := Nat.mul_le_mul_left _ hg
      _ = _ := by ring
  right
  have h1 : F^7*h ≤ 2*I^2 := by
    calc
      _ = F*h*F^6 := by ring
      _ ≤ 2*p^4*F^6 := Nat.mul_le_mul_right _ hf
      _ = 2*(p^2*F^3)^2 := by ring
      _ ≤ 2*I^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
  have h2 : F ≤ 2^17*L^8*h^23 := by
    apply Nat.le_of_mul_le_mul_right _ hh
    calc
      _ ≤ 2*p^4 := hf
      _ = 2*(p^2)^2 := by ring
      _ ≤ 2*(2^8*(L*h^3)^4)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg _)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hh 41)
  calc
    _ = (F^7*h)^41*F^37 := by ring
    _ ≤ (2*I^2)^41*(2^17*L^8*h^23)^37 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) (Nat.pow_le_pow_left h2 _)
    _ = _ := by
      have hs (d : ℕ) : (d*I^2)^41*(d^17*L^8*h^23)^37 =
          d^670*h^810*I^82*L^296*h^41 := by ring
      exact hs 2

set_option maxHeartbeats 1600000 in
private lemma cubic_elim {d : ℕ} (hd : 0<d) (hh : 0<h)
    (hc : d^1113*Y^17*h^45 ≤ F^18*Z^57)
    (hi : F^3 ≤ I)
    (hs : (F^72 ≤ d^206*h^180*I^17*L^67 ∨ F ≤ d^3*h^5*L^2) ∨
      (F^11 ≤ I^3 ∧ d^5 ≤ h) ∨ F^4 ≤ d*I ∨ F^324 ≤ d^670*h^810*I^82*L^296) :
    d^4246*Y^68 ≤ I^17*Z^228*L^67 ∨
    d^2172*Y^34 ≤ I^6*Z^114*L^36 ∨
    d^14718*Y^187 ≤ I^54*Z^627 ∨
    d^4434*Y^68 ≤ I^18*Z^228 ∨
    d^19364*Y^306 ≤ I^82*Z^1026*L^296 := by
  rcases hs with (hs|hs)|⟨hs,h32⟩|hs|hs
  · left
    apply Nat.le_of_mul_le_mul_left _ (show 0<d^206*h^180 by positivity)
    calc
      _ = (d^1113*Y^17*h^45)^4 := by ring
      _ ≤ (F^18*Z^57)^4 := Nat.pow_le_pow_left hc _
      _ = F^72*Z^228 := by ring
      _ ≤ d^206*h^180*I^17*L^67*Z^228 := Nat.mul_le_mul_right _ hs
      _ = _ := by ring
  · right;left
    apply Nat.le_of_mul_le_mul_left _ (show 0<d^54*h^90 by positivity)
    calc
      _ = (d^1113*Y^17*h^45)^2 := by ring
      _ ≤ (F^18*Z^57)^2 := Nat.pow_le_pow_left hc _
      _ = (F^3)^6*Z^114*F^18 := by ring
      _ ≤ I^6*Z^114*(d^3*h^5*L^2)^18 := Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hi _)) (Nat.pow_le_pow_left hs _)
      _ = _ := by ring
  · right;right;left
    calc
      _ = (d^1113*Y^17*(d^5)^45)^11 := by ring
      _ ≤ (d^1113*Y^17*h^45)^11 := Nat.pow_le_pow_left
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h32 _)) _
      _ ≤ (F^18*Z^57)^11 := Nat.pow_le_pow_left hc _
      _ = (F^11)^18*Z^627 := by ring
      _ ≤ (I^3)^18*Z^627 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs _)
      _ = _ := by ring
  · right;right;right;left
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hd 18)
    calc
      _ = (d^1113*Y^17)^4 := by ring
      _ ≤ (F^18*Z^57)^4 := Nat.pow_le_pow_left
        ((Nat.le_mul_of_pos_right _ (pow_pos hh 45)).trans hc) _
      _ = (F^4)^18*Z^228 := by ring
      _ ≤ (d*I)^18*Z^228 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs _)
      _ = _ := by ring
  right;right;right;right
  apply Nat.le_of_mul_le_mul_left _ (show 0<d^670*h^810 by positivity)
  calc
    _ = (d^1113*Y^17*h^45)^18 := by ring
    _ ≤ (F^18*Z^57)^18 := Nat.pow_le_pow_left hc _
    _ = F^324*Z^1026 := by ring
    _ ≤ d^670*h^810*I^82*L^296*Z^1026 := Nat.mul_le_mul_right _ hs
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma cubic61 {t : ℕ} (ht : p^2 ∣ I+L) (h1 : F^3≤I)
    (hi : I=61^i) (hx : F=61^t) (pp : p.Prime) (op : Odd p)
    (ht4 : 2^5 ≤ h ∨ p^4 ∣ I+L)
    (hr : p^4+p^3+p^2+p+1=F*h) (hp : 16≤p)
    (hv : F*h ≤ 2*p^4) (hh : 0<h) (hl : 4≤L) (ho : ¬61∣L)
    (hc : 2^1113*Y^17*h^45 ≤ F^18*Z^57) :
    2^4246*Y^68 ≤ I^17*Z^228*L^67 ∨
    2^2172*Y^34 ≤ I^6*Z^114*L^36 ∨
    2^14718*Y^187 ≤ I^54*Z^627 ∨
    2^4434*Y^68 ≤ I^18*Z^228 ∨
    2^19364*Y^306 ≤ I^82*Z^1026*L^296 := by
  apply cubic_elim (by decide) hh hc h1
  have hit : t*3 ≤ i := by
    rw [hi,hx,← pow_mul] at h1
    exact (Nat.pow_le_pow_iff_right (by decide : 1<61)).mp h1
  let N := 61^(i-t*3)
  have hN : I=F^3*N := by
    unfold N
    rw [hi,hx,← pow_mul,← pow_add,Nat.add_sub_of_le hit]
  have hn : 0<N := pow_pos (by decide) _
  rcases ht4 with h32|h4
  · rcases triple_slot hx hi h1 ht hr hp hh hl ho with hg|⟨h2,hg⟩
    · exact .inl (cubic_low hn hh hr hp hv ht hN hg)
    rcases cubic_high h32 hh hv h2 hg with hhi|hhi
    · exact .inr (.inl ⟨hhi,h32⟩)
    exact .inr (.inr (.inr hhi))
  have hno : Odd N := (by decide : Odd (61:ℕ)).pow
  rcases fourth_slot pp op hno hN h4 hr with hle|hle
  · right;right;left
    calc
      _ = F*F^3 := by ring
      _ ≤ 2*p^4*F^3 := Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ hh).trans hv)
      _ ≤ 2*N*F^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)
      _ = _ := by rw [hN];ring
  exact .inl (cubic_low hn hh hr hp hv ht hN
    (hle.trans (by linarith only [Nat.zero_le (L*h^3)])))

end Empty.Wheel
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux.Empty.Wheel
variable {p F h Y Z I L E R t i : ℕ}

set_option maxHeartbeats 1400000 in
private lemma over_res (P x : ℤ) :
    x^4+10*x^3+85*x^2+400*x+775 =
      (x*P^3-6*P^2-3*P-1) * (2*x^2+20*x-10+P^3*(-x^2-25*x-135)+
        P^2*(x^3+9*x^2+45*x+60)+P*(5*x^2+15*x-15)) -
      (P^4+P^3+P^2+P+1) * (-x^4-10*x^3-87*x^2-420*x-765+
        P^2*(-x^3-25*x^2-135*x)+P*(x^4+10*x^3+76*x^2+345*x+810)) := by
  ring

set_option maxHeartbeats 1100000 in
private lemma over_size (hr : p^4+p^3+p^2+p+1=F*h) (hd : E ∣ F)
    (hv : 1+3*p+6*p^2+E*h^3*L=p^3*R) (hr0 : 0<R) : E ≤ 2^11*R^4 := by
  have h0 : E ∣ R^4+10*R^3+85*R^2+400*R+775 := by
    have h1 : E ∣ p^4+p^3+p^2+p+1 := by rw [hr];exact dvd_mul_of_dvd_left hd _
    rw [← Int.natCast_dvd_natCast] at h1 ⊢
    push_cast at h1 ⊢
    have h2 : (E:ℤ) ∣ (R:ℤ)*p^3-6*(p:ℤ)^2-3*p-1 := by
      refine ⟨(h:ℤ)^3*L,?_⟩
      have hh : 1+3*(p:ℤ)+6*p^2+(E:ℤ)*h^3*L=(p:ℤ)^3*R := by exact_mod_cast hv
      linarith only [hh]
    rw [over_res (p:ℤ) (R:ℤ)]
    exact dvd_sub (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_left h1 _)
  refine (Nat.le_of_dvd (by positivity) h0).trans ?_
  have h1 : R≤R^4 := by simpa using Nat.pow_le_pow_right hr0 (by decide : 1≤4)
  linarith only [h1,hr0,Nat.pow_le_pow_right hr0 (by decide : 2≤4),
    Nat.pow_le_pow_right hr0 (by decide : 3≤4)]

set_option maxHeartbeats 1400000 in
private lemma over_small (hp : 16≤p) (hh : 0<h) (hl : 0<L) (he : 0<E) (hd : E ∣ F)
    (hr : p^4+p^3+p^2+p+1=F*h) (ht : p^3 ∣ I+L) (hx : F^3=I*E) :
    p^12 ≤ 2^15*E^3*h^12*L^4 := by
  let K := 10+15*p+18*p^2+19*p^3+18*p^4+15*p^5+10*p^6+6*p^7+3*p^8+p^9
  have hK : (F*h)^3=1+3*p+6*p^2+p^3*K := by unfold K;rw [← hr];ring
  have hv : p^3 ∣ 1+3*p+6*p^2+E*h^3*L := by
    apply (Nat.dvd_add_left (dvd_mul_right (p^3) K)).mp
    rw [show 1+3*p+6*p^2+E*h^3*L+p^3*K=(I+L)*E*h^3 by
      rw [mul_pow,hx] at hK
      linarith only [hK]]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht _) _
  obtain ⟨R,hR⟩ := hv
  have hr0 : 0<R := Nat.pos_of_ne_zero (by intro h0;rw [h0,mul_zero] at hR;omega)
  have hm : p^3*R ≤ 2*E*h^3*L := by
    have h1 := Nat.le_mul_of_pos_right (p^3) hr0
    linarith only [hR,h1,hp,Nat.mul_le_mul_left p hp,Nat.mul_le_mul_left (p^2) hp]
  have hE := over_size hr hd hR hr0
  apply Nat.le_of_mul_le_mul_left _ he
  calc
    _ ≤ 2^11*R^4*p^12 := Nat.mul_le_mul_right _ hE
    _ = 2^11*(p^3*R)^4 := by ring
    _ ≤ 2^11*(2*E*h^3*L)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
private lemma over_proj {d : ℕ} (hd : 0<d) (hh : 0<h) (hy : 0<Y)
    (hc : d^1113*Y^17*h^45≤F^18*Z^57) (hv : F^5*h ≤ d^13*Y^4)
    (hx : I^3 ≤ d^18*F^6*h^9*L^4) :
    d^11139*I^243 ≤ Y^355*Z^741*L^324 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0<d^3330*Y^221*h^585 by positivity)
  calc
    _ = (I^3)^81*(d^1113*Y^17*h^45)^13 := by ring
    _ ≤ (d^18*F^6*h^9*L^4)^81*(F^18*Z^57)^13 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hx _) (Nat.pow_le_pow_left hc _)
    _ = (F^5*h)^144*(d^1458*h^585*Z^741*L^324) := by ring
    _ ≤ (d^13*Y^4)^144*(d^1458*h^585*Z^741*L^324) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hv _)
    _ = _ := by ring

set_option maxHeartbeats 1700000 in
lemma over243 (hp : 16≤p) (hh : 0<h) (hy : 0<Y) (hl : 0<L)
    (hf : F=61^t) (hi : I=61^i) (hr : p^4+p^3+p^2+p+1=F*h)
    (hu : F*h≤2*p^4) (ht : p^3 ∣ I+L) (hb : I≤F^3)
    (hc : 2^1113*Y^17*h^45≤F^18*Z^57) (hv : F^5*h ≤ 2^13*Y^4) :
    2^11139*I^243 ≤ Y^355*Z^741*L^324 := by
  apply over_proj (by decide) hh hy hc hv
  have hf0 : 0<F := by rw [hf];positivity
  rcases le_total I (F^2) with h1|h1
  · calc
      _ ≤ (F^2)^3 := Nat.pow_le_pow_left h1 _
      _ = F^6 := by ring
      _ ≤ _ := ((Nat.le_mul_of_pos_left _ (show 0<2^18 by positivity)).trans
        (Nat.le_mul_of_pos_right _ (pow_pos hh _))).trans (Nat.le_mul_of_pos_right _ (pow_pos hl _))
  let E := 61^(t*3-i)
  have he : 0<E := by unfold E;positivity
  have h2 : F^3=I*E := by
    rw [hf,hi,← pow_mul] at hb
    have heq := (Nat.pow_le_pow_iff_right (by decide : 1<61)).mp hb
    unfold E
    rw [hf,hi,← pow_mul,← pow_add,Nat.add_sub_of_le heq]
  have hd : E ∣ F := by
    rw [hf,hi,← pow_mul] at h1
    have hlt := (Nat.pow_le_pow_iff_right (by decide : 1<61)).mp h1
    rw [hf]
    exact pow_dvd_pow 61 (show t*3-i ≤ t by omega)
  have hx := over_small hp hh hl he hd hr ht h2
  apply Nat.le_of_mul_le_mul_right _ (show 0<F^3*h^3 by positivity)
  calc
    _ = I^3*(F*h)^3 := by ring
    _ ≤ I^3*(2*p^4)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 3)
    _ = (8*I^3)*p^12 := by ring
    _ ≤ (8*I^3)*(2^15*E^3*h^12*L^4) := Nat.mul_le_mul_left _ hx
    _ = 2^18*(I*E)^3*h^12*L^4 := by ring
    _ = _ := by rw [← h2];ring

end RedBOneOutsideHighValuationAux.Empty.Wheel

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
namespace Empty.Wheel
variable {a b c e s α β i L G j F h p Y D m v H K Z : ℕ}

set_option maxHeartbeats 3200000 in
private lemma norm_strong_total {d : ℕ} (hd : 0<d) (hy : 0<Y) (hh : 0<h)
    (hz : d^60 ≤ Z) (hcost : d^1113*Y^17*h^45 ≤ F^18*Z^57)
    (hb : F ≤ Z^4 ∨ F^17 ≤ d^97*Y^12 ∨ F^3*a^2 ≤ d^23*Y^3 ∨
      F*a^3 ≤ d^11*Y^2*h ∨ F^5*a^12 ≤ d^64*Y^8*h^3) :
    d^17175*Y^73 ≤ Z^969 ∨ d^2925*a^36 ≤ Y^3*Z^171 ∨
      d^915*a^54 ≤ Y^19*Z^57 ∨ d^4413*a^216 ≤ Y^59*Z^285 := by
  have hc := (Nat.le_mul_of_pos_right _ (pow_pos hh 45)).trans hcost
  rcases hb with hh1|hh1|hh1|hh1|hh1
  · left
    calc
      _ ≤ d^11610*(d^1113*Y^17)^5 := by
        rw [mul_pow,← pow_mul,← pow_mul,← mul_assoc,← pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy (by decide))
      _ ≤ Z^324*(F^18*Z^57)^5 := Nat.mul_le_mul
        ((Nat.pow_le_pow_right hd (by decide : 11610 ≤ 60*324)).trans (by
          rw [pow_mul];exact Nat.pow_le_pow_left hz _)) (Nat.pow_le_pow_left hc _)
      _ ≤ Z^324*((Z^4)^18*Z^57)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh1 _)) _)
      _ = _ := by ring
  · left
    apply Nat.le_of_mul_le_mul_right _ (show 0<d^1746*Y^216 by positivity)
    calc
      _ = (d^1113*Y^17)^17 := by ring
      _ ≤ (F^18*Z^57)^17 := Nat.pow_le_pow_left hc _
      _ = (F^17)^18*Z^969 := by ring
      _ ≤ (d^97*Y^12)^18*Z^969 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh1 _)
      _ = _ := by ring
  · right;left
    apply Nat.le_of_mul_le_mul_right _ (show 0<d^414*Y^51 by positivity)
    calc
      _ = (d^1113*Y^17)^3*a^36 := by ring
      _ ≤ (F^18*Z^57)^3*a^36 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _)
      _ = (F^3*a^2)^18*Z^171 := by ring
      _ ≤ (d^23*Y^3)^18*Z^171 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh1 _)
      _ = _ := by ring
  · right;right;left
    apply Nat.le_of_mul_le_mul_right _ (show 0<d^198*Y^17*h^45 by positivity)
    calc
      _ = (d^1113*Y^17*h^45)*a^54 := by ring
      _ ≤ (F^18*Z^57)*a^54 := Nat.mul_le_mul_right _ hcost
      _ = (F*a^3)^18*Z^57 := by ring
      _ ≤ (d^11*Y^2*h)^18*Z^57 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh1 _)
      _ = d^198*Y^36*h^18*Z^57 := by ring
      _ ≤ d^198*Y^36*h^45*Z^57 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hh (by decide)))
      _ = _ := by ring
  right;right;right
  apply Nat.le_of_mul_le_mul_right _ (show 0<d^1152*Y^85*h^225 by positivity)
  calc
    _ = (d^1113*Y^17*h^45)^5*a^216 := by ring
    _ ≤ (F^18*Z^57)^5*a^216 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcost _)
    _ = (F^5*a^12)^18*Z^285 := by ring
    _ ≤ (d^64*Y^8*h^3)^18*Z^285 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh1 _)
    _ = d^1152*Y^144*h^54*Z^285 := by ring
    _ ≤ d^1152*Y^144*h^225*Z^285 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hh (by decide)))
    _ = _ := by ring

set_option maxHeartbeats 1300000 in
lemma norm_strong61 (d : Data a b c 61 e s) (u : Budget a b 61 s α β i L G j)
    (hd : b ∣ row a ∨ a ∣ row b) (hz : 2^60 ≤ 61^3*G) :
    let Y:=weight 61 s
    let Z:=61^3*G
    2^17175*Y^73 ≤ Z^969 ∨ 2^2925*a^36 ≤ Y^3*Z^171 ∨
      2^915*a^54 ≤ Y^19*Z^57 ∨ 2^4413*a^216 ≤ Y^59*Z^285 := by
  intro Y Z
  obtain ⟨p,F,h,hp,hF,hcost⟩ := peak61 d u hd
  apply norm_strong_total (by decide) d.weight_pos hp.hg hz hcost
  rcases hp.src with hv|⟨pp,_,hpa,_,⟨t,hx⟩,hr⟩
  · left
    rw [hv.2.1]
    exact Nat.succ_le_of_lt (pow_pos (by omega) _)
  by_cases hpg : p ∣ G
  · left
    apply ((Nat.le_mul_of_pos_right _ hp.hg).trans (hp.val_le (by decide))).trans
    rw [mul_pow]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (Nat.le_of_dvd u.hg hpg) _)
  by_cases h16 : p≤16
  · left
    refine ((Nat.le_mul_of_pos_right _ hp.hg).trans (hp.val_le (by decide))).trans ?_
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h16 4)).trans ?_
    exact (show (2:ℕ)*16^4 ≤ (2^60)^4 by decide).trans (Nat.pow_le_pow_left hz _)
  right
  let w := (sig s).factorization 61+1
  have hw : weight 61 s=61^w := by unfold w;rw [pow_succ']
  have htw : t ≤ w := (Nat.pow_le_pow_iff_right d.pq.one_lt).mp (by rwa [← hx,← hw])
  let D := 61^(w-t)
  have hD : weight 61 s=F*D := by unfold D;rw [hw,hx,← pow_add,Nat.add_sub_of_le htw]
  have hd0 : 0<D := pow_pos d.pq.pos _
  rcases le_total t ((w-t)*2) with ht|ht
  · left
    have h2 : F ≤ D^2 := by unfold D;rw [hx,← pow_mul];exact Nat.pow_le_pow_right d.pq.pos ht
    calc
      _ = F^12*F^5 := by ring
      _ ≤ F^12*(D^2)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
      _ ≤ F^12*D^12 := Nat.mul_le_mul_left _ (by
        rw [← pow_mul];exact Nat.pow_le_pow_right hd0 (by decide))
      _ ≤ _ := by rw [hD,mul_pow];exact Nat.le_mul_of_pos_left _ (by positivity)
  have hdf : D^2 ∣ F := by unfold D;rw [hx,← pow_mul];exact pow_dvd_pow _ ht
  have he : p^4 ∣ weight 61 s+j := by
    apply ((pp.coprime_iff_not_dvd.mpr hpg).pow_left 4).dvd_of_dvd_mul_left
    rw [u.hbal]
    exact dvd_mul_of_dvd_right hp.dvd _
  have hs : p^4+p^3+p^2+p+1=F*h := by
    rw [← hr,sig_pp pp]
    simp [Finset.sum_range_succ]
    ring
  exact norm_strong pp (by omega) hpa hp.hg hd0 hdf hs (hp.val_le (by decide)) hD he u.haj

end Empty.Wheel
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux PairBudget Interpolation
namespace Empty.Grid

variable {a b q α β i T L H k d z : ℕ}

def onWheel (O U : List Index) (k d z : ℕ) : Rect.Block :=
  .rect (O.map fun o => ⟨2*k,k+d,o.u,o.v,o.h,0,0,0⟩)
    (U.map fun t =>
      ⟨t.u+2*(k-t.h),t.v+(k-t.h),0,0,t.h,k-t.h,0,z+if t.h=0 then 0 else 1⟩)


private lemma powerT (u : Context a b q α β i T L 2 1 true 1)
    (hk : k ≤ 8) :
    (a^2*b*T)^k ≤ 2^(if k=0 then 0 else 1)*(q^i)^k := by
  by_cases e : k=0
  · simp [e]
  rw [if_neg e,pow_one]
  have ht : q^i+L=a^2*b*T := by simpa only [pow_one] using u.ds.he
  have hl : 16*L ≤ q^i := by
    have := u.h.pa.pos
    apply le_trans _ u.h.hla
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))
  have hh : 17^k ≤ 2*16^k := by
    clear * - hk
    interval_cases k <;> decide
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (16:ℕ)^k by positivity)
  rw [← mul_pow,← ht]
  calc
    _ ≤ (17*q^i)^k := Nat.pow_le_pow_left (by omega) _
    _ = 17^k*(q^i)^k := mul_pow _ _ _
    _ ≤ _ := (Nat.mul_le_mul_right _ hh).trans_eq (by ring)

set_option maxHeartbeats 1200000 in
lemma moveWheel (u : Context a b q α β i T L 2 1 true 1)
    (O U : List Index) (k d z H : ℕ) (hk : k ≤ 8)
    (hc : U.all (fun t => decide (t.h ≤ k))=true)
    (ho : options (params a b q α β i T L) (rows O U true k d z)) :
    options (params a b q α β i H L) (onWheel O U k d z).list := by
  obtain ⟨c,hc',hw⟩ := Packed.from_options _ ho
  obtain ⟨o,h1,hh⟩ := List.mem_flatMap.mp hc'
  obtain ⟨t,h2,rfl⟩ := List.mem_map.mp hh
  have ht := of_decide_eq_true (List.all_eq_true.mp hc t h2)
  have he : k-t.h+t.h=k := Nat.sub_add_cancel ht
  rw [pair_value] at hw
  simp only [ite_true,top,wt] at hw
  unfold onWheel
  rw [Rect.Block.list]
  apply option_of_mem (t:=(⟨2*k,k+d,o.u,o.v,o.h,0,0,0⟩,
    ⟨t.u+2*(k-t.h),t.v+(k-t.h),0,0,t.h,k-t.h,0,z+if t.h=0 then 0 else 1⟩))
  · exact List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨o,h1,rfl⟩,
      List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨t,h2,rfl⟩,rfl⟩⟩
  have hw' := Nat.mul_le_mul_left ((a^2*b)^k) hw
  have hb := powerT u (ht.trans hk)
  simp only [PairBudget.cmp,val,params,pow_zero,one_mul,mul_one,pow_add,pow_mul]
  simp only [pow_add,pow_mul] at hw'
  apply le_trans (b:=(a^2*b)^k*(2^z*(a^t.u*b^t.v*T^t.h*L^(k-t.h))))
  · simpa only [mul_pow,mul_assoc,mul_comm,mul_left_comm] using hw'
  calc
    _ = (a^2*b)^(k-t.h)*(2^z*(a^t.u*b^t.v*L^(k-t.h)))*(a^2*b*T)^t.h := by
      rw [mul_pow (a^2*b) T t.h]
      have e : (a^2*b)^k = (a^2*b)^(k-t.h)*(a^2*b)^t.h := by rw [←pow_add,he]
      rw [e]
      ring
    _ ≤ _ := (Nat.mul_le_mul_left _ hb).trans_eq (by simp only [mul_pow,mul_assoc,mul_comm,mul_left_comm])

end Empty.Grid
end RedBOneOutsideHighValuationAux
