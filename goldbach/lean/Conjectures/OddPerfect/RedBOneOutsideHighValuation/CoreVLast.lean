import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Base
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreVFirst
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Tail

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace VReturn

variable {a b W x H U G j z g R l e p N : ℤ}

set_option maxHeartbeats 1000000 in
lemma Ribbon.next (d : Ribbon a b W x H U G j z g R l e p)
    (hs : a^4*2^2 < W*x*H) (hN : R^2=N*x) (hNo : ¬ 2 ∣ N) :
    0 < l ∧ l*(a*x) ≤ W*H ∧
    ∃ u : ℤ, u=N-U*l^2 ∧ ¬ 2 ∣ u ∧
      u*x=2*R*U^2-U^4-(a+1)*l^2 ∧
      (|u| * (2*x^4) ≤ 5*W*H*a^4 ∨ |u| * (2*a*x^3) ≤ 5*W^2*H^2) := by
  have ha : 0 < a := by have := d.ha;omega
  have hx := d.hx
  have hu := d.hu
  have hR := d.hR
  have hw := d.hw
  have hh := d.hh
  have hr : R*x=W*H := by rw [d.hGH,d.hWR];ring
  have huR : U^2 < R := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg x)
    linarith only [hs,d.hux,congrArg (fun z => z*x) hr,show 0 ≤ a^4 by positivity]
  have hl : 0 < l := by
    apply pos_of_mul_pos_right _ ha.le
    rw [d.hal]
    omega
  have hl₁ : l*(a*x) ≤ W*H := by
    linarith only [hr,congrArg (fun z => z*x) d.hal,show 0 ≤ U^2*x by positivity]
  let u := N-U*l^2
  have hu₁ : u*x=2*R*U^2-U^4-(a+1)*l^2 := by
    unfold u
    linarith only [hN,congrArg (fun z => z^2) d.hal,congrArg (fun z => z*l^2) d.hA]
  refine ⟨hl,hl₁,u,rfl,?_,hu₁,?_⟩
  · intro h
    have h₁ : 2 ∣ U*l^2 := by rw [sq];exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left d.hlo _) _
    have h₂ : 2 ∣ N := by unfold u at h;omega
    exact hNo h₂
  · have hu₂ : 0 ≤ 2*R*U^2-U^4 := by
      linarith only [mul_le_mul_of_nonneg_right huR.le (sq_nonneg U),show 0 ≤ U^4 by positivity]
    rcases le_total 0 u with h|h
    · left;rw [abs_of_nonneg h]
      have h₀ : u*x ≤ 2*R*U^2 := by
        linarith only [hu₁,show 0 ≤ U^4 by positivity,show 0 ≤ (a+1)*l^2 by positivity]
      linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ x^3 by positivity),
        mul_le_mul_of_nonneg_left d.hux (show 0 ≤ R*x by positivity),
        congrArg (fun z => z*a^4) hr]
    · right;rw [abs_of_nonpos h]
      have h₀ : -u*x ≤ 2*a*l^2 := by
        linarith only [hu₁,hu₂,mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (sq_nonneg l)]
      linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ a*x^2 by positivity),
        pow_le_pow_left₀ (show 0 ≤ l*(a*x) by positivity) hl₁ 2,
        show 0 ≤ W^2*H^2 by positivity]


structure Spread (a W x H U R l N D u : ℤ) : Prop where
  hn : 0 < N
  hd : 0 < D
  hx : N*x^3=W^2*H^2
  hdR : D*W*H=x^2
  hr : R=N*D
  hdx : x=R*D
  hl : 0 < l
  hl₁ : l*(a*x) ≤ W*H
  hu : u=N-U*l^2
  hu₁ : ¬ 2 ∣ u
  hux : u*x=2*R*U^2-U^4-(a+1)*l^2
  hu₂ : |u| * (2*x^4) ≤ 5*W*H*a^4 ∨ |u| * (2*a*x^3) ≤ 5*W^2*H^2

lemma qodd {n q : ℕ} (pq : q.Prime) (hq : 7 ≤ q) (hn : ∃ i : ℕ, n=q^i) :
    ¬ (2:ℤ) ∣ n := by
  obtain ⟨i,rfl⟩ := hn
  have h : Odd q := pq.odd_of_ne_two (by omega)
  have ho : Odd (q^i) := h.pow
  obtain ⟨k,hk⟩ := ho
  zify at hk
  push_cast
  omega

lemma qmin {x y q : ℕ} (hq : 2 ≤ q)
    (hx : ∃ i : ℕ, x=q^i) (hy : ∃ i : ℕ, y=q^i) :
    ∃ T : ℤ, (T=x ∨ T=y) ∧ T ∣ (x:ℤ) ∧ T ∣ (y:ℤ) := by
  rcases le_total x y with h|h
  · exact ⟨x,Or.inl rfl,dvd_refl _,by exact_mod_cast qcmp hq hx hy h⟩
  · exact ⟨y,Or.inr rfl,by exact_mod_cast qcmp hq hy hx h,dvd_refl _⟩

set_option maxHeartbeats 900000 in
lemma spread {a b W x H U G j z g R q : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (hxq : ∃ i : ℕ, x=q^i) (hrq : ∃ i : ℕ, R=q^i)
    (d : Ribbon a b W x H U G j z g R l e p)
    (hs : a^4*2^2 < W*x*H) (hs₂ : x^3 < W^2*H^2) :
    ∃ N D : ℕ, (∃ i : ℕ, N=q^i) ∧ (∃ i : ℕ, D=q^i) ∧
      ∃ u : ℤ, Spread a W x H U R l N D u := by
  have hq₂ : 2 ≤ q := by omega
  have hx : 0 < x := by exact_mod_cast d.hx
  have hr : 0 < R := by exact_mod_cast d.hR
  have hrx : R*x=W*H := by
    have hg : x=H*g := by exact_mod_cast d.hGH
    have hw : W=R*g := by exact_mod_cast d.hWR
    rw [hg,hw];ring
  have hs₁ : x ≤ R^2 := by
    apply Nat.le_of_mul_le_mul_right _ (sq_pos_of_pos hx)
    linarith only [hs₂,congrArg (fun t => t^2) hrx]
  have hRq : ∃ i : ℕ, R^2=q^i := by
    obtain ⟨i,hi⟩ := hrq
    exact ⟨i*2,by rw [hi,pow_mul]⟩
  obtain ⟨N,hN⟩ := qcmp hq₂ hxq hRq hs₁
  obtain ⟨D,hD⟩ : R ∣ x := by exact_mod_cast d.hrx
  have hnq := qquot hq₂ hxq hRq hN
  have hdq := qquot hq₂ hrq hxq hD
  have hn₀ : 0 < N := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hN;have := sq_pos_of_pos hr;omega)
  have hd₀ : 0 < D := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hD;omega)
  have hr' : R=N*D := by
    apply Nat.eq_of_mul_eq_mul_left hr
    rw [hD] at hN
    linarith only [hN]
  refine ⟨N,D,hnq,hdq,?_⟩
  have hno := qodd pq hq hnq
  zify at hN hD hs hn₀ hd₀ hrx hr'
  rw [mul_comm] at hN
  obtain ⟨hl,hl₁,u,hu,hu₁,hux,hu₂⟩ := d.next hs hN hno
  refine ⟨u,hn₀,hd₀,?_,?_,hr',hD,hl,hl₁,hu,hu₁,hux,hu₂⟩
  · linarith only [congrArg (fun t => t*(x:ℤ)^2) hN,congrArg (fun t => t^2) hrx]
  · linarith only [congrArg (fun t => t*(D:ℤ)) hrx,congrArg (fun t => t*(x:ℤ)) hD]

lemma Ribbon.jointResidue (d : Ribbon a b W x H U G j z g R l e p)
    {D u T : ℤ} (h : W ≤ H) (s : Spread a W x H U R l N D u)
    (htg : T ∣ g) (htn : T ∣ N) :
    T ≤ 3*p^3* |u| ∨ T ≤ 18*e^3*l ∨ T ≤ 3*e*p^2*l^2 := by
  have ht : T ∣ R := by rw [s.hr];exact dvd_mul_of_dvd_left htn _
  have hl := d.rel h htg (Or.inl rfl)
  have hs := d.square h htg (Or.inl rfl)
  have hc : T ∣ p^2*a*l-3*e^2 := by
    convert dvd_sub (dvd_mul_of_dvd_left ht (p^2)) hs using 1
    linarith only [congrArg (fun t => t*p^2) d.hal]
  have hd : T ∣ p^3*u-e*l*(6*e^2+p^2*l) := by
    convert dvd_add (dvd_sub (dvd_mul_of_dvd_left htn (p^3))
      (dvd_mul_of_dvd_left hl (p^2*l^2))) (dvd_mul_of_dvd_left hc (2*e*l)) using 1
    rw [s.hu];ring
  have hne : p^3*u-e*l*(6*e^2+p^2*l) ≠ 0 := by
    intro hz
    have h₀ : (2:ℤ) ∣ p^3*u := by
      rw [sub_eq_zero.mp hz]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d.hlo _) _
    rcases Int.prime_two.dvd_mul.mp h₀ with h₁|h₁
    · exact d.hpo (Int.prime_two.dvd_of_dvd_pow h₁)
    · exact s.hu₁ h₁
  have hm := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hd)
  have hp : 0 < p := by have := (d.pos h).1;omega
  have he := d.he
  have hll := s.hl
  by_contra! hf
  rcases le_total 0 (p^3*u-e*l*(6*e^2+p^2*l)) with h₁|h₁
  · rw [abs_of_nonneg h₁] at hm
    linarith only [hm,hf.1,mul_le_mul_of_nonneg_left (le_abs_self u) (show 0 ≤ p^3 by positivity),
      show 0 ≤ p^3* |u| by positivity,show 0 ≤ e*l*(6*e^2+p^2*l) by positivity]
  · rw [abs_of_nonpos h₁] at hm
    linarith only [hm,hf.1,hf.2.1,hf.2.2,
      mul_le_mul_of_nonneg_left (neg_le_abs u) (show 0 ≤ p^3 by positivity)]


set_option maxHeartbeats 4200000 in
lemma Ribbon.joint4 (d : Ribbon a b W x H U G j z g R l e p)
    {D u T : ℤ} (h : W ≤ H) (s : Spread a W x H U R l N D u)
    (ht : T=g ∨ T=N) (htg : T ∣ g) (htn : T ∣ N) :
    b^6*x^2 ≤ a^4*W^4*H^2*2^31 ∨ b^6*H ≤ a^4*W^2*x^2*2^31 ∨ a^5*x^2 ≤ W^4*H^2*2^11 ∨ a^5*H ≤ W^2*x^2*2^11 ∨ a*b^6*x ≤ W^5*H^3*2^31 ∨ a*b^6 ≤ W^3*x^3*2^31 ∨ a^10*x ≤ W^5*H^3*2^11 ∨ a^10 ≤ W^3*x^3*2^11 ∨ a*b^3*x^2 ≤ W^4*H^2*2^15 ∨ a*b^3*H ≤ W^2*x^2*2^15 ∨ x^5*H ≤ a^8*W*2^15 ∨ W*x*H^4 ≤ a^8*2^15 ∨ a^2*b^5*x ≤ W^5*H^3*2^24 ∨ a^2*b^5 ≤ W^3*x^3*2^24 ∨ a^8*b*x ≤ W^5*H^3*2^11 ∨ a^8*b ≤ W^3*x^3*2^11 ∨ b^4*x^2 ≤ a*W^4*H^2*2^24 ∨ b^4*H ≤ a*W^2*x^2*2^24 ∨ a^5*x^2 ≤ W^4*H^2*2^11 ∨ a^5*H ≤ W^2*x^2*2^11 := by
  have ha : 0 < a := by have := d.ha;omega
  have hb := d.hb
  have hh := d.hh
  have hw := d.hw
  have hx := d.hx
  have he := d.he
  obtain ⟨hp,hp'⟩ := d.pos h
  have hu := s.hu₂
  have hl := s.hl
  have hl' := s.hl₁
  have he' := d.sizes.2.2.2.2
  rcases d.jointResidue h s htg htn with ht'|ht'|ht'
  · rcases hu with h₀|h₀
    · rcases hp' with h₁|h₁
      · have h₂ : T*b^6*x^4 ≤ H*W^4*a^4*x^3*2^31 := by
          linarith only [mul_le_mul_of_nonneg_right ht' (show 0 ≤ b^6*x^4 by positivity),
            (mul_le_mul h₀ (pow_le_pow_left₀ (show 0 ≤ p*b^2 by positivity) h₁ 3) (by positivity) (by positivity)),
            show 0 ≤ H*W^4*a^4*x^3 by positivity]
        rcases ht with ht|ht
        · rw [ht] at h₂
          refine .inl ?_
          apply le_of_mul_le_mul_right _ (show 0 < x^3 by positivity)
          linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ H by positivity),
            congrArg (fun t => t*b^6*x^4) d.hGH,show 0 ≤ H^2*W^4*a^4*x^3 by positivity]
        · rw [ht] at h₂
          refine .inr (.inl ?_)
          apply le_of_mul_le_mul_right _ (show 0 < H*W^2*x^4 by positivity)
          linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ x^3 by positivity),
            congrArg (fun t => t*b^6*x^4) s.hx,show 0 ≤ H*W^4*a^4*x^6 by positivity]
      · have h₂ : T*a^9*x^4 ≤ H*W^4*a^4*x^3*2^11 := by
          linarith only [mul_le_mul_of_nonneg_right ht' (show 0 ≤ a^9*x^4 by positivity),
            (mul_le_mul h₀ (pow_le_pow_left₀ (show 0 ≤ p*a^3 by positivity) h₁ 3) (by positivity) (by positivity)),
            show 0 ≤ H*W^4*a^4*x^3 by positivity]
        rcases ht with ht|ht
        · rw [ht] at h₂
          refine .inr (.inr (.inl ?_))
          apply le_of_mul_le_mul_right _ (show 0 < a^4*x^3 by positivity)
          linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ H by positivity),
            congrArg (fun t => t*a^9*x^4) d.hGH,show 0 ≤ H^2*W^4*a^4*x^3 by positivity]
        · rw [ht] at h₂
          refine .inr (.inr (.inr (.inl ?_)))
          apply le_of_mul_le_mul_right _ (show 0 < H*W^2*a^4*x^4 by positivity)
          linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ x^3 by positivity),
            congrArg (fun t => t*a^9*x^4) s.hx,show 0 ≤ H*W^4*a^4*x^6 by positivity]
    · rcases hp' with h₁|h₁
      · have h₂ : T*a*b^6*x^3 ≤ H^2*W^5*x^3*2^31 := by
          linarith only [mul_le_mul_of_nonneg_right ht' (show 0 ≤ a*b^6*x^3 by positivity),
            (mul_le_mul h₀ (pow_le_pow_left₀ (show 0 ≤ p*b^2 by positivity) h₁ 3) (by positivity) (by positivity)),
            show 0 ≤ H^2*W^5*x^3 by positivity]
        rcases ht with ht|ht
        · rw [ht] at h₂
          refine .inr (.inr (.inr (.inr (.inl ?_))))
          apply le_of_mul_le_mul_right _ (show 0 < x^3 by positivity)
          linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ H by positivity),
            congrArg (fun t => t*a*b^6*x^3) d.hGH,show 0 ≤ H^3*W^5*x^3 by positivity]
        · rw [ht] at h₂
          refine .inr (.inr (.inr (.inr (.inr (.inl ?_)))))
          apply le_of_mul_le_mul_right _ (show 0 < H^2*W^2*x^3 by positivity)
          linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ x^3 by positivity),
            congrArg (fun t => t*a*b^6*x^3) s.hx,show 0 ≤ H^2*W^5*x^6 by positivity]
      · have h₂ : T*a^10*x^3 ≤ H^2*W^5*x^3*2^11 := by
          linarith only [mul_le_mul_of_nonneg_right ht' (show 0 ≤ a^10*x^3 by positivity),
            (mul_le_mul h₀ (pow_le_pow_left₀ (show 0 ≤ p*a^3 by positivity) h₁ 3) (by positivity) (by positivity)),
            show 0 ≤ H^2*W^5*x^3 by positivity]
        rcases ht with ht|ht
        · rw [ht] at h₂
          refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))
          apply le_of_mul_le_mul_right _ (show 0 < x^3 by positivity)
          linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ H by positivity),
            congrArg (fun t => t*a^10*x^3) d.hGH,show 0 ≤ H^3*W^5*x^3 by positivity]
        · rw [ht] at h₂
          refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))
          apply le_of_mul_le_mul_right _ (show 0 < H^2*W^2*x^3 by positivity)
          linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ x^3 by positivity),
            congrArg (fun t => t*a^10*x^3) s.hx,show 0 ≤ H^2*W^5*x^6 by positivity]
  · rcases he' with h₀|h₀
    · have h₂ : T*a*b^3*x ≤ H*W^4*2^15 := by
        linarith only [mul_le_mul_of_nonneg_right ht' (show 0 ≤ a*b^3*x by positivity),
          (mul_le_mul (pow_le_pow_left₀ (show 0 ≤ e*b by positivity) h₀ 3) hl' (by positivity) (by positivity)),
          show 0 ≤ H*W^4 by positivity]
      rcases ht with ht|ht
      · rw [ht] at h₂
        refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))
        linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ H by positivity),
          congrArg (fun t => t*a*b^3*x) d.hGH,show 0 ≤ H^2*W^4 by positivity]
      · rw [ht] at h₂
        refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))))
        apply le_of_mul_le_mul_right _ (show 0 < H*W^2*x by positivity)
        linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ x^3 by positivity),
          congrArg (fun t => t*a*b^3*x) s.hx,show 0 ≤ H*W^4*x^3 by positivity]
    · have h₂ : T*H^3*a*x^4 ≤ H*W*a^9*2^15 := by
        linarith only [mul_le_mul_of_nonneg_right ht' (show 0 ≤ H^3*a*x^4 by positivity),
          (mul_le_mul (pow_le_pow_left₀ (show 0 ≤ e*x*H by positivity) h₀ 3) hl' (by positivity) (by positivity)),
          show 0 ≤ H*W*a^9 by positivity]
      rcases ht with ht|ht
      · rw [ht] at h₂
        refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))))
        apply le_of_mul_le_mul_right _ (show 0 < H^2*a by positivity)
        linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ H by positivity),
          congrArg (fun t => t*H^3*a*x^4) d.hGH,show 0 ≤ H^2*W*a^9 by positivity]
      · rw [ht] at h₂
        refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))))))
        apply le_of_mul_le_mul_right _ (show 0 < H*W*a*x^3 by positivity)
        linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ x^3 by positivity),
          congrArg (fun t => t*H^3*a*x^4) s.hx,show 0 ≤ H*W*a^9*x^3 by positivity]
  · rcases he' with h₀|h₀
    · rcases hp' with h₁|h₁
      · have h₂ : T*a^2*b^5*x^2 ≤ H^2*W^5*x^2*2^24 := by
          linarith only [mul_le_mul_of_nonneg_right ht' (show 0 ≤ a^2*b^5*x^2 by positivity),
            (mul_le_mul (mul_le_mul h₀ (pow_le_pow_left₀ (show 0 ≤ p*b^2 by positivity) h₁ 2) (by positivity) (by positivity)) (pow_le_pow_left₀ (show 0 ≤ l*(a*x) by positivity) hl' 2) (by positivity) (by positivity)),
            show 0 ≤ H^2*W^5*x^2 by positivity]
        rcases ht with ht|ht
        · rw [ht] at h₂
          refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))))))
          apply le_of_mul_le_mul_right _ (show 0 < x^2 by positivity)
          linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ H by positivity),
            congrArg (fun t => t*a^2*b^5*x^2) d.hGH,show 0 ≤ H^3*W^5*x^2 by positivity]
        · rw [ht] at h₂
          refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))))))))
          apply le_of_mul_le_mul_right _ (show 0 < H^2*W^2*x^2 by positivity)
          linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ x^3 by positivity),
            congrArg (fun t => t*a^2*b^5*x^2) s.hx,show 0 ≤ H^2*W^5*x^5 by positivity]
      · have h₂ : T*a^8*b*x^2 ≤ H^2*W^5*x^2*2^11 := by
          linarith only [mul_le_mul_of_nonneg_right ht' (show 0 ≤ a^8*b*x^2 by positivity),
            (mul_le_mul (mul_le_mul h₀ (pow_le_pow_left₀ (show 0 ≤ p*a^3 by positivity) h₁ 2) (by positivity) (by positivity)) (pow_le_pow_left₀ (show 0 ≤ l*(a*x) by positivity) hl' 2) (by positivity) (by positivity)),
            show 0 ≤ H^2*W^5*x^2 by positivity]
        rcases ht with ht|ht
        · rw [ht] at h₂
          refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))))))))
          apply le_of_mul_le_mul_right _ (show 0 < x^2 by positivity)
          linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ H by positivity),
            congrArg (fun t => t*a^8*b*x^2) d.hGH,show 0 ≤ H^3*W^5*x^2 by positivity]
        · rw [ht] at h₂
          refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))))))))))
          apply le_of_mul_le_mul_right _ (show 0 < H^2*W^2*x^2 by positivity)
          linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ x^3 by positivity),
            congrArg (fun t => t*a^8*b*x^2) s.hx,show 0 ≤ H^2*W^5*x^5 by positivity]
    · rcases hp' with h₁|h₁
      · have h₂ : T*H*a^2*b^4*x^3 ≤ H^2*W^4*a^3*x^2*2^24 := by
          linarith only [mul_le_mul_of_nonneg_right ht' (show 0 ≤ H*a^2*b^4*x^3 by positivity),
            (mul_le_mul (mul_le_mul h₀ (pow_le_pow_left₀ (show 0 ≤ p*b^2 by positivity) h₁ 2) (by positivity) (by positivity)) (pow_le_pow_left₀ (show 0 ≤ l*(a*x) by positivity) hl' 2) (by positivity) (by positivity)),
            show 0 ≤ H^2*W^4*a^3*x^2 by positivity]
        rcases ht with ht|ht
        · rw [ht] at h₂
          refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))))))))))
          apply le_of_mul_le_mul_right _ (show 0 < H*a^2*x^2 by positivity)
          linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ H by positivity),
            congrArg (fun t => t*H*a^2*b^4*x^3) d.hGH,show 0 ≤ H^3*W^4*a^3*x^2 by positivity]
        · rw [ht] at h₂
          refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))))))))))))
          apply le_of_mul_le_mul_right _ (show 0 < H^2*W^2*a^2*x^3 by positivity)
          linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ x^3 by positivity),
            congrArg (fun t => t*H*a^2*b^4*x^3) s.hx,show 0 ≤ H^2*W^4*a^3*x^5 by positivity]
      · have h₂ : T*H*a^8*x^3 ≤ H^2*W^4*a^3*x^2*2^11 := by
          linarith only [mul_le_mul_of_nonneg_right ht' (show 0 ≤ H*a^8*x^3 by positivity),
            (mul_le_mul (mul_le_mul h₀ (pow_le_pow_left₀ (show 0 ≤ p*a^3 by positivity) h₁ 2) (by positivity) (by positivity)) (pow_le_pow_left₀ (show 0 ≤ l*(a*x) by positivity) hl' 2) (by positivity) (by positivity)),
            show 0 ≤ H^2*W^4*a^3*x^2 by positivity]
        rcases ht with ht|ht
        · rw [ht] at h₂
          refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))))))))))))
          apply le_of_mul_le_mul_right _ (show 0 < H*a^3*x^2 by positivity)
          linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ H by positivity),
            congrArg (fun t => t*H*a^8*x^3) d.hGH,show 0 ≤ H^3*W^4*a^3*x^2 by positivity]
        · rw [ht] at h₂
          refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (?_)))))))))))))))))))
          apply le_of_mul_le_mul_right _ (show 0 < H^2*W^2*a^3*x^3 by positivity)
          linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ x^3 by positivity),
            congrArg (fun t => t*H*a^8*x^3) s.hx,show 0 ≤ H^2*W^4*a^3*x^5 by positivity]


set_option maxHeartbeats 1400000 in
lemma Gap.low {a b m V v H P M J n W x U j q f z G K : ℕ}
    (d : Gap a b m V v H P M J n W x U j q f z G K)
    (hne : W*x*H ≠ x^2) (hxH : H < x) (hph : H < P) (hwh : W ≤ H) :
    b^8 ≤ a^2*W^7*m^5*2^52 := by
  obtain ⟨ha,hb,hw,hx,_,hw₂,hv₂,_,hl,_,hx₂,hxa,_⟩ := d.toFrame.basic
  have hh := d.hh
  have hq : 2 ≤ q := by have := d.hq;omega
  have h4 : H^2*2^2 ≤ W*x := by
    have h₁ := (Nat.mul_le_mul_left H (show 2^2 ≤ q by have := d.hq;omega)).trans
      (qgap hq d.hhq d.hpq hph)
    linarith only [d.hy,Nat.mul_le_mul_right H h₁]
  have hhx := qcmp hq d.hhq d.hxq hxH.le
  obtain ⟨dc,dr⟩ := d.toSheet.right d.hy (qcmp hq d.hhq d.hpq hph.le) (hhx.trans hxa)
  obtain ⟨_,vg,q1,q2,_,_⟩ := d.toFrame.quot hh (dvd_refl _) hhx
  obtain ⟨g,R,hg,hR,hgq,hRq,l,e,p,r,_⟩ := d.ribbon hne hxH
  have hgr : W*H^2 ≤ x^2 ∨ (g:ℤ) ∣ (R:ℤ) := by
    rcases le_total g R with h|h
    · exact .inr (by exact_mod_cast qcmp hq hgq hRq h)
    · left;rw [hg,hR]
      linarith only [Nat.mul_le_mul_right (g*H^2) h]
  have h' : (W:ℤ) ≤ H := by exact_mod_cast hwh
  obtain ⟨hs,_,_,_,_⟩ := r.sizes
  refine PairBudget.v_low ha hb hw hx d.hm (by have := d.hv;omega) hh hw₂ hv₂ hwh h4 hl
    hx₂ d.sizes.1 d.tail dc vg (by exact_mod_cast hs) q1 (by exact_mod_cast r.joint h')
    ?_ ?_ dr ?_ ?_ q2
  · rcases hgr with h|h
    · exact .inl h
    right;zify
    exact (r.joint2 h' (Or.inl rfl) h).imp_right (fun h => h.imp_right
      (fun h => h.imp_right (fun h => h.imp_right r.eBound)))
  · rcases hgr with h|h
    · exact .inl h
    right;zify
    refine (r.joint2 h' (Or.inr rfl) h).imp_right (fun h => h.imp_right
      (fun h => h.imp_right (fun h => h.imp_right ?_)))
    intro h
    have hh' := r.hh
    have hw' := r.hw
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (a:ℤ)^4*H by positivity),
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (show 0 ≤ (a:ℤ)*j by positivity) r.haj 4) hh'.le,
      congrArg (fun t => t*(a:ℤ)^4) r.hGH,show 0 ≤ (W:ℤ)^4*H by positivity]
  · rcases le_or_gt (W*x*H) (a^4*2^2) with h₁|h₁
    · exact .inl h₁
    rcases le_or_gt (W^2*H^2) (x^3) with h₂|h₂
    · exact .inr (.inl h₂)
    obtain ⟨N,D,hnq,_,u,s⟩ := spread d.pq d.hq d.hxq hRq r h₁ h₂
    obtain ⟨T,ht,htg,htn⟩ := qmin hq hgq hnq
    right;right;zify
    exact r.joint4 h' s ht htg htn
  · zify;exact r.narrow

end VReturn

namespace VReturn

variable {a b W x H U G j z g R l e p N D u : ℤ}

set_option maxHeartbeats 1300000 in
lemma Ribbon.cut (d : Ribbon a b W x H U G j z g R l e p)
    (s : Spread a W x H U R l N D u)
    {T : ℤ} (hn : T ∣ N) (hd : T ∣ D) :
    T*N ≤ 6* |u|^4 ∨ T*N ≤ 6*l^10 ∨ T ≤ 6*l^5* |u| ∨ T ≤ 12* |u|^3 := by
  obtain ⟨Q,hQ⟩ := d.residue
  let y := D*Q*l^8-N*(N^2-4*u*N+6*u^2-l^5)-2*l^5*u+4*u^3
  have hy : y*N=u^4-l^5*u^2+l^10 := by
    unfold y
    rw [s.hu]
    rw [s.hr] at hQ
    linarith only [congrArg (fun t => t*l^8) hQ]
  have hn₀ := s.hn
  have hl := s.hl
  have hy₀ : 0 < y := by
    apply pos_of_mul_pos_left _ hn₀.le
    linarith only [hy,sq_nonneg (u^2-l^5),show 0 < l^10 by positivity,show 0 ≤ u^4 by positivity]
  have hdy : T ∣ y+2*l^5*u-4*u^3 := by
    convert dvd_sub (dvd_mul_of_dvd_left hd (Q*l^8)) (dvd_mul_of_dvd_left hn
      (N^2-4*u*N+6*u^2-l^5)) using 1
    unfold y;ring
  have hne : y+2*l^5*u-4*u^3 ≠ 0 := by
    intro h
    have h₂ : (2:ℤ) ∣ y := ⟨2*u^3-l^5*u,by linarith only [h]⟩
    have hl₂ : (2:ℤ) ∣ l^5 := dvd_pow d.hlo (by decide)
    have hy₂ : (2:ℤ) ∣ u^4 := by
      convert dvd_sub (dvd_add (dvd_mul_of_dvd_left h₂ N)
        (dvd_mul_of_dvd_left hl₂ (u^2))) (dvd_pow d.hlo (by decide : 10 ≠ 0)) using 1
      linarith only [hy]
    exact s.hu₁ (Int.prime_two.dvd_of_dvd_pow hy₂)
  have hle := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hdy)
  by_contra! h
  have hu₄ : |u|^4=u^4 := by rw [show 4=2*2 by decide,pow_mul,pow_mul,sq_abs]
  have hy₁ : 3*y < T := by
    apply lt_of_mul_lt_mul_right _ hn₀.le
    linarith only [h.1,h.2.1,hu₄,hy,show 0 ≤ l^5*u^2 by positivity]
  have ht : |y+2*l^5*u-4*u^3| ≤ y+2*l^5* |u|+4* |u|^3 := by
    have h₀ := le_abs_self (u^3)
    have h₁ := neg_le_abs (u^3)
    rw [abs_pow] at h₀ h₁
    rw [abs_le]
    constructor <;> linarith only [h₀,h₁,hy₀,
      mul_le_mul_of_nonneg_left (le_abs_self u) (show 0 ≤ l^5 by positivity),
      mul_le_mul_of_nonneg_left (neg_le_abs u) (show 0 ≤ l^5 by positivity)]
  linarith only [hle,ht,hy₁,h.2.2.1,h.2.2.2]

set_option maxHeartbeats 1500000 in
lemma Ribbon.znext (d : Ribbon a b W x H U G j z g R l e p)
    (s : Spread a W x H U R l N D u) (hr : 2*R ≤ a^2) :
    W*x^8*H ≤ a^16*2^5 ∨ a^2*x^4 ≤ W^3*H^3*2^3 := by
  obtain ⟨t,ht⟩ := d.residue
  have ha : 0 < a := by have := d.ha;omega
  have hh := d.hh
  have hw := d.hw
  have hx := d.hx
  have hR := d.hR
  have hu := d.hu
  have hl := s.hl
  have ht₀ : 0 < t := by
    apply pos_of_mul_pos_right _ hR.le
    linarith only [ht,sq_nonneg (U^2-l),show 0 < U^4 by positivity,sq_nonneg l]
  have hD : D*u=2*U^2-l-t := by
    apply mul_left_cancel₀ hR.ne'
    have h₁ := s.hux
    rw [s.hdx] at h₁
    linarith only [ht,h₁,congrArg (fun t => t*l) d.hal]
  have hd : D ∣ t^2+3*l^2 := by
    refine ⟨4*N*t-u*(2*U^2-l+t),?_⟩
    rw [s.hr] at ht
    linarith only [ht,congrArg (fun z => z*(2*U^2-l+t)) hD]
  have h₁ : 2*l^2 ≤ R := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
    have h' : a*l ≤ R := by linarith only [d.hal,sq_nonneg U]
    linarith only [pow_le_pow_left₀ (show 0 ≤ a*l by positivity) h' 2,
      mul_le_mul_of_nonneg_right hr hR.le]
  have h₂ : R*t ≤ 2*U^4 := by
    linarith only [ht,h₁,mul_le_mul_of_nonneg_left (show 1 ≤ t by omega) hR.le,
      show 0 ≤ l*U^2 by positivity]
  have hd₁ := Int.le_of_dvd (show 0 < t^2+3*l^2 by positivity) hd
  rcases le_total (3*l^2) (t^2) with h|h
  · left
    have hrx : R*x=W*H := by rw [d.hGH,d.hWR];ring
    have h₃ : x*R ≤ 8*U^8 := by
      rw [s.hdx]
      linarith only [mul_le_mul_of_nonneg_right hd₁ (sq_nonneg R),
        mul_le_mul_of_nonneg_right h (sq_nonneg R),
        pow_le_pow_left₀ (show 0 ≤ R*t by positivity) h₂ 2]
    linarith only [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ x^8 by positivity),
      pow_le_pow_left₀ (show 0 ≤ U^2*x^2*4 by positivity) d.hux 4,
      congrArg (fun z => z*x^8) hrx,show 0 ≤ a^16 by positivity]
  · right
    have h₃ : D ≤ 6*l^2 := by linarith only [h,hd₁]
    linarith only [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ W*H*a^2*x^2 by positivity),
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (show 0 ≤ l*(a*x) by positivity) s.hl₁ 2)
        (show 0 ≤ W*H by positivity),
      congrArg (fun z => z*a^2*x^2) s.hdR,show 0 ≤ W^3*H^3 by positivity]

set_option maxHeartbeats 3600000 in
lemma Ribbon.zcut (d : Ribbon a b W x H U G j z g R l e p)
    (s : Spread a W x H U R l N D u) {T : ℤ}
    (ht : T=N ∨ T=D) (htn : T ∣ N) (htd : T ∣ D) :
    x^10 ≤ a^16*2^8 ∨ a^4*x^6 ≤ W^4*H^4*2^8 ∨ a^10*x^4 ≤ W^6*H^6*2^4 ∨ a*x^6 ≤ W^4*H^4*2^5 ∨ a^6*x^5 ≤ W^5*H^5*2^5 ∨ x^9 ≤ a^12*W*H*2^9 ∨ a^3*x^6 ≤ W^4*H^4*2^9 ∨ x^15 ≤ a^16*W^3*H^3*2^8 ∨ a^4*x^11 ≤ W^7*H^7*2^8 ∨ a^10*x^9 ≤ W^9*H^9*2^4 ∨ a*x^11 ≤ W^7*H^7*2^5 ∨ a^6*x^10 ≤ W^8*H^8*2^5 ∨ x^14 ≤ a^12*W^4*H^4*2^9 ∨ a^3*x^11 ≤ W^7*H^7*2^9 := by
  have ha : 0 < a := by have := d.ha;omega
  have hh := d.hh
  have hw := d.hw
  have hx := d.hx
  have hl := s.hl
  have hl' := s.hl₁
  have hu := s.hu₂
  have hr : D*N*x=W*H := by
    rw [mul_comm D,← s.hr,d.hGH,d.hWR]
    ring
  rcases d.cut s htn htd with h|h|h|h
  · rcases hu with h₀|h₀
    · have h₂ : T*N*x^16 ≤ H^4*W^4*a^16*2^8 := by
        linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ x^16 by positivity),
          (pow_le_pow_left₀ (show 0 ≤ |u| * (2*x^4) by positivity) h₀ 4),
          show 0 ≤ H^4*W^4*a^16 by positivity]
      rcases ht with ht|ht
      · rw [ht] at h₂
        refine .inl ?_
        apply le_of_mul_le_mul_right _ (show 0 < H^4*W^4*x^6 by positivity)
        linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ x^6 by positivity),
          congrArg (fun t => t*x^16) (congrArg (fun t => t^2) s.hx),show 0 ≤ H^4*W^4*a^16*x^6 by positivity]
      · rw [ht] at h₂
        refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))
        apply le_of_mul_le_mul_right _ (show 0 < H*W*x by positivity)
        linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ x by positivity),
          congrArg (fun t => t*x^16) hr,show 0 ≤ H^4*W^4*a^16*x by positivity]
    · have h₂ : T*N*a^4*x^12 ≤ H^8*W^8*2^8 := by
        linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ a^4*x^12 by positivity),
          (pow_le_pow_left₀ (show 0 ≤ |u| * (2*a*x^3) by positivity) h₀ 4),
          show 0 ≤ H^8*W^8 by positivity]
      rcases ht with ht|ht
      · rw [ht] at h₂
        refine .inr (.inl ?_)
        apply le_of_mul_le_mul_right _ (show 0 < H^4*W^4*x^6 by positivity)
        linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ x^6 by positivity),
          congrArg (fun t => t*a^4*x^12) (congrArg (fun t => t^2) s.hx),show 0 ≤ H^8*W^8*x^6 by positivity]
      · rw [ht] at h₂
        refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))
        apply le_of_mul_le_mul_right _ (show 0 < H*W*x by positivity)
        linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ x by positivity),
          congrArg (fun t => t*a^4*x^12) hr,show 0 ≤ H^8*W^8*x by positivity]
  · have h₂ : T*N*a^10*x^10 ≤ H^10*W^10*2^4 := by
      linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ a^10*x^10 by positivity),
        (pow_le_pow_left₀ (show 0 ≤ l*(a*x) by positivity) hl' 10),
        show 0 ≤ H^10*W^10 by positivity]
    rcases ht with ht|ht
    · rw [ht] at h₂
      refine .inr (.inr (.inl ?_))
      apply le_of_mul_le_mul_right _ (show 0 < H^4*W^4*x^6 by positivity)
      linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ x^6 by positivity),
        congrArg (fun t => t*a^10*x^10) (congrArg (fun t => t^2) s.hx),show 0 ≤ H^10*W^10*x^6 by positivity]
    · rw [ht] at h₂
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))))
      apply le_of_mul_le_mul_right _ (show 0 < H*W*x by positivity)
      linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ x by positivity),
        congrArg (fun t => t*a^10*x^10) hr,show 0 ≤ H^10*W^10*x by positivity]
  · rcases hu with h₀|h₀
    · have h₂ : T*a^5*x^9 ≤ H^6*W^6*a^4*2^5 := by
        linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ a^5*x^9 by positivity),
          (mul_le_mul h₀ (pow_le_pow_left₀ (show 0 ≤ l*(a*x) by positivity) hl' 5) (by positivity) (by positivity)),
          show 0 ≤ H^6*W^6*a^4 by positivity]
      rcases ht with ht|ht
      · rw [ht] at h₂
        refine .inr (.inr (.inr (.inl ?_)))
        apply le_of_mul_le_mul_right _ (show 0 < H^2*W^2*a^4*x^3 by positivity)
        linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ x^3 by positivity),
          congrArg (fun t => t*a^5*x^9) s.hx,show 0 ≤ H^6*W^6*a^4*x^3 by positivity]
      · rw [ht] at h₂
        refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))))
        apply le_of_mul_le_mul_right _ (show 0 < a^4 by positivity)
        linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ W*H by positivity),
          congrArg (fun t => t*a^5*x^9) s.hdR,show 0 ≤ H^7*W^7*a^4 by positivity]
    · have h₂ : T*a^6*x^8 ≤ H^7*W^7*2^5 := by
        linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ a^6*x^8 by positivity),
          (mul_le_mul h₀ (pow_le_pow_left₀ (show 0 ≤ l*(a*x) by positivity) hl' 5) (by positivity) (by positivity)),
          show 0 ≤ H^7*W^7 by positivity]
      rcases ht with ht|ht
      · rw [ht] at h₂
        refine .inr (.inr (.inr (.inr (.inl ?_))))
        apply le_of_mul_le_mul_right _ (show 0 < H^2*W^2*x^3 by positivity)
        linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ x^3 by positivity),
          congrArg (fun t => t*a^6*x^8) s.hx,show 0 ≤ H^7*W^7*x^3 by positivity]
      · rw [ht] at h₂
        refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))))))
        linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ W*H by positivity),
          congrArg (fun t => t*a^6*x^8) s.hdR,show 0 ≤ H^8*W^8 by positivity]
  · rcases hu with h₀|h₀
    · have h₂ : T*x^12 ≤ H^3*W^3*a^12*2^9 := by
        linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ x^12 by positivity),
          (pow_le_pow_left₀ (show 0 ≤ |u| * (2*x^4) by positivity) h₀ 3),
          show 0 ≤ H^3*W^3*a^12 by positivity]
      rcases ht with ht|ht
      · rw [ht] at h₂
        refine .inr (.inr (.inr (.inr (.inr (.inl ?_)))))
        apply le_of_mul_le_mul_right _ (show 0 < H^2*W^2*x^3 by positivity)
        linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ x^3 by positivity),
          congrArg (fun t => t*x^12) s.hx,show 0 ≤ H^3*W^3*a^12*x^3 by positivity]
      · rw [ht] at h₂
        refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))))))
        linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ W*H by positivity),
          congrArg (fun t => t*x^12) s.hdR,show 0 ≤ H^4*W^4*a^12 by positivity]
    · have h₂ : T*a^3*x^9 ≤ H^6*W^6*2^9 := by
        linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ a^3*x^9 by positivity),
          (pow_le_pow_left₀ (show 0 ≤ |u| * (2*a*x^3) by positivity) h₀ 3),
          show 0 ≤ H^6*W^6 by positivity]
      rcases ht with ht|ht
      · rw [ht] at h₂
        refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))
        apply le_of_mul_le_mul_right _ (show 0 < H^2*W^2*x^3 by positivity)
        linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ x^3 by positivity),
          congrArg (fun t => t*a^3*x^9) s.hx,show 0 ≤ H^6*W^6*x^3 by positivity]
      · rw [ht] at h₂
        refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (?_)))))))))))))
        linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ W*H by positivity),
          congrArg (fun t => t*a^3*x^9) s.hdR,show 0 ≤ H^7*W^7 by positivity]

end VReturn

namespace VReturn

variable {a b W x H U G j z g R l e p N D u w : ℤ}

set_option maxHeartbeats 1800000 in
lemma Ribbon.paritySizes (d : Ribbon a b W x H U G j z g R l e p)
    (s : Spread a W x H U R l N D u) {B C : ℤ}
    (hB : B=x*l*e+W*U) (hC : C=|x*l*e-W*U|) :
    (B*(a*b) ≤ 10*W^2*H ∨ B*x ≤ 10*W*a^2) ∧
    (C*(a*b) ≤ 10*W^2*H ∨ C*x ≤ 10*W*a ∨ C*(x^2*H) ≤ 2*a^6) := by
  have ha : 0 < a := by have := d.ha;omega
  have hb := d.hb
  have hx := d.hx
  have hg := d.hg
  have hu := d.hu
  have hw := d.hw
  have hh := d.hh
  have hz := d.hz
  have hl := s.hl
  have h₀ : a^2*(x*l*e-W*U)=a*l*x*z+W*U*(a+1)-x*g*U^4 := by
    linarith only [congrArg (fun t => t*a*l*x) d.he2,
      congrArg (fun t => t*x*g*U^2) d.hal,congrArg (fun t => t*x*U^2) d.hWR,
      congrArg (fun t => t*W*U) d.hA]
  have h₁ : (a*l*x*z)*b ≤ 7*W^2*H*a := by
    linarith only [mul_le_mul s.hl₁ d.hzb (by positivity) (by positivity)]
  have h₂ : W*U*(a+1)*x ≤ 2*W*a^3 := by
    have h : (a^2+a+1)*(a+1) ≤ 2*a^3 := by
      linarith only [mul_le_mul_of_nonneg_left (show 2*a^2+2*a+1 ≤ a^2*10 by nlinarith only [d.ha])
        (show (0:ℤ) ≤ 1 by decide),
        mul_le_mul_of_nonneg_right d.ha (sq_nonneg a)]
    linarith only [mul_le_mul_of_nonneg_left h hw.le,congrArg (fun t => t*W*(a+1)) d.hA]
  have h₃ : W*U*(2*a^2+a+1)*x ≤ 3*W*a^4 := by
    have h : (a^2+a+1)*(2*a^2+a+1) ≤ 3*a^4 := by
      have h₀ : 3*a^2+a*2+1 ≤ 7*a^2 := by nlinarith only [d.ha]
      linarith only [h₀,mul_le_mul_of_nonneg_right d.ha (sq_nonneg a),
        mul_le_mul_of_nonneg_right d.ha (show 0 ≤ a^3 by positivity),sq_nonneg a]
    linarith only [mul_le_mul_of_nonneg_left h hw.le,congrArg (fun t => t*W*(2*a^2+a+1)) d.hA]
  constructor
  · have h₄ : a^2*B ≤ a*l*x*z+W*U*(2*a^2+a+1) := by
      rw [hB]
      linarith only [h₀,show 0 ≤ x*g*U^4 by positivity]
    by_contra! h
    linarith only [mul_le_mul_of_nonneg_right h₄ (show 0 ≤ b*x by positivity),
      mul_le_mul_of_nonneg_right h₁ hx.le,mul_le_mul_of_nonneg_right h₃ hb.le,
      mul_lt_mul_of_pos_right h.1 (show 0 < a*x by positivity),
      mul_lt_mul_of_pos_right h.2 (show 0 < b*a^2 by positivity)]
  · rcases le_total (W*U) (x*l*e) with h|h
    · have h₄ : a^2*C ≤ a*l*x*z+W*U*(a+1) := by
        rw [hC,abs_of_nonneg (sub_nonneg.mpr h)]
        linarith only [h₀,show 0 ≤ x*g*U^4 by positivity]
      by_contra! h'
      linarith only [mul_le_mul_of_nonneg_right h₄ (show 0 ≤ b*x by positivity),
        mul_le_mul_of_nonneg_right h₁ hx.le,mul_le_mul_of_nonneg_right h₂ hb.le,
        mul_lt_mul_of_pos_right h'.1 (show 0 < a*x by positivity),
        mul_lt_mul_of_pos_right h'.2.1 (show 0 < b*a^2 by positivity),
        show 0 ≤ W*a^3*b by positivity]
    · right;right
      have h₄ : a^2*C ≤ x*g*U^4 := by
        rw [hC,abs_of_nonpos (sub_nonpos.mpr h)]
        linarith only [h₀,show 0 ≤ a*l*x*z by positivity,show 0 ≤ W*U*(a+1) by positivity]
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
      linarith only [mul_le_mul_of_nonneg_right h₄ (show 0 ≤ x^2*H by positivity),
        congrArg (fun t => t*x^3*U^4) d.hGH,
        pow_le_pow_left₀ (show 0 ≤ U^2*x^2*4 by positivity) d.hux 2,
        show 0 ≤ a^8 by positivity]

set_option maxHeartbeats 1800000 in
lemma Ribbon.parityCore (d : Ribbon a b W x H U G j z g R l e p)
    (s : Spread a W x H U R l N D u)
    (hwH : W=H*w) (hwo : ¬ 2 ∣ w) :
    7*x^2 ≤ 16*(x*l*e+W*U)* |x*l*e-W*U| ∨
    x^5*H ≤ a^8*W*2^8 ∨ a*x^3 ≤ W^3*H*2^8 := by
  have ha : 0 < a := by have := d.ha;omega
  have hx := d.hx
  have hh := d.hh
  have hw := d.hw
  have hu := d.hu
  have he := d.he
  have hl := s.hl
  have hw₀ : 0 < w := pos_of_mul_pos_right (by rw [← hwH];exact hw) hh.le
  have h₀ : w*u-2*l^2*e^2 ≠ 0 := by
    intro h
    have hh : (2:ℤ) ∣ w*u := ⟨l^2*e^2,by linarith only [h]⟩
    exact (Int.prime_two.dvd_mul.mp hh).elim hwo s.hu₁
  have h₁ : w*R*x=W^2 := by
    rw [d.hGH]
    linarith only [congrArg (fun z => z*R*g) hwH,congrArg (fun z => z*W) d.hWR]
  have h₂ : (w*u-2*l^2*e^2)*x^2 =
      -2*(x*l*e+W*U)*(x*l*e-W*U)-x*w*U^4-x*w*(a+1)*l^2 := by
    linarith only [congrArg (fun t => t*w*x) s.hux,congrArg (fun t => t*U^2) h₁]
  have h₃ : x^2 ≤ 2*(x*l*e+W*U)* |x*l*e-W*U|+x*w*U^4+x*w*(a+1)*l^2 := by
    have h₄ := mul_le_mul_of_nonneg_left (le_abs_self (x*l*e-W*U))
      (show 0 ≤ x*l*e+W*U by positivity)
    have h₅ := mul_le_mul_of_nonneg_left (neg_le_abs (x*l*e-W*U))
      (show 0 ≤ x*l*e+W*U by positivity)
    rcases lt_or_gt_of_ne h₀ with h|h
    · linarith only [h₂,h₄,mul_le_mul_of_nonneg_right
        (show w*u-2*l^2*e^2 ≤ -1 by omega) (sq_nonneg x)]
    · linarith only [h₂,h₅,mul_le_mul_of_nonneg_right
        (show 1 ≤ w*u-2*l^2*e^2 by omega) (sq_nonneg x),show 0 ≤ x*w*U^4 by positivity,
        show 0 ≤ x*w*(a+1)*l^2 by positivity]
  by_cases h₄ : x^2 ≤ 16*x*w*U^4
  · right;left
    linarith only [mul_le_mul_of_nonneg_right h₄ (show 0 ≤ x^3*H by positivity),
      congrArg (fun z => z*x^4*U^4) hwH,
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (show 0 ≤ U^2*x^2*4 by positivity) d.hux 2) hw.le,
      show 0 ≤ W*a^8 by positivity]
  by_cases h₅ : x^2 ≤ 16*x*w*(a+1)*l^2
  · right;right
    apply le_of_mul_le_mul_left _ hh
    linarith only [mul_le_mul_of_nonneg_right h₅ (show 0 ≤ x*a*H by positivity),
      mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (show 0 ≤ x^2*w*a*H*l^2 by positivity),
      congrArg (fun z => z*x^2*a^2*l^2) hwH,
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (show 0 ≤ l*(a*x) by positivity) s.hl₁ 2) hw.le,
      show 0 ≤ W^3*H^2 by positivity]
  left
  linarith only [h₃,h₄,h₅]

set_option maxHeartbeats 1700000 in
lemma Ribbon.parity (d : Ribbon a b W x H U G j z g R l e p)
    (s : Spread a W x H U R l N D u)
    (hwH : W=H*w) (hwo : ¬ 2 ∣ w) :
    a^2*b^2*x^2 ≤ W^4*H^2*2^8 ∨ b*x^4 ≤ a^5*W^2*2^8 ∨ b*x^3 ≤ W^3*H*2^8 ∨ b*x^3 ≤ a*W^3*H*2^8 ∨ x^5*H ≤ a^8*W*2^8 ∨ x^4 ≤ a^3*W^2*2^8 ∨ x^5*H ≤ a^8*W*2^8 ∨ a*x^3 ≤ W^3*H*2^8 := by
  have ha : 0 < a := by have := d.ha;omega
  have hb := d.hb
  have hh := d.hh
  have hw := d.hw
  have hx := d.hx
  let B := x*l*e+W*U
  let C := |x*l*e-W*U|
  have hB : 0 < B := by
    have := s.hl
    have := d.he
    have := d.hu
    unfold B
    positivity
  have hC : 0 ≤ C := abs_nonneg _
  obtain ⟨hB₁,hC₁⟩ := d.paritySizes s (show B=x*l*e+W*U from rfl) (show C=|x*l*e-W*U| from rfl)
  rcases d.parityCore s hwH hwo with h|h
  case inr => exact .inr (.inr (.inr (.inr (.inr (.inr (h))))))
  change 7*x^2 ≤ 16*B*C at h
  rcases hB₁ with h₁|h₁ <;> rcases hC₁ with h₂|h₂|h₂
  · refine .inl ?_
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ a^2*b^2 by positivity),
      mul_le_mul h₁ h₂ (by positivity) (by positivity),show 0 ≤ H^2*W^4 by positivity]
  · refine .inr (.inr (.inl ?_))
    apply le_of_mul_le_mul_right _ (show 0 < a by positivity)
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ a*b*x by positivity),
      mul_le_mul h₁ h₂ (by positivity) (by positivity),show 0 ≤ H*W^3*a by positivity]
  · refine .inr (.inl ?_)
    apply le_of_mul_le_mul_right _ (show 0 < H*a by positivity)
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ H*a*b*x^2 by positivity),
      mul_le_mul h₁ h₂ (by positivity) (by positivity),show 0 ≤ H*W^2*a^6 by positivity]
  · refine .inr (.inr (.inr (.inl ?_)))
    apply le_of_mul_le_mul_right _ (show 0 < a by positivity)
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ a*b*x by positivity),
      mul_le_mul h₁ h₂ (by positivity) (by positivity),show 0 ≤ H*W^3*a^2 by positivity]
  · refine .inr (.inr (.inr (.inr (.inr (.inl ?_)))))
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ x^2 by positivity),
      mul_le_mul h₁ h₂ (by positivity) (by positivity),show 0 ≤ W^2*a^3 by positivity]
  · refine .inr (.inr (.inr (.inr (.inl ?_))))
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ H*x^3 by positivity),
      mul_le_mul h₁ h₂ (by positivity) (by positivity),show 0 ≤ W*a^8 by positivity]

end VReturn

namespace VReturn

structure Edge (a b W x H U G j z g R l e p w V v m M K y : ℤ) : Prop extends
    Ribbon a b W x H U G j z g R l e p where
  hwh : W=H*w
  hzf : a*j=W+z
  hzk : a*z=W+K*U
  hGw : G*W=z^2+z*j+j^2
  hK : K*H=b*V+M
  hb4 : b ≤ 4*a^2
  hab : 5*a ≤ b
  hv : 0 < v
  hm : 0 < m
  hmb : m < b
  hM : M+1=V*(1+m)
  hV : V=a*v
  hpw : W*x*H=1+b^2*V
  hwx : W < x
  hy : 0 < y*H-V
  hyb : (y*H-V)*m*v ≤ 15*a*m^2*v+12*m^3*v^2+192*m^5*v^4+a*v+8*m^2*v^3
  ht : p*e-2*w=e*y → e=1

variable {a b W x H U G j z g R l e p w V v m M K y : ℤ}

lemma Edge.small (d : Edge a b W x H U G j z g R l e p w V v m M K y) :
    e*b ≤ 9*W ∨ e*(x*H) ≤ 9*a^3 := by
  have ha : 0 < a := by have := d.ha;omega
  have hb := d.hb
  have hh := d.hh
  have hx := d.hx
  by_cases h : 2*a*e ≤ 9*g*U^2
  · right
    apply le_of_mul_le_mul_left _ (show 0 < a*x by positivity)
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ x^2*H by positivity),
      congrArg (fun t => t*x^2*U^2) d.hGH,mul_le_mul_of_nonneg_right d.hux hx.le,
      show 0 ≤ a^4*x by positivity]
  · left
    apply le_of_mul_le_mul_left _ ha
    have h₁ : 7*a*e ≤ 9*z := by linarith only [h,d.he2]
    linarith only [mul_le_mul_of_nonneg_right h₁ hb.le,d.hzb]

lemma Edge.taux (d : Edge a b W x H U G j z g R l e p w V v m M K y) :
    (p*e-2*w)*U*(x*U)=e*G*(x*U)-2*e^2*(x*U)+2*W*z+2*e*(j*(x*U)-W*a) ∧
    0 ≤ j*(x*U)-W*a ∧ j*(x*U)-W*a ≤ 4*a*z := by
  have ha : 0 < a := by have := d.ha;omega
  have h₀ : W*g=w*x := by rw [d.hwh,d.hGH];ring
  have h₁ : w*U*(x*U)=W*(a*e-z) := by
    linarith only [congrArg (fun t => t*U^2) h₀,congrArg (fun t => t*W) d.he2]
  have h₂ : j*(x*U)-W*a=a*z+(a+1)*j := by
    linarith only [congrArg (fun t => t*a) d.hzf,congrArg (fun t => t*j) d.hA]
  have h₃ : W ≤ a*z := by
    have hK : 0 ≤ K := by
      apply nonneg_of_mul_nonneg_left _ d.hh
      have hV : 0 < V := by rw [d.hV];have := d.hv;positivity
      have hm := d.hm
      have hM : 0 ≤ M := by have h := d.hM;have h₀ : 0 < V*(1+m) := (by positivity);omega
      rw [d.hK];have := d.hb;positivity
    rw [d.hzk]
    have := d.hu
    exact le_add_of_nonneg_right (by positivity)
  have h₄ : j ≤ 2*z := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [d.haj,h₃]
  refine ⟨?_,?_,?_⟩
  · linarith only [h₁,congrArg (fun t => t*e*x*U) d.hp,congrArg (fun t => t*e*x*U) d.he1]
  · rw [h₂];have := d.hz;have := d.hj;positivity
  · linarith only [h₂,h₃,h₄,d.haj,mul_le_mul_of_nonneg_right d.ha d.hz.le,d.hz]

set_option maxHeartbeats 1700000 in
lemma Edge.gb (d : Edge a b W x H U G j z g R l e p w V v m M K y) :
    0 ≤ G*H-V*U ∧
    ((G*H-V*U)*a^2 ≤ 256*V*U*b ∨ (G*H-V*U)*b ≤ 256*V*U*m) := by
  have ha : 0 < a := by have := d.ha;omega
  have hb := d.hb
  have hh := d.hh
  have hw := d.hw
  have hx := d.hx
  have hu := d.hu
  have hm := d.hm
  have hv : 0 < V := by rw [d.hV];have := d.hv;positivity
  have hz := d.hz
  have hj := d.hj
  have hM : 0 ≤ M := by have h := d.hM;have h₀ : 0 < V*(1+m) := (by positivity);omega
  have hM' : M ≤ 2*m*V := by
    linarith only [d.hM,mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) hv.le]
  have hU : U ≤ W := by
    apply le_of_mul_le_mul_left _ hx
    linarith only [d.hA,mul_le_mul_of_nonneg_left d.hwx.le hw.le,
      pow_le_pow_left₀ (show 0 ≤ a*5 by positivity) d.ha2 2,
      show 4*(a^2+a+1) ≤ 25*a^2 by nlinarith only [d.ha]]
  have hZ : W*H*(a^2+a+1)=U+b^2*V*U := by
    linarith only [congrArg (fun t => t*W*H) d.hA,congrArg (fun t => t*U) d.hpw]
  have hab : a^2*W*H ≤ b^2*V*U := by
    linarith only [hZ,hU,mul_le_mul_of_nonneg_left (show 1 ≤ H by omega) hw.le,
      show 0 ≤ W*H*a by positivity]
  have hab' : b^2*V*U ≤ 2*a^2*W*H := by
    linarith only [hZ,hu,mul_le_mul_of_nonneg_right
      (show a^2+a+1 ≤ 2*a^2 by nlinarith only [d.ha]) (show 0 ≤ W*H by positivity)]
  have hz₀ : b*V*U ≤ z*a*H := by
    linarith only [congrArg (fun t => t*H) d.hzk,congrArg (fun t => t*U) d.hK,
      show 0 ≤ M*U by positivity,show 0 ≤ W*H by positivity]
  have hz₁ : (z+j)*a*H ≤ b*V*U+(3*W*H+M*U) := by
    linarith only [congrArg (fun t => t*H) d.hzk,congrArg (fun t => t*U) d.hK,
      mul_le_mul_of_nonneg_right d.haj hh.le]
  have hD : 3*W*H+M*U ≤ 26*b*V*U := by
    have h₀ : W*H ≤ 4*b*V*U := by
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
      linarith only [hab,mul_le_mul_of_nonneg_right d.hb4 (show 0 ≤ b*V*U by positivity)]
    linarith only [h₀,mul_le_mul_of_nonneg_right hM' hu.le,
      mul_le_mul_of_nonneg_right d.hmb.le (show 0 ≤ V*U by positivity),
      show 0 ≤ b*V*U by positivity]
  constructor
  · apply nonneg_of_mul_nonneg_left _ (show 0 < a^2*W*H by positivity)
    linarith only [pow_le_pow_left₀ (show 0 ≤ b*V*U by positivity) hz₀ 2,
      mul_le_mul_of_nonneg_right hab (show 0 ≤ V*U by positivity),
      congrArg (fun t => t*a^2*H^2) d.hGw,
      show 0 ≤ z*j*a^2*H^2 by positivity,show 0 ≤ j^2*a^2*H^2 by positivity]
  · have h₁ : (G*H-V*U)*a^2*W*H ≤ 85*b*V*U*W*H+28*b*V*U*M*U := by
      linarith only [pow_le_pow_left₀ (show 0 ≤ (z+j)*a*H by positivity) hz₁ 2,
        mul_le_mul_of_nonneg_right hD (show 0 ≤ 3*W*H+M*U by positivity),
        congrArg (fun t => t*a^2*H^2) d.hGw,
        congrArg (fun t => t*V*U) hZ,show 0 ≤ z*j*a^2*H^2 by positivity,
        show 0 ≤ V*U^2 by positivity,mul_le_mul_of_nonneg_right
          (show a+1 ≤ b by have := d.hab;have := d.ha;omega)
          (show 0 ≤ V*U*W*H by positivity)]
    by_contra! h
    linarith only [mul_le_mul_of_nonneg_right h₁ hb.le,
      mul_le_mul_of_nonneg_right hM' (show 0 ≤ b^2*V*U^2 by positivity),
      mul_le_mul_of_nonneg_right hab' (show 0 ≤ m*V*U by positivity),
      mul_lt_mul_of_pos_right h.1 (show 0 < b*W*H by positivity),
      mul_lt_mul_of_pos_right h.2 (show 0 < a^2*W*H by positivity),
      show 0 ≤ b^2*V*U*W*H by positivity]


set_option maxHeartbeats 1500000 in
lemma Edge.gap (d : Edge a b W x H U G j z g R l e p w V v m M K y) :
    1521*U ≤ 4096*e*G ∨ 81*U ≤ 1024*e^2 ∨ 7*U*a^2 ≤ 64*W*z ∨
    63*U*a ≤ 2048*e*z := by
  obtain ⟨ht,h₀,h₁⟩ := d.taux
  have ht' : p*e-2*w ≠ 0 := by
    intro h
    have hd : (2:ℤ) ∣ p*e := ⟨w,sub_eq_zero.mp h⟩
    exact (Int.prime_two.dvd_mul.mp hd).elim d.hpo d.heo
  have ha : 0 < a := by have := d.ha;omega
  have hU := d.hu
  have hG := d.hG
  have hw := d.hw
  have hz := d.hz
  have hx := d.hx
  have he := d.he
  have h₂ : U*(x*U) ≤ e*G*(x*U)+2*e^2*(x*U)+2*W*z+8*e*a*z := by
    rcases lt_or_gt_of_ne ht' with h|h
    · linarith only [ht,mul_le_mul_of_nonneg_right (show p*e-2*w ≤ -1 by omega)
        (show 0 ≤ U*(x*U) by positivity),mul_le_mul_of_nonneg_left h₀ he.le,
        show 0 ≤ e*G*(x*U) by positivity,show 0 ≤ W*z by positivity,show 0 ≤ e*a*z by positivity]
    · linarith only [ht,mul_le_mul_of_nonneg_right (show 1 ≤ p*e-2*w by omega)
        (show 0 ≤ U*(x*U) by positivity),mul_le_mul_of_nonneg_left h₁ he.le,
        show 0 ≤ e^2*(x*U) by positivity]
  have h₃ : a^2 ≤ x*U := by linarith only [d.hA,ha]
  by_contra! h
  linarith only [h₂,mul_lt_mul_of_pos_right h.1 (show 0 < x*U by positivity),
    mul_lt_mul_of_pos_right h.2.1 (show 0 < x*U by positivity),h.2.2.1,
    mul_lt_mul_of_pos_right h.2.2.2 ha,mul_le_mul_of_nonneg_right h₃ hU.le,
    show 0 ≤ U*(x*U) by positivity]

set_option maxHeartbeats 1800000 in
lemma Edge.ybase (d : Edge a b W x H U G j z g R l e p w V v m M K y) :
    a^3 ≤ x*H ∨ U ≤ 14*e^2 ∨ U*a^2 ≤ 14*W*z ∨ U*a ≤ 56*e*z ∨
    U*H ≤ 7*e*(G*H-V*U) ∨ H ≤ 7*e*(y*H-V) := by
  have ha : 0 < a := by have := d.ha;omega
  have hU := d.hu
  have hw := d.hw
  have hz := d.hz
  have hh := d.hh
  have hx := d.hx
  have he := d.he
  have h₃ : a^2 ≤ x*U := by linarith only [d.hA,ha]
  by_cases h : p*e-2*w=e*y
  · left
    have h₄ : g*U^2 ≤ a := by have := d.he2;rw [d.ht h] at this;linarith only [this,hz]
    apply le_of_mul_le_mul_left _ (show 0 < a*x by positivity)
    linarith only [mul_le_mul_of_nonneg_right h₄ (show 0 ≤ x^2*H by positivity),
      congrArg (fun t => t*(x*U)^2) d.hGH,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg a) h₃ 2) hx.le,
      show 0 ≤ a*x^2*H by positivity]
  right
  obtain ⟨ht,h₀,h₁⟩ := d.taux
  have h₂ : U*(x*U)*H ≤ e*(G*H-V*U)*(x*U)+e*(y*H-V)*U*(x*U)+
      2*e^2*(x*U)*H+2*W*z*H+8*e*a*z*H := by
    have htH := congrArg (fun t => t*H) ht
    rcases lt_or_gt_of_ne h with h'|h'
    · linarith only [htH,mul_le_mul_of_nonneg_right
        (show p*e-2*w+1 ≤ e*y by omega) (show 0 ≤ U*(x*U)*H by positivity),
        mul_le_mul_of_nonneg_left h₀ (show 0 ≤ e*H by positivity),
        mul_le_mul_of_nonneg_left d.gb.1 (show 0 ≤ e*x*U by positivity),
        show 0 ≤ W*z*H by positivity,show 0 ≤ e*a*z*H by positivity]
    · linarith only [htH,mul_le_mul_of_nonneg_right
        (show e*y+1 ≤ p*e-2*w by omega) (show 0 ≤ U*(x*U)*H by positivity),
        mul_le_mul_of_nonneg_left h₁ (show 0 ≤ e*H by positivity),
        mul_le_mul_of_nonneg_left d.hy.le (show 0 ≤ e*x*U^2 by positivity),
        show 0 ≤ e^2*(x*U)*H by positivity]
  by_contra! h'
  linarith only [h₂,mul_lt_mul_of_pos_right h'.1 (show 0 < x*U*H by positivity),
    mul_lt_mul_of_pos_right h'.2.1 hh,mul_lt_mul_of_pos_right h'.2.2.1 (show 0 < a*H by positivity),
    mul_lt_mul_of_pos_right h'.2.2.2.1 (show 0 < x*U by positivity),
    mul_lt_mul_of_pos_right h'.2.2.2.2 (show 0 < U*(x*U) by positivity),
    mul_le_mul_of_nonneg_right h₃ (show 0 ≤ U*H by positivity),
    show 0 ≤ U*(x*U)*H by positivity]

lemma Edge.yquot (d : Edge a b W x H U G j z g R l e p w V v m M K y)
    (h : H ≤ 7*e*(y*H-V)) :
    a^3*H ≤ 6720*e*m^4*V^3 ∨ H ≤ 6720*e*a*m ∨ a*H ≤ 6720*e*m^2*V ∨
    m*H ≤ 6720*e*a ∨ a^2*H ≤ 6720*e*m*V^2 := by
  have ha : 0 < a := by have := d.ha;omega
  have hm := d.hm
  have hv := d.hv
  have he := d.he
  rw [d.hV]
  by_contra! h'
  have h₁ : 6720*e*m^4*v^3 < H := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ a^3 by positivity)
    linarith only [h'.1]
  have h₂ : 6720*e*m^2*v < H := by
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith only [h'.2.2.1]
  have h₃ : 6720*e*m*v^2 < H := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg a)
    linarith only [h'.2.2.2.2]
  have hp : 0 < m*v := by positivity
  linarith only [mul_le_mul_of_nonneg_right h hp.le,mul_le_mul_of_nonneg_left d.hyb he.le,
    mul_lt_mul_of_pos_right h₁ hp,mul_lt_mul_of_pos_right h₂ hp,
    mul_lt_mul_of_pos_right h₃ hp,mul_lt_mul_of_pos_right h'.2.1 hp,
    mul_lt_mul_of_pos_right h'.2.2.2.1 hv,show 0 ≤ m*v*H by have := d.hh;positivity]


lemma Edge.resG (d : Edge a b W x H U G j z g R l e p w V v m M K y)
    (h : U*H ≤ 7*e*(G*H-V*U)) :
    a^2*H ≤ 1792*e*V*b ∨ H*b ≤ 1792*e*V*m := by
  have he := d.he
  rcases d.gb.2 with h₁|h₁
  · left
    apply le_of_mul_le_mul_left _ d.hu
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg a),mul_le_mul_of_nonneg_left h₁ he.le]
  · right
    apply le_of_mul_le_mul_left _ d.hu
    linarith only [mul_le_mul_of_nonneg_right h d.hb.le,mul_le_mul_of_nonneg_left h₁ he.le]


set_option maxHeartbeats 3800000 in
lemma Edge.gapFinal (d : Edge a b W x H U G j z g R l e p w V v m M K y) :
    b^3 ≤ W^2*x*2^12 ∨ b^2*H ≤ a^3*W*2^12 ∨ a^2*b^2 ≤ W^2*x*2^10 ∨ x*H^2 ≤ a^4*2^10 ∨ a^3*b ≤ W^2*x*2^6 ∨ a^2*b^2 ≤ W^2*x*2^11 ∨ b*H ≤ a*W*2^11 := by
  have ha : 0 < a := by have := d.ha;omega
  have hb := d.hb
  have hw := d.hw
  have hh := d.hh
  have hx := d.hx
  have hu := d.hu
  have he := d.he
  have hz := d.hz
  have hG := d.hG
  have hm := d.hm
  have hv : 0 < V := by rw [d.hV];have := d.hv;positivity
  have hs : a^2 ≤ U*x := by linarith only [d.hA,ha]
  have he' := d.small
  rcases d.gap with h|h|h|h
  · have h₀ : 1521*a^2 ≤ 4096*e*G*x := by
      linarith only [hs,mul_le_mul_of_nonneg_right h (show 0 ≤ x by positivity)]
    rcases he' with h₁|h₁
    · refine .inl ?_
      apply le_of_mul_le_mul_right _ (show 0 < a^2 by positivity)
      linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ b^3 by positivity),
        mul_le_mul_of_nonneg_right ((mul_le_mul h₁ d.hGb (by positivity) (by positivity))) (show 0 ≤ x by positivity),show 0 ≤ W^2*a^2*x by positivity]
    · refine .inr (.inl ?_)
      apply le_of_mul_le_mul_right _ (show 0 < a^2*x by positivity)
      linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ H*b^2*x by positivity),
        mul_le_mul_of_nonneg_right ((mul_le_mul h₁ d.hGb (by positivity) (by positivity))) (show 0 ≤ x by positivity),show 0 ≤ W*a^5*x by positivity]
  · have h₀ : 81*a^2 ≤ 1024*e^2*x := by
      linarith only [hs,mul_le_mul_of_nonneg_right h (show 0 ≤ x by positivity)]
    rcases he' with h₁|h₁
    · refine .inr (.inr (.inl ?_))
      linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ b^2 by positivity),
        mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (show 0 ≤ e*b by positivity) h₁ 2)) (show 0 ≤ x by positivity),show 0 ≤ W^2*x by positivity]
    · refine .inr (.inr (.inr (.inl ?_)))
      apply le_of_mul_le_mul_right _ (show 0 < a^2*x by positivity)
      linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ H^2*x^2 by positivity),
        mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (show 0 ≤ e*(x*H) by positivity) h₁ 2)) (show 0 ≤ x by positivity),show 0 ≤ a^6*x by positivity]
  · have h₀ : 7*a^4 ≤ 64*W*z*x := by
      linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ a^2 by positivity),mul_le_mul_of_nonneg_right h (show 0 ≤ x by positivity)]
    refine .inr (.inr (.inr (.inr (.inl ?_))))
    apply le_of_mul_le_mul_right _ (show 0 < a by positivity)
    linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ b by positivity),
        mul_le_mul_of_nonneg_right d.hzb (show 0 ≤ W*x by positivity),show 0 ≤ W^2*a*x by positivity]
  · have h₀ : 63*a^3 ≤ 2048*e*z*x := by
      linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ a by positivity),mul_le_mul_of_nonneg_right h (show 0 ≤ x by positivity)]
    rcases he' with h₁|h₁
    · refine .inr (.inr (.inr (.inr (.inr (.inl ?_)))))
      apply le_of_mul_le_mul_right _ (show 0 < a by positivity)
      linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ b^2 by positivity),
        mul_le_mul_of_nonneg_right ((mul_le_mul h₁ d.hzb (by positivity) (by positivity))) (show 0 ≤ x by positivity),show 0 ≤ W^2*a*x by positivity]
    · refine .inr (.inr (.inr (.inr (.inr (.inr (?_))))))
      apply le_of_mul_le_mul_right _ (show 0 < a^3*x by positivity)
      linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ H*b*x by positivity),
        mul_le_mul_of_nonneg_right ((mul_le_mul h₁ d.hzb (by positivity) (by positivity))) (show 0 ≤ x by positivity),show 0 ≤ W*a^4*x by positivity]

set_option maxHeartbeats 3800000 in
lemma Edge.yFinal (d : Edge a b W x H U G j z g R l e p w V v m M K y) :
    a^3 ≤ x*H ∨ a^2*H ≤ W*V*2^16 ∨ b^2*H ≤ W*m*V*2^16 ∨ x*H^2 ≤ a*b*V*2^16 ∨ b*x*H^2 ≤ a^3*m*V*2^16 ∨ a^2*b^2 ≤ W^2*x*2^16 ∨ x*H^2 ≤ a^4*2^16 ∨ a^3*b ≤ W^2*x*2^16 ∨ a^2*b^2 ≤ W^2*x*2^16 ∨ b*H ≤ a*W*2^16 ∨ a^3*b*H ≤ W*m^4*V^3*2^16 ∨ b*H ≤ a*W*m*2^16 ∨ a*b*H ≤ W*m^2*V*2^16 ∨ b*m*H ≤ a*W*2^16 ∨ a^2*b*H ≤ W*m*V^2*2^16 ∨ x*H^2 ≤ m^4*V^3*2^16 ∨ x*H^2 ≤ a^4*m*2^16 ∨ x*H^2 ≤ a^2*m^2*V*2^16 ∨ x*m*H^2 ≤ a^4*2^16 ∨ x*H^2 ≤ a*m*V^2*2^16 := by
  have ha : 0 < a := by have := d.ha;omega
  have hb := d.hb
  have hw := d.hw
  have hh := d.hh
  have hx := d.hx
  have hu := d.hu
  have he := d.he
  have hz := d.hz
  have hG := d.hG
  have hm := d.hm
  have hv : 0 < V := by rw [d.hV];have := d.hv;positivity
  have hs : a^2 ≤ U*x := by linarith only [d.hA,ha]
  have he' := d.small
  rcases d.ybase with h|h|h|h|hg|hy
  · exact .inl h
  · have h₀ : a^2 ≤ 14*e^2*x := by
      linarith only [hs,mul_le_mul_of_nonneg_right h (show 0 ≤ x by positivity)]
    rcases he' with h₁|h₁
    · refine .inr (.inr (.inr (.inr (.inr (.inl ?_)))))
      linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ b^2 by positivity),
        mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (show 0 ≤ e*b by positivity) h₁ 2)) (show 0 ≤ x by positivity),show 0 ≤ W^2*x by positivity]
    · refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))
      apply le_of_mul_le_mul_right _ (show 0 < a^2*x by positivity)
      linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ H^2*x^2 by positivity),
        mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (show 0 ≤ e*(x*H) by positivity) h₁ 2)) (show 0 ≤ x by positivity),show 0 ≤ a^6*x by positivity]
  · have h₀ : a^4 ≤ 14*W*z*x := by
      linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ a^2 by positivity),mul_le_mul_of_nonneg_right h (show 0 ≤ x by positivity)]
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))
    apply le_of_mul_le_mul_right _ (show 0 < a by positivity)
    linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ b by positivity),
        mul_le_mul_of_nonneg_right d.hzb (show 0 ≤ W*x by positivity),show 0 ≤ W^2*a*x by positivity]
  · have h₀ : a^3 ≤ 56*e*z*x := by
      linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ a by positivity),mul_le_mul_of_nonneg_right h (show 0 ≤ x by positivity)]
    rcases he' with h₁|h₁
    · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))
      apply le_of_mul_le_mul_right _ (show 0 < a by positivity)
      linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ b^2 by positivity),
        mul_le_mul_of_nonneg_right ((mul_le_mul h₁ d.hzb (by positivity) (by positivity))) (show 0 ≤ x by positivity),show 0 ≤ W^2*a*x by positivity]
    · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))))
      apply le_of_mul_le_mul_right _ (show 0 < a^3*x by positivity)
      linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ H*b*x by positivity),
        mul_le_mul_of_nonneg_right ((mul_le_mul h₁ d.hzb (by positivity) (by positivity))) (show 0 ≤ x by positivity),show 0 ≤ W*a^4*x by positivity]
  · rcases d.resG hg with h|h
    · have h₀ := h
      rcases he' with h₁|h₁
      · refine .inr (.inl ?_)
        apply le_of_mul_le_mul_right _ (show 0 < b by positivity)
        linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ b by positivity),
          mul_le_mul_of_nonneg_right h₁ (show 0 ≤ V*b by positivity),show 0 ≤ V*W*b by positivity]
      · refine .inr (.inr (.inr (.inl ?_)))
        apply le_of_mul_le_mul_right _ (show 0 < a^2 by positivity)
        linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ H*x by positivity),
          mul_le_mul_of_nonneg_right h₁ (show 0 ≤ V*b by positivity),show 0 ≤ V*a^3*b by positivity]
    · have h₀ := h
      rcases he' with h₁|h₁
      · refine .inr (.inr (.inl ?_))
        linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ b by positivity),
          mul_le_mul_of_nonneg_right h₁ (show 0 ≤ V*m by positivity),show 0 ≤ V*W*m by positivity]
      · refine .inr (.inr (.inr (.inr (.inl ?_))))
        linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ H*x by positivity),
          mul_le_mul_of_nonneg_right h₁ (show 0 ≤ V*m by positivity),show 0 ≤ V*a^3*m by positivity]
  · rcases d.yquot hy with h|h|h|h|h
    · have h₀ := h
      rcases he' with h₁|h₁
      · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))))
        linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ b by positivity),
          mul_le_mul_of_nonneg_right h₁ (show 0 ≤ m^4*V^3 by positivity),show 0 ≤ V^3*W*m^4 by positivity]
      · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))))))))))
        apply le_of_mul_le_mul_right _ (show 0 < a^3 by positivity)
        linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ H*x by positivity),
          mul_le_mul_of_nonneg_right h₁ (show 0 ≤ m^4*V^3 by positivity),show 0 ≤ V^3*a^3*m^4 by positivity]
    · have h₀ := h
      rcases he' with h₁|h₁
      · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))))))
        linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ b by positivity),
          mul_le_mul_of_nonneg_right h₁ (show 0 ≤ a*m by positivity),show 0 ≤ W*a*m by positivity]
      · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))))))))))
        linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ H*x by positivity),
          mul_le_mul_of_nonneg_right h₁ (show 0 ≤ a*m by positivity),show 0 ≤ a^4*m by positivity]
    · have h₀ := h
      rcases he' with h₁|h₁
      · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))))))
        linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ b by positivity),
          mul_le_mul_of_nonneg_right h₁ (show 0 ≤ m^2*V by positivity),show 0 ≤ V*W*m^2 by positivity]
      · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))))))))))))
        apply le_of_mul_le_mul_right _ (show 0 < a by positivity)
        linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ H*x by positivity),
          mul_le_mul_of_nonneg_right h₁ (show 0 ≤ m^2*V by positivity),show 0 ≤ V*a^3*m^2 by positivity]
    · have h₀ := h
      rcases he' with h₁|h₁
      · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))))))))
        linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ b by positivity),
          mul_le_mul_of_nonneg_right h₁ (show 0 ≤ a by positivity),show 0 ≤ W*a by positivity]
      · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))))))))))))
        linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ H*x by positivity),
          mul_le_mul_of_nonneg_right h₁ (show 0 ≤ a by positivity),show 0 ≤ a^4 by positivity]
    · have h₀ := h
      rcases he' with h₁|h₁
      · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))))))))
        linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ b by positivity),
          mul_le_mul_of_nonneg_right h₁ (show 0 ≤ m*V^2 by positivity),show 0 ≤ V^2*W*m by positivity]
      · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (?_)))))))))))))))))))
        apply le_of_mul_le_mul_right _ (show 0 < a^2 by positivity)
        linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ H*x by positivity),
          mul_le_mul_of_nonneg_right h₁ (show 0 ≤ m*V^2 by positivity),show 0 ≤ V^2*a^3*m by positivity]


lemma edge_unit {q w : ℕ} (pq : q.Prime) (hw : ∃ i : ℕ, w=q^i)
    (he : 0 < e) (heo : ¬ 2 ∣ e) (heq : ¬ (q:ℤ) ∣ e)
    (h : p*e-2*w=e*y) : e=1 := by
  have hd : e ∣ 2*(w:ℤ) := ⟨p-y,by linarith only [h]⟩
  have hh : (e.toNat : ℤ) = e := Int.toNat_of_nonneg he.le
  have h₁ : e.toNat ∣ 2*w := by
    rw [← hh] at hd
    exact_mod_cast hd
  have h₂ : ¬ q ∣ e.toNat := by
    intro hq
    apply heq
    rw [← hh]
    exact_mod_cast hq
  obtain ⟨i,rfl⟩ := hw
  have h₃ := ((pq.coprime_iff_not_dvd.mpr h₂).symm.pow_right i).dvd_of_dvd_mul_right h₁
  have h₄ := Nat.le_of_dvd (by decide : 0 < 2) h₃
  omega

set_option maxHeartbeats 2500000 in
lemma Gap.last {a b m V v H P M J n W x U j q f z G K : ℕ}
    (d : Gap a b m V v H P M J n W x U j q f z G K)
    (hne : W*x*H ≠ x^2) (hxH : H < x) (hph : H < P) (hwh : H < W) :
    b^8 ≤ a^2*W^7*m^5*2^52 := by
  obtain ⟨ha,hb,hw,hx,_,_,_,hxa,hl,_,hx₂,hxa',_⟩ := d.toFrame.basic
  have hh := d.hh
  have hq : 2 ≤ q := by have := d.hq;omega
  have h4 : H*2^2 ≤ W := (Nat.mul_le_mul_left H (show 2^2 ≤ q by have := d.hq;omega)).trans
    (qgap hq d.hhq d.hwq hwh)
  have hhx := qcmp hq d.hhq d.hxq hxH.le
  obtain ⟨dc,_⟩ := d.toSheet.right d.hy (qcmp hq d.hhq d.hpq hph.le) (hhx.trans hxa')
  obtain ⟨_,vg,q1,_,q3,y,hy,hyb⟩ := d.toFrame.quot hh (dvd_refl _) hhx
  obtain ⟨g,R,hg,hR,_,hRq,l,e,p,r,heq⟩ := d.ribbon hne hxH
  obtain ⟨w,hwH⟩ := qcmp hq d.hhq d.hwq hwh.le
  have hwq := qquot hq d.hhq d.hwq hwH
  have hw₀ := qodd d.pq d.hq hwq
  have hwh' : (W:ℤ)=H*w := by exact_mod_cast hwH
  have hpw : W*x*H=1+b^2*V := by
    rw [d.hy]
    linarith only [d.hpow]
  have t : Edge a b W x H U G j z g R l e p w V v m M K y :=
    ⟨r,hwh',by exact_mod_cast d.hzf,by exact_mod_cast d.hzk,by exact_mod_cast d.hG,
      by exact_mod_cast d.hK,by exact_mod_cast d.hb4,by exact_mod_cast d.hab,
      by exact_mod_cast (show 0 < v by have := d.hv₂;omega),by exact_mod_cast d.hm,
      by exact_mod_cast d.hmb,by exact_mod_cast d.hM,by exact_mod_cast d.hV,
      by exact_mod_cast hpw,by exact_mod_cast d.hwx,hy,hyb,edge_unit d.pq hwq r.he r.heo heq⟩
  obtain ⟨hs,_,_,_,_⟩ := r.sizes
  refine PairBudget.v_last ha hb hw hx d.hm (by have := d.hv;omega) hh h4 hl hx₂ d.sizes.1 dc
    vg (by exact_mod_cast hs) ?_ q1 q3 ?_ ?_ ?_ (by zify;exact t.gapFinal) (by zify;exact t.yFinal)
  · zify;exact r.narrow
  all_goals
    rcases le_or_gt (W^2*H^2) (x^3) with h₁|h₁
    · exact .inl h₁
    rcases le_or_gt (W*x*H) (a^4*2^2) with h₂|h₂
    · exact .inr (.inl h₂)
    right;right
  all_goals
    obtain ⟨N,D,hnq,hdq,u,s⟩ := spread d.pq d.hq d.hxq hRq r h₂ h₁
  · obtain ⟨T,ht,htn,htd⟩ := qmin hq hnq hdq
    zify
    exact r.zcut s ht htn htd
  · have hrx : R < x := by
      apply lt_of_le_of_lt _ d.hwx
      have hg₀ : 0 < g := by exact_mod_cast r.hg
      rw [hR]
      exact Nat.le_mul_of_pos_right _ hg₀
    have hr' : 2*R ≤ a^2 := by
      linarith only [hxa,qgap hq hRq d.hxq hrx,
        Nat.mul_le_mul_left R d.hq,show 0 ≤ R by omega]
    zify at hr' ⊢
    exact r.znext s hr'
  · zify
    exact r.parity s hwh' hw₀

end VReturn

namespace VReturn

set_option maxHeartbeats 1200000 in
lemma assemble {a b m V E H P W x U j q i γ δ w : ℕ}
    (pq : q.Prime) (hq : 7 ≤ q) (ha : 10 ≤ a) (hab : 5*a ≤ b)
    (hoa : Odd a) (hob : Odd b) (hm : 0 < m) (hmb : m < b)
    (hv : 2 ≤ V) (hev : Even V) (hav : a ∣ V) (hae : a ∣ E)
    (hh : H=q^γ) (hp : P=q^δ) (hw : W=q^w) (hx : x=q^i)
    (hA : a^2+a+1=x*U) (hu : ¬ q ∣ U) (hy : W*x=P*H)
    (hpow : W*x*H=1+b^2*V)
    (hrow : b^2+b+1+m=H*E) (hj : 5 ≤ j) (haj : a*j ≤ 2*W)
    (hjo : Odd j) (hjq : ¬ q ∣ j) (he : a^2*(W+j)=U*V*E)
    (ht : b*V < 2*(W*x) ∨ b^3*V ≤ 8*m*(W*x)^2)
    (tail : a^96*W^91*m^100*2^725 ≤ b^160) :
    ∃ v M J n : ℕ, Frame a b m V v H P M J n W x U j q := by
  obtain ⟨v,hV⟩ := hav
  obtain ⟨E₀,hE⟩ := hae
  have hve : Even v := by
    rw [hV] at hev
    exact (Nat.even_mul.mp hev).resolve_left (Nat.not_even_iff_odd.mpr hoa)
  have hv₀ : 0 < v := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hV;omega)
  have hv₂ : 2 ≤ v := by obtain ⟨s,hs⟩ := hve;omega
  have hH : 0 < H := hh.symm ▸ pow_pos pq.pos _
  have hP : 0 < P := hp.symm ▸ pow_pos pq.pos _
  have huj : U ∣ W+j := by
    refine ⟨v*E₀,Nat.eq_of_mul_eq_mul_left (show 0 < a^2 by positivity) ?_⟩
    rw [he,hV,hE]
    ring
  obtain ⟨K,_,hk,_,_,_,_,_,hVE⟩ := pair_digits (by omega : 7 ≤ b) hm hmb.le hv hpow hrow
  have hK : K*H+1=V*(b+1+m) := by
    linarith only [hpow,congrArg (fun t => t*V) hrow,congrArg (fun t => t*H) hVE]
  obtain ⟨M,J,n,hM,hJ,_,hn,hns,hn₂,hid⟩ := pair_disc_input hH hm hmb hv hy hpow hK
  have hK₁ : K*H=b*V+M := by linarith only [hK,hM]
  have hK₂ : K*b ≤ 2*(W*x) := by
    have h₁ : M ≤ b*V := by
      linarith only [hM,Nat.mul_le_mul_left V (show m+1 ≤ b by omega)]
    apply Nat.le_of_mul_le_mul_right _ hH
    linarith only [hpow,congrArg (fun t => t*b) hK₁,Nat.mul_le_mul_right b h₁]
  have hK₃ : a^2*j=W*(a+1)+K*U := by
    linarith only [he,congrArg (fun t => t*U) hVE,congrArg (fun t => t*W) hA]
  have hnH : n*H^2+V=2*b*V*M+M^2 := by
    linarith only [hJ,congrArg (fun t => t*H) hn₂,congrArg (fun t => t*M) hK₁]
  rw [hy] at hns hpow
  refine ⟨v,M,J,n,⟨ha,hm,hmb,hob,hv,hev,hH,hP,hn,hV,hv₂,hM,hJ,
    by linarith only [hpow],⟨E₀,by rwa [hE] at hrow⟩,hnH,hns,hid⟩,pq,hq,hoa,hve,hab,hy,
    ⟨i,hx⟩,⟨w,hw⟩,⟨γ,hh⟩,⟨δ,hp⟩,hA,hu,hj,hjo,hjq,haj,huj,⟨K,hk,hK₃,hK₂,hK₁⟩,?_,tail⟩
  rcases ht with h|h
  · left;linarith only [h]
  · right;linarith only [h]

end VReturn

namespace VReturn

lemma cost {a b m V E H P W x U j q i γ δ w : ℕ}
    (pq : q.Prime) (hq : 7 ≤ q) (ha : 10 ≤ a) (hab : 5*a ≤ b)
    (hoa : Odd a) (hob : Odd b) (hm : 0 < m) (hmb : m < b)
    (hv : 2 ≤ V) (hev : Even V) (hav : a ∣ V) (hae : a ∣ E)
    (hh : H=q^γ) (hp : P=q^δ) (hw : W=q^w) (hx : x=q^i)
    (hA : a^2+a+1=x*U) (hu : ¬ q ∣ U) (hy : W*x=P*H)
    (hpow : W*x*H=1+b^2*V) (hne : W*x*H ≠ x^2)
    (hrow : b^2+b+1+m=H*E) (hj : 5 ≤ j) (haj : a*j ≤ 2*W)
    (hjo : Odd j) (hjq : ¬ q ∣ j) (he : a^2*(W+j)=U*V*E)
    (ht : b*V < 2*(W*x) ∨ b^3*V ≤ 8*m*(W*x)^2)
    (tail : a^96*W^91*m^100*2^725 ≤ b^160) :
    b^8 ≤ a^2*W^7*m^5*2^52 := by
  obtain ⟨v,M,J,n,d⟩ := assemble pq hq ha hab hoa hob hm hmb hv hev hav hae hh hp hw hx hA hu
    hy hpow hrow hj haj hjo hjq he ht tail
  rcases le_or_gt x W with h|h
  · exact d.base h
  obtain ⟨f,z,G,K,d'⟩ := d.gap h
  rcases le_or_gt x H with h'|h'
  · exact d'.high hne h'
  rcases le_or_gt P H with h₁|h₁
  · exact d'.mid hne h' h₁
  rcases le_or_gt W H with h₂|h₂
  · exact d'.low hne h' h₁ h₂
  exact d'.last hne h' h₁ h₂

end VReturn

namespace PairBudget

set_option maxHeartbeats 1000000 in
private lemma short_coeff {u : Exp} (hu : ∀ r, 0 < val u r)
    (h7 : cmp u ⟨1,0,0,0,0,0,0,1⟩ ⟨0,0,1,0,0,0,0,0⟩)
    (ht : cmp u ⟨96,0,91,0,100,0,0,725⟩ ⟨0,160,0,0,0,0,0,0⟩)
    (h : (cmp u ⟨0,2,0,0,0,0,0,0⟩ ⟨2,0,1,0,0,0,0,3⟩) ∧ (cmp u ⟨2,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,5⟩) ∨
      (cmp u ⟨0,2,0,0,0,0,0,0⟩ ⟨2,0,1,0,0,0,0,5⟩) ∧ (cmp u ⟨2,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,2⟩) ∨
      (cmp u ⟨2,0,0,0,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,5⟩) ∧ (cmp u ⟨0,1,0,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,2⟩) ∨
      (cmp u ⟨0,1,0,0,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,5⟩) ∧ (cmp u ⟨0,1,0,1,0,0,0,0⟩ ⟨1,0,2,0,0,0,0,3⟩) ∧ (cmp u ⟨0,2,0,0,0,0,0,0⟩ ⟨2,0,1,0,0,0,0,3⟩) ∧
      (cmp u ⟨4,0,0,0,0,0,0,0⟩ ⟨0,0,2,1,0,0,0,5⟩ ∨ cmp u ⟨0,4,0,0,0,0,0,0⟩ ⟨2,0,2,1,0,0,0,8⟩)) :
    cmp u ⟨0,8,0,0,0,0,0,0⟩ ⟨2,0,7,0,5,0,0,52⟩ := by
  rcases h with ⟨h1,h2⟩|⟨h3,h4⟩|⟨h5,h6⟩|⟨h8,h9,h1,h10|h11⟩
  · exact finish 1 ⟨0,0,0,0,5,0,0,1⟩ hu
      (mul (raise 7 h1) (raise 6 h2)) (by decide) rfl
  · exact finish 1 ⟨0,0,0,0,5,0,0,5⟩ hu
      (mul (raise 7 h3) (raise 6 h4)) (by decide) rfl
  · exact finish 1 ⟨0,0,0,0,5,0,0,1⟩ hu
      (mul (raise 7 h5) (raise 8 h6)) (by decide) rfl
  · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
      (mul (mul (raise 2 h7) (raise 5 h8)) (mul h9 (mul h1 h10))) (by decide) rfl
  · exact finish 15 ⟨0,0,0,0,0,0,0,511⟩ hu
      (mul (mul (raise 112 h7) (raise 175 h8))
        (mul (raise 21 h9) (mul (raise 21 h11) ht))) (by decide) rfl

lemma e_short {a b W x m : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < W) (hx : 0 < x) (hm : 0 < m)
    (h7 : a*2 ≤ W)
    (ht : a^96*W^91*m^100*2^725 ≤ b^160)
    (h : (b^2 ≤ a^2*W*2^3) ∧ (a^2 ≤ b*2^5) ∨
      (b^2 ≤ a^2*W*2^5) ∧ (a^2 ≤ b*2^2) ∨
      (a^2 ≤ W*2^5) ∧ (b ≤ a^2*2^2) ∨
      (b ≤ a*m*2^5) ∧ (b*x ≤ a*W^2*2^3) ∧ (b^2 ≤ a^2*W*2^3) ∧
      (a^4 ≤ W^2*x*2^5 ∨ b^4 ≤ a^2*W^2*x*2^8)) :
    b^8 ≤ a^2*W^7*m^5*2^52 := by
  have hu : ∀ r, 0 < val ⟨a,b,W,x,m,1,1,2⟩ r := by
    intro r
    simp only [val]
    positivity
  have h₀ := short_coeff hu
  simp only [cmp,val,pow_zero,pow_one,mul_one,one_mul] at h₀
  exact h₀ h7 ht h

end PairBudget

namespace EReturn

structure DataE (a b m V H W x U j f K z F t : ℤ) : Prop where
  ha : 10 ≤ a
  hb : 5*a ≤ b
  hm : 0 < m
  hmb : m < b
  hv : 2 ≤ V
  hh : 0 < H
  hw : 0 < W
  hx : 0 < x
  hu : 0 < U
  hj : 5 ≤ j
  hf : x=W*f
  hfw : f ∣ W
  hA : a^2+a+1=x*U
  hpw : W*x*H=1+b^2*V
  hF : a^2*F=b^2+b+(m+1)
  hF' : F=H*t
  hwt : W+j=U*V*t
  hkj : a*j=W+z
  hkz : a*z=W+K*U
  haj : a*j ≤ 2*W
  hK : K*H+1=V*(b+1+m)
  hkb : W*x ≤ b*K
  hkb₂ : b*K ≤ 2*W*x
  hb4 : b ≤ 4*a^2

variable {a b m V H W x U j f K z F t : ℤ}

set_option maxHeartbeats 1500000 in
lemma DataE.intGap (d : DataE a b m V H W x U j f K z F t) :
    ∃ l : ℤ, F ∣ l^2+(2*m+1)*l+(m+1)^2 ∧
      (l*a^2+b+(m+1))*W^2*V+a^2*(W^2-j^2)=b^2*V*(2*W*z+z^2) := by
  let c := f*U*j-a-2
  let l := F*c-b-(m+1)
  have h₁ : F ∣ l^2+(2*m+1)*l+(m+1)^2 := by
    refine ⟨a^2+c*(F*c-2*b-1),?_⟩
    unfold l
    linarith only [d.hF]
  have h₂ : V*F*f*U*j-V*F*(a^2+a+1)=f*H*j^2-W*x*H := by
    have h₀ := d.hA
    rw [d.hf] at h₀ ⊢
    rw [d.hF',h₀]
    linarith only [congrArg (fun r => r*f*H*(j-W)) d.hwt]
  have h₃ : V*(l+F)+1=f*H*j^2 := by
    unfold l c
    linarith only [h₂,d.hpw,congrArg (fun r => r*V) d.hF]
  refine ⟨l,h₁,?_⟩
  have h₄ := d.hpw
  rw [d.hf] at h₄
  linarith only [congrArg (fun r => r*a^2*W^2) h₃,
    congrArg (fun r => r*a^2*j^2) h₄,congrArg (fun r => r*W^2*V) d.hF,
    congrArg (fun r => r^2*b^2*V) d.hkj]

lemma DataE.lower (d : DataE a b m V H W x U j f K z F t) {l : ℤ}
    (hl : (l*a^2+b+(m+1))*W^2*V+a^2*(W^2-j^2)=b^2*V*(2*W*z+z^2)) :
    0 ≤ l ∧ 4*F < l^2+(2*m+1)*l+(m+1)^2 := by
  have ha : 0 < a := by have := d.ha;omega
  have hb : 0 < b := by have := d.hm;have := d.hmb;omega
  have hv : 0 < V := by have := d.hv;omega
  have hU := d.hu
  have hw := d.hw
  have h₁ : W*a+W ≤ z*b := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [congrArg (fun r => r*b) d.hkz,mul_le_mul_of_nonneg_right d.hkb hU.le,
      congrArg (fun r => r*W) d.hA,show 0 ≤ W*b by positivity,hw]
  have h₂ : W^2*a^2 ≤ z^2*b^2*V := by
    have h := pow_le_pow_left₀ (show 0 ≤ W*a by positivity)
      (show W*a ≤ z*b by linarith only [h₁,hw]) 2
    linarith only [h,mul_le_mul_of_nonneg_left (show 1 ≤ V by omega)
      (show 0 ≤ z^2*b^2 by positivity)]
  have h₃ : 2*b ≤ l*a := by
    apply le_of_mul_le_mul_right _ (show 0 < a*W^2*V by positivity)
    linarith only [hl,h₂,mul_le_mul_of_nonneg_right h₁ (show 0 ≤ b*W*V by positivity),
      mul_le_mul_of_nonneg_right (show m+1 ≤ b by have := d.hmb;omega)
        (show 0 ≤ W^2*V by positivity),show 0 ≤ a^2*j^2 by positivity]
  have h₄ : 2*b*a ≤ l*a^2 := by linarith only [mul_le_mul_of_nonneg_right h₃ ha.le]
  have hl₀ : 0 < l := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) h₃) ha.le
  refine ⟨hl₀.le,?_⟩
  apply lt_of_mul_lt_mul_left _ (sq_nonneg a)
  linarith only [d.hF,pow_le_pow_left₀ (show 0 ≤ 2*b by positivity) h₃ 2,
    mul_le_mul_of_nonneg_right (show 3 ≤ 2*m+1 by have := d.hm;omega)
      (show 0 ≤ l*a^2 by positivity),h₄,mul_le_mul_of_nonneg_right d.ha hb.le,
    show m+1 ≤ b by have := d.hmb;omega,show 0 ≤ (m+1)^2*a^2 by positivity,hb]

set_option maxHeartbeats 1200000 in
lemma DataE.upperZ (d : DataE a b m V H W x U j f K z F t)
    (h₁ : 32*b ≤ a^2) (h₂ : 32*m*a ≤ b) :
    25*z*b ≤ 26*W*a := by
  have ha : 0 < a := by have := d.ha;omega
  have hb : 0 < b := by have := d.hm;have := d.hmb;omega
  have hw := d.hw
  have hh := d.hh
  have hu := d.hu
  have hab : 32*a ≤ b := by
    linarith only [h₂,mul_le_mul_of_nonneg_right (show 1 ≤ m by have := d.hm;omega) ha.le]
  have ha₀ : 1024 ≤ a := by
    apply le_of_mul_le_mul_right _ ha
    linarith only [h₁,hab]
  have hd : 1024*(m+1) ≤ b := by
    linarith only [h₂,mul_le_mul_of_nonneg_left ha₀ d.hm.le,d.hm]
  have hA : 1024*(a^2+a+1) ≤ 1026*a^2 := by nlinarith only [ha₀]
  have hK : K*b^2 ≤ (b+(m+1))*W*x := by
    apply le_of_mul_le_mul_right _ hh
    linarith only [congrArg (fun r => r*b^2) d.hK,congrArg (fun r => r*(b+(m+1))) d.hpw,
      sq_nonneg b,d.hm,hb]
  have hB : 1024*(b+(m+1)) ≤ 1025*b := by linarith only [hd]
  apply le_of_mul_le_mul_left _ (show 0 < a*b by positivity)
  linarith only [congrArg (fun r => r*b^2) d.hkz,mul_le_mul_of_nonneg_right hK hu.le,
    congrArg (fun r => r*(b+(m+1))*W) d.hA,
    mul_le_mul_of_nonneg_right (mul_le_mul hA hB
      (show 0 ≤ 1024*(b+(m+1)) by have := d.hm;positivity) (by positivity)) hw.le,
    mul_le_mul_of_nonneg_right h₁ (show 0 ≤ W*b by positivity),
    show 0 ≤ W*b*a^2 by positivity]

set_option maxHeartbeats 1400000 in
lemma DataE.split_bound (d : DataE a b m V H W x U j f K z F t) :
    a^2 ≤ 32*b ∨ b ≤ 32*m*a := by
  by_contra! h
  have ha : 0 < a := by have := d.ha;omega
  have hb : 0 < b := by have := d.hm;have := d.hmb;omega
  have hv : 0 < V := by have := d.hv;omega
  have hj : 0 < j := by have := d.hj;omega
  have hm := d.hm
  have hw := d.hw
  have hu := d.hu
  have hz : 0 < z := by
    apply pos_of_mul_pos_right _ ha.le
    have hk : 0 < K := pos_of_mul_pos_right (lt_of_lt_of_le (by have := d.hx;positivity) d.hkb) hb.le
    rw [d.hkz];positivity
  obtain ⟨l,hd,hl⟩ := d.intGap
  obtain ⟨hlp,hlo⟩ := d.lower hl
  have hzl := d.upperZ h.1.le h.2.le
  have hjw : j ≤ W := by
    linarith only [mul_le_mul_of_nonneg_right d.ha hj.le,d.haj,hj]
  have hab : 32*a ≤ b := by
    linarith only [h.2,mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) ha.le]
  have hl₀ : 16*a*(l+(m+1)) ≤ 35*b := by
    apply le_of_mul_le_mul_right _ (show 0 < a*W^2*V by positivity)
    linarith only [hl,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hj.le hjw 2) (sq_nonneg a),
      mul_le_mul_of_nonneg_right hzl (show 0 ≤ W*b*V by positivity),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (show 0 ≤ 25*z*b by positivity) hzl 2) hv.le,
      mul_le_mul_of_nonneg_right hab (show 0 ≤ W^2*a*V by positivity),
      mul_le_mul_of_nonneg_right h.2.le (show 0 ≤ a*W^2*V by positivity),
      show 0 ≤ (b+(m+1))*W^2*V by positivity,show 0 ≤ b*a*W^2*V by positivity]
  have hhi : l^2+(2*m+1)*l+(m+1)^2 < 5*F := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg a)
    linarith only [d.hF,pow_le_pow_left₀ (show 0 ≤ 16*a*(l+(m+1)) by positivity) hl₀ 2,
      show 0 ≤ a^2*l by positivity,sq_nonneg b,hb,hm]
  have hf : 0 < F := by linarith only [hlo,hhi]
  obtain ⟨r,hr⟩ := hd
  have h₁ : 4 < r := by apply lt_of_mul_lt_mul_left _ hf.le;linarith only [hr,hlo]
  have h₂ : r < 5 := by apply lt_of_mul_lt_mul_left _ hf.le;linarith only [hr,hhi]
  omega


lemma DataE.second (d : DataE a b m V H W x U j f K z F t) :
    ∃ G : ℤ, 1 ≤ G ∧ G*W=z^2+z*j+j^2 ∧ f ∣ G+2*z+j ∧
      (U ≤ 7*G^2 ∨ U ≤ 8*j^2) := by
  let G := f*U*j^2-(2*a+1)*j+W
  have hG : G*W=z^2+z*j+j^2 := by
    have hA := d.hA
    rw [d.hf] at hA
    unfold G
    linarith only [congrArg (fun r => r*j^2) hA,congrArg (fun r => r^2) d.hkj,
      congrArg (fun r => r*j) d.hkj,congrArg (fun r => r*W) d.hkj]
  have h₀ : 0 < G := by
    apply pos_of_mul_pos_left _ d.hw.le
    have hj : 0 < j := by have := d.hj;omega
    linarith only [hG,sq_nonneg (2*z+j),sq_pos_of_pos hj]
  have hA : U ∣ a^2+a+1 := ⟨x,by rw [d.hA,mul_comm]⟩
  have hU : U ∣ G+2*(a+1)*j := by
    refine ⟨V*t+f*j^2,?_⟩
    unfold G
    linarith only [d.hwt]
  have hn : U ∣ G^2+2*G*j+4*j^2 := by
    convert dvd_add (dvd_mul_of_dvd_left hU (G-2*a*j))
      (dvd_mul_of_dvd_left hA (4*j^2)) using 1
    ring
  have hN := Int.le_of_dvd (show 0 < G^2+2*G*j+4*j^2 by
    have hj : 0 < j := by have := d.hj;omega
    positivity) hn
  refine ⟨G,by omega,hG,?_,?_⟩
  · convert dvd_sub (dvd_mul_right f (U*j^2)) d.hfw using 1
    unfold G
    linarith only [d.hkj]
  · by_contra! h
    linarith only [hN,h.1,h.2,sq_nonneg (G-j),d.hu]

set_option maxHeartbeats 1800000 in
lemma DataE.ranges (d : DataE a b m V H W x U j f K z F t) :
    (b^2 ≤ a^2*W*2^3) ∧ (a^2 ≤ b*2^5) ∨
    (b^2 ≤ a^2*W*2^5) ∧ (a^2 ≤ b*2^2) ∨
    (a^2 ≤ W*2^5) ∧ (b ≤ a^2*2^2) ∨
    (b ≤ a*m*2^5) ∧ (b*x ≤ a*W^2*2^3) ∧ (b^2 ≤ a^2*W*2^3) ∧
    (a^4 ≤ W^2*x*2^5 ∨ b^4 ≤ a^2*W^2*x*2^8) := by
  obtain ⟨G,h₀,hG,hf,hu⟩ := d.second
  have ha : 0 < a := by have := d.ha;omega
  have hb : 0 < b := by have := d.hm;have := d.hmb;omega
  have hw := d.hw
  have hx := d.hx
  have hu₀ := d.hu
  have hj : 0 < j := by have := d.hj;omega
  have hz : 0 < z := by
    apply pos_of_mul_pos_right _ ha.le
    have hk : 0 < K := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) d.hkb) hb.le
    rw [d.hkz];positivity
  have hA : 8*(a^2+a+1) ≤ 9*a^2 := by nlinarith only [d.ha]
  have h₁ : 4*z*a*b ≤ 4*W*b+9*W*a^2 := by
    linarith only [congrArg (fun r => r*b) d.hkz,mul_le_mul_of_nonneg_right d.hkb₂ hu₀.le,
      mul_le_mul_of_nonneg_left hA hw.le,congrArg (fun r => r*W) d.hA]
  have h₂ : W ≤ z^2+z*j+j^2 := by
    linarith only [hG,mul_le_mul_of_nonneg_right h₀ hw.le]
  rcases le_total (a^2) b with h|h
  · right;right;left
    have h₃ : 4*z*a ≤ 13*W := by
      apply le_of_mul_le_mul_right _ hb
      linarith only [h₁,mul_le_mul_of_nonneg_left h hw.le]
    refine ⟨?_,by linarith only [d.hb4]⟩
    apply le_of_mul_le_mul_right _ hw
    linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg a),
      pow_le_pow_left₀ (show 0 ≤ 4*z*a by positivity) h₃ 2,
      mul_le_mul h₃ d.haj (by positivity) (by positivity),
      pow_le_pow_left₀ (show 0 ≤ a*j by positivity) d.haj 2,sq_nonneg W]
  rcases le_total (a^2) (4*b) with h'|h'
  · right;left
    have h₃ : 4*z*b ≤ 13*W*a := by
      apply le_of_mul_le_mul_right _ ha
      linarith only [h₁,mul_le_mul_of_nonneg_left h hw.le]
    have h₄ : j*b ≤ 2*W*a := by
      apply le_of_mul_le_mul_right _ ha
      linarith only [mul_le_mul_of_nonneg_right d.haj hb.le,mul_le_mul_of_nonneg_left h hw.le]
    refine ⟨?_,by linarith only [h']⟩
    apply le_of_mul_le_mul_right _ hw
    linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg b),
      pow_le_pow_left₀ (show 0 ≤ 4*z*b by positivity) h₃ 2,
      mul_le_mul h₃ h₄ (by positivity) (by positivity),
      pow_le_pow_left₀ (show 0 ≤ j*b by positivity) h₄ 2,show 0 ≤ W^2*a^2 by positivity]
  have h₅ : b^2 ≤ a^2*W*2^3 := by
    have h₃ : 2*z*b ≤ 5*W*a := by
      apply le_of_mul_le_mul_right _ ha
      linarith only [h₁,mul_le_mul_of_nonneg_left h' hw.le]
    have h₄ : 2*j*b ≤ W*a := by
      apply le_of_mul_le_mul_right _ ha
      linarith only [mul_le_mul_of_nonneg_right d.haj hb.le,mul_le_mul_of_nonneg_left h' hw.le]
    apply le_of_mul_le_mul_right _ hw
    linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg b),
      pow_le_pow_left₀ (show 0 ≤ 2*z*b by positivity) h₃ 2,
      mul_le_mul h₃ h₄ (by positivity) (by positivity),
      pow_le_pow_left₀ (show 0 ≤ 2*j*b by positivity) h₄ 2,show 0 ≤ W^2*a^2 by positivity]
  rcases le_or_gt (a^2) (32*b) with h₆|h₆
  · exact .inl ⟨h₅,by linarith only [h₆]⟩
  have h₇ := d.split_bound.resolve_left (not_le.mpr h₆)
  have h₃ : 10*z*b ≤ 23*W*a := by
    apply le_of_mul_le_mul_right _ ha
    linarith only [h₁,mul_le_mul_of_nonneg_left h₆.le hw.le,show 0 ≤ W*a^2 by positivity]
  have h₄ : 16*j*b ≤ W*a := by
    apply le_of_mul_le_mul_right _ ha
    linarith only [mul_le_mul_of_nonneg_right d.haj hb.le,mul_le_mul_of_nonneg_left h₆.le hw.le]
  have hGb : G*b^2 ≤ 6*W*a^2 := by
    apply le_of_mul_le_mul_right _ hw
    linarith only [congrArg (fun r => r*b^2) hG,
      pow_le_pow_left₀ (show 0 ≤ 10*z*b by positivity) h₃ 2,
      mul_le_mul h₃ h₄ (by positivity) (by positivity),
      pow_le_pow_left₀ (show 0 ≤ 16*j*b by positivity) h₄ 2,show 0 ≤ W^2*a^2 by positivity]
  right;right;right
  refine ⟨by linarith only [h₇],?_,h₅,?_⟩
  · have hfl := Int.le_of_dvd (show 0 < G+2*z+j by positivity) hf
    rw [d.hf]
    apply le_of_mul_le_mul_right _ hb
    linarith only [mul_le_mul_of_nonneg_right hfl (show 0 ≤ W*b^2 by positivity),
      mul_le_mul_of_nonneg_right h₃ (show 0 ≤ W*b by positivity),
      mul_le_mul_of_nonneg_right h₄ (show 0 ≤ W*b by positivity),
      mul_le_mul_of_nonneg_right hGb hw.le,
      mul_le_mul_of_nonneg_right d.hb (show 0 ≤ W^2*a by positivity),show 0 ≤ W^2*a*b by positivity]
  · rcases hu with h'|h'
    · right
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos ha)
      linarith only [mul_le_mul_of_nonneg_right h' (show 0 ≤ x*b^4 by positivity),
        congrArg (fun t => t*b^4) d.hA,
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (show 0 ≤ G*b^2 by positivity) hGb 2) hx.le,
        show 0 ≤ a*b^4 by positivity,show 0 ≤ b^4 by positivity,show 0 ≤ W^2*a^4*x by positivity]
    · left
      linarith only [mul_le_mul_of_nonneg_right h' (show 0 ≤ x*a^2 by positivity),
        congrArg (fun t => t*a^2) d.hA,
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (show 0 ≤ a*j by positivity) d.haj 2) hx.le,
        show 0 ≤ a^3 by positivity,sq_nonneg a]


set_option maxHeartbeats 1800000 in
lemma short {a b m V E H W x U j q i w : ℕ}
    (pq : q.Prime) (ha : 10 ≤ a) (hab : 5*a ≤ b) (hm : 0 < m) (hmb : m < b)
    (hv : 2 ≤ V) (hae : a^2 ∣ E) (hw : W=q^w) (hx : x=q^i)
    (hA : a^2+a+1=x*U) (hpow : W*x*H=1+b^2*V) (hrow : b^2+b+1+m=H*E)
    (hj : 5 ≤ j) (haj : a*j ≤ 2*W) (he : a^2*(W+j)=U*V*E)
    (tail : a^96*W^91*m^100*2^725 ≤ b^160) (hwx : W ≤ x) :
    b^8 ≤ a^2*W^7*m^5*2^52 := by
  have h₀ : 0 < a := by omega
  have hb : 7 ≤ b := by omega
  have hw₀ : 0 < W := hw.symm ▸ pow_pos pq.pos _
  have hx₀ : 0 < x := hx.symm ▸ pow_pos pq.pos _
  have hu : 0 < U := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hA;omega)
  have hh : 0 < H := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hpow;omega)
  have hw₂ : a*2 ≤ W := by linarith only [Nat.mul_le_mul_left a hj,haj,h₀]
  apply PairBudget.e_short h₀ (by omega) hw₀ hx₀ hm hw₂ tail
  have hwq : ∃ i : ℕ, W=q^i := ⟨w,hw⟩
  have hxq : ∃ i : ℕ, x=q^i := ⟨i,hx⟩
  have hwd := VReturn.qcmp pq.two_le hwq hxq hwx
  obtain ⟨f,hf⟩ := hwd
  have hfq := VReturn.qquot pq.two_le hwq hxq hf
  have hfw : f ∣ W := by
    apply VReturn.qcmp pq.two_le hfq hwq
    apply Nat.le_of_mul_le_mul_left _ hw₀
    have hx₂ : x ≤ a^2+a+1 := by rw [hA];exact Nat.le_mul_of_pos_right _ hu
    linarith only [hf,hx₂,Nat.pow_le_pow_left hw₂ 2,
      show a^2+a+1 ≤ 4*a^2 by nlinarith only [ha]]
  obtain ⟨t,hE⟩ := hae
  have ht : W+j=U*V*t := by
    apply Nat.eq_of_mul_eq_mul_left (sq_pos_of_pos h₀)
    rw [he,hE];ring
  have hF : a^2*(H*t)=b^2+b+(m+1) := by
    rw [hE] at hrow
    linarith only [hrow]
  obtain ⟨K,k,_,_,hbk,_,_,_,hVE⟩ := pair_digits hb hm hmb.le hv hpow hrow
  have hK : K*H+1=V*(b+1+m) := by
    linarith only [hpow,congrArg (fun t => t*V) hrow,congrArg (fun t => t*H) hVE]
  have hkb₂ : b*K ≤ 2*W*x := by
    apply Nat.le_of_mul_le_mul_right _ hh
    linarith only [hpow,congrArg (fun t => t*b) hK,
      Nat.mul_le_mul_right (b*V) (show m+1 ≤ b by omega),Nat.zero_le b]
  have hkb : W*x ≤ b*K := by omega
  have hR : K*U*b ≤ 2*W*row a := by
    change K*U*b ≤ 2*W*(a^2+a+1)
    rw [hA]
    linarith only [Nat.mul_le_mul_right U hkb₂]
  have hkj : a^2*j=W*(a+1)+K*U := by
    linarith only [he,congrArg (fun t => t*U) hVE,congrArg (fun t => t*W) hA]
  have hb₄ := (gap_square_div ha hw₀ hx₀ hkj hR (show x ∣ row a from ⟨U,hA⟩)).1
    (show W ∣ x from ⟨f,hf⟩)
  have hwj : W ≤ a*j := by
    apply Nat.le_of_mul_le_mul_left _ h₀
    linarith only [hkj,Nat.zero_le (K*U),hw₀]
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hwj
  have hzk : a*z=W+K*U := by
    linarith only [hkj,congrArg (fun t => t*a) hz]
  have d : DataE a b m V H W x U j f K z (H*t) t :=
    ⟨by exact_mod_cast ha,by exact_mod_cast hab,by exact_mod_cast hm,by exact_mod_cast hmb,
      by exact_mod_cast hv,by exact_mod_cast hh,by exact_mod_cast hw₀,by exact_mod_cast hx₀,
      by exact_mod_cast hu,by exact_mod_cast hj,by exact_mod_cast hf,by exact_mod_cast hfw,
      by exact_mod_cast hA,by exact_mod_cast hpow,by exact_mod_cast hF,rfl,
      by exact_mod_cast ht,by exact_mod_cast hz,by exact_mod_cast hzk,by exact_mod_cast haj,
      by exact_mod_cast hK,by exact_mod_cast hkb,by exact_mod_cast hkb₂,by exact_mod_cast hb₄⟩
  zify
  exact d.ranges

end EReturn

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace SmallRows

lemma lift_five {x y i : ℕ} (pq : q.Prime) (hq : 7 ≤ q) (hi : i ≠ 0)
    (hx : x^5 ≡ 1 [MOD q^i]) (hy : y^5 ≡ 1 [MOD q^i])
    (he : (x : ZMod q) = y) : x ≡ y [MOD q^i] := by
  let _ : Fact q.Prime := ⟨pq⟩
  let D := x^4+x^3*y+x^2*y^2+x*y^3+y^4
  have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hx.of_dvd (dvd_pow_self q hi))
  push_cast at h1
  have h0 : (x : ZMod q) ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 5 ≠ 0)] at h1
    exact zero_ne_one h1
  have h5 : (5 : ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 5 q).mp (by push_cast;exact h)
    have := Nat.le_of_dvd (by decide : 0 < 5) hd
    omega
  have hd : ¬q ∣ D := by
    intro h
    apply mul_ne_zero h5 (pow_ne_zero 4 h0)
    have h' := (ZMod.natCast_eq_zero_iff _ q).mpr h
    unfold D at h'
    push_cast at h'
    rw [← he] at h'
    exact (by linear_combination h')
  apply Nat.ModEq.cancel_right_of_coprime ((pq.coprime_iff_not_dvd.mpr hd).pow_left i)
  have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hx.trans hy.symm)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  unfold D
  push_cast at h2 ⊢
  linear_combination h2

lemma common_five {p r i : ℕ} (hp : p.Prime) (hr : r.Prime) (pq : q.Prime)
    (hq : 7 ≤ q) (hpr : p < r) (h : q^i ∣ sig (p^4)) (h' : q^i ∣ sig (r^4)) :
    q^i ≤ r^2 := by
  let _ : Fact q.Prime := ⟨pq⟩
  have hp1 := hp.two_le
  have hr1 := hr.two_le
  by_contra! hrq
  have hi : i ≠ 0 := by intro h;rw [h,pow_zero] at hrq;nlinarith
  have hq1 := dvd_pow_self q hi
  have fifth : ∀ x : ℕ, x.Prime → q^i ∣ sig (x^4) → x^5 ≡ 1 [MOD q^i] := by
    intro x hx hd
    rw [sig_pp hx] at hd
    have hh := geom_sum_mul_add (x-1) (4+1)
    rw [Nat.sub_add_cancel (show 1 ≤ x from hx.pos)] at hh
    rw [← show (4:ℕ)+1=5 by decide,← hh]
    simpa using (dvd_mul_of_dvd_left hd (x-1)).modEq_zero_nat.add_right 1
  have ep := fifth p hp h
  have er := fifth r hr h'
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
  have cast : ∀ x y : ℕ, x < q^i → y < q^i → x^5 ≡ 1 [MOD q^i] →
      y^5 ≡ 1 [MOD q^i] → (x : ZMod q) = y → x = y := by
    intro x y hx hy ex ey he
    have hel := lift_five pq hq hi ex ey he
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using hel
  have h1 : r < q^i := by nlinarith
  have h2 : p < q^i := by omega
  have h3 : p^2 < q^i := by nlinarith
  have h4 : p*r < q^i := by nlinarith
  simp only [mul_eq_zero,sub_eq_zero] at he
  rcases he with ((h|h)|h)|h
  · exact hpr.ne (cast r p h1 h2 er ep h).symm
  · have h5 : r = p^2 := cast r (p^2) h1 h3 er
      (by rw [← pow_mul,mul_comm,pow_mul];simpa using ep.pow 2) (by push_cast;exact h)
    have h6 : p ∣ r := h5.symm ▸ dvd_pow_self p (by decide : 2 ≠ 0)
    exact hpr.ne ((Nat.prime_dvd_prime_iff_eq hp hr).mp h6)
  · have h5 : p*r = 1 := cast (p*r) 1 h4 (by omega)
      (by rw [mul_pow];simpa using ep.mul er) (by rw [one_pow]) (by push_cast;exact h)
    nlinarith
  · have h5 : r^2 = p := cast (r^2) p hrq h2
      (by rw [← pow_mul,mul_comm,pow_mul];simpa using er.pow 2) ep (by push_cast;exact h)
    nlinarith

end SmallRows

namespace SmallRows

lemma common_cost {p r i t g k : ℕ} (hp : p.Prime) (hr : r.Prime) (pq : q.Prime)
    (hor : Odd r) (hq : 7 ≤ q) (h3 : 3 ∣ q-1) (oq : Odd q) (hk : k=2 ∨ k=4)
    (hpr : p < r) (h : q^i ∣ sig (p^k)) (h' : sig (r^k) = q^t*g)
    (hit : i ≤ t) : (q^i)^2 ≤ q^t*g^2 := by
  have hr0 := hr.two_le
  have h0 := sig_pos (pow_pos hr.pos k)
  have hg : 0 < g := Nat.pos_of_ne_zero (by intro he;rw [h',he,mul_zero] at h0;omega)
  have hq0 := pq.pos
  have hq1 : 0 < q^t := pow_pos hq0 _
  have hd : q^i ∣ sig (r^k) := by rw [h'];exact dvd_mul_of_dvd_left (pow_dvd_pow q hit) _
  rcases hk with rfl|rfl
  · have hs : ∀ x : ℕ, x.Prime → sig (x^2) = row x := by
      intro x hx
      rw [sig_pp hx]
      simp [Finset.sum_range_succ,row]
      ring
    rw [hs _ hp] at h
    rw [hs _ hr] at hd h'
    have hl := common_row_sum hpr pq hq h hd
    unfold row at h'
    have hb : (q^i)^2 < q^t*(4*g) := by
      linarith only [Nat.pow_le_pow_left (show q^i ≤ 2*r by omega) 2,h',hr0]
    by_cases hg4 : 4 ≤ g
    · exact hb.le.trans (Nat.mul_le_mul_left _ (by nlinarith))
    have ho : Odd g := (row_odd hor).of_dvd_nat (by unfold row;rw [h'];exact dvd_mul_left _ _)
    rcases le_or_gt (i*2) t with he|he
    · rw [← pow_mul]
      exact (Nat.pow_le_pow_right hq0 he).trans (Nat.le_mul_of_pos_right _ (by positivity))
    have hqg : q < 4*g := by
      apply lt_of_mul_lt_mul_left _ hq1.le
      rw [← pow_mul] at hb
      rw [← pow_succ]
      exact (Nat.pow_le_pow_right hq0 he).trans_lt hb
    obtain ⟨u,hu⟩ := ho
    obtain ⟨v,hv⟩ := oq
    have h7 : q = 7 := by omega
    have hg3 : g = 3 := by omega
    have hi : i*2 ≤ t+1 := by
      by_contra! hn
      have hh := Nat.pow_le_pow_right hq0 (show t+2 ≤ i*2 by omega)
      rw [← pow_mul] at hb
      rw [pow_add] at hh
      rw [hg3] at hb
      linarith only [hh,hb,Nat.mul_le_mul_left (q^t) (show 4*3 ≤ q^2 by rw [h7];decide)]
    rw [← pow_mul]
    apply le_trans (Nat.pow_le_pow_right hq0 hi)
    rw [pow_succ,hg3]
    exact Nat.mul_le_mul_left _ (by omega)
  · have hl := common_five hp hr pq hq hpr h hd
    have h4 : r^4 ≤ q^t*g := by
      rw [← h',sig_pp hr]
      exact Finset.single_le_sum (f := fun j => r^j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by decide))
    apply le_trans (Nat.pow_le_pow_left hl 2)
    rw [← pow_mul]
    exact h4.trans (Nat.mul_le_mul_left _ (by nlinarith))

end SmallRows

namespace SmallRows

lemma row_product {k : ℕ} (pq : q.Prime) (oq : Odd q) (hq : 7 ≤ q)
    (h3 : 3 ∣ q-1) (hk : k=2 ∨ k=4) (t g : ℕ → ℕ) (D : Finset ℕ)
    (hD : ∀ p ∈ D, p.Prime ∧ Odd p ∧ sig (p^k) = q^(t p)*g p) :
    ∃ X : ℕ, (X = 1 ∨ ∃ p ∈ D, X = q^(t p)) ∧
      (∏ p ∈ D, q^(t p)) ≤ X^2*(∏ p ∈ D, g p)^2 := by
  induction D using Finset.induction_on_max with
  | empty => exact ⟨1,Or.inl rfl,by simp⟩
  | insert r D hmax ih =>
    have hn : r ∉ D := fun h => lt_irrefl r (hmax r h)
    have sub : ∀ p ∈ D, p ∈ insert r D := fun _ hp => Finset.mem_insert_of_mem hp
    obtain ⟨hr,ho,he⟩ := hD r (Finset.mem_insert_self _ _)
    have hr0 := sig_pos (pow_pos hr.pos k)
    have hg : 0 < g r := Nat.pos_of_ne_zero (by intro h;rw [he,h,mul_zero] at hr0;omega)
    obtain ⟨X,hX,hs⟩ := ih (fun p hp => hD p (sub p hp))
    have hq0 := pq.pos
    have hx : X^2 ≤ q^(t r)*(g r)^2 ∨ (q^(t r))^2 ≤ q^(t r)*(g r)^2 ∧
        ∃ p ∈ D, X = q^(t p) := by
      rcases hX with rfl|⟨p,hp,hx⟩
      · left
        rw [one_pow]
        exact Nat.succ_le_of_lt (by positivity)
      obtain ⟨hp',_,hep⟩ := hD p (sub p hp)
      have hd : q^(t p) ∣ sig (p^k) := by rw [hep];exact dvd_mul_right _ _
      rcases le_total (t p) (t r) with hl|hl
      · left
        rw [hx]
        exact common_cost hp' hr pq ho hq h3 oq hk (hmax p hp) hd he hl
      exact Or.inr ⟨common_cost hp' hr pq ho hq h3 oq hk (hmax p hp)
        ((pow_dvd_pow q hl).trans hd) he le_rfl,p,hp,hx⟩
    rw [Finset.prod_insert hn,Finset.prod_insert hn]
    rcases hx with hx|⟨hx,p,hp,heq⟩
    · refine ⟨q^(t r),Or.inr ⟨r,Finset.mem_insert_self _ _,rfl⟩,?_⟩
      apply le_trans (Nat.mul_le_mul_left _ hs)
      apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hx))
      exact le_of_eq (by ring)
    have hh := Nat.le_of_mul_le_mul_left
      (show q^(t r)*q^(t r) ≤ q^(t r)*(g r)^2 by rw [← sq];exact hx)
      (pow_pos hq0 _)
    refine ⟨X,Or.inr ⟨p,sub p hp,heq⟩,?_⟩
    exact (Nat.mul_le_mul hh hs).trans_eq (by ring)

end SmallRows

namespace SmallRows

lemma carry {p x y t : ℕ} (hp : 0 < p) (hd : p^(t+1) ∣ x+p*y) :
    ∃ n, x = p*n ∧ p^t ∣ n+y := by
  obtain ⟨n,hn⟩ : p ∣ x := (Nat.dvd_add_left (dvd_mul_right _ _)).mp
    ((dvd_pow_self p (Nat.succ_ne_zero t)).trans hd)
  rw [pow_succ',hn,← mul_add] at hd
  exact ⟨n,hn,Nat.dvd_of_mul_dvd_mul_left hp hd⟩

lemma digits {p T M k u v : ℕ} (hp : 51 ≤ p) (hM : 0 < M) (ht : T ≤ 4*M)
    (_hk : 0 < k) (h4 : k ≤ 4) (hu : u ≤ 10) (hv : v ≤ 20) (hku : k*v < u*u)
    (hd : p^4 ∣ T*(1+k*p+u*p^2+v*p^3)+M) : p^2 ≤ 512*M := by
  have hp0 : 0 < p := by omega
  have h1 : p^4 ∣ T+M+p*(k*T+p*(u*T+p*(v*T))) := by convert hd using 1;ring
  obtain ⟨x,hx,h2⟩ := carry (t:=3) hp0 h1
  rw [← add_assoc x] at h2
  obtain ⟨y,hy,h3⟩ := carry (t:=2) hp0 h2
  rw [← add_assoc y] at h3
  obtain ⟨z,hz,h4'⟩ := carry (t:=1) hp0 h3
  rw [pow_one] at h4'
  obtain ⟨w,hw⟩ := h4'
  have hxy : p*x ≤ 5*M := by omega
  have hx' : x ≤ M := by linarith only [hxy,Nat.mul_le_mul_right x hp,hM]
  have hy' : p*y ≤ 17*M := by linarith only [hy,hx',Nat.mul_le_mul h4 ht]
  have hy'' : y ≤ M := by linarith only [hy',Nat.mul_le_mul_right y hp,hM]
  have hz' : p*z ≤ 41*M := by linarith only [hz,hy'',Nat.mul_le_mul hu ht]
  have hpair : ∀ A B C D : ℕ, p*A ≤ 512*M → p*B ≤ 512*M →
      A+p*C = B+p*D → p^2 > 512*M → A=B ∧ C=D := by
    intro A B C D ha hb he hlt
    have hl : A < p := lt_of_mul_lt_mul_left (by rw [← sq];exact ha.trans_lt hlt : p*A < p*p) hp0.le
    have hr : B < p := lt_of_mul_lt_mul_left (by rw [← sq];exact hb.trans_lt hlt : p*B < p*p) hp0.le
    have ha' : A = B := by
      simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hr] using
        congrArg (fun n => n % p) he
    exact ⟨ha',Nat.eq_of_mul_eq_mul_left hp0 (by omega)⟩
  by_contra! hlt
  have hxy' := hpair (u*x) (k*y) (k*z) (u*y)
    (by linarith only [Nat.mul_le_mul hu hxy, hM])
    (by linarith only [Nat.mul_le_mul h4 hy', hM])
    (by linarith only [congrArg (fun l => u*l) hy,congrArg (fun l => k*l) hz]) hlt
  have hyz' := hpair (v*y) (u*z) (u*w) (v*z)
    (by linarith only [Nat.mul_le_mul hv hy', hM])
    (by linarith only [Nat.mul_le_mul hu hz', hM])
    (by linarith only [congrArg (fun l => v*l) hz,congrArg (fun l => u*l) hw]) hlt
  have hy0 : 0 < y := by
    by_contra! h
    rw [show y=0 by omega,mul_zero] at hy
    rw [show x=0 by omega,mul_zero] at hx
    omega
  linarith only [Nat.mul_lt_mul_of_pos_right hku hy0,congrArg (fun l => u*l) hxy'.2,
    congrArg (fun l => k*l) hyz'.1]

end SmallRows

namespace SmallRows

lemma cut {p T L M k u v U V : ℕ} (hp : 51 ≤ p) (hM : 0 < M) (_ht : 0 < T)
    (hT : T ∣ L) (hL : L = p^4+p^3+p^2+p+1)
    (hk : 0 < k) (h4 : k ≤ 4) (hu : u ≤ 10) (hv : v ≤ 20) (hku : k*v < u*u)
    (hU : U ≤ 15) (hV : V ≤ 35)
    (h1 : L^k ≡ 1+k*p+u*p^2+v*p^3 [MOD p^4])
    (h2 : L^(k+1) ≡ 1+(k+1)*p+U*p^2+V*p^3 [MOD p^4])
    (hd : p^4 ∣ T*L^k+M) : p^2 ≤ 512*M := by
  let B := 1+(k+1)*p+U*p^2+V*p^3
  have hB : 4*B+L ≤ 4*p^4 := by
    unfold B
    have h2' : p ≤ p^2 := by nlinarith
    have h3' : 5+21*p+61*p^2 ≤ 2*p^3 := by
      linarith only [hp,h2',Nat.mul_le_mul_right (p^2) hp]
    linarith only [h3',hL,Nat.mul_le_mul_right p h4,Nat.mul_le_mul_right (p^2) hU,
      Nat.mul_le_mul_right (p^3) hV,Nat.mul_le_mul_right (p^3) hp,Nat.zero_le (p^3)]
  obtain ⟨r,hr⟩ := hT
  have hd' : p^4 ∣ L^(k+1)+M*r := by
    rw [pow_succ L k,show L^k*L=L^k*(T*r) by rw [← hr],
      show L^k*(T*r)+M*r=(T*L^k+M)*r by ring]
    exact dvd_mul_of_dvd_left hd _
  have hbr : p^4 ∣ B+M*r := Nat.modEq_zero_iff_dvd.mp
    ((h2.symm.add_right _).trans hd'.modEq_zero_nat)
  have hle : p^4 ≤ B+M*r := Nat.le_of_dvd (by unfold B;omega) hbr
  have hr0 : 0 < r := by by_contra! h;rw [show r=0 by omega,mul_zero] at hr;omega
  have ht' : T ≤ 4*M := by
    apply Nat.le_of_mul_le_mul_right _ hr0
    linarith only [hB,hle,hr]
  exact digits hp hM ht' hk h4 hu hv hku
    (Nat.modEq_zero_iff_dvd.mp (((h1.symm.mul_left T).add_right M).trans hd.modEq_zero_nat))

lemma fourth_remainder {p T M L k : ℕ} (_hp : 3 ≤ p) (hM : 5 ≤ M) (ht : 0 < T)
    (hT : T ∣ L) (hL : L = p^4+p^3+p^2+p+1)
    (hk : 2 ≤ k) (h4 : k ≤ 4) (hd : p^4 ∣ T*L^k+M) : p^2 ≤ 512*M := by
  by_cases hs : p ≤ 50
  · linarith only [Nat.pow_le_pow_left hs 2,hM]
  have h51 : 51 ≤ p := by omega
  interval_cases k
  · refine cut (u:=3) (v:=4) (U:=6) (V:=10) h51 (by omega) ht hT hL (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_ hd
    · rw [Nat.modEq_iff_dvd,hL]
      refine ⟨-(5+4*(p:ℤ)^1+3*(p:ℤ)^2+2*(p:ℤ)^3+1*(p:ℤ)^4),?_⟩
      push_cast
      ring
    · rw [Nat.modEq_iff_dvd,hL]
      refine ⟨-(15+18*(p:ℤ)^1+19*(p:ℤ)^2+18*(p:ℤ)^3+15*(p:ℤ)^4+10*(p:ℤ)^5+6*(p:ℤ)^6+3*(p:ℤ)^7+1*(p:ℤ)^8),?_⟩
      push_cast
      ring
  · refine cut (u:=6) (v:=10) (U:=10) (V:=20) h51 (by omega) ht hT hL (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_ hd
    · rw [Nat.modEq_iff_dvd,hL]
      refine ⟨-(15+18*(p:ℤ)^1+19*(p:ℤ)^2+18*(p:ℤ)^3+15*(p:ℤ)^4+10*(p:ℤ)^5+6*(p:ℤ)^6+3*(p:ℤ)^7+1*(p:ℤ)^8),?_⟩
      push_cast
      ring
    · rw [Nat.modEq_iff_dvd,hL]
      refine ⟨-(35+52*(p:ℤ)^1+68*(p:ℤ)^2+80*(p:ℤ)^3+85*(p:ℤ)^4+80*(p:ℤ)^5+68*(p:ℤ)^6+52*(p:ℤ)^7+35*(p:ℤ)^8+20*(p:ℤ)^9+10*(p:ℤ)^10+4*(p:ℤ)^11+1*(p:ℤ)^12),?_⟩
      push_cast
      ring
  · refine cut (u:=10) (v:=20) (U:=15) (V:=35) h51 (by omega) ht hT hL (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_ hd
    · rw [Nat.modEq_iff_dvd,hL]
      refine ⟨-(35+52*(p:ℤ)^1+68*(p:ℤ)^2+80*(p:ℤ)^3+85*(p:ℤ)^4+80*(p:ℤ)^5+68*(p:ℤ)^6+52*(p:ℤ)^7+35*(p:ℤ)^8+20*(p:ℤ)^9+10*(p:ℤ)^10+4*(p:ℤ)^11+1*(p:ℤ)^12),?_⟩
      push_cast
      ring
    · rw [Nat.modEq_iff_dvd,hL]
      refine ⟨-(70+121*(p:ℤ)^1+185*(p:ℤ)^2+255*(p:ℤ)^3+320*(p:ℤ)^4+365*(p:ℤ)^5+381*(p:ℤ)^6+365*(p:ℤ)^7+320*(p:ℤ)^8+255*(p:ℤ)^9+185*(p:ℤ)^10+121*(p:ℤ)^11+70*(p:ℤ)^12+35*(p:ℤ)^13+15*(p:ℤ)^14+5*(p:ℤ)^15+1*(p:ℤ)^16),?_⟩
      push_cast
      ring

end SmallRows

namespace SmallRows

lemma first_digit {p T M k D : ℕ} (hp : 3 ≤ p) (ht : T < D)
    (hk : 0 < k) (hn : ¬ M ∣ T) (hd : T+M ≡ k*p*M [MOD D]) : D ≤ k*p*M := by
  by_contra! hl
  have hlt : T+M < k*p*M+D := by
    have h : M ≤ k*p*M := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  rcases le_total (T+M) (k*p*M) with h|h
  · have he : T+M=k*p*M := by
      simpa only [Nat.ModEq,Nat.mod_eq_of_lt (h.trans_lt hl),Nat.mod_eq_of_lt hl] using hd
    exact hn ((Nat.dvd_add_left (dvd_refl M)).mp (he.symm ▸ dvd_mul_left M (k*p)))
  obtain ⟨n,he⟩ := (Nat.modEq_iff_exists_eq_add h).mp hd.symm
  have hz : n = 0 := by
    by_contra! hz
    have := Nat.le_mul_of_pos_right D (Nat.pos_of_ne_zero hz)
    omega
  rw [hz,mul_zero,add_zero] at he
  exact hn ((Nat.dvd_add_left (dvd_refl M)).mp (he.symm ▸ dvd_mul_left M (k*p)))

lemma short_digit {p T M k L : ℕ} (hp : 3 ≤ p) (ht : T < p^2)
    (hk : 0 < k) (hk' : k ≤ 4) (hn : ¬ M ∣ T)
    (hL : L = p^2+p+1) (hd : p^2 ∣ T*L^k+M) : p ≤ 4*M := by
  have h : T+M ≡ k*p*M [MOD p^2] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have h1 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [hL] at h1
    push_cast at h1 ⊢
    have h0 : (p:ZMod (p^2))^2=0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
    have he : ∀ n : ℕ, ((p:ZMod (p^2))^2+p+1)^n = 1+n*p := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ _ n,ih]
        push_cast
        linear_combination (1+(n:ZMod (p^2))+(n:ZMod (p^2))*p)*h0
    rw [he] at h1
    linear_combination (1-(k:ZMod (p^2))*p)*h1+T*(k:ZMod (p^2))^2*h0
  have h2 := first_digit hp ht hk hn h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p by omega)
  linarith only [h2,Nat.mul_le_mul_right (p*M) hk']

lemma long_digit {p T M L : ℕ} (hp : 3 ≤ p) (ht : T < p^4)
    (hn : ¬ M ∣ T) (hL : L = p^4+p^3+p^2+p+1)
    (hd : p^4 ∣ T*L^1+M) : p^2 ≤ 512*M := by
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
  exact (Nat.pow_le_pow_right (show 0 < p by omega) (by decide : 2 ≤ 3)).trans
    (h3.trans (by omega))

end SmallRows

namespace SmallRows

lemma large {p n X g W j i w : ℕ} (pq : q.Prime) (hq : 7 ≤ q) (hq3 : 3 ∣ q-1)
    (oq : Odd q) (pp : p.Prime) (hp : 3 ≤ p) (hn : n=2 ∨ n=4)
    (hX : X=q^i) (hW : W=q^w) (hxw : X ≤ W) (hbig : W < X^5)
    (hL : sig (p^n) = X*g) (hj : 5 ≤ j) (hjq : ¬ q ∣ j) (hd : p^n ∣ W+j) :
    X ≤ q^(if n=2 then 3 else 4)*j^2*g^7 ∧
      (W < X^4 → X ≤ q^(if n=2 then 3 else 4)*j^2*g^5) := by
  have hp0 := pp.pos
  have hq0 := pq.pos
  have hx : 0 < X := hX.symm ▸ pow_pos hq0 _
  have hg : 0 < g := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hL;exact (sig_pos (pow_pos hp0 _)).ne' hL)
  have hw := hx.trans_le hxw
  have hk : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ X^k ≤ W ∧ W < X^(k+1) := by
    rcases lt_or_ge W (X^2) with h|h
    · exact ⟨1,by decide,by decide,by simpa using hxw,h⟩
    rcases lt_or_ge W (X^3) with h'|h'
    · exact ⟨2,by decide,by decide,h,h'⟩
    rcases lt_or_ge W (X^4) with h''|h''
    · exact ⟨3,by decide,by decide,h',h''⟩
    exact ⟨4,by decide,by decide,h'',hbig⟩
  obtain ⟨k,hk,h4,hkw,hwk⟩ := hk
  have hil : i*k ≤ w := (Nat.pow_le_pow_iff_right pq.one_lt).mp
    (by rw [pow_mul,← hX,← hW];exact hkw)
  have hir : w < i*(k+1) := (Nat.pow_lt_pow_iff_right pq.one_lt).mp
    (by rw [pow_mul,← hX,← hW];exact hwk)
  rw [mul_add,mul_one] at hir
  let T := q^(w-i*k)
  let M := j*g^k
  let L := sig (p^n)
  have hX' : q*T ≤ X := by
    rw [hX]
    unfold T
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hq0 (by omega)
  have ht : 0 < T := pow_pos hq0 _
  have hT : T ∣ X := by rw [hX];exact pow_dvd_pow q (by omega)
  have hL' : L=X*g := hL
  have htL := hT.trans (show X ∣ L by rw [hL'];exact dvd_mul_right _ _)
  have htW : T*X^k=W := by
    unfold T
    rw [hX,hW,← pow_mul,← pow_add,Nat.sub_add_cancel hil]
  have hu : L ≤ 2*p^n := by
    apply Nat.le_of_mul_le_mul_left _ hp0
    exact (sig_pp_bounds pp hp (by omega : 0 < n)).2.trans (by
      linarith only [Nat.mul_le_mul_right (p^n) (show p+2 ≤ 2*p by omega)])
  have htp : T < p^n := by
    linarith only [hu,hL',Nat.le_mul_of_pos_right X hg,hX',Nat.mul_le_mul_right T hq,ht]
  have hm : 5 ≤ M := hj.trans (Nat.le_mul_of_pos_right _ (pow_pos hg _))
  have hnd : ¬ M ∣ T := by
    intro h
    have hjt := (dvd_mul_right j (g^k)).trans h
    have cp := (pq.coprime_iff_not_dvd.mpr hjq).symm.pow_right (w-i*k)
    have := Nat.eq_one_of_dvd_one (cp.dvd_of_dvd_mul_left (by rw [mul_one];exact hjt))
    omega
  have hdm : p^n ∣ T*L^k+M := by
    rw [hL',mul_pow,← mul_assoc,htW]
    unfold M
    rw [← add_mul]
    exact dvd_mul_of_dvd_left hd _
  have hcost : L ≤ q^(if n=2 then 3 else 4)*M^2 := by
    rcases hn with rfl|rfl
    · have hs : L = p^2+p+1 := by
        unfold L;rw [sig_pp pp];simp [Finset.sum_range_succ];ring
      have hh := short_digit hp htp hk h4 hnd hs hdm
      simp only [ite_true]
      linarith only [hu,Nat.pow_le_pow_left hh 2,Nat.mul_le_mul_right (M^2)
        ((show 32 ≤ 7^3 by decide).trans (Nat.pow_le_pow_left hq 3))]
    · have hs : L = p^4+p^3+p^2+p+1 := by
        unfold L;rw [sig_pp pp];simp [Finset.sum_range_succ];ring
      have h31 : 31 ≤ q := by
        have hqL : q ∣ sig (p^4) :=
          (show q ∣ X by rw [hX];exact dvd_pow_self _ (by omega)).trans
            (by rw [hL];exact dvd_mul_right _ _)
        have h5 := (prime_index pp pq (by decide) hqL).resolve_left (by omega)
        obtain ⟨t,ht'⟩ := oq
        omega
      have hh : p^2 ≤ 512*M := by
        rcases eq_or_lt_of_le hk with rfl|hk'
        · exact long_digit hp htp hnd hs hdm
        exact fourth_remainder hp hm ht htL hs hk' h4 hdm
      simp only [show (4:ℕ) ≠ 2 by decide, ite_false]
      linarith only [hu,Nat.pow_le_pow_left hh 2,Nat.mul_le_mul_right (M^2)
        ((show 2*512^2 ≤ 31^4 by decide).trans (Nat.pow_le_pow_left h31 4))]
  have hout : ∀ z : ℕ, k*2 ≤ z+1 → X ≤ q^(if n=2 then 3 else 4)*j^2*g^z := by
    intro z hz
    apply Nat.le_of_mul_le_mul_right _ hg
    rw [← hL',mul_assoc,← pow_succ]
    unfold M at hcost
    rw [mul_pow,← pow_mul,← mul_assoc] at hcost
    exact hcost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hg hz))
  refine ⟨hout 7 (by omega),fun h => hout 5 ?_⟩
  by_contra! hn'
  rw [show k=4 by omega] at hkw
  exact h.not_ge hkw

end SmallRows

namespace SmallRows

def RowBound (q j W X g h : ℕ) : Prop :=
  W < X^5 → X ≤ q^h*j^2*g^7 ∧ (W < X^4 → X ≤ q^h*j^2*g^5)

lemma one_small {W X Y j G g z : ℕ}
    (hq : 7 ≤ q) (hw : 0 < W) (hj : 5 ≤ j) (_hg : 0 < G) (hgg : g ≤ G)
    (hz : z ≤ 4) (h : W ≤ q*X^2*Y^2*G^2)
    (hx : X^5 ≤ W) (hy : RowBound q j W Y g z) : W ≤ q^15*j^8*G^20 := by
  have hq0 : 0 < q := by omega
  have hj0 : 0 < j := by omega
  by_cases h4 : Y^4 ≤ W
  · have hl : W ≤ q^10*G^20 := by
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hw 9)
      calc
        W*W^9 = W^10 := by ring
        _ ≤ (q*X^2*Y^2*G^2)^10 := Nat.pow_le_pow_left h _
        _ = q^10*G^20*((X^5)^4*(Y^4)^5) := by ring
        _ ≤ q^10*G^20*(W^4*W^5) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul (Nat.pow_le_pow_left hx _) (Nat.pow_le_pow_left h4 _))
        _ = _ := by ring
    exact hl.trans (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right hq0
      (by decide : 10 ≤ 15)).trans (Nat.le_mul_of_pos_right _ (pow_pos hj0 8))))
  have h5 : W < Y^5 := (lt_of_not_ge h4).trans_le (Nat.pow_le_pow_right
    (by by_contra! hz';rw [show Y=0 by omega] at h4;simp at h4) (by decide))
  have hy' := (hy h5).2 (lt_of_not_ge h4)
  have hy'' := hy'.trans (Nat.mul_le_mul
    (Nat.mul_le_mul_right (j^2) (Nat.pow_le_pow_right hq0 hz)) (Nat.pow_le_pow_left hgg 5))
  have hu : W ≤ q^9*X^2*j^4*G^12 := by
    exact h.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left hy'' 2))).trans_eq (by ring))
  have hl : W^3 ≤ (q^15*j^8*G^20)^3 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hw 2)
    calc
      W^3*W^2 = W^5 := by ring
      _ ≤ (q^9*X^2*j^4*G^12)^5 := Nat.pow_le_pow_left hu _
      _ = q^45*j^20*G^60*(X^5)^2 := by ring
      _ ≤ q^45*j^24*G^60*W^2 := Nat.mul_le_mul (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hj0 (by decide)))) (Nat.pow_le_pow_left hx _)
      _ = _ := by ring
  by_contra! hh
  exact hl.not_gt (Nat.pow_lt_pow_left hh (by decide))

lemma both {W X Y j G g f : ℕ} (hq : 7 ≤ q) (hw : 0 < W) (hj : 5 ≤ j)
    (hg : 0 < g) (hf : 0 < f) (hG : G=g*f) (h : W ≤ q*X^2*Y^2*G^2)
    (hX : RowBound q j W X g 3) (hY : RowBound q j W Y f 4) : W ≤ q^15*j^8*G^20 := by
  have hgG : g ≤ G := hG.symm ▸ Nat.le_mul_of_pos_right _ hf
  have hfG : f ≤ G := hG.symm ▸ Nat.le_mul_of_pos_left _ hg
  have hG0 := hg.trans_le hgG
  rcases le_or_gt (X^5) W with h1|h1
  · exact one_small hq hw hj hG0 hfG le_rfl h h1 hY
  rcases le_or_gt (Y^5) W with h2|h2
  · exact one_small hq hw hj hG0 hgG (by decide : 3 ≤ 4)
      (by rw [mul_right_comm q];exact h : W ≤ q*Y^2*X^2*G^2) h2 hX
  calc
    W ≤ q*X^2*Y^2*G^2 := h
    _ ≤ q*(q^3*j^2*g^7)^2*(q^4*j^2*f^7)^2*G^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hX h1).1 _))
        (Nat.pow_le_pow_left (hY h2).1 _))
    _ = q^15*j^8*G^16 := by rw [hG];ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hG0 (by decide))

end SmallRows

open SmallRows in
lemma Data.cofactor_budget (d : Data a b c q e s) (hq : 7 ≤ q) (h3 : 3 ∣ q-1)
    {j G : ℕ} (hj : 5 ≤ j) (hjq : ¬q ∣ j) (hG : sig s = tailQ q s*G)
    (hd : s ∣ G*(weight q s+j)) : weight q s ≤ q^15*j^8*G^20 := by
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
  by_contra! bad
  have cost : ∀ (I : Finset ℕ) (k : ℕ), I ⊆ D → (k=2 ∨ k=4) →
      (∀ p ∈ I, s.factorization p = k) →
      ∃ X : ℕ, (∏ p ∈ I, q^(t p)) ≤ X^2*(∏ p ∈ I, g p)^2 ∧
        RowBound q j (weight q s) X (∏ p ∈ I, g p) (if k=2 then 3 else 4) := by
    intro I k hI hk he
    obtain ⟨X,hX,hb⟩ := row_product d.pq d.oq hq h3 hk t g I (by
      intro p hp
      refine ⟨Nat.prime_of_mem_primeFactors (hI hp),
        d.odd_s.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hI hp)),?_⟩
      rw [← he p hp]
      exact hg p)
    refine ⟨X,hb,?_⟩
    intro hbig
    rcases hX with rfl|⟨p,hp,hX⟩
    · rw [one_pow] at hbig;omega
    have hpd := hI hp
    have pp := Nat.prime_of_mem_primeFactors hpd
    have hp3 : 3 ≤ p := by
      have := pp.two_le
      obtain ⟨i,hi⟩ := d.odd_s.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpd)
      omega
    have hL : sig (p^k) = X*g p := by rw [← he p hp,hX];exact hg p
    have hgp' : 1 ≤ g p := hg0 p hpd
    have hX' : X ≤ weight q s := by
      unfold weight
      apply le_trans _ (Nat.le_mul_of_pos_left _ d.pq.pos)
      rw [hX,ht]
      exact Finset.single_le_prod (f:=fun p => q^(t p)) (fun _ _ => pow_pos d.pq.pos _) hpd
    have hpn : ¬p ∣ G := by
      intro hpG
      have hpg := Nat.le_of_dvd hG0 hpG
      have hu : sig (p^k) ≤ 2*p^k := by
        apply Nat.le_of_mul_le_mul_left _ pp.pos
        exact (sig_pp_bounds pp hp3 (by omega : 0 < k)).2.trans (by
          linarith only [Nat.mul_le_mul_right (p^k) (show p+2 ≤ 2*p by omega)])
      have hX2 : X ≤ 2*G^4 := by
        apply le_trans (Nat.le_mul_of_pos_right X hgp')
        rw [← hL]
        exact hu.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hpg k).trans
          (Nat.pow_le_pow_right hG0 (by omega))))
      apply bad.not_ge
      apply le_trans hbig.le
      apply le_trans (Nat.pow_le_pow_left hX2 5)
      rw [mul_pow,← pow_mul]
      exact Nat.mul_le_mul_right _ (((show 2^5 ≤ 7^15 by decide).trans
        (Nat.pow_le_pow_left hq _)).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)))
    have hpw : p^k ∣ weight q s+j := by
      apply ((pp.coprime_iff_not_dvd.mpr hpn).pow_left k).dvd_of_dvd_mul_left
      rw [← he p hp]
      exact (Nat.ordProj_dvd s p).trans hd
    obtain ⟨h1,h2⟩ := large d.pq hq h3 d.oq pp hp3 hk hX hwq hX' hbig hL hj hjq hpw
    have hgg : g p ≤ ∏ p ∈ I, g p := Finset.single_le_prod (f:=g)
      (fun p hp => hg0 p (hI hp)) hp
    exact ⟨h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgg _)),
      fun h => (h2 h).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgg _))⟩
  let F := fun p : ℕ => s.factorization p=2
  let I := D.filter F
  let J := D.filter (fun p => ¬ F p)
  have hi : I ⊆ D := Finset.filter_subset _ _
  have hJ : J ⊆ D := Finset.filter_subset _ _
  obtain ⟨X,hX,hxc⟩ := cost I 2 hi (.inl rfl) (fun p hp => (Finset.mem_filter.mp hp).2)
  obtain ⟨Y,hY,hyc⟩ := cost J 4 hJ (.inr rfl)
    (fun p hp => (d.tail_even (hJ hp)).resolve_left (Finset.mem_filter.mp hp).2)
  have hG' : G = (∏ p ∈ I, g p)*(∏ p ∈ J, g p) := hgp.trans
    (Finset.prod_filter_mul_prod_filter_not D F g).symm
  have h : weight q s ≤ q*X^2*Y^2*G^2 := by
    unfold weight
    rw [ht,← Finset.prod_filter_mul_prod_filter_not D F,hG']
    exact (Nat.mul_le_mul_left q (Nat.mul_le_mul hX hY)).trans_eq (by ring)
  exact bad.not_ge (both hq hw hj (Finset.prod_pos (fun p hp => hg0 p (hi hp)))
    (Finset.prod_pos (fun p hp => hg0 p (hJ hp))) hG' h hxc hyc)

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace RowRemainder

private lemma expand (p n : ℕ) :
    ∃ D : ℕ, (p^4+p^3+p^2+p+1)^n=1+n*p+p^2*D := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨D,hd⟩ := ih
    refine ⟨D*(p^4+p^3+p^2+p+1)+(1+n*p)*(p^2+p+1)+n,?_⟩
    rw [pow_succ,hd]
    ring

private lemma reduce {p K M n : ℕ}
    (hd : p^2 ∣ K*(p^4+p^3+p^2+p+1)^n+M) : p^2 ∣ K*(1+n*p)+M := by
  obtain ⟨D,he⟩ := expand p n
  rw [he,show K*(1+n*p+p^2*D)+M=K*(1+n*p)+M+p^2*(K*D) by ring] at hd
  exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp hd

private lemma first {p K k M L : ℕ}
    (hd : p^2 ∣ K*(1+k*p)+M) (hs : M*k < p) (hp : 0 < p)
    (hl : L ∣ M) (hk : ¬ L ∣ K) :
    ∃ A : ℕ, 0 < A ∧ K+M=p^2*A+M*k*p := by
  have he : K+M+(K*(1+k*p)+M)*(k*p)=
      M*k*p+(K*(1+k*p)+M+p^2*(K*k^2)) := by ring
  have h1 : (K+M+(K*(1+k*p)+M)*(k*p)) % (p^2) =
      (M*k*p+(K*(1+k*p)+M+p^2*(K*k^2))) % (p^2) :=
    congrArg (fun y : ℕ => y % (p^2)) he
  rw [Nat.add_mod (K+M),Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd (k*p)),
    show ∀ n : ℕ, n + 0 = n from fun _ => rfl,Nat.mod_mod,Nat.add_mod (M*k*p),
    Nat.mod_eq_zero_of_dvd (dvd_add hd (dvd_mul_right _ _)),show ∀ n : ℕ, n + 0 = n from fun _ => rfl,Nat.mod_mod] at h1
  rw [Nat.mod_eq_of_lt (show M*k*p < p^2 by rw [sq p];exact Nat.mul_lt_mul_of_pos_right hs hp)] at h1
  have h := Nat.mod_add_div (K+M) (p^2)
  rw [h1,add_comm] at h
  refine ⟨(K+M)/(p^2),?_,h.symm⟩
  by_contra! hz
  rw [le_antisymm hz (Nat.zero_le _),mul_zero,zero_add] at h
  apply hk
  apply (Nat.dvd_add_left hl).mp
  rw [← h]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hl _) _

set_option maxHeartbeats 1200000 in
private lemma product_bound {p K A B k M U : ℕ}
    (hk : 1 ≤ k) (hp : 8*k ≤ p)
    (hK : K+M=p^2*A+M*k*p) (hB : U+1+(k+1)*p=p^2*B)
    (he : K*U=M*(p^4+p^3+p^2+p+1)) : A*B ≤ 4*M := by
  have hp0 : 0 < p := by omega
  have hk0 : 0 < k := hk
  have h1 : p^2*A ≤ K := by
    have h := Nat.le_mul_of_pos_right M (show 0 < k*p by positivity)
    rw [← mul_assoc] at h
    omega
  have h2 : p^2*B ≤ 2*U := by
    have h : p^2 ≤ p^2*B := Nat.le_mul_of_pos_right _ (by
      by_contra! hh
      rw [show B=0 by omega,mul_zero] at hB
      omega)
    have hs : 2*(1+(k+1)*p) ≤ p^2 := by
      linarith only [Nat.mul_le_mul_right p hp,Nat.mul_le_mul_right p hk,
        show 1 ≤ p by omega]
    omega
  have h3 : p^4+p^3+p^2+p+1 ≤ 2*p^4 := by
    have h : 2 ≤ p := by omega
    linarith only [h,Nat.mul_le_mul_right p h,Nat.mul_le_mul_right (p^2) h,
      Nat.mul_le_mul_right (p^3) h]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p^4 by positivity)
  linarith only [Nat.mul_le_mul h1 h2,he,Nat.mul_le_mul_left M h3]

set_option maxHeartbeats 2000000 in
private lemma residue {p K A B k M U : ℕ} (hp : 1 ≤ k*p)
    (hK : K+M=p^2*A+M*k*p) (hB : U+1+(k+1)*p=p^2*B)
    (he : K*U=M*(p^4+p^3+p^2+p+1)) :
    (A:ZMod (k*p-1))*B =
      (A:ZMod (k*p-1))*(2*(k:ZMod (k*p-1))^2+k)+
        (M:ZMod (k*p-1))*((k:ZMod (k*p-1))^4+(k:ZMod (k*p-1))^3+(k:ZMod (k*p-1))^2+k+1) := by
  let t := k*p-1
  have hkp : (k:ZMod t)*p=1 := by
    have h := (ZMod.natCast_eq_zero_iff (k*p-1) t).mpr (dvd_refl _)
    rw [Nat.cast_sub hp,Nat.cast_mul,Nat.cast_one] at h
    exact sub_eq_zero.mp h
  have hK' := congrArg (fun y : ℕ => (y : ZMod t)) hK
  have hB' := congrArg (fun y : ℕ => (y : ZMod t)) hB
  have he' := congrArg (fun y : ℕ => (y : ZMod t)) he
  push_cast at hK' hB' he'
  have hv : (k:ZMod t)^2*K=A := by
    calc
      _ = (k:ZMod t)^2*((K:ZMod t)+M)-(k:ZMod t)^2*M := by ring
      _ = ((k:ZMod t)*p)^2*A+(k:ZMod t)^2*M*((k:ZMod t)*p-1) := by rw [hK'];ring
      _ = A := by rw [hkp];ring
  have hw : (k:ZMod t)^2*U+(2*(k:ZMod t)^2+k)=B := by
    calc
      _ = (k:ZMod t)^2*((U:ZMod t)+1)+(k:ZMod t)*((k:ZMod t)+1)*((k:ZMod t)*p) := by rw [hkp];ring
      _ = (k:ZMod t)^2*((U:ZMod t)+1+((k:ZMod t)+1)*p) := by ring
      _ = ((k:ZMod t)*p)^2*B := by rw [hB'];ring
      _ = B := by rw [hkp];ring
  have hs : (k:ZMod t)^4*((p:ZMod t)^4+(p:ZMod t)^3+(p:ZMod t)^2+p+1)=
      (k:ZMod t)^4+(k:ZMod t)^3+(k:ZMod t)^2+k+1 := by
    calc
      _ = ((k:ZMod t)*p)^4+k*((k:ZMod t)*p)^3+(k:ZMod t)^2*((k:ZMod t)*p)^2+
          (k:ZMod t)^3*((k:ZMod t)*p)+(k:ZMod t)^4 := by ring
      _ = _ := by rw [hkp];ring
  calc
    _ = (A:ZMod t)*(2*(k:ZMod t)^2+k)+A*((k:ZMod t)^2*U) := by rw [← hw];ring
    _ = (A:ZMod t)*(2*(k:ZMod t)^2+k)+(k:ZMod t)^4*((K:ZMod t)*U) := by rw [← hv];ring
    _ = _ := by rw [he',mul_left_comm ((k:ZMod t)^4),hs]

set_option maxHeartbeats 1200000 in
private lemma close {p K A B k M U : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ M) (hp : 8*k ≤ p) (hb : 0 < B)
    (hK : K+M=p^2*A+M*k*p) (hB : U+1+(k+1)*p=p^2*B)
    (he : K*U=M*(p^4+p^3+p^2+p+1)) : p ≤ 64*k^3*M := by
  have hp0 : 0 < p := by omega
  have hpk : 1 ≤ k*p := Nat.mul_pos hk hp0
  have hab := product_bound hk hp hK hB he
  have ha := (Nat.le_mul_of_pos_right A hb).trans hab
  have h2 := Nat.pow_le_pow_right (show 0 < k from hk) (show 1 ≤ 2 by decide)
  have h3 := Nat.pow_le_pow_right (show 0 < k from hk) (show 2 ≤ 3 by decide)
  have h4 := Nat.pow_le_pow_right (show 0 < k from hk) (show 3 ≤ 4 by decide)
  rw [pow_one] at h2
  let N := A*(2*k^2+k)+M*(k^4+k^3+k^2+k+1)
  have hu : A*B < N := by
    unfold N
    have h5 : 5 ≤ k^4+k^3+k^2+k+1 := by omega
    linarith only [hm,hab,Nat.mul_le_mul_left M h5,Nat.zero_le (A*(2*k^2+k))]
  have hd : k*p-1 ∣ N-A*B := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hu.le]
    unfold N
    push_cast
    exact sub_eq_zero.mpr (residue hpk hK hB he).symm
  have hlo := Nat.le_of_dvd (Nat.sub_pos_of_lt hu) hd
  have hn : N ≤ 17*k^4*M := by
    have h5 : k^4+k^3+k^2+k+1 ≤ 5*k^4 := by omega
    have h6 : 2*k^2+k ≤ 3*k^4 := by omega
    unfold N
    linarith only [Nat.mul_le_mul ha h6,Nat.mul_le_mul_left M h5]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k from hk)
  have h7 : 1 ≤ k^4*M := Nat.mul_pos (pow_pos hk _) hm
  rw [mul_assoc 17] at hn
  rw [show k*(64*k^3*M)=64*(k^4*M) by ring]
  omega

end RowRemainder

set_option maxHeartbeats 2000000 in
lemma row_remainder {q p F m I L k : ℕ}
    (hp : 2 ≤ p) (hk : 1 ≤ k) (hl : 1 < L) (hm : 0 < m)
    (hf : F*m=p^4+p^3+p^2+p+1)
    (hq : q.Prime) (hlq : ¬ q ∣ L) (hF : ∃ j : ℕ, F=q^j)
    (hI : ∃ i : ℕ, I=q^i) (hlo : F^k ≤ I) (hhi : I ≤ F^(k+1))
    (hd : p^2 ∣ I+L) : p ≤ 64*k^3*m^k*L := by
  obtain ⟨j,rfl⟩ := hF
  obtain ⟨i,rfl⟩ := hI
  let M := m^k*L
  have hm0 : 1 ≤ M := Nat.mul_pos (pow_pos hm _) (by omega)
  suffices p ≤ 64*k^3*M by simpa only [M,mul_assoc] using this
  by_contra! h
  have hlim : k*M ≤ k^3*M := Nat.mul_le_mul_right _ (by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < k from hk) (show 1 ≤ 3 by decide))
  have hp1 : 8*k ≤ p := by
    rw [mul_assoc 64] at h
    have := Nat.le_mul_of_pos_right k (show 0 < M from hm0)
    omega
  have hs : M*k < p := by rw [mul_comm];rw [mul_assoc 64] at h;omega
  let K := q^(i-j*k)
  let E := q^(j*(k+1)-i)
  rw [← pow_mul] at hlo hhi
  have lo := (Nat.pow_le_pow_iff_right hq.one_lt).mp hlo
  have hi := (Nat.pow_le_pow_iff_right hq.one_lt).mp hhi
  have hK : K*(q^j)^k=q^i := by
    unfold K
    rw [← pow_mul,← pow_add,Nat.sub_add_cancel lo]
  have hE : q^i*E=(q^j)^(k+1) := by
    unfold E
    rw [← pow_mul,← pow_add,Nat.add_sub_of_le hi]
  have hKE : K*E=q^j := by
    unfold K E
    rw [← pow_add,show i-j*k+(j*(k+1)-i)=j by rw [mul_add,mul_one] at hi ⊢;omega]
  have hM : L ∣ M := dvd_mul_left _ _
  have hLK : ¬ L ∣ K := by
    intro h
    have hc := (hq.coprime_iff_not_dvd.mpr hlq).symm.pow_right (i-j*k)
    exact hl.not_ge (Nat.le_of_dvd (by decide : 0 < 1)
      (hc.dvd_of_dvd_mul_left (by simpa only [mul_one] using h)))
  have h1 : p^2 ∣ K*(p^4+p^3+p^2+p+1)^k+M := by
    unfold M
    rw [← hf,mul_pow,← mul_assoc,hK,mul_comm (m^k),← add_mul]
    exact dvd_mul_of_dvd_left hd _
  have h2 : p^2 ∣ 1*(p^4+p^3+p^2+p+1)^(k+1)+m*M*E := by
    have he : 1*(p^4+p^3+p^2+p+1)^(k+1)+m*M*E=(q^i+L)*E*m^(k+1) := by
      unfold M
      rw [one_mul,← hf,mul_pow,← hE,pow_succ m,add_mul (q^i),add_mul]
      ring
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  obtain ⟨A,_,ha⟩ := RowRemainder.first (RowRemainder.reduce h1) hs (by omega) hM hLK
  have hB : p^2 ∣ m*M*E+1+(k+1)*p := by
    simpa only [one_mul,add_assoc,add_comm,add_left_comm] using RowRemainder.reduce h2
  obtain ⟨B,hb⟩ := hB
  have hb0 : 0 < B := by
    by_contra! hh
    rw [show B=0 by omega,mul_zero] at hb
    omega
  have he : K*(m*M*E)=M*(p^4+p^3+p^2+p+1) := by rw [← hf,← hKE];ring
  exact h.not_ge (RowRemainder.close hk hm0 hp1 hb0 ha hb he)

end RedBOneOutsideHighValuationAux
