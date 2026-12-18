import Conjectures.OddPerfect.RedBOneOutsideHighValuation.BCPoly1

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace AtBC

set_option maxHeartbeats 3500000 in
lemma bc_01_13 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^3) ((q^α)))) ≤ 2^9*(max (b^2*L^2) (max (a*T^2) (a^2*T*L))) := by
  let e := min (i) (min (β*3) (α))
  have hqe : q^e = min ((q^i)) (min ((q^β)^3) ((q^α))) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=24*L^2+24*b*L^2+24*b^2*L^2+72*a*L^2+50*a*T*L+15*a*T^2+64*a*b*L^2+99*a^2*L^2+42*a^2*T*L)
    (Q:=0) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 0 1 i e
        (-12*(T:ℤ)+8*(T:ℤ)*(a:ℤ)-35*((q:ℤ)^i)-27*((q:ℤ)^i)*(a:ℤ)-60*W*(T:ℤ)*(a:ℤ)-24*W*((q:ℤ)^i)+16*W*((q:ℤ)^i)*(a:ℤ)-90*W^2*(T:ℤ)-90*W^2*(T:ℤ)*(a:ℤ)+24*W^2*((q:ℤ)^i)+144*W^3*(T:ℤ)+64*W^3*(T:ℤ)*(a:ℤ)-48*W^4*(T:ℤ)+82*S*(T:ℤ)-64*S*(T:ℤ)*(a:ℤ)+59*S*((q:ℤ)^i)+144*S*W*(T:ℤ)+204*S*W*(T:ℤ)*(a:ℤ)-102*S*W^2*(T:ℤ)-118*S^2*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 3 0 i e
        (32*(T:ℤ)^2-100*(T:ℤ)^2*(a:ℤ)+125*W*(T:ℤ)^2+213*W*(T:ℤ)^2*(a:ℤ)-120*W^2*(T:ℤ)^2-80*W^2*(T:ℤ)^2*(a:ℤ)+24*W^3*(T:ℤ)^2-368*S*(T:ℤ)^2-236*S*(T:ℤ)^2*(a:ℤ)+139*S*W*(T:ℤ)^2) (by unfold e;omega)) (Interpolation.combine hs hw 1 0 0 i e
        (-47*(T:ℤ)^2-52*(T:ℤ)^2*(a:ℤ)+236*W*(T:ℤ)^2+100*W*(T:ℤ)^2*(a:ℤ)-50*W^2*(T:ℤ)^2+272*W^2*(T:ℤ)^2*(a:ℤ)+12*S*(T:ℤ)^2+91*S*(T:ℤ)^2*(a:ℤ)-356*S*W*(T:ℤ)^2-220*S*W*(T:ℤ)^2*(a:ℤ)+314*S*W^2*(T:ℤ)^2+59*S^2*(T:ℤ)^2) (by unfold e;omega))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (24*(L:ℤ)^2)) (dvd_mul_right ((a:ℤ)^1) (72*(L:ℤ)^2+50*(T:ℤ)*(L:ℤ)+15*(T:ℤ)^2+64*(b:ℤ)*(L:ℤ)^2+99*(a:ℤ)*(L:ℤ)^2+42*(a:ℤ)*(T:ℤ)*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      24*L^2+24*b*L^2+24*b^2*L^2+72*a*L^2+50*a*T*L+15*a*T^2+64*a*b*L^2+99*a^2*L^2+42*a^2*T*L ≠
      0 by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^2*L^2) (max (a*T^2) (a^2*T*L))
    change (24*L^2+24*b*L^2+24*b^2*L^2+72*a*L^2+50*a*T*L+15*a*T^2+64*a*b*L^2+99*a^2*L^2+42*a^2*T*L)+(0) ≤ _*M
    have r0 : b^2*L^2 ≤ M := (le_max_left _ _)
    have r1 : a*T^2 ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a^2*T*L ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 2 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 2 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : a*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 2 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : a*T*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 1 1 0 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r7 : a*b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 2 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : a^2*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 2 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_16 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^5) (min ((q^α)*(q^β)^2) ((q^α)^2)))) ≤ 2^11*(max (b^2*T*L) (max (b^3*L^2) (a*b*T^2))) := by
  let e := min (i) (min (β*5) (min (α+β*2) (α*2)))
  have hqe : q^e = min ((q^i)) (min ((q^β)^5) (min ((q^α)*(q^β)^2) ((q^α)^2))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=48*L^2+55*b*L^2+55*b^2*L^2+7*b^3*L^2+80*a*L^2+28*a*T*L+25*a*T^2+29*a*b*L^2+125*a*b*T*L+85*a*b*T^2+15*a*b^2*L^2+21*a^2*T^2)
    (Q:=25*T*L+25*b*T*L+25*b^2*T*L+195*a^2*L^2+75*a^2*T*L+120*a^2*b*L^2+108*a^3*L^2) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 0 1 i e
        (80*(T:ℤ)-25*(T:ℤ)*(a:ℤ)+101*((q:ℤ)^i)+140*((q:ℤ)^i)*(a:ℤ)-61*W*(T:ℤ)+159*W*(T:ℤ)*(a:ℤ)+95*W*((q:ℤ)^i)+60*W*((q:ℤ)^i)*(a:ℤ)-49*W^2*(T:ℤ)+20*W^2*(T:ℤ)*(a:ℤ)+34*W^2*((q:ℤ)^i)-6*W^2*((q:ℤ)^i)*(a:ℤ)-30*W^3*(T:ℤ)+2*W^3*(T:ℤ)*(a:ℤ)+7*W^3*((q:ℤ)^i)-40*W^4*(T:ℤ)+40*W^4*(T:ℤ)*(a:ℤ)-14*W^5*(T:ℤ)-217*S*(T:ℤ)-120*S*(T:ℤ)*(a:ℤ)-60*S*((q:ℤ)^i)+20*S*((q:ℤ)^i)*(a:ℤ)-70*S*W*(T:ℤ)-102*S*W*(T:ℤ)*(a:ℤ)-129*S*W*((q:ℤ)^i)-212*S*W^2*(T:ℤ)-544*S*W^2*(T:ℤ)*(a:ℤ)+220*S*W^3*(T:ℤ)+80*S^2*(T:ℤ)-40*S^2*(T:ℤ)*(a:ℤ)+338*S^2*W*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 5 0 i e
        (-65*(T:ℤ)^2-34*(T:ℤ)^2*(a:ℤ)+6*W*(T:ℤ)^2-34*W*(T:ℤ)^2*(a:ℤ)+7*W^2*(T:ℤ)^2-63*S*(T:ℤ)^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 2 0 i e
        (-258*(T:ℤ)^2-186*(T:ℤ)^2*(a:ℤ)+401*W*(T:ℤ)^2-272*W*(T:ℤ)^2*(a:ℤ)+328*W^2*(T:ℤ)^2+472*W^2*(T:ℤ)^2*(a:ℤ)+574*S*(T:ℤ)^2+630*S*(T:ℤ)^2*(a:ℤ)-823*S*W*(T:ℤ)^2) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (36*(T:ℤ)^2+86*W*(T:ℤ)^2-38*W*(T:ℤ)^2*(a:ℤ)-20*S*(T:ℤ)^2+20*S*(T:ℤ)^2*(a:ℤ)-209*S*W*(T:ℤ)^2) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (48*(L:ℤ)^2-25*(T:ℤ)*(L:ℤ)+7*(b:ℤ)*(L:ℤ)^2)) (dvd_mul_right ((a:ℤ)^1) (80*(L:ℤ)^2+28*(T:ℤ)*(L:ℤ)+25*(T:ℤ)^2+29*(b:ℤ)*(L:ℤ)^2+125*(b:ℤ)*(T:ℤ)*(L:ℤ)+85*(b:ℤ)*(T:ℤ)^2+15*(b:ℤ)^2*(L:ℤ)^2-195*(a:ℤ)*(L:ℤ)^2-75*(a:ℤ)*(T:ℤ)*(L:ℤ)+21*(a:ℤ)*(T:ℤ)^2-120*(a:ℤ)*(b:ℤ)*(L:ℤ)^2-108*(a:ℤ)^2*(L:ℤ)^2)) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 3)) h
    push_cast at hn
    obtain ⟨_,h₂,h₃,h₄⟩ := d.mod_three
    exact (show ∀ a b T L : ZMod 3, a=1 → b ≠ 0 → T=0 → L ≠ 0 →
      48*L^2+55*b*L^2+55*b^2*L^2+7*b^3*L^2+80*a*L^2+28*a*T*L+25*a*T^2+29*a*b*L^2+125*a*b*T*L+85*a*b*T^2+15*a*b^2*L^2+21*a^2*T^2 ≠
      25*T*L+25*b*T*L+25*b^2*T*L+195*a^2*L^2+75*a^2*T*L+120*a^2*b*L^2+108*a^3*L^2 by decide) _ _ _ _ (Interpolation.mod_one h1) h₂ h₃ h₄ hn
  · let M := max (b^2*T*L) (max (b^3*L^2) (a*b*T^2))
    change (48*L^2+55*b*L^2+55*b^2*L^2+7*b^3*L^2+80*a*L^2+28*a*T*L+25*a*T^2+29*a*b*L^2+125*a*b*T*L+85*a*b*T^2+15*a*b^2*L^2+21*a^2*T^2)+(25*T*L+25*b*T*L+25*b^2*T*L+195*a^2*L^2+75*a^2*T*L+120*a^2*b*L^2+108*a^3*L^2) ≤ _*M
    have r0 : b^2*T*L ≤ M := (le_max_left _ _)
    have r1 : b^3*L^2 ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a*b*T^2 ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r4 : T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 1 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r6 : b*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 1 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : b^2*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r8 : a*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r9 : a*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 1 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : a*T^2 ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 1 0 2 1 1 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : a*b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r12 : a*b*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 1 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a*b^2*L^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 2 0 0 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r14 : a^2*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r15 : a^2*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 1 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r16 : a^2*T^2 ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 2 0 2 1 1 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r17 : a^2*b*L^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 1 0 0 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r18 : a^3*L^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 0 0 0 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_3 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^4) ((q^α)*(q^β)))) ≤ 2^6*(max (b^2*T) (b^3*L)) := by
  let e := min (i) (min (β*4) (α+β))
  have hqe : q^e = min ((q^i)) (min ((q^β)^4) ((q^α)*(q^β))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=T+b*T+b^2*T)
    (Q:=3*L+4*b*L+4*b^2*L+b^3*L+6*a*L+6*a*b*L+3*a*b*T+3*a*b^2*L) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 0 1 i e
        (3+3*(a:ℤ)+2*W+W*(a:ℤ)+W^2+W^3-S+2*S*(a:ℤ)-3*S*W) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 4 0 i e
        ((T:ℤ)+2*(T:ℤ)*(a:ℤ)-W*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 1 0 i e
        (-3*(T:ℤ)-4*W*(T:ℤ)-8*W*(T:ℤ)*(a:ℤ)+2*W^2*(T:ℤ)+7*S*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (-(T:ℤ)-2*(T:ℤ)*(a:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (-3*(L:ℤ)+(T:ℤ)-(b:ℤ)*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (-6*(L:ℤ)-6*(b:ℤ)*(L:ℤ)-3*(b:ℤ)*(T:ℤ)-3*(b:ℤ)^2*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      T+b*T+b^2*T ≠
      3*L+4*b*L+4*b^2*L+b^3*L+6*a*L+6*a*b*L+3*a*b*T+3*a*b^2*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^2*T) (b^3*L)
    change (T+b*T+b^2*T)+(3*L+4*b*L+4*b^2*L+b^3*L+6*a*L+6*a*b*L+3*a*b*T+3*a*b^2*L) ≤ _*M
    have r0 : b^2*T ≤ M := (le_max_left _ _)
    have r1 : b^3*L ≤ M := (le_max_right _ _)
    have r2 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r3 : T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r5 : b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r7 : a*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r8 : a*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r9 : a*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : a*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 2 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_4 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^β)*(q^i)) (min ((q^β)^6) (min ((q^α)*(q^β)^3) ((q^α)^2)))) ≤ 2^8*(max (b^3*T) (b^4*L)) := by
  let e := min (β+i) (min (β*6) (min (α+β*3) (α*2)))
  have hqe : q^e = min ((q^β)*(q^i)) (min ((q^β)^6) (min ((q^α)*(q^β)^3) ((q^α)^2))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=5*T+15*b*T+15*b^2*T+10*b^3*T+12*a*T+21*a*b*T+15*a*b^2*T+9*a^2*L+12*a^2*T+15*a^2*b*T+9*a^3*L+6*a^3*T+3*a^3*b*L+9*a^4*L)
    (Q:=5*b*L+6*b^2*L+6*b^3*L+b^4*L+12*a*b*L+21*a*b^2*L+6*a*b^3*L+12*a^2*b*L+6*a^2*b^2*L) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 1 1 i e
        (6+3*W*(a:ℤ)+2*W^2+2*W^2*(a:ℤ)+W^3+S-S*(a:ℤ)-6*S*W) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 6 0 i e
        (-(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 0 1 i e
        (1+5*(a:ℤ)-5*S) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 3 0 i e
        (-11*(T:ℤ)-13*(T:ℤ)*(a:ℤ)+9*W*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (-6*(T:ℤ)-9*W*(T:ℤ)*(a:ℤ)+9*W^2*(T:ℤ)+5*S*(T:ℤ)) (by unfold e;omega))))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (5*(T:ℤ)-5*(b:ℤ)*(L:ℤ)+10*(b:ℤ)*(T:ℤ)-(b:ℤ)^2*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (12*(T:ℤ)-12*(b:ℤ)*(L:ℤ)+21*(b:ℤ)*(T:ℤ)-21*(b:ℤ)^2*(L:ℤ)+15*(b:ℤ)^2*(T:ℤ)-6*(b:ℤ)^3*(L:ℤ)+9*(a:ℤ)*(L:ℤ)+12*(a:ℤ)*(T:ℤ)-12*(a:ℤ)*(b:ℤ)*(L:ℤ)+15*(a:ℤ)*(b:ℤ)*(T:ℤ)-6*(a:ℤ)*(b:ℤ)^2*(L:ℤ)+9*(a:ℤ)^2*(L:ℤ)+6*(a:ℤ)^2*(T:ℤ)+3*(a:ℤ)^2*(b:ℤ)*(L:ℤ)+9*(a:ℤ)^3*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      5*T+15*b*T+15*b^2*T+10*b^3*T+12*a*T+21*a*b*T+15*a*b^2*T+9*a^2*L+12*a^2*T+15*a^2*b*T+9*a^3*L+6*a^3*T+3*a^3*b*L+9*a^4*L ≠
      5*b*L+6*b^2*L+6*b^3*L+b^4*L+12*a*b*L+21*a*b^2*L+6*a*b^3*L+12*a^2*b*L+6*a^2*b^2*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^3*T) (b^4*L)
    change (5*T+15*b*T+15*b^2*T+10*b^3*T+12*a*T+21*a*b*T+15*a*b^2*T+9*a^2*L+12*a^2*T+15*a^2*b*T+9*a^3*L+6*a^3*T+3*a^3*b*L+9*a^4*L)+(5*b*L+6*b^2*L+6*b^3*L+b^4*L+12*a*b*L+21*a*b^2*L+6*a*b^3*L+12*a^2*b*L+6*a^2*b^2*L) ≤ _*M
    have r0 : b^3*T ≤ M := (le_max_left _ _)
    have r1 : b^4*L ≤ M := (le_max_right _ _)
    have r2 : T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 1 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r3 : b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r4 : b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 1 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 0 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r6 : b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 1 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : b^3*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 3 0 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r8 : a*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 1 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : a*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r10 : a*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 1 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : a*b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 2 0 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r12 : a*b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 2 1 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a*b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 3 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r14 : a^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r15 : a^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 1 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r16 : a^2*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 0 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r17 : a^2*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 1 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r18 : a^2*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 2 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r19 : a^3*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 0 0 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r20 : a^3*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 0 1 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r21 : a^3*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 1 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r22 : a^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 0 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_5 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^5) ((q^α)*(q^β)))) ≤ 2^10*(max (b^2*T*L) (max (b^3*L^2) (a*T^2))) := by
  let e := min (i) (min (β*5) (α+β))
  have hqe : q^e = min ((q^i)) (min ((q^β)^5) ((q^α)*(q^β))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=36*L^2+45*b*L^2+45*b^2*L^2+9*b^3*L^2+72*a*L^2+2*a*T^2+87*a*b*L^2+35*a*b*T*L+35*a*b^2*L^2)
    (Q:=45*T*L+45*b*T*L+45*b^2*T*L+24*a*T*L+18*a^2*L^2+15*a^2*T*L+3*a^2*b*L^2+9*a^3*L^2) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 0 1 i e
        (54*(T:ℤ)-9*(T:ℤ)*(a:ℤ)+61*((q:ℤ)^i)+52*((q:ℤ)^i)*(a:ℤ)+45*W*(T:ℤ)+117*W*(T:ℤ)*(a:ℤ)+28*W*((q:ℤ)^i)+27*W*((q:ℤ)^i)*(a:ℤ)-57*W^2*(T:ℤ)-12*W^2*(T:ℤ)*(a:ℤ)+18*W^2*((q:ℤ)^i)+8*W^2*((q:ℤ)^i)*(a:ℤ)-16*W^3*(T:ℤ)+9*W^3*((q:ℤ)^i)+20*W^4*(T:ℤ)*(a:ℤ)-18*W^5*(T:ℤ)-91*S*(T:ℤ)+4*S*(T:ℤ)*(a:ℤ)-34*S*((q:ℤ)^i)+20*S*((q:ℤ)^i)*(a:ℤ)-118*S*W*(T:ℤ)-98*S*W*(T:ℤ)*(a:ℤ)-46*S*W*((q:ℤ)^i)-60*S*W^2*(T:ℤ)-240*S*W^2*(T:ℤ)*(a:ℤ)+106*S*W^3*(T:ℤ)+28*S^2*(T:ℤ)-40*S^2*(T:ℤ)*(a:ℤ)+172*S^2*W*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 5 0 i e
        (-12*(T:ℤ)^2+9*(T:ℤ)^2*(a:ℤ)-18*W*(T:ℤ)^2-28*W*(T:ℤ)^2*(a:ℤ)+9*W^2*(T:ℤ)^2-24*S*(T:ℤ)^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 1 0 i e
        (-45*(T:ℤ)^2+18*(T:ℤ)^2*(a:ℤ)-138*W*(T:ℤ)^2-204*W*(T:ℤ)^2*(a:ℤ)+235*W^2*(T:ℤ)^2-64*W^2*(T:ℤ)^2*(a:ℤ)+126*W^3*(T:ℤ)^2+216*W^3*(T:ℤ)^2*(a:ℤ)+180*S*(T:ℤ)^2-9*S*(T:ℤ)^2*(a:ℤ)+210*S*W*(T:ℤ)^2+312*S*W*(T:ℤ)^2*(a:ℤ)-379*S*W^2*(T:ℤ)^2-126*S^2*(T:ℤ)^2) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (-24*(T:ℤ)^2-36*(T:ℤ)^2*(a:ℤ)+6*S*(T:ℤ)^2+20*S*(T:ℤ)^2*(a:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (36*(L:ℤ)^2-45*(T:ℤ)*(L:ℤ)+9*(b:ℤ)*(L:ℤ)^2)) (dvd_mul_right ((a:ℤ)^1) (72*(L:ℤ)^2-24*(T:ℤ)*(L:ℤ)+2*(T:ℤ)^2+87*(b:ℤ)*(L:ℤ)^2+35*(b:ℤ)*(T:ℤ)*(L:ℤ)+35*(b:ℤ)^2*(L:ℤ)^2-18*(a:ℤ)*(L:ℤ)^2-15*(a:ℤ)*(T:ℤ)*(L:ℤ)-3*(a:ℤ)*(b:ℤ)*(L:ℤ)^2-9*(a:ℤ)^2*(L:ℤ)^2)) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      36*L^2+45*b*L^2+45*b^2*L^2+9*b^3*L^2+72*a*L^2+2*a*T^2+87*a*b*L^2+35*a*b*T*L+35*a*b^2*L^2 ≠
      45*T*L+45*b*T*L+45*b^2*T*L+24*a*T*L+18*a^2*L^2+15*a^2*T*L+3*a^2*b*L^2+9*a^3*L^2 by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^2*T*L) (max (b^3*L^2) (a*T^2))
    change (36*L^2+45*b*L^2+45*b^2*L^2+9*b^3*L^2+72*a*L^2+2*a*T^2+87*a*b*L^2+35*a*b*T*L+35*a*b^2*L^2)+(45*T*L+45*b*T*L+45*b^2*T*L+24*a*T*L+18*a^2*L^2+15*a^2*T*L+3*a^2*b*L^2+9*a^3*L^2) ≤ _*M
    have r0 : b^2*T*L ≤ M := (le_max_left _ _)
    have r1 : b^3*L^2 ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a*T^2 ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r4 : T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 1 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r6 : b*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 1 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : b^2*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r8 : a*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r9 : a*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 1 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : a*b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r11 : a*b*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 1 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : a*b^2*L^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 2 0 0 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a^2*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r14 : a^2*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 1 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r15 : a^2*b*L^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 1 0 0 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r16 : a^3*L^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 0 0 0 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_7 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)^2) (min ((q^β)*(q^i)) (min ((q^β)^7) (min ((q^α)*(q^β)^3) ((q^α)^2))))) ≤ 2^12*(max (b^3*T*L) (max (b^4*L^2) (a*T^2))) := by
  let e := min (i*2) (min (β+i) (min (β*7) (min (α+β*3) (α*2))))
  have hqe : q^e = min ((q^i)^2) (min ((q^β)*(q^i)) (min ((q^β)^7) (min ((q^α)*(q^β)^3) ((q^α)^2)))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=51*L^2+86*T*L+10*b*L^2+249*b*T*L+3*b^2*L^2+249*b^2*T*L+163*b^3*T*L+177*a*L^2+216*a*T*L+a*T^2+90*a*b*L^2+361*a*b*T*L+249*a*b^2*T*L+414*a^2*L^2+216*a^2*T*L+90*a^2*b*L^2+249*a^2*b*T*L+3*a^2*b^2*L^2+324*a^3*L^2+102*a^3*T*L+141*a^3*b*L^2+198*a^4*L^2)
    (Q:=48*b^3*L^2+7*b^4*L^2+137*a*b^2*L^2+48*a*b^3*L^2) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 0 2 i e
        (-1-(a:ℤ)-103*W-38*W^2*(a:ℤ)-20*W^3-20*W^3*(a:ℤ)-7*W^4-15*S-76*S*(a:ℤ)-9*S*W+19*S*W*(a:ℤ)+105*S*W^2+101*S^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 1 1 i e
        (99*(T:ℤ)*(a:ℤ)-246*W*(T:ℤ)-246*W*(T:ℤ)*(a:ℤ)+155*W^2*(T:ℤ)+10*W^3*(T:ℤ)*(a:ℤ)+12*W^4*(T:ℤ)+12*W^4*(T:ℤ)*(a:ℤ)+14*W^5*(T:ℤ)+244*S*(T:ℤ)-4*S*(T:ℤ)*(a:ℤ)-6*S*W*(T:ℤ)-18*S*W*(T:ℤ)*(a:ℤ)+366*S*W^2*(T:ℤ)+422*S*W^2*(T:ℤ)*(a:ℤ)-276*S*W^3*(T:ℤ)+80*S^2*(T:ℤ)+366*S^2*(T:ℤ)*(a:ℤ)-336*S^2*W*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 7 0 i e
        (8*(T:ℤ)^2+8*(T:ℤ)^2*(a:ℤ)-7*W*(T:ℤ)^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 0 1 i e
        (-73*(T:ℤ)-59*(T:ℤ)*(a:ℤ)+182*S*(T:ℤ)-50*S*(T:ℤ)*(a:ℤ)-202*S^2*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 3 0 i e
        (219*(T:ℤ)^2+24*(T:ℤ)^2*(a:ℤ)-58*W*(T:ℤ)^2+508*W*(T:ℤ)^2*(a:ℤ)-461*W^2*(T:ℤ)^2-493*W^2*(T:ℤ)^2*(a:ℤ)+143*W^3*(T:ℤ)^2-788*S*(T:ℤ)^2-730*S*(T:ℤ)^2*(a:ℤ)+728*S*W*(T:ℤ)^2) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (-27*(T:ℤ)^2-117*(T:ℤ)^2*(a:ℤ)+417*W*(T:ℤ)^2+327*W*(T:ℤ)^2*(a:ℤ)-369*W^2*(T:ℤ)^2+282*W^2*(T:ℤ)^2*(a:ℤ)-66*S*(T:ℤ)^2+126*S*(T:ℤ)^2*(a:ℤ)-475*S*W*(T:ℤ)^2-385*S*W*(T:ℤ)^2*(a:ℤ)+635*S*W^2*(T:ℤ)^2+101*S^2*(T:ℤ)^2) (by unfold e;omega)))))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (51*(L:ℤ)^2+86*(T:ℤ)*(L:ℤ)-41*(b:ℤ)*(L:ℤ)^2+163*(b:ℤ)*(T:ℤ)*(L:ℤ)-7*(b:ℤ)^2*(L:ℤ)^2)) (dvd_mul_right ((a:ℤ)^1) (177*(L:ℤ)^2+216*(T:ℤ)*(L:ℤ)+(T:ℤ)^2+90*(b:ℤ)*(L:ℤ)^2+361*(b:ℤ)*(T:ℤ)*(L:ℤ)-137*(b:ℤ)^2*(L:ℤ)^2+249*(b:ℤ)^2*(T:ℤ)*(L:ℤ)-48*(b:ℤ)^3*(L:ℤ)^2+414*(a:ℤ)*(L:ℤ)^2+216*(a:ℤ)*(T:ℤ)*(L:ℤ)+90*(a:ℤ)*(b:ℤ)*(L:ℤ)^2+249*(a:ℤ)*(b:ℤ)*(T:ℤ)*(L:ℤ)+3*(a:ℤ)*(b:ℤ)^2*(L:ℤ)^2+324*(a:ℤ)^2*(L:ℤ)^2+102*(a:ℤ)^2*(T:ℤ)*(L:ℤ)+141*(a:ℤ)^2*(b:ℤ)*(L:ℤ)^2+198*(a:ℤ)^3*(L:ℤ)^2)) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      51*L^2+86*T*L+10*b*L^2+249*b*T*L+3*b^2*L^2+249*b^2*T*L+163*b^3*T*L+177*a*L^2+216*a*T*L+a*T^2+90*a*b*L^2+361*a*b*T*L+249*a*b^2*T*L+414*a^2*L^2+216*a^2*T*L+90*a^2*b*L^2+249*a^2*b*T*L+3*a^2*b^2*L^2+324*a^3*L^2+102*a^3*T*L+141*a^3*b*L^2+198*a^4*L^2 ≠
      48*b^3*L^2+7*b^4*L^2+137*a*b^2*L^2+48*a*b^3*L^2 by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^3*T*L) (max (b^4*L^2) (a*T^2))
    change (51*L^2+86*T*L+10*b*L^2+249*b*T*L+3*b^2*L^2+249*b^2*T*L+163*b^3*T*L+177*a*L^2+216*a*T*L+a*T^2+90*a*b*L^2+361*a*b*T*L+249*a*b^2*T*L+414*a^2*L^2+216*a^2*T*L+90*a^2*b*L^2+249*a^2*b*T*L+3*a^2*b^2*L^2+324*a^3*L^2+102*a^3*T*L+141*a^3*b*L^2+198*a^4*L^2)+(48*b^3*L^2+7*b^4*L^2+137*a*b^2*L^2+48*a*b^3*L^2) ≤ _*M
    have r0 : b^3*T*L ≤ M := (le_max_left _ _)
    have r1 : b^4*L^2 ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a*T^2 ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 3 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r4 : T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 1 0 3 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 3 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r6 : b*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 1 0 3 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : b^2*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 0 0 3 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r8 : b^2*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 1 0 3 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : b^3*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 3 0 0 3 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r10 : a*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 3 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r11 : a*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 1 0 3 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : a*b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 3 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r13 : a*b*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 1 0 3 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r14 : a*b^2*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 2 0 0 3 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r15 : a*b^2*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 2 1 0 3 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r16 : a*b^3*L^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 3 0 0 4 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r17 : a^2*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 3 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r18 : a^2*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 1 0 3 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r19 : a^2*b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 0 0 3 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r20 : a^2*b*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 1 0 3 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r21 : a^2*b^2*L^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 2 0 0 4 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r22 : a^3*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 0 0 0 3 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r23 : a^3*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 0 1 0 3 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r24 : a^3*b*L^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 1 0 0 4 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r25 : a^4*L^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 0 0 0 4 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_14 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^6) (min ((q^α)*(q^β)^3) ((q^α)^2)))) ≤ 2^10*(max (b^2*T^2) (max (a*b^2*L^2) (max (a^2*b*T*L) (a^4*L^2)))) := by
  let e := min (i) (min (β*6) (min (α+β*3) (α*2)))
  have hqe : q^e = min ((q^i)) (min ((q^β)^6) (min ((q^α)*(q^β)^3) ((q^α)^2))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=30*T*L+6*T^2+30*b*T*L+6*b*T^2+30*b^2*T*L+6*b^2*T^2+57*a*L^2+48*a*T*L+7*a*T^2+6*a*b*L^2+10*a*b*T*L+6*a*b*T^2+a*b^2*L^2+108*a^2*L^2+48*a^2*T*L+6*a^2*T^2+6*a^2*b*L^2+30*a^2*b*T*L+63*a^3*L^2+27*a^3*T*L+36*a^4*L^2)
    (Q:=0) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 0 1 i e
        (-9*(T:ℤ)+30*(T:ℤ)*(a:ℤ)-40*((q:ℤ)^i)-10*((q:ℤ)^i)*(a:ℤ)-60*W*(T:ℤ)-72*W*(T:ℤ)*(a:ℤ)-4*W*((q:ℤ)^i)+36*W^2*(T:ℤ)+6*W^2*(T:ℤ)*(a:ℤ)+W^2*((q:ℤ)^i)*(a:ℤ)+4*W^3*(T:ℤ)-2*W^4*(T:ℤ)*(a:ℤ)+31*S*(T:ℤ)-13*S*(T:ℤ)*(a:ℤ)+4*S*((q:ℤ)^i)-14*S*((q:ℤ)^i)*(a:ℤ)+10*S*W*(T:ℤ)+8*S*W*(T:ℤ)*(a:ℤ)+4*S*W*((q:ℤ)^i)+6*S*W^2*(T:ℤ)+42*S*W^2*(T:ℤ)*(a:ℤ)-4*S*W^3*(T:ℤ)+20*S^2*(T:ℤ)-44*S^2*(T:ℤ)*(a:ℤ)+36*S^2*((q:ℤ)^i)+80*S^2*W*(T:ℤ)+144*S^2*W*(T:ℤ)*(a:ℤ)-72*S^2*W^2*(T:ℤ)-72*S^3*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 6 0 i e
        ((T:ℤ)^2*(a:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 3 0 i e
        (-22*(T:ℤ)^2+4*(T:ℤ)^2*(a:ℤ)-6*W*(T:ℤ)^2-24*W*(T:ℤ)^2*(a:ℤ)-68*S*(T:ℤ)^2-144*S*(T:ℤ)^2*(a:ℤ)+36*S*W*(T:ℤ)^2) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (-12*(T:ℤ)^2-27*(T:ℤ)^2*(a:ℤ)+132*W*(T:ℤ)^2+48*W*(T:ℤ)^2*(a:ℤ)-90*W^2*(T:ℤ)^2+117*W^2*(T:ℤ)^2*(a:ℤ)+12*S*(T:ℤ)^2+58*S*(T:ℤ)^2*(a:ℤ)-228*S*W*(T:ℤ)^2-144*S*W*(T:ℤ)^2*(a:ℤ)+216*S*W^2*(T:ℤ)^2+36*S^2*(T:ℤ)^2) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (30*(T:ℤ)*(L:ℤ)+6*(T:ℤ)^2)) (dvd_mul_right ((a:ℤ)^1) (57*(L:ℤ)^2+48*(T:ℤ)*(L:ℤ)+7*(T:ℤ)^2+6*(b:ℤ)*(L:ℤ)^2+10*(b:ℤ)*(T:ℤ)*(L:ℤ)+6*(b:ℤ)*(T:ℤ)^2+(b:ℤ)^2*(L:ℤ)^2+108*(a:ℤ)*(L:ℤ)^2+48*(a:ℤ)*(T:ℤ)*(L:ℤ)+6*(a:ℤ)*(T:ℤ)^2+6*(a:ℤ)*(b:ℤ)*(L:ℤ)^2+30*(a:ℤ)*(b:ℤ)*(T:ℤ)*(L:ℤ)+63*(a:ℤ)^2*(L:ℤ)^2+27*(a:ℤ)^2*(T:ℤ)*(L:ℤ)+36*(a:ℤ)^3*(L:ℤ)^2)) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      30*T*L+6*T^2+30*b*T*L+6*b*T^2+30*b^2*T*L+6*b^2*T^2+57*a*L^2+48*a*T*L+7*a*T^2+6*a*b*L^2+10*a*b*T*L+6*a*b*T^2+a*b^2*L^2+108*a^2*L^2+48*a^2*T*L+6*a^2*T^2+6*a^2*b*L^2+30*a^2*b*T*L+63*a^3*L^2+27*a^3*T*L+36*a^4*L^2 ≠
      0 by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^2*T^2) (max (a*b^2*L^2) (max (a^2*b*T*L) (a^4*L^2)))
    change (30*T*L+6*T^2+30*b*T*L+6*b*T^2+30*b^2*T*L+6*b^2*T^2+57*a*L^2+48*a*T*L+7*a*T^2+6*a*b*L^2+10*a*b*T*L+6*a*b*T^2+a*b^2*L^2+108*a^2*L^2+48*a^2*T*L+6*a^2*T^2+6*a^2*b*L^2+30*a^2*b*T*L+63*a^3*L^2+27*a^3*T*L+36*a^4*L^2)+(0) ≤ _*M
    have r0 : b^2*T^2 ≤ M := (le_max_left _ _)
    have r1 : a*b^2*L^2 ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a^2*b*T*L ≤ M := (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
    have r3 : a^4*L^2 ≤ M := (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
    have r4 : T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 1 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r5 : T^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 2 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : b*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 1 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r7 : b*T^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 2 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : b^2*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 1 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r9 : a*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r10 : a*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 1 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r11 : a*T^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 2 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : a*b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r13 : a*b*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 1 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r14 : a*b*T^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 2 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r15 : a^2*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r16 : a^2*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 1 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r17 : a^2*T^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 2 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r18 : a^2*b*L^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 1 0 1 2 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r19 : a^3*L^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 0 0 1 2 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r20 : a^3*T*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 3 0 1 2 1 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_17 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^5) ((q^α)*(q^β)))) ≤ 2^7*(max (b^2*T*L) (max (a*b*T^2) (a^2*b*L^2))) := by
  let e := min (i) (min (β*5) (α+β))
  have hqe : q^e = min ((q^i)) (min ((q^β)^5) ((q^α)*(q^β))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=10*T*L+10*b*T*L+10*b^2*T*L+2*a*L^2+10*a*T*L+17*a^2*L^2+10*a^2*T*L+7*a^2*b*L^2+9*a^3*L^2)
    (Q:=2*L^2+2*b*L^2+2*b^2*L^2+a*T^2+2*a*b*L^2+3*a*b*T^2+a^2*T^2) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 0 1 i e
        (-6*(T:ℤ)+4*(T:ℤ)*(a:ℤ)-10*((q:ℤ)^i)-8*((q:ℤ)^i)*(a:ℤ)-8*W*(T:ℤ)-20*W*(T:ℤ)*(a:ℤ)-5*W*((q:ℤ)^i)-5*W*((q:ℤ)^i)*(a:ℤ)+10*W^2*(T:ℤ)-2*W^2*((q:ℤ)^i)+2*W^3*(T:ℤ)+2*W^3*(T:ℤ)*(a:ℤ)+4*W^4*(T:ℤ)+20*S*(T:ℤ)+4*S*(T:ℤ)*(a:ℤ)+8*S*((q:ℤ)^i)+2*S*((q:ℤ)^i)*(a:ℤ)+12*S*W*(T:ℤ)+28*S*W*(T:ℤ)*(a:ℤ)+7*S*W*((q:ℤ)^i)-4*S*W^2*(T:ℤ)+24*S*W^2*(T:ℤ)*(a:ℤ)-14*S*W^3*(T:ℤ)-20*S^2*(T:ℤ)-4*S^2*(T:ℤ)*(a:ℤ)-6*S^2*W*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 5 0 i e
        (3*(T:ℤ)^2+3*(T:ℤ)^2*(a:ℤ)-2*W*(T:ℤ)^2+7*S*(T:ℤ)^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 1 0 i e
        (13*(T:ℤ)^2+8*(T:ℤ)^2*(a:ℤ)-4*W*(T:ℤ)^2+24*W*(T:ℤ)^2*(a:ℤ)-36*W^2*(T:ℤ)^2-12*W^2*(T:ℤ)^2*(a:ℤ)-12*W^3*(T:ℤ)^2-26*W^3*(T:ℤ)^2*(a:ℤ)-32*S*(T:ℤ)^2-31*S*(T:ℤ)^2*(a:ℤ)+22*S*W*(T:ℤ)^2-16*S*W*(T:ℤ)^2*(a:ℤ)+34*S*W^2*(T:ℤ)^2-S^2*(T:ℤ)^2) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (-4*(T:ℤ)^2+6*(T:ℤ)^2*(a:ℤ)+12*S*(T:ℤ)^2+2*S*(T:ℤ)^2*(a:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (-2*(L:ℤ)^2+10*(T:ℤ)*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (2*(L:ℤ)^2+10*(T:ℤ)*(L:ℤ)-(T:ℤ)^2-2*(b:ℤ)*(L:ℤ)^2-3*(b:ℤ)*(T:ℤ)^2+17*(a:ℤ)*(L:ℤ)^2+10*(a:ℤ)*(T:ℤ)*(L:ℤ)-(a:ℤ)*(T:ℤ)^2+7*(a:ℤ)*(b:ℤ)*(L:ℤ)^2+9*(a:ℤ)^2*(L:ℤ)^2)) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      10*T*L+10*b*T*L+10*b^2*T*L+2*a*L^2+10*a*T*L+17*a^2*L^2+10*a^2*T*L+7*a^2*b*L^2+9*a^3*L^2 ≠
      2*L^2+2*b*L^2+2*b^2*L^2+a*T^2+2*a*b*L^2+3*a*b*T^2+a^2*T^2 by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^2*T*L) (max (a*b*T^2) (a^2*b*L^2))
    change (10*T*L+10*b*T*L+10*b^2*T*L+2*a*L^2+10*a*T*L+17*a^2*L^2+10*a^2*T*L+7*a^2*b*L^2+9*a^3*L^2)+(2*L^2+2*b*L^2+2*b^2*L^2+a*T^2+2*a*b*L^2+3*a*b*T^2+a^2*T^2) ≤ _*M
    have r0 : b^2*T*L ≤ M := (le_max_left _ _)
    have r1 : a*b*T^2 ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a^2*b*L^2 ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r4 : T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 1 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r6 : b*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 1 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : b^2*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r8 : a*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r9 : a*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 1 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : a*T^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 2 1 1 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : a*b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r12 : a^2*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r13 : a^2*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 1 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r14 : a^2*T^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 0 2 1 1 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r15 : a^3*L^2 ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 3 0 0 2 1 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_10_2 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : α ≤ β) (hb : a ∣ row b) (_ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) ((q^α)^2*(q^β))) ≤ 2^3*(max (b^3*L) (a*b*T)) := by
  let e := min (i) (α*2+β)
  have hqe : q^e = min ((q^i)) ((q^α)^2*(q^β)) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=L+2*a*b^2*L+a^2*T)
    (Q:=b^3*L+2*a*b*T+a^2*b*L) ?_ ?_ ?_ ?_
  · let W := (a:ℤ)-b
    let S := (b:ℤ)^2+b+1
    have hw : (q:ℤ)^α ∣ W := by
      rw [min_eq_left hc] at hr
      unfold W
      rw [← neg_sub]
      apply dvd_neg.mpr
      rw [← Nat.cast_sub d.hab.le]
      exact_mod_cast hr
    have hs : (q:ℤ)^β ∣ S := by
      have h := d.hB
      unfold row at h
      unfold S
      exact_mod_cast h
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hw hs 0 0 1 i e
        (-1+W^2*(b:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 2 1 0 i e
        ((T:ℤ)-(T:ℤ)*(b:ℤ)) (by unfold e;omega)) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 ((L:ℤ)-(b:ℤ)*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (-2*(b:ℤ)*(T:ℤ)+2*(b:ℤ)^2*(L:ℤ)+(a:ℤ)*(T:ℤ)-(a:ℤ)*(b:ℤ)*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      L+2*a*b^2*L+a^2*T ≠
      b^3*L+2*a*b*T+a^2*b*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^3*L) (a*b*T)
    change (L+2*a*b^2*L+a^2*T)+(b^3*L+2*a*b*T+a^2*b*L) ≤ _*M
    have r0 : b^3*L ≤ M := (le_max_left _ _)
    have r1 : a*b*T ≤ M := (le_max_right _ _)
    have r2 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r3 : a*b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 2 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : a^2*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 0 1 1 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : a^2*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_10_4 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : α ≤ β) (ht : L ≤ T) (h1 : a % 3 = 1) :
    a^0*(min ((q^i)) ((q^α)^2)) ≤ 2^4*(max (T) (max (b*L) (a^3*L))) := by
  let e := min (i) (α*2)
  have hqe : q^e = min ((q^i)) ((q^α)^2) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=L+6*a*L+3*a^2*L+2*a^3*L)
    (Q:=T+2*b*L) ?_ ?_ ?_ ?_
  · let W := (a:ℤ)-b
    let S := (b:ℤ)^2+b+1
    have hw : (q:ℤ)^α ∣ W := by
      rw [min_eq_left hc] at hr
      unfold W
      rw [← neg_sub]
      apply dvd_neg.mpr
      rw [← Nat.cast_sub d.hab.le]
      exact_mod_cast hr
    have hs : (q:ℤ)^β ∣ S := by
      have h := d.hB
      unfold row at h
      unfold S
      exact_mod_cast h
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hw hs 0 0 1 i e
        (-(b:ℤ)-S-2*S*(b:ℤ)-6*W*S-3*W^2-6*W^2*(b:ℤ)-2*W^3) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 0 2 0 i e
        (-(T:ℤ)+2*(T:ℤ)*(b:ℤ)+6*W*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 1 1 0 i e
        (-6*(T:ℤ)-6*(T:ℤ)*(b:ℤ)-3*W*(T:ℤ)+6*W*(T:ℤ)*(b:ℤ)+2*W^2*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 2 0 0 i e
        (3*(T:ℤ)-3*(T:ℤ)*(b:ℤ)-2*W*(T:ℤ)-2*W*(T:ℤ)*(b:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · rw [pow_zero];exact one_dvd _
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 3)) h
    push_cast at hn
    obtain ⟨_,h₂,h₃,h₄⟩ := d.mod_three
    exact (show ∀ a b T L : ZMod 3, a=1 → b ≠ 0 → T=0 → L ≠ 0 →
      L+6*a*L+3*a^2*L+2*a^3*L ≠
      T+2*b*L by decide) _ _ _ _ (Interpolation.mod_one h1) h₂ h₃ h₄ hn
  · let M := max (T) (max (b*L) (a^3*L))
    change (L+6*a*L+3*a^2*L+2*a^3*L)+(T+2*b*L) ≤ _*M
    have r0 : T ≤ M := (le_max_left _ _)
    have r1 : b*L ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a^3*L ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 0 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r4 : a*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 0 0 1 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : a^2*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 2 0 0 3 0 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_10_9 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : α ≤ β) (hb : a ∣ row b) (_ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^α)*(q^β)^2) ((q^α)^3*(q^β)))) ≤ 2^5*(max (a^2*b^2*L) (a^3*b*T)) := by
  let e := min (i) (min (α+β*2) (α*3+β))
  have hqe : q^e = min ((q^i)) (min ((q^α)*(q^β)^2) ((q^α)^3*(q^β))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=L+b*L+b^2*L+2*a^2*T+a^2*b*T+2*a^3*L+a^3*T+a^3*b*L+2*a^3*b*T)
    (Q:=3*a*L+3*a*b*L+3*a*b*T+2*a^2*b*L+a^2*b^2*L) ?_ ?_ ?_ ?_
  · let W := (a:ℤ)-b
    let S := (b:ℤ)^2+b+1
    have hw : (q:ℤ)^α ∣ W := by
      rw [min_eq_left hc] at hr
      unfold W
      rw [← neg_sub]
      apply dvd_neg.mpr
      rw [← Nat.cast_sub d.hab.le]
      exact_mod_cast hr
    have hs : (q:ℤ)^β ∣ S := by
      have h := d.hB
      unfold row at h
      unfold S
      exact_mod_cast h
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hw hs 0 0 1 i e
        (-3+2*S+4*W+5*W*(b:ℤ)-W*S-W*S*(b:ℤ)+2*W^2-2*W^2*(b:ℤ)-2*W^2*S-2*W^3-W^3*(b:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 1 2 0 i e
        ((T:ℤ)*(b:ℤ)+2*W*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 3 1 0 i e
        ((T:ℤ)+(T:ℤ)*(b:ℤ)) (by unfold e;omega))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 ((L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (-3*(L:ℤ)-3*(b:ℤ)*(L:ℤ)-3*(b:ℤ)*(T:ℤ)+2*(a:ℤ)*(T:ℤ)-2*(a:ℤ)*(b:ℤ)*(L:ℤ)+(a:ℤ)*(b:ℤ)*(T:ℤ)-(a:ℤ)*(b:ℤ)^2*(L:ℤ)+2*(a:ℤ)^2*(L:ℤ)+(a:ℤ)^2*(T:ℤ)+(a:ℤ)^2*(b:ℤ)*(L:ℤ)+2*(a:ℤ)^2*(b:ℤ)*(T:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      L+b*L+b^2*L+2*a^2*T+a^2*b*T+2*a^3*L+a^3*T+a^3*b*L+2*a^3*b*T ≠
      3*a*L+3*a*b*L+3*a*b*T+2*a^2*b*L+a^2*b^2*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (a^2*b^2*L) (a^3*b*T)
    change (L+b*L+b^2*L+2*a^2*T+a^2*b*T+2*a^3*L+a^3*T+a^3*b*L+2*a^3*b*T)+(3*a*L+3*a*b*L+3*a*b*T+2*a^2*b*L+a^2*b^2*L) ≤ _*M
    have r0 : a^2*b^2*L ≤ M := (le_max_left _ _)
    have r1 : a^3*b*T ≤ M := (le_max_right _ _)
    have r2 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 2 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r3 : b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 2 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 0 2 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : a*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 2 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : a*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 2 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : a*b*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 1 1 3 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : a^2*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 0 1 3 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : a^2*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 0 2 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : a^2*b*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 1 1 3 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : a^3*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 0 0 2 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : a^3*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 0 1 3 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a^3*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 1 0 2 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_10_11 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : α ≤ β) (hb : a ∣ row b) (_ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) ((q^α)*(q^β))) ≤ 2^4*(max (b^2*L) (max (a^2*T) (a^2*b*L))) := by
  let e := min (i) (α+β)
  have hqe : q^e = min ((q^i)) ((q^α)*(q^β)) := by simp only [e,d.pow_min,pow_add]
  rw [← hqe]
  refine d.finish (P:=3*L+3*b*L+3*b^2*L+a*T+a^2*b*L)
    (Q:=a*b*L+a^2*T) ?_ ?_ ?_ ?_
  · let W := (a:ℤ)-b
    let S := (b:ℤ)^2+b+1
    have hw : (q:ℤ)^α ∣ W := by
      rw [min_eq_left hc] at hr
      unfold W
      rw [← neg_sub]
      apply dvd_neg.mpr
      rw [← Nat.cast_sub d.hab.le]
      exact_mod_cast hr
    have hs : (q:ℤ)^β ∣ S := by
      have h := d.hB
      unfold row at h
      unfold S
      exact_mod_cast h
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hw hs 0 0 1 i e
        (-2-(b:ℤ)-S-S*(b:ℤ)+2*W+3*W*(b:ℤ)-2*W*S-W^2*(b:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 0 2 0 i e
        ((T:ℤ)*(b:ℤ)+2*W*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 1 1 0 i e
        (-(T:ℤ)-5*(T:ℤ)*(b:ℤ)-W*(T:ℤ)+W*(T:ℤ)*(b:ℤ)) (by unfold e;omega))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (3*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) ((T:ℤ)-(b:ℤ)*(L:ℤ)-(a:ℤ)*(T:ℤ)+(a:ℤ)*(b:ℤ)*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      3*L+3*b*L+3*b^2*L+a*T+a^2*b*L ≠
      a*b*L+a^2*T by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^2*L) (max (a^2*T) (a^2*b*L))
    change (3*L+3*b*L+3*b^2*L+a*T+a^2*b*L)+(a*b*L+a^2*T) ≤ _*M
    have r0 : b^2*L ≤ M := (le_max_left _ _)
    have r1 : a^2*T ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a^2*b*L ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : a*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 1 2 0 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : a*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_10_12 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : α ≤ β) (hb : a ∣ row b) (_ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) ((q^α)^3*(q^β))) ≤ 2^6*(max (a*b^3*L) (a^2*b*T)) := by
  let e := min (i) (α*3+β)
  have hqe : q^e = min ((q^i)) ((q^α)^3*(q^β)) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=L+3*b*L+3*b^2*L+2*b^3*L+a*b^3*L+3*a^2*L+a^2*T+2*a^2*b*L+5*a^2*b*T+a^3*b*L)
    (Q:=7*a*L+6*a*b*L+2*a*b*T+4*a*b^2*L+2*a^2*b^2*L+a^3*T) ?_ ?_ ?_ ?_
  · let W := (a:ℤ)-b
    let S := (b:ℤ)^2+b+1
    have hw : (q:ℤ)^α ∣ W := by
      rw [min_eq_left hc] at hr
      unfold W
      rw [← neg_sub]
      apply dvd_neg.mpr
      rw [← Nat.cast_sub d.hab.le]
      exact_mod_cast hr
    have hs : (q:ℤ)^β ∣ S := by
      have h := d.hB
      unfold row at h
      unfold S
      exact_mod_cast h
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hw hs 0 0 1 i e
        (-1+4*(b:ℤ)+7*W-2*W^2-W^2*(b:ℤ)-W^2*S-W^3*(b:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 2 2 0 i e
        ((T:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 3 1 0 i e
        (-(T:ℤ)+(T:ℤ)*(b:ℤ)) (by unfold e;omega))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 ((L:ℤ)+2*(b:ℤ)*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (-7*(L:ℤ)-6*(b:ℤ)*(L:ℤ)-2*(b:ℤ)*(T:ℤ)-4*(b:ℤ)^2*(L:ℤ)+(b:ℤ)^3*(L:ℤ)+3*(a:ℤ)*(L:ℤ)+(a:ℤ)*(T:ℤ)+2*(a:ℤ)*(b:ℤ)*(L:ℤ)+5*(a:ℤ)*(b:ℤ)*(T:ℤ)-2*(a:ℤ)*(b:ℤ)^2*(L:ℤ)-(a:ℤ)^2*(T:ℤ)+(a:ℤ)^2*(b:ℤ)*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      L+3*b*L+3*b^2*L+2*b^3*L+a*b^3*L+3*a^2*L+a^2*T+2*a^2*b*L+5*a^2*b*T+a^3*b*L ≠
      7*a*L+6*a*b*L+2*a*b*T+4*a*b^2*L+2*a^2*b^2*L+a^3*T by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (a*b^3*L) (a^2*b*T)
    change (L+3*b*L+3*b^2*L+2*b^3*L+a*b^3*L+3*a^2*L+a^2*T+2*a^2*b*L+5*a^2*b*T+a^3*b*L)+(7*a*L+6*a*b*L+2*a*b*T+4*a*b^2*L+2*a^2*b^2*L+a^3*T) ≤ _*M
    have r0 : a*b^3*L ≤ M := (le_max_left _ _)
    have r1 : a^2*b*T ≤ M := (le_max_right _ _)
    have r2 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r3 : b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b^3*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 3 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : a*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : a*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : a*b*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 1 1 2 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : a*b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 2 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : a^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : a^2*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 0 1 2 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : a^2*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a^2*b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 2 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r14 : a^3*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 0 1 2 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r15 : a^3*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 1 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_10_20 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : α ≤ β) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^0*(min ((q^i)) ((q^β)^2)) ≤ 2^4*(max (T^2) (b*T*L)) := by
  let e := min (i) (β*2)
  have hqe : q^e = min ((q^i)) ((q^β)^2) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=T^2)
    (Q:=3*L^2+T*L+2*b*L^2+4*b*T*L) ?_ ?_ ?_ ?_
  · let W := (a:ℤ)-b
    let S := (b:ℤ)^2+b+1
    have hw : (q:ℤ)^α ∣ W := by
      rw [min_eq_left hc] at hr
      unfold W
      rw [← neg_sub]
      apply dvd_neg.mpr
      rw [← Nat.cast_sub d.hab.le]
      exact_mod_cast hr
    have hs : (q:ℤ)^β ∣ S := by
      have h := d.hB
      unfold row at h
      unfold S
      exact_mod_cast h
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hw hs 0 0 1 i e
        (-(T:ℤ)-2*(T:ℤ)*(b:ℤ)-3*((q:ℤ)^i)-2*((q:ℤ)^i)*(b:ℤ)+2*S*(T:ℤ)+4*S*(T:ℤ)*(b:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 0 2 0 i e
        ((T:ℤ)^2-2*(T:ℤ)^2*(b:ℤ)) (by unfold e;omega)) using 1
    unfold S W
    ring
  · rw [pow_zero];exact one_dvd _
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      T^2 ≠
      3*L^2+T*L+2*b*L^2+4*b*T*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (T^2) (b*T*L)
    change (T^2)+(3*L^2+T*L+2*b*L^2+4*b*T*L) ≤ _*M
    have r0 : T^2 ≤ M := (le_max_left _ _)
    have r1 : b*T*L ≤ M := (le_max_right _ _)
    have r2 : L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 0 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r3 : T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 1 0 0 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r4 : b*L^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 1 0 0 1 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    linarith only [r0,r1,r2,r3,r4,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_10_22 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : α ≤ β) (_ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^0*(min ((q^α)*(q^i)) ((q^α)^3*(q^β))) ≤ 2^5*(max (b^3*L) (max (a*b^2*T) (a^3*b*T))) := by
  let e := min (α+i) (α*3+β)
  have hqe : q^e = min ((q^α)*(q^i)) ((q^α)^3*(q^β)) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=b^2*T+3*a*b*L+3*a*b^2*L+3*a*b^2*T+a^3*L+a^3*T+a^3*b*T)
    (Q:=L+b*L+b^2*L+b^3*L+3*a^2*L+3*a^2*b*L+3*a^2*b*T) ?_ ?_ ?_ ?_
  · let W := (a:ℤ)-b
    let S := (b:ℤ)^2+b+1
    have hw : (q:ℤ)^α ∣ W := by
      rw [min_eq_left hc] at hr
      unfold W
      rw [← neg_sub]
      apply dvd_neg.mpr
      rw [← Nat.cast_sub d.hab.le]
      exact_mod_cast hr
    have hs : (q:ℤ)^β ∣ S := by
      have h := d.hB
      unfold row at h
      unfold S
      exact_mod_cast h
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hw hs 0 1 1 i e
        (1) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 1 0 1 i e
        (3*(b:ℤ)+3*W-W^2) (by unfold e;omega)) (Interpolation.combine hw hs 3 1 0 i e
        ((T:ℤ)) (by unfold e;omega))) using 1
    unfold S W
    ring
  · rw [pow_zero];exact one_dvd _
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      b^2*T+3*a*b*L+3*a*b^2*L+3*a*b^2*T+a^3*L+a^3*T+a^3*b*T ≠
      L+b*L+b^2*L+b^3*L+3*a^2*L+3*a^2*b*L+3*a^2*b*T by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^3*L) (max (a*b^2*T) (a^3*b*T))
    change (b^2*T+3*a*b*L+3*a*b^2*L+3*a*b^2*T+a^3*L+a^3*T+a^3*b*T)+(L+b*L+b^2*L+b^3*L+3*a^2*L+3*a^2*b*L+3*a^2*b*T) ≤ _*M
    have r0 : b^3*L ≤ M := (le_max_left _ _)
    have r1 : a*b^2*T ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a^3*b*T ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : b^2*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 2 1 1 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : a*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : a*b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 2 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : a^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : a^2*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : a^2*b*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 1 1 1 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : a^3*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 0 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a^3*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 0 1 1 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_10_0 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : α ≤ β) (_ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^0*(min ((q^i)) ((q^α))) ≤ 2^1*(max (T) (a*L)) := by
  let e := min (i) (α)
  have hqe : q^e = min ((q^i)) ((q^α)) := by simp only [e,d.pow_min]
  rw [← hqe]
  refine d.finish (P:=T)
    (Q:=a*L) ?_ ?_ ?_ ?_
  · let W := (a:ℤ)-b
    let S := (b:ℤ)^2+b+1
    have hw : (q:ℤ)^α ∣ W := by
      rw [min_eq_left hc] at hr
      unfold W
      rw [← neg_sub]
      apply dvd_neg.mpr
      rw [← Nat.cast_sub d.hab.le]
      exact_mod_cast hr
    have hs : (q:ℤ)^β ∣ S := by
      have h := d.hB
      unfold row at h
      unfold S
      exact_mod_cast h
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hw hs 0 0 1 i e
        ((b:ℤ)+W) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 0 1 0 i e
        ((T:ℤ)-(T:ℤ)*(b:ℤ)-W*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 1 0 0 i e
        ((T:ℤ)+(T:ℤ)*(b:ℤ)) (by unfold e;omega))) using 1
    unfold S W
    ring
  · rw [pow_zero];exact one_dvd _
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      T ≠
      a*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (T) (a*L)
    change (T)+(a*L) ≤ _*M
    have r0 : T ≤ M := (le_max_left _ _)
    have r1 : a*L ≤ M := (le_max_right _ _)
    linarith only [r0,r1,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_10_3 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : α ≤ β) (_ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^0*(min ((q^β)) ((q^α)^2)) ≤ 2^4*(max (b*L) (a^3*L)) := by
  let e := min (β) (α*2)
  have hqe : q^e = min ((q^β)) ((q^α)^2) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=L+6*a*L+3*a^2*L+2*a^3*L)
    (Q:=3*b*L) ?_ ?_ ?_ ?_
  · let W := (a:ℤ)-b
    let S := (b:ℤ)^2+b+1
    have hw : (q:ℤ)^α ∣ W := by
      rw [min_eq_left hc] at hr
      unfold W
      rw [← neg_sub]
      apply dvd_neg.mpr
      rw [← Nat.cast_sub d.hab.le]
      exact_mod_cast hr
    have hs : (q:ℤ)^β ∣ S := by
      have h := d.hB
      unfold row at h
      unfold S
      exact_mod_cast h
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hw hs 0 1 0 i e
        ((T:ℤ)-(T:ℤ)*(b:ℤ)-((q:ℤ)^i)-2*((q:ℤ)^i)*(b:ℤ)-S*(T:ℤ)+2*S*(T:ℤ)*(b:ℤ)-6*W*(T:ℤ)-6*W*(T:ℤ)*(b:ℤ)-6*W*((q:ℤ)^i)+6*W*S*(T:ℤ)-3*W^2*(T:ℤ)+6*W^2*(T:ℤ)*(b:ℤ)+2*W^3*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 2 0 0 i e
        (3*(T:ℤ)-3*(T:ℤ)*(b:ℤ)-3*((q:ℤ)^i)-6*((q:ℤ)^i)*(b:ℤ)-2*W*(T:ℤ)-2*W*(T:ℤ)*(b:ℤ)-2*W*((q:ℤ)^i)) (by unfold e;omega)) using 1
    unfold S W
    ring
  · rw [pow_zero];exact one_dvd _
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      L+6*a*L+3*a^2*L+2*a^3*L ≠
      3*b*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b*L) (a^3*L)
    change (L+6*a*L+3*a^2*L+2*a^3*L)+(3*b*L) ≤ _*M
    have r0 : b*L ≤ M := (le_max_left _ _)
    have r1 : a^3*L ≤ M := (le_max_right _ _)
    have r2 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 1 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r3 : a*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 1 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : a^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 0 0 3 0 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_10_7 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : α ≤ β) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^0*(min ((q^i)) ((q^α)*(q^β)^2)) ≤ 2^6*(max (T^2) (max (a*b*T*L) (a*b^2*L^2))) := by
  let e := min (i) (α+β*2)
  have hqe : q^e = min ((q^i)) ((q^α)*(q^β)^2) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=T^2)
    (Q:=9*L^2+3*T*L+6*b*L^2+8*b*T*L+2*b^2*L^2+9*a*L^2+3*a*T*L+6*a*b*L^2+6*a*b*T*L+3*a*b^2*L^2) ?_ ?_ ?_ ?_
  · let W := (a:ℤ)-b
    let S := (b:ℤ)^2+b+1
    have hw : (q:ℤ)^α ∣ W := by
      rw [min_eq_left hc] at hr
      unfold W
      rw [← neg_sub]
      apply dvd_neg.mpr
      rw [← Nat.cast_sub d.hab.le]
      exact_mod_cast hr
    have hs : (q:ℤ)^β ∣ S := by
      have h := d.hB
      unfold row at h
      unfold S
      exact_mod_cast h
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hw hs 0 0 1 i e
        (3*(T:ℤ)-3*(T:ℤ)*(b:ℤ)-4*((q:ℤ)^i)-7*((q:ℤ)^i)*(b:ℤ)-4*S*(T:ℤ)+4*S*(T:ℤ)*(b:ℤ)-5*S*((q:ℤ)^i)-3*S*((q:ℤ)^i)*(b:ℤ)+4*S^2*(T:ℤ)+6*S^2*(T:ℤ)*(b:ℤ)-3*W*(T:ℤ)-6*W*(T:ℤ)*(b:ℤ)-6*W*((q:ℤ)^i)-3*W*((q:ℤ)^i)*(b:ℤ)-3*W*S*((q:ℤ)^i)+6*W*S^2*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 0 3 0 i e
        ((T:ℤ)^2-3*(T:ℤ)^2*(b:ℤ)-3*W*(T:ℤ)^2) (by unfold e;omega)) (Interpolation.combine hw hs 1 2 0 i e
        (3*(T:ℤ)^2+3*(T:ℤ)^2*(b:ℤ)) (by unfold e;omega))) using 1
    unfold S W
    ring
  · rw [pow_zero];exact one_dvd _
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      T^2 ≠
      9*L^2+3*T*L+6*b*L^2+8*b*T*L+2*b^2*L^2+9*a*L^2+3*a*T*L+6*a*b*L^2+6*a*b*T*L+3*a*b^2*L^2 by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (T^2) (max (a*b*T*L) (a*b^2*L^2))
    change (T^2)+(9*L^2+3*T*L+6*b*L^2+8*b*T*L+2*b^2*L^2+9*a*L^2+3*a*T*L+6*a*b*L^2+6*a*b*T*L+3*a*b^2*L^2) ≤ _*M
    have r0 : T^2 ≤ M := (le_max_left _ _)
    have r1 : a*b*T*L ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a*b^2*L^2 ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 0 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r4 : T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 1 0 0 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r5 : b*L^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 1 0 1 1 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r6 : b*T*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 1 1 1 1 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : b^2*L^2 ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 0 2 0 1 2 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : a*L^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 0 1 1 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r9 : a*T*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 1 1 1 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : a*b*L^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 1 0 1 1 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_10_14 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : α ≤ β) (hb : a ∣ row b) (_ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) ((q^α)^2*(q^β)^2)) ≤ 2^6*(max (b^4*L) (a^2*b*T)) := by
  let e := min (i) (α*2+β*2)
  have hqe : q^e = min ((q^i)) ((q^α)^2*(q^β)^2) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=L+2*b*L+3*b^2*L+2*b^3*L+b^4*L+3*a^2*L+a^2*T+2*a^2*b*L+2*a^2*b*T+a^2*b^2*L)
    (Q:=4*a*L+6*a*b*L+2*a*b*T+4*a*b^2*L+2*a*b^3*L) ?_ ?_ ?_ ?_
  · let W := (a:ℤ)-b
    let S := (b:ℤ)^2+b+1
    have hw : (q:ℤ)^α ∣ W := by
      rw [min_eq_left hc] at hr
      unfold W
      rw [← neg_sub]
      apply dvd_neg.mpr
      rw [← Nat.cast_sub d.hab.le]
      exact_mod_cast hr
    have hs : (q:ℤ)^β ∣ S := by
      have h := d.hB
      unfold row at h
      unfold S
      exact_mod_cast h
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hw hs 0 0 1 i e
        (-1+2*(b:ℤ)+4*W-2*W^2-W^2*(b:ℤ)-W^2*S) (by unfold e;omega)) (Interpolation.combine hw hs 2 2 0 i e
        ((T:ℤ)) (by unfold e;omega)) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 ((L:ℤ)+(b:ℤ)*(L:ℤ)+(b:ℤ)^2*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (-4*(L:ℤ)-6*(b:ℤ)*(L:ℤ)-2*(b:ℤ)*(T:ℤ)-4*(b:ℤ)^2*(L:ℤ)-2*(b:ℤ)^3*(L:ℤ)+3*(a:ℤ)*(L:ℤ)+(a:ℤ)*(T:ℤ)+2*(a:ℤ)*(b:ℤ)*(L:ℤ)+2*(a:ℤ)*(b:ℤ)*(T:ℤ)+(a:ℤ)*(b:ℤ)^2*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      L+2*b*L+3*b^2*L+2*b^3*L+b^4*L+3*a^2*L+a^2*T+2*a^2*b*L+2*a^2*b*T+a^2*b^2*L ≠
      4*a*L+6*a*b*L+2*a*b*T+4*a*b^2*L+2*a*b^3*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^4*L) (a^2*b*T)
    change (L+2*b*L+3*b^2*L+2*b^3*L+b^4*L+3*a^2*L+a^2*T+2*a^2*b*L+2*a^2*b*T+a^2*b^2*L)+(4*a*L+6*a*b*L+2*a*b*T+4*a*b^2*L+2*a*b^3*L) ≤ _*M
    have r0 : b^4*L ≤ M := (le_max_left _ _)
    have r1 : a^2*b*T ≤ M := (le_max_right _ _)
    have r2 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r3 : b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b^3*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 3 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : a*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : a*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : a*b*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 1 1 2 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : a*b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 2 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : a*b^3*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 3 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : a^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : a^2*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 0 1 2 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a^2*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r14 : a^2*b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 2 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_11_9 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : α ≤ β) (_ht : L ≤ T) (h1 : a % 3 = 1) :
    a^0*(min ((q^i)) ((q^α)*(q^β)^2)) ≤ 2^5*(max (b^3*L) (a*b*T)) := by
  let e := min (i) (α+β*2)
  have hqe : q^e = min ((q^i)) ((q^α)*(q^β)^2) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=0)
    (Q:=5*L+T+5*b*L+3*b*T+3*b^2*L+b^3*L+3*a*L+a*T+2*a*b*L+2*a*b*T+a*b^2*L) ?_ ?_ ?_ ?_
  · let W := (a:ℤ)+b+1
    let S := (b:ℤ)^2+b+1
    have hw : (q:ℤ)^α ∣ W := by
      rw [min_eq_left hc] at hr
      unfold W
      exact_mod_cast hr
    have hs : (q:ℤ)^β ∣ S := by
      have h := d.hB
      unfold row at h
      unfold S
      exact_mod_cast h
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hw hs 0 0 1 i e
        (2+2*W+W*(b:ℤ)+W*S) (by unfold e;omega)) (Interpolation.combine hw hs 1 2 0 i e
        (-(T:ℤ)) (by unfold e;omega)) using 1
    unfold S W
    ring
  · rw [pow_zero];exact one_dvd _
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 3)) h
    push_cast at hn
    obtain ⟨_,h₂,h₃,h₄⟩ := d.mod_three
    exact (show ∀ a b T L : ZMod 3, a=1 → b ≠ 0 → T=0 → L ≠ 0 →
      0 ≠
      5*L+T+5*b*L+3*b*T+3*b^2*L+b^3*L+3*a*L+a*T+2*a*b*L+2*a*b*T+a*b^2*L by decide) _ _ _ _ (Interpolation.mod_one h1) h₂ h₃ h₄ hn
  · let M := max (b^3*L) (a*b*T)
    change (0)+(5*L+T+5*b*L+3*b*T+3*b^2*L+b^3*L+3*a*L+a*T+2*a*b*L+2*a*b*T+a*b^2*L) ≤ _*M
    have r0 : b^3*L ≤ M := (le_max_left _ _)
    have r1 : a*b*T ≤ M := (le_max_right _ _)
    have r2 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r3 : T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 0 1 1 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 1 1 1 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : a*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : a*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 1 1 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : a*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : a*b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 2 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_11_19 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : α ≤ β) (hb : a ∣ row b) (_ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) ((q^α)*(q^β))) ≤ 2^4*(max (b^2*L) (max (a^2*T) (a^2*b*L))) := by
  let e := min (i) (α+β)
  have hqe : q^e = min ((q^i)) ((q^α)*(q^β)) := by simp only [e,d.pow_min,pow_add]
  rw [← hqe]
  refine d.finish (P:=a*T+a^2*b*L)
    (Q:=3*L+3*b*L+3*b^2*L+a*b*L+a^2*T) ?_ ?_ ?_ ?_
  · let W := (a:ℤ)+b+1
    let S := (b:ℤ)^2+b+1
    have hw : (q:ℤ)^α ∣ W := by
      rw [min_eq_left hc] at hr
      unfold W
      exact_mod_cast hr
    have hs : (q:ℤ)^β ∣ S := by
      have h := d.hB
      unfold row at h
      unfold S
      exact_mod_cast h
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hw hs 0 0 1 i e
        (2+(b:ℤ)+S-S*(b:ℤ)-2*W+W*(b:ℤ)+2*W*S-W^2*(b:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 0 2 0 i e
        (-2*(T:ℤ)+(T:ℤ)*(b:ℤ)-2*W*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 1 1 0 i e
        (5*(T:ℤ)+(T:ℤ)*(b:ℤ)-W*(T:ℤ)+W*(T:ℤ)*(b:ℤ)) (by unfold e;omega))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (-3*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) ((T:ℤ)-(b:ℤ)*(L:ℤ)-(a:ℤ)*(T:ℤ)+(a:ℤ)*(b:ℤ)*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      a*T+a^2*b*L ≠
      3*L+3*b*L+3*b^2*L+a*b*L+a^2*T by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^2*L) (max (a^2*T) (a^2*b*L))
    change (a*T+a^2*b*L)+(3*L+3*b*L+3*b^2*L+a*b*L+a^2*T) ≤ _*M
    have r0 : b^2*L ≤ M := (le_max_left _ _)
    have r1 : a^2*T ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a^2*b*L ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : a*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 1 2 0 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : a*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_11_20 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : α ≤ β) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^0*(min ((q^i)) ((q^β)^2)) ≤ 2^4*(max (T^2) (b*T*L)) := by
  let e := min (i) (β*2)
  have hqe : q^e = min ((q^i)) ((q^β)^2) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=3*L^2+T*L+2*b*L^2+4*b*T*L)
    (Q:=T^2) ?_ ?_ ?_ ?_
  · let W := (a:ℤ)+b+1
    let S := (b:ℤ)^2+b+1
    have hw : (q:ℤ)^α ∣ W := by
      rw [min_eq_left hc] at hr
      unfold W
      exact_mod_cast hr
    have hs : (q:ℤ)^β ∣ S := by
      have h := d.hB
      unfold row at h
      unfold S
      exact_mod_cast h
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hw hs 0 0 1 i e
        ((T:ℤ)+2*(T:ℤ)*(b:ℤ)+3*((q:ℤ)^i)+2*((q:ℤ)^i)*(b:ℤ)-2*S*(T:ℤ)-4*S*(T:ℤ)*(b:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 0 2 0 i e
        (-(T:ℤ)^2+2*(T:ℤ)^2*(b:ℤ)) (by unfold e;omega)) using 1
    unfold S W
    ring
  · rw [pow_zero];exact one_dvd _
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      3*L^2+T*L+2*b*L^2+4*b*T*L ≠
      T^2 by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (T^2) (b*T*L)
    change (3*L^2+T*L+2*b*L^2+4*b*T*L)+(T^2) ≤ _*M
    have r0 : T^2 ≤ M := (le_max_left _ _)
    have r1 : b*T*L ≤ M := (le_max_right _ _)
    have r2 : L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 0 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r3 : T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 1 0 0 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r4 : b*L^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 1 0 0 1 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    linarith only [r0,r1,r2,r3,r4,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_11_21 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : α ≤ β) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^0*(min ((q^i)) (min ((q^β)^2) ((q^α)^3))) ≤ 2^4*(max (a^2*T) (a^2*b*L)) := by
  let e := min (i) (min (β*2) (α*3))
  have hqe : q^e = min ((q^i)) (min ((q^β)^2) ((q^α)^3)) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=a*T+2*a*b*L+3*a^2*L+a^2*T+2*a^2*b*L+a^3*L)
    (Q:=L) ?_ ?_ ?_ ?_
  · let W := (a:ℤ)+b+1
    let S := (b:ℤ)^2+b+1
    have hw : (q:ℤ)^α ∣ W := by
      rw [min_eq_left hc] at hr
      unfold W
      exact_mod_cast hr
    have hs : (q:ℤ)^β ∣ S := by
      have h := d.hB
      unfold row at h
      unfold S
      exact_mod_cast h
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hw hs 0 0 1 i e
        (-(b:ℤ)-S-S*(b:ℤ)+2*W+W*(b:ℤ)+W*S+W^2*(b:ℤ)-W^3) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 0 2 0 i e
        ((T:ℤ)*(b:ℤ)-W*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 2 1 0 i e
        ((T:ℤ)-(T:ℤ)*(b:ℤ)+W*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 3 0 0 i e
        (-(T:ℤ)-(T:ℤ)*(b:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · rw [pow_zero];exact one_dvd _
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      a*T+2*a*b*L+3*a^2*L+a^2*T+2*a^2*b*L+a^3*L ≠
      L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (a^2*T) (a^2*b*L)
    change (a*T+2*a*b*L+3*a^2*L+a^2*T+2*a^2*b*L+a^3*L)+(L) ≤ _*M
    have r0 : a^2*T ≤ M := (le_max_left _ _)
    have r1 : a^2*b*L ≤ M := (le_max_right _ _)
    have r2 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 2 0 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r3 : a*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 1 2 0 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : a*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 1 0 2 1 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : a^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 2 0 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r6 : a^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 0 0 2 1 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_11_22 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : α ≤ β) (ht : L ≤ T) (h1 : a % 3 = 1) :
    a^0*(min ((q^i)) ((q^β)^3)) ≤ 2^5*(max (b*T^2) (b^2*L^2)) := by
  let e := min (i) (β*3)
  have hqe : q^e = min ((q^i)) ((q^β)^3) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=6*L^2+6*T*L+T^2+3*b*L^2+7*b*T*L+3*b*T^2+b^2*L^2)
    (Q:=0) ?_ ?_ ?_ ?_
  · let W := (a:ℤ)+b+1
    let S := (b:ℤ)^2+b+1
    have hw : (q:ℤ)^α ∣ W := by
      rw [min_eq_left hc] at hr
      unfold W
      exact_mod_cast hr
    have hs : (q:ℤ)^β ∣ S := by
      have h := d.hB
      unfold row at h
      unfold S
      exact_mod_cast h
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hw hs 0 0 1 i e
        (3*(T:ℤ)*(b:ℤ)+5*((q:ℤ)^i)+2*((q:ℤ)^i)*(b:ℤ)-4*S*(T:ℤ)-2*S*(T:ℤ)*(b:ℤ)+S*((q:ℤ)^i)-2*S^2*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 0 3 0 i e
        ((T:ℤ)^2) (by unfold e;omega)) using 1
    unfold S W
    ring
  · rw [pow_zero];exact one_dvd _
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 3)) h
    push_cast at hn
    obtain ⟨_,h₂,h₃,h₄⟩ := d.mod_three
    exact (show ∀ a b T L : ZMod 3, a=1 → b ≠ 0 → T=0 → L ≠ 0 →
      6*L^2+6*T*L+T^2+3*b*L^2+7*b*T*L+3*b*T^2+b^2*L^2 ≠
      0 by decide) _ _ _ _ (Interpolation.mod_one h1) h₂ h₃ h₄ hn
  · let M := max (b*T^2) (b^2*L^2)
    change (6*L^2+6*T*L+T^2+3*b*L^2+7*b*T*L+3*b*T^2+b^2*L^2)+(0) ≤ _*M
    have r0 : b*T^2 ≤ M := (le_max_left _ _)
    have r1 : b^2*L^2 ≤ M := (le_max_right _ _)
    have r2 : L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 1 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r3 : T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 1 0 1 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r4 : T^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 2 0 1 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 1 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r6 : b*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 1 0 1 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    linarith only [r0,r1,r2,r3,r4,r5,r6,Nat.zero_le M]

end AtBC

end RedBOneOutsideHighValuationAux
