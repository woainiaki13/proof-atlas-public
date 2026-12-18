import Conjectures.OddPerfect.RedBOneOutsideHighValuation.BCPoly0

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace AtBC

set_option maxHeartbeats 3500000 in
lemma bc_01_18 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (ht : L ≤ T) (h1 : a % 3 = 1) :
    a^0*(min ((q^i)) ((q^β)^3)) ≤ 2^3*(max (a*b*T) (a^3*b*L)) := by
  let e := min (i) (β*3)
  have hqe : q^e = min ((q^i)) ((q^β)^3) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=T+3*a^2*L)
    (Q:=3*a*b*T+a^3*b*L) ?_ ?_ ?_ ?_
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
        (2+2*(a:ℤ)+W-S+S*(a:ℤ)-S*W+S*W*(a:ℤ)-S^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 3 0 i e
        (-(T:ℤ)+S*(T:ℤ)-S*(T:ℤ)*(a:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 2 0 i e
        (-3*(T:ℤ)-3*(T:ℤ)*(a:ℤ)+3*S*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 2 1 0 i e
        (-3*(T:ℤ)*(a:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 3 0 0 i e
        ((T:ℤ)) (by unfold e;omega))))) using 1
    unfold S W
    ring
  · rw [pow_zero];exact one_dvd _
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 3)) h
    push_cast at hn
    obtain ⟨_,h₂,h₃,h₄⟩ := d.mod_three
    exact (show ∀ a b T L : ZMod 3, a=1 → b ≠ 0 → T=0 → L ≠ 0 →
      T+3*a^2*L ≠
      3*a*b*T+a^3*b*L by decide) _ _ _ _ (Interpolation.mod_one h1) h₂ h₃ h₄ hn
  · let M := max (a*b*T) (a^3*b*L)
    change (T+3*a^2*L)+(3*a*b*T+a^3*b*L) ≤ _*M
    have r0 : a*b*T ≤ M := (le_max_left _ _)
    have r1 : a^3*b*L ≤ M := (le_max_right _ _)
    have r2 : T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 1 1 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r3 : a^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 1 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    linarith only [r0,r1,r2,r3,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_20 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (hb : a ∣ row b) (_ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) ((q^β)^2)) ≤ 2^4*(max (b^2*L) (max (a*T) (a^2*b*L))) := by
  let e := min (i) (β*2)
  have hqe : q^e = min ((q^i)) ((q^β)^2) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=2*L+2*b*L+2*b^2*L)
    (Q:=a*T+2*a^2*L+2*a^2*b*L+a^3*L) ?_ ?_ ?_ ?_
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
        (-1+2*W*(a:ℤ)-2*W^2-S-S*(a:ℤ)+2*S*W) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 2 0 i e
        (-3*(T:ℤ)+2*(T:ℤ)*(a:ℤ)-4*W*(T:ℤ)-6*W*(T:ℤ)*(a:ℤ)+2*W^2*(T:ℤ)+11*S*(T:ℤ)+5*S*(T:ℤ)*(a:ℤ)-2*S*W*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 1 0 i e
        (-2*(T:ℤ)-6*(T:ℤ)*(a:ℤ)-4*S*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (2*(T:ℤ)+(T:ℤ)*(a:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (2*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (-(T:ℤ)-2*(a:ℤ)*(L:ℤ)-2*(a:ℤ)*(b:ℤ)*(L:ℤ)-(a:ℤ)^2*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      2*L+2*b*L+2*b^2*L ≠
      a*T+2*a^2*L+2*a^2*b*L+a^3*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^2*L) (max (a*T) (a^2*b*L))
    change (2*L+2*b*L+2*b^2*L)+(a*T+2*a^2*L+2*a^2*b*L+a^3*L) ≤ _*M
    have r0 : b^2*L ≤ M := (le_max_left _ _)
    have r1 : a*T ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a^2*b*L ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : a^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : a^3*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 3 0 0 2 1 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_26 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) ((q^β)^3)) ≤ 2^8*(max (a*b*T*L) (max (a*b^2*L^2) (a^2*T^2))) := by
  let e := min (i) (β*3)
  have hqe : q^e = min ((q^i)) ((q^β)^3) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=12*L^2+12*b*L^2+12*b^2*L^2+21*a*L^2+30*a*b*L^2+10*a*b*T*L+13*a*b^2*L^2+3*a^2*L^2+3*a^2*T^2+6*a^2*b*L^2)
    (Q:=9*a*T*L+2*a*T^2+3*a^2*T*L) ?_ ?_ ?_ ?_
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
        (9*(T:ℤ)+14*((q:ℤ)^i)+11*((q:ℤ)^i)*(a:ℤ)+12*W*(T:ℤ)+30*W*(T:ℤ)*(a:ℤ)+8*W*((q:ℤ)^i)+30*W^2*(T:ℤ)+12*W^2*(T:ℤ)*(a:ℤ)+12*W^2*((q:ℤ)^i)+13*W^2*((q:ℤ)^i)*(a:ℤ)-20*W^3*(T:ℤ)+48*W^3*(T:ℤ)*(a:ℤ)-24*W^4*(T:ℤ)-26*W^4*(T:ℤ)*(a:ℤ)-23*S*(T:ℤ)-4*S*(T:ℤ)*(a:ℤ)-2*S*((q:ℤ)^i)+7*S*((q:ℤ)^i)*(a:ℤ)-8*S*W*(T:ℤ)+32*S*W*(T:ℤ)*(a:ℤ)-20*S*W*((q:ℤ)^i)-126*S*W^2*(T:ℤ)-120*S*W^2*(T:ℤ)*(a:ℤ)+92*S*W^3*(T:ℤ)-10*S^2*(T:ℤ)-14*S^2*(T:ℤ)*(a:ℤ)+68*S^2*W*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 3 0 i e
        (36*(T:ℤ)^2+54*(T:ℤ)^2*(a:ℤ)-96*W*(T:ℤ)^2-27*W*(T:ℤ)^2*(a:ℤ)+12*W^2*(T:ℤ)^2-48*W^2*(T:ℤ)^2*(a:ℤ)+12*W^3*(T:ℤ)^2+13*W^3*(T:ℤ)^2*(a:ℤ)-4*S*(T:ℤ)^2-212*S*(T:ℤ)^2*(a:ℤ)+228*S*W*(T:ℤ)^2+165*S*W*(T:ℤ)^2*(a:ℤ)-72*S*W^2*(T:ℤ)^2-200*S^2*(T:ℤ)^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 2 0 i e
        (-96*(T:ℤ)^2-9*(T:ℤ)^2*(a:ℤ)+228*S*(T:ℤ)^2+135*S*(T:ℤ)^2*(a:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 2 1 0 i e
        (-12*(T:ℤ)^2-60*(T:ℤ)^2*(a:ℤ)-48*S*(T:ℤ)^2) (by unfold e;omega)) (Interpolation.combine hs hw 3 0 0 i e
        (12*(T:ℤ)^2+7*(T:ℤ)^2*(a:ℤ)) (by unfold e;omega))))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (12*(L:ℤ)^2)) (dvd_mul_right ((a:ℤ)^1) (21*(L:ℤ)^2-9*(T:ℤ)*(L:ℤ)-2*(T:ℤ)^2+30*(b:ℤ)*(L:ℤ)^2+10*(b:ℤ)*(T:ℤ)*(L:ℤ)+13*(b:ℤ)^2*(L:ℤ)^2+3*(a:ℤ)*(L:ℤ)^2-3*(a:ℤ)*(T:ℤ)*(L:ℤ)+3*(a:ℤ)*(T:ℤ)^2+6*(a:ℤ)*(b:ℤ)*(L:ℤ)^2)) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      12*L^2+12*b*L^2+12*b^2*L^2+21*a*L^2+30*a*b*L^2+10*a*b*T*L+13*a*b^2*L^2+3*a^2*L^2+3*a^2*T^2+6*a^2*b*L^2 ≠
      9*a*T*L+2*a*T^2+3*a^2*T*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (a*b*T*L) (max (a*b^2*L^2) (a^2*T^2))
    change (12*L^2+12*b*L^2+12*b^2*L^2+21*a*L^2+30*a*b*L^2+10*a*b*T*L+13*a*b^2*L^2+3*a^2*L^2+3*a^2*T^2+6*a^2*b*L^2)+(9*a*T*L+2*a*T^2+3*a^2*T*L) ≤ _*M
    have r0 : a*b*T*L ≤ M := (le_max_left _ _)
    have r1 : a*b^2*L^2 ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a^2*T^2 ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 1 1 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r4 : b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 1 1 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r5 : b^2*L^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 2 0 1 2 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : a*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 1 1 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r7 : a*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 1 1 1 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : a*T^2 ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 1 0 2 2 0 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : a*b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 1 1 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r10 : a^2*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 1 1 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r11 : a^2*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 1 1 1 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : a^2*b*L^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 1 0 1 2 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_31 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) ((q^β)^3)) ≤ 2^6*(max (b^2*T*L) (a*b*T^2)) := by
  let e := min (i) (β*3)
  have hqe : q^e = min ((q^i)) ((q^β)^3) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=5*a*L^2+7*a*T*L+3*a*T^2+3*a*b*L^2+7*a*b*T*L+5*a*b*T^2+a^2*L^2+a^2*T*L+a^2*T^2)
    (Q:=2*T*L+2*b*T*L+2*b^2*T*L) ?_ ?_ ?_ ?_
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
        (2*(T:ℤ)-2*(T:ℤ)*(a:ℤ)+2*((q:ℤ)^i)+4*((q:ℤ)^i)*(a:ℤ)-4*W*(T:ℤ)+3*W*(T:ℤ)*(a:ℤ)+3*W*((q:ℤ)^i)*(a:ℤ)-14*W^2*(T:ℤ)-8*W^2*(T:ℤ)*(a:ℤ)-6*W^3*(T:ℤ)*(a:ℤ)-4*S*(T:ℤ)-4*S*(T:ℤ)*(a:ℤ)-2*S*((q:ℤ)^i)+2*S*W*(T:ℤ)-14*S*W*(T:ℤ)*(a:ℤ)+16*S*W^2*(T:ℤ)+4*S^2*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 3 0 i e
        (-4*(T:ℤ)^2-11*(T:ℤ)^2*(a:ℤ)+12*W*(T:ℤ)^2+4*W*(T:ℤ)^2*(a:ℤ)+3*W^2*(T:ℤ)^2*(a:ℤ)+10*S*(T:ℤ)^2+26*S*(T:ℤ)^2*(a:ℤ)-14*S*W*(T:ℤ)^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 2 0 i e
        (16*(T:ℤ)^2-24*S*(T:ℤ)^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 2 1 0 i e
        (6*(T:ℤ)^2+11*(T:ℤ)^2*(a:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 3 0 0 i e
        (-2*(T:ℤ)^2) (by unfold e;omega))))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (-2*(T:ℤ)*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (5*(L:ℤ)^2+7*(T:ℤ)*(L:ℤ)+3*(T:ℤ)^2+3*(b:ℤ)*(L:ℤ)^2+7*(b:ℤ)*(T:ℤ)*(L:ℤ)+5*(b:ℤ)*(T:ℤ)^2+(a:ℤ)*(L:ℤ)^2+(a:ℤ)*(T:ℤ)*(L:ℤ)+(a:ℤ)*(T:ℤ)^2)) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      5*a*L^2+7*a*T*L+3*a*T^2+3*a*b*L^2+7*a*b*T*L+5*a*b*T^2+a^2*L^2+a^2*T*L+a^2*T^2 ≠
      2*T*L+2*b*T*L+2*b^2*T*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^2*T*L) (a*b*T^2)
    change (5*a*L^2+7*a*T*L+3*a*T^2+3*a*b*L^2+7*a*b*T*L+5*a*b*T^2+a^2*L^2+a^2*T*L+a^2*T^2)+(2*T*L+2*b*T*L+2*b^2*T*L) ≤ _*M
    have r0 : b^2*T*L ≤ M := (le_max_left _ _)
    have r1 : a*b*T^2 ≤ M := (le_max_right _ _)
    have r2 : T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 1 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r3 : b*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 1 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : a*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r5 : a*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 1 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : a*T^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 2 1 1 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : a*b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r8 : a*b*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 1 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : a^2*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r10 : a^2*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 1 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : a^2*T^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 0 2 1 1 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_33 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) ((q^β)^2)) ≤ 2^5*(max (b^2*L^2) (a*T^2)) := by
  let e := min (i) (β*2)
  have hqe : q^e = min ((q^i)) ((q^β)^2) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=a*L^2+3*a*T*L+a*T^2)
    (Q:=4*L^2+4*b*L^2+4*b^2*L^2+2*a*b*L^2) ?_ ?_ ?_ ?_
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
        (2*(T:ℤ)+3*(T:ℤ)*(a:ℤ)-2*((q:ℤ)^i)+((q:ℤ)^i)*(a:ℤ)-4*W*(T:ℤ)*(a:ℤ)+4*W*((q:ℤ)^i)+6*W*((q:ℤ)^i)*(a:ℤ)-4*W^2*(T:ℤ)+22*W^2*(T:ℤ)*(a:ℤ)-4*W^2*((q:ℤ)^i)-24*W^3*(T:ℤ)-28*W^3*(T:ℤ)*(a:ℤ)+8*W^4*(T:ℤ)+2*S*(T:ℤ)+2*S*(T:ℤ)*(a:ℤ)-2*S*((q:ℤ)^i)-24*S*W*(T:ℤ)-20*S*W*(T:ℤ)*(a:ℤ)+36*S*W^2*(T:ℤ)+4*S^2*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 2 0 i e
        (14*(T:ℤ)^2+13*(T:ℤ)^2*(a:ℤ)-40*W*(T:ℤ)^2-4*W*(T:ℤ)^2*(a:ℤ)+6*W^2*(T:ℤ)^2-39*W^2*(T:ℤ)^2*(a:ℤ)+20*W^3*(T:ℤ)^2+22*W^3*(T:ℤ)^2*(a:ℤ)-4*W^4*(T:ℤ)^2-18*S*(T:ℤ)^2-54*S*(T:ℤ)^2*(a:ℤ)+96*S*W*(T:ℤ)^2+60*S*W*(T:ℤ)^2*(a:ℤ)-50*S*W^2*(T:ℤ)^2-40*S^2*(T:ℤ)^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 1 0 i e
        (-8*(T:ℤ)^2+6*(T:ℤ)^2*(a:ℤ)+28*S*(T:ℤ)^2+14*S*(T:ℤ)^2*(a:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (-2*(T:ℤ)^2-3*(T:ℤ)^2*(a:ℤ)-2*S*(T:ℤ)^2) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (-4*(L:ℤ)^2)) (dvd_mul_right ((a:ℤ)^1) ((L:ℤ)^2+3*(T:ℤ)*(L:ℤ)+(T:ℤ)^2-2*(b:ℤ)*(L:ℤ)^2)) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      a*L^2+3*a*T*L+a*T^2 ≠
      4*L^2+4*b*L^2+4*b^2*L^2+2*a*b*L^2 by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^2*L^2) (a*T^2)
    change (a*L^2+3*a*T*L+a*T^2)+(4*L^2+4*b*L^2+4*b^2*L^2+2*a*b*L^2) ≤ _*M
    have r0 : b^2*L^2 ≤ M := (le_max_left _ _)
    have r1 : a*T^2 ≤ M := (le_max_right _ _)
    have r2 : L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 2 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r3 : b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 2 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : a*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 2 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : a*T*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 1 1 0 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r6 : a*b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 2 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_34 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^0*(min ((q^i)) ((q^β)^2)) ≤ 2^5*(max (b*T) (a^2*L)) := by
  let e := min (i) (β*2)
  have hqe : q^e = min ((q^i)) ((q^β)^2) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=0)
    (Q:=4*L+3*T+2*b*L+4*b*T+2*a*L+2*a*T+a^2*L) ?_ ?_ ?_ ?_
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
        (1-(a:ℤ)+2*W+S) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 2 0 i e
        (3*(T:ℤ)+5*(T:ℤ)*(a:ℤ)-2*W*(T:ℤ)-S*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 1 0 i e
        (-2*(T:ℤ)+2*(T:ℤ)*(a:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (-(T:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · rw [pow_zero];exact one_dvd _
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      0 ≠
      4*L+3*T+2*b*L+4*b*T+2*a*L+2*a*T+a^2*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b*T) (a^2*L)
    change (0)+(4*L+3*T+2*b*L+4*b*T+2*a*L+2*a*T+a^2*L) ≤ _*M
    have r0 : b*T ≤ M := (le_max_left _ _)
    have r1 : a^2*L ≤ M := (le_max_right _ _)
    have r2 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r3 : T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 1 0 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r5 : a*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r6 : a*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 1 0 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_35 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^3) ((q^α)*(q^β)))) ≤ 2^4*(max (b^2*T) (a*b^2*L)) := by
  let e := min (i) (min (β*3) (α+β))
  have hqe : q^e = min ((q^i)) (min ((q^β)^3) ((q^α)*(q^β))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=L+b*L+b^2*L+3*a*L+3*a*b*L+2*a*b*T+a*b^2*L)
    (Q:=T+b*T+b^2*T) ?_ ?_ ?_ ?_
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
        (-2-2*(a:ℤ)-W-W*(a:ℤ)-W^2-W^2*(a:ℤ)+S-S*(a:ℤ)+2*S*W) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 3 0 i e
        ((T:ℤ)-(T:ℤ)*(a:ℤ)+W*(T:ℤ)+W*(T:ℤ)*(a:ℤ)-4*S*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 1 0 i e
        (2*(T:ℤ)+(T:ℤ)*(a:ℤ)+3*W*(T:ℤ)+6*W*(T:ℤ)*(a:ℤ)-4*S*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        ((T:ℤ)*(a:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 ((L:ℤ)-(T:ℤ))) (dvd_mul_right ((a:ℤ)^1) (3*(L:ℤ)+3*(b:ℤ)*(L:ℤ)+2*(b:ℤ)*(T:ℤ)+(b:ℤ)^2*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 3)) h
    push_cast at hn
    obtain ⟨_,h₂,h₃,h₄⟩ := d.mod_three
    exact (show ∀ a b T L : ZMod 3, a=1 → b ≠ 0 → T=0 → L ≠ 0 →
      L+b*L+b^2*L+3*a*L+3*a*b*L+2*a*b*T+a*b^2*L ≠
      T+b*T+b^2*T by decide) _ _ _ _ (Interpolation.mod_one h1) h₂ h₃ h₄ hn
  · let M := max (b^2*T) (a*b^2*L)
    change (L+b*L+b^2*L+3*a*L+3*a*b*L+2*a*b*T+a*b^2*L)+(T+b*T+b^2*T) ≤ _*M
    have r0 : b^2*T ≤ M := (le_max_left _ _)
    have r1 : a*b^2*L ≤ M := (le_max_right _ _)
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
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_37 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^3) ((q^α)^2))) ≤ 2^7*(max (b^2*T) (a*b^2*L)) := by
  let e := min (i) (min (β*3) (α*2))
  have hqe : q^e = min ((q^i)) (min ((q^β)^3) ((q^α)^2)) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=2*L+T+2*b*L+b*T+2*b^2*L+b^2*T+15*a*L+6*a*T+18*a*b*L+8*a*b*T+7*a*b^2*L+18*a^2*L+5*a^2*T+13*a^2*b*L+9*a^3*L)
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
        (-2-3*(a:ℤ)+W-W*(a:ℤ)-2*W^2-7*W^2*(a:ℤ)-3*S*(a:ℤ)+S*W) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 3 0 i e
        (9*(T:ℤ)-3*(T:ℤ)*(a:ℤ)+2*W*(T:ℤ)+7*W*(T:ℤ)*(a:ℤ)-15*S*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 2 0 i e
        (9*(T:ℤ)+12*(T:ℤ)*(a:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (3*(T:ℤ)+3*(T:ℤ)*(a:ℤ)-7*W*(T:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (2*(L:ℤ)+(T:ℤ))) (dvd_mul_right ((a:ℤ)^1) (15*(L:ℤ)+6*(T:ℤ)+18*(b:ℤ)*(L:ℤ)+8*(b:ℤ)*(T:ℤ)+7*(b:ℤ)^2*(L:ℤ)+18*(a:ℤ)*(L:ℤ)+5*(a:ℤ)*(T:ℤ)+13*(a:ℤ)*(b:ℤ)*(L:ℤ)+9*(a:ℤ)^2*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 3)) h
    push_cast at hn
    obtain ⟨_,h₂,h₃,h₄⟩ := d.mod_three
    exact (show ∀ a b T L : ZMod 3, a=1 → b ≠ 0 → T=0 → L ≠ 0 →
      2*L+T+2*b*L+b*T+2*b^2*L+b^2*T+15*a*L+6*a*T+18*a*b*L+8*a*b*T+7*a*b^2*L+18*a^2*L+5*a^2*T+13*a^2*b*L+9*a^3*L ≠
      0 by decide) _ _ _ _ (Interpolation.mod_one h1) h₂ h₃ h₄ hn
  · let M := max (b^2*T) (a*b^2*L)
    change (2*L+T+2*b*L+b*T+2*b^2*L+b^2*T+15*a*L+6*a*T+18*a*b*L+8*a*b*T+7*a*b^2*L+18*a^2*L+5*a^2*T+13*a^2*b*L+9*a^3*L)+(0) ≤ _*M
    have r0 : b^2*T ≤ M := (le_max_left _ _)
    have r1 : a*b^2*L ≤ M := (le_max_right _ _)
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
    have r8 : a*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : a*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r10 : a*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : a^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r12 : a^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a^2*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 1 0 1 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r14 : a^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 0 0 1 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_39 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (h1 : a % 3 = 1) :
    a^1*(min ((q^i)^2) (min ((q^β)*(q^i)) (min ((q^β)^4) ((q^α)*(q^β)^2)))) ≤ 2^8*(max (b^3*L^2) (max (a*b*T^2) (a*b^2*T*L))) := by
  let e := min (i*2) (min (β+i) (min (β*4) (α+β*2)))
  have hqe : q^e = min ((q^i)^2) (min ((q^β)*(q^i)) (min ((q^β)^4) ((q^α)*(q^β)^2))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=12*L^2+19*b*L^2+19*b^2*L^2+7*b^3*L^2+6*a*L^2+17*a*b*L^2+14*a*b^2*L^2+6*a^2*b*L^2)
    (Q:=T*L+b*T*L+b^2*T*L+17*a*T*L+3*a*T^2+11*a*b*T*L+5*a*b*T^2+a*b^2*T*L+6*a^2*T*L) ?_ ?_ ?_ ?_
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
        (3-2*(a:ℤ)+3*W-6*W*(a:ℤ)-2*W^2-7*W^2*(a:ℤ)+7*W^3+2*S+S*(a:ℤ)-S*W) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 1 1 i e
        (9*(T:ℤ)+3*(T:ℤ)*(a:ℤ)+17*W*(T:ℤ)+7*W*(T:ℤ)*(a:ℤ)+14*W^2*(T:ℤ)-10*W^2*(T:ℤ)*(a:ℤ)+32*W^3*(T:ℤ)+42*W^3*(T:ℤ)*(a:ℤ)-14*W^4*(T:ℤ)+22*S*(T:ℤ)*(a:ℤ)-14*S*W*(T:ℤ)+8*S*W*(T:ℤ)*(a:ℤ)-40*S*W^2*(T:ℤ)+6*S^2*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 4 0 i e
        (36*(T:ℤ)^2+15*(T:ℤ)^2*(a:ℤ)-17*W*(T:ℤ)^2+44*W*(T:ℤ)^2*(a:ℤ)-30*W^2*(T:ℤ)^2-35*W^2*(T:ℤ)^2*(a:ℤ)+7*W^3*(T:ℤ)^2-80*S*(T:ℤ)^2-65*S*(T:ℤ)^2*(a:ℤ)+69*S*W*(T:ℤ)^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 0 1 i e
        (-3*(T:ℤ)+3*(T:ℤ)*(a:ℤ)-6*S*(T:ℤ)-2*S*(T:ℤ)*(a:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 2 0 i e
        (-18*(T:ℤ)^2+3*(T:ℤ)^2*(a:ℤ)-15*W*(T:ℤ)^2+34*S*(T:ℤ)^2+3*S*(T:ℤ)^2*(a:ℤ)+25*S*W*(T:ℤ)^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 2 1 0 i e
        (-10*(T:ℤ)^2-20*(T:ℤ)^2*(a:ℤ)-5*S*(T:ℤ)^2) (by unfold e;omega)) (Interpolation.combine hs hw 3 0 0 i e
        (4*(T:ℤ)^2+(T:ℤ)^2*(a:ℤ)) (by unfold e;omega))))))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (12*(L:ℤ)^2-(T:ℤ)*(L:ℤ)+7*(b:ℤ)*(L:ℤ)^2)) (dvd_mul_right ((a:ℤ)^1) (6*(L:ℤ)^2-17*(T:ℤ)*(L:ℤ)-3*(T:ℤ)^2+17*(b:ℤ)*(L:ℤ)^2-11*(b:ℤ)*(T:ℤ)*(L:ℤ)-5*(b:ℤ)*(T:ℤ)^2+14*(b:ℤ)^2*(L:ℤ)^2-(b:ℤ)^2*(T:ℤ)*(L:ℤ)-6*(a:ℤ)*(T:ℤ)*(L:ℤ)+6*(a:ℤ)*(b:ℤ)*(L:ℤ)^2)) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 3)) h
    push_cast at hn
    obtain ⟨_,h₂,h₃,h₄⟩ := d.mod_three
    exact (show ∀ a b T L : ZMod 3, a=1 → b ≠ 0 → T=0 → L ≠ 0 →
      12*L^2+19*b*L^2+19*b^2*L^2+7*b^3*L^2+6*a*L^2+17*a*b*L^2+14*a*b^2*L^2+6*a^2*b*L^2 ≠
      T*L+b*T*L+b^2*T*L+17*a*T*L+3*a*T^2+11*a*b*T*L+5*a*b*T^2+a*b^2*T*L+6*a^2*T*L by decide) _ _ _ _ (Interpolation.mod_one h1) h₂ h₃ h₄ hn
  · let M := max (b^3*L^2) (max (a*b*T^2) (a*b^2*T*L))
    change (12*L^2+19*b*L^2+19*b^2*L^2+7*b^3*L^2+6*a*L^2+17*a*b*L^2+14*a*b^2*L^2+6*a^2*b*L^2)+(T*L+b*T*L+b^2*T*L+17*a*T*L+3*a*T^2+11*a*b*T*L+5*a*b*T^2+a*b^2*T*L+6*a^2*T*L) ≤ _*M
    have r0 : b^3*L^2 ≤ M := (le_max_left _ _)
    have r1 : a*b*T^2 ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a*b^2*T*L ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : T*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 0 1 1 1 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r5 : b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : b*T*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 1 1 1 1 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r7 : b^2*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 0 0 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : b^2*T*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 0 2 1 1 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : a*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : a*T*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 1 1 1 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r11 : a*T^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 2 1 1 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : a*b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a*b*T*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 1 1 1 1 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r14 : a*b^2*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 2 0 0 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r15 : a^2*T*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 0 1 1 1 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r16 : a^2*b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 0 0 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_0 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (ht : L ≤ T) (h1 : a % 3 = 1) :
    a^0*(min ((q^i)) ((q^β))) ≤ 2^2*(max (T) (a*L)) := by
  let e := min (i) (β)
  have hqe : q^e = min ((q^i)) ((q^β)) := by simp only [e,d.pow_min]
  rw [← hqe]
  refine d.finish (P:=L+T+a*L)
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
        (-1-(a:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 1 0 i e
        (-2*(T:ℤ)*(a:ℤ)+W*(T:ℤ)+W*(T:ℤ)*(a:ℤ)-2*S*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 1 0 0 i e
        (2*(T:ℤ)+(T:ℤ)*(a:ℤ)) (by unfold e;omega))) using 1
    unfold S W
    ring
  · rw [pow_zero];exact one_dvd _
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 3)) h
    push_cast at hn
    obtain ⟨_,h₂,h₃,h₄⟩ := d.mod_three
    exact (show ∀ a b T L : ZMod 3, a=1 → b ≠ 0 → T=0 → L ≠ 0 →
      L+T+a*L ≠
      0 by decide) _ _ _ _ (Interpolation.mod_one h1) h₂ h₃ h₄ hn
  · let M := max (T) (a*L)
    change (L+T+a*L)+(0) ≤ _*M
    have r0 : T ≤ M := (le_max_left _ _)
    have r1 : a*L ≤ M := (le_max_right _ _)
    have r2 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 0 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    linarith only [r0,r1,r2,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_2 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (hb : a ∣ row b) (_ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^3) ((q^α)*(q^β)))) ≤ 2^7*(max (b^3*L) (a*T)) := by
  let e := min (i) (min (β*3) (α+β))
  have hqe : q^e = min ((q^i)) (min ((q^β)^3) ((q^α)*(q^β))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=7*L+12*b*L+12*b^2*L+5*b^3*L+12*a*L+19*a*b*L+12*a*b^2*L+12*a^2*L+12*a^2*b*L+6*a^3*L)
    (Q:=a*T) ?_ ?_ ?_ ?_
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
        (-1+2*W*(a:ℤ)+3*W^2+3*W^2*(a:ℤ)-5*W^3-S-S*(a:ℤ)-3*S*W) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 3 0 i e
        (9*(T:ℤ)*(a:ℤ)-13*W*(T:ℤ)-13*W*(T:ℤ)*(a:ℤ)+5*W^2*(T:ℤ)+14*S*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 1 0 i e
        (-2*(T:ℤ)-(T:ℤ)*(a:ℤ)-7*W*(T:ℤ)-8*W*(T:ℤ)*(a:ℤ)+S*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (2*(T:ℤ)+(T:ℤ)*(a:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (7*(L:ℤ)+5*(b:ℤ)*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (12*(L:ℤ)-(T:ℤ)+19*(b:ℤ)*(L:ℤ)+12*(b:ℤ)^2*(L:ℤ)+12*(a:ℤ)*(L:ℤ)+12*(a:ℤ)*(b:ℤ)*(L:ℤ)+6*(a:ℤ)^2*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      7*L+12*b*L+12*b^2*L+5*b^3*L+12*a*L+19*a*b*L+12*a*b^2*L+12*a^2*L+12*a^2*b*L+6*a^3*L ≠
      a*T by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^3*L) (a*T)
    change (7*L+12*b*L+12*b^2*L+5*b^3*L+12*a*L+19*a*b*L+12*a*b^2*L+12*a^2*L+12*a^2*b*L+6*a^3*L)+(a*T) ≤ _*M
    have r0 : b^3*L ≤ M := (le_max_left _ _)
    have r1 : a*T ≤ M := (le_max_right _ _)
    have r2 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r3 : b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : a*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : a*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : a*b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 2 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : a^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : a^2*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : a^3*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 0 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_11 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) ((q^β)^4)) ≤ 2^8*(max (b^2*T) (max (b^4*L) (a^2*b*T))) := by
  let e := min (i) (β*4)
  have hqe : q^e = min ((q^i)) ((q^β)^4) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=8*L+20*b*L+25*b^2*L+17*b^3*L+5*b^4*L+11*a*L+29*a*b*L+30*a*b^2*L+13*a*b^3*L+6*a^2*L+13*a^2*b*L+11*a^2*b^2*L+3*a^3*b*L)
    (Q:=T+b*T+b^2*T+5*a*T+6*a*b*T+7*a^2*T+5*a^2*b*T+3*a^3*T) ?_ ?_ ?_ ?_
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
        (-1+2*(a:ℤ)-W-2*W^2+2*W^2*(a:ℤ)+3*W^3+7*W^3*(a:ℤ)-5*W^4-2*S*W^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 4 0 i e
        (-6*(T:ℤ)+9*(T:ℤ)*(a:ℤ)-13*W*(T:ℤ)-17*W*(T:ℤ)*(a:ℤ)+5*W^2*(T:ℤ)+21*S*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 3 0 i e
        (-10*(T:ℤ)-11*(T:ℤ)*(a:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 2 2 0 i e
        (2*(T:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (8*(L:ℤ)-(T:ℤ)+12*(b:ℤ)*(L:ℤ)+5*(b:ℤ)^2*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (11*(L:ℤ)-5*(T:ℤ)+29*(b:ℤ)*(L:ℤ)-6*(b:ℤ)*(T:ℤ)+30*(b:ℤ)^2*(L:ℤ)+13*(b:ℤ)^3*(L:ℤ)+6*(a:ℤ)*(L:ℤ)-7*(a:ℤ)*(T:ℤ)+13*(a:ℤ)*(b:ℤ)*(L:ℤ)-5*(a:ℤ)*(b:ℤ)*(T:ℤ)+11*(a:ℤ)*(b:ℤ)^2*(L:ℤ)-3*(a:ℤ)^2*(T:ℤ)+3*(a:ℤ)^2*(b:ℤ)*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      8*L+20*b*L+25*b^2*L+17*b^3*L+5*b^4*L+11*a*L+29*a*b*L+30*a*b^2*L+13*a*b^3*L+6*a^2*L+13*a^2*b*L+11*a^2*b^2*L+3*a^3*b*L ≠
      T+b*T+b^2*T+5*a*T+6*a*b*T+7*a^2*T+5*a^2*b*T+3*a^3*T by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^2*T) (max (b^4*L) (a^2*b*T))
    change (8*L+20*b*L+25*b^2*L+17*b^3*L+5*b^4*L+11*a*L+29*a*b*L+30*a*b^2*L+13*a*b^3*L+6*a^2*L+13*a^2*b*L+11*a^2*b^2*L+3*a^3*b*L)+(T+b*T+b^2*T+5*a*T+6*a*b*T+7*a^2*T+5*a^2*b*T+3*a^3*T) ≤ _*M
    have r0 : b^2*T ≤ M := (le_max_left _ _)
    have r1 : b^4*L ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a^2*b*T ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r4 : T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r6 : b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r8 : b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 3 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : a*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r10 : a*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : a*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r12 : a*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 2 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r14 : a*b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 3 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r15 : a^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r16 : a^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r17 : a^2*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 1 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r18 : a^2*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 2 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r19 : a^3*T ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 3 0 1 2 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r20 : a^3*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 1 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_21 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (hb : a ∣ row b) (_ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^3) ((q^α)^2))) ≤ 2^6*(max (b^3*L) (a*b*T)) := by
  let e := min (i) (min (β*3) (α*2))
  have hqe : q^e = min ((q^i)) (min ((q^β)^3) ((q^α)^2)) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=2*L+3*b*L+3*b^2*L+b^3*L+6*a*L+a*T+8*a*b*L+2*a*b*T+4*a*b^2*L+6*a^2*L+a^2*T+5*a^2*b*L+3*a^3*L)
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
        (-1-(a:ℤ)-W^2*(a:ℤ)-W^3-S*(a:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 3 0 i e
        (2*(T:ℤ)+(T:ℤ)*(a:ℤ)-2*W*(T:ℤ)-W*(T:ℤ)*(a:ℤ)+W^2*(T:ℤ)-S*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 2 0 i e
        ((T:ℤ)+2*(T:ℤ)*(a:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        ((T:ℤ)+(T:ℤ)*(a:ℤ)-2*W*(T:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (2*(L:ℤ)+(b:ℤ)*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (6*(L:ℤ)+(T:ℤ)+8*(b:ℤ)*(L:ℤ)+2*(b:ℤ)*(T:ℤ)+4*(b:ℤ)^2*(L:ℤ)+6*(a:ℤ)*(L:ℤ)+(a:ℤ)*(T:ℤ)+5*(a:ℤ)*(b:ℤ)*(L:ℤ)+3*(a:ℤ)^2*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      2*L+3*b*L+3*b^2*L+b^3*L+6*a*L+a*T+8*a*b*L+2*a*b*T+4*a*b^2*L+6*a^2*L+a^2*T+5*a^2*b*L+3*a^3*L ≠
      0 by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^3*L) (a*b*T)
    change (2*L+3*b*L+3*b^2*L+b^3*L+6*a*L+a*T+8*a*b*L+2*a*b*T+4*a*b^2*L+6*a^2*L+a^2*T+5*a^2*b*L+3*a^3*L)+(0) ≤ _*M
    have r0 : b^3*L ≤ M := (le_max_left _ _)
    have r1 : a*b*T ≤ M := (le_max_right _ _)
    have r2 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r3 : b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : a*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : a*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 1 1 1 1 1 (by decide) (by decide) (by decide)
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
    have r10 : a^2*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 0 1 1 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : a^2*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : a^3*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 0 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_22 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^0*(min ((q^i)) (min ((q^β)^3) ((q^α)^2))) ≤ 2^4*(max (b*T) (max (b^2*L) (a^3*L))) := by
  let e := min (i) (min (β*3) (α*2))
  have hqe : q^e = min ((q^i)) (min ((q^β)^3) ((q^α)^2)) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=a^3*L)
    (Q:=L+T+2*b*L+2*b*T+b^2*L+a*T+2*a*b*L) ?_ ?_ ?_ ?_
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
        (-(a:ℤ)+W^2-S*(a:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 3 0 i e
        (2*(T:ℤ)+2*(T:ℤ)*(a:ℤ)-W*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 2 0 i e
        (-(T:ℤ)+(T:ℤ)*(a:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        ((T:ℤ)+(T:ℤ)*(a:ℤ)-2*W*(T:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · rw [pow_zero];exact one_dvd _
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      a^3*L ≠
      L+T+2*b*L+2*b*T+b^2*L+a*T+2*a*b*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b*T) (max (b^2*L) (a^3*L))
    change (a^3*L)+(L+T+2*b*L+2*b*T+b^2*L+a*T+2*a*b*L) ≤ _*M
    have r0 : b*T ≤ M := (le_max_left _ _)
    have r1 : b^2*L ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a^3*L ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r4 : T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 1 0 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r6 : a*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 1 0 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : a*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 1 0 0 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_23 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (_ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^0*(min ((q^i)) (min ((q^β)^3) ((q^α)*(q^β)))) ≤ 2^6*(max (b^2*L) (max (a*T) (a^3*L))) := by
  let e := min (i) (min (β*3) (α+β))
  have hqe : q^e = min ((q^i)) (min ((q^β)^3) ((q^α)*(q^β))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=0)
    (Q:=5*L+T+8*b*L+3*b^2*L+12*a*L+a*T+8*a*b*L+6*a^2*L+a^3*L) ?_ ?_ ?_ ?_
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
        ((a:ℤ)+2*W+2*W*(a:ℤ)+3*W^2+S*(a:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 3 0 i e
        (4*(T:ℤ)+4*(T:ℤ)*(a:ℤ)-3*W*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 1 0 i e
        (-4*(T:ℤ)-2*(T:ℤ)*(a:ℤ)+W*(T:ℤ)-W*(T:ℤ)*(a:ℤ)+2*S*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (-(T:ℤ)-(T:ℤ)*(a:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · rw [pow_zero];exact one_dvd _
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      0 ≠
      5*L+T+8*b*L+3*b^2*L+12*a*L+a*T+8*a*b*L+6*a^2*L+a^3*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^2*L) (max (a*T) (a^3*L))
    change (0)+(5*L+T+8*b*L+3*b^2*L+12*a*L+a*T+8*a*b*L+6*a^2*L+a^3*L) ≤ _*M
    have r0 : b^2*L ≤ M := (le_max_left _ _)
    have r1 : a*T ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a^3*L ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 0 1 1 0 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : a*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : a*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : a^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_25 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^4) ((q^α)*(q^β)^2))) ≤ 2^8*(max (b^2*T) (max (a^2*b^2*L) (a^3*T))) := by
  let e := min (i) (min (β*4) (α+β*2))
  have hqe : q^e = min ((q^i)) (min ((q^β)^4) ((q^α)*(q^β)^2)) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=4*T+4*b*T+4*b^2*T+15*a*T+8*a*b*T+14*a^2*T+9*a^3*L+9*a^3*T+3*a^4*L)
    (Q:=10*L+10*b*L+10*b^2*L+6*a*L+18*a*b*L+11*a*b^2*L+9*a^2*L+14*a^2*b*L+9*a^2*b^2*L) ?_ ?_ ?_ ?_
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
        (-2-3*(a:ℤ)-2*W+2*W*(a:ℤ)+W^2+2*W^2*(a:ℤ)+6*S-6*S*(a:ℤ)-8*S*W-18*S*W*(a:ℤ)+9*S*W^2+6*S^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 4 0 i e
        (-(T:ℤ)-2*(T:ℤ)*(a:ℤ)-9*S*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 2 0 i e
        (15*(T:ℤ)-21*(T:ℤ)*(a:ℤ)+30*W*(T:ℤ)+36*W*(T:ℤ)*(a:ℤ)-51*S*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 2 1 0 i e
        (26*(T:ℤ)+30*(T:ℤ)*(a:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 3 0 0 i e
        (-6*(T:ℤ)) (by unfold e;omega))))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (-10*(L:ℤ)+4*(T:ℤ))) (dvd_mul_right ((a:ℤ)^1) (-6*(L:ℤ)+15*(T:ℤ)-18*(b:ℤ)*(L:ℤ)+8*(b:ℤ)*(T:ℤ)-11*(b:ℤ)^2*(L:ℤ)-9*(a:ℤ)*(L:ℤ)+14*(a:ℤ)*(T:ℤ)-14*(a:ℤ)*(b:ℤ)*(L:ℤ)-9*(a:ℤ)*(b:ℤ)^2*(L:ℤ)+9*(a:ℤ)^2*(L:ℤ)+9*(a:ℤ)^2*(T:ℤ)+3*(a:ℤ)^3*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      4*T+4*b*T+4*b^2*T+15*a*T+8*a*b*T+14*a^2*T+9*a^3*L+9*a^3*T+3*a^4*L ≠
      10*L+10*b*L+10*b^2*L+6*a*L+18*a*b*L+11*a*b^2*L+9*a^2*L+14*a^2*b*L+9*a^2*b^2*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^2*T) (max (a^2*b^2*L) (a^3*T))
    change (4*T+4*b*T+4*b^2*T+15*a*T+8*a*b*T+14*a^2*T+9*a^3*L+9*a^3*T+3*a^4*L)+(10*L+10*b*L+10*b^2*L+6*a*L+18*a*b*L+11*a*b^2*L+9*a^2*L+14*a^2*b*L+9*a^2*b^2*L) ≤ _*M
    have r0 : b^2*T ≤ M := (le_max_left _ _)
    have r1 : a^2*b^2*L ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a^3*T ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r4 : T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r6 : b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r8 : a*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r9 : a*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : a*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r11 : a*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : a*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 2 0 2 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r14 : a^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r15 : a^2*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 1 0 2 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r16 : a^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 0 0 2 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r17 : a^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 0 0 2 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_27 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^0*(min ((q^i)) (min ((q^β)^3) ((q^α)*(q^β)))) ≤ 2^7*(b*T^2) := by
  let e := min (i) (min (β*3) (α+β))
  have hqe : q^e = min ((q^i)) (min ((q^β)^3) ((q^α)*(q^β))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=11*L^2+19*T*L+7*T^2+5*b*L^2+17*b*T*L+13*b*T^2+3*a*L^2+3*a*T*L+3*a*T^2)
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
        (-6*(T:ℤ)-2*(T:ℤ)*(a:ℤ)+6*((q:ℤ)^i)-2*((q:ℤ)^i)*(a:ℤ)+15*W*(T:ℤ)+14*W*(T:ℤ)*(a:ℤ)+5*W*((q:ℤ)^i)+8*W^2*(T:ℤ)+24*W^2*(T:ℤ)*(a:ℤ)-10*W^3*(T:ℤ)-8*S*(T:ℤ)+4*S*(T:ℤ)*(a:ℤ)-18*S*W*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 3 0 i e
        (-15*(T:ℤ)^2+6*(T:ℤ)^2*(a:ℤ)-14*W*(T:ℤ)^2-22*W*(T:ℤ)^2*(a:ℤ)+5*W^2*(T:ℤ)^2+38*S*(T:ℤ)^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 1 0 i e
        (-6*(T:ℤ)^2-6*(T:ℤ)^2*(a:ℤ)-16*W*(T:ℤ)^2-32*W*(T:ℤ)^2*(a:ℤ)+13*S*(T:ℤ)^2) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (2*(T:ℤ)^2-2*(T:ℤ)^2*(a:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · rw [pow_zero];exact one_dvd _
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      11*L^2+19*T*L+7*T^2+5*b*L^2+17*b*T*L+13*b*T^2+3*a*L^2+3*a*T*L+3*a*T^2 ≠
      0 by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := b*T^2
    change (11*L^2+19*T*L+7*T^2+5*b*L^2+17*b*T*L+13*b*T^2+3*a*L^2+3*a*T*L+3*a*T^2)+(0) ≤ _*M
    have r0 : b*T^2 ≤ M := (le_refl _)
    have r1 : L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 1 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r2 : T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 1 0 1 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r3 : T^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 2 0 1 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 1 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r5 : b*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 1 0 1 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r6 : a*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 1 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r7 : a*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 1 0 1 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r8 : a*T^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 2 0 1 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_28 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^4) ((q^α)*(q^β)))) ≤ 2^8*(b^2*T^2) := by
  let e := min (i) (min (β*4) (α+β))
  have hqe : q^e = min ((q^i)) (min ((q^β)^4) ((q^α)*(q^β))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=24*T*L+24*b*T*L+24*b^2*T*L+10*a*L^2+41*a*T*L+34*a*b*T*L+23*a*b*T^2)
    (Q:=3*L^2+9*T^2+3*b*L^2+9*b*T^2+3*b^2*L^2+9*b^2*T^2+a*T^2+8*a*b*L^2) ?_ ?_ ?_ ?_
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
        (-14*(T:ℤ)-5*(T:ℤ)*(a:ℤ)-8*((q:ℤ)^i)+10*((q:ℤ)^i)*(a:ℤ)-52*W*(T:ℤ)-28*W*(T:ℤ)*(a:ℤ)+3*W*((q:ℤ)^i)-2*W*((q:ℤ)^i)*(a:ℤ)+12*W^2*(T:ℤ)-2*W^2*(T:ℤ)*(a:ℤ)-3*W^2*((q:ℤ)^i)-18*W^3*(T:ℤ)-8*W^3*(T:ℤ)*(a:ℤ)+6*W^4*(T:ℤ)+6*S*(T:ℤ)-30*S*(T:ℤ)*(a:ℤ)+5*S*((q:ℤ)^i)+58*S*W*(T:ℤ)+24*S*W*(T:ℤ)*(a:ℤ)-12*S*W^2*(T:ℤ)-10*S^2*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 4 0 i e
        (-4*(T:ℤ)^2-20*(T:ℤ)^2*(a:ℤ)+15*W*(T:ℤ)^2+10*W*(T:ℤ)^2*(a:ℤ)-3*W^2*(T:ℤ)^2-5*S*(T:ℤ)^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 1 0 i e
        (33*(T:ℤ)^2+6*(T:ℤ)^2*(a:ℤ)+19*W*(T:ℤ)^2+80*W*(T:ℤ)^2*(a:ℤ)-30*W^2*(T:ℤ)^2-20*W^2*(T:ℤ)^2*(a:ℤ)-81*S*(T:ℤ)^2-22*S*(T:ℤ)^2*(a:ℤ)+35*S*W*(T:ℤ)^2) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (7*(T:ℤ)^2+20*(T:ℤ)^2*(a:ℤ)+5*S*(T:ℤ)^2) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (-3*(L:ℤ)^2+24*(T:ℤ)*(L:ℤ)-9*(T:ℤ)^2)) (dvd_mul_right ((a:ℤ)^1) (10*(L:ℤ)^2+41*(T:ℤ)*(L:ℤ)-(T:ℤ)^2-8*(b:ℤ)*(L:ℤ)^2+34*(b:ℤ)*(T:ℤ)*(L:ℤ)+23*(b:ℤ)*(T:ℤ)^2)) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      24*T*L+24*b*T*L+24*b^2*T*L+10*a*L^2+41*a*T*L+34*a*b*T*L+23*a*b*T^2 ≠
      3*L^2+9*T^2+3*b*L^2+9*b*T^2+3*b^2*L^2+9*b^2*T^2+a*T^2+8*a*b*L^2 by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := b^2*T^2
    change (24*T*L+24*b*T*L+24*b^2*T*L+10*a*L^2+41*a*T*L+34*a*b*T*L+23*a*b*T^2)+(3*L^2+9*T^2+3*b*L^2+9*b*T^2+3*b^2*L^2+9*b^2*T^2+a*T^2+8*a*b*L^2) ≤ _*M
    have r0 : b^2*T^2 ≤ M := (le_refl _)
    have r1 : L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r2 : T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 1 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r3 : T^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 2 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r5 : b*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 1 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r6 : b*T^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 2 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : b^2*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 0 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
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
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_30 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^4) ((q^α)*(q^β)))) ≤ 2^9*(max (b^2*T*L) (a*b*T^2)) := by
  let e := min (i) (min (β*4) (α+β))
  have hqe : q^e = min ((q^i)) (min ((q^β)^4) ((q^α)*(q^β))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=3*L^2+3*b*L^2+3*b^2*L^2+11*a*b*L^2)
    (Q:=42*T*L+42*b*T*L+42*b^2*T*L+16*a*L^2+62*a*T*L+11*a*T^2+40*a*b*T*L+35*a*b*T^2+9*a^2*L^2+9*a^2*T*L+9*a^2*T^2) ?_ ?_ ?_ ?_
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
        (17*(T:ℤ)-(T:ℤ)*(a:ℤ)+20*((q:ℤ)^i)-7*((q:ℤ)^i)*(a:ℤ)+76*W*(T:ℤ)+52*W*(T:ℤ)*(a:ℤ)-3*W*((q:ℤ)^i)+5*W*((q:ℤ)^i)*(a:ℤ)-30*W^2*(T:ℤ)-4*W^2*(T:ℤ)*(a:ℤ)+3*W^2*((q:ℤ)^i)+18*W^3*(T:ℤ)+2*W^3*(T:ℤ)*(a:ℤ)-6*W^4*(T:ℤ)-15*S*(T:ℤ)+48*S*(T:ℤ)*(a:ℤ)-17*S*((q:ℤ)^i)-100*S*W*(T:ℤ)-78*S*W*(T:ℤ)*(a:ℤ)+48*S*W^2*(T:ℤ)+34*S^2*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 4 0 i e
        (10*(T:ℤ)^2+23*(T:ℤ)^2*(a:ℤ)-15*W*(T:ℤ)^2-7*W*(T:ℤ)^2*(a:ℤ)+3*W^2*(T:ℤ)^2-19*S*(T:ℤ)^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 1 0 i e
        (-60*(T:ℤ)^2+3*(T:ℤ)^2*(a:ℤ)-16*W*(T:ℤ)^2-146*W*(T:ℤ)^2*(a:ℤ)+84*W^2*(T:ℤ)^2+86*W^2*(T:ℤ)^2*(a:ℤ)+171*S*(T:ℤ)^2+73*S*(T:ℤ)^2*(a:ℤ)-119*S*W*(T:ℤ)^2) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (-22*(T:ℤ)^2-41*(T:ℤ)^2*(a:ℤ)-17*S*(T:ℤ)^2) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (3*(L:ℤ)^2-42*(T:ℤ)*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (-16*(L:ℤ)^2-62*(T:ℤ)*(L:ℤ)-11*(T:ℤ)^2+11*(b:ℤ)*(L:ℤ)^2-40*(b:ℤ)*(T:ℤ)*(L:ℤ)-35*(b:ℤ)*(T:ℤ)^2-9*(a:ℤ)*(L:ℤ)^2-9*(a:ℤ)*(T:ℤ)*(L:ℤ)-9*(a:ℤ)*(T:ℤ)^2)) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      3*L^2+3*b*L^2+3*b^2*L^2+11*a*b*L^2 ≠
      42*T*L+42*b*T*L+42*b^2*T*L+16*a*L^2+62*a*T*L+11*a*T^2+40*a*b*T*L+35*a*b*T^2+9*a^2*L^2+9*a^2*T*L+9*a^2*T^2 by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^2*T*L) (a*b*T^2)
    change (3*L^2+3*b*L^2+3*b^2*L^2+11*a*b*L^2)+(42*T*L+42*b*T*L+42*b^2*T*L+16*a*L^2+62*a*T*L+11*a*T^2+40*a*b*T*L+35*a*b*T^2+9*a^2*L^2+9*a^2*T*L+9*a^2*T^2) ≤ _*M
    have r0 : b^2*T*L ≤ M := (le_max_left _ _)
    have r1 : a*b*T^2 ≤ M := (le_max_right _ _)
    have r2 : L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r3 : T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 1 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r5 : b*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 1 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : b^2*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r7 : a*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r8 : a*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 1 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : a*T^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 2 1 1 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : a*b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r11 : a*b*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 1 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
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
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_12 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^4) ((q^α)*(q^β)^2))) ≤ 2^8*(max (b^2*T) (a*b^3*L)) := by
  let e := min (i) (min (β*4) (α+β*2))
  have hqe : q^e = min ((q^i)) (min ((q^β)^4) ((q^α)*(q^β)^2)) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=6*L+11*b*L+11*b^2*L+5*b^3*L+20*a*L+25*a*b*L+11*a*b*T+10*a*b^2*L+a*b^3*L)
    (Q:=8*T+8*b*T+8*b^2*T+4*a*T+6*a^2*L+3*a^2*T+3*a^2*b*L+6*a^2*b^2*L) ?_ ?_ ?_ ?_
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
        (-15-14*(a:ℤ)-9*W-6*W*(a:ℤ)-5*W^2-W^2*(a:ℤ)-5*W^3-W^3*(a:ℤ)+7*S-7*S*(a:ℤ)+5*S*W-15*S*W*(a:ℤ)+9*S*W^2+7*S^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 4 0 i e
        (-3*(T:ℤ)-9*(T:ℤ)*(a:ℤ)+5*W*(T:ℤ)+W*(T:ℤ)*(a:ℤ)-11*S*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 2 0 i e
        (27*(T:ℤ)+9*(T:ℤ)*(a:ℤ)+17*W*(T:ℤ)+34*W*(T:ℤ)*(a:ℤ)-46*S*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 2 1 0 i e
        (10*(T:ℤ)+29*(T:ℤ)*(a:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 3 0 0 i e
        (-7*(T:ℤ)) (by unfold e;omega))))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (6*(L:ℤ)-8*(T:ℤ)+5*(b:ℤ)*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (20*(L:ℤ)-4*(T:ℤ)+25*(b:ℤ)*(L:ℤ)+11*(b:ℤ)*(T:ℤ)+10*(b:ℤ)^2*(L:ℤ)+(b:ℤ)^3*(L:ℤ)-6*(a:ℤ)*(L:ℤ)-3*(a:ℤ)*(T:ℤ)-3*(a:ℤ)*(b:ℤ)*(L:ℤ)-6*(a:ℤ)*(b:ℤ)^2*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 3)) h
    push_cast at hn
    obtain ⟨_,h₂,h₃,h₄⟩ := d.mod_three
    exact (show ∀ a b T L : ZMod 3, a=1 → b ≠ 0 → T=0 → L ≠ 0 →
      6*L+11*b*L+11*b^2*L+5*b^3*L+20*a*L+25*a*b*L+11*a*b*T+10*a*b^2*L+a*b^3*L ≠
      8*T+8*b*T+8*b^2*T+4*a*T+6*a^2*L+3*a^2*T+3*a^2*b*L+6*a^2*b^2*L by decide) _ _ _ _ (Interpolation.mod_one h1) h₂ h₃ h₄ hn
  · let M := max (b^2*T) (a*b^3*L)
    change (6*L+11*b*L+11*b^2*L+5*b^3*L+20*a*L+25*a*b*L+11*a*b*T+10*a*b^2*L+a*b^3*L)+(8*T+8*b*T+8*b^2*T+4*a*T+6*a^2*L+3*a^2*T+3*a^2*b*L+6*a^2*b^2*L) ≤ _*M
    have r0 : b^2*T ≤ M := (le_max_left _ _)
    have r1 : a*b^3*L ≤ M := (le_max_right _ _)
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
    have r7 : b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 3 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : a*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r9 : a*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : a*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r11 : a*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : a*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 2 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r14 : a^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r15 : a^2*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 1 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r16 : a^2*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 2 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_8 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^5) (min ((q^α)*(q^β)^2) ((q^α)^2)))) ≤ 2^9*(max (b^2*T) (a*b^3*L)) := by
  let e := min (i) (min (β*5) (min (α+β*2) (α*2)))
  have hqe : q^e = min ((q^i)) (min ((q^β)^5) (min ((q^α)*(q^β)^2) ((q^α)^2))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=20*T+b*L+20*b*T+b^2*L+20*b^2*T+b^3*L+19*a*T+11*a*b*L+26*a*b^2*L+5*a*b^3*L+39*a^2*L+15*a^2*T+51*a^2*b*L+21*a^2*b^2*L+9*a^3*L)
    (Q:=2*a*L+5*a*b*T+9*a^4*L) ?_ ?_ ?_ ?_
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
        (24+20*(a:ℤ)+15*W+12*W*(a:ℤ)+8*W^2-2*W^2*(a:ℤ)-W^3-5*W^3*(a:ℤ)-16*S+4*S*(a:ℤ)-17*S*W+27*S*W*(a:ℤ)-6*S*W^2-7*S^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 5 0 i e
        ((T:ℤ)+5*(T:ℤ)*(a:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 2 0 i e
        (-54*(T:ℤ)-30*(T:ℤ)*(a:ℤ)+7*W*(T:ℤ)-34*W*(T:ℤ)*(a:ℤ)-4*W^2*(T:ℤ)+67*S*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (12*(T:ℤ)+3*(T:ℤ)*(a:ℤ)-16*W*(T:ℤ)-41*W*(T:ℤ)*(a:ℤ)+7*S*(T:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (20*(T:ℤ)+(b:ℤ)*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (-2*(L:ℤ)+19*(T:ℤ)+11*(b:ℤ)*(L:ℤ)-5*(b:ℤ)*(T:ℤ)+26*(b:ℤ)^2*(L:ℤ)+5*(b:ℤ)^3*(L:ℤ)+39*(a:ℤ)*(L:ℤ)+15*(a:ℤ)*(T:ℤ)+51*(a:ℤ)*(b:ℤ)*(L:ℤ)+21*(a:ℤ)*(b:ℤ)^2*(L:ℤ)+9*(a:ℤ)^2*(L:ℤ)-9*(a:ℤ)^3*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 3)) h
    push_cast at hn
    obtain ⟨_,h₂,h₃,h₄⟩ := d.mod_three
    exact (show ∀ a b T L : ZMod 3, a=1 → b ≠ 0 → T=0 → L ≠ 0 →
      20*T+b*L+20*b*T+b^2*L+20*b^2*T+b^3*L+19*a*T+11*a*b*L+26*a*b^2*L+5*a*b^3*L+39*a^2*L+15*a^2*T+51*a^2*b*L+21*a^2*b^2*L+9*a^3*L ≠
      2*a*L+5*a*b*T+9*a^4*L by decide) _ _ _ _ (Interpolation.mod_one h1) h₂ h₃ h₄ hn
  · let M := max (b^2*T) (a*b^3*L)
    change (20*T+b*L+20*b*T+b^2*L+20*b^2*T+b^3*L+19*a*T+11*a*b*L+26*a*b^2*L+5*a*b^3*L+39*a^2*L+15*a^2*T+51*a^2*b*L+21*a^2*b^2*L+9*a^3*L)+(2*a*L+5*a*b*T+9*a^4*L) ≤ _*M
    have r0 : b^2*T ≤ M := (le_max_left _ _)
    have r1 : a*b^3*L ≤ M := (le_max_right _ _)
    have r2 : T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r3 : b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r4 : b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r6 : b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 3 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : a*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r8 : a*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : a*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r10 : a*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : a*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 2 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : a^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r13 : a^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r14 : a^2*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 1 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r15 : a^2*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 2 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r16 : a^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 0 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r17 : a^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 0 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_9 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (hb : a ∣ row b) (_ht : L ≤ T) (h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^4) ((q^α)*(q^β)))) ≤ 2^8*(max (b^3*L) (a*b*T)) := by
  let e := min (i) (min (β*4) (α+β))
  have hqe : q^e = min ((q^i)) (min ((q^β)^4) ((q^α)*(q^β))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=11*L+15*b*L+15*b^2*L+4*b^3*L+24*a*L+4*a*T+23*a*b*L+12*a*b*T+12*a*b^2*L+6*a^2*L+3*a^2*T+3*a^2*b*L+3*a^3*L)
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
        (-8-9*(a:ℤ)-6*W-2*W*(a:ℤ)-3*W^2-4*W^3+S-8*S*(a:ℤ)+9*S*W) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 4 0 i e
        (-5*(T:ℤ)-8*(T:ℤ)*(a:ℤ)+4*W*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 1 0 i e
        (8*(T:ℤ)-5*(T:ℤ)*(a:ℤ)+16*W*(T:ℤ)+26*W*(T:ℤ)*(a:ℤ)-5*W^2*(T:ℤ)-25*S*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (7*(T:ℤ)+8*(T:ℤ)*(a:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (11*(L:ℤ)+4*(b:ℤ)*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (24*(L:ℤ)+4*(T:ℤ)+23*(b:ℤ)*(L:ℤ)+12*(b:ℤ)*(T:ℤ)+12*(b:ℤ)^2*(L:ℤ)+6*(a:ℤ)*(L:ℤ)+3*(a:ℤ)*(T:ℤ)+3*(a:ℤ)*(b:ℤ)*(L:ℤ)+3*(a:ℤ)^2*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 3)) h
    push_cast at hn
    obtain ⟨_,h₂,h₃,h₄⟩ := d.mod_three
    exact (show ∀ a b T L : ZMod 3, a=1 → b ≠ 0 → T=0 → L ≠ 0 →
      11*L+15*b*L+15*b^2*L+4*b^3*L+24*a*L+4*a*T+23*a*b*L+12*a*b*T+12*a*b^2*L+6*a^2*L+3*a^2*T+3*a^2*b*L+3*a^3*L ≠
      0 by decide) _ _ _ _ (Interpolation.mod_one h1) h₂ h₃ h₄ hn
  · let M := max (b^3*L) (a*b*T)
    change (11*L+15*b*L+15*b^2*L+4*b^3*L+24*a*L+4*a*T+23*a*b*L+12*a*b*T+12*a*b^2*L+6*a^2*L+3*a^2*T+3*a^2*b*L+3*a^3*L)+(0) ≤ _*M
    have r0 : b^3*L ≤ M := (le_max_left _ _)
    have r1 : a*b*T ≤ M := (le_max_right _ _)
    have r2 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r3 : b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : a*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : a*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 1 1 1 1 1 (by decide) (by decide) (by decide)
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
    have r10 : a^2*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 0 1 1 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : a^2*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : a^3*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 0 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_10 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^5) (min ((q^α)*(q^β)^3) ((q^α)^2)))) ≤ 2^9*(max (b^2*T) (max (a*b^3*L) (a^3*T))) := by
  let e := min (i) (min (β*5) (min (α+β*3) (α*2)))
  have hqe : q^e = min ((q^i)) (min ((q^β)^5) (min ((q^α)*(q^β)^3) ((q^α)^2))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=6*L+5*T+7*b*L+5*b*T+7*b^2*L+5*b^2*T+b^3*L+31*a*L+8*a*T+34*a*b*L+17*a*b^2*L+2*a*b^3*L+72*a^2*L+7*a^2*T+44*a^2*b*L+12*a^2*b^2*L+51*a^3*L+4*a^3*T+17*a^3*b*L+21*a^4*L)
    (Q:=5*a*b*T) ?_ ?_ ?_ ?_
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
        (9+8*(a:ℤ)+6*W+3*W*(a:ℤ)+2*W^2-2*W^2*(a:ℤ)-W^3-2*W^3*(a:ℤ)+4*S*(a:ℤ)-2*S*W+S*W*(a:ℤ)-6*S*W^2-14*S^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 5 0 i e
        ((T:ℤ)+2*(T:ℤ)*(a:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 3 0 i e
        (-11*(T:ℤ)-11*(T:ℤ)*(a:ℤ)+2*W*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (-4*(T:ℤ)+10*(T:ℤ)*(a:ℤ)-19*W*(T:ℤ)-29*W*(T:ℤ)*(a:ℤ)+22*W^2*(T:ℤ)+14*S*(T:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (6*(L:ℤ)+5*(T:ℤ)+(b:ℤ)*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (31*(L:ℤ)+8*(T:ℤ)+34*(b:ℤ)*(L:ℤ)-5*(b:ℤ)*(T:ℤ)+17*(b:ℤ)^2*(L:ℤ)+2*(b:ℤ)^3*(L:ℤ)+72*(a:ℤ)*(L:ℤ)+7*(a:ℤ)*(T:ℤ)+44*(a:ℤ)*(b:ℤ)*(L:ℤ)+12*(a:ℤ)*(b:ℤ)^2*(L:ℤ)+51*(a:ℤ)^2*(L:ℤ)+4*(a:ℤ)^2*(T:ℤ)+17*(a:ℤ)^2*(b:ℤ)*(L:ℤ)+21*(a:ℤ)^3*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 3)) h
    push_cast at hn
    obtain ⟨_,h₂,h₃,h₄⟩ := d.mod_three
    exact (show ∀ a b T L : ZMod 3, a=1 → b ≠ 0 → T=0 → L ≠ 0 →
      6*L+5*T+7*b*L+5*b*T+7*b^2*L+5*b^2*T+b^3*L+31*a*L+8*a*T+34*a*b*L+17*a*b^2*L+2*a*b^3*L+72*a^2*L+7*a^2*T+44*a^2*b*L+12*a^2*b^2*L+51*a^3*L+4*a^3*T+17*a^3*b*L+21*a^4*L ≠
      5*a*b*T by decide) _ _ _ _ (Interpolation.mod_one h1) h₂ h₃ h₄ hn
  · let M := max (b^2*T) (max (a*b^3*L) (a^3*T))
    change (6*L+5*T+7*b*L+5*b*T+7*b^2*L+5*b^2*T+b^3*L+31*a*L+8*a*T+34*a*b*L+17*a*b^2*L+2*a*b^3*L+72*a^2*L+7*a^2*T+44*a^2*b*L+12*a^2*b^2*L+51*a^3*L+4*a^3*T+17*a^3*b*L+21*a^4*L)+(5*a*b*T) ≤ _*M
    have r0 : b^2*T ≤ M := (le_max_left _ _)
    have r1 : a*b^3*L ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a^3*T ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r4 : T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r6 : b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r8 : b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 3 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : a*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r10 : a*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : a*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r12 : a*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 2 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r14 : a^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r15 : a^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 1 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r16 : a^2*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 1 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r17 : a^2*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 2 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r18 : a^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 0 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r19 : a^3*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 1 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r20 : a^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 0 0 1 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,Nat.zero_le M]

end AtBC

end RedBOneOutsideHighValuationAux
