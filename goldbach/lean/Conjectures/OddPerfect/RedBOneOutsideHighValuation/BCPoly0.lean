import Conjectures.OddPerfect.RedBOneOutsideHighValuation.BCBase

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace AtBC

lemma split_min {a b c d : ℕ} : a*min b c ≤ d ↔ a*b ≤ d ∨ a*c ≤ d := by
  rcases le_total b c with h|h
  · rw [min_eq_left h]
    have := Nat.mul_le_mul_left a h
    omega
  · rw [min_eq_right h]
    have := Nat.mul_le_mul_left a h
    omega

lemma split_max {a b c d : ℕ} : a ≤ b*max c d ↔ a ≤ b*c ∨ a ≤ b*d := by
  rcases le_total c d with h|h
  · rw [max_eq_right h]
    have := Nat.mul_le_mul_left b h
    omega
  · rw [max_eq_left h]
    have := Nat.mul_le_mul_left b h
    omega

set_option maxHeartbeats 3500000 in
lemma bc_00_0 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : β ≤ α) (_ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^0*(min ((q^i)) ((q^β))) ≤ 2^1*(max (T) (a*L)) := by
  let e := min (i) (β)
  have hqe : q^e = min ((q^i)) ((q^β)) := by simp only [e,d.pow_min]
  rw [← hqe]
  refine d.finish (P:=T)
    (Q:=a*L) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 0 1 i e
        ((a:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 1 0 i e
        (2*(T:ℤ)+2*(T:ℤ)*(a:ℤ)-W*(T:ℤ)*(a:ℤ)-2*S*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 1 0 0 i e
        ((T:ℤ)-(T:ℤ)*(a:ℤ)) (by unfold e;omega))) using 1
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
lemma bc_00_1 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : β ≤ α) (hb : a ∣ row b) (_ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) ((q^β)^3)) ≤ 2^3*(max (b^3*L) (a*b*T)) := by
  let e := min (i) (β*3)
  have hqe : q^e = min ((q^i)) ((q^β)^3) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=L+2*a*b^2*L+a^2*T)
    (Q:=b^3*L+2*a*b*T+a^2*b*L) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 0 1 i e
        (-1+W^2*(a:ℤ)+W^3) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 3 0 i e
        (3*(T:ℤ)+3*(T:ℤ)*(a:ℤ)-3*W*(T:ℤ)*(a:ℤ)-W^2*(T:ℤ)-3*S*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 1 2 0 i e
        ((T:ℤ)-(T:ℤ)*(a:ℤ)) (by unfold e;omega))) using 1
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
lemma bc_00_2 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : β ≤ α) (_ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^0*(min ((q^i)) (min ((q^β)^2) ((q^α)))) ≤ 2^3*(max (T) (b*L)) := by
  let e := min (i) (min (β*2) (α))
  have hqe : q^e = min ((q^i)) (min ((q^β)^2) ((q^α))) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=T+2*b*L)
    (Q:=3*a*L) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 0 1 i e
        ((a:ℤ)-2*W) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 2 0 i e
        (3*(T:ℤ)*(a:ℤ)+2*W*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 1 0 0 i e
        ((T:ℤ)-(T:ℤ)*(a:ℤ)) (by unfold e;omega))) using 1
    unfold S W
    ring
  · rw [pow_zero];exact one_dvd _
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      T+2*b*L ≠
      3*a*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (T) (b*L)
    change (T+2*b*L)+(3*a*L) ≤ _*M
    have r0 : T ≤ M := (le_max_left _ _)
    have r1 : b*L ≤ M := (le_max_right _ _)
    have r2 : a*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 0 0 1 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_00_23 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) ((q^β)^3)) ≤ 2^5*(b^2*T^2) := by
  let e := min (i) (β*3)
  have hqe : q^e = min ((q^i)) ((q^β)^3) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=0)
    (Q:=L^2+T*L+T^2+b*L^2+b*T*L+b*T^2+b^2*L^2+b^2*T*L+b^2*T^2+2*a*L^2+6*a*T*L+2*a*T^2+4*a*b*T*L+4*a*b*T^2) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 0 1 i e
        (2*(T:ℤ)*(a:ℤ)-2*((q:ℤ)^i)*(a:ℤ)-5*W*(T:ℤ)-4*W*(T:ℤ)*(a:ℤ)-W*((q:ℤ)^i)-2*W*((q:ℤ)^i)*(a:ℤ)-9*W^2*(T:ℤ)-2*W^2*(T:ℤ)*(a:ℤ)-W^2*((q:ℤ)^i)+2*W^3*(T:ℤ)+8*W^3*(T:ℤ)*(a:ℤ)+2*W^4*(T:ℤ)-S*(T:ℤ)+2*S*(T:ℤ)*(a:ℤ)-S*((q:ℤ)^i)+6*S*W*(T:ℤ)+8*S*W*(T:ℤ)*(a:ℤ)+12*S*W^2*(T:ℤ)+2*S^2*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 3 0 i e
        (-3*(T:ℤ)^2+6*(T:ℤ)^2*(a:ℤ)+13*W*(T:ℤ)^2+8*W*(T:ℤ)^2*(a:ℤ)-W^2*(T:ℤ)^2-6*W^2*(T:ℤ)^2*(a:ℤ)-W^3*(T:ℤ)^2+2*S*(T:ℤ)^2-20*S*(T:ℤ)^2*(a:ℤ)-15*S*W*(T:ℤ)^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 2 0 i e
        (13*(T:ℤ)^2+8*(T:ℤ)^2*(a:ℤ)-15*S*(T:ℤ)^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 2 1 0 i e
        (-(T:ℤ)^2-6*(T:ℤ)^2*(a:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 3 0 0 i e
        (-(T:ℤ)^2) (by unfold e;omega))))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (-(L:ℤ)^2-(T:ℤ)*(L:ℤ)-(T:ℤ)^2)) (dvd_mul_right ((a:ℤ)^1) (-2*(L:ℤ)^2-6*(T:ℤ)*(L:ℤ)-2*(T:ℤ)^2-4*(b:ℤ)*(T:ℤ)*(L:ℤ)-4*(b:ℤ)*(T:ℤ)^2)) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      0 ≠
      L^2+T*L+T^2+b*L^2+b*T*L+b*T^2+b^2*L^2+b^2*T*L+b^2*T^2+2*a*L^2+6*a*T*L+2*a*T^2+4*a*b*T*L+4*a*b*T^2 by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := b^2*T^2
    change (0)+(L^2+T*L+T^2+b*L^2+b*T*L+b*T^2+b^2*L^2+b^2*T*L+b^2*T^2+2*a*L^2+6*a*T*L+2*a*T^2+4*a*b*T*L+4*a*b*T^2) ≤ _*M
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
    have r12 : a*b*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 1 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r13 : a*b*T^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 2 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_00_24 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : β ≤ α) (hb : a ∣ row b) (_ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) ((q^β)^2)) ≤ 2^3*(max (b^2*L) (a*b*T)) := by
  let e := min (i) (β*2)
  have hqe : q^e = min ((q^i)) ((q^β)^2) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=L+b*L+b^2*L)
    (Q:=a*L+a*b*L+a*b*T) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 0 1 i e
        (-1-W-W*(a:ℤ)-W^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 2 0 i e
        (-2*(T:ℤ)-(T:ℤ)*(a:ℤ)+W*(T:ℤ)+3*W*(T:ℤ)*(a:ℤ)+W^2*(T:ℤ)+3*S*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 1 1 0 i e
        ((T:ℤ)*(a:ℤ)) (by unfold e;omega))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 ((L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (-(L:ℤ)-(b:ℤ)*(L:ℤ)-(b:ℤ)*(T:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      L+b*L+b^2*L ≠
      a*L+a*b*L+a*b*T by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^2*L) (a*b*T)
    change (L+b*L+b^2*L)+(a*L+a*b*L+a*b*T) ≤ _*M
    have r0 : b^2*L ≤ M := (le_max_left _ _)
    have r1 : a*b*T ≤ M := (le_max_right _ _)
    have r2 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r3 : b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : a*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : a*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_00_25 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (h1 : a % 3 = 1) :
    a^1*(min ((q^i)) ((q^β)^3)) ≤ 2^5*(max (b^2*T*L) (a*b*T^2)) := by
  let e := min (i) (β*3)
  have hqe : q^e = min ((q^i)) ((q^β)^3) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=2*a*L^2+2*a*T*L+3*a*b*L^2+5*a*b*T*L+3*a*b*T^2)
    (Q:=2*L^2+2*T*L+2*b*L^2+2*b*T*L+2*b^2*L^2+2*b^2*T*L+a^2*L^2+a^2*T*L+a^2*T^2) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 0 1 i e
        (-2*(T:ℤ)*(a:ℤ)-2*((q:ℤ)^i)+3*W*(T:ℤ)*(a:ℤ)-2*W*((q:ℤ)^i)-W*((q:ℤ)^i)*(a:ℤ)-2*W^2*(T:ℤ)-2*W^2*((q:ℤ)^i)+4*W^3*(T:ℤ)+10*W^3*(T:ℤ)*(a:ℤ)+4*W^4*(T:ℤ)+2*S*(T:ℤ)+2*S*W*(T:ℤ)+2*S*W*(T:ℤ)*(a:ℤ)+8*S*W^2*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 3 0 i e
        (-4*(T:ℤ)^2+(T:ℤ)^2*(a:ℤ)+12*W*(T:ℤ)^2+8*W*(T:ℤ)^2*(a:ℤ)-2*W^2*(T:ℤ)^2-9*W^2*(T:ℤ)^2*(a:ℤ)-2*W^3*(T:ℤ)^2+2*S*(T:ℤ)^2-14*S*(T:ℤ)^2*(a:ℤ)-16*S*W*(T:ℤ)^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 2 0 i e
        (4*(T:ℤ)^2+4*(T:ℤ)^2*(a:ℤ)-6*S*(T:ℤ)^2) (by unfold e;omega)) (Interpolation.combine hs hw 2 1 0 i e
        (-(T:ℤ)^2*(a:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (-2*(L:ℤ)^2-2*(T:ℤ)*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (2*(L:ℤ)^2+2*(T:ℤ)*(L:ℤ)+3*(b:ℤ)*(L:ℤ)^2+5*(b:ℤ)*(T:ℤ)*(L:ℤ)+3*(b:ℤ)*(T:ℤ)^2-(a:ℤ)*(L:ℤ)^2-(a:ℤ)*(T:ℤ)*(L:ℤ)-(a:ℤ)*(T:ℤ)^2)) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 3)) h
    push_cast at hn
    obtain ⟨_,h₂,h₃,h₄⟩ := d.mod_three
    exact (show ∀ a b T L : ZMod 3, a=1 → b ≠ 0 → T=0 → L ≠ 0 →
      2*a*L^2+2*a*T*L+3*a*b*L^2+5*a*b*T*L+3*a*b*T^2 ≠
      2*L^2+2*T*L+2*b*L^2+2*b*T*L+2*b^2*L^2+2*b^2*T*L+a^2*L^2+a^2*T*L+a^2*T^2 by decide) _ _ _ _ (Interpolation.mod_one h1) h₂ h₃ h₄ hn
  · let M := max (b^2*T*L) (a*b*T^2)
    change (2*a*L^2+2*a*T*L+3*a*b*L^2+5*a*b*T*L+3*a*b*T^2)+(2*L^2+2*T*L+2*b*L^2+2*b*T*L+2*b^2*L^2+2*b^2*T*L+a^2*L^2+a^2*T*L+a^2*T^2) ≤ _*M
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
    have r9 : a*b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r10 : a*b*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 1 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : a^2*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r12 : a^2*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 1 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a^2*T^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 0 2 1 1 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_00_5 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^5) (min ((q^α)*(q^β)^2) ((q^α)^2)))) ≤ 2^8*(max (b^2*T) (b^4*L)) := by
  let e := min (i) (min (β*5) (min (α+β*2) (α*2)))
  have hqe : q^e = min ((q^i)) (min ((q^β)^5) (min ((q^α)*(q^β)^2) ((q^α)^2))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=L+12*T+6*b*L+12*b*T+3*b^2*L+12*b^2*T+2*b^3*L+33*a*L+9*a*T+6*a*b*L+22*a*b*T+12*a*b^3*L+33*a^2*L+7*a^2*T+26*a^2*b*L+15*a^4*L)
    (Q:=3*b^4*L+7*a*b^2*L+12*a^2*b^2*L) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 0 1 i e
        (20-9*(a:ℤ)+12*W+6*W*(a:ℤ)+3*W^2+7*W^2*(a:ℤ)-2*W^3+3*W^4-9*S+3*S*(a:ℤ)-18*S*W-6*S*W^2-12*S^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 5 0 i e
        (2*(T:ℤ)-6*(T:ℤ)*(a:ℤ)-3*W*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 2 0 i e
        (-5*(T:ℤ)+20*(T:ℤ)*(a:ℤ)+6*W*(T:ℤ)+12*W*(T:ℤ)*(a:ℤ)+3*W^2*(T:ℤ)+18*S*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (-15*(T:ℤ)*(a:ℤ)+12*W*(T:ℤ)+24*W*(T:ℤ)*(a:ℤ)+12*S*(T:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 ((L:ℤ)+12*(T:ℤ)+5*(b:ℤ)*(L:ℤ)-3*(b:ℤ)^2*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (33*(L:ℤ)+9*(T:ℤ)+6*(b:ℤ)*(L:ℤ)+22*(b:ℤ)*(T:ℤ)-7*(b:ℤ)^2*(L:ℤ)+12*(b:ℤ)^3*(L:ℤ)+33*(a:ℤ)*(L:ℤ)+7*(a:ℤ)*(T:ℤ)+26*(a:ℤ)*(b:ℤ)*(L:ℤ)-12*(a:ℤ)*(b:ℤ)^2*(L:ℤ)+15*(a:ℤ)^3*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      L+12*T+6*b*L+12*b*T+3*b^2*L+12*b^2*T+2*b^3*L+33*a*L+9*a*T+6*a*b*L+22*a*b*T+12*a*b^3*L+33*a^2*L+7*a^2*T+26*a^2*b*L+15*a^4*L ≠
      3*b^4*L+7*a*b^2*L+12*a^2*b^2*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^2*T) (b^4*L)
    change (L+12*T+6*b*L+12*b*T+3*b^2*L+12*b^2*T+2*b^3*L+33*a*L+9*a*T+6*a*b*L+22*a*b*T+12*a*b^3*L+33*a^2*L+7*a^2*T+26*a^2*b*L+15*a^4*L)+(3*b^4*L+7*a*b^2*L+12*a^2*b^2*L) ≤ _*M
    have r0 : b^2*T ≤ M := (le_max_left _ _)
    have r1 : b^4*L ≤ M := (le_max_right _ _)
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
      simpa [mul_assoc] using d.term 0 3 0 0 4 0 1 (by decide) (by decide) (by decide)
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
      simpa [mul_assoc] using d.term 1 2 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a*b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 3 0 0 4 0 1 (by decide) (by decide) (by decide)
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
      simpa [mul_assoc] using d.term 2 1 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r17 : a^2*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 2 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r18 : a^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 0 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_00_8 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^β)*(q^i)) ((q^α)^2*(q^β))) ≤ 2^5*(max (b^3*T) (max (a^4*T) (a^4*b*L))) := by
  let e := min (β+i) (α*2+β)
  have hqe : q^e = min ((q^β)*(q^i)) ((q^α)^2*(q^β)) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=b^3*T+a*L+2*a*b*L+3*a^2*b*L+2*a^3*b*L+a^4*b*L)
    (Q:=T+2*a*T+a*b^2*T+3*a^2*T+2*a^3*T+a^4*T) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 1 1 i e
        (1-S^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 2 0 1 i e
        (-(a:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 2 1 0 i e
        (-3*(T:ℤ)-3*(T:ℤ)*(a:ℤ)+3*W*(T:ℤ)*(a:ℤ)+W^2*(T:ℤ)+3*S*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 3 0 0 i e
        (-(T:ℤ)+(T:ℤ)*(a:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (-(T:ℤ)+(b:ℤ)*(T:ℤ))) (dvd_mul_right ((a:ℤ)^1) ((L:ℤ)-2*(T:ℤ)+2*(b:ℤ)*(L:ℤ)-(b:ℤ)^2*(T:ℤ)-3*(a:ℤ)*(T:ℤ)+3*(a:ℤ)*(b:ℤ)*(L:ℤ)-2*(a:ℤ)^2*(T:ℤ)+2*(a:ℤ)^2*(b:ℤ)*(L:ℤ)-(a:ℤ)^3*(T:ℤ)+(a:ℤ)^3*(b:ℤ)*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      b^3*T+a*L+2*a*b*L+3*a^2*b*L+2*a^3*b*L+a^4*b*L ≠
      T+2*a*T+a*b^2*T+3*a^2*T+2*a^3*T+a^4*T by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^3*T) (max (a^4*T) (a^4*b*L))
    change (b^3*T+a*L+2*a*b*L+3*a^2*b*L+2*a^3*b*L+a^4*b*L)+(T+2*a*T+a*b^2*T+3*a^2*T+2*a^3*T+a^4*T) ≤ _*M
    have r0 : b^3*T ≤ M := (le_max_left _ _)
    have r1 : a^4*T ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a^4*b*L ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 1 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : a*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r5 : a*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 1 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : a*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r7 : a*b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 2 1 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : a^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 1 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : a^2*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 0 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r10 : a^3*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 0 1 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : a^3*b*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 3 1 0 4 1 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_00_9 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : β ≤ α) (hb : a ∣ row b) (_ht : L ≤ T) (h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^4) (min ((q^α)*(q^β)^2) ((q^α)^2)))) ≤ 2^6*(max (b^3*L) (max (a*b*T) (a^4*L))) := by
  let e := min (i) (min (β*4) (min (α+β*2) (α*2)))
  have hqe : q^e = min ((q^i)) (min ((q^β)^4) (min ((q^α)*(q^β)^2) ((q^α)^2))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=2*L+6*a*L+2*a*b*T+7*a*b^2*L+9*a^2*L+9*a^3*L+3*a^4*L)
    (Q:=2*b^3*L+a^2*T+8*a^2*b*L) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 0 1 i e
        (1-W^2*(a:ℤ)+2*W^3-3*S^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 4 0 i e
        (-3*(T:ℤ)*(a:ℤ)-2*W*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 2 0 i e
        (-(T:ℤ)+(T:ℤ)*(a:ℤ)+3*S*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (-3*(T:ℤ)-3*(T:ℤ)*(a:ℤ)+6*W*(T:ℤ)*(a:ℤ)+3*S*(T:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (2*(L:ℤ)-2*(b:ℤ)*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (6*(L:ℤ)+2*(b:ℤ)*(T:ℤ)+7*(b:ℤ)^2*(L:ℤ)+9*(a:ℤ)*(L:ℤ)-(a:ℤ)*(T:ℤ)-8*(a:ℤ)*(b:ℤ)*(L:ℤ)+9*(a:ℤ)^2*(L:ℤ)+3*(a:ℤ)^3*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 3)) h
    push_cast at hn
    obtain ⟨_,h₂,h₃,h₄⟩ := d.mod_three
    exact (show ∀ a b T L : ZMod 3, a=1 → b ≠ 0 → T=0 → L ≠ 0 →
      2*L+6*a*L+2*a*b*T+7*a*b^2*L+9*a^2*L+9*a^3*L+3*a^4*L ≠
      2*b^3*L+a^2*T+8*a^2*b*L by decide) _ _ _ _ (Interpolation.mod_one h1) h₂ h₃ h₄ hn
  · let M := max (b^3*L) (max (a*b*T) (a^4*L))
    change (2*L+6*a*L+2*a*b*T+7*a*b^2*L+9*a^2*L+9*a^3*L+3*a^4*L)+(2*b^3*L+a^2*T+8*a^2*b*L) ≤ _*M
    have r0 : b^3*L ≤ M := (le_max_left _ _)
    have r1 : a*b*T ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a^4*L ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : a*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : a*b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 2 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : a^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : a^2*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 0 1 1 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : a^2*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : a^3*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 0 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_00_17 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : β ≤ α) (hb : a ∣ row b) (_ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) ((q^β)^4)) ≤ 2^6*(max (a*b^3*L) (a^2*b*T)) := by
  let e := min (i) (β*4)
  have hqe : q^e = min ((q^i)) ((q^β)^4) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=7*a*L+6*a*b*L+2*a*b*T+4*a*b^2*L+2*a^2*b^2*L+a^3*T)
    (Q:=L+3*b*L+3*b^2*L+2*b^3*L+a*b^3*L+3*a^2*L+a^2*T+2*a^2*b*L+5*a^2*b*T+a^3*b*L) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 0 1 i e
        (1-4*(a:ℤ)+3*W+2*W^2+W^2*(a:ℤ)+2*W^3+W^3*(a:ℤ)+S*W^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 4 0 i e
        (-3*(T:ℤ)*(a:ℤ)-2*W*(T:ℤ)-W*(T:ℤ)*(a:ℤ)-3*S*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 3 0 i e
        (-3*(T:ℤ)-3*(T:ℤ)*(a:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 2 2 0 i e
        (-(T:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (-(L:ℤ)-2*(b:ℤ)*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (7*(L:ℤ)+6*(b:ℤ)*(L:ℤ)+2*(b:ℤ)*(T:ℤ)+4*(b:ℤ)^2*(L:ℤ)-(b:ℤ)^3*(L:ℤ)-3*(a:ℤ)*(L:ℤ)-(a:ℤ)*(T:ℤ)-2*(a:ℤ)*(b:ℤ)*(L:ℤ)-5*(a:ℤ)*(b:ℤ)*(T:ℤ)+2*(a:ℤ)*(b:ℤ)^2*(L:ℤ)+(a:ℤ)^2*(T:ℤ)-(a:ℤ)^2*(b:ℤ)*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      7*a*L+6*a*b*L+2*a*b*T+4*a*b^2*L+2*a^2*b^2*L+a^3*T ≠
      L+3*b*L+3*b^2*L+2*b^3*L+a*b^3*L+3*a^2*L+a^2*T+2*a^2*b*L+5*a^2*b*T+a^3*b*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (a*b^3*L) (a^2*b*T)
    change (7*a*L+6*a*b*L+2*a*b*T+4*a*b^2*L+2*a^2*b^2*L+a^3*T)+(L+3*b*L+3*b^2*L+2*b^3*L+a*b^3*L+3*a^2*L+a^2*T+2*a^2*b*L+5*a^2*b*T+a^3*b*L) ≤ _*M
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
lemma bc_00_18 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : β ≤ α) (hb : a ∣ row b) (_ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^β)*(q^i)) ((q^β)^5)) ≤ 2^6*(max (b^4*L) (max (a^2*b^2*T) (a^4*b*T))) := by
  let e := min (β+i) (β*5)
  have hqe : q^e = min ((q^β)*(q^i)) ((q^β)^5) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=b^2*L+b^3*L+b^4*L+a*b^2*T+2*a^2*L+6*a^2*b*L+6*a^2*b^2*L+4*a^2*b^2*T+a^4*L+a^4*T+a^4*b*T)
    (Q:=a*L+4*a*b*L+4*a*b^2*L+4*a*b^3*L+4*a^3*L+4*a^3*b*L+4*a^3*b*T) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 1 1 i e
        (1+3*(a:ℤ)-W+W*(a:ℤ)-W^2-W^3-S) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 5 0 i e
        ((T:ℤ)+2*(T:ℤ)*(a:ℤ)+W*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 0 1 i e
        ((a:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 1 4 0 i e
        ((T:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 ((b:ℤ)^2*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (-(L:ℤ)-4*(b:ℤ)*(L:ℤ)-4*(b:ℤ)^2*(L:ℤ)+(b:ℤ)^2*(T:ℤ)-4*(b:ℤ)^3*(L:ℤ)+2*(a:ℤ)*(L:ℤ)+6*(a:ℤ)*(b:ℤ)*(L:ℤ)+6*(a:ℤ)*(b:ℤ)^2*(L:ℤ)+4*(a:ℤ)*(b:ℤ)^2*(T:ℤ)-4*(a:ℤ)^2*(L:ℤ)-4*(a:ℤ)^2*(b:ℤ)*(L:ℤ)-4*(a:ℤ)^2*(b:ℤ)*(T:ℤ)+(a:ℤ)^3*(L:ℤ)+(a:ℤ)^3*(T:ℤ)+(a:ℤ)^3*(b:ℤ)*(T:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      b^2*L+b^3*L+b^4*L+a*b^2*T+2*a^2*L+6*a^2*b*L+6*a^2*b^2*L+4*a^2*b^2*T+a^4*L+a^4*T+a^4*b*T ≠
      a*L+4*a*b*L+4*a*b^2*L+4*a*b^3*L+4*a^3*L+4*a^3*b*L+4*a^3*b*T by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^4*L) (max (a^2*b^2*T) (a^4*b*T))
    change (b^2*L+b^3*L+b^4*L+a*b^2*T+2*a^2*L+6*a^2*b*L+6*a^2*b^2*L+4*a^2*b^2*T+a^4*L+a^4*T+a^4*b*T)+(a*L+4*a*b*L+4*a*b^2*L+4*a*b^3*L+4*a^3*L+4*a^3*b*L+4*a^3*b*T) ≤ _*M
    have r0 : b^4*L ≤ M := (le_max_left _ _)
    have r1 : a^2*b^2*T ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a^4*b*T ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b^3*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 3 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : a*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : a*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : a*b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 2 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : a*b^2*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 2 1 2 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : a*b^3*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 3 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : a^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : a^2*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : a^2*b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 2 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a^3*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 0 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r14 : a^3*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 1 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r15 : a^3*b*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 1 1 2 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r16 : a^4*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 4 0 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r17 : a^4*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 0 1 2 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_00_19 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (h1 : a % 3 = 1) :
    a^1*(min ((q^i)) ((q^β)^3)) ≤ 2^7*(max (a*b*T*L) (max (a*b^2*L^2) (a^2*T^2))) := by
  let e := min (i) (β*3)
  have hqe : q^e = min ((q^i)) ((q^β)^3) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=6*a*L^2+12*a*b*L^2+14*a*b*T*L+6*a^2*b*L^2)
    (Q:=12*L^2+12*b*L^2+12*b^2*L^2+6*a*T*L+a*T^2+7*a*b^2*L^2+3*a^2*L^2+9*a^2*T*L+3*a^2*T^2) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 0 1 i e
        (-9*(T:ℤ)-9*(T:ℤ)*(a:ℤ)-10*((q:ℤ)^i)-3*((q:ℤ)^i)*(a:ℤ)-12*W*(T:ℤ)+6*W*(T:ℤ)*(a:ℤ)-4*W*((q:ℤ)^i)-4*W*((q:ℤ)^i)*(a:ℤ)-6*W^2*(T:ℤ)-18*W^2*(T:ℤ)*(a:ℤ)-12*W^2*((q:ℤ)^i)-7*W^2*((q:ℤ)^i)*(a:ℤ)-20*W^3*(T:ℤ)+28*W^3*(T:ℤ)*(a:ℤ)+24*W^4*(T:ℤ)+14*W^4*(T:ℤ)*(a:ℤ)+7*S*(T:ℤ)+2*S*(T:ℤ)*(a:ℤ)-2*S*((q:ℤ)^i)-S*((q:ℤ)^i)*(a:ℤ)-8*S*W*(T:ℤ)-4*S*W*(T:ℤ)*(a:ℤ)-8*S*W*((q:ℤ)^i)+30*S*W^2*(T:ℤ)+48*S*W^2*(T:ℤ)*(a:ℤ)+44*S*W^3*(T:ℤ)+2*S^2*(T:ℤ)+2*S^2*(T:ℤ)*(a:ℤ)+20*S^2*W*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 3 0 i e
        (-36*(T:ℤ)^2-18*(T:ℤ)^2*(a:ℤ)+36*W*(T:ℤ)^2+69*W*(T:ℤ)^2*(a:ℤ)+24*W^2*(T:ℤ)^2-24*W^2*(T:ℤ)^2*(a:ℤ)-12*W^3*(T:ℤ)^2-7*W^3*(T:ℤ)^2*(a:ℤ)+116*S*(T:ℤ)^2+28*S*(T:ℤ)^2*(a:ℤ)-48*S*W*(T:ℤ)^2-75*S*W*(T:ℤ)^2*(a:ℤ)-36*S*W^2*(T:ℤ)^2-80*S^2*(T:ℤ)^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 2 0 i e
        (-12*(T:ℤ)^2+27*(T:ℤ)^2*(a:ℤ)+12*S*(T:ℤ)^2-45*S*(T:ℤ)^2*(a:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 2 1 0 i e
        (12*(T:ℤ)^2+12*(T:ℤ)^2*(a:ℤ)-12*S*(T:ℤ)^2) (by unfold e;omega)) (Interpolation.combine hs hw 3 0 0 i e
        (-(T:ℤ)^2*(a:ℤ)) (by unfold e;omega))))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (-12*(L:ℤ)^2)) (dvd_mul_right ((a:ℤ)^1) (6*(L:ℤ)^2-6*(T:ℤ)*(L:ℤ)-(T:ℤ)^2+12*(b:ℤ)*(L:ℤ)^2+14*(b:ℤ)*(T:ℤ)*(L:ℤ)-7*(b:ℤ)^2*(L:ℤ)^2-3*(a:ℤ)*(L:ℤ)^2-9*(a:ℤ)*(T:ℤ)*(L:ℤ)-3*(a:ℤ)*(T:ℤ)^2+6*(a:ℤ)*(b:ℤ)*(L:ℤ)^2)) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 3)) h
    push_cast at hn
    obtain ⟨_,h₂,h₃,h₄⟩ := d.mod_three
    exact (show ∀ a b T L : ZMod 3, a=1 → b ≠ 0 → T=0 → L ≠ 0 →
      6*a*L^2+12*a*b*L^2+14*a*b*T*L+6*a^2*b*L^2 ≠
      12*L^2+12*b*L^2+12*b^2*L^2+6*a*T*L+a*T^2+7*a*b^2*L^2+3*a^2*L^2+9*a^2*T*L+3*a^2*T^2 by decide) _ _ _ _ (Interpolation.mod_one h1) h₂ h₃ h₄ hn
  · let M := max (a*b*T*L) (max (a*b^2*L^2) (a^2*T^2))
    change (6*a*L^2+12*a*b*L^2+14*a*b*T*L+6*a^2*b*L^2)+(12*L^2+12*b*L^2+12*b^2*L^2+6*a*T*L+a*T^2+7*a*b^2*L^2+3*a^2*L^2+9*a^2*T*L+3*a^2*T^2) ≤ _*M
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
lemma bc_00_20 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : β ≤ α) (hb : a ∣ row b) (_ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^β)^3) ((q^α)^2)) ≤ 2^5*(max (b^3*L) (a^4*L)) := by
  let e := min (β*3) (α*2)
  have hqe : q^e = min ((q^β)^3) ((q^α)^2) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=L+2*a*L+3*a*b^2*L+3*a^2*L+3*a^3*L+a^4*L)
    (Q:=b^3*L+3*a^2*b*L) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 3 0 i e
        ((T:ℤ)+(T:ℤ)*(a:ℤ)+((q:ℤ)^i)-2*W*(T:ℤ)*(a:ℤ)-W^2*(T:ℤ)-S*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (-(T:ℤ)-(T:ℤ)*(a:ℤ)-((q:ℤ)^i)+2*W*(T:ℤ)*(a:ℤ)+W^2*(T:ℤ)+S*(T:ℤ)) (by unfold e;omega)) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 ((L:ℤ)-(b:ℤ)*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (2*(L:ℤ)+3*(b:ℤ)^2*(L:ℤ)+3*(a:ℤ)*(L:ℤ)-3*(a:ℤ)*(b:ℤ)*(L:ℤ)+3*(a:ℤ)^2*(L:ℤ)+(a:ℤ)^3*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      L+2*a*L+3*a*b^2*L+3*a^2*L+3*a^3*L+a^4*L ≠
      b^3*L+3*a^2*b*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^3*L) (a^4*L)
    change (L+2*a*L+3*a*b^2*L+3*a^2*L+3*a^3*L+a^4*L)+(b^3*L+3*a^2*b*L) ≤ _*M
    have r0 : b^3*L ≤ M := (le_max_left _ _)
    have r1 : a^4*L ≤ M := (le_max_right _ _)
    have r2 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r3 : a*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : a*b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 2 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : a^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : a^2*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : a^3*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 0 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_00_11 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^4) ((q^α)*(q^β)))) ≤ 2^8*(max (b^2*T*L) (max (a*T^2) (a^3*L^2))) := by
  let e := min (i) (min (β*4) (α+β))
  have hqe : q^e = min ((q^i)) (min ((q^β)^4) ((q^α)*(q^β))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=16*T*L+16*b*T*L+16*b^2*T*L+24*a*L^2+12*a*T*L+a*T^2+12*a*b*L^2+20*a*b*T*L+6*a^2*T*L)
    (Q:=4*L^2+4*b*L^2+4*b^2*L^2+3*a^3*L^2) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 0 1 i e
        (-28*(T:ℤ)-16*(T:ℤ)*(a:ℤ)-15*((q:ℤ)^i)+12*((q:ℤ)^i)*(a:ℤ)+16*W*(T:ℤ)+48*W*(T:ℤ)*(a:ℤ)-4*W*((q:ℤ)^i)+4*W*((q:ℤ)^i)*(a:ℤ)+22*W^2*(T:ℤ)-4*W^2*((q:ℤ)^i)+8*W^3*(T:ℤ)+8*W^3*(T:ℤ)*(a:ℤ)+8*W^4*(T:ℤ)+40*S*(T:ℤ)-2*S*(T:ℤ)*(a:ℤ)+11*S*((q:ℤ)^i)-3*S*((q:ℤ)^i)*(a:ℤ)-44*S*W*(T:ℤ)-64*S*W*(T:ℤ)*(a:ℤ)-30*S*W^2*(T:ℤ)+6*S*W^2*(T:ℤ)*(a:ℤ)-28*S^2*(T:ℤ)+6*S^2*(T:ℤ)*(a:ℤ)+12*S^2*W*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 4 0 i e
        (9*(T:ℤ)^2+4*(T:ℤ)^2*(a:ℤ)-4*W*(T:ℤ)^2-12*W*(T:ℤ)^2*(a:ℤ)-4*W^2*(T:ℤ)^2+3*S*(T:ℤ)^2-3*S*(T:ℤ)^2*(a:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 1 0 i e
        (8*(T:ℤ)^2-20*(T:ℤ)^2*(a:ℤ)-80*W*(T:ℤ)^2-34*W*(T:ℤ)^2*(a:ℤ)+28*W^2*(T:ℤ)^2+64*W^2*(T:ℤ)^2*(a:ℤ)+4*S*(T:ℤ)^2+72*S*(T:ℤ)^2*(a:ℤ)+96*S*W*(T:ℤ)^2-18*S*W*(T:ℤ)^2*(a:ℤ)-12*S*W^2*(T:ℤ)^2-12*S^2*(T:ℤ)^2) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (-17*(T:ℤ)^2-13*(T:ℤ)^2*(a:ℤ)+17*S*(T:ℤ)^2-3*S*(T:ℤ)^2*(a:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (-4*(L:ℤ)^2+16*(T:ℤ)*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (24*(L:ℤ)^2+12*(T:ℤ)*(L:ℤ)+(T:ℤ)^2+12*(b:ℤ)*(L:ℤ)^2+20*(b:ℤ)*(T:ℤ)*(L:ℤ)+6*(a:ℤ)*(T:ℤ)*(L:ℤ)-3*(a:ℤ)^2*(L:ℤ)^2)) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      16*T*L+16*b*T*L+16*b^2*T*L+24*a*L^2+12*a*T*L+a*T^2+12*a*b*L^2+20*a*b*T*L+6*a^2*T*L ≠
      4*L^2+4*b*L^2+4*b^2*L^2+3*a^3*L^2 by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^2*T*L) (max (a*T^2) (a^3*L^2))
    change (16*T*L+16*b*T*L+16*b^2*T*L+24*a*L^2+12*a*T*L+a*T^2+12*a*b*L^2+20*a*b*T*L+6*a^2*T*L)+(4*L^2+4*b*L^2+4*b^2*L^2+3*a^3*L^2) ≤ _*M
    have r0 : b^2*T*L ≤ M := (le_max_left _ _)
    have r1 : a*T^2 ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a^3*L^2 ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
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
    have r12 : a^2*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 1 0 2 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_00_21 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^5) ((q^α)*(q^β)))) ≤ 2^7*(b^2*T^2) := by
  let e := min (i) (min (β*5) (α+β))
  have hqe : q^e = min ((q^i)) (min ((q^β)^5) ((q^α)*(q^β))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=10*T*L+4*T^2+10*b*T*L+4*b*T^2+10*b^2*T*L+4*b^2*T^2+14*a*L^2+9*a*T*L+3*a*T^2+4*a*b*L^2+10*a*b*T*L+4*a^2*L^2+4*a^2*T*L+4*a^2*T^2)
    (Q:=L^2+b*L^2+b^2*L^2+a*b*T^2) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 0 1 i e
        (-14*(T:ℤ)-11*(T:ℤ)*(a:ℤ)-8*((q:ℤ)^i)+6*((q:ℤ)^i)*(a:ℤ)+8*W*(T:ℤ)+24*W*(T:ℤ)*(a:ℤ)-W*((q:ℤ)^i)+2*W*((q:ℤ)^i)*(a:ℤ)+12*W^2*(T:ℤ)-2*W^2*(T:ℤ)*(a:ℤ)-W^2*((q:ℤ)^i)+2*W^3*(T:ℤ)+2*W^4*(T:ℤ)+18*S*(T:ℤ)+2*S*(T:ℤ)*(a:ℤ)+7*S*((q:ℤ)^i)-18*S*W*(T:ℤ)-32*S*W*(T:ℤ)*(a:ℤ)-20*S*W^2*(T:ℤ)-14*S^2*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 5 0 i e
        (-(T:ℤ)^2-2*(T:ℤ)^2*(a:ℤ)-W*(T:ℤ)^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 1 0 i e
        (13*(T:ℤ)^2+2*(T:ℤ)^2*(a:ℤ)-35*W*(T:ℤ)^2-24*W*(T:ℤ)^2*(a:ℤ)+10*W^2*(T:ℤ)^2+36*W^2*(T:ℤ)^2*(a:ℤ)+9*W^3*(T:ℤ)^2-9*S*(T:ℤ)^2+30*S*(T:ℤ)^2*(a:ℤ)+49*S*W*(T:ℤ)^2) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (-3*(T:ℤ)^2-8*(T:ℤ)^2*(a:ℤ)+7*S*(T:ℤ)^2) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (-(L:ℤ)^2+10*(T:ℤ)*(L:ℤ)+4*(T:ℤ)^2)) (dvd_mul_right ((a:ℤ)^1) (14*(L:ℤ)^2+9*(T:ℤ)*(L:ℤ)+3*(T:ℤ)^2+4*(b:ℤ)*(L:ℤ)^2+10*(b:ℤ)*(T:ℤ)*(L:ℤ)-(b:ℤ)*(T:ℤ)^2+4*(a:ℤ)*(L:ℤ)^2+4*(a:ℤ)*(T:ℤ)*(L:ℤ)+4*(a:ℤ)*(T:ℤ)^2)) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      10*T*L+4*T^2+10*b*T*L+4*b*T^2+10*b^2*T*L+4*b^2*T^2+14*a*L^2+9*a*T*L+3*a*T^2+4*a*b*L^2+10*a*b*T*L+4*a^2*L^2+4*a^2*T*L+4*a^2*T^2 ≠
      L^2+b*L^2+b^2*L^2+a*b*T^2 by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := b^2*T^2
    change (10*T*L+4*T^2+10*b*T*L+4*b*T^2+10*b^2*T*L+4*b^2*T^2+14*a*L^2+9*a*T*L+3*a*T^2+4*a*b*L^2+10*a*b*T*L+4*a^2*L^2+4*a^2*T*L+4*a^2*T^2)+(L^2+b*L^2+b^2*L^2+a*b*T^2) ≤ _*M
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
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_00_3 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : β ≤ α) (hb : a ∣ row b) (_ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^4) ((q^α)*(q^β)))) ≤ 2^4*(max (b^3*L) (a*b*T)) := by
  let e := min (i) (min (β*4) (α+β))
  have hqe : q^e = min ((q^i)) (min ((q^β)^4) ((q^α)*(q^β))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=L+4*a*b^2*L+3*a^3*L)
    (Q:=b^3*L+a*b*T+6*a^2*b*L) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 0 1 i e
        (-1-W-W*(a:ℤ)-W^2*(a:ℤ)+W^3+S*W) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 4 0 i e
        (-(T:ℤ)*(a:ℤ)-W*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 1 1 0 i e
        ((T:ℤ)+2*(T:ℤ)*(a:ℤ)+W*(T:ℤ)-W*(T:ℤ)*(a:ℤ)-S*(T:ℤ)) (by unfold e;omega))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 ((L:ℤ)-(b:ℤ)*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (-(b:ℤ)*(T:ℤ)+4*(b:ℤ)^2*(L:ℤ)-6*(a:ℤ)*(b:ℤ)*(L:ℤ)+3*(a:ℤ)^2*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      L+4*a*b^2*L+3*a^3*L ≠
      b^3*L+a*b*T+6*a^2*b*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^3*L) (a*b*T)
    change (L+4*a*b^2*L+3*a^3*L)+(b^3*L+a*b*T+6*a^2*b*L) ≤ _*M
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
    have r4 : a^2*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : a^3*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 0 0 0 3 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_00_7 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^6) (min ((q^α)*(q^β)^3) ((q^α)^2)))) ≤ 2^7*(max (b^2*T) (max (b^4*L) (a^2*b*T))) := by
  let e := min (i) (min (β*6) (min (α+β*3) (α*2)))
  have hqe : q^e = min ((q^i)) (min ((q^β)^6) (min ((q^α)*(q^β)^3) ((q^α)^2))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=T+b*T+b^2*T+b^4*L+6*a*L+3*a*b*L+a*b*T+3*a^2*b*L+14*a^2*b^2*L+6*a^4*L)
    (Q:=L+2*b*L+b^2*L+a*b^2*L+6*a*b^3*L+3*a^2*L+5*a^2*b*T+3*a^3*L+15*a^3*b*L) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 0 1 i e
        (1-5*(a:ℤ)+4*W+3*W^2+3*W^2*(a:ℤ)+2*W^3*(a:ℤ)-W^4+S*(a:ℤ)-2*S*W+S*W*(a:ℤ)-2*S*W^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 6 0 i e
        ((T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 3 0 i e
        (-2*(T:ℤ)+(T:ℤ)*(a:ℤ)-W*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        ((T:ℤ)-(T:ℤ)*(a:ℤ)+W*(T:ℤ)-W*(T:ℤ)*(a:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (-(L:ℤ)+(T:ℤ)-(b:ℤ)*(L:ℤ)+(b:ℤ)^2*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (6*(L:ℤ)+3*(b:ℤ)*(L:ℤ)+(b:ℤ)*(T:ℤ)-(b:ℤ)^2*(L:ℤ)-6*(b:ℤ)^3*(L:ℤ)-3*(a:ℤ)*(L:ℤ)+3*(a:ℤ)*(b:ℤ)*(L:ℤ)-5*(a:ℤ)*(b:ℤ)*(T:ℤ)+14*(a:ℤ)*(b:ℤ)^2*(L:ℤ)-3*(a:ℤ)^2*(L:ℤ)-15*(a:ℤ)^2*(b:ℤ)*(L:ℤ)+6*(a:ℤ)^3*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      T+b*T+b^2*T+b^4*L+6*a*L+3*a*b*L+a*b*T+3*a^2*b*L+14*a^2*b^2*L+6*a^4*L ≠
      L+2*b*L+b^2*L+a*b^2*L+6*a*b^3*L+3*a^2*L+5*a^2*b*T+3*a^3*L+15*a^3*b*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^2*T) (max (b^4*L) (a^2*b*T))
    change (T+b*T+b^2*T+b^4*L+6*a*L+3*a*b*L+a*b*T+3*a^2*b*L+14*a^2*b^2*L+6*a^4*L)+(L+2*b*L+b^2*L+a*b^2*L+6*a*b^3*L+3*a^2*L+5*a^2*b*T+3*a^3*L+15*a^3*b*L) ≤ _*M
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
    have r8 : a*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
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
      simpa [mul_assoc] using d.term 1 2 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : a*b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 3 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r14 : a^2*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 1 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r15 : a^2*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 2 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r16 : a^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 0 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r17 : a^3*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 1 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r18 : a^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 0 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_00_4 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : β ≤ α) (hb : a ∣ row b) (_ht : L ≤ T) (h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^5) ((q^α)*(q^β)))) ≤ 2^8*(max (b^3*L^2) (max (a*T^2) (a*b*T*L))) := by
  let e := min (i) (min (β*5) (α+β))
  have hqe : q^e = min ((q^i)) (min ((q^β)^5) ((q^α)*(q^β))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=9*b^3*L^2+5*a*b*T*L+6*a^2*T*L+66*a^2*b*L^2)
    (Q:=9*L^2+a*T^2+40*a*b^2*L^2+36*a^3*L^2) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 0 1 i e
        (-9*(T:ℤ)-9*(T:ℤ)*(a:ℤ)-10*((q:ℤ)^i)+9*W*(T:ℤ)*(a:ℤ)-13*W*((q:ℤ)^i)-13*W*((q:ℤ)^i)*(a:ℤ)-6*W^2*(T:ℤ)-13*W^2*((q:ℤ)^i)*(a:ℤ)-8*W^3*(T:ℤ)-8*W^3*(T:ℤ)*(a:ℤ)+9*W^3*((q:ℤ)^i)-10*W^4*(T:ℤ)*(a:ℤ)-18*W^5*(T:ℤ)+13*S*(T:ℤ)+2*S*(T:ℤ)*(a:ℤ)+S*((q:ℤ)^i)-S*((q:ℤ)^i)*(a:ℤ)+22*S*W*(T:ℤ)+44*S*W*(T:ℤ)*(a:ℤ)+13*S*W*((q:ℤ)^i)+24*S*W^2*(T:ℤ)-24*S*W^2*(T:ℤ)*(a:ℤ)+8*S*W^3*(T:ℤ)-4*S^2*(T:ℤ)+2*S^2*(T:ℤ)*(a:ℤ)-22*S^2*W*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 5 0 i e
        (-15*(T:ℤ)^2-15*(T:ℤ)^2*(a:ℤ)+23*W*(T:ℤ)^2*(a:ℤ)+9*W^2*(T:ℤ)^2+15*S*(T:ℤ)^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 1 0 i e
        (-9*(T:ℤ)^2+9*(T:ℤ)^2*(a:ℤ)+66*W*(T:ℤ)^2+33*W*(T:ℤ)^2*(a:ℤ)-31*W^2*(T:ℤ)^2-62*W^2*(T:ℤ)^2*(a:ℤ)-9*W^3*(T:ℤ)^2+9*W^3*(T:ℤ)^2*(a:ℤ)-27*S*(T:ℤ)^2*(a:ℤ)-66*S*W*(T:ℤ)^2+33*S*W*(T:ℤ)^2*(a:ℤ)+31*S*W^2*(T:ℤ)^2+9*S^2*(T:ℤ)^2) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (-3*(T:ℤ)^2-3*(T:ℤ)^2*(a:ℤ)+3*S*(T:ℤ)^2-S*(T:ℤ)^2*(a:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (-9*(L:ℤ)^2+9*(b:ℤ)*(L:ℤ)^2)) (dvd_mul_right ((a:ℤ)^1) (-(T:ℤ)^2+5*(b:ℤ)*(T:ℤ)*(L:ℤ)-40*(b:ℤ)^2*(L:ℤ)^2+6*(a:ℤ)*(T:ℤ)*(L:ℤ)+66*(a:ℤ)*(b:ℤ)*(L:ℤ)^2-36*(a:ℤ)^2*(L:ℤ)^2)) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 3)) h
    push_cast at hn
    obtain ⟨_,h₂,h₃,h₄⟩ := d.mod_three
    exact (show ∀ a b T L : ZMod 3, a=1 → b ≠ 0 → T=0 → L ≠ 0 →
      9*b^3*L^2+5*a*b*T*L+6*a^2*T*L+66*a^2*b*L^2 ≠
      9*L^2+a*T^2+40*a*b^2*L^2+36*a^3*L^2 by decide) _ _ _ _ (Interpolation.mod_one h1) h₂ h₃ h₄ hn
  · let M := max (b^3*L^2) (max (a*T^2) (a*b*T*L))
    change (9*b^3*L^2+5*a*b*T*L+6*a^2*T*L+66*a^2*b*L^2)+(9*L^2+a*T^2+40*a*b^2*L^2+36*a^3*L^2) ≤ _*M
    have r0 : b^3*L^2 ≤ M := (le_max_left _ _)
    have r1 : a*T^2 ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a*b*T*L ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : a*b^2*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 2 0 0 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : a^2*T*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 2 0 1 1 1 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : a^2*b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 0 0 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : a^3*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 0 0 0 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_00_6 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^6) (min ((q^α)*(q^β)^2) ((q^α)^2)))) ≤ 2^8*(max (b^2*T) (b^4*L)) := by
  let e := min (i) (min (β*6) (min (α+β*2) (α*2)))
  have hqe : q^e = min ((q^i)) (min ((q^β)^6) (min ((q^α)*(q^β)^2) ((q^α)^2))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=2*a*b*L+6*a*b^3*L+2*a^2*b*L+30*a^3*b*L)
    (Q:=9*L+6*T+8*b*L+6*b*T+9*b^2*L+6*b^2*T+b^4*L+21*a*L+5*a*T+6*a*b*T+9*a*b^2*L+27*a^2*L+5*a^2*T+24*a^2*b^2*L+12*a^3*L+21*a^4*L) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 0 1 i e
        (-6+5*(a:ℤ)-4*W-3*W^2-3*W^2*(a:ℤ)-2*W^3*(a:ℤ)+W^4+5*S-S*(a:ℤ)+12*S*W+4*S*W*(a:ℤ)+12*S*W^2+10*S^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 6 0 i e
        (-(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 2 0 i e
        (15*(T:ℤ)-8*W*(T:ℤ)-26*W*(T:ℤ)*(a:ℤ)-9*W^2*(T:ℤ)-30*S*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (4*(T:ℤ)+11*(T:ℤ)*(a:ℤ)-6*W*(T:ℤ)-24*W*(T:ℤ)*(a:ℤ)-10*S*(T:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (-9*(L:ℤ)-6*(T:ℤ)+(b:ℤ)*(L:ℤ)-(b:ℤ)^2*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (-21*(L:ℤ)-5*(T:ℤ)+2*(b:ℤ)*(L:ℤ)-6*(b:ℤ)*(T:ℤ)-9*(b:ℤ)^2*(L:ℤ)+6*(b:ℤ)^3*(L:ℤ)-27*(a:ℤ)*(L:ℤ)-5*(a:ℤ)*(T:ℤ)+2*(a:ℤ)*(b:ℤ)*(L:ℤ)-24*(a:ℤ)*(b:ℤ)^2*(L:ℤ)-12*(a:ℤ)^2*(L:ℤ)+30*(a:ℤ)^2*(b:ℤ)*(L:ℤ)-21*(a:ℤ)^3*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      2*a*b*L+6*a*b^3*L+2*a^2*b*L+30*a^3*b*L ≠
      9*L+6*T+8*b*L+6*b*T+9*b^2*L+6*b^2*T+b^4*L+21*a*L+5*a*T+6*a*b*T+9*a*b^2*L+27*a^2*L+5*a^2*T+24*a^2*b^2*L+12*a^3*L+21*a^4*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^2*T) (b^4*L)
    change (2*a*b*L+6*a*b^3*L+2*a^2*b*L+30*a^3*b*L)+(9*L+6*T+8*b*L+6*b*T+9*b^2*L+6*b^2*T+b^4*L+21*a*L+5*a*T+6*a*b*T+9*a*b^2*L+27*a^2*L+5*a^2*T+24*a^2*b^2*L+12*a^3*L+21*a^4*L) ≤ _*M
    have r0 : b^2*T ≤ M := (le_max_left _ _)
    have r1 : b^4*L ≤ M := (le_max_right _ _)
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
    have r11 : a*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 2 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : a*b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 3 0 0 4 0 1 (by decide) (by decide) (by decide)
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
      simpa [mul_assoc] using d.term 2 1 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r16 : a^2*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 2 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r17 : a^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 0 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r18 : a^3*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 1 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r19 : a^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 0 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_00_14 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : β ≤ α) (hb : a ∣ row b) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)^2) (min ((q^β)*(q^i)) (min ((q^β)^7) (min ((q^α)*(q^β)^3) ((q^α)^2))))) ≤ 2^11*(max (b^2*T^2) (max (b^3*T*L) (a^2*b^2*L^2))) := by
  let e := min (i*2) (min (β+i) (min (β*7) (min (α+β*3) (α*2))))
  have hqe : q^e = min ((q^i)^2) (min ((q^β)*(q^i)) (min ((q^β)^7) (min ((q^α)*(q^β)^3) ((q^α)^2)))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=36*L^2+17*T*L+7*T^2+37*b*L^2+7*b*T^2+37*b^2*L^2+7*b^2*T^2+b^3*L^2+18*a*L^2+9*a*T*L+6*a*T^2+9*a*b*T*L+30*a*b^2*L^2+36*a*b^2*T*L+216*a^2*L^2+7*a^2*T^2+37*a^2*b^2*L^2+171*a^3*L^2+162*a^4*L^2)
    (Q:=26*b*T*L+26*b^2*T*L+43*b^3*T*L+135*a*b*L^2+12*a^2*T*L+114*a^2*b*L^2+26*a^2*b*T*L+15*a^3*T*L+129*a^3*b*L^2) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 0 2 i e
        (6+7*(a:ℤ)+33*W-10*W*(a:ℤ)-4*W^2*(a:ℤ)+W^3-40*S-52*S*(a:ℤ)+4*S*W-55*S*W*(a:ℤ)+37*S*W^2+70*S^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 1 1 i e
        (57*(T:ℤ)+30*(T:ℤ)*(a:ℤ)-18*W*(T:ℤ)-93*W*(T:ℤ)*(a:ℤ)-37*W^2*(T:ℤ)+6*W^2*(T:ℤ)*(a:ℤ)+4*W^3*(T:ℤ)*(a:ℤ)-2*W^4*(T:ℤ)-121*S*(T:ℤ)-20*S*(T:ℤ)*(a:ℤ)-34*S*W*(T:ℤ)-50*S*W*(T:ℤ)*(a:ℤ)+6*S*W^2*(T:ℤ)-38*S*W^2*(T:ℤ)*(a:ℤ)-74*S*W^3*(T:ℤ)+90*S^2*(T:ℤ)-170*S^2*(T:ℤ)*(a:ℤ)+6*S^2*W*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 7 0 i e
        ((T:ℤ)^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 0 1 i e
        (7*(T:ℤ)-46*(T:ℤ)*(a:ℤ)+116*S*(T:ℤ)+244*S*(T:ℤ)*(a:ℤ)-140*S^2*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 3 0 i e
        (-9*(T:ℤ)^2-6*(T:ℤ)^2*(a:ℤ)-62*W*(T:ℤ)^2-58*W*(T:ℤ)^2*(a:ℤ)-6*W^2*(T:ℤ)^2+93*W^2*(T:ℤ)^2*(a:ℤ)+37*W^3*(T:ℤ)^2-17*S*(T:ℤ)^2+98*S*(T:ℤ)^2*(a:ℤ)+72*S*W*(T:ℤ)^2) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (-57*(T:ℤ)^2+57*(T:ℤ)^2*(a:ℤ)+381*W*(T:ℤ)^2+183*W*(T:ℤ)^2*(a:ℤ)-213*W^2*(T:ℤ)^2-354*W^2*(T:ℤ)^2*(a:ℤ)-6*S*(T:ℤ)^2-192*S*(T:ℤ)^2*(a:ℤ)-374*S*W*(T:ℤ)^2+225*S*W*(T:ℤ)^2*(a:ℤ)+237*S*W^2*(T:ℤ)^2+70*S^2*(T:ℤ)^2) (by unfold e;omega)))))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (36*(L:ℤ)^2+17*(T:ℤ)*(L:ℤ)+7*(T:ℤ)^2+(b:ℤ)*(L:ℤ)^2-43*(b:ℤ)*(T:ℤ)*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (18*(L:ℤ)^2+9*(T:ℤ)*(L:ℤ)+6*(T:ℤ)^2-135*(b:ℤ)*(L:ℤ)^2+9*(b:ℤ)*(T:ℤ)*(L:ℤ)+30*(b:ℤ)^2*(L:ℤ)^2+36*(b:ℤ)^2*(T:ℤ)*(L:ℤ)+216*(a:ℤ)*(L:ℤ)^2-12*(a:ℤ)*(T:ℤ)*(L:ℤ)+7*(a:ℤ)*(T:ℤ)^2-114*(a:ℤ)*(b:ℤ)*(L:ℤ)^2-26*(a:ℤ)*(b:ℤ)*(T:ℤ)*(L:ℤ)+37*(a:ℤ)*(b:ℤ)^2*(L:ℤ)^2+171*(a:ℤ)^2*(L:ℤ)^2-15*(a:ℤ)^2*(T:ℤ)*(L:ℤ)-129*(a:ℤ)^2*(b:ℤ)*(L:ℤ)^2+162*(a:ℤ)^3*(L:ℤ)^2)) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      36*L^2+17*T*L+7*T^2+37*b*L^2+7*b*T^2+37*b^2*L^2+7*b^2*T^2+b^3*L^2+18*a*L^2+9*a*T*L+6*a*T^2+9*a*b*T*L+30*a*b^2*L^2+36*a*b^2*T*L+216*a^2*L^2+7*a^2*T^2+37*a^2*b^2*L^2+171*a^3*L^2+162*a^4*L^2 ≠
      26*b*T*L+26*b^2*T*L+43*b^3*T*L+135*a*b*L^2+12*a^2*T*L+114*a^2*b*L^2+26*a^2*b*T*L+15*a^3*T*L+129*a^3*b*L^2 by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^2*T^2) (max (b^3*T*L) (a^2*b^2*L^2))
    change (36*L^2+17*T*L+7*T^2+37*b*L^2+7*b*T^2+37*b^2*L^2+7*b^2*T^2+b^3*L^2+18*a*L^2+9*a*T*L+6*a*T^2+9*a*b*T*L+30*a*b^2*L^2+36*a*b^2*T*L+216*a^2*L^2+7*a^2*T^2+37*a^2*b^2*L^2+171*a^3*L^2+162*a^4*L^2)+(26*b*T*L+26*b^2*T*L+43*b^3*T*L+135*a*b*L^2+12*a^2*T*L+114*a^2*b*L^2+26*a^2*b*T*L+15*a^3*T*L+129*a^3*b*L^2) ≤ _*M
    have r0 : b^2*T^2 ≤ M := (le_max_left _ _)
    have r1 : b^3*T*L ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a^2*b^2*L^2 ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r4 : T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 1 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r5 : T^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 2 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r7 : b*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 1 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r8 : b*T^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 2 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : b^2*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 0 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r10 : b^2*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 1 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r11 : b^3*L^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 3 0 0 3 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r12 : a*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r13 : a*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 1 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r14 : a*T^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 2 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r15 : a*b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r16 : a*b*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 1 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r17 : a*b^2*L^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 2 0 0 3 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r18 : a*b^2*T*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 2 1 0 3 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r19 : a^2*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r20 : a^2*T*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 1 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r21 : a^2*T^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 2 0 2 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r22 : a^2*b*L^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 1 0 0 3 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r23 : a^2*b*T*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 1 1 0 3 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r24 : a^3*L^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 0 0 0 3 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r25 : a^3*T*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 0 1 0 3 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r26 : a^3*b*L^2 ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 3 1 0 2 2 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r27 : a^4*L^2 ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 4 0 0 2 2 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_00_26 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ b-a) (hc : β ≤ α) (hb : a ∣ row b) (_ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^6) (min ((q^α)*(q^β)^2) ((q^α)^2)))) ≤ 2^10*(max (b^3*L^2) (max (a*T^2) (max (a*b*T*L) (a^2*b^2*L^2)))) := by
  let e := min (i) (min (β*6) (min (α+β*2) (α*2)))
  have hqe : q^e = min ((q^i)) (min ((q^β)^6) (min ((q^α)*(q^β)^2) ((q^α)^2))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=78*L^2+72*b*L^2+72*b^2*L^2+107*a*b^2*L^2+45*a^2*L^2+21*a^2*T*L+72*a^2*b^2*L^2+72*a^3*L^2+63*a^4*L^2)
    (Q:=6*b^3*L^2+18*a*L^2+a*T^2+36*a*b*L^2+70*a*b*T*L+120*a^2*b*L^2+108*a^3*b*L^2) ?_ ?_ ?_ ?_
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
    have he : (L:ℤ)=(a:ℤ)^0*(b:ℤ)^2*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^0*(b:ℤ)^2*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hs hw 0 0 1 i e
        (51*(T:ℤ)+51*(T:ℤ)*(a:ℤ)+50*((q:ℤ)^i)-66*W*(T:ℤ)*(a:ℤ)+32*W*((q:ℤ)^i)+32*W*((q:ℤ)^i)*(a:ℤ)-6*W^2*(T:ℤ)+17*W^2*((q:ℤ)^i)*(a:ℤ)-8*W^3*(T:ℤ)-8*W^3*(T:ℤ)*(a:ℤ)-6*W^3*((q:ℤ)^i)-10*W^4*(T:ℤ)*(a:ℤ)+12*W^5*(T:ℤ)-47*S*(T:ℤ)+2*S*(T:ℤ)*(a:ℤ)+S*((q:ℤ)^i)-S*((q:ℤ)^i)*(a:ℤ)+4*S*W*(T:ℤ)+8*S*W*(T:ℤ)*(a:ℤ)+40*S*W*((q:ℤ)^i)+36*S*W*((q:ℤ)^i)*(a:ℤ)+192*S*W^2*(T:ℤ)+96*S*W^2*(T:ℤ)*(a:ℤ)+72*S*W^2*((q:ℤ)^i)-136*S*W^3*(T:ℤ)-360*S*W^3*(T:ℤ)*(a:ℤ)-144*S*W^4*(T:ℤ)+50*S^2*(T:ℤ)+56*S^2*(T:ℤ)*(a:ℤ)+27*S^2*((q:ℤ)^i)-4*S^2*W*(T:ℤ)-180*S^2*W*(T:ℤ)*(a:ℤ)-342*S^2*W^2*(T:ℤ)-54*S^3*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 6 0 i e
        (-7*(T:ℤ)^2*(a:ℤ)-6*W*(T:ℤ)^2+72*S*(T:ℤ)^2) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 1 2 0 i e
        (54*(T:ℤ)^2+99*(T:ℤ)^2*(a:ℤ)+206*W*(T:ℤ)^2-164*W*(T:ℤ)^2*(a:ℤ)-525*W^2*(T:ℤ)^2-339*W^2*(T:ℤ)^2*(a:ℤ)+72*W^3*(T:ℤ)^2+324*W^3*(T:ℤ)^2*(a:ℤ)-432*S*(T:ℤ)^2-423*S*(T:ℤ)^2*(a:ℤ)-206*S*W*(T:ℤ)^2+612*S*W*(T:ℤ)^2*(a:ℤ)+603*S*W^2*(T:ℤ)^2+378*S^2*(T:ℤ)^2) (by unfold e;omega)) (Interpolation.combine hs hw 2 0 0 i e
        (-3*(T:ℤ)^2+24*(T:ℤ)^2*(a:ℤ)+144*W*(T:ℤ)^2-24*S*(T:ℤ)^2-55*S*(T:ℤ)^2*(a:ℤ)-144*S*W*(T:ℤ)^2+144*S*W*(T:ℤ)^2*(a:ℤ)+27*S^2*(T:ℤ)^2) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (78*(L:ℤ)^2-6*(b:ℤ)*(L:ℤ)^2)) (dvd_mul_right ((a:ℤ)^1) (-18*(L:ℤ)^2-(T:ℤ)^2-36*(b:ℤ)*(L:ℤ)^2-70*(b:ℤ)*(T:ℤ)*(L:ℤ)+107*(b:ℤ)^2*(L:ℤ)^2+45*(a:ℤ)*(L:ℤ)^2+21*(a:ℤ)*(T:ℤ)*(L:ℤ)-120*(a:ℤ)*(b:ℤ)*(L:ℤ)^2+72*(a:ℤ)*(b:ℤ)^2*(L:ℤ)^2+72*(a:ℤ)^2*(L:ℤ)^2-108*(a:ℤ)^2*(b:ℤ)*(L:ℤ)^2+63*(a:ℤ)^3*(L:ℤ)^2)) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      78*L^2+72*b*L^2+72*b^2*L^2+107*a*b^2*L^2+45*a^2*L^2+21*a^2*T*L+72*a^2*b^2*L^2+72*a^3*L^2+63*a^4*L^2 ≠
      6*b^3*L^2+18*a*L^2+a*T^2+36*a*b*L^2+70*a*b*T*L+120*a^2*b*L^2+108*a^3*b*L^2 by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^3*L^2) (max (a*T^2) (max (a*b*T*L) (a^2*b^2*L^2)))
    change (78*L^2+72*b*L^2+72*b^2*L^2+107*a*b^2*L^2+45*a^2*L^2+21*a^2*T*L+72*a^2*b^2*L^2+72*a^3*L^2+63*a^4*L^2)+(6*b^3*L^2+18*a*L^2+a*T^2+36*a*b*L^2+70*a*b*T*L+120*a^2*b*L^2+108*a^3*b*L^2) ≤ _*M
    have r0 : b^3*L^2 ≤ M := (le_max_left _ _)
    have r1 : a*T^2 ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a*b*T*L ≤ M := (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
    have r3 : a^2*b^2*L^2 ≤ M := (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
    have r4 : L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : b^2*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 0 0 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : a*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : a*b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : a*b^2*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 2 0 0 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : a^2*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : a^2*T*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 2 0 1 1 1 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : a^2*b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 0 0 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a^3*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 0 0 0 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r14 : a^3*b*L^2 ≤ M := by
      apply le_trans _ r3
      simpa [mul_assoc] using d.term 3 1 0 2 2 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r15 : a^4*L^2 ≤ M := by
      apply le_trans _ r3
      simpa [mul_assoc] using d.term 4 0 0 2 2 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_01_1 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : β ≤ α) (ht : L ≤ T) (h1 : a % 3 = 1) :
    a^0*(min ((q^i)) (min ((q^β)^2) ((q^α)))) ≤ 2^4*(max (T) (b*L)) := by
  let e := min (i) (min (β*2) (α))
  have hqe : q^e = min ((q^i)) (min ((q^β)^2) ((q^α))) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=3*L+T+2*b*L+3*a*L)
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
        (-1-(a:ℤ)-2*W) (by unfold e;omega)) (dvd_add (Interpolation.combine hs hw 0 2 0 i e
        (-3*(T:ℤ)-3*(T:ℤ)*(a:ℤ)+2*W*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hs hw 1 0 0 i e
        (2*(T:ℤ)+(T:ℤ)*(a:ℤ)) (by unfold e;omega))) using 1
    unfold S W
    ring
  · rw [pow_zero];exact one_dvd _
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 3)) h
    push_cast at hn
    obtain ⟨_,h₂,h₃,h₄⟩ := d.mod_three
    exact (show ∀ a b T L : ZMod 3, a=1 → b ≠ 0 → T=0 → L ≠ 0 →
      3*L+T+2*b*L+3*a*L ≠
      0 by decide) _ _ _ _ (Interpolation.mod_one h1) h₂ h₃ h₄ hn
  · let M := max (T) (b*L)
    change (3*L+T+2*b*L+3*a*L)+(0) ≤ _*M
    have r0 : T ≤ M := (le_max_left _ _)
    have r1 : b*L ≤ M := (le_max_right _ _)
    have r2 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 0 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r3 : a*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 0 0 1 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,Nat.zero_le M]

end AtBC

end RedBOneOutsideHighValuationAux
