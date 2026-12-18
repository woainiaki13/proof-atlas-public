import Conjectures.OddPerfect.RedBOneOutsideHighValuation.BCPoly2

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace AtBC

set_option maxHeartbeats 3500000 in
lemma bc_11_23 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : α ≤ β) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^0*(min ((q^i)) ((q^α)*(q^β))) ≤ 2^4*(max (b*T) (a*b*L)) := by
  let e := min (i) (α+β)
  have hqe : q^e = min ((q^i)) ((q^α)*(q^β)) := by simp only [e,d.pow_min,pow_add]
  rw [← hqe]
  refine d.finish (P:=a*b*L)
    (Q:=3*L+2*T+b*L+3*b*T+a*T) ?_ ?_ ?_ ?_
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
        (2+(b:ℤ)+S-W*(b:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 0 2 0 i e
        (-(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 1 1 0 i e
        (-(T:ℤ)+(T:ℤ)*(b:ℤ)) (by unfold e;omega))) using 1
    unfold S W
    ring
  · rw [pow_zero];exact one_dvd _
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      a*b*L ≠
      3*L+2*T+b*L+3*b*T+a*T by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b*T) (a*b*L)
    change (a*b*L)+(3*L+2*T+b*L+3*b*T+a*T) ≤ _*M
    have r0 : b*T ≤ M := (le_max_left _ _)
    have r1 : a*b*L ≤ M := (le_max_right _ _)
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
    have r5 : a*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 1 0 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_11_24 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : α ≤ β) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^0*(min ((q^i)) ((q^α)*(q^β)^2)) ≤ 2^7*(max (b^2*L^2) (max (a*T^2) (a*b*T*L))) := by
  let e := min (i) (α+β*2)
  have hqe : q^e = min ((q^i)) ((q^α)*(q^β)^2) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=27*L^2+9*T*L+18*b*L^2+22*b*T*L+7*b^2*L^2+9*a*L^2+3*a*T*L+6*a*b*L^2+12*a*b*T*L)
    (Q:=2*T^2+3*a*T^2) ?_ ?_ ?_ ?_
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
        (12*(T:ℤ)+15*(T:ℤ)*(b:ℤ)+17*((q:ℤ)^i)+2*((q:ℤ)^i)*(b:ℤ)-16*S*(T:ℤ)-2*S*(T:ℤ)*(b:ℤ)+S*((q:ℤ)^i)-2*S^2*(T:ℤ)+3*W*(T:ℤ)+6*W*(T:ℤ)*(b:ℤ)+9*W*((q:ℤ)^i)+6*W*((q:ℤ)^i)*(b:ℤ)-6*W*S*(T:ℤ)-12*W*S*(T:ℤ)*(b:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 0 3 0 i e
        ((T:ℤ)^2) (by unfold e;omega)) (Interpolation.combine hw hs 1 2 0 i e
        (-3*(T:ℤ)^2+6*(T:ℤ)^2*(b:ℤ)) (by unfold e;omega))) using 1
    unfold S W
    ring
  · rw [pow_zero];exact one_dvd _
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      27*L^2+9*T*L+18*b*L^2+22*b*T*L+7*b^2*L^2+9*a*L^2+3*a*T*L+6*a*b*L^2+12*a*b*T*L ≠
      2*T^2+3*a*T^2 by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^2*L^2) (max (a*T^2) (a*b*T*L))
    change (27*L^2+9*T*L+18*b*L^2+22*b*T*L+7*b^2*L^2+9*a*L^2+3*a*T*L+6*a*b*L^2+12*a*b*T*L)+(2*T^2+3*a*T^2) ≤ _*M
    have r0 : b^2*L^2 ≤ M := (le_max_left _ _)
    have r1 : a*T^2 ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a*b*T*L ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 2 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : T*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 0 1 1 0 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r5 : T^2 ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 0 2 1 0 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 2 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : b*T*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 0 1 1 1 1 1 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : a*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 2 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : a*T*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 1 1 0 2 2 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    have r10 : a*b*L^2 ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 2 0 2 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_11_25 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : α ≤ β) (hb : a ∣ row b) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^2) ((q^α)^2*(q^β)))) ≤ 2^4*(max (b^2*L) (a^2*b*T)) := by
  let e := min (i) (min (β*2) (α*2+β))
  have hqe : q^e = min ((q^i)) (min ((q^β)^2) ((q^α)^2*(q^β))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=2*a*L+2*a*T+2*a*b*T)
    (Q:=L+b*L+b^2*L+a^2*L+a^2*b*L+a^2*b*T) ?_ ?_ ?_ ?_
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
        (1+2*(b:ℤ)+3*S+S*(b:ℤ)-2*W-2*W*(b:ℤ)-2*W*S+W^2+W^2*(b:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 0 2 0 i e
        (-2*(T:ℤ)-(T:ℤ)*(b:ℤ)+2*W*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 2 1 0 i e
        (-(T:ℤ)*(b:ℤ)) (by unfold e;omega))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (-(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (2*(L:ℤ)+2*(T:ℤ)+2*(b:ℤ)*(T:ℤ)-(a:ℤ)*(L:ℤ)-(a:ℤ)*(b:ℤ)*(L:ℤ)-(a:ℤ)*(b:ℤ)*(T:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      2*a*L+2*a*T+2*a*b*T ≠
      L+b*L+b^2*L+a^2*L+a^2*b*L+a^2*b*T by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^2*L) (a^2*b*T)
    change (2*a*L+2*a*T+2*a*b*T)+(L+b*L+b^2*L+a^2*L+a^2*b*L+a^2*b*T) ≤ _*M
    have r0 : b^2*L ≤ M := (le_max_left _ _)
    have r1 : a^2*b*T ≤ M := (le_max_right _ _)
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
    have r5 : a*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 1 2 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : a*b*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 1 1 2 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : a^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : a^2*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 1 0 2 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inl ht)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_11_0 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : α ≤ β) (ht : L ≤ T) (h1 : a % 3 = 1) :
    a^0*(min ((q^i)) ((q^α))) ≤ 2^2*(max (T) (a*L)) := by
  let e := min (i) (α)
  have hqe : q^e = min ((q^i)) ((q^α)) := by simp only [e,d.pow_min]
  rw [← hqe]
  refine d.finish (P:=L+T+a*L)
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
        ((b:ℤ)-W) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 0 1 0 i e
        ((T:ℤ)-(T:ℤ)*(b:ℤ)+W*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 1 0 0 i e
        (-(T:ℤ)-(T:ℤ)*(b:ℤ)) (by unfold e;omega))) using 1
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
lemma bc_11_4 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : α ≤ β) (hb : a ∣ row b) (_ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*((q^α)^2) ≤ 2^4*(max (b^2*L) (max (a^2*b*L) (a^4*L))) := by
  let e := α*2
  have hqe : q^e = (q^α)^2 := by simp only [e,pow_mul]
  rw [← hqe]
  refine d.finish (P:=L+b*L+b^2*L+2*a*L+a*b*L+2*a^2*L+a^3*L+a^4*L)
    (Q:=a^2*b*L) ?_ ?_ ?_ ?_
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
    convert dvd_add (Interpolation.combine hw hs 0 2 0 i e
        (-(T:ℤ)-(T:ℤ)*(b:ℤ)-((q:ℤ)^i)+S*(T:ℤ)+W*(T:ℤ)-4*W*(T:ℤ)*(b:ℤ)+6*W^2*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 1 1 0 i e
        (-(T:ℤ)+3*(T:ℤ)*(b:ℤ)+3*((q:ℤ)^i)+4*((q:ℤ)^i)*(b:ℤ)-9*W*(T:ℤ)-4*W*(T:ℤ)*(b:ℤ)-6*W*((q:ℤ)^i)+W^2*(T:ℤ)-4*W^2*(T:ℤ)*(b:ℤ)+W^3*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 2 0 0 i e
        (3*(T:ℤ)+(T:ℤ)*(b:ℤ)+((q:ℤ)^i)-2*((q:ℤ)^i)*(b:ℤ)-W*(T:ℤ)+3*W*(T:ℤ)*(b:ℤ)+3*W*((q:ℤ)^i)+4*W*((q:ℤ)^i)*(b:ℤ)-W^2*(T:ℤ)-W^2*(T:ℤ)*(b:ℤ)-W^2*((q:ℤ)^i)) (by unfold e;omega))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 ((L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (2*(L:ℤ)+(b:ℤ)*(L:ℤ)+2*(a:ℤ)*(L:ℤ)-(a:ℤ)*(b:ℤ)*(L:ℤ)+(a:ℤ)^2*(L:ℤ)+(a:ℤ)^3*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      L+b*L+b^2*L+2*a*L+a*b*L+2*a^2*L+a^3*L+a^4*L ≠
      a^2*b*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^2*L) (max (a^2*b*L) (a^4*L))
    change (L+b*L+b^2*L+2*a*L+a*b*L+2*a^2*L+a^3*L+a^4*L)+(a^2*b*L) ≤ _*M
    have r0 : b^2*L ≤ M := (le_max_left _ _)
    have r1 : a^2*b*L ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a^4*L ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : a*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : a*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : a^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : a^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 0 0 2 1 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_11_5 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : α ≤ β) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^0*(min ((q^i)) ((q^β)^3)) ≤ 2^5*(max (b*T) (b^4*L)) := by
  let e := min (i) (β*3)
  have hqe : q^e = min ((q^i)) ((q^β)^3) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=0)
    (Q:=6*L+T+7*b*L+3*b*T+6*b^2*L+3*b^3*L+b^4*L) ?_ ?_ ?_ ?_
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
        (3+2*(b:ℤ)+2*S+S*(b:ℤ)+S^2) (by unfold e;omega)) (Interpolation.combine hw hs 0 3 0 i e
        (-(T:ℤ)) (by unfold e;omega)) using 1
    unfold S W
    ring
  · rw [pow_zero];exact one_dvd _
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      0 ≠
      6*L+T+7*b*L+3*b*T+6*b^2*L+3*b^3*L+b^4*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b*T) (b^4*L)
    change (0)+(6*L+T+7*b*L+3*b*T+6*b^2*L+3*b^3*L+b^4*L) ≤ _*M
    have r0 : b*T ≤ M := (le_max_left _ _)
    have r1 : b^4*L ≤ M := (le_max_right _ _)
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
    have r5 : b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 2 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 3 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_11_6 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : α ≤ β) (hb : a ∣ row b) (_ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^α)*(q^β)) ((q^α)^3)) ≤ 2^7*(max (a*b^2*L) (a^6*L)) := by
  let e := min (α+β) (α*3)
  have hqe : q^e = min ((q^α)*(q^β)) ((q^α)^3) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=L+b*L+b^2*L+a^6*L)
    (Q:=7*a*L+13*a*b*L+7*a*b^2*L+15*a^2*L+15*a^2*b*L+10*a^3*L) ?_ ?_ ?_ ?_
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
    convert dvd_add (Interpolation.combine hw hs 0 2 0 i e
        (-3*(T:ℤ)*(b:ℤ)-3*((q:ℤ)^i)-3*((q:ℤ)^i)*(b:ℤ)-S*(T:ℤ)+2*S*(T:ℤ)*(b:ℤ)-S*((q:ℤ)^i)+S^2*(T:ℤ)+23*W*(T:ℤ)+12*W*(T:ℤ)*(b:ℤ)+18*W*((q:ℤ)^i)+6*W*((q:ℤ)^i)*(b:ℤ)-12*W*S*(T:ℤ)-6*W*S*(T:ℤ)*(b:ℤ)-30*W^2*(T:ℤ)+15*W^2*(T:ℤ)*(b:ℤ)-15*W^2*((q:ℤ)^i)+15*W^2*S*(T:ℤ)-20*W^3*(T:ℤ)-20*W^3*(T:ℤ)*(b:ℤ)+15*W^4*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 1 1 0 i e
        (-11*(T:ℤ)-5*(T:ℤ)*(b:ℤ)-5*((q:ℤ)^i)+6*((q:ℤ)^i)*(b:ℤ)+15*W*(T:ℤ)-15*W*(T:ℤ)*(b:ℤ)-15*W*((q:ℤ)^i)-30*W*((q:ℤ)^i)*(b:ℤ)+30*W^2*(T:ℤ)+40*W^2*(T:ℤ)*(b:ℤ)+40*W^2*((q:ℤ)^i)+20*W^2*((q:ℤ)^i)*(b:ℤ)-30*W^3*(T:ℤ)-15*W^3*((q:ℤ)^i)-6*W^4*(T:ℤ)*(b:ℤ)+W^5*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 3 0 0 i e
        (-10*(T:ℤ)-10*(T:ℤ)*(b:ℤ)-10*((q:ℤ)^i)+15*W*(T:ℤ)-15*W*((q:ℤ)^i)*(b:ℤ)+6*W^2*(T:ℤ)*(b:ℤ)+6*W^2*((q:ℤ)^i)+6*W^2*((q:ℤ)^i)*(b:ℤ)-W^3*(T:ℤ)-W^3*(T:ℤ)*(b:ℤ)-W^3*((q:ℤ)^i)) (by unfold e;omega))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 ((L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (-7*(L:ℤ)-13*(b:ℤ)*(L:ℤ)-7*(b:ℤ)^2*(L:ℤ)-15*(a:ℤ)*(L:ℤ)-15*(a:ℤ)*(b:ℤ)*(L:ℤ)-10*(a:ℤ)^2*(L:ℤ)+(a:ℤ)^5*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      L+b*L+b^2*L+a^6*L ≠
      7*a*L+13*a*b*L+7*a*b^2*L+15*a^2*L+15*a^2*b*L+10*a^3*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (a*b^2*L) (a^6*L)
    change (L+b*L+b^2*L+a^6*L)+(7*a*L+13*a*b*L+7*a*b^2*L+15*a^2*L+15*a^2*b*L+10*a^3*L) ≤ _*M
    have r0 : a*b^2*L ≤ M := (le_max_left _ _)
    have r1 : a^6*L ≤ M := (le_max_right _ _)
    have r2 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 1 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r3 : b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 1 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 0 1 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : a*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 1 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : a*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 1 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : a^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 1 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : a^2*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 0 1 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : a^3*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 0 0 1 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_11_16 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : α ≤ β) (ht : L ≤ T) (h1 : a % 3 = 1) :
    a^0*(min ((q^i)) (min ((q^β)^2) ((q^α)^3))) ≤ 2^6*(max (T) (max (b*L) (a^5*L))) := by
  let e := min (i) (min (β*2) (α*3))
  have hqe : q^e = min ((q^i)) (min ((q^β)^2) ((q^α)^3)) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=5*L+T+2*b*L+10*a*L+10*a^2*L+10*a^3*L+5*a^4*L+2*a^5*L)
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
        ((b:ℤ)+S+2*S*(b:ℤ)+S^2+2*S^2*(b:ℤ)-10*W*S^2+10*W^2*S+20*W^2*S*(b:ℤ)+10*W^3-20*W^3*S+5*W^4+10*W^4*(b:ℤ)-2*W^5) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 0 2 0 i e
        (-(T:ℤ)*(b:ℤ)+S*(T:ℤ)-2*S*(T:ℤ)*(b:ℤ)-10*W*(T:ℤ)-10*W*(T:ℤ)*(b:ℤ)+10*W*S*(T:ℤ)+10*W^2*(T:ℤ)-20*W^2*(T:ℤ)*(b:ℤ)+20*W^3*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 2 1 0 i e
        (-10*(T:ℤ)+10*(T:ℤ)*(b:ℤ)-30*W*(T:ℤ)-20*W*(T:ℤ)*(b:ℤ)+5*W^2*(T:ℤ)-10*W^2*(T:ℤ)*(b:ℤ)+2*W^3*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 3 0 0 i e
        (10*(T:ℤ)+10*(T:ℤ)*(b:ℤ)-5*W*(T:ℤ)+5*W*(T:ℤ)*(b:ℤ)-2*W^2*(T:ℤ)-2*W^2*(T:ℤ)*(b:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · rw [pow_zero];exact one_dvd _
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 3)) h
    push_cast at hn
    obtain ⟨_,h₂,h₃,h₄⟩ := d.mod_three
    exact (show ∀ a b T L : ZMod 3, a=1 → b ≠ 0 → T=0 → L ≠ 0 →
      5*L+T+2*b*L+10*a*L+10*a^2*L+10*a^3*L+5*a^4*L+2*a^5*L ≠
      0 by decide) _ _ _ _ (Interpolation.mod_one h1) h₂ h₃ h₄ hn
  · let M := max (T) (max (b*L) (a^5*L))
    change (5*L+T+2*b*L+10*a*L+10*a^2*L+10*a^3*L+5*a^4*L+2*a^5*L)+(0) ≤ _*M
    have r0 : T ≤ M := (le_max_left _ _)
    have r1 : b*L ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a^5*L ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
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
      simpa [mul_assoc] using d.term 2 0 0 5 0 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : a^3*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 3 0 0 5 0 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : a^4*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 4 0 0 5 0 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,Nat.zero_le M]

set_option maxHeartbeats 3500000 in
lemma bc_11_17 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : α ≤ β) (hb : a ∣ row b) (_ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^1*(min ((q^i)) (min ((q^β)^3) ((q^α)^2*(q^β)^2))) ≤ 2^6*(max (b^4*L) (max (a^2*b*T) (a^2*b^3*L))) := by
  let e := min (i) (min (β*3) (α*2+β*2))
  have hqe : q^e = min ((q^i)) (min ((q^β)^3) ((q^α)^2*(q^β)^2)) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine d.finish (P:=6*a*L+2*a*T+4*a*b*L+4*a*b*T+2*a*b^2*L)
    (Q:=L+2*b*L+3*b^2*L+2*b^3*L+b^4*L+2*a^2*L+3*a^2*b*L+a^2*b*T+2*a^2*b^2*L+a^2*b^3*L) ?_ ?_ ?_ ?_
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
        (1+4*(b:ℤ)+5*S+3*S*(b:ℤ)+3*S^2+S^2*(b:ℤ)-4*W-4*W*(b:ℤ)-4*W*S-2*W*S*(b:ℤ)-2*W*S^2+W^2+W^2*(b:ℤ)+W^2*S+W^2*S*(b:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 0 3 0 i e
        (-2*(T:ℤ)-(T:ℤ)*(b:ℤ)+2*W*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 2 2 0 i e
        (-(T:ℤ)*(b:ℤ)) (by unfold e;omega))) using 1
    unfold S W
    ring
  · have hB : (a:ℤ) ∣ (b:ℤ)^2+b+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 1 0 (-(L:ℤ)-(b:ℤ)*(L:ℤ)-(b:ℤ)^2*(L:ℤ))) (dvd_mul_right ((a:ℤ)^1) (6*(L:ℤ)+2*(T:ℤ)+4*(b:ℤ)*(L:ℤ)+4*(b:ℤ)*(T:ℤ)+2*(b:ℤ)^2*(L:ℤ)-2*(a:ℤ)*(L:ℤ)-3*(a:ℤ)*(b:ℤ)*(L:ℤ)-(a:ℤ)*(b:ℤ)*(T:ℤ)-2*(a:ℤ)*(b:ℤ)^2*(L:ℤ)-(a:ℤ)*(b:ℤ)^3*(L:ℤ))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      6*a*L+2*a*T+4*a*b*L+4*a*b*T+2*a*b^2*L ≠
      L+2*b*L+3*b^2*L+2*b^3*L+b^4*L+2*a^2*L+3*a^2*b*L+a^2*b*T+2*a^2*b^2*L+a^2*b^3*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^4*L) (max (a^2*b*T) (a^2*b^3*L))
    change (6*a*L+2*a*T+4*a*b*L+4*a*b*T+2*a*b^2*L)+(L+2*b*L+3*b^2*L+2*b^3*L+b^4*L+2*a^2*L+3*a^2*b*L+a^2*b*T+2*a^2*b^2*L+a^2*b^3*L) ≤ _*M
    have r0 : b^4*L ≤ M := (le_max_left _ _)
    have r1 : a^2*b*T ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a^2*b^3*L ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : b^3*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 3 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : a*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : a*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 1 2 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : a*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : a*b*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 1 1 2 1 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : a*b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 2 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : a^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 4 0 1 (by decide) (by decide) (by decide)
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
lemma bc_11_26 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 0 2)
    (hr : q^(min α β) ∣ a+b+1) (hc : α ≤ β) (ht : L ≤ T) (_h1 : a % 3 = 1) :
    a^0*(min ((q^i)) ((q^α)^2)) ≤ 2^5*(max (T) (max (b*L) (a^3*L))) := by
  let e := min (i) (α*2)
  have hqe : q^e = min ((q^i)) ((q^α)^2) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine d.finish (P:=0)
    (Q:=4*L+T+2*b*L+6*a*L+3*a^2*L+2*a^3*L) ?_ ?_ ?_ ?_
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
        (-(b:ℤ)-S-2*S*(b:ℤ)+6*W*S-3*W^2-6*W^2*(b:ℤ)+2*W^3) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 0 2 0 i e
        (-(T:ℤ)+2*(T:ℤ)*(b:ℤ)-6*W*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 1 1 0 i e
        (6*(T:ℤ)+6*(T:ℤ)*(b:ℤ)-3*W*(T:ℤ)+6*W*(T:ℤ)*(b:ℤ)-2*W^2*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 2 0 0 i e
        (3*(T:ℤ)-3*(T:ℤ)*(b:ℤ)+2*W*(T:ℤ)+2*W*(T:ℤ)*(b:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · rw [pow_zero];exact one_dvd _
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      0 ≠
      4*L+T+2*b*L+6*a*L+3*a^2*L+2*a^3*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (T) (max (b*L) (a^3*L))
    change (0)+(4*L+T+2*b*L+6*a*L+3*a^2*L+2*a^3*L) ≤ _*M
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

end AtBC

end RedBOneOutsideHighValuationAux
