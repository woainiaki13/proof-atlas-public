import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Reciprocity

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

lemma Data.a_load_floor {a b c q e s : ℕ} (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) (ht : a ∣ sig s) :
    a^43*b^8 ≤ (c+1)^20 := by
  have hq := d.large_q bad
  have hconst : 2*80^4 ≤ q^12 :=
    (show 2*80^4 ≤ 7^12 by decide).trans (Nat.pow_le_pow_left hq _)
  have ha : a^5 ≤ q^16*s^4 := by
    linarith only [d.tail_source_fifth hc d.pa ht,
      Nat.mul_le_mul_right (q^4*s^4) hconst]
  unfold Bound at bad
  calc
    a^43*b^8 = (a^8*b^8)*(a^5)^7 := by ring
    _ ≤ (a^8*b^8)*(q^16*s^4)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 7)
    _ ≤ c^20 := by
      linarith only [Nat.pow_le_pow_left (le_of_not_gt bad) 4,
        Nat.zero_le (a^8*b^8*q^112*s^28)]
    _ ≤ (c+1)^20 := Nat.pow_le_pow_left (Nat.le_succ c) _

private lemma tail_at_same {a b X J I L T : ℕ} (hab : a < b)
    (hj : J ∣ X) (hi : X*J ∣ I) (hb : X*J ∣ row b) (hw : X ∣ b-a)
    (ht : I+L=a*b*T) (hn : ¬ L ∣ I) :
    X*J ≤ 8*T ∨ X*J ≤ 8*L*b := by
  let W := b-a
  have hba : a+W=b := by unfold W;omega
  have hw2 : X*J ∣ W^2 := by rw [sq];exact mul_dvd_mul hw (hj.trans hw)
  have hx := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hb (b-1)) T
  have hy := dvd_add (dvd_mul_of_dvd_left hi (b+W)) (dvd_mul_of_dvd_right hw2 (T*b))
  have he : T+T*((b-1)*row b)=L*(b+W)+(I*(b+W)+T*b*W^2) := by
    have hb3 : 1+(b-1)*row b=b^3 := by
      unfold row
      linarith only [congrArg (fun t => t*(b^2+b+1))
        (Nat.sub_add_cancel (by omega : 1 ≤ b))]
    have h1 : a*b*T*(b+W)+T*b*W^2=T*b^3 := by
      rw [← hba]
      ring
    linarith only [h1,congrArg (fun t => T*t) hb3,congrArg (fun t => t*(b+W)) ht]
  have hne : T ≠ L*(b+W) := by
    intro h
    apply hn
    apply (Nat.dvd_add_left (dvd_refl L)).mp
    rw [ht,h]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rcases lt_or_gt_of_ne hne with h|h
  · have hd : X*J ∣ L*(b+W)-T := by
      rw [show L*(b+W)-T=T*((b-1)*row b)-(I*(b+W)+T*b*W^2) by omega]
      exact Nat.dvd_sub hx hy
    have h1 := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd
    right
    linarith only [h1,Nat.sub_le (L*(b+W)) T,
      Nat.mul_le_mul_left L (show b+W ≤ 8*b by omega)]
  · have hd : X*J ∣ T-L*(b+W) := by
      rw [show T-L*(b+W)=I*(b+W)+T*b*W^2-T*((b-1)*row b) by omega]
      exact Nat.dvd_sub hy hx
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd
    left;omega

private lemma tail_at_norm {b w U J n L : ℕ} (hb : J ∣ row b)
    (hw : J ∣ b*(U+2*w)+w) (hn : J ∣ n+b*L*w) :
    J ∣ 3*n*(U+2*w)+L*(3*U*w+U^2) := by
  have hv : J ∣ U^2+3*U*w+3*w^2 := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left hw (b*(U+2*w)+U+w))).mp
    rw [show (b*(U+2*w)+w)*(b*(U+2*w)+U+w)+(U^2+3*U*w+3*w^2)
      = (U+2*w)^2*row b by unfold row;ring]
    exact dvd_mul_of_dvd_right hb _
  apply (Nat.dvd_add_left (dvd_mul_of_dvd_right hw (3*L*w))).mp
  rw [show 3*n*(U+2*w)+L*(3*U*w+U^2)+3*L*w*(b*(U+2*w)+w) =
      3*(U+2*w)*(n+b*L*w)+L*(U^2+3*U*w+3*w^2) by ring]
  exact dvd_add (dvd_mul_of_dvd_right hn _) (dvd_mul_of_dvd_right hv _)

private lemma tail_at_norm_size {a b w U J n L T X : ℕ} (ha : 11 ≤ a) (hab : a < b)
    (hA : row a=b*X*U) (hw : a+b+1=X*w) (hl : 0 < L) (ht : T=L+X*n)
    (hn : J ∣ 3*n*(U+2*w)+L*(3*U*w+U^2)) :
    X*(X*J) ≤ 64*T*b ∨ X*(X*J) ≤ 64*L*a^2 := by
  have hb : 0 < b := by omega
  have hu : 0 < U := by
    by_contra! h
    rw [show U=0 by omega,mul_zero] at hA
    unfold row at hA
    omega
  have hs := Nat.le_of_dvd (show 0 < 3*n*(U+2*w)+L*(3*U*w+U^2) by positivity) hn
  have h2 : b*X*U ≤ 2*a^2 := hA.symm.le.trans (row_bound (by omega)).le
  have h3 : X*U ≤ 2*b := by
    apply Nat.le_of_mul_le_mul_left _ hb
    linarith only [h2,Nat.pow_le_pow_left hab.le 2]
  have h4 : X*(U+2*w) ≤ 6*b := by linarith only [h3,hw,hab]
  have h5 : X*(3*w+U) ≤ 8*b := by linarith only [h3,hw,hab]
  have h6 : X*(X*J) ≤ 18*T*b+16*L*a^2 := by
    linarith only [Nat.mul_le_mul_left (X^2) hs,
      Nat.mul_le_mul (show X*n ≤ T by omega) h4,Nat.mul_le_mul_left (L*X*U) h5,
      Nat.mul_le_mul_left L h2]
  rcases le_total (T*b) (L*a^2) with h|h
  · right;linarith only [h6,h,Nat.zero_le (L*a^2)]
  · left;linarith only [h6,h,Nat.zero_le (T*b)]

set_option maxHeartbeats 1000000 in
private lemma tail_at_reverse {a b X J I T L U : ℕ} (ha : 11 ≤ a) (hab : a < b)
    (hA : row a=b*X*U) (hx : 0 < X) (hj : J ∣ X)
    (hi : X*J ∣ I) (hb : X*J ∣ row b) (hw : X ∣ a+b+1)
    (ht : I+L=a*b*T) (hl : 0 < L) (hn : ¬ L ∣ I) :
    X*J ≤ 8*L*b ∨ X*(X*J) ≤ 64*T*b ∨ X*(X*J) ≤ 64*L*a^2 := by
  obtain ⟨w,hw⟩ := hw
  have he : I+row b*T+L=T+b*X*w*T := by
    unfold row
    linarith only [ht,congrArg (fun t => b*t*T) hw]
  have h0 := dvd_add hi (dvd_mul_of_dvd_left hb T)
  rcases le_or_gt T L with h|h
  · have hne : T ≠ L := by
      intro hh
      apply hn
      apply (Nat.dvd_add_left (dvd_refl L)).mp
      rw [ht,hh]
      exact dvd_mul_left _ _
    have hd : X ∣ L-T := by
      rw [show L-T=b*X*w*T-(I+row b*T) by omega]
      exact Nat.dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
        ((dvd_mul_right _ _).trans h0)
    have hxL : X ≤ L := (Nat.le_of_dvd (Nat.sub_pos_of_lt (lt_of_le_of_ne h hne)) hd).trans
      (Nat.sub_le _ _)
    have hw1 : X ≤ 2*b := (Nat.le_of_dvd (show 0 < a+b+1 by omega)
      (show X ∣ a+b+1 from ⟨w,hw⟩)).trans (by omega)
    have hj1 := (Nat.le_of_dvd hx hj).trans hw1
    left
    linarith only [Nat.mul_le_mul hxL hj1,Nat.zero_le (L*b)]
  have hxt : X ∣ T-L := by
    rw [show T-L=I+row b*T-b*X*w*T by omega]
    exact Nat.dvd_sub ((dvd_mul_right _ _).trans h0)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  obtain ⟨n,hn'⟩ := hxt
  have ht' : T=L+X*n := by omega
  have h1 : J ∣ n+b*L*w := by
    apply Nat.dvd_of_mul_dvd_mul_left hx
    apply (Nat.dvd_add_left (show X*J ∣ X*(X*(b*w*n)) from
      mul_dvd_mul (dvd_refl X) (dvd_mul_of_dvd_left hj _))).mp
    rw [show X*(n+b*L*w)+X*(X*(b*w*n))=I+row b*T by
      linarith only [he,ht',congrArg (fun t => b*X*w*t) ht']]
    exact h0
  have h2 : J ∣ b*(U+2*w)+w := by
    apply Nat.dvd_of_mul_dvd_mul_left hx
    rw [show X*(b*(U+2*w)+w)=row b+(X*w)^2 by
      rw [← hw]
      unfold row at hA ⊢
      linarith only [hA,hw,congrArg (fun t => 2*b*t) hw]]
    exact dvd_add hb (by
      rw [sq]
      exact mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_of_dvd_left hj _))
  have hg := tail_at_norm ((dvd_mul_left _ _).trans hb) h2 h1
  exact .inr (tail_at_norm_size ha hab hA hw hl ht' hg)

private lemma tail_at_mix {a b q α β i L T D E H : ℕ}
    (pq : q.Prime) (hq : 7 ≤ q) (ha : 11 ≤ a) (hab : a < b)
    (hA : b*q^α ∣ row a) (hB : q^β ∣ row b) (hi : q^i+L=D*E)
    (ht : a*b*T=D*E) (hl : 0 < L) (hn : ¬ L ∣ q^i) (hd : H*L ≤ D) (hβ : β ≤ i) :
    q^β ≤ q^α ∨
    a*b*(q^α)^2 ≤ D*E*2^3 ∨
    (q^α)^2*H ≤ b*D*2^3 ∨
    a*b*q^β ≤ D*E*2^3 ∨
    q^β*H ≤ b*D*2^3 ∨
    a*(q^α)^3 ≤ D*E*2^6 ∨
    (q^α)^3*H ≤ a^2*D*2^6 ∨
    a*q^α*q^β ≤ D*E*2^6 ∨
    q^α*q^β*H ≤ a^2*D*2^6 := by
  rcases le_total β α with h|h
  · exact .inl (Nat.pow_le_pow_right pq.pos h)
  let X := q^α
  let J := q^(min α (β-α))
  have hx : 0 < X := pow_pos pq.pos _
  have hj : J ∣ X := pow_dvd_pow _ (min_le_left _ _)
  have hr : X*J ∣ q^β := by
    unfold X J
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  have hh : X*J ∣ q^i := hr.trans (pow_dvd_pow _ hβ)
  have hb := hr.trans hB
  have he := hi.trans ht.symm
  have hm : X*J ≤ 8*T ∨ X*J ≤ 8*L*b ∨ X*(X*J) ≤ 64*T*b ∨
      X*(X*J) ≤ 64*L*a^2 := by
    have h1 : X ∣ row a := (dvd_mul_left _ _).trans hA
    have h2 : X ∣ row b := (pow_dvd_pow q h).trans hB
    rcases pair_cross_roots pq hq hab h1 h2 with h3|h3
    · exact (tail_at_same hab hj hh hb h3 he hn).elim Or.inl (fun z => .inr (.inl z))
    obtain ⟨U,hu⟩ := hA
    exact .inr (tail_at_reverse ha hab hu hx hj hh hb h3 he hl hn)
  have h1 : a*b*(X*J) ≤ D*E*2^3 ∨ X*J*H ≤ b*D*2^3 ∨
      a*X*(X*J) ≤ D*E*2^6 ∨ X*(X*J)*H ≤ a^2*D*2^6 := by
    rcases hm with h1|h1|h1|h1
    · left;linarith only [Nat.mul_le_mul_left (a*b) h1,ht]
    · right;left;linarith only [Nat.mul_le_mul_left H h1,Nat.mul_le_mul_left b hd]
    · right;right;left;linarith only [Nat.mul_le_mul_left a h1,ht]
    · right;right;right
      linarith only [Nat.mul_le_mul_left H h1,Nat.mul_le_mul_left (a^2) hd]
  rcases le_total α (β-α) with u|u
  · rw [show X*J=(q^α)^2 by unfold X J;rw [min_eq_left u,sq]] at h1
    unfold X at h1
    rcases h1 with v|v|v|v
    · exact .inr (.inl v)
    · exact .inr (.inr (.inl v))
    · right;right;right;right;right;left;linarith only [v]
    · right;right;right;right;right;right;left;linarith only [v]
  · rw [show X*J=q^β by
      unfold X J
      rw [min_eq_right u,← pow_add,Nat.add_sub_of_le h]] at h1
    rcases h1 with v|v|v|v
    · exact .inr (.inr (.inr (.inl v)))
    · exact .inr (.inr (.inr (.inr (.inl v))))
    · right;right;right;right;right;right;right;left
      exact v
    · right;right;right;right;right;right;right;right
      exact v

namespace PairBudget

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma tail_at_tier1_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp u ⟨0,1,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v2 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v4 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (v5 : cmp u ⟨43,8,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,20,20,0⟩)
    (v7 : cmp u ⟨0,0,0,2,0,2,1,0⟩ ⟨0,6,0,0,1,0,0,9⟩)
    (c0 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩ ∨
      cmp u ⟨1,1,2,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,3⟩ ∨
      cmp u ⟨0,0,2,0,0,1,0,0⟩ ⟨0,1,0,0,1,0,0,3⟩ ∨
      cmp u ⟨1,1,0,1,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,3⟩ ∨
      cmp u ⟨0,0,0,1,0,1,0,0⟩ ⟨0,1,0,0,1,0,0,3⟩ ∨
      cmp u ⟨1,0,3,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,6⟩ ∨
      cmp u ⟨0,0,3,0,0,1,0,0⟩ ⟨2,0,0,0,1,0,0,6⟩ ∨
      cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,6⟩ ∨
      cmp u ⟨0,0,1,1,0,1,0,0⟩ ⟨2,0,0,0,1,0,0,6⟩)
    (c1 : cmp u ⟨0,1,0,1,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,1⟩ ∨
      cmp u ⟨0,0,0,1,0,1,0,0⟩ ⟨0,1,0,0,1,0,0,2⟩)
    (c2 : cmp u ⟨0,2,0,1,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,4⟩ ∨
      cmp u ⟨0,0,0,1,0,2,1,0⟩ ⟨0,4,0,0,1,0,0,7⟩)
    (c3 : cmp u ⟨0,0,0,0,0,1,1,0⟩ ⟨0,2,0,0,0,0,0,7⟩ ∨
      cmp u ⟨0,0,0,3,0,1,0,0⟩ ⟨0,2,0,0,2,0,1,6⟩)
    (c4 : cmp u ⟨0,0,0,0,2,0,2,0⟩ ⟨0,0,0,3,0,0,0,2⟩ ∨
      cmp u ⟨0,0,0,0,0,1,1,0⟩ ⟨0,2,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,3,0,5,0,0,0,0⟩ ⟨0,0,0,0,4,0,4,7⟩ ∨
      cmp u ⟨0,0,0,5,0,2,0,0⟩ ⟨0,2,0,0,4,0,2,9⟩ ∨
      cmp u ⟨0,1,0,5,0,1,0,0⟩ ⟨0,0,0,0,4,0,3,7⟩ ∨
      cmp u ⟨0,3,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,7⟩ ∨
      cmp u ⟨0,0,0,0,0,2,1,0⟩ ⟨0,2,0,0,1,0,0,10⟩ ∨
      cmp u ⟨0,1,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,7⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨9,2,0,0,7,0,2,40⟩ := by
  rcases c1 with t8|t8
  · rcases c2 with t9|t9
    · exact finish 3 ⟨0,0,0,0,0,0,0,38⟩ hu
          (mul (mul (raise 7 v0) (mul (raise 17 v1) (raise 5 v3))) (mul (raise 4 v4) (mul (raise 5 v7) (raise 7 t9)))) (by decide) rfl
    · rcases c4 with t10|t10|t10|t10|t10|t10|t10|t10
      · rcases c3 with t11|t11
        · exact finish 4 ⟨0,0,0,0,0,0,0,0⟩ hu
              (mul (mul (raise 18 v0) (mul (raise 27 v1) v4)) (mul (raise 23 t8) (mul (raise 4 t9) (raise 12 t11)))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,0,0,0⟩ hu
              (mul (mul (raise 18 v0) (mul (raise 27 v1) (raise 4 v3))) (mul (mul v4 (raise 15 t8)) (mul (raise 12 t10) (raise 16 t11)))) (by decide) rfl
      · exact finish 81 ⟨0,0,292,0,0,0,0,0⟩ hu
            (mul (mul (raise 859 v1) (raise 23 v5)) (mul (raise 525 t8) (mul (raise 42 t9) (raise 781 t10)))) (by decide) rfl
      · rcases c0 with t11|t11|t11|t11|t11|t11|t11|t11|t11
        · exact finish 4 ⟨0,0,0,0,0,0,0,74⟩ hu
              (mul (mul (raise 38 v0) (mul (raise 37 v1) (raise 12 v3))) (mul (raise 4 t9) (mul (raise 3 t10) (raise 9 t11)))) (by decide) rfl
        · exact finish 13 ⟨0,0,0,0,0,0,0,119⟩ hu
              (mul (mul (raise 20 v0) (mul (raise 73 v1) (raise 3 v3))) (mul (raise 31 t9) (mul (raise 12 t10) (raise 9 t11)))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,11⟩ hu
              (mul (mul v0 (raise 5 v1)) (mul (raise 2 t9) (mul t10 t11))) (by decide) rfl
        · exact finish 8 ⟨0,0,0,0,0,0,0,76⟩ hu
              (mul (mul (raise 31 v0) (mul (raise 56 v1) (raise 6 v3))) (mul (raise 17 t9) (mul (raise 6 t10) (raise 9 t11)))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,0,0,56⟩ hu
              (mul (mul (raise 20 v0) (mul (raise 28 v1) (raise 3 v3))) (mul (raise 4 t9) (mul (raise 3 t10) (raise 9 t11)))) (by decide) rfl
        · exact finish 13 ⟨0,0,0,0,0,0,0,101⟩ hu
              (mul (mul (raise 2 v0) (mul (raise 64 v1) (raise 3 v3))) (mul (raise 31 t9) (mul (raise 12 t10) (raise 9 t11)))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,9⟩ hu
              (mul (mul v0 (raise 4 v1)) (mul (raise 2 t9) (mul t10 t11))) (by decide) rfl
        · exact finish 8 ⟨0,0,0,0,0,0,0,58⟩ hu
              (mul (mul (raise 13 v0) (mul (raise 47 v1) (raise 6 v3))) (mul (raise 17 t9) (mul (raise 6 t10) (raise 9 t11)))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,0,0,38⟩ hu
              (mul (mul (raise 20 v0) (mul (raise 19 v1) (raise 3 v3))) (mul (raise 4 t9) (mul (raise 3 t10) (raise 9 t11)))) (by decide) rfl
      · rcases c0 with t11|t11|t11|t11|t11|t11|t11|t11|t11
        · exact finish 1 ⟨0,0,0,0,0,0,0,22⟩ hu
              (mul (mul (raise 9 v0) (raise 9 v1)) (mul (raise 3 v3) (mul t10 (raise 2 t11)))) (by decide) rfl
        · exact finish 5 ⟨0,0,0,0,0,0,0,73⟩ hu
              (mul (mul (raise 10 v0) (mul (raise 29 v1) (raise 3 v3))) (mul (raise 5 t9) (mul (raise 6 t10) (raise 3 t11)))) (by decide) rfl
        · exact finish 7 ⟨0,0,0,0,0,0,0,116⟩ hu
              (mul (mul (raise 11 v0) (mul (raise 37 v1) (raise 3 v3))) (mul (raise 4 t9) (mul (raise 9 t10) (raise 6 t11)))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,14⟩ hu
              (mul (mul (raise 4 v0) (mul (raise 7 v1) v3)) (mul t9 (mul t10 t11))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
              (mul (mul (raise 5 v0) (raise 7 v1)) (mul v3 (mul t10 (raise 2 t11)))) (by decide) rfl
        · exact finish 5 ⟨0,0,0,0,0,0,0,67⟩ hu
              (mul (mul (raise 4 v0) (mul (raise 26 v1) (raise 3 v3))) (mul (raise 5 t9) (mul (raise 6 t10) (raise 3 t11)))) (by decide) rfl
        · exact finish 7 ⟨0,0,0,0,0,0,0,104⟩ hu
              (mul (mul (raise 11 v0) (mul (raise 31 v1) (raise 3 v3))) (mul (raise 4 t9) (mul (raise 9 t10) (raise 6 t11)))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,12⟩ hu
              (mul (mul (raise 2 v0) (mul (raise 6 v1) v3)) (mul t9 (mul t10 t11))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,14⟩ hu
              (mul (mul (raise 5 v0) (raise 5 v1)) (mul v3 (mul t10 (raise 2 t11)))) (by decide) rfl
      · rcases c0 with t11|t11|t11|t11|t11|t11|t11|t11|t11
        · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
              (mul (mul (raise 7 v0) (mul (raise 8 v1) (raise 2 v3))) (mul t9 (mul t10 t11))) (by decide) rfl
        · exact finish 11 ⟨0,0,0,0,0,0,0,157⟩ hu
              (mul (mul (raise 40 v0) (mul (raise 71 v1) (raise 9 v3))) (mul (raise 17 t9) (mul (raise 12 t10) (raise 3 t11)))) (by decide) rfl
        · exact finish 8 ⟨0,0,0,0,0,0,0,121⟩ hu
              (mul (mul (raise 28 v0) (mul (raise 50 v1) (raise 6 v3))) (mul (raise 11 t9) (mul (raise 9 t10) (raise 3 t11)))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,0,0,0,28⟩ hu
              (mul (mul (raise 9 v0) (mul (raise 14 v1) (raise 2 v3))) (mul (raise 3 t9) (mul (raise 2 t10) t11))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,16⟩ hu
              (mul (mul (raise 5 v0) (mul (raise 7 v1) v3)) (mul t9 (mul t10 t11))) (by decide) rfl
        · exact finish 11 ⟨0,0,0,0,0,0,0,151⟩ hu
              (mul (mul (raise 34 v0) (mul (raise 68 v1) (raise 9 v3))) (mul (raise 17 t9) (mul (raise 12 t10) (raise 3 t11)))) (by decide) rfl
        · exact finish 8 ⟨0,0,0,0,0,0,0,115⟩ hu
              (mul (mul (raise 28 v0) (mul (raise 47 v1) (raise 6 v3))) (mul (raise 11 t9) (mul (raise 9 t10) (raise 3 t11)))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,0,0,0,26⟩ hu
              (mul (mul (raise 7 v0) (mul (raise 13 v1) (raise 2 v3))) (mul (raise 3 t9) (mul (raise 2 t10) t11))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,14⟩ hu
              (mul (mul (raise 5 v0) (mul (raise 6 v1) v3)) (mul t9 (mul t10 t11))) (by decide) rfl
      · rcases c3 with t11|t11
        · exact finish 4 ⟨0,0,0,0,0,0,0,0⟩ hu
              (mul (mul (raise 18 v0) (mul (raise 27 v1) v4)) (mul (raise 23 t8) (mul (raise 4 t9) (raise 12 t11)))) (by decide) rfl
        · rcases c0 with t12|t12|t12|t12|t12|t12|t12|t12|t12
          · exact finish 2 ⟨0,0,0,0,0,0,0,25⟩ hu
                (mul (mul (raise 4 v0) (mul (raise 11 v1) (raise 6 v4))) (mul (raise 5 t9) (mul (raise 3 t10) (raise 3 t12)))) (by decide) rfl
          · exact finish 13 ⟨0,0,0,0,0,2,2,54⟩ hu
                (mul (mul (raise 65 v1) (raise 22 t9)) (mul (raise 10 t10) (mul (raise 23 t11) (raise 13 t12)))) (by decide) rfl
          · exact finish 52 ⟨0,0,0,0,0,3,3,406⟩ hu
                (mul (mul (raise 234 v1) (raise 46 t9)) (mul (raise 41 t10) (mul (raise 106 t11) (raise 65 t12)))) (by decide) rfl
          · exact finish 2 ⟨0,6,0,0,0,0,0,4⟩ hu
                (mul (mul v0 (raise 14 v1)) (mul (raise 5 t9) (raise 9 t12))) (by decide) rfl
          · exact finish 4 ⟨0,0,0,0,0,0,0,88⟩ hu
                (mul (mul (raise 18 v1) (mul (raise 10 v4) (raise 4 t9))) (mul t10 (mul t11 (raise 11 t12)))) (by decide) rfl
          · exact finish 91 ⟨0,0,0,0,0,4,4,108⟩ hu
                (mul (mul (raise 442 v1) (raise 148 t9)) (mul (raise 98 t10) (mul (raise 163 t11) (raise 65 t12)))) (by decide) rfl
          · exact finish 52 ⟨0,0,0,0,0,3,3,276⟩ hu
                (mul (mul (raise 169 v1) (raise 46 t9)) (mul (raise 41 t10) (mul (raise 106 t11) (raise 65 t12)))) (by decide) rfl
          · exact finish 2 ⟨1,0,0,0,0,0,0,0⟩ hu
                (mul (mul (raise 10 v1) (mul v4 (raise 4 t9))) (mul (raise 2 t10) (mul (raise 2 t11) (raise 3 t12)))) (by decide) rfl
          · exact finish 4 ⟨0,0,0,0,0,0,0,66⟩ hu
                (mul (mul (raise 7 v1) (mul (raise 10 v4) (raise 4 t9))) (mul t10 (mul t11 (raise 11 t12)))) (by decide) rfl
      · rcases c3 with t11|t11
        · exact finish 4 ⟨0,0,0,0,0,0,0,0⟩ hu
              (mul (mul (raise 18 v0) (mul (raise 27 v1) v4)) (mul (raise 23 t8) (mul (raise 4 t9) (raise 12 t11)))) (by decide) rfl
        · rcases c0 with t12|t12|t12|t12|t12|t12|t12|t12|t12
          · exact finish 1 ⟨0,0,0,0,0,0,0,15⟩ hu
                (mul (mul v0 (mul (raise 5 v1) (raise 3 v4))) (mul (raise 2 t10) (mul t11 t12))) (by decide) rfl
          · exact finish 9 ⟨0,0,0,0,0,2,2,33⟩ hu
                (mul (mul (raise 5 v0) (raise 47 v1)) (mul (raise 13 t10) (mul (raise 21 t11) (raise 8 t12)))) (by decide) rfl
          · exact finish 34 ⟨0,0,0,0,0,0,0,72⟩ hu
                (mul (mul (raise 196 v1) (mul (raise 2 v5) (raise 7 t8))) (mul (raise 56 t10) (mul (raise 77 t11) (raise 21 t12)))) (by decide) rfl
          · exact finish 3 ⟨3,0,1,0,0,0,0,0⟩ hu
                (mul (mul (raise 14 v0) (raise 22 v1)) (mul (raise 5 t10) (mul (raise 5 t11) (raise 6 t12)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,17⟩ hu
                (mul (mul v0 (mul (raise 5 v1) (raise 2 v4))) (mul t10 (mul t11 (raise 2 t12)))) (by decide) rfl
          · exact finish 5 ⟨0,0,0,0,0,0,0,36⟩ hu
                (mul (mul (raise 24 v1) (mul (raise 2 v3) (raise 2 v4))) (mul (raise 6 t10) (mul (raise 11 t11) (raise 3 t12)))) (by decide) rfl
          · exact finish 34 ⟨0,0,0,0,0,0,0,30⟩ hu
                (mul (mul (raise 175 v1) (mul (raise 2 v5) (raise 7 t8))) (mul (raise 56 t10) (mul (raise 77 t11) (raise 21 t12)))) (by decide) rfl
          · exact finish 24 ⟨21,0,0,0,0,0,0,0⟩ hu
                (mul (mul (raise 8 v0) (mul (raise 120 v1) (raise 11 v4))) (mul (raise 40 t10) (mul (raise 40 t11) (raise 37 t12)))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,0,1,1,20⟩ hu
                (mul (raise 4 v0) (mul (raise 3 v4) (raise 11 t12))) (by decide) rfl
      · exact finish 4 ⟨0,0,0,0,0,0,0,0⟩ hu
            (mul (mul (raise 18 v0) (mul (raise 27 v1) (raise 12 v2))) (mul (mul v4 (raise 11 t8)) (mul (raise 4 t9) (raise 12 t10)))) (by decide) rfl
  · exact finish 2 ⟨0,0,0,0,0,0,0,58⟩ hu
        (mul (mul (raise 9 v1) v3) (mul (raise 5 v4) (mul v7 (raise 7 t8)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_at_tier1 {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v0 : a ≤ b)
    (v1 : b*X ≤ a^2*2)
    (v2 : R ≤ b^2*2)
    (v3 : H ≤ D)
    (v4 : X*R*2^2 ≤ D*E)
    (v5 : a^43*b^8 ≤ H^20*E^20)
    (v7 : R^2*H^2*E ≤ b^6*D*2^9)
    (c0 : R ≤ X ∨
      a*b*X^2 ≤ D*E*2^3 ∨
      X^2*H ≤ b*D*2^3 ∨
      a*b*R ≤ D*E*2^3 ∨
      R*H ≤ b*D*2^3 ∨
      a*X^3 ≤ D*E*2^6 ∨
      X^3*H ≤ a^2*D*2^6 ∨
      a*X*R ≤ D*E*2^6 ∨
      X*R*H ≤ a^2*D*2^6)
    (c1 : b*R ≤ D*E*2 ∨
      R*H ≤ b*D*2^2)
    (c2 : b^2*R ≤ D*E*2^4 ∨
      R*H^2*E ≤ b^4*D*2^7)
    (c3 : H*E ≤ b^2*2^7 ∨
      R^3*H ≤ b^2*D^2*E*2^6)
    (c4 : D^2*E^2 ≤ R^3*2^2 ∨
      H*E ≤ b^2*2^2 ∨
      b^3*R^5 ≤ D^4*E^4*2^7 ∨
      R^5*H^2 ≤ b^2*D^4*E^2*2^9 ∨
      b*R^5*H ≤ D^4*E^3*2^7 ∨
      b^3 ≤ D*E*2^7 ∨
      H^2*E ≤ b^2*D*2^10 ∨
      b*H ≤ D*2^7) :
    H^5*X^7*R^7 ≤ 2^40*a^9*b^2*E^2*D^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_at_tier1_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v0 v1 v2 v3 v4 v5 v7 c0 c1 c2 c3 c4
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 4000000 in
private lemma tail_at_tier2_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp u ⟨0,1,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v2 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v6 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (c0 : cmp u ⟨0,1,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,1⟩ ∨
      cmp u ⟨0,0,0,2,0,1,0,0⟩ ⟨0,3,0,0,1,0,0,3⟩)
    (c2 : cmp u ⟨0,2,0,3,0,0,0,0⟩ ⟨0,0,0,0,2,0,2,4⟩ ∨
      cmp u ⟨0,0,0,3,0,2,0,0⟩ ⟨0,4,0,0,2,0,0,8⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨9,2,0,0,7,0,2,40⟩ := by
  rcases c0 with t8|t8
  · exact finish 1 ⟨0,0,0,0,0,0,0,28⟩ hu
        (mul (mul (raise 5 v0) (raise 7 v1)) (mul (raise 3 v2) (mul (raise 5 v3) (raise 2 t8)))) (by decide) rfl
  · rcases c2 with t9|t9
    · exact finish 1 ⟨0,0,0,0,0,0,0,23⟩ hu
          (mul (mul (raise 5 v0) (raise 7 v1)) (mul (raise 3 v3) (mul (raise 2 t8) t9))) (by decide) rfl
    · exact finish 1 ⟨0,0,0,0,0,0,0,25⟩ hu
          (mul (mul (raise 5 v0) (raise 7 v1)) (mul (raise 3 v3) (mul (raise 2 v6) t9))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_at_tier2 {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v0 : a ≤ b)
    (v1 : b*X ≤ a^2*2)
    (v2 : R ≤ b^2*2)
    (v3 : H ≤ D)
    (v6 : R^2 ≤ D*E)
    (c0 : b*R^2 ≤ D*E*2 ∨
      R^2*H ≤ b^3*D*2^3)
    (c2 : b^2*R^3 ≤ D^2*E^2*2^4 ∨
      R^3*H^2 ≤ b^4*D^2*2^8) :
    H^5*X^7*R^7 ≤ 2^40*a^9*b^2*E^2*D^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_at_tier2_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v0 v1 v2 v3 v6 c0 c2
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 4000000 in
private lemma tail_at_tier3_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp u ⟨0,1,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v2 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v4 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (v6 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,0⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨9,2,0,0,7,0,2,40⟩ := by
  exact finish 3 ⟨0,0,0,0,0,0,0,98⟩ hu
      (mul (mul (raise 11 v0) (mul (raise 19 v1) (raise 7 v2))) (mul (raise 15 v3) (mul (raise 2 v4) (raise 4 v6)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_at_tier3 {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v0 : a ≤ b)
    (v1 : b*X ≤ a^2*2)
    (v2 : R ≤ b^2*2)
    (v3 : H ≤ D)
    (v4 : X*R*2^2 ≤ D*E)
    (v6 : R^3 ≤ D*E) :
    H^5*X^7*R^7 ≤ 2^40*a^9*b^2*E^2*D^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_at_tier3_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v0 v1 v2 v3 v4 v6
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

end PairBudget


set_option maxHeartbeats 1500000 in
lemma tail_at_a {a b q α β i L H D E T : ℕ}
    (pq : q.Prime) (hq : 7 ≤ q) (ha : 11 ≤ a) (hb : 13 ≤ b) (hab : a < b)
    (hA : b*q^α ∣ row a) (hB : q^β ∣ row b)
    (hi : q^i+L=D*E) (hi2 : D*E ≤ 2*q^i) (ht : a*b*T=D*E)
    (hl : 0 < L) (hn : ¬ L ∣ q^i) (hh : 0 < H) (hd : H*L ≤ D)
    (hhd : H ≤ D) (hβ : β ≤ i) (hxr : q^α*q^β*2^2 ≤ D*E)
    (hfloor : a^43*b^8 ≤ H^20*E^20) :
    H^5*(q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*E^2*D^7 := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hx : 0 < q^α := pow_pos pq.pos _
  have hr : 0 < q^β := pow_pos pq.pos _
  have hd0 := hh.trans_le hhd
  have he : 0 < E := by
    by_contra! h
    rw [show E=0 by omega,mul_zero] at hi
    omega
  have hv1 : b*q^α ≤ a^2*2 := by
    have hz := Nat.le_of_dvd (show 0 < row a by unfold row;positivity) hA
    linarith only [hz,row_bound (by omega : 3 ≤ a)]
  have hv2 : q^β ≤ b^2*2 := by
    have hz := Nat.le_of_dvd (show 0 < row b by unfold row;positivity) hB
    linarith only [hz,row_bound (by omega : 3 ≤ b)]
  have hdiv : b ∣ q^i+L := by
    rw [hi,← ht]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hcases := SourceTiers.ranges (β:=β) (i:=i) (H:=H) (V:=D) (E:=E)
    (by omega : 7 ≤ b) pq.pos rfl rfl hβ hB hl (by rw [mul_comm];exact hd)
    hd0 hdiv (by omega) hi2
  rcases hcases with h1|h2|h3
  · obtain ⟨_,u,v,w,y,f⟩ := h1
    have hc0 := tail_at_mix pq hq ha hab hA hB hi ht hl hn hd hβ
    refine PairBudget.tail_at_tier1 ha0 hb0 hx hr hd0 hh he hab.le hv1 hv2 hhd hxr
      hfloor ?_ hc0 ?_ ?_ ?_ ?_
    · linarith only [u]
    · exact v.imp_right (fun h => by linarith only [h])
    · exact w.imp_right (fun h => by linarith only [h])
    · exact y.imp_right (fun h => by linarith only [h])
    · simpa only [SourceTiers.Sharp,mul_comm,mul_left_comm,mul_assoc] using f
  · obtain ⟨u,_,v,_⟩ := h2
    have hbi : β*2 ≤ i := by
      apply SourceTiers.compare hq
      rw [pow_mul]
      exact u.trans hi2
    let K := q^(i-β*2)
    have hk : K*(q^β)^2=q^i := by
      unfold K
      rw [← pow_mul,← pow_add,Nat.sub_add_cancel hbi]
    obtain ⟨M,hm⟩ := hB
    have hshift : b ∣ K+L*M^2 := SourceTiers.shift (K:=K) hm (by rwa [hk])
    have hn2 := SourceTiers.second_norm hb (show 0 < K from pow_pos pq.pos _) hm hshift hd
      (show K*(q^β)^2+L=D*E by rwa [hk])
    exact PairBudget.tail_at_tier2 ha0 hb0 hx hr hd0 hh he hab.le hv1 hv2 hhd u
      (v.imp_right (fun h => by linarith only [h])) hn2
  · exact PairBudget.tail_at_tier3 ha0 hb0 hx hr hd0 hh he hab.le hv1 hv2 hhd hxr h3

lemma Data.return_product (d : Data a b c q e s) {p v H E : ℕ}
    (pp : p.Prime) (hp : p < c) (hpH : p.Coprime H)
    (hS : sig (q^e)=c*v) (hE : c+1=H*E)
    (hd : p ∣ sig (q^e)*((c+1)/2)) : p ∣ (q-1)*v*E := by
  rcases pp.dvd_mul.mp hd with h|h
  · rw [hS] at h
    have hv := ((Nat.coprime_primes pp d.pc).mpr hp.ne).dvd_of_dvd_mul_left h
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv _) _
  have hH : (c+1)/2 ∣ H*E := by
    rw [← hE]
    exact Nat.div_dvd_of_dvd (by obtain ⟨i,hi⟩ := d.oc;exact ⟨i+1,by omega⟩)
  exact dvd_mul_of_dvd_right (hpH.dvd_of_dvd_mul_left (h.trans hH)) _

lemma Data.at_sources (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) (ht : a ∣ sig s) (hbA : b ∣ row a) :
    a ∣ sig (q^e)*((c+1)/2) ∧ b ∣ sig (q^e)*((c+1)/2) := by
  have haB := d.reciprocal bad hc hbA
  constructor
  · by_contra h
    apply bad
    apply d.a2_from_tail hc
    apply ((d.pa.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_left
    rw [mul_right_comm];exact d.a_input haB
  by_contra h
  have hbt : ¬ b ∣ sig s := fun z => bad (d.both_tail hc ht z)
  have hb' : b^2 ∣ sig s*row a := by
    apply ((d.pb.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_left
    rw [show sig (q^e)*((c+1)/2)*(sig s*row a) =
        sig (q^e)*sig s*row a*((c+1)/2) by ring]
    exact d.bsq
  have hd := ((d.pb.coprime_iff_not_dvd.mpr hbt).pow_left 2).dvd_of_dvd_mul_left hb'
  have hle := Nat.le_of_dvd (show 0 < row a by unfold row;omega) hd
  have hpow := Nat.pow_le_pow_left (show a+1 ≤ b from d.ab) 2
  unfold row at hle
  linarith only [hle,hpow,d.pa.pos]

lemma tail_l_not_dvd {q i γ L D E : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (hi : 0 < i) (hd : 3 ∣ D) (hq3 : 3 ∣ q-1)
    (hl : D=1+q^γ*L) (hu : q^i+L=D*E) (hn : ¬ q ∣ E) : ¬ L ∣ q^i := by
  have hL : ¬ q ∣ L := by
    intro h
    have h' : q ∣ D*E := by rw [← hu];exact dvd_add (dvd_pow_self _ hi.ne') h
    have h'' := (pq.dvd_mul.mp h').resolve_right hn
    rw [hl] at h''
    exact pq.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_right h _)).mp h'')
  have hcp := (pq.coprime_iff_not_dvd.mpr hL).symm.pow_right i
  intro h
  have h1 : L=1 := Nat.eq_one_of_dvd_one
    (hcp.dvd_of_dvd_mul_left (by rw [mul_one];exact h))
  have h3 : q ≡ 1 [MOD 3] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mpr hq3).symm
  have h4 : q^γ % 3 = 1 := by
    simpa only [one_pow,Nat.ModEq,show 1 % 3 = 1 by decide] using h3.pow γ
  rw [h1,mul_one] at hl
  omega

namespace ScBounds

private lemma first_norm {b K H t U g G : ℕ}
    (hB : row b=K*H) (hU : U*H=b+2+t) (hg : t^2+3*t+3=H*g)
    (hgk : G ∣ K) (hgh : G ∣ H) (hh : 0 < H) :
    G ∣ g^2+3*U^2 := by
  have he : g+U^2*H=K+(2*t+3)*U := by
    apply Nat.eq_of_mul_eq_mul_right hh
    unfold row at hB
    linarith only [hB,hg,congrArg (fun x => x^2) hU,
      congrArg (fun x => (2*t+3)*x) hU]
  have hi : g^2+3*U^2+H*(U^2*(g+(2*t+3)*U)) =
      K*(g+(2*t+3)*U)+H*(4*U^2*g) := by
    linarith only [congrArg (fun x => x*(g+(2*t+3)*U)) he,
      congrArg (fun x => 4*U^2*x) hg]
  apply (Nat.dvd_add_left (dvd_mul_of_dvd_left hgh (U^2*(g+(2*t+3)*U)))).mp
  rw [hi]
  exact dvd_add (dvd_mul_of_dvd_left hgk _) (dvd_mul_of_dvd_left hgh _)

set_option maxHeartbeats 1200000 in
lemma first_aux {b K H F L M : ℕ} (hb : 13 ≤ b) (hk : 0 < K)
    (hB : row b=K*H) (hf : H=F*M) (hcmp : F ∣ K ∨ K ∣ F)
    (hd : b^2 ∣ K*(b+1)+L*M) (hm : L*M ≤ 2*b*K) :
    b ≤ 4*K ∧ K*b^2 ≤ 12*L^2*M^2 ∧ b^10 ≤ 2283120*L^6*M^7 := by
  have hb0 : 0 < b := by omega
  have hh : 0 < H := Nat.pos_of_ne_zero (fun h => by
    rw [h,mul_zero] at hB
    unfold row at hB
    omega)
  have hu : 8*(K*H) ≤ 9*b^2 := by
    rw [← hB]
    unfold row
    nlinarith
  obtain ⟨U,hU⟩ := hd
  have hu0 : 0 < U := Nat.pos_of_ne_zero (fun hu => by
    rw [hu,mul_zero] at hU
    have : 0 < K*(b+1)+L*M := by positivity
    omega)
  have hu1 : U*b ≤ 4*K := by
    apply Nat.le_of_mul_le_mul_right _ hb0
    linarith only [hU,hm,Nat.le_mul_of_pos_right K hb0]
  have hk1 : b ≤ 4*K := (Nat.le_mul_of_pos_left b hu0).trans hu1
  have hh1 : H ≤ 5*b := by
    apply Nat.le_of_mul_le_mul_left _ hb0
    linarith only [hu,Nat.mul_le_mul_right H hk1,Nat.zero_le (b^2)]
  have he : b^2*(b+2)+(2*b+1+H*(L*M))=b^2*(U*H) := by
    unfold row at hB
    linarith only [congrArg (fun x => x*(b+1)) hB,congrArg (fun x => x*H) hU]
  have hle : b+2 ≤ U*H := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b^2 by positivity)
    linarith only [he,Nat.zero_le (2*b+1+H*(L*M))]
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hle
  rw [ht] at he
  have ht' : 2*b+1+H*(L*M)=b^2*t := by linarith only [he]
  have ht1 : 1 ≤ t := by
    by_contra! hn
    rw [show t=0 by omega,mul_zero] at ht'
    omega
  have ht2 : 5*(b^2*t) ≤ 6*H*(L*M) := by
    linarith only [ht',show 6*(2*b+1) ≤ b^2 by nlinarith,
      Nat.le_mul_of_pos_right (b^2) ht1]
  have hg : H ∣ t^2+3*t+3 := by
    have hi : row b + U*H*(2*t+3) = t^2+3*t+3+(U*H)^2 := by
      rw [ht]
      unfold row
      ring
    have hd : H ∣ row b + U*H*(2*t+3) := dvd_add ⟨K,hB.trans (mul_comm _ _)⟩
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    rw [hi] at hd
    exact (Nat.dvd_add_left ((dvd_mul_left H U).trans (dvd_pow_self (U*H)
      (by decide : 2 ≠ 0)))).mp hd
  obtain ⟨g,hg⟩ := hg
  have hg0 : 1 ≤ g := by
    by_contra! hn
    rw [show g=0 by omega,mul_zero] at hg
    omega
  have hg1 : H*g ≤ 7*t^2 := by nlinarith
  have hg2 : 25*(g*b^4) ≤ 252*H*L^2*M^2 := by
    apply Nat.le_of_mul_le_mul_left _ hh
    linarith only [Nat.mul_le_mul_right (25*b^4) hg1,Nat.pow_le_pow_left ht2 2]
  have hk2 : K*b^2 ≤ 12*L^2*M^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < b^2 by positivity)
    linarith only [Nat.mul_le_mul_left K hg2,
      Nat.le_mul_of_pos_left (K*b^4) hg0,Nat.mul_le_mul_right (L^2*M^2) hu,
      Nat.zero_le (b^2*L^2*M^2)]
  have hg3 : g*b^3 ≤ 51*L^2*M^2 := by
    apply Nat.le_of_mul_le_mul_right _ hb0
    linarith only [hg2,Nat.mul_le_mul_right (L^2*M^2) hh1,Nat.zero_le (b*L^2*M^2)]
  have hu3 : U*b^3 ≤ 48*L^2*M^2 := by
    linarith only [Nat.mul_le_mul_right (b^2) hu1,hk2]
  have hf1 : F ≤ 20*(g^2+3*U^2) := by
    have hp : 0 < g^2+3*U^2 := by positivity
    have hf' : F ∣ H := ⟨M,hf⟩
    rcases hcmp with h|h
    · have := Nat.le_of_dvd hp (first_norm hB ht hg h hf' hh)
      omega
    have := Nat.le_of_dvd hp (first_norm hB ht hg (dvd_refl _) (h.trans hf') hh)
    have := Nat.le_of_dvd hh hf'
    omega
  have hf2 : F*b^6 ≤ 190260*L^4*M^4 := by
    linarith only [Nat.mul_le_mul_right (b^6) hf1,
      Nat.pow_le_pow_left hu3 2,Nat.pow_le_pow_left hg3 2]
  have hprod : b^2 ≤ K*F*M := by rw [mul_assoc,← hf,← hB]; unfold row; omega
  refine ⟨hk1,hk2,?_⟩
  linarith only [Nat.mul_le_mul_right (b^8) hprod,
    Nat.mul_le_mul_right M (Nat.mul_le_mul hk2 hf2)]

set_option maxHeartbeats 1200000 in
lemma first {b q β i V H E L : ℕ} (hb : 13 ≤ b) (hq : 0 < q)
    (hlo : β ≤ i) (hhi : i ≤ 2*β) (hB : q^β ∣ row b)
    (hd : b^2 ∣ q^i+L) (hi : q^i+L=V*E) (hi2 : V*E ≤ 2*q^i)
    (hv : H*L ≤ V) (hlv : L ≤ V) (hbe : b ≤ E) (hv0 : 0 < V) :
    b*q^β ≤ V*E*2^2 ∧ (q^β)^7*H^6 ≤ b^4*V^6*2^23 ∧
    q^β*H^2*E ≤ b^2*V*2^5 := by
  have hb0 : 0 < b := by omega
  let K := q^(i-β)
  let F := q^(2*β-i)
  have hk : 0 < K := pow_pos hq _
  have hI : q^i=K*q^β := by
    unfold K
    rw [← pow_add,Nat.sub_add_cancel hlo]
  have hR : q^β=K*F := by
    unfold K F
    rw [← pow_add,show i-β+(2*β-i)=β by omega]
  have hcmp : F ∣ K ∨ K ∣ F := by
    unfold F K
    rcases le_total (2*β-i) (i-β) with h|h
    · exact .inl (pow_dvd_pow _ h)
    · exact .inr (pow_dvd_pow _ h)
  obtain ⟨M,hm⟩ := hB
  have hB' : row b=K*(F*M) := by rw [hm,hR,mul_assoc]
  have hdiv : b^2 ∣ K*(b+1)+L*M := by
    have ht := dvd_mul_of_dvd_left hd M
    rw [show (q^i+L)*M=b^2*K+(K*(b+1)+L*M) by
      rw [hI]
      unfold row at hm
      linarith only [congrArg (fun x => K*x) hm]] at ht
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp ht
  have hml : L*M ≤ 2*b*K := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b-1 by omega)
    have h1 : (b-1)*L ≤ K*q^β := by
      linarith only [hi,hI,Nat.mul_le_mul hlv hbe,
        congrArg (fun x => x*L) (Nat.sub_add_cancel (show 1 ≤ b by omega))]
    have h2 : row b ≤ (b-1)*(2*b) := by
      unfold row
      linarith only [congrArg (fun x => x*(2*b)) (Nat.sub_add_cancel (show 1 ≤ b by omega)),
        show b^2+b+1+2*b ≤ 2*b^2 by nlinarith]
    rw [hm] at h2
    linarith only [Nat.mul_le_mul_right M h1,Nat.mul_le_mul_left K h2]
  have hM : 8*(q^β*M) ≤ 9*b^2 := by rw [← hm];unfold row;nlinarith
  obtain ⟨hu,hw,hz⟩ := first_aux hb hk hB' rfl hcmp hdiv hml
  refine ⟨?_,?_,?_⟩
  · linarith only [hI,hi,Nat.mul_le_mul_right (q^β) hu,Nat.zero_le L]
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < b^10 by positivity)
    linarith only [Nat.mul_le_mul_right ((q^β)^7*H^6) hz,
      Nat.mul_le_mul (Nat.pow_le_pow_left hM 7) (Nat.pow_le_pow_left hv 6),
      Nat.zero_le (b^14*V^6)]
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < V*b^2 by positivity)
    linarith only [Nat.mul_le_mul_right (q^β*H^2*b^2) hi2,
      congrArg (fun x => x*(q^β*H^2*b^2)) hI,
      Nat.mul_le_mul_right ((q^β)^2*H^2) hw,
      Nat.mul_le_mul (Nat.pow_le_pow_left hM 2) (Nat.pow_le_pow_left hv 2),
      Nat.zero_le (b^4*V^2)]

lemma sq_shift {b R M L J j : ℕ} (hm : row b=R*M)
    (hd : b^2 ∣ J*R^j+L) : b^2 ∣ J*(j*b+1)+L*M^j := by
  obtain ⟨t,ht⟩ := hill_expand b j
  rw [hm,mul_pow] at ht
  have hz := dvd_mul_of_dvd_left hd (M^j)
  rw [show (J*R^j+L)*M^j=b^2*(J*t)+(J*(j*b+1)+L*M^j) by
    linarith only [congrArg (fun x => J*x) ht]] at hz
  exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp hz

lemma digit {b q β i V H E L j : ℕ} (hb : 13 ≤ b) (hq : 0 < q)
    (hj : j=2 ∨ j=3) (hlo : j*β ≤ i) (hB : q^β ∣ row b)
    (hd : b^2 ∣ q^i+L) (hi : q^i+L=V*E) (hv : H*L ≤ V) :
    b*(q^β)^j ≤ V*E*2^4 ∨ (q^β)^j*H ≤ b^(2*j-2)*V*2^(j+1) := by
  let K := q^(i-j*β)
  have hk : 0 < K := pow_pos hq _
  have hir : q^i=K*(q^β)^j := by
    unfold K
    rw [← pow_mul,← pow_add,mul_comm β j,Nat.sub_add_cancel hlo]
  rw [hir] at hd
  obtain ⟨M,hm⟩ := hB
  have hh := Nat.le_of_dvd (show 0 < K*(j*b+1)+L*M^j by positivity) (sq_shift hm hd)
  have hb0 : 0 < b := by omega
  by_cases hz : 2*L*M^j ≤ b^2
  · left
    have hb1 : b ≤ 16*K := by
      apply Nat.le_of_mul_le_mul_right _ hb0
      have : j*b+1 ≤ 8*b := by rcases hj with rfl|rfl <;> omega
      linarith only [hh,hz,Nat.mul_le_mul_left K this]
    linarith only [hi,hir,Nat.mul_le_mul_right ((q^β)^j) hb1,Nat.zero_le L]
  · right
    have hr : q^β*M ≤ 2*b^2 := hm.symm.le.trans (row_bound (by omega)).le
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b^2 by positivity)
    have h2 := Nat.mul_le_mul hv (Nat.pow_le_pow_left hr j)
    have h3 := Nat.mul_le_mul_right (H*(q^β)^j) (le_of_not_ge hz)
    rcases hj with rfl|rfl <;> norm_num <;>
      linarith only [h2,h3]

lemma third {b q β i V H L : ℕ} (hb : 13 ≤ b) (hq : 0 < q)
    (hlo : 3*β ≤ i) (hhi : i ≤ 4*β) (hB : q^β ∣ row b)
    (hd : b^2 ∣ q^i+L) (hv : H*L ≤ V) :
    (q^β)^3*H ≤ b^5*V*2^8 := by
  have hb0 : 0 < b := by omega
  let K := q^(i-3*β)
  let P := q^(4*β-i)
  have hk : 0 < K := pow_pos hq _
  have hI : q^i=K*(q^β)^3 := by
    unfold K
    rw [← pow_mul,← pow_add,mul_comm β 3,Nat.sub_add_cancel hlo]
  have hR : q^β=K*P := by
    unfold K P
    rw [← pow_add,show i-3*β+(4*β-i)=β by omega]
  have hP : (q^β)^4=P*q^i := by
    unfold P
    rw [← pow_mul,← pow_add,mul_comm β 4,Nat.sub_add_cancel hhi]
  obtain ⟨M,hm⟩ := hB
  have hr : q^β*M ≤ 2*b^2 := hm.symm.le.trans (row_bound (by omega)).le
  have hp : b^2 ∣ 1*(q^β)^4+P*L := by
    rw [one_mul,hP,← mul_add]
    exact dvd_mul_of_dvd_right hd P
  have hp' := Nat.le_of_dvd (show 0 < 1*(4*b+1)+P*L*M^4 by positivity) (sq_shift hm hp)
  have hk1 : b^2 ≤ 2*P*L*M^4 := by
    linarith only [hp',show 2*(4*b+1) ≤ b^2 by nlinarith]
  have hk2 : K ≤ 4*L*M^3 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < b^2 by positivity)
    rw [hR] at hr
    linarith only [Nat.mul_le_mul_left K hk1,Nat.mul_le_mul_right (L*M^3) hr]
  rw [hI] at hd
  have hz := (dvd_pow_self b (by decide : 2 ≠ 0)).trans (sq_shift hm hd)
  have hb1 : b ≤ K+L*M^3 := by
    rw [show K*(3*b+1)+L*M^3=b*(3*K)+(K+L*M^3) by ring] at hz
    exact Nat.le_of_dvd (by positivity) ((Nat.dvd_add_right (dvd_mul_right _ _)).mp hz)
  apply Nat.le_of_mul_le_mul_left _ hb0
  linarith only [Nat.mul_le_mul_right (H*(q^β)^3) (show b ≤ 5*L*M^3 by linarith only [hb1,hk2]),
    Nat.mul_le_mul hv (Nat.pow_le_pow_left hr 3),Nat.zero_le (V*b^6)]

private lemma norm_cross {a b X R w : ℕ} (ha : 11 ≤ a) (hab : a < b)
    (hx : 0 < X) (hr : 0 < R) (hw : w=b-a ∨ w=a+b+1) (hd : X ∣ w)
    (hA : X ∣ row a) (hB : R ∣ row b) (hXR : X ∣ R)
    (hX : X^3 ∣ X*R ∨ X*R ∣ X^3) :
    X^3 ≤ a^4*2^4 ∨ X^3 ≤ b^2*2^4 ∨ X*R ≤ a^4*2^4 ∨ X*R ≤ b^2*2^4 := by
  have h1 : (row a)^2+3*w^2+((row b)^2+w^4) =
      2*(row b*w^2+row a*w^2+row a*row b) := by
    rcases hw with hw|hw
    · have hb : b=a+w := by omega
      rw [hb]
      unfold row
      ring
    · rw [hw]
      unfold row
      ring
  let J := min (X^3) (X*R)
  obtain ⟨j1,j2⟩ : J ∣ X^3 ∧ J ∣ X*R := by
    unfold J
    rcases hX with h|h
    · rw [min_eq_left (Nat.le_of_dvd (by positivity) h)]
      exact ⟨dvd_refl _,h⟩
    · rw [min_eq_right (Nat.le_of_dvd (by positivity) h)]
      exact ⟨h,dvd_refl _⟩
  have hxr : X ∣ row b := hXR.trans hB
  have hw2 := pow_dvd_pow_of_dvd hd 2
  have hu : J ∣ w^4 := by
    exact j1.trans ((pow_dvd_pow_of_dvd hd 3).trans (pow_dvd_pow _ (by decide)))
  have hu' : J ∣ (row b)^2 := by rw [sq];exact j2.trans (mul_dvd_mul hxr hB)
  have hv : J ∣ (row a)^2+3*w^2 := by
    apply (Nat.dvd_add_left (dvd_add hu' hu)).mp
    rw [h1]
    apply dvd_mul_of_dvd_right
    apply dvd_add
    · apply dvd_add
      · exact j1.trans (by rw [show X^3=X*X^2 by ring];exact mul_dvd_mul hxr hw2)
      · exact j1.trans (by rw [show X^3=X*X^2 by ring];exact mul_dvd_mul hA hw2)
    · exact j2.trans (mul_dvd_mul hA hB)
  have hv' := Nat.le_of_dvd (show 0 < (row a)^2+3*w^2 by unfold row;positivity) hv
  have hw3 : w ≤ 2*b := by omega
  have hA' : row a ≤ 2*a^2 := (row_bound (by omega)).le
  have hs : J ≤ 4*a^4+12*b^2 := by
    linarith only [hv',Nat.pow_le_pow_left hw3 2,Nat.pow_le_pow_left hA' 2]
  unfold J at hs
  norm_num
  omega

lemma cross {a b q α β : ℕ} (pq : q.Prime) (hq : 7 ≤ q) (ha : 11 ≤ a)
    (hA : q^α ∣ row a) (hB : q^β ∣ row b) :
    (q^α)^3 ≤ a^4*2^4 ∨ (q^α)^3 ≤ b^2*2^4 ∨
    q^α*q^β ≤ a^4*2^4 ∨ q^α*q^β ≤ b^2*2^4 := by
  have hx : 0 < q^α := pow_pos pq.pos _
  have hr : 0 < q^β := pow_pos pq.pos _
  have h1 := (Nat.le_of_dvd (show 0 < row a by unfold row;omega) hA).trans
    (row_bound (by omega)).le
  by_cases h : q^β ≤ 2*a^2
  · refine .inr (.inr (.inl ?_))
    linarith only [Nat.mul_le_mul h1 h,Nat.zero_le (a^4)]
  have hab : a < b := by
    by_contra! hn
    have h2 : row b ≤ row a := by unfold row;linarith only [hn,Nat.pow_le_pow_left hn 2]
    exact h ((Nat.le_of_dvd (show 0 < row b by unfold row;omega) hB).trans
      (h2.trans (row_bound (by omega)).le))
  have hlt : α ≤ β := by
    by_contra! hn
    exact h ((Nat.pow_le_pow_right pq.pos hn.le).trans h1)
  have hr' : q^α ∣ q^β := pow_dvd_pow _ hlt
  have hp : (q^α)^3 ∣ q^α*q^β ∨ q^α*q^β ∣ (q^α)^3 := by
    simp only [← pow_mul,← pow_add]
    rcases le_total (α*3) (α+β) with h|h
    · exact .inl (pow_dvd_pow _ h)
    · exact .inr (pow_dvd_pow _ h)
  rcases pair_cross_roots pq hq hab hA (hr'.trans hB) with h|h
  · exact norm_cross ha hab hx hr (.inl rfl) h hA hB hr' hp
  · exact norm_cross ha hab hx hr (.inr rfl) h hA hB hr' hp

lemma geographic {a b D q α β γ : ℕ} (pq : q.Prime) (hq : 7 ≤ q) (ha : 11 ≤ a)
    (oa : Odd a) (ed : Even D) (hd : 6 ≤ D) (hA : q^α ∣ row a)
    (hD : q^(min γ β) ∣ row D) :
    (b*q^γ ≤ D*b*2^2 ∨ q^γ ≤ a*2^2 ∨ b*q^α ≤ D*b*2^2 ∨
      q^α ≤ a*2^2 ∨ b*q^β ≤ D*b*2^2 ∨ q^β ≤ a*2^2) ∧
    (b^2*q^γ ≤ (D*b)^2*2 ∨ b^2*q^β ≤ (D*b)^2*2) ∧
    ((q^α)^3 ≤ a^4*2^4 ∨ b^2*(q^α)^3 ≤ (D*b)^2*2^4 ∨
      q^α*q^γ ≤ a^4*2^4 ∨ b^2*q^α*q^γ ≤ (D*b)^2*2^4 ∨
      q^α*q^β ≤ a^4*2^4 ∨ b^2*q^α*q^β ≤ (D*b)^2*2^4) := by
  let n := min α (min γ β)
  have h1 : q^n ∣ row a := (pow_dvd_pow q (min_le_left _ _)).trans hA
  have h2 : q^n ∣ row D := (pow_dvd_pow q (min_le_right _ _)).trans hD
  have hn : q^n ≤ D+a+1 := by
    have hne : D ≠ a := fun h => Nat.not_even_iff_odd.mpr oa (h ▸ ed)
    rcases lt_or_gt_of_ne hne with h|h
    · exact common_row_sum h pq hq h2 h1
    · have := common_row_sum h pq hq h1 h2
      omega
  have h3 := (Nat.le_of_dvd (show 0 < row D by unfold row;omega) hD).trans
    (row_bound (by omega)).le
  refine ⟨?_,?_,?_⟩
  · have hm : q^n ≤ a*2^2 ∨ b*q^n ≤ D*b*2^2 := by
      rcases le_total D a with h|h
      · left;norm_num;omega
      · right;linarith only [Nat.mul_le_mul_left b (show q^n ≤ 4*D by omega)]
    rcases (show n=α ∨ n=γ ∨ n=β by unfold n;omega) with h|h|h <;> rw [h] at hm <;> tauto
  · have hh := Nat.mul_le_mul_left (b^2) h3
    rcases le_total γ β with h|h
    · rw [min_eq_left h] at hh
      left;linarith only [hh]
    · rw [min_eq_right h] at hh
      right;linarith only [hh]
  have hc := cross pq hq ha hA hD
  rcases hc with h|h|h|h
  · exact .inl h
  · exact .inr (.inl (by linarith only [Nat.mul_le_mul_left (b^2) h]))
  · rcases le_total γ β with ht|ht
    · rw [min_eq_left ht] at h
      exact .inr (.inr (.inl h))
    · rw [min_eq_right ht] at h
      exact .inr (.inr (.inr (.inr (.inl h))))
  · rcases le_total γ β with ht|ht
    · rw [min_eq_left ht] at h
      exact .inr (.inr (.inr (.inl (by linarith only [Nat.mul_le_mul_left (b^2) h]))))
    · rw [min_eq_right ht] at h
      exact .inr (.inr (.inr (.inr (.inr (by linarith only [Nat.mul_le_mul_left (b^2) h])))))

end ScBounds

namespace PairBudget

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma tail_at_sc1_coeff (hu : ∀ r, 0 < val u r)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v4 : cmp u ⟨43,8,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,20,20,0⟩)
    (v5 : cmp u ⟨0,1,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,0⟩)
    (v7 : cmp u ⟨0,1,0,1,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,2⟩)
    (v8 : cmp u ⟨0,0,0,7,0,6,0,0⟩ ⟨0,4,0,0,6,0,0,23⟩)
    (v9 : cmp u ⟨0,0,0,1,0,2,1,0⟩ ⟨0,2,0,0,1,0,0,5⟩)
    (c0 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    (c1 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,4⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,4⟩ ∨
      cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,4⟩ ∨
      cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,4⟩)
    (c3 : cmp u ⟨0,2,0,0,0,1,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩ ∨
      cmp u ⟨0,2,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩)
    (c5 : cmp u ⟨0,1,1,0,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,2,1,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩ ∨
      cmp u ⟨0,1,0,0,0,2,0,0⟩ ⟨1,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,2,0,0,0,2,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩ ∨
      cmp u ⟨0,1,0,2,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,2,0,2,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨9,2,0,0,7,0,2,40⟩ := by
  rcases c3 with t10|t10
  · rcases c0 with t11|t11
    · rcases c1 with t12|t12|t12|t12
      · exact finish 8 ⟨0,0,0,0,6,9,0,61⟩ hu
            (mul (mul (raise 16 v5) (raise 8 v8)) (mul t10 (mul (raise 2 t11) (raise 18 t12)))) (by decide) rfl
      · exact finish 6 ⟨0,0,0,0,0,0,0,65⟩ hu
            (mul (mul (raise 27 v1) (mul (raise 2 v5) (raise 12 v7))) (mul (mul (raise 4 v8) (raise 2 v9)) (mul (raise 2 t10) (raise 5 t12)))) (by decide) rfl
      · rcases c5 with t13|t13|t13|t13|t13|t13
        · exact finish 13 ⟨0,0,0,0,0,0,0,37⟩ hu
              (mul (mul (raise 2 v4) (mul (raise 28 v5) (raise 42 v9))) (mul (mul (raise 21 t10) (raise 35 t11)) (mul (raise 49 t12) (raise 7 t13)))) (by decide) rfl
        · exact finish 127 ⟨0,0,0,0,0,0,0,453⟩ hu
              (mul (mul (raise 19 v4) (mul (raise 273 v5) (raise 399 v9))) (mul (mul (raise 217 t10) (raise 371 t11)) (mul (raise 490 t12) (raise 28 t13)))) (by decide) rfl
        · exact finish 87 ⟨0,0,0,0,0,0,0,281⟩ hu
              (mul (mul (raise 15 v4) (mul (raise 133 v5) (raise 259 v9))) (mul (mul (raise 161 t10) (raise 259 t11)) (mul (raise 350 t12) (raise 28 t13)))) (by decide) rfl
        · exact finish 81 ⟨0,0,0,0,0,0,0,293⟩ hu
              (mul (mul (raise 13 v4) (mul (raise 147 v5) (raise 245 v9))) (mul (mul (raise 147 t10) (raise 245 t11)) (mul (raise 322 t12) (raise 14 t13)))) (by decide) rfl
        · exact finish 433 ⟨0,0,0,0,0,0,0,1815⟩ hu
              (mul (mul (raise 65 v4) (mul (raise 875 v5) (raise 1309 v9))) (mul (mul (raise 847 t10) (raise 1365 t11)) (mul (raise 1666 t12) (raise 28 t13)))) (by decide) rfl
        · exact finish 127 ⟨0,0,0,0,0,0,0,530⟩ hu
              (mul (mul (raise 19 v4) (mul (raise 259 v5) (raise 385 v9))) (mul (mul (raise 245 t10) (raise 399 t11)) (mul (raise 490 t12) (raise 7 t13)))) (by decide) rfl
      · rcases c5 with t13|t13|t13|t13|t13|t13
        · exact finish 4 ⟨0,0,0,0,0,0,0,28⟩ hu
              (mul (mul (raise 15 v1) (mul (raise 8 v5) (raise 3 v8))) (mul (raise 2 t10) (mul (raise 7 t12) (raise 6 t13)))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,0,0,34⟩ hu
              (mul (mul (raise 18 v1) (mul (raise 8 v5) (raise 3 v8))) (mul (raise 2 t10) (mul (raise 7 t12) (raise 3 t13)))) (by decide) rfl
        · exact finish 8 ⟨0,0,0,0,0,0,0,74⟩ hu
              (mul (mul (raise 33 v1) (mul (raise 4 v5) (raise 12 v7))) (mul (mul (raise 3 v8) (raise 10 t10)) (mul (raise 23 t12) (raise 6 t13)))) (by decide) rfl
        · exact finish 4 ⟨0,0,3,0,0,0,0,30⟩ hu
              (mul (mul (raise 18 v1) (raise 8 v7)) (mul v8 (mul (raise 13 t12) (raise 7 t13)))) (by decide) rfl
        · exact finish 28 ⟨12,0,0,0,0,0,0,274⟩ hu
              (mul (mul (raise 117 v1) (mul (raise 56 v5) (raise 15 v8))) (mul (raise 50 t10) (mul (raise 79 t12) (raise 6 t13)))) (by decide) rfl
        · exact finish 16 ⟨6,0,0,0,0,0,0,157⟩ hu
              (mul (mul (raise 69 v1) (mul (raise 32 v5) (raise 9 v8))) (mul (raise 26 t10) (mul (raise 43 t12) (raise 3 t13)))) (by decide) rfl
    · exact finish 129 ⟨0,0,0,0,0,0,0,1709⟩ hu
          (mul (mul (raise 903 v1) (mul (raise 15 v4) (raise 273 v5))) (mul (mul (raise 7 v8) (raise 315 v9)) (mul (raise 273 t10) (raise 539 t11)))) (by decide) rfl
  · rcases c1 with t11|t11|t11|t11
    · exact finish 20 ⟨0,0,0,0,0,0,0,177⟩ hu
          (mul (mul (raise 119 v1) (mul (raise 2 v4) (raise 28 v5))) (mul (mul (raise 14 v8) (raise 28 v9)) (mul (raise 14 t10) (raise 7 t11)))) (by decide) rfl
    · exact finish 290 ⟨0,0,0,0,0,0,0,2808⟩ hu
          (mul (mul (raise 1778 v1) (mul (raise 22 v4) (raise 434 v5))) (mul (mul (raise 217 v8) (raise 294 v9)) (mul (raise 217 t10) (raise 84 t11)))) (by decide) rfl
    · exact finish 26 ⟨0,0,0,0,0,0,0,186⟩ hu
          (mul (mul (raise 161 v1) (mul (raise 4 v4) (raise 56 v5))) (mul (mul (raise 7 v8) (raise 84 v9)) (mul (raise 28 t10) (raise 21 t11)))) (by decide) rfl
    · exact finish 22 ⟨0,0,0,0,0,0,0,204⟩ hu
          (mul (mul (raise 142 v1) (mul (raise 2 v4) (raise 46 v5))) (mul (mul (raise 11 v8) (raise 42 v9)) (mul (raise 23 t10) (raise 12 t11)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_at_sc1 {a b X R V H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < V) (hh : 0 < H) (he : 0 < E)
    (v1 : X ≤ a^2*2)
    (v4 : a^43*b^8 ≤ H^20*E^20)
    (v5 : b ≤ E)
    (v7 : b*R ≤ V*E*2^2)
    (v8 : R^7*H^6 ≤ b^4*V^6*2^23)
    (v9 : R*H^2*E ≤ b^2*V*2^5)
    (c0 : X ≤ b*2 ∨
      R ≤ b*2)
    (c1 : X^3 ≤ a^4*2^4 ∨
      X^3 ≤ b^2*2^4 ∨
      X*R ≤ a^4*2^4 ∨
      X*R ≤ b^2*2^4)
    (c3 : b^2*H ≤ V^2*2 ∨
      b^2*R ≤ V^2*2)
    (c5 : b*X ≤ a*V*2^3 ∨
      b^2*X ≤ V^2*2^3 ∨
      b*H^2 ≤ a*V*2^3 ∨
      b^2*H^2 ≤ V^2*2^3 ∨
      b*R^2 ≤ a*V*2^3 ∨
      b^2*R^2 ≤ V^2*2^3) :
    H^5*X^7*R^7 ≤ 2^40*a^9*b^2*E^2*V^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,V,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_at_sc1_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v1 v4 v5 v7 v8 v9 c0 c1 c3 c5
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 4000000 in
private lemma tail_at_sc2_coeff (hu : ∀ r, 0 < val u r)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (v4 : cmp u ⟨43,8,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,20,20,0⟩)
    (v6 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (v7 : cmp u ⟨0,0,0,13,0,6,0,0⟩ ⟨0,16,0,0,6,0,0,48⟩)
    (v8 : cmp u ⟨0,0,0,0,1,0,1,0⟩ ⟨0,0,0,3,0,0,0,1⟩)
    (c0 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    (c1 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,4⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,4⟩ ∨
      cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,4⟩ ∨
      cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,4⟩)
    (c2 : cmp u ⟨0,1,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,2⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨1,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,1,1,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,2⟩ ∨
      cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨1,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,1,0,1,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,2⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,0,0,0,0,0,0,2⟩)
    (c3 : cmp u ⟨0,2,0,0,0,1,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩ ∨
      cmp u ⟨0,2,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩)
    (c5 : cmp u ⟨0,1,1,0,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,2,1,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩ ∨
      cmp u ⟨0,1,0,0,0,2,0,0⟩ ⟨1,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,2,0,0,0,2,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩ ∨
      cmp u ⟨0,1,0,2,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,2,0,2,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩)
    (c6 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,4⟩ ∨
      cmp u ⟨0,2,3,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,4⟩ ∨
      cmp u ⟨0,0,1,0,0,1,0,0⟩ ⟨4,0,0,0,0,0,0,4⟩ ∨
      cmp u ⟨0,2,1,0,0,1,0,0⟩ ⟨0,0,0,0,2,0,0,4⟩ ∨
      cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,4⟩ ∨
      cmp u ⟨0,2,1,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,4⟩)
    (c7 : cmp u ⟨0,1,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,4⟩ ∨
      cmp u ⟨0,0,0,2,0,1,0,0⟩ ⟨0,2,0,0,1,0,0,3⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨9,2,0,0,7,0,2,40⟩ := by
  rcases c3 with t9|t9
  · rcases c0 with t10|t10
    · rcases c7 with t11|t11
      · rcases c1 with t12|t12|t12|t12
        · exact finish 90 ⟨0,0,0,0,0,0,0,875⟩ hu
              (mul (mul (raise 249 v1) (mul (raise 47 v3) (raise 28 v7))) (mul (mul (raise 141 t9) (raise 147 t10)) (mul (raise 133 t11) (raise 78 t12)))) (by decide) rfl
        · rcases c6 with t13|t13|t13|t13|t13|t13
          · exact finish 180 ⟨0,0,0,0,0,0,0,1750⟩ hu
                (mul (mul (raise 792 v1) (mul (raise 94 v3) (raise 56 v7))) (mul (mul (raise 282 t9) (raise 266 t11)) (mul (raise 147 t12) (raise 9 t13)))) (by decide) rfl
          · exact finish 198 ⟨0,0,0,0,0,0,0,1933⟩ hu
                (mul (mul (raise 891 v1) (mul (raise 106 v3) (raise 62 v7))) (mul (mul (raise 300 t9) (raise 290 t11)) (mul (raise 156 t12) (raise 9 t13)))) (by decide) rfl
          · exact finish 162 ⟨0,0,0,0,0,0,0,1558⟩ hu
                (mul (mul (raise 711 v1) (mul (raise 82 v3) (raise 50 v7))) (mul (mul (raise 255 t9) (raise 242 t11)) (mul (raise 138 t12) (raise 9 t13)))) (by decide) rfl
          · exact finish 180 ⟨0,0,0,0,0,0,0,1741⟩ hu
                (mul (mul (raise 810 v1) (mul (raise 94 v3) (raise 56 v7))) (mul (mul (raise 273 t9) (raise 266 t11)) (mul (raise 147 t12) (raise 9 t13)))) (by decide) rfl
          · exact finish 198 ⟨0,0,0,0,0,0,0,1931⟩ hu
                (mul (mul (raise 873 v1) (mul (raise 104 v3) (raise 61 v7))) (mul (mul (raise 312 t9) (raise 292 t11)) (mul (raise 168 t12) (raise 9 t13)))) (by decide) rfl
          · exact finish 216 ⟨0,0,0,0,0,0,0,2114⟩ hu
                (mul (mul (raise 972 v1) (mul (raise 116 v3) (raise 67 v7))) (mul (mul (raise 330 t9) (raise 316 t11)) (mul (raise 177 t12) (raise 9 t13)))) (by decide) rfl
        · exact finish 6 ⟨0,0,0,0,0,0,0,67⟩ hu
              (mul (mul v1 (mul (raise 4 v3) v7)) (mul (mul (raise 12 t9) (raise 28 t10)) (mul (raise 8 t11) (raise 13 t12)))) (by decide) rfl
        · exact finish 6 ⟨0,0,0,0,0,0,0,67⟩ hu
              (mul (mul (raise 27 v1) (mul (raise 4 v3) v7)) (mul (mul (raise 12 t9) (raise 2 t10)) (mul (raise 8 t11) (raise 13 t12)))) (by decide) rfl
      · rcases c1 with t12|t12|t12|t12
        · exact finish 2 ⟨0,0,0,0,0,0,0,48⟩ hu
              (mul (mul (raise 3 v1) (mul v3 (raise 3 v6))) (mul (mul (raise 3 t9) (raise 2 t10)) (mul (raise 4 t11) (raise 3 t12)))) (by decide) rfl
        · rcases c2 with t13|t13|t13|t13|t13|t13
          · exact finish 18 ⟨0,0,0,0,0,0,0,412⟩ hu
                (mul (mul (raise 81 v1) (mul (raise 5 v3) (raise 31 v6))) (mul (mul (raise 15 t9) (raise 32 t11)) (mul (raise 15 t12) (raise 28 t13)))) (by decide) rfl
          · exact finish 22 ⟨0,0,0,0,0,0,0,502⟩ hu
                (mul (mul (raise 85 v1) (mul (raise 3 v3) (raise 41 v6))) (mul (mul (raise 37 t9) (raise 36 t11)) (mul (raise 23 t12) (raise 28 t13)))) (by decide) rfl
          · rcases c6 with t14|t14|t14|t14|t14|t14
            · exact finish 6 ⟨0,0,0,0,0,0,0,140⟩ hu
                  (mul (mul (raise 25 v1) (mul (raise 5 v3) (raise 7 v6))) (mul (mul t9 (raise 14 t11)) (mul (raise 14 t13) t14))) (by decide) rfl
            · exact finish 6 ⟨0,0,0,0,0,0,0,142⟩ hu
                  (mul (mul (raise 27 v1) (mul (raise 5 v3) (raise 7 v6))) (mul (mul t9 (raise 14 t11)) (mul (raise 12 t13) t14))) (by decide) rfl
            · exact finish 6 ⟨0,0,0,0,0,0,0,137⟩ hu
                  (mul (mul (raise 25 v1) (mul (raise 5 v3) (raise 7 v6))) (mul (raise 14 t11) (mul (raise 16 t13) t14))) (by decide) rfl
            · exact finish 6 ⟨0,0,0,0,0,0,0,139⟩ hu
                  (mul (mul (raise 27 v1) (mul (raise 5 v3) (raise 7 v6))) (mul (raise 14 t11) (mul (raise 14 t13) t14))) (by decide) rfl
            · exact finish 9 ⟨1,0,0,0,0,0,0,207⟩ hu
                  (mul (mul (raise 38 v1) (mul (raise 8 v3) (raise 10 v6))) (mul (raise 21 t11) (mul (raise 24 t13) t14))) (by decide) rfl
            · exact finish 9 ⟨1,0,0,0,0,0,0,209⟩ hu
                  (mul (mul (raise 40 v1) (mul (raise 8 v3) (raise 10 v6))) (mul (raise 21 t11) (mul (raise 22 t13) t14))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,0,0,0,46⟩ hu
                (mul (mul (raise 7 v1) (mul v3 (raise 3 v6))) (mul (mul (raise 3 t9) (raise 4 t11)) (mul t12 (raise 4 t13)))) (by decide) rfl
          · exact finish 18 ⟨0,0,0,0,0,0,0,433⟩ hu
                (mul (mul (raise 81 v1) (mul (raise 12 v3) (raise 24 v6))) (mul (mul (raise 22 t9) (raise 32 t11)) (mul (raise 15 t12) (raise 14 t13)))) (by decide) rfl
          · exact finish 20 ⟨0,0,0,0,0,0,0,478⟩ hu
                (mul (mul (raise 83 v1) (mul (raise 11 v3) (raise 29 v6))) (mul (mul (raise 33 t9) (raise 34 t11)) (mul (raise 19 t12) (raise 14 t13)))) (by decide) rfl
        · rcases c2 with t13|t13|t13|t13|t13|t13
          · exact finish 8 ⟨0,0,0,0,0,0,0,151⟩ hu
                (mul (mul (raise 3 v3) (mul (raise 13 v6) (raise 9 t9))) (mul (mul (raise 38 t10) (raise 6 t11)) (mul (raise 18 t12) (raise 16 t13)))) (by decide) rfl
          · rcases c5 with t14|t14|t14|t14|t14|t14
            · exact finish 1 ⟨0,0,0,0,0,0,0,16⟩ hu
                  (mul (mul (raise 2 v6) (mul t9 (raise 4 t10))) (mul (mul t11 t12) (mul (raise 3 t13) (raise 2 t14)))) (by decide) rfl
            · exact finish 7 ⟨0,0,0,0,0,0,0,126⟩ hu
                  (mul (mul (raise 14 v6) (mul (raise 11 t9) (raise 34 t10))) (mul (mul (raise 5 t11) (raise 11 t12)) (mul (raise 19 t13) (raise 4 t14)))) (by decide) rfl
            · exact finish 5 ⟨0,0,0,0,0,0,0,98⟩ hu
                  (mul (mul (raise 10 v6) (mul (raise 9 t9) (raise 26 t10))) (mul (mul (raise 3 t11) (raise 9 t12)) (mul (raise 5 t13) (raise 4 t14)))) (by decide) rfl
            · exact finish 5 ⟨0,0,0,0,0,0,0,96⟩ hu
                  (mul (mul (raise 10 v6) (mul (raise 9 t9) (raise 26 t10))) (mul (mul (raise 3 t11) (raise 9 t12)) (mul (raise 9 t13) (raise 2 t14)))) (by decide) rfl
            · exact finish 31 ⟨0,0,0,0,0,0,0,598⟩ hu
                  (mul (mul (raise 62 v6) (mul (raise 67 t9) (raise 166 t10))) (mul (mul (raise 17 t11) (raise 51 t12)) (mul (raise 71 t13) (raise 4 t14)))) (by decide) rfl
            · exact finish 9 ⟨0,0,0,0,0,0,0,173⟩ hu
                  (mul (mul (raise 18 v6) (mul (raise 19 t9) (raise 48 t10))) (mul (mul (raise 5 t11) (raise 15 t12)) (mul (raise 21 t13) t14))) (by decide) rfl
          · exact finish 8 ⟨0,0,0,0,0,0,0,159⟩ hu
                (mul (mul (raise 7 v3) (mul (raise 9 v6) (raise 9 t9))) (mul (mul (raise 26 t10) (raise 10 t11)) (mul (raise 18 t12) (raise 12 t13)))) (by decide) rfl
          · exact finish 8 ⟨0,0,0,0,0,0,0,161⟩ hu
                (mul (mul (raise 5 v3) (mul (raise 11 v6) (raise 15 t9))) (mul (mul (raise 26 t10) (raise 10 t11)) (mul (raise 14 t12) (raise 16 t13)))) (by decide) rfl
          · exact finish 8 ⟨0,0,0,0,0,0,0,163⟩ hu
                (mul (mul (raise 7 v3) (mul (raise 9 v6) (raise 13 t9))) (mul (mul (raise 38 t10) (raise 6 t11)) (mul (raise 18 t12) (raise 8 t13)))) (by decide) rfl
          · exact finish 40 ⟨0,0,0,0,0,0,0,825⟩ hu
                (mul (mul (raise 29 v3) (mul (raise 51 v6) (raise 87 t9))) (mul (mul (raise 202 t10) (raise 26 t11)) (mul (raise 78 t12) (raise 48 t13)))) (by decide) rfl
        · rcases c2 with t13|t13|t13|t13|t13|t13
          · exact finish 12 ⟨0,0,0,0,0,0,0,223⟩ hu
                (mul (mul (raise 54 v1) (mul (raise 5 v3) (raise 19 v6))) (mul (mul (raise 15 t9) (raise 8 t11)) (mul (raise 30 t12) (raise 22 t13)))) (by decide) rfl
          · exact finish 7 ⟨0,0,0,0,0,0,0,120⟩ hu
                (mul (mul (raise 26 v1) (mul (raise 2 v3) (raise 12 v6))) (mul (mul (raise 17 t9) t11) (mul (raise 23 t12) (raise 11 t13)))) (by decide) rfl
          · rcases c6 with t14|t14|t14|t14|t14|t14
            · exact finish 6 ⟨0,0,0,0,0,0,0,140⟩ hu
                  (mul (mul (raise 25 v1) (mul (raise 5 v3) (raise 7 v6))) (mul (mul t9 (raise 14 t11)) (mul (raise 14 t13) t14))) (by decide) rfl
            · exact finish 6 ⟨0,0,0,0,0,0,0,142⟩ hu
                  (mul (mul (raise 27 v1) (mul (raise 5 v3) (raise 7 v6))) (mul (mul t9 (raise 14 t11)) (mul (raise 12 t13) t14))) (by decide) rfl
            · exact finish 6 ⟨0,0,0,0,0,0,0,137⟩ hu
                  (mul (mul (raise 25 v1) (mul (raise 5 v3) (raise 7 v6))) (mul (raise 14 t11) (mul (raise 16 t13) t14))) (by decide) rfl
            · exact finish 6 ⟨0,0,0,0,0,0,0,139⟩ hu
                  (mul (mul (raise 27 v1) (mul (raise 5 v3) (raise 7 v6))) (mul (raise 14 t11) (mul (raise 14 t13) t14))) (by decide) rfl
            · exact finish 9 ⟨1,0,0,0,0,0,0,207⟩ hu
                  (mul (mul (raise 38 v1) (mul (raise 8 v3) (raise 10 v6))) (mul (raise 21 t11) (mul (raise 24 t13) t14))) (by decide) rfl
            · exact finish 9 ⟨1,0,0,0,0,0,0,209⟩ hu
                  (mul (mul (raise 40 v1) (mul (raise 8 v3) (raise 10 v6))) (mul (raise 21 t11) (mul (raise 22 t13) t14))) (by decide) rfl
          · exact finish 5 ⟨0,0,0,0,0,0,0,103⟩ hu
                (mul (mul (raise 17 v1) (mul (raise 3 v3) (raise 7 v6))) (mul (mul (raise 9 t9) (raise 7 t11)) (mul (raise 7 t12) (raise 11 t13)))) (by decide) rfl
          · exact finish 24 ⟨0,0,0,0,0,0,0,479⟩ hu
                (mul (mul (raise 108 v1) (mul (raise 21 v3) (raise 27 v6))) (mul (mul (raise 41 t9) (raise 16 t11)) (mul (raise 60 t12) (raise 22 t13)))) (by decide) rfl
          · exact finish 13 ⟨0,0,0,0,0,0,0,248⟩ hu
                (mul (mul (raise 53 v1) (mul (raise 10 v3) (raise 16 v6))) (mul (mul (raise 30 t9) (raise 5 t11)) (mul (raise 38 t12) (raise 11 t13)))) (by decide) rfl
    · rcases c5 with t11|t11|t11|t11|t11|t11
      · exact finish 6 ⟨3,0,0,0,0,0,3,86⟩ hu
            (mul (mul (raise 9 v1) (raise 10 v3)) (mul v8 (mul (raise 45 t10) (raise 33 t11)))) (by decide) rfl
      · exact finish 2 ⟨0,0,0,0,0,2,0,42⟩ hu
            (mul (mul (raise 9 v1) (raise 4 v3)) (mul (raise 14 t10) (raise 5 t11))) (by decide) rfl
      · exact finish 32 ⟨0,0,0,0,0,7,0,223⟩ hu
            (mul (mul (raise 224 v1) (mul (raise 6 v4) (raise 56 v8))) (mul (raise 91 t9) (mul (raise 392 t10) (raise 98 t11)))) (by decide) rfl
      · exact finish 32 ⟨0,0,49,0,0,0,0,139⟩ hu
            (mul (mul (raise 273 v1) (raise 6 v4)) (mul (raise 56 v8) (mul (raise 392 t10) (raise 140 t11)))) (by decide) rfl
      · exact finish 612 ⟨453,0,0,0,0,0,0,0⟩ hu
            (mul (mul (raise 4284 v1) (mul (raise 1384 v3) (raise 139 v4))) (mul (mul (raise 2940 v8) (raise 1688 t9)) (mul (raise 8176 t10) (raise 2464 t11)))) (by decide) rfl
      · exact finish 86 ⟨0,0,0,0,0,0,196,87⟩ hu
            (mul (mul (raise 602 v1) (mul (raise 210 v3) (raise 10 v4))) (mul (raise 434 v8) (mul (raise 1078 t10) (raise 413 t11)))) (by decide) rfl
  · rcases c0 with t10|t10
    · rcases c7 with t11|t11
      · rcases c1 with t12|t12|t12|t12
        · exact finish 84 ⟨0,0,0,0,0,0,0,1177⟩ hu
              (mul (mul (raise 270 v1) (mul (raise 94 v3) (raise 23 v7))) (mul (mul (raise 141 t9) (raise 156 t10)) (mul (raise 74 t11) (raise 54 t12)))) (by decide) rfl
        · exact finish 84 ⟨0,0,0,0,0,0,0,1177⟩ hu
              (mul (mul (raise 378 v1) (mul (raise 94 v3) (raise 23 v7))) (mul (mul (raise 141 t9) (raise 48 t10)) (mul (raise 74 t11) (raise 54 t12)))) (by decide) rfl
        · exact finish 6 ⟨0,0,0,0,0,0,0,95⟩ hu
              (mul (mul (raise 9 v1) (mul (raise 8 v3) v7)) (mul (mul (raise 12 t9) (raise 24 t10)) (mul (raise 4 t11) (raise 9 t12)))) (by decide) rfl
        · exact finish 6 ⟨0,0,0,0,0,0,0,95⟩ hu
              (mul (mul (raise 27 v1) (mul (raise 8 v3) v7)) (mul (mul (raise 12 t9) (raise 6 t10)) (mul (raise 4 t11) (raise 9 t12)))) (by decide) rfl
      · rcases c1 with t12|t12|t12|t12
        · exact finish 26 ⟨0,0,0,0,0,0,0,657⟩ hu
              (mul (mul (raise 75 v1) (mul (raise 28 v3) (raise 24 v6))) (mul (mul (raise 42 t9) (raise 44 t10)) (mul (raise 46 t11) (raise 21 t12)))) (by decide) rfl
        · exact finish 26 ⟨0,0,0,0,0,0,0,657⟩ hu
              (mul (mul (raise 117 v1) (mul (raise 28 v3) (raise 24 v6))) (mul (mul (raise 42 t9) (raise 2 t10)) (mul (raise 46 t11) (raise 21 t12)))) (by decide) rfl
        · exact finish 10 ⟨0,0,0,0,0,0,0,222⟩ hu
              (mul (mul (raise 3 v1) (mul (raise 14 v3) (raise 6 v6))) (mul (mul (raise 21 t9) (raise 46 t10)) (mul (raise 8 t11) (raise 21 t12)))) (by decide) rfl
        · exact finish 10 ⟨0,0,0,0,0,0,0,222⟩ hu
              (mul (mul (raise 45 v1) (mul (raise 14 v3) (raise 6 v6))) (mul (mul (raise 21 t9) (raise 4 t10)) (mul (raise 8 t11) (raise 21 t12)))) (by decide) rfl
    · rcases c5 with t11|t11|t11|t11|t11|t11
      · exact finish 3 ⟨1,1,0,0,0,0,1,46⟩ hu
            (mul (mul (raise 5 v1) (raise 5 v3)) (mul (raise 21 t10) (raise 16 t11))) (by decide) rfl
      · exact finish 246 ⟨0,0,0,0,0,0,0,4730⟩ hu
            (mul (mul (raise 1365 v1) (mul (raise 490 v3) (raise 12 v4))) (mul (mul (raise 238 v8) (raise 378 t9)) (mul (raise 2058 t10) (raise 357 t11)))) (by decide) rfl
      · exact finish 1044 ⟨1011,0,0,0,0,0,0,0⟩ hu
            (mul (mul (raise 7308 v1) (mul (raise 328 v3) (raise 253 v4))) (mul (mul (raise 3300 v8) (raise 2816 t9)) (mul (raise 14392 t10) (raise 4648 t11)))) (by decide) rfl
      · exact finish 32 ⟨0,0,49,0,0,0,0,139⟩ hu
            (mul (mul (raise 273 v1) (raise 6 v4)) (mul (raise 56 v8) (mul (raise 392 t10) (raise 140 t11)))) (by decide) rfl
      · exact finish 1212 ⟨773,0,0,0,0,0,0,0⟩ hu
            (mul (mul (raise 8484 v1) (mul (raise 3800 v3) (raise 267 v4))) (mul (mul (raise 6716 v8) (raise 3376 t9)) (mul (raise 15960 t10) (raise 4648 t11)))) (by decide) rfl
      · exact finish 86 ⟨0,0,0,0,0,0,196,87⟩ hu
            (mul (mul (raise 602 v1) (mul (raise 210 v3) (raise 10 v4))) (mul (raise 434 v8) (mul (raise 1078 t10) (raise 413 t11)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_at_sc2 {a b X R V H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < V) (hh : 0 < H) (he : 0 < E)
    (v1 : X ≤ a^2*2)
    (v3 : H^3 ≤ V*E)
    (v4 : a^43*b^8 ≤ H^20*E^20)
    (v6 : R^2 ≤ V*E)
    (v7 : R^13*H^6 ≤ b^16*V^6*2^48)
    (v8 : V*E ≤ R^3*2)
    (c0 : X ≤ b*2 ∨
      R ≤ b*2)
    (c1 : X^3 ≤ a^4*2^4 ∨
      X^3 ≤ b^2*2^4 ∨
      X*R ≤ a^4*2^4 ∨
      X*R ≤ b^2*2^4)
    (c2 : b*H ≤ V*2^2 ∨
      H ≤ a*2^2 ∨
      b*X ≤ V*2^2 ∨
      X ≤ a*2^2 ∨
      b*R ≤ V*2^2 ∨
      R ≤ a*2^2)
    (c3 : b^2*H ≤ V^2*2 ∨
      b^2*R ≤ V^2*2)
    (c5 : b*X ≤ a*V*2^3 ∨
      b^2*X ≤ V^2*2^3 ∨
      b*H^2 ≤ a*V*2^3 ∨
      b^2*H^2 ≤ V^2*2^3 ∨
      b*R^2 ≤ a*V*2^3 ∨
      b^2*R^2 ≤ V^2*2^3)
    (c6 : X^3 ≤ a^4*2^4 ∨
      b^2*X^3 ≤ V^2*2^4 ∨
      X*H ≤ a^4*2^4 ∨
      b^2*X*H ≤ V^2*2^4 ∨
      X*R ≤ a^4*2^4 ∨
      b^2*X*R ≤ V^2*2^4)
    (c7 : b*R^2 ≤ V*E*2^4 ∨
      R^2*H ≤ b^2*V*2^3) :
    H^5*X^7*R^7 ≤ 2^40*a^9*b^2*E^2*V^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,V,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_at_sc2_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v1 v3 v4 v6 v7 v8 c0 c1 c2 c3 c5 c6 c7
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 4000000 in
private lemma tail_at_sc3_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v2 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v3 : cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (v4 : cmp u ⟨43,8,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,20,20,0⟩)
    (v6 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (v7 : cmp u ⟨0,0,0,3,0,1,0,0⟩ ⟨0,5,0,0,1,0,0,8⟩)
    (v8 : cmp u ⟨0,0,0,0,1,0,1,0⟩ ⟨0,0,0,4,0,0,0,1⟩)
    (c0 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    (c1 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,4⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,4⟩ ∨
      cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,4⟩ ∨
      cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,4⟩)
    (c3 : cmp u ⟨0,2,0,0,0,1,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩ ∨
      cmp u ⟨0,2,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩)
    (c4 : cmp u ⟨0,4,1,0,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,4⟩ ∨
      cmp u ⟨0,1,1,0,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,4,0,0,0,3,0,0⟩ ⟨0,0,0,0,4,0,0,4⟩ ∨
      cmp u ⟨0,1,0,0,0,3,0,0⟩ ⟨1,0,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,4,0,3,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,4⟩ ∨
      cmp u ⟨0,1,0,3,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,4⟩)
    (c5 : cmp u ⟨0,1,1,0,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,2,1,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩ ∨
      cmp u ⟨0,1,0,0,0,2,0,0⟩ ⟨1,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,2,0,0,0,2,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩ ∨
      cmp u ⟨0,1,0,2,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,2,0,2,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩)
    (c7 : cmp u ⟨0,1,0,3,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,4⟩ ∨
      cmp u ⟨0,0,0,3,0,1,0,0⟩ ⟨0,4,0,0,1,0,0,4⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨9,2,0,0,7,0,2,40⟩ := by
  rcases c3 with t9|t9
  · rcases c7 with t10|t10
    · rcases c0 with t11|t11
      · rcases c1 with t12|t12|t12|t12
        · exact finish 6 ⟨0,0,0,0,0,0,0,133⟩ hu
              (mul (mul (raise 25 v1) (mul (raise 28 v2) (raise 2 v7))) (mul (raise 12 t10) (mul (raise 14 t11) t12))) (by decide) rfl
        · exact finish 6 ⟨0,0,0,0,0,0,0,133⟩ hu
              (mul (mul (raise 27 v1) (mul (raise 28 v2) (raise 2 v7))) (mul (raise 12 t10) (mul (raise 12 t11) t12))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,0,0,89⟩ hu
              (mul (mul (raise 16 v1) (mul (raise 19 v2) v7)) (mul (raise 8 t10) (mul (raise 11 t11) t12))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,0,0,89⟩ hu
              (mul (mul (raise 18 v1) (mul (raise 19 v2) v7)) (mul (raise 8 t10) (mul (raise 9 t11) t12))) (by decide) rfl
      · rcases c5 with t12|t12|t12|t12|t12|t12
        · exact finish 1 ⟨0,0,0,0,0,0,0,21⟩ hu
              (mul (mul (raise 4 v0) (mul (raise 6 v1) v3)) (mul (mul (raise 2 t9) t10) (mul (raise 4 t11) t12))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,0,0,0,44⟩ hu
              (mul (mul (raise 8 v0) (mul (raise 13 v1) (raise 2 v3))) (mul (mul (raise 4 t9) (raise 2 t10)) (mul (raise 8 t11) t12))) (by decide) rfl
        · exact finish 3 ⟨0,0,0,0,0,0,0,64⟩ hu
              (mul (mul (raise 16 v0) (mul (raise 21 v1) (raise 2 v3))) (mul (mul (raise 7 t9) (raise 4 t10)) (mul (raise 9 t11) t12))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,0,0,87⟩ hu
              (mul (mul (raise 20 v0) (mul (raise 28 v1) (raise 3 v3))) (mul (mul (raise 9 t9) (raise 5 t10)) (mul (raise 13 t11) t12))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,22⟩ hu
              (mul (mul (raise 6 v0) (mul (raise 7 v1) v3)) (mul (mul (raise 2 t9) t10) (mul (raise 2 t11) t12))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,0,0,0,45⟩ hu
              (mul (mul (raise 10 v0) (mul (raise 14 v1) (raise 2 v3))) (mul (mul (raise 4 t9) (raise 2 t10)) (mul (raise 6 t11) t12))) (by decide) rfl
    · rcases c0 with t11|t11
      · rcases c1 with t12|t12|t12|t12
        · exact finish 6 ⟨0,0,0,0,0,0,0,159⟩ hu
              (mul (mul (raise 21 v1) (mul (raise 4 v3) (raise 8 v6))) (mul (mul (raise 12 t9) (raise 6 t10)) (mul (raise 12 t11) (raise 3 t12)))) (by decide) rfl
        · exact finish 6 ⟨0,0,0,0,0,0,0,159⟩ hu
              (mul (mul (raise 27 v1) (mul (raise 4 v3) (raise 8 v6))) (mul (mul (raise 12 t9) (raise 6 t10)) (mul (raise 6 t11) (raise 3 t12)))) (by decide) rfl
        · exact finish 18 ⟨0,0,0,0,0,0,0,444⟩ hu
              (mul (mul (raise 39 v1) (mul (raise 13 v3) (raise 23 v6))) (mul (mul (raise 39 t9) (raise 12 t10)) (mul (raise 66 t11) (raise 21 t12)))) (by decide) rfl
        · exact finish 18 ⟨0,0,0,0,0,0,0,444⟩ hu
              (mul (mul (raise 81 v1) (mul (raise 13 v3) (raise 23 v6))) (mul (mul (raise 39 t9) (raise 12 t10)) (mul (raise 24 t11) (raise 21 t12)))) (by decide) rfl
      · rcases c5 with t12|t12|t12|t12|t12|t12
        · exact finish 3 ⟨1,1,0,0,0,0,1,46⟩ hu
              (mul (mul (raise 5 v1) (raise 5 v3)) (mul (raise 21 t11) (raise 16 t12))) (by decide) rfl
        · exact finish 6 ⟨0,6,0,0,0,0,0,132⟩ hu
              (mul (mul (raise 27 v1) (raise 10 v3)) (mul (raise 2 v6) (mul (raise 36 t11) (raise 15 t12)))) (by decide) rfl
        · rcases c4 with t13|t13|t13|t13|t13|t13
          · exact finish 20 ⟨0,0,0,0,0,0,0,303⟩ hu
                (mul (mul (raise 56 v0) (mul (raise 133 v1) (raise 2 v4))) (mul (mul (raise 28 t9) (raise 140 t11)) (mul (raise 56 t12) (raise 7 t13)))) (by decide) rfl
          · exact finish 20 ⟨0,0,0,0,0,0,0,310⟩ hu
                (mul (mul (raise 56 v0) (mul (raise 133 v1) (raise 2 v4))) (mul (mul (raise 42 t9) (raise 140 t11)) (mul (raise 49 t12) (raise 7 t13)))) (by decide) rfl
          · exact finish 20 ⟨0,0,0,0,0,0,0,331⟩ hu
                (mul (mul (raise 56 v0) (mul (raise 140 v1) (raise 2 v4))) (mul (mul (raise 35 t9) (raise 140 t11)) (mul (raise 42 t12) (raise 7 t13)))) (by decide) rfl
          · exact finish 20 ⟨0,0,0,0,0,0,0,338⟩ hu
                (mul (mul (raise 56 v0) (mul (raise 140 v1) (raise 2 v4))) (mul (mul (raise 49 t9) (raise 140 t11)) (mul (raise 35 t12) (raise 7 t13)))) (by decide) rfl
          · exact finish 50 ⟨0,0,0,0,0,0,0,817⟩ hu
                (mul (mul (raise 161 v0) (mul (raise 350 v1) (raise 5 v4))) (mul (mul (raise 98 t9) (raise 329 t11)) (mul (raise 126 t12) (raise 7 t13)))) (by decide) rfl
          · exact finish 50 ⟨0,0,0,0,0,0,0,824⟩ hu
                (mul (mul (raise 161 v0) (mul (raise 350 v1) (raise 5 v4))) (mul (mul (raise 112 t9) (raise 329 t11)) (mul (raise 119 t12) (raise 7 t13)))) (by decide) rfl
        · exact finish 10 ⟨0,0,0,21,0,0,0,134⟩ hu
              (mul (mul (raise 7 v0) (raise 70 v1)) (mul v4 (mul (raise 91 t11) (raise 35 t12)))) (by decide) rfl
        · exact finish 69 ⟨0,0,0,0,0,0,0,1500⟩ hu
              (mul (mul (raise 462 v0) (mul (raise 483 v1) (raise 98 v3))) (mul (mul (raise 2 v4) (raise 91 t9)) (mul (raise 77 t11) (raise 203 t12)))) (by decide) rfl
        · exact finish 138 ⟨0,0,0,0,0,0,0,3203⟩ hu
              (mul (mul (raise 518 v0) (mul (raise 966 v1) (raise 196 v3))) (mul (mul (raise 4 v4) (raise 182 t9)) (mul (raise 560 t11) (raise 203 t12)))) (by decide) rfl
  · rcases c7 with t10|t10
    · rcases c0 with t11|t11
      · rcases c1 with t12|t12|t12|t12
        · exact finish 6 ⟨0,0,0,0,0,0,0,133⟩ hu
              (mul (mul (raise 25 v1) (mul (raise 28 v2) (raise 2 v7))) (mul (raise 12 t10) (mul (raise 14 t11) t12))) (by decide) rfl
        · exact finish 6 ⟨0,0,0,0,0,0,0,133⟩ hu
              (mul (mul (raise 27 v1) (mul (raise 28 v2) (raise 2 v7))) (mul (raise 12 t10) (mul (raise 12 t11) t12))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,0,0,89⟩ hu
              (mul (mul (raise 16 v1) (mul (raise 19 v2) v7)) (mul (raise 8 t10) (mul (raise 11 t11) t12))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,0,0,89⟩ hu
              (mul (mul (raise 18 v1) (mul (raise 19 v2) v7)) (mul (raise 8 t10) (mul (raise 9 t11) t12))) (by decide) rfl
      · rcases c5 with t12|t12|t12|t12|t12|t12
        · exact finish 3 ⟨0,0,0,0,0,0,0,63⟩ hu
              (mul (mul (raise 8 v0) (mul (raise 14 v1) (raise 5 v3))) (mul (mul (raise 4 t9) t10) (mul (raise 14 t11) (raise 7 t12)))) (by decide) rfl
        · exact finish 6 ⟨0,0,0,0,0,0,0,140⟩ hu
              (mul (mul (raise 16 v0) (mul (raise 35 v1) (raise 10 v3))) (mul (mul (raise 8 t9) (raise 2 t10)) (mul (raise 28 t11) (raise 7 t12)))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,22⟩ hu
              (mul (mul (raise 6 v0) (mul (raise 7 v1) v3)) (mul (mul (raise 2 t9) t10) (mul (raise 2 t11) t12))) (by decide) rfl
        · exact finish 10 ⟨0,0,0,0,0,0,0,231⟩ hu
              (mul (mul (raise 50 v0) (mul (raise 70 v1) (raise 12 v3))) (mul (mul (raise 18 t9) (raise 8 t10)) (mul (raise 28 t11) (raise 7 t12)))) (by decide) rfl
        · exact finish 3 ⟨0,0,0,0,0,0,0,70⟩ hu
              (mul (mul (raise 22 v0) (mul (raise 21 v1) (raise 5 v3))) (mul (raise 4 t9) (mul t10 (raise 7 t12)))) (by decide) rfl
        · exact finish 6 ⟨0,0,0,0,0,0,0,147⟩ hu
              (mul (mul (raise 30 v0) (mul (raise 42 v1) (raise 10 v3))) (mul (mul (raise 8 t9) (raise 2 t10)) (mul (raise 14 t11) (raise 7 t12)))) (by decide) rfl
    · rcases c0 with t11|t11
      · rcases c1 with t12|t12|t12|t12
        · exact finish 6 ⟨0,0,0,0,0,0,0,159⟩ hu
              (mul (mul (raise 21 v1) (mul (raise 8 v3) (raise 4 v6))) (mul (mul (raise 12 t9) (raise 6 t10)) (mul (raise 12 t11) (raise 3 t12)))) (by decide) rfl
        · exact finish 6 ⟨0,0,0,0,0,0,0,159⟩ hu
              (mul (mul (raise 27 v1) (mul (raise 8 v3) (raise 4 v6))) (mul (mul (raise 12 t9) (raise 6 t10)) (mul (raise 6 t11) (raise 3 t12)))) (by decide) rfl
        · exact finish 18 ⟨0,0,0,0,0,0,0,444⟩ hu
              (mul (mul (raise 39 v1) (mul (raise 26 v3) (raise 10 v6))) (mul (mul (raise 39 t9) (raise 12 t10)) (mul (raise 66 t11) (raise 21 t12)))) (by decide) rfl
        · exact finish 18 ⟨0,0,0,0,0,0,0,444⟩ hu
              (mul (mul (raise 81 v1) (mul (raise 26 v3) (raise 10 v6))) (mul (mul (raise 39 t9) (raise 12 t10)) (mul (raise 24 t11) (raise 21 t12)))) (by decide) rfl
      · rcases c5 with t12|t12|t12|t12|t12|t12
        · exact finish 3 ⟨1,1,0,0,0,0,1,46⟩ hu
              (mul (mul (raise 5 v1) (raise 5 v3)) (mul (raise 21 t11) (raise 16 t12))) (by decide) rfl
        · exact finish 6 ⟨0,6,0,0,0,0,0,132⟩ hu
              (mul (mul (raise 27 v1) (raise 10 v3)) (mul (raise 2 v6) (mul (raise 36 t11) (raise 15 t12)))) (by decide) rfl
        · exact finish 20 ⟨0,0,0,7,0,0,0,303⟩ hu
              (mul (mul (raise 84 v0) (mul (raise 140 v1) (raise 2 v4))) (mul (raise 35 t9) (mul (raise 112 t11) (raise 70 t12)))) (by decide) rfl
        · exact finish 10 ⟨0,21,0,0,0,0,0,155⟩ hu
              (mul (mul (raise 7 v0) (raise 70 v1)) (mul v4 (mul (raise 70 t11) (raise 35 t12)))) (by decide) rfl
        · exact finish 59 ⟨0,0,0,0,0,0,0,1310⟩ hu
              (mul (mul (raise 441 v0) (mul (raise 413 v1) (raise 105 v3))) (mul (mul v4 (raise 7 v8)) (mul (raise 63 t9) (raise 189 t12)))) (by decide) rfl
        · exact finish 80 ⟨0,0,0,91,0,0,0,1779⟩ hu
              (mul (mul (raise 357 v0) (mul (raise 560 v1) (raise 140 v3))) (mul v4 (mul (raise 231 t11) (raise 210 t12)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_at_sc3 {a b X R V H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < V) (hh : 0 < H) (he : 0 < E)
    (v0 : a ≤ b)
    (v1 : X ≤ a^2*2)
    (v2 : H ≤ V)
    (v3 : H^3 ≤ V*E)
    (v4 : a^43*b^8 ≤ H^20*E^20)
    (v6 : R^3 ≤ V*E)
    (v7 : R^3*H ≤ b^5*V*2^8)
    (v8 : V*E ≤ R^4*2)
    (c0 : X ≤ b*2 ∨
      R ≤ b*2)
    (c1 : X^3 ≤ a^4*2^4 ∨
      X^3 ≤ b^2*2^4 ∨
      X*R ≤ a^4*2^4 ∨
      X*R ≤ b^2*2^4)
    (c3 : b^2*H ≤ V^2*2 ∨
      b^2*R ≤ V^2*2)
    (c4 : b^4*X ≤ V^4*2^4 ∨
      b*X ≤ a*V*2^4 ∨
      b^4*H^3 ≤ V^4*2^4 ∨
      b*H^3 ≤ a*V*2^4 ∨
      b^4*R^3 ≤ V^4*2^4 ∨
      b*R^3 ≤ a*V*2^4)
    (c5 : b*X ≤ a*V*2^3 ∨
      b^2*X ≤ V^2*2^3 ∨
      b*H^2 ≤ a*V*2^3 ∨
      b^2*H^2 ≤ V^2*2^3 ∨
      b*R^2 ≤ a*V*2^3 ∨
      b^2*R^2 ≤ V^2*2^3)
    (c7 : b*R^3 ≤ V*E*2^4 ∨
      R^3*H ≤ b^4*V*2^4) :
    H^5*X^7*R^7 ≤ 2^40*a^9*b^2*E^2*V^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,V,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_at_sc3_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v0 v1 v2 v3 v4 v6 v7 v8 c0 c1 c3 c4 c5 c7
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 4000000 in
private lemma tail_at_sc4_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v2 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v3 : cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (v4 : cmp u ⟨43,8,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,20,20,0⟩)
    (v6 : cmp u ⟨0,0,0,4,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (c0 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    (c3 : cmp u ⟨0,2,0,0,0,1,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩ ∨
      cmp u ⟨0,2,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩)
    (c4 : cmp u ⟨0,4,1,0,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,4⟩ ∨
      cmp u ⟨0,1,1,0,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,4,0,0,0,3,0,0⟩ ⟨0,0,0,0,4,0,0,4⟩ ∨
      cmp u ⟨0,1,0,0,0,3,0,0⟩ ⟨1,0,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,4,0,3,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,4⟩ ∨
      cmp u ⟨0,1,0,3,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,4⟩)
    (c5 : cmp u ⟨0,1,1,0,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,2,1,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩ ∨
      cmp u ⟨0,1,0,0,0,2,0,0⟩ ⟨1,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,2,0,0,0,2,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩ ∨
      cmp u ⟨0,1,0,2,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,2,0,2,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨9,2,0,0,7,0,2,40⟩ := by
  rcases c3 with t7|t7
  · rcases c0 with t8|t8
    · exact finish 4 ⟨0,0,0,0,0,0,0,129⟩ hu
          (mul (mul (raise 8 v0) (mul (raise 22 v1) (raise 14 v2))) (mul (mul v3 (raise 7 v6)) (mul (raise 3 t7) (raise 6 t8)))) (by decide) rfl
    · rcases c5 with t9|t9|t9|t9|t9|t9
      · exact finish 1 ⟨0,0,0,0,0,0,0,26⟩ hu
            (mul (mul (raise 4 v0) (mul (raise 6 v1) v3)) (mul (mul v6 (raise 2 t7)) (mul (raise 3 t8) t9))) (by decide) rfl
      · exact finish 2 ⟨0,0,0,0,0,0,0,54⟩ hu
            (mul (mul (raise 8 v0) (mul (raise 13 v1) (raise 2 v3))) (mul (mul (raise 2 v6) (raise 4 t7)) (mul (raise 6 t8) t9))) (by decide) rfl
      · exact finish 3 ⟨0,0,0,0,0,0,0,84⟩ hu
            (mul (mul (raise 16 v0) (mul (raise 21 v1) (raise 2 v3))) (mul (mul (raise 4 v6) (raise 7 t7)) (mul (raise 5 t8) t9))) (by decide) rfl
      · exact finish 4 ⟨0,0,0,0,0,0,0,112⟩ hu
            (mul (mul (raise 20 v0) (mul (raise 28 v1) (raise 3 v3))) (mul (mul (raise 5 v6) (raise 9 t7)) (mul (raise 8 t8) t9))) (by decide) rfl
      · exact finish 1 ⟨0,0,0,0,0,0,0,27⟩ hu
            (mul (mul (raise 6 v0) (mul (raise 7 v1) v3)) (mul (mul v6 (raise 2 t7)) (mul t8 t9))) (by decide) rfl
      · exact finish 2 ⟨0,0,0,0,0,0,0,55⟩ hu
            (mul (mul (raise 10 v0) (mul (raise 14 v1) (raise 2 v3))) (mul (mul (raise 2 v6) (raise 4 t7)) (mul (raise 4 t8) t9))) (by decide) rfl
  · rcases c0 with t8|t8
    · exact finish 5 ⟨0,0,0,0,0,0,0,162⟩ hu
          (mul (mul (raise 7 v0) (mul (raise 26 v1) (raise 19 v2))) (mul (mul (raise 2 v3) (raise 8 v6)) (mul (raise 3 t7) (raise 9 t8)))) (by decide) rfl
    · rcases c5 with t9|t9|t9|t9|t9|t9
      · exact finish 1 ⟨0,0,0,0,0,0,0,24⟩ hu
            (mul (mul (raise 2 v0) (mul (raise 4 v1) (raise 2 v2))) (mul (mul v3 v6) (mul (raise 3 t8) (raise 3 t9)))) (by decide) rfl
      · exact finish 2 ⟨0,0,0,0,0,0,0,54⟩ hu
            (mul (mul (raise 4 v0) (mul (raise 11 v1) (raise 4 v2))) (mul (mul (raise 2 v3) (raise 2 v6)) (mul (raise 6 t8) (raise 3 t9)))) (by decide) rfl
      · exact finish 13 ⟨7,0,0,0,0,0,0,349⟩ hu
            (mul (mul (raise 91 v0) (mul (raise 91 v1) (raise 9 v3))) (mul (raise 17 v6) (mul (raise 23 t7) (raise 19 t9)))) (by decide) rfl
      · exact finish 10 ⟨20,0,0,0,0,0,0,267⟩ hu
            (mul (mul (raise 70 v0) (mul (raise 70 v1) (raise 4 v3))) (mul (raise 16 v6) (mul (raise 6 t7) (raise 19 t9)))) (by decide) rfl
      · rcases c4 with t10|t10|t10|t10|t10|t10
        · exact finish 160 ⟨0,0,0,0,0,0,0,3663⟩ hu
              (mul (mul (raise 1176 v0) (mul (raise 1113 v1) (raise 280 v3))) (mul (mul (raise 2 v4) (raise 168 t7)) (mul (raise 476 t9) (raise 7 t10)))) (by decide) rfl
        · exact finish 160 ⟨0,0,0,0,0,0,0,3670⟩ hu
              (mul (mul (raise 1176 v0) (mul (raise 1113 v1) (raise 280 v3))) (mul (mul (raise 2 v4) (raise 182 t7)) (mul (raise 469 t9) (raise 7 t10)))) (by decide) rfl
        · exact finish 379 ⟨0,0,0,0,0,0,0,8713⟩ hu
              (mul (mul (raise 2793 v0) (mul (raise 2653 v1) (raise 658 v3))) (mul (mul (raise 5 v4) (raise 427 t7)) (mul (raise 1113 t9) (raise 7 t10)))) (by decide) rfl
        · exact finish 379 ⟨0,0,0,0,0,0,0,8720⟩ hu
              (mul (mul (raise 2793 v0) (mul (raise 2653 v1) (raise 658 v3))) (mul (mul (raise 5 v4) (raise 441 t7)) (mul (raise 1106 t9) (raise 7 t10)))) (by decide) rfl
        · exact finish 160 ⟨0,0,0,0,0,0,0,3691⟩ hu
              (mul (mul (raise 1176 v0) (mul (raise 1120 v1) (raise 280 v3))) (mul (mul (raise 2 v4) (raise 175 t7)) (mul (raise 462 t9) (raise 7 t10)))) (by decide) rfl
        · exact finish 160 ⟨0,0,0,0,0,0,0,3698⟩ hu
              (mul (mul (raise 1176 v0) (mul (raise 1120 v1) (raise 280 v3))) (mul (mul (raise 2 v4) (raise 189 t7)) (mul (raise 455 t9) (raise 7 t10)))) (by decide) rfl
      · exact finish 2 ⟨0,0,0,0,0,0,0,57⟩ hu
            (mul (mul (raise 10 v0) (mul (raise 14 v1) (raise 4 v2))) (mul (raise 2 v3) (mul (raise 2 v6) (raise 3 t9)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_at_sc4 {a b X R V H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < V) (hh : 0 < H) (he : 0 < E)
    (v0 : a ≤ b)
    (v1 : X ≤ a^2*2)
    (v2 : H ≤ V)
    (v3 : H^3 ≤ V*E)
    (v4 : a^43*b^8 ≤ H^20*E^20)
    (v6 : R^4 ≤ V*E)
    (c0 : X ≤ b*2 ∨
      R ≤ b*2)
    (c3 : b^2*H ≤ V^2*2 ∨
      b^2*R ≤ V^2*2)
    (c4 : b^4*X ≤ V^4*2^4 ∨
      b*X ≤ a*V*2^4 ∨
      b^4*H^3 ≤ V^4*2^4 ∨
      b*H^3 ≤ a*V*2^4 ∨
      b^4*R^3 ≤ V^4*2^4 ∨
      b*R^3 ≤ a*V*2^4)
    (c5 : b*X ≤ a*V*2^3 ∨
      b^2*X ≤ V^2*2^3 ∨
      b*H^2 ≤ a*V*2^3 ∨
      b^2*H^2 ≤ V^2*2^3 ∨
      b*R^2 ≤ a*V*2^3 ∨
      b^2*R^2 ≤ V^2*2^3) :
    H^5*X^7*R^7 ≤ 2^40*a^9*b^2*E^2*V^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,V,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_at_sc4_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v0 v1 v2 v3 v4 v6 c0 c3 c4 c5
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

end PairBudget


set_option maxHeartbeats 2000000 in
lemma tail_at_sc {a b q α β γ i D E L : ℕ}
    (pq : q.Prime) (hq : 7 ≤ q) (ha : 11 ≤ a) (hb : 13 ≤ b) (hab : a < b)
    (oa : Odd a) (hd : 6 ≤ D) (h3D : 3 ∣ D) (ed : Even D)
    (hA : q^α ∣ row a) (hB : q^β ∣ row b) (hH : D*b=1+q^γ*L) (hl : 0 < L)
    (hi : q^i+L=D*b*E) (hi2 : D*b*E ≤ 2*q^i) (hbe : b ∣ E)
    (hβ : β ≤ i) (h3 : (q^γ)^3 ≤ D*b*E)
    (hfloor : a^43*b^8 ≤ (q^γ)^20*E^20) :
    (q^γ)^5*(q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*E^2*(D*b)^7 := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hv0 : 0 < D*b := Nat.mul_pos (by omega) hb0
  have hx : 0 < q^α := pow_pos pq.pos _
  have hr : 0 < q^β := pow_pos pq.pos _
  have hh : 0 < q^γ := pow_pos pq.pos _
  have he : 0 < E := by
    by_contra! h
    rw [show E=0 by omega,mul_zero] at hi
    omega
  have hdiv : b^2 ∣ q^i+L := by
    rw [hi,sq]
    exact mul_dvd_mul (dvd_mul_left _ _) hbe
  have hdv : q^γ ∣ D*b-1 := by
    rw [hH,add_comm,Nat.add_sub_cancel]
    exact dvd_mul_right _ _
  have hd' := small_common hd hb0 hB hdv
  have hv : q^γ*L ≤ D*b := by omega
  have hHV := (Nat.le_mul_of_pos_right (q^γ) hl).trans hv
  have hv1 := (Nat.le_of_dvd (show 0 < row a by unfold row;omega) hA).trans
    (show row a ≤ a^2*2 by rw [mul_comm];exact (row_bound (by omega)).le)
  have hv5 := Nat.le_of_dvd he hbe
  have c0 : q^α ≤ b*2 ∨ q^β ≤ b*2 := by
    rcases le_total α β with h|h
    · have := common_row_sum hab pq hq hA ((pow_dvd_pow q h).trans hB)
      left;omega
    · have := common_row_sum hab pq hq ((pow_dvd_pow q h).trans hA) hB
      right;omega
  have c1 := ScBounds.cross pq hq ha hA hB
  obtain ⟨c2,c3,c6⟩ := ScBounds.geographic (b:=b) pq hq ha oa ed hd hA hd'
  have c4 : b^4*q^α ≤ (D*b)^4*2^4 ∨ b*q^α ≤ a*(D*b)*2^4 ∨
      b^4*(q^γ)^3 ≤ (D*b)^4*2^4 ∨ b*(q^γ)^3 ≤ a*(D*b)*2^4 ∨
      b^4*(q^β)^3 ≤ (D*b)^4*2^4 ∨ b*(q^β)^3 ≤ a*(D*b)*2^4 := by
    rcases pair_lift6 pq hq hd h3D ha hA hd' with h|h|h|h|h|h
    · exact .inl (by linarith only [Nat.mul_le_mul_left (b^4) h])
    · exact .inr (.inr (.inl (by linarith only [Nat.mul_le_mul_left (b^4) h])))
    · exact .inr (.inr (.inr (.inr (.inl (by linarith only [Nat.mul_le_mul_left (b^4) h])))))
    · exact .inr (.inl (by linarith only [Nat.mul_le_mul_left b h]))
    · exact .inr (.inr (.inr (.inl (by linarith only [Nat.mul_le_mul_left b h]))))
    · exact .inr (.inr (.inr (.inr (.inr (by linarith only [Nat.mul_le_mul_left b h])))))
  have c5 : b*q^α ≤ a*(D*b)*2^3 ∨ b^2*q^α ≤ (D*b)^2*2^3 ∨
      b*(q^γ)^2 ≤ a*(D*b)*2^3 ∨ b^2*(q^γ)^2 ≤ (D*b)^2*2^3 ∨
      b*(q^β)^2 ≤ a*(D*b)*2^3 ∨ b^2*(q^β)^2 ≤ (D*b)^2*2^3 := by
    rcases pair_lift5 pq hq hd ha hA hd' with h|h|h|h|h|h
    · exact .inr (.inl (by linarith only [Nat.mul_le_mul_left (b^2) h]))
    · exact .inr (.inr (.inr (.inl (by linarith only [Nat.mul_le_mul_left (b^2) h]))))
    · exact .inr (.inr (.inr (.inr (.inr (by linarith only [Nat.mul_le_mul_left (b^2) h])))))
    · exact .inl (by linarith only [Nat.mul_le_mul_left b h])
    · exact .inr (.inr (.inl (by linarith only [Nat.mul_le_mul_left b h])))
    · exact .inr (.inr (.inr (.inr (.inl (by linarith only [Nat.mul_le_mul_left b h])))))
  have low : ∀ j : ℕ, j*β ≤ i → (q^β)^j ≤ D*b*E := by
    intro j hj
    rw [← pow_mul,mul_comm β j]
    exact (Nat.pow_le_pow_right pq.pos hj).trans (by omega)
  have high : ∀ j : ℕ, i ≤ j*β → D*b*E ≤ (q^β)^j*2 := by
    intro j hj
    rw [← pow_mul,mul_comm β j,mul_comm (q^(j*β))]
    exact hi2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pq.pos hj))
  rcases le_total i (2*β) with h1|h1
  · obtain ⟨v7,v8,v9⟩ := ScBounds.first hb pq.pos hβ h1 hB hdiv hi hi2 hv
      ((Nat.le_mul_of_pos_left L hh).trans hv) hv5 hv0
    exact PairBudget.tail_at_sc1 ha0 hb0 hx hr hv0 hh he hv1 hfloor hv5 v7 v8 v9 c0 c1 c3 c5
  rcases le_total i (3*β) with h2|h2
  · have hv7 : (q^β)^13*(q^γ)^6 ≤ b^16*(D*b)^6*2^48 := by
      have hu := middle_second_power (show 7 ≤ b by omega) pq.pos h1 h2 hB hdiv
      linarith only [Nat.mul_le_mul_right ((q^γ)^6) hu,
        Nat.mul_le_mul_left (b^16) (Nat.pow_le_pow_left hv 6),Nat.zero_le (b^16*(D*b)^6)]
    have c7 := ScBounds.digit hb pq.pos (.inl rfl) h1 hB hdiv hi hv
    exact PairBudget.tail_at_sc2 ha0 hb0 hx hr hv0 hh he hv1 h3 hfloor (low 2 h1)
      hv7 (high 3 h2) c0 c1 c2 c3 c5 c6 c7
  rcases le_total i (4*β) with h3'|h3'
  · have hv7 := ScBounds.third hb pq.pos h2 h3' hB hdiv hv
    have c7 := ScBounds.digit hb pq.pos (.inr rfl) h2 hB hdiv hi hv
    exact PairBudget.tail_at_sc3 ha0 hb0 hx hr hv0 hh he hab.le hv1 hHV h3 hfloor
      (low 3 h2) hv7 (high 4 h3') c0 c1 c3 c4 c5 c7
  exact PairBudget.tail_at_sc4 ha0 hb0 hx hr hv0 hh he hab.le hv1 hHV h3 hfloor
    (low 4 h3') c0 c3 c4 c5

set_option maxHeartbeats 1700000 in
theorem Data.tail_at_return (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) (ht : a ∣ sig s) :
    ¬ b ∣ row a ∧ ¬ b ∣ sig (q^e) ∧ b^2 ∣ (c+1)/2 := by
  have hq := d.large_q bad
  have hab := d.ab
  have ha := d.tail_eleven bad
  have hb : 13 ≤ b := by have := odd_lt_add_two d.oa d.ob hab;omega
  obtain ⟨v,hS⟩ := hc
  have hv0 : 0 < v := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hS;exact (sig_pos (pow_pos d.pq.pos e)).ne' hS)
  let V := (q-1)*v
  have hv : 2 ≤ V := le_trans (by omega : 2 ≤ q-1) (Nat.le_mul_of_pos_right _ hv0)
  have hz : q^(e+1) = 1+c*V := by rw [← d.geom,hS];unfold V;ring
  have hc : c ∣ sig (q^e) := ⟨v,hS⟩
  let γ := (c+1).factorization q
  let α := (row a).factorization q
  let β := (row b).factorization q
  let H := q^γ
  let E := (c+1)/H
  let X := q^α
  let R := q^β
  let Y := q * tailQ q s * X * R
  have hE : c+1 = H*E := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hp : 0 < H := pow_pos d.pq.pos _
  have hxa : q^α ∣ row a := Nat.ordProj_dvd _ _
  have hrb : q^β ∣ row b := Nat.ordProj_dvd _ _
  have hY : q^(e+1) = H*Y := d.high_exact
  have hγ : 4*γ ≤ e := geometric_valuation d.pq d.oq d.even d.oc hc
  obtain ⟨he,hh,hhv,_⟩ := d.geo_inputs hv hz (show γ ≤ e by omega)
  change 2 ≤ E at he
  change q^γ ∣ V-1 at hh
  have hy : Y ≤ V*E ∧ V*E ≤ 2*Y := by
    have h1 : H*(V*E) = (c+1)*V := by rw [← mul_assoc, mul_comm H V, mul_assoc, ← hE, mul_comm]
    have h2 : H*Y = 1+c*V := hY.symm.trans hz
    constructor
    · apply Nat.le_of_mul_le_mul_left _ hp
      rw [h1,h2];linarith only [hv]
    apply Nat.le_of_mul_le_mul_left _ hp
    linarith only [h1,h2,Nat.le_mul_of_pos_left V d.pc.pos]
  have hbt := ((Nat.coprime_primes d.pa d.pq).mpr d.qa.ne').pow_right
    ((sig s).factorization q)
  have htq : a*tailQ q s ≤ 2*s := (Nat.le_of_dvd (sig_pos d.ps)
    (hbt.mul_dvd_of_dvd_of_dvd ht (Nat.ordProj_dvd _ _))).trans d.size_sig.le
  have hst : a*V*E ≤ 4*q*s*X*R := by
    have hu := Nat.mul_le_mul_left a hy.2
    unfold Y at hu
    linarith only [hu,Nat.mul_le_mul_right (2*q*X*R) htq]
  have hxr : X*R*2^2 ≤ V*E := by
    have hq' : 4 ≤ q * tailQ q s :=
      le_trans (by omega : 4 ≤ q) (Nat.le_mul_of_pos_right _ (pow_pos d.pq.pos _))
    apply le_trans _ hy.1
    unfold Y
    linarith only [Nat.mul_le_mul_right (X*R) hq']
  have hh' : H ∣ V-1 := hh
  obtain ⟨L,hL⟩ := hh'
  have hL0 : 0 < L := by by_contra! h;rw [show L=0 by omega,mul_zero] at hL;omega
  have hve : Y+L = V*E := by
    apply Nat.eq_of_mul_eq_mul_left hp
    have h1 : H*(V*E) = (c+1)*V := by rw [← mul_assoc,mul_comm H V,mul_assoc,← hE,mul_comm]
    have h2 := hY.symm.trans hz
    rw [h1,mul_add,h2]
    linarith only [show V = 1+H*L by omega]
  have hqb := (Nat.coprime_primes d.pb d.pq).mpr (d.qa.trans hab).ne'
  have hfloor := d.a_load_floor bad hc ht
  rw [hE,mul_pow] at hfloor
  let i := 1+(sig s).factorization q+α+β
  have hi : Y=q^i := by unfold Y i X R tailQ;rw [pow_add,pow_add,pow_add,pow_one]
  rw [hi] at hve
  have close : H^5*X^7*R^7 ≤ 2^40*a^9*b^2*E^2*V^7 → False := by
    intro hcost
    have hu := split_absorb (a:=b) hq d.pa.pos hp (show 0 < V by omega) (by omega) hE hst
      (by linarith only [hcost])
    apply bad
    unfold Bound at hu ⊢
    linarith only [hu]
  have hnA : ¬ b ∣ row a := by
    intro hbA
    obtain ⟨haSC,hbSC⟩ := d.at_sources bad hc ht hbA
    have hqa := ((Nat.coprime_primes d.pa d.pq).mpr d.qa.ne').pow_right γ
    have haVE := d.return_product d.pa (hab.trans d.bc) hqa hS hE haSC
    have hbVE := d.return_product d.pb d.bc (hqb.pow_right γ) hS hE hbSC
    obtain ⟨T,hT⟩ := ((Nat.coprime_primes d.pa d.pb).mpr hab.ne).mul_dvd_of_dvd_of_dvd haVE hbVE
    have hA := (hqb.pow_right α).mul_dvd_of_dvd_of_dvd hbA hxa
    have hn : ¬ q ∣ E := d.pq.coprime_iff_not_dvd.mp
      (coprime_div_pow_factorization d.pq (by omega : c+1 ≠ 0)).symm
    have h3 : 3 ∣ V := dvd_mul_of_dvd_left (d.q_mod_three bad) _
    have hnl := tail_l_not_dvd (γ:=γ) d.pq hq (show 0 < i by unfold i;omega) h3
      (d.q_mod_three bad) (by change V=1+H*L;omega) hve hn
    have hcost := tail_at_a d.pq hq ha hb hab hA hrb hve (by rw [← hi];exact hy.2)
      hT.symm hL0 hnl hp (by rw [← hL];omega) hhv (by unfold i;omega) hxr hfloor
    exact close hcost
  have hnS : ¬ b ∣ sig (q^e) := by
    intro hbS
    rw [hS] at hbS
    obtain ⟨v',hv'⟩ := ((Nat.coprime_primes d.pb d.pc).mpr d.bc.ne).dvd_of_dvd_mul_left hbS
    have hv1 : 0 < v' := Nat.pos_of_ne_zero (by intro h;rw [hv',h,mul_zero] at hv0;omega)
    let D := (q-1)*v'
    have hd : 6 ≤ D := le_trans (by omega : 6 ≤ q-1) (Nat.le_mul_of_pos_right _ hv1)
    have hd3 : 3 ∣ D := dvd_mul_of_dvd_left (d.q_mod_three bad) _
    have hd2 : Even D := by
      obtain ⟨x,hx⟩ := d.oq
      exact (show Even (q-1) from ⟨x,by omega⟩).mul_right _
    have hdb : V = D*b := by unfold V D;rw [hv'];ring
    have hbe : b ∣ E := by
      have hC := (d.b_return bad hc).resolve_left hnA
      apply (hqb.pow_right γ).dvd_of_dvd_mul_left
      change b ∣ H*E
      rw [← hE]
      exact hC.trans (Nat.div_dvd_of_dvd (by obtain ⟨x,hx⟩ := d.oc;exact ⟨x+1,by omega⟩))
    have h3 : H^3 ≤ V*E := by
      apply le_trans _ hy.1
      apply Nat.le_of_mul_le_mul_left _ hp
      rw [← hY]
      unfold H
      rw [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right d.pq.pos (by omega)
    apply close
    rw [hdb] at hve h3 ⊢
    exact tail_at_sc d.pq hq ha hb hab d.oa hd hd3 hd2 hxa hrb
      (by rw [← hdb];change V=1+H*L;omega) hL0 hve
      (by rw [← hdb,← hi];exact hy.2) hbe (by unfold i;omega) h3 hfloor
  have hnT : ¬ b ∣ sig s := fun h => bad (d.both_tail hc ht h)
  refine ⟨hnA,hnS,?_⟩
  exact ((((d.pb.coprime_iff_not_dvd.mpr hnS).mul_right
    (d.pb.coprime_iff_not_dvd.mpr hnT)).mul_right
    (d.pb.coprime_iff_not_dvd.mpr hnA)).pow_left 2).dvd_of_dvd_mul_left d.bsq

end RedBOneOutsideHighValuationAux
