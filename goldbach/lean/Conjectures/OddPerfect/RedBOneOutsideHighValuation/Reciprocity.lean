import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Return

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace PairBudget

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma tail_c_cc11_coeff (hu : ∀ r, 0 < val u r)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v5 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (v9 : cmp u ⟨2,1,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,0⟩)
    (v15 : cmp u ⟨0,0,0,0,1,0,1,0⟩ ⟨0,0,0,2,0,0,0,1⟩)
    (v16 : cmp u ⟨0,0,0,2,0,2,1,0⟩ ⟨0,6,0,0,1,0,0,9⟩)
    (v20 : cmp u ⟨0,0,0,0,0,1,1,0⟩ ⟨2,0,0,0,0,0,0,4⟩)
    (v21 : cmp u ⟨0,0,1,0,0,1,0,0⟩ ⟨1,0,0,0,1,0,0,4⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨2,9,0,0,7,0,2,40⟩ := by
  exact finish 7 ⟨0,0,0,0,0,39,0,0⟩ hu
      (mul (mul (raise 12 v1) (mul (raise 25 v5) (raise 39 v9))) (mul (mul (raise 5 v15) (raise 17 v16)) (mul (raise 28 v20) (raise 12 v21)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_c_cc11 {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v1 : X ≤ a^2*2)
    (v5 : X*R*2^2 ≤ D*E)
    (v9 : a^2*b ≤ E)
    (v15 : D*E ≤ R^2*2)
    (v16 : R^2*H^2*E ≤ b^6*D*2^9)
    (v20 : H*E ≤ a^2*2^4)
    (v21 : X*H ≤ a*D*2^4) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*D^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_c_cc11_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v1 v5 v9 v15 v16 v20 v21
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 4000000 in
private lemma tail_c_cc21_coeff (hu : ∀ r, 0 < val u r)
    (v2 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v5 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (v6 : cmp u ⟨8,43,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,20,20,0⟩)
    (v9 : cmp u ⟨2,1,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,0⟩)
    (v11 : cmp u ⟨0,0,0,0,0,0,0,2⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v15 : cmp u ⟨0,0,0,0,1,0,1,0⟩ ⟨0,0,0,2,0,0,0,1⟩)
    (v17 : cmp u ⟨0,0,0,1,0,2,1,0⟩ ⟨0,4,0,0,1,0,0,4⟩)
    (v18 : cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (v19 : cmp u ⟨0,0,0,0,1,0,1,0⟩ ⟨0,0,3,0,0,0,0,1⟩)
    (v20 : cmp u ⟨0,0,0,0,0,1,1,0⟩ ⟨4,0,0,0,0,0,0,5⟩)
    (v21 : cmp u ⟨0,0,2,0,0,1,0,0⟩ ⟨3,0,0,0,1,0,0,5⟩)
    (c0 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    (c2 : cmp u ⟨4,2,1,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,2,2⟩ ∨
      cmp u ⟨4,2,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,2,2⟩)
    (c3 : cmp u ⟨2,0,2,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,2⟩ ∨
      cmp u ⟨2,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,2⟩)
    (c5 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩ ∨
      cmp u ⟨1,0,2,1,0,0,0,0⟩ ⟨0,1,0,0,1,0,1,6⟩ ∨
      cmp u ⟨0,1,2,1,0,0,0,0⟩ ⟨2,0,0,0,1,0,1,6⟩ ∨
      cmp u ⟨0,0,2,1,0,1,0,0⟩ ⟨0,3,0,0,1,0,0,6⟩)
    (c11 : cmp u ⟨0,1,1,1,0,0,0,0⟩ ⟨1,0,0,0,1,0,1,2⟩ ∨
      cmp u ⟨0,0,1,1,0,1,0,0⟩ ⟨0,2,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,1,0,0,0,0,0,0⟩ ⟨1,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,0,0,0,0,1,1,0⟩ ⟨0,2,0,0,0,0,0,4⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨2,9,0,0,7,0,2,40⟩ := by
  rcases c0 with t22|t22
  · rcases c5 with t23|t23|t23|t23
    · exact finish 282 ⟨0,0,0,0,808,0,0,0⟩ hu
          (mul (mul (raise 65 v6) (mul (raise 808 v9) (raise 639 v15))) (mul (mul (raise 905 v17) (raise 900 v21)) (mul (raise 2521 t22) (raise 2347 t23)))) (by decide) rfl
    · exact finish 8 ⟨0,0,0,0,0,0,0,16⟩ hu
          (mul (mul (raise 9 v3) (mul (raise 11 v5) (raise 9 v17))) (mul (raise 9 v19) (mul (raise 13 v20) (raise 36 t23)))) (by decide) rfl
    · rcases c2 with t24|t24
      · rcases c3 with t25|t25
        · exact finish 4 ⟨0,0,0,0,0,0,0,52⟩ hu
              (mul (mul (raise 3 v2) (mul (raise 5 v5) (raise 10 v17))) (mul (raise 3 v19) (mul (raise 10 t23) (raise 6 t25)))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,0,0,0,23⟩ hu
              (mul (mul v5 (raise 5 v17)) (mul (raise 3 t22) (mul (raise 5 t23) (raise 3 t25)))) (by decide) rfl
      · exact finish 4 ⟨0,0,0,0,0,0,0,49⟩ hu
            (mul (mul (raise 3 v2) (mul (raise 2 v5) (raise 10 v17))) (mul (raise 6 t22) (mul (raise 10 t23) (raise 3 t24)))) (by decide) rfl
    · rcases c11 with t24|t24|t24|t24
      · exact finish 2 ⟨0,0,0,0,0,0,0,22⟩ hu
            (mul (mul v3 (mul v9 v11)) (mul (mul v17 (raise 2 v19)) (mul (raise 7 t23) (raise 6 t24)))) (by decide) rfl
      · exact finish 2 ⟨0,0,0,0,0,0,0,58⟩ hu
            (mul (raise 5 v5) (mul v20 (raise 9 t24))) (by decide) rfl
      · exact finish 1 ⟨0,0,0,0,0,1,0,18⟩ hu
            (mul (mul (raise 3 v5) v9) (mul (raise 2 v17) (mul (raise 2 t23) (raise 4 t24)))) (by decide) rfl
      · exact finish 2 ⟨0,0,0,0,0,0,0,67⟩ hu
            (mul (raise 14 v5) (mul v20 (raise 9 t24))) (by decide) rfl
  · exact finish 270 ⟨0,0,0,0,773,0,0,0⟩ hu
        (mul (mul (raise 61 v6) (mul (raise 773 v9) (raise 684 v15))) (mul (mul (raise 856 v17) (raise 87 v18)) (mul (raise 858 v21) (raise 2402 t22)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_c_cc21 {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v2 : R ≤ b^2*2)
    (v3 : H ≤ D)
    (v5 : X*R*2^2 ≤ D*E)
    (v6 : a^8*b^43 ≤ H^20*E^20)
    (v9 : a^2*b ≤ E)
    (v11 : 2^2 ≤ D)
    (v15 : D*E ≤ R^2*2)
    (v17 : R*H^2*E ≤ b^4*D*2^4)
    (v18 : X^2 ≤ D*E)
    (v19 : D*E ≤ X^3*2)
    (v20 : H*E ≤ a^4*2^5)
    (v21 : X^2*H ≤ a^3*D*2^5)
    (c0 : X ≤ b*2 ∨
      R ≤ b*2)
    (c2 : a^4*b^2*X ≤ D^2*E^2*2^2 ∨
      a^4*b^2*R ≤ D^2*E^2*2^2)
    (c3 : a^2*X^2 ≤ D*E*2^2 ∨
      a^2*R ≤ D*E*2^2)
    (c5 : R ≤ X ∨
      a*X^2*R ≤ b*D*E*2^6 ∨
      b*X^2*R ≤ a^2*D*E*2^6 ∨
      X^2*R*H ≤ b^3*D*2^6)
    (c11 : b*X*R ≤ a*D*E*2^2 ∨
      X*R*H ≤ b^2*D*2^3 ∨
      b ≤ a*2^2 ∨
      H*E ≤ b^2*2^4) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*D^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_c_cc21_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v2 v3 v5 v6 v9 v11 v15 v17 v18 v19 v20 v21 c0 c2 c3 c5 c11
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 4000000 in
private lemma tail_c_cc31_coeff (hu : ∀ r, 0 < val u r)
    (v2 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v5 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (v6 : cmp u ⟨8,43,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,20,20,0⟩)
    (v9 : cmp u ⟨2,1,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,0⟩)
    (v10 : cmp u ⟨0,0,0,0,0,0,0,3⟩ ⟨1,0,0,0,0,0,0,0⟩)
    (v13 : cmp u ⟨0,9,0,0,0,0,0,33⟩ ⟨0,0,0,7,0,0,0,0⟩)
    (v15 : cmp u ⟨0,0,0,0,1,0,1,0⟩ ⟨0,0,0,2,0,0,0,1⟩)
    (v16 : cmp u ⟨0,0,0,2,0,2,1,0⟩ ⟨0,6,0,0,1,0,0,9⟩)
    (v17 : cmp u ⟨0,0,0,1,0,2,1,0⟩ ⟨0,4,0,0,1,0,0,4⟩)
    (v18 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (v20 : cmp u ⟨0,0,0,0,0,1,1,0⟩ ⟨6,0,0,0,0,0,0,6⟩)
    (v21 : cmp u ⟨0,0,3,0,0,1,0,0⟩ ⟨5,0,0,0,1,0,0,6⟩)
    (c1 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,1,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨1,1,0,0,0,0,0,3⟩)
    (c2 : cmp u ⟨4,2,1,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,2,2⟩ ∨
      cmp u ⟨4,2,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,2,2⟩)
    (c3 : cmp u ⟨2,0,2,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,2⟩ ∨
      cmp u ⟨2,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,2⟩)
    (c4 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,2,0,0,0,0,0⟩ ∨
      cmp u ⟨2,1,1,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,0⟩ ∨
      cmp u ⟨0,0,0,0,1,0,1,0⟩ ⟨0,1,0,1,0,0,0,4⟩ ∨
      cmp u ⟨0,2,2,3,0,0,0,0⟩ ⟨4,0,0,0,2,0,2,10⟩ ∨
      cmp u ⟨0,0,2,3,0,0,0,0⟩ ⟨0,0,0,0,2,0,2,10⟩ ∨
      cmp u ⟨0,0,2,3,0,2,0,0⟩ ⟨4,2,0,0,2,0,0,10⟩ ∨
      cmp u ⟨0,0,2,3,0,2,0,0⟩ ⟨0,6,0,0,2,0,0,10⟩ ∨
      cmp u ⟨0,1,2,3,0,0,0,0⟩ ⟨3,0,0,0,2,0,2,9⟩ ∨
      cmp u ⟨0,0,2,3,0,2,0,0⟩ ⟨1,5,0,0,2,0,0,9⟩ ∨
      cmp u ⟨0,2,3,1,0,0,0,0⟩ ⟨4,0,0,0,1,0,1,10⟩ ∨
      cmp u ⟨0,0,3,1,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,10⟩ ∨
      cmp u ⟨0,0,3,1,0,2,1,0⟩ ⟨4,2,0,0,1,0,0,11⟩ ∨
      cmp u ⟨0,0,3,1,0,2,1,0⟩ ⟨0,6,0,0,1,0,0,11⟩ ∨
      cmp u ⟨0,1,3,1,0,0,0,0⟩ ⟨3,0,0,0,1,0,1,9⟩ ∨
      cmp u ⟨0,0,3,1,0,2,1,0⟩ ⟨1,5,0,0,1,0,0,10⟩)
    (c5 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩ ∨
      cmp u ⟨1,0,2,1,0,0,0,0⟩ ⟨0,1,0,0,1,0,1,6⟩ ∨
      cmp u ⟨0,1,2,1,0,0,0,0⟩ ⟨2,0,0,0,1,0,1,6⟩ ∨
      cmp u ⟨0,0,2,1,0,1,0,0⟩ ⟨0,3,0,0,1,0,0,6⟩)
    (c6 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,6⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,6⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨3,1,0,0,0,0,0,6⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,6⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,6⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨3,1,0,0,0,0,0,6⟩)
    (c9 : cmp u ⟨0,0,0,0,0,1,1,0⟩ ⟨0,2,0,0,0,0,0,7⟩ ∨
      cmp u ⟨0,0,0,3,0,1,0,0⟩ ⟨0,2,0,0,2,0,1,6⟩)
    (c11 : cmp u ⟨0,1,1,1,0,0,0,0⟩ ⟨1,0,0,0,1,0,1,2⟩ ∨
      cmp u ⟨0,0,1,1,0,1,0,0⟩ ⟨0,2,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,1,0,0,0,0,0,0⟩ ⟨1,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,0,0,0,0,1,1,0⟩ ⟨0,2,0,0,0,0,0,4⟩)
    (c12 : cmp u ⟨0,3,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,2⟩ ∨
      cmp u ⟨0,0,0,0,0,3,2,0⟩ ⟨0,5,0,0,1,0,0,10⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨2,9,0,0,7,0,2,40⟩ := by
  rcases c1 with t22|t22
  · rcases c2 with t23|t23
    · rcases c11 with t24|t24|t24|t24
      · rcases c3 with t25|t25
        · rcases c6 with t26|t26|t26|t26|t26|t26
          · exact finish 4 ⟨0,0,0,0,0,0,0,57⟩ hu
                (mul (mul (raise 10 v17) (raise 7 t22)) (mul (raise 11 t24) (mul (raise 7 t25) t26))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,0,0,0,34⟩ hu
                (mul (mul v5 (mul (raise 5 v17) (raise 2 t22))) (mul (raise 6 t24) (mul (raise 2 t25) t26))) (by decide) rfl
          · rcases c12 with t27|t27
            · exact finish 2 ⟨0,0,0,0,0,0,0,18⟩ hu
                  (mul (mul (raise 5 v17) (mul (raise 6 t22) (raise 3 t24))) (mul (raise 4 t25) (mul t26 (raise 2 t27)))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,0,0,0,7⟩ hu
                  (mul (mul v17 (raise 3 t22)) (mul (raise 3 t24) (mul (raise 2 t25) t27))) (by decide) rfl
          · exact finish 36 ⟨0,0,0,0,0,0,0,894⟩ hu
                (mul (mul (raise 80 v5) (mul (raise 4 v13) (raise 90 v17))) (mul (raise 8 v18) (mul (raise 74 t25) (raise 55 t26)))) (by decide) rfl
          · exact finish 550 ⟨0,0,0,0,0,0,0,0⟩ hu
                (mul (mul (raise 28 v15) (mul (raise 554 v16) (raise 304 v17))) (mul (mul (raise 98 v20) (raise 936 v21)) (mul (raise 1042 t23) (raise 1247 t26)))) (by decide) rfl
          · exact finish 20 ⟨0,0,0,0,0,0,0,386⟩ hu
                (mul (mul (raise 17 v5) (mul (raise 4 v13) (raise 50 v17))) (mul (raise 23 t24) (mul (raise 50 t25) (raise 39 t26)))) (by decide) rfl
        · rcases c5 with t26|t26|t26|t26
          · exact finish 5422 ⟨0,0,0,0,0,0,0,0⟩ hu
                (mul (mul (raise 576 v6) (mul (raise 14371 v15) (raise 14765 v16))) (mul (mul (raise 13436 v18) (raise 9100 v21)) (mul (raise 7512 t23) (raise 37166 t26)))) (by decide) rfl
          · rcases c6 with t27|t27|t27|t27|t27|t27
            · exact finish 4 ⟨0,0,0,0,0,0,0,50⟩ hu
                  (mul (mul (raise 10 v17) (raise 11 t24)) (mul (raise 7 t26) t27)) (by decide) rfl
            · exact finish 2 ⟨0,0,0,0,0,0,0,38⟩ hu
                  (mul (mul (raise 2 v5) (raise 5 v17)) (mul (raise 6 t24) (mul t25 (raise 2 t27)))) (by decide) rfl
            · rcases c12 with t28|t28
              · exact finish 2 ⟨0,0,0,0,0,0,0,14⟩ hu
                    (mul (mul (raise 5 v17) (mul (raise 2 t22) (raise 3 t24))) (mul (raise 4 t26) (mul t27 (raise 2 t28)))) (by decide) rfl
              · exact finish 1 ⟨0,0,0,0,0,0,0,5⟩ hu
                    (mul (mul v17 t22) (mul (raise 3 t24) (mul (raise 2 t26) t28))) (by decide) rfl
            · exact finish 36 ⟨0,0,0,0,0,0,0,746⟩ hu
                  (mul (mul (raise 6 v5) (mul (raise 4 v13) (raise 90 v17))) (mul (raise 82 v18) (mul (raise 74 t25) (raise 55 t27)))) (by decide) rfl
            · exact finish 550 ⟨0,0,0,0,0,0,0,0⟩ hu
                  (mul (mul (raise 28 v15) (mul (raise 554 v16) (raise 304 v17))) (mul (mul (raise 98 v20) (raise 936 v21)) (mul (raise 1042 t23) (raise 1247 t27)))) (by decide) rfl
            · rcases c12 with t28|t28
              · exact finish 2 ⟨0,0,0,0,0,0,0,28⟩ hu
                    (mul (mul (raise 5 v17) (mul (raise 4 v18) (raise 2 t25))) (mul t26 (mul (raise 3 t27) (raise 2 t28)))) (by decide) rfl
              · exact finish 3 ⟨0,0,0,0,0,0,0,34⟩ hu
                    (mul (mul (raise 6 v17) (mul v18 (raise 8 t24))) (mul (raise 5 t26) (mul t27 t28))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,0,0,0,24⟩ hu
                (mul (mul (raise 5 v17) (raise 2 v18)) (mul (raise 2 t22) (mul (raise 3 t25) (raise 4 t26)))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,0,0,0,30⟩ hu
                (mul (mul (raise 3 v17) (raise 6 t24)) (mul t25 (raise 4 t26))) (by decide) rfl
      · exact finish 37 ⟨0,0,0,0,0,0,0,941⟩ hu
            (mul (mul (raise 14 v5) (raise 3 v6)) (mul (raise 14 v13) (mul (raise 98 t22) (raise 245 t24)))) (by decide) rfl
      · exact finish 1 ⟨0,0,0,0,0,3,0,8⟩ hu
            (mul (mul v5 (mul (raise 3 v9) (raise 4 v17))) (mul (raise 2 v18) (mul (raise 2 t22) (raise 6 t24)))) (by decide) rfl
      · exact finish 37 ⟨0,0,0,0,0,0,0,1186⟩ hu
            (mul (mul (raise 259 v5) (raise 3 v6)) (mul (raise 14 v13) (mul (raise 98 t22) (raise 245 t24)))) (by decide) rfl
    · rcases c6 with t24|t24|t24|t24|t24|t24
      · exact finish 2 ⟨0,0,0,0,0,0,0,28⟩ hu
            (mul (mul (raise 2 v5) (mul (raise 5 v17) v18)) (mul (raise 4 t22) (mul (raise 3 t23) (raise 3 t24)))) (by decide) rfl
      · exact finish 10 ⟨0,0,0,0,0,0,0,104⟩ hu
            (mul (mul (raise 44 v3) (mul (raise 7 v5) (raise 3 v17))) (mul (raise 52 t22) (mul (raise 8 t23) (raise 21 t24)))) (by decide) rfl
      · rcases c11 with t25|t25|t25|t25
        · rcases c12 with t26|t26
          · rcases c5 with t27|t27|t27|t27
            · exact finish 169 ⟨0,0,0,0,0,0,0,0⟩ hu
                  (mul (mul (raise 288 v16) (mul (raise 116 v17) (raise 37 v21))) (mul (mul (raise 282 t23) (raise 427 t24)) (mul (raise 178 t26) (raise 209 t27)))) (by decide) rfl
            · exact finish 2 ⟨0,0,0,0,0,0,0,14⟩ hu
                  (mul (mul (raise 5 v17) (mul (raise 2 t22) t24)) (mul (raise 3 t25) (mul (raise 2 t26) (raise 4 t27)))) (by decide) rfl
            · exact finish 4 ⟨0,0,0,0,0,0,0,56⟩ hu
                  (mul (mul v5 (mul (raise 10 v17) (raise 5 v18))) (mul (raise 8 t22) (mul (raise 3 t23) (raise 6 t27)))) (by decide) rfl
            · exact finish 4 ⟨0,0,0,0,0,0,0,63⟩ hu
                  (mul (mul v5 (mul (raise 6 v17) t22)) (mul t23 (mul (raise 11 t25) (raise 8 t27)))) (by decide) rfl
          · rcases c5 with t27|t27|t27|t27
            · exact finish 4311 ⟨0,0,0,0,0,0,0,0⟩ hu
                  (mul (mul (raise 76 v6) (mul (raise 5710 v16) (raise 6374 t23))) (mul (mul (raise 8964 t24) (raise 7834 t25)) (mul (raise 3885 t26) (raise 4549 t27)))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,0,0,0,5⟩ hu
                  (mul (mul v17 t22) (mul (raise 3 t25) (mul t26 (raise 2 t27)))) (by decide) rfl
            · exact finish 4 ⟨0,0,0,0,0,0,0,56⟩ hu
                  (mul (mul v5 (mul (raise 10 v17) (raise 5 v18))) (mul (raise 8 t22) (mul (raise 3 t23) (raise 6 t27)))) (by decide) rfl
            · exact finish 4 ⟨0,0,0,0,0,0,0,63⟩ hu
                  (mul (mul v5 (mul (raise 6 v17) t22)) (mul t23 (mul (raise 11 t25) (raise 8 t27)))) (by decide) rfl
        · exact finish 37 ⟨0,0,0,0,0,0,0,941⟩ hu
              (mul (mul (raise 14 v5) (raise 3 v6)) (mul (raise 14 v13) (mul (raise 98 t22) (raise 245 t25)))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,0,0,71⟩ hu
              (mul (mul (raise 4 v5) (mul (raise 10 v17) (raise 8 v18))) (mul (raise 11 t22) (mul (raise 3 t23) (raise 9 t25)))) (by decide) rfl
        · exact finish 37 ⟨0,0,0,0,0,0,0,1186⟩ hu
              (mul (mul (raise 259 v5) (raise 3 v6)) (mul (raise 14 v13) (mul (raise 98 t22) (raise 245 t25)))) (by decide) rfl
      · exact finish 4 ⟨0,0,0,0,0,0,0,91⟩ hu
            (mul (mul v2 (mul (raise 4 v5) (raise 10 v17))) (mul (raise 8 v18) (mul (raise 3 t23) (raise 5 t24)))) (by decide) rfl
      · exact finish 9318 ⟨0,0,0,0,0,0,0,0⟩ hu
            (mul (mul (raise 82 v6) (mul (raise 6113 v15) (raise 15333 v16))) (mul (mul (raise 4178 v18) (raise 17564 v21)) (mul (raise 17132 t23) (raise 14827 t24)))) (by decide) rfl
      · exact finish 128 ⟨0,0,0,0,0,0,0,2526⟩ hu
            (mul (mul (raise 23 v5) (mul (raise 14 v13) (raise 320 v17))) (mul (raise 291 v18) (mul (raise 131 t23) (raise 260 t24)))) (by decide) rfl
  · rcases c9 with t23|t23
    · exact finish 17 ⟨0,0,0,0,0,0,0,190⟩ hu
          (mul (mul (raise 119 v5) v6) (mul (raise 7 v20) (raise 98 t23))) (by decide) rfl
    · rcases c2 with t24|t24
      · rcases c11 with t25|t25|t25|t25
        · rcases c3 with t26|t26
          · rcases c4 with t27|t27|t27|t27|t27|t27|t27|t27|t27|t27|t27|t27|t27|t27|t27
            · exact finish 2 ⟨0,0,0,0,0,0,0,30⟩ hu
                  (mul (mul (raise 5 v17) (raise 4 t22)) (mul (raise 6 t25) (mul (raise 3 t26) (raise 3 t27)))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,0,0,0,16⟩ hu
                  (mul (mul (raise 2 v17) (raise 2 t22)) (mul t23 (mul (raise 2 t25) t27))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,0,0,0,11⟩ hu
                  (mul (mul (raise 2 v17) (mul t22 t23)) (mul (raise 3 t25) (mul t26 t27))) (by decide) rfl
            · exact finish 16 ⟨0,0,0,0,0,0,0,246⟩ hu
                  (mul (mul (raise 12 v5) (mul (raise 37 v17) (raise 14 t22))) (mul (raise 6 t23) (mul (raise 21 t26) (raise 15 t27)))) (by decide) rfl
            · exact finish 12 ⟨0,0,0,0,0,0,0,257⟩ hu
                  (mul (mul (raise 17 v5) (mul (raise 2 v13) (raise 30 v17))) (mul (raise 15 t22) (mul (raise 9 t25) (raise 14 t27)))) (by decide) rfl
            · exact finish 30 ⟨0,0,0,0,0,0,0,881⟩ hu
                  (mul (mul (raise 47 v2) (mul (raise 60 v5) (raise 6 v13))) (mul (raise 40 v17) (mul (raise 40 t26) (raise 35 t27)))) (by decide) rfl
            · exact finish 4 ⟨0,0,0,0,0,0,0,66⟩ hu
                  (mul (mul (raise 7 v17) (raise 2 t22)) (mul (raise 12 t25) (mul (raise 3 t26) (raise 3 t27)))) (by decide) rfl
            · exact finish 2 ⟨0,0,0,0,0,0,0,24⟩ hu
                  (mul (mul (raise 5 v17) t22) (mul (raise 3 t26) (raise 3 t27))) (by decide) rfl
            · exact finish 58 ⟨0,0,0,0,0,0,0,1517⟩ hu
                  (mul (mul (raise 46 v5) (mul (raise 16 v13) (raise 11 t24))) (mul (raise 37 t25) (mul (raise 11 t26) (raise 145 t27)))) (by decide) rfl
            · exact finish 10 ⟨0,0,0,0,0,0,0,162⟩ hu
                  (mul (mul (raise 6 v2) (mul (raise 13 v5) (raise 22 v17))) (mul (raise 6 t23) (mul (raise 12 t26) (raise 11 t27)))) (by decide) rfl
            · exact finish 4 ⟨0,0,0,0,0,0,0,92⟩ hu
                  (mul (mul (raise 9 v5) (raise 4 v10)) (mul (raise 10 v17) (mul (raise 4 t25) (raise 5 t27)))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,0,1,0,29⟩ hu
                  (mul (mul (raise 4 v5) v9) (mul (raise 2 v17) t27)) (by decide) rfl
            · exact finish 10 ⟨0,0,0,0,0,0,0,171⟩ hu
                  (mul (mul (raise 7 v5) (mul (raise 14 v17) (raise 4 t23))) (mul (raise 28 t25) (mul (raise 4 t26) (raise 9 t27)))) (by decide) rfl
            · exact finish 2 ⟨0,0,0,0,0,0,0,27⟩ hu
                  (mul (mul (raise 4 v17) (mul (raise 2 t22) (raise 2 t23))) (mul (raise 3 t25) (mul (raise 2 t26) t27))) (by decide) rfl
            · exact finish 2 ⟨0,0,0,0,0,0,0,44⟩ hu
                  (mul (mul (raise 2 v3) (raise 4 v5)) (mul (raise 2 t23) (mul t25 (raise 3 t27)))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,0,0,0,30⟩ hu
                (mul (mul (raise 5 v17) (raise 4 t22)) (mul (raise 6 t25) (raise 3 t26))) (by decide) rfl
        · exact finish 17 ⟨0,0,0,0,0,0,0,386⟩ hu
              (mul (mul (raise 21 v5) v6) (mul (raise 7 v20) (raise 98 t25))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,3,0,12⟩ hu
              (mul (mul (raise 3 v5) (raise 3 v9)) (mul (raise 4 v17) (mul (raise 2 t22) (raise 6 t25)))) (by decide) rfl
        · exact finish 17 ⟨0,0,0,0,0,0,0,484⟩ hu
              (mul (mul (raise 119 v5) v6) (mul (raise 7 v20) (raise 98 t25))) (by decide) rfl
      · rcases c11 with t25|t25|t25|t25
        · exact finish 10 ⟨0,0,0,0,0,0,0,159⟩ hu
              (mul (mul (raise 3 v5) (mul (raise 22 v17) (raise 23 t22))) (mul (raise 6 t23) (mul (raise 6 t24) (raise 21 t25)))) (by decide) rfl
        · exact finish 17 ⟨0,0,0,0,0,0,0,386⟩ hu
              (mul (mul (raise 21 v5) v6) (mul (raise 7 v20) (raise 98 t25))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,0,0,87⟩ hu
              (mul (mul (raise 3 v2) (mul (raise 12 v5) (raise 10 v17))) (mul (raise 8 t22) (mul (raise 3 t24) (raise 12 t25)))) (by decide) rfl
        · exact finish 17 ⟨0,0,0,0,0,0,0,484⟩ hu
              (mul (mul (raise 119 v5) v6) (mul (raise 7 v20) (raise 98 t25))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_c_cc31 {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v2 : R ≤ b^2*2)
    (v3 : H ≤ D)
    (v5 : X*R*2^2 ≤ D*E)
    (v6 : a^8*b^43 ≤ H^20*E^20)
    (v9 : a^2*b ≤ E)
    (v10 : 2^3 ≤ a)
    (v13 : b^9*2^33 ≤ R^7)
    (v15 : D*E ≤ R^2*2)
    (v16 : R^2*H^2*E ≤ b^6*D*2^9)
    (v17 : R*H^2*E ≤ b^4*D*2^4)
    (v18 : X^3 ≤ D*E)
    (v20 : H*E ≤ a^6*2^6)
    (v21 : X^3*H ≤ a^5*D*2^6)
    (c1 : R ≤ a*b*2^3 ∨
      X^2 ≤ a*b*2^3)
    (c2 : a^4*b^2*X ≤ D^2*E^2*2^2 ∨
      a^4*b^2*R ≤ D^2*E^2*2^2)
    (c3 : a^2*X^2 ≤ D*E*2^2 ∨
      a^2*R ≤ D*E*2^2)
    (c4 : R ≤ X^2 ∨
      a^2*b*X ≤ D*E ∨
      D*E ≤ b*R*2^4 ∨
      b^2*X^2*R^3 ≤ a^4*D^2*E^2*2^10 ∨
      X^2*R^3 ≤ D^2*E^2*2^10 ∨
      X^2*R^3*H^2 ≤ a^4*b^2*D^2*2^10 ∨
      X^2*R^3*H^2 ≤ b^6*D^2*2^10 ∨
      b*X^2*R^3 ≤ a^3*D^2*E^2*2^9 ∨
      X^2*R^3*H^2 ≤ a*b^5*D^2*2^9 ∨
      b^2*X^3*R ≤ a^4*D*E*2^10 ∨
      X^3*R ≤ D*E*2^10 ∨
      X^3*R*H^2*E ≤ a^4*b^2*D*2^11 ∨
      X^3*R*H^2*E ≤ b^6*D*2^11 ∨
      b*X^3*R ≤ a^3*D*E*2^9 ∨
      X^3*R*H^2*E ≤ a*b^5*D*2^10)
    (c5 : R ≤ X ∨
      a*X^2*R ≤ b*D*E*2^6 ∨
      b*X^2*R ≤ a^2*D*E*2^6 ∨
      X^2*R*H ≤ b^3*D*2^6)
    (c6 : X^3 ≤ a^4*2^6 ∨
      X^3 ≤ b^2*2^6 ∨
      X^3 ≤ a^3*b*2^6 ∨
      R^2 ≤ a^4*2^6 ∨
      R^2 ≤ b^2*2^6 ∨
      R^2 ≤ a^3*b*2^6)
    (c9 : H*E ≤ b^2*2^7 ∨
      R^3*H ≤ b^2*D^2*E*2^6)
    (c11 : b*X*R ≤ a*D*E*2^2 ∨
      X*R*H ≤ b^2*D*2^3 ∨
      b ≤ a*2^2 ∨
      H*E ≤ b^2*2^4)
    (c12 : b^3 ≤ D*E*2^2 ∨
      H^3*E^2 ≤ b^5*D*2^10) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*D^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_c_cc31_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v2 v3 v5 v6 v9 v10 v13 v15 v16 v17 v18 v20 v21 c1 c2 c3 c4 c5 c6 c9 c11 c12
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 4000000 in
private lemma tail_c_cc41_coeff (hu : ∀ r, 0 < val u r)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v2 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩)
    (v5 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (v10 : cmp u ⟨0,0,0,0,0,0,0,3⟩ ⟨1,0,0,0,0,0,0,0⟩)
    (v13 : cmp u ⟨0,9,0,0,0,0,0,33⟩ ⟨0,0,0,7,0,0,0,0⟩)
    (v17 : cmp u ⟨0,0,0,1,0,2,1,0⟩ ⟨0,4,0,0,1,0,0,4⟩)
    (v18 : cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (c7 : cmp u ⟨0,1,0,1,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,1⟩ ∨
      cmp u ⟨0,0,0,1,0,1,0,0⟩ ⟨0,1,0,0,1,0,0,2⟩)
    (c9 : cmp u ⟨0,0,0,0,0,1,1,0⟩ ⟨0,2,0,0,0,0,0,7⟩ ∨
      cmp u ⟨0,0,0,3,0,1,0,0⟩ ⟨0,2,0,0,2,0,1,6⟩)
    (c11 : cmp u ⟨0,1,1,1,0,0,0,0⟩ ⟨1,0,0,0,1,0,1,2⟩ ∨
      cmp u ⟨0,0,1,1,0,1,0,0⟩ ⟨0,2,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,1,0,0,0,0,0,0⟩ ⟨1,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,0,0,0,0,1,1,0⟩ ⟨0,2,0,0,0,0,0,4⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨2,9,0,0,7,0,2,40⟩ := by
  rcases c7 with t19|t19
  · rcases c9 with t20|t20
    · exact finish 1 ⟨0,0,0,0,0,0,0,15⟩ hu
          (mul (mul v1 (raise 6 v5)) (mul t19 (raise 5 t20))) (by decide) rfl
    · rcases c11 with t21|t21|t21|t21
      · exact finish 6 ⟨0,0,0,0,0,0,0,141⟩ hu
            (mul (mul (raise 3 v2) (mul (raise 2 v5) (raise 13 v17))) (mul (raise 7 v18) (mul (raise 4 t20) (raise 12 t21)))) (by decide) rfl
      · exact finish 1 ⟨0,0,0,0,0,0,0,25⟩ hu
            (mul (mul v1 v5) (mul t19 (raise 5 t21))) (by decide) rfl
      · exact finish 6 ⟨0,0,0,0,0,0,0,165⟩ hu
            (mul (mul (raise 3 v2) (mul (raise 14 v5) (raise 13 v17))) (mul (raise 7 v18) (mul (raise 4 t20) (raise 12 t21)))) (by decide) rfl
      · exact finish 1 ⟨0,0,0,0,0,0,0,30⟩ hu
            (mul (mul v1 (raise 6 v5)) (mul t19 (raise 5 t21))) (by decide) rfl
  · exact finish 15 ⟨0,0,0,0,0,0,0,577⟩ hu
        (mul (mul (raise 39 v2) (mul (raise 5 v5) (raise 30 v10))) (mul (raise 2 v13) (mul (raise 25 v18) (raise 75 t19)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_c_cc41 {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v1 : X ≤ a^2*2)
    (v2 : R ≤ b^2*2)
    (v5 : X*R*2^2 ≤ D*E)
    (v10 : 2^3 ≤ a)
    (v13 : b^9*2^33 ≤ R^7)
    (v17 : R*H^2*E ≤ b^4*D*2^4)
    (v18 : X^4 ≤ D*E)
    (c7 : b*R ≤ D*E*2 ∨
      R*H ≤ b*D*2^2)
    (c9 : H*E ≤ b^2*2^7 ∨
      R^3*H ≤ b^2*D^2*E*2^6)
    (c11 : b*X*R ≤ a*D*E*2^2 ∨
      X*R*H ≤ b^2*D*2^3 ∨
      b ≤ a*2^2 ∨
      H*E ≤ b^2*2^4) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*D^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_c_cc41_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v1 v2 v5 v10 v13 v17 v18 c7 c9 c11
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 4000000 in
private lemma tail_c_cc12_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v2 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩)
    (v5 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (v9 : cmp u ⟨2,1,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,0⟩)
    (v19 : cmp u ⟨0,0,0,0,0,1,1,0⟩ ⟨2,0,0,0,0,0,0,4⟩)
    (v20 : cmp u ⟨0,0,1,0,0,1,0,0⟩ ⟨1,0,0,0,1,0,0,4⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨2,9,0,0,7,0,2,40⟩ := by
  exact finish 7 ⟨0,0,0,0,0,31,0,0⟩ hu
      (mul (mul (raise 18 v0) (mul (raise 38 v2) (raise 11 v5))) (mul (raise 31 v9) (mul (raise 28 v19) (raise 38 v20)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_c_cc12 {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v0 : a ≤ b)
    (v2 : R ≤ b^2*2)
    (v5 : X*R*2^2 ≤ D*E)
    (v9 : a^2*b ≤ E)
    (v19 : H*E ≤ a^2*2^4)
    (v20 : X*H ≤ a*D*2^4) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*D^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_c_cc12_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v0 v2 v5 v9 v19 v20
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 4000000 in
private lemma tail_c_cc22_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v3 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v6 : cmp u ⟨8,43,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,20,20,0⟩)
    (v13 : cmp u ⟨0,9,0,0,0,0,0,33⟩ ⟨0,0,0,7,0,0,0,0⟩)
    (v14 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (v15 : cmp u ⟨0,0,0,0,1,0,1,0⟩ ⟨0,0,0,3,0,0,0,1⟩)
    (v16 : cmp u ⟨0,0,0,3,0,2,1,0⟩ ⟨0,10,0,0,1,0,0,11⟩)
    (v18 : cmp u ⟨0,0,0,0,1,0,1,0⟩ ⟨0,0,3,0,0,0,0,1⟩)
    (v19 : cmp u ⟨0,0,0,0,0,1,1,0⟩ ⟨4,0,0,0,0,0,0,5⟩)
    (v20 : cmp u ⟨0,0,2,0,0,1,0,0⟩ ⟨3,0,0,0,1,0,0,5⟩)
    (c0 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    (c2 : cmp u ⟨4,2,1,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,2,2⟩ ∨
      cmp u ⟨4,2,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,2,2⟩)
    (c5 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩ ∨
      cmp u ⟨1,0,2,1,0,0,0,0⟩ ⟨0,1,0,0,1,0,1,6⟩ ∨
      cmp u ⟨0,1,2,1,0,0,0,0⟩ ⟨2,0,0,0,1,0,1,6⟩ ∨
      cmp u ⟨0,0,2,1,0,1,0,0⟩ ⟨0,3,0,0,1,0,0,6⟩)
    (c7 : cmp u ⟨0,1,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,1⟩ ∨
      cmp u ⟨0,0,0,2,0,1,0,0⟩ ⟨0,3,0,0,1,0,0,3⟩)
    (c10 : cmp u ⟨0,2,0,3,0,0,0,0⟩ ⟨0,0,0,0,2,0,2,4⟩ ∨
      cmp u ⟨0,0,0,3,0,2,0,0⟩ ⟨0,4,0,0,2,0,0,8⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨2,9,0,0,7,0,2,40⟩ := by
  rcases c7 with t21|t21
  · rcases c0 with t22|t22
    · exact finish 24 ⟨0,0,0,0,0,0,0,523⟩ hu
          (mul (mul (raise 76 v3) (mul (raise 14 v16) v18)) (mul (raise 16 v20) (mul (raise 63 t21) (raise 139 t22)))) (by decide) rfl
    · exact finish 4 ⟨0,0,0,0,0,0,0,96⟩ hu
          (mul (mul (raise 34 v0) (mul (raise 6 v3) v13)) (mul (raise 14 v20) (mul (raise 8 t21) (raise 19 t22)))) (by decide) rfl
  · rcases c2 with t22|t22
    · rcases c0 with t23|t23
      · rcases c10 with t24|t24
        · exact finish 2 ⟨0,0,0,0,0,0,0,30⟩ hu
              (mul (mul (raise 8 v3) (mul (raise 3 v18) v19)) (mul t21 (mul (raise 23 t23) (raise 4 t24)))) (by decide) rfl
        · rcases c5 with t25|t25|t25|t25
          · exact finish 854 ⟨0,0,0,0,0,0,0,0⟩ hu
                (mul (mul (raise 52 v6) (mul (raise 454 v18) (raise 2184 v19))) (mul (mul (raise 1653 t22) (raise 6976 t23)) (mul (raise 1563 t24) (raise 1289 t25)))) (by decide) rfl
          · exact finish 21 ⟨0,0,0,0,0,0,0,314⟩ hu
                (mul (mul (raise 8 v13) (mul (raise 15 v14) (raise 23 v19))) (mul (raise 47 t23) (mul (raise 41 t24) (raise 50 t25)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,7⟩ hu
                (mul (mul v19 t22) (mul (raise 4 t23) (mul (raise 2 t24) t25))) (by decide) rfl
          · exact finish 6 ⟨0,0,0,0,0,0,0,200⟩ hu
                (mul (mul (raise 5 v13) (mul (raise 25 v14) (raise 10 v18))) (mul (raise 3 v19) (mul (raise 18 t23) (raise 27 t25)))) (by decide) rfl
      · exact finish 96 ⟨0,0,0,0,0,0,0,0⟩ hu
            (mul (mul (raise 30 v3) (mul (raise 125 v15) (raise 47 v16))) (mul (mul (raise 148 v19) (raise 208 v20)) (mul (raise 256 t22) (raise 906 t23)))) (by decide) rfl
    · rcases c0 with t23|t23
      · exact finish 2 ⟨0,0,0,0,0,0,0,21⟩ hu
            (mul (mul v3 (mul v14 (raise 5 v19))) (mul (raise 4 t21) (mul (raise 4 t22) (raise 14 t23)))) (by decide) rfl
      · exact finish 160 ⟨0,0,0,0,0,0,0,0⟩ hu
            (mul (mul (raise 66 v3) (mul (raise 339 v15) (raise 65 v16))) (mul (mul (raise 44 v19) (raise 560 v20)) (mul (raise 384 t22) (raise 1558 t23)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_c_cc22 {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v0 : a ≤ b)
    (v3 : H ≤ D)
    (v6 : a^8*b^43 ≤ H^20*E^20)
    (v13 : b^9*2^33 ≤ R^7)
    (v14 : R^2 ≤ D*E)
    (v15 : D*E ≤ R^3*2)
    (v16 : R^3*H^2*E ≤ b^10*D*2^11)
    (v18 : D*E ≤ X^3*2)
    (v19 : H*E ≤ a^4*2^5)
    (v20 : X^2*H ≤ a^3*D*2^5)
    (c0 : X ≤ b*2 ∨
      R ≤ b*2)
    (c2 : a^4*b^2*X ≤ D^2*E^2*2^2 ∨
      a^4*b^2*R ≤ D^2*E^2*2^2)
    (c5 : R ≤ X ∨
      a*X^2*R ≤ b*D*E*2^6 ∨
      b*X^2*R ≤ a^2*D*E*2^6 ∨
      X^2*R*H ≤ b^3*D*2^6)
    (c7 : b*R^2 ≤ D*E*2 ∨
      R^2*H ≤ b^3*D*2^3)
    (c10 : b^2*R^3 ≤ D^2*E^2*2^4 ∨
      R^3*H^2 ≤ b^4*D^2*2^8) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*D^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_c_cc22_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v0 v3 v6 v13 v14 v15 v16 v18 v19 v20 c0 c2 c5 c7 c10
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 4000000 in
private lemma tail_c_cc32_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v6 : cmp u ⟨8,43,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,20,20,0⟩)
    (v13 : cmp u ⟨0,9,0,0,0,0,0,33⟩ ⟨0,0,0,7,0,0,0,0⟩)
    (v14 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (v15 : cmp u ⟨0,0,0,0,1,0,1,0⟩ ⟨0,0,0,3,0,0,0,1⟩)
    (v16 : cmp u ⟨0,0,0,3,0,2,1,0⟩ ⟨0,10,0,0,1,0,0,11⟩)
    (v17 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (v18 : cmp u ⟨0,0,0,0,1,0,1,0⟩ ⟨0,0,4,0,0,0,0,1⟩)
    (v19 : cmp u ⟨0,0,0,0,0,1,1,0⟩ ⟨6,0,0,0,0,0,0,6⟩)
    (v20 : cmp u ⟨0,0,3,0,0,1,0,0⟩ ⟨5,0,0,0,1,0,0,6⟩)
    (c0 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    (c6 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,6⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,6⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨3,1,0,0,0,0,0,6⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,6⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,6⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨3,1,0,0,0,0,0,6⟩)
    (c7 : cmp u ⟨0,1,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,1⟩ ∨
      cmp u ⟨0,0,0,2,0,1,0,0⟩ ⟨0,3,0,0,1,0,0,3⟩)
    (c10 : cmp u ⟨0,2,0,3,0,0,0,0⟩ ⟨0,0,0,0,2,0,2,4⟩ ∨
      cmp u ⟨0,0,0,3,0,2,0,0⟩ ⟨0,4,0,0,2,0,0,8⟩)
    (c12 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩ ∨
      cmp u ⟨1,3,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,1,1,1⟩ ∨
      cmp u ⟨0,1,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,5⟩ ∨
      cmp u ⟨0,0,0,2,0,1,0,0⟩ ⟨1,2,0,0,1,0,0,5⟩ ∨
      cmp u ⟨0,1,3,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,5⟩ ∨
      cmp u ⟨0,0,3,0,0,1,0,0⟩ ⟨1,2,0,0,1,0,0,5⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨2,9,0,0,7,0,2,40⟩ := by
  rcases c7 with t21|t21
  · rcases c0 with t22|t22
    · exact finish 9 ⟨0,0,0,0,0,0,0,255⟩ hu
          (mul (mul (raise 42 v3) (mul (raise 5 v13) (raise 28 v18))) (mul (raise 3 v19) (mul (raise 49 t21) (raise 175 t22)))) (by decide) rfl
    · exact finish 60 ⟨0,0,0,0,0,0,0,1609⟩ hu
          (mul (mul (raise 210 v3) (mul (raise 33 v16) (raise 116 v17))) (mul (raise 24 v20) (mul (raise 37 t21) (raise 247 t22)))) (by decide) rfl
  · rcases c10 with t22|t22
    · rcases c12 with t23|t23|t23|t23|t23|t23
      · rcases c0 with t24|t24
        · exact finish 5 ⟨0,0,0,0,0,0,0,113⟩ hu
              (mul (mul (raise 17 v3) (mul (raise 2 v20) (raise 6 t21))) (mul (raise 5 t22) (mul (raise 8 t23) (raise 37 t24)))) (by decide) rfl
        · exact finish 30 ⟨0,0,0,0,0,0,0,852⟩ hu
              (mul (mul (raise 73 v3) (mul (raise 58 v17) (raise 12 v20))) (mul (raise 65 t21) (mul t22 (raise 77 t24)))) (by decide) rfl
      · rcases c0 with t24|t24
        · rcases c6 with t25|t25|t25|t25|t25|t25
          · exact finish 3 ⟨0,0,0,0,0,0,0,75⟩ hu
                (mul (mul (raise 7 v3) (mul v13 (raise 14 t21))) (mul (raise 6 t23) (mul (raise 12 t24) (raise 3 t25)))) (by decide) rfl
          · exact finish 9 ⟨0,0,0,0,0,0,0,333⟩ hu
                (mul (mul (raise 9 v13) (mul (raise 11 v14) (raise 5 v19))) (mul (raise 52 t21) (mul (raise 12 t23) (raise 21 t25)))) (by decide) rfl
          · exact finish 9 ⟨0,0,0,0,0,0,0,171⟩ hu
                (mul (mul (raise 28 v3) (mul v13 (raise 35 t21))) (mul (raise 18 t23) (mul (raise 27 t24) (raise 12 t25)))) (by decide) rfl
          · exact finish 3 ⟨0,0,0,0,0,0,0,75⟩ hu
                (mul (mul (raise 10 v3) (mul v13 (raise 11 t21))) (mul (raise 6 t23) (mul (raise 21 t24) (raise 3 t25)))) (by decide) rfl
          · exact finish 510 ⟨0,0,0,0,0,0,0,0⟩ hu
                (mul (mul (raise 2110 v3) (mul (raise 1148 v15) (raise 118 v16))) (mul (mul (raise 986 v17) (raise 204 v20)) (mul (raise 650 t22) (raise 2355 t25)))) (by decide) rfl
          · exact finish 9 ⟨0,0,0,0,0,0,0,171⟩ hu
                (mul (mul (raise 40 v3) (mul v13 (raise 23 t21))) (mul (raise 18 t23) (mul (raise 63 t24) (raise 12 t25)))) (by decide) rfl
        · exact finish 45 ⟨0,0,0,0,0,0,0,0⟩ hu
              (mul (mul (raise 265 v3) (mul (raise 112 v15) (raise 57 v16))) (mul (mul (raise 44 v17) (raise 61 v20)) (mul (raise 215 t23) (raise 480 t24)))) (by decide) rfl
      · rcases c0 with t24|t24
        · exact finish 9 ⟨0,0,0,0,0,0,0,255⟩ hu
              (mul (mul (raise 14 v3) (mul (raise 5 v13) (raise 3 v19))) (mul (raise 28 t21) (mul (raise 21 t23) (raise 63 t24)))) (by decide) rfl
        · exact finish 420 ⟨0,0,0,0,0,0,0,0⟩ hu
              (mul (mul (raise 1470 v3) (mul (raise 1461 v15) (raise 231 v16))) (mul (mul (raise 812 v17) (raise 168 v20)) (mul (raise 1720 t23) (raise 3190 t24)))) (by decide) rfl
      · rcases c0 with t24|t24
        · exact finish 1 ⟨0,0,0,0,0,0,0,19⟩ hu
              (mul (mul (raise 3 v3) t22) (mul (raise 2 t23) (raise 7 t24))) (by decide) rfl
        · exact finish 3 ⟨0,0,0,0,0,0,0,68⟩ hu
              (mul (mul (raise 3 v0) (mul (raise 6 v3) v15)) (mul (raise 7 v17) (mul (raise 9 t23) (raise 6 t24)))) (by decide) rfl
      · exact finish 10 ⟨0,0,0,0,0,0,0,267⟩ hu
            (mul (mul (raise 7 v1) (raise 4 v13)) (mul v19 (mul (raise 49 t21) (raise 21 t23)))) (by decide) rfl
      · exact finish 3 ⟨0,0,0,0,0,0,0,55⟩ hu
            (mul (mul v0 (raise 2 v3)) (mul (raise 6 t21) (mul (raise 3 t22) (raise 7 t23)))) (by decide) rfl
    · rcases c12 with t23|t23|t23|t23|t23|t23
      · rcases c0 with t24|t24
        · exact finish 5 ⟨0,0,0,0,0,0,0,99⟩ hu
              (mul (mul v3 (mul (raise 10 v17) (raise 2 v20))) (mul (raise 11 t22) (mul (raise 2 t23) t24))) (by decide) rfl
        · exact finish 5 ⟨0,0,0,0,0,0,0,99⟩ hu
              (mul (mul v3 (mul (raise 10 v17) (raise 2 v20))) (mul (raise 11 t22) (mul t23 t24))) (by decide) rfl
      · rcases c0 with t24|t24
        · exact finish 5 ⟨0,0,0,0,0,0,0,121⟩ hu
              (mul (mul (raise 10 v1) (mul (raise 3 v13) (raise 7 t21))) (mul (raise 14 t22) (mul (raise 10 t23) (raise 25 t24)))) (by decide) rfl
        · exact finish 330 ⟨0,0,0,0,0,0,0,0⟩ hu
              (mul (mul (raise 627 v15) (mul (raise 47 v16) (raise 464 v17))) (mul (mul (raise 306 v20) (raise 1060 t22)) (mul (raise 870 t23) (raise 870 t24)))) (by decide) rfl
      · rcases c0 with t24|t24
        · exact finish 15 ⟨0,0,0,0,0,0,0,481⟩ hu
              (mul (mul (raise 13 v13) (mul (raise 5 v19) (raise 42 t21))) (mul (raise 14 t22) (mul (raise 35 t23) (raise 105 t24)))) (by decide) rfl
        · exact finish 105 ⟨0,0,0,0,0,0,0,0⟩ hu
              (mul (mul (raise 21 v3) (mul (raise 291 v15) (raise 203 v17))) (mul (mul (raise 42 v20) (raise 231 t22)) (mul (raise 298 t23) (raise 319 t24)))) (by decide) rfl
      · rcases c0 with t24|t24
        · exact finish 1 ⟨0,0,0,0,0,0,0,21⟩ hu
              (mul (mul v3 (raise 2 v17)) (mul t22 (mul (raise 2 t23) t24))) (by decide) rfl
        · exact finish 276 ⟨0,0,0,0,0,0,0,5461⟩ hu
              (mul (mul (raise 98 v3) (mul v6 (raise 532 v17))) (mul (raise 112 v20) (mul (raise 595 t22) (raise 147 t24)))) (by decide) rfl
      · exact finish 5 ⟨0,0,0,0,0,0,0,134⟩ hu
            (mul (mul (raise 5 v1) (raise 2 v13)) (mul (raise 23 t21) (mul t22 (raise 10 t23)))) (by decide) rfl
      · exact finish 15 ⟨0,0,0,0,0,0,0,339⟩ hu
            (mul (mul (raise 2 v13) (mul (raise 25 v14) (raise 5 v17))) (mul (raise 3 t21) (mul (raise 21 t22) (raise 30 t23)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_c_cc32 {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v0 : a ≤ b)
    (v1 : X ≤ a^2*2)
    (v3 : H ≤ D)
    (v6 : a^8*b^43 ≤ H^20*E^20)
    (v13 : b^9*2^33 ≤ R^7)
    (v14 : R^2 ≤ D*E)
    (v15 : D*E ≤ R^3*2)
    (v16 : R^3*H^2*E ≤ b^10*D*2^11)
    (v17 : X^3 ≤ D*E)
    (v18 : D*E ≤ X^4*2)
    (v19 : H*E ≤ a^6*2^6)
    (v20 : X^3*H ≤ a^5*D*2^6)
    (c0 : X ≤ b*2 ∨
      R ≤ b*2)
    (c6 : X^3 ≤ a^4*2^6 ∨
      X^3 ≤ b^2*2^6 ∨
      X^3 ≤ a^3*b*2^6 ∨
      R^2 ≤ a^4*2^6 ∨
      R^2 ≤ b^2*2^6 ∨
      R^2 ≤ a^3*b*2^6)
    (c7 : b*R^2 ≤ D*E*2 ∨
      R^2*H ≤ b^3*D*2^3)
    (c10 : b^2*R^3 ≤ D^2*E^2*2^4 ∨
      R^3*H^2 ≤ b^4*D^2*2^8)
    (c12 : R ≤ X ∨
      a*b^3 ≤ H*E*2 ∨
      b*R^2 ≤ D*E*2^5 ∨
      R^2*H ≤ a*b^2*D*2^5 ∨
      b*X^3 ≤ D*E*2^5 ∨
      X^3*H ≤ a*b^2*D*2^5) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*D^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_c_cc32_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v0 v1 v3 v6 v13 v14 v15 v16 v17 v18 v19 v20 c0 c6 c7 c10 c12
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 4000000 in
private lemma tail_c_cc42_coeff (hu : ∀ r, 0 < val u r)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v2 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v6 : cmp u ⟨8,43,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,20,20,0⟩)
    (v10 : cmp u ⟨0,0,0,0,0,0,0,3⟩ ⟨1,0,0,0,0,0,0,0⟩)
    (v12 : cmp u ⟨0,1,0,0,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,1⟩)
    (v13 : cmp u ⟨0,9,0,0,0,0,0,33⟩ ⟨0,0,0,7,0,0,0,0⟩)
    (v14 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (v15 : cmp u ⟨0,0,0,0,1,0,1,0⟩ ⟨0,0,0,3,0,0,0,1⟩)
    (v16 : cmp u ⟨0,0,0,3,0,2,1,0⟩ ⟨0,10,0,0,1,0,0,11⟩)
    (v17 : cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (c6 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,6⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,6⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨3,1,0,0,0,0,0,6⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,6⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,6⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨3,1,0,0,0,0,0,6⟩)
    (c7 : cmp u ⟨0,1,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,1⟩ ∨
      cmp u ⟨0,0,0,2,0,1,0,0⟩ ⟨0,3,0,0,1,0,0,3⟩)
    (c8 : cmp u ⟨0,2,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,4⟩ ∨
      cmp u ⟨0,0,0,2,0,2,1,0⟩ ⟨0,8,0,0,1,0,0,9⟩)
    (c9 : cmp u ⟨0,0,0,0,0,1,1,0⟩ ⟨0,4,0,0,0,0,0,8⟩ ∨
      cmp u ⟨0,0,0,5,0,1,0,0⟩ ⟨0,4,0,0,2,0,1,7⟩)
    (c11 : cmp u ⟨0,1,1,2,0,0,0,0⟩ ⟨1,0,0,0,1,0,1,2⟩ ∨
      cmp u ⟨0,0,1,2,0,1,0,0⟩ ⟨0,4,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,1,0,0,0,0,0,0⟩ ⟨1,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,0,0,0,0,1,1,0⟩ ⟨0,4,0,0,0,0,0,5⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨2,9,0,0,7,0,2,40⟩ := by
  rcases c7 with t18|t18
  · rcases c6 with t19|t19|t19|t19|t19|t19
    · rcases c9 with t20|t20
      · exact finish 24 ⟨0,0,0,0,0,0,0,420⟩ hu
            (mul (mul (raise 59 v3) (mul (raise 16 v16) (raise 33 v17))) (mul (raise 60 t18) (mul (raise 12 t19) (raise 29 t20)))) (by decide) rfl
      · rcases c8 with t21|t21
        · exact finish 88 ⟨0,0,0,0,0,0,0,2022⟩ hu
              (mul (mul (raise 120 v3) (mul (raise 42 v13) (raise 160 v16))) (mul (raise 121 v17) (mul (raise 44 t19) (raise 215 t21)))) (by decide) rfl
        · rcases c11 with t22|t22|t22|t22
          · exact finish 84 ⟨0,0,0,0,0,0,0,2051⟩ hu
                (mul (mul (raise 180 v3) (mul (raise 4 v13) (raise 105 v17))) (mul (raise 10 t20) (mul (raise 115 t21) (raise 168 t22)))) (by decide) rfl
          · exact finish 6 ⟨0,0,0,0,0,0,0,244⟩ hu
                (mul (mul (raise 5 v3) (mul (raise 4 v13) (raise 2 v17))) (mul (raise 10 t18) (mul (raise 3 t19) (raise 25 t22)))) (by decide) rfl
          · exact finish 16 ⟨0,0,0,0,0,0,0,359⟩ hu
                (mul (mul (raise 40 v3) (mul (raise 25 v17) (raise 4 t19))) (mul (raise 18 t20) (mul (raise 11 t21) (raise 16 t22)))) (by decide) rfl
          · exact finish 8 ⟨0,0,0,0,0,0,0,216⟩ hu
                (mul (mul (raise 5 v13) (mul (raise 11 v17) (raise 43 t18))) (mul (raise 4 t19) (mul t20 (raise 39 t22)))) (by decide) rfl
    · exact finish 15 ⟨0,0,0,0,0,0,0,431⟩ hu
          (mul (mul (raise 52 v2) (mul (raise 75 v3) (raise 30 v10))) (mul v13 (mul (raise 30 t18) (raise 35 t19)))) (by decide) rfl
    · rcases c9 with t20|t20
      · exact finish 36 ⟨0,0,0,0,0,0,0,588⟩ hu
            (mul (mul (raise 91 v3) (mul (raise 20 v16) (raise 45 v17))) (mul (raise 96 t18) (mul (raise 24 t19) (raise 49 t20)))) (by decide) rfl
      · rcases c8 with t21|t21
        · exact finish 132 ⟨0,0,0,0,0,0,0,2922⟩ hu
              (mul (mul (raise 196 v3) (mul (raise 62 v13) (raise 232 v16))) (mul (raise 165 v17) (mul (raise 88 t19) (raise 331 t21)))) (by decide) rfl
        · rcases c11 with t22|t22|t22|t22
          · exact finish 84 ⟨0,0,0,0,0,0,0,2051⟩ hu
                (mul (mul (raise 180 v3) (mul (raise 4 v13) (raise 105 v17))) (mul (raise 10 t20) (mul (raise 115 t21) (raise 168 t22)))) (by decide) rfl
          · exact finish 45 ⟨0,0,0,0,0,0,0,1693⟩ hu
                (mul (mul (raise 56 v3) (mul (raise 25 v13) (raise 14 v17))) (mul (raise 76 t18) (mul (raise 30 t19) (raise 169 t22)))) (by decide) rfl
          · exact finish 16 ⟨0,0,0,0,0,0,0,351⟩ hu
                (mul (mul (raise 40 v3) (mul (raise 25 v17) (raise 4 t19))) (mul (raise 18 t20) (mul (raise 11 t21) (raise 20 t22)))) (by decide) rfl
          · exact finish 36 ⟨0,0,0,0,0,0,0,915⟩ hu
                (mul (mul (raise 11 v3) (mul (raise 20 v13) (raise 45 v17))) (mul (raise 196 t18) (mul (raise 24 t19) (raise 169 t22)))) (by decide) rfl
    · rcases c9 with t20|t20
      · exact finish 12 ⟨0,0,0,0,0,0,0,228⟩ hu
            (mul (mul (raise 31 v3) (mul (raise 8 v16) (raise 21 v17))) (mul (raise 24 t18) (mul (raise 6 t19) (raise 13 t20)))) (by decide) rfl
      · rcases c8 with t21|t21
        · exact finish 44 ⟨0,0,0,0,0,0,0,1026⟩ hu
              (mul (mul (raise 84 v3) (mul (raise 14 v13) (raise 68 v16))) (mul (raise 77 v17) (mul (raise 22 t19) (raise 79 t21)))) (by decide) rfl
        · rcases c11 with t22|t22|t22|t22
          · exact finish 84 ⟨0,0,0,0,0,0,0,2051⟩ hu
                (mul (mul (raise 180 v3) (mul (raise 4 v13) (raise 105 v17))) (mul (raise 10 t20) (mul (raise 115 t21) (raise 168 t22)))) (by decide) rfl
          · exact finish 30 ⟨0,0,0,0,0,0,0,1244⟩ hu
                (mul (mul (raise 28 v3) (mul (raise 20 v13) (raise 22 v17))) (mul (raise 38 t18) (mul (raise 15 t19) (raise 122 t22)))) (by decide) rfl
          · exact finish 4 ⟨0,0,0,0,0,0,0,91⟩ hu
                (mul (mul (raise 10 v3) (mul (raise 7 v17) t19)) (mul (raise 4 t20) (mul (raise 3 t21) (raise 4 t22)))) (by decide) rfl
          · exact finish 20 ⟨0,0,0,0,0,0,0,564⟩ hu
                (mul (mul (raise 13 v13) (mul (raise 35 v17) (raise 103 t18))) (mul (raise 10 t19) (mul t20 (raise 99 t22)))) (by decide) rfl
    · exact finish 1856 ⟨0,0,0,0,0,0,0,0⟩ hu
          (mul (mul (raise 12314 v3) (mul (raise 220 v6) (raise 1368 v12))) (mul (mul (raise 3253 v15) (raise 683 v16)) (mul (raise 3248 v17) (raise 10351 t19)))) (by decide) rfl
    · rcases c9 with t20|t20
      · exact finish 36 ⟨0,0,0,0,0,0,0,660⟩ hu
            (mul (mul (raise 97 v3) (mul (raise 20 v16) (raise 63 v17))) (mul (raise 72 t18) (mul (raise 24 t19) (raise 43 t20)))) (by decide) rfl
      · rcases c8 with t21|t21
        · exact finish 132 ⟨0,0,0,0,0,0,0,2982⟩ hu
              (mul (mul (raise 292 v3) (mul (raise 34 v13) (raise 184 v16))) (mul (raise 231 v17) (mul (raise 88 t19) (raise 217 t21)))) (by decide) rfl
        · rcases c11 with t22|t22|t22|t22
          · exact finish 84 ⟨0,0,0,0,0,0,0,2051⟩ hu
                (mul (mul (raise 180 v3) (mul (raise 4 v13) (raise 105 v17))) (mul (raise 10 t20) (mul (raise 115 t21) (raise 168 t22)))) (by decide) rfl
          · exact finish 45 ⟨0,0,0,0,0,0,0,1741⟩ hu
                (mul (mul (raise 62 v3) (mul (raise 25 v13) (raise 38 v17))) (mul (raise 52 t18) (mul (raise 30 t19) (raise 163 t22)))) (by decide) rfl
          · exact finish 4 ⟨0,0,0,0,0,0,0,89⟩ hu
                (mul (mul (raise 10 v3) (mul (raise 7 v17) t19)) (mul (raise 4 t20) (mul (raise 3 t21) (raise 5 t22)))) (by decide) rfl
          · exact finish 36 ⟨0,0,0,0,0,0,0,969⟩ hu
                (mul (mul (raise 17 v3) (mul (raise 20 v13) (raise 63 v17))) (mul (raise 172 t18) (mul (raise 24 t19) (raise 163 t22)))) (by decide) rfl
  · exact finish 2 ⟨0,0,0,0,0,0,0,60⟩ hu
        (mul (mul (raise 2 v1) (raise 4 v3)) (mul v14 (mul (raise 3 v17) (raise 6 t18)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_c_cc42 {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v1 : X ≤ a^2*2)
    (v2 : R ≤ b^2*2)
    (v3 : H ≤ D)
    (v6 : a^8*b^43 ≤ H^20*E^20)
    (v10 : 2^3 ≤ a)
    (v12 : b ≤ a^4*2)
    (v13 : b^9*2^33 ≤ R^7)
    (v14 : R^2 ≤ D*E)
    (v15 : D*E ≤ R^3*2)
    (v16 : R^3*H^2*E ≤ b^10*D*2^11)
    (v17 : X^4 ≤ D*E)
    (c6 : X^3 ≤ a^4*2^6 ∨
      X^3 ≤ b^2*2^6 ∨
      X^3 ≤ a^3*b*2^6 ∨
      R^2 ≤ a^4*2^6 ∨
      R^2 ≤ b^2*2^6 ∨
      R^2 ≤ a^3*b*2^6)
    (c7 : b*R^2 ≤ D*E*2 ∨
      R^2*H ≤ b^3*D*2^3)
    (c8 : b^2*R^2 ≤ D*E*2^4 ∨
      R^2*H^2*E ≤ b^8*D*2^9)
    (c9 : H*E ≤ b^4*2^8 ∨
      R^5*H ≤ b^4*D^2*E*2^7)
    (c11 : b*X*R^2 ≤ a*D*E*2^2 ∨
      X*R^2*H ≤ b^4*D*2^4 ∨
      b ≤ a*2^2 ∨
      H*E ≤ b^4*2^5) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*D^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_c_cc42_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v1 v2 v3 v6 v10 v12 v13 v14 v15 v16 v17 c6 c7 c8 c9 c11
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 4000000 in
private lemma tail_c_cc13_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v2 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩)
    (v9 : cmp u ⟨2,1,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,0⟩)
    (v14 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (v17 : cmp u ⟨0,0,0,0,0,1,1,0⟩ ⟨2,0,0,0,0,0,0,4⟩)
    (v18 : cmp u ⟨0,0,1,0,0,1,0,0⟩ ⟨1,0,0,0,1,0,0,4⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨2,9,0,0,7,0,2,40⟩ := by
  exact finish 14 ⟨0,0,0,0,0,51,0,0⟩ hu
      (mul (mul (raise 47 v0) (mul (raise 11 v1) (raise 65 v2))) (mul (mul (raise 51 v9) (raise 11 v14)) (mul (raise 34 v17) (raise 87 v18)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_c_cc13 {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v0 : a ≤ b)
    (v1 : X ≤ a^2*2)
    (v2 : R ≤ b^2*2)
    (v9 : a^2*b ≤ E)
    (v14 : R^3 ≤ D*E)
    (v17 : H*E ≤ a^2*2^4)
    (v18 : X*H ≤ a*D*2^4) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*D^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_c_cc13_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v0 v1 v2 v9 v14 v17 v18
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 4000000 in
private lemma tail_c_cc23_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v3 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v9 : cmp u ⟨2,1,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,0⟩)
    (v13 : cmp u ⟨0,9,0,0,0,0,0,33⟩ ⟨0,0,0,7,0,0,0,0⟩)
    (v14 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (v16 : cmp u ⟨0,0,0,0,1,0,1,0⟩ ⟨0,0,3,0,0,0,0,1⟩)
    (v18 : cmp u ⟨0,0,2,0,0,1,0,0⟩ ⟨3,0,0,0,1,0,0,5⟩)
    (c0 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨2,9,0,0,7,0,2,40⟩ := by
  rcases c0 with t19|t19
  · exact finish 3 ⟨0,0,0,0,0,0,0,68⟩ hu
        (mul (mul (raise 21 v0) (mul (raise 6 v3) (raise 7 v14))) (mul v16 (mul (raise 9 v18) (raise 6 t19)))) (by decide) rfl
  · exact finish 4 ⟨0,0,0,0,8,0,0,88⟩ hu
        (mul (mul (raise 18 v0) (mul (raise 6 v3) (raise 8 v9))) (mul v13 (mul (raise 14 v18) (raise 35 t19)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_c_cc23 {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v0 : a ≤ b)
    (v3 : H ≤ D)
    (v9 : a^2*b ≤ E)
    (v13 : b^9*2^33 ≤ R^7)
    (v14 : R^3 ≤ D*E)
    (v16 : D*E ≤ X^3*2)
    (v18 : X^2*H ≤ a^3*D*2^5)
    (c0 : X ≤ b*2 ∨
      R ≤ b*2) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*D^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_c_cc23_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v0 v3 v9 v13 v14 v16 v18 c0
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 4000000 in
private lemma tail_c_cc33_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v3 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v9 : cmp u ⟨2,1,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,0⟩)
    (v13 : cmp u ⟨0,9,0,0,0,0,0,33⟩ ⟨0,0,0,7,0,0,0,0⟩)
    (v14 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (v15 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (v16 : cmp u ⟨0,0,0,0,1,0,1,0⟩ ⟨0,0,4,0,0,0,0,1⟩)
    (v17 : cmp u ⟨0,0,0,0,0,1,1,0⟩ ⟨6,0,0,0,0,0,0,6⟩)
    (v18 : cmp u ⟨0,0,3,0,0,1,0,0⟩ ⟨5,0,0,0,1,0,0,6⟩)
    (c0 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨2,9,0,0,7,0,2,40⟩ := by
  rcases c0 with t19|t19
  · exact finish 3 ⟨0,0,0,0,0,0,0,477⟩ hu
        (mul (mul (raise 14 v3) (mul (raise 18 v13) (raise 49 v14))) (mul (raise 42 v16) (mul v17 (raise 189 t19)))) (by decide) rfl
  · exact finish 6 ⟨0,0,0,0,7,0,0,144⟩ hu
        (mul (mul (raise 19 v0) (mul (raise 21 v3) (raise 7 v9))) (mul (raise 5 v15) (mul (raise 9 v18) (raise 42 t19)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_c_cc33 {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v0 : a ≤ b)
    (v3 : H ≤ D)
    (v9 : a^2*b ≤ E)
    (v13 : b^9*2^33 ≤ R^7)
    (v14 : R^3 ≤ D*E)
    (v15 : X^3 ≤ D*E)
    (v16 : D*E ≤ X^4*2)
    (v17 : H*E ≤ a^6*2^6)
    (v18 : X^3*H ≤ a^5*D*2^6)
    (c0 : X ≤ b*2 ∨
      R ≤ b*2) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*D^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_c_cc33_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v0 v3 v9 v13 v14 v15 v16 v17 v18 c0
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 4000000 in
private lemma tail_c_cc43_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v2 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v6 : cmp u ⟨8,43,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,20,20,0⟩)
    (v9 : cmp u ⟨2,1,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,0⟩)
    (v10 : cmp u ⟨0,0,0,0,0,0,0,3⟩ ⟨1,0,0,0,0,0,0,0⟩)
    (v13 : cmp u ⟨0,9,0,0,0,0,0,33⟩ ⟨0,0,0,7,0,0,0,0⟩)
    (v14 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (v15 : cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (c0 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    (c6 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,6⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,6⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨3,1,0,0,0,0,0,6⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,6⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,6⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨3,1,0,0,0,0,0,6⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨2,9,0,0,7,0,2,40⟩ := by
  rcases c6 with t16|t16|t16|t16|t16|t16
  · rcases c0 with t17|t17
    · exact finish 10 ⟨0,0,0,0,0,0,0,383⟩ hu
          (mul (mul (raise 31 v2) (mul (raise 50 v3) (raise 3 v13))) (mul (raise 20 v14) (mul (raise 5 t16) (raise 55 t17)))) (by decide) rfl
    · exact finish 3 ⟨0,0,0,0,6,0,0,57⟩ hu
          (mul (mul (raise 10 v0) (mul (raise 2 v2) (raise 15 v3))) (mul (raise 6 v9) (mul (raise 7 t16) (raise 19 t17)))) (by decide) rfl
  · exact finish 15 ⟨0,0,0,0,0,0,0,647⟩ hu
        (mul (mul (raise 64 v2) (mul (raise 75 v3) (raise 30 v10))) (mul (raise 7 v13) (mul (raise 30 v14) (raise 35 t16)))) (by decide) rfl
  · rcases c0 with t17|t17
    · exact finish 1 ⟨0,0,0,0,0,0,0,38⟩ hu
          (mul (mul v2 (raise 5 v3)) (mul (raise 2 v10) (mul (raise 2 v14) (raise 7 t17)))) (by decide) rfl
    · exact finish 3 ⟨0,0,0,0,6,0,0,57⟩ hu
          (mul (mul (raise 3 v0) (mul (raise 2 v2) (raise 15 v3))) (mul (raise 6 v9) (mul (raise 7 t16) (raise 19 t17)))) (by decide) rfl
  · rcases c0 with t17|t17
    · exact finish 10 ⟨0,0,0,0,0,0,0,404⟩ hu
          (mul (mul (raise 28 v2) (mul (raise 50 v3) (raise 4 v13))) (mul (raise 20 v14) (mul (raise 5 t16) (raise 70 t17)))) (by decide) rfl
    · exact finish 8 ⟨0,0,0,0,2,0,0,188⟩ hu
          (mul (mul (raise 56 v0) (mul (raise 40 v3) (raise 2 v9))) (mul (raise 14 v15) (mul (raise 19 t16) (raise 18 t17)))) (by decide) rfl
  · exact finish 76 ⟨0,0,0,238,0,0,0,646⟩ hu
        (mul (mul (raise 84 v1) (raise 420 v3)) (mul (raise 2 v6) (mul (raise 112 v15) (raise 385 t16)))) (by decide) rfl
  · rcases c0 with t17|t17
    · exact finish 15 ⟨0,0,0,0,0,0,0,596⟩ hu
          (mul (mul (raise 37 v2) (mul (raise 75 v3) (raise 6 v13))) (mul (raise 30 v14) (mul (raise 10 t16) (raise 105 t17)))) (by decide) rfl
    · exact finish 8 ⟨0,0,0,0,2,0,0,188⟩ hu
          (mul (mul (raise 37 v0) (mul (raise 40 v3) (raise 2 v9))) (mul (raise 14 v15) (mul (raise 19 t16) (raise 18 t17)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_c_cc43 {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v0 : a ≤ b)
    (v1 : X ≤ a^2*2)
    (v2 : R ≤ b^2*2)
    (v3 : H ≤ D)
    (v6 : a^8*b^43 ≤ H^20*E^20)
    (v9 : a^2*b ≤ E)
    (v10 : 2^3 ≤ a)
    (v13 : b^9*2^33 ≤ R^7)
    (v14 : R^3 ≤ D*E)
    (v15 : X^4 ≤ D*E)
    (c0 : X ≤ b*2 ∨
      R ≤ b*2)
    (c6 : X^3 ≤ a^4*2^6 ∨
      X^3 ≤ b^2*2^6 ∨
      X^3 ≤ a^3*b*2^6 ∨
      R^2 ≤ a^4*2^6 ∨
      R^2 ≤ b^2*2^6 ∨
      R^2 ≤ a^3*b*2^6) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*D^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_c_cc43_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v0 v1 v2 v3 v6 v9 v10 v13 v14 v15 c0 c6
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

end PairBudget

namespace SourceTiers

def IndexA (a X H E D : ℕ) : Prop :=
  (H*E ≤ a^2*2^4 ∧
      X*H ≤ a*D*2^4) ∨
  (X^2 ≤ D*E ∧
      D*E ≤ X^3*2 ∧
      H*E ≤ a^4*2^5 ∧
      X^2*H ≤ a^3*D*2^5) ∨
  (X^3 ≤ D*E ∧
      D*E ≤ X^4*2 ∧
      H*E ≤ a^6*2^6 ∧
      X^3*H ≤ a^5*D*2^6) ∨
  (X^4 ≤ D*E)

def IndexB (a b X R H E D : ℕ) : Prop :=
  (D*E ≤ R^2*2 ∧
      R^2*H^2*E ≤ b^6*D*2^9 ∧
      R*H^2*E ≤ b^4*D*2^4 ∧
      (b*R ≤ D*E*2 ∨ R*H ≤ b*D*2^2) ∧
      (H*E ≤ b^2*2^7 ∨ R^3*H ≤ b^2*D^2*E*2^6) ∧
      (b*X*R ≤ a*D*E*2^2 ∨ X*R*H ≤ b^2*D*2^3 ∨ b ≤ a*2^2 ∨ H*E ≤ b^2*2^4) ∧
      (b^3 ≤ D*E*2^2 ∨ H^3*E^2 ≤ b^5*D*2^10)) ∨
  (R^2 ≤ D*E ∧
      D*E ≤ R^3*2 ∧
      R^3*H^2*E ≤ b^10*D*2^11 ∧
      (b*R^2 ≤ D*E*2 ∨ R^2*H ≤ b^3*D*2^3) ∧
      (b^2*R^2 ≤ D*E*2^4 ∨ R^2*H^2*E ≤ b^8*D*2^9) ∧
      (H*E ≤ b^4*2^8 ∨ R^5*H ≤ b^4*D^2*E*2^7) ∧
      (b^2*R^3 ≤ D^2*E^2*2^4 ∨ R^3*H^2 ≤ b^4*D^2*2^8) ∧
      (b*X*R^2 ≤ a*D*E*2^2 ∨ X*R^2*H ≤ b^4*D*2^4 ∨ b ≤ a*2^2 ∨ H*E ≤ b^4*2^5) ∧
      (R ≤ X ∨ a*b^3 ≤ H*E*2 ∨ b*R^2 ≤ D*E*2^5 ∨ R^2*H ≤ a*b^2*D*2^5 ∨ b*X^3 ≤ D*E*2^5 ∨ X^3*H ≤ a*b^2*D*2^5)) ∨
  R^3 ≤ D*E

set_option maxHeartbeats 1300000 in
lemma tail_cc_cost {a b X R H E D : ℕ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < X)
    (hr : 0 < R) (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v0 : a ≤ b)
    (v1 : X ≤ a^2*2)
    (v2 : R ≤ b^2*2)
    (v3 : H ≤ D)
    (v5 : X*R*2^2 ≤ D*E)
    (v6 : a^8*b^43 ≤ H^20*E^20)
    (v9 : a^2*b ≤ E)
    (v10 : 2^3 ≤ a)
    (v11 : 2^2 ≤ D)
    (v12 : b ≤ a^4*2)
    (v13 : b^9*2^33 ≤ R^7)
    (c0 : X ≤ b*2 ∨
      R ≤ b*2)
    (c1 : R ≤ a*b*2^3 ∨
      X^2 ≤ a*b*2^3)
    (c2 : a^4*b^2*X ≤ D^2*E^2*2^2 ∨
      a^4*b^2*R ≤ D^2*E^2*2^2)
    (c3 : a^2*X^2 ≤ D*E*2^2 ∨
      a^2*R ≤ D*E*2^2)
    (c4 : R ≤ X^2 ∨
      a^2*b*X ≤ D*E ∨
      D*E ≤ b*R*2^4 ∨
      b^2*X^2*R^3 ≤ a^4*D^2*E^2*2^10 ∨
      X^2*R^3 ≤ D^2*E^2*2^10 ∨
      X^2*R^3*H^2 ≤ a^4*b^2*D^2*2^10 ∨
      X^2*R^3*H^2 ≤ b^6*D^2*2^10 ∨
      b*X^2*R^3 ≤ a^3*D^2*E^2*2^9 ∨
      X^2*R^3*H^2 ≤ a*b^5*D^2*2^9 ∨
      b^2*X^3*R ≤ a^4*D*E*2^10 ∨
      X^3*R ≤ D*E*2^10 ∨
      X^3*R*H^2*E ≤ a^4*b^2*D*2^11 ∨
      X^3*R*H^2*E ≤ b^6*D*2^11 ∨
      b*X^3*R ≤ a^3*D*E*2^9 ∨
      X^3*R*H^2*E ≤ a*b^5*D*2^10)
    (c5 : R ≤ X ∨
      a*X^2*R ≤ b*D*E*2^6 ∨
      b*X^2*R ≤ a^2*D*E*2^6 ∨
      X^2*R*H ≤ b^3*D*2^6)
    (c6 : X^3 ≤ a^4*2^6 ∨
      X^3 ≤ b^2*2^6 ∨
      X^3 ≤ a^3*b*2^6 ∨
      R^2 ≤ a^4*2^6 ∨
      R^2 ≤ b^2*2^6 ∨
      R^2 ≤ a^3*b*2^6)
    (hA : IndexA a X H E D) (hB : IndexB a b X R H E D) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*D^7 := by
  rcases hB with ⟨v15,v16,v17,c7,c9,c11,c12⟩|⟨v14,v15,v16,c7,c8,c9,c10,c11,c12⟩|v14
  · rcases hA with ⟨x2,x3⟩|⟨x0,x1,x2,x3⟩|⟨x0,x1,x2,x3⟩|x0
    · exact PairBudget.tail_c_cc11 ha hb hx hr hd hh he
        v1 v5 v9 v15 v16 x2 x3
    · exact PairBudget.tail_c_cc21 ha hb hx hr hd hh he
        v2 v3 v5 v6 v9 v11 v15 v17 x0 x1 x2 x3 c0 c2 c3 c5 c11
    · exact PairBudget.tail_c_cc31 ha hb hx hr hd hh he
        v2 v3 v5 v6 v9 v10 v13 v15 v16 v17 x0 x2 x3 c1 c2 c3 c4 c5 c6 c9 c11 c12
    · exact PairBudget.tail_c_cc41 ha hb hx hr hd hh he
        v1 v2 v5 v10 v13 v17 x0 c7 c9 c11
  · rcases hA with ⟨x2,x3⟩|⟨x0,x1,x2,x3⟩|⟨x0,x1,x2,x3⟩|x0
    · exact PairBudget.tail_c_cc12 ha hb hx hr hd hh he
        v0 v2 v5 v9 x2 x3
    · exact PairBudget.tail_c_cc22 ha hb hx hr hd hh he
        v0 v3 v6 v13 v14 v15 v16 x1 x2 x3 c0 c2 c5 c7 c10
    · exact PairBudget.tail_c_cc32 ha hb hx hr hd hh he
        v0 v1 v3 v6 v13 v14 v15 v16 x0 x1 x2 x3 c0 c6 c7 c10 c12
    · exact PairBudget.tail_c_cc42 ha hb hx hr hd hh he
        v1 v2 v3 v6 v10 v12 v13 v14 v15 v16 x0 c6 c7 c8 c9 c11
  · rcases hA with ⟨x2,x3⟩|⟨x0,x1,x2,x3⟩|⟨x0,x1,x2,x3⟩|x0
    · exact PairBudget.tail_c_cc13 ha hb hx hr hd hh he
        v0 v1 v2 v9 v14 x2 x3
    · exact PairBudget.tail_c_cc23 ha hb hx hr hd hh he
        v0 v3 v9 v13 v14 x1 x3 c0
    · exact PairBudget.tail_c_cc33 ha hb hx hr hd hh he
        v0 v3 v9 v13 v14 x0 x1 x2 x3 c0
    · exact PairBudget.tail_c_cc43 ha hb hx hr hd hh he
        v0 v1 v2 v3 v6 v9 v10 v13 v14 x0 c0 c6

end SourceTiers

namespace SourceTiers

lemma index_a {a X L H E D q α i I : ℕ}
    (ha : 11 ≤ a) (hq : 0 < q) (hd : 0 < D)
    (hA : X ∣ row a) (hX : X=q^α) (hi : I=q^i) (hi0 : α ≤ i)
    (hl : H*L ≤ D) (hdv : a^2 ∣ I+L) (hve : I+L=D*E) (h2 : D*E ≤ 2*I) :
    IndexA a X H E D := by
  have ha0 : 0 < a := by omega
  by_cases h1 : i ≤ 2*α
  · obtain ⟨_,_,w,z⟩ := square_range (j:=1) ha hq hd hA hX hi hl hdv hve h2
      (by decide) (by omega) h1
    left
    exact ⟨by linarith only [w],Nat.le_of_mul_le_mul_left (by linarith only [z]) ha0⟩
  right
  by_cases h2' : i ≤ 3*α
  · obtain ⟨u,v,w,z⟩ := square_range (j:=2) ha hq hd hA hX hi hl hdv hve h2
      (by decide) (by omega) h2'
    left
    exact ⟨u,v,by linarith only [w],Nat.le_of_mul_le_mul_left (by linarith only [z]) ha0⟩
  right
  by_cases h3 : i ≤ 4*α
  · obtain ⟨u,v,w,z⟩ := square_range (j:=3) ha hq hd hA hX hi hl hdv hve h2
      (by decide) (by omega) h3
    left
    exact ⟨u,v,by linarith only [w],Nat.le_of_mul_le_mul_left (by linarith only [z]) ha0⟩
  right
  apply le_trans _ (show I ≤ D*E by omega)
  rw [hi,hX,← pow_mul];exact Nat.pow_le_pow_right hq (by omega)

end SourceTiers

namespace SourceTiers

set_option maxHeartbeats 1900000 in
lemma index_b {a b q α β γ i D E M L : ℕ}
    (pq : q.Prime) (hq : 7 ≤ q) (pa : a.Prime) (ha : 11 ≤ a)
    (hab : a < b) (hb : 13 ≤ b) (hA : q^α ∣ row a) (hB : row b=q^β*M) (hn : ¬a ∣ row b)
    (hd : 6 ≤ D) (hae : a ∣ E) (haq : ¬ a ∣ q) (hbe : b ∣ E)
    (hl : D=1+q^γ*L) (hi : q^i+L=D*E) (hhi : D*E ≤ 2*q^i) (hβ : β ≤ i)
    (ht : First b (q^β) (q^γ) E D ∨ Second b (q^β) (q^γ) E D ∨ (q^β)^3 ≤ D*E) :
    IndexB a b (q^α) (q^β) (q^γ) E D := by
  have hb7 : 7 ≤ b := by omega
  have hp : 0 < q^γ := pow_pos pq.pos _
  have hL : 0 < L := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hl;omega)
  have hM : 0 < M := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hB;unfold row at hB;omega)
  have hl' : q^γ*L ≤ D := by omega
  have hh : q^γ ∣ D-1 := ⟨L,by omega⟩
  have hz : q^γ*(D*E) = q^γ*q^i+(D-1) := by rw [← hi,mul_add];omega
  have hdv : b ∣ q^i+L := by rw [hi];exact dvd_mul_of_dvd_right hbe _
  have hbR : q^β ∣ row b := ⟨M,hB⟩
  have hb' : q^β*M ≤ 2*b^2 := hB.symm.trans_le (row_bound (by omega)).le
  by_cases hbig : (q^β)^3 ≤ D*E
  · exact .inr (.inr hbig)
  rcases ht with ht|ht|ht
  · left
    obtain ⟨u,v,w,_,y,_⟩ := ht
    have hm : (q^β)^1 ≤ D*E := by rw [pow_one];exact (Nat.pow_le_pow_right pq.pos hβ).trans (by omega)
    have hc := extra (j:=1) pq hq pa hab hb7 hA hbR hn (by omega) (Or.inr ⟨hae,haq⟩) hbe hh hz hhi hm u
    have hu : i ≤ β*2 := by
      apply compare hq
      rw [pow_mul,mul_comm 2]
      exact le_trans (show q^i ≤ D*E by omega) u
    let K := q^(i-β)
    let P := q^(β*2-i)
    have hk : K*q^β=q^i := by unfold K;rw [← pow_add,Nat.sub_add_cancel hβ]
    have hp' : q^β=K*P := by unfold K P;rw [← pow_add];congr 1;omega
    have ht' : b ∣ K+L*M := by
      have h' := shift (j:=1) (K:=K) hB (L:=L) (by rwa [pow_one,hk])
      rwa [pow_one] at h'
    obtain ⟨hu',hw'⟩ := first_extra hb hL hd hl hB hp' ht'
      (by rwa [hk]) (by rwa [hk])
    refine ⟨u,by linarith only [v],hu',w.imp_right (fun h => by linarith only [h]),
      y.imp_right (fun h => by linarith only [h]),?_,hw'⟩
    rcases hc with t|t|t|t
    · left;linarith only [t]
    · right;left;linarith only [t]
    · right;right;left;linarith only [t]
    · right;right;right;linarith only [t]
  · right;left
    obtain ⟨u,v,w,y⟩ := ht
    have hi3 : D*E ≤ (q^β)^3*2 := by omega
    have hc := extra (j:=2) pq hq pa hab hb7 hA hbR hn (by omega) (Or.inr ⟨hae,haq⟩) hbe hh hz hhi u hi3
    have hi2 : β*2 ≤ i := by apply compare hq;rw [pow_mul];exact u.trans hhi
    have hu : i ≤ β*3 := by
      apply compare hq
      rw [pow_mul,mul_comm 2]
      exact le_trans (show q^i ≤ D*E by omega) hi3
    let K := q^(i-β*2)
    let P := q^(β*3-i)
    have hk0 : 0 < K := pow_pos pq.pos _
    have hp0 : 0 < P := pow_pos pq.pos _
    have hk : K*(q^β)^2=q^i := by unfold K;rw [← pow_mul,← pow_add,Nat.sub_add_cancel hi2]
    have hp' : q^β=K*P := by unfold K P;rw [← pow_add];congr 1;omega
    have ht' : b ∣ K+L*M^2 := shift (K:=K) hB (by rwa [hk])
    have hi' : K*(q^β)^2+L=D*E := by rwa [hk]
    have h10 := second_norm hb hk0 hB ht' hl' hi'
    have h12 := TailCC.second pq hq ha hab hA hB hi' hl hp hd ht' hk0
    obtain ⟨_,_,hc8,_⟩ := tier hb7 hk0 hp0 hM (Nat.mul_pos hL (pow_pos hM 2))
      (by rwa [← hp']) ht' (show K=q^(i-β*2) by rfl) (show P=q^(β*3-i) by rfl)
    refine ⟨u,hi3,by linarith only [v],w.imp_right (fun h => by linarith only [h]),
      ?_,y.imp_right (fun h => by linarith only [h]),h10,?_,h12⟩
    · rcases hc8 with t|t
      · left;linarith only [Nat.mul_le_mul_right ((q^β)^2) t,show K*(q^β)^2 ≤ D*E by omega]
      right
      apply Nat.le_of_mul_le_mul_left _ (show 0 < D by omega)
      have hf : L*M^2*(q^β)^2*q^γ ≤ D*4*b^4 := by
        linarith only [Nat.mul_le_mul hl' (Nat.pow_le_pow_left hb' 2)]
      rw [← hk] at hhi
      linarith only [Nat.mul_le_mul_right ((q^β)^2*(q^γ)^2) hhi,
        Nat.mul_le_mul_right ((q^β)^4*(q^γ)^2) t,Nat.pow_le_pow_left hf 2]
    rcases hc with t|t|t|t
    · left;linarith only [t]
    · right;left;linarith only [t]
    · right;right;left;linarith only [t]
    · right;right;right;linarith only [t]
  exact (hbig ht).elim

end SourceTiers

set_option maxHeartbeats 2400000 in
theorem Data.tail_no_bC (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) (ht : b ∣ sig s) : ¬ b ∣ (c+1)/2 := by
  intro hbC
  obtain ⟨haB,_,haC⟩ := d.tail_only bad hc ht
  obtain ⟨v,hS⟩ := hc
  have hv0 : 0 < v := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hS;exact (sig_pos (pow_pos d.pq.pos e)).ne' hS)
  let V := (q-1)*v
  have hq := d.large_q bad
  have hab := d.ab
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
  have ha11 := d.tail_eleven bad
  have hv6 : 6 ≤ V := le_trans (by omega : 6 ≤ q-1) (Nat.le_mul_of_pos_right _ hv0)
  have hv : 2 ≤ V := by omega
  have hz : q^(e+1) = 1+c*V := by rw [← d.geom,hS];unfold V;ring
  have hc : c ∣ sig (q^e) := ⟨v,hS⟩
  obtain ⟨he,hh,hhv,_,hxr,hfl,hst,h0,hmin,hbtier⟩ := d.tail_tiers bad hc ht hbC hv hz
  change 2 ≤ E at he
  have hy : Y ≤ V*E ∧ V*E ≤ 2*Y := by
    have h1 : H*(V*E) = (c+1)*V := by rw [← mul_assoc, mul_comm H V, mul_assoc, ← hE, mul_comm]
    have h2 : H*Y = 1+c*V := hY.symm.trans hz
    constructor
    · apply Nat.le_of_mul_le_mul_left _ hp
      rw [h1,h2];linarith only [hv]
    apply Nat.le_of_mul_le_mul_left _ hp
    linarith only [h1,h2,Nat.le_mul_of_pos_left V d.pc.pos]
  have hh' : H ∣ V-1 := hh
  obtain ⟨L,hL⟩ := hh'
  have hL0 : 0 < L := by by_contra! h;rw [show L=0 by omega,mul_zero] at hL;omega
  have hve : Y+L = V*E := by
    apply Nat.eq_of_mul_eq_mul_left hp
    have h1 : H*(V*E) = (c+1)*V := by rw [← mul_assoc,mul_comm H V,mul_assoc,← hE,mul_comm]
    have h2 := hY.symm.trans hz
    rw [h1,mul_add,h2]
    linarith only [show V = 1+H*L by omega]
  have haH := ((Nat.coprime_primes d.pa d.pq).mpr d.qa.ne').pow_right γ
  have hCH : (c+1)/2 ∣ H*E := by
    rw [← hE]
    exact Nat.div_dvd_of_dvd (by obtain ⟨i,hi⟩ := d.oc;exact ⟨i+1,by omega⟩)
  have ha2E : a^2 ∣ E := (haH.pow_left 2).dvd_of_dvd_mul_left (haC.trans hCH)
  have haE : a ∣ E := (dvd_pow_self a (by decide : 2 ≠ 0)).trans ha2E
  have hbH := ((Nat.coprime_primes d.pb d.pq).mpr (d.qa.trans hab).ne').pow_right γ
  have hbe : b ∣ E := hbH.dvd_of_dvd_mul_left (hbC.trans hCH)
  let i := 1+(sig s).factorization q+α+β
  have hi : Y = q^i := by
    unfold i Y X R tailQ
    rw [pow_add,pow_add,pow_add,pow_one]

  have h13 : 13 ≤ b := by have := odd_lt_add_two d.oa d.ob hab;omega
  have had : a^2*b ∣ E := (((Nat.coprime_primes d.pa d.pb).mpr hab.ne).pow_left
    2).mul_dvd_of_dvd_of_dvd ha2E hbe
  have hle := Nat.le_of_dvd (by omega : 0 < E) had
  obtain ⟨W,hW⟩ := had
  have hw : 0 < W := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hW;omega)
  let T := V*W
  have ht' : a^2*b*T=V*E := by unfold T;rw [hW];ring
  have hlt : L<T := lt_of_lt_of_le (by have := Nat.le_mul_of_pos_left L hp;omega : L < V)
    (Nat.le_mul_of_pos_right _ hw)
  have ht3 : 3 ∣ T := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (d.q_mod_three bad) v) W
  have hq3 : q ≡ 1 [MOD 3] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mpr (d.q_mod_three bad)).symm
  have hp3 (j : ℕ) : q^j % 3 = 1 := by simpa only [one_pow,Nat.ModEq,show 1 % 3 = 1 by decide] using hq3.pow j
  have hb3 : b % 3 ≠ 0 := fun h =>
    (show b ≠ 3 by omega) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) d.pb).mp
      (Nat.dvd_of_mod_eq_zero h)).symm
  let η := 1+(sig s).factorization q
  have hη : Y=q^η*q^α*q^β := by unfold Y η X R tailQ;rw [pow_add,pow_one]
  have hve' := hve
  have hy' := hy.2
  rw [hη] at hve' hy'
  obtain ⟨M,hB⟩ := hrb
  have hl : H*L ≤ V := by omega
  obtain ⟨c2,c3,c5,c6⟩ := TailCC.inputs d.pq hq ha11 hab hxa hB hve' ht' hlt hp hl hy'
  have c4 := tail_cc4 d.pq hq ha11 hab hb3 (hp3 α) (hp3 η) ht3 hxa hB hve' ht' hlt hp hl hy'
  have hIA := SourceTiers.index_a ha11 d.pq.pos (show 0 < V by omega)
    hxa (show X=q^α by rfl) hi (by unfold i;omega) hl
    (by rw [hve];exact dvd_mul_of_dvd_right ha2E _) hve hy.2
  have haq : ¬ a ∣ q := d.pa.coprime_iff_not_dvd.mp ((Nat.coprime_primes d.pa d.pq).mpr d.qa.ne')
  have hIB := SourceTiers.index_b (γ:=γ) (i:=i) d.pq hq d.pa ha11 hab h13 hxa hB haB hv6 haE haq hbe
    (by change V=1+H*L;omega) (by rw [← hi];exact hve) (by rw [← hi];exact hy.2)
    (by unfold i;omega) hbtier
  have hx2 : X ≤ a^2*2 := by
    rw [mul_comm];exact (Nat.le_of_dvd (by unfold row;omega : 0 < row a) hxa).trans (row_bound (by omega)).le
  have hr2 : R ≤ b^2*2 := by
    rw [mul_comm];exact (Nat.le_of_dvd (by unfold row;omega : 0 < row b)
      (show R ∣ row b from ⟨M,hB⟩)).trans (row_bound (by omega)).le
  have hr7 : b^9*2^33 ≤ R^7 := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ ((show 2^33 ≤ 7^12 by decide).trans
      (Nat.pow_le_pow_left hq 12))).trans (d.tail_return_high bad hc ht haB).le
  apply bad
  apply split_absorb hq d.pb.pos hp (show 0 < V by omega) (by omega) hE hst
  exact SourceTiers.tail_cc_cost d.pa.pos d.pb.pos (pow_pos d.pq.pos α) (pow_pos d.pq.pos β)
    (by omega : 0 < V) hp (by omega) hab.le hx2 hr2 hhv hxr hfl hle (by omega) (by omega)
    (d.tail_four ht) hr7 hmin h0 c2 c3 c4 c5 c6 hIA hIB

lemma reciprocal_descent (k b a : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (he : a^2+b^2+a+b+1=k*a*b) : k=5 := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    rcases hab.eq_or_lt with h|h
    · subst b
      have hh : a ∣ 1 := by
        apply (Nat.dvd_add_right (show a ∣ a^2+a^2+a+a by
          exact dvd_add (dvd_add (dvd_add (dvd_pow_self _ (by decide))
            (dvd_pow_self _ (by decide))) (dvd_refl _)) (dvd_refl _))).mp
        rw [he];exact dvd_mul_left _ _
      rw [Nat.eq_one_of_dvd_one hh] at he
      simpa using he.symm
    have hd : b ∣ row a := by
      apply (Nat.dvd_add_right (dvd_mul_right b (b+1))).mp
      rw [show b*(b+1)+row a=k*a*b by unfold row;linarith only [he]]
      exact dvd_mul_left _ _
    obtain ⟨z,hz⟩ := hd
    unfold row at hz
    have hz0 : 0 < z := Nat.pos_of_ne_zero (by intro h0;rw [h0,mul_zero] at hz;omega)
    have hz1 : z ≤ a := by
      by_contra! hn
      linarith only [Nat.mul_le_mul (show a+1 ≤ b by omega) (show a+1 ≤ z by omega),hz,ha]
    have h' : b+z+1=k*a := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < b by omega)
      linarith only [he,hz]
    apply ih a h z hz0 hz1
    linarith only [hz,congrArg (fun t => t*z) h']

lemma reciprocal_common {a b q j : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (hA : q^j ∣ row a) (hf : q^j ∣ 5*a-(b+1)) (hg : q^j ∣ 5*b-(a+1))
    (hu : b+1 ≤ 5*a) (hv : a+1 ≤ 5*b) : q^j ≤ 21 := by
  have hd : q^j ∣ 24*a-6 := by
    rw [show 24*a-6=5*(5*a-(b+1))+(5*b-(a+1)) by omega]
    exact dvd_add (dvd_mul_of_dvd_right hf _) hg
  have h : q^j ∣ 36*21 := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left hd (24*a+30))).mp
    rw [show (24*a-6)*(24*a+30)+36*21 = 576*row a by
      unfold row
      linarith only [congrArg (fun t => t*(24*a+30))
        (Nat.sub_add_cancel (show 6 ≤ 24*a by omega))]]
    exact dvd_mul_of_dvd_right hA _
  have hn : ¬q ∣ 6 := fun h => (Nat.le_of_dvd (by decide : 0 < 6) h).not_gt hq
  have hcp : Nat.Coprime (q^j) 36 := (pq.coprime_iff_not_dvd.mpr hn).pow j 2
  exact Nat.le_of_dvd (by decide) (hcp.dvd_of_dvd_mul_left h)

lemma Data.reciprocal (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) (hb : b ∣ row a) : ¬ a ∣ row b := by
  intro ha
  have hq := d.large_q bad
  have hab := d.ab
  have ha0 := d.pa.pos
  have hb0 := d.pb.pos
  have h1 : a ∣ a^2+b^2+a+b+1 := by
    rw [show a^2+b^2+a+b+1=a*(a+1)+row b by unfold row;ring]
    exact dvd_add (dvd_mul_right _ _) ha
  have h2 : b ∣ a^2+b^2+a+b+1 := by
    rw [show a^2+b^2+a+b+1=b*(b+1)+row a by unfold row;ring]
    exact dvd_add (dvd_mul_right _ _) hb
  obtain ⟨k,hk⟩ := ((Nat.coprime_primes d.pa d.pb).mpr hab.ne).mul_dvd_of_dvd_of_dvd h1 h2
  rw [mul_comm (a*b),← mul_assoc] at hk
  rw [reciprocal_descent k b a ha0 hab.le hk] at hk
  obtain ⟨f,hf⟩ := hb
  obtain ⟨g,hg⟩ := ha
  have hf' : b+1+f=5*a := by
    apply Nat.eq_of_mul_eq_mul_left hb0
    unfold row at hf;linarith only [hf,hk]
  have hg' : a+1+g=5*b := by
    apply Nat.eq_of_mul_eq_mul_left ha0
    unfold row at hg;linarith only [hg,hk]
  let α := (row a).factorization q
  let β := (row b).factorization q
  let X := q^α
  let R := q^β
  have hx : X ∣ row a := Nat.ordProj_dvd _ _
  have hr : R ∣ row b := Nat.ordProj_dvd _ _
  have hxf : X ∣ f := (((Nat.coprime_primes d.pq d.pb).mpr
    (d.qa.trans hab).ne).pow_left α).dvd_of_dvd_mul_left (hf ▸ hx)
  have hrg : R ∣ g := (((Nat.coprime_primes d.pq d.pa).mpr
    d.qa.ne).pow_left β).dvd_of_dvd_mul_left (hg ▸ hr)
  have hm := reciprocal_common d.pq hq
    ((pow_dvd_pow q (min_le_left α β)).trans hx)
    (by rw [show 5*a-(b+1)=f by omega];exact (pow_dvd_pow q (min_le_left α β)).trans hxf)
    (by rw [show 5*b-(a+1)=g by omega];exact (pow_dvd_pow q (min_le_right α β)).trans hrg)
    (by omega) (by omega)
  have hxr : X*R ≤ 105*b := by
    rcases le_total α β with t|t
    · rw [min_eq_left t] at hm
      have hg0 : 0 < g := by unfold row at hg;by_contra! h;rw [show g=0 by omega,mul_zero] at hg;omega
      change X ≤ 21 at hm
      linarith only [Nat.mul_le_mul hm ((Nat.le_of_dvd hg0 hrg).trans (show g ≤ 5*b by omega))]
    rw [min_eq_right t] at hm
    have hf0 : 0 < f := by unfold row at hf;by_contra! h;rw [show f=0 by omega,mul_zero] at hf;omega
    change R ≤ 21 at hm
    linarith only [Nat.mul_le_mul ((Nat.le_of_dvd hf0 hxf).trans (show f ≤ 5*b by omega)) hm]
  have hbt : ¬ b ∣ sig s := fun h => (d.tail_only bad hc h).1 ⟨g,hg⟩
  have hQ : tailQ q s ≤ 2*s := (Nat.le_of_dvd (sig_pos d.ps) (Nat.ordProj_dvd _ _)).trans d.size_sig.le
  have hs : a ≤ 8*s := by
    by_cases h : a ∣ sig s
    · have := (Nat.le_of_dvd (sig_pos d.ps) h).trans d.size_sig.le;omega
    have := d.a_tail_bound bad hc h hbt
    omega
  have hc' : c ≤ 210*q*s*b := by
    have h := d.c_load hc
    rw [d.load_mul] at h
    change c ≤ q*tailQ q s*X*R at h
    linarith only [h,Nat.mul_le_mul_left q (Nat.mul_le_mul hQ hxr)]
  have hb3 : b^3 ≤ 1000*a^2*s^2 := by
    have hb' : b ≤ 5*a := by omega
    have hs2 : s ≤ s^2 := Nat.le_self_pow (by decide) _
    linarith only [Nat.pow_le_pow_left hb' 3,Nat.mul_le_mul_left (a^2) hs,
      Nat.mul_le_mul_left (a^2) hs2]
  have hconst : 210^5*1000 < 2^7*q^23 :=
    lt_of_lt_of_le (by decide : 210^5*1000 < 2^7*7^23) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _))
  have hq0 := d.pq.pos
  have hs0 := d.ps
  apply bad
  unfold Bound
  linarith only [Nat.pow_le_pow_left hc' 5,Nat.mul_le_mul_left (210^5*q^5*s^5*b^2) hb3,
    Nat.mul_lt_mul_of_pos_right hconst (show 0 < q^5*s^7*a^2*b^2 by positivity)]

namespace PairBudget
variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma tail_pair_ss_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp u ⟨0,1,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v2 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩)
    (v4 : cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨2,1,0,0,1,0,1,0⟩)
    (v5 : cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨1,1,0,0,1,0,1,0⟩)
    (v6 : cmp u ⟨0,0,0,0,0,0,0,2⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (c0 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,3,0,0,0⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,0⟩ ∨
      cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,0⟩)
    (c1 : cmp u ⟨0,4,0,0,0,1,0,0⟩ ⟨8,0,0,0,4,0,0,14⟩ ∨
      cmp u ⟨0,4,0,1,0,0,0,0⟩ ⟨8,0,0,0,4,0,0,14⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨16,9,0,0,7,0,2,40⟩ := by
  rcases c0 with t7|t7|t7
  · exact finish 2 ⟨0,0,0,0,0,0,0,68⟩ hu
        (mul (mul v0 (mul (raise 13 v1) (raise 13 v2))) (mul (mul (raise 3 v4) v5) (mul (raise 7 v6) t7))) (by decide) rfl
  · exact finish 3 ⟨0,0,0,0,0,0,0,105⟩ hu
        (mul (mul (raise 3 v0) (mul (raise 20 v1) (raise 19 v2))) (mul (mul (raise 5 v4) v5) (mul (raise 12 v6) t7))) (by decide) rfl
  · rcases c1 with t8|t8
    · exact finish 5 ⟨0,0,0,0,0,0,0,132⟩ hu
          (mul (mul (raise 27 v1) (mul (raise 33 v2) (raise 8 v4))) (mul (mul (raise 2 v5) (raise 3 v6)) (mul (raise 6 t7) t8))) (by decide) rfl
    · exact finish 12 ⟨0,0,0,0,0,0,0,369⟩ hu
          (mul (mul (raise 70 v1) (mul (raise 79 v2) (raise 20 v4))) (mul (mul (raise 4 v5) (raise 26 v6)) (mul (raise 10 t7) t8))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_pair_ss {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v0 : a ≤ b)
    (v1 : b*X ≤ a^2*2)
    (v2 : R ≤ b^2*2)
    (v4 : H^3 ≤ a^2*b*D*E)
    (v5 : X*R ≤ a*b*D*E)
    (v6 : 2^2 ≤ D)
    (c0 : H ≤ D^3 ∨
      R ≤ D^3 ∨
      X ≤ D^3)
    (c1 : b^4*H ≤ a^8*D^4*2^14 ∨
      b^4*R ≤ a^8*D^4*2^14) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*(D*a^2)^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_pair_ss_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v0 v1 v2 v4 v5 v6 c0 c1
  rw [show 2^40*a^2*b^9*E^2*(D*a^2)^7 = 2^40*a^16*b^9*E^2*D^7 by ring]
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

end PairBudget

lemma row_cube_mod {b N : ℕ} (hb : N ∣ row b) : (b:ZMod N)^3 = 1 := by
  have h := (ZMod.natCast_eq_zero_iff _ N).mpr hb
  unfold row at h
  push_cast at h
  calc
    _ = ((b:ZMod N)-1)*(b^2+b+1)+1 := by ring
    _ = 1 := by rw [h];ring

lemma row_cube_common {a b D N : ℕ} (hd : 6 ≤ D) (ha : N ∣ row a)
    (hb : N ∣ row b) (hv : (D:ZMod N)*a^2*b=1) : N ≤ D^3 := by
  have h : (D:ZMod N)^3=1 := by
    calc
      _ = (D:ZMod N)^3*((a:ZMod N)^3)^2*(b:ZMod N)^3 := by
        rw [row_cube_mod ha,row_cube_mod hb];ring
      _ = ((D:ZMod N)*a^2*b)^3 := by ring
      _ = 1 := by rw [hv];ring
  have hd' : 2 ≤ D^3 := le_trans (by decide : 2 ≤ 6^3) (Nat.pow_le_pow_left hd 3)
  have hdv : N ∣ D^3-1 := by
    apply (ZMod.natCast_eq_zero_iff _ N).mp
    rw [Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_pow,h,sub_self]
  exact (Nat.le_of_dvd (by omega) hdv).trans (Nat.sub_le _ _)

set_option maxHeartbeats 1200000 in
lemma row_pair_mod {a b D N z P W m n : ℕ} (hA : row a=b*z) (hb : N ∣ row b)
    (hv : (D:ZMod N)*a^2*b=1) (hP : P=D*z+1) (hW : W+1=D)
    (hm : m+D=P^2+2*P*W) (hn : n+D+W^2=P^2) :
    (m:ZMod N)*b+n=0 := by
  have hb3 := row_cube_mod hb
  have hb' := (ZMod.natCast_eq_zero_iff _ N).mpr hb
  have ha' := congrArg (fun u : ℕ => (u:ZMod N)) hA
  have hp := congrArg (fun u : ℕ => (u:ZMod N)) hP
  have hw := congrArg (fun u : ℕ => (u:ZMod N)) hW
  have hm' := congrArg (fun u : ℕ => (u:ZMod N)) hm
  have hn' := congrArg (fun u : ℕ => (u:ZMod N)) hn
  unfold row at hb' ha'
  push_cast at hb' ha' hp hw hm' hn'
  have hda : (D:ZMod N)*a^2=b^2 := by
    calc
      _ = (D:ZMod N)*a^2*b^3 := by rw [hb3,mul_one]
      _ = ((D:ZMod N)*a^2*b)*b^2 := by ring
      _ = _ := by rw [hv,one_mul]
  have hda' : (D:ZMod N)*a=b*P-W := by
    rw [hp,mul_add,mul_left_comm (b:ZMod N) (D:ZMod N),← ha']
    calc
      _ = (D:ZMod N)*a+((D:ZMod N)*a^2-b^2)+(b^2+b+1)+((W:ZMod N)+1-D)*(-1) := by
        rw [hda,hb',hw];ring
      _ = _ := by ring
  have hs : ((b:ZMod N)*P-W)^2=D*b^2 := by
    rw [← hda',← hda];ring
  have hm0 := eq_sub_of_add_eq hm'
  have hn0 := eq_sub_of_add_eq (eq_sub_of_add_eq hn')
  rw [hm0,hn0]
  calc
    _ = ((P:ZMod N)^2-D)*(b^2+b+1)-(((b:ZMod N)*P-W)^2-D*b^2) := by ring
    _ = 0 := by rw [hb',hs];ring

set_option maxHeartbeats 1500000 in
lemma row_pair_bound {a b D N z : ℕ} (ha : 11 ≤ a) (hd : 6 ≤ D) (hz : 0 < z)
    (hA : row a=b*z) (hb : N ∣ row b) (hv : (D:ZMod N)*a^2*b=1) :
    b^4*N ≤ a^8*D^4*2^14 := by
  let P := D*z+1
  let W := D-1
  have hW : W+1=D := Nat.sub_add_cancel (by omega)
  have hP : D+1 ≤ P := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hz) 1
  have hp : 0 < P := by omega
  have hw : 0 < W := by omega
  have h1 : D+W^2 < P^2 := by
    have h := Nat.pow_le_pow_left (show W+2 ≤ P by omega) 2
    linarith only [h,hW,hw]
  let m := P^2+2*P*W-D
  let n := P^2-(D+W^2)
  have hm : m+D=P^2+2*P*W := Nat.sub_add_cancel (by omega)
  have hn : n+D+W^2=P^2 := by unfold n;omega
  have hn0 : 0 < n := by omega
  have hmn : n ≤ m := by omega
  have hm0 : 0 < m := by omega
  have hmb := row_pair_mod hA hb hv (show P=D*z+1 by rfl) hW hm hn
  have hb' := (ZMod.natCast_eq_zero_iff _ N).mpr hb
  unfold row at hb';push_cast at hb'
  have hnorm : N ∣ (m-n)^2+m*n := by
    apply (ZMod.natCast_eq_zero_iff _ N).mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hmn]
    calc
      _ = (m:ZMod N)^2*(b^2+b+1)-(m*b+n)*(m*b+m-n) := by ring
      _ = 0 := by rw [hmb,hb'];ring
  have hm' : m ≤ 3*P^2 := by linarith only [hm,Nat.mul_le_mul_left P (show W ≤ P by omega),hd]
  have hN : N ≤ 12*P^4 := by
    apply (Nat.le_of_dvd (by positivity) hnorm).trans
    linarith only [Nat.pow_le_pow_left ((Nat.sub_le m n).trans hm') 2,
      Nat.mul_le_mul hm' (show n ≤ P^2 by omega)]
  have hA' : b*z ≤ 2*a^2 := hA.symm.trans_le (row_bound (by omega)).le
  have hPb : b*P ≤ 4*D*a^2 := by
    have hP' : P ≤ 2*(D*z) := by unfold P;have := Nat.le_mul_of_pos_right D hz;omega
    linarith only [Nat.mul_le_mul_left b hP',Nat.mul_le_mul_left D hA']
  linarith only [Nat.mul_le_mul_left (b^4) hN,Nat.pow_le_pow_left hPb 4,
    Nat.zero_le (a^8*D^4)]

set_option maxHeartbeats 1800000 in
lemma Data.no_double_return (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) (hb : b ∣ row a) (hat : ¬a ∣ sig s)
    (hbt : ¬b ∣ sig s) (hs : a^2*b ∣ sig (q^e)) : False := by
  have hq := d.large_q bad
  have hab := d.ab
  have ha := d.tail_eleven bad
  have ca := ((Nat.coprime_primes d.pc d.pa).mpr (hab.trans d.bc).ne').pow_right 2
  have cb := (Nat.coprime_primes d.pc d.pb).mpr d.bc.ne'
  obtain ⟨v,hv'⟩ := (ca.mul_right cb).mul_dvd_of_dvd_of_dvd hc hs
  have hv0 : 0 < v := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hv';exact (sig_pos (pow_pos d.pq.pos e)).ne' hv')
  let D := (q-1)*v
  let V := D*a^2*b
  have hd : 6 ≤ D := le_trans (by omega : 6 ≤ q-1) (Nat.le_mul_of_pos_right _ hv0)
  have hv : 2 ≤ V := le_trans (by omega : 2 ≤ D) ((Nat.le_mul_of_pos_right _
    (pow_pos d.pa.pos 2)).trans (Nat.le_mul_of_pos_right _ d.pb.pos))
  have hz : q^(e+1)=1+c*V := by rw [← d.geom,hv'];unfold V D;ring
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
  obtain ⟨he,hh,_,_⟩ := d.geo_inputs hv hz (show γ ≤ e by omega)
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
  have hh3 : H^3 ≤ V*E := by
    apply Nat.le_of_mul_le_mul_left _ hp
    have h4 : H^4 ≤ q^(e+1) := by
      unfold H
      rw [← pow_mul,mul_comm γ]
      exact Nat.pow_le_pow_right d.pq.pos (by omega)
    linarith only [h4,hY,Nat.mul_le_mul_left H hy.1]

  have hQ : tailQ q s ≤ 2*s := (Nat.le_of_dvd (sig_pos d.ps) (Nat.ordProj_dvd _ _)).trans d.size_sig.le
  have hst : b*(D*a^2)*E ≤ 4*q*s*X*R := by
    have h := hy.2
    unfold V Y at h
    linarith only [h,Nat.mul_le_mul_right (q*X*R) hQ]
  have hxr : X*R ≤ a*b*D*E := by
    apply Nat.le_of_mul_le_mul_left _ d.pa.pos
    have h := hy.1
    unfold Y V at h
    have ha' := (d.a_tail_bound bad hc hat hbt).trans
      (Nat.mul_le_mul_right _ (show 4 ≤ q by omega))
    linarith only [h,Nat.mul_le_mul_right (X*R) ha']
  have hm (N : ℕ) (hN : N ∣ H) : (D:ZMod N)*a^2*b=1 := by
    have hu := (ZMod.natCast_eq_zero_iff _ N).mpr (hN.trans hh)
    rw [Nat.cast_sub (by omega),Nat.cast_one] at hu
    have h' := sub_eq_zero.mp hu
    unfold V at h'
    push_cast at h'
    exact h'
  have hbx : b*X ≤ a^2*2 := by
    have hc' := ((Nat.coprime_primes d.pb d.pq).mpr (d.qa.trans hab).ne').pow_right α
    rw [mul_comm  _ 2]
    exact (Nat.le_of_dvd (show 0 < row a by unfold row;omega)
      (hc'.mul_dvd_of_dvd_of_dvd hb hxa)).trans (row_bound (by omega)).le
  have hbr : R ≤ b^2*2 := by
    rw [mul_comm _ 2]
    exact (Nat.le_of_dvd (show 0 < row b by unfold row;omega) hrb).trans (row_bound (by omega)).le
  have h0 : H ≤ D^3 ∨ R ≤ D^3 ∨ X ≤ D^3 := by
    let n := min γ (min β α)
    have hn := row_cube_common hd
      ((pow_dvd_pow q (show n ≤ α by unfold n;omega)).trans hxa)
      ((pow_dvd_pow q (show n ≤ β by unfold n;omega)).trans hrb)
      (hm _ (pow_dvd_pow q (show n ≤ γ by unfold n;omega)))
    rcases (show n=γ ∨ n=β ∨ n=α by unfold n;omega) with h|h|h <;> rw [h] at hn
    · exact .inl hn
    · exact .inr (.inl hn)
    · exact .inr (.inr hn)
  have h1 : b^4*H ≤ a^8*D^4*2^14 ∨ b^4*R ≤ a^8*D^4*2^14 := by
    obtain ⟨z,hz'⟩ := hb
    have hz0 : 0 < z := Nat.pos_of_ne_zero (by
      intro h;rw [h,mul_zero] at hz';unfold row at hz';omega)
    have hn := row_pair_bound ha hd hz0 hz'
      ((pow_dvd_pow q (min_le_right γ β)).trans hrb)
      (hm _ (pow_dvd_pow q (min_le_left γ β)))
    rcases le_total γ β with h|h
    · rw [min_eq_left h] at hn;exact .inl hn
    · rw [min_eq_right h] at hn;exact .inr hn
  apply bad
  apply split_absorb hq d.pb.pos hp (Nat.mul_pos (by omega) (pow_pos d.pa.pos 2)) (by omega) hE hst
  exact PairBudget.tail_pair_ss d.pa.pos d.pb.pos (pow_pos d.pq.pos α) (pow_pos d.pq.pos β)
    (show 0 < D by omega) hp (by omega) hab.le hbx hbr
    (by unfold V at hh3;linarith only [hh3]) hxr (by omega) h0 h1

end RedBOneOutsideHighValuationAux
