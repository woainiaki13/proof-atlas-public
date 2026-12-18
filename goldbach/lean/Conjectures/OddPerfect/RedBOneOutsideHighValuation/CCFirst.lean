import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Pair

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace AtCC

open PairBudget

structure Core (a b X R I L : ℕ) : Prop where
  pos : ∀ t, 0 < val ⟨a,b,X,R,I,L,1,2⟩ t
  v0 : a ≤ b
  v1 : X ≤ a^2*2
  v2 : R ≤ b^2*2
  v3 : X*R*2^2 ≤ I
  v4 : a*b^2 ≤ I*2
  v5 : b^2*L ≤ I*2
  v7 : a^9*2^33 ≤ X^7
  v8 : R^7 ≤ b^2*I^2*L^5*2^25
  v11 : 2^2 ≤ L
  v12 : b^4*R ≤ I^2*2^4
  c0 : X ≤ b*2 ∨
    R ≤ b*2
  c1 : X^3 ≤ a^4*2^3 ∨
    X^3 ≤ b^2*2^3 ∨
    X*R ≤ a^4*2^3 ∨
    X*R ≤ b^2*2^3
  c2 : a*b^2*X^2 ≤ I*2^4 ∨
    X^2 ≤ a^3*L*2^4 ∨
    X^2 ≤ a*b*L*2^4 ∨
    a*b^2*R^2 ≤ I*2^4 ∨
    R^2 ≤ a^3*L*2^4 ∨
    R^2 ≤ a*b*L*2^4
  c3 : a*b^2*X ≤ I*2 ∨
    X ≤ a*L*2 ∨
    a*b^2*R ≤ I*2 ∨
    R ≤ a*L*2
  c4 : b^2*X^2 ≤ I*2^5 ∨
    X^2 ≤ a*L*2^5 ∨
    b^2*R ≤ I*2^5 ∨
    R ≤ a*L*2^5 ∨
    a*b^2*X ≤ I*2 ∨
    X ≤ L
  c5 : b^2*X^3 ≤ a*I*2^6 ∨
    X^3 ≤ a^4*L*2^6 ∨
    b^2*R ≤ a*I*2^6 ∨
    R ≤ a^4*L*2^6
  c6 : b^2*X^3 ≤ a^2*I*2^4 ∨
    X^3 ≤ a^3*L*2^4 ∨
    b^2*R ≤ a^2*I*2^4 ∨
    R ≤ a^3*L*2^4
  c7 : a*b^2*L ≤ I*2 ∨
    a^2*b^2 ≤ I*L*2^3 ∨
    a^2*b^4*X ≤ I^2*2^3
  c8 : b^2*X^2 ≤ I*2^5 ∨
    X^2 ≤ a^2*L*2^5 ∨
    b^2*R ≤ I*2^5 ∨
    R ≤ a^2*L*2^5
  c9 : b^2*X^2 ≤ a*I*2^5 ∨
    X^2 ≤ a*L*2^5 ∨
    b^2*R ≤ a*I*2^5 ∨
    R ≤ a*L*2^5
  c11 : b^4*X^7 ≤ a^4*I^2*2^18 ∨
    X^7 ≤ a^8*L^2*2^18 ∨
    b^4*X^3*R ≤ a^4*I^2*2^18 ∨
    X^3*R ≤ a^8*L^2*2^18 ∨
    b^4*R^2 ≤ a^4*I^2*2^18 ∨
    R^2 ≤ a^8*L^2*2^18
  c12 : b^4*X^9 ≤ a^6*I^2*2^18 ∨
    X^9 ≤ a^10*L^2*2^18 ∨
    b^4*X^4*R ≤ a^6*I^2*2^18 ∨
    X^4*R ≤ a^10*L^2*2^18 ∨
    b^4*R^2 ≤ a^6*I^2*2^18 ∨
    R^2 ≤ a^10*L^2*2^18
  c13 : b^4*X^11 ≤ a^8*I^2*2^18 ∨
    X^11 ≤ a^12*L^2*2^18 ∨
    b^4*X^5*R ≤ a^8*I^2*2^18 ∨
    X^5*R ≤ a^12*L^2*2^18 ∨
    b^4*R^2 ≤ a^8*I^2*2^18 ∨
    R^2 ≤ a^12*L^2*2^18
  c14 : b^4*X^13 ≤ a^10*I^2*2^18 ∨
    X^13 ≤ a^14*L^2*2^18 ∨
    b^4*X^6*R ≤ a^10*I^2*2^18 ∨
    X^6*R ≤ a^14*L^2*2^18 ∨
    b^4*R^2 ≤ a^10*I^2*2^18 ∨
    R^2 ≤ a^14*L^2*2^18

structure B1 (b R I L : ℕ) : Prop where
  v17 : R^7 ≤ b^4*L^6*2^23
  v18 : R*I ≤ b^2*L^2*2^5

structure B2 (b R I L : ℕ) : Prop where
  v13 : R^2 ≤ I
  v14 : I ≤ R^3
  v17 : R^13 ≤ b^16*L^6*2^48
  v18 : R^2*I ≤ b^6*L^2*2^11
  c15 : b*R^2 ≤ I*2^3 ∨
    R^2 ≤ b^2*L*2^3
  c16 : b^4 ≤ I*2 ∨
    I ≤ b^3*L^2*2^6
  c21 : b^4 ≤ I*2^10 ∨
    I^2 ≤ b^6*L^3*2^10
  c22 : b^8*R^2 ≤ I^3*2^10 ∨
    R^2*I ≤ b^4*L^4*2^10

structure B3 (b R I L : ℕ) : Prop where
  v13 : R^3 ≤ I
  v15 : R^3 ≤ b^5*L*2^8
  v16 : I ≤ b^6*L*2^6
  c15 : b*R^3 ≤ I*2^3 ∨
    R^3 ≤ b^4*L*2^4
  c16 : b^6*R^6 ≤ I^3*2^14 ∨
    b*R^6 ≤ I^2*L*2^14 ∨
    R^6 ≤ b^7*L^3*2^14
  c17 : b^4*R^3 ≤ I^2*2^7 ∨
    R^3 ≤ b^3*L^2*2^7
  c19 : b^5*R^6 ≤ I^3*2^10 ∨
    R^6 ≤ b^3*I*L^2*2^10 ∨
    R^6 ≤ b^6*L^3*2^10
  c20 : b^7*R^6 ≤ I^4*2^10 ∨
    R^6 ≤ b^2*I*L^3*2^10

structure B4 (b R I L : ℕ) : Prop where
  v13 : R^4 ≤ I


structure Stage (j a X I L : ℕ) : Prop where
  v0 : X^j ≤ I
  v1 : I ≤ X^(j+1)
  v2 : X^(j+1)*I ≤ a^(4*j+2)*L^2*2^9
  c0 : a*X^j ≤ I*2 ∨ X^j ≤ a^(2*j-1)*L*2^3
  c1 : a^2*X^j ≤ I*2^4 ∨ X^j*I ≤ a^(4*j)*L^2*2^8
  c2 : I ≤ a^(2*j)*L*2^7 ∨ X^(2*j+1) ≤ a^(2*j)*I*L*2^7

end AtCC

namespace PairBudget

variable {u : Exp}

set_option maxHeartbeats 5500000 in
private lemma at_cc_10_coeff (hu : ∀ r, 0 < val u r)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v4 : cmp u ⟨1,2,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩)
    (v5 : cmp u ⟨0,2,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩)
    (v17 : cmp u ⟨0,0,0,7,0,0,0,0⟩ ⟨0,4,0,0,0,6,0,23⟩)
    (v18 : cmp u ⟨0,0,0,1,1,0,0,0⟩ ⟨0,2,0,0,0,2,0,5⟩)
    : cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  exact finish 3 ⟨0,0,0,0,0,0,0,56⟩ hu
      (mul (mul (raise 14 v1) (mul (raise 7 v3) v4)) (mul (raise 5 v5) (mul v17 (raise 7 v18)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma at_cc_10 {a b X R I L : ℕ}
    (core : AtCC.Core a b X R I L) (bk : AtCC.B1 b R I L) :
    X^7*R^7 ≤ 2^40*a^9*b^2*I^2*L^5 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,I,L,1,2⟩ t := core.pos
  have hf := at_cc_10_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf core.v1 core.v3 core.v4 core.v5 bk.v17 bk.v18
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 5500000 in
private lemma at_cc_21_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v4 : cmp u ⟨1,2,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩)
    (v8 : cmp u ⟨0,0,0,7,0,0,0,0⟩ ⟨0,2,0,0,2,5,0,25⟩)
    (v13 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v14 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,0,3,0,0,0,0⟩)
    (v17 : cmp u ⟨0,0,0,13,0,0,0,0⟩ ⟨0,16,0,0,0,6,0,48⟩)
    (v20 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,2,0,0,0,0,0⟩)
    (v21 : cmp u ⟨0,0,2,0,1,0,0,0⟩ ⟨6,0,0,0,0,2,0,9⟩)
    (c0 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    (c7 : cmp u ⟨1,2,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨2,2,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,1,0,3⟩ ∨
      cmp u ⟨2,4,1,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩)
    (c22 : cmp u ⟨0,8,0,2,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,10⟩ ∨
      cmp u ⟨0,0,0,2,1,0,0,0⟩ ⟨0,4,0,0,0,4,0,10⟩)
    (c24 : cmp u ⟨2,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,0,1,0,1,0,0,0⟩ ⟨4,0,0,0,0,2,0,8⟩)
    (c25 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨2,0,0,0,0,1,0,7⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨2,0,0,0,1,1,0,7⟩)
    : cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases c22 with t22|t22
  · rcases c0 with t23|t23
    · exact finish 452 ⟨251,0,0,0,0,0,0,0⟩ hu
          (mul (mul (raise 209 v0) (mul (raise 375 v3) (raise 153 v17))) (mul (raise 671 v21) (mul (raise 400 t22) (raise 1447 t23)))) (by decide) rfl
    · rcases c25 with t24|t24
      · exact finish 5 ⟨0,0,0,0,0,0,0,0⟩ hu
            (mul (mul (raise 29 v0) (mul (raise 11 v3) (raise 9 v14))) (mul (mul (raise 12 v21) (raise 7 t22)) (mul (raise 37 t23) t24))) (by decide) rfl
      · exact finish 1 ⟨0,0,0,0,0,0,0,0⟩ hu
            (mul (mul (raise 5 v0) (raise 2 v21)) (mul t22 (mul (raise 5 t23) t24))) (by decide) rfl
  · rcases c0 with t23|t23
    · exact finish 54 ⟨133,0,0,0,0,0,0,0⟩ hu
          (mul (mul (raise 277 v4) (mul (raise 12 v8) (raise 147 v13))) (mul (raise 235 v20) (mul (raise 105 v21) (raise 638 t23)))) (by decide) rfl
    · rcases c25 with t24|t24
      · exact finish 1 ⟨0,0,0,0,0,0,0,17⟩ hu
            (mul (mul (raise 2 v0) (mul (raise 5 v3) v4)) (mul v21 (mul (raise 2 t23) (raise 3 t24)))) (by decide) rfl
      · rcases c24 with t25|t25
        · exact finish 2 ⟨1,0,0,0,0,0,0,0⟩ hu
              (mul (mul (raise 5 v4) (raise 5 v21)) (mul (raise 14 t23) (raise 4 t25))) (by decide) rfl
        · rcases c7 with t26|t26|t26
          · exact finish 5 ⟨0,0,0,0,0,0,0,0⟩ hu
                (mul (mul (raise 6 v0) (mul v3 (raise 7 v4))) (mul (mul (raise 34 t23) (raise 7 t24)) (mul (raise 13 t25) (raise 8 t26)))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,0,0,0,19⟩ hu
                (mul (mul (raise 9 v1) (raise 14 t23)) (mul t24 (mul (raise 2 t25) (raise 5 t26)))) (by decide) rfl
          · exact finish 7 ⟨11,0,0,1,0,0,0,36⟩ hu
                (mul (mul (raise 50 t23) (raise 9 t24)) (mul (raise 13 t25) (raise 9 t26))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma at_cc_21 {a b X R I L : ℕ}
    (core : AtCC.Core a b X R I L) (bk : AtCC.B2 b R I L)
    (st : AtCC.Stage 1 a X I L) :
    X^7*R^7 ≤ 2^40*a^9*b^2*I^2*L^5 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,I,L,1,2⟩ t := core.pos
  have hf := at_cc_21_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf core.v0 core.v1 core.v3 core.v4 core.v8 bk.v13 bk.v14 bk.v17 (by simpa only [pow_one, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] using st.v1) (by simpa only [pow_one, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] using st.v2) core.c0 core.c7 bk.c22 (by simpa only [pow_one, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] using st.c1) (by simpa only [pow_one, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] using st.c2)
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 5500000 in
private lemma at_cc_22_coeff (hu : ∀ r, 0 < val u r)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v4 : cmp u ⟨1,2,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩)
    (v5 : cmp u ⟨0,2,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩)
    (v7 : cmp u ⟨9,0,0,0,0,0,0,33⟩ ⟨0,0,7,0,0,0,0,0⟩)
    (v8 : cmp u ⟨0,0,0,7,0,0,0,0⟩ ⟨0,2,0,0,2,5,0,25⟩)
    (v11 : cmp u ⟨0,0,0,0,0,0,0,2⟩ ⟨0,0,0,0,0,1,0,0⟩)
    (v12 : cmp u ⟨0,4,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,4⟩)
    (v13 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v14 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,0,3,0,0,0,0⟩)
    (v19 : cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v20 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,3,0,0,0,0,0⟩)
    (v21 : cmp u ⟨0,0,3,0,1,0,0,0⟩ ⟨10,0,0,0,0,2,0,9⟩)
    (c0 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    (c1 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,3⟩)
    (c3 : cmp u ⟨1,2,1,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨1,0,0,0,0,1,0,1⟩ ∨
      cmp u ⟨1,2,0,1,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,0,0,0,0,1,0,1⟩)
    (c4 : cmp u ⟨0,2,2,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,5⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨1,0,0,0,0,1,0,5⟩ ∨
      cmp u ⟨0,2,0,1,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,5⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,0,0,0,0,1,0,5⟩ ∨
      cmp u ⟨1,2,1,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,1,0,0⟩)
    (c7 : cmp u ⟨1,2,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨2,2,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,1,0,3⟩ ∨
      cmp u ⟨2,4,1,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩)
    (c9 : cmp u ⟨0,2,2,0,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,5⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨1,0,0,0,0,1,0,5⟩ ∨
      cmp u ⟨0,2,0,1,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,5⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,0,0,0,0,1,0,5⟩)
    (c15 : cmp u ⟨0,1,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,2,0,0,0,1,0,3⟩)
    (c21 : cmp u ⟨0,4,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,10⟩ ∨
      cmp u ⟨0,0,0,0,2,0,0,0⟩ ⟨0,6,0,0,0,3,0,10⟩)
    (c22 : cmp u ⟨0,8,0,2,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,10⟩ ∨
      cmp u ⟨0,0,0,2,1,0,0,0⟩ ⟨0,4,0,0,0,4,0,10⟩)
    (c23 : cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨3,0,0,0,0,1,0,3⟩)
    (c24 : cmp u ⟨2,0,2,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,0,2,0,1,0,0,0⟩ ⟨8,0,0,0,0,2,0,8⟩)
    (c25 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨4,0,0,0,0,1,0,7⟩ ∨
      cmp u ⟨0,0,5,0,0,0,0,0⟩ ⟨4,0,0,0,1,1,0,7⟩)
    : cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases c23 with t22|t22
  · rcases c22 with t23|t23
    · rcases c21 with t24|t24
      · rcases c0 with t25|t25
        · exact finish 52 ⟨33,0,0,0,0,0,0,0⟩ hu
              (mul (mul (raise 375 v1) (mul (raise 35 v7) (raise 260 v11))) (mul (raise 442 v20) (mul (raise 182 t23) (raise 1560 t25)))) (by decide) rfl
        · exact finish 23 ⟨0,0,0,0,0,65,0,172⟩ hu
              (mul (mul (raise 3 v14) (raise 25 v21)) (mul (raise 43 t22) (mul (raise 31 t24) (raise 170 t25)))) (by decide) rfl
      · rcases c0 with t25|t25
        · exact finish 52 ⟨33,0,0,0,0,0,0,0⟩ hu
              (mul (mul (raise 375 v1) (mul (raise 35 v7) (raise 260 v11))) (mul (raise 442 v20) (mul (raise 182 t23) (raise 1560 t25)))) (by decide) rfl
        · exact finish 23 ⟨0,0,0,0,0,29,0,0⟩ hu
              (mul (mul (raise 41 v14) (mul (raise 25 v21) (raise 43 t22))) (mul (raise 31 t23) (mul (raise 12 t24) (raise 222 t25)))) (by decide) rfl
    · rcases c25 with t24|t24
      · rcases c15 with t25|t25
        · rcases c0 with t26|t26
          · exact finish 8 ⟨0,0,0,0,0,0,0,61⟩ hu
                (mul (mul (raise 19 v1) (mul (raise 14 t22) (raise 7 t23))) (mul (raise 12 t24) (mul (raise 21 t25) (raise 9 t26)))) (by decide) rfl
          · exact finish 7 ⟨0,0,0,0,0,0,0,41⟩ hu
                (mul (mul (raise 11 v1) (mul (raise 19 t22) (raise 5 t23))) (mul (raise 15 t24) (mul (raise 15 t25) (raise 9 t26)))) (by decide) rfl
        · rcases c1 with t26|t26|t26|t26
          · exact finish 12 ⟨0,0,0,0,0,0,0,136⟩ hu
                (mul (mul (raise 31 v4) (mul (raise 9 t22) t23)) (mul (raise 15 t24) (mul (raise 41 t25) (raise 22 t26)))) (by decide) rfl
          · exact finish 4 ⟨0,0,0,0,0,0,0,10⟩ hu
                (mul (mul (raise 7 v1) (mul (raise 14 v4) (raise 3 v5))) (mul (raise 9 t24) (mul (raise 14 t25) (raise 7 t26)))) (by decide) rfl
          · rcases c7 with t27|t27|t27
            · rcases c3 with t28|t28|t28|t28
              · exact finish 2 ⟨0,0,0,0,0,0,0,5⟩ hu
                    (mul (mul (raise 2 v1) (mul (raise 5 t22) (raise 6 t24))) (mul (raise 7 t25) (mul (raise 3 t27) (raise 2 t28)))) (by decide) rfl
              · rcases c0 with t29|t29
                · exact finish 8 ⟨1,0,0,0,0,0,0,0⟩ hu
                      (mul (mul (raise 10 t22) (mul (raise 23 t24) (raise 28 t25))) (mul (raise 29 t27) (mul (raise 18 t28) (raise 18 t29)))) (by decide) rfl
                · exact finish 2 ⟨0,0,0,0,0,0,0,5⟩ hu
                      (mul (mul (raise 5 t22) (mul (raise 6 t24) (raise 5 t25))) (mul (raise 5 t27) (mul (raise 4 t28) (raise 4 t29)))) (by decide) rfl
              · exact finish 1 ⟨0,0,0,0,0,0,0,4⟩ hu
                    (mul (mul v1 (mul (raise 3 t22) (raise 3 t24))) (mul (raise 3 t25) (mul t27 t28))) (by decide) rfl
              · rcases c0 with t29|t29
                · exact finish 2 ⟨0,0,0,0,0,0,0,5⟩ hu
                      (mul (mul (raise 5 t22) (mul (raise 6 t24) (raise 5 t25))) (mul (raise 5 t27) (mul (raise 4 t28) (raise 4 t29)))) (by decide) rfl
                · exact finish 2 ⟨0,0,0,0,0,0,0,11⟩ hu
                      (mul (mul (raise 7 t22) (mul (raise 6 t24) (raise 3 t25))) (mul (raise 3 t27) (mul (raise 4 t28) (raise 4 t29)))) (by decide) rfl
            · rcases c0 with t28|t28
              · rcases c4 with t29|t29|t29|t29|t29|t29
                · exact finish 4 ⟨0,0,0,0,0,0,0,31⟩ hu
                      (mul (mul (raise 3 t24) (mul (raise 9 t25) (raise 10 t26))) (mul (raise 8 t27) (mul (raise 12 t28) (raise 3 t29)))) (by decide) rfl
                · exact finish 1 ⟨0,0,0,0,0,0,0,12⟩ hu
                      (mul (mul (raise 2 t25) (raise 3 t26)) (mul (raise 2 t27) (mul (raise 2 t28) t29))) (by decide) rfl
                · exact finish 2 ⟨0,0,0,0,0,0,0,0⟩ hu
                      (mul (mul (raise 2 v1) (mul (raise 3 t24) (raise 4 t25))) (mul (mul (raise 2 t26) (raise 3 t27)) (mul (raise 10 t28) (raise 4 t29)))) (by decide) rfl
                · exact finish 3 ⟨0,0,0,0,0,0,0,0⟩ hu
                      (mul (mul (raise 2 v4) (mul (raise 2 v5) v12)) (mul (raise 3 t26) (mul (raise 18 t28) (raise 17 t29)))) (by decide) rfl
                · exact finish 16 ⟨0,0,0,0,0,0,0,148⟩ hu
                      (mul (mul (raise 15 t24) (mul (raise 36 t25) (raise 40 t26))) (mul (raise 29 t27) (mul (raise 54 t28) (raise 18 t29)))) (by decide) rfl
                · exact finish 2 ⟨0,0,0,0,0,0,0,59⟩ hu
                      (mul (mul (raise 3 v3) (raise 3 t25)) (mul (raise 5 t26) (mul t27 (raise 6 t29)))) (by decide) rfl
              · exact finish 2 ⟨0,0,0,0,0,0,0,6⟩ hu
                    (mul (mul (raise 6 v1) (raise 4 t22)) (mul (raise 5 t24) (mul (raise 5 t27) (raise 14 t28)))) (by decide) rfl
            · rcases c0 with t28|t28
              · exact finish 4 ⟨0,0,0,0,0,0,0,34⟩ hu
                    (mul (mul (raise 13 v1) (raise 6 t24)) (mul (raise 14 t25) (mul (raise 7 t27) (raise 8 t28)))) (by decide) rfl
              · exact finish 8 ⟨7,0,0,0,0,0,0,9⟩ hu
                    (mul (mul (raise 23 t22) (raise 27 t24)) (mul (raise 13 t25) (mul (raise 10 t27) (raise 30 t28)))) (by decide) rfl
          · rcases c3 with t27|t27|t27|t27
            · exact finish 2 ⟨3,0,0,0,0,0,0,26⟩ hu
                  (mul (mul (raise 5 v1) (raise 2 t22)) (mul (raise 3 t24) (mul (raise 7 t25) (raise 5 t27)))) (by decide) rfl
            · rcases c7 with t28|t28|t28
              · exact finish 3 ⟨0,0,0,0,0,0,0,14⟩ hu
                    (mul (mul (raise 4 v12) (mul (raise 5 t24) (raise 3 t25))) (mul (raise 11 t26) (mul (raise 10 t27) (raise 3 t28)))) (by decide) rfl
              · rcases c4 with t29|t29|t29|t29|t29|t29
                · exact finish 9 ⟨0,0,0,0,0,0,0,0⟩ hu
                      (mul (mul (raise 15 v12) (mul (raise 18 t24) (raise 3 t25))) (mul (mul (raise 42 t26) (raise 19 t27)) (mul (raise 5 t28) t29))) (by decide) rfl
                · exact finish 71 ⟨0,0,0,0,0,0,0,0⟩ hu
                      (mul (mul (raise 122 v12) (mul (raise 140 t24) (raise 22 t25))) (mul (mul (raise 331 t26) (raise 144 t27)) (mul (raise 38 t28) (raise 11 t29)))) (by decide) rfl
                · exact finish 49 ⟨0,0,0,0,0,0,0,0⟩ hu
                      (mul (mul (raise 78 v12) (mul (raise 96 t24) (raise 11 t25))) (mul (mul (raise 232 t26) (raise 111 t27)) (mul (raise 27 t28) (raise 11 t29)))) (by decide) rfl
                · exact finish 21 ⟨0,0,0,0,0,0,0,0⟩ hu
                      (mul (mul (raise 35 v12) (mul (raise 38 t24) (raise 101 t26))) (mul (raise 46 t27) (mul (raise 10 t28) (raise 11 t29)))) (by decide) rfl
                · exact finish 75 ⟨0,0,0,0,0,0,0,0⟩ hu
                      (mul (mul (raise 125 v12) (mul (raise 153 t24) (raise 22 t25))) (mul (mul (raise 356 t26) (raise 158 t27)) (mul (raise 42 t28) (raise 11 t29)))) (by decide) rfl
                · exact finish 50 ⟨0,0,0,0,0,0,0,0⟩ hu
                      (mul (mul (raise 87 v12) (mul (raise 102 t24) (raise 11 t25))) (mul (mul (raise 241 t26) (raise 98 t27)) (mul (raise 28 t28) (raise 11 t29)))) (by decide) rfl
              · exact finish 9 ⟨0,0,0,0,0,0,0,31⟩ hu
                    (mul (mul (raise 14 v12) (mul (raise 16 t24) (raise 6 t25))) (mul (raise 37 t26) (mul (raise 23 t27) (raise 3 t28)))) (by decide) rfl
            · exact finish 3 ⟨2,0,0,0,0,0,0,29⟩ hu
                  (mul (mul (raise 5 v1) (raise 8 t22)) (mul (raise 7 t24) (mul (raise 8 t25) (raise 5 t27)))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,0,0,0,24⟩ hu
                  (mul (mul (raise 3 v1) v4) (mul t22 (mul (raise 2 t26) (raise 5 t27)))) (by decide) rfl
      · rcases c15 with t25|t25
        · rcases c0 with t26|t26
          · exact finish 10 ⟨0,0,2,0,0,0,0,23⟩ hu
                (mul (mul (raise 20 v14) (raise 9 v21)) (mul (raise 8 t23) (mul (raise 57 t25) (raise 45 t26)))) (by decide) rfl
          · rcases c24 with t27|t27
            · exact finish 6 ⟨0,0,0,0,0,0,0,62⟩ hu
                  (mul (mul (raise 19 v1) (mul (raise 3 v21) (raise 6 t23))) (mul (raise 14 t25) (mul (raise 2 t26) (raise 7 t27)))) (by decide) rfl
            · rcases c3 with t28|t28|t28|t28
              · exact finish 15 ⟨0,0,0,0,0,0,0,211⟩ hu
                    (mul (mul (raise 59 v1) (mul (raise 17 t23) (raise 7 t24))) (mul (raise 29 t25) (mul (raise 13 t26) (raise 11 t28)))) (by decide) rfl
              · exact finish 3 ⟨5,0,0,0,0,0,0,71⟩ hu
                    (mul (mul (raise 2 v1) t24) (mul (raise 5 t25) (mul (raise 11 t26) (raise 14 t28)))) (by decide) rfl
              · exact finish 13 ⟨0,0,0,0,0,0,0,188⟩ hu
                    (mul (mul (raise 46 v1) (mul (raise 14 t23) (raise 9 t24))) (mul (raise 20 t25) (mul (raise 12 t26) (raise 11 t28)))) (by decide) rfl
              · exact finish 15 ⟨5,0,0,0,0,0,0,321⟩ hu
                    (mul (mul (raise 2 t23) (raise 21 t24)) (mul (raise 11 t25) (mul (raise 33 t26) (raise 46 t28)))) (by decide) rfl
        · rcases c3 with t26|t26|t26|t26
          · exact finish 24 ⟨0,0,0,0,0,0,0,407⟩ hu
                (mul (mul (raise 137 v1) (mul (raise 6 v12) (raise 9 v20))) (mul (raise 13 t23) (mul (raise 68 t25) (raise 58 t26)))) (by decide) rfl
          · rcases c0 with t27|t27
            · rcases c1 with t28|t28|t28|t28
              · exact finish 2 ⟨0,0,0,0,0,0,0,40⟩ hu
                    (mul (mul v1 (raise 2 v12)) (mul (raise 6 t25) (mul (raise 4 t26) (raise 3 t28)))) (by decide) rfl
              · exact finish 7 ⟨0,0,0,0,0,0,0,89⟩ hu
                    (mul (mul (raise 23 v1) (mul (raise 13 v12) (raise 12 v20))) (mul (raise 18 t25) (mul (raise 17 t26) (raise 15 t28)))) (by decide) rfl
              · rcases c7 with t29|t29|t29
                · rcases c4 with t30|t30|t30|t30|t30|t30
                  · exact finish 3 ⟨0,0,0,0,0,0,0,57⟩ hu
                        (mul (mul (raise 8 t25) (mul (raise 12 t26) (raise 2 t27))) (mul (raise 5 t28) (mul (raise 5 t29) t30))) (by decide) rfl
                  · exact finish 3 ⟨0,0,0,0,0,0,0,56⟩ hu
                        (mul (mul (raise 8 t25) (mul (raise 12 t26) (raise 2 t27))) (mul (raise 5 t28) (mul (raise 6 t29) t30))) (by decide) rfl
                  · exact finish 2 ⟨0,0,0,0,0,0,0,32⟩ hu
                        (mul (mul (raise 4 t25) (mul (raise 7 t26) (raise 4 t27))) (mul (raise 3 t28) (mul t29 (raise 3 t30)))) (by decide) rfl
                  · exact finish 2 ⟨0,0,0,0,0,0,0,29⟩ hu
                        (mul (mul (raise 4 t25) (mul (raise 7 t26) (raise 4 t27))) (mul (raise 3 t28) (mul (raise 4 t29) (raise 3 t30)))) (by decide) rfl
                  · exact finish 5 ⟨0,0,0,0,0,0,0,101⟩ hu
                        (mul (mul (raise 13 t25) (mul (raise 19 t26) (raise 4 t27))) (mul (raise 9 t28) (mul (raise 7 t29) (raise 3 t30)))) (by decide) rfl
                  · exact finish 5 ⟨0,0,0,0,0,0,0,101⟩ hu
                        (mul (mul (raise 13 t25) (mul (raise 19 t26) (raise 4 t27))) (mul (raise 9 t28) (mul (raise 10 t29) (raise 3 t30)))) (by decide) rfl
                · rcases c4 with t30|t30|t30|t30|t30|t30
                  · exact finish 1 ⟨3,0,0,0,0,0,0,16⟩ hu
                        (mul (mul (raise 3 t25) (raise 2 t26)) (mul t28 (raise 2 t30))) (by decide) rfl
                  · exact finish 1 ⟨0,0,0,0,0,0,0,12⟩ hu
                        (mul (mul (raise 2 t25) (raise 2 t27)) (mul (raise 3 t28) (mul (raise 2 t29) t30))) (by decide) rfl
                  · exact finish 13 ⟨0,0,0,0,0,0,0,0⟩ hu
                        (mul (mul (raise 30 v1) (mul (raise 9 v13) (raise 40 v20))) (mul (mul (raise 8 t25) (raise 57 t26)) (mul (raise 124 t27) (raise 57 t30)))) (by decide) rfl
                  · exact finish 1 ⟨0,0,0,0,0,0,0,2⟩ hu
                        (mul (mul v12 (raise 6 t27)) (mul t28 (raise 5 t30))) (by decide) rfl
                  · exact finish 8 ⟨0,0,0,0,0,0,0,149⟩ hu
                        (mul (mul (raise 18 t25) (mul (raise 15 t26) (raise 12 t27))) (mul (raise 20 t28) (mul (raise 7 t29) (raise 9 t30)))) (by decide) rfl
                  · exact finish 2 ⟨0,0,0,0,0,0,0,59⟩ hu
                        (mul (mul (raise 3 v3) (raise 3 t25)) (mul (raise 5 t28) (mul t29 (raise 6 t30)))) (by decide) rfl
                · exact finish 1 ⟨0,0,0,0,0,0,0,3⟩ hu
                      (mul (mul (raise 4 v20) (mul (raise 2 t25) (raise 3 t26))) (mul (raise 10 t27) (mul (raise 3 t28) (raise 3 t29)))) (by decide) rfl
              · rcases c9 with t29|t29|t29|t29
                · exact finish 34 ⟨49,12,0,0,0,0,0,0⟩ hu
                      (mul (mul (raise 41 v12) (raise 101 v20)) (mul (raise 170 t26) (mul (raise 197 t28) (raise 87 t29)))) (by decide) rfl
                · exact finish 1 ⟨4,0,0,0,0,0,0,0⟩ hu
                      (mul (mul (raise 2 v12) (raise 2 v20)) (mul (raise 2 t26) (mul (raise 5 t28) (raise 3 t29)))) (by decide) rfl
                · rcases c4 with t30|t30|t30|t30|t30|t30
                  · exact finish 34 ⟨136,12,0,0,0,0,0,0⟩ hu
                        (mul (mul (raise 41 v12) (raise 101 v20)) (mul (raise 170 t26) (mul (raise 197 t28) (raise 87 t30)))) (by decide) rfl
                  · exact finish 1 ⟨4,0,0,0,0,0,0,0⟩ hu
                        (mul (mul (raise 2 v12) (raise 2 v20)) (mul (raise 2 t26) (mul (raise 5 t28) (raise 3 t30)))) (by decide) rfl
                  · exact finish 1 ⟨0,0,0,0,0,0,0,7⟩ hu
                        (mul (mul v1 (mul v20 (raise 5 t26))) (mul (raise 4 t28) (mul (raise 2 t29) t30))) (by decide) rfl
                  · exact finish 1 ⟨0,0,0,0,0,0,0,7⟩ hu
                        (mul (mul v1 (raise 3 t26)) (mul (raise 3 t28) (mul (raise 2 t29) (raise 2 t30)))) (by decide) rfl
                  · exact finish 3 ⟨0,0,0,0,0,0,0,21⟩ hu
                        (mul (mul (raise 3 v1) (mul (raise 4 v20) (raise 15 t26))) (mul (raise 13 t28) (mul (raise 8 t29) (raise 2 t30)))) (by decide) rfl
                  · exact finish 1 ⟨0,0,0,0,0,0,0,8⟩ hu
                        (mul (mul v1 (mul v20 (raise 4 t26))) (mul (raise 4 t28) (mul (raise 3 t29) t30))) (by decide) rfl
                · exact finish 1 ⟨0,0,0,0,0,0,0,5⟩ hu
                      (mul (mul (raise 3 v1) (raise 2 v4)) (mul t26 (mul (raise 3 t28) (raise 4 t29)))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,0,0,0,23⟩ hu
                  (mul (mul (raise 2 v1) v12) (mul (raise 5 t26) (raise 6 t27))) (by decide) rfl
          · exact finish 9 ⟨4,0,0,0,0,0,0,160⟩ hu
                (mul (mul (raise 38 v1) (raise 6 t23)) (mul (raise 5 t24) (mul (raise 16 t25) (raise 19 t26)))) (by decide) rfl
          · rcases c0 with t27|t27
            · exact finish 1 ⟨0,0,0,0,0,0,0,24⟩ hu
                  (mul (mul v1 (raise 2 v5)) (mul (raise 7 t26) (raise 6 t27))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,0,0,0,28⟩ hu
                  (mul (mul (raise 3 v1) (raise 2 t22)) (mul (raise 5 t26) (raise 2 t27))) (by decide) rfl
  · rcases c0 with t23|t23
    · rcases c15 with t24|t24
      · exact finish 2 ⟨0,0,0,0,0,4,0,30⟩ hu
            (mul (mul (raise 3 v20) (raise 6 t22)) (mul (raise 11 t23) (raise 7 t24))) (by decide) rfl
      · rcases c1 with t25|t25|t25|t25
        · exact finish 3 ⟨0,0,0,0,0,5,0,57⟩ hu
              (mul (mul (raise 5 v4) v12) (mul v20 (mul (raise 10 t24) (raise 8 t25)))) (by decide) rfl
        · exact finish 7 ⟨0,0,0,0,0,0,0,72⟩ hu
              (mul (mul (raise 6 v1) (mul (raise 13 v12) (raise 12 v20))) (mul (raise 17 t22) (mul (raise 18 t24) (raise 15 t25)))) (by decide) rfl
        · rcases c7 with t26|t26|t26
          · rcases c22 with t27|t27
            · exact finish 9 ⟨0,0,0,0,0,0,0,142⟩ hu
                  (mul (mul (raise 25 t22) (mul (raise 10 t23) (raise 26 t24))) (mul (raise 3 t25) (mul (raise 6 t26) (raise 4 t27)))) (by decide) rfl
            · rcases c4 with t28|t28|t28|t28|t28|t28
              · exact finish 3 ⟨0,0,4,0,0,1,0,39⟩ hu
                    (mul (mul (raise 5 t22) (raise 9 t24)) (mul (raise 3 t25) (raise 6 t28))) (by decide) rfl
              · exact finish 2 ⟨0,0,4,0,0,0,0,18⟩ hu
                    (mul (mul (raise 3 t22) (raise 6 t24)) (mul (raise 2 t25) (mul (raise 4 t26) (raise 5 t28)))) (by decide) rfl
              · exact finish 1 ⟨0,0,0,0,0,0,0,6⟩ hu
                    (mul (mul v20 (raise 3 t22)) (mul (raise 4 t23) (mul (raise 2 t24) (raise 3 t28)))) (by decide) rfl
              · exact finish 3 ⟨0,0,0,0,0,0,0,26⟩ hu
                    (mul (mul (raise 7 t22) (mul (raise 6 t23) (raise 6 t24))) (mul t25 (mul (raise 6 t26) (raise 8 t28)))) (by decide) rfl
              · exact finish 1 ⟨1,0,0,0,0,0,0,20⟩ hu
                    (mul (mul (raise 2 t22) (raise 3 t24)) (mul t25 (raise 2 t28))) (by decide) rfl
              · exact finish 1 ⟨1,0,0,0,0,0,0,20⟩ hu
                    (mul (mul (raise 2 t22) (raise 3 t24)) (mul t25 (mul (raise 2 t26) (raise 2 t28)))) (by decide) rfl
          · rcases c4 with t27|t27|t27|t27|t27|t27
            · exact finish 5 ⟨0,0,6,0,0,0,0,65⟩ hu
                  (mul (mul (raise 9 t22) (raise 15 t24)) (mul (raise 5 t25) (mul t26 (raise 9 t27)))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,0,0,0,12⟩ hu
                  (mul (mul (raise 2 t23) (raise 2 t24)) (mul (raise 3 t25) (mul (raise 2 t26) t27))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,0,0,0,6⟩ hu
                  (mul (mul v20 (raise 3 t22)) (mul (raise 4 t23) (mul (raise 2 t24) (raise 3 t27)))) (by decide) rfl
            · exact finish 3 ⟨0,0,0,0,0,0,0,0⟩ hu
                  (mul (mul (raise 2 v4) (mul (raise 2 v5) v12)) (mul (raise 18 t23) (mul (raise 3 t25) (raise 17 t27)))) (by decide) rfl
            · exact finish 3 ⟨0,0,0,0,0,0,0,54⟩ hu
                  (mul (mul (raise 5 t22) (mul (raise 2 t23) (raise 8 t24))) (mul (raise 5 t25) (mul (raise 2 t26) (raise 4 t27)))) (by decide) rfl
            · exact finish 2 ⟨0,0,0,0,0,0,0,59⟩ hu
                  (mul (mul (raise 3 v3) (raise 3 t24)) (mul (raise 5 t25) (mul t26 (raise 6 t27)))) (by decide) rfl
          · rcases c3 with t27|t27|t27|t27
            · exact finish 47 ⟨0,0,0,0,0,0,0,0⟩ hu
                  (mul (mul (raise 206 v20) (mul (raise 117 t22) (raise 458 t23))) (mul (mul (raise 118 t24) (raise 93 t25)) (mul (raise 138 t26) (raise 24 t27)))) (by decide) rfl
            · exact finish 3 ⟨0,0,0,0,0,0,0,0⟩ hu
                  (mul (mul (raise 14 v20) (mul t22 (raise 34 t23))) (mul (mul (raise 6 t24) (raise 9 t25)) (mul (raise 10 t26) (raise 8 t27)))) (by decide) rfl
            · exact finish 8 ⟨0,0,0,0,0,0,0,0⟩ hu
                  (mul (mul (raise 35 v20) (mul (raise 21 t22) (raise 80 t23))) (mul (mul (raise 19 t24) (raise 15 t25)) (mul (raise 24 t26) (raise 3 t27)))) (by decide) rfl
            · exact finish 13 ⟨0,0,0,0,0,0,0,0⟩ hu
                  (mul (mul (raise 58 v20) (mul (raise 27 t22) (raise 142 t23))) (mul (mul (raise 26 t24) (raise 27 t25)) (mul (raise 42 t26) (raise 12 t27)))) (by decide) rfl
        · rcases c4 with t26|t26|t26|t26|t26|t26
          · exact finish 2 ⟨7,0,0,0,0,0,0,24⟩ hu
                (mul (mul v1 v20) (mul (raise 3 t22) (mul (raise 7 t24) (raise 5 t26)))) (by decide) rfl
          · exact finish 6 ⟨0,0,0,0,0,0,0,78⟩ hu
                (mul (mul (raise 22 v1) v8) (mul (raise 5 v12) (mul (raise 15 t24) (raise 10 t26)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,12⟩ hu
                (mul (mul (raise 3 t22) (raise 2 t24)) (mul t25 (raise 2 t26))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,4⟩ hu
                (mul (mul (raise 2 v1) (raise 2 v4)) (mul t22 (mul (raise 3 t25) (raise 4 t26)))) (by decide) rfl
          · exact finish 8 ⟨0,0,0,0,0,0,0,153⟩ hu
                (mul (mul (raise 24 v1) (mul (raise 2 v12) (raise 3 v20))) (mul (raise 13 t22) (mul (raise 27 t24) (raise 15 t26)))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,0,0,0,45⟩ hu
                (mul (mul (raise 9 v1) (raise 5 v5)) (mul v20 (mul (raise 7 t24) (raise 8 t26)))) (by decide) rfl
    · rcases c22 with t24|t24
      · exact finish 2 ⟨0,0,0,0,0,4,0,40⟩ hu
            (mul (mul v19 (raise 6 t22)) (mul (raise 12 t23) t24)) (by decide) rfl
      · rcases c7 with t25|t25|t25
        · rcases c3 with t26|t26|t26|t26
          · exact finish 16 ⟨0,0,0,0,0,0,0,134⟩ hu
                (mul (mul (raise 8 v20) (mul (raise 67 t22) (raise 78 t23))) (mul (raise 17 t24) (mul (raise 55 t25) (raise 2 t26)))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,0,0,0,18⟩ hu
                (mul (mul v20 (mul (raise 8 t22) (raise 10 t23))) (mul (raise 2 t24) (mul (raise 7 t25) t26))) (by decide) rfl
          · exact finish 18 ⟨0,0,0,0,0,0,0,156⟩ hu
                (mul (mul (raise 8 v20) (mul (raise 75 t22) (raise 86 t23))) (mul (raise 19 t24) (mul (raise 61 t25) (raise 2 t26)))) (by decide) rfl
          · exact finish 3 ⟨0,0,0,0,0,0,0,29⟩ hu
                (mul (mul v20 (mul (raise 12 t22) (raise 14 t23))) (mul (raise 3 t24) (mul (raise 10 t25) t26))) (by decide) rfl
        · rcases c4 with t26|t26|t26|t26|t26|t26
          · exact finish 35 ⟨0,0,0,0,0,0,0,564⟩ hu
                (mul (mul (raise 17 v12) (mul (raise 9 v20) (raise 133 t22))) (mul (raise 228 t23) (mul (raise 42 t25) (raise 3 t26)))) (by decide) rfl
          · exact finish 26 ⟨0,0,0,0,0,0,0,420⟩ hu
                (mul (mul (raise 14 v12) (mul (raise 6 v20) (raise 97 t22))) (mul (raise 168 t23) (mul (raise 30 t25) (raise 3 t26)))) (by decide) rfl
          · exact finish 5 ⟨0,0,0,0,0,0,0,80⟩ hu
                (mul (mul (raise 2 v12) (mul v20 (raise 19 t22))) (mul (raise 32 t23) (mul (raise 6 t25) t26))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,0,0,0,32⟩ hu
                (mul (mul v12 (raise 7 t22)) (mul (raise 12 t23) (mul (raise 2 t25) t26))) (by decide) rfl
          · exact finish 23 ⟨0,0,0,0,0,0,0,378⟩ hu
                (mul (mul (raise 11 v12) (mul (raise 6 v20) (raise 88 t22))) (mul (raise 150 t23) (mul (raise 27 t25) (raise 3 t26)))) (by decide) rfl
          · exact finish 14 ⟨0,0,0,0,0,0,0,237⟩ hu
                (mul (mul (raise 8 v12) (mul (raise 3 v20) (raise 52 t22))) (mul (raise 90 t23) (mul (raise 15 t25) (raise 3 t26)))) (by decide) rfl
        · exact finish 31 ⟨0,0,0,0,0,0,0,486⟩ hu
              (mul (mul (raise 19 v12) (mul (raise 6 v20) (raise 107 t22))) (mul (raise 174 t23) (mul (raise 12 t24) (raise 21 t25)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma at_cc_22 {a b X R I L : ℕ}
    (core : AtCC.Core a b X R I L) (bk : AtCC.B2 b R I L)
    (st : AtCC.Stage 2 a X I L) :
    X^7*R^7 ≤ 2^40*a^9*b^2*I^2*L^5 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,I,L,1,2⟩ t := core.pos
  have hf := at_cc_22_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf core.v1 core.v3 core.v4 core.v5 core.v7 core.v8 core.v11 core.v12 bk.v13 bk.v14 st.v0 st.v1 st.v2 core.c0 core.c1 core.c3 core.c4 core.c7 core.c9 bk.c15 bk.c21 bk.c22 st.c0 st.c1 st.c2
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

end PairBudget

namespace PairBudget

variable {u : Exp}

set_option maxHeartbeats 5500000 in
private lemma at_cc_23_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v5 : cmp u ⟨0,2,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩)
    (v8 : cmp u ⟨0,0,0,7,0,0,0,0⟩ ⟨0,2,0,0,2,5,0,25⟩)
    (v11 : cmp u ⟨0,0,0,0,0,0,0,2⟩ ⟨0,0,0,0,0,1,0,0⟩)
    (v12 : cmp u ⟨0,4,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,4⟩)
    (v13 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v14 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,0,3,0,0,0,0⟩)
    (v17 : cmp u ⟨0,0,0,13,0,0,0,0⟩ ⟨0,16,0,0,0,6,0,48⟩)
    (v18 : cmp u ⟨0,0,0,2,1,0,0,0⟩ ⟨0,6,0,0,0,2,0,11⟩)
    (v19 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v20 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,4,0,0,0,0,0⟩)
    (v21 : cmp u ⟨0,0,4,0,1,0,0,0⟩ ⟨14,0,0,0,0,2,0,9⟩)
    (c0 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    (c1 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,3⟩)
    (c3 : cmp u ⟨1,2,1,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨1,0,0,0,0,1,0,1⟩ ∨
      cmp u ⟨1,2,0,1,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,0,0,0,0,1,0,1⟩)
    (c4 : cmp u ⟨0,2,2,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,5⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨1,0,0,0,0,1,0,5⟩ ∨
      cmp u ⟨0,2,0,1,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,5⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,0,0,0,0,1,0,5⟩ ∨
      cmp u ⟨1,2,1,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,1,0,0⟩)
    (c7 : cmp u ⟨1,2,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨2,2,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,1,0,3⟩ ∨
      cmp u ⟨2,4,1,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩)
    (c9 : cmp u ⟨0,2,2,0,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,5⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨1,0,0,0,0,1,0,5⟩ ∨
      cmp u ⟨0,2,0,1,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,5⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,0,0,0,0,1,0,5⟩)
    (c15 : cmp u ⟨0,1,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,2,0,0,0,1,0,3⟩)
    (c16 : cmp u ⟨0,4,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,3,0,0,0,2,0,6⟩)
    (c21 : cmp u ⟨0,4,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,10⟩ ∨
      cmp u ⟨0,0,0,0,2,0,0,0⟩ ⟨0,6,0,0,0,3,0,10⟩)
    (c22 : cmp u ⟨0,8,0,2,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,10⟩ ∨
      cmp u ⟨0,0,0,2,1,0,0,0⟩ ⟨0,4,0,0,0,4,0,10⟩)
    (c23 : cmp u ⟨1,0,3,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨5,0,0,0,0,1,0,3⟩)
    (c25 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨6,0,0,0,0,1,0,7⟩ ∨
      cmp u ⟨0,0,7,0,0,0,0,0⟩ ⟨6,0,0,0,1,1,0,7⟩)
    : cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases c21 with t22|t22
  · rcases c22 with t23|t23
    · rcases c23 with t24|t24
      · rcases c15 with t25|t25
        · rcases c16 with t26|t26
          · rcases c0 with t27|t27
            · rcases c1 with t28|t28|t28|t28
              · exact finish 64 ⟨0,0,0,59,0,86,0,112⟩ hu
                    (mul (mul (raise 39 v17) (raise 128 t26)) (mul (raise 16 t27) (raise 144 t28))) (by decide) rfl
              · exact finish 84 ⟨0,0,84,23,0,0,0,0⟩ hu
                    (mul (mul (raise 30 v11) (raise 47 v17)) (mul (raise 54 v21) (mul (raise 222 t26) (raise 152 t28)))) (by decide) rfl
              · exact finish 248 ⟨0,0,0,0,0,0,0,0⟩ hu
                    (mul (mul (raise 258 v11) (mul (raise 140 v14) (raise 88 v17))) (mul (mul (raise 227 v18) (raise 863 t26)) (mul (raise 1178 t27) (raise 558 t28)))) (by decide) rfl
              · exact finish 42 ⟨0,0,0,0,0,60,0,200⟩ hu
                    (mul (mul (raise 16 v17) (raise 27 v21)) (mul (raise 111 t26) (mul (raise 100 t27) (raise 86 t28)))) (by decide) rfl
            · exact finish 21 ⟨0,0,0,0,0,99,0,514⟩ hu
                  (mul (mul (raise 102 v1) v17) (mul (raise 15 t24) (mul (raise 27 t26) (raise 134 t27)))) (by decide) rfl
          · rcases c0 with t27|t27
            · rcases c25 with t28|t28
              · rcases c1 with t29|t29|t29|t29
                · exact finish 228 ⟨0,0,0,0,0,0,0,0⟩ hu
                      (mul (mul (raise 99 t22) (mul (raise 292 t24) (raise 798 t25))) (mul (mul (raise 407 t26) (raise 429 t27)) (mul (raise 326 t28) (raise 97 t29)))) (by decide) rfl
                · exact finish 252 ⟨0,0,0,0,0,0,0,0⟩ hu
                      (mul (mul (raise 89 t22) (mul (raise 384 t24) (raise 882 t25))) (mul (mul (raise 409 t26) (raise 321 t27)) (mul (raise 442 t28) (raise 97 t29)))) (by decide) rfl
                · exact finish 47 ⟨0,0,0,0,0,0,0,0⟩ hu
                      (mul (mul (raise 37 t22) (mul (raise 67 t24) (raise 116 t25))) (mul (mul (raise 109 t26) (raise 31 t27)) (mul (raise 17 t28) (raise 97 t29)))) (by decide) rfl
                · exact finish 4 ⟨0,0,0,0,0,7,0,0⟩ hu
                      (mul (mul (raise 3 t22) (mul (raise 6 t24) (raise 9 t25))) (mul (raise 3 t26) (mul (raise 7 t28) (raise 10 t29)))) (by decide) rfl
              · rcases c1 with t29|t29|t29|t29
                · exact finish 216 ⟨424,0,0,0,0,0,0,0⟩ hu
                      (mul (mul (raise 171 t22) (mul (raise 756 t25) (raise 525 t26))) (mul (raise 297 t27) (mul (raise 30 t28) (raise 335 t29)))) (by decide) rfl
                · exact finish 22 ⟨0,0,0,0,0,0,0,17⟩ hu
                      (mul (mul (raise 87 v1) (mul (raise 16 t22) (raise 77 t25))) (mul (raise 53 t26) (mul (raise 4 t28) (raise 13 t29)))) (by decide) rfl
                · exact finish 55 ⟨0,0,0,0,0,0,0,0⟩ hu
                      (mul (mul (raise 48 t22) (mul (raise 35 t24) (raise 139 t25))) (mul (mul (raise 129 t26) (raise 54 t27)) (mul (raise 17 t28) (raise 107 t29)))) (by decide) rfl
                · exact finish 16 ⟨0,0,0,0,0,0,0,0⟩ hu
                      (mul (mul (raise 72 v1) (mul (raise 44 v11) (raise 5 v20))) (mul (mul (raise 29 t22) (raise 26 t25)) (mul (raise 18 t26) (raise 60 t29)))) (by decide) rfl
            · exact finish 104 ⟨0,0,0,0,0,0,0,0⟩ hu
                  (mul (mul (raise 354 v1) (mul (raise 23 v21) (raise 109 t22))) (mul (mul (raise 94 t24) (raise 265 t25)) (mul (raise 237 t26) (raise 198 t27)))) (by decide) rfl
        · exact finish 7 ⟨0,0,0,0,0,0,0,56⟩ hu
              (mul (mul (raise 34 v1) (mul (raise 11 v14) (raise 2 t22))) (mul (raise 6 t23) (mul (raise 5 t24) (raise 35 t25)))) (by decide) rfl
      · rcases c15 with t25|t25
        · rcases c16 with t26|t26
          · rcases c0 with t27|t27
            · rcases c1 with t28|t28|t28|t28
              · exact finish 64 ⟨0,0,0,59,0,86,0,112⟩ hu
                    (mul (mul (raise 39 v17) (raise 128 t26)) (mul (raise 16 t27) (raise 144 t28))) (by decide) rfl
              · exact finish 9 ⟨0,0,0,2,0,0,0,39⟩ hu
                    (mul (mul (raise 3 v1) (raise 5 v17)) (mul (raise 15 t24) (mul (raise 18 t26) (raise 5 t28)))) (by decide) rfl
              · exact finish 39 ⟨0,0,0,0,0,0,0,0⟩ hu
                    (mul (mul (raise 13 v14) (mul (raise 18 v17) (raise 22 v18))) (mul (mul (raise 43 t24) (raise 113 t26)) (mul (raise 110 t27) (raise 34 t28)))) (by decide) rfl
              · exact finish 15 ⟨0,0,0,0,0,6,0,101⟩ hu
                    (mul (mul (raise 7 v17) (raise 27 t24)) (mul (raise 30 t26) (mul (raise 10 t27) (raise 14 t28)))) (by decide) rfl
            · exact finish 45 ⟨0,0,0,0,0,66,0,127⟩ hu
                  (mul (mul (raise 13 v17) (raise 24 v19)) (mul (raise 66 t22) (mul (raise 81 t24) (raise 146 t27)))) (by decide) rfl
          · rcases c0 with t27|t27
            · rcases c1 with t28|t28|t28|t28
              · exact finish 141 ⟨0,0,0,0,0,0,0,0⟩ hu
                    (mul (mul (raise 29 v17) (mul (raise 138 t22) (raise 209 t24))) (mul (mul (raise 305 t25) (raise 161 t26)) (mul (raise 192 t27) (raise 56 t28)))) (by decide) rfl
              · exact finish 65 ⟨0,0,0,0,0,0,0,0⟩ hu
                    (mul (mul (raise 17 v17) (mul (raise 66 t22) (raise 117 t24))) (mul (mul (raise 117 t25) (raise 53 t26)) (mul (raise 32 t27) (raise 24 t28)))) (by decide) rfl
              · exact finish 1 ⟨0,0,0,0,0,0,0,0⟩ hu
                    (mul (mul t22 (mul t24 (raise 3 t25))) (mul (raise 2 t26) (mul (raise 3 t27) t28))) (by decide) rfl
              · exact finish 25 ⟨0,0,0,0,0,0,0,0⟩ hu
                    (mul (mul (raise 4 v17) (mul (raise 27 t22) (raise 45 t24))) (mul (mul (raise 51 t25) (raise 28 t26)) (mul (raise 19 t27) (raise 21 t28)))) (by decide) rfl
            · exact finish 615 ⟨0,0,0,0,0,0,0,0⟩ hu
                  (mul (mul (raise 143 v17) (mul (raise 328 v19) (raise 798 t22))) (mul (mul (raise 1107 t24) (raise 659 t25)) (mul (raise 555 t26) (raise 1128 t27)))) (by decide) rfl
        · exact finish 30 ⟨0,0,0,0,0,0,0,570⟩ hu
              (mul (mul (raise 4 v14) (mul (raise 16 v19) (raise 3 t22))) (mul (raise 15 t23) (mul (raise 54 t24) (raise 96 t25)))) (by decide) rfl
    · rcases c15 with t24|t24
      · rcases c0 with t25|t25
        · exact finish 4 ⟨0,0,0,0,0,0,0,54⟩ hu
              (mul (mul (raise 18 v1) (mul (raise 3 v19) t22)) (mul (raise 5 t23) (mul (raise 9 t24) t25))) (by decide) rfl
        · exact finish 12 ⟨0,0,0,0,0,0,0,166⟩ hu
              (mul (mul (raise 54 v1) (mul (raise 10 v19) (raise 3 t22))) (mul (raise 15 t23) (mul (raise 26 t24) (raise 2 t25)))) (by decide) rfl
      · exact finish 552 ⟨0,0,0,0,0,0,0,0⟩ hu
            (mul (mul (raise 2484 v1) (mul (raise 72 v13) (raise 102 v17))) (mul (mul (raise 460 v19) (raise 889 t22)) (mul (raise 317 t23) (raise 880 t24)))) (by decide) rfl
  · rcases c22 with t23|t23
    · rcases c23 with t24|t24
      · rcases c15 with t25|t25
        · rcases c25 with t26|t26
          · rcases c1 with t27|t27|t27|t27
            · exact finish 21 ⟨0,0,0,21,2,0,0,0⟩ hu
                  (mul (mul (raise 7 v0) (raise 35 t22)) (mul (raise 13 t23) (mul (raise 71 t25) (raise 49 t27)))) (by decide) rfl
            · exact finish 366 ⟨383,0,0,0,0,0,0,0⟩ hu
                  (mul (mul (raise 418 t22) (mul (raise 159 t23) (raise 545 t24))) (mul (raise 1122 t25) (mul (raise 576 t26) (raise 309 t27)))) (by decide) rfl
            · exact finish 273 ⟨0,0,0,0,0,0,0,239⟩ hu
                  (mul (mul (raise 11 v17) (mul (raise 433 t22) (raise 243 t23))) (mul (raise 399 t24) (mul (raise 284 t25) (raise 714 t27)))) (by decide) rfl
            · exact finish 124 ⟨0,0,0,0,0,0,0,0⟩ hu
                  (mul (mul (raise 59 v11) (mul (raise 113 t22) (raise 78 t23))) (mul (mul (raise 216 t24) (raise 246 t25)) (mul (raise 222 t26) (raise 220 t27)))) (by decide) rfl
          · rcases c1 with t27|t27|t27|t27
            · exact finish 6 ⟨8,0,0,0,0,0,0,24⟩ hu
                  (mul (mul (raise 9 t22) (raise 3 t23)) (mul (raise 18 t25) (mul (raise 3 t26) (raise 7 t27)))) (by decide) rfl
            · exact finish 42 ⟨0,0,0,0,0,0,0,58⟩ hu
                  (mul (mul (raise 162 v1) (mul (raise 67 t22) (raise 31 t23))) (mul (raise 116 t25) (mul (raise 9 t26) (raise 23 t27)))) (by decide) rfl
            · exact finish 49 ⟨0,0,0,0,0,0,0,123⟩ hu
                  (mul (mul (raise 78 t22) (mul (raise 36 t23) (raise 53 t24))) (mul (raise 82 t25) (mul (raise 11 t26) (raise 107 t27)))) (by decide) rfl
            · exact finish 218 ⟨0,0,0,0,0,0,0,0⟩ hu
                  (mul (mul (raise 242 v11) (mul (raise 19 v14) (raise 138 v21))) (mul (mul (raise 189 t22) (raise 322 t23)) (mul (raise 5 t26) (raise 939 t27)))) (by decide) rfl
        · rcases c25 with t26|t26
          · exact finish 5 ⟨0,0,0,0,0,0,0,48⟩ hu
                (mul (mul (raise 14 v1) (mul (raise 5 v14) (raise 4 t23))) (mul (raise 7 t24) (mul (raise 21 t25) (raise 4 t26)))) (by decide) rfl
          · rcases c1 with t27|t27|t27|t27
            · exact finish 238 ⟨0,0,0,0,0,0,0,3395⟩ hu
                  (mul (mul (raise 120 v14) (mul (raise 67 v21) (raise 155 t23))) (mul (raise 858 t25) (mul (raise 198 t26) (raise 4 t27)))) (by decide) rfl
            · exact finish 52 ⟨0,0,0,0,0,0,0,740⟩ hu
                  (mul (mul (raise 26 v14) (mul (raise 15 v21) (raise 34 t23))) (mul (raise 187 t25) (mul (raise 43 t26) t27))) (by decide) rfl
            · exact finish 50 ⟨0,0,0,0,0,0,0,701⟩ hu
                  (mul (mul (raise 28 v14) (mul (raise 13 v21) (raise 33 t23))) (mul (raise 182 t25) (mul (raise 42 t26) (raise 4 t27)))) (by decide) rfl
            · exact finish 10 ⟨0,0,0,0,0,0,0,133⟩ hu
                  (mul (mul (raise 6 v14) (mul (raise 3 v21) (raise 7 t23))) (mul (raise 36 t25) (mul (raise 8 t26) (raise 2 t27)))) (by decide) rfl
      · rcases c15 with t25|t25
        · rcases c0 with t26|t26
          · rcases c1 with t27|t27|t27|t27
            · exact finish 52 ⟨0,0,0,0,0,0,0,423⟩ hu
                  (mul (mul (raise 60 t22) (mul (raise 21 t23) (raise 80 t24))) (mul (raise 161 t25) (mul (raise 73 t26) (raise 17 t27)))) (by decide) rfl
            · exact finish 60 ⟨0,0,0,0,0,0,0,577⟩ hu
                  (mul (mul (raise 64 t22) (mul (raise 19 t23) (raise 108 t24))) (mul (raise 191 t25) (mul (raise 45 t26) (raise 17 t27)))) (by decide) rfl
            · rcases c3 with t28|t28|t28|t28
              · exact finish 23 ⟨0,0,0,0,0,0,0,0⟩ hu
                    (mul (mul (raise 36 t22) (mul (raise 19 t23) (raise 7 t24))) (mul (mul (raise 37 t25) (raise 67 t26)) (mul (raise 49 t27) (raise 24 t28)))) (by decide) rfl
              · exact finish 43 ⟨0,0,0,0,0,0,0,0⟩ hu
                    (mul (mul (raise 60 t22) (mul (raise 47 t23) (raise 11 t24))) (mul (mul (raise 65 t25) (raise 167 t26)) (mul (raise 77 t27) (raise 24 t28)))) (by decide) rfl
              · exact finish 139 ⟨0,0,0,0,0,0,0,0⟩ hu
                    (mul (mul (raise 204 t22) (mul (raise 143 t23) (raise 83 t24))) (mul (mul (raise 209 t25) (raise 503 t26)) (mul (raise 221 t27) (raise 48 t28)))) (by decide) rfl
              · exact finish 179 ⟨0,0,0,0,0,0,0,0⟩ hu
                    (mul (mul (raise 252 t22) (mul (raise 199 t23) (raise 91 t24))) (mul (mul (raise 265 t25) (raise 703 t26)) (mul (raise 277 t27) (raise 48 t28)))) (by decide) rfl
            · exact finish 15 ⟨0,0,0,0,0,0,0,106⟩ hu
                  (mul (mul (raise 16 t22) (mul (raise 9 t23) (raise 27 t24))) (mul (raise 35 t25) (mul (raise 7 t26) (raise 17 t27)))) (by decide) rfl
          · exact finish 15 ⟨0,0,0,0,0,0,0,155⟩ hu
                (mul (mul (raise 8 v19) (mul (raise 16 t22) (raise 9 t23))) (mul (raise 27 t24) (mul (raise 27 t25) (raise 33 t26)))) (by decide) rfl
        · rcases c0 with t26|t26
          · exact finish 5 ⟨0,0,0,0,0,0,0,93⟩ hu
                (mul (mul v14 (mul (raise 2 v19) (raise 3 t23))) (mul (raise 9 t24) (mul (raise 16 t25) (raise 2 t26)))) (by decide) rfl
          · exact finish 15 ⟨0,0,0,0,0,0,0,279⟩ hu
                (mul (mul (raise 5 v14) (mul (raise 8 v19) (raise 9 t23))) (mul (raise 27 t24) (mul (raise 48 t25) (raise 6 t26)))) (by decide) rfl
    · rcases c15 with t24|t24
      · rcases c23 with t25|t25
        · exact finish 7 ⟨0,0,0,0,0,3,0,107⟩ hu
              (mul (mul (raise 34 v1) v14) (mul (raise 8 t23) (mul (raise 18 t24) (raise 5 t25)))) (by decide) rfl
        · rcases c0 with t26|t26
          · exact finish 2 ⟨0,0,0,0,0,0,0,34⟩ hu
                (mul (mul (raise 4 v1) (mul v19 (raise 2 t23))) (mul (raise 5 t24) (mul (raise 2 t25) t26))) (by decide) rfl
          · exact finish 3 ⟨0,0,0,0,0,0,0,53⟩ hu
                (mul (mul (raise 6 v1) (mul (raise 2 v19) (raise 3 t23))) (mul (raise 7 t24) (mul (raise 3 t25) t26))) (by decide) rfl
      · rcases c23 with t25|t25
        · rcases c25 with t26|t26
          · rcases c4 with t27|t27|t27|t27|t27|t27
            · exact finish 2 ⟨0,4,0,0,0,0,0,3⟩ hu
                  (mul (raise 7 t24) (mul (raise 3 t26) (raise 7 t27))) (by decide) rfl
            · exact finish 2 ⟨0,0,0,0,0,0,0,26⟩ hu
                  (mul (mul (raise 5 v1) (mul (raise 2 v12) (raise 6 t24))) (mul t25 (mul t26 (raise 3 t27)))) (by decide) rfl
            · rcases c1 with t28|t28|t28|t28
              · exact finish 39 ⟨0,0,0,0,0,0,0,263⟩ hu
                    (mul (mul (raise 9 t23) (mul (raise 92 t24) (raise 83 t25))) (mul (raise 67 t26) (mul (raise 71 t27) (raise 8 t28)))) (by decide) rfl
              · exact finish 33 ⟨0,0,0,0,0,0,0,177⟩ hu
                    (mul (mul (raise 7 t23) (mul (raise 76 t24) (raise 69 t25))) (mul (raise 61 t26) (mul (raise 65 t27) (raise 8 t28)))) (by decide) rfl
              · exact finish 11 ⟨0,0,0,0,0,0,0,83⟩ hu
                    (mul (mul (raise 5 t23) (mul (raise 20 t24) (raise 23 t25))) (mul (raise 15 t26) (mul (raise 19 t27) (raise 8 t28)))) (by decide) rfl
              · rcases c3 with t29|t29|t29|t29
                · exact finish 16 ⟨0,0,0,0,0,0,0,0⟩ hu
                      (mul (mul (raise 9 t23) (mul (raise 15 t24) (raise 29 t25))) (mul (mul (raise 29 t26) (raise 40 t27)) (mul (raise 24 t28) t29))) (by decide) rfl
                · exact finish 9 ⟨0,0,0,0,0,0,0,0⟩ hu
                      (mul (mul (raise 5 t23) (mul (raise 8 t24) (raise 16 t25))) (mul (mul (raise 16 t26) (raise 23 t27)) (mul (raise 14 t28) t29))) (by decide) rfl
                · exact finish 37 ⟨0,0,0,0,0,0,0,0⟩ hu
                      (mul (mul (raise 21 t23) (mul (raise 34 t24) (raise 68 t25))) (mul (mul (raise 67 t26) (raise 93 t27)) (mul (raise 55 t28) t29))) (by decide) rfl
                · exact finish 30 ⟨0,0,0,0,0,0,0,0⟩ hu
                      (mul (mul (raise 17 t23) (mul (raise 27 t24) (raise 55 t25))) (mul (mul (raise 54 t26) (raise 76 t27)) (mul (raise 45 t28) t29))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,0,0,0,15⟩ hu
                  (mul (mul (raise 3 v1) v3) (mul t24 (mul t25 (raise 4 t27)))) (by decide) rfl
            · exact finish 7 ⟨0,0,0,0,0,0,0,94⟩ hu
                  (mul (mul (raise 10 v1) (mul v12 (raise 24 t24))) (mul (raise 8 t25) (mul (raise 11 t26) (raise 15 t27)))) (by decide) rfl
            · rcases c9 with t28|t28|t28|t28
              · exact finish 5 ⟨0,0,0,0,0,0,0,91⟩ hu
                    (mul (mul (raise 17 v1) (mul (raise 3 v12) (raise 16 t24))) (mul t26 (mul (raise 8 t27) (raise 5 t28)))) (by decide) rfl
              · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
                    (mul (mul (raise 4 v1) v12) (mul (raise 3 t24) (mul t27 t28))) (by decide) rfl
              · exact finish 1 ⟨0,0,0,0,0,0,0,21⟩ hu
                    (mul (mul (raise 4 v1) v5) (mul (raise 3 t24) (mul (raise 3 t27) t28))) (by decide) rfl
              · exact finish 1 ⟨0,0,0,0,0,0,0,20⟩ hu
                    (mul (mul (raise 4 v1) (raise 2 v5)) (mul (raise 3 t24) (mul (raise 3 t27) t28))) (by decide) rfl
          · rcases c4 with t27|t27|t27|t27|t27|t27
            · exact finish 32 ⟨0,0,0,0,0,0,0,352⟩ hu
                  (mul (mul (raise 144 v1) (mul (raise 18 v12) (raise 7 v20))) (mul (raise 19 t23) (mul (raise 84 t24) (raise 54 t27)))) (by decide) rfl
            · exact finish 1 ⟨1,0,0,0,0,0,0,14⟩ hu
                  (mul (mul (raise 3 v1) v12) (mul (raise 3 t24) (raise 2 t27))) (by decide) rfl
            · rcases c1 with t28|t28|t28|t28
              · exact finish 27 ⟨41,0,0,0,0,0,0,282⟩ hu
                    (mul (mul (raise 18 t23) (raise 48 t24)) (mul (raise 15 t26) (mul (raise 57 t27) (raise 28 t28)))) (by decide) rfl
              · exact finish 14 ⟨0,0,0,0,0,0,0,119⟩ hu
                    (mul (mul (raise 48 v1) (mul (raise 11 t23) (raise 21 t24))) (mul (raise 5 t26) (mul (raise 34 t27) (raise 5 t28)))) (by decide) rfl
              · exact finish 15 ⟨1,0,0,0,0,0,0,166⟩ hu
                    (mul (mul (raise 10 t23) (raise 22 t24)) (mul (raise 13 t26) (mul (raise 27 t27) (raise 14 t28)))) (by decide) rfl
              · rcases c3 with t29|t29|t29|t29
                · exact finish 4 ⟨0,0,0,0,0,0,0,13⟩ hu
                      (mul (mul (raise 19 v1) (raise 5 t23)) (mul (raise 11 t27) (mul (raise 7 t28) (raise 2 t29)))) (by decide) rfl
                · exact finish 1 ⟨0,0,0,0,0,0,0,4⟩ hu
                      (mul (mul (raise 4 v1) t23) (mul (raise 3 t27) (mul (raise 2 t28) t29))) (by decide) rfl
                · exact finish 5 ⟨0,0,0,0,0,0,0,18⟩ hu
                      (mul (mul (raise 20 v1) (mul (raise 6 t23) t26)) (mul (raise 14 t27) (mul (raise 8 t28) t29))) (by decide) rfl
                · exact finish 8 ⟨0,0,0,0,0,0,0,31⟩ hu
                      (mul (mul (raise 29 v1) (mul (raise 9 t23) (raise 2 t26))) (mul (raise 23 t27) (mul (raise 13 t28) (raise 2 t29)))) (by decide) rfl
            · exact finish 2 ⟨0,0,0,0,0,0,0,27⟩ hu
                  (mul (mul (raise 4 v1) (mul v12 (raise 4 t24))) (mul t25 (mul t26 (raise 5 t27)))) (by decide) rfl
            · exact finish 2 ⟨0,0,0,0,0,0,0,34⟩ hu
                  (mul (mul (raise 12 v1) v20) (mul t23 (mul (raise 6 t24) (raise 6 t27)))) (by decide) rfl
            · rcases c9 with t28|t28|t28|t28
              · exact finish 5 ⟨0,0,0,0,0,0,0,95⟩ hu
                    (mul (mul (raise 20 v1) (mul (raise 3 v12) v20)) (mul (raise 16 t24) (mul (raise 9 t27) (raise 5 t28)))) (by decide) rfl
              · exact finish 6 ⟨0,0,0,0,0,0,0,78⟩ hu
                    (mul (mul (raise 22 v1) v8) (mul (raise 5 v12) (mul (raise 15 t24) (raise 10 t28)))) (by decide) rfl
              · exact finish 1 ⟨0,0,0,0,0,0,0,21⟩ hu
                    (mul (mul (raise 4 v1) v5) (mul (raise 3 t24) (mul (raise 3 t27) t28))) (by decide) rfl
              · exact finish 1 ⟨0,0,0,0,0,0,0,20⟩ hu
                    (mul (mul (raise 4 v1) (raise 2 v5)) (mul (raise 3 t24) (mul (raise 3 t27) t28))) (by decide) rfl
        · rcases c7 with t26|t26|t26
          · rcases c4 with t27|t27|t27|t27|t27|t27
            · exact finish 12 ⟨0,0,0,0,0,15,0,146⟩ hu
                  (mul (mul (raise 54 v1) (raise 2 v8)) (mul (raise 5 v20) (mul (raise 35 t24) (raise 25 t27)))) (by decide) rfl
            · exact finish 6 ⟨0,0,0,0,0,0,0,78⟩ hu
                  (mul (mul (raise 22 v1) v8) (mul (raise 5 v12) (mul (raise 15 t24) (raise 10 t27)))) (by decide) rfl
            · rcases c0 with t28|t28
              · rcases c1 with t29|t29|t29|t29
                · exact finish 4 ⟨0,0,7,0,0,0,0,13⟩ hu
                      (mul (mul (raise 4 t23) (raise 4 t24)) (mul (raise 12 t27) (mul (raise 8 t28) (raise 9 t29)))) (by decide) rfl
                · exact finish 1 ⟨1,0,0,0,0,0,0,5⟩ hu
                      (mul (mul (raise 4 v1) t23) (mul t24 (mul (raise 3 t27) t29))) (by decide) rfl
                · rcases c3 with t30|t30|t30|t30
                  · exact finish 1 ⟨0,0,0,0,0,0,0,19⟩ hu
                        (mul (mul (raise 3 t24) (raise 2 t25)) (mul t27 t30)) (by decide) rfl
                  · exact finish 2 ⟨0,0,0,0,0,0,0,30⟩ hu
                        (mul (mul (raise 4 t24) (mul t25 (raise 4 t27))) (mul (raise 4 t28) (mul (raise 2 t29) (raise 5 t30)))) (by decide) rfl
                  · exact finish 13 ⟨0,0,0,0,0,0,0,202⟩ hu
                        (mul (mul (raise 3 t23) (mul (raise 28 t24) (raise 25 t25))) (mul (raise 21 t27) (mul (raise 16 t28) (raise 8 t30)))) (by decide) rfl
                  · exact finish 7 ⟨0,0,0,0,0,0,0,102⟩ hu
                        (mul (mul t23 (mul (raise 12 t24) (raise 11 t25))) (mul (raise 15 t27) (mul (raise 16 t28) (raise 8 t30)))) (by decide) rfl
                · exact finish 1 ⟨0,0,0,0,0,0,0,4⟩ hu
                      (mul (mul (raise 2 v1) t23) (mul t25 (mul (raise 3 t27) (raise 2 t29)))) (by decide) rfl
              · exact finish 15 ⟨0,0,0,0,0,0,0,206⟩ hu
                    (mul (mul (raise 8 v19) (mul (raise 9 t23) (raise 12 t24))) (mul (raise 27 t25) (mul (raise 31 t27) (raise 32 t28)))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,0,0,0,14⟩ hu
                  (mul (mul v1 (mul v19 (raise 2 t24))) (mul t25 (mul t26 (raise 3 t27)))) (by decide) rfl
            · exact finish 6 ⟨0,0,0,0,0,0,0,113⟩ hu
                  (mul (mul (raise 14 v1) (raise 3 v21)) (mul t23 (mul (raise 20 t24) (raise 16 t27)))) (by decide) rfl
            · exact finish 5 ⟨0,0,0,0,0,0,0,110⟩ hu
                  (mul (mul (raise 25 v1) (mul (raise 3 v12) v20)) (mul (raise 16 t24) (mul (raise 5 t26) (raise 14 t27)))) (by decide) rfl
          · rcases c4 with t27|t27|t27|t27|t27|t27
            · exact finish 184 ⟨0,0,0,0,0,0,0,0⟩ hu
                  (mul (mul (raise 828 v1) (mul (raise 119 v13) (raise 44 v17))) (mul (mul (raise 158 v20) (raise 139 t23)) (mul (raise 100 t24) (raise 546 t27)))) (by decide) rfl
            · exact finish 2 ⟨0,0,0,0,0,0,0,24⟩ hu
                  (mul (mul (raise 4 v0) (raise 6 v1)) (mul (raise 7 v13) (mul (raise 3 v20) (raise 10 t27)))) (by decide) rfl
            · rcases c0 with t28|t28
              · rcases c1 with t29|t29|t29|t29
                · exact finish 4 ⟨0,0,7,0,0,0,0,13⟩ hu
                      (mul (mul (raise 4 t23) (raise 4 t24)) (mul (raise 12 t27) (mul (raise 8 t28) (raise 9 t29)))) (by decide) rfl
                · exact finish 1 ⟨1,0,0,0,0,0,0,5⟩ hu
                      (mul (mul (raise 4 v1) t23) (mul t24 (mul (raise 3 t27) t29))) (by decide) rfl
                · rcases c3 with t30|t30|t30|t30
                  · exact finish 1 ⟨0,0,0,0,0,0,0,19⟩ hu
                        (mul (mul (raise 3 t24) (raise 2 t25)) (mul t27 t30)) (by decide) rfl
                  · exact finish 2 ⟨0,0,0,0,0,0,0,30⟩ hu
                        (mul (mul (raise 4 t24) (mul t25 (raise 4 t27))) (mul (raise 4 t28) (mul (raise 2 t29) (raise 5 t30)))) (by decide) rfl
                  · exact finish 13 ⟨0,0,0,0,0,0,0,202⟩ hu
                        (mul (mul (raise 3 t23) (mul (raise 28 t24) (raise 25 t25))) (mul (raise 21 t27) (mul (raise 16 t28) (raise 8 t30)))) (by decide) rfl
                  · exact finish 7 ⟨0,0,0,0,0,0,0,102⟩ hu
                        (mul (mul t23 (mul (raise 12 t24) (raise 11 t25))) (mul (raise 15 t27) (mul (raise 16 t28) (raise 8 t30)))) (by decide) rfl
                · exact finish 1 ⟨0,0,0,0,0,0,0,4⟩ hu
                      (mul (mul (raise 2 v1) t23) (mul t25 (mul (raise 3 t27) (raise 2 t29)))) (by decide) rfl
              · exact finish 15 ⟨0,0,0,0,0,0,0,206⟩ hu
                    (mul (mul (raise 8 v19) (mul (raise 9 t23) (raise 12 t24))) (mul (raise 27 t25) (mul (raise 31 t27) (raise 32 t28)))) (by decide) rfl
            · exact finish 2 ⟨0,0,0,0,0,0,0,29⟩ hu
                  (mul (mul (raise 5 v1) v13) (mul (raise 3 v19) (mul (raise 2 t24) (raise 8 t27)))) (by decide) rfl
            · exact finish 2 ⟨0,0,0,0,0,0,0,34⟩ hu
                  (mul (mul (raise 12 v1) v20) (mul t23 (mul (raise 6 t24) (raise 6 t27)))) (by decide) rfl
            · rcases c9 with t28|t28|t28|t28
              · exact finish 5 ⟨0,0,0,0,0,0,0,95⟩ hu
                    (mul (mul (raise 20 v1) (mul (raise 3 v12) v20)) (mul (raise 16 t24) (mul (raise 9 t27) (raise 5 t28)))) (by decide) rfl
              · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
                    (mul (mul (raise 4 v1) v12) (mul (raise 3 t24) (mul t27 t28))) (by decide) rfl
              · exact finish 1 ⟨0,0,0,0,0,0,0,21⟩ hu
                    (mul (mul (raise 4 v1) v5) (mul (raise 3 t24) (mul (raise 3 t27) t28))) (by decide) rfl
              · exact finish 1 ⟨0,0,0,0,0,0,0,20⟩ hu
                    (mul (mul (raise 4 v1) (raise 2 v5)) (mul (raise 3 t24) (mul (raise 3 t27) t28))) (by decide) rfl
          · rcases c9 with t27|t27|t27|t27
            · exact finish 20 ⟨0,0,0,0,0,0,0,211⟩ hu
                  (mul (mul v20 (raise 9 v21)) (mul (raise 4 t23) (mul (raise 66 t24) (raise 54 t27)))) (by decide) rfl
            · exact finish 1 ⟨1,0,0,0,0,0,0,14⟩ hu
                  (mul (mul (raise 3 v1) v12) (mul (raise 3 t24) (raise 2 t27))) (by decide) rfl
            · rcases c4 with t28|t28|t28|t28|t28|t28
              · exact finish 3 ⟨2,0,0,0,0,0,0,46⟩ hu
                    (mul (mul v12 v20) (mul (raise 10 t24) (mul (raise 5 t25) (raise 5 t28)))) (by decide) rfl
              · exact finish 1 ⟨1,0,0,0,0,0,0,14⟩ hu
                    (mul (mul (raise 3 v1) v12) (mul (raise 3 t24) (raise 2 t28))) (by decide) rfl
              · rcases c0 with t29|t29
                · rcases c1 with t30|t30|t30|t30
                  · exact finish 4 ⟨0,0,7,0,0,0,0,13⟩ hu
                        (mul (mul (raise 4 t23) (raise 4 t24)) (mul (raise 12 t28) (mul (raise 8 t29) (raise 9 t30)))) (by decide) rfl
                  · exact finish 1 ⟨1,0,0,0,0,0,0,5⟩ hu
                        (mul (mul (raise 4 v1) t23) (mul t24 (mul (raise 3 t28) t30))) (by decide) rfl
                  · rcases c3 with t31|t31|t31|t31
                    · exact finish 1 ⟨0,0,0,0,0,0,0,19⟩ hu
                          (mul (mul (raise 3 t24) (raise 2 t25)) (mul t28 t31)) (by decide) rfl
                    · exact finish 2 ⟨0,0,0,0,0,0,0,30⟩ hu
                          (mul (mul (raise 4 t24) (mul t25 (raise 4 t28))) (mul (raise 4 t29) (mul (raise 2 t30) (raise 5 t31)))) (by decide) rfl
                    · exact finish 13 ⟨0,0,0,0,0,0,0,202⟩ hu
                          (mul (mul (raise 3 t23) (mul (raise 28 t24) (raise 25 t25))) (mul (raise 21 t28) (mul (raise 16 t29) (raise 8 t31)))) (by decide) rfl
                    · exact finish 7 ⟨0,0,0,0,0,0,0,102⟩ hu
                          (mul (mul t23 (mul (raise 12 t24) (raise 11 t25))) (mul (raise 15 t28) (mul (raise 16 t29) (raise 8 t31)))) (by decide) rfl
                  · exact finish 1 ⟨0,0,0,0,0,0,0,4⟩ hu
                        (mul (mul (raise 2 v1) t23) (mul t25 (mul (raise 3 t28) (raise 2 t30)))) (by decide) rfl
                · exact finish 15 ⟨0,0,0,0,0,0,0,206⟩ hu
                      (mul (mul (raise 8 v19) (mul (raise 9 t23) (raise 12 t24))) (mul (raise 27 t25) (mul (raise 31 t28) (raise 32 t29)))) (by decide) rfl
              · exact finish 2 ⟨0,0,0,0,0,0,0,28⟩ hu
                    (mul (mul (raise 7 v1) (raise 2 v19)) (mul (raise 4 t24) (mul t26 (raise 6 t28)))) (by decide) rfl
              · exact finish 2 ⟨0,0,0,0,0,0,0,41⟩ hu
                    (mul (mul (raise 4 v1) v20) (mul (raise 7 t24) (mul (raise 3 t25) (raise 5 t28)))) (by decide) rfl
              · exact finish 2 ⟨0,0,0,0,0,0,0,40⟩ hu
                    (mul (mul (raise 9 v1) (raise 6 t24)) (mul t26 (mul (raise 2 t27) (raise 4 t28)))) (by decide) rfl
            · exact finish 2 ⟨0,0,0,0,0,0,0,28⟩ hu
                  (mul (mul (raise 7 v1) (raise 2 v19)) (mul (raise 4 t24) (mul t26 (raise 6 t27)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma at_cc_23 {a b X R I L : ℕ}
    (core : AtCC.Core a b X R I L) (bk : AtCC.B2 b R I L)
    (st : AtCC.Stage 3 a X I L) :
    X^7*R^7 ≤ 2^40*a^9*b^2*I^2*L^5 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,I,L,1,2⟩ t := core.pos
  have hf := at_cc_23_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf core.v0 core.v1 core.v3 core.v5 core.v8 core.v11 core.v12 bk.v13 bk.v14 bk.v17 bk.v18 st.v0 st.v1 st.v2 core.c0 core.c1 core.c3 core.c4 core.c7 core.c9 bk.c15 bk.c16 bk.c21 bk.c22 st.c0 st.c2
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 5500000 in
private lemma at_cc_24_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v5 : cmp u ⟨0,2,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩)
    (v11 : cmp u ⟨0,0,0,0,0,0,0,2⟩ ⟨0,0,0,0,0,1,0,0⟩)
    (v12 : cmp u ⟨0,4,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,4⟩)
    (v14 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,0,3,0,0,0,0⟩)
    (v17 : cmp u ⟨0,0,0,13,0,0,0,0⟩ ⟨0,16,0,0,0,6,0,48⟩)
    (v18 : cmp u ⟨0,0,0,2,1,0,0,0⟩ ⟨0,6,0,0,0,2,0,11⟩)
    (v19 : cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v20 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,5,0,0,0,0,0⟩)
    (v21 : cmp u ⟨0,0,5,0,1,0,0,0⟩ ⟨18,0,0,0,0,2,0,9⟩)
    (c1 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,3⟩)
    (c4 : cmp u ⟨0,2,2,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,5⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨1,0,0,0,0,1,0,5⟩ ∨
      cmp u ⟨0,2,0,1,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,5⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,0,0,0,0,1,0,5⟩ ∨
      cmp u ⟨1,2,1,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,1,0,0⟩)
    (c8 : cmp u ⟨0,2,2,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,5⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨2,0,0,0,0,1,0,5⟩ ∨
      cmp u ⟨0,2,0,1,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,5⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨2,0,0,0,0,1,0,5⟩)
    (c9 : cmp u ⟨0,2,2,0,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,5⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨1,0,0,0,0,1,0,5⟩ ∨
      cmp u ⟨0,2,0,1,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,5⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,0,0,0,0,1,0,5⟩)
    (c15 : cmp u ⟨0,1,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,2,0,0,0,1,0,3⟩)
    (c16 : cmp u ⟨0,4,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,3,0,0,0,2,0,6⟩)
    (c21 : cmp u ⟨0,4,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,10⟩ ∨
      cmp u ⟨0,0,0,0,2,0,0,0⟩ ⟨0,6,0,0,0,3,0,10⟩)
    (c22 : cmp u ⟨0,8,0,2,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,10⟩ ∨
      cmp u ⟨0,0,0,2,1,0,0,0⟩ ⟨0,4,0,0,0,4,0,10⟩)
    (c23 : cmp u ⟨1,0,4,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨7,0,0,0,0,1,0,3⟩)
    (c25 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨8,0,0,0,0,1,0,7⟩ ∨
      cmp u ⟨0,0,9,0,0,0,0,0⟩ ⟨8,0,0,0,1,1,0,7⟩)
    : cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases c21 with t22|t22
  · rcases c15 with t23|t23
    · rcases c23 with t24|t24
      · rcases c16 with t25|t25
        · rcases c1 with t26|t26|t26|t26
          · exact finish 152 ⟨0,0,0,145,0,202,0,280⟩ hu
                (mul (mul (raise 93 v17) (raise 8 t24)) (mul (raise 296 t25) (raise 344 t26))) (by decide) rfl
          · exact finish 16 ⟨0,0,0,5,0,10,0,24⟩ hu
                (mul (mul (raise 9 v17) (raise 8 v21)) (mul (raise 40 t25) (raise 24 t26))) (by decide) rfl
          · exact finish 122 ⟨0,0,0,0,0,346,0,1657⟩ hu
                (mul (mul (raise 43 v17) (raise 3 v21)) (mul (raise 136 t24) (mul (raise 111 t25) (raise 295 t26)))) (by decide) rfl
          · exact finish 4 ⟨0,0,0,0,0,10,0,29⟩ hu
                (mul (mul v14 v17) (mul (raise 2 v21) (mul (raise 11 t25) (raise 18 t26)))) (by decide) rfl
        · rcases c1 with t26|t26|t26|t26
          · exact finish 52 ⟨0,64,0,0,0,0,0,0⟩ hu
                (mul (mul (raise 69 v1) (mul (raise 42 t22) (raise 182 t23))) (mul (raise 10 t24) (mul (raise 130 t25) (raise 85 t26)))) (by decide) rfl
          · exact finish 26 ⟨11,0,0,0,0,0,0,0⟩ hu
                (mul (mul (raise 114 v1) (mul (raise 21 t22) (raise 91 t23))) (mul (raise 5 t24) (mul (raise 65 t25) (raise 16 t26)))) (by decide) rfl
          · exact finish 70 ⟨64,55,0,0,0,0,0,0⟩ hu
                (mul (mul (raise 69 t22) (raise 164 t23)) (mul (raise 82 t24) (mul (raise 175 t25) (raise 162 t26)))) (by decide) rfl
          · exact finish 22 ⟨0,0,0,0,0,0,0,0⟩ hu
                (mul (mul (raise 95 v1) (mul v21 (raise 19 t22))) (mul (mul (raise 70 t23) (raise 10 t24)) (mul (raise 54 t25) (raise 14 t26)))) (by decide) rfl
      · rcases c16 with t25|t25
        · rcases c1 with t26|t26|t26|t26
          · exact finish 48 ⟨0,0,0,41,0,66,0,96⟩ hu
                (mul (mul (raise 16 v0) (raise 29 v17)) (mul (raise 96 t25) (raise 112 t26))) (by decide) rfl
          · exact finish 42 ⟨0,0,0,5,0,18,0,252⟩ hu
                (mul (mul (raise 23 v17) (raise 54 t24)) (mul (raise 84 t25) (raise 26 t26))) (by decide) rfl
          · exact finish 496 ⟨0,0,0,0,0,0,0,0⟩ hu
                (mul (mul (raise 326 v11) (mul (raise 565 v14) (raise 271 v17))) (mul (mul (raise 264 v18) (raise 589 v19)) (mul (raise 1232 t25) (raise 1116 t26)))) (by decide) rfl
          · exact finish 7 ⟨0,0,0,0,0,8,0,55⟩ hu
                (mul (mul v14 (raise 3 v17)) (mul (raise 9 t24) (mul (raise 15 t25) (raise 13 t26)))) (by decide) rfl
        · rcases c1 with t26|t26|t26|t26
          · exact finish 1167 ⟨0,0,0,0,0,0,0,0⟩ hu
                (mul (mul (raise 329 v17) (mul (raise 467 v19) (raise 1221 t22))) (mul (mul (raise 1946 t23) (raise 1261 t24)) (mul (raise 1300 t25) (raise 419 t26)))) (by decide) rfl
          · exact finish 1127 ⟨0,0,0,0,0,0,0,0⟩ hu
                (mul (mul (raise 289 v17) (mul (raise 209 v19) (raise 1205 t22))) (mul (mul (raise 2066 t23) (raise 1449 t24)) (mul (raise 1226 t25) (raise 419 t26)))) (by decide) rfl
          · exact finish 1102 ⟨0,0,0,0,0,0,0,0⟩ hu
                (mul (mul (raise 264 v17) (mul (raise 781 v19) (raise 1195 t22))) (mul (mul (raise 1722 t23) (raise 938 t24)) (mul (raise 1494 t25) (raise 838 t26)))) (by decide) rfl
          · exact finish 1022 ⟨0,0,0,0,0,0,0,0⟩ hu
                (mul (mul (raise 184 v17) (mul (raise 265 v19) (raise 1163 t22))) (mul (mul (raise 1962 t23) (raise 1314 t24)) (mul (raise 1346 t25) (raise 838 t26)))) (by decide) rfl
    · exact finish 24 ⟨0,0,0,0,0,38,0,156⟩ hu
          (mul (mul (raise 108 v1) (raise 4 v17)) (mul (raise 15 v19) (mul (raise 33 t22) (raise 58 t23)))) (by decide) rfl
  · rcases c22 with t23|t23
    · rcases c15 with t24|t24
      · rcases c23 with t25|t25
        · rcases c25 with t26|t26
          · exact finish 2 ⟨0,0,0,0,0,0,0,7⟩ hu
                (mul (mul (raise 6 v1) (mul (raise 3 t22) t23)) (mul (raise 6 t24) (mul (raise 2 t25) t26))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,0,0,0,10⟩ hu
                (mul (mul (raise 5 v1) (raise 3 t22)) (mul t23 (mul (raise 6 t24) t26))) (by decide) rfl
        · rcases c1 with t26|t26|t26|t26
          · exact finish 274 ⟨0,0,0,0,0,0,0,2906⟩ hu
                (mul (mul (raise 119 v19) (mul (raise 348 t22) (raise 83 t23))) (mul (raise 876 t24) (mul (raise 326 t25) (raise 46 t26)))) (by decide) rfl
          · exact finish 210 ⟨0,0,0,0,0,0,0,2150⟩ hu
                (mul (mul (raise 63 v19) (mul (raise 260 t22) (raise 71 t23))) (mul (raise 664 t24) (mul (raise 270 t25) (raise 46 t26)))) (by decide) rfl
          · exact finish 53 ⟨0,0,0,0,0,0,0,524⟩ hu
                (mul (mul (raise 32 v19) (mul (raise 70 t22) (raise 20 t23))) (mul (raise 154 t24) (mul (raise 55 t25) (raise 23 t26)))) (by decide) rfl
          · exact finish 21 ⟨0,0,0,0,0,0,0,146⟩ hu
                (mul (mul (raise 4 v19) (mul (raise 26 t22) (raise 14 t23))) (mul (raise 48 t24) (mul (raise 27 t25) (raise 23 t26)))) (by decide) rfl
      · exact finish 40 ⟨0,0,0,0,0,0,0,316⟩ hu
            (mul (mul (raise 180 v1) (mul (raise 2 v17) (raise 25 v19))) (mul (raise 34 t22) (mul (raise 41 t23) (raise 86 t24)))) (by decide) rfl
    · rcases c15 with t24|t24
      · exact finish 8 ⟨0,0,0,2,0,4,0,134⟩ hu
            (mul (mul (raise 36 v1) (raise 5 v19)) (mul (raise 9 t23) (raise 20 t24))) (by decide) rfl
      · rcases c23 with t25|t25
        · rcases c25 with t26|t26
          · rcases c8 with t27|t27|t27|t27
            · exact finish 102 ⟨0,0,0,0,0,0,0,995⟩ hu
                  (mul (mul (raise 44 v12) (mul (raise 16 t23) (raise 319 t24))) (mul (raise 98 t25) (mul (raise 127 t26) (raise 161 t27)))) (by decide) rfl
            · rcases c9 with t28|t28|t28|t28
              · exact finish 3 ⟨0,0,0,0,0,0,0,31⟩ hu
                    (mul (mul (raise 3 v1) (mul v12 (raise 10 t24))) (mul t26 (mul (raise 4 t27) (raise 5 t28)))) (by decide) rfl
              · exact finish 1 ⟨0,0,0,0,0,0,0,14⟩ hu
                    (mul (mul (raise 3 v1) v12) (mul (raise 3 t24) (mul t27 t28))) (by decide) rfl
              · exact finish 1 ⟨0,0,0,0,0,0,0,9⟩ hu
                    (mul (mul v1 v5) (mul (raise 3 t24) (mul (raise 3 t27) t28))) (by decide) rfl
              · exact finish 1 ⟨0,0,0,0,0,0,0,8⟩ hu
                    (mul (mul v1 (raise 2 v5)) (mul (raise 3 t24) (mul (raise 3 t27) t28))) (by decide) rfl
            · exact finish 96 ⟨0,0,0,0,0,0,0,927⟩ hu
                  (mul (mul (raise 13 v12) (mul (raise 34 t23) (raise 215 t24))) (mul (raise 168 t25) (mul (raise 129 t26) (raise 161 t27)))) (by decide) rfl
            · exact finish 5 ⟨0,0,0,0,0,0,0,69⟩ hu
                  (mul (mul (raise 7 v1) (mul (raise 2 v12) (raise 9 t24))) (mul (raise 7 t25) (mul t26 (raise 15 t27)))) (by decide) rfl
          · rcases c8 with t27|t27|t27|t27
            · exact finish 26 ⟨0,0,0,0,0,0,0,265⟩ hu
                  (mul (mul (raise 117 v1) (mul (raise 12 v12) (raise 7 v20))) (mul (raise 15 t23) (mul (raise 70 t24) (raise 50 t27)))) (by decide) rfl
            · rcases c9 with t28|t28|t28|t28
              · exact finish 3 ⟨0,0,0,0,0,0,0,30⟩ hu
                    (mul (mul (raise 6 v1) (mul v12 v20)) (mul (raise 10 t24) (mul (raise 5 t27) (raise 5 t28)))) (by decide) rfl
              · exact finish 1 ⟨0,0,0,0,0,0,0,14⟩ hu
                    (mul (mul (raise 3 v1) v12) (mul (raise 3 t24) (mul t27 t28))) (by decide) rfl
              · exact finish 6 ⟨0,0,0,0,0,0,0,74⟩ hu
                    (mul (mul (raise 12 v1) (mul (raise 3 v12) (raise 17 t24))) (mul t25 (mul (raise 13 t27) (raise 5 t28)))) (by decide) rfl
              · exact finish 7 ⟨0,0,0,0,0,0,0,98⟩ hu
                    (mul (mul (raise 19 v1) (mul (raise 6 v12) (raise 19 t24))) (mul (raise 2 t25) (mul (raise 11 t27) (raise 5 t28)))) (by decide) rfl
            · exact finish 9 ⟨5,0,0,0,0,0,0,104⟩ hu
                  (mul (mul (raise 18 v1) (raise 6 t23)) (mul (raise 16 t24) (mul (raise 5 t26) (raise 19 t27)))) (by decide) rfl
            · exact finish 5 ⟨0,0,0,0,0,0,0,72⟩ hu
                  (mul (mul (raise 6 v1) (mul (raise 2 v12) (raise 9 t24))) (mul (raise 5 t25) (mul t26 (raise 15 t27)))) (by decide) rfl
        · rcases c8 with t26|t26|t26|t26
          · exact finish 6 ⟨0,4,0,0,0,0,0,29⟩ hu
                (mul (mul (raise 27 v1) (raise 5 v20)) (mul (raise 3 t23) (mul (raise 18 t24) (raise 20 t26)))) (by decide) rfl
          · rcases c9 with t27|t27|t27|t27
            · exact finish 3 ⟨0,0,0,0,0,0,0,30⟩ hu
                  (mul (mul (raise 6 v1) (mul v12 v20)) (mul (raise 10 t24) (mul (raise 5 t26) (raise 5 t27)))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,0,0,0,14⟩ hu
                  (mul (mul (raise 3 v1) v12) (mul (raise 3 t24) (mul t26 t27))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,0,0,0,9⟩ hu
                  (mul (mul v1 v5) (mul (raise 3 t24) (mul (raise 3 t26) t27))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,0,0,0,8⟩ hu
                  (mul (mul v1 (raise 2 v5)) (mul (raise 3 t24) (mul (raise 3 t26) t27))) (by decide) rfl
          · exact finish 28 ⟨0,0,0,0,0,0,0,452⟩ hu
                (mul (mul (raise 13 v19) (raise 11 t23)) (mul (raise 60 t24) (mul (raise 36 t25) (raise 54 t26)))) (by decide) rfl
          · rcases c9 with t27|t27|t27|t27
            · exact finish 1 ⟨0,0,0,0,0,0,0,13⟩ hu
                  (mul (mul v1 v19) (mul (raise 2 t24) (mul (raise 3 t26) t27))) (by decide) rfl
            · exact finish 3 ⟨0,0,0,0,0,0,0,44⟩ hu
                  (mul (mul (raise 7 v1) (mul (raise 2 v12) (raise 2 v19))) (mul (raise 7 t24) (mul (raise 5 t26) (raise 3 t27)))) (by decide) rfl
            · rcases c4 with t28|t28|t28|t28|t28|t28
              · exact finish 3 ⟨0,0,0,0,0,0,0,42⟩ hu
                    (mul (mul (raise 3 v1) (mul (raise 4 v19) (raise 5 t24))) (mul (raise 10 t26) (mul t27 t28))) (by decide) rfl
              · exact finish 3 ⟨0,0,0,0,0,0,0,42⟩ hu
                    (mul (mul (raise 3 v1) (mul (raise 4 v19) (raise 5 t24))) (mul (raise 9 t26) (mul (raise 2 t27) t28))) (by decide) rfl
              · exact finish 2 ⟨0,0,0,0,0,0,0,29⟩ hu
                    (mul (mul (raise 2 v1) (raise 3 v19)) (mul (raise 3 t24) (mul (raise 7 t26) t28))) (by decide) rfl
              · exact finish 2 ⟨0,0,0,0,0,0,0,29⟩ hu
                    (mul (mul (raise 2 v1) (mul (raise 3 v19) (raise 3 t24))) (mul (raise 6 t26) (mul t27 t28))) (by decide) rfl
              · exact finish 1 ⟨0,0,0,0,0,0,0,16⟩ hu
                    (mul (mul (raise 2 v1) v19) (mul (raise 2 t24) (mul (raise 3 t26) t28))) (by decide) rfl
              · exact finish 1 ⟨0,0,0,0,0,0,0,17⟩ hu
                    (mul (mul (raise 2 v1) (mul v19 (raise 2 t24))) (mul (raise 2 t26) (mul t27 t28))) (by decide) rfl
            · exact finish 3 ⟨0,0,0,0,0,0,0,46⟩ hu
                  (mul (mul (raise 5 v1) (mul v12 (raise 4 v19))) (mul (raise 5 t24) (mul (raise 7 t26) (raise 3 t27)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma at_cc_24 {a b X R I L : ℕ}
    (core : AtCC.Core a b X R I L) (bk : AtCC.B2 b R I L)
    (st : AtCC.Stage 4 a X I L) :
    X^7*R^7 ≤ 2^40*a^9*b^2*I^2*L^5 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,I,L,1,2⟩ t := core.pos
  have hf := at_cc_24_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf core.v0 core.v1 core.v5 core.v11 core.v12 bk.v14 bk.v17 bk.v18 st.v0 st.v1 st.v2 core.c1 core.c4 core.c8 core.c9 bk.c15 bk.c16 bk.c21 bk.c22 st.c0 st.c2
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 5500000 in
private lemma at_cc_25_coeff (hu : ∀ r, 0 < val u r)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v5 : cmp u ⟨0,2,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩)
    (v11 : cmp u ⟨0,0,0,0,0,0,0,2⟩ ⟨0,0,0,0,0,1,0,0⟩)
    (v12 : cmp u ⟨0,4,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,4⟩)
    (v14 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,0,3,0,0,0,0⟩)
    (v17 : cmp u ⟨0,0,0,13,0,0,0,0⟩ ⟨0,16,0,0,0,6,0,48⟩)
    (v18 : cmp u ⟨0,0,0,2,1,0,0,0⟩ ⟨0,6,0,0,0,2,0,11⟩)
    (v19 : cmp u ⟨0,0,5,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (c5 : cmp u ⟨0,2,3,0,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,6⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨4,0,0,0,0,1,0,6⟩ ∨
      cmp u ⟨0,2,0,1,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,6⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨4,0,0,0,0,1,0,6⟩)
    (c6 : cmp u ⟨0,2,3,0,0,0,0,0⟩ ⟨2,0,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨3,0,0,0,0,1,0,4⟩ ∨
      cmp u ⟨0,2,0,1,0,0,0,0⟩ ⟨2,0,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨3,0,0,0,0,1,0,4⟩)
    (c8 : cmp u ⟨0,2,2,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,5⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨2,0,0,0,0,1,0,5⟩ ∨
      cmp u ⟨0,2,0,1,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,5⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨2,0,0,0,0,1,0,5⟩)
    (c9 : cmp u ⟨0,2,2,0,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,5⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨1,0,0,0,0,1,0,5⟩ ∨
      cmp u ⟨0,2,0,1,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,5⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,0,0,0,0,1,0,5⟩)
    (c11 : cmp u ⟨0,4,7,0,0,0,0,0⟩ ⟨4,0,0,0,2,0,0,18⟩ ∨
      cmp u ⟨0,0,7,0,0,0,0,0⟩ ⟨8,0,0,0,0,2,0,18⟩ ∨
      cmp u ⟨0,4,3,1,0,0,0,0⟩ ⟨4,0,0,0,2,0,0,18⟩ ∨
      cmp u ⟨0,0,3,1,0,0,0,0⟩ ⟨8,0,0,0,0,2,0,18⟩ ∨
      cmp u ⟨0,4,0,2,0,0,0,0⟩ ⟨4,0,0,0,2,0,0,18⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨8,0,0,0,0,2,0,18⟩)
    (c12 : cmp u ⟨0,4,9,0,0,0,0,0⟩ ⟨6,0,0,0,2,0,0,18⟩ ∨
      cmp u ⟨0,0,9,0,0,0,0,0⟩ ⟨10,0,0,0,0,2,0,18⟩ ∨
      cmp u ⟨0,4,4,1,0,0,0,0⟩ ⟨6,0,0,0,2,0,0,18⟩ ∨
      cmp u ⟨0,0,4,1,0,0,0,0⟩ ⟨10,0,0,0,0,2,0,18⟩ ∨
      cmp u ⟨0,4,0,2,0,0,0,0⟩ ⟨6,0,0,0,2,0,0,18⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨10,0,0,0,0,2,0,18⟩)
    (c13 : cmp u ⟨0,4,11,0,0,0,0,0⟩ ⟨8,0,0,0,2,0,0,18⟩ ∨
      cmp u ⟨0,0,11,0,0,0,0,0⟩ ⟨12,0,0,0,0,2,0,18⟩ ∨
      cmp u ⟨0,4,5,1,0,0,0,0⟩ ⟨8,0,0,0,2,0,0,18⟩ ∨
      cmp u ⟨0,0,5,1,0,0,0,0⟩ ⟨12,0,0,0,0,2,0,18⟩ ∨
      cmp u ⟨0,4,0,2,0,0,0,0⟩ ⟨8,0,0,0,2,0,0,18⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨12,0,0,0,0,2,0,18⟩)
    (c14 : cmp u ⟨0,4,13,0,0,0,0,0⟩ ⟨10,0,0,0,2,0,0,18⟩ ∨
      cmp u ⟨0,0,13,0,0,0,0,0⟩ ⟨14,0,0,0,0,2,0,18⟩ ∨
      cmp u ⟨0,4,6,1,0,0,0,0⟩ ⟨10,0,0,0,2,0,0,18⟩ ∨
      cmp u ⟨0,0,6,1,0,0,0,0⟩ ⟨14,0,0,0,0,2,0,18⟩ ∨
      cmp u ⟨0,4,0,2,0,0,0,0⟩ ⟨10,0,0,0,2,0,0,18⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨14,0,0,0,0,2,0,18⟩)
    (c15 : cmp u ⟨0,1,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,2,0,0,0,1,0,3⟩)
    (c16 : cmp u ⟨0,4,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,3,0,0,0,2,0,6⟩)
    (c21 : cmp u ⟨0,4,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,10⟩ ∨
      cmp u ⟨0,0,0,0,2,0,0,0⟩ ⟨0,6,0,0,0,3,0,10⟩)
    (c22 : cmp u ⟨0,8,0,2,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,10⟩ ∨
      cmp u ⟨0,0,0,2,1,0,0,0⟩ ⟨0,4,0,0,0,4,0,10⟩)
    : cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases c21 with t20|t20
  · rcases c15 with t21|t21
    · rcases c16 with t22|t22
      · exact finish 184 ⟨50,0,0,0,0,0,0,0⟩ hu
            (mul (mul (raise 803 v1) (mul (raise 22 v14) (raise 62 v17))) (mul (raise 274 v18) (mul (raise 97 v19) (raise 567 t22)))) (by decide) rfl
      · exact finish 142 ⟨0,0,0,0,0,0,0,0⟩ hu
            (mul (mul (raise 639 v1) (mul (raise 20 v11) (raise 20 v17))) (mul (mul (raise 71 v19) (raise 131 t20)) (mul (raise 367 t21) (raise 285 t22)))) (by decide) rfl
    · exact finish 6 ⟨0,0,0,0,0,10,0,3⟩ hu
          (mul (mul (raise 27 v1) (raise 2 v17)) (mul (raise 3 v19) (mul (raise 9 t20) (raise 8 t21)))) (by decide) rfl
  · rcases c22 with t21|t21
    · rcases c15 with t22|t22
      · exact finish 42 ⟨0,0,0,0,0,0,0,85⟩ hu
            (mul (mul (raise 189 v1) (mul (raise 4 v17) (raise 21 v19))) (mul (raise 62 t20) (mul (raise 33 t21) (raise 88 t22)))) (by decide) rfl
      · exact finish 10 ⟨0,0,0,0,0,0,0,26⟩ hu
            (mul (mul (raise 45 v1) (mul (raise 2 v17) (raise 5 v19))) (mul (raise 9 t20) (mul (raise 11 t21) (raise 11 t22)))) (by decide) rfl
    · rcases c15 with t22|t22
      · exact finish 6 ⟨0,0,0,4,0,2,0,95⟩ hu
            (mul (mul (raise 27 v1) (raise 3 v19)) (mul (raise 7 t21) (raise 16 t22))) (by decide) rfl
      · rcases c8 with t23|t23|t23|t23
        · rcases c12 with t24|t24|t24|t24|t24|t24
          · rcases c13 with t25|t25|t25|t25|t25|t25
            · rcases c14 with t26|t26|t26|t26|t26|t26
              · exact finish 6 ⟨0,0,0,0,0,0,0,80⟩ hu
                    (mul (mul (raise 18 v1) (mul (raise 6 v12) (raise 4 t21))) (mul (raise 14 t22) (mul t25 t26))) (by decide) rfl
              · exact finish 22 ⟨0,0,0,0,0,0,0,288⟩ hu
                    (mul (mul (raise 64 v1) (mul (raise 22 v12) (raise 14 t21))) (mul (raise 52 t22) (mul (raise 7 t25) t26))) (by decide) rfl
              · exact finish 6 ⟨0,0,0,0,0,0,0,70⟩ hu
                    (mul (mul (raise 14 v1) (mul (raise 5 v12) (raise 4 t21))) (mul (raise 14 t22) (mul (raise 2 t25) t26))) (by decide) rfl
              · exact finish 22 ⟨0,0,0,0,0,0,0,278⟩ hu
                    (mul (mul (raise 60 v1) (mul (raise 21 v12) (raise 14 t21))) (mul (raise 52 t22) (mul (raise 8 t25) t26))) (by decide) rfl
              · exact finish 12 ⟨0,0,0,0,0,0,0,139⟩ hu
                    (mul (mul (raise 29 v1) (mul (raise 10 v12) (raise 8 t21))) (mul (raise 28 t22) (mul (raise 5 t25) t26))) (by decide) rfl
              · exact finish 28 ⟨0,0,0,0,0,0,0,347⟩ hu
                    (mul (mul (raise 75 v1) (mul (raise 26 v12) (raise 18 t21))) (mul (raise 66 t22) (mul (raise 11 t25) t26))) (by decide) rfl
            · exact finish 18 ⟨0,0,0,0,0,0,0,224⟩ hu
                  (mul (mul (raise 48 v1) (mul (raise 18 v12) (raise 10 t21))) (mul (raise 44 t22) (mul (raise 5 t24) (raise 3 t25)))) (by decide) rfl
            · exact finish 6 ⟨0,0,0,0,0,0,0,47⟩ hu
                  (mul (mul (raise 9 v1) (mul (raise 3 v12) (raise 4 t21))) (mul (raise 14 t22) (mul (raise 2 t24) (raise 3 t25)))) (by decide) rfl
            · exact finish 18 ⟨0,0,0,0,0,0,0,191⟩ hu
                  (mul (mul (raise 39 v1) (mul (raise 15 v12) (raise 10 t21))) (mul (raise 44 t22) (mul (raise 8 t24) (raise 3 t25)))) (by decide) rfl
            · exact finish 12 ⟨0,0,0,0,0,0,0,91⟩ hu
                  (mul (mul (raise 21 v1) (mul (raise 6 v12) (raise 8 t21))) (mul (raise 28 t22) (mul (raise 7 t24) (raise 3 t25)))) (by decide) rfl
            · exact finish 24 ⟨0,0,0,0,0,0,0,235⟩ hu
                  (mul (mul (raise 51 v1) (mul (raise 18 v12) (raise 14 t21))) (mul (raise 58 t22) (mul (raise 13 t24) (raise 3 t25)))) (by decide) rfl
          · exact finish 16 ⟨0,0,0,0,0,0,0,197⟩ hu
                (mul (mul (raise 37 v1) (mul (raise 16 v12) (raise 6 t21))) (mul (raise 42 t22) (mul (raise 6 t23) (raise 7 t24)))) (by decide) rfl
          · rcases c5 with t25|t25|t25|t25
            · exact finish 3 ⟨0,0,0,0,0,0,0,10⟩ hu
                  (mul (mul (raise 4 v1) (mul (raise 2 t21) (raise 7 t22))) (mul t23 (mul (raise 3 t24) t25))) (by decide) rfl
            · exact finish 2 ⟨0,0,0,0,0,0,0,7⟩ hu
                  (mul (mul v1 (mul t21 (raise 5 t22))) (mul t23 (mul (raise 2 t24) t25))) (by decide) rfl
            · exact finish 3 ⟨0,0,0,0,0,0,0,15⟩ hu
                  (mul (mul (raise 7 v1) (mul (raise 2 t21) (raise 7 t22))) (mul (raise 3 t23) (mul (raise 2 t24) t25))) (by decide) rfl
            · exact finish 2 ⟨0,0,0,0,0,0,0,12⟩ hu
                  (mul (mul (raise 4 v1) (mul t21 (raise 5 t22))) (mul (raise 3 t23) (mul t24 t25))) (by decide) rfl
          · exact finish 10 ⟨0,0,0,0,0,0,0,68⟩ hu
                (mul (mul (raise 10 v1) (mul (raise 3 v12) (raise 2 t21))) (mul (raise 28 t22) (mul (raise 16 t23) (raise 7 t24)))) (by decide) rfl
          · rcases c5 with t25|t25|t25|t25
            · exact finish 6 ⟨2,0,0,0,0,0,0,32⟩ hu
                  (mul (mul (raise 12 v1) (raise 4 t21)) (mul (raise 14 t22) (mul (raise 3 t24) (raise 10 t25)))) (by decide) rfl
            · rcases c11 with t26|t26|t26|t26|t26|t26
              · exact finish 4 ⟨0,0,0,0,0,0,0,18⟩ hu
                    (mul (mul t21 (mul (raise 11 t22) (raise 3 t23))) (mul (raise 2 t24) (mul (raise 5 t25) t26))) (by decide) rfl
              · exact finish 6 ⟨0,0,0,0,0,0,0,30⟩ hu
                    (mul (mul t21 (mul (raise 17 t22) (raise 7 t23))) (mul (raise 3 t24) (mul (raise 7 t25) t26))) (by decide) rfl
              · exact finish 10 ⟨0,0,0,0,0,0,0,46⟩ hu
                    (mul (mul (raise 2 t21) (mul (raise 28 t22) (raise 8 t23))) (mul (raise 3 t24) (mul (raise 14 t25) (raise 4 t26)))) (by decide) rfl
              · exact finish 18 ⟨0,0,0,0,0,0,0,94⟩ hu
                    (mul (mul (raise 2 t21) (mul (raise 52 t22) (raise 24 t23))) (mul (raise 7 t24) (mul (raise 22 t25) (raise 4 t26)))) (by decide) rfl
              · exact finish 14 ⟨0,0,0,0,0,0,0,82⟩ hu
                    (mul (mul (raise 2 t21) (mul (raise 40 t22) (raise 16 t23))) (mul (raise 5 t24) (mul (raise 22 t25) (raise 2 t26)))) (by decide) rfl
              · exact finish 18 ⟨0,0,0,0,0,0,0,106⟩ hu
                    (mul (mul (raise 2 t21) (mul (raise 52 t22) (raise 24 t23))) (mul (raise 7 t24) (mul (raise 26 t25) (raise 2 t26)))) (by decide) rfl
            · exact finish 6 ⟨0,0,0,0,0,0,0,44⟩ hu
                  (mul (mul (raise 22 v1) (mul (raise 4 t21) (raise 14 t22))) (mul (raise 10 t23) (mul t24 (raise 4 t25)))) (by decide) rfl
            · exact finish 10 ⟨0,0,0,0,0,0,0,80⟩ hu
                  (mul (mul (raise 26 v1) (mul (raise 4 t21) (raise 26 t22))) (mul (raise 22 t23) (mul t24 (raise 8 t25)))) (by decide) rfl
          · rcases c5 with t25|t25|t25|t25
            · exact finish 6 ⟨0,0,0,0,0,0,0,34⟩ hu
                  (mul (mul (raise 10 v1) (mul (raise 2 t21) (raise 16 t22))) (mul (raise 10 t23) (mul (raise 3 t24) (raise 4 t25)))) (by decide) rfl
            · exact finish 2 ⟨0,0,0,0,0,0,0,12⟩ hu
                  (mul (mul (raise 6 t22) (raise 4 t23)) (mul t24 (raise 2 t25))) (by decide) rfl
            · exact finish 4 ⟨0,0,0,0,0,0,0,28⟩ hu
                  (mul (mul (raise 12 v1) (mul (raise 2 t21) (raise 10 t22))) (mul (raise 8 t23) (mul t24 (raise 2 t25)))) (by decide) rfl
            · exact finish 6 ⟨0,0,0,0,0,0,0,46⟩ hu
                  (mul (mul (raise 14 v1) (mul (raise 2 t21) (raise 16 t22))) (mul (raise 14 t23) (mul t24 (raise 4 t25)))) (by decide) rfl
        · rcases c9 with t24|t24|t24|t24
          · rcases c6 with t25|t25|t25|t25
            · rcases c12 with t26|t26|t26|t26|t26|t26
              · rcases c13 with t27|t27|t27|t27|t27|t27
                · rcases c14 with t28|t28|t28|t28|t28|t28
                  · exact finish 6 ⟨0,0,0,0,0,0,0,80⟩ hu
                        (mul (mul (raise 18 v1) (mul (raise 6 v12) (raise 4 t21))) (mul (raise 14 t22) (mul t27 t28))) (by decide) rfl
                  · exact finish 22 ⟨0,0,0,0,0,0,0,288⟩ hu
                        (mul (mul (raise 64 v1) (mul (raise 22 v12) (raise 14 t21))) (mul (raise 52 t22) (mul (raise 7 t27) t28))) (by decide) rfl
                  · exact finish 6 ⟨0,0,0,0,0,0,0,70⟩ hu
                        (mul (mul (raise 14 v1) (mul (raise 5 v12) (raise 4 t21))) (mul (raise 14 t22) (mul (raise 2 t27) t28))) (by decide) rfl
                  · exact finish 22 ⟨0,0,0,0,0,0,0,278⟩ hu
                        (mul (mul (raise 60 v1) (mul (raise 21 v12) (raise 14 t21))) (mul (raise 52 t22) (mul (raise 8 t27) t28))) (by decide) rfl
                  · exact finish 12 ⟨0,0,0,0,0,0,0,139⟩ hu
                        (mul (mul (raise 29 v1) (mul (raise 10 v12) (raise 8 t21))) (mul (raise 28 t22) (mul (raise 5 t27) t28))) (by decide) rfl
                  · exact finish 28 ⟨0,0,0,0,0,0,0,347⟩ hu
                        (mul (mul (raise 75 v1) (mul (raise 26 v12) (raise 18 t21))) (mul (raise 66 t22) (mul (raise 11 t27) t28))) (by decide) rfl
                · exact finish 6 ⟨0,0,0,0,0,0,0,83⟩ hu
                      (mul (mul (raise 11 v1) (raise 6 v12)) (mul (raise 18 t22) (mul (raise 10 t23) t27))) (by decide) rfl
                · exact finish 2 ⟨0,0,0,0,0,0,0,19⟩ hu
                      (mul (mul v1 v12) (mul (raise 6 t22) (mul (raise 4 t23) t27))) (by decide) rfl
                · exact finish 22 ⟨0,0,0,0,0,0,0,256⟩ hu
                      (mul (mul (raise 13 v12) (mul (raise 66 t22) (raise 26 t23))) (mul (raise 16 t25) (mul t26 (raise 9 t27)))) (by decide) rfl
                · exact finish 4 ⟨0,0,0,0,0,0,0,37⟩ hu
                      (mul (mul (raise 3 v1) (mul (raise 2 v12) (raise 12 t22))) (mul (raise 8 t23) (mul t26 t27))) (by decide) rfl
                · exact finish 8 ⟨0,0,0,0,0,0,0,90⟩ hu
                      (mul (mul (raise 10 v1) (mul (raise 6 v12) (raise 24 t22))) (mul (raise 14 t23) (mul (raise 2 t26) t27))) (by decide) rfl
              · exact finish 4 ⟨0,0,0,0,0,0,0,53⟩ hu
                    (mul (mul (raise 7 v1) (raise 4 v12)) (mul (raise 12 t22) (mul (raise 6 t23) t26))) (by decide) rfl
              · exact finish 2 ⟨0,0,0,0,0,0,0,18⟩ hu
                    (mul (mul (raise 2 v1) v12) (mul (raise 6 t22) (mul (raise 4 t23) t26))) (by decide) rfl
              · exact finish 2 ⟨0,0,0,0,0,0,0,22⟩ hu
                    (mul (mul v12 (raise 6 t22)) (mul (raise 2 t23) (mul (raise 2 t25) t26))) (by decide) rfl
              · exact finish 2 ⟨0,0,0,0,0,0,0,16⟩ hu
                    (mul (mul (raise 6 t22) (raise 4 t23)) (mul (raise 2 t25) t26)) (by decide) rfl
              · rcases c11 with t27|t27|t27|t27|t27|t27
                · exact finish 14 ⟨0,0,0,0,0,0,0,138⟩ hu
                      (mul (mul (raise 4 v12) (mul (raise 42 t22) (raise 18 t23))) (mul (raise 16 t25) (mul (raise 5 t26) (raise 2 t27)))) (by decide) rfl
                · exact finish 10 ⟨0,0,0,0,0,0,0,106⟩ hu
                      (mul (mul (raise 4 v12) (mul (raise 30 t22) (raise 10 t23))) (mul (raise 12 t25) (mul (raise 3 t26) (raise 2 t27)))) (by decide) rfl
                · exact finish 10 ⟨0,0,0,0,0,0,0,94⟩ hu
                      (mul (mul (raise 2 v12) (mul (raise 30 t22) (raise 14 t23))) (mul (raise 12 t25) (mul (raise 3 t26) (raise 2 t27)))) (by decide) rfl
                · exact finish 6 ⟨0,0,0,0,0,0,0,62⟩ hu
                      (mul (mul (raise 2 v12) (mul (raise 18 t22) (raise 6 t23))) (mul (raise 8 t25) (mul t26 (raise 2 t27)))) (by decide) rfl
                · exact finish 10 ⟨0,0,0,0,0,0,0,104⟩ hu
                      (mul (mul (raise 2 v12) (mul (raise 30 t22) (raise 14 t23))) (mul (raise 14 t25) (mul (raise 3 t26) t27))) (by decide) rfl
                · exact finish 8 ⟨0,0,0,0,0,0,0,88⟩ hu
                      (mul (mul (raise 2 v12) (mul (raise 24 t22) (raise 10 t23))) (mul (raise 12 t25) (mul (raise 2 t26) t27))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,0,0,0,16⟩ hu
                  (mul (mul (raise 2 v1) v12) (mul (raise 3 t22) (mul t23 t25))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,0,0,0,11⟩ hu
                  (mul (mul v1 (raise 3 t22)) (mul (raise 2 t23) (mul t24 t25))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,0,0,0,11⟩ hu
                  (mul (mul v1 (raise 3 t22)) (mul t23 (mul (raise 2 t24) t25))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,14⟩ hu
                (mul (mul (raise 3 v1) v12) (mul (raise 3 t22) (mul t23 t24))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,9⟩ hu
                (mul (mul v1 v5) (mul (raise 3 t22) (mul (raise 3 t23) t24))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,8⟩ hu
                (mul (mul v1 (raise 2 v5)) (mul (raise 3 t22) (mul (raise 3 t23) t24))) (by decide) rfl
        · exact finish 6 ⟨0,0,0,0,0,0,0,75⟩ hu
              (mul (mul (raise 27 v1) (mul (raise 2 v12) (raise 3 v19))) (mul (raise 5 t21) (mul (raise 10 t22) (raise 10 t23)))) (by decide) rfl
        · exact finish 22 ⟨0,0,0,0,0,0,0,355⟩ hu
              (mul (mul (raise 49 v1) (mul (raise 14 v12) (raise 21 v19))) (mul (raise 5 t21) (mul (raise 40 t22) (raise 50 t23)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma at_cc_25 {a b X R I L : ℕ}
    (core : AtCC.Core a b X R I L) (bk : AtCC.B2 b R I L)
    (haI : X^5 ≤ I) :
    X^7*R^7 ≤ 2^40*a^9*b^2*I^2*L^5 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,I,L,1,2⟩ t := core.pos
  have hf := at_cc_25_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf core.v1 core.v5 core.v11 core.v12 bk.v14 bk.v17 bk.v18 haI core.c5 core.c6 core.c8 core.c9 core.c11 core.c12 core.c13 core.c14 bk.c15 bk.c16 bk.c21 bk.c22
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

end PairBudget

end RedBOneOutsideHighValuationAux
