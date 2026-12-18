import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CCFirst

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace PairBudget

variable {u : Exp}

set_option maxHeartbeats 5500000 in
private lemma at_cc_31_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v13 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v19 : cmp u ⟨0,0,2,0,1,0,0,0⟩ ⟨6,0,0,0,0,2,0,9⟩)
    (c0 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    (c7 : cmp u ⟨1,2,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨2,2,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,1,0,3⟩ ∨
      cmp u ⟨2,4,1,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩)
    (c23 : cmp u ⟨2,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,0,1,0,1,0,0,0⟩ ⟨4,0,0,0,0,2,0,8⟩)
    (c24 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨2,0,0,0,0,1,0,7⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨2,0,0,0,1,1,0,7⟩)
    : cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases c24 with t20|t20
  · exact finish 4 ⟨0,0,0,0,0,1,0,86⟩ hu
        (mul (mul (raise 8 v0) (raise 22 v3)) (mul (raise 2 v13) (mul (raise 3 v19) (raise 13 t20)))) (by decide) rfl
  · rcases c23 with t21|t21
    · exact finish 9 ⟨5,0,0,0,0,1,0,86⟩ hu
          (mul (mul (raise 18 v0) (raise 21 v13)) (mul (raise 22 v19) (raise 19 t21))) (by decide) rfl
    · rcases c0 with t22|t22
      · exact finish 18 ⟨0,8,0,0,0,9,0,299⟩ hu
            (mul (mul (raise 42 v13) (raise 23 t20)) (mul (raise 29 t21) (raise 28 t22))) (by decide) rfl
      · rcases c7 with t23|t23|t23
        · exact finish 3 ⟨0,0,0,0,0,0,0,14⟩ hu
              (mul (mul (raise 20 v0) (mul (raise 7 v13) (raise 5 v19))) (mul (raise 2 t20) (mul (raise 5 t21) (raise 7 t23)))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,0,0,0,19⟩ hu
              (mul (mul (raise 7 v1) (raise 2 v19)) (mul t20 (mul (raise 14 t22) (raise 5 t23)))) (by decide) rfl
        · exact finish 12 ⟨0,0,0,0,0,0,0,168⟩ hu
              (mul (mul (raise 52 v0) (mul v1 (raise 28 v13))) (mul (raise 26 v19) (mul (raise 8 t20) (raise 7 t23)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma at_cc_31 {a b X R I L : ℕ}
    (core : AtCC.Core a b X R I L) (bk : AtCC.B3 b R I L)
    (st : AtCC.Stage 1 a X I L) :
    X^7*R^7 ≤ 2^40*a^9*b^2*I^2*L^5 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,I,L,1,2⟩ t := core.pos
  have hf := at_cc_31_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf core.v0 core.v1 core.v3 bk.v13 (by simpa only [pow_one, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] using st.v2) core.c0 core.c7 (by simpa only [pow_one, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] using st.c1) (by simpa only [pow_one, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] using st.c2)
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 5500000 in
private lemma at_cc_32_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v4 : cmp u ⟨1,2,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩)
    (v13 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v18 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,3,0,0,0,0,0⟩)
    (v19 : cmp u ⟨0,0,3,0,1,0,0,0⟩ ⟨10,0,0,0,0,2,0,9⟩)
    (c0 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    (c3 : cmp u ⟨1,2,1,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨1,0,0,0,0,1,0,1⟩ ∨
      cmp u ⟨1,2,0,1,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,0,0,0,0,1,0,1⟩)
    (c7 : cmp u ⟨1,2,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨2,2,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,1,0,3⟩ ∨
      cmp u ⟨2,4,1,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩)
    (c15 : cmp u ⟨0,1,0,3,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,4⟩)
    (c16 : cmp u ⟨0,6,0,6,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,14⟩ ∨
      cmp u ⟨0,1,0,6,0,0,0,0⟩ ⟨0,0,0,0,2,1,0,14⟩ ∨
      cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,7,0,0,0,3,0,14⟩)
    (c17 : cmp u ⟨0,4,0,3,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,7⟩ ∨
      cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,3,0,0,0,2,0,7⟩)
    (c19 : cmp u ⟨0,5,0,6,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,10⟩ ∨
      cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,3,0,0,1,2,0,10⟩ ∨
      cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,6,0,0,0,3,0,10⟩)
    (c20 : cmp u ⟨0,7,0,6,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,10⟩ ∨
      cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,2,0,0,1,3,0,10⟩)
    (c22 : cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨3,0,0,0,0,1,0,3⟩)
    (c23 : cmp u ⟨2,0,2,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,0,2,0,1,0,0,0⟩ ⟨8,0,0,0,0,2,0,8⟩)
    (c24 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨4,0,0,0,0,1,0,7⟩ ∨
      cmp u ⟨0,0,5,0,0,0,0,0⟩ ⟨4,0,0,0,1,1,0,7⟩)
    : cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases c22 with t20|t20
  · rcases c15 with t21|t21
    · rcases c24 with t22|t22
      · exact finish 3 ⟨0,0,0,0,0,5,0,38⟩ hu
            (mul (mul (raise 13 v0) (raise 3 v19)) (mul (raise 6 t20) (mul (raise 7 t21) (raise 4 t22)))) (by decide) rfl
      · rcases c23 with t23|t23
        · exact finish 3 ⟨0,0,0,0,0,6,0,48⟩ hu
              (mul (mul (raise 13 v0) (raise 4 v19)) (mul (raise 7 t21) (mul t22 (raise 2 t23)))) (by decide) rfl
        · rcases c0 with t24|t24
          · exact finish 15 ⟨0,0,0,0,0,26,0,256⟩ hu
                (mul (mul (raise 61 v0) (raise 35 t21)) (mul (raise 13 t22) (mul (raise 18 t23) (raise 4 t24)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,2,0,18⟩ hu
                (mul (mul (raise 3 v0) (raise 2 t21)) (mul t22 (mul t23 t24))) (by decide) rfl
    · rcases c16 with t22|t22|t22
      · rcases c24 with t23|t23
        · exact finish 48 ⟨0,0,0,9,0,27,0,86⟩ hu
              (mul (mul (raise 168 t20) (raise 63 t21)) (mul (raise 26 t22) (raise 150 t23))) (by decide) rfl
        · rcases c0 with t24|t24
          · exact finish 246 ⟨0,0,0,0,0,495,0,3614⟩ hu
                (mul (mul (raise 153 v19) (raise 258 t21)) (mul (raise 158 t22) (mul (raise 171 t23) (raise 408 t24)))) (by decide) rfl
          · exact finish 114 ⟨0,0,0,0,0,309,0,1970⟩ hu
                (mul (mul (raise 51 v19) (raise 30 t21)) (mul (raise 50 t22) (mul (raise 129 t23) (raise 408 t24)))) (by decide) rfl
      · rcases c24 with t23|t23
        · exact finish 6 ⟨0,0,0,0,0,2,0,0⟩ hu
              (mul (mul v0 (raise 21 t20)) (mul (raise 4 t21) (mul (raise 5 t22) (raise 19 t23)))) (by decide) rfl
        · rcases c0 with t24|t24
          · exact finish 6 ⟨0,0,0,0,0,19,0,88⟩ hu
                (mul (mul (raise 17 v1) (raise 2 v19)) (mul (raise 7 t22) (raise 19 t24))) (by decide) rfl
          · rcases c23 with t25|t25
            · exact finish 14 ⟨0,0,0,0,0,29,0,180⟩ hu
                  (mul (mul (raise 11 v19) (raise 10 t22)) (mul (raise 9 t23) (mul (raise 38 t24) (raise 10 t25)))) (by decide) rfl
            · rcases c3 with t26|t26|t26|t26
              · exact finish 37 ⟨0,0,0,0,0,76,0,568⟩ hu
                    (mul (mul (raise 21 t22) (raise 38 t23)) (mul (raise 133 t24) (mul (raise 25 t25) (raise 19 t26)))) (by decide) rfl
              · exact finish 35 ⟨0,0,0,0,0,57,0,526⟩ hu
                    (mul (mul (raise 25 t22) (raise 38 t23)) (mul (raise 95 t24) (mul (raise 18 t25) (raise 19 t26)))) (by decide) rfl
              · exact finish 17 ⟨0,0,0,0,0,38,0,300⟩ hu
                    (mul (mul (raise 4 t22) (raise 19 t23)) (mul (raise 76 t24) (mul (raise 12 t25) (raise 19 t26)))) (by decide) rfl
              · exact finish 15 ⟨0,0,0,0,0,19,0,258⟩ hu
                    (mul (mul (raise 8 t22) (raise 19 t23)) (mul (raise 38 t24) (mul (raise 5 t25) (raise 19 t26)))) (by decide) rfl
      · rcases c17 with t23|t23
        · rcases c24 with t24|t24
          · rcases c0 with t25|t25
            · exact finish 39 ⟨0,0,0,0,0,0,0,30⟩ hu
                  (mul (mul (raise 13 v13) (mul (raise 129 t20) (raise 25 t22))) (mul (raise 28 t23) (mul (raise 120 t24) (raise 15 t25)))) (by decide) rfl
            · exact finish 8 ⟨0,0,0,0,0,0,0,0⟩ hu
                  (mul (mul v13 (mul (raise 28 t20) (raise 5 t22))) (mul (raise 6 t23) (mul (raise 25 t24) (raise 5 t25)))) (by decide) rfl
          · rcases c23 with t25|t25
            · exact finish 6 ⟨0,0,0,0,0,0,0,3⟩ hu
                  (mul (mul (raise 2 v13) (mul (raise 7 v18) (raise 9 v19))) (mul (raise 4 t22) (mul (raise 4 t23) (raise 18 t25)))) (by decide) rfl
            · rcases c0 with t26|t26
              · exact finish 18 ⟨0,0,0,0,0,75,0,216⟩ hu
                    (mul (mul (raise 81 v1) (raise 28 v18)) (mul (raise 5 t22) (mul (raise 32 t23) (raise 129 t26)))) (by decide) rfl
              · rcases c3 with t27|t27|t27|t27
                · exact finish 37 ⟨0,0,0,0,0,97,0,652⟩ hu
                      (mul (mul (raise 21 t23) (raise 38 t24)) (mul (raise 25 t25) (mul (raise 196 t26) (raise 19 t27)))) (by decide) rfl
                · exact finish 35 ⟨0,0,0,0,0,82,0,626⟩ hu
                      (mul (mul (raise 25 t23) (raise 38 t24)) (mul (raise 18 t25) (mul (raise 170 t26) (raise 19 t27)))) (by decide) rfl
                · exact finish 17 ⟨0,0,0,0,0,42,0,316⟩ hu
                      (mul (mul (raise 4 t23) (raise 19 t24)) (mul (raise 12 t25) (mul (raise 88 t26) (raise 19 t27)))) (by decide) rfl
                · exact finish 15 ⟨0,0,0,0,0,27,0,290⟩ hu
                      (mul (mul (raise 8 t23) (raise 19 t24)) (mul (raise 5 t25) (mul (raise 62 t26) (raise 19 t27)))) (by decide) rfl
        · rcases c20 with t24|t24
          · rcases c24 with t25|t25
            · rcases c0 with t26|t26
              · exact finish 33 ⟨0,0,0,0,0,0,0,226⟩ hu
                    (mul (mul (raise 38 v13) (mul (raise 115 t20) (raise 31 t23))) (mul (raise 4 t24) (mul (raise 103 t25) t26))) (by decide) rfl
              · exact finish 16 ⟨0,0,0,0,0,0,0,108⟩ hu
                    (mul (mul (raise 18 v13) (mul (raise 56 t20) (raise 15 t23))) (mul (raise 2 t24) (mul (raise 50 t25) t26))) (by decide) rfl
            · rcases c0 with t26|t26
              · exact finish 30 ⟨0,0,0,0,0,96,0,591⟩ hu
                    (mul (mul (raise 34 v13) (raise 19 v18)) (mul (raise 27 v19) (mul (raise 18 t24) (raise 186 t26)))) (by decide) rfl
              · rcases c23 with t27|t27
                · exact finish 156 ⟨0,0,0,0,0,0,0,1468⟩ hu
                      (mul (mul (raise 174 v19) (mul (raise 203 t23) (raise 60 t24))) (mul (raise 26 t25) (mul (raise 123 t26) (raise 220 t27)))) (by decide) rfl
                · rcases c3 with t28|t28|t28|t28
                  · exact finish 2 ⟨1,0,0,0,0,0,0,30⟩ hu
                        (mul (mul (raise 6 v1) v19) (mul (raise 4 t23) (mul (raise 2 t26) (raise 5 t28)))) (by decide) rfl
                  · exact finish 13 ⟨30,0,0,0,0,0,0,306⟩ hu
                        (mul (mul (raise 2 v1) (raise 5 t24)) (mul (raise 6 t25) (mul (raise 61 t26) (raise 59 t28)))) (by decide) rfl
                  · exact finish 3 ⟨0,0,0,0,0,0,0,44⟩ hu
                        (mul (mul (raise 2 v19) (raise 4 t23)) (mul (raise 3 t25) (mul (raise 4 t26) (raise 5 t28)))) (by decide) rfl
                  · exact finish 40 ⟨14,0,0,0,0,0,0,860⟩ hu
                        (mul (mul (raise 11 t23) (raise 6 t24)) (mul (raise 56 t25) (mul (raise 89 t26) (raise 122 t28)))) (by decide) rfl
          · rcases c24 with t25|t25
            · exact finish 6 ⟨0,0,0,0,0,0,0,77⟩ hu
                  (mul (mul (raise 16 v1) v4) (mul (raise 13 t20) (mul (raise 7 t24) (raise 9 t25)))) (by decide) rfl
            · rcases c0 with t26|t26
              · rcases c23 with t27|t27
                · exact finish 24 ⟨0,2,0,0,0,0,0,412⟩ hu
                      (mul (mul (raise 10 v13) (raise 15 v19)) (mul (raise 23 t24) (mul (raise 21 t25) (raise 9 t27)))) (by decide) rfl
                · rcases c7 with t28|t28|t28
                  · exact finish 3 ⟨0,0,0,0,0,0,0,50⟩ hu
                        (mul (mul v13 (mul (raise 3 t24) (raise 3 t25))) (mul (raise 2 t26) (mul (raise 2 t27) t28))) (by decide) rfl
                  · exact finish 6 ⟨0,0,0,0,0,0,0,109⟩ hu
                        (mul (mul (raise 4 v13) (mul (raise 5 t24) (raise 6 t25))) (mul (raise 4 t26) (mul (raise 4 t27) t28))) (by decide) rfl
                  · exact finish 78 ⟨0,0,0,0,0,0,0,1412⟩ hu
                        (mul (mul (raise 40 v13) (mul (raise 71 t24) (raise 85 t25))) (mul (raise 26 t26) (mul (raise 46 t27) (raise 3 t28)))) (by decide) rfl
              · rcases c3 with t27|t27|t27|t27
                · exact finish 9 ⟨0,0,0,0,0,0,0,161⟩ hu
                      (mul (mul (raise 8 v1) (mul v13 (raise 3 v19))) (mul (raise 10 t24) (mul (raise 9 t25) t27))) (by decide) rfl
                · exact finish 3 ⟨0,0,0,0,0,0,0,57⟩ hu
                      (mul (mul (raise 2 v1) (mul v13 v19)) (mul (raise 3 t24) (mul (raise 3 t25) t27))) (by decide) rfl
                · exact finish 7 ⟨0,0,0,0,0,0,0,124⟩ hu
                      (mul (mul (raise 8 v1) (raise 2 v19)) (mul (raise 8 t24) (mul (raise 7 t25) t27))) (by decide) rfl
                · exact finish 1 ⟨0,0,0,0,0,0,0,20⟩ hu
                      (mul (mul (raise 2 v1) t24) (mul t25 t27)) (by decide) rfl
  · rcases c15 with t21|t21
    · exact finish 3 ⟨0,0,0,0,0,3,0,75⟩ hu
          (mul (mul (raise 9 v0) (raise 4 v13)) (mul v18 (mul (raise 12 t20) (raise 3 t21)))) (by decide) rfl
    · rcases c19 with t22|t22|t22
      · rcases c0 with t23|t23
        · exact finish 6 ⟨3,0,0,0,0,7,0,117⟩ hu
              (mul (mul (raise 17 t20) (raise 6 t21)) (mul (raise 4 t22) (raise 8 t23))) (by decide) rfl
        · exact finish 6 ⟨0,0,0,0,0,4,0,114⟩ hu
              (mul (mul (raise 9 v0) (raise 21 t20)) (mul (raise 5 t21) (mul (raise 4 t22) (raise 3 t23)))) (by decide) rfl
      · rcases c20 with t23|t23
        · rcases c0 with t24|t24
          · exact finish 15 ⟨0,0,0,0,0,0,0,276⟩ hu
                (mul (mul (raise 12 v0) (mul v13 (raise 49 t20))) (mul (raise 13 t22) (mul (raise 4 t23) (raise 7 t24)))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,0,3,0,41⟩ hu
                (mul (mul (raise 3 v0) (raise 7 t20)) (mul t23 (raise 8 t24))) (by decide) rfl
        · exact finish 6 ⟨0,0,0,0,0,0,0,146⟩ hu
              (mul (mul (raise 8 v0) v4) (mul (raise 8 v13) (mul (raise 21 t20) (raise 3 t23)))) (by decide) rfl
      · rcases c20 with t23|t23
        · rcases c0 with t24|t24
          · exact finish 24 ⟨0,0,0,0,0,0,0,491⟩ hu
                (mul (mul (raise 27 v0) (mul (raise 12 v13) (raise 81 t20))) (mul (raise 13 t22) (mul (raise 9 t23) (raise 6 t24)))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,0,0,0,37⟩ hu
                (mul (mul (raise 3 v0) (raise 7 t20)) (mul t22 (mul t23 (raise 2 t24)))) (by decide) rfl
        · exact finish 6 ⟨0,0,0,0,0,0,0,146⟩ hu
              (mul (mul (raise 8 v0) v4) (mul (raise 8 v13) (mul (raise 21 t20) (raise 3 t23)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma at_cc_32 {a b X R I L : ℕ}
    (core : AtCC.Core a b X R I L) (bk : AtCC.B3 b R I L)
    (st : AtCC.Stage 2 a X I L) :
    X^7*R^7 ≤ 2^40*a^9*b^2*I^2*L^5 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,I,L,1,2⟩ t := core.pos
  have hf := at_cc_32_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf core.v0 core.v1 core.v4 bk.v13 st.v1 st.v2 core.c0 core.c3 core.c7 bk.c15 bk.c16 bk.c17 bk.c19 bk.c20 st.c0 st.c1 st.c2
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 5500000 in
private lemma at_cc_33_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v13 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v15 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,5,0,0,0,1,0,8⟩)
    (v17 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v18 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,4,0,0,0,0,0⟩)
    (v19 : cmp u ⟨0,0,4,0,1,0,0,0⟩ ⟨14,0,0,0,0,2,0,9⟩)
    (c0 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    (c2 : cmp u ⟨1,2,2,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨3,0,0,0,0,1,0,4⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨1,1,0,0,0,1,0,4⟩ ∨
      cmp u ⟨1,2,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨3,0,0,0,0,1,0,4⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨1,1,0,0,0,1,0,4⟩)
    (c3 : cmp u ⟨1,2,1,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨1,0,0,0,0,1,0,1⟩ ∨
      cmp u ⟨1,2,0,1,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,0,0,0,0,1,0,1⟩)
    (c15 : cmp u ⟨0,1,0,3,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,4⟩)
    (c16 : cmp u ⟨0,6,0,6,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,14⟩ ∨
      cmp u ⟨0,1,0,6,0,0,0,0⟩ ⟨0,0,0,0,2,1,0,14⟩ ∨
      cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,7,0,0,0,3,0,14⟩)
    (c17 : cmp u ⟨0,4,0,3,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,7⟩ ∨
      cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,3,0,0,0,2,0,7⟩)
    (c19 : cmp u ⟨0,5,0,6,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,10⟩ ∨
      cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,3,0,0,1,2,0,10⟩ ∨
      cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,6,0,0,0,3,0,10⟩)
    (c20 : cmp u ⟨0,7,0,6,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,10⟩ ∨
      cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,2,0,0,1,3,0,10⟩)
    (c22 : cmp u ⟨1,0,3,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨5,0,0,0,0,1,0,3⟩)
    (c23 : cmp u ⟨2,0,3,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,0,3,0,1,0,0,0⟩ ⟨12,0,0,0,0,2,0,8⟩)
    (c24 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨6,0,0,0,0,1,0,7⟩ ∨
      cmp u ⟨0,0,7,0,0,0,0,0⟩ ⟨6,0,0,0,1,1,0,7⟩)
    : cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases c15 with t20|t20
  · rcases c22 with t21|t21
    · rcases c0 with t22|t22
      · exact finish 96 ⟨0,0,0,0,0,307,0,2114⟩ hu
            (mul (mul (raise 39 v15) (raise 67 v19)) (mul (raise 185 t20) (mul (raise 74 t21) (raise 182 t22)))) (by decide) rfl
      · exact finish 46 ⟨0,0,0,0,0,149,0,1085⟩ hu
            (mul (mul (raise 13 v15) (raise 34 v19)) (mul (raise 64 t20) (mul (raise 62 t21) (raise 91 t22)))) (by decide) rfl
    · rcases c0 with t22|t22
      · exact finish 6 ⟨0,0,0,0,0,15,0,146⟩ hu
            (mul (mul (raise 11 v0) (raise 2 v15)) (mul (raise 12 t20) (mul (raise 13 t21) (raise 3 t22)))) (by decide) rfl
      · exact finish 6 ⟨0,0,0,0,0,15,0,151⟩ hu
            (mul (mul (raise 16 v0) v15) (mul (raise 12 t20) (mul (raise 14 t21) (raise 3 t22)))) (by decide) rfl
  · rcases c22 with t21|t21
    · rcases c16 with t22|t22|t22
      · rcases c0 with t23|t23
        · exact finish 66 ⟨0,0,0,0,0,180,0,1127⟩ hu
              (mul (mul (raise 45 v19) (raise 60 t20)) (mul (raise 36 t21) (mul (raise 47 t22) (raise 174 t23)))) (by decide) rfl
        · exact finish 69 ⟨0,0,0,0,0,204,0,1430⟩ hu
              (mul (mul (raise 51 v19) (raise 39 t20)) (mul (raise 93 t21) (mul (raise 32 t22) (raise 174 t23)))) (by decide) rfl
      · rcases c24 with t23|t23
        · rcases c0 with t24|t24
          · exact finish 27 ⟨0,0,0,0,0,49,0,242⟩ hu
                (mul (mul (raise 11 t20) (raise 51 t21)) (mul (raise 26 t22) (mul (raise 49 t23) (raise 36 t24)))) (by decide) rfl
          · exact finish 9 ⟨0,0,0,0,0,17,0,97⟩ hu
                (mul (mul (raise 4 t20) (raise 21 t21)) (mul (raise 7 t22) (mul (raise 17 t23) (raise 9 t24)))) (by decide) rfl
        · rcases c0 with t24|t24
          · rcases c23 with t25|t25
            · exact finish 24 ⟨0,0,0,0,0,59,0,313⟩ hu
                  (mul (mul (raise 16 v19) (raise 28 t22)) (mul t23 (mul (raise 76 t24) (raise 7 t25)))) (by decide) rfl
            · rcases c2 with t26|t26|t26|t26|t26|t26
              · exact finish 96 ⟨0,0,0,0,0,223,0,1283⟩ hu
                    (mul (mul (raise 112 t22) (raise 23 t23)) (mul (raise 316 t24) (mul (raise 61 t25) (raise 6 t26)))) (by decide) rfl
              · exact finish 12 ⟨0,0,0,0,0,27,0,161⟩ hu
                    (mul (mul (raise 14 t22) (raise 3 t23)) (mul (raise 38 t24) (mul (raise 7 t25) (raise 2 t26)))) (by decide) rfl
              · exact finish 48 ⟨0,0,0,0,0,107,0,643⟩ hu
                    (mul (mul (raise 56 t22) (raise 13 t23)) (mul (raise 146 t24) (mul (raise 29 t25) (raise 6 t26)))) (by decide) rfl
              · exact finish 108 ⟨0,0,0,0,0,253,0,1469⟩ hu
                    (mul (mul (raise 124 t22) (raise 29 t23)) (mul (raise 352 t24) (mul (raise 67 t25) (raise 6 t26)))) (by decide) rfl
              · exact finish 16 ⟨0,0,0,0,0,37,0,223⟩ hu
                    (mul (mul (raise 18 t22) (raise 5 t23)) (mul (raise 50 t24) (mul (raise 9 t25) (raise 2 t26)))) (by decide) rfl
              · exact finish 60 ⟨0,0,0,0,0,137,0,829⟩ hu
                    (mul (mul (raise 68 t22) (raise 19 t23)) (mul (raise 182 t24) (mul (raise 35 t25) (raise 6 t26)))) (by decide) rfl
          · exact finish 14 ⟨0,0,0,0,0,43,0,269⟩ hu
                (mul (mul (raise 9 v1) (raise 3 v19)) (mul (raise 10 t22) (mul (raise 11 t23) (raise 38 t24)))) (by decide) rfl
      · rcases c17 with t23|t23
        · rcases c24 with t24|t24
          · rcases c19 with t25|t25|t25
            · exact finish 9 ⟨0,0,0,0,0,10,0,89⟩ hu
                  (mul (mul (raise 21 t21) (raise 6 t22)) (mul t23 (mul (raise 17 t24) (raise 4 t25)))) (by decide) rfl
            · rcases c2 with t26|t26|t26|t26|t26|t26
              · exact finish 159 ⟨0,0,0,0,0,162,0,1909⟩ hu
                    (mul (mul (raise 363 t21) (raise 39 t23)) (mul (raise 301 t24) (mul (raise 166 t25) (raise 12 t26)))) (by decide) rfl
              · exact finish 33 ⟨0,0,0,0,0,30,0,415⟩ hu
                    (mul (mul (raise 69 t21) (raise 9 t23)) (mul (raise 55 t24) (mul (raise 34 t25) (raise 12 t26)))) (by decide) rfl
              · exact finish 69 ⟨0,0,0,0,0,66,0,823⟩ hu
                    (mul (mul (raise 153 t21) (raise 21 t23)) (mul (raise 127 t24) (mul (raise 70 t25) (raise 12 t26)))) (by decide) rfl
              · exact finish 189 ⟨0,0,0,0,0,198,0,2303⟩ hu
                    (mul (mul (raise 441 t21) (raise 45 t23)) (mul (raise 359 t24) (mul (raise 194 t25) (raise 12 t26)))) (by decide) rfl
              · exact finish 63 ⟨0,0,0,0,0,66,0,809⟩ hu
                    (mul (mul (raise 147 t21) (raise 15 t23)) (mul (raise 113 t24) (mul (raise 62 t25) (raise 12 t26)))) (by decide) rfl
              · exact finish 99 ⟨0,0,0,0,0,102,0,1217⟩ hu
                    (mul (mul (raise 231 t21) (raise 27 t23)) (mul (raise 185 t24) (mul (raise 98 t25) (raise 12 t26)))) (by decide) rfl
            · exact finish 9 ⟨0,0,0,0,0,7,0,85⟩ hu
                  (mul (mul (raise 21 t21) (raise 4 t22)) (mul (raise 7 t23) (mul (raise 17 t24) (raise 3 t25)))) (by decide) rfl
          · rcases c19 with t25|t25|t25
            · rcases c23 with t26|t26
              · exact finish 288 ⟨0,0,0,0,0,423,0,4177⟩ hu
                    (mul (mul (raise 192 v19) (raise 188 t22)) (mul (raise 69 t24) (mul (raise 148 t25) (raise 255 t26)))) (by decide) rfl
              · rcases c0 with t27|t27
                · exact finish 6 ⟨0,0,0,0,0,15,0,100⟩ hu
                      (mul (mul (raise 2 t22) t24) (mul (raise 5 t25) (mul (raise 4 t26) (raise 23 t27)))) (by decide) rfl
                · exact finish 66 ⟨0,0,0,0,0,165,0,1307⟩ hu
                      (mul (mul (raise 22 t22) (raise 57 t24)) (mul (raise 32 t25) (mul (raise 21 t26) (raise 138 t27)))) (by decide) rfl
            · rcases c23 with t26|t26
              · exact finish 264 ⟨0,0,0,0,0,345,0,4111⟩ hu
                    (mul (mul (raise 212 v19) (raise 72 t23)) (mul (raise 7 t24) (mul (raise 272 t25) (raise 317 t26)))) (by decide) rfl
              · rcases c2 with t27|t27|t27|t27|t27|t27
                · exact finish 132 ⟨0,0,0,0,0,155,0,2355⟩ hu
                      (mul (mul (raise 12 t23) (raise 87 t24)) (mul (raise 148 t25) (mul (raise 61 t26) (raise 66 t27)))) (by decide) rfl
                · exact finish 66 ⟨0,0,0,0,0,51,0,1151⟩ hu
                      (mul (mul (raise 18 t23) (raise 37 t24)) (mul (raise 68 t25) (mul (raise 9 t26) (raise 88 t27)))) (by decide) rfl
                · exact finish 33 ⟨0,0,0,0,0,26,0,543⟩ hu
                      (mul (mul (raise 15 t23) (raise 18 t24)) (mul (raise 31 t25) (mul (raise 13 t26) (raise 33 t27)))) (by decide) rfl
                · exact finish 330 ⟨0,0,0,0,0,469,0,6321⟩ hu
                      (mul (mul (raise 18 t23) (raise 279 t24)) (mul (raise 332 t25) (mul (raise 119 t26) (raise 132 t27)))) (by decide) rfl
                · exact finish 110 ⟨0,0,0,0,0,157,0,2225⟩ hu
                      (mul (mul (raise 14 t23) (raise 107 t24)) (mul (raise 92 t25) (mul (raise 7 t26) (raise 88 t27)))) (by decide) rfl
                · exact finish 198 ⟨0,0,0,0,0,263,0,3783⟩ hu
                      (mul (mul (raise 54 t23) (raise 177 t24)) (mul (raise 160 t25) (mul (raise 49 t26) (raise 132 t27)))) (by decide) rfl
            · exact finish 42 ⟨0,0,0,0,0,57,0,791⟩ hu
                  (mul (mul (raise 27 v1) (raise 9 v19)) (mul (raise 30 t23) (mul (raise 33 t24) (raise 34 t25)))) (by decide) rfl
        · rcases c20 with t24|t24
          · rcases c24 with t25|t25
            · exact finish 39 ⟨4,0,0,0,0,0,0,381⟩ hu
                  (mul (mul (raise 91 t21) (raise 61 t23)) (mul (raise 15 t24) (raise 73 t25))) (by decide) rfl
            · rcases c23 with t26|t26
              · exact finish 312 ⟨0,0,0,0,0,95,0,4393⟩ hu
                    (mul (mul (raise 204 v19) (raise 488 t23)) (mul (raise 120 t24) (mul (raise 81 t25) (raise 267 t26)))) (by decide) rfl
              · rcases c3 with t27|t27|t27|t27
                · rcases c2 with t28|t28|t28|t28|t28|t28
                  · exact finish 3 ⟨0,0,0,0,0,7,0,65⟩ hu
                        (mul (mul (raise 15 v1) (raise 3 v13)) (mul (raise 4 t23) (raise 3 t28))) (by decide) rfl
                  · exact finish 39 ⟨4,0,0,0,0,0,0,600⟩ hu
                        (mul (mul (raise 37 v1) (raise 61 t23)) (mul (raise 15 t24) (mul (raise 18 t25) (raise 55 t28)))) (by decide) rfl
                  · exact finish 3 ⟨0,0,0,0,0,2,0,51⟩ hu
                        (mul (mul (raise 7 v1) (raise 5 v13)) (mul (raise 3 v18) (mul t24 (raise 13 t28)))) (by decide) rfl
                  · exact finish 4 ⟨9,0,0,0,0,5,0,70⟩ hu
                        (mul (mul (raise 7 v1) (raise 6 t23)) (mul (raise 3 t25) (raise 5 t28))) (by decide) rfl
                  · exact finish 98 ⟨108,0,0,0,0,0,0,1726⟩ hu
                        (mul (mul (raise 140 t23) (raise 2 t24)) (mul (raise 83 t25) (mul (raise 105 t27) (raise 127 t28)))) (by decide) rfl
                  · exact finish 1 ⟨0,0,1,1,0,0,0,16⟩ hu
                        (mul t25 (mul t27 (raise 4 t28))) (by decide) rfl
                · exact finish 39 ⟨4,0,0,0,0,0,0,710⟩ hu
                      (mul (mul (raise 92 v1) (raise 61 t23)) (mul (raise 15 t24) (mul (raise 18 t25) (raise 55 t27)))) (by decide) rfl
                · exact finish 9 ⟨0,0,0,0,0,1,0,155⟩ hu
                      (mul (mul (raise 9 v1) (raise 3 v19)) (mul (raise 16 t23) (mul (raise 6 t25) (raise 15 t27)))) (by decide) rfl
                · exact finish 37 ⟨32,0,0,0,0,0,0,730⟩ hu
                      (mul (mul (raise 21 v1) (raise 48 t23)) (mul (raise 10 t24) (mul (raise 34 t25) (raise 55 t27)))) (by decide) rfl
          · exact finish 69 ⟨0,0,0,0,0,56,0,1582⟩ hu
                (mul (mul (raise 39 v13) (raise 51 v19)) (mul (raise 93 t21) (mul (raise 8 t23) (raise 57 t24)))) (by decide) rfl
    · rcases c16 with t22|t22|t22
      · rcases c0 with t23|t23
        · exact finish 75 ⟨0,0,0,0,0,153,0,1565⟩ hu
              (mul (mul (raise 18 v17) (raise 87 t20)) (mul (raise 135 t21) (mul (raise 44 t22) (raise 66 t23)))) (by decide) rfl
        · exact finish 45 ⟨0,0,0,0,0,105,0,1027⟩ hu
              (mul (mul (raise 24 v17) (raise 39 t20)) (mul (raise 81 t21) (mul (raise 22 t22) (raise 66 t23)))) (by decide) rfl
      · rcases c0 with t23|t23
        · exact finish 45 ⟨0,0,0,0,0,83,0,807⟩ hu
              (mul (mul (raise 2 v17) (raise 17 t20)) (mul (raise 81 t21) (mul (raise 44 t22) (raise 66 t23)))) (by decide) rfl
        · exact finish 15 ⟨0,0,0,0,0,35,0,324⟩ hu
              (mul (mul (raise 8 v17) (raise 2 t20)) (mul (raise 27 t21) (mul (raise 11 t22) (raise 33 t23)))) (by decide) rfl
      · rcases c17 with t23|t23
        · rcases c0 with t24|t24
          · rcases c19 with t25|t25|t25
            · exact finish 45 ⟨0,0,0,0,0,66,0,814⟩ hu
                  (mul (mul (raise 81 t21) (raise 26 t22)) (mul (raise 21 t23) (mul (raise 72 t24) (raise 16 t25)))) (by decide) rfl
            · rcases c2 with t26|t26|t26|t26|t26|t26
              · exact finish 21 ⟨0,0,0,0,0,29,0,424⟩ hu
                    (mul (mul (raise 38 t21) (raise 11 t23)) (mul (raise 31 t24) (mul (raise 19 t25) t26))) (by decide) rfl
              · exact finish 9 ⟨0,0,0,0,0,12,0,178⟩ hu
                    (mul (mul (raise 15 t21) (raise 5 t23)) (mul (raise 14 t24) (mul (raise 8 t25) (raise 2 t26)))) (by decide) rfl
              · exact finish 9 ⟨0,0,0,0,0,12,0,180⟩ hu
                    (mul (mul (raise 16 t21) (raise 5 t23)) (mul (raise 13 t24) (mul (raise 8 t25) t26))) (by decide) rfl
              · exact finish 26 ⟨0,0,0,0,0,37,0,526⟩ hu
                    (mul (mul (raise 47 t21) (raise 14 t23)) (mul (raise 41 t24) (mul (raise 23 t25) t26))) (by decide) rfl
              · exact finish 19 ⟨0,0,0,0,0,28,0,382⟩ hu
                    (mul (mul (raise 33 t21) (raise 11 t23)) (mul (raise 34 t24) (mul (raise 16 t25) (raise 2 t26)))) (by decide) rfl
              · exact finish 14 ⟨0,0,0,0,0,20,0,282⟩ hu
                    (mul (mul (raise 25 t21) (raise 8 t23)) (mul (raise 23 t24) (mul (raise 12 t25) t26))) (by decide) rfl
            · exact finish 15 ⟨0,0,0,0,0,18,0,266⟩ hu
                  (mul (mul (raise 27 t21) (raise 6 t22)) (mul (raise 15 t23) (mul (raise 24 t24) (raise 4 t25)))) (by decide) rfl
          · exact finish 15 ⟨0,0,0,0,0,42,0,354⟩ hu
                (mul (mul (raise 8 v17) (raise 27 t21)) (mul (raise 2 t22) (mul (raise 11 t23) (raise 60 t24)))) (by decide) rfl
        · rcases c20 with t24|t24
          · rcases c3 with t25|t25|t25|t25
            · exact finish 57 ⟨0,0,0,0,0,0,0,1206⟩ hu
                  (mul (mul (raise 28 v13) (mul (raise 8 v17) (raise 111 t21))) (mul (raise 87 t23) (mul (raise 9 t24) (raise 42 t25)))) (by decide) rfl
            · exact finish 24 ⟨0,0,0,0,0,0,0,552⟩ hu
                  (mul (mul (raise 14 v13) (mul (raise 10 v17) (raise 39 t21))) (mul (raise 30 t23) (mul (raise 6 t24) (raise 21 t25)))) (by decide) rfl
            · exact finish 57 ⟨0,0,0,0,0,0,0,1206⟩ hu
                  (mul (mul (raise 14 v13) (mul (raise 22 v17) (raise 111 t21))) (mul (raise 87 t23) (mul (raise 9 t24) (raise 42 t25)))) (by decide) rfl
            · exact finish 24 ⟨0,0,0,0,0,0,0,552⟩ hu
                  (mul (mul (raise 7 v13) (mul (raise 17 v17) (raise 39 t21))) (mul (raise 30 t23) (mul (raise 6 t24) (raise 21 t25)))) (by decide) rfl
          · exact finish 15 ⟨0,0,0,0,0,13,0,401⟩ hu
                (mul (mul (raise 13 v13) (raise 8 v17)) (mul (raise 27 t21) (mul (raise 4 t23) (raise 9 t24)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma at_cc_33 {a b X R I L : ℕ}
    (core : AtCC.Core a b X R I L) (bk : AtCC.B3 b R I L)
    (st : AtCC.Stage 3 a X I L) :
    X^7*R^7 ≤ 2^40*a^9*b^2*I^2*L^5 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,I,L,1,2⟩ t := core.pos
  have hf := at_cc_33_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf core.v0 core.v1 bk.v13 bk.v15 st.v0 st.v1 st.v2 core.c0 core.c2 core.c3 bk.c15 bk.c16 bk.c17 bk.c19 bk.c20 st.c0 st.c1 st.c2
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 5500000 in
private lemma at_cc_34_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v2 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩)
    (v11 : cmp u ⟨0,0,0,0,0,0,0,2⟩ ⟨0,0,0,0,0,1,0,0⟩)
    (v13 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v15 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,5,0,0,0,1,0,8⟩)
    (v16 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,6,0,0,0,1,0,6⟩)
    (v17 : cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v18 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,5,0,0,0,0,0⟩)
    (v19 : cmp u ⟨0,0,5,0,1,0,0,0⟩ ⟨18,0,0,0,0,2,0,9⟩)
    (c0 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    (c1 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,3⟩)
    (c2 : cmp u ⟨1,2,2,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨3,0,0,0,0,1,0,4⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨1,1,0,0,0,1,0,4⟩ ∨
      cmp u ⟨1,2,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨3,0,0,0,0,1,0,4⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨1,1,0,0,0,1,0,4⟩)
    (c15 : cmp u ⟨0,1,0,3,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,4⟩)
    (c16 : cmp u ⟨0,6,0,6,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,14⟩ ∨
      cmp u ⟨0,1,0,6,0,0,0,0⟩ ⟨0,0,0,0,2,1,0,14⟩ ∨
      cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,7,0,0,0,3,0,14⟩)
    (c17 : cmp u ⟨0,4,0,3,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,7⟩ ∨
      cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,3,0,0,0,2,0,7⟩)
    (c19 : cmp u ⟨0,5,0,6,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,10⟩ ∨
      cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,3,0,0,1,2,0,10⟩ ∨
      cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,6,0,0,0,3,0,10⟩)
    (c20 : cmp u ⟨0,7,0,6,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,10⟩ ∨
      cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,2,0,0,1,3,0,10⟩)
    (c22 : cmp u ⟨1,0,4,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨7,0,0,0,0,1,0,3⟩)
    (c23 : cmp u ⟨2,0,4,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,0,4,0,1,0,0,0⟩ ⟨16,0,0,0,0,2,0,8⟩)
    (c24 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨8,0,0,0,0,1,0,7⟩ ∨
      cmp u ⟨0,0,9,0,0,0,0,0⟩ ⟨8,0,0,0,1,1,0,7⟩)
    : cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases c15 with t20|t20
  · rcases c22 with t21|t21
    · rcases c0 with t22|t22
      · exact finish 15 ⟨0,0,0,0,0,53,0,355⟩ hu
            (mul (mul (raise 6 v15) (raise 8 v19)) (mul (raise 29 t20) (mul (raise 9 t21) (raise 29 t22)))) (by decide) rfl
      · exact finish 154 ⟨0,0,0,0,0,519,0,3751⟩ hu
            (mul (mul (raise 79 v15) (raise 86 v19)) (mul (raise 232 t20) (mul (raise 162 t21) (raise 145 t22)))) (by decide) rfl
    · rcases c0 with t22|t22
      · exact finish 21 ⟨0,0,0,0,0,66,0,533⟩ hu
            (mul (mul (raise 12 v15) (raise 5 v17)) (mul (raise 37 t20) (mul (raise 27 t21) (raise 19 t22)))) (by decide) rfl
      · exact finish 28 ⟨0,0,0,0,0,88,0,736⟩ hu
            (mul (mul (raise 16 v15) (raise 13 v17)) (mul (raise 43 t20) (mul (raise 36 t21) (raise 19 t22)))) (by decide) rfl
  · rcases c22 with t21|t21
    · rcases c19 with t22|t22|t22
      · rcases c24 with t23|t23
        · rcases c16 with t24|t24|t24
          · exact finish 96 ⟨0,0,0,0,0,229,0,1607⟩ hu
                (mul (mul (raise 122 t20) (raise 168 t21)) (mul (raise 10 t22) (mul (raise 129 t23) (raise 41 t24)))) (by decide) rfl
          · rcases c1 with t25|t25|t25|t25
            · exact finish 135 ⟨0,0,0,0,0,307,0,2033⟩ hu
                  (mul (mul (raise 95 t20) (raise 213 t21)) (mul (raise 163 t23) (mul (raise 110 t24) (raise 31 t25)))) (by decide) rfl
            · exact finish 183 ⟨0,0,0,0,0,401,0,2585⟩ hu
                  (mul (mul (raise 115 t20) (raise 297 t21)) (mul (raise 243 t23) (mul (raise 156 t24) (raise 31 t25)))) (by decide) rfl
            · exact finish 13 ⟨0,0,0,0,0,50,0,289⟩ hu
                  (mul (mul (raise 8 t20) (raise 15 t21)) (mul t23 (mul (raise 6 t24) (raise 31 t25)))) (by decide) rfl
            · exact finish 61 ⟨0,0,0,0,0,144,0,841⟩ hu
                  (mul (mul (raise 28 t20) (raise 99 t21)) (mul (raise 81 t23) (mul (raise 52 t24) (raise 31 t25)))) (by decide) rfl
          · exact finish 96 ⟨0,0,0,0,0,188,0,1525⟩ hu
                (mul (mul (raise 40 t20) (raise 168 t21)) (mul (raise 51 t22) (mul (raise 129 t23) (raise 41 t24)))) (by decide) rfl
        · rcases c16 with t24|t24|t24
          · rcases c23 with t25|t25
            · exact finish 210 ⟨0,0,0,0,0,543,0,4184⟩ hu
                  (mul (mul (raise 75 v19) (raise 270 t20)) (mul (raise 87 t23) (mul (raise 110 t24) (raise 78 t25)))) (by decide) rfl
            · rcases c1 with t26|t26|t26|t26
              · exact finish 420 ⟨0,0,0,0,0,1119,0,8806⟩ hu
                    (mul (mul (raise 540 t20) (raise 267 t23)) (mul (raise 220 t24) (mul (raise 87 t25) (raise 63 t26)))) (by decide) rfl
              · exact finish 24 ⟨0,0,0,0,0,63,0,496⟩ hu
                    (mul (mul (raise 30 t20) (raise 15 t23)) (mul (raise 13 t24) (mul (raise 6 t25) (raise 3 t26)))) (by decide) rfl
              · exact finish 84 ⟨0,0,0,0,0,258,0,1820⟩ hu
                    (mul (mul (raise 99 t20) (raise 57 t23)) (mul (raise 38 t24) (mul (raise 3 t25) (raise 63 t26)))) (by decide) rfl
              · exact finish 24 ⟨0,0,0,0,0,66,0,490⟩ hu
                    (mul (mul (raise 27 t20) (raise 15 t23)) (mul (raise 13 t24) (mul (raise 6 t25) (raise 9 t26)))) (by decide) rfl
          · rcases c23 with t25|t25
            · exact finish 636 ⟨0,0,0,0,0,0,0,0⟩ hu
                  (mul (mul (raise 957 v11) (mul (raise 205 v15) (raise 2068 v18))) (mul (mul (raise 640 v19) (raise 197 t20)) (mul (raise 541 t24) (raise 2898 t25)))) (by decide) rfl
            · rcases c1 with t26|t26|t26|t26
              · exact finish 540 ⟨0,0,0,0,0,1401,0,10354⟩ hu
                    (mul (mul (raise 380 t20) (raise 293 t23)) (mul (raise 440 t24) (mul (raise 93 t25) (raise 257 t26)))) (by decide) rfl
              · exact finish 600 ⟨0,0,0,0,0,1471,0,10762⟩ hu
                    (mul (mul (raise 308 t20) (raise 297 t23)) (mul (raise 546 t24) (mul (raise 189 t25) (raise 257 t26)))) (by decide) rfl
              · exact finish 31 ⟨0,0,0,0,0,121,0,700⟩ hu
                    (mul (mul (raise 19 t20) (raise 33 t21)) (mul t23 (mul (raise 14 t24) (raise 76 t26)))) (by decide) rfl
              · exact finish 200 ⟨0,0,0,0,0,576,0,3416⟩ hu
                    (mul (mul (raise 17 t20) (raise 99 t23)) (mul (raise 182 t24) (mul (raise 63 t25) (raise 257 t26)))) (by decide) rfl
          · rcases c23 with t25|t25
            · exact finish 360 ⟨0,0,0,0,0,708,0,6914⟩ hu
                  (mul (mul (raise 75 v19) (raise 185 t22)) (mul (raise 237 t23) (mul (raise 235 t24) (raise 3 t25)))) (by decide) rfl
            · exact finish 72 ⟨0,0,0,0,0,141,0,1384⟩ hu
                  (mul (mul (raise 12 v19) (raise 37 t22)) (mul (raise 48 t23) (mul (raise 47 t24) (raise 3 t25)))) (by decide) rfl
      · rcases c20 with t23|t23
        · rcases c24 with t24|t24
          · rcases c17 with t25|t25
            · exact finish 288 ⟨0,0,0,0,0,463,0,4859⟩ hu
                  (mul (mul (raise 504 t21) (raise 295 t22)) (mul (raise 19 t23) (mul (raise 387 t24) (raise 44 t25)))) (by decide) rfl
            · exact finish 96 ⟨0,0,0,0,0,125,0,1561⟩ hu
                  (mul (mul (raise 168 t21) (raise 69 t22)) (mul (raise 21 t23) (mul (raise 129 t24) (raise 44 t25)))) (by decide) rfl
          · rcases c17 with t25|t25
            · rcases c23 with t26|t26
              · exact finish 66 ⟨0,0,0,0,0,119,0,1322⟩ hu
                    (mul (mul (raise 25 v19) (raise 68 t22)) (mul (raise 25 t24) (mul (raise 18 t25) (raise 28 t26)))) (by decide) rfl
              · rcases c2 with t27|t27|t27|t27|t27|t27
                · exact finish 333 ⟨0,0,0,0,0,548,0,6754⟩ hu
                      (mul (mul (raise 364 t22) (raise 189 t24)) (mul (raise 49 t25) (mul (raise 100 t26) (raise 115 t27)))) (by decide) rfl
                · exact finish 297 ⟨0,0,0,0,0,467,0,6086⟩ hu
                      (mul (mul (raise 306 t22) (raise 181 t24)) (mul (raise 81 t25) (mul (raise 55 t26) (raise 115 t27)))) (by decide) rfl
                · exact finish 147 ⟨0,0,0,0,0,187,0,2766⟩ hu
                      (mul (mul (raise 141 t22) (raise 71 t24)) (mul (raise 61 t25) (mul (raise 40 t26) (raise 115 t27)))) (by decide) rfl
                · exact finish 43 ⟨0,0,0,0,0,78,0,914⟩ hu
                      (mul (mul (raise 44 t22) (raise 29 t24)) (mul (raise 9 t25) (mul (raise 10 t26) (raise 5 t27)))) (by decide) rfl
                · exact finish 953 ⟨0,0,0,0,0,1713,0,20354⟩ hu
                      (mul (mul (raise 954 t22) (raise 659 t24)) (mul (raise 239 t25) (mul (raise 185 t26) (raise 115 t27)))) (by decide) rfl
                · exact finish 803 ⟨0,0,0,0,0,1433,0,17034⟩ hu
                      (mul (mul (raise 789 t22) (raise 549 t24)) (mul (raise 219 t25) (mul (raise 170 t26) (raise 115 t27)))) (by decide) rfl
            · exact finish 78 ⟨0,0,0,0,0,65,0,1462⟩ hu
                  (mul (mul (raise 12 v1) (raise 15 v19)) (mul (raise 30 t23) (mul (raise 51 t24) (raise 122 t25)))) (by decide) rfl
        · exact finish 231 ⟨0,0,0,0,0,404,0,5926⟩ hu
              (mul (mul (raise 157 v13) (raise 129 v19)) (mul (raise 243 t21) (mul (raise 80 t22) (raise 111 t23)))) (by decide) rfl
      · rcases c20 with t23|t23
        · rcases c24 with t24|t24
          · exact finish 390 ⟨0,0,0,0,0,567,0,7954⟩ hu
                (mul (mul (raise 138 v19) (raise 510 t21)) (mul (raise 305 t22) (mul (raise 150 t23) (raise 192 t24)))) (by decide) rfl
          · exact finish 78 ⟨0,0,0,0,0,123,0,1706⟩ hu
                (mul (mul (raise 18 v19) (raise 6 t21)) (mul (raise 61 t22) (mul (raise 30 t23) (raise 48 t24)))) (by decide) rfl
        · exact finish 231 ⟨0,0,0,0,0,444,0,6326⟩ hu
              (mul (mul (raise 237 v13) (raise 129 v19)) (mul (raise 243 t21) (mul (raise 40 t22) (raise 111 t23)))) (by decide) rfl
    · rcases c19 with t22|t22|t22
      · rcases c16 with t23|t23|t23
        · rcases c0 with t24|t24
          · exact finish 42 ⟨0,0,0,0,0,108,0,934⟩ hu
                (mul (mul (raise 9 v17) (raise 48 t20)) (mul (raise 54 t21) (mul (raise 25 t23) (raise 42 t24)))) (by decide) rfl
          · exact finish 84 ⟨0,0,0,0,0,216,0,2008⟩ hu
                (mul (mul (raise 39 v17) (raise 96 t20)) (mul (raise 108 t21) (mul (raise 43 t23) (raise 42 t24)))) (by decide) rfl
        · rcases c0 with t24|t24
          · rcases c1 with t25|t25|t25|t25
            · exact finish 3 ⟨0,2,0,0,0,12,0,54⟩ hu
                  (mul (mul v0 (raise 3 v2)) (mul (raise 3 t23) (raise 7 t25))) (by decide) rfl
            · exact finish 21 ⟨0,0,0,0,0,52,0,380⟩ hu
                  (mul (mul (raise 6 v2) (raise 5 v15)) (mul (raise 27 t21) (mul (raise 21 t23) (raise 13 t25)))) (by decide) rfl
            · rcases c2 with t26|t26|t26|t26|t26|t26
              · exact finish 9 ⟨0,0,0,0,0,26,0,168⟩ hu
                    (mul (mul (raise 12 t20) (raise 5 t21)) (mul (raise 2 t23) (mul (raise 15 t25) (raise 14 t26)))) (by decide) rfl
              · exact finish 24 ⟨0,0,0,0,0,13,0,270⟩ hu
                    (mul (mul (raise 13 v15) (raise 6 v17)) (mul t20 (mul (raise 21 t23) (raise 72 t26)))) (by decide) rfl
              · exact finish 10 ⟨0,0,0,0,0,13,0,150⟩ hu
                    (mul (mul v2 (raise 3 v15)) (mul (raise 11 t21) (mul (raise 10 t23) (raise 13 t26)))) (by decide) rfl
              · exact finish 4 ⟨0,0,0,0,0,8,0,61⟩ hu
                    (mul (mul (raise 2 v0) (raise 2 v15)) (mul (raise 3 v16) (mul (raise 7 t21) (raise 11 t26)))) (by decide) rfl
              · exact finish 8 ⟨0,14,0,0,0,14,0,206⟩ hu
                    (mul (mul (raise 3 v0) (raise 14 v17)) (mul t23 (raise 25 t26))) (by decide) rfl
              · exact finish 8 ⟨25,0,0,0,0,14,0,190⟩ hu
                    (mul (mul (raise 10 v17) (raise 4 t21)) (mul (raise 3 t23) (raise 19 t26))) (by decide) rfl
            · exact finish 13 ⟨5,0,0,0,0,37,0,247⟩ hu
                  (mul (mul (raise 2 v17) (raise 16 t21)) (mul (raise 12 t23) (raise 19 t25))) (by decide) rfl
          · exact finish 28 ⟨21,0,0,0,0,87,0,665⟩ hu
                (mul (mul (raise 16 v17) (raise 33 t21)) (mul (raise 20 t23) (raise 76 t24))) (by decide) rfl
        · rcases c2 with t24|t24|t24|t24|t24|t24
          · exact finish 144 ⟨0,0,0,0,0,249,0,3118⟩ hu
                (mul (mul (raise 63 v17) (raise 186 t21)) (mul (raise 73 t22) (mul (raise 95 t23) (raise 6 t24)))) (by decide) rfl
          · exact finish 72 ⟨0,0,0,0,0,123,0,1558⟩ hu
                (mul (mul (raise 33 v17) (raise 90 t21)) (mul (raise 37 t22) (mul (raise 47 t23) (raise 6 t24)))) (by decide) rfl
          · exact finish 54 ⟨0,0,0,0,0,93,0,1171⟩ hu
                (mul (mul (raise 24 v17) (raise 69 t21)) (mul (raise 28 t22) (mul (raise 35 t23) (raise 3 t24)))) (by decide) rfl
          · exact finish 228 ⟨0,0,0,0,0,399,0,4978⟩ hu
                (mul (mul (raise 105 v17) (raise 294 t21)) (mul (raise 115 t22) (mul (raise 149 t23) (raise 6 t24)))) (by decide) rfl
          · exact finish 156 ⟨0,0,0,0,0,273,0,3418⟩ hu
                (mul (mul (raise 75 v17) (raise 198 t21)) (mul (raise 79 t22) (mul (raise 101 t23) (raise 6 t24)))) (by decide) rfl
          · exact finish 96 ⟨0,0,0,0,0,168,0,2101⟩ hu
                (mul (mul (raise 45 v17) (raise 123 t21)) (mul (raise 49 t22) (mul (raise 62 t23) (raise 3 t24)))) (by decide) rfl
      · rcases c20 with t23|t23
        · rcases c17 with t24|t24
          · rcases c2 with t25|t25|t25|t25|t25|t25
            · exact finish 174 ⟨0,0,0,0,0,269,0,4027⟩ hu
                  (mul (mul (raise 57 v17) (raise 229 t21)) (mul (raise 186 t22) (mul (raise 34 t24) (raise 37 t25)))) (by decide) rfl
            · exact finish 66 ⟨0,0,0,0,0,88,0,1479⟩ hu
                  (mul (mul (raise 28 v17) (raise 69 t21)) (mul (raise 68 t22) (mul (raise 18 t24) (raise 37 t25)))) (by decide) rfl
            · exact finish 78 ⟨0,0,0,0,0,104,0,1721⟩ hu
                  (mul (mul (raise 23 v17) (raise 95 t21)) (mul (raise 77 t22) (mul (raise 28 t24) (raise 37 t25)))) (by decide) rfl
            · exact finish 272 ⟨0,0,0,0,0,449,0,6509⟩ hu
                  (mul (mul (raise 121 v17) (raise 355 t21)) (mul (raise 278 t22) (mul (raise 54 t24) (raise 37 t25)))) (by decide) rfl
            · exact finish 164 ⟨0,0,0,0,0,268,0,3961⟩ hu
                  (mul (mul (raise 92 v17) (raise 195 t21)) (mul (raise 160 t22) (mul (raise 38 t24) (raise 37 t25)))) (by decide) rfl
            · exact finish 176 ⟨0,0,0,0,0,284,0,4203⟩ hu
                  (mul (mul (raise 87 v17) (raise 221 t21)) (mul (raise 169 t22) (mul (raise 48 t24) (raise 37 t25)))) (by decide) rfl
          · rcases c2 with t25|t25|t25|t25|t25|t25
            · exact finish 282 ⟨0,0,0,0,0,163,0,6005⟩ hu
                  (mul (mul (raise 129 v17) (raise 363 t21)) (mul (raise 108 t23) (mul (raise 442 t24) (raise 3 t25)))) (by decide) rfl
            · exact finish 78 ⟨0,0,0,0,0,44,0,1657⟩ hu
                  (mul (mul (raise 36 v17) (raise 99 t21)) (mul (raise 30 t23) (mul (raise 122 t24) (raise 3 t25)))) (by decide) rfl
            · exact finish 18 ⟨0,0,0,0,0,10,0,381⟩ hu
                  (mul (mul (raise 8 v17) (raise 23 t21)) (mul (raise 7 t23) (mul (raise 28 t24) t25))) (by decide) rfl
            · exact finish 408 ⟨0,0,0,0,0,239,0,8707⟩ hu
                  (mul (mul (raise 189 v17) (raise 525 t21)) (mul (raise 156 t23) (mul (raise 638 t24) (raise 3 t25)))) (by decide) rfl
            · exact finish 68 ⟨0,0,0,0,0,40,0,1453⟩ hu
                  (mul (mul (raise 32 v17) (raise 87 t21)) (mul (raise 26 t23) (mul (raise 106 t24) t25))) (by decide) rfl
            · exact finish 180 ⟨0,0,0,0,0,106,0,3845⟩ hu
                  (mul (mul (raise 84 v17) (raise 231 t21)) (mul (raise 69 t23) (mul (raise 280 t24) (raise 3 t25)))) (by decide) rfl
        · exact finish 84 ⟨0,0,0,0,0,145,0,2366⟩ hu
              (mul (mul (raise 62 v13) (raise 39 v17)) (mul (raise 108 t21) (mul (raise 34 t22) (raise 33 t23)))) (by decide) rfl
      · rcases c20 with t23|t23
        · rcases c2 with t24|t24|t24|t24|t24|t24
          · exact finish 282 ⟨0,0,0,0,0,384,0,6889⟩ hu
                (mul (mul (raise 129 v17) (raise 363 t21)) (mul (raise 221 t22) (mul (raise 108 t23) (raise 3 t24)))) (by decide) rfl
          · exact finish 78 ⟨0,0,0,0,0,105,0,1901⟩ hu
                (mul (mul (raise 36 v17) (raise 99 t21)) (mul (raise 61 t22) (mul (raise 30 t23) (raise 3 t24)))) (by decide) rfl
          · exact finish 18 ⟨0,0,0,0,0,24,0,437⟩ hu
                (mul (mul (raise 8 v17) (raise 23 t21)) (mul (raise 14 t22) (mul (raise 7 t23) t24))) (by decide) rfl
          · exact finish 408 ⟨0,0,0,0,0,558,0,9983⟩ hu
                (mul (mul (raise 189 v17) (raise 525 t21)) (mul (raise 319 t22) (mul (raise 156 t23) (raise 3 t24)))) (by decide) rfl
          · exact finish 68 ⟨0,0,0,0,0,93,0,1665⟩ hu
                (mul (mul (raise 32 v17) (raise 87 t21)) (mul (raise 53 t22) (mul (raise 26 t23) t24))) (by decide) rfl
          · exact finish 180 ⟨0,0,0,0,0,246,0,4405⟩ hu
                (mul (mul (raise 84 v17) (raise 231 t21)) (mul (raise 140 t22) (mul (raise 69 t23) (raise 3 t24)))) (by decide) rfl
        · exact finish 84 ⟨0,0,0,0,0,162,0,2536⟩ hu
              (mul (mul (raise 96 v13) (raise 39 v17)) (mul (raise 108 t21) (mul (raise 17 t22) (raise 33 t23)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma at_cc_34 {a b X R I L : ℕ}
    (core : AtCC.Core a b X R I L) (bk : AtCC.B3 b R I L)
    (st : AtCC.Stage 4 a X I L) :
    X^7*R^7 ≤ 2^40*a^9*b^2*I^2*L^5 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,I,L,1,2⟩ t := core.pos
  have hf := at_cc_34_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf core.v0 core.v1 core.v2 core.v11 bk.v13 bk.v15 bk.v16 st.v0 st.v1 st.v2 core.c0 core.c1 core.c2 bk.c15 bk.c16 bk.c17 bk.c19 bk.c20 st.c0 st.c1 st.c2
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

end PairBudget

namespace PairBudget

variable {u : Exp}

set_option maxHeartbeats 5500000 in
private lemma at_cc_35_coeff (hu : ∀ r, 0 < val u r)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v13 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v15 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,5,0,0,0,1,0,8⟩)
    (v17 : cmp u ⟨0,0,5,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v19 : cmp u ⟨0,0,6,0,1,0,0,0⟩ ⟨22,0,0,0,0,2,0,9⟩)
    (c0 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    (c1 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,3⟩)
    (c15 : cmp u ⟨0,1,0,3,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,4⟩)
    (c16 : cmp u ⟨0,6,0,6,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,14⟩ ∨
      cmp u ⟨0,1,0,6,0,0,0,0⟩ ⟨0,0,0,0,2,1,0,14⟩ ∨
      cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,7,0,0,0,3,0,14⟩)
    (c17 : cmp u ⟨0,4,0,3,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,7⟩ ∨
      cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,3,0,0,0,2,0,7⟩)
    (c19 : cmp u ⟨0,5,0,6,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,10⟩ ∨
      cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,3,0,0,1,2,0,10⟩ ∨
      cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,6,0,0,0,3,0,10⟩)
    (c20 : cmp u ⟨0,7,0,6,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,10⟩ ∨
      cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,2,0,0,1,3,0,10⟩)
    (c22 : cmp u ⟨1,0,5,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨0,0,5,0,0,0,0,0⟩ ⟨9,0,0,0,0,1,0,3⟩)
    (c23 : cmp u ⟨2,0,5,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,0,5,0,1,0,0,0⟩ ⟨20,0,0,0,0,2,0,8⟩)
    (c24 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨10,0,0,0,0,1,0,7⟩ ∨
      cmp u ⟨0,0,11,0,0,0,0,0⟩ ⟨10,0,0,0,1,1,0,7⟩)
    : cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases c15 with t20|t20
  · rcases c22 with t21|t21
    · rcases c24 with t22|t22
      · exact finish 54 ⟨0,0,0,0,0,179,0,1228⟩ hu
            (mul (mul (raise 39 v15) (raise 13 v19)) (mul (raise 87 t20) (mul (raise 60 t21) (raise 26 t22)))) (by decide) rfl
      · rcases c1 with t23|t23|t23|t23
        · exact finish 126 ⟨0,0,0,0,0,430,0,3037⟩ hu
              (mul (mul (raise 91 v15) (raise 20 v19)) (mul (raise 203 t20) (mul (raise 69 t22) t23))) (by decide) rfl
        · exact finish 318 ⟨0,0,0,0,0,1085,0,7666⟩ hu
              (mul (mul (raise 229 v15) (raise 51 v19)) (mul (raise 513 t20) (mul (raise 174 t22) (raise 2 t23)))) (by decide) rfl
        · exact finish 262 ⟨0,0,0,0,0,895,0,6316⟩ hu
              (mul (mul (raise 189 v15) (raise 41 v19)) (mul (raise 421 t20) (mul (raise 144 t22) (raise 4 t23)))) (by decide) rfl
        · exact finish 394 ⟨0,0,0,0,0,1345,0,9500⟩ hu
              (mul (mul (raise 283 v15) (raise 63 v19)) (mul (raise 635 t20) (mul (raise 216 t22) (raise 4 t23)))) (by decide) rfl
    · rcases c0 with t22|t22
      · exact finish 3 ⟨0,0,0,0,0,10,0,79⟩ hu
            (mul (mul (raise 2 v15) v17) (mul (raise 5 t20) (mul (raise 3 t21) t22))) (by decide) rfl
      · exact finish 10 ⟨0,0,0,0,0,33,0,265⟩ hu
            (mul (mul (raise 7 v15) (raise 4 v17)) (mul (raise 16 t20) (mul (raise 10 t21) t22))) (by decide) rfl
  · rcases c19 with t21|t21|t21
    · rcases c22 with t22|t22
      · rcases c24 with t23|t23
        · rcases c16 with t24|t24|t24
          · exact finish 75 ⟨0,0,0,0,0,204,0,1499⟩ hu
                (mul (mul (raise 93 t20) (raise 24 t21)) (mul (raise 105 t22) (mul (raise 78 t23) (raise 17 t24)))) (by decide) rfl
          · exact finish 75 ⟨0,0,0,0,0,187,0,1329⟩ hu
                (mul (mul (raise 59 t20) (raise 7 t21)) (mul (raise 105 t22) (mul (raise 78 t23) (raise 51 t24)))) (by decide) rfl
          · exact finish 75 ⟨0,0,0,0,0,187,0,1465⟩ hu
                (mul (mul (raise 59 t20) (raise 41 t21)) (mul (raise 105 t22) (mul (raise 78 t23) (raise 17 t24)))) (by decide) rfl
        · rcases c16 with t24|t24|t24
          · exact finish 21 ⟨3,0,0,0,0,69,0,467⟩ hu
                (mul (mul (raise 48 v1) (raise 27 t20)) (mul (raise 9 t23) (raise 11 t24))) (by decide) rfl
          · rcases c23 with t25|t25
            · exact finish 324 ⟨0,0,0,0,0,835,0,6363⟩ hu
                  (mul (mul (raise 90 v19) (raise 228 t20)) (mul (raise 113 t23) (mul (raise 264 t24) (raise 97 t25)))) (by decide) rfl
            · rcases c1 with t26|t26|t26|t26
              · exact finish 81 ⟨113,0,0,0,0,252,0,1641⟩ hu
                    (mul (mul (raise 57 t20) (raise 30 t23)) (mul (raise 66 t24) (raise 79 t26))) (by decide) rfl
              · exact finish 6 ⟨0,0,0,0,0,22,0,106⟩ hu
                    (mul (mul (raise 27 v1) (raise 2 t20)) (mul (raise 6 t24) (raise 5 t26))) (by decide) rfl
              · exact finish 115 ⟨59,0,0,0,0,349,0,2441⟩ hu
                    (mul (mul (raise 78 t20) (raise 66 t23)) (mul (raise 82 t24) (raise 79 t26))) (by decide) rfl
              · exact finish 26 ⟨0,0,0,0,0,93,0,465⟩ hu
                    (mul (mul (raise 49 v1) (raise 3 v19)) (mul (raise 7 t23) (mul (raise 24 t24) (raise 38 t26)))) (by decide) rfl
          · exact finish 72 ⟨36,0,0,0,0,186,0,1480⟩ hu
                (mul (mul (raise 141 v1) (raise 37 t21)) (mul (raise 33 t23) (raise 47 t24))) (by decide) rfl
      · rcases c16 with t23|t23|t23
        · exact finish 15 ⟨0,0,0,0,0,41,0,375⟩ hu
              (mul (mul (raise 6 v17) (raise 19 t20)) (mul (raise 2 t21) (mul (raise 15 t22) (raise 6 t23)))) (by decide) rfl
        · rcases c1 with t24|t24|t24|t24
          · exact finish 189 ⟨0,0,0,0,0,485,0,4245⟩ hu
                (mul (mul (raise 70 v17) (raise 133 t20)) (mul (raise 173 t22) (mul (raise 154 t23) (raise 36 t24)))) (by decide) rfl
          · exact finish 21 ⟨0,0,0,0,0,53,0,461⟩ hu
                (mul (mul (raise 6 v17) (raise 13 t20)) (mul (raise 21 t22) (mul (raise 18 t23) (raise 4 t24)))) (by decide) rfl
          · exact finish 63 ⟨0,0,0,0,0,179,0,1455⟩ hu
                (mul (mul (raise 34 v17) (raise 43 t20)) (mul (raise 47 t22) (mul (raise 46 t23) (raise 36 t24)))) (by decide) rfl
          · exact finish 7 ⟨0,0,0,0,0,19,0,151⟩ hu
                (mul (mul (raise 2 v17) (raise 3 t20)) (mul (raise 7 t22) (mul (raise 6 t23) (raise 4 t24)))) (by decide) rfl
        · exact finish 15 ⟨0,0,0,0,0,35,0,363⟩ hu
              (mul (mul (raise 6 v17) (raise 7 t20)) (mul (raise 8 t21) (mul (raise 15 t22) (raise 6 t23)))) (by decide) rfl
    · rcases c20 with t22|t22
      · rcases c22 with t23|t23
        · rcases c17 with t24|t24
          · exact finish 261 ⟨0,0,0,0,0,535,0,6011⟩ hu
                (mul (mul (raise 117 v19) (raise 268 t21)) (mul (raise 10 t22) (mul (raise 225 t23) (raise 53 t24)))) (by decide) rfl
          · exact finish 87 ⟨0,0,0,0,0,143,0,1933⟩ hu
                (mul (mul (raise 39 v19) (raise 54 t21)) (mul (raise 21 t22) (mul (raise 75 t23) (raise 53 t24)))) (by decide) rfl
        · rcases c17 with t24|t24
          · exact finish 45 ⟨0,0,0,0,0,88,0,1130⟩ hu
                (mul (mul (raise 18 v17) (raise 46 t21)) (mul (raise 4 t22) (mul (raise 45 t23) (raise 5 t24)))) (by decide) rfl
          · exact finish 15 ⟨0,0,0,0,0,26,0,370⟩ hu
                (mul (mul (raise 6 v17) (raise 12 t21)) (mul (raise 3 t22) (mul (raise 15 t23) (raise 5 t24)))) (by decide) rfl
      · exact finish 6 ⟨0,0,0,0,0,17,0,163⟩ hu
            (mul (mul (raise 27 v1) (raise 4 v13)) (mul (raise 3 v17) (mul (raise 2 t21) (raise 3 t22)))) (by decide) rfl
    · rcases c20 with t22|t22
      · rcases c22 with t23|t23
        · exact finish 78 ⟨0,0,0,0,0,207,0,1814⟩ hu
              (mul (mul (raise 366 v1) (raise 6 v17)) (mul (raise 61 t21) (mul (raise 30 t22) (raise 30 t23)))) (by decide) rfl
        · exact finish 78 ⟨0,0,0,0,0,177,0,1904⟩ hu
              (mul (mul (raise 216 v1) (raise 36 v17)) (mul (raise 61 t21) (mul (raise 30 t22) (raise 30 t23)))) (by decide) rfl
      · exact finish 6 ⟨0,0,0,0,0,18,0,173⟩ hu
            (mul (mul (raise 27 v1) (raise 6 v13)) (mul (raise 3 v17) (mul t21 (raise 3 t22)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma at_cc_35 {a b X R I L : ℕ}
    (core : AtCC.Core a b X R I L) (bk : AtCC.B3 b R I L)
    (st : AtCC.Stage 5 a X I L) :
    X^7*R^7 ≤ 2^40*a^9*b^2*I^2*L^5 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,I,L,1,2⟩ t := core.pos
  have hf := at_cc_35_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf core.v1 bk.v13 bk.v15 st.v0 st.v2 core.c0 core.c1 bk.c15 bk.c16 bk.c17 bk.c19 bk.c20 st.c0 st.c1 st.c2
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 5500000 in
private lemma at_cc_36_coeff (hu : ∀ r, 0 < val u r)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v13 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v15 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,5,0,0,0,1,0,8⟩)
    (v17 : cmp u ⟨0,0,6,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v19 : cmp u ⟨0,0,7,0,1,0,0,0⟩ ⟨26,0,0,0,0,2,0,9⟩)
    (c15 : cmp u ⟨0,1,0,3,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,4⟩)
    (c16 : cmp u ⟨0,6,0,6,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,14⟩ ∨
      cmp u ⟨0,1,0,6,0,0,0,0⟩ ⟨0,0,0,0,2,1,0,14⟩ ∨
      cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,7,0,0,0,3,0,14⟩)
    (c19 : cmp u ⟨0,5,0,6,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,10⟩ ∨
      cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,3,0,0,1,2,0,10⟩ ∨
      cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,6,0,0,0,3,0,10⟩)
    (c20 : cmp u ⟨0,7,0,6,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,10⟩ ∨
      cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,2,0,0,1,3,0,10⟩)
    (c22 : cmp u ⟨1,0,6,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨0,0,6,0,0,0,0,0⟩ ⟨11,0,0,0,0,1,0,3⟩)
    (c24 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨12,0,0,0,0,1,0,7⟩ ∨
      cmp u ⟨0,0,13,0,0,0,0,0⟩ ⟨12,0,0,0,1,1,0,7⟩)
    : cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases c15 with t20|t20
  · rcases c22 with t21|t21
    · exact finish 18 ⟨0,0,0,0,0,77,0,439⟩ hu
          (mul (mul (raise 84 v1) (raise 13 v15)) (mul v17 (mul (raise 29 t20) (raise 6 t21)))) (by decide) rfl
    · exact finish 18 ⟨0,0,0,0,0,71,0,463⟩ hu
          (mul (mul (raise 48 v1) (raise 13 v15)) (mul (raise 7 v17) (mul (raise 29 t20) (raise 6 t21)))) (by decide) rfl
  · rcases c19 with t21|t21|t21
    · rcases c22 with t22|t22
      · rcases c24 with t23|t23
        · rcases c16 with t24|t24|t24
          · exact finish 216 ⟨0,0,0,0,0,635,0,4805⟩ hu
                (mul (mul (raise 262 t20) (raise 110 t21)) (mul (raise 252 t22) (mul (raise 183 t23) (raise 11 t24)))) (by decide) rfl
          · exact finish 72 ⟨0,0,0,0,0,208,0,1565⟩ hu
                (mul (mul (raise 80 t20) (raise 33 t21)) (mul (raise 84 t22) (mul (raise 61 t23) (raise 11 t24)))) (by decide) rfl
          · exact finish 216 ⟨0,0,0,0,0,624,0,4783⟩ hu
                (mul (mul (raise 240 t20) (raise 121 t21)) (mul (raise 252 t22) (mul (raise 183 t23) (raise 11 t24)))) (by decide) rfl
        · rcases c16 with t24|t24|t24
          · exact finish 21 ⟨21,0,0,0,0,69,0,485⟩ hu
                (mul (mul (raise 30 v1) (raise 27 t20)) (mul (raise 9 t23) (raise 11 t24))) (by decide) rfl
          · exact finish 762 ⟨0,0,0,0,0,2110,0,15744⟩ hu
                (mul (mul (raise 109 v15) (raise 99 v19)) (mul (raise 403 t20) (mul (raise 357 t23) (raise 633 t24)))) (by decide) rfl
          · exact finish 72 ⟨102,0,0,0,0,186,0,1546⟩ hu
                (mul (mul (raise 75 v1) (raise 37 t21)) (mul (raise 33 t23) (raise 47 t24))) (by decide) rfl
      · rcases c16 with t23|t23|t23
        · exact finish 198 ⟨0,0,0,0,0,584,0,5228⟩ hu
              (mul (mul (raise 69 v17) (raise 244 t20)) (mul (raise 74 t21) (mul (raise 162 t22) (raise 35 t23)))) (by decide) rfl
        · exact finish 66 ⟨0,0,0,0,0,183,0,1626⟩ hu
              (mul (mul (raise 23 v17) (raise 58 t20)) (mul (raise 13 t21) (mul (raise 54 t22) (raise 35 t23)))) (by decide) rfl
        · exact finish 198 ⟨0,0,0,0,0,549,0,5158⟩ hu
              (mul (mul (raise 69 v17) (raise 174 t20)) (mul (raise 109 t21) (mul (raise 162 t22) (raise 35 t23)))) (by decide) rfl
    · rcases c20 with t22|t22
      · rcases c22 with t23|t23
        · exact finish 60 ⟨0,0,0,0,0,176,0,1398⟩ hu
              (mul (mul (raise 269 v1) v19) (mul (raise 61 t21) (mul (raise 9 t22) (raise 24 t23)))) (by decide) rfl
        · exact finish 60 ⟨0,0,0,0,0,154,0,1490⟩ hu
              (mul (mul (raise 138 v1) (raise 23 v17)) (mul (raise 61 t21) (mul (raise 9 t22) (raise 24 t23)))) (by decide) rfl
      · exact finish 12 ⟨0,0,0,0,0,39,0,336⟩ hu
            (mul (mul (raise 54 v1) (raise 10 v13)) (mul (raise 5 v17) (mul (raise 6 t21) (raise 3 t22)))) (by decide) rfl
    · rcases c20 with t22|t22
      · exact finish 24 ⟨0,0,0,0,0,75,0,642⟩ hu
            (mul (mul (raise 108 v1) (raise 14 v13)) (mul (raise 10 v17) (mul (raise 15 t21) (raise 6 t22)))) (by decide) rfl
      · exact finish 12 ⟨0,0,0,0,0,42,0,366⟩ hu
            (mul (mul (raise 54 v1) (raise 16 v13)) (mul (raise 5 v17) (mul (raise 3 t21) (raise 3 t22)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma at_cc_36 {a b X R I L : ℕ}
    (core : AtCC.Core a b X R I L) (bk : AtCC.B3 b R I L)
    (st : AtCC.Stage 6 a X I L) :
    X^7*R^7 ≤ 2^40*a^9*b^2*I^2*L^5 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,I,L,1,2⟩ t := core.pos
  have hf := at_cc_36_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf core.v1 bk.v13 bk.v15 st.v0 st.v2 bk.c15 bk.c16 bk.c19 bk.c20 st.c0 st.c2
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 5500000 in
private lemma at_cc_37_coeff (hu : ∀ r, 0 < val u r)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v13 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v15 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,5,0,0,0,1,0,8⟩)
    (v17 : cmp u ⟨0,0,7,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (c15 : cmp u ⟨0,1,0,3,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,4⟩)
    (c16 : cmp u ⟨0,6,0,6,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,14⟩ ∨
      cmp u ⟨0,1,0,6,0,0,0,0⟩ ⟨0,0,0,0,2,1,0,14⟩ ∨
      cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,7,0,0,0,3,0,14⟩)
    (c19 : cmp u ⟨0,5,0,6,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,10⟩ ∨
      cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,3,0,0,1,2,0,10⟩ ∨
      cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,6,0,0,0,3,0,10⟩)
    (c20 : cmp u ⟨0,7,0,6,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,10⟩ ∨
      cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,2,0,0,1,3,0,10⟩)
    : cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases c15 with t18|t18
  · exact finish 42 ⟨0,0,0,0,0,181,0,1076⟩ hu
        (mul (mul (raise 189 v1) (raise 8 v13)) (mul (raise 29 v15) (mul (raise 15 v17) (raise 61 t18)))) (by decide) rfl
  · rcases c19 with t19|t19|t19
    · rcases c16 with t20|t20|t20
      · exact finish 42 ⟨0,0,0,0,0,158,0,1017⟩ hu
            (mul (mul (raise 189 v1) (raise 15 v17)) (mul (raise 52 t18) (mul (raise 14 t19) (raise 9 t20)))) (by decide) rfl
      · exact finish 42 ⟨0,0,0,0,0,149,0,927⟩ hu
            (mul (mul (raise 189 v1) (raise 15 v17)) (mul (raise 34 t18) (mul (raise 5 t19) (raise 27 t20)))) (by decide) rfl
      · exact finish 42 ⟨0,0,0,0,0,149,0,999⟩ hu
            (mul (mul (raise 189 v1) (raise 15 v17)) (mul (raise 34 t18) (mul (raise 23 t19) (raise 9 t20)))) (by decide) rfl
    · rcases c20 with t20|t20
      · exact finish 42 ⟨0,0,0,0,0,140,0,1111⟩ hu
            (mul (mul (raise 189 v1) (raise 22 v13)) (mul (raise 15 v17) (mul (raise 35 t19) (raise 3 t20)))) (by decide) rfl
      · exact finish 42 ⟨0,0,0,0,0,149,0,1201⟩ hu
            (mul (mul (raise 189 v1) (raise 40 v13)) (mul (raise 15 v17) (mul (raise 26 t19) (raise 3 t20)))) (by decide) rfl
    · rcases c20 with t20|t20
      · exact finish 84 ⟨0,0,0,0,0,315,0,2572⟩ hu
            (mul (mul (raise 378 v1) (raise 114 v13)) (mul (raise 30 v17) (mul (raise 35 t19) (raise 6 t20)))) (by decide) rfl
      · exact finish 42 ⟨0,0,0,0,0,162,0,1331⟩ hu
            (mul (mul (raise 189 v1) (raise 66 v13)) (mul (raise 15 v17) (mul (raise 13 t19) (raise 3 t20)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma at_cc_37 {a b X R I L : ℕ}
    (core : AtCC.Core a b X R I L) (bk : AtCC.B3 b R I L)
    (haI : X^7 ≤ I) :
    X^7*R^7 ≤ 2^40*a^9*b^2*I^2*L^5 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,I,L,1,2⟩ t := core.pos
  have hf := at_cc_37_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf core.v1 bk.v13 bk.v15 haI bk.c15 bk.c16 bk.c19 bk.c20
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 5500000 in
private lemma at_cc_41_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v4 : cmp u ⟨1,2,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩)
    (v13 : cmp u ⟨0,0,0,4,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v16 : cmp u ⟨0,0,2,0,1,0,0,0⟩ ⟨6,0,0,0,0,2,0,9⟩)
    : cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  exact finish 8 ⟨0,0,1,0,0,0,0,101⟩ hu
      (mul (mul (raise 60 v0) (raise 17 v1)) (mul (raise 22 v4) (mul (raise 14 v13) (raise 20 v16)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma at_cc_41 {a b X R I L : ℕ}
    (core : AtCC.Core a b X R I L) (bk : AtCC.B4 b R I L)
    (st : AtCC.Stage 1 a X I L) :
    X^7*R^7 ≤ 2^40*a^9*b^2*I^2*L^5 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,I,L,1,2⟩ t := core.pos
  have hf := at_cc_41_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf core.v0 core.v1 core.v4 bk.v13 (by simpa only [pow_one, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] using st.v2)
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 5500000 in
private lemma at_cc_42_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v13 : cmp u ⟨0,0,0,4,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v14 : cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v16 : cmp u ⟨0,0,3,0,1,0,0,0⟩ ⟨10,0,0,0,0,2,0,9⟩)
    (c15 : cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨3,0,0,0,0,1,0,3⟩)
    (c16 : cmp u ⟨2,0,2,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,0,2,0,1,0,0,0⟩ ⟨8,0,0,0,0,2,0,8⟩)
    (c17 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨4,0,0,0,0,1,0,7⟩ ∨
      cmp u ⟨0,0,5,0,0,0,0,0⟩ ⟨4,0,0,0,1,1,0,7⟩)
    : cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases c15 with t17|t17
  · rcases c17 with t18|t18
    · exact finish 4 ⟨0,0,0,0,0,9,0,95⟩ hu
          (mul (mul (raise 8 v0) (raise 7 v13)) (mul (raise 4 v16) (mul (raise 8 t17) (raise 3 t18)))) (by decide) rfl
    · rcases c16 with t19|t19
      · exact finish 12 ⟨0,0,0,0,0,31,0,318⟩ hu
            (mul (mul (raise 24 v0) (raise 21 v13)) (mul (raise 9 v16) (mul (raise 11 t18) t19))) (by decide) rfl
      · exact finish 4 ⟨0,0,0,0,0,10,0,106⟩ hu
            (mul (mul (raise 8 v0) (raise 7 v13)) (mul (raise 2 v16) (mul (raise 4 t18) t19))) (by decide) rfl
  · exact finish 12 ⟨0,0,10,0,0,16,0,348⟩ hu
        (mul (mul (raise 24 v0) (raise 21 v13)) (mul (raise 3 v14) (raise 44 t17))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma at_cc_42 {a b X R I L : ℕ}
    (core : AtCC.Core a b X R I L) (bk : AtCC.B4 b R I L)
    (st : AtCC.Stage 2 a X I L) :
    X^7*R^7 ≤ 2^40*a^9*b^2*I^2*L^5 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,I,L,1,2⟩ t := core.pos
  have hf := at_cc_42_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf core.v0 bk.v13 st.v0 st.v2 st.c0 st.c1 st.c2
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 5500000 in
private lemma at_cc_43_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v13 : cmp u ⟨0,0,0,4,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v14 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v16 : cmp u ⟨0,0,4,0,1,0,0,0⟩ ⟨14,0,0,0,0,2,0,9⟩)
    (c0 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    (c15 : cmp u ⟨1,0,3,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨5,0,0,0,0,1,0,3⟩)
    : cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases c15 with t17|t17
  · rcases c0 with t18|t18
    · exact finish 12 ⟨0,0,0,0,0,40,0,372⟩ hu
          (mul (mul (raise 19 v0) (raise 21 v13)) (mul (raise 10 v16) (mul (raise 13 t17) (raise 5 t18)))) (by decide) rfl
    · exact finish 18 ⟨0,0,0,0,0,60,0,553⟩ hu
          (mul (mul (raise 26 v0) (raise 29 v13)) (mul (raise 15 v16) (mul (raise 22 t17) (raise 10 t18)))) (by decide) rfl
  · exact finish 20 ⟨0,0,7,0,0,56,0,668⟩ hu
        (mul (mul (raise 40 v0) (raise 35 v13)) (mul (raise 5 v14) (raise 44 t17))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma at_cc_43 {a b X R I L : ℕ}
    (core : AtCC.Core a b X R I L) (bk : AtCC.B4 b R I L)
    (st : AtCC.Stage 3 a X I L) :
    X^7*R^7 ≤ 2^40*a^9*b^2*I^2*L^5 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,I,L,1,2⟩ t := core.pos
  have hf := at_cc_43_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf core.v0 bk.v13 st.v0 st.v2 core.c0 st.c0
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 5500000 in
private lemma at_cc_44_coeff (hu : ∀ r, 0 < val u r)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v13 : cmp u ⟨0,0,0,4,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v14 : cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (c0 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    : cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases c0 with t15|t15
  · exact finish 4 ⟨0,0,2,0,0,20,0,134⟩ hu
        (mul (mul (raise 18 v1) (raise 7 v13)) (mul v14 (raise 8 t15))) (by decide) rfl
  · exact finish 4 ⟨0,0,2,0,0,20,0,134⟩ hu
        (mul (mul (raise 18 v1) (raise 5 v13)) (mul (raise 3 v14) (raise 8 t15))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma at_cc_44 {a b X R I L : ℕ}
    (core : AtCC.Core a b X R I L) (bk : AtCC.B4 b R I L)
    (haI : X^4 ≤ I) :
    X^7*R^7 ≤ 2^40*a^9*b^2*I^2*L^5 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,I,L,1,2⟩ t := core.pos
  have hf := at_cc_44_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf core.v1 bk.v13 haI core.c0
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

lemma at_cc_dispatch {a b X R I L : ℕ} (core : AtCC.Core a b X R I L)
    (hxi : X ≤ I)
    (stage : ∀ j : ℕ, 1 ≤ j → j ≤ 6 → X^j ≤ I → I ≤ X^(j+1) → AtCC.Stage j a X I L)
    (hcases : AtCC.B1 b R I L ∨ AtCC.B2 b R I L ∨ AtCC.B3 b R I L ∨ AtCC.B4 b R I L) :
    X^7*R^7 ≤ 2^40*a^9*b^2*I^2*L^5 := by
  rcases hcases with bk|bk|bk|bk
  · exact at_cc_10 core bk
  · have lo1 : X^1 ≤ I := by simpa using hxi
    rcases le_total I (X^2) with hi|lo2
    · exact at_cc_21 core bk (stage 1 (by decide) (by decide) lo1 hi)
    rcases le_total I (X^3) with hi|lo3
    · exact at_cc_22 core bk (stage 2 (by decide) (by decide) lo2 hi)
    rcases le_total I (X^4) with hi|lo4
    · exact at_cc_23 core bk (stage 3 (by decide) (by decide) lo3 hi)
    rcases le_total I (X^5) with hi|lo5
    · exact at_cc_24 core bk (stage 4 (by decide) (by decide) lo4 hi)
    exact at_cc_25 core bk lo5
  · have lo1 : X^1 ≤ I := by simpa using hxi
    rcases le_total I (X^2) with hi|lo2
    · exact at_cc_31 core bk (stage 1 (by decide) (by decide) lo1 hi)
    rcases le_total I (X^3) with hi|lo3
    · exact at_cc_32 core bk (stage 2 (by decide) (by decide) lo2 hi)
    rcases le_total I (X^4) with hi|lo4
    · exact at_cc_33 core bk (stage 3 (by decide) (by decide) lo3 hi)
    rcases le_total I (X^5) with hi|lo5
    · exact at_cc_34 core bk (stage 4 (by decide) (by decide) lo4 hi)
    rcases le_total I (X^6) with hi|lo6
    · exact at_cc_35 core bk (stage 5 (by decide) (by decide) lo5 hi)
    rcases le_total I (X^7) with hi|lo7
    · exact at_cc_36 core bk (stage 6 (by decide) (by decide) lo6 hi)
    exact at_cc_37 core bk lo7
  · have lo1 : X^1 ≤ I := by simpa using hxi
    rcases le_total I (X^2) with hi|lo2
    · exact at_cc_41 core bk (stage 1 (by decide) (by decide) lo1 hi)
    rcases le_total I (X^3) with hi|lo3
    · exact at_cc_42 core bk (stage 2 (by decide) (by decide) lo2 hi)
    rcases le_total I (X^4) with hi|lo4
    · exact at_cc_43 core bk (stage 3 (by decide) (by decide) lo3 hi)
    exact at_cc_44 core bk lo4

end PairBudget

end RedBOneOutsideHighValuationAux
