import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Tiers

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace PairBudget

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma tail_c_sc1_coeff (hu : ∀ r, 0 < val u r)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v2 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨1,0,0,0,1,0,0,0⟩)
    (v4 : cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨1,0,0,0,1,0,1,0⟩)
    (v5 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨1,0,0,0,1,0,1,0⟩)
    (v6 : cmp u ⟨8,43,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,20,20,0⟩)
    (v9 : cmp u ⟨1,1,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,0⟩)
    (v10 : cmp u ⟨0,0,0,0,0,0,0,3⟩ ⟨1,0,0,0,0,0,0,0⟩)
    (v11 : cmp u ⟨0,0,0,0,0,0,0,2⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v13 : cmp u ⟨1,0,0,0,1,0,1,0⟩ ⟨0,0,0,2,0,0,0,1⟩)
    (v14 : cmp u ⟨0,0,0,2,0,2,1,0⟩ ⟨1,6,0,0,1,0,0,9⟩)
    (c0 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,1,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨1,1,0,0,0,0,0,3⟩)
    (c1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩)
    (c2 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    (c3 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨1,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,2⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨1,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,2⟩)
    (c4 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,0,0,0,2,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩ ∨
      cmp u ⟨0,0,0,0,0,2,0,0⟩ ⟨0,1,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨0,1,0,0,1,0,0,3⟩)
    (c5 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,4⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨0,0,0,0,4,0,0,4⟩ ∨
      cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨0,1,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,4⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,1,0,0,1,0,0,4⟩)
    (c6 : cmp u ⟨0,0,0,0,0,2,0,0⟩ ⟨0,0,0,0,0,0,1,7⟩ ∨
      cmp u ⟨0,0,0,0,0,8,0,0⟩ ⟨2,0,0,0,2,0,3,2⟩ ∨
      cmp u ⟨0,0,0,0,0,8,0,0⟩ ⟨5,0,0,0,5,0,0,5⟩)
    (c9 : cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨0,1,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,1,0,0,1,0,0⟩ ⟨2,0,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,1,0,0,1,0,0⟩ ⟨0,1,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,11⟩ ∨
      cmp u ⟨0,0,3,0,2,0,0,0⟩ ⟨4,0,0,0,0,0,0,11⟩ ∨
      cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨0,0,0,0,4,0,0,11⟩ ∨
      cmp u ⟨0,0,0,0,2,3,0,0⟩ ⟨4,0,0,0,0,0,0,11⟩)
    (c10 : cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨0,1,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,1,0,0,1,0,0⟩ ⟨2,0,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,1,0,0,1,0,0⟩ ⟨0,1,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,5⟩ ∨
      cmp u ⟨0,0,2,0,1,0,0,0⟩ ⟨2,0,0,0,0,0,0,5⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,0,2,0,3,0,0,5⟩ ∨
      cmp u ⟨0,0,0,2,1,0,0,0⟩ ⟨2,0,2,0,0,0,0,5⟩)
    (c12 : cmp u ⟨0,1,0,1,0,0,0,0⟩ ⟨1,0,0,0,1,0,1,1⟩ ∨
      cmp u ⟨0,0,0,1,0,1,0,0⟩ ⟨1,1,0,0,1,0,0,2⟩)
    (c13 : cmp u ⟨0,2,0,1,0,0,0,0⟩ ⟨1,0,0,0,1,0,1,4⟩ ∨
      cmp u ⟨0,0,0,1,0,2,1,0⟩ ⟨1,4,0,0,1,0,0,7⟩)
    (c14 : cmp u ⟨0,0,0,0,0,1,1,0⟩ ⟨0,2,0,0,0,0,0,7⟩ ∨
      cmp u ⟨0,0,0,3,0,1,0,0⟩ ⟨2,2,0,0,2,0,1,6⟩)
    (c15 : cmp u ⟨0,1,1,1,0,0,0,0⟩ ⟨2,0,0,0,1,0,1,2⟩ ∨
      cmp u ⟨0,0,1,1,0,1,0,0⟩ ⟨1,2,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,1,0,0,0,0,0,0⟩ ⟨1,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,0,0,0,0,1,1,0⟩ ⟨0,2,0,0,0,0,0,4⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨9,9,0,0,7,0,2,40⟩ := by
  rcases c1 with t15|t15
  · rcases c2 with t16|t16
    · rcases c15 with t17|t17|t17|t17
      · rcases c3 with t18|t18|t18|t18
        · rcases c14 with t19|t19
          · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
                (mul (mul (raise 6 v5) v10) (mul t17 (raise 5 t19))) (by decide) rfl
          · rcases c13 with t20|t20
            · exact finish 22 ⟨0,0,0,0,0,0,0,283⟩ hu
                  (mul (mul (raise 10 v4) (mul (raise 41 v5) (raise 40 v14))) (mul (mul (raise 15 t15) (raise 24 t16)) (mul (raise 74 t18) (raise 33 t20)))) (by decide) rfl
            · exact finish 4 ⟨0,0,0,0,0,0,0,36⟩ hu
                  (mul (mul (raise 3 v5) (mul (raise 6 v9) (raise 3 t15))) (mul (mul (raise 2 t16) (raise 20 t18)) (mul (raise 6 t19) (raise 7 t20)))) (by decide) rfl
        · rcases c6 with t19|t19|t19
          · rcases c0 with t20|t20
            · exact finish 4 ⟨0,0,0,0,0,0,0,54⟩ hu
                  (mul (mul (raise 6 v4) (mul (raise 3 v5) (raise 3 v10))) (mul (mul v14 (raise 7 t16)) (mul (raise 18 t18) (raise 23 t20)))) (by decide) rfl
            · rcases c14 with t21|t21
              · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
                    (mul (mul (raise 6 v5) v10) (mul t17 (raise 5 t21))) (by decide) rfl
              · rcases c13 with t22|t22
                · exact finish 33 ⟨0,0,0,0,0,0,0,417⟩ hu
                      (mul (mul (raise 15 v4) (mul (raise 44 v5) (raise 40 v10))) (mul (mul (raise 60 v14) (raise 45 t18)) (mul (raise 71 t20) (raise 67 t22)))) (by decide) rfl
                · exact finish 7 ⟨0,0,0,0,0,0,0,78⟩ hu
                      (mul (mul (raise 3 v4) (mul (raise 6 t17) (raise 9 t18))) (mul (raise 17 t20) (mul (raise 12 t21) (raise 7 t22)))) (by decide) rfl
          · rcases c0 with t20|t20
            · exact finish 4 ⟨0,0,0,0,0,0,0,54⟩ hu
                  (mul (mul (raise 6 v4) (mul (raise 3 v5) (raise 3 v10))) (mul (mul v14 (raise 7 t16)) (mul (raise 18 t18) (raise 23 t20)))) (by decide) rfl
            · rcases c14 with t21|t21
              · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
                    (mul (mul (raise 6 v5) v10) (mul t17 (raise 5 t21))) (by decide) rfl
              · rcases c13 with t22|t22
                · exact finish 33 ⟨0,0,0,0,0,0,0,417⟩ hu
                      (mul (mul (raise 15 v4) (mul (raise 44 v5) (raise 40 v10))) (mul (mul (raise 60 v14) (raise 45 t18)) (mul (raise 71 t20) (raise 67 t22)))) (by decide) rfl
                · exact finish 7 ⟨0,0,0,0,0,0,0,78⟩ hu
                      (mul (mul (raise 3 v4) (mul (raise 6 t17) (raise 9 t18))) (mul (raise 17 t20) (mul (raise 12 t21) (raise 7 t22)))) (by decide) rfl
          · rcases c0 with t20|t20
            · exact finish 8 ⟨0,0,0,0,0,0,0,152⟩ hu
                  (mul (mul (raise 7 v2) (mul (raise 14 v5) (raise 2 v9))) (mul (mul (raise 25 t16) (raise 17 t18)) (mul (raise 5 t19) (raise 35 t20)))) (by decide) rfl
            · rcases c14 with t21|t21
              · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
                    (mul (mul (raise 6 v5) v10) (mul t17 (raise 5 t21))) (by decide) rfl
              · exact finish 7 ⟨0,0,0,0,0,0,0,107⟩ hu
                    (mul (mul (raise 14 v2) (mul v14 (raise 6 t17))) (mul (mul (raise 9 t18) (raise 3 t19)) (mul (raise 17 t20) (raise 9 t21)))) (by decide) rfl
        · rcases c10 with t19|t19|t19|t19|t19|t19|t19|t19|t19|t19
          · rcases c14 with t20|t20
            · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
                  (mul (mul (raise 6 v5) v10) (mul t17 (raise 5 t20))) (by decide) rfl
            · exact finish 8 ⟨0,0,0,0,0,0,0,75⟩ hu
                  (mul (mul (raise 2 v4) (mul (raise 12 v9) (raise 10 v14))) (mul (mul (raise 10 t15) (raise 2 t18)) (mul (raise 23 t19) (raise 12 t20)))) (by decide) rfl
          · rcases c5 with t20|t20|t20|t20|t20|t20
            · rcases c14 with t21|t21
              · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
                    (mul (mul (raise 6 v5) v10) (mul t17 (raise 5 t21))) (by decide) rfl
              · exact finish 3 ⟨0,0,0,0,0,0,0,34⟩ hu
                    (mul (mul (raise 2 v2) (mul v5 (raise 3 v14))) (mul (mul (raise 6 t17) (raise 7 t18)) (mul (raise 7 t19) (raise 2 t21)))) (by decide) rfl
            · exact finish 2 ⟨0,0,0,0,0,0,0,26⟩ hu
                  (mul (mul (raise 5 v2) (mul (raise 2 v5) (raise 2 v10))) (mul (mul (raise 2 t17) (raise 10 t18)) (mul (raise 5 t19) (raise 5 t20)))) (by decide) rfl
            · rcases c14 with t21|t21
              · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
                    (mul (mul (raise 6 v5) v10) (mul t17 (raise 5 t21))) (by decide) rfl
              · exact finish 3 ⟨0,0,0,0,0,0,0,34⟩ hu
                    (mul (mul (raise 2 v2) (mul v5 (raise 3 v14))) (mul (mul (raise 6 t17) (raise 7 t18)) (mul (raise 7 t19) (raise 2 t21)))) (by decide) rfl
            · exact finish 3 ⟨0,0,0,0,0,0,0,35⟩ hu
                  (mul (mul v1 (mul (raise 3 v2) (raise 4 v14))) (mul (mul (raise 10 t17) t18) (mul (raise 5 t19) (raise 2 t20)))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,0,0,0,14⟩ hu
                  (mul (mul (raise 5 v2) (raise 2 t17)) (mul (raise 5 t18) (mul t19 t20))) (by decide) rfl
            · exact finish 3 ⟨0,0,0,0,0,0,0,50⟩ hu
                  (mul (mul (raise 5 v5) (mul (raise 5 v14) t15)) (mul (raise 6 t17) (mul (raise 5 t18) (raise 3 t20)))) (by decide) rfl
          · rcases c14 with t20|t20
            · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
                  (mul (mul v2 (mul (raise 5 v5) v11)) (mul t17 (mul t19 (raise 4 t20)))) (by decide) rfl
            · rcases c0 with t21|t21
              · exact finish 1 ⟨0,0,0,0,0,0,0,3⟩ hu
                    (mul (mul (raise 3 v9) (mul v14 (raise 3 t15))) (mul t16 (mul (raise 3 t19) (raise 5 t21)))) (by decide) rfl
              · rcases c4 with t22|t22|t22|t22|t22|t22
                · exact finish 6 ⟨0,0,0,0,0,0,0,140⟩ hu
                      (mul (mul (raise 19 v2) (mul (raise 4 v4) (raise 8 v5))) (mul (mul (raise 6 v10) (raise 16 t16)) (mul (raise 18 t19) (raise 15 t22)))) (by decide) rfl
                · exact finish 4 ⟨0,0,0,0,0,0,0,77⟩ hu
                      (mul (mul v4 (mul (raise 10 v5) (raise 3 v14))) (mul (mul t15 (raise 6 t16)) (mul (raise 11 t19) (raise 12 t22)))) (by decide) rfl
                · exact finish 2 ⟨0,0,0,0,0,0,0,33⟩ hu
                      (mul (mul (raise 10 v2) (mul (raise 2 t15) (raise 4 t17))) (mul (raise 4 t19) (mul (raise 2 t21) (raise 3 t22)))) (by decide) rfl
                · rcases c5 with t23|t23|t23|t23|t23|t23
                  · exact finish 6 ⟨0,0,0,0,0,0,0,65⟩ hu
                        (mul (mul v14 (mul (raise 3 t15) (raise 5 t19))) (mul (mul (raise 13 t20) (raise 17 t21)) (mul (raise 5 t22) t23))) (by decide) rfl
                  · exact finish 6 ⟨0,0,0,0,0,0,0,108⟩ hu
                        (mul (mul (raise 17 v2) (mul (raise 12 v5) (raise 6 t15))) (mul (mul (raise 20 t19) (raise 2 t21)) (mul (raise 5 t22) (raise 13 t23)))) (by decide) rfl
                  · exact finish 8 ⟨0,0,0,0,0,0,0,112⟩ hu
                        (mul (mul (raise 12 v2) (mul (raise 2 v5) (raise 3 t15))) (mul (mul (raise 11 t19) (raise 14 t20)) (mul (raise 20 t21) (raise 5 t23)))) (by decide) rfl
                  · exact finish 2 ⟨0,0,0,0,0,0,0,32⟩ hu
                        (mul (mul (raise 4 v2) (mul v5 (raise 3 t15))) (mul (mul (raise 4 t19) (raise 3 t20)) (mul (raise 3 t21) t23))) (by decide) rfl
                  · exact finish 30 ⟨0,0,0,0,0,0,0,600⟩ hu
                        (mul (mul (raise 104 v2) (mul (raise 3 v3) (raise 37 v5))) (mul (mul (raise 92 t19) (raise 23 t20)) (mul (raise 16 t22) (raise 27 t23)))) (by decide) rfl
                  · exact finish 3 ⟨0,0,0,0,0,0,0,67⟩ hu
                        (mul (mul (raise 3 v2) (mul (raise 10 v10) (raise 5 t18))) (mul (raise 6 t20) (mul (raise 2 t22) (raise 7 t23)))) (by decide) rfl
                · exact finish 4 ⟨0,0,0,0,0,0,0,89⟩ hu
                      (mul (mul (raise 16 v2) (mul (raise 6 v5) (raise 4 v10))) (mul (mul (raise 14 t18) (raise 4 t19)) (mul (raise 2 t20) (raise 9 t22)))) (by decide) rfl
                · exact finish 9 ⟨0,0,0,0,0,0,0,148⟩ hu
                      (mul (mul (raise 13 v5) (mul (raise 7 v14) (raise 2 t15))) (mul (mul t18 (raise 18 t19)) (mul (raise 12 t20) (raise 15 t22)))) (by decide) rfl
          · rcases c0 with t20|t20
            · exact finish 2 ⟨0,0,0,0,0,0,0,28⟩ hu
                  (mul (mul v1 (mul (raise 4 v5) t15)) (mul (raise 2 t18) (mul (raise 8 t19) (raise 10 t20)))) (by decide) rfl
            · rcases c14 with t21|t21
              · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
                    (mul (mul (raise 6 v5) v10) (mul t17 (raise 5 t21))) (by decide) rfl
              · rcases c5 with t22|t22|t22|t22|t22|t22
                · exact finish 6 ⟨0,0,0,0,0,0,0,60⟩ hu
                      (mul (mul v14 (mul (raise 3 t15) (raise 10 t18))) (mul (mul (raise 5 t19) (raise 17 t20)) (mul (raise 13 t21) t22))) (by decide) rfl
                · exact finish 3 ⟨0,0,0,0,0,0,0,41⟩ hu
                      (mul (mul (raise 8 v5) (mul (raise 2 v14) t15)) (mul (raise 11 t18) (mul (raise 6 t20) (raise 9 t22)))) (by decide) rfl
                · exact finish 10 ⟨0,0,0,0,0,0,0,111⟩ hu
                      (mul (mul v10 (mul (raise 2 v14) (raise 2 t15))) (mul (mul (raise 9 t18) (raise 34 t20)) (mul (raise 22 t21) (raise 5 t22)))) (by decide) rfl
                · exact finish 10 ⟨0,0,0,0,0,0,0,119⟩ hu
                      (mul (mul (raise 2 v10) (mul (raise 8 v14) (raise 7 t15))) (mul (mul (raise 15 t17) (raise 24 t20)) (mul (raise 13 t21) (raise 7 t22)))) (by decide) rfl
                · exact finish 2 ⟨0,0,0,0,0,0,0,29⟩ hu
                      (mul (mul (raise 6 v2) (mul v5 t17)) (mul (mul (raise 8 t18) (raise 3 t20)) (mul (raise 2 t21) (raise 2 t22)))) (by decide) rfl
                · exact finish 5 ⟨0,0,0,0,0,0,0,111⟩ hu
                      (mul (mul (raise 9 v2) (mul (raise 6 v3) (raise 2 v5))) (mul (mul (raise 10 v10) (raise 11 t18)) (mul (raise 8 t21) (raise 11 t22)))) (by decide) rfl
          · exact finish 3 ⟨0,0,0,0,0,0,0,16⟩ hu
                (mul (mul v5 (mul (raise 9 v9) (raise 4 v14))) (mul (mul (raise 8 t15) (raise 12 t16)) (mul (raise 7 t18) (raise 12 t19)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,14⟩ hu
                (mul (mul v1 (raise 2 v5)) (mul (raise 4 t16) (mul (raise 5 t18) (raise 5 t19)))) (by decide) rfl
          · rcases c0 with t20|t20
            · exact finish 1 ⟨0,0,0,0,0,0,0,6⟩ hu
                  (mul (mul (raise 2 v2) (mul v5 v9)) (mul (mul (raise 2 t16) (raise 5 t18)) (mul (raise 2 t19) (raise 4 t20)))) (by decide) rfl
            · rcases c14 with t21|t21
              · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
                    (mul (mul (raise 6 v5) v10) (mul t17 (raise 5 t21))) (by decide) rfl
              · exact finish 7 ⟨0,0,0,0,0,0,0,64⟩ hu
                    (mul (mul (raise 12 v2) (mul v5 v9)) (mul (mul (raise 23 t18) (raise 8 t19)) (mul (raise 16 t20) (raise 12 t21)))) (by decide) rfl
          · rcases c5 with t20|t20|t20|t20|t20|t20
            · exact finish 27 ⟨0,0,0,0,0,0,0,348⟩ hu
                  (mul (mul (raise 8 v4) (mul (raise 69 v5) (raise 21 v9))) (mul (mul (raise 44 v14) (raise 23 t18)) (mul (raise 60 t19) (raise 32 t20)))) (by decide) rfl
            · exact finish 21 ⟨0,0,0,0,0,0,0,353⟩ hu
                  (mul (mul (raise 6 v4) (mul (raise 62 v5) (raise 26 v14))) (mul (mul (raise 25 t15) (raise 35 t18)) (mul (raise 30 t19) (raise 33 t20)))) (by decide) rfl
            · exact finish 6 ⟨0,0,0,0,0,0,0,123⟩ hu
                  (mul (mul (raise 30 v2) (mul (raise 6 v5) (raise 6 v10))) (mul (mul (raise 5 v11) (raise 6 t17)) (mul (raise 15 t19) (raise 10 t20)))) (by decide) rfl
            · exact finish 10 ⟨0,0,0,0,0,0,0,181⟩ hu
                  (mul (mul (raise 38 v2) (mul (raise 31 v11) (raise 4 v14))) (mul (mul (raise 8 t15) (raise 24 t17)) (mul (raise 19 t19) (raise 14 t20)))) (by decide) rfl
            · exact finish 11 ⟨0,0,0,0,0,0,0,193⟩ hu
                  (mul (mul (raise 55 v2) (mul (raise 11 v5) v10)) (mul (mul (raise 11 t17) (raise 55 t18)) (mul (raise 5 t19) (raise 15 t20)))) (by decide) rfl
            · exact finish 3 ⟨0,0,0,0,0,0,0,50⟩ hu
                  (mul (mul (raise 5 v5) (mul (raise 5 v14) t15)) (mul (raise 6 t17) (mul (raise 5 t18) (raise 3 t20)))) (by decide) rfl
          · rcases c0 with t20|t20
            · rcases c9 with t21|t21|t21|t21|t21|t21|t21|t21|t21|t21
              · exact finish 86 ⟨0,0,0,0,0,0,0,865⟩ hu
                    (mul (mul (raise 38 v4) (mul (raise 118 v5) (raise 174 v9))) (mul (mul (raise 158 v14) (raise 18 t15)) (mul (raise 84 t19) (raise 317 t21)))) (by decide) rfl
              · exact finish 5 ⟨0,0,0,0,0,0,0,80⟩ hu
                    (mul (mul (raise 2 v2) (mul (raise 13 v5) (raise 3 v14))) (mul (mul (raise 19 t18) (raise 2 t19)) (mul (raise 10 t20) (raise 13 t21)))) (by decide) rfl
              · exact finish 2 ⟨0,0,0,0,0,0,0,21⟩ hu
                    (mul (mul (raise 7 v2) (mul v5 (raise 3 v9))) (mul (mul (raise 2 t15) (raise 7 t16)) (mul (raise 3 t19) (raise 10 t21)))) (by decide) rfl
              · exact finish 1 ⟨0,0,0,0,0,0,0,14⟩ hu
                    (mul (mul (raise 2 v5) (mul t15 t16)) (mul (raise 2 t18) (mul (raise 5 t20) (raise 3 t21)))) (by decide) rfl
              · exact finish 1 ⟨0,0,0,0,0,0,0,6⟩ hu
                    (mul (mul v5 (mul v9 (raise 10 t16))) (mul (raise 5 t18) (mul (raise 2 t19) (raise 2 t21)))) (by decide) rfl
              · exact finish 1 ⟨0,0,0,0,0,0,0,14⟩ hu
                    (mul (mul (raise 2 v5) (mul t15 (raise 4 t16))) (mul (raise 5 t18) (mul (raise 2 t20) (raise 3 t21)))) (by decide) rfl
              · exact finish 3 ⟨0,0,0,0,0,0,0,20⟩ hu
                    (mul (mul (raise 8 v2) (mul (raise 5 v5) v9)) (mul (mul (raise 4 t16) (raise 15 t18)) (mul (raise 8 t20) (raise 4 t21)))) (by decide) rfl
              · exact finish 5 ⟨0,0,0,0,0,0,0,16⟩ hu
                    (mul (mul (raise 4 v2) (mul (raise 7 v5) (raise 3 v9))) (mul (mul (raise 40 t16) (raise 25 t18)) (mul (raise 12 t19) (raise 4 t21)))) (by decide) rfl
              · exact finish 3 ⟨0,0,0,0,0,0,0,0⟩ hu
                    (mul (mul v5 (mul v9 (raise 16 t16))) (mul (mul (raise 4 t17) (raise 3 t18)) (mul (raise 16 t20) (raise 4 t21)))) (by decide) rfl
              · rcases c4 with t22|t22|t22|t22|t22|t22
                · exact finish 2 ⟨0,0,0,0,0,0,0,40⟩ hu
                      (mul (mul (raise 3 v2) (mul (raise 4 v5) (raise 2 v10))) (mul (mul (raise 10 t16) (raise 10 t18)) (mul (raise 2 t20) (raise 5 t22)))) (by decide) rfl
                · exact finish 1 ⟨0,0,0,0,0,0,0,14⟩ hu
                      (mul (mul v1 (raise 2 v5)) (mul (raise 4 t16) (mul (raise 5 t18) (raise 5 t22)))) (by decide) rfl
                · exact finish 2 ⟨0,0,0,0,0,0,0,33⟩ hu
                      (mul (mul (raise 2 v1) (raise 4 v5)) (mul (raise 8 t16) (mul (raise 10 t20) (raise 5 t22)))) (by decide) rfl
                · exact finish 1 ⟨0,0,0,0,0,0,0,0⟩ hu
                      (mul (mul (raise 9 t16) (mul (raise 2 t17) (raise 2 t19))) (mul t20 (mul t21 t22))) (by decide) rfl
                · exact finish 2 ⟨0,0,0,0,0,0,0,45⟩ hu
                      (mul (mul (raise 8 v2) (mul (raise 4 v5) (raise 2 v10))) (mul (raise 10 t18) (mul (raise 2 t20) (raise 5 t22)))) (by decide) rfl
                · exact finish 5 ⟨0,0,0,0,0,0,0,80⟩ hu
                      (mul (mul (raise 2 v2) (mul (raise 13 v5) (raise 3 v14))) (mul (mul (raise 19 t18) (raise 2 t19)) (mul (raise 10 t20) (raise 13 t22)))) (by decide) rfl
            · exact finish 7 ⟨0,0,0,0,0,0,0,44⟩ hu
                  (mul (mul (raise 8 v2) (mul (raise 9 v5) (raise 9 v9))) (mul (mul (raise 4 v14) (raise 27 t18)) (mul (raise 12 t19) (raise 32 t20)))) (by decide) rfl
          · exact finish 9 ⟨0,0,0,0,0,0,0,106⟩ hu
                (mul (mul (raise 12 v4) (mul (raise 7 v5) v14)) (mul (mul (raise 35 t15) (raise 75 t16)) (mul (raise 7 t18) (raise 27 t19)))) (by decide) rfl
        · rcases c0 with t19|t19
          · exact finish 1 ⟨0,0,0,0,0,0,0,14⟩ hu
                (mul (mul v1 (raise 2 v5)) (mul (raise 4 t16) (mul (raise 5 t18) (raise 5 t19)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,11⟩ hu
                (mul (mul (raise 2 v2) v14) (mul (raise 3 t17) (mul (raise 3 t18) (raise 2 t19)))) (by decide) rfl
      · rcases c12 with t18|t18
        · exact finish 1 ⟨0,0,0,0,0,0,0,25⟩ hu
              (mul (mul v1 v5) (mul (raise 5 t17) t18)) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,29⟩ hu
              (mul (mul v1 (raise 2 v5)) (mul (raise 4 t16) (raise 5 t18))) (by decide) rfl
      · rcases c4 with t18|t18|t18|t18|t18|t18
        · exact finish 2 ⟨0,0,0,0,0,0,0,28⟩ hu
              (mul (mul (raise 3 v2) (mul (raise 2 v4) (raise 4 v5))) (mul (mul (raise 2 v14) (raise 10 t16)) (mul (raise 10 t17) (raise 3 t18)))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,11⟩ hu
              (mul (mul v4 (mul (raise 2 v5) v14)) (mul (raise 5 t16) (mul (raise 5 t17) (raise 3 t18)))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,0,0,0,35⟩ hu
              (mul (mul (raise 10 v2) (mul (raise 4 v5) (raise 2 v10))) (mul (raise 10 t16) (mul (raise 12 t17) (raise 5 t18)))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,0,0,0,17⟩ hu
              (mul (mul (raise 11 v2) (mul (raise 3 v5) v9)) (mul (mul (raise 3 t15) (raise 8 t16)) (mul (raise 16 t17) (raise 5 t18)))) (by decide) rfl
        · exact finish 6 ⟨0,0,0,0,0,0,0,95⟩ hu
              (mul (mul (raise 40 v2) (mul (raise 10 v4) (raise 2 v5))) (mul (mul (raise 6 v10) (raise 10 t16)) (mul (raise 36 t17) (raise 15 t18)))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,0,0,46⟩ hu
              (mul (mul (raise 4 v2) (mul (raise 2 v4) (raise 10 v5))) (mul (mul (raise 3 v9) (raise 7 v14)) (mul (raise 20 t17) (raise 9 t18)))) (by decide) rfl
      · exact finish 3 ⟨0,0,0,0,0,0,0,64⟩ hu
            (mul (mul (raise 21 v5) v6) (mul (raise 14 v10) (raise 35 t17))) (by decide) rfl
    · exact finish 6 ⟨0,0,0,0,0,0,0,238⟩ hu
          (mul (mul (raise 11 v1) (mul (raise 10 v4) (raise 16 v5))) (mul (mul (raise 20 v10) (raise 14 v13)) (mul (raise 15 t15) (raise 54 t16)))) (by decide) rfl
  · rcases c2 with t16|t16
    · rcases c15 with t17|t17|t17|t17
      · rcases c3 with t18|t18|t18|t18
        · rcases c5 with t19|t19|t19|t19|t19|t19
          · rcases c14 with t20|t20
            · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
                  (mul (mul (raise 6 v5) v10) (mul t17 (raise 5 t20))) (by decide) rfl
            · exact finish 3 ⟨0,0,0,0,0,0,0,20⟩ hu
                  (mul (mul (raise 4 v9) (mul (raise 3 v14) (raise 4 t15))) (mul (raise 3 t16) (mul (raise 18 t18) (raise 5 t20)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,13⟩ hu
                (mul (mul v4 (raise 2 v5)) (mul v14 (mul (raise 5 t18) (raise 3 t19)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,10⟩ hu
                (mul (mul (raise 3 v2) (mul v9 v14)) (mul (raise 2 t17) (mul (raise 5 t18) t19))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,15⟩ hu
                (mul (mul (raise 5 v2) (raise 2 t15)) (mul (raise 2 t17) (mul (raise 5 t18) t19))) (by decide) rfl
          · rcases c14 with t20|t20
            · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
                  (mul (mul (raise 6 v5) v10) (mul t17 (raise 5 t20))) (by decide) rfl
            · exact finish 29 ⟨0,0,0,0,0,0,0,367⟩ hu
                  (mul (mul (raise 49 v2) (mul (raise 25 v4) (raise 5 v9))) (mul (mul (raise 14 v14) (raise 143 t18)) (mul (raise 20 t19) (raise 42 t20)))) (by decide) rfl
          · exact finish 19 ⟨0,0,0,0,0,0,0,274⟩ hu
                (mul (mul (raise 6 v3) (mul (raise 7 v4) (raise 11 v5))) (mul (mul (raise 34 v14) (raise 54 t17)) (mul (raise 5 t18) (raise 21 t19)))) (by decide) rfl
        · rcases c6 with t19|t19|t19
          · rcases c0 with t20|t20
            · exact finish 4 ⟨0,0,0,0,0,0,0,54⟩ hu
                  (mul (mul (raise 6 v4) (mul (raise 3 v5) (raise 3 v10))) (mul (mul v14 (raise 7 t16)) (mul (raise 18 t18) (raise 23 t20)))) (by decide) rfl
            · rcases c14 with t21|t21
              · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
                    (mul (mul (raise 6 v5) v10) (mul t17 (raise 5 t21))) (by decide) rfl
              · rcases c13 with t22|t22
                · exact finish 33 ⟨0,0,0,0,0,0,0,417⟩ hu
                      (mul (mul (raise 15 v4) (mul (raise 44 v5) (raise 40 v10))) (mul (mul (raise 60 v14) (raise 45 t18)) (mul (raise 71 t20) (raise 67 t22)))) (by decide) rfl
                · exact finish 7 ⟨0,0,0,0,0,0,0,78⟩ hu
                      (mul (mul (raise 3 v4) (mul (raise 6 t17) (raise 9 t18))) (mul (raise 17 t20) (mul (raise 12 t21) (raise 7 t22)))) (by decide) rfl
          · rcases c0 with t20|t20
            · exact finish 4 ⟨0,0,0,0,0,0,0,54⟩ hu
                  (mul (mul (raise 6 v4) (mul (raise 3 v5) (raise 3 v10))) (mul (mul v14 (raise 7 t16)) (mul (raise 18 t18) (raise 23 t20)))) (by decide) rfl
            · rcases c14 with t21|t21
              · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
                    (mul (mul (raise 6 v5) v10) (mul t17 (raise 5 t21))) (by decide) rfl
              · rcases c13 with t22|t22
                · exact finish 33 ⟨0,0,0,0,0,0,0,417⟩ hu
                      (mul (mul (raise 15 v4) (mul (raise 44 v5) (raise 40 v10))) (mul (mul (raise 60 v14) (raise 45 t18)) (mul (raise 71 t20) (raise 67 t22)))) (by decide) rfl
                · exact finish 7 ⟨0,0,0,0,0,0,0,78⟩ hu
                      (mul (mul (raise 3 v4) (mul (raise 6 t17) (raise 9 t18))) (mul (raise 17 t20) (mul (raise 12 t21) (raise 7 t22)))) (by decide) rfl
          · rcases c0 with t20|t20
            · exact finish 8 ⟨0,0,0,0,0,0,0,152⟩ hu
                  (mul (mul (raise 7 v2) (mul (raise 14 v5) (raise 2 v9))) (mul (mul (raise 25 t16) (raise 17 t18)) (mul (raise 5 t19) (raise 35 t20)))) (by decide) rfl
            · rcases c14 with t21|t21
              · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
                    (mul (mul (raise 6 v5) v10) (mul t17 (raise 5 t21))) (by decide) rfl
              · exact finish 7 ⟨0,0,0,0,0,0,0,107⟩ hu
                    (mul (mul (raise 14 v2) (mul v14 (raise 6 t17))) (mul (mul (raise 9 t18) (raise 3 t19)) (mul (raise 17 t20) (raise 9 t21)))) (by decide) rfl
        · rcases c4 with t19|t19|t19|t19|t19|t19
          · exact finish 2 ⟨0,0,0,0,0,0,0,38⟩ hu
                (mul (mul (raise 2 v1) (mul (raise 5 v2) (raise 4 v5))) (mul (raise 8 t16) (mul (raise 10 t18) (raise 5 t19)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,14⟩ hu
                (mul (mul v1 (raise 2 v5)) (mul (raise 4 t16) (mul (raise 5 t18) (raise 5 t19)))) (by decide) rfl
          · rcases c0 with t20|t20
            · exact finish 2 ⟨0,0,0,0,0,0,0,33⟩ hu
                  (mul (mul (raise 2 v1) (raise 4 v5)) (mul (raise 8 t16) (mul (raise 5 t19) (raise 10 t20)))) (by decide) rfl
            · exact finish 2 ⟨0,0,0,0,0,0,0,25⟩ hu
                  (mul (mul (raise 4 v2) (raise 2 v14)) (mul (raise 6 t17) (mul (raise 3 t19) (raise 4 t20)))) (by decide) rfl
          · rcases c5 with t20|t20|t20|t20|t20|t20
            · rcases c10 with t21|t21|t21|t21|t21|t21|t21|t21|t21|t21
              · rcases c14 with t22|t22
                · exact finish 2 ⟨0,0,0,0,0,0,0,37⟩ hu
                      (mul (mul (raise 3 v2) (mul (raise 10 v5) (raise 4 t18))) (mul t20 (mul (raise 2 t21) (raise 6 t22)))) (by decide) rfl
                · exact finish 2 ⟨0,0,0,0,0,0,0,33⟩ hu
                      (mul (mul (raise 5 v2) (mul (raise 2 v5) (raise 4 t19))) (mul t20 (mul (raise 6 t21) (raise 2 t22)))) (by decide) rfl
              · rcases c14 with t22|t22
                · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
                      (mul (mul (raise 6 v5) v10) (mul t17 (raise 5 t22))) (by decide) rfl
                · exact finish 3 ⟨0,0,0,0,0,0,0,34⟩ hu
                      (mul (mul (raise 2 v2) (mul v5 (raise 3 v14))) (mul (mul (raise 6 t17) (raise 7 t18)) (mul (raise 7 t21) (raise 2 t22)))) (by decide) rfl
              · rcases c0 with t22|t22
                · exact finish 5 ⟨0,0,0,0,0,0,0,15⟩ hu
                      (mul (mul v5 (mul (raise 9 v9) (raise 21 t16))) (mul (mul (raise 6 t19) (raise 7 t20)) (mul (raise 13 t21) (raise 27 t22)))) (by decide) rfl
                · rcases c14 with t23|t23
                  · exact finish 2 ⟨0,0,0,0,0,0,0,39⟩ hu
                        (mul (mul (raise 3 v2) (raise 10 v5)) (mul t20 (mul (raise 4 t21) (raise 6 t23)))) (by decide) rfl
                  · exact finish 2 ⟨0,0,0,0,0,0,0,21⟩ hu
                        (mul (mul v2 (mul (raise 2 t19) t20)) (mul (raise 2 t21) (mul (raise 6 t22) (raise 4 t23)))) (by decide) rfl
              · rcases c0 with t22|t22
                · exact finish 6 ⟨0,0,0,0,0,0,0,79⟩ hu
                      (mul (mul (raise 4 v1) (mul (raise 11 v5) t17)) (mul (mul (raise 4 t18) t20) (mul (raise 26 t21) (raise 29 t22)))) (by decide) rfl
                · rcases c14 with t23|t23
                  · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
                        (mul (mul (raise 6 v5) v10) (mul t17 (raise 5 t23))) (by decide) rfl
                  · exact finish 24 ⟨0,0,0,0,0,0,0,234⟩ hu
                        (mul (mul (raise 3 v5) (mul (raise 4 v14) (raise 40 t18))) (mul (mul (raise 10 t20) (raise 23 t21)) (mul (raise 71 t22) (raise 49 t23)))) (by decide) rfl
              · exact finish 4 ⟨0,0,0,0,0,0,0,57⟩ hu
                    (mul (mul (raise 3 v2) (mul (raise 6 v5) (raise 2 v9))) (mul (mul (raise 22 t16) (raise 10 t19)) (mul (raise 3 t20) (raise 16 t21)))) (by decide) rfl
              · exact finish 1 ⟨0,0,0,0,0,0,0,14⟩ hu
                    (mul (mul v1 (raise 2 v5)) (mul (raise 4 t16) (mul (raise 5 t18) (raise 5 t21)))) (by decide) rfl
              · rcases c0 with t22|t22
                · exact finish 3 ⟨0,0,0,0,0,0,0,28⟩ hu
                      (mul (mul (raise 5 v5) (mul v9 (raise 8 t16))) (mul (mul (raise 7 t18) (raise 4 t19)) (mul (raise 4 t21) (raise 16 t22)))) (by decide) rfl
                · rcases c14 with t23|t23
                  · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
                        (mul (mul (raise 6 v5) v10) (mul t17 (raise 5 t23))) (by decide) rfl
                  · exact finish 3 ⟨0,0,0,0,0,0,0,30⟩ hu
                        (mul (mul v5 (mul v14 (raise 5 t18))) (mul (mul t19 (raise 2 t21)) (mul (raise 8 t22) (raise 6 t23)))) (by decide) rfl
              · exact finish 1 ⟨0,0,0,0,0,0,0,17⟩ hu
                    (mul (mul v2 (mul (raise 3 v5) v14)) (mul (mul t18 t19) (mul t20 (raise 2 t21)))) (by decide) rfl
              · rcases c0 with t22|t22
                · rcases c9 with t23|t23|t23|t23|t23|t23|t23|t23|t23|t23
                  · exact finish 14 ⟨0,0,0,0,0,0,0,269⟩ hu
                        (mul (mul (raise 46 v2) (mul (raise 28 v5) (raise 2 v10))) (mul (mul (raise 2 t18) (raise 34 t19)) (mul (raise 12 t21) (raise 47 t23)))) (by decide) rfl
                  · exact finish 6 ⟨0,0,0,0,0,0,0,96⟩ hu
                        (mul (mul (raise 16 v5) (mul (raise 4 v14) (raise 20 t18))) (mul (mul t19 (raise 2 t21)) (mul (raise 14 t22) (raise 15 t23)))) (by decide) rfl
                  · exact finish 6 ⟨0,0,0,0,0,0,0,71⟩ hu
                        (mul (mul (raise 13 v2) (mul (raise 7 v5) (raise 5 v9))) (mul (mul (raise 31 t16) (raise 2 t19)) (mul (raise 11 t21) (raise 26 t23)))) (by decide) rfl
                  · exact finish 6 ⟨0,0,0,0,0,0,0,79⟩ hu
                        (mul (mul (raise 5 v1) (mul (raise 11 v5) t17)) (mul (mul (raise 3 t18) t21) (mul (raise 28 t22) (raise 27 t23)))) (by decide) rfl
                  · exact finish 6 ⟨0,0,0,0,0,0,0,98⟩ hu
                        (mul (mul v2 (mul (raise 12 v5) (raise 2 t15))) (mul (mul (raise 38 t16) (raise 14 t19)) (mul (raise 4 t21) (raise 21 t23)))) (by decide) rfl
                  · exact finish 1 ⟨0,0,0,0,0,0,0,14⟩ hu
                        (mul (mul v1 (raise 2 v5)) (mul (raise 4 t16) (mul (raise 5 t18) (raise 5 t23)))) (by decide) rfl
                  · exact finish 7 ⟨0,0,0,0,0,0,0,66⟩ hu
                        (mul (mul (raise 15 v5) (mul v14 (raise 16 t16))) (mul (mul (raise 15 t18) (raise 9 t19)) (mul (raise 32 t22) (raise 6 t23)))) (by decide) rfl
                  · exact finish 8 ⟨0,0,0,0,0,0,0,70⟩ hu
                        (mul (mul (raise 22 v5) (mul (raise 6 v14) (raise 2 t15))) (mul (mul (raise 23 t16) (raise 13 t19)) (mul (raise 11 t21) (raise 11 t23)))) (by decide) rfl
                  · exact finish 1 ⟨0,0,0,0,0,0,0,2⟩ hu
                        (mul (mul (raise 5 t16) (raise 2 t17)) (mul t19 (mul (raise 5 t22) t23))) (by decide) rfl
                  · exact finish 1 ⟨0,0,0,0,0,0,0,0⟩ hu
                        (mul (mul (raise 9 t16) (mul (raise 2 t17) t19)) (mul (raise 2 t21) (mul t22 t23))) (by decide) rfl
                · exact finish 7 ⟨0,0,0,0,0,0,0,60⟩ hu
                      (mul (mul (raise 16 v2) (mul (raise 9 v5) (raise 5 v9))) (mul (mul (raise 27 t18) (raise 4 t19)) (mul (raise 12 t21) (raise 32 t22)))) (by decide) rfl
              · exact finish 2 ⟨0,0,0,0,0,0,0,19⟩ hu
                    (mul (mul v5 (mul (raise 7 t15) (raise 20 t16))) (mul (mul (raise 3 t17) t18) (mul t19 (raise 5 t21)))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,0,0,0,9⟩ hu
                  (mul (mul v1 (raise 2 v5)) (mul (raise 4 t16) (mul (raise 5 t18) (raise 5 t20)))) (by decide) rfl
            · rcases c0 with t21|t21
              · exact finish 3 ⟨0,0,0,0,0,0,0,28⟩ hu
                    (mul (mul v5 (mul v9 (raise 16 t16))) (mul (mul (raise 4 t17) (raise 3 t18)) (mul (raise 4 t20) (raise 16 t21)))) (by decide) rfl
              · rcases c14 with t22|t22
                · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
                      (mul (mul (raise 6 v5) v10) (mul t17 (raise 5 t22))) (by decide) rfl
                · exact finish 12 ⟨0,0,0,0,0,0,0,133⟩ hu
                      (mul (mul v10 (mul (raise 4 v14) (raise 4 t17))) (mul (mul (raise 7 t18) (raise 7 t20)) (mul (raise 40 t21) (raise 24 t22)))) (by decide) rfl
            · rcases c13 with t21|t21
              · exact finish 18 ⟨0,0,0,0,0,0,0,137⟩ hu
                    (mul (mul (raise 33 v1) (mul (raise 11 v5) (raise 20 v11))) (mul (mul (raise 30 v14) (raise 82 t16)) (mul (raise 10 t20) (raise 55 t21)))) (by decide) rfl
              · rcases c14 with t22|t22
                · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
                      (mul (mul (raise 6 v5) v10) (mul t17 (raise 5 t22))) (by decide) rfl
                · rcases c0 with t23|t23
                  · exact finish 1 ⟨0,0,0,0,0,0,0,10⟩ hu
                        (mul (mul (raise 2 t15) (raise 5 t16)) (mul (raise 2 t17) (mul t20 (raise 5 t23)))) (by decide) rfl
                  · exact finish 8 ⟨0,0,0,0,0,0,0,90⟩ hu
                        (mul (mul (raise 6 t15) (mul (raise 6 t17) (raise 3 t20))) (mul (raise 5 t21) (mul (raise 15 t22) (raise 25 t23)))) (by decide) rfl
            · rcases c0 with t21|t21
              · exact finish 3 ⟨0,0,0,0,0,0,0,48⟩ hu
                    (mul (mul (raise 8 v2) (mul (raise 5 v5) v9)) (mul (mul (raise 4 t16) (raise 15 t18)) (mul (raise 4 t20) (raise 8 t21)))) (by decide) rfl
              · rcases c14 with t22|t22
                · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
                      (mul (mul (raise 6 v5) v10) (mul t17 (raise 5 t22))) (by decide) rfl
                · exact finish 2 ⟨0,0,0,0,0,0,0,29⟩ hu
                      (mul (mul (raise 6 v2) (mul v5 t17)) (mul (mul (raise 8 t18) (raise 2 t20)) (mul (raise 3 t21) (raise 2 t22)))) (by decide) rfl
            · exact finish 9 ⟨0,0,0,0,0,0,0,152⟩ hu
                  (mul (mul (raise 3 v3) (mul (raise 14 v5) (raise 15 v14))) (mul (mul t15 (raise 19 t17)) (mul (raise 11 t18) (raise 10 t20)))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,0,0,0,41⟩ hu
                (mul (mul (raise 10 v2) (mul (raise 2 v5) (raise 2 v10))) (mul (raise 2 t17) (mul (raise 10 t18) (raise 5 t19)))) (by decide) rfl
          · rcases c14 with t20|t20
            · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
                  (mul (mul (raise 6 v5) v10) (mul t17 (raise 5 t20))) (by decide) rfl
            · exact finish 3 ⟨0,0,0,0,0,0,0,34⟩ hu
                  (mul (mul (raise 2 v2) (mul v5 (raise 3 v14))) (mul (mul (raise 6 t17) (raise 7 t18)) (mul (raise 7 t19) (raise 2 t20)))) (by decide) rfl
        · rcases c0 with t19|t19
          · exact finish 1 ⟨0,0,0,0,0,0,0,14⟩ hu
                (mul (mul v1 (raise 2 v5)) (mul (raise 4 t16) (mul (raise 5 t18) (raise 5 t19)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,11⟩ hu
                (mul (mul (raise 2 v2) v14) (mul (raise 3 t17) (mul (raise 3 t18) (raise 2 t19)))) (by decide) rfl
      · rcases c12 with t18|t18
        · exact finish 1 ⟨0,0,0,0,0,0,0,25⟩ hu
              (mul (mul v1 v5) (mul (raise 5 t17) t18)) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,29⟩ hu
              (mul (mul v1 (raise 2 v5)) (mul (raise 4 t16) (raise 5 t18))) (by decide) rfl
      · rcases c14 with t18|t18
        · exact finish 1 ⟨0,0,0,0,0,0,0,20⟩ hu
              (mul (mul (raise 7 v5) v10) (mul t17 (raise 5 t18))) (by decide) rfl
        · exact finish 3 ⟨0,0,0,0,0,0,0,2⟩ hu
              (mul (mul (raise 4 v9) (mul (raise 3 v14) (raise 4 t15))) (mul (raise 21 t16) (mul (raise 18 t17) (raise 5 t18)))) (by decide) rfl
      · exact finish 3 ⟨0,0,0,0,0,0,0,64⟩ hu
            (mul (mul (raise 21 v5) v6) (mul (raise 14 v10) (raise 35 t17))) (by decide) rfl
    · exact finish 1 ⟨0,0,0,0,0,0,0,38⟩ hu
          (mul (mul v1 (raise 5 v3)) (mul (raise 6 v5) (mul (raise 4 v13) (raise 9 t16)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_c_sc1 {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v1 : X ≤ a^2*2)
    (v2 : R ≤ b^2*2)
    (v3 : H ≤ a*D)
    (v4 : H^3 ≤ a*D*E)
    (v5 : X*R*2^2 ≤ a*D*E)
    (v6 : a^8*b^43 ≤ H^20*E^20)
    (v9 : a*b ≤ E)
    (v10 : 2^3 ≤ a)
    (v11 : 2^2 ≤ D)
    (v13 : a*D*E ≤ R^2*2)
    (v14 : R^2*H^2*E ≤ a*b^6*D*2^9)
    (c0 : R ≤ a*b*2^3 ∨
      X^2 ≤ a*b*2^3)
    (c1 : X ≤ D^2*2 ∨
      H ≤ D^2*2)
    (c2 : X ≤ b*2 ∨
      R ≤ b*2)
    (c3 : X ≤ a*2^2 ∨
      X ≤ D*2^2 ∨
      H ≤ a*2^2 ∨
      H ≤ D*2^2)
    (c4 : R ≤ D^2*2^3 ∨
      R ≤ b*D*2^3 ∨
      H^2 ≤ D^2*2^3 ∨
      H^2 ≤ b*D*2^3 ∨
      X^2 ≤ D^2*2^3 ∨
      X^2 ≤ b*D*2^3)
    (c5 : R ≤ D^4*2^4 ∨
      R ≤ b*D*2^4 ∨
      H^3 ≤ D^4*2^4 ∨
      H^3 ≤ b*D*2^4 ∨
      X^3 ≤ D^4*2^4 ∨
      X^3 ≤ b*D*2^4)
    (c6 : H^2 ≤ E*2^7 ∨
      H^8 ≤ a^2*D^2*E^3*2^2 ∨
      H^8 ≤ a^5*D^5*2^5)
    (c9 : X^2 ≤ a^2*2^3 ∨
      X^2 ≤ b*D*2^3 ∨
      X*H ≤ a^2*2^3 ∨
      X*H ≤ b*D*2^3 ∨
      R ≤ a^2*2^3 ∨
      R ≤ b*D*2^3 ∨
      X^3 ≤ D^4*2^11 ∨
      X^3*D^2 ≤ a^4*2^11 ∨
      H^3 ≤ D^4*2^11 ∨
      D^2*H^3 ≤ a^4*2^11)
    (c10 : X^2 ≤ a^2*2^3 ∨
      X^2 ≤ b*D*2^3 ∨
      X*H ≤ a^2*2^3 ∨
      X*H ≤ b*D*2^3 ∨
      R ≤ a^2*2^3 ∨
      R ≤ b*D*2^3 ∨
      X^2 ≤ D^3*2^5 ∨
      X^2*D ≤ a^2*2^5 ∨
      R^2 ≤ X^2*D^3*2^5 ∨
      R^2*D ≤ a^2*X^2*2^5)
    (c12 : b*R ≤ a*D*E*2 ∨
      R*H ≤ a*b*D*2^2)
    (c13 : b^2*R ≤ a*D*E*2^4 ∨
      R*H^2*E ≤ a*b^4*D*2^7)
    (c14 : H*E ≤ b^2*2^7 ∨
      R^3*H ≤ a^2*b^2*D^2*E*2^6)
    (c15 : b*X*R ≤ a^2*D*E*2^2 ∨
      X*R*H ≤ a*b^2*D*2^3 ∨
      b ≤ a*2^2 ∨
      H*E ≤ b^2*2^4) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*(D*a)^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_c_sc1_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v1 v2 v3 v4 v5 v6 v9 v10 v11 v13 v14 c0 c1 c2 c3 c4 c5 c6 c9 c10 c12 c13 c14 c15
  rw [show 2^40*a^2*b^9*E^2*(D*a)^7 = 2^40*a^9*b^9*E^2*D^7 by ring]
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 4000000 in
private lemma tail_c_sc2_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v2 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨1,0,0,0,1,0,0,0⟩)
    (v4 : cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨1,0,0,0,1,0,1,0⟩)
    (v5 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨1,0,0,0,1,0,1,0⟩)
    (v9 : cmp u ⟨1,1,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,0⟩)
    (v10 : cmp u ⟨0,0,0,0,0,0,0,3⟩ ⟨1,0,0,0,0,0,0,0⟩)
    (v11 : cmp u ⟨0,0,0,0,0,0,0,2⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v12 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨1,0,0,0,1,0,1,0⟩)
    (v13 : cmp u ⟨1,0,0,0,1,0,1,0⟩ ⟨0,0,0,3,0,0,0,1⟩)
    (c0 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,1,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨1,1,0,0,0,0,0,3⟩)
    (c1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩)
    (c2 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    (c3 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨1,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,2⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨1,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,2⟩)
    (c5 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,4⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨0,0,0,0,4,0,0,4⟩ ∨
      cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨0,1,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,4⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,1,0,0,1,0,0,4⟩)
    (c6 : cmp u ⟨0,0,0,0,0,2,0,0⟩ ⟨0,0,0,0,0,0,1,7⟩ ∨
      cmp u ⟨0,0,0,0,0,8,0,0⟩ ⟨2,0,0,0,2,0,3,2⟩ ∨
      cmp u ⟨0,0,0,0,0,8,0,0⟩ ⟨5,0,0,0,5,0,0,5⟩)
    (c7 : cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨0,1,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,1,0,0,1,0,0⟩ ⟨2,0,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,1,0,0,1,0,0⟩ ⟨0,1,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,1,0,1,0,0,0⟩ ⟨2,0,0,0,0,0,0,0⟩)
    (c12 : cmp u ⟨0,1,0,2,0,0,0,0⟩ ⟨1,0,0,0,1,0,1,1⟩ ∨
      cmp u ⟨0,0,0,2,0,1,0,0⟩ ⟨1,3,0,0,1,0,0,3⟩)
    (c15 : cmp u ⟨0,1,1,2,0,0,0,0⟩ ⟨2,0,0,0,1,0,1,2⟩ ∨
      cmp u ⟨0,0,1,2,0,1,0,0⟩ ⟨1,4,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,1,0,0,0,0,0,0⟩ ⟨1,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,0,0,0,0,1,1,0⟩ ⟨0,4,0,0,0,0,0,5⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨9,9,0,0,7,0,2,40⟩ := by
  rcases c1 with t15|t15
  · rcases c2 with t16|t16
    · rcases c12 with t17|t17
      · rcases c3 with t18|t18|t18|t18
        · exact finish 1 ⟨0,0,0,0,0,0,0,26⟩ hu
              (mul (mul (raise 3 v2) (raise 5 v3)) (mul (raise 5 t16) (mul (raise 2 t17) (raise 2 t18)))) (by decide) rfl
        · rcases c15 with t19|t19|t19|t19
          · exact finish 1 ⟨0,0,0,0,0,0,0,28⟩ hu
                (mul (mul (raise 3 v2) (raise 5 v3)) (mul (raise 5 t16) (raise 2 t19))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,0,0,0,59⟩ hu
                (mul (mul v1 (mul (raise 7 v3) (raise 2 v10))) (mul (raise 10 t16) (mul (raise 4 t17) (raise 3 t19)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,24⟩ hu
                (mul (mul (raise 3 v2) (raise 5 v3)) (mul (raise 7 t16) (mul (raise 2 t17) (raise 2 t19)))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,0,0,0,50⟩ hu
                (mul (mul v1 (mul (raise 7 v3) (raise 2 v10))) (mul (raise 13 t16) (mul (raise 7 t17) (raise 3 t19)))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,26⟩ hu
              (mul (mul (raise 3 v2) (mul v3 (raise 2 v10))) (mul (mul (raise 2 t15) (raise 5 t16)) (mul (raise 2 t17) (raise 4 t18)))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,27⟩ hu
              (mul (mul (raise 2 v1) (mul (raise 3 v2) (raise 3 v10))) (mul (raise 5 t16) (mul (raise 2 t17) (raise 5 t18)))) (by decide) rfl
      · rcases c3 with t18|t18|t18|t18
        · exact finish 6 ⟨0,0,0,0,0,0,0,147⟩ hu
              (mul (mul (raise 13 v3) (mul (raise 2 v4) (raise 10 v12))) (mul (mul (raise 3 t15) (raise 21 t16)) (mul (raise 11 t17) (raise 18 t18)))) (by decide) rfl
        · rcases c6 with t19|t19|t19
          · exact finish 2 ⟨0,0,0,0,0,0,0,38⟩ hu
                (mul (mul (raise 5 v1) (mul v4 (raise 2 v12))) (mul (mul (raise 3 t16) (raise 5 t17)) (mul (raise 6 t18) t19))) (by decide) rfl
          · rcases c0 with t20|t20
            · exact finish 3 ⟨0,0,0,0,0,0,0,64⟩ hu
                  (mul (mul (raise 7 v1) (mul (raise 3 v12) (raise 5 t16))) (mul (mul (raise 7 t17) (raise 9 t18)) (mul t19 t20))) (by decide) rfl
            · exact finish 6 ⟨0,0,0,0,0,0,0,159⟩ hu
                  (mul (mul (raise 5 v3) (mul (raise 4 v4) (raise 9 v10))) (mul (mul (raise 8 v12) (raise 13 t17)) (mul (raise 12 t18) (raise 15 t20)))) (by decide) rfl
          · exact finish 16 ⟨0,0,0,0,0,0,0,445⟩ hu
                (mul (mul (raise 19 v1) (mul (raise 15 v10) (raise 32 v12))) (mul (mul (raise 72 t16) (raise 24 t17)) (mul (raise 21 t18) (raise 7 t19)))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,0,0,92⟩ hu
              (mul (mul (raise 3 v1) (mul (raise 2 v10) (raise 8 v12))) (mul (mul (raise 7 t15) (raise 18 t16)) (mul (raise 6 t17) (raise 14 t18)))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,0,0,0,46⟩ hu
              (mul (mul (raise 5 v1) (mul v10 (raise 4 v12))) (mul (raise 9 t16) (mul (raise 3 t17) (raise 7 t18)))) (by decide) rfl
    · exact finish 6 ⟨0,0,0,0,0,0,0,182⟩ hu
          (mul (mul (raise 14 v0) (mul (raise 25 v1) (raise 10 v4))) (mul (mul (raise 2 v5) (raise 6 v10)) (mul (raise 15 t15) (raise 40 t16)))) (by decide) rfl
  · rcases c2 with t16|t16
    · rcases c12 with t17|t17
      · rcases c3 with t18|t18|t18|t18
        · exact finish 1 ⟨0,0,0,0,0,0,0,26⟩ hu
              (mul (mul (raise 3 v2) (raise 5 v3)) (mul (raise 5 t16) (mul (raise 2 t17) (raise 2 t18)))) (by decide) rfl
        · rcases c15 with t19|t19|t19|t19
          · exact finish 1 ⟨0,0,0,0,0,0,0,28⟩ hu
                (mul (mul (raise 3 v2) (raise 5 v3)) (mul (raise 5 t16) (raise 2 t19))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,0,0,0,59⟩ hu
                (mul (mul v1 (mul (raise 7 v3) (raise 2 v10))) (mul (raise 10 t16) (mul (raise 4 t17) (raise 3 t19)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,24⟩ hu
                (mul (mul (raise 3 v2) (raise 5 v3)) (mul (raise 7 t16) (mul (raise 2 t17) (raise 2 t19)))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,0,0,0,50⟩ hu
                (mul (mul v1 (mul (raise 7 v3) (raise 2 v10))) (mul (raise 13 t16) (mul (raise 7 t17) (raise 3 t19)))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,22⟩ hu
              (mul (mul (raise 2 v1) (mul (raise 3 v2) v3)) (mul (mul (raise 2 t15) (raise 5 t16)) (mul (raise 2 t17) (raise 2 t18)))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,27⟩ hu
              (mul (mul (raise 2 v1) (mul (raise 3 v2) (raise 3 v10))) (mul (raise 5 t16) (mul (raise 2 t17) (raise 5 t18)))) (by decide) rfl
      · rcases c3 with t18|t18|t18|t18
        · exact finish 6 ⟨0,0,0,0,0,0,0,147⟩ hu
              (mul (mul (raise 14 v3) (mul v4 (raise 11 v12))) (mul (mul (raise 3 t15) (raise 24 t16)) (mul (raise 10 t17) (raise 18 t18)))) (by decide) rfl
        · rcases c6 with t19|t19|t19
          · exact finish 2 ⟨0,0,0,0,0,0,0,38⟩ hu
                (mul (mul (raise 5 v1) (mul v4 (raise 2 v12))) (mul (mul (raise 3 t16) (raise 5 t17)) (mul (raise 6 t18) t19))) (by decide) rfl
          · rcases c0 with t20|t20
            · exact finish 3 ⟨0,0,0,0,0,0,0,64⟩ hu
                  (mul (mul (raise 7 v1) (mul (raise 3 v12) (raise 5 t16))) (mul (mul (raise 7 t17) (raise 9 t18)) (mul t19 t20))) (by decide) rfl
            · exact finish 6 ⟨0,0,0,0,0,0,0,159⟩ hu
                  (mul (mul (raise 5 v3) (mul (raise 4 v4) (raise 9 v10))) (mul (mul (raise 8 v12) (raise 13 t17)) (mul (raise 12 t18) (raise 15 t20)))) (by decide) rfl
          · exact finish 16 ⟨0,0,0,0,0,0,0,445⟩ hu
                (mul (mul (raise 19 v1) (mul (raise 15 v10) (raise 32 v12))) (mul (mul (raise 72 t16) (raise 24 t17)) (mul (raise 21 t18) (raise 7 t19)))) (by decide) rfl
        · rcases c5 with t19|t19|t19|t19|t19|t19
          · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
                (mul (mul v1 (mul (raise 2 v12) (raise 6 t16))) (mul t17 (mul (raise 4 t18) t19))) (by decide) rfl
          · exact finish 3 ⟨0,0,0,0,0,0,0,51⟩ hu
                (mul (mul (raise 5 v1) (mul (raise 6 v12) (raise 4 t15))) (mul (mul (raise 16 t16) (raise 2 t17)) (mul (raise 9 t18) (raise 5 t19)))) (by decide) rfl
          · rcases c0 with t20|t20
            · exact finish 1 ⟨0,0,0,0,0,0,0,21⟩ hu
                  (mul (mul (raise 2 v1) (mul (raise 2 v12) (raise 5 t16))) (mul (mul t17 t18) (mul t19 t20))) (by decide) rfl
            · exact finish 8 ⟨0,0,0,0,0,0,0,217⟩ hu
                  (mul (mul (raise 17 v10) (mul (raise 16 v12) (raise 16 t16))) (mul (mul (raise 12 t17) (raise 7 t18)) (mul (raise 7 t19) (raise 20 t20)))) (by decide) rfl
          · rcases c7 with t20|t20|t20|t20|t20|t20|t20
            · exact finish 6 ⟨0,0,0,0,0,0,0,193⟩ hu
                  (mul (mul (raise 11 v10) (mul (raise 14 v11) (raise 12 v12))) (mul (mul (raise 20 t16) (raise 9 t17)) (mul (raise 7 t19) (raise 11 t20)))) (by decide) rfl
            · exact finish 6 ⟨0,0,0,0,0,0,0,180⟩ hu
                  (mul (mul (raise 8 v1) (mul (raise 17 v10) (raise 12 v12))) (mul (mul (raise 6 t16) (raise 9 t17)) (mul (raise 7 t19) (raise 14 t20)))) (by decide) rfl
            · exact finish 4 ⟨0,0,0,0,0,0,0,114⟩ hu
                  (mul (mul (raise 13 v11) (mul (raise 8 v12) (raise 17 t16))) (mul (raise 6 t17) (mul t19 (raise 11 t20)))) (by decide) rfl
            · exact finish 4 ⟨0,0,0,0,0,0,0,92⟩ hu
                  (mul (mul (raise 11 v1) (mul (raise 2 v11) (raise 8 v12))) (mul (mul (raise 6 t16) (raise 6 t17)) (mul t19 (raise 11 t20)))) (by decide) rfl
            · exact finish 8 ⟨0,0,0,0,0,0,0,228⟩ hu
                  (mul (mul (raise 11 v10) (mul (raise 26 v11) (raise 16 v12))) (mul (mul (raise 56 t16) t17) (mul (raise 13 t19) (raise 22 t20)))) (by decide) rfl
            · exact finish 7 ⟨0,0,0,0,0,0,0,161⟩ hu
                  (mul (mul (raise 22 v1) (mul (raise 9 v11) (raise 14 v12))) (mul (mul (raise 27 t16) (raise 5 t17)) (mul (raise 10 t19) (raise 11 t20)))) (by decide) rfl
            · exact finish 4 ⟨0,0,0,0,0,0,0,114⟩ hu
                  (mul (mul (raise 2 v11) (mul (raise 8 v12) (raise 11 t15))) (mul (mul (raise 17 t16) (raise 6 t17)) (mul t19 (raise 11 t20)))) (by decide) rfl
          · exact finish 30 ⟨0,0,0,0,0,0,0,813⟩ hu
                (mul (mul v4 (mul (raise 63 v10) (raise 59 v12))) (mul (mul (raise 132 t16) (raise 46 t17)) (mul (raise 101 t18) (raise 26 t19)))) (by decide) rfl
          · exact finish 18 ⟨0,0,0,0,0,0,0,651⟩ hu
                (mul (mul (raise 8 v3) (mul (raise 13 v4) (raise 75 v10))) (mul (mul (raise 23 v12) (raise 40 t17)) (mul (raise 3 t18) (raise 42 t19)))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,0,0,0,46⟩ hu
              (mul (mul (raise 5 v1) (mul v10 (raise 4 v12))) (mul (raise 9 t16) (mul (raise 3 t17) (raise 7 t18)))) (by decide) rfl
    · exact finish 3 ⟨0,0,0,0,0,0,0,50⟩ hu
          (mul (mul (raise 3 v0) (mul (raise 21 v1) v4)) (mul (mul (raise 9 v9) (raise 4 v13)) (mul (raise 12 t15) (raise 33 t16)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_c_sc2 {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v0 : a ≤ b)
    (v1 : X ≤ a^2*2)
    (v2 : R ≤ b^2*2)
    (v3 : H ≤ a*D)
    (v4 : H^3 ≤ a*D*E)
    (v5 : X*R*2^2 ≤ a*D*E)
    (v9 : a*b ≤ E)
    (v10 : 2^3 ≤ a)
    (v11 : 2^2 ≤ D)
    (v12 : R^2 ≤ a*D*E)
    (v13 : a*D*E ≤ R^3*2)
    (c0 : R ≤ a*b*2^3 ∨
      X^2 ≤ a*b*2^3)
    (c1 : X ≤ D^2*2 ∨
      H ≤ D^2*2)
    (c2 : X ≤ b*2 ∨
      R ≤ b*2)
    (c3 : X ≤ a*2^2 ∨
      X ≤ D*2^2 ∨
      H ≤ a*2^2 ∨
      H ≤ D*2^2)
    (c5 : R ≤ D^4*2^4 ∨
      R ≤ b*D*2^4 ∨
      H^3 ≤ D^4*2^4 ∨
      H^3 ≤ b*D*2^4 ∨
      X^3 ≤ D^4*2^4 ∨
      X^3 ≤ b*D*2^4)
    (c6 : H^2 ≤ E*2^7 ∨
      H^8 ≤ a^2*D^2*E^3*2^2 ∨
      H^8 ≤ a^5*D^5*2^5)
    (c7 : X^2 ≤ a^2*2^3 ∨
      X^2 ≤ b*D*2^3 ∨
      X*H ≤ a^2*2^3 ∨
      X*H ≤ b*D*2^3 ∨
      R ≤ a^2*2^3 ∨
      R ≤ b*D*2^3 ∨
      X*D ≤ a^2)
    (c12 : b*R^2 ≤ a*D*E*2 ∨
      R^2*H ≤ a*b^3*D*2^3)
    (c15 : b*X*R^2 ≤ a^2*D*E*2^2 ∨
      X*R^2*H ≤ a*b^4*D*2^4 ∨
      b ≤ a*2^2 ∨
      H*E ≤ b^4*2^5) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*(D*a)^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_c_sc2_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v0 v1 v2 v3 v4 v5 v9 v10 v11 v12 v13 c0 c1 c2 c3 c5 c6 c7 c12 c15
  rw [show 2^40*a^2*b^9*E^2*(D*a)^7 = 2^40*a^9*b^9*E^2*D^7 by ring]
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 4000000 in
private lemma tail_c_sc3_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v2 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨1,0,0,0,1,0,0,0⟩)
    (v4 : cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨1,0,0,0,1,0,1,0⟩)
    (v5 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨1,0,0,0,1,0,1,0⟩)
    (v10 : cmp u ⟨0,0,0,0,0,0,0,3⟩ ⟨1,0,0,0,0,0,0,0⟩)
    (v11 : cmp u ⟨0,0,0,0,0,0,0,2⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v12 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨1,0,0,0,1,0,1,0⟩)
    (v13 : cmp u ⟨0,9,0,0,0,0,0,0⟩ ⟨0,0,0,7,0,0,0,0⟩)
    (c1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩)
    (c2 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨9,9,0,0,7,0,2,40⟩ := by
  rcases c1 with t14|t14
  · rcases c2 with t15|t15
    · exact finish 1 ⟨0,0,0,0,0,0,0,38⟩ hu
          (mul (mul v2 (raise 5 v3)) (mul (raise 2 v10) (mul (raise 2 v12) (raise 7 t15)))) (by decide) rfl
    · exact finish 6 ⟨0,0,0,0,0,0,0,182⟩ hu
          (mul (mul (raise 14 v0) (mul (raise 25 v1) (raise 10 v4))) (mul (mul (raise 2 v5) (raise 6 v10)) (mul (raise 15 t14) (raise 40 t15)))) (by decide) rfl
  · rcases c2 with t15|t15
    · exact finish 1 ⟨0,0,0,0,0,0,0,38⟩ hu
          (mul (mul v2 (raise 5 v3)) (mul (raise 2 v10) (mul (raise 2 v12) (raise 7 t15)))) (by decide) rfl
    · exact finish 3 ⟨0,0,0,0,0,0,0,70⟩ hu
          (mul (mul (raise 19 v0) (mul (raise 20 v1) (raise 5 v4))) (mul (mul v5 (raise 15 v11)) (mul (raise 6 v13) (raise 62 t15)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_c_sc3 {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v0 : a ≤ b)
    (v1 : X ≤ a^2*2)
    (v2 : R ≤ b^2*2)
    (v3 : H ≤ a*D)
    (v4 : H^3 ≤ a*D*E)
    (v5 : X*R*2^2 ≤ a*D*E)
    (v10 : 2^3 ≤ a)
    (v11 : 2^2 ≤ D)
    (v12 : R^3 ≤ a*D*E)
    (v13 : b^9 ≤ R^7)
    (c1 : X ≤ D^2*2 ∨
      H ≤ D^2*2)
    (c2 : X ≤ b*2 ∨
      R ≤ b*2) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*(D*a)^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_c_sc3_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v0 v1 v2 v3 v4 v5 v10 v11 v12 v13 c1 c2
  rw [show 2^40*a^2*b^9*E^2*(D*a)^7 = 2^40*a^9*b^9*E^2*D^7 by ring]
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

end PairBudget

lemma SourceTiers.compare {q i j : ℕ} (hq : 7 ≤ q) (h : q^i ≤ 2*q^j) : i ≤ j := by
  by_contra! h'
  have hq0 : 0 < q := by omega
  have ht := Nat.pow_le_pow_right hq0 (show j+1 ≤ i by omega)
  rw [pow_succ] at ht
  linarith only [ht,h,Nat.mul_le_mul_left (q^j) hq,pow_pos hq0 j]

set_option maxHeartbeats 1600000 in
lemma SourceTiers.extra {a b q α β γ i j V E : ℕ}
    (pq : q.Prime) (hq : 7 ≤ q) (pa : a.Prime) (hab : a < b) (hb : 7 ≤ b)
    (hA : q^α ∣ row a) (hB : q^β ∣ row b) (ha : ¬a ∣ row b)
    (hv : 2 ≤ V) (hav : a ∣ V ∨ (a ∣ E ∧ ¬ a ∣ q)) (hbe : b ∣ E) (hh : q^γ ∣ V-1)
    (hz : q^γ*(V*E) = q^γ*q^i+(V-1)) (hhi : V*E ≤ 2*q^i)
    (h1 : (q^β)^j ≤ V*E) (h2 : V*E ≤ (q^β)^(j+1)*2) :
    b*q^α*(q^β)^j ≤ 4*a*V*E ∨ q^α*(q^β)^j*q^γ ≤ 4*V*(2*b^2)^j ∨
    b ≤ 4*a ∨ q^γ*E ≤ 8*(2*b^2)^j := by
  obtain ⟨L,hL⟩ := hh
  have hH := pow_pos pq.pos γ
  have hu : q^i+L=V*E := by
    apply Nat.eq_of_mul_eq_mul_left hH
    rw [mul_add,hz,← hL]
  have hl : q^γ*L ≤ V := by omega
  have hq1 : β*j ≤ i := by
    apply SourceTiers.compare hq
    rw [pow_mul]
    exact h1.trans hhi
  have hq2 : i ≤ β*(j+1) := by
    apply SourceTiers.compare hq
    rw [pow_mul,mul_comm 2]
    exact le_trans (show q^i ≤ V*E by omega) h2
  let K := q^(i-β*j)
  have hK : K*(q^β)^j=q^i := by
    unfold K
    rw [← pow_mul,← pow_add,Nat.sub_add_cancel hq1]
  have hd : K ∣ q^β := pow_dvd_pow q (show i-β*j ≤ β by rw [mul_add,mul_one] at hq2;omega)
  obtain ⟨M,hm⟩ := hB
  have hnL : ¬ a ∣ L := by
    intro h
    rcases hav with hav|⟨hae,haq⟩
    · have hd' : a ∣ V-1 := by rw [hL];exact dvd_mul_of_dvd_right h _
      exact pa.not_dvd_one (by simpa [show V-(V-1)=1 by omega] using Nat.dvd_sub hav hd')
    have hv' : a ∣ q^i+L := by rw [hu];exact dvd_mul_of_dvd_right hae _
    exact haq (pa.dvd_of_dvd_pow ((Nat.dvd_add_left h).mp hv'))
  have hnM : ¬ a ∣ M := fun h => ha (by rw [hm];exact dvd_mul_of_dvd_right h _)
  let F := L*M^j
  have hF : ¬a ∣ F := fun h =>
    (pa.dvd_mul.mp h).elim hnL (fun h' => hnM (pa.dvd_of_dvd_pow h'))
  have hbt : b ∣ K*(q^β)^j+L := by rw [hK,hu];exact dvd_mul_of_dvd_right hbe _
  have hbF : b ∣ K+F := SourceTiers.shift hm hbt
  have hF' : F*(q^β)^j*q^γ ≤ V*(2*b^2)^j := by
    have hb' : q^β*M ≤ 2*b^2 := hm.symm.trans_le (row_bound (by omega)).le
    unfold F
    have ht := Nat.mul_le_mul hl (Nat.pow_le_pow_left hb' j)
    rw [mul_pow] at ht
    linarith only [ht]
  have hi : K*(q^β)^j ≤ V*E := by omega
  rcases tail_ab_ck pq hq hab hA (show q^β ∣ row b from ⟨M,hm⟩) hd hF hbF with h|h|h|h
  · change b*q^α ≤ 4*a*K at h
    left;linarith only [Nat.mul_le_mul_right ((q^β)^j) h,Nat.mul_le_mul_left a hi]
  · right;left;linarith only [Nat.mul_le_mul_right ((q^β)^j*q^γ) h,hF']
  · right;right;left;exact h
  · right;right;right
    apply Nat.le_of_mul_le_mul_left _ (show 0 < V by omega)
    change K ≤ 4*F at h
    rw [← hK] at hhi
    linarith only [Nat.mul_le_mul_right (q^γ) hhi,Nat.mul_le_mul_right ((q^β)^j*q^γ) h,hF']

set_option maxHeartbeats 3000000 in
lemma SourceTiers.cross_cost {a b X R D H E V q α β γ : ℕ}
    (pq : q.Prime) (hq : 7 ≤ q) (ha : 11 ≤ a) (hab : a < b)
    (hd : 6 ≤ D) (h3D : 3 ∣ D) (he : 2 ≤ E)
    (hX : X=q^α) (hR : R=q^β) (hH : H=q^γ)
    (hxa : q^α ∣ row a) (hrb : q^β ∣ row b)
    (pa : a.Prime) (haB : ¬ a ∣ row b) (haE : a*b ≤ E) (hbe : b ∣ E) (hhigh : b^9 ≤ R^7)
    (hQ : ¬ q^(α+1) ∣ row a) (h2 : X ≤ b*2 ∨ R ≤ b*2)
    (hgeom : H^2 ≤ 128*E ∨ H^8 ≤ 4*V^2*E^3 ∨ H^8 ≤ 32*V^5)
    {i : ℕ} (hz : H*(V*E) = H*q^i+(V-1)) (hhi : V*E ≤ 2*q^i)
    (hV : V = D*a) (hHv : H ∣ V-1) (hh : H ≤ V)
    (h3 : H^3 ≤ V*E) (hxr : X*R*2^2 ≤ V*E)
    (hfl : a^8*b^43 ≤ H^20*E^20) (h0 : R ≤ a*b*2^3 ∨ X^2 ≤ a*b*2^3)
    (hc : SourceTiers.First b R H E V ∨ SourceTiers.Second b R H E V ∨ R^3 ≤ V*E) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*V^7 := by
  subst X R H V
  have hx : 0 < q^α := pow_pos pq.pos _
  have hr : 0 < q^β := pow_pos pq.pos _
  have hp : 0 < q^γ := pow_pos pq.pos _
  have he0 : 0 < E := by omega
  have hd0 : 0 < D := by omega
  have ha0 : 0 < a := by omega
  have hb : 0 < b := by omega
  have hx2 := (Nat.le_of_dvd (by unfold row;omega : 0 < row a) hxa).trans (row_bound (by omega)).le
  have hr2 := (Nat.le_of_dvd (by unfold row;omega : 0 < row b) hrb).trans (row_bound (by omega)).le
  rw [mul_comm 2] at hx2 hr2
  rw [mul_comm D] at hh h3 hxr
  have hnd := tail_norm (show 1 ≤ D*a by exact Nat.mul_pos hd0 ha0) (Or.inl rfl)
    ((pow_dvd_pow q (min_le_left α γ)).trans hxa) ((pow_dvd_pow q (min_le_right α γ)).trans hHv)
  have h1 : q^α ≤ D^2*2 ∨ q^γ ≤ D^2*2 := by
    have hlim := (Nat.le_of_dvd (by unfold row;omega : 0 < row D) hnd).trans (row_bound (by omega)).le
    rw [mul_comm 2] at hlim
    rcases le_total α γ with t|t
    · left;rwa [min_eq_left t] at hlim
    · right;rwa [min_eq_right t] at hlim
  have ⟨had,hx3⟩ := tail_ab_xh pq ha hd hxa hHv
  have hxa' := tail_ab_sc pq hq ha hab hd hxa hrb had hQ
  have h8 : 2^3 ≤ a := by omega
  have hD : 2^2 ≤ D := by omega
  have hb7 : 7 ≤ b := by omega
  have hv : 2 ≤ D*a := le_trans (by omega : 2 ≤ D) (Nat.le_mul_of_pos_right _ ha0)
  have hav : a ∣ D*a := dvd_mul_left _ _
  have h4 := pair_lift5 pq hq hd (show 11 ≤ b by omega) hrb hnd
  have h5 := pair_lift6 pq hq hd h3D (show 11 ≤ b by omega) hrb hnd
  have hc4 : q^β ≤ D^2*2^3 ∨ q^β ≤ b*D*2^3 ∨ (q^γ)^2 ≤ D^2*2^3 ∨
      (q^γ)^2 ≤ b*D*2^3 ∨ (q^α)^2 ≤ D^2*2^3 ∨ (q^α)^2 ≤ b*D*2^3 := by
    rcases h4 with h|h|h|h|h|h
    · left;linarith only [h]
    · iterate 4 right
      left;linarith only [h]
    · right;right;left;linarith only [h]
    · right;left;linarith only [h]
    · iterate 5 right
      linarith only [h]
    · right;right;right;left;linarith only [h]
  have hc5 : q^β ≤ D^4*2^4 ∨ q^β ≤ b*D*2^4 ∨ (q^γ)^3 ≤ D^4*2^4 ∨
      (q^γ)^3 ≤ b*D*2^4 ∨ (q^α)^3 ≤ D^4*2^4 ∨ (q^α)^3 ≤ b*D*2^4 := by
    rcases h5 with h|h|h|h|h|h
    · left;linarith only [h]
    · iterate 4 right
      left;linarith only [h]
    · right;right;left;linarith only [h]
    · right;left;linarith only [h]
    · iterate 5 right
      linarith only [h]
    · right;right;right;left;linarith only [h]
  have hc6 : (q^γ)^2 ≤ E*2^7 ∨ (q^γ)^8 ≤ a^2*D^2*E^3*2^2 ∨
      (q^γ)^8 ≤ a^5*D^5*2^5 := by
    rcases hgeom with h|h|h
    · left;linarith only [h]
    · right;left;linarith only [h]
    · right;right;linarith only [h]
  by_cases htop : (q^β)^3 ≤ D*a*E
  · exact PairBudget.tail_c_sc3 ha0 hb hx hr hd0 hp he0 hab.le hx2 hr2 hh h3 hxr h8 hD
      (by linarith only [htop]) hhigh h1 h2
  rcases hc with hc|hc|hc
  · obtain ⟨u,v,w,x,y,_⟩ := hc
    have hy := SourceTiers.extra (j:=1) pq hq pa hab hb7 hxa hrb haB hv (Or.inl hav) hbe hHv hz hhi
      (by rw [pow_one];linarith only [hxr,Nat.le_mul_of_pos_left (q^β) hx,hr,
        show 0 < q^α*q^β by positivity]) u
    apply PairBudget.tail_c_sc1 ha0 hb hx hr hd0 hp he0 hx2 hr2 hh h3 hxr hfl haE h8 hD
      (by linarith only [u]) (by linarith only [v]) h0 h1 h2 hx3 hc4 hc5 hc6 hxa'.2.1 hxa'.2.2
    · exact w.imp (fun h => by linarith only [h]) (fun h => by linarith only [h])
    · exact x.imp (fun h => by linarith only [h]) (fun h => by linarith only [h])
    · exact y.imp_right (fun h => by linarith only [h])
    · rcases hy with h|h|h|h
      · left;linarith only [h]
      · right;left;linarith only [h]
      · right;right;left;linarith only [h]
      · right;right;right;linarith only [h]
  · obtain ⟨u,_,w,_⟩ := hc
    have htop' : D*a*E ≤ (q^β)^3*2 := by omega
    have hy := SourceTiers.extra (j:=2) pq hq pa hab hb7 hxa hrb haB hv (Or.inl hav) hbe hHv hz hhi u htop'
    apply PairBudget.tail_c_sc2 ha0 hb hx hr hd0 hp he0 hab.le hx2 hr2 hh h3 hxr haE h8 hD
      (by linarith only [u]) (by linarith only [htop']) h0 h1 h2 hx3 hc5 hc6 hxa'.1
    · exact w.imp (fun h => by linarith only [h]) (fun h => by linarith only [h])
    · rcases hy with h|h|h|h
      · left;linarith only [h]
      · right;left;linarith only [h]
      · right;right;left;linarith only [h]
      · right;right;right;linarith only [h]
  · exact (htop hc).elim

set_option maxHeartbeats 1800000 in
theorem Data.tail_cross (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) (ht : b ∣ sig s) (haS : a ∣ sig (q^e)) :
    b ∣ row a ∧ a ∣ (c+1)/2 := by
  have haB := d.tail_middle bad hc ht haS
  have haT : ¬ a ∣ sig s := fun h => bad (d.both_tail hc h ht)
  have haC : a ∣ (c+1)/2 := by
    by_contra h
    have h1 := ((d.pa.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_right (d.a_input haB)
    exact d.tail_square bad hc ht (((d.pa.coprime_iff_not_dvd.mpr haT).pow_left 2).dvd_of_dvd_mul_right h1)
  refine ⟨?_,haC⟩
  by_contra hn
  have hbC := (d.b_return bad hc).resolve_left hn
  have hq := d.large_q bad
  have hca := (Nat.coprime_primes d.pc d.pa).mpr (d.ab.trans d.bc).ne'
  obtain ⟨v,hS⟩ := hca.mul_dvd_of_dvd_of_dvd hc haS
  have hv0 : 0 < v := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hS;exact (sig_pos (pow_pos d.pq.pos e)).ne' hS)
  let D := (q-1)*v
  let V := D*a
  let γ := (c+1).factorization q
  let α := (row a).factorization q
  let β := (row b).factorization q
  let H := q^γ
  let E := (c+1)/H
  let X := q^α
  let R := q^β
  have hE : c+1 = H*E := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hp : 0 < H := pow_pos d.pq.pos _
  have hxa : q^α ∣ row a := Nat.ordProj_dvd _ _
  have hrb : q^β ∣ row b := Nat.ordProj_dvd _ _
  have hab := d.ab
  have ha11 : 11 ≤ a := by
    have := odd_lt_add_two d.oq d.oa d.qa
    have hn : a ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ d.pa)
    obtain ⟨i,hi⟩ := d.oa
    omega
  have hd : 6 ≤ D := le_trans (by omega : 6 ≤ q-1) (Nat.le_mul_of_pos_right _ hv0)
  have h3D : 3 ∣ D := dvd_mul_of_dvd_left (d.q_mod_three bad) _
  have hv : 2 ≤ V := le_trans (by omega : 2 ≤ D) (Nat.le_mul_of_pos_right _ d.pa.pos)
  have hz : q^(e+1) = 1+c*V := by rw [← d.geom,hS];unfold V D;ring
  obtain ⟨he,hh,hhv,h3,hxr,hfl,hst,h0,h2,htier⟩ := d.tail_tiers bad hc ht hbC hv hz
  change 2 ≤ E at he
  have he2 : Even E := by
    have h : Even (H*E) := by rw [← hE];obtain ⟨i,hi⟩ := d.oc;exact ⟨i+1,by omega⟩
    apply (Nat.even_mul.mp h).resolve_left
    rintro ⟨u,hu⟩
    obtain ⟨k,hk⟩ := (d.oq.pow : Odd H)
    omega
  have haH := ((Nat.coprime_primes d.pa d.pq).mpr d.qa.ne').pow_right γ
  have hCH : (c+1)/2 ∣ H*E := by
    rw [← hE]
    exact Nat.div_dvd_of_dvd (by obtain ⟨i,hi⟩ := d.oc;exact ⟨i+1,by omega⟩)
  have haE : a ∣ E := haH.dvd_of_dvd_mul_left (haC.trans hCH)
  have hcop : ¬ q ∣ E := d.pq.coprime_iff_not_dvd.mp
    (coprime_div_pow_factorization d.pq (by omega : c+1 ≠ 0)).symm
  have hbH := ((Nat.coprime_primes d.pb d.pq).mpr (d.qa.trans hab).ne').pow_right γ
  have hbE : b ∣ E := hbH.dvd_of_dvd_mul_left (hbC.trans hCH)
  have hAE : a*b ≤ E := Nat.le_of_dvd (by omega)
    (((Nat.coprime_primes d.pa d.pb).mpr hab.ne).mul_dvd_of_dvd_of_dvd haE hbE)
  have hhigh : b^9 ≤ R^7 := (Nat.le_mul_of_pos_left (b^9) (pow_pos d.pq.pos 12)).trans
    (d.tail_return_high bad hc ht haB).le
  have hQ : ¬ q^(α+1) ∣ row a := by
    intro h
    have ht' := (d.pq.pow_dvd_iff_le_factorization (show row a ≠ 0 by unfold row;omega)).mp h
    unfold α at ht'
    omega
  have ho : Odd (e+1) := by obtain ⟨i,hi⟩ := d.even;exact ⟨i,by omega⟩
  have hz' : q^(e+1)=1+(H*E-1)*V := by rw [← hE,Nat.add_sub_cancel,hz]
  have hgeom := pair_geometry d.pq d.oq ho hv he he2 hcop (show H=q^γ by rfl) hz'
  let i := 1+(sig s).factorization q+α+β
  have hi : q^(e+1)=H*q^i := by
    rw [show q^i=q*tailQ q s*X*R by unfold i X R tailQ;rw [pow_add,pow_add,pow_add,pow_one]]
    exact d.high_exact
  have hzi : H*(V*E) = H*q^i+(V-1) := by
    rw [← hi,hz,show H*(V*E) = (H*E)*V by ring,← hE]
    linarith only [Nat.sub_add_cancel (show 1 ≤ V by omega)]
  have hhi : V*E ≤ 2*q^i := by
    apply Nat.le_of_mul_le_mul_left _ hp
    linarith only [hzi,hi,hz,Nat.le_mul_of_pos_left V d.pc.pos,
      Nat.sub_add_cancel (show 1 ≤ V by omega)]
  apply bad
  apply split_absorb hq d.pb.pos hp (show 0 < V by omega) (by omega) hE hst
  exact SourceTiers.cross_cost d.pq hq ha11 hab hd h3D he
    (show X=q^α by rfl) (show R=q^β by rfl) (show H=q^γ by rfl) hxa hrb d.pa haB hAE hbE hhigh
    hQ h2 hgeom hzi hhi (show V=D*a by rfl) hh hhv h3 hxr hfl h0 htier

/- With c from the high prime and b from the other primes, both copies
   of a must come from the Euler factor. -/
lemma Data.tail_four (d : Data a b c q e s) (ht : b ∣ sig s) : b ≤ a^4*2 := by
  rw [mul_comm]
  obtain ⟨p,hp,hd⟩ := small_source d.pb d.ps ht
  have pp := Nat.prime_of_mem_primeFactors hp
  have h3 := RedBEulerTopThreeProductAux.odd_prime_ge_three pp
    (d.odd_s.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
  obtain ⟨hpa,hk4⟩ := d.small p hp
  have hk : 0 < s.factorization p := (pp.pow_dvd_iff_le_factorization d.ps.ne').mp
    (show p^1 ∣ s by simpa using Nat.dvd_of_mem_primeFactors hp)
  have hbp : b ≤ 2*p^s.factorization p := by
    apply Nat.le_of_mul_le_mul_left _ pp.pos
    have hu := (sig_pp_bounds pp h3 hk).2
    linarith only [hu,Nat.mul_le_mul_left p (Nat.le_of_dvd (sig_pos (pow_pos pp.pos _)) hd),
      Nat.mul_le_mul_right (p^s.factorization p) (show p+2 ≤ 2*p by omega)]
  exact hbp.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right pp.pos hk4).trans
    (Nat.pow_le_pow_left hpa.le 4)))

lemma Data.tail_eleven (d : Data a b c q e s) (bad : ¬ Bound a b c q s) : 11 ≤ a := by
  have := odd_lt_add_two d.oq d.oa d.qa
  have hq := d.large_q bad
  have hn : a ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ d.pa)
  obtain ⟨i,hi⟩ := d.oa
  omega

lemma Data.tail_residual (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) (ht : b ∣ sig s) (haB : a ∣ row b) :
    b ∣ (c+1)/2 ∧ a ∣ (c+1)/2 := by
  obtain ⟨h1,h2⟩ := d.cross_tail bad hc ht
  refine ⟨(d.b_return bad hc).resolve_left (fun h => (h2 h).1 haB),?_⟩
  by_contra h
  have hS : ¬a ∣ sig (q^e) := fun z => d.tail_middle bad hc ht z haB
  have hT : ¬a ∣ sig s := fun z => bad (d.both_tail hc z ht)
  have hA : ¬a ∣ row a := not_dvd_sq_add_self_add_one d.pa
  have cp := ((((d.pa.coprime_iff_not_dvd.mpr hS).mul_right
    (d.pa.coprime_iff_not_dvd.mpr hT)).mul_right (d.pa.coprime_iff_not_dvd.mpr hA)).mul_right
    (d.pa.coprime_iff_not_dvd.mpr h)).pow_left 2
  apply h1
  apply cp.dvd_of_dvd_mul_left
  rw [show sig (q^e)*sig s*row a*((c+1)/2)*row b =
    sig (q^e)*sig s*row a*row b*((c+1)/2) by ring,d.bal]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _

namespace PairBudget

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma tail_c_bc1_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v2 : cmp u ⟨1,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v5 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (v6 : cmp u ⟨8,43,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,20,20,0⟩)
    (v10 : cmp u ⟨0,0,0,0,0,0,0,3⟩ ⟨1,0,0,0,0,0,0,0⟩)
    (v14 : cmp u ⟨0,0,0,0,1,0,1,0⟩ ⟨0,0,2,0,0,0,0,1⟩)
    (v15 : cmp u ⟨0,0,2,0,0,2,1,0⟩ ⟨6,0,0,0,1,0,0,9⟩)
    (c3 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,1,0,0,0,0⟩ ∨
      cmp u ⟨2,0,1,1,0,0,0,0⟩ ⟨0,4,0,0,0,0,0,7⟩ ∨
      cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,5⟩ ∨
      cmp u ⟨2,0,0,3,0,0,0,0⟩ ⟨0,4,0,0,0,0,0,7⟩ ∨
      cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,5⟩)
    (c5 : cmp u ⟨1,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,1⟩ ∨
      cmp u ⟨0,0,1,0,0,1,0,0⟩ ⟨1,0,0,0,1,0,0,2⟩)
    (c6 : cmp u ⟨2,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,4⟩ ∨
      cmp u ⟨0,0,1,0,0,2,1,0⟩ ⟨4,0,0,0,1,0,0,7⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨2,9,0,0,7,0,2,40⟩ := by
  rcases c3 with t16|t16|t16|t16|t16
  · exact finish 1 ⟨0,0,0,0,0,0,0,0⟩ hu
        (mul (mul (raise 26 v2) (mul (raise 13 v3) (raise 52 v5))) (mul (mul v6 (raise 64 v14)) (mul (raise 6 v15) (raise 71 t16)))) (by decide) rfl
  · rcases c6 with t17|t17
    · exact finish 4 ⟨0,0,0,0,0,0,0,18⟩ hu
          (mul (mul (raise 18 v2) (mul (raise 2 v3) (raise 10 v5))) (mul (raise 7 v14) (mul (raise 9 v15) (raise 14 t17)))) (by decide) rfl
    · exact finish 29 ⟨0,0,0,0,0,0,0,33⟩ hu
          (mul (mul (raise 84 v2) (mul (raise 77 v3) (raise 42 v5))) (mul (raise 5 v6) (mul (raise 77 t16) (raise 84 t17)))) (by decide) rfl
  · exact finish 2 ⟨0,0,0,0,0,0,0,44⟩ hu
        (mul (mul (raise 2 v2) (raise 8 v3)) (mul (raise 5 v5) (mul v15 (raise 7 t16)))) (by decide) rfl
  · rcases c5 with t17|t17
    · rcases c6 with t18|t18
      · exact finish 12 ⟨0,0,0,0,0,0,0,203⟩ hu
            (mul (mul (raise 40 v0) (mul (raise 20 v3) (raise 33 v5))) (mul (raise 20 v15) (mul (raise 17 t16) (raise 11 t18)))) (by decide) rfl
      · exact finish 2 ⟨0,0,0,0,0,0,0,30⟩ hu
            (mul (mul (raise 6 v0) (raise 5 v5)) (mul (raise 3 t16) (mul (raise 4 t17) (raise 5 t18)))) (by decide) rfl
    · exact finish 2 ⟨0,0,0,0,0,0,0,63⟩ hu
          (mul (mul (raise 7 v2) (raise 4 v5)) (mul (raise 3 v10) (mul t16 (raise 10 t17)))) (by decide) rfl
  · rcases c5 with t17|t17
    · exact finish 3 ⟨0,0,0,0,0,0,0,29⟩ hu
          (mul (mul (raise 13 v0) (raise 5 v3)) (mul (raise 5 v15) (mul (raise 7 t16) (raise 11 t17)))) (by decide) rfl
    · exact finish 3 ⟨0,0,0,0,0,0,0,101⟩ hu
          (mul (mul (raise 17 v0) (raise 6 v5)) (mul (raise 8 v10) (mul (raise 5 t16) (raise 15 t17)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_c_bc1 {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v0 : a ≤ b)
    (v2 : a*R ≤ b^2*2)
    (v3 : H ≤ D)
    (v5 : X*R*2^2 ≤ D*E)
    (v6 : a^8*b^43 ≤ H^20*E^20)
    (v10 : 2^3 ≤ a)
    (v14 : D*E ≤ X^2*2)
    (v15 : X^2*H^2*E ≤ a^6*D*2^9)
    (c3 : X ≤ R ∨
      a^2*X*R ≤ b^4*2^7 ∨
      X*R ≤ b^2*2^5 ∨
      a^2*R^3 ≤ b^4*2^7 ∨
      R^3 ≤ b^2*2^5)
    (c5 : a*X ≤ D*E*2 ∨
      X*H ≤ a*D*2^2)
    (c6 : a^2*X ≤ D*E*2^4 ∨
      X*H^2*E ≤ a^4*D*2^7) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*D^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_c_bc1_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v0 v2 v3 v5 v6 v10 v14 v15 c3 c5 c6
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 4000000 in
private lemma tail_c_bc2_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v2 : cmp u ⟨1,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v5 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (v6 : cmp u ⟨8,43,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,20,20,0⟩)
    (v10 : cmp u ⟨0,0,0,0,0,0,0,3⟩ ⟨1,0,0,0,0,0,0,0⟩)
    (v13 : cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (v14 : cmp u ⟨0,0,0,0,1,0,1,0⟩ ⟨0,0,3,0,0,0,0,1⟩)
    (v15 : cmp u ⟨0,0,3,0,0,2,1,0⟩ ⟨10,0,0,0,1,0,0,11⟩)
    (c1 : cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨3,0,0,0,0,0,0,4⟩ ∨
      cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,4⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨3,0,0,0,0,0,0,4⟩ ∨
      cmp u ⟨1,0,0,2,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,4⟩)
    (c2 : cmp u ⟨0,0,1,1,0,1,0,0⟩ ⟨0,2,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,1,1,1,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,2⟩ ∨
      cmp u ⟨0,0,0,2,0,1,0,0⟩ ⟨0,2,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,1,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,2⟩)
    (c3 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,1,0,0,0,0⟩ ∨
      cmp u ⟨2,0,1,1,0,0,0,0⟩ ⟨0,4,0,0,0,0,0,7⟩ ∨
      cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,5⟩ ∨
      cmp u ⟨2,0,0,3,0,0,0,0⟩ ⟨0,4,0,0,0,0,0,7⟩ ∨
      cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,5⟩)
    (c4 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,1,0,0,0,0⟩ ∨
      cmp u ⟨0,0,0,2,0,1,0,0⟩ ⟨1,1,0,0,1,0,0,4⟩ ∨
      cmp u ⟨1,0,0,2,0,1,0,0⟩ ⟨0,2,0,0,1,0,0,5⟩ ∨
      cmp u ⟨0,1,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,4⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨2,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,3⟩ ∨
      cmp u ⟨1,1,0,1,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,2⟩)
    (c5 : cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,1⟩ ∨
      cmp u ⟨0,0,2,0,0,1,0,0⟩ ⟨3,0,0,0,1,0,0,3⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨2,9,0,0,7,0,2,40⟩ := by
  rcases c2 with t16|t16|t16|t16
  · exact finish 31 ⟨0,0,0,0,0,0,0,785⟩ hu
        (mul (mul (raise 56 v5) v6) (mul (raise 7 v14) (mul (raise 7 v15) (raise 161 t16)))) (by decide) rfl
  · rcases c5 with t17|t17
    · rcases c3 with t18|t18|t18|t18|t18
      · rcases c1 with t19|t19|t19|t19
        · exact finish 4 ⟨0,0,0,0,0,0,0,95⟩ hu
              (mul (mul (raise 22 v2) (mul (raise 20 v3) (raise 3 v10))) (mul (raise 8 t16) (mul (raise 2 t18) (raise 9 t19)))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,0,0,0,51⟩ hu
              (mul (mul (raise 2 v2) (mul (raise 10 v3) (raise 19 v10))) (mul (raise 8 v14) (mul (raise 12 t16) (raise 13 t19)))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,0,0,95⟩ hu
              (mul (mul (raise 22 v2) (mul (raise 20 v3) (raise 3 v10))) (mul (raise 8 t16) (mul (raise 20 t18) (raise 9 t19)))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,41⟩ hu
              (mul (mul (raise 5 v3) (mul v5 (raise 7 v10))) (mul t16 (mul (raise 5 t18) (raise 5 t19)))) (by decide) rfl
      · rcases c1 with t19|t19|t19|t19
        · exact finish 3 ⟨0,0,0,0,0,0,0,71⟩ hu
              (mul (mul (raise 16 v2) (mul (raise 15 v3) (raise 2 v10))) (mul (raise 5 t16) (mul t17 (raise 7 t19)))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,0,0,0,51⟩ hu
              (mul (mul (raise 2 v2) (mul (raise 10 v3) (raise 19 v10))) (mul (raise 8 v14) (mul (raise 12 t16) (raise 13 t19)))) (by decide) rfl
        · exact finish 6 ⟨0,0,0,0,0,0,0,68⟩ hu
              (mul (mul v2 (mul (raise 28 v3) v15)) (mul (raise 13 t17) (mul (raise 13 t18) (raise 14 t19)))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,0,0,0,63⟩ hu
              (mul (mul (raise 4 v0) (mul (raise 6 v1) (raise 10 v3))) (mul (raise 7 v10) (mul (raise 4 t17) (raise 7 t19)))) (by decide) rfl
      · exact finish 3 ⟨0,0,0,0,0,0,0,64⟩ hu
            (mul (mul (raise 9 v1) (mul (raise 11 v2) (raise 15 v3))) (mul (raise 5 t16) (mul t17 (raise 5 t18)))) (by decide) rfl
      · exact finish 7 ⟨0,0,0,0,0,0,0,176⟩ hu
            (mul (mul (raise 22 v1) (mul (raise 35 v3) (raise 15 v10))) (mul t16 (mul (raise 13 t17) (raise 16 t18)))) (by decide) rfl
      · exact finish 3 ⟨0,0,0,0,0,0,0,91⟩ hu
            (mul (mul (raise 13 v0) (mul (raise 9 v1) (raise 15 v3))) (mul (raise 7 v10) (mul (raise 6 t17) (raise 7 t18)))) (by decide) rfl
    · exact finish 5 ⟨0,0,0,0,0,0,0,128⟩ hu
          (mul (mul (raise 26 v2) (mul (raise 13 v3) (raise 2 v5))) (mul v13 (mul (raise 7 t16) (raise 12 t17)))) (by decide) rfl
  · rcases c3 with t17|t17|t17|t17|t17
    · exact finish 2 ⟨0,0,0,0,0,0,0,59⟩ hu
          (mul (mul (raise 2 v1) v3) (mul (raise 4 v5) (mul (raise 9 t16) (raise 8 t17)))) (by decide) rfl
    · rcases c5 with t18|t18
      · exact finish 2 ⟨0,0,0,0,0,0,0,51⟩ hu
            (mul (mul (raise 6 v1) (raise 4 v2)) (mul (raise 5 v3) (mul (raise 5 t16) (raise 4 t18)))) (by decide) rfl
      · rcases c4 with t19|t19|t19|t19|t19|t19|t19
        · exact finish 2 ⟨0,0,0,0,0,0,0,61⟩ hu
              (mul (mul (raise 4 v5) v10) (mul (raise 9 t16) (mul t18 (raise 8 t19)))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,20⟩ hu
              (mul (mul v3 (mul (raise 2 v13) (raise 2 t16))) (mul t17 (mul t18 t19))) (by decide) rfl
        · exact finish 6 ⟨0,0,0,0,0,0,0,162⟩ hu
              (mul (mul (raise 20 v2) (mul (raise 10 v3) (raise 8 v5))) (mul (raise 4 v13) (mul (raise 13 t18) (raise 7 t19)))) (by decide) rfl
        · exact finish 3 ⟨0,0,0,0,0,0,0,59⟩ hu
              (mul (mul (raise 3 v3) (mul (raise 5 v13) (raise 8 t16))) (mul (raise 3 t17) (mul (raise 4 t18) t19))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,0,0,0,41⟩ hu
              (mul (mul (raise 3 v3) (mul (raise 4 v13) (raise 5 t16))) (mul (raise 2 t17) (mul (raise 2 t18) (raise 2 t19)))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,0,0,0,61⟩ hu
              (mul (mul (raise 4 v3) (mul (raise 4 v5) (raise 5 v10))) (mul t16 (mul (raise 5 t18) (raise 8 t19)))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,0,0,77⟩ hu
              (mul (mul (raise 3 v3) (mul (raise 6 v13) (raise 11 t16))) (mul (raise 4 t17) (mul (raise 6 t18) (raise 2 t19)))) (by decide) rfl
    · exact finish 2 ⟨0,0,0,0,0,0,0,43⟩ hu
          (mul (mul (raise 2 v1) (raise 5 v3)) (mul (raise 4 v13) (mul (raise 5 t16) (raise 4 t17)))) (by decide) rfl
    · exact finish 2 ⟨0,0,0,0,0,0,0,43⟩ hu
          (mul (mul (raise 6 v1) (raise 9 v3)) (mul (raise 4 v13) (mul t16 (raise 4 t17)))) (by decide) rfl
    · exact finish 3 ⟨0,0,0,0,0,0,0,79⟩ hu
          (mul (mul (raise 13 v0) (mul (raise 9 v1) (raise 15 v3))) (mul v10 (mul (raise 6 v13) (raise 7 t17)))) (by decide) rfl
  · rcases c5 with t17|t17
    · rcases c1 with t18|t18|t18|t18
      · exact finish 2 ⟨0,0,0,0,0,0,0,47⟩ hu
            (mul (mul (raise 10 v2) (mul (raise 10 v3) v10)) (mul (raise 2 t16) (mul (raise 2 t17) (raise 5 t18)))) (by decide) rfl
      · exact finish 1 ⟨0,0,0,0,0,0,0,36⟩ hu
            (mul (mul v2 (mul (raise 5 v3) (raise 8 v10))) (mul v14 (mul (raise 3 t16) (raise 5 t18)))) (by decide) rfl
      · rcases c3 with t19|t19|t19|t19|t19
        · exact finish 4 ⟨0,0,0,0,0,0,0,95⟩ hu
              (mul (mul (raise 22 v2) (mul (raise 20 v3) (raise 3 v10))) (mul (raise 8 t16) (mul (raise 9 t18) (raise 28 t19)))) (by decide) rfl
        · exact finish 6 ⟨0,0,0,0,0,0,0,68⟩ hu
              (mul (mul v2 (mul (raise 28 v3) v15)) (mul (raise 13 t17) (mul (raise 14 t18) (raise 13 t19)))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,0,0,87⟩ hu
              (mul (mul (raise 7 v1) (mul (raise 13 v2) (raise 20 v3))) (mul (raise 8 t17) (mul (raise 5 t18) (raise 5 t19)))) (by decide) rfl
        · exact finish 8 ⟨0,0,0,0,0,0,0,201⟩ hu
              (mul (mul (raise 24 v1) (mul (raise 40 v3) (raise 17 v10))) (mul (raise 16 t17) (mul t18 (raise 18 t19)))) (by decide) rfl
        · exact finish 3 ⟨0,0,0,0,0,0,0,91⟩ hu
              (mul (mul (raise 13 v0) (mul (raise 9 v1) (raise 15 v3))) (mul (raise 7 v10) (mul (raise 6 t17) (raise 7 t19)))) (by decide) rfl
      · exact finish 2 ⟨0,0,0,0,0,0,0,63⟩ hu
            (mul (mul (raise 4 v0) (mul (raise 6 v1) (raise 10 v3))) (mul (raise 7 v10) (mul (raise 4 t17) (raise 7 t18)))) (by decide) rfl
    · rcases c3 with t18|t18|t18|t18|t18
      · exact finish 5 ⟨0,0,0,0,0,0,0,130⟩ hu
            (mul (mul (raise 26 v2) (mul (raise 13 v3) (raise 3 v5))) (mul (raise 7 t16) (mul (raise 12 t17) (raise 8 t18)))) (by decide) rfl
      · exact finish 5 ⟨0,0,0,0,0,0,0,99⟩ hu
            (mul (mul (raise 16 v2) (mul (raise 13 v3) (raise 3 v13))) (mul (raise 7 t16) (mul (raise 12 t17) (raise 5 t18)))) (by decide) rfl
      · exact finish 3 ⟨0,0,0,0,0,0,0,70⟩ hu
            (mul (mul (raise 6 v2) (mul (raise 11 v3) (raise 5 v5))) (mul t16 (mul (raise 4 t17) (raise 8 t18)))) (by decide) rfl
      · exact finish 6 ⟨0,0,0,0,0,0,0,155⟩ hu
            (mul (mul (raise 13 v2) (mul (raise 17 v3) (raise 8 v5))) (mul (raise 4 v13) (mul (raise 13 t17) (raise 7 t18)))) (by decide) rfl
      · exact finish 6 ⟨0,0,0,0,0,0,0,176⟩ hu
            (mul (mul (raise 26 v0) (mul (raise 21 v3) (raise 11 v10))) (mul (raise 12 v13) (mul (raise 9 t17) (raise 14 t18)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_c_bc2 {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v0 : a ≤ b)
    (v1 : X ≤ a^2*2)
    (v2 : a*R ≤ b^2*2)
    (v3 : H ≤ D)
    (v5 : X*R*2^2 ≤ D*E)
    (v6 : a^8*b^43 ≤ H^20*E^20)
    (v10 : 2^3 ≤ a)
    (v13 : X^2 ≤ D*E)
    (v14 : D*E ≤ X^3*2)
    (v15 : X^3*H^2*E ≤ a^10*D*2^11)
    (c1 : X^2 ≤ a^3*2^4 ∨
      a*X^2 ≤ b^2*2^4 ∨
      R^2 ≤ a^3*2^4 ∨
      a*R^2 ≤ b^2*2^4)
    (c2 : X*R*H ≤ b^2*D*2^3 ∨
      b*X*R ≤ D*E*2^2 ∨
      R^2*H ≤ b^2*D*2^3 ∨
      b*R^2 ≤ D*E*2^2)
    (c3 : X ≤ R ∨
      a^2*X*R ≤ b^4*2^7 ∨
      X*R ≤ b^2*2^5 ∨
      a^2*R^3 ≤ b^4*2^7 ∨
      R^3 ≤ b^2*2^5)
    (c4 : X ≤ R ∨
      R^2*H ≤ a*b*D*2^4 ∨
      a*R^2*H ≤ b^2*D*2^5 ∨
      b*R^2 ≤ D*E*2^4 ∨
      R ≤ a*2^2 ∨
      a^2*R ≤ b^2*2^3 ∨
      a*b*R ≤ D*E*2^2)
    (c5 : a*X^2 ≤ D*E*2 ∨
      X^2*H ≤ a^3*D*2^3) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*D^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_c_bc2_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v0 v1 v2 v3 v5 v6 v10 v13 v14 v15 c1 c2 c3 c4 c5
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 4000000 in
private lemma tail_c_bc3_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v2 : cmp u ⟨1,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v6 : cmp u ⟨8,43,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,20,20,0⟩)
    (v10 : cmp u ⟨0,0,0,0,0,0,0,3⟩ ⟨1,0,0,0,0,0,0,0⟩)
    (v12 : cmp u ⟨0,1,0,0,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,1⟩)
    (v13 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,0⟩)
    (c0 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,1,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨1,1,0,0,0,0,0,3⟩)
    (c1 : cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨3,0,0,0,0,0,0,4⟩ ∨
      cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,4⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨3,0,0,0,0,0,0,4⟩ ∨
      cmp u ⟨1,0,0,2,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,4⟩)
    (c2 : cmp u ⟨0,0,1,1,0,1,0,0⟩ ⟨0,2,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,1,1,1,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,2⟩ ∨
      cmp u ⟨0,0,0,2,0,1,0,0⟩ ⟨0,2,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,1,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,1,2⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨2,9,0,0,7,0,2,40⟩ := by
  rcases c2 with t14|t14|t14|t14
  · exact finish 10 ⟨0,0,0,0,0,0,0,183⟩ hu
        (mul v6 (mul (raise 7 v12) (raise 70 t14))) (by decide) rfl
  · rcases c1 with t15|t15|t15|t15
    · exact finish 6 ⟨0,0,0,0,0,0,0,151⟩ hu
          (mul (mul (raise 32 v2) (mul (raise 30 v3) (raise 5 v10))) (mul (raise 2 v13) (mul (raise 10 t14) (raise 13 t15)))) (by decide) rfl
    · rcases c0 with t16|t16
      · exact finish 1 ⟨0,0,0,0,0,0,0,22⟩ hu
            (mul (mul (raise 3 v1) (mul (raise 4 v2) (raise 5 v3))) (mul (raise 2 t14) (mul t15 t16))) (by decide) rfl
      · exact finish 1 ⟨0,0,0,0,0,0,0,25⟩ hu
            (mul (mul (raise 3 v1) (raise 5 v2)) (mul (raise 5 v3) (mul (raise 2 t14) t16))) (by decide) rfl
    · exact finish 4 ⟨0,0,0,0,0,0,0,127⟩ hu
          (mul (mul (raise 4 v1) (mul (raise 18 v2) (raise 20 v3))) (mul (raise 3 v10) (mul (raise 8 v13) (raise 5 t15)))) (by decide) rfl
    · exact finish 2 ⟨0,0,0,0,0,0,0,83⟩ hu
          (mul (mul (raise 4 v0) (mul (raise 2 v1) (raise 10 v3))) (mul (raise 11 v10) (mul (raise 4 v13) (raise 7 t15)))) (by decide) rfl
  · exact finish 2 ⟨0,0,0,0,0,0,0,71⟩ hu
        (mul (mul (raise 2 v1) (mul (raise 4 v2) (raise 5 v3))) (mul (raise 4 v10) (mul (raise 4 v13) (raise 5 t14)))) (by decide) rfl
  · rcases c1 with t15|t15|t15|t15
    · exact finish 1 ⟨0,0,0,0,0,0,0,28⟩ hu
          (mul (mul (raise 5 v2) (mul (raise 5 v3) v10)) (mul v13 (mul t14 (raise 2 t15)))) (by decide) rfl
    · exact finish 2 ⟨0,0,0,0,0,0,0,63⟩ hu
          (mul (mul (raise 4 v1) (mul (raise 6 v2) (raise 10 v3))) (mul (raise 7 v10) (mul (raise 4 t14) (raise 5 t15)))) (by decide) rfl
    · exact finish 4 ⟨0,0,0,0,0,0,0,127⟩ hu
          (mul (mul (raise 4 v1) (mul (raise 18 v2) (raise 20 v3))) (mul (raise 3 v10) (mul (raise 8 v13) (raise 5 t15)))) (by decide) rfl
    · exact finish 2 ⟨0,0,0,0,0,0,0,83⟩ hu
          (mul (mul (raise 4 v0) (mul (raise 2 v1) (raise 10 v3))) (mul (raise 11 v10) (mul (raise 4 v13) (raise 7 t15)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_c_bc3 {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v0 : a ≤ b)
    (v1 : X ≤ a^2*2)
    (v2 : a*R ≤ b^2*2)
    (v3 : H ≤ D)
    (v6 : a^8*b^43 ≤ H^20*E^20)
    (v10 : 2^3 ≤ a)
    (v12 : b ≤ a^4*2)
    (v13 : X^3 ≤ D*E)
    (c0 : R ≤ a*b*2^3 ∨
      X^2 ≤ a*b*2^3)
    (c1 : X^2 ≤ a^3*2^4 ∨
      a*X^2 ≤ b^2*2^4 ∨
      R^2 ≤ a^3*2^4 ∨
      a*R^2 ≤ b^2*2^4)
    (c2 : X*R*H ≤ b^2*D*2^3 ∨
      b*X*R ≤ D*E*2^2 ∨
      R^2*H ≤ b^2*D*2^3 ∨
      b*R^2 ≤ D*E*2^2) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*D^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_c_bc3_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v0 v1 v2 v3 v6 v10 v12 v13 c0 c1 c2
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

end PairBudget

private lemma tail_bc_gap {d u v x y : ℕ} (hx : d ∣ x) (hy : d ∣ y)
    (he : u+x=v+y) (hn : u ≠ v) : d ≤ u ∨ d ≤ v := by
  rcases lt_or_gt_of_ne hn with h|h
  · have hd : d ∣ v-u := by
      rw [show v-u=x-y by omega]
      exact Nat.dvd_sub hx hy
    exact .inr ((Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd).trans (Nat.sub_le _ _))
  · have hd : d ∣ u-v := by
      rw [show u-v=y-x by omega]
      exact Nat.dvd_sub hy hx
    exact .inl ((Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd).trans (Nat.sub_le _ _))

private lemma tail_bc_roots {a b N F z W : ℕ} (hab : a < b)
    (hW : N ∣ W) (hA : N ∣ row a) (hz : b*z=W+a*F) (ho : Odd (z+F))
    (hr : N ∣ b-a ∨ N ∣ a+b+1) :
    N ≤ z+(a+1)*F ∧ (N ≤ z+F ∨ (N ∣ z+(a+1)*F ∧ N ∣ a+b+1)) := by
  have hl : z+F ≤ z+(a+1)*F := by
    linarith only [Nat.zero_le (a*F)]
  rcases hr with h|h
  · have he : z+((a+1)*W+row a*F)=F+((a+1)*(b-a)*z+z*row a) := by
      unfold row
      linarith only [congrArg (fun t => (a+1)*t) hz,
        congrArg (fun t => (a+1)*t*z) (Nat.sub_add_cancel hab.le)]
    have hn : z ≠ F := by
      intro h'
      rw [h'] at ho
      exact (Nat.not_even_iff_odd.mpr ho) ⟨F,rfl⟩
    have hp := tail_bc_gap
      (dvd_add (dvd_mul_of_dvd_right hW (a+1)) (dvd_mul_of_dvd_left hA F))
      (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h (a+1)) z)
        (dvd_mul_of_dvd_right hA z)) he hn
    have hzf : N ≤ z+F := by omega
    exact ⟨hzf.trans hl,.inl hzf⟩
  · have hm : N ∣ (a+1)*z+a*F := by
      apply (Nat.dvd_add_left hW).mp
      rw [show (a+1)*z+a*F+W=(a+b+1)*z by linarith only [hz]]
      exact dvd_mul_of_dvd_left h _
    have hn : N ∣ z+(a+1)*F := by
      apply (Nat.dvd_add_left (dvd_mul_of_dvd_right hm a)).mp
      rw [show z+(a+1)*F+a*((a+1)*z+a*F)=row a*(z+F) by unfold row;ring]
      exact dvd_mul_of_dvd_left hA _
    exact ⟨Nat.le_of_dvd (ho.pos.trans_le hl) hn,.inr ⟨hn,h⟩⟩

set_option maxHeartbeats 800000 in
private lemma tail_bc_norm {a b R J m : ℕ} (hab : a < b)
    (hA : J ∣ row a) (hB : row b=a*R*m) (hJ : J ∣ R^2)
    (hr : R ∣ b-a ∨ R ∣ a+b+1) :
    J*R ≤ 3*(R*m)^2+5*(2*b)^2 := by
  obtain ⟨w,hw,hd⟩ : ∃ w : ℤ, (w=(b:ℤ)-a ∨ w = -((a:ℤ)+b+1)) ∧ (R:ℤ) ∣ w := by
    rcases hr with h|h
    · have hv := Int.ofNat_dvd.mpr h
      rw [Int.ofNat_sub hab.le] at hv
      exact ⟨_,.inl rfl,hv⟩
    · refine ⟨_,.inr rfl,dvd_neg.mpr ?_⟩
      exact_mod_cast h
  unfold row at hA hB
  zify at hA hB hJ ⊢
  let t := (R:ℤ)*m
  have ht : (R:ℤ) ∣ t := dvd_mul_right _ _
  have ha : (a:ℤ)*t = ((a:ℤ)^2+a+1)+(2*(a:ℤ)+1)*w+w^2 := by
    rcases hw with h|h <;> rw [h] <;> unfold t <;> linarith only [hB]
  have hp : (J:ℤ)*R ∣ t^2-3*t*w+3*w^2 := by
    have hs := hJ.trans (pow_dvd_pow_of_dvd hd 2)
    have hx : (R:ℤ) ∣ (2*(a:ℤ)+1)*w-((a:ℤ)+1)*t :=
      dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right ht _)
    have hy : (R:ℤ) ∣ (t-2*w)^2 :=
      (dvd_sub ht (dvd_mul_of_dvd_right hd 2)).trans (dvd_pow_self _ (by decide : 2 ≠ 0))
    rw [show t^2-3*t*w+3*w^2 =
        ((a:ℤ)^2+a+1+w^2)*((2*(a:ℤ)+1)*w-((a:ℤ)+1)*t)+
          ((a:ℤ)^2+a+1)*(t-2*w)^2 by
        linarith only [congrArg (fun v => v*((2*(a:ℤ)+1)*w-((a:ℤ)+1)*t)) ha]]
    exact dvd_add (mul_dvd_mul (dvd_add hA hs) hx) (mul_dvd_mul hA hy)
  have hw0 : w ≠ 0 := by rcases hw with h|h <;> omega
  have hpos : 0 < t^2-3*t*w+3*w^2 := by
    linarith only [sq_nonneg (2*t-3*w),sq_pos_of_ne_zero hw0]
  have hm : 0 ≤ 2*(b:ℤ)-w := by rcases hw with h|h <;> omega
  have hn : 0 ≤ 2*(b:ℤ)+w := by rcases hw with h|h <;> omega
  apply (Int.le_of_dvd hpos hp).trans
  change t^2-3*t*w+3*w^2 ≤ 3*t^2+5*(2*(b:ℤ))^2
  linarith only [mul_nonneg hm hn,sq_nonneg (t+w),sq_nonneg t,sq_nonneg w]

private lemma tail_bc_third {a b q α β m : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (ha : 11 ≤ a) (hab : a < b) (hA : q^α ∣ row a) (hB : row b=a*q^β*m)
    (hR : q^β ∣ row b) :
    q^α ≤ q^β ∨
    a^2*q^α*q^β ≤ b^4*2^7 ∨
    q^α*q^β ≤ b^2*2^5 ∨
    a^2*(q^β)^3 ≤ b^4*2^7 ∨
    (q^β)^3 ≤ b^2*2^5 := by
  rcases le_total α β with h|h
  · exact .inl (Nat.pow_le_pow_right pq.pos h)
  let J := q^(min α (β*2))
  have hJ : J ∣ (q^β)^2 := by
    rw [← pow_mul]
    exact pow_dvd_pow _ (min_le_right _ _)
  have hJA : J ∣ row a := (pow_dvd_pow _ (min_le_left _ _)).trans hA
  have hs := pair_cross_roots pq hq hab ((pow_dvd_pow q h).trans hA) hR
  have hn := tail_bc_norm hab hJA hB hJ hs
  have hu : a^2*(J*q^β) ≤ b^4*2^7 ∨ J*q^β ≤ b^2*2^5 := by
    rcases le_total ((q^β*m)^2) (b^2) with h1|h1
    · right
      linarith only [hn,h1,Nat.zero_le (b^2)]
    · left
      have hb : a*q^β*m ≤ 2*b^2 := hB.symm.le.trans (row_bound (by omega : 3 ≤ b)).le
      have hv : J*q^β ≤ 23*(q^β*m)^2 := by linarith only [hn,h1]
      linarith only [Nat.mul_le_mul_left (a^2) hv,Nat.pow_le_pow_left hb 2,Nat.zero_le (b^4)]
  rcases le_total α (β*2) with h1|h1
  · rw [show J=q^α by unfold J;rw [min_eq_left h1]] at hu
    rcases hu with hu|hu
    · exact .inr (.inl (by linarith only [hu]))
    · exact .inr (.inr (.inl hu))
  · rw [show J=(q^β)^2 by unfold J;rw [min_eq_right h1,pow_mul]] at hu
    refine .inr (.inr (.inr ?_))
    rcases hu with hu|hu
    · left;linarith only [hu]
    · right;linarith only [hu]

private lemma tail_bc_second {a b N R W L m D H E z : ℕ}
    (ha : 11 ≤ a) (hab : a < b) (hB : row b=a*R*m)
    (hi : W*R+L=D*E) (hd : H*L ≤ D) (hz : b*z=W+a*(L*m))
    (hn : N ≤ z+(a+1)*(L*m)) :
    N*R*H ≤ b^2*D*2^3 ∨ b*N*R ≤ D*E*2^2 := by
  have hb : 0 < b := by omega
  have hc : a+b*(a+1) ≤ 3*a*b := by
    linarith only [Nat.le_mul_of_pos_left b (by omega : 0 < a),
      Nat.le_mul_of_pos_right a hb]
  have ht : a*R*m ≤ 2*b^2 := hB.symm.le.trans (row_bound (by omega : 3 ≤ b)).le
  have hv : b*N*R ≤ D*E+6*b^3*L := by
    linarith only [Nat.mul_le_mul_left (b*R) hn,hi,congrArg (fun t => t*R) hz,
      Nat.mul_le_mul_right (R*m*L) hc,Nat.mul_le_mul_right (b*L) ht,Nat.zero_le L]
  rcases le_or_gt (b*N*R) (D*E*2^2) with h|h
  · exact .inr h
  left
  have hs : b*N*R ≤ 8*b^3*L := by linarith only [hv,h]
  apply Nat.le_of_mul_le_mul_left _ hb
  linarith only [Nat.mul_le_mul_right H hs,Nat.mul_le_mul_right (b^3) hd]

private lemma tail_bc_reverse {a b R L m z : ℕ} (oa : Odd a) (ob : Odd b)
    (oR : Odd R) (ho : Odd (z+L*m)) (hB : row b=a*R*m)
    (hn : R ∣ z+(a+1)*(L*m)) (hs : R ∣ a+b+1) :
    R^2 ≤ R*(z+L*m) ∨ R^2 ≤ L*(a^2+2*a*b+2*a+b) := by
  have ht : R^2 ∣ L*(a+b+1)^2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hs 2) _
  have hu : R^2 ∣ R*(z+(a+1)*(L*m)) := by
    rw [sq R]
    exact mul_dvd_mul (dvd_refl _) hn
  have he : R*(z+L*m)+L*(a+b+1)^2 =
      L*(a^2+2*a*b+2*a+b)+R*(z+(a+1)*(L*m)) := by
    unfold row at hB
    linarith only [congrArg (fun t => L*t) hB]
  apply tail_bc_gap ht hu he
  have hev : Even (a^2+2*a*b+2*a+b) := by
    rw [show a^2+2*a*b+2*a+b = a^2+b+2*(a*b+a) by ring]
    exact ((oa.pow : Odd (a^2)).add_odd ob).add (even_two_mul _)
  intro h
  have hot := oR.mul ho
  rw [h] at hot
  exact (Nat.not_even_iff_odd.mpr hot) (hev.mul_left _)

private lemma tail_bc_fourth {a b R W L m D H E z : ℕ}
    (ha : 11 ≤ a) (hab : a < b) (oa : Odd a) (ob : Odd b)
    (oR : Odd R) (ho : Odd (z+L*m)) (hB : row b=a*R*m)
    (hi : W*R+L=D*E) (hl : 0 < L) (hh : 0 < H) (hd : H*L ≤ D)
    (hz : b*z=W+a*(L*m))
    (hn : R ≤ z+L*m ∨ (R ∣ z+(a+1)*(L*m) ∧ R ∣ a+b+1)) :
    R^2*H ≤ a*b*D*2^4 ∨ a*R^2*H ≤ b^2*D*2^5 ∨ b*R^2 ≤ D*E*2^4 := by
  have hb : 0 < b := by omega
  have hd0 := (Nat.mul_pos hh hl).trans_le hd
  have hr : R^2 ≤ R*(z+L*m) ∨ R^2 ≤ L*(a^2+2*a*b+2*a+b) := by
    rcases hn with h|⟨h,h'⟩
    · left
      rw [sq R]
      exact Nat.mul_le_mul_left _ h
    · exact tail_bc_reverse oa ob oR ho hB h h'
  rcases hr with h|h
  · have hv : b*R^2 ≤ D*E+2*b*R*(L*m) := by
      linarith only [Nat.mul_le_mul_left b h,hi,congrArg (fun t => t*R) hz,
        Nat.mul_le_mul_right (R*L*m) hab.le,Nat.zero_le L]
    rcases le_or_gt (b*R^2) (D*E*2^4) with h1|h1
    · exact .inr (.inr h1)
    have hs : b*R^2 ≤ 4*b*R*(L*m) := by
      linarith only [hv,h1,Nat.zero_le (D*E)]
    have ht : a*R*m ≤ 2*b^2 := hB.symm.le.trans (row_bound (by omega : 3 ≤ b)).le
    have hu : a*R^2 ≤ 8*b^2*L := by
      apply Nat.le_of_mul_le_mul_left _ hb
      linarith only [Nat.mul_le_mul_left a hs,Nat.mul_le_mul_right (b*L) ht]
    right;left
    linarith only [Nat.mul_le_mul_right H hu,Nat.mul_le_mul_right (b^2) hd,
      Nat.mul_pos (pow_pos hb 2) hd0]
  · left
    have ha0 : 0 < a := by omega
    have ht : a^2+2*a*b+2*a+b ≤ 6*a*b := by
      linarith only [Nat.mul_le_mul_left a hab.le,Nat.le_mul_of_pos_left b ha0,
        Nat.le_mul_of_pos_right a hb]
    linarith only [Nat.mul_le_mul_right H h,Nat.mul_le_mul_left (H*L) ht,
      Nat.mul_le_mul_left (a*b) hd,Nat.mul_pos (Nat.mul_pos ha0 hb) hd0]

set_option maxHeartbeats 900000 in
lemma tail_bc_inputs {a b q α β Y L m D H E : ℕ}
    (pq : q.Prime) (hq : 7 ≤ q) (ha : 11 ≤ a) (hab : a < b)
    (oa : Odd a) (ob : Odd b) (oy : Odd (Y*q^α))
    (hA : q^α ∣ row a) (hB : row b = a*q^β*m)
    (hi : Y*q^α*q^β+L=D*E) (hl : 0 < L) (hh : 0 < H) (hd : H*L ≤ D) (hbe : b ∣ E) :
    (q^α*q^β*H ≤ b^2*D*2^3 ∨
      b*q^α*q^β ≤ D*E*2^2 ∨
      (q^β)^2*H ≤ b^2*D*2^3 ∨
      b*(q^β)^2 ≤ D*E*2^2) ∧
    (q^α ≤ q^β ∨
      a^2*q^α*q^β ≤ b^4*2^7 ∨
      q^α*q^β ≤ b^2*2^5 ∨
      a^2*(q^β)^3 ≤ b^4*2^7 ∨
      (q^β)^3 ≤ b^2*2^5) ∧
    (q^α ≤ q^β ∨
      (q^β)^2*H ≤ a*b*D*2^4 ∨
      a*(q^β)^2*H ≤ b^2*D*2^5 ∨
      b*(q^β)^2 ≤ D*E*2^4 ∨
      q^β ≤ a*2^2 ∨
      a^2*q^β ≤ b^2*2^3 ∨
      a*b*q^β ≤ D*E*2^2) := by
  have hR : q^β ∣ row b := by
    rw [hB]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hdiv : b ∣ Y*q^α+a*(L*m) := by
    have ht := dvd_mul_of_dvd_right hbe D
    rw [← hi] at ht
    have hu := dvd_mul_of_dvd_right ht (a*m)
    rw [show a*m*(Y*q^α*q^β+L) = b*((b+1)*(Y*q^α))+(Y*q^α+a*(L*m)) by
      unfold row at hB
      linarith only [congrArg (fun t => t*(Y*q^α)) hB]] at hu
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp hu
  obtain ⟨z,hz'⟩ := hdiv
  have hz := hz'.symm
  have ho : Odd (z+L*m) := by
    have hot : Odd (b*(z+L*m)) := by
      rw [show b*(z+L*m) = Y*q^α+(a+b)*(L*m) by linarith only [hz]]
      exact oy.add_even ((oa.add_odd ob).mul_right _)
    exact hot.of_dvd_nat (dvd_mul_left _ _)
  have hnA := (pow_dvd_pow q (min_le_left α β)).trans hA
  have hnB := (pow_dvd_pow q (min_le_right α β)).trans hR
  have hnW := dvd_mul_of_dvd_right (pow_dvd_pow q (min_le_left α β)) Y
  obtain ⟨hn,hr⟩ := tail_bc_roots hab hnW hnA hz ho (pair_cross_roots pq hq hab hnA hnB)
  refine ⟨?_,tail_bc_third pq hq ha hab hA hB hR,?_⟩
  · have hs := tail_bc_second ha hab hB hi hd hz hn
    rcases le_total α β with h|h
    · rw [min_eq_left h] at hs
      exact hs.elim Or.inl (fun v => .inr (.inl v))
    · rw [min_eq_right h] at hs
      right;right
      rcases hs with hs|hs
      · left;linarith only [hs]
      · right;linarith only [hs]
  · rcases le_total α β with h|h
    · exact .inl (Nat.pow_le_pow_right pq.pos h)
    rw [min_eq_right h] at hr
    have oR : Odd (q^β) := (row_odd ob).of_dvd_nat hR
    have hs := tail_bc_fourth ha hab oa ob oR ho hB hi hl hh hd hz hr
    rcases hs with hs|hs|hs
    · exact .inr (.inl hs)
    · exact .inr (.inr (.inl hs))
    · exact .inr (.inr (.inr (.inl hs)))

set_option maxHeartbeats 1500000 in
lemma SourceTiers.double_cost {a b q α β Y L m D H E : ℕ}
    (pq : q.Prime) (hq : 7 ≤ q) (ha : 11 ≤ a) (hab : a < b)
    (oa : Odd a) (ob : Odd b) (oy : Odd (Y*q^α)) (hA : q^α ∣ row a)
    (hB : row b = a*q^β*m) (hi : Y*q^α*q^β+L=D*E)
    (hl : 0 < L) (hp : 0 < H) (hd : H*L ≤ D) (hbe : b ∣ E)
    (hrb : q^β ∣ row b) (haB : a ∣ row b) (hh : H ≤ D) (he : 2 ≤ E)
    (h4 : b ≤ a^4*2) (hxr : q^α*q^β*2^2 ≤ D*E) (hfl : a^8*b^43 ≤ H^20*E^20)
    (h0 : q^β ≤ a*b*2^3 ∨ (q^α)^2 ≤ a*b*2^3)
    (hc : First a (q^α) H E D ∨ Second a (q^α) H E D ∨ (q^α)^3 ≤ D*E) :
    H^5*(q^α)^7*(q^β)^7 ≤ 2^40*a^2*b^9*E^2*D^7 := by
  have hx : 0 < q^α := pow_pos pq.pos _
  have hr : 0 < q^β := pow_pos pq.pos _
  have he0 : 0 < E := by omega
  have hd0 : 0 < D := by omega
  have ha0 : 0 < a := by omega
  have hb : 0 < b := by omega
  have ha8 : 2^3 ≤ a := by omega
  have hx2 := (Nat.le_of_dvd (by unfold row;omega : 0 < row a) hA).trans (row_bound (by omega)).le
  have hRa : a*q^β ≤ 2*b^2 := (Nat.le_of_dvd (by unfold row;omega : 0 < row b)
    (show a*q^β ∣ row b from ⟨m,hB⟩)).trans (row_bound (by omega)).le
  rw [mul_comm 2] at hx2 hRa
  have h1 := tail_ab_sb pq hq hab hA hrb ha haB
  obtain ⟨h2,h3,h4'⟩ := tail_bc_inputs pq hq ha hab oa ob oy hA hB hi hl hp hd hbe
  by_cases h : (q^α)^3 ≤ D*E
  · exact PairBudget.tail_c_bc3 ha0 hb hx hr hd0 hp he0 hab.le hx2 hRa hh hfl ha8 h4 h h0 h1 h2
  rcases hc with hc|hc|hc
  · obtain ⟨v,w,x,y,_⟩ := hc
    apply PairBudget.tail_c_bc1 ha0 hb hx hr hd0 hp he0 hab.le hRa hh hxr hfl ha8 v
      (by linarith only [w]) h3
    · exact x.imp_right (fun t => by linarith only [t])
    · exact y.imp_right (fun t => by linarith only [t])
  · obtain ⟨v,w,x,_⟩ := hc
    apply PairBudget.tail_c_bc2 ha0 hb hx hr hd0 hp he0 hab.le hx2 hRa hh hxr hfl ha8 v
      (by omega) (by linarith only [w]) h1 h2 h3 h4'
    exact x.imp_right (fun t => by linarith only [t])
  exact (h hc).elim

set_option maxHeartbeats 1700000 in
theorem Data.tail_both (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) (ht : b ∣ sig s) : ¬ a ∣ row b := by
  intro haB
  obtain ⟨hbC,haC⟩ := d.tail_residual bad hc ht haB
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
  have hv : 2 ≤ V := le_trans (by omega : 2 ≤ q-1) (Nat.le_mul_of_pos_right _ hv0)
  have hz : q^(e+1) = 1+c*V := by rw [← d.geom,hS];unfold V;ring
  have hc : c ∣ sig (q^e) := ⟨v,hS⟩
  obtain ⟨he,hh,hhv,_,hxr,hfl,hst,h0,_⟩ := d.tail_tiers bad hc ht hbC hv hz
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
  have haE : a ∣ E := haH.dvd_of_dvd_mul_left (haC.trans hCH)
  have hbH := ((Nat.coprime_primes d.pb d.pq).mpr (d.qa.trans hab).ne').pow_right γ
  have hbe : b ∣ E := hbH.dvd_of_dvd_mul_left (hbC.trans hCH)
  let i := 1+(sig s).factorization q+α+β
  have hi : Y = q^i := by
    unfold i Y X R tailQ
    rw [pow_add,pow_add,pow_add,pow_one]
  have hra := ((Nat.coprime_primes d.pa d.pq).mpr d.qa.ne').pow_right β
  obtain ⟨m,hm⟩ := hra.mul_dvd_of_dvd_of_dvd haB hrb
  have ho : Odd (q*tailQ q s*q^α) := (d.oq.mul d.oq.pow).mul d.oq.pow
  have htier := SourceTiers.ranges (H:=H) (V:=V) (E:=E) (show 7 ≤ a by omega)
    d.pq.pos (show X=q^α by rfl) hi (by unfold i;omega) hxa hL0 (by rw [mul_comm,← hL];omega)
    (by omega) (by rw [hve];exact dvd_mul_of_dvd_right haE _) hy.1 hy.2
  apply bad
  apply split_absorb hq d.pb.pos hp (show 0 < V by omega) (by omega) hE hst
  exact SourceTiers.double_cost d.pq hq ha11 hab d.oa d.ob ho hxa hm hve hL0 hp
    (by rw [← hL];omega) hbe hrb haB hhv he (d.tail_four ht) hxr hfl h0 htier

end RedBOneOutsideHighValuationAux
