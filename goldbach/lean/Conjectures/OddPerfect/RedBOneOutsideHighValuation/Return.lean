import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Cross

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace PairBudget

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma tail_a_sc_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp u ⟨0,1,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v2 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨1,0,0,0,1,0,0,0⟩)
    (v4 : cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨1,0,0,0,1,0,1,0⟩)
    (v5 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨1,0,0,0,1,0,1,0⟩)
    (v6 : cmp u ⟨0,0,0,0,0,0,0,3⟩ ⟨1,0,0,0,0,0,0,0⟩)
    (v7 : cmp u ⟨0,0,0,0,0,0,0,2⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (c0 : cmp u ⟨0,0,0,0,0,2,0,0⟩ ⟨0,0,0,0,0,0,1,7⟩ ∨
      cmp u ⟨0,0,0,0,0,8,0,0⟩ ⟨2,0,0,0,2,0,3,2⟩ ∨
      cmp u ⟨0,0,0,0,0,8,0,0⟩ ⟨5,0,0,0,5,0,0,7⟩)
    (c1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩)
    (c2 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,4⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,4⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,1,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨0,0,0,0,4,0,0,4⟩ ∨
      cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨0,1,0,0,1,0,0,4⟩)
    (c3 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,5⟩ ∨
      cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,5⟩)
    (c4 : cmp u ⟨0,1,2,1,0,0,0,0⟩ ⟨2,0,0,0,1,0,1,5⟩ ∨
      cmp u ⟨0,0,2,1,0,1,0,0⟩ ⟨3,0,0,0,1,0,0,5⟩ ∨
      cmp u ⟨0,1,0,0,0,0,0,0⟩ ⟨1,0,0,0,0,0,0,6⟩ ∨
      cmp u ⟨0,0,0,0,0,1,1,0⟩ ⟨2,0,0,0,0,0,0,6⟩)
    (c5 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩ ∨
      cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,6⟩ ∨
      cmp u ⟨0,1,4,0,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,6⟩ ∨
      cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,6⟩ ∨
      cmp u ⟨0,1,1,1,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,6⟩)
    (c6 : cmp u ⟨0,0,4,2,0,0,0,0⟩ ⟨0,1,0,0,2,0,2,6⟩ ∨
      cmp u ⟨0,0,4,2,0,2,0,0⟩ ⟨8,1,0,0,2,0,0,12⟩ ∨
      cmp u ⟨2,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,8⟩ ∨
      cmp u ⟨0,0,0,0,0,2,2,0⟩ ⟨6,1,0,0,0,0,0,14⟩)
    (c7 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,2,0,0,0,0,0⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩ ∨
      cmp u ⟨0,1,2,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,1,2,0,0,0,0,0⟩ ⟨2,0,0,0,1,0,0,1⟩)
    (c8 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,2,0,0,0,0,0⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩ ∨
      cmp u ⟨0,1,2,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,2,5,0,0,0,0,0⟩ ⟨4,0,0,0,2,0,0,7⟩ ∨
      cmp u ⟨0,0,5,0,0,0,0,0⟩ ⟨0,0,0,0,6,0,0,7⟩ ∨
      cmp u ⟨0,2,2,0,0,1,0,0⟩ ⟨4,0,0,0,2,0,0,7⟩ ∨
      cmp u ⟨0,0,2,0,0,1,0,0⟩ ⟨0,0,0,0,6,0,0,7⟩ ∨
      cmp u ⟨0,2,3,1,0,0,0,0⟩ ⟨4,0,0,0,2,0,0,7⟩ ∨
      cmp u ⟨0,0,3,1,0,0,0,0⟩ ⟨0,0,0,0,6,0,0,7⟩)
    (c9 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,2,0,0,0,0,0⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩ ∨
      cmp u ⟨0,1,2,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,1,3,0,0,0,0,0⟩ ⟨2,0,0,0,1,0,0,5⟩ ∨
      cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,5⟩ ∨
      cmp u ⟨0,2,3,0,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,5⟩ ∨
      cmp u ⟨0,1,0,0,0,1,0,0⟩ ⟨2,0,0,0,1,0,0,5⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,3,0,0,5⟩ ∨
      cmp u ⟨0,2,0,0,0,1,0,0⟩ ⟨4,0,0,0,0,0,0,5⟩ ∨
      cmp u ⟨0,1,1,1,0,0,0,0⟩ ⟨2,0,0,0,1,0,0,5⟩ ∨
      cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,5⟩ ∨
      cmp u ⟨0,2,1,1,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,5⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨9,9,0,0,7,0,2,40⟩ := by
  rcases c1 with t8|t8
  · rcases c3 with t9|t9|t9
    · exact finish 3 ⟨0,0,0,0,0,0,0,136⟩ hu
          (mul (mul (raise 67 v0) (mul (raise 40 v1) (raise 5 v4))) (mul (mul v5 (raise 8 v6)) (mul (raise 15 v7) (raise 20 t9)))) (by decide) rfl
    · rcases c2 with t10|t10|t10|t10|t10|t10
      · rcases c0 with t11|t11|t11
        · exact finish 2 ⟨0,0,0,0,0,0,0,25⟩ hu
              (mul (mul (raise 8 v1) (mul (raise 11 v2) (raise 2 v4))) (mul (raise 2 t9) (mul (raise 3 t10) (raise 2 t11)))) (by decide) rfl
        · rcases c5 with t12|t12|t12|t12|t12
          · exact finish 9 ⟨0,0,0,0,0,0,0,448⟩ hu
                (mul (mul v0 (mul (raise 15 v4) (raise 3 v5))) (mul (mul (raise 64 v6) (raise 45 v7)) (mul (raise 40 t9) (raise 60 t12)))) (by decide) rfl
          · exact finish 24 ⟨0,0,0,0,0,0,0,539⟩ hu
                (mul (mul (raise 84 v1) (mul (raise 131 v2) (raise 40 v4))) (mul (mul (raise 8 v5) (raise 4 v7)) (mul (raise 29 t10) (raise 19 t12)))) (by decide) rfl
          · exact finish 24 ⟨0,0,0,0,0,0,0,501⟩ hu
                (mul (mul (raise 8 v1) (mul (raise 131 v2) (raise 40 v4))) (mul (mul (raise 8 v5) (raise 4 v7)) (mul (raise 29 t10) (raise 38 t12)))) (by decide) rfl
          · exact finish 12 ⟨0,0,0,0,0,0,0,241⟩ hu
                (mul (mul (raise 42 v1) (mul (raise 57 v2) (raise 20 v4))) (mul (mul (raise 4 v5) (raise 20 t8)) (mul (raise 5 t10) (raise 18 t12)))) (by decide) rfl
          · exact finish 32 ⟨0,0,0,0,0,0,0,533⟩ hu
                (mul (mul (raise 90 v1) (mul (raise 159 v2) (raise 4 v5))) (mul (mul (raise 38 t9) (raise 45 t10)) (mul (raise 20 t11) (raise 16 t12)))) (by decide) rfl
        · rcases c5 with t12|t12|t12|t12|t12
          · exact finish 9 ⟨0,0,0,0,0,0,0,448⟩ hu
                (mul (mul v0 (mul (raise 15 v4) (raise 3 v5))) (mul (mul (raise 64 v6) (raise 45 v7)) (mul (raise 40 t9) (raise 60 t12)))) (by decide) rfl
          · exact finish 64 ⟨0,0,0,0,0,0,0,1829⟩ hu
                (mul (mul (raise 124 v1) (mul (raise 301 v2) (raise 128 v5))) (mul (mul (raise 44 v7) (raise 19 t10)) (mul (raise 40 t11) (raise 49 t12)))) (by decide) rfl
          · exact finish 64 ⟨0,0,0,0,0,0,0,1699⟩ hu
                (mul (mul (raise 305 v2) (mul (raise 128 v5) (raise 30 t8))) (mul (mul (raise 14 t9) (raise 15 t10)) (mul (raise 40 t11) (raise 62 t12)))) (by decide) rfl
          · exact finish 32 ⟨0,0,0,0,0,0,0,826⟩ hu
                (mul (mul (raise 62 v1) (mul (raise 137 v2) (raise 64 v5))) (mul (mul (raise 30 t8) (raise 15 t9)) (mul (raise 20 t11) (raise 23 t12)))) (by decide) rfl
          · exact finish 32 ⟨0,0,0,0,0,0,0,763⟩ hu
                (mul (mul (raise 30 v1) (mul (raise 129 v2) (raise 64 v5))) (mul (mul (raise 38 t9) (raise 15 t10)) (mul (raise 20 t11) (raise 16 t12)))) (by decide) rfl
      · exact finish 24 ⟨0,0,0,0,0,0,0,492⟩ hu
            (mul (mul (raise 84 v1) (mul (raise 114 v2) (raise 40 v4))) (mul (mul (raise 8 v5) (raise 37 t8)) (mul (raise 13 t9) (raise 46 t10)))) (by decide) rfl
      · rcases c4 with t11|t11|t11|t11
        · rcases c7 with t12|t12|t12|t12|t12
          · exact finish 9 ⟨0,0,0,0,0,0,0,448⟩ hu
                (mul (mul v0 (mul (raise 15 v4) (raise 3 v5))) (mul (mul (raise 64 v6) (raise 45 v7)) (mul (raise 40 t9) (raise 60 t12)))) (by decide) rfl
          · rcases c5 with t13|t13|t13|t13|t13
            · exact finish 9 ⟨0,0,0,0,0,0,0,448⟩ hu
                  (mul (mul v0 (mul (raise 15 v4) (raise 3 v5))) (mul (mul (raise 64 v6) (raise 45 v7)) (mul (raise 40 t9) (raise 60 t13)))) (by decide) rfl
            · exact finish 8 ⟨0,0,0,0,0,0,0,100⟩ hu
                  (mul (mul (raise 22 v1) (mul (raise 44 v2) (raise 4 v4))) (mul (mul (raise 10 t10) (raise 12 t11)) (mul (raise 28 t12) (raise 9 t13)))) (by decide) rfl
            · rcases c6 with t14|t14|t14|t14
              · exact finish 4 ⟨0,0,0,0,0,0,0,59⟩ hu
                    (mul (mul (raise 5 v1) (mul (raise 22 v2) (raise 2 v4))) (mul (mul (raise 5 t10) (raise 14 t12)) (mul (raise 6 t13) (raise 3 t14)))) (by decide) rfl
              · exact finish 14 ⟨0,0,0,0,0,0,0,265⟩ hu
                    (mul (mul (raise 7 v1) (mul (raise 68 v2) (raise 16 v4))) (mul (mul (raise 13 t10) (raise 12 t11)) (mul (raise 4 t12) (raise 9 t14)))) (by decide) rfl
              · exact finish 20 ⟨0,0,0,0,0,0,0,367⟩ hu
                    (mul (mul (raise 73 v1) (mul (raise 128 v2) (raise 28 v4))) (mul (mul (raise 25 t10) (raise 12 t11)) (mul (raise 16 t12) (raise 9 t14)))) (by decide) rfl
              · exact finish 10 ⟨0,0,0,0,0,0,0,179⟩ hu
                    (mul (mul (raise 17 v1) (mul (raise 58 v2) (raise 14 v4))) (mul (mul (raise 11 t10) (raise 12 t11)) (mul (raise 2 t12) (raise 3 t14)))) (by decide) rfl
            · exact finish 4 ⟨0,0,0,0,0,0,0,81⟩ hu
                  (mul (mul (raise 8 v1) (mul (raise 21 v2) (raise 8 v3))) (mul (mul (raise 4 v4) (raise 3 t10)) (mul (raise 4 t11) (raise 3 t13)))) (by decide) rfl
            · exact finish 24 ⟨0,0,0,0,0,0,0,522⟩ hu
                  (mul (mul (raise 47 v1) (mul (raise 143 v2) (raise 40 v4))) (mul (mul (raise 2 v5) (raise 30 t10)) (mul (raise 6 t11) (raise 17 t13)))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,0,0,0,51⟩ hu
                (mul (mul (raise 4 v1) (mul (raise 12 v2) (raise 4 v3))) (mul (raise 2 v4) (mul (raise 2 t11) (raise 3 t12)))) (by decide) rfl
          · exact finish 3 ⟨0,0,0,0,0,0,0,87⟩ hu
                (mul (mul (raise 18 v2) (mul (raise 6 v3) (raise 3 v4))) (mul (mul (raise 5 v7) t10) (mul (raise 3 t11) (raise 6 t12)))) (by decide) rfl
          · rcases c8 with t13|t13|t13|t13|t13|t13|t13|t13|t13|t13
            · exact finish 9 ⟨0,0,0,0,0,0,0,508⟩ hu
                  (mul (mul (raise 106 v0) (mul (raise 15 v4) (raise 3 v5))) (mul (mul (raise 79 v6) (raise 10 t9)) (mul (raise 45 t12) (raise 60 t13)))) (by decide) rfl
            · exact finish 26 ⟨0,0,0,0,0,0,0,709⟩ hu
                  (mul (mul (raise 165 v2) (mul (raise 35 v4) (raise 7 v5))) (mul (mul (raise 11 t10) (raise 10 t11)) (mul (raise 86 t12) (raise 25 t13)))) (by decide) rfl
            · exact finish 2 ⟨0,0,0,0,0,0,0,53⟩ hu
                  (mul (mul (raise 12 v2) (mul (raise 4 v3) (raise 2 v4))) (mul (raise 2 t11) (mul (raise 4 t12) t13))) (by decide) rfl
            · exact finish 3 ⟨0,0,0,0,0,0,0,87⟩ hu
                  (mul (mul (raise 18 v2) (mul (raise 6 v3) (raise 3 v4))) (mul (mul (raise 5 v7) t10) (mul (raise 3 t11) (raise 6 t13)))) (by decide) rfl
            · exact finish 4 ⟨0,0,0,0,0,0,0,99⟩ hu
                  (mul (mul (raise 24 v2) (mul (raise 8 v3) (raise 4 v4))) (mul (mul t10 (raise 4 t11)) (mul (raise 6 t12) t13))) (by decide) rfl
            · rcases c9 with t14|t14|t14|t14|t14|t14|t14|t14|t14|t14|t14|t14|t14
              · exact finish 9 ⟨0,0,0,0,0,0,0,508⟩ hu
                    (mul (mul (raise 106 v0) (mul (raise 15 v4) (raise 3 v5))) (mul (mul (raise 79 v6) (raise 10 t9)) (mul (raise 45 t12) (raise 60 t14)))) (by decide) rfl
              · exact finish 40 ⟨0,0,0,0,0,0,0,1106⟩ hu
                    (mul (mul (raise 253 v2) (mul (raise 53 v4) (raise 15 v5))) (mul (mul (raise 12 t11) (raise 134 t12)) (mul (raise 11 t13) (raise 41 t14)))) (by decide) rfl
              · exact finish 2 ⟨0,0,0,0,0,0,0,53⟩ hu
                    (mul (mul (raise 12 v2) (mul (raise 4 v3) (raise 2 v4))) (mul (raise 2 t11) (mul (raise 4 t12) t14))) (by decide) rfl
              · exact finish 5 ⟨0,0,0,0,0,0,0,146⟩ hu
                    (mul (mul (raise 30 v2) (mul (raise 10 v3) (raise 5 v4))) (mul (mul (raise 9 v7) (raise 5 t11)) (mul t13 (raise 10 t14)))) (by decide) rfl
              · exact finish 6 ⟨0,0,0,0,0,0,0,151⟩ hu
                    (mul (mul (raise 36 v2) (mul (raise 12 v3) (raise 6 v4))) (mul (mul (raise 6 t11) (raise 11 t12)) (mul t13 t14))) (by decide) rfl
              · exact finish 3 ⟨0,0,0,0,0,0,0,76⟩ hu
                    (mul (mul (raise 18 v2) (mul (raise 6 v3) (raise 3 v4))) (mul (raise 3 t11) (mul (raise 6 t12) t14))) (by decide) rfl
              · exact finish 4 ⟨0,0,0,0,0,0,0,98⟩ hu
                    (mul (mul (raise 24 v2) (mul (raise 8 v3) (raise 4 v4))) (mul (mul (raise 4 t11) (raise 6 t12)) (mul t13 t14))) (by decide) rfl
              · exact finish 10 ⟨0,0,0,0,0,0,0,249⟩ hu
                    (mul (mul (raise 61 v2) (mul (raise 15 v3) (raise 11 v4))) (mul (mul (raise 9 t11) (raise 21 t12)) (mul (raise 2 t13) (raise 2 t14)))) (by decide) rfl
              · exact finish 4 ⟨0,0,0,0,0,0,0,99⟩ hu
                    (mul (mul (raise 25 v2) (mul (raise 3 v3) (raise 5 v4))) (mul (raise 3 t11) (mul (raise 11 t12) (raise 2 t14)))) (by decide) rfl
              · exact finish 6 ⟨0,0,0,0,0,0,0,143⟩ hu
                    (mul (mul (raise 37 v2) (mul (raise 7 v3) (raise 7 v4))) (mul (mul (raise 5 t11) (raise 11 t12)) (mul (raise 2 t13) (raise 2 t14)))) (by decide) rfl
              · exact finish 9 ⟨0,0,0,0,0,0,0,288⟩ hu
                    (mul (mul v0 (mul (raise 56 v2) (raise 15 v4))) (mul (mul (raise 3 v5) (raise 13 v7)) (mul (raise 28 t12) (raise 4 t14)))) (by decide) rfl
              · exact finish 3 ⟨0,0,0,0,0,0,0,94⟩ hu
                    (mul (mul (raise 18 v2) (mul (raise 5 v4) v5)) (mul (raise 3 v6) (mul (raise 9 t12) (raise 2 t14)))) (by decide) rfl
              · exact finish 60 ⟨0,0,0,0,0,0,0,1851⟩ hu
                    (mul (mul (raise 375 v2) (mul (raise 100 v4) (raise 20 v5))) (mul (mul (raise 74 v7) (raise 160 t12)) (mul (raise 11 t13) (raise 25 t14)))) (by decide) rfl
            · exact finish 6 ⟨0,0,0,0,0,0,0,145⟩ hu
                  (mul (mul (raise 37 v2) (mul (raise 7 v3) (raise 7 v4))) (mul (mul (raise 2 t10) (raise 5 t11)) (mul (raise 11 t12) (raise 2 t13)))) (by decide) rfl
            · rcases c9 with t14|t14|t14|t14|t14|t14|t14|t14|t14|t14|t14|t14|t14
              · exact finish 9 ⟨0,0,0,0,0,0,0,508⟩ hu
                    (mul (mul (raise 106 v0) (mul (raise 15 v4) (raise 3 v5))) (mul (mul (raise 79 v6) (raise 10 t9)) (mul (raise 45 t12) (raise 60 t14)))) (by decide) rfl
              · exact finish 26 ⟨0,0,0,0,0,0,0,709⟩ hu
                    (mul (mul (raise 165 v2) (mul (raise 35 v4) (raise 7 v5))) (mul (mul (raise 11 t10) (raise 10 t11)) (mul (raise 86 t12) (raise 25 t14)))) (by decide) rfl
              · exact finish 2 ⟨0,0,0,0,0,0,0,53⟩ hu
                    (mul (mul (raise 12 v2) (mul (raise 4 v3) (raise 2 v4))) (mul (raise 2 t11) (mul (raise 4 t12) t14))) (by decide) rfl
              · exact finish 8 ⟨0,0,0,0,0,0,0,237⟩ hu
                    (mul (mul (raise 49 v2) (mul (raise 11 v3) (raise 9 v4))) (mul (mul (raise 17 v7) (raise 7 t11)) (mul (raise 2 t13) (raise 19 t14)))) (by decide) rfl
              · exact finish 4 ⟨0,0,0,0,0,0,0,100⟩ hu
                    (mul (mul (raise 24 v2) (mul (raise 8 v3) (raise 4 v4))) (mul (mul t10 (raise 4 t11)) (mul (raise 7 t12) t14))) (by decide) rfl
              · exact finish 3 ⟨0,0,0,0,0,0,0,76⟩ hu
                    (mul (mul (raise 18 v2) (mul (raise 6 v3) (raise 3 v4))) (mul (raise 3 t11) (mul (raise 6 t12) t14))) (by decide) rfl
              · exact finish 6 ⟨0,0,0,0,0,0,0,143⟩ hu
                    (mul (mul (raise 37 v2) (mul (raise 7 v3) (raise 7 v4))) (mul (mul (raise 5 t11) (raise 11 t12)) (mul (raise 2 t13) (raise 2 t14)))) (by decide) rfl
              · exact finish 4 ⟨0,0,0,0,0,0,0,98⟩ hu
                    (mul (mul (raise 25 v2) (mul (raise 3 v3) (raise 5 v4))) (mul (mul (raise 3 t11) (raise 10 t12)) (mul t13 t14))) (by decide) rfl
              · exact finish 4 ⟨0,0,0,0,0,0,0,99⟩ hu
                    (mul (mul (raise 25 v2) (mul (raise 3 v3) (raise 5 v4))) (mul (raise 3 t11) (mul (raise 11 t12) (raise 2 t14)))) (by decide) rfl
              · rcases c0 with t15|t15|t15
                · exact finish 2 ⟨0,0,0,0,0,0,0,38⟩ hu
                      (mul (mul (raise 13 v2) (mul (raise 2 v4) t11)) (mul (mul (raise 5 t12) t13) (mul t14 t15))) (by decide) rfl
                · exact finish 2 ⟨0,0,0,0,0,0,0,43⟩ hu
                      (mul (mul (raise 13 v2) (mul t11 (raise 5 t12))) (mul t13 (mul t14 t15))) (by decide) rfl
                · exact finish 5 ⟨0,0,0,0,0,0,0,160⟩ hu
                      (mul (mul (raise 3 v0) (mul (raise 28 v2) (raise 3 v4))) (mul (mul (raise 7 v5) v7) (mul (raise 14 t12) (raise 2 t15)))) (by decide) rfl
              · exact finish 9 ⟨0,0,0,0,0,0,0,288⟩ hu
                    (mul (mul v0 (mul (raise 56 v2) (raise 15 v4))) (mul (mul (raise 3 v5) (raise 13 v7)) (mul (raise 28 t12) (raise 4 t14)))) (by decide) rfl
              · exact finish 3 ⟨0,0,0,0,0,0,0,94⟩ hu
                    (mul (mul (raise 18 v2) (mul (raise 5 v4) v5)) (mul (raise 3 v6) (mul (raise 9 t12) (raise 2 t14)))) (by decide) rfl
              · exact finish 36 ⟨0,0,0,0,0,0,0,1104⟩ hu
                    (mul (mul (raise 225 v2) (mul (raise 60 v4) (raise 12 v5))) (mul (mul (raise 40 v7) (raise 11 t10)) (mul (raise 96 t12) (raise 15 t14)))) (by decide) rfl
            · exact finish 9 ⟨0,0,0,0,0,0,0,284⟩ hu
                  (mul (mul v0 (mul (raise 56 v2) (raise 15 v4))) (mul (mul (raise 3 v5) (raise 13 v7)) (mul (raise 24 t12) (raise 4 t13)))) (by decide) rfl
            · exact finish 11 ⟨0,0,0,0,0,0,0,322⟩ hu
                  (mul (mul (raise 11 v1) (mul (raise 67 v2) (raise 7 v3))) (mul (mul (raise 16 v4) (raise 6 v5)) (mul (raise 24 t12) (raise 4 t13)))) (by decide) rfl
        · exact finish 7 ⟨0,0,0,0,0,0,0,244⟩ hu
              (mul (mul (raise 23 v0) (mul (raise 20 v2) (raise 5 v4))) (mul (mul (raise 9 v5) (raise 12 v6)) (mul (raise 15 v7) (raise 20 t11)))) (by decide) rfl
        · exact finish 12 ⟨0,0,0,0,0,0,0,115⟩ hu
              (mul (mul (raise 26 v1) (mul (raise 80 v2) (raise 20 v4))) (mul (mul (raise 4 v5) (raise 3 t9)) (mul (raise 15 t10) (raise 32 t11)))) (by decide) rfl
        · exact finish 5 ⟨0,0,0,0,0,0,0,136⟩ hu
              (mul (mul (raise 13 v0) (mul (raise 12 v2) (raise 3 v4))) (mul (mul (raise 23 v5) (raise 9 v7)) (mul (raise 4 t9) (raise 16 t11)))) (by decide) rfl
      · rcases c4 with t11|t11|t11|t11
        · rcases c7 with t12|t12|t12|t12|t12
          · exact finish 9 ⟨0,0,0,0,0,0,0,528⟩ hu
                (mul (mul (raise 41 v0) (mul (raise 15 v4) (raise 3 v5))) (mul (mul (raise 104 v6) (raise 5 v7)) (mul (raise 40 t10) (raise 60 t12)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,16⟩ hu
                (mul (mul v1 (mul (raise 5 v2) (raise 3 v3))) (mul (raise 2 t10) (mul (raise 2 t11) (raise 2 t12)))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,0,0,0,51⟩ hu
                (mul (mul (raise 4 v1) (mul (raise 12 v2) (raise 4 v3))) (mul (raise 2 v4) (mul (raise 2 t11) (raise 3 t12)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,28⟩ hu
                (mul (mul (raise 6 v2) (mul (raise 2 v3) v4)) (mul (mul v7 t8) (mul t11 (raise 2 t12)))) (by decide) rfl
          · rcases c8 with t13|t13|t13|t13|t13|t13|t13|t13|t13|t13
            · exact finish 3 ⟨0,0,0,0,0,0,0,176⟩ hu
                  (mul (mul (raise 22 v0) (mul (raise 5 v4) v5)) (mul (mul (raise 33 v6) (raise 10 t10)) (mul (raise 5 t12) (raise 20 t13)))) (by decide) rfl
            · exact finish 6 ⟨0,0,0,0,0,0,0,154⟩ hu
                  (mul (mul (raise 38 v2) (mul (raise 8 v4) (raise 5 t8))) (mul (mul t10 (raise 4 t11)) (mul (raise 19 t12) (raise 6 t13)))) (by decide) rfl
            · exact finish 2 ⟨0,0,0,0,0,0,0,53⟩ hu
                  (mul (mul (raise 12 v2) (mul (raise 4 v3) (raise 2 v4))) (mul (raise 2 t11) (mul (raise 4 t12) t13))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,0,0,0,28⟩ hu
                  (mul (mul (raise 6 v2) (mul (raise 2 v3) v4)) (mul (mul v7 t8) (mul t11 (raise 2 t13)))) (by decide) rfl
            · exact finish 2 ⟨0,0,0,0,0,0,0,48⟩ hu
                  (mul (mul (raise 12 v2) (mul (raise 4 v3) (raise 2 v4))) (mul (mul t8 (raise 2 t11)) (mul (raise 2 t12) t13))) (by decide) rfl
            · rcases c9 with t14|t14|t14|t14|t14|t14|t14|t14|t14|t14|t14|t14|t14
              · exact finish 9 ⟨0,0,0,0,0,0,0,528⟩ hu
                    (mul (mul (raise 41 v0) (mul (raise 15 v4) (raise 3 v5))) (mul (mul (raise 104 v6) (raise 5 v7)) (mul (raise 40 t10) (raise 60 t14)))) (by decide) rfl
              · exact finish 40 ⟨0,0,0,0,0,0,0,1106⟩ hu
                    (mul (mul (raise 253 v2) (mul (raise 53 v4) (raise 15 v5))) (mul (mul (raise 12 t11) (raise 134 t12)) (mul (raise 11 t13) (raise 41 t14)))) (by decide) rfl
              · exact finish 2 ⟨0,0,0,0,0,0,0,53⟩ hu
                    (mul (mul (raise 12 v2) (mul (raise 4 v3) (raise 2 v4))) (mul (raise 2 t11) (mul (raise 4 t12) t14))) (by decide) rfl
              · exact finish 5 ⟨0,0,0,0,0,0,0,146⟩ hu
                    (mul (mul (raise 30 v2) (mul (raise 10 v3) (raise 5 v4))) (mul (mul (raise 9 v7) (raise 5 t11)) (mul t13 (raise 10 t14)))) (by decide) rfl
              · exact finish 6 ⟨0,0,0,0,0,0,0,151⟩ hu
                    (mul (mul (raise 36 v2) (mul (raise 12 v3) (raise 6 v4))) (mul (mul (raise 6 t11) (raise 11 t12)) (mul t13 t14))) (by decide) rfl
              · exact finish 3 ⟨0,0,0,0,0,0,0,76⟩ hu
                    (mul (mul (raise 18 v2) (mul (raise 6 v3) (raise 3 v4))) (mul (raise 3 t11) (mul (raise 6 t12) t14))) (by decide) rfl
              · exact finish 4 ⟨0,0,0,0,0,0,0,98⟩ hu
                    (mul (mul (raise 24 v2) (mul (raise 8 v3) (raise 4 v4))) (mul (mul (raise 4 t11) (raise 6 t12)) (mul t13 t14))) (by decide) rfl
              · exact finish 10 ⟨0,0,0,0,0,0,0,249⟩ hu
                    (mul (mul (raise 61 v2) (mul (raise 15 v3) (raise 11 v4))) (mul (mul (raise 9 t11) (raise 21 t12)) (mul (raise 2 t13) (raise 2 t14)))) (by decide) rfl
              · exact finish 4 ⟨0,0,0,0,0,0,0,99⟩ hu
                    (mul (mul (raise 25 v2) (mul (raise 3 v3) (raise 5 v4))) (mul (raise 3 t11) (mul (raise 11 t12) (raise 2 t14)))) (by decide) rfl
              · exact finish 6 ⟨0,0,0,0,0,0,0,143⟩ hu
                    (mul (mul (raise 37 v2) (mul (raise 7 v3) (raise 7 v4))) (mul (mul (raise 5 t11) (raise 11 t12)) (mul (raise 2 t13) (raise 2 t14)))) (by decide) rfl
              · exact finish 30 ⟨0,0,0,0,0,0,0,960⟩ hu
                    (mul (mul (raise 187 v2) (mul (raise 50 v4) (raise 10 v5))) (mul (mul (raise 44 v7) t10) (mul (raise 92 t12) (raise 13 t14)))) (by decide) rfl
              · exact finish 3 ⟨0,0,0,0,0,0,0,94⟩ hu
                    (mul (mul (raise 18 v2) (mul (raise 5 v4) v5)) (mul (raise 3 v6) (mul (raise 9 t12) (raise 2 t14)))) (by decide) rfl
              · exact finish 18 ⟨0,0,0,0,0,0,0,563⟩ hu
                    (mul (mul (raise 107 v2) (mul (raise 30 v4) (raise 6 v5))) (mul (mul (raise 42 v7) (raise 11 t10)) (mul (raise 37 t12) (raise 13 t14)))) (by decide) rfl
            · exact finish 6 ⟨0,0,0,0,0,0,0,124⟩ hu
                  (mul (mul (raise 38 v2) (mul (raise 8 v4) (raise 5 t8))) (mul (mul t10 (raise 4 t11)) (mul (raise 7 t12) (raise 6 t13)))) (by decide) rfl
            · rcases c9 with t14|t14|t14|t14|t14|t14|t14|t14|t14|t14|t14|t14|t14
              · exact finish 3 ⟨0,0,0,0,0,0,0,176⟩ hu
                    (mul (mul (raise 22 v0) (mul (raise 5 v4) v5)) (mul (mul (raise 33 v6) (raise 10 t10)) (mul (raise 5 t12) (raise 20 t14)))) (by decide) rfl
              · exact finish 38 ⟨0,0,0,0,0,0,0,999⟩ hu
                    (mul (mul (raise 242 v2) (mul (raise 52 v4) (raise 6 v5))) (mul (mul (raise 18 t11) (raise 124 t12)) (mul (raise 11 t13) (raise 23 t14)))) (by decide) rfl
              · exact finish 2 ⟨0,0,0,0,0,0,0,53⟩ hu
                    (mul (mul (raise 12 v2) (mul (raise 4 v3) (raise 2 v4))) (mul (raise 2 t11) (mul (raise 4 t12) t14))) (by decide) rfl
              · exact finish 8 ⟨0,0,0,0,0,0,0,237⟩ hu
                    (mul (mul (raise 49 v2) (mul (raise 11 v3) (raise 9 v4))) (mul (mul (raise 17 v7) (raise 7 t11)) (mul (raise 2 t13) (raise 19 t14)))) (by decide) rfl
              · exact finish 1 ⟨0,0,0,0,0,0,0,25⟩ hu
                    (mul (mul (raise 6 v2) (mul (raise 2 v3) v4)) (mul (mul v7 t11) (mul t12 t14))) (by decide) rfl
              · exact finish 3 ⟨0,0,0,0,0,0,0,76⟩ hu
                    (mul (mul (raise 18 v2) (mul (raise 6 v3) (raise 3 v4))) (mul (raise 3 t11) (mul (raise 6 t12) t14))) (by decide) rfl
              · exact finish 6 ⟨0,0,0,0,0,0,0,143⟩ hu
                    (mul (mul (raise 37 v2) (mul (raise 7 v3) (raise 7 v4))) (mul (mul (raise 5 t11) (raise 11 t12)) (mul (raise 2 t13) (raise 2 t14)))) (by decide) rfl
              · exact finish 4 ⟨0,0,0,0,0,0,0,98⟩ hu
                    (mul (mul (raise 25 v2) (mul (raise 3 v3) (raise 5 v4))) (mul (mul (raise 3 t11) (raise 10 t12)) (mul t13 t14))) (by decide) rfl
              · exact finish 4 ⟨0,0,0,0,0,0,0,99⟩ hu
                    (mul (mul (raise 25 v2) (mul (raise 3 v3) (raise 5 v4))) (mul (raise 3 t11) (mul (raise 11 t12) (raise 2 t14)))) (by decide) rfl
              · rcases c0 with t15|t15|t15
                · exact finish 2 ⟨0,0,0,0,0,0,0,38⟩ hu
                      (mul (mul (raise 13 v2) (mul (raise 2 v4) t11)) (mul (mul (raise 5 t12) t13) (mul t14 t15))) (by decide) rfl
                · exact finish 2 ⟨0,0,0,0,0,0,0,43⟩ hu
                      (mul (mul (raise 13 v2) (mul t11 (raise 5 t12))) (mul t13 (mul t14 t15))) (by decide) rfl
                · exact finish 5 ⟨0,0,0,0,0,0,0,160⟩ hu
                      (mul (mul (raise 3 v0) (mul (raise 28 v2) (raise 3 v4))) (mul (mul (raise 7 v5) v7) (mul (raise 14 t12) (raise 2 t15)))) (by decide) rfl
              · exact finish 30 ⟨0,0,0,0,0,0,0,960⟩ hu
                    (mul (mul (raise 187 v2) (mul (raise 50 v4) (raise 10 v5))) (mul (mul (raise 44 v7) t10) (mul (raise 92 t12) (raise 13 t14)))) (by decide) rfl
              · exact finish 3 ⟨0,0,0,0,0,0,0,94⟩ hu
                    (mul (mul (raise 18 v2) (mul (raise 5 v4) v5)) (mul (raise 3 v6) (mul (raise 9 t12) (raise 2 t14)))) (by decide) rfl
              · exact finish 18 ⟨0,0,0,0,0,0,0,563⟩ hu
                    (mul (mul (raise 107 v2) (mul (raise 30 v4) (raise 6 v5))) (mul (mul (raise 42 v7) (raise 11 t10)) (mul (raise 37 t12) (raise 13 t14)))) (by decide) rfl
            · exact finish 30 ⟨0,0,0,0,0,0,0,947⟩ hu
                  (mul (mul (raise 187 v2) (mul (raise 50 v4) (raise 10 v5))) (mul (mul (raise 44 v7) t10) (mul (raise 79 t12) (raise 13 t13)))) (by decide) rfl
            · exact finish 11 ⟨0,0,0,0,0,0,0,322⟩ hu
                  (mul (mul (raise 11 v1) (mul (raise 67 v2) (raise 7 v3))) (mul (mul (raise 16 v4) (raise 6 v5)) (mul (raise 24 t12) (raise 4 t13)))) (by decide) rfl
        · exact finish 7 ⟨0,0,0,0,0,0,0,244⟩ hu
              (mul (mul (raise 23 v0) (mul (raise 20 v2) (raise 5 v4))) (mul (mul (raise 9 v5) (raise 12 v6)) (mul (raise 15 v7) (raise 20 t11)))) (by decide) rfl
        · exact finish 3 ⟨0,0,0,0,0,0,0,13⟩ hu
              (mul (mul (raise 5 v1) (mul (raise 20 v2) (raise 5 v4))) (mul (mul v5 (raise 6 t8)) (mul (raise 3 t10) (raise 11 t11)))) (by decide) rfl
        · exact finish 28 ⟨0,0,0,0,0,0,0,837⟩ hu
              (mul (mul (raise 108 v2) (mul (raise 27 v4) (raise 88 v5))) (mul (mul (raise 19 v6) (raise 45 v7)) (mul (raise 36 t10) (raise 59 t11)))) (by decide) rfl
      · exact finish 60 ⟨0,0,0,0,0,0,0,1638⟩ hu
            (mul (mul (raise 196 v1) (mul (raise 325 v2) (raise 25 v4))) (mul (mul (raise 95 v5) (raise 28 v6)) (mul (raise 43 t9) (raise 75 t10)))) (by decide) rfl
      · exact finish 12 ⟨0,0,0,0,0,0,0,386⟩ hu
            (mul (mul (raise 42 v1) (mul (raise 60 v2) (raise 24 v5))) (mul (mul (raise 34 v7) (raise 3 t8)) (mul (raise 5 t9) (raise 20 t10)))) (by decide) rfl
    · exact finish 1 ⟨0,0,0,0,0,0,0,22⟩ hu
          (mul (mul v1 v2) (mul (raise 5 v3) (mul (raise 2 v5) (raise 4 t9)))) (by decide) rfl
  · rcases c3 with t9|t9|t9
    · exact finish 3 ⟨0,0,0,0,0,0,0,136⟩ hu
          (mul (mul (raise 67 v0) (mul (raise 40 v1) (raise 5 v4))) (mul (mul v5 (raise 8 v6)) (mul (raise 15 v7) (raise 20 t9)))) (by decide) rfl
    · rcases c0 with t10|t10|t10
      · rcases c2 with t11|t11|t11|t11|t11|t11
        · exact finish 2 ⟨0,0,0,0,0,0,0,25⟩ hu
              (mul (mul (raise 8 v1) (mul (raise 11 v2) (raise 2 v4))) (mul (raise 2 t9) (mul (raise 2 t10) (raise 3 t11)))) (by decide) rfl
        · exact finish 20 ⟨0,0,0,0,0,0,0,447⟩ hu
              (mul (mul (raise 70 v1) (mul (raise 95 v2) (raise 21 v4))) (mul (mul (raise 19 v5) (raise 37 t8)) (mul (raise 17 t9) (raise 26 t11)))) (by decide) rfl
        · exact finish 5 ⟨0,0,0,0,0,0,0,77⟩ hu
              (mul (mul (raise 21 v1) (mul (raise 33 v2) v4)) (mul (mul (raise 2 v5) (raise 8 t8)) (mul (raise 7 t10) (raise 4 t11)))) (by decide) rfl
        · exact finish 11 ⟨0,0,0,0,0,0,0,227⟩ hu
              (mul (mul (raise 43 v1) (mul (raise 67 v2) (raise 3 v4))) (mul (mul (raise 10 v5) (raise 28 t8)) (mul (raise 9 t10) (raise 8 t11)))) (by decide) rfl
        · exact finish 60 ⟨0,0,0,0,0,0,0,1638⟩ hu
              (mul (mul (raise 196 v1) (mul (raise 325 v2) (raise 25 v4))) (mul (mul (raise 95 v5) (raise 28 v6)) (mul (raise 43 t9) (raise 75 t11)))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,0,0,0,63⟩ hu
              (mul (mul (raise 7 v1) (mul (raise 10 v2) (raise 4 v5))) (mul (mul (raise 5 v7) t8) (mul t9 (raise 3 t11)))) (by decide) rfl
      · rcases c5 with t11|t11|t11|t11|t11
        · exact finish 9 ⟨0,0,0,0,0,0,0,448⟩ hu
              (mul (mul v0 (mul (raise 15 v4) (raise 3 v5))) (mul (mul (raise 64 v6) (raise 45 v7)) (mul (raise 40 t9) (raise 60 t11)))) (by decide) rfl
        · rcases c4 with t12|t12|t12|t12
          · exact finish 36 ⟨0,0,0,0,0,0,0,880⟩ hu
                (mul (mul (raise 118 v1) (mul (raise 210 v2) (raise 30 v4))) (mul (mul (raise 26 v5) (raise 90 t8)) (mul (raise 19 t11) (raise 16 t12)))) (by decide) rfl
          · exact finish 7 ⟨0,0,0,0,0,0,0,244⟩ hu
                (mul (mul (raise 23 v0) (mul (raise 20 v2) (raise 5 v4))) (mul (mul (raise 9 v5) (raise 12 v6)) (mul (raise 15 v7) (raise 20 t12)))) (by decide) rfl
          · exact finish 34 ⟨0,0,0,0,0,0,0,688⟩ hu
                (mul (mul (raise 108 v1) (mul (raise 200 v2) (raise 38 v5))) (mul (mul (raise 90 t8) (raise 10 t10)) (mul (raise 23 t11) (raise 32 t12)))) (by decide) rfl
          · exact finish 10 ⟨0,0,0,0,0,0,0,297⟩ hu
                (mul (mul (raise 36 v2) (mul (raise 9 v4) (raise 34 v5))) (mul (mul v6 (raise 27 v7)) (mul (raise 9 t11) (raise 23 t12)))) (by decide) rfl
        · rcases c4 with t12|t12|t12|t12
          · exact finish 18 ⟨0,0,0,0,0,0,0,421⟩ hu
                (mul (mul (raise 21 v1) (mul (raise 105 v2) (raise 15 v4))) (mul (mul (raise 13 v5) (raise 45 t8)) (mul (raise 19 t11) (raise 8 t12)))) (by decide) rfl
          · exact finish 7 ⟨0,0,0,0,0,0,0,244⟩ hu
                (mul (mul (raise 23 v0) (mul (raise 20 v2) (raise 5 v4))) (mul (mul (raise 9 v5) (raise 12 v6)) (mul (raise 15 v7) (raise 20 t12)))) (by decide) rfl
          · exact finish 17 ⟨0,0,0,0,0,0,0,321⟩ hu
                (mul (mul (raise 8 v1) (mul (raise 100 v2) (raise 19 v5))) (mul (mul (raise 45 t8) (raise 5 t10)) (mul (raise 23 t11) (raise 16 t12)))) (by decide) rfl
          · exact finish 5 ⟨0,0,0,0,0,0,0,136⟩ hu
                (mul (mul (raise 13 v0) (mul (raise 12 v2) (raise 3 v4))) (mul (mul (raise 23 v5) (raise 9 v7)) (mul (raise 4 t9) (raise 16 t12)))) (by decide) rfl
        · exact finish 12 ⟨0,0,0,0,0,0,0,276⟩ hu
              (mul (mul (raise 42 v1) (mul (raise 57 v2) (raise 10 v4))) (mul (mul (raise 14 v5) (raise 30 t8)) (mul (raise 5 t9) (raise 13 t11)))) (by decide) rfl
        · exact finish 17 ⟨0,0,0,0,0,0,0,293⟩ hu
              (mul (mul (raise 69 v2) (mul (raise 19 v5) (raise 45 t8))) (mul (raise 23 t9) (mul (raise 5 t10) (raise 31 t11)))) (by decide) rfl
      · rcases c2 with t11|t11|t11|t11|t11|t11
        · rcases c5 with t12|t12|t12|t12|t12
          · exact finish 9 ⟨0,0,0,0,0,0,0,448⟩ hu
                (mul (mul v0 (mul (raise 15 v4) (raise 3 v5))) (mul (mul (raise 64 v6) (raise 45 v7)) (mul (raise 40 t9) (raise 60 t12)))) (by decide) rfl
          · exact finish 64 ⟨0,0,0,0,0,0,0,1829⟩ hu
                (mul (mul (raise 124 v1) (mul (raise 301 v2) (raise 128 v5))) (mul (mul (raise 44 v7) (raise 40 t10)) (mul (raise 19 t11) (raise 49 t12)))) (by decide) rfl
          · exact finish 11 ⟨0,0,0,0,0,0,0,296⟩ hu
                (mul (mul (raise 55 v2) (mul (raise 22 v5) (raise 15 t8))) (mul t9 (mul (raise 5 t10) (raise 13 t12)))) (by decide) rfl
          · exact finish 32 ⟨0,0,0,0,0,0,0,826⟩ hu
                (mul (mul (raise 62 v1) (mul (raise 107 v2) (raise 64 v5))) (mul (mul (raise 60 v7) (raise 15 t9)) (mul (raise 20 t10) (raise 53 t12)))) (by decide) rfl
          · exact finish 32 ⟨0,0,0,0,0,0,0,763⟩ hu
                (mul (mul (raise 30 v1) (mul (raise 129 v2) (raise 64 v5))) (mul (mul (raise 38 t9) (raise 20 t10)) (mul (raise 15 t11) (raise 16 t12)))) (by decide) rfl
        · exact finish 48 ⟨0,0,0,0,0,0,0,1239⟩ hu
              (mul (mul (raise 93 v1) (mul (raise 187 v2) (raise 96 v5))) (mul (mul (raise 37 v7) (raise 49 t9)) (mul (raise 30 t10) (raise 53 t11)))) (by decide) rfl
        · rcases c5 with t12|t12|t12|t12|t12
          · exact finish 9 ⟨0,0,0,0,0,0,0,448⟩ hu
                (mul (mul v0 (mul (raise 15 v4) (raise 3 v5))) (mul (mul (raise 64 v6) (raise 45 v7)) (mul (raise 40 t9) (raise 60 t12)))) (by decide) rfl
          · exact finish 96 ⟨0,0,0,0,0,0,0,2772⟩ hu
                (mul (mul (raise 186 v1) (mul (raise 480 v2) (raise 192 v5))) (mul (mul (raise 28 v7) (raise 60 t10)) (mul (raise 38 t11) (raise 45 t12)))) (by decide) rfl
          · exact finish 48 ⟨0,0,0,0,0,0,0,1341⟩ hu
                (mul (mul (raise 3 v1) (mul (raise 240 v2) (raise 96 v5))) (mul (mul (raise 14 v7) (raise 30 t10)) (mul (raise 19 t11) (raise 45 t12)))) (by decide) rfl
          · exact finish 32 ⟨0,0,0,0,0,0,0,871⟩ hu
                (mul (mul (raise 62 v1) (mul (raise 152 v2) (raise 64 v5))) (mul (mul (raise 15 t9) (raise 20 t10)) (mul (raise 15 t11) (raise 8 t12)))) (by decide) rfl
          · exact finish 32 ⟨0,0,0,0,0,0,0,823⟩ hu
                (mul (mul (raise 30 v1) (mul (raise 144 v2) (raise 64 v5))) (mul (mul (raise 23 t9) (raise 20 t10)) (mul (raise 15 t11) (raise 16 t12)))) (by decide) rfl
        · exact finish 5 ⟨0,0,0,0,0,0,0,149⟩ hu
              (mul (mul (raise 10 v1) (mul (raise 25 v2) (raise 10 v5))) (mul (mul (raise 3 v7) t8) (mul (raise 3 t10) (raise 5 t11)))) (by decide) rfl
        · exact finish 75 ⟨0,0,0,0,0,0,0,2085⟩ hu
              (mul (mul (raise 195 v1) (mul (raise 375 v2) (raise 150 v5))) (mul (mul (raise 28 v7) (raise 60 t9)) (mul (raise 27 t10) (raise 53 t11)))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,0,0,0,63⟩ hu
              (mul (mul (raise 7 v1) (mul (raise 10 v2) (raise 4 v5))) (mul (mul (raise 5 v7) t8) (mul t9 (raise 3 t11)))) (by decide) rfl
    · exact finish 4 ⟨0,0,0,0,0,0,0,98⟩ hu
          (mul (mul (raise 14 v1) (mul (raise 14 v2) (raise 5 v4))) (mul (mul (raise 3 v5) (raise 10 v7)) (mul (raise 5 t8) (raise 11 t9)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_a_sc {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v0 : a ≤ b)
    (v1 : b*X ≤ a^2*2)
    (v2 : R ≤ b^2*2)
    (v3 : H ≤ a*D)
    (v4 : H^3 ≤ a*D*E)
    (v5 : X*R*2^2 ≤ a*D*E)
    (v6 : 2^3 ≤ a)
    (v7 : 2^2 ≤ D)
    (c0 : H^2 ≤ E*2^7 ∨
      H^8 ≤ a^2*D^2*E^3*2^2 ∨
      H^8 ≤ a^5*D^5*2^7)
    (c1 : X ≤ D^2*2 ∨
      H ≤ D^2*2)
    (c2 : R ≤ D^4*2^4 ∨
      R ≤ b*D*2^4 ∨
      X^3 ≤ D^4*2^4 ∨
      X^3 ≤ b*D*2^4 ∨
      H^3 ≤ D^4*2^4 ∨
      H^3 ≤ b*D*2^4)
    (c3 : R ≤ X ∨
      X^3 ≤ b^2*2^5 ∨
      X*R ≤ b^2*2^5)
    (c4 : b*X^2*R ≤ a^2*D*E*2^5 ∨
      X^2*R*H ≤ a^3*D*2^5 ∨
      b ≤ a*2^6 ∨
      H*E ≤ a^2*2^6)
    (c5 : R ≤ X ∨
      X^4 ≤ b^2*2^6 ∨
      b*X^4 ≤ a^4*2^6 ∨
      X*R ≤ b^2*2^6 ∨
      b*X*R ≤ a^4*2^6)
    (c6 : X^4*R^2 ≤ b*D^2*E^2*2^6 ∨
      X^4*R^2*H^2 ≤ a^8*b*D^2*2^12 ∨
      a^2 ≤ b*2^8 ∨
      H^2*E^2 ≤ a^6*b*2^14)
    (c7 : R ≤ X ∨
      H ≤ X^2 ∨
      X^2 ≤ D^2*2 ∨
      b*X^2 ≤ a^2*2 ∨
      b*X^2 ≤ a^2*D*2)
    (c8 : R ≤ X ∨
      H ≤ X^2 ∨
      X^2 ≤ D^2*2 ∨
      b*X^2 ≤ a^2*2 ∨
      b^2*X^5 ≤ a^4*D^2*2^7 ∨
      X^5 ≤ D^6*2^7 ∨
      b^2*X^2*H ≤ a^4*D^2*2^7 ∨
      X^2*H ≤ D^6*2^7 ∨
      b^2*X^3*R ≤ a^4*D^2*2^7 ∨
      X^3*R ≤ D^6*2^7)
    (c9 : R ≤ X ∨
      H ≤ X^2 ∨
      X^2 ≤ D^2*2 ∨
      b*X^2 ≤ a^2*2 ∨
      b*X^3 ≤ a^2*D*2^5 ∨
      X^3 ≤ D^3*2^5 ∨
      b^2*X^3 ≤ a^4*2^5 ∨
      b*H ≤ a^2*D*2^5 ∨
      H ≤ D^3*2^5 ∨
      b^2*H ≤ a^4*2^5 ∨
      b*X*R ≤ a^2*D*2^5 ∨
      X*R ≤ D^3*2^5 ∨
      b^2*X*R ≤ a^4*2^5) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*(D*a)^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_a_sc_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v0 v1 v2 v3 v4 v5 v6 v7 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  rw [show 2^40*a^2*b^9*E^2*(D*a)^7 = 2^40*a^9*b^9*E^2*D^7 by ring]
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

end PairBudget

namespace TailA

private lemma norm {a b X U w R : ℕ} (hab : a < b) (hA : row a=b*X*U)
    (hB : R ∣ row b) (hw : b-a=X*w ∨ a+b+1=X*w) :
    R ∣ X*(U^2+3*U*w+3*w^2+X*U*w^2+X^2*w^4) := by
  have he : row b+X^2*w^2=X*(b*(U+2*w)+w) := by
    unfold row at hA ⊢
    rcases hw with h|h
    · have h1 : b=a+X*w := by omega
      rw [h1] at hA ⊢
      linarith only [hA]
    · linarith only [hA,congrArg (fun t => t^2) h,congrArg (fun t => (2*b+1)*t) h]
  apply (Nat.dvd_add_left (dvd_mul_of_dvd_left hB ((b+1)*(U+2*w)+X*w^2))).mp
  rw [show X*(U^2+3*U*w+3*w^2+X*U*w^2+X^2*w^4)+row b*((b+1)*(U+2*w)+X*w^2)
      = row b*(X*(U+2*w)^2+w) by
    linarith only [congrArg (fun t => ((b+1)*(U+2*w)+X*w^2)*t) he,
      congrArg (fun t => w*t) he,
      congrArg (fun t => X*(U+2*w)^2*t) (show row b=b^2+b+1 by unfold row;ring)]]
  exact dvd_mul_of_dvd_left hB _

private lemma norm_ne {U w X m : ℕ} (hu : 0 < U) (hw : 0 < w)
    (hm : U^2+3*U*w+3*w^2=X*m) : U^3+3*U^2*w ≠ 3*m := by
  intro h
  have he : 9*w^2+3*(U^2+3*U*w)=X*U*(U^2+3*U*w) := by
    linarith only [hm,congrArg (fun v => X*v) h]
  have hw2 := pow_pos hw 2
  have hv : 3 < X*U := by
    by_contra! h0
    linarith only [he,hw2,Nat.mul_le_mul_right (U^2+3*U*w) h0]
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hv.le
  rw [ht] at he
  have ht0 : 0 < t := by
    by_contra! h0
    rw [show t=0 by omega] at he
    linarith only [he,hw2]
  have h1 : t*U ≤ 6*w := by
    by_contra! h0
    linarith only [he,hw2,Nat.mul_le_mul_left (3*w) h0.le,Nat.zero_le (t*U^2)]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h1
  have hy : k^2=U^2*(t^2+4*t) := by
    linarith only [he,congrArg (fun v => v^2) hk,congrArg (fun v => (2*t*U)*v) hk]
  have hdiv : U ∣ k := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨_,hy⟩
  obtain ⟨l,hl⟩ := hdiv
  rw [hl,mul_pow] at hy
  have hl2 := Nat.eq_of_mul_eq_mul_left (pow_pos hu 2) hy
  rcases le_or_gt l (t+1) with h0|h0
  · linarith only [hl2,ht0,Nat.pow_le_pow_left h0 2]
  · linarith only [hl2,Nat.pow_le_pow_left (show t+2 ≤ l by omega) 2]

private lemma norm_second {T X U w m : ℕ} (ht : T ∣ X)
    (hm : U^2+3*U*w+3*w^2=X*m)
    (hn : X^2*T ∣ X*(U^2+3*U*w+3*w^2+X*U*w^2+X^2*w^4)) (hx : 0 < X) :
    T ∣ U^3+3*U^2*w-3*m ∧ T ∣ 3*m-(U^3+3*U^2*w) := by
  rw [hm,show X*(X*m+X*U*w^2+X^2*w^4)=X^2*(X*w^4+(m+U*w^2)) by ring] at hn
  have hi := (Nat.mul_dvd_mul_iff_left (pow_pos hx 2)).mp hn
  have hj := (Nat.dvd_add_right (dvd_mul_of_dvd_left ht _)).mp hi
  have hv := dvd_mul_of_dvd_left hj 3
  have hw := dvd_mul_of_dvd_left (ht.trans (dvd_mul_right X m)) U
  rw [← hm] at hw
  constructor
  · rw [show U^3+3*U^2*w-3*m=(U^2+3*U*w+3*w^2)*U-(m+U*w^2)*3 by
      rw [show (U^2+3*U*w+3*w^2)*U=U^3+3*U^2*w+3*U*w^2 by ring,
        show (m+U*w^2)*3=3*m+3*U*w^2 by ring]
      omega]
    exact Nat.dvd_sub hw hv
  · rw [show 3*m-(U^3+3*U^2*w)=(m+U*w^2)*3-(U^2+3*U*w+3*w^2)*U by
      rw [show (U^2+3*U*w+3*w^2)*U=U^3+3*U^2*w+3*U*w^2 by ring,
        show (m+U*w^2)*3=3*m+3*U*w^2 by ring]
      omega]
    exact Nat.dvd_sub hv hw

private lemma norm_estimate {a b U X w : ℕ} (hab : a < b)
    (hA : row a=b*X*U) (ha : 11 ≤ a) (hz : X*U ≤ a) (hw : X*w ≤ 2*b) :
    X^2*(U^2+3*U*w+3*w^2) ≤ 19*b^2 ∧
    b*X^3*(U^3+3*U^2*w) ≤ 28*a^4 := by
  have hs : X*U ≤ b := hz.trans hab.le
  constructor
  · linarith only [Nat.pow_le_pow_left hs 2,Nat.pow_le_pow_left hw 2,Nat.mul_le_mul hs hw]
  · have ht : b*X*U ≤ 2*a^2 := by
      rw [← hA]
      exact (row_bound (by omega)).le
    linarith only [Nat.pow_le_pow_left ht 2,
      Nat.mul_le_mul_left (b*X^2*U^2) hs,Nat.mul_le_mul_left (b*X^2*U^2) hw]

set_option maxHeartbeats 1200000 in
lemma roots {a b q α β U : ℕ} (pq : q.Prime) (hq : 7 ≤ q) (ha : 11 ≤ a)
    (hab : a < b) (hu : 0 < U) (hA : row a=b*q^α*U) (hz : q^α*U ≤ a)
    (hB : q^β ∣ row b) :
    (q^β ≤ q^α ∨ (q^α)^3 ≤ b^2*2^5 ∨ q^α*q^β ≤ b^2*2^5) ∧
    (q^β ≤ q^α ∨ (q^α)^4 ≤ b^2*2^6 ∨ b*(q^α)^4 ≤ a^4*2^6 ∨
      q^α*q^β ≤ b^2*2^6 ∨ b*q^α*q^β ≤ a^4*2^6) := by
  let X := q^α
  let R := q^β
  have hx : 0 < X := pow_pos pq.pos _
  rcases le_total β α with h|h
  · have hle := Nat.pow_le_pow_right pq.pos h
    exact ⟨.inl hle,.inl hle⟩
  have hd : q^α ∣ row a := by
    rw [hA];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨w,hw⟩ : ∃ w : ℕ, b-a=X*w ∨ a+b+1=X*w := by
    rcases pair_cross_roots pq hq hab hd ((pow_dvd_pow q h).trans hB) with ⟨w,hw⟩|⟨w,hw⟩
    · exact ⟨w,.inl hw⟩
    · exact ⟨w,.inr hw⟩
  have hw0 : 0 < w := by
    by_contra! h0
    rw [show w=0 by omega,mul_zero] at hw
    omega
  have hn : R ∣ X*(U^2+3*U*w+3*w^2+X*U*w^2+X^2*w^4) := norm hab hA hB hw
  obtain ⟨h1,h2⟩ := norm_estimate hab hA ha hz (show X*w ≤ 2*b by omega)
  change X^2*(U^2+3*U*w+3*w^2) ≤ 19*b^2 at h1
  change b*X^3*(U^3+3*U^2*w) ≤ 28*a^4 at h2
  have hfirst : ∀ k : ℕ, k ≤ α → α+k ≤ β → q^k ∣ U^2+3*U*w+3*w^2 := by
    intro k hka hkb
    have hv : X*q^k ∣ R := by
      unfold X R;rw [← pow_add];exact pow_dvd_pow q hkb
    have hi := (Nat.mul_dvd_mul_iff_left hx).mp (hv.trans hn)
    have ht : q^k ∣ X := pow_dvd_pow q hka
    have hs := dvd_mul_of_dvd_left (ht.trans (dvd_pow_self X (by decide : 2 ≠ 0))) (w^4)
    have hr := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht U) (w^2)
    exact (Nat.dvd_add_left hr).mp ((Nat.dvd_add_left hs).mp hi)
  have hpos : 0 < U^2+3*U*w+3*w^2 := by positivity
  rcases le_total β (α+α) with hl|hl
  · have hr : R=X*q^(β-α) := by unfold X R;rw [← pow_add,Nat.add_sub_of_le h]
    have ht := Nat.le_of_dvd hpos (hfirst (β-α) (by omega) (by omega))
    have hb : X*R ≤ b^2*2^5 := by
      rw [hr]
      linarith only [Nat.mul_le_mul_left (X^2) ht,h1,Nat.zero_le (b^2)]
    exact ⟨.inr (.inr hb),.inr (.inr (.inr (.inl
      (hb.trans (Nat.mul_le_mul_left _ (by decide : 2^5 ≤ 2^6))))))⟩
  have hdiv : X ∣ U^2+3*U*w+3*w^2 := hfirst α le_rfl hl
  have h3 : X^3 ≤ b^2*2^5 := by
    linarith only [h1,Nat.mul_le_mul_left (X^2) (Nat.le_of_dvd hpos hdiv),Nat.zero_le (b^2)]
  refine ⟨.inr (.inl h3),.inr ?_⟩
  obtain ⟨m,hm⟩ := hdiv
  let k := min α (β-2*α)
  have hk : k ≤ α := min_le_left _ _
  have hr : X^2*q^k ∣ R := by
    unfold X R
    rw [← pow_mul,← pow_add]
    exact pow_dvd_pow q (show α*2+k ≤ β by unfold k;omega)
  obtain ⟨h4,h5⟩ := norm_second (pow_dvd_pow q hk) hm (hr.trans hn) hx
  have h6 : X^3*q^k ≤ b^2*2^6 ∨ b*X^3*q^k ≤ a^4*2^6 := by
    rcases lt_or_gt_of_ne (norm_ne hu hw0 hm) with ht|ht
    · left
      have h7 := Nat.le_of_dvd (Nat.sub_pos_of_lt ht) h5
      have h8 : q^k ≤ 3*m := by omega
      rw [hm] at h1
      linarith only [Nat.mul_le_mul_left (X^3) h8,h1,Nat.zero_le (b^2)]
    · right
      have h7 := Nat.le_of_dvd (Nat.sub_pos_of_lt ht) h4
      have h8 : q^k ≤ U^3+3*U^2*w := by omega
      linarith only [Nat.mul_le_mul_left (b*X^3) h8,h2,Nat.zero_le (a^4)]
  change X^4 ≤ b^2*2^6 ∨ b*X^4 ≤ a^4*2^6 ∨ X*R ≤ b^2*2^6 ∨ b*X*R ≤ a^4*2^6
  rcases le_total α (β-2*α) with ht|ht
  · have heq : q^k=X := by unfold k X;rw [min_eq_left ht]
    rw [heq] at h6
    rcases h6 with hv|hv
    · left;linarith only [hv]
    · right;left;linarith only [hv]
  · have heq : R=X^2*q^k := by
      unfold R X
      rw [← pow_mul,← pow_add,show α*2+k=β by unfold k;omega]
    right;right
    rw [heq]
    exact h6.imp (fun h => by linarith only [h]) (fun h => by linarith only [h])

lemma scale_divisor {a b X R Y L U M : ℕ}
    (hA : row a=b*X*U) (hB : row b=R*M) (hs : a^2 ∣ Y*X*R+L) :
    a^2 ∣ Y*(1+X*U+(X*U)^2+a*(2+X*U))+L*M*X*U^2 := by
  let Z := X*U
  have hZ : row a=b*Z := by unfold Z;rw [hA,mul_assoc]
  have hv := dvd_mul_of_dvd_left hs (M*X*U^2)
  have h1 : (Y*X*R+L)*(M*X*U^2)=Y*(row b*Z^2)+L*M*X*U^2 := by
    rw [hB];unfold Z;ring
  have h2 : row b*Z^2=(row a)^2+row a*Z+Z^2 := by
    rw [hZ];unfold row;ring
  rw [h1,h2,show Y*((row a)^2+row a*Z+Z^2)+L*M*X*U^2 =
    a^2*(Y*(a^2+2*a+3+Z))+(Y*(1+Z+Z^2+a*(2+Z))+L*M*X*U^2) by unfold row;ring] at hv
  exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp hv

lemma scale_norm {a b Z n p W : ℕ}
    (hA : row a=b*Z) (h : p*(1+Z+Z^2+a*(2+Z))+W=a^2*n) :
    Z ∣ n^2+3*n*p+3*p^2+n*W+W^2 := by
  have h1 : Z ∣ n+p+W+a*(n+2*p) := by
    apply (Nat.dvd_add_right (dvd_mul_right Z (p*(1+Z+a)))).mp
    rw [show Z*(p*(1+Z+a))+(n+p+W+a*(n+2*p))=row a*n by
      unfold row;linarith only [h],hA]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have h2 : Z ∣ row a := by rw [hA];exact dvd_mul_left _ _
  let K := n+p+W
  let J := n+2*p
  change Z ∣ K+a*J at h1
  apply (Nat.dvd_add_left (dvd_mul_of_dvd_left h1 ((a+1)*J))).mp
  rw [show n^2+3*n*p+3*p^2+n*W+W^2+(K+a*J)*((a+1)*J) =
    (K+a*J)*K+row a*J^2 by unfold K J row;ring]
  exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)

set_option maxHeartbeats 1000000 in
private lemma scale {a b d Z Y F : ℕ} (ha : 11 ≤ a) (hz : 0 < Z) (hza : Z ≤ a)
    (hy : 0 < Y) (hdY : d ∣ Y) (hdF : d ∣ F)
    (hcop : (a^2).Coprime d) (hA : row a=b*Z)
    (hs : a^2 ∣ Y*(1+Z+Z^2+a*(2+Z))+F) :
    a^2*d ≤ 5*Y*a*Z+F ∧ (Z*d^2 ≤ 64*Y^2 ∨ Z*d^2 ≤ 64*F^2) := by
  have ha0 : 0 < a := by omega
  let T := 1+Z+Z^2+a*(2+Z)
  have ht : T ≤ 5*a*Z := by
    unfold T
    linarith only [Nat.mul_le_mul_right Z hza,Nat.le_mul_of_pos_right a hz,
      Nat.mul_le_mul_right Z (show 2 ≤ a by omega),hz]
  obtain ⟨p,hp⟩ := hdY
  obtain ⟨W,hW⟩ := hdF
  have hp0 : 0 < p := by
    by_contra! h
    rw [show p=0 by omega,mul_zero] at hp
    omega
  have hu : a^2 ∣ d*(p*T+W) := by
    rw [hp,hW] at hs
    rwa [show d*(p*T+W)=d*p*T+d*W by ring]
  obtain ⟨n,hn⟩ := hcop.dvd_of_dvd_mul_left hu
  have hn0 : 0 < n := by
    by_contra! h
    rw [show n=0 by omega,mul_zero] at hn
    have hp' : 0 < p*T := by unfold T;positivity
    omega
  have hZ := scale_norm hA hn
  constructor
  · rw [hp,hW]
    linarith only [congrArg (fun t => d*t) hn,Nat.mul_le_mul_left (d*p) ht,
      Nat.le_mul_of_pos_right (a^2*d) hn0]
  have hlim : ∀ J : ℕ, p ≤ J → W ≤ J → Z ≤ 64*J^2 := by
    intro J h1 h2
    have hv : n ≤ 6*J := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos ha0 2)
      have ht' : T ≤ 5*a^2 := by linarith only [ht,Nat.mul_le_mul_left a hza]
      linarith only [hn,Nat.mul_le_mul h1 ht',h2,Nat.le_mul_of_pos_right J (pow_pos ha0 2)]
    have hh := Nat.le_of_dvd (show 0 < n^2+3*n*p+3*p^2+n*W+W^2 by positivity) hZ
    linarith only [hh,Nat.pow_le_pow_left hv 2,Nat.mul_le_mul hv h1,
      Nat.pow_le_pow_left h1 2,Nat.mul_le_mul hv h2,Nat.pow_le_pow_left h2 2]
  rcases le_total W p with h|h
  · left;rw [hp];linarith only [Nat.mul_le_mul_right (d^2) (hlim _ le_rfl h)]
  · right;rw [hW];linarith only [Nat.mul_le_mul_right (d^2) (hlim _ h le_rfl)]

set_option maxHeartbeats 1300000 in
private lemma translate {a b d D Z X R Y H E F : ℕ} (ha : 0 < a)
    (hd : 0 < D) (hy : 0 < Y)
    (hz1 : a^2 ≤ b*Z) (hz2 : b*Z ≤ 2*a^2)
    (hd' : d=X ∨ d=Y) (h1 : Y*X*R ≤ a*D*E) (h2 : a*D*E ≤ 2*Y*X*R)
    (hF : F*H*X*R ≤ 8*a^5*D)
    (hc : a^2*d ≤ 5*Y*a*Z+F) (hs : Z*d^2 ≤ 64*Y^2 ∨ Z*d^2 ≤ 64*F^2) :
    (b*X^2*R ≤ a^2*D*E*2^5 ∨ X^2*R*H ≤ a^3*D*2^5 ∨
      b ≤ a*2^6 ∨ H*E ≤ a^2*2^6) ∧
    (X^4*R^2 ≤ b*D^2*E^2*2^6 ∨ X^4*R^2*H^2 ≤ a^8*b*D^2*2^12 ∨
      a^2 ≤ b*2^8 ∨ H^2*E^2 ≤ a^6*b*2^14) := by
  constructor
  · rcases le_total F (5*Y*a*Z) with h|h
    · have hv : b*d ≤ 20*Y*a := by
        apply Nat.le_of_mul_le_mul_left _ (pow_pos ha 2)
        linarith only [Nat.mul_le_mul_left b (show a^2*d ≤ 10*Y*a*Z by linarith only [hc,h]),
          Nat.mul_le_mul_left (10*Y*a) hz2]
      rcases hd' with hdx|hdy
      · rw [hdx] at hv
        left
        linarith only [Nat.mul_le_mul_right (X*R) hv,Nat.mul_le_mul_left (20*a) h1,
          Nat.zero_le (a^2*D*E)]
      · rw [hdy] at hv
        right;right;left
        apply Nat.le_of_mul_le_mul_left _ hy
        linarith only [hv,Nat.zero_le (Y*a)]
    · have hv : d*H*X*R ≤ 16*a^3*D := by
        apply Nat.le_of_mul_le_mul_left _ (pow_pos ha 2)
        linarith only [Nat.mul_le_mul_right (H*X*R) (show a^2*d ≤ 2*F by linarith only [hc,h]),hF]
      rcases hd' with hdx|hdy
      · rw [hdx] at hv
        right;left;linarith only [hv,Nat.zero_le (a^3*D)]
      · rw [hdy] at hv
        right;right;right
        apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos ha hd)
        linarith only [Nat.mul_le_mul_left H h2,hv,Nat.zero_le (a^3*D)]
  · rcases hs with h|h
    · have hv : a^2*d^2 ≤ 64*b*Y^2 := by
        linarith only [Nat.mul_le_mul_right (d^2) hz1,Nat.mul_le_mul_left b h]
      rcases hd' with hdx|hdy
      · rw [hdx] at hv
        left
        apply Nat.le_of_mul_le_mul_left _ (pow_pos ha 2)
        linarith only [Nat.mul_le_mul_right (X^2*R^2) hv,
          Nat.mul_le_mul_left (64*b) (Nat.pow_le_pow_left h1 2)]
      · rw [hdy] at hv
        right;right;left
        apply Nat.le_of_mul_le_mul_left _ (pow_pos hy 2)
        linarith only [hv,Nat.zero_le (b*Y^2)]
    · have hv : d^2*H^2*X^2*R^2 ≤ 4096*b*a^8*D^2 := by
        apply Nat.le_of_mul_le_mul_left _ (pow_pos ha 2)
        linarith only [Nat.mul_le_mul_right (d^2*H^2*X^2*R^2) hz1,
          Nat.mul_le_mul_left (b*H^2*X^2*R^2) h,Nat.mul_le_mul_left (64*b) (Nat.pow_le_pow_left hF 2)]
      rcases hd' with hdx|hdy
      · rw [hdx] at hv
        right;left;linarith only [hv]
      · rw [hdy] at hv
        right;right;right
        apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.mul_pos ha hd) 2)
        linarith only [hv,Nat.mul_le_mul_left (H^2) (Nat.pow_le_pow_left h2 2)]

set_option maxHeartbeats 1100000 in
lemma scaled {a b d D X R Y L U M H E : ℕ} (ha : 11 ≤ a) (hab : a < b)
    (hd : 0 < D) (hx : 0 < X) (hy : 0 < Y) (hu : 0 < U)
    (hA : row a=b*X*U) (hB : row b=R*M) (hz : X*U ≤ a)
    (hd' : d=X ∨ d=Y) (hdx : d ∣ X) (hdy : d ∣ Y) (hcop : (a^2).Coprime d)
    (hl : H*L ≤ a*D) (hs : a^2 ∣ Y*X*R+L)
    (h1 : Y*X*R ≤ a*D*E) (h2 : a*D*E ≤ 2*Y*X*R) :
    (b*X^2*R ≤ a^2*D*E*2^5 ∨ X^2*R*H ≤ a^3*D*2^5 ∨
      b ≤ a*2^6 ∨ H*E ≤ a^2*2^6) ∧
    (X^4*R^2 ≤ b*D^2*E^2*2^6 ∨ X^4*R^2*H^2 ≤ a^8*b*D^2*2^12 ∨
      a^2 ≤ b*2^8 ∨ H^2*E^2 ≤ a^6*b*2^14) := by
  have hZ : row a=b*(X*U) := by rw [hA,mul_assoc]
  have hz1 : a^2 ≤ b*(X*U) := by rw [← hZ];unfold row;omega
  have hz2 : b*(X*U) ≤ 2*a^2 := by rw [← hZ];exact (row_bound (by omega)).le
  have hf : L*M*X*U^2*H*X*R ≤ 8*a^5*D := by
    have h3 : R*M ≤ 2*b^2 := by rw [← hB];exact (row_bound (by omega)).le
    have h4 := Nat.mul_le_mul_right ((X*U)^2) (Nat.mul_le_mul hl h3)
    linarith only [h4,Nat.mul_le_mul_left (2*a*D) (Nat.pow_le_pow_left hz2 2)]
  have hdF : d ∣ L*M*X*U^2 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdx _) _
  obtain ⟨hc,hq⟩ := scale ha (Nat.mul_pos hx hu) hz hy hdy hdF hcop hZ
    (scale_divisor hA hB hs)
  exact translate (by omega) hd hy hz1 hz2 hd' h1 h2 hf hc hq

private lemma first_digit {a b q α X U D T z V : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (hab : a < b) (hX : X=q^α) (hA : row a=b*X*U) (hB : X*T ∣ row b)
    (hd : D*a=1+X^2*T*V) (hz : row D=X*z)
    (hw : D^2*b*U=z+X*T*(V*(D*a+D+1))) :
    (z : ZMod X) = D*U ∨ (z : ZMod X) = U := by
  have hA' : q^α ∣ row a := by
    rw [hA,← hX]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hB' : q^α ∣ row b := by rw [← hX];exact (dvd_mul_right X T).trans hB
  have hb := pair_cross_roots pq hq hab hA' hB'
  rw [← hX] at hb
  have hd' := congrArg (fun i : ℕ => (i : ZMod X)) hd
  have hz' := congrArg (fun i : ℕ => (i : ZMod X)) hz
  have hw' := congrArg (fun i : ℕ => (i : ZMod X)) hw
  unfold row at hz'
  push_cast at hd' hz' hw'
  simp only [ZMod.natCast_self,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] at hd' hz' hw'
  rcases hb with ⟨w,h⟩|h
  · left
    have h1 : b=a+X*w := by omega
    rw [h1] at hw'
    push_cast at hw'
    simp only [ZMod.natCast_self,zero_mul,add_zero] at hw'
    rw [← hw',show (D:ZMod X)^2*a=D*(D*a) by ring,hd',mul_one]
  · right
    have h1 := (ZMod.natCast_eq_zero_iff _ X).mpr h
    push_cast at h1
    rw [← hw']
    have h2 : (D:ZMod X)^2*b=1 := by
      calc
        _ = D^2*((a:ZMod X)+b+1)-((D:ZMod X)^2+D+1)+D*(1-D*a)+1 := by ring
        _ = _ := by rw [h1,hz',hd'];ring
    rw [h2,one_mul]

private lemma second_digit {X T U D b z V : ℕ} (hB : X*T ∣ row b)
    (hw : D^2*b*U=z+X*T*V) :
    X*T ∣ z^2+z*D^2*U+D^4*U^2 := by
  apply (ZMod.natCast_eq_zero_iff _ (X*T)).mp
  have hb := (ZMod.natCast_eq_zero_iff _ (X*T)).mpr hB
  have hc := congrArg (fun i : ℕ => (i : ZMod (X*T))) hw
  have hxt : (X:ZMod (X*T))*T=0 := by rw [← Nat.cast_mul,ZMod.natCast_self]
  unfold row at hb
  push_cast at hb hc ⊢
  rw [hxt,zero_mul,add_zero] at hc
  rw [← hc]
  calc
    _ = (D:ZMod (X*T))^4*U^2*(b^2+b+1) := by ring
    _ = _ := by rw [hb,mul_zero]

private lemma digit_ne {q X T U D : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (hqu : ¬ q ∣ U) (hx : 0 < X) (hqt : q ∣ T) (htx : T ∣ X)
    (hz : row D=X*U) (hn : X*T ∣ U^2+U*D^2*U+D^4*U^2) : False := by
  have hv : X*T ∣ X^2*U^4 := dvd_mul_of_dvd_left (by rw [sq];exact mul_dvd_mul (dvd_refl _) htx) _
  rw [show X^2*U^4=U^2+U*D^2*U+D^4*U^2+X*(2*D*U^3) by
    have h1 : X^2*U^4=(row D)^2*U^2 := by rw [hz];ring
    rw [h1]
    linarith only [congrArg (fun v => 2*D*U^2*v) (show D^2+D+1=X*U from hz),
      show (row D)^2*U^2=(D^2+D+1)^2*U^2 by unfold row;ring]] at hv
  have hd := hqt.trans ((Nat.mul_dvd_mul_iff_left hx).mp ((Nat.dvd_add_right hn).mp hv))
  have hn2 : ¬ q ∣ 2 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  have hd' := (pq.dvd_mul.mp ((pq.dvd_mul.mp hd).resolve_right
    (fun h => hqu (pq.dvd_of_dvd_pow h)))).resolve_left hn2
  have hdq := (hqt.trans htx).trans (show X ∣ row D by rw [hz];exact dvd_mul_right _ _)
  unfold row at hdq
  have := Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_right
    (dvd_add (hd'.trans (dvd_pow_self D (by decide : 2 ≠ 0))) hd')).mp hdq)
  omega

set_option maxHeartbeats 1200000 in
private lemma digit_step {X T U D z g s : ℕ} (hx : 0 < X) (htx : T ∣ X)
    (hu : T.Coprime U) (hz : row D=X*z) (hg : D*U=z+X*g)
    (hs : s+(D+1)*g=U*z) (hn : X*T ∣ z^2+z*D^2*U+D^4*U^2) :
    T ∣ s^2+s*g+7*g^2 ∧ T ∣ s+3*U^2+5*g := by
  have hi : X*(D^2*U^2*z+X*g^2)=z^2+z*D^2*U+D^4*U^2+X*(D*U*g*(D+2)) := by
    unfold row at hz
    linarith only [congrArg (fun v => D^2*U^2*v) hz,congrArg (fun v => v^2) hg,
      congrArg (fun v => (D^2*U)*v) hg,
      congrArg (fun v => 2*X*g*v) hg]
  obtain ⟨m,hm⟩ := hn
  have hh := congrArg (fun i : ℕ => (i : ZMod T)) (show D^2*U^2*z+X*g^2 =
      T*m+D*U*g*(D+2) by
    apply Nat.eq_of_mul_eq_mul_left hx
    rw [hm] at hi
    linarith only [hi])
  have h1 := (ZMod.natCast_eq_zero_iff _ T).mpr htx
  have h2 := (ZMod.natCast_eq_zero_iff _ T).mpr
    (htx.trans (show X ∣ row D by rw [hz];exact dvd_mul_right _ _))
  have h3 := congrArg (fun i : ℕ => (i : ZMod T)) hg
  have h4 := congrArg (fun i : ℕ => (i : ZMod T)) hs
  unfold row at h2
  push_cast at hh h2 h3 h4
  rw [h1,zero_mul,add_zero] at h3
  rw [h1,zero_mul,add_zero,ZMod.natCast_self,zero_mul,zero_add,← h3] at hh
  rw [← h3] at h4
  have he : (U:ZMod T)*(U^2+g-D*g)=0 := by
    calc
      _ = (D:ZMod T)^2*U^2*(D*U)-D*U*g*(D+2)+
        (D^2+D+1)*(U*g-((D:ZMod T)-1)*U^3) := by ring
      _ = _ := by rw [hh,h2];ring
  have hs' : (U:ZMod T)*(s+g*(3*D+2))=0 := by
    calc
      _ = (D:ZMod T)*(U*(U^2+g-D*g))+(D^2+D+1)*U*g+
        U*((s+(D+1)*g)-U*(D*U)) := by ring
      _ = _ := by rw [he,h2,h4];ring
  constructor
  · apply hu.dvd_of_dvd_mul_left
    apply (ZMod.natCast_eq_zero_iff _ T).mp
    push_cast
    calc
      _ = (U:ZMod T)*(s+g*(3*D+2))*((s:ZMod T)-g*(3*D+1))+9*(D^2+D+1)*U*g^2 := by ring
      _ = _ := by rw [hs',h2];ring
  · apply hu.dvd_of_dvd_mul_left
    apply (ZMod.natCast_eq_zero_iff _ T).mp
    push_cast
    calc
      _ = (U:ZMod T)*(s+g*(3*D+2))+3*(U*(U^2+g-D*g)) := by ring
      _ = _ := by rw [hs',he];ring

set_option maxHeartbeats 1300000 in
private lemma digits {a b q X T α D U : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (hab : a < b) (hd : 6 ≤ D) (hX : X=q^α) (hqt : q ∣ T) (htx : T ∣ X)
    (hA : row a=b*X*U) (hB : X*T ∣ row b) (hh : X^2*T ∣ D*a-1)
    (hqu : ¬ q ∣ U) (hco : T.Coprime U) (hu : 0 < U) (hu' : U < X)
    (hx' : D^2*2 < X^2) (ha : 0 < a) :
    ∃ g s : ℕ, 0 < g ∧ X*g ≤ D*U ∧ D*s*X^2 ≤ 4*D^4+g*X^2 ∧
      T ≤ s^2+s*g+7*g^2 ∧ T ≤ s+3*U^2+5*g := by
  have hx : 0 < X := by omega
  obtain ⟨v,hv⟩ := hh
  have hd0 : 0 < D := by omega
  have hv' : D*a=1+X^2*T*v := by have := Nat.mul_pos hd0 ha;omega
  have he : D^2*b*X*U=X^2*T*v*(D*a+D+1)+row D := by
    unfold row at hA ⊢
    linarith only [congrArg (fun t => D^2*t) hA,
      congrArg (fun t => t*(D*a+D+1)) hv']
  have hdv : X ∣ row D := by
    have h1 : X ∣ D^2*b*X*U := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    rw [he] at h1
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self X (by decide : 2 ≠ 0)) _) _) _)).mp h1
  obtain ⟨z,hz⟩ := hdv
  have hw : D^2*b*U=z+X*T*(v*(D*a+D+1)) := by
    apply Nat.eq_of_mul_eq_mul_left hx
    rw [hz] at he
    linarith only [he]
  have hz' : z < X := by
    by_contra! h
    have h0 := row_bound (show 3 ≤ D by omega)
    rw [hz] at h0
    linarith only [h0,hx',Nat.mul_le_mul_left X h]
  have hn := second_digit hB hw
  have hzu : z ≠ U := by
    intro h
    rw [h] at hz hn
    exact digit_ne pq hq hqu hx hqt htx hz hn
  have heq := first_digit pq hq hab hX hA hB hv' hz hw
  have hne : (z:ZMod X) ≠ U := by
    intro h
    apply hzu
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hz',Nat.mod_eq_of_lt hu'] using
      congrArg ZMod.val h
  have hz0 := heq.resolve_right hne
  have hg0 : z=D*U % X := by
    rw [← Nat.cast_mul] at hz0
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hz'] using congrArg ZMod.val hz0
  let g := D*U/X
  have hg : D*U=z+X*g := by
    unfold g
    rw [hg0,Nat.mod_add_div]
  have hgp : 0 < g := by
    by_contra! h
    rw [show g=0 by exact Nat.eq_zero_of_le_zero h,mul_zero,add_zero] at hg
    have hdf : D ∣ row D := by rw [hz,← hg];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    unfold row at hdf
    have := Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_right
      (dvd_add (dvd_pow_self D (by decide : 2 ≠ 0)) (dvd_refl D))).mp hdf)
    omega
  have hs0 : D*(U*z)=D*((D+1)*g)+(z^2+g) := by
    unfold row at hz
    linarith only [congrArg (fun t => t*g) hz,congrArg (fun t => t*z) hg]
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le
    (Nat.le_of_mul_le_mul_left (show D*((D+1)*g) ≤ D*(U*z) by omega) hd0)
  have hs' : s+(D+1)*g=U*z := by omega
  have hs1 : D*s=z^2+g := by linarith only [hs0,congrArg (fun v => D*v) hs']
  obtain ⟨hs2,hs3⟩ := digit_step hx htx hco hz hg hs' hn
  refine ⟨g,s,hgp,by omega,?_,Nat.le_of_dvd (by positivity) hs2,Nat.le_of_dvd (by positivity) hs3⟩
  have hc := (row_bound (show 3 ≤ D by omega)).le
  rw [hz] at hc
  linarith only [Nat.pow_le_pow_left hc 2,congrArg (fun t => t*X^2) hs1]

set_option maxHeartbeats 1400000 in
private lemma digit_cost {a b D X U T g s : ℕ}
    (hb : 0 < b) (hd : 0 < D) (hA : b*X*U ≤ 2*a^2)
    (hg : 0 < g) (hg' : X*g ≤ D*U) (hs : D*s*X^2 ≤ 4*D^4+g*X^2)
    (h1 : T ≤ s^2+s*g+7*g^2) (h2 : T ≤ s+3*U^2+5*g) :
    b*X^2 ≤ a^2*D*2 ∧
    (b^2*X^2*(X^2*T) ≤ a^4*D^2*2^7 ∨ X^2*(X^2*T) ≤ D^6*2^7) ∧
    (b*(X^2*T) ≤ a^2*D*2^5 ∨ X^2*T ≤ D^3*2^5 ∨ b^2*(X^2*T) ≤ a^4*2^5) := by
  have hg0 : b*X^2*g ≤ 2*a^2*D := by
    linarith only [Nat.mul_le_mul_left (b*X) hg',Nat.mul_le_mul_right D hA]
  have h3 : ∀ J : ℕ, a^2*D ≤ J → b*D^3 ≤ J →
      b*X^2*g ≤ 2*J ∧ b*X^2*s ≤ 6*J := by
    intro J h3 h4
    constructor
    · linarith only [h3,hg0]
    · apply Nat.le_of_mul_le_mul_left _ hd
      linarith only [Nat.mul_le_mul_left b hs,Nat.mul_le_mul_left D h4,
        hg0,h3,Nat.le_mul_of_pos_left J hd]
  have h4 : ∀ J : ℕ, a^2*D ≤ J → b*D^3 ≤ J →
      b^2*X^4*T ≤ 128*J^2 := by
    intro J h3' h4'
    obtain ⟨h5,h6⟩ := h3 J h3' h4'
    linarith only [Nat.mul_le_mul_left (b^2*X^4) h1,Nat.pow_le_pow_left h6 2,
      Nat.mul_le_mul h6 h5,Nat.pow_le_pow_left h5 2,Nat.zero_le (J^2)]
  have h5 : ∀ J : ℕ, b*a^2*D ≤ J → b^2*D^3 ≤ J → a^4 ≤ J →
      b^2*X^2*T ≤ 32*J := by
    intro J h3' h4' h5'
    have hh : b^2*X^2*g ≤ 2*J := by
      linarith only [Nat.mul_le_mul_left b hg0,h3']
    have ht : b^2*X^2*s ≤ 6*J := by
      apply Nat.le_of_mul_le_mul_left _ hd
      linarith only [Nat.mul_le_mul_left (b^2) hs,Nat.mul_le_mul_left D h4',
        hh,Nat.le_mul_of_pos_left J hd]
    linarith only [Nat.mul_le_mul_left (b^2*X^2) h2,hh,ht,Nat.pow_le_pow_left hA 2,
      h5',Nat.zero_le J]
  refine ⟨?_,?_,?_⟩
  · linarith only [hg0,Nat.le_mul_of_pos_right (b*X^2) hg]
  · rcases le_total (a^2*D) (b*D^3) with h|h
    · right
      apply Nat.le_of_mul_le_mul_left _ (pow_pos hb 2)
      linarith only [h4 _ h le_rfl]
    · left;linarith only [h4 _ le_rfl h]
  · by_cases hu : b*a^2*D ≤ a^4 ∧ b^2*D^3 ≤ a^4
    · right;right;linarith only [h5 _ hu.1 hu.2 le_rfl]
    rcases le_total (b*a^2*D) (b^2*D^3) with h|h
    · right;left
      apply Nat.le_of_mul_le_mul_left _ (pow_pos hb 2)
      linarith only [h5 _ h le_rfl (by omega)]
    · left
      apply Nat.le_of_mul_le_mul_left _ hb
      linarith only [h5 _ le_rfl h (by omega)]

set_option maxHeartbeats 1600000 in
lemma lifting {a b X R H D U q α β γ : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (ha : 11 ≤ a) (hab : a < b) (hd : 6 ≤ D)
    (hX : X=q^α) (hR : R=q^β) (hH : H=q^γ)
    (hA : row a=b*X*U) (hB : R ∣ row b) (hh : H ∣ D*a-1) (hu : 0 < U) (hqu : ¬ q ∣ U) :
    (R ≤ X ∨ H ≤ X^2 ∨ X^2 ≤ D^2*2 ∨ b*X^2 ≤ a^2*2 ∨ b*X^2 ≤ a^2*D*2) ∧
    (R ≤ X ∨ H ≤ X^2 ∨ X^2 ≤ D^2*2 ∨ b*X^2 ≤ a^2*2 ∨
      b^2*X^5 ≤ a^4*D^2*2^7 ∨ X^5 ≤ D^6*2^7 ∨
      b^2*X^2*H ≤ a^4*D^2*2^7 ∨ X^2*H ≤ D^6*2^7 ∨
      b^2*X^3*R ≤ a^4*D^2*2^7 ∨ X^3*R ≤ D^6*2^7) ∧
    (R ≤ X ∨ H ≤ X^2 ∨ X^2 ≤ D^2*2 ∨ b*X^2 ≤ a^2*2 ∨
      b*X^3 ≤ a^2*D*2^5 ∨ X^3 ≤ D^3*2^5 ∨ b^2*X^3 ≤ a^4*2^5 ∨
      b*H ≤ a^2*D*2^5 ∨ H ≤ D^3*2^5 ∨ b^2*H ≤ a^4*2^5 ∨
      b*X*R ≤ a^2*D*2^5 ∨ X*R ≤ D^3*2^5 ∨ b^2*X*R ≤ a^4*2^5) := by
  have hs : (R ≤ X ∨ H ≤ X^2 ∨ X^2 ≤ D^2*2 ∨ b*X^2 ≤ a^2*2) ∨
      (b*X^2 ≤ a^2*D*2 ∧
      (b^2*X^5 ≤ a^4*D^2*2^7 ∨ X^5 ≤ D^6*2^7 ∨
      b^2*X^2*H ≤ a^4*D^2*2^7 ∨ X^2*H ≤ D^6*2^7 ∨
      b^2*X^3*R ≤ a^4*D^2*2^7 ∨ X^3*R ≤ D^6*2^7) ∧
      (b*X^3 ≤ a^2*D*2^5 ∨ X^3 ≤ D^3*2^5 ∨ b^2*X^3 ≤ a^4*2^5 ∨
      b*H ≤ a^2*D*2^5 ∨ H ≤ D^3*2^5 ∨ b^2*H ≤ a^4*2^5 ∨
      b*X*R ≤ a^2*D*2^5 ∨ X*R ≤ D^3*2^5 ∨ b^2*X*R ≤ a^4*2^5)) := by
    by_cases hp : R ≤ X ∨ H ≤ X^2 ∨ X^2 ≤ D^2*2 ∨ b*X^2 ≤ a^2*2
    · exact .inl hp
    right
    have hA' : b*X*U ≤ 2*a^2 := by rw [← hA];exact (row_bound (by omega)).le
    have hu' : U < X := by
      by_contra! h
      have h1 : b*X^2 ≤ a^2*2 := by linarith only [hA',Nat.mul_le_mul_left (b*X) h]
      exact hp (.inr (.inr (.inr h1)))
    have hx : 0 < α := by
      by_contra! h
      rw [show α=0 by omega,pow_zero] at hX
      omega
    have hr : α < β := by
      by_contra! h
      apply hp
      left
      rw [hX,hR]
      exact Nat.pow_le_pow_right pq.pos h
    have hh' : α*2 < γ := by
      by_contra! h
      apply hp
      right;left
      rw [hH,hX,← pow_mul]
      exact Nat.pow_le_pow_right pq.pos h
    let k := min α (min (γ-α*2) (β-α))
    let T := q^k
    have hqt : q ∣ T := dvd_pow_self q (show k ≠ 0 by unfold k;omega)
    have htx : T ∣ X := by
      rw [hX]
      exact pow_dvd_pow q (show k ≤ α by unfold k;omega)
    have htb : X*T ∣ row b := by
      apply dvd_trans _ hB
      unfold T
      rw [hX,hR,← pow_add]
      exact pow_dvd_pow q (show α+k ≤ β by unfold k;omega)
    have hth : X^2*T ∣ D*a-1 := by
      apply dvd_trans _ hh
      unfold T
      rw [hX,hH,← pow_mul,← pow_add]
      exact pow_dvd_pow q (show α*2+k ≤ γ by unfold k;omega)
    obtain ⟨g,s,hg,hg',hs',h1,h2⟩ := digits pq hq hab hd hX hqt htx hA htb hth hqu
      ((pq.coprime_iff_not_dvd.mpr hqu).pow_left k) hu hu' (by omega) (by omega)
    obtain ⟨h7,h8,h9⟩ := digit_cost (by omega : 0 < b) (by omega : 0 < D) hA' hg hg' hs' h1 h2
    have ht : X^2*T=X^3 ∨ X^2*T=H ∨ X^2*T=X*R := by
      unfold T
      rw [hX,hR,hH,← pow_mul,← pow_add,← pow_mul,← pow_add]
      rcases (show α*2+k=α*3 ∨ α*2+k=γ ∨ α*2+k=α+β by unfold k;omega) with h|h|h
      · left;rw [h]
      · right;left;rw [h]
      · right;right;rw [h]
    refine ⟨h7,?_,?_⟩
    · rcases ht with he|he|he <;> rw [he] at h8
      · rcases h8 with h|h
        · left;linarith only [h]
        · iterate 1 right
          left;linarith only [h]
      · rcases h8 with h|h
        · iterate 2 right
          left;linarith only [h]
        · iterate 3 right
          left;linarith only [h]
      · rcases h8 with h|h
        · iterate 4 right
          left;linarith only [h]
        · iterate 5 right
          linarith only [h]
    · rcases ht with he|he|he <;> rw [he] at h9
      · rcases h9 with h|h|h
        · left;linarith only [h]
        · iterate 1 right
          left;linarith only [h]
        · iterate 2 right
          left;linarith only [h]
      · rcases h9 with h|h|h
        · iterate 3 right
          left;linarith only [h]
        · iterate 4 right
          left;linarith only [h]
        · iterate 5 right
          left;linarith only [h]
      · rcases h9 with h|h|h
        · iterate 6 right
          left;linarith only [h]
        · iterate 7 right
          left;linarith only [h]
        · iterate 8 right
          linarith only [h]
  simpa only [or_assoc] using And.intro (hs.imp_right And.left)
    (And.intro (hs.imp_right (fun z => z.2.1)) (hs.imp_right (fun z => z.2.2)))

end TailA

set_option maxHeartbeats 2800000 in
theorem Data.tail_a_sc {a b c q e s : ℕ} (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) (ht : b ∣ sig s) (hbA : b ∣ row a)
    (haS : a ∣ sig (q^e)) (haC : a ∣ (c+1)/2) : False := by
  have hq := d.large_q bad
  have hab := d.ab
  have ha : 11 ≤ a := by
    have := odd_lt_add_two d.oq d.oa d.qa
    have hn : a ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ d.pa)
    obtain ⟨i,hi⟩ := d.oa
    omega
  obtain ⟨v,hS⟩ := ((Nat.coprime_primes d.pc d.pa).mpr
    (hab.trans d.bc).ne').mul_dvd_of_dvd_of_dvd hc haS
  have hv0 : 0 < v := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hS;exact (sig_pos (pow_pos d.pq.pos e)).ne' hS)
  let D := (q-1)*v
  let V := D*a
  let γ := (c+1).factorization q
  let α := (row a).factorization q
  let β := (row b).factorization q
  let θ := 1+(sig s).factorization q
  let H := q^γ
  let E := (c+1)/H
  let X := q^α
  let R := q^β
  let Y := q*tailQ q s
  have hE : c+1 = H*E := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hp : 0 < H := pow_pos d.pq.pos _
  have hx : 0 < X := pow_pos d.pq.pos _
  have hr : 0 < R := pow_pos d.pq.pos _
  have hy0 : 0 < Y := Nat.mul_pos d.pq.pos (pow_pos d.pq.pos _)
  have hy' : Y=q^θ := by unfold Y θ tailQ;rw [pow_add,pow_one]
  have hxa : q^α ∣ row a := Nat.ordProj_dvd _ _
  have hrb : q^β ∣ row b := Nat.ordProj_dvd _ _
  have hbq := (Nat.coprime_primes d.pb d.pq).mpr (d.qa.trans hab).ne'
  obtain ⟨U,hA⟩ := (hbq.pow_right α).mul_dvd_of_dvd_of_dvd hbA hxa
  change row a=b*X*U at hA
  have hu : 0 < U := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hA;unfold row at hA;omega)
  have hqu : ¬ q ∣ U := by
    have hn : ¬ q ∣ row a/X := d.pq.coprime_iff_not_dvd.mp
      (coprime_div_pow_factorization d.pq (by unfold row;omega : row a ≠ 0)).symm
    rw [show row a=X*(b*U) by rw [hA];ring,Nat.mul_div_cancel_left _ hx] at hn
    exact fun h => hn (dvd_mul_of_dvd_right h b)
  have hzu : X*U ≤ a := by
    by_contra! h
    have h1 := Nat.mul_le_mul (show a+1 ≤ b by omega) (show a+1 ≤ X*U by omega)
    unfold row at hA
    linarith only [ha,hA,h1]
  have hx2 : b*X ≤ a^2*2 := by
    have ht := (row_bound (show 3 ≤ a by omega)).le
    rw [hA] at ht
    linarith only [ht,Nat.le_mul_of_pos_right (b*X) hu]
  have hr2 : R ≤ b^2*2 := by
    rw [mul_comm (b^2)]
    exact (Nat.le_of_dvd (by unfold row;omega : 0 < row b) hrb).trans (row_bound (by omega)).le
  have hd : 6 ≤ D := le_trans (by omega : 6 ≤ q-1) (Nat.le_mul_of_pos_right _ hv0)
  have hd0 : 0 < D := by omega
  have h3d : 3 ∣ D := dvd_mul_of_dvd_left (d.q_mod_three bad) v
  have hv : 2 ≤ V := le_trans (by omega : 2 ≤ D) (Nat.le_mul_of_pos_right _ d.pa.pos)
  have hz : q^(e+1) = 1+c*V := by rw [← d.geom,hS];unfold V D;ring
  have hY : q^(e+1) = H*(Y*X*R) := d.high_exact
  have hγ : 4*γ ≤ e := geometric_valuation d.pq d.oq d.even d.oc hc
  obtain ⟨he,hh,hhv,_⟩ := d.geo_inputs hv hz (show γ ≤ e by omega)
  change 2 ≤ E at he
  change H ∣ V-1 at hh
  change H ≤ V at hhv
  have hy : Y*X*R ≤ V*E ∧ V*E ≤ 2*Y*X*R := by
    have h1 : H*(V*E)=(c+1)*V := by rw [← mul_assoc,mul_comm H V,mul_assoc,← hE,mul_comm]
    have h2 : H*(Y*X*R)=1+c*V := hY.symm.trans hz
    constructor
    · apply Nat.le_of_mul_le_mul_left _ hp
      rw [h1,h2];linarith only [hv]
    · apply Nat.le_of_mul_le_mul_left _ hp
      linarith only [h1,h2,Nat.le_mul_of_pos_left V d.pc.pos]
  have hh3 : H^3 ≤ V*E := by
    apply Nat.le_of_mul_le_mul_left _ hp
    have h4 : H^4 ≤ q^(e+1) := by
      unfold H
      rw [← pow_mul,mul_comm γ]
      exact Nat.pow_le_pow_right d.pq.pos (by omega)
    linarith only [h4,hY,Nat.mul_le_mul_left H hy.1]
  have htq : b*tailQ q s ≤ 2*s := (Nat.le_of_dvd (sig_pos d.ps)
    ((hbq.pow_right ((sig s).factorization q)).mul_dvd_of_dvd_of_dvd ht
      (Nat.ordProj_dvd _ _))).trans d.size_sig.le
  have hst : b*V*E ≤ 4*q*s*X*R := by
    have ht' := Nat.mul_le_mul_left b hy.2
    unfold Y at ht'
    linarith only [ht',Nat.mul_le_mul_right (2*q*X*R) htq]
  have hxr : X*R*2^2 ≤ V*E := by
    have h4 : 4 ≤ Y := le_trans (by omega : 4 ≤ q)
      (Nat.le_mul_of_pos_right _ (pow_pos d.pq.pos _))
    exact (show X*R*2^2 ≤ Y*X*R by linarith only [Nat.mul_le_mul_right (X*R) h4]).trans hy.1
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
  have ho : Odd (e+1) := by obtain ⟨i,hi⟩ := d.even;exact ⟨i,by omega⟩
  have hz' : q^(e+1)=1+(H*E-1)*V := by rw [← hE,Nat.add_sub_cancel,hz]
  have hV : V=a*D := mul_comm _ _
  have c0 : H^2 ≤ E*2^7 ∨ H^8 ≤ a^2*D^2*E^3*2^2 ∨ H^8 ≤ a^5*D^5*2^7 := by
    have hm := pair_geometry d.pq d.oq ho hv he he2 hcop (show H=q^γ from rfl) hz'
    rw [hV] at hm
    rcases hm with h|h|h
    · left;linarith only [h]
    · right;left;linarith only [h]
    · right;right;linarith only [h,Nat.zero_le (a^5*D^5)]
  have hnd := small_common hd d.pa.pos hxa (γ := γ) (show q^γ ∣ D*a-1 from hh)
  have c1 : X ≤ D^2*2 ∨ H ≤ D^2*2 := by
    have hl := (Nat.le_of_dvd (by unfold row;omega : 0 < row D) hnd).trans (row_bound (by omega)).le
    rw [mul_comm 2] at hl
    rcases le_total γ α with h|h
    · right;rwa [min_eq_left h] at hl
    · left;rwa [min_eq_right h] at hl
  have c2 : R ≤ D^4*2^4 ∨ R ≤ b*D*2^4 ∨ X^3 ≤ D^4*2^4 ∨ X^3 ≤ b*D*2^4 ∨
      H^3 ≤ D^4*2^4 ∨ H^3 ≤ b*D*2^4 := by
    unfold X R H
    rcases pair_lift6 d.pq hq hd h3d (by omega : 11 ≤ b) hrb hnd with h|h|h|h|h|h
    · left;linarith only [h]
    · iterate 4 right
      left;linarith only [h]
    · right;right;left;linarith only [h]
    · right;left;linarith only [h]
    · iterate 5 right
      linarith only [h]
    · iterate 3 right
      left;linarith only [h]
  obtain ⟨c3,c5⟩ := TailA.roots (α := α) d.pq hq ha hab hu hA hzu hrb
  obtain ⟨c7,c8,c9⟩ := TailA.lifting d.pq hq ha hab hd (show X=q^α from rfl)
    (show R=q^β from rfl) (show H=q^γ from rfl) hA hrb hh hu hqu
  obtain ⟨L,hL⟩ := hh
  have hve : Y*X*R+L=V*E := by
    apply Nat.eq_of_mul_eq_mul_left hp
    have h1 : H*(V*E)=(c+1)*V := by rw [← mul_assoc,mul_comm H V,mul_assoc,← hE,mul_comm]
    have h2 := hY.symm.trans hz
    rw [h1,mul_add,h2]
    linarith only [show V=1+H*L by omega]
  have hs : a^2 ∣ Y*X*R+L := by
    rw [hve,sq]
    exact mul_dvd_mul (dvd_mul_left a D) haE
  let δ := min α θ
  have hδ : q^δ=X ∨ q^δ=Y := by
    rw [hy']
    unfold δ X
    rcases le_total α θ with h|h
    · left;rw [min_eq_left h]
    · right;rw [min_eq_right h]
  have hδx : q^δ ∣ X := pow_dvd_pow q (min_le_left _ _)
  have hδy : q^δ ∣ Y := by rw [hy'];exact pow_dvd_pow q (min_le_right _ _)
  have hδa := (((Nat.coprime_primes d.pa d.pq).mpr d.qa.ne').pow_left 2).pow_right δ
  obtain ⟨M,hM⟩ := hrb
  rw [hV] at hhv hh3 hxr hy
  have hl : H*L ≤ a*D := by rw [← hV];omega
  obtain ⟨c4,c6⟩ := TailA.scaled ha hab hd0 hx hy0 hu hA (show row b=R*M from hM) hzu
    hδ hδx hδy hδa hl hs hy.1 hy.2
  apply bad
  apply split_absorb hq d.pb.pos hp (by omega : 0 < V) (by omega : 0 < E) hE hst
  exact PairBudget.tail_a_sc d.pa.pos d.pb.pos hx hr hd0 hp (by omega) hab.le hx2 hr2
    hhv hh3 hxr (by omega) (by omega) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9

theorem Data.tail_only (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) (ht : b ∣ sig s) :
    ¬a ∣ row b ∧ ¬a ∣ sig (q^e) ∧ a^2 ∣ (c+1)/2 := by
  have haB := d.tail_both bad hc ht
  have haS : ¬a ∣ sig (q^e) := by
    intro h
    obtain ⟨hbA,haC⟩ := d.tail_cross bad hc ht h
    exact d.tail_a_sc bad hc ht hbA h haC
  have haT : ¬a ∣ sig s := fun h => bad (d.both_tail hc h ht)
  exact ⟨haB,haS,(((d.pa.coprime_iff_not_dvd.mpr haS).mul_right
    (d.pa.coprime_iff_not_dvd.mpr haT)).pow_left 2).dvd_of_dvd_mul_left (d.a_input haB)⟩

/- Both copies of a and one copy of b cannot all come from the Euler
   factor when the second copy of b comes from the small primes. -/
namespace SourceTiers

lemma square_digit {a X K P U L j : ℕ} (ha : 11 ≤ a) (hj : j ≤ 3)
    (hA : row a = X*U) (hX : X=K*P) (hd : a^2 ∣ K*X^j+L) :
    K ≤ 4*L*U^j ∧ a ≤ 8*L*U^j := by
  have ha0 : 0 < a := by omega
  obtain ⟨t,ht⟩ := hill_expand a (j+1)
  have hd' := dvd_mul_of_dvd_left hd (P*U^(j+1))
  rw [show (K*X^j+L)*(P*U^(j+1)) =
        a^2*t+((j+1)*a+1+P*L*U^(j+1)) by
      rw [hA,mul_pow] at ht
      rw [← add_assoc,← ht,pow_succ X j,hX];ring] at hd'
  have h1 := Nat.le_of_dvd (by positivity)
    ((Nat.dvd_add_right (dvd_mul_right (a^2) t)).mp hd')
  have h2 : a^2 ≤ 2*(P*L*U^(j+1)) := by
    linarith only [h1,Nat.mul_le_mul_right a hj,Nat.mul_le_mul_left a ha,ha]
  have h3 : K ≤ 4*L*U^j := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos ha0 2)
    have hb := (row_bound (a:=a) (by omega)).le
    rw [hA,hX] at hb
    rw [pow_succ U j] at h2
    linarith only [Nat.mul_le_mul_left K h2,Nat.mul_le_mul_right (2*L*U^j) hb]
  have h4 := shift hA ((show a ∣ a^2 by exact dvd_pow_self _ (by decide)).trans hd)
  have h5 : 0 < K := Nat.pos_of_ne_zero (by
    intro hz;rw [hX,hz,zero_mul,zero_mul] at hA;unfold row at hA;omega)
  exact ⟨h3,by linarith only [h3,Nat.le_of_dvd (by omega) h4,
    Nat.zero_le (L*U^j)]⟩

set_option maxHeartbeats 1200000 in
lemma square_range {a X L H E D q α i I j : ℕ}
    (ha : 11 ≤ a) (hq : 0 < q) (hd : 0 < D)
    (hA : X ∣ row a) (hX : X=q^α) (hi : I=q^i)
    (hl : H*L ≤ D) (hdv : a^2 ∣ I+L) (hve : I+L=D*E) (h2 : D*E ≤ 2*I)
    (hj : j ≤ 3) (hlo : j*α ≤ i) (hup : i ≤ (j+1)*α) :
    X^j ≤ D*E ∧ D*E ≤ X^(j+1)*2 ∧ H*E ≤ (2*a^2)^j*8 ∧
      a*X^j*H ≤ (2*a^2)^j*D*8 := by
  have hm : X^j ≤ I := by
    rw [hi,hX,← pow_mul,mul_comm α]
    exact Nat.pow_le_pow_right hq hlo
  have hn : I ≤ X^(j+1) := by
    rw [hi,hX,← pow_mul,mul_comm α]
    exact Nat.pow_le_pow_right hq hup
  let K := q^(i-j*α)
  let P := q^((j+1)*α-i)
  have hkp : X=K*P := by
    unfold K P;rw [hX,← pow_add];congr 1;rw [add_mul,one_mul] at hup ⊢;omega
  have hk : I=K*X^j := by unfold K;rw [hX,hi,← pow_mul,mul_comm α,← pow_add,Nat.sub_add_cancel hlo]
  obtain ⟨U,hu⟩ := hA
  obtain ⟨h1,h3⟩ := square_digit ha hj hu hkp (by rwa [← hk])
  have ha' := (row_bound (a:=a) (by omega)).le
  rw [hu] at ha'
  have hw := Nat.mul_le_mul hl (Nat.pow_le_pow_left ha' j)
  rw [mul_pow] at hw
  refine ⟨by omega,by omega,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hd
    rw [hk] at h2
    linarith only [Nat.mul_le_mul_left H h2,Nat.mul_le_mul_left (2*H*X^j) h1,hw]
  linarith only [Nat.mul_le_mul_right (X^j*H) h3,hw]

end SourceTiers

namespace SourceTiers

lemma inverse_norm {b z K F N : ℕ} (hn : N ∣ row b) (hF : N ∣ F) (hz : b*z=K+F) :
    N ∣ K^2+K*z+z^2 := by
  have h1 := (ZMod.natCast_eq_zero_iff _ _).mpr hn
  have h2 := (ZMod.natCast_eq_zero_iff _ _).mpr hF
  have h3 := congrArg (fun t : ℕ => (t : ZMod N)) hz
  unfold row at h1
  push_cast at h1 h3
  rw [h2,add_zero] at h3
  apply (ZMod.natCast_eq_zero_iff _ N).mp
  push_cast
  rw [← h3]
  calc
    _ = ((b:ZMod N)^2+b+1)*z^2 := by ring
    _ = 0 := by rw [h1,zero_mul]

lemma first_quotient {b K P M L : ℕ} (hL : 0 < L)
    (hB : row b=K*P*M) (hd : b ∣ K+L*M) :
    ∃ t g : ℕ, 0 < t ∧ 0 < g ∧ b*t=1+P*L*M^2 ∧ t^2+t+1=P*M*g ∧ t ≤ P*g^2+L := by
  obtain ⟨z,hz⟩ := hd
  have hd' : b ∣ 1+P*L*M^2 := by
    apply (Nat.dvd_add_right (dvd_mul_right b (b+1))).mp
    rw [show b*(b+1)+(1+P*L*M^2) = b*(z*P*M) by
      unfold row at hB
      linarith only [hB,congrArg (fun t => t*P*M) hz]]
    exact dvd_mul_right _ _
  obtain ⟨t,ht⟩ := hd'
  have hp : 0 < t := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at ht;omega)
  have hpm : P*M ∣ row b := by rw [hB,mul_assoc];exact dvd_mul_left _ _
  have hdg := inverse_norm hpm (show P*M ∣ P*L*M^2 from ⟨L*M,by ring⟩) ht.symm
  rw [show 1^2+1*t+t^2=t^2+t+1 by ring] at hdg
  obtain ⟨g,hg⟩ := hdg
  have hgp : 0 < g := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hg;omega)
  refine ⟨t,g,hp,hgp,ht.symm,hg,Nat.le_of_dvd (by omega) ?_⟩
  have h1 := congrArg (fun u : ℕ => (u : ZMod t)) ht
  have h2 := congrArg (fun u : ℕ => (u : ZMod t)) hg
  have h0 : (t:ZMod t)=0 := (ZMod.natCast_eq_zero_iff _ t).mpr (dvd_refl _)
  push_cast at h1 h2
  rw [h0,mul_zero] at h1
  rw [h0,zero_pow (by decide : 2 ≠ 0),zero_add,zero_add] at h2
  apply (ZMod.natCast_eq_zero_iff _ t).mp
  push_cast
  calc
    _ = (P:ZMod t)*g^2*(1+P*L*M^2)+L*(1-(P*M*g)^2) := by ring
    _ = 0 := by rw [h1,← h2];ring

end SourceTiers

namespace SourceTiers

set_option maxHeartbeats 1600000 in
lemma first_extra {b K P M L H D E R : ℕ} (hb : 13 ≤ b) (hL : 0 < L) (hd : 6 ≤ D) (hl : D=1+H*L)
    (hB : row b=R*M) (hrp : R=K*P) (hdv : b ∣ K+L*M)
    (hi : K*R+L=D*E) (h2 : D*E ≤ 2*(K*R)) :
    R*H^2*E ≤ b^4*D*2^4 ∧ (b^3 ≤ D*E*2^2 ∨ H^3*E^2 ≤ b^5*D*2^10) := by
  have hb0 : 0 < b := by omega
  have hd0 : 0 < D := by omega
  obtain ⟨t,g,ht,hg,ht',hg',htg⟩ := first_quotient hL (show row b=K*P*M by rwa [← hrp]) hdv
  have hlow : b^2 ≤ R*M := by rw [← hB];unfold row;omega
  have hup : 8*(R*M) ≤ 9*b^2 := by
    rw [← hB];unfold row;nlinarith only [hb,Nat.mul_le_mul_left b hb]
  have ht0 : 13 ≤ b*t := hb.trans (Nat.le_mul_of_pos_right _ ht)
  have ht1 : 12*(b*t) ≤ 13*(P*L*M^2) := by omega
  have hscale : 2*(t*K*H*R) ≤ 3*b^3*D := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 384*b by positivity)
    have hx : K*R*H*(P*L*M^2)=H*L*(R*M)^2 := by rw [hrp];ring
    linarith only [Nat.mul_le_mul_left (64*K*R*H) ht1,
      congrArg (fun u => 832*u) hx,
      Nat.mul_le_mul (show H*L ≤ D by omega) (Nat.pow_le_pow_left hup 2),
      Nat.zero_le (D*b^4)]
  have hback : b^3*D ≤ 2*(t*K*H*R) := by
    apply Nat.le_of_mul_le_mul_left _ hb0
    have hx : H*L*(R*M)^2=K*R*H*(P*L*M^2) := by rw [hrp];ring
    linarith only [Nat.mul_le_mul (show D ≤ 2*(H*L) by omega) (Nat.pow_le_pow_left hlow 2),
      hx,Nat.mul_le_mul_left (K*R*H) (show P*L*M^2 ≤ b*t by omega)]
  have hg1 : g*b^2 ≤ 3*K*t^2 := by
    have h' : t^2+t+1 ≤ 3*t^2 := by nlinarith
    rw [hg'] at h'
    have h'' := Nat.mul_le_mul_left g hlow
    rw [hrp] at h''
    linarith only [h'',Nat.mul_le_mul_left K h']
  have hg2 : g*H^2*K*R^2 ≤ 8*D^2*b^4 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*b^2 by positivity)
    linarith only [Nat.mul_le_mul_right (4*H^2*K*R^2) hg1,
      Nat.pow_le_pow_left hscale 2,Nat.zero_le (D^2*b^6)]
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hd0
    linarith only [Nat.mul_le_mul_left (H^2*R) h2,
      Nat.le_mul_of_pos_left (H^2*K*R^2) hg,hg2]
  rcases le_total t (2*L) with h|h
  · left
    apply Nat.le_of_mul_le_mul_left _ hd0
    linarith only [hback,Nat.mul_le_mul_right (K*H*R) h,
      Nat.mul_le_mul (show H*L ≤ D by omega) (show K*R ≤ D*E by omega)]
  right
  have hu : b^3*D ≤ 4*H*R^2*g^2 := by
    have h' := Nat.mul_le_mul_right (2*K*H*R) (show t ≤ 2*(P*g^2) by omega)
    rw [hrp] at h' hback ⊢
    linarith only [hback,h']
  apply Nat.le_of_mul_le_mul_left _ (show 0 < b^3*D^3 by positivity)
  linarith only [Nat.mul_le_mul_left (b^3*D*H^3) (Nat.pow_le_pow_left h2 2),
    Nat.mul_le_mul_right (4*H^3*K^2*R^2) hu,Nat.pow_le_pow_left hg2 2]

end SourceTiers

namespace SourceTiers

lemma second_norm {b K R M H L D E : ℕ} (hb : 13 ≤ b)
    (hk : 0 < K) (hB : row b=R*M) (hdv : b ∣ K+L*M^2)
    (hl : H*L ≤ D) (hi : K*R^2+L=D*E) :
    b^2*R^3 ≤ D^2*E^2*2^4 ∨ R^3*H^2 ≤ b^4*D^2*2^8 := by
  have hb0 : 0 < b := by omega
  have hu : R*M ≤ 2*b^2 := by rw [← hB];exact (row_bound (by omega)).le
  have hw : b^2 ≤ R*M := by rw [← hB];unfold row;omega
  obtain ⟨z,hz⟩ := hdv
  have hM : M ∣ row b := by rw [hB];exact dvd_mul_left _ _
  have hF : M ∣ L*M^2 := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  have ht := Nat.le_of_dvd (by positivity) (inverse_norm hM hF hz.symm)
  have h0 : M ≤ 3*K^2 ∨ M ≤ 3*z^2 := by
    rcases le_total K z with h|h
    · right;linarith only [ht,Nat.mul_le_mul_right z h,Nat.pow_le_pow_left h 2]
    · left;linarith only [ht,Nat.mul_le_mul_left K h,Nat.pow_le_pow_left h 2]
  have h1 : M ≤ 16*K^2 ∨ b^2*M ≤ 16*(L*M^2)^2 := by
    rcases h0 with h|h
    · left;omega
    rcases le_total K (L*M^2) with he|he
    · right;linarith only [Nat.mul_le_mul_left (b^2) h,
        Nat.pow_le_pow_left (show b*z ≤ 2*(L*M^2) by omega) 2,Nat.zero_le ((L*M^2)^2)]
    · left
      have hz' : z ≤ 2*K := (Nat.le_mul_of_pos_left z hb0).trans (by omega)
      linarith only [h,Nat.pow_le_pow_left hz' 2,Nat.zero_le (K^2)]
  rcases h1 with h|h
  · left
    linarith only [Nat.mul_le_mul_right (R^3) hw,Nat.mul_le_mul_left (R^4) h,
      Nat.pow_le_pow_left (show K*R^2 ≤ D*E by omega) 2]
  right
  apply Nat.le_of_mul_le_mul_left _ (show 0 < b^4 by positivity)
  linarith only [Nat.mul_le_mul_right (b^2*R^3*H^2) hw,
    Nat.mul_le_mul_right (R^4*H^2) h,
    Nat.mul_le_mul (Nat.pow_le_pow_left hl 2) (Nat.pow_le_pow_left hu 4)]

end SourceTiers

namespace TailCC

private lemma residue {a b T L X R Y D E N : ℕ} (hn : N ∣ R)
    (hi : Y*X*R+L=D*E) (ht : a^2*b*T=D*E) :
    (a : ZMod N)^2*b*T=L := by
  have h := congrArg (fun t : ℕ => (t : ZMod N)) (ht.trans hi.symm)
  push_cast at h
  rw [(ZMod.natCast_eq_zero_iff _ N).mpr hn,mul_zero,zero_add] at h
  exact h

set_option maxHeartbeats 900000 in
private lemma small {a b q α β T L Y D E : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (hab : a < b) (hA : q^α ∣ row a) (hB : q^β ∣ row b)
    (hi : Y*q^α*q^β+L=D*E) (ht : a^2*b*T=D*E) (hl : L < T) :
    (a^4*b^2*q^α ≤ D^2*E^2*2^2 ∨ a^4*b^2*q^β ≤ D^2*E^2*2^2) ∧
    (a^2*(q^α)^2 ≤ D*E*2^2 ∨ a^2*q^β ≤ D*E*2^2) := by
  let n := min α β
  let m := min (α*2) β
  let N := q^n
  let J := q^m
  have hnR : N ∣ q^β := pow_dvd_pow q (min_le_right α β)
  have hjR : J ∣ q^β := pow_dvd_pow q (min_le_right (α*2) β)
  have hnA : N ∣ row a := (pow_dvd_pow q (min_le_left α β)).trans hA
  have hnB := hnR.trans hB
  have hjN : J ∣ N^2 := by
    unfold J N
    rw [← pow_mul]
    exact pow_dvd_pow _ (show m ≤ n*2 by unfold m n;omega)
  have h1 := residue hnR hi ht
  have h2 := (ZMod.natCast_eq_zero_iff _ N).mpr hnA
  unfold row at h2
  push_cast at h2
  have hout : N ≤ 4*T^2 ∧ J ≤ 4*b*T := by
    rcases pair_cross_roots pq hq hab hnA hnB with h|h
    · have hb := (ZMod.natCast_eq_zero_iff _ N).mpr h
      rw [Nat.cast_sub hab.le] at hb
      have hb' := sub_eq_zero.mp hb
      have he : (T : ZMod N)=L := by
        rw [hb'] at h1
        calc
          _ = (a:ZMod N)^2*a*T-((a:ZMod N)-1)*(a^2+a+1)*T := by ring
          _ = _ := by rw [h1,h2];ring
      have hd : N ∣ T-L := by
        apply (ZMod.natCast_eq_zero_iff _ N).mp
        rw [Nat.cast_sub hl.le,he,sub_self]
      have hn : N ≤ T := (Nat.le_of_dvd (Nat.sub_pos_of_lt hl) hd).trans (Nat.sub_le _ _)
      have hb0 : N ≤ b := (Nat.le_of_dvd (Nat.sub_pos_of_lt hab) h).trans (Nat.sub_le _ _)
      have hT : 0 < T := by omega
      constructor
      · linarith only [hn,Nat.le_mul_of_pos_right T hT,Nat.zero_le (T^2)]
      · have hj := Nat.le_of_dvd (pow_pos (pow_pos pq.pos n) 2) hjN
        change J ≤ N^2 at hj
        linarith only [hj,Nat.mul_le_mul hb0 hn,Nat.zero_le (b*T)]
    · constructor
      · have hb := (ZMod.natCast_eq_zero_iff _ N).mpr h
        push_cast at hb
        have he : (L : ZMod N)=a*T := by
          calc
            _ = (a:ZMod N)^2*b*T := h1.symm
            _ = a*T+a^2*(a+b+1)*T-a*(a^2+a+1)*T := by ring
            _ = _ := by rw [hb,h2];ring
        have hd : N ∣ T^2+T*L+L^2 := by
          apply (ZMod.natCast_eq_zero_iff _ N).mp
          push_cast
          rw [he]
          calc
            _ = ((a:ZMod N)^2+a+1)*T^2 := by ring
            _ = _ := by rw [h2,zero_mul]
        have hT : 0 < T := by omega
        linarith only [Nat.le_of_dvd (show 0 < T^2+T*L+L^2 by positivity) hd,
          Nat.mul_le_mul_left T hl.le,Nat.pow_le_pow_left hl.le 2,Nat.zero_le (T^2)]
      · have hj := residue hjR hi ht
        have hB0 := (ZMod.natCast_eq_zero_iff _ J).mpr (hjR.trans hB)
        have hsq := (ZMod.natCast_eq_zero_iff _ J).mpr (hjN.trans (pow_dvd_pow_of_dvd h 2))
        unfold row at hB0
        push_cast at hB0 hsq
        have hh : (a:ZMod J)^2*b=a+(a+b+1) := by
          calc
            _ = (a:ZMod J)+(a+b+1)+((b:ZMod J)+1-2*(a+b+1))*(b^2+b+1)+b*(a+b+1)^2 := by ring
            _ = _ := by rw [hB0,hsq];ring
        rw [hh] at hj
        have hv : L < (a+(a+b+1))*T := hl.trans_le (Nat.le_mul_of_pos_left T (by omega))
        have hd : J ∣ (a+(a+b+1))*T-L := by
          apply (ZMod.natCast_eq_zero_iff _ J).mp
          rw [Nat.cast_sub hv.le]
          push_cast
          rw [hj,sub_self]
        have h0 := (Nat.le_of_dvd (Nat.sub_pos_of_lt hv) hd).trans (Nat.sub_le _ _)
        linarith only [h0,Nat.mul_le_mul_right T (show a+(a+b+1) ≤ 4*b by omega)]
  have hc : a^4*b^2*N ≤ D^2*E^2*2^2 := by
    linarith only [Nat.mul_le_mul_left (a^4*b^2) hout.1,congrArg (fun x => x^2) ht]
  have hd : a^2*J ≤ D*E*2^2 := by
    linarith only [Nat.mul_le_mul_left (a^2) hout.2,ht]
  constructor
  · unfold N n at hc
    rcases le_total α β with h|h
    · left;rwa [min_eq_left h] at hc
    · right;rwa [min_eq_right h] at hc
  · unfold J m at hd
    rcases le_total (α*2) β with h|h
    · left;rwa [min_eq_left h,pow_mul] at hd
    · right;rwa [min_eq_right h] at hd

private lemma not_square {a w K : ℕ} (ha : 0 < a) (hw : 0 < w) :
    K^2 ≠ 4*row a*w^2 := by
  intro h
  have he : K^2=(2*w)^2*row a := by rw [h];ring
  have hd : 2*w ∣ K := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨_,he⟩
  obtain ⟨k,hk⟩ := hd
  rw [hk,mul_pow] at he
  have hk2 := Nat.eq_of_mul_eq_mul_left (show 0 < (2*w)^2 by positivity) he
  unfold row at hk2
  rcases le_or_gt k a with h0|h0
  · linarith only [hk2,ha,Nat.pow_le_pow_left h0 2]
  · linarith only [hk2,ha,Nat.pow_le_pow_left (show a+1 ≤ k by omega) 2]

set_option maxHeartbeats 1100000 in
private lemma lift {a b q α β : ℕ} (pq : q.Prime) (hq : 7 ≤ q) (ha : 11 ≤ a)
    (hab : a < b) (hA : q^α ∣ row a) (hB : q^β ∣ row b) :
    (q^α)^3 ≤ a^4*2^6 ∨ (q^α)^3 ≤ b^2*2^6 ∨ (q^α)^3 ≤ a^3*b*2^6 ∨
    (q^β)^2 ≤ a^4*2^6 ∨ (q^β)^2 ≤ b^2*2^6 ∨ (q^β)^2 ≤ a^3*b*2^6 := by
  let n := min α β
  let m := min (α*3) (β*2)
  let N := q^m
  have hnA := (pow_dvd_pow q (min_le_left α β)).trans hA
  have hnB := (pow_dvd_pow q (min_le_right α β)).trans hB
  obtain ⟨w,hw,hd⟩ : ∃ w : ℕ, (w=b-a ∨ w=a+b+1) ∧ q^n ∣ w := by
    rcases pair_cross_roots pq hq hab hnA hnB with h|h
    · exact ⟨_,.inl rfl,h⟩
    · exact ⟨_,.inr rfl,h⟩
  have hw0 : 0 < w := by rcases hw with h|h <;> omega
  have hw1 : w ≤ 2*b := by rcases hw with h|h <;> omega
  obtain ⟨K,hK⟩ : ∃ K : ℕ, K^2+2*row b*w^2=(row b)^2+w^4 := by
    rcases le_total (row b) (w^2) with h|h
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
      refine ⟨k,?_⟩
      linarith only [congrArg (fun t => t^2) hk,congrArg (fun t => row b*t) hk]
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
      refine ⟨k,?_⟩
      rw [hk];ring
  have hd1 : N ∣ (row b)^2 := by
    have hh := pow_dvd_pow_of_dvd hB 2
    rw [← pow_mul] at hh
    exact (pow_dvd_pow _ (show m ≤ β*2 by unfold m;omega)).trans hh
  have hd2 : N ∣ w^4 := by
    have hh := pow_dvd_pow_of_dvd hd 4
    rw [← pow_mul] at hh
    exact (pow_dvd_pow _ (show m ≤ n*4 by unfold n m;omega)).trans hh
  have hd3 : N ∣ 2*row b*w^2 := by
    have hh := mul_dvd_mul (dvd_mul_of_dvd_right hB 2) (pow_dvd_pow_of_dvd hd 2)
    rw [← pow_mul,← pow_add] at hh
    exact (pow_dvd_pow _ (show m ≤ β+n*2 by unfold n m;omega)).trans hh
  have hd4 : N ∣ 4*row a*w^2 := by
    have hh := mul_dvd_mul (dvd_mul_of_dvd_right hA 4) (pow_dvd_pow_of_dvd hd 2)
    rw [← pow_mul,← pow_add] at hh
    exact (pow_dvd_pow _ (show m ≤ α+n*2 by unfold n m;omega)).trans hh
  have hd5 : N ∣ K^2 := by
    apply (Nat.dvd_add_left hd3).mp
    rw [hK]
    exact dvd_add hd1 hd2
  let A := (row a)^2
  let B := 2*row a*(2*a+1)*w
  have hr : K^2+3*w^2=4*row a*w^2+A+B ∨ K^2+3*w^2+B=4*row a*w^2+A := by
    rcases hw with h|h
    · left
      have hb : b=a+w := by omega
      rw [hb] at hK
      unfold A B row
      unfold row at hK
      linarith only [hK]
    · right
      unfold A B
      rw [h] at hK ⊢
      unfold row
      unfold row at hK
      linarith only [hK]
  have hlim : N ≤ A+B+3*w^2 := by
    rcases lt_or_gt_of_ne (not_square (by omega : 0 < a) hw0 (K:=K)) with h|h
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hd4 hd5)
      omega
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hd5 hd4)
      omega
  have hb := (row_bound (show 3 ≤ a by omega)).le
  have hv : N ≤ 4*a^4+24*a^3*b+12*b^2 := by
    unfold A B at hlim
    linarith only [hlim,Nat.pow_le_pow_left hb 2,Nat.pow_le_pow_left hw1 2,
      Nat.mul_le_mul (Nat.mul_le_mul hb (show 2*a+1 ≤ 3*a by omega)) hw1]
  have ho : N ≤ a^4*2^6 ∨ N ≤ b^2*2^6 ∨ N ≤ a^3*b*2^6 := by
    by_contra! h
    linarith only [hv,h.1,h.2.1,h.2.2,Nat.zero_le N]
  unfold N m at ho
  rcases le_total (α*3) (β*2) with h|h
  · rw [min_eq_left h,pow_mul] at ho
    rcases ho with h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  · rw [min_eq_right h,pow_mul] at ho
    exact .inr (.inr (.inr ho))

private lemma gap {a X P Q J K G B : ℕ} (hG : a^2 ∣ G)
    (he : G+a^2*J+Q=P+a^2*K) (hp : Q < P)
    (hb : X^2*P ≤ X^2*Q+B) : a^2*X^2 ≤ B := by
  have hh : a^2 ∣ P-Q := by
    apply (Nat.dvd_add_left (dvd_mul_right (a^2) K)).mp
    rw [show P-Q+a^2*K=G+a^2*J by linarith only [he,Nat.sub_add_cancel hp.le]]
    exact dvd_add hG (dvd_mul_right _ _)
  have h := Nat.le_of_dvd (Nat.sub_pos_of_lt hp) hh
  linarith only [Nat.mul_le_mul_left (X^2) h,
    congrArg (fun t => X^2*t) (Nat.sub_add_cancel hp.le),hb]

set_option maxHeartbeats 1150000 in
private lemma positive_gap {a b X U Y F z w : ℕ} (ha : 11 ≤ a) (hab : a < b)
    (hx : 0 < X) (hy : 0 < Y) (hA : row a = X*U) (hw : b-a=X*w)
    (hz : Y*X+F=b*z) (hs : a^2 ∣ Y*X*(b+1)+z) :
    a^2*X^2 ≤ 8*a*b*Y*X+8*a^4*z+4*a^2*b*F := by
  let P := Y*(2*a+1)*(U+w)+z*U^2+2*a^2*w^2*z
  let Q := 2*a^2*w*Y
  let V := 2*a*b+b+a^2+2*a+1
  let W := (row a)^2+2*a^4
  have hb : b=a+X*w := by omega
  have he : X^2*P+4*a^3*F=X^2*Q+Y*X*V+z*W+2*a^2*b*F := by
    unfold P Q V W
    have h1 := congrArg (fun t => Y*X*(2*a+1)*t) hA
    have h2 := congrArg (fun t => z*t^2) hA
    unfold row at h1 h2 ⊢
    rw [hb] at hz ⊢
    linarith only [h1,h2,congrArg (fun t => 2*a^2*(X*w)*t) hz,
      congrArg (fun t => 2*a^3*t) hz]
  have hp : Q < P := by
    rcases le_total F (a*z) with h|h
    · by_contra! hle
      have hmul := Nat.mul_le_mul_left (X^2) hle
      have hv : 0 < Y*X*V := by unfold V;positivity
      unfold W at he
      linarith only [he,hv,hmul,Nat.mul_le_mul_left (2*a^3) h,
        Nat.mul_le_mul_right (2*a^2*F) hab.le,Nat.zero_le (z*(row a)^2)]
    · have hwy : Y ≤ w*z := by
        apply Nat.le_of_mul_le_mul_left _ hx
        rw [hb] at hz
        linarith only [hz,h]
      have hu : 0 < U := by
        by_contra! hn
        rw [show U=0 by omega,mul_zero] at hA
        unfold row at hA
        omega
      have ht : 0 < Y*(2*a+1)*(U+w) := by positivity
      unfold P Q
      linarith only [ht,Nat.mul_le_mul_left (2*a^2*w) hwy,Nat.zero_le (z*U^2)]
  refine gap (P:=P) (Q:=Q) (J:=2*w^2*z)
    (K:=Y*((a+2)*U+(a^2+2*a+5)*w)) (dvd_mul_of_dvd_left hs (U^2)) ?_ hp ?_
  swap
  · have hv : V ≤ 8*a*b := by
      unfold V
      linarith only [Nat.mul_le_mul_left a hab.le,Nat.le_mul_of_pos_left b (show 0<a by omega),
        Nat.le_mul_of_pos_right a (show 0<b by omega),ha]
    have hw' : W ≤ 8*a^4 := by
      unfold W
      linarith only [Nat.pow_le_pow_left (row_bound (show 3 ≤ a by omega)).le 2,Nat.zero_le (a^4)]
    linarith only [he,Nat.mul_le_mul_left (Y*X) hv,Nat.mul_le_mul_left z hw',
      Nat.zero_le (a^3*F),Nat.zero_le (a^2*b*F)]
  · unfold P Q
    rw [hb]
    unfold row at hA
    linarith only [congrArg (fun t => Y*U*(a+1)*t) hA,congrArg (fun t => Y*w*t^2) hA]

set_option maxHeartbeats 1150000 in
private lemma opposite_gap {a b X U Y F z w : ℕ} (ha : 11 ≤ a) (hab : a < b)
    (hx : 0 < X) (hy : 0 < Y) (hA : row a=X*U) (hw : a+b+1=X*w)
    (hz : Y*X+F=b*z) (hs : a^2 ∣ Y*X*(b+1)+z) :
    a^2*X^2 ≤ 8*a*b*Y*X+8*a^4*z+4*a^2*b*F := by
  let P := Y*(2*a+1)*w+z*U^2+a^2*w^2*z
  let Q := Y*a*U+a^2*w*Y
  let V := 2*a*(a+b+1)+b+1
  let W := (row a)^2+a^2*(a+1)^2
  have he : X^2*P=X^2*Q+Y*X*V+z*W+a^2*(b+2*a+2)*F := by
    unfold P Q V W
    have h1 := congrArg (fun t => Y*a*X*t) hA
    have h2 := congrArg (fun t => z*t^2) hA
    unfold row at h1 h2 ⊢
    linarith only [h1,h2,congrArg (fun t => Y*X*(2*a+1)*t) hw,
      congrArg (fun t => a^2*z*t^2) hw,congrArg (fun t => Y*X*a^2*t) hw,
      congrArg (fun t => a^2*(b+2*a+2)*t) hz]
  have hp : Q < P := by
    by_contra! hle
    have hmul := Nat.mul_le_mul_left (X^2) hle
    have hv : 0 < Y*X*V := by unfold V;positivity
    linarith only [he,hv,hmul,Nat.zero_le (z*W),Nat.zero_le (a^2*(b+2*a+2)*F)]
  refine gap (P:=P) (Q:=Q) (J:=Y*(a+1)*U+w^2*z)
    (K:=Y*(a^2+2*a+3)*w+w*Y) (dvd_mul_of_dvd_left hs (U^2)) ?_ hp ?_
  swap
  · have hv : V ≤ 8*a*b := by
      unfold V
      linarith only [Nat.mul_le_mul_left a hab.le,Nat.le_mul_of_pos_left b (show 0<a by omega),
        Nat.le_mul_of_pos_right a (show 0<b by omega),ha]
    have hw' : W ≤ 8*a^4 := by
      unfold W
      linarith only [Nat.pow_le_pow_left (row_bound (show 3 ≤ a by omega)).le 2,
        Nat.mul_le_mul_left (a^2) (Nat.pow_le_pow_left (show a+1 ≤ 2*a by omega) 2)]
    linarith only [he,Nat.mul_le_mul_left (Y*X) hv,Nat.mul_le_mul_left z hw',
      Nat.mul_le_mul_left (a^2*F) (show b+2*a+2 ≤ 4*b by omega)]
  · unfold P Q
    unfold row at hA
    linarith only [congrArg (fun t => Y*U*a*t) hA,congrArg (fun t => Y*w*t^2) hA,
      congrArg (fun t => Y*X*U^2*t) hw]

private lemma gap_out {a b X R Y L M H D E z : ℕ} (ha : 0 < a) (hab : a < b)
    (_hh : 0 < H) (hB : row b=R*M)
    (hi : Y*X*R+L=D*E) (hd : H*L ≤ D) (hz : Y*X+L*M=b*z)
    (hg : a^2*X^2 ≤ 8*a*b*Y*X+8*a^4*z+4*a^2*b*(L*M))
    (hb : 3 ≤ b) :
    a*X^2*R ≤ b*D*E*2^6 ∨ b*X^2*R ≤ a^2*D*E*2^6 ∨ X^2*R*H ≤ b^3*D*2^6 := by
  by_contra! h
  have hi' : Y*X*R ≤ D*E := by omega
  have hf : L*M*R*H ≤ 2*b^2*D := by
    have hb' : R*M ≤ 2*b^2 := by rw [← hB];exact (row_bound hb).le
    linarith only [Nat.mul_le_mul hd hb']
  have hv : a^2*b*X^2 ≤ 8*a*b^2*Y*X+8*a^4*Y*X+12*a^2*b^2*L*M := by
    linarith only [Nat.mul_le_mul_left b hg,congrArg (fun v => 8*a^4*v) hz,
      Nat.mul_le_mul_right (8*a^2*L*M) (Nat.pow_le_pow_left hab.le 2)]
  have h1 : 64*b*Y*X < a*X^2 := by
    by_contra! hn
    linarith only [h.1,Nat.mul_le_mul_right R hn,Nat.mul_le_mul_left (64*b) hi']
  have h2 : 64*a^2*Y*X < b*X^2 := by
    by_contra! hn
    linarith only [h.2.1,Nat.mul_le_mul_right R hn,Nat.mul_le_mul_left (64*a^2) hi']
  have h3 : 32*b*L*M < X^2 := by
    by_contra! hn
    linarith only [h.2.2,Nat.mul_le_mul_right (R*H) hn,Nat.mul_le_mul_left (32*b) hf]
  have hb0 : 0 < b := by omega
  linarith only [hv,Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos ha hb0),
    Nat.mul_lt_mul_of_pos_left h2 (pow_pos ha 2),
    Nat.mul_lt_mul_of_pos_left h3 (show 0 < a^2*b by positivity),Nat.zero_le (a^2*b*X^2)]

set_option maxHeartbeats 1000000 in
private lemma main_gap {a b q α β Y M L D E T H : ℕ}
    (pq : q.Prime) (hq : 7 ≤ q) (ha : 11 ≤ a) (hab : a < b)
    (hy : 0 < Y) (hA : q^α ∣ row a) (hB : row b=q^β*M)
    (hi : Y*q^α*q^β+L=D*E) (ht : a^2*b*T=D*E) (hh : 0 < H) (hd : H*L ≤ D) :
    q^β ≤ q^α ∨ a*(q^α)^2*q^β ≤ b*D*E*2^6 ∨ b*(q^α)^2*q^β ≤ a^2*D*E*2^6 ∨
      (q^α)^2*q^β*H ≤ b^3*D*2^6 := by
  rcases le_total β α with h|h
  · exact .inl (Nat.pow_le_pow_right pq.pos h)
  right
  have hx := pow_pos pq.pos α
  have hxa : q^α ∣ row b := (pow_dvd_pow q h).trans ⟨M,hB⟩
  have he : Y*q^α*row b+L*M=a^2*b*T*M := by
    rw [hB];linarith only [congrArg (fun v => v*M) (hi.trans ht.symm)]
  have hi' : Y*q^α*b*(b+1)+(Y*q^α+L*M)=a^2*b*T*M := by
    unfold row at he
    linarith only [he]
  have hb : b ∣ Y*q^α+L*M := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_left b (Y*q^α)) (b+1))).mp
    rw [hi']
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  obtain ⟨z,hz⟩ := hb
  rw [hz] at hi'
  have hs : a^2 ∣ Y*q^α*(b+1)+z := by
    refine ⟨T*M,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0 < b by omega)
    linarith only [hi']
  obtain ⟨U,hU⟩ := hA
  apply gap_out (show 0 < a by omega) hab hh hB hi hd hz _ (by omega)
  rcases pair_cross_roots pq hq hab (show q^α ∣ row a from ⟨U,hU⟩) hxa with ⟨w,hw⟩|⟨w,hw⟩
  · exact positive_gap ha hab hx hy hU hw hz hs
  · exact opposite_gap ha hab hx hy hU hw hz hs

lemma inputs {a b q α β η M L D E T H : ℕ}
    (pq : q.Prime) (hq : 7 ≤ q) (ha : 11 ≤ a) (hab : a < b)
    (hA : q^α ∣ row a) (hB : row b=q^β*M)
    (hi : q^η*q^α*q^β+L=D*E) (ht : a^2*b*T=D*E)
    (hl : L < T) (hh : 0 < H) (hd : H*L ≤ D) (_h2 : D*E ≤ 2*(q^η*q^α*q^β)) :
    (a^4*b^2*q^α ≤ D^2*E^2*2^2 ∨ a^4*b^2*q^β ≤ D^2*E^2*2^2) ∧
    (a^2*(q^α)^2 ≤ D*E*2^2 ∨ a^2*q^β ≤ D*E*2^2) ∧
    (q^β ≤ q^α ∨ a*(q^α)^2*q^β ≤ b*D*E*2^6 ∨ b*(q^α)^2*q^β ≤ a^2*D*E*2^6 ∨
      (q^α)^2*q^β*H ≤ b^3*D*2^6) ∧
    ((q^α)^3 ≤ a^4*2^6 ∨ (q^α)^3 ≤ b^2*2^6 ∨ (q^α)^3 ≤ a^3*b*2^6 ∨
      (q^β)^2 ≤ a^4*2^6 ∨ (q^β)^2 ≤ b^2*2^6 ∨ (q^β)^2 ≤ a^3*b*2^6) := by
  have hr : q^β ∣ row b := ⟨M,hB⟩
  obtain ⟨c2,c3⟩ := small pq hq hab hA hr hi ht hl
  exact ⟨c2,c3,main_gap pq hq ha hab (pow_pos pq.pos η) hA hB hi ht hh hd,
    lift pq hq ha hab hA hr⟩

end TailCC

private lemma tail_cc4_gap {d u v x y : ℕ} (hx : d ∣ x) (hy : d ∣ y)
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

set_option maxHeartbeats 2000000 in
private lemma tail_cc4_ne {b W K P Z G z : ℕ} (hb3 : b % 3 ≠ 0) (hg3 : G % 3 = 1)
    (hz3 : 3 ∣ z+(b+1)*G) (hk : K+row b=W^2)
    (hp : P+G=W*z) (he : Z+K*z=2*P*W) : Z^2 ≠ K*P^2 := by
  intro hn
  have hbg : (b : ZMod 3) ≠ 0 := by
    intro h
    exact hb3 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 3).mp h))
  have hg : (G : ZMod 3) = 1 := by
    have hd : 3 ∣ G+2 := Nat.dvd_of_mod_eq_zero (by omega)
    have hv := (ZMod.natCast_eq_zero_iff _ 3).mpr hd
    push_cast at hv
    exact (show ∀ v : ZMod 3, v+2=0 → v=1 by decide) _ hv
  have hz := (ZMod.natCast_eq_zero_iff _ 3).mpr hz3
  have hk' := congrArg (fun v : ℕ => (v : ZMod 3)) hk
  have hp' := congrArg (fun v : ℕ => (v : ZMod 3)) hp
  have he' := congrArg (fun v : ℕ => (v : ZMod 3)) he
  have hn' := congrArg (fun v : ℕ => (v : ZMod 3)) hn
  unfold row at hk'
  push_cast at hz hk' hp' he' hn'
  rw [hg] at hz hp'
  have ht : ∀ b w : ZMod 3, b ≠ 0 →
      let z := -((b+1)*1)
      let k := w^2-(b^2+b+1)
      let p := w*z-1
      let e := 2*p*w-k*z
      e^2=k*p^2 → w=0 ∧ e=0 ∧ p ≠ 0 := by decide
  have hw' := ht b W hbg
  dsimp only at hw'
  have hze := eq_neg_of_add_eq_zero_left hz
  have hke := eq_sub_of_add_eq hk'
  have hpe := eq_sub_of_add_eq hp'
  have hee := eq_sub_of_add_eq he'
  rw [← hze,← hke,← hpe,← hee] at hw'
  obtain ⟨hw,hz0,hp0⟩ := hw' hn'
  have hw9 : 9 ∣ W^2 := pow_dvd_pow_of_dvd ((ZMod.natCast_eq_zero_iff _ 3).mp hw) 2
  have hz9 : 9 ∣ Z^2 := pow_dvd_pow_of_dvd ((ZMod.natCast_eq_zero_iff _ 3).mp hz0) 2
  have hp3 : ¬3 ∣ P := fun h => hp0 ((ZMod.natCast_eq_zero_iff _ 3).mpr h)
  have hc : Nat.Coprime 9 (P^2) :=
    ((((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hp3).pow_left 2).pow_right 2)
  rw [hn] at hz9
  have h9 : 9 ∣ row b := by
    apply hc.dvd_of_dvd_mul_right
    apply (Nat.dvd_add_right hz9).mp
    rw [← add_mul,hk]
    exact dvd_mul_of_dvd_left hw9 _
  have h0 := (ZMod.natCast_eq_zero_iff _ 9).mpr h9
  unfold row at h0
  push_cast at h0
  exact (show ∀ x : ZMod 9, x^2+x+1 ≠ 0 by decide) _ h0

private lemma tail_cc4_norm {b W K P Z G z X R N : ℕ}
    (hb3 : b % 3 ≠ 0) (hg3 : G % 3 = 1) (hz3 : 3 ∣ z+(b+1)*G)
    (hk : K+row b=W^2) (hp : P+G=W*z) (he : Z+K*z=2*P*W)
    (hw : X ∣ W) (hg : X ∣ G) (hx : X^2 ∣ R) (hr : R ∣ row b)
    (hn : N ∣ R) (hn' : N ∣ G*X) :
    N*X^2 ≤ Z^2 ∨ N*X^2 ≤ K*P^2 := by
  have hi : Z+G*W=P*W+row b*z := by
    linarith only [he,congrArg (fun t => t*W) hp,congrArg (fun t => t*z) hk]
  have hP : X ∣ P := by
    apply (Nat.dvd_add_left hg).mp
    rw [hp]
    exact dvd_mul_of_dvd_left hw z
  have hPW : X^2 ∣ P*W := by rw [sq];exact mul_dvd_mul hP hw
  have hGW : X^2 ∣ G*W := by rw [sq];exact mul_dvd_mul hg hw
  have hZ : X^2 ∣ Z := by
    apply (Nat.dvd_add_left hGW).mp
    rw [hi]
    exact dvd_add hPW (dvd_mul_of_dvd_left (hx.trans hr) z)
  have hN := hn.trans hr
  have hNG : N ∣ G*W := hn'.trans (mul_dvd_mul (dvd_refl _) hw)
  have h1 := mul_dvd_mul hNG (dvd_add hZ hPW)
  have h2 := dvd_add (mul_dvd_mul hN (pow_dvd_pow_of_dvd hP 2))
    (mul_dvd_mul (dvd_mul_of_dvd_left hN z) (dvd_add hZ hPW))
  have hv : Z^2+G*W*(Z+P*W) = K*P^2+(row b*P^2+row b*z*(Z+P*W)) := by
    linarith only [congrArg (fun t => t*(Z+P*W)) hi,congrArg (fun t => t*P^2) hk]
  exact tail_cc4_gap h1 h2 hv (tail_cc4_ne hb3 hg3 hz3 hk hp he)

set_option maxHeartbeats 1200000 in
private lemma tail_cc4_size {a b R D H G F W z P Z : ℕ} (ha : 11 ≤ a) (hab : a < b)
    (hh : 0 < H) (hf : R*H*F ≤ 2*b^2*D) (hw : W=a+b+1) (hz : b*z=G+F)
    (hp : P=(a+1)*z+F) (he : Z=(row a+W)*z+2*F*W) :
    (b*R*P ≤ 8*a*(G*R) ∨ R*H*P ≤ 8*b^2*D) ∧
    (b*R*Z ≤ 32*a^2*(G*R) ∨ R*Z ≤ 32*(G*R) ∨
      R*H*Z ≤ 32*a^2*b*D ∨ R*H*Z ≤ 32*b^3*D) := by
  have hb : 0 < b := by omega
  have hW : W ≤ 2*b := by omega
  constructor
  · have heu : b*P=(a+1)*G+W*F := by
      rw [hp,hw]
      linarith only [congrArg (fun t => (a+1)*t) hz]
    have hu : b*R*H*P ≤ 2*a*(G*R)*H+4*b^3*D := by
      linarith only [congrArg (fun t => R*H*t) heu,
        Nat.mul_le_mul_right (G*R*H) (show a+1 ≤ 2*a by omega),Nat.mul_le_mul hW hf]
    by_contra! hc
    obtain ⟨h1,h2⟩ := hc
    linarith only [hu,Nat.mul_lt_mul_of_pos_left h1 hh,Nat.mul_lt_mul_of_pos_left h2 hb,
      Nat.zero_le (b*R*H*P)]
  · have heu : b*Z=(row a+W)*G+(row a+W+2*b*W)*F := by
      rw [he]
      linarith only [congrArg (fun t => (row a+W)*t) hz]
    have hA := (row_bound (by omega : 3 ≤ a)).le
    have hv : row a+W+2*b*W ≤ 2*a^2+6*b^2 := by
      linarith only [hA,hW,Nat.mul_le_mul_left b hW,Nat.le_mul_of_pos_left b hb]
    have hu : b*R*H*Z ≤ 2*a^2*(G*R)*H+2*b*(G*R)*H+4*a^2*b^2*D+12*b^4*D := by
      linarith only [congrArg (fun t => R*H*t) heu,
        Nat.mul_le_mul_right (G*R*H) (Nat.add_le_add hA hW),Nat.mul_le_mul hv hf]
    by_contra! hc
    obtain ⟨h1,h2,h3,h4⟩ := hc
    linarith only [hu,Nat.mul_lt_mul_of_pos_left h1 hh,
      Nat.mul_lt_mul_of_pos_left h2 (Nat.mul_pos hb hh),
      Nat.mul_lt_mul_of_pos_left h3 hb,Nat.mul_lt_mul_of_pos_left h4 hb,
      Nat.zero_le (b*R*H*Z)]

set_option maxHeartbeats 1100000 in
private lemma tail_cc4_cost {a b R G D H J K P Z : ℕ} (hb : 0 < b)
    (hk : K ≤ 6*a*b) (hn : J ≤ Z^2 ∨ J ≤ K*P^2)
    (hp : b*R*P ≤ 8*a*(G*R) ∨ R*H*P ≤ 8*b^2*D)
    (hz : b*R*Z ≤ 32*a^2*(G*R) ∨ R*Z ≤ 32*(G*R) ∨
      R*H*Z ≤ 32*a^2*b*D ∨ R*H*Z ≤ 32*b^3*D) :
    b^2*J*R^2 ≤ a^4*(G*R)^2*2^10 ∨
    J*R^2 ≤ (G*R)^2*2^10 ∨
    J*R^2*H^2 ≤ a^4*b^2*D^2*2^10 ∨
    J*R^2*H^2 ≤ b^6*D^2*2^10 ∨
    b*J*R^2 ≤ a^3*(G*R)^2*2^9 ∨
    J*R^2*H^2 ≤ a*b^5*D^2*2^9 := by
  rcases hn with h|h
  · rcases hz with h1|h1|h1|h1
    · left
      linarith only [Nat.mul_le_mul_left (b^2*R^2) h,Nat.pow_le_pow_left h1 2]
    · right;left
      linarith only [Nat.mul_le_mul_left (R^2) h,Nat.pow_le_pow_left h1 2]
    · right;right;left
      linarith only [Nat.mul_le_mul_left (R^2*H^2) h,Nat.pow_le_pow_left h1 2]
    · right;right;right;left
      linarith only [Nat.mul_le_mul_left (R^2*H^2) h,Nat.pow_le_pow_left h1 2]
  right;right;right;right
  rcases hp with h1|h1
  · left
    apply Nat.le_of_mul_le_mul_left _ hb
    linarith only [Nat.mul_le_mul_left (b^2*R^2) h,Nat.mul_le_mul hk (Nat.pow_le_pow_left h1 2),
      Nat.zero_le (b*a^3*(G*R)^2)]
  · right
    linarith only [Nat.mul_le_mul_left (R^2*H^2) h,Nat.mul_le_mul hk (Nat.pow_le_pow_left h1 2),
      Nat.zero_le (a*b^5*D^2)]

set_option maxHeartbeats 1200000 in
private lemma tail_cc4_finish {a b X R G D H E N : ℕ}
    (hg : 0 < G*R) (hd : 0 < D) (hi : G*R ≤ D*E) (hi' : D*E ≤ 2*(G*R))
    (hn : N=R ∨ N=G*X)
    (hc : b^2*(N*X^2)*R^2 ≤ a^4*(G*R)^2*2^10 ∨
      N*X^2*R^2 ≤ (G*R)^2*2^10 ∨
      N*X^2*R^2*H^2 ≤ a^4*b^2*D^2*2^10 ∨
      N*X^2*R^2*H^2 ≤ b^6*D^2*2^10 ∨
      b*(N*X^2)*R^2 ≤ a^3*(G*R)^2*2^9 ∨
      N*X^2*R^2*H^2 ≤ a*b^5*D^2*2^9) :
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
    X^3*R*H^2*E ≤ a*b^5*D*2^10 := by
  rcases hn with h|h
  · rw [h] at hc
    have hsq := Nat.pow_le_pow_left hi 2
    rcases hc with v|v|v|v|v|v
    · left;linarith only [v,Nat.mul_le_mul_left (a^4) hsq]
    · right;left;linarith only [v,hsq]
    · right;right;left;linarith only [v]
    · right;right;right;left;linarith only [v]
    · right;right;right;right;left;linarith only [v,Nat.mul_le_mul_left (a^3) hsq]
    · right;right;right;right;right;left;linarith only [v]
  rw [h] at hc
  right;right;right;right;right;right
  rcases hc with v|v|v|v|v|v
  · left
    apply Nat.le_of_mul_le_mul_left _ hg
    linarith only [v,Nat.mul_le_mul_left (a^4*(G*R)) hi]
  · right;left
    apply Nat.le_of_mul_le_mul_left _ hg
    linarith only [v,Nat.mul_le_mul_left (G*R) hi]
  · right;right;left
    apply Nat.le_of_mul_le_mul_left _ hd
    linarith only [v,Nat.mul_le_mul_left (X^3*R*H^2) hi']
  · right;right;right;left
    apply Nat.le_of_mul_le_mul_left _ hd
    linarith only [v,Nat.mul_le_mul_left (X^3*R*H^2) hi']
  · right;right;right;right;left
    apply Nat.le_of_mul_le_mul_left _ hg
    linarith only [v,Nat.mul_le_mul_left (a^3*(G*R)) hi]
  · right;right;right;right;right
    apply Nat.le_of_mul_le_mul_left _ hd
    linarith only [v,Nat.mul_le_mul_left (X^3*R*H^2) hi']

set_option maxHeartbeats 1500000 in
private lemma tail_cc4_reverse {a b X R G M D H E T L N : ℕ}
    (ha : 11 ≤ a) (hab : a < b) (hb3 : b % 3 ≠ 0) (hg3 : G % 3 = 1)
    (ht3 : 3 ∣ T) (hB : row b=R*M) (hi : G*R+L=D*E)
    (ht : a^2*b*T=D*E) (hh : 0 < H) (hd : H*L ≤ D) (hi' : D*E ≤ 2*(G*R))
    (hg : X ∣ G) (hx : X^2 ∣ R) (hr : 0 < R) (hw : X ∣ a+b+1)
    (hn : N ∣ R) (hn' : N ∣ G*X) (hn0 : N=R ∨ N=G*X) :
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
    X^3*R*H^2*E ≤ a*b^5*D*2^10 := by
  have hb : 0 < b := by omega
  have hig : 0 < G*R := Nat.mul_pos (by omega) hr
  have hi0 : G*R ≤ D*E := by omega
  have hd0 : 0 < D := by
    by_contra! h
    rw [show D=0 by omega,zero_mul] at hi0
    omega
  have hM : G*row b+L*M=b*(a^2*T*M) := by
    rw [hB]
    linarith only [congrArg (fun t => t*M) (hi.trans ht.symm)]
  have hz0 : b ∣ G+L*M := by
    apply (Nat.dvd_add_right (dvd_mul_right b ((b+1)*G))).mp
    rw [show b*((b+1)*G)+(G+L*M)=G*row b+L*M by unfold row;ring,hM]
    exact dvd_mul_right _ _
  obtain ⟨z,hz'⟩ := hz0
  have hz := hz'.symm
  have hz3 : 3 ∣ z+(b+1)*G := by
    rw [show z+(b+1)*G=a^2*T*M by
      apply Nat.eq_of_mul_eq_mul_left hb
      unfold row at hM
      linarith only [hz,hM]]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ht3 _) _
  let W := a+b+1
  let K := a^2+2*a*b+2*a+b
  let P := (a+1)*z+L*M
  let Z := (row a+W)*z+2*(L*M)*W
  have hk : K+row b=W^2 := by unfold K W row;ring
  have hp : P+G=W*z := by
    unfold P W
    linarith only [hz]
  have he : Z+K*z=2*P*W := by unfold K P Z W row;ring
  have hrB : R ∣ row b := ⟨M,hB⟩
  have hgap := tail_cc4_norm hb3 hg3 hz3 hk hp he hw hg hx hrB hn hn'
  have hf : R*H*(L*M) ≤ 2*b^2*D := by
    have hm : R*M ≤ 2*b^2 := hB.symm.le.trans (row_bound (by omega : 3 ≤ b)).le
    linarith only [Nat.mul_le_mul hm hd]
  have hkl : K ≤ 6*a*b := by
    unfold K
    linarith only [Nat.mul_le_mul_left a hab.le,Nat.le_mul_of_pos_right a hb,
      Nat.le_mul_of_pos_left b (by omega : 0 < a)]
  obtain ⟨hp1,hz1⟩ := tail_cc4_size (W:=W) (P:=P) (Z:=Z) ha hab hh hf rfl hz rfl rfl
  exact tail_cc4_finish hig hd0 hi0 hi' hn0 (tail_cc4_cost hb hkl hgap hp1 hz1)

private lemma tail_cc4_same {a b X G R T L : ℕ} (hab : a < b)
    (hA : X ∣ row a) (hr : X ∣ b-a) (hg : X ∣ G)
    (hi : G*R+L=a^2*b*T) (hl : L < T) : X ≤ T := by
  have hv : T+((a*row a+a^2*(b-a))*T) = L+(G*R+row a*T) := by
    unfold row
    linarith only [hi,congrArg (fun t => a^2*t*T) (Nat.sub_add_cancel hab.le)]
  have hx := dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_right hA a)
    (dvd_mul_of_dvd_right hr (a^2))) T
  have hy := dvd_add (dvd_mul_of_dvd_left hg R) (dvd_mul_of_dvd_left hA T)
  exact (tail_cc4_gap hx hy hv hl.ne').elim id (fun h => h.trans hl.le)

set_option maxHeartbeats 1100000 in
lemma tail_cc4 {a b q α β η M L D H E T : ℕ}
    (pq : q.Prime) (hq : 7 ≤ q) (ha : 11 ≤ a) (hab : a < b)
    (hb3 : b % 3 ≠ 0) (hx3 : q^α % 3 = 1) (hy3 : q^η % 3 = 1) (ht3 : 3 ∣ T)
    (hA : q^α ∣ row a) (hB : row b=q^β*M)
    (hi : q^η*q^α*q^β+L=D*E) (ht : a^2*b*T=D*E)
    (hl : L < T) (hh : 0 < H) (hd : H*L ≤ D) (h2 : D*E ≤ 2*(q^η*q^α*q^β)) :
    q^β ≤ (q^α)^2 ∨
    a^2*b*(q^α) ≤ D*E ∨
    D*E ≤ b*(q^β)*2^4 ∨
    b^2*(q^α)^2*(q^β)^3 ≤ a^4*D^2*E^2*2^10 ∨
    (q^α)^2*(q^β)^3 ≤ D^2*E^2*2^10 ∨
    (q^α)^2*(q^β)^3*H^2 ≤ a^4*b^2*D^2*2^10 ∨
    (q^α)^2*(q^β)^3*H^2 ≤ b^6*D^2*2^10 ∨
    b*(q^α)^2*(q^β)^3 ≤ a^3*D^2*E^2*2^9 ∨
    (q^α)^2*(q^β)^3*H^2 ≤ a*b^5*D^2*2^9 ∨
    b^2*(q^α)^3*q^β ≤ a^4*D*E*2^10 ∨
    (q^α)^3*q^β ≤ D*E*2^10 ∨
    (q^α)^3*(q^β)*H^2*E ≤ a^4*b^2*D*2^11 ∨
    (q^α)^3*(q^β)*H^2*E ≤ b^6*D*2^11 ∨
    b*(q^α)^3*q^β ≤ a^3*D*E*2^9 ∨
    (q^α)^3*(q^β)*H^2*E ≤ a*b^5*D*2^10 := by
  rcases le_total β (α*2) with h|h
  · left
    rw [← pow_mul]
    exact Nat.pow_le_pow_right pq.pos h
  have hx : (q^α)^2 ∣ q^β := by rw [← pow_mul];exact pow_dvd_pow _ h
  have hr : q^β ∣ row b := ⟨M,hB⟩
  have hg : q^α ∣ q^η*q^α := dvd_mul_left _ _
  have hr' := (pow_dvd_pow q (by omega : α ≤ β)).trans hr
  rcases pair_cross_roots pq hq hab hA hr' with hroot|hroot
  · have hs := tail_cc4_same hab hA hroot hg (hi.trans ht.symm) hl
    right;left
    rw [← ht]
    exact Nat.mul_le_mul_left _ hs
  right;right;right
  have hg3 : q^η*q^α % 3 = 1 := by rw [Nat.mul_mod,hy3,hx3]
  rcases le_total β (η+α+α) with h1|h1
  · have hn : q^β ∣ q^η*q^α*q^α := by
      rw [← pow_add,← pow_add]
      exact pow_dvd_pow _ h1
    exact tail_cc4_reverse ha hab hb3 hg3 ht3 hB hi ht hh hd h2 hg hx
      (pow_pos pq.pos _) hroot (dvd_refl _) hn (.inl rfl)
  · have hn : q^η*q^α*q^α ∣ q^β := by
      rw [← pow_add,← pow_add]
      exact pow_dvd_pow _ h1
    exact tail_cc4_reverse ha hab hb3 hg3 ht3 hB hi ht hh hd h2 hg hx
      (pow_pos pq.pos _) hroot hn (dvd_refl _) (.inr rfl)

namespace TailCC

private lemma cube_estimate {a b w : ℕ} (ha : 11 ≤ a) (hab : a < b)
    (hw : w=b-a ∨ w=a+b+1) :
    (row b)^2 ≤ b*w^3+16*a*b^3 ∧ b*w^3 ≤ (row b)^2+16*a*b^3 ∧
      ((row b)^2 < b*w^3 → (row b)^2+a*b^3 ≤ b*w^3) := by
  have hb : 0 < b := by omega
  have hw' : w ≤ 2*b := by rcases hw with h|h <;> omega
  have h1 : (row b)^2 ≤ b^4+8*b^3 := by
    unfold row
    linarith only [Nat.pow_le_pow_right hb (by decide : 2 ≤ 3),
      Nat.pow_le_pow_right hb (by decide : 1 ≤ 3),pow_pos hb 3]
  have h2 : b^4 ≤ (row b)^2 :=
    calc
      _ = (b^2)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left (by unfold row;omega) 2
  have h3 : b^2+b*w+w^2 ≤ 7*b^2 := by
    linarith only [Nat.mul_le_mul_left b hw',Nat.pow_le_pow_left hw' 2]
  have h4 := Nat.mul_le_mul_right (b^3) ha
  refine ⟨?_,?_,?_⟩
  · have h5 : b ≤ a+w := by rcases hw with h|h <;> omega
    linarith only [h1,h4,Nat.mul_le_mul_left (b*(b^2+b*w+w^2)) h5,
      Nat.mul_le_mul_left (a*b) h3,Nat.zero_le (b^3)]
  · have h5 : w ≤ b+2*a := by rcases hw with h|h <;> omega
    linarith only [h2,Nat.mul_le_mul_left (b*(b^2+b*w+w^2)) h5,
      Nat.mul_le_mul_left (2*a*b) h3,Nat.zero_le (a*b^3)]
  · intro h
    rcases hw with ht|ht
    · have h5 := Nat.mul_le_mul_left b (Nat.pow_le_pow_left (show w ≤ b by omega) 3)
      linarith only [h2,h,h5]
    · have h5 := Nat.mul_le_mul_left b (Nat.pow_le_pow_left (show b+a ≤ w by omega) 3)
      linarith only [h1,h4,h5,Nat.zero_le (b^3),Nat.zero_le (a^2*b^2),Nat.zero_le (a^3*b)]

set_option maxHeartbeats 1000000 in
private lemma second_bound {a b R D E H L M N K w z : ℕ}
    (ha : 11 ≤ a) (hab : a < b) (hw : w=b-a ∨ w=a+b+1)
    (hB : row b=R*M) (hi : K*R^2+L=D*E)
    (hl : D=1+H*L) (_hh : 0 < H) (hd : 6 ≤ D)
    (hz : K+L*M^2=b*z) (hk : 0 < K) (hr : 0 < R)
    (hnr : N ∣ R^2) (hnw : N ∣ w^3) :
    a*b^3 ≤ H*E*2 ∨ b*N ≤ D*E*2^5 ∨ N*H ≤ a*b^2*D*2^5 := by
  have hb : 0 < b := by omega
  have he : b*(z*R^2)=K*R^2+L*(row b)^2 := by
    rw [hB]
    linarith only [congrArg (fun t => t*R^2) hz]
  obtain ⟨h1,h2,h3⟩ := cube_estimate ha hab hw
  by_cases h : z*R^2=L*w^3
  · left
    rw [h] at he
    have ht : (row b)^2 < b*w^3 := by
      by_contra! hle
      linarith only [he,Nat.mul_le_mul_left L hle,Nat.mul_pos hk (pow_pos hr 2)]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < D by omega)
    have ht' : L*(a*b^3) ≤ K*R^2 := by
      linarith only [he,Nat.mul_le_mul_left L (h3 ht)]
    linarith only [Nat.mul_le_mul_left H ht',Nat.mul_le_mul_right (a*b^3)
      (show D ≤ 2*(H*L) by omega),congrArg (fun v => H*v) hi,Nat.zero_le (H*L)]
  right
  have h4 : N ∣ z*R^2 := dvd_mul_of_dvd_right hnr z
  have h5 : N ∣ L*w^3 := dvd_mul_of_dvd_right hnw L
  have h6 : b*N ≤ K*R^2+16*L*a*b^3 := by
    rcases lt_or_gt_of_ne h with hv|hv
    · have ht := Nat.le_of_dvd (Nat.sub_pos_of_lt hv) (Nat.dvd_sub h5 h4)
      have ht' : N+z*R^2 ≤ L*w^3 := by omega
      linarith only [he,Nat.mul_le_mul_left L h2,Nat.mul_le_mul_left b ht',Nat.zero_le (K*R^2)]
    · have ht := Nat.le_of_dvd (Nat.sub_pos_of_lt hv) (Nat.dvd_sub h4 h5)
      have ht' : N+L*w^3 ≤ z*R^2 := by omega
      linarith only [he,Nat.mul_le_mul_left L h1,Nat.mul_le_mul_left b ht']
  rcases le_total (16*L*a*b^3) (K*R^2) with h7|h7
  · left;linarith only [h6,h7,hi,Nat.zero_le L,Nat.zero_le (K*R^2)]
  · right
    apply Nat.le_of_mul_le_mul_left _ hb
    have ht : b*N ≤ 32*L*a*b^3 := by linarith only [h6,h7]
    linarith only [Nat.mul_le_mul_right H ht,
      Nat.mul_le_mul_right (32*a*b^3) (show H*L ≤ D by omega)]

lemma second {a b q α β D E H L M K : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (ha : 11 ≤ a) (hab : a < b) (hA : q^α ∣ row a) (hB : row b=q^β*M)
    (hi : K*(q^β)^2+L=D*E) (hl : D=1+H*L) (hh : 0 < H) (hd : 6 ≤ D)
    (hb : b ∣ K+L*M^2) (hk : 0 < K) :
    q^β ≤ q^α ∨ a*b^3 ≤ H*E*2 ∨ b*(q^β)^2 ≤ D*E*2^5 ∨
      (q^β)^2*H ≤ a*b^2*D*2^5 ∨ b*(q^α)^3 ≤ D*E*2^5 ∨
      (q^α)^3*H ≤ a*b^2*D*2^5 := by
  rcases le_total β α with h|h
  · exact .inl (Nat.pow_le_pow_right pq.pos h)
  right
  have hx : q^α ∣ row b := (pow_dvd_pow q h).trans ⟨M,hB⟩
  obtain ⟨w,hw,hdw⟩ : ∃ w : ℕ, (w=b-a ∨ w=a+b+1) ∧ q^α ∣ w := by
    rcases pair_cross_roots pq hq hab hA hx with h|h
    · exact ⟨_,.inl rfl,h⟩
    · exact ⟨_,.inr rfl,h⟩
  obtain ⟨z,hz⟩ := hb
  rcases le_total (α*3) (β*2) with ht|ht
  · have hn : (q^α)^3 ∣ (q^β)^2 := by rw [← pow_mul,← pow_mul];exact pow_dvd_pow q ht
    have h1 := second_bound ha hab hw hB hi hl hh hd hz hk (pow_pos pq.pos β) hn
      (pow_dvd_pow_of_dvd hdw 3)
    exact h1.elim Or.inl (fun h => .inr (.inr (.inr h)))
  · have hn : (q^β)^2 ∣ (q^α)^3 := by rw [← pow_mul,← pow_mul];exact pow_dvd_pow q ht
    have h1 := second_bound ha hab hw hB hi hl hh hd hz hk (pow_pos pq.pos β)
      (dvd_refl _) (hn.trans (pow_dvd_pow_of_dvd hdw 3))
    rcases h1 with h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))

end TailCC

end RedBOneOutsideHighValuationAux
