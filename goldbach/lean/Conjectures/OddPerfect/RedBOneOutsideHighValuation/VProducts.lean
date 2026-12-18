import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Pair

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace PairBudget

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
private lemma v_base_coeff {u : Exp} (hu : ∀ r, 0 < val u r)
    (h2 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩)
    (h5 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,1,0,0⟩)
    (h8 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (h10 : cmp u ⟨0,2,0,0,0,1,0,0⟩ ⟨0,0,1,1,0,0,1,0⟩)
    (tight : cmp u ⟨0,1,0,0,0,1,0,0⟩ ⟨0,0,1,1,0,0,0,1⟩ ∨
      cmp u ⟨0,3,0,0,0,1,0,0⟩ ⟨0,0,2,2,1,0,0,3⟩)
    (disc2 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,12⟩ ∨
      cmp u ⟨1,0,0,0,0,0,4,0⟩ ⟨0,0,2,2,2,0,0,12⟩ ∨
      cmp u ⟨1,4,0,0,0,0,0,0⟩ ⟨0,0,0,0,8,4,0,12⟩ ∨
      cmp u ⟨1,4,0,0,0,0,4,0⟩ ⟨0,0,2,2,8,4,0,12⟩)
    (vshort : cmp u ⟨2,0,0,0,0,0,1,0⟩ ⟨0,0,0,0,2,2,0,4⟩ ∨
      cmp u ⟨2,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,2,0,4⟩ ∨
      cmp u ⟨0,0,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,1,0,4⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,1,1,0,4⟩)
    (gap_s : cmp u ⟨2,0,0,1,0,0,0,0⟩ ⟨0,0,2,0,0,0,0,5⟩ ∨
      cmp u ⟨0,2,0,1,0,0,0,0⟩ ⟨2,0,2,0,0,0,0,8⟩)
    (gap_x : cmp u ⟨1,0,0,1,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,4⟩ ∨
      cmp u ⟨0,1,0,1,0,0,0,0⟩ ⟨2,0,1,0,0,0,0,2⟩)
    (gap3 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,0,6⟩ ∨
      cmp u ⟨0,1,0,0,0,0,0,0⟩ ⟨3,0,0,0,0,0,0,6⟩ ∨
      cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨0,0,2,0,0,0,0,6⟩ ∨
      cmp u ⟨0,1,0,3,0,0,0,0⟩ ⟨3,0,2,0,0,0,0,6⟩)
    (discNorm : cmp u ⟨4,0,0,0,0,0,2,0⟩ ⟨0,0,1,1,0,4,0,13⟩ ∨
      cmp u ⟨4,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,0,4,0,13⟩ ∨
      cmp u ⟨2,4,0,0,0,0,2,0⟩ ⟨0,0,1,1,8,6,0,13⟩ ∨
      cmp u ⟨2,4,0,1,0,0,0,0⟩ ⟨0,0,0,0,8,6,0,13⟩)
    (odd : cmp u ⟨0,0,0,0,0,0,2,0⟩ ⟨0,0,1,1,0,0,0,0⟩ ∨
      cmp u ⟨0,1,0,0,0,0,0,0⟩ ⟨0,0,0,0,2,1,0,6⟩)
    (r0a : cmp u ⟨0,0,0,0,0,0,2,0⟩ ⟨0,0,1,1,0,0,0,0⟩ ∨
      cmp u ⟨0,0,0,0,0,0,1,0⟩ ⟨0,0,1,0,0,0,0,0⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨1,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,3,0,0,0,1,0,0⟩ ⟨1,0,1,1,1,0,1,5⟩ ∨
      cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,7⟩ ∨
      cmp u ⟨1,2,0,0,0,0,0,0⟩ ⟨0,0,0,0,4,2,0,7⟩ ∨
      cmp u ⟨2,0,0,0,0,0,1,0⟩ ⟨0,0,1,1,1,0,0,6⟩ ∨
      cmp u ⟨2,2,0,0,0,0,1,0⟩ ⟨0,0,1,1,4,2,0,6⟩)
    : cmp u ⟨0,8,0,0,0,0,0,0⟩ ⟨2,0,7,0,5,0,0,52⟩ := by
  rcases tight with tight|tight
  · rcases gap_x with gap_x|gap_x
    · rcases odd with odd|odd
      · rcases vshort with vshort|vshort|vshort|vshort
        · exact finish 1 ⟨0,0,0,0,1,0,0,41⟩ hu
            (mul (mul (raise 2 h2) (raise 3 h8)) (mul (raise 4 h10) (mul odd (raise 2 vshort)))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,1,0,0,41⟩ hu
            (mul (mul h2 (raise 3 h8)) (mul (raise 4 h10) (mul (raise 2 odd) (raise 2 vshort)))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,1,0,0,35⟩ hu
            (mul (mul (raise 3 h2) h8) (mul (raise 4 h10) (raise 4 vshort))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,3,1,0,65⟩ hu
            (mul (mul (raise 3 h8) (raise 8 h10)) (mul (raise 2 gap_x) (mul (raise 4 odd) (raise 7 vshort)))) (by decide) rfl
      · rcases gap3 with gap3|gap3|gap3|gap3
        · exact finish 2 ⟨0,0,0,0,0,0,0,25⟩ hu
            (mul (mul (raise 6 h5) (mul (raise 8 h8) (raise 11 tight))) (mul (raise 3 gap_x) (mul (raise 5 odd) (raise 3 gap3)))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,0,1,0,15⟩ hu
            (mul (mul h5 (raise 7 tight)) (mul (raise 7 gap_x) (mul (raise 5 odd) (raise 4 gap3)))) (by decide) rfl
        · rcases discNorm with discNorm|discNorm|discNorm|discNorm
          · exact finish 2 ⟨2,0,0,0,0,0,0,38⟩ hu
              (mul (mul (raise 4 h8) (mul (raise 2 h10) (raise 7 tight))) (mul (raise 5 odd) (mul (raise 2 gap3) discNorm))) (by decide) rfl
          · exact finish 8 ⟨0,0,0,0,0,4,0,130⟩ hu
              (mul (mul (raise 21 h8) (raise 44 tight)) (mul (raise 20 odd) (mul (raise 6 gap3) (raise 5 discNorm)))) (by decide) rfl
          · exact finish 16 ⟨15,0,0,0,0,8,0,525⟩ hu
              (mul (mul (raise 27 h8) (raise 20 h10)) (mul (raise 48 tight) (mul (raise 17 gap3) (raise 10 discNorm)))) (by decide) rfl
          · exact finish 8 ⟨0,0,0,0,0,4,0,250⟩ hu
              (mul (mul (raise 10 h5) (raise 21 h8)) (mul (raise 44 tight) (mul (raise 6 gap3) (raise 5 discNorm)))) (by decide) rfl
        · rcases discNorm with discNorm|discNorm|discNorm|discNorm
          · exact finish 28 ⟨0,0,0,0,18,0,0,616⟩ hu
              (mul (mul (raise 22 h10) (mul (raise 83 tight) (raise 8 gap_x))) (mul (raise 61 odd) (mul (raise 36 gap3) (raise 11 discNorm)))) (by decide) rfl
          · exact finish 11 ⟨0,0,2,0,1,0,0,214⟩ hu
              (mul (mul (raise 47 tight) (raise 27 odd)) (mul (raise 14 gap3) (raise 5 discNorm))) (by decide) rfl
          · exact finish 81 ⟨0,0,19,0,37,0,0,2718⟩ hu
              (mul (mul (raise 92 h10) (raise 184 tight)) (mul (raise 34 gap_x) (mul (raise 96 gap3) (raise 46 discNorm)))) (by decide) rfl
          · exact finish 56 ⟨0,0,6,0,0,33,0,1772⟩ hu
              (mul (mul (raise 243 tight) (raise 13 gap_x)) (mul (raise 65 gap3) (raise 35 discNorm))) (by decide) rfl
    · rcases gap_s with gap_s|gap_s
      · rcases odd with odd|odd
        · rcases disc2 with disc2|disc2|disc2|disc2
          · exact finish 13 ⟨0,0,0,0,5,0,0,223⟩ hu
              (mul (mul (raise 30 h5) (mul (raise 30 h10) (raise 44 gap_x))) (mul gap_s (mul (raise 15 odd) (raise 30 disc2)))) (by decide) rfl
          · rcases vshort with vshort|vshort|vshort|vshort
            · exact finish 29 ⟨0,0,0,0,55,5,0,1019⟩ hu
                (mul (mul (raise 75 h10) (raise 82 gap_x)) (mul (raise 13 gap_s) (mul (raise 10 disc2) (raise 35 vshort)))) (by decide) rfl
            · exact finish 6 ⟨0,0,0,0,8,2,0,199⟩ hu
                (mul (mul (raise 16 h10) (raise 16 gap_x)) (mul gap_s (mul (raise 4 disc2) (raise 7 vshort)))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,2,0,0,31⟩ hu
                (mul (mul (raise 3 h10) (raise 2 gap_x)) (mul gap_s (raise 3 vshort))) (by decide) rfl
            · exact finish 38 ⟨0,0,0,0,25,15,0,1013⟩ hu
                (mul (mul (raise 120 h10) (raise 64 gap_x)) (mul (raise 11 gap_s) (mul (raise 30 disc2) (raise 105 vshort)))) (by decide) rfl
          · exact finish 61 ⟨0,0,15,0,65,0,0,2296⟩ hu
              (mul (mul (raise 120 h10) (raise 128 gap_x)) (mul (raise 52 gap_s) (mul (raise 60 odd) (raise 30 disc2)))) (by decide) rfl
          · exact finish 61 ⟨0,0,15,0,65,0,0,2296⟩ hu
              (mul (mul (raise 120 h10) (raise 128 gap_x)) (mul (raise 52 gap_s) (raise 30 disc2))) (by decide) rfl
        · rcases discNorm with discNorm|discNorm|discNorm|discNorm
          · rcases disc2 with disc2|disc2|disc2|disc2
            · rcases r0a with r0a|r0a|r0a|r0a|r0a|r0a|r0a|r0a
              · exact finish 1 ⟨0,0,0,0,1,0,0,31⟩ hu
                  (mul (mul (raise 2 h10) (raise 2 gap_x)) (mul gap_s (mul (raise 2 odd) r0a))) (by decide) rfl
              · exact finish 7 ⟨0,0,0,0,5,0,0,232⟩ hu
                  (mul (mul (raise 15 h10) (raise 11 gap_x)) (mul (raise 4 gap_s) (mul (raise 15 odd) (raise 15 r0a)))) (by decide) rfl
              · exact finish 2 ⟨0,0,0,0,0,0,0,32⟩ hu
                  (mul (mul (raise 2 h10) (mul (raise 3 tight) (raise 4 gap_x))) (mul (mul (raise 2 gap_s) (raise 5 odd)) (mul discNorm (raise 4 r0a)))) (by decide) rfl
              · exact finish 23 ⟨0,0,0,0,25,0,0,278⟩ hu
                  (mul (mul (raise 30 tight) (mul (raise 64 gap_x) (raise 11 gap_s))) (mul (raise 15 discNorm) (mul (raise 30 disc2) (raise 30 r0a)))) (by decide) rfl
              · exact finish 22 ⟨0,0,0,0,0,0,0,432⟩ hu
                  (mul (mul (raise 10 h10) (mul (raise 55 tight) (raise 56 gap_x))) (mul (mul (raise 14 gap_s) (raise 45 odd)) (mul (raise 5 discNorm) (raise 20 r0a)))) (by decide) rfl
              · exact finish 152 ⟨0,0,65,0,0,0,0,4792⟩ hu
                  (mul (mul (raise 30 h10) (mul (raise 410 tight) (raise 366 gap_x))) (mul (raise 89 gap_s) (mul (raise 15 discNorm) (raise 190 r0a)))) (by decide) rfl
              · exact finish 3 ⟨0,0,0,0,0,0,0,73⟩ hu
                  (mul (mul (raise 5 h10) (raise 9 gap_x)) (mul gap_s (mul (raise 5 odd) (raise 5 r0a)))) (by decide) rfl
              · exact finish 14 ⟨0,0,0,0,10,0,0,509⟩ hu
                  (mul (mul (raise 15 h10) (raise 15 tight)) (mul (raise 37 gap_x) (mul (raise 8 gap_s) (raise 15 r0a)))) (by decide) rfl
            · exact finish 131 ⟨0,0,0,0,115,0,0,3506⟩ hu
                (mul (mul (raise 270 h10) (mul (raise 298 gap_x) (raise 107 gap_s))) (mul (raise 210 odd) (mul (raise 15 discNorm) (raise 60 disc2)))) (by decide) rfl
            · exact finish 304 ⟨0,0,25,0,0,0,0,9674⟩ hu
                (mul (mul (raise 70 h10) (mul (raise 830 tight) (raise 702 gap_x))) (mul (raise 233 gap_s) (mul (raise 35 discNorm) (raise 190 disc2)))) (by decide) rfl
            · exact finish 61 ⟨0,0,15,0,65,0,0,2296⟩ hu
                (mul (mul (raise 120 h10) (raise 128 gap_x)) (mul (raise 52 gap_s) (raise 30 disc2))) (by decide) rfl
          · rcases disc2 with disc2|disc2|disc2|disc2
            · exact finish 8 ⟨0,0,0,0,0,0,0,88⟩ hu
                (mul (mul (raise 30 tight) (mul (raise 24 gap_x) gap_s)) (mul (raise 10 odd) (mul (raise 5 discNorm) (raise 10 disc2)))) (by decide) rfl
            · exact finish 18 ⟨0,0,0,0,30,0,0,488⟩ hu
                (mul (mul (raise 40 h10) (mul (raise 44 gap_x) (raise 11 gap_s))) (mul (raise 20 odd) (mul (raise 5 discNorm) (raise 10 disc2)))) (by decide) rfl
            · exact finish 208 ⟨0,0,30,0,0,0,0,6468⟩ hu
                (mul (mul (raise 660 tight) (raise 484 gap_x)) (mul (raise 141 gap_s) (mul (raise 35 discNorm) (raise 130 disc2)))) (by decide) rfl
            · exact finish 61 ⟨0,0,15,0,65,0,0,2296⟩ hu
                (mul (mul (raise 120 h10) (raise 128 gap_x)) (mul (raise 52 gap_s) (raise 30 disc2))) (by decide) rfl
          · rcases disc2 with disc2|disc2|disc2|disc2
            · rcases r0a with r0a|r0a|r0a|r0a|r0a|r0a|r0a|r0a
              · exact finish 43 ⟨0,0,0,0,35,0,0,1318⟩ hu
                  (mul (mul (raise 90 h10) (mul (raise 104 gap_x) (raise 31 gap_s))) (mul (raise 15 discNorm) (mul (raise 30 disc2) (raise 30 r0a)))) (by decide) rfl
              · exact finish 24 ⟨0,0,0,0,0,0,0,674⟩ hu
                  (mul (mul (raise 35 h10) (mul (raise 25 tight) (raise 57 gap_x))) (mul (mul (raise 13 gap_s) (raise 10 discNorm)) (mul (raise 20 disc2) (raise 15 r0a)))) (by decide) rfl
              · exact finish 5 ⟨0,0,0,0,1,0,0,158⟩ hu
                  (mul (mul (raise 6 h10) (mul (raise 6 tight) (raise 10 gap_x))) (mul (raise 5 gap_s) (mul (raise 3 discNorm) (raise 6 r0a)))) (by decide) rfl
              · exact finish 7 ⟨0,0,0,0,5,0,0,220⟩ hu
                  (mul (mul (raise 12 tight) (raise 14 gap_x)) (mul (raise 7 gap_s) (mul (raise 3 discNorm) (raise 6 r0a)))) (by decide) rfl
              · exact finish 11 ⟨0,0,0,0,5,0,0,326⟩ hu
                  (mul (mul (raise 10 h10) (mul (raise 20 tight) (raise 28 gap_x))) (mul (raise 7 gap_s) (mul (raise 5 discNorm) (raise 10 r0a)))) (by decide) rfl
              · exact finish 53 ⟨0,0,0,0,25,0,0,1778⟩ hu
                  (mul (mul (raise 30 h10) (mul (raise 120 tight) (raise 124 gap_x))) (mul (raise 41 gap_s) (mul (raise 15 discNorm) (raise 30 r0a)))) (by decide) rfl
              · exact finish 3 ⟨0,0,0,0,0,0,0,77⟩ hu
                  (mul (mul (raise 5 h10) (mul tight (raise 9 gap_x))) (mul (mul gap_s discNorm) (mul (raise 2 disc2) (raise 3 r0a)))) (by decide) rfl
              · exact finish 14 ⟨0,0,0,0,10,0,0,509⟩ hu
                  (mul (mul (raise 15 h10) (raise 15 tight)) (mul (raise 37 gap_x) (mul (raise 8 gap_s) (raise 15 r0a)))) (by decide) rfl
            · exact finish 73 ⟨0,0,0,0,65,0,0,2248⟩ hu
                (mul (mul (raise 150 h10) (mul (raise 164 gap_x) (raise 61 gap_s))) (mul (raise 60 odd) (mul (raise 15 discNorm) (raise 30 disc2)))) (by decide) rfl
            · exact finish 73 ⟨0,0,0,0,5,0,0,2428⟩ hu
                (mul (mul (raise 30 h10) (mul (raise 180 tight) (raise 164 gap_x))) (mul (raise 61 gap_s) (mul (raise 15 discNorm) (raise 30 disc2)))) (by decide) rfl
            · exact finish 61 ⟨0,0,15,0,65,0,0,2296⟩ hu
                (mul (mul (raise 120 h10) (raise 128 gap_x)) (mul (raise 52 gap_s) (raise 30 disc2))) (by decide) rfl
          · exact finish 26 ⟨0,0,0,0,10,0,0,866⟩ hu
              (mul (mul (raise 90 tight) (raise 58 gap_x)) (mul (raise 17 gap_s) (raise 15 discNorm))) (by decide) rfl
      · rcases odd with odd|odd
        · rcases disc2 with disc2|disc2|disc2|disc2
          · exact finish 1 ⟨0,0,0,0,1,0,0,16⟩ hu
              (mul (mul (raise 2 h5) (mul (raise 2 h10) (raise 2 gap_x))) (mul gap_s (mul odd (raise 2 disc2)))) (by decide) rfl
          · rcases vshort with vshort|vshort|vshort|vshort
            · exact finish 25 ⟨0,0,3,0,65,0,0,716⟩ hu
                (mul (mul (raise 8 h2) (raise 48 h10)) (mul (raise 52 gap_s) (mul (raise 6 disc2) (raise 24 vshort)))) (by decide) rfl
            · exact finish 8 ⟨0,0,0,0,18,2,0,216⟩ hu
                (mul (mul (raise 16 h10) (raise 2 gap_x)) (mul (raise 15 gap_s) (mul (raise 4 disc2) (raise 7 vshort)))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,2,0,0,32⟩ hu
                (mul (mul (raise 2 h2) (raise 3 h10)) (mul gap_s (raise 3 vshort))) (by decide) rfl
            · exact finish 5 ⟨0,0,0,0,10,0,0,124⟩ hu
                (mul (mul h2 (mul (raise 3 h5) (raise 12 h10))) (mul (raise 8 gap_s) (mul (raise 3 disc2) (raise 9 vshort)))) (by decide) rfl
          · exact finish 16 ⟨0,0,5,0,0,0,0,510⟩ hu
              (mul (mul (raise 22 h2) (mul (raise 6 h10) (raise 34 tight))) (mul (raise 21 gap_s) (mul (raise 3 odd) (raise 10 disc2)))) (by decide) rfl
          · exact finish 13 ⟨0,0,3,0,17,0,0,476⟩ hu
              (mul (mul (raise 20 h2) (raise 24 h10)) (mul (raise 16 gap_s) (raise 6 disc2))) (by decide) rfl
        · rcases disc2 with disc2|disc2|disc2|disc2
          · exact finish 10 ⟨0,0,1,0,0,0,0,79⟩ hu
              (mul (mul (raise 12 h5) (raise 23 tight)) (mul (raise 23 gap_s) (mul (raise 11 odd) (raise 14 disc2)))) (by decide) rfl
          · exact finish 13 ⟨0,0,3,0,5,0,0,332⟩ hu
              (mul (mul (raise 20 h2) (raise 24 h10)) (mul (raise 16 gap_s) (mul (raise 24 odd) (raise 6 disc2)))) (by decide) rfl
          · exact finish 32 ⟨0,0,7,0,0,0,0,978⟩ hu
              (mul (mul (raise 41 h2) (raise 6 h5)) (mul (raise 86 tight) (mul (raise 45 gap_s) (raise 20 disc2)))) (by decide) rfl
          · exact finish 13 ⟨0,0,3,0,17,0,0,476⟩ hu
              (mul (mul (raise 20 h2) (raise 24 h10)) (mul (raise 16 gap_s) (raise 6 disc2))) (by decide) rfl
  · rcases gap_x with gap_x|gap_x
    · rcases vshort with vshort|vshort|vshort|vshort
      · exact finish 1 ⟨0,0,0,0,1,1,0,31⟩ hu
          (mul (mul (raise 3 h8) h10) (mul (raise 2 tight) (mul (raise 2 gap_x) vshort))) (by decide) rfl
      · exact finish 6 ⟨0,0,0,0,0,2,0,205⟩ hu
          (mul (mul (raise 6 h2) (raise 15 h8)) (mul (raise 16 tight) (mul (raise 4 gap_x) (raise 7 vshort)))) (by decide) rfl
      · exact finish 5 ⟨0,0,0,0,8,6,0,139⟩ hu
          (mul (mul (raise 11 h8) (raise 11 h10)) (mul (raise 6 tight) (mul (raise 12 gap_x) (raise 11 vshort)))) (by decide) rfl
      · exact finish 3 ⟨0,0,0,0,0,1,0,92⟩ hu
          (mul (mul (raise 3 h2) (raise 4 h8)) (mul (raise 8 tight) (mul (raise 2 gap_x) (raise 7 vshort)))) (by decide) rfl
    · rcases gap_s with gap_s|gap_s
      · rcases vshort with vshort|vshort|vshort|vshort
        · exact finish 14 ⟨0,0,0,0,25,0,0,509⟩ hu
            (mul (mul (raise 15 h10) (raise 15 tight)) (mul (raise 37 gap_x) (mul (raise 8 gap_s) (raise 15 vshort)))) (by decide) rfl
        · exact finish 16 ⟨0,0,0,0,20,0,0,571⟩ hu
            (mul (mul (raise 30 tight) (raise 38 gap_x)) (mul (raise 7 gap_s) (raise 15 vshort))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,2,0,0,31⟩ hu
            (mul (mul (raise 3 h10) (raise 2 gap_x)) (mul gap_s (raise 3 vshort))) (by decide) rfl
        · exact finish 7 ⟨0,0,0,0,5,0,0,217⟩ hu
            (mul (mul (raise 15 tight) (raise 11 gap_x)) (mul (raise 4 gap_s) (raise 15 vshort))) (by decide) rfl
      · rcases vshort with vshort|vshort|vshort|vshort
        · exact finish 7 ⟨0,0,0,0,17,0,0,218⟩ hu
            (mul (mul (raise 5 h2) (raise 6 h10)) (mul (raise 6 tight) (mul (raise 13 gap_s) (raise 6 vshort)))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,8,0,0,122⟩ hu
            (mul (mul (raise 2 h2) (raise 6 tight)) (mul (raise 7 gap_s) (raise 3 vshort))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,2,0,0,32⟩ hu
            (mul (mul (raise 2 h2) (raise 3 h10)) (mul gap_s (raise 3 vshort))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,1,0,0,30⟩ hu
            (mul (mul h2 (raise 2 tight)) (mul gap_s (raise 2 vshort))) (by decide) rfl

set_option maxHeartbeats 2500000 in
lemma v_base {a b W x m V H : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < W) (hx : 0 < x)
    (hm : 0 < m) (hv : 0 < V) (hh : 0 < H)
    (h2 : x ≤ W)
    (h5 : a ≤ V)
    (h8 : x ≤ a^2*2)
    (h10 : b^2*V ≤ W*x*H)
    (tight : b*V ≤ W*x*2 ∨ b^3*V ≤ W^2*x^2*m*2^3)
    (disc2 : a ≤ m^2*2^12 ∨ a*H^4 ≤ W^2*x^2*m^2*2^12 ∨ a*b^4 ≤ m^8*V^4*2^12 ∨ a*b^4*H^4 ≤ W^2*x^2*m^8*V^4*2^12)
    (vshort : a^2*H ≤ m^2*V^2*2^4 ∨ a^2*x ≤ m^2*V^2*2^4 ∨ H ≤ m*V*2^4 ∨ x ≤ m*V*2^4)
    (gap_s : a^2*x ≤ W^2*2^5 ∨ b^2*x ≤ a^2*W^2*2^8)
    (gap_x : a*x ≤ W*2^4 ∨ b*x ≤ a^2*W*2^2)
    (gap3 : a ≤ 2^6 ∨ b ≤ a^3*2^6 ∨ a*x^3 ≤ W^2*2^6 ∨ b*x^3 ≤ a^3*W^2*2^6)
    (discNorm : a^4*H^2 ≤ W*x*V^4*2^13 ∨ a^4*x ≤ V^4*2^13 ∨ a^2*b^4*H^2 ≤ W*x*m^8*V^6*2^13 ∨ a^2*b^4*x ≤ m^8*V^6*2^13)
    (odd : H^2 ≤ W*x ∨ b ≤ m^2*V*2^6)
    (r0a : H^2 ≤ W*x ∨ H ≤ W ∨ V ≤ a*2^2 ∨ b^3*V ≤ a*W*x*m*H*2^5 ∨ a ≤ m*2^7 ∨ a*b^2 ≤ m^4*V^2*2^7 ∨ a^2*H ≤ W*x*m*2^6 ∨ a^2*b^2*H ≤ W*x*m^4*V^2*2^6)
    : b^8 ≤ a^2*W^7*m^5*2^52 := by
  have hu : ∀ r, 0 < val ⟨a,b,W,x,m,V,H,2⟩ r := by
    intro r
    simp only [val]
    positivity
  have h := v_base_coeff hu
  simp only [cmp,val,pow_zero,pow_one,mul_one,one_mul] at h
  exact h h2 h5 h8 h10 tight disc2 vshort gap_s gap_x gap3 discNorm odd r0a

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
private lemma v_high_coeff {u : Exp} (hu : ∀ r, 0 < val u r)
    (h3 : cmp u ⟨1,0,0,0,0,0,0,1⟩ ⟨0,0,1,0,0,0,0,0⟩)
    (h6 : cmp u ⟨1,0,0,0,0,0,0,1⟩ ⟨0,0,0,0,0,1,0,0⟩)
    (h7 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,0⟩)
    (h9 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (h11 : cmp u ⟨0,2,0,0,0,1,0,0⟩ ⟨0,0,1,1,0,0,1,0⟩)
    (h12 : cmp u ⟨0,0,1,1,0,0,1,0⟩ ⟨0,2,0,0,0,1,0,1⟩)
    (h13 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,2,0,0,0,0,0⟩)
    (h14 : cmp u ⟨0,2,0,0,0,0,0,0⟩ ⟨2,0,1,0,0,0,0,8⟩)
    (odd : cmp u ⟨0,1,0,0,0,0,0,0⟩ ⟨0,0,0,0,2,1,0,6⟩)
    (vshort : cmp u ⟨2,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,2,0,4⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,1,1,0,4⟩)
    (tight : cmp u ⟨0,1,0,0,0,1,0,0⟩ ⟨0,0,1,1,0,0,0,1⟩ ∨
      cmp u ⟨0,3,0,0,0,1,0,0⟩ ⟨0,0,2,2,1,0,0,3⟩)
    (disc2 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,12⟩ ∨
      cmp u ⟨1,4,0,0,0,0,0,0⟩ ⟨0,0,0,0,8,4,0,12⟩)
    (z2signed : cmp u ⟨4,0,0,1,0,0,0,0⟩ ⟨0,0,2,0,0,0,2,4⟩ ∨
      cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨4,0,0,0,0,0,0,5⟩)
    (z2r : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨3,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,1,0,1,0,0,0,0⟩ ⟨0,0,1,0,0,0,1,5⟩)
    (r0all : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨1,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,1,0,0,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,6⟩ ∨
      cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,7⟩ ∨
      cmp u ⟨1,2,0,0,0,0,0,0⟩ ⟨0,0,0,0,4,2,0,7⟩ ∨
      cmp u ⟨2,0,0,0,0,0,1,0⟩ ⟨0,0,1,1,1,0,0,6⟩ ∨
      cmp u ⟨2,2,0,0,0,0,1,0⟩ ⟨0,0,1,1,4,2,0,6⟩)
    (Ures : cmp u ⟨0,4,0,0,0,0,0,0⟩ ⟨2,0,2,1,0,0,0,18⟩ ∨
      cmp u ⟨4,0,0,0,0,0,0,0⟩ ⟨0,0,2,1,0,0,0,5⟩)
    (quot2 : cmp u ⟨3,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,3,3,0,8⟩ ∨
      cmp u ⟨1,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,0,2,0,8⟩)
    : cmp u ⟨0,8,0,0,0,0,0,0⟩ ⟨2,0,7,0,5,0,0,52⟩ := by
  rcases tight with tight|tight
  · rcases vshort with vshort|vshort
    · exact finish 2 ⟨0,0,0,0,0,0,0,35⟩ hu
        (mul (mul (raise 2 h7) (mul (raise 3 h9) (raise 2 h12))) (mul (raise 4 h14) (mul (raise 12 tight) (raise 5 vshort)))) (by decide) rfl
    · rcases z2signed with z2signed|z2signed
      · rcases Ures with Ures|Ures
        · exact finish 1 ⟨0,0,0,0,0,0,0,7⟩ hu
            (mul (mul h7 h12) (mul (raise 6 tight) (mul (raise 5 vshort) Ures))) (by decide) rfl
        · rcases z2r with z2r|z2r
          · rcases r0all with r0all|r0all|r0all|r0all|r0all|r0all
            · rcases disc2 with disc2|disc2
              · rcases quot2 with quot2|quot2
                · exact finish 10 ⟨0,0,0,0,0,0,0,0⟩ hu
                    (mul (mul (raise 30 h14) (mul (raise 20 tight) (raise 10 Ures))) (mul (mul (raise 7 z2r) (raise 28 r0all)) (mul disc2 (raise 16 quot2)))) (by decide) rfl
                · exact finish 26 ⟨0,0,0,0,0,0,0,0⟩ hu
                    (mul (mul (raise 54 h14) (mul (raise 100 tight) (raise 76 vshort))) (mul (mul (raise 14 Ures) (raise 13 z2r)) (mul (raise 27 disc2) (raise 12 quot2)))) (by decide) rfl
              · exact finish 2 ⟨0,0,0,0,0,0,0,2⟩ hu
                  (mul (mul (raise 6 h14) (mul (raise 2 vshort) (raise 4 Ures))) (mul z2r (mul (raise 6 r0all) disc2))) (by decide) rfl
            · exact finish 13 ⟨0,0,0,0,15,0,0,0⟩ hu
                (mul (mul (raise 27 h14) (mul (raise 8 tight) (raise 8 vshort))) (mul (raise 28 Ures) (mul (raise 14 z2r) (raise 42 r0all)))) (by decide) rfl
            · exact finish 9 ⟨0,0,0,0,18,0,0,0⟩ hu
                (mul (mul (raise 19 h3) (raise 2 h13)) (mul (raise 36 h14) (mul (raise 2 Ures) (raise 27 r0all)))) (by decide) rfl
            · exact finish 4 ⟨0,0,0,0,0,0,0,76⟩ hu
                (mul (mul h13 (mul (raise 6 h14) (raise 10 tight))) (mul (raise 5 Ures) (mul (raise 7 z2r) (raise 5 r0all)))) (by decide) rfl
            · exact finish 19 ⟨0,0,0,0,17,0,0,140⟩ hu
                (mul (mul (raise 18 h11) (mul (raise 49 h14) (raise 18 odd))) (mul (raise 12 z2signed) (mul (raise 24 z2r) (raise 42 r0all)))) (by decide) rfl
            · exact finish 8 ⟨0,0,0,0,0,0,0,191⟩ hu
                (mul (mul (raise 4 h11) (mul (raise 10 h14) (raise 16 tight))) (mul (mul (raise 3 z2signed) (raise 5 Ures)) (mul (raise 16 z2r) (raise 10 r0all)))) (by decide) rfl
          · rcases disc2 with disc2|disc2
            · exact finish 3 ⟨0,0,0,0,0,0,0,0⟩ hu
                (mul (mul (mul h6 (raise 2 h12)) (mul (raise 7 h14) (raise 12 tight))) (mul (mul (raise 9 vshort) Ures) (mul (raise 2 z2r) (raise 3 disc2)))) (by decide) rfl
            · exact finish 32 ⟨0,0,0,0,0,0,0,413⟩ hu
                (mul (mul (raise 76 h12) (mul (raise 7 h13) (raise 48 h14))) (mul (mul (raise 156 tight) (raise 3 Ures)) (mul (raise 76 z2r) (raise 20 disc2)))) (by decide) rfl
      · rcases disc2 with disc2|disc2
        · exact finish 3 ⟨0,0,0,0,0,0,0,0⟩ hu
            (mul (mul (raise 4 h3) (mul (raise 9 h6) (raise 7 h14))) (mul (mul (raise 10 tight) vshort) (mul (raise 3 z2signed) (raise 7 disc2)))) (by decide) rfl
        · rcases Ures with Ures|Ures
          · exact finish 4 ⟨0,0,0,0,0,0,0,51⟩ hu
              (mul (mul (raise 2 h3) (raise 20 tight)) (mul (raise 20 vshort) (mul z2signed (raise 3 Ures)))) (by decide) rfl
          · exact finish 22 ⟨0,0,0,0,14,0,0,332⟩ hu
              (mul (mul (raise 40 h14) (raise 48 tight)) (mul (raise 27 z2signed) (mul (raise 12 disc2) (raise 33 Ures)))) (by decide) rfl
  · rcases z2signed with z2signed|z2signed
    · rcases z2r with z2r|z2r
      · rcases vshort with vshort|vshort
        · exact finish 4 ⟨0,0,0,0,0,0,0,141⟩ hu
            (mul (mul (raise 5 h3) (mul h13 h14)) (mul (raise 10 tight) (mul (raise 7 z2r) (raise 5 vshort)))) (by decide) rfl
        · rcases Ures with Ures|Ures
          · exact finish 10 ⟨0,0,0,0,0,0,0,228⟩ hu
              (mul (mul (raise 14 h12) (mul (raise 32 tight) (raise 7 z2signed))) (mul (raise 14 z2r) (mul (raise 18 vshort) (raise 3 Ures)))) (by decide) rfl
          · rcases r0all with r0all|r0all|r0all|r0all|r0all|r0all
            · exact finish 1 ⟨0,0,0,0,0,0,0,17⟩ hu
                (mul (mul h14 (mul (raise 2 tight) z2r)) (mul (raise 3 vshort) (mul Ures r0all))) (by decide) rfl
            · exact finish 3 ⟨0,0,0,0,0,0,0,68⟩ hu
                (mul (mul h14 (mul (raise 7 tight) (raise 5 z2r))) (mul (raise 7 vshort) (mul (raise 3 Ures) r0all))) (by decide) rfl
            · exact finish 9 ⟨0,0,0,0,0,0,0,213⟩ hu
                (mul (mul (raise 3 h14) (mul (raise 22 tight) (raise 15 z2r))) (mul (raise 22 vshort) (mul (raise 8 Ures) r0all))) (by decide) rfl
            · exact finish 12 ⟨0,0,0,0,0,0,0,303⟩ hu
                (mul (mul (raise 3 h13) (mul (raise 8 h14) (raise 20 tight))) (mul (raise 26 z2r) (mul (raise 15 Ures) (raise 10 r0all)))) (by decide) rfl
            · exact finish 11 ⟨0,0,0,0,7,0,0,190⟩ hu
                (mul (mul (raise 17 h14) (mul (raise 18 tight) (raise 6 z2signed))) (mul (raise 12 z2r) (mul (raise 18 vshort) (raise 12 r0all)))) (by decide) rfl
            · exact finish 24 ⟨0,0,0,0,0,0,0,661⟩ hu
                (mul (mul h13 (mul (raise 16 h14) (raise 40 tight))) (mul (mul (raise 10 z2signed) (raise 52 z2r)) (mul (raise 15 Ures) (raise 20 r0all)))) (by decide) rfl
      · exact finish 1 ⟨0,0,0,0,2,0,0,17⟩ hu
          (mul (mul (raise 3 h12) h14) (mul (raise 3 tight) (raise 3 z2r))) (by decide) rfl
    · exact finish 2 ⟨0,0,0,0,0,0,0,61⟩ hu
        (mul (mul h3 (mul (raise 3 h6) (raise 7 h7))) (mul (raise 7 h12) (mul (raise 10 tight) (raise 2 z2signed)))) (by decide) rfl

set_option maxHeartbeats 2500000 in
lemma v_high {a b W x m V H : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < W) (hx : 0 < x)
    (hm : 0 < m) (hv : 0 < V) (hh : 0 < H)
    (h3 : a*2 ≤ W)
    (h6 : a*2 ≤ V)
    (h7 : x ≤ H)
    (h9 : x ≤ a^2*2)
    (h11 : b^2*V ≤ W*x*H)
    (h12 : W*x*H ≤ b^2*V*2)
    (h13 : x ≤ W^2)
    (h14 : b^2 ≤ a^2*W*2^8)
    (odd : b ≤ m^2*V*2^6)
    (vshort : a^2*x ≤ m^2*V^2*2^4 ∨ x ≤ m*V*2^4)
    (tight : b*V ≤ W*x*2 ∨ b^3*V ≤ W^2*x^2*m*2^3)
    (disc2 : a ≤ m^2*2^12 ∨ a*b^4 ≤ m^8*V^4*2^12)
    (z2signed : a^4*x ≤ W^2*H^2*2^4 ∨ x^3 ≤ a^4*2^5)
    (z2r : x^2 ≤ a^3*2^2 ∨ b*x ≤ W*H*2^5)
    (r0all : V ≤ a*2^2 ∨ b ≤ a*m*2^6 ∨ a ≤ m*2^7 ∨ a*b^2 ≤ m^4*V^2*2^7 ∨ a^2*H ≤ W*x*m*2^6 ∨ a^2*b^2*H ≤ W*x*m^4*V^2*2^6)
    (Ures : b^4 ≤ a^2*W^2*x*2^18 ∨ a^4 ≤ W^2*x*2^5)
    (quot2 : a^3*x ≤ m^3*V^3*2^8 ∨ a*x ≤ V^2*2^8)
    : b^8 ≤ a^2*W^7*m^5*2^52 := by
  have hu : ∀ r, 0 < val ⟨a,b,W,x,m,V,H,2⟩ r := by
    intro r
    simp only [val]
    positivity
  have h := v_high_coeff hu
  simp only [cmp,val,pow_zero,pow_one,mul_one,one_mul] at h
  exact h h3 h6 h7 h9 h11 h12 h13 h14 odd vshort tight disc2 z2signed z2r r0all Ures quot2

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
private lemma v_mid_coeff {u : Exp} (hu : ∀ r, 0 < val u r)
    (h3 : cmp u ⟨1,0,0,0,0,0,0,1⟩ ⟨0,0,1,0,0,0,0,0⟩)
    (h6 : cmp u ⟨1,0,0,0,0,0,0,1⟩ ⟨0,0,0,0,0,1,0,0⟩)
    (h11 : cmp u ⟨0,2,0,0,0,1,0,0⟩ ⟨0,0,1,1,0,0,1,0⟩)
    (h13 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,2,0,0,0,0,0⟩)
    (h14 : cmp u ⟨0,2,0,0,0,0,0,0⟩ ⟨2,0,1,0,0,0,0,8⟩)
    (h15 : cmp u ⟨0,0,0,0,0,0,1,2⟩ ⟨0,0,0,1,0,0,0,0⟩)
    (h16 : cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨0,0,0,0,0,0,2,0⟩)
    (disc2 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,12⟩ ∨
      cmp u ⟨1,4,0,0,0,0,0,0⟩ ⟨0,0,0,0,8,4,0,12⟩)
    (z2signed : cmp u ⟨4,0,0,0,0,0,0,0⟩ ⟨0,0,2,1,0,0,0,6⟩ ∨
      cmp u ⟨0,0,0,1,0,0,2,0⟩ ⟨4,0,0,0,0,0,0,6⟩)
    (z2r : cmp u ⟨0,1,0,0,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,4⟩ ∨
      cmp u ⟨0,0,0,1,0,0,1,0⟩ ⟨3,0,0,0,0,0,0,4⟩)
    (r0all : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨1,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,1,0,0,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,6⟩ ∨
      cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,7⟩ ∨
      cmp u ⟨1,2,0,0,0,0,0,0⟩ ⟨0,0,0,0,4,2,0,7⟩ ∨
      cmp u ⟨2,0,0,0,0,0,1,0⟩ ⟨0,0,1,1,1,0,0,6⟩ ∨
      cmp u ⟨2,2,0,0,0,0,1,0⟩ ⟨0,0,1,1,4,2,0,6⟩)
    (r0sign : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨1,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,1,0,0,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,6⟩ ∨
      cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,7⟩ ∨
      cmp u ⟨1,2,0,0,0,0,0,0⟩ ⟨0,0,0,0,4,2,0,7⟩ ∨
      cmp u ⟨0,0,0,0,0,1,1,0⟩ ⟨0,0,1,1,0,0,0,0⟩)
    (joint : cmp u ⟨0,2,0,0,0,0,0,0⟩ ⟨0,0,1,1,0,0,0,9⟩ ∨
      cmp u ⟨3,0,0,0,0,0,0,0⟩ ⟨0,0,1,1,0,0,0,4⟩ ∨
      cmp u ⟨0,0,0,0,0,0,1,0⟩ ⟨1,0,0,0,0,0,0,4⟩)
    (joint2 : cmp u ⟨0,4,0,1,0,0,0,0⟩ ⟨0,0,4,0,0,0,1,18⟩ ∨
      cmp u ⟨0,0,0,5,0,0,3,0⟩ ⟨12,0,0,0,0,0,0,18⟩ ∨
      cmp u ⟨2,8,0,0,0,0,0,0⟩ ⟨0,0,6,1,0,0,3,42⟩ ∨
      cmp u ⟨0,8,0,1,0,0,0,0⟩ ⟨6,0,4,0,0,0,1,42⟩ ∨
      cmp u ⟨14,0,0,0,0,0,0,0⟩ ⟨0,0,6,1,0,0,3,24⟩ ∨
      cmp u ⟨0,0,0,5,0,0,3,0⟩ ⟨10,0,0,0,0,0,0,24⟩)
    (tail : cmp u ⟨96,0,91,0,100,0,0,725⟩ ⟨0,160,0,0,0,0,0,0⟩)
    : cmp u ⟨0,8,0,0,0,0,0,0⟩ ⟨2,0,7,0,5,0,0,52⟩ := by
  rcases disc2 with disc2|disc2
  · rcases z2r with z2r|z2r
    · exact finish 1 ⟨0,0,0,0,5,0,0,20⟩ hu
        (mul h14 (raise 6 z2r)) (by decide) rfl
    · rcases joint with joint|joint|joint
      · exact finish 10 ⟨0,0,0,0,0,0,0,0⟩ hu
          (mul (mul (mul (raise 35 h3) (raise 24 h6)) (mul (raise 24 h11) h14)) (mul (mul (raise 5 h16) (raise 25 disc2)) (mul (raise 34 z2r) (raise 15 joint)))) (by decide) rfl
      · exact finish 10 ⟨0,0,0,0,0,0,0,0⟩ hu
          (mul (mul (mul (raise 20 h3) (raise 36 h6)) (mul (raise 36 h11) (raise 4 h14))) (mul (mul (raise 5 h16) (raise 25 disc2)) (mul (raise 46 z2r) (raise 15 joint)))) (by decide) rfl
      · exact finish 20 ⟨0,0,0,0,0,0,0,0⟩ hu
          (mul (mul (mul (raise 56 h6) (raise 56 h11)) (mul (raise 35 h13) (raise 24 h14))) (mul (mul (raise 10 h16) (raise 50 disc2)) (mul (raise 11 z2r) (raise 65 joint)))) (by decide) rfl
  · rcases z2signed with z2signed|z2signed
    · rcases z2r with z2r|z2r
      · exact finish 1 ⟨0,0,0,0,5,0,0,20⟩ hu
          (mul h14 (raise 6 z2r)) (by decide) rfl
      · rcases joint with joint|joint|joint
        · rcases r0all with r0all|r0all|r0all|r0all|r0all|r0all
          · exact finish 128 ⟨0,0,0,0,0,0,0,0⟩ hu
              (mul (mul (mul (raise 134 h11) (raise 65 h13)) (mul (raise 144 h16) (raise 80 disc2))) (mul (mul (raise 279 z2signed) (raise 422 z2r)) (mul (raise 218 joint) (raise 186 r0all)))) (by decide) rfl
          · exact finish 44 ⟨0,0,0,0,0,0,0,0⟩ hu
              (mul (mul (mul (raise 48 h11) (raise 33 h13)) (mul (raise 34 h16) (raise 12 disc2))) (mul (mul (raise 93 z2signed) (raise 116 z2r)) (mul (raise 42 joint) (raise 124 r0all)))) (by decide) rfl
          · exact finish 16 ⟨0,0,0,0,27,0,0,0⟩ hu
              (mul (mul (raise 4 h11) (mul (raise 25 h13) (raise 33 h14))) (mul (mul disc2 (raise 4 z2r)) (mul (raise 25 joint) (raise 45 r0all)))) (by decide) rfl
          · exact finish 16 ⟨0,0,0,0,0,0,0,258⟩ hu
              (mul (mul (raise 40 h11) (mul (raise 9 h13) (raise 8 h16))) (mul (mul (raise 29 z2signed) (raise 56 z2r)) (mul (raise 4 joint) (raise 20 r0all)))) (by decide) rfl
          · exact finish 19 ⟨0,0,0,0,0,0,0,96⟩ hu
              (mul (mul (raise 44 h11) (mul (raise 24 h16) (raise 11 disc2))) (mul (mul (raise 48 z2signed) (raise 85 z2r)) (mul (raise 10 joint) (raise 7 r0all)))) (by decide) rfl
          · rcases joint2 with joint2|joint2|joint2|joint2|joint2|joint2
            · exact finish 2 ⟨0,0,0,0,10,0,0,40⟩ hu
                (mul (raise 2 h14) (mul (raise 3 h15) (raise 3 joint2))) (by decide) rfl
            · exact finish 160 ⟨0,0,0,0,0,0,0,1918⟩ hu
                (mul (mul (raise 400 h11) (mul (raise 3 h13) (raise 28 h16))) (mul (mul (raise 100 disc2) (raise 351 z2signed)) (mul (raise 40 joint) (raise 152 joint2)))) (by decide) rfl
            · rcases r0sign with r0sign|r0sign|r0sign|r0sign|r0sign
              · exact finish 138 ⟨0,0,0,0,386,0,0,0⟩ hu
                  (mul (mul (raise 20 h13) (mul (raise 19 h15) (raise 68 z2signed))) (mul (mul (raise 262 z2r) (raise 76 r0all)) (mul (raise 119 joint2) (raise 152 r0sign)))) (by decide) rfl
              · exact finish 95 ⟨0,0,0,0,237,0,0,0⟩ hu
                  (mul (mul (raise 72 h3) (mul (raise 34 h11) (raise 88 z2signed))) (mul (mul (raise 200 z2r) (raise 17 r0all)) (mul (raise 61 joint2) (raise 170 r0sign)))) (by decide) rfl
              · exact finish 310 ⟨0,0,0,0,1030,0,0,0⟩ hu
                  (mul (mul (raise 184 h11) (mul (raise 37 h15) (raise 224 z2signed))) (mul (mul (raise 778 z2r) (raise 92 r0all)) (mul (raise 241 joint2) (raise 152 r0sign)))) (by decide) rfl
              · exact finish 17 ⟨0,0,0,0,37,0,0,98⟩ hu
                  (mul (mul (raise 24 h11) (mul (raise 3 h16) (raise 25 z2signed))) (mul (raise 54 z2r) (mul (raise 8 joint2) (raise 12 r0sign)))) (by decide) rfl
              · exact finish 11 ⟨0,0,0,0,7,0,0,2⟩ hu
                  (mul (mul (raise 21 h16) (mul (raise 7 z2signed) (raise 30 z2r))) (mul (raise 12 r0all) (mul (raise 8 joint2) (raise 24 r0sign)))) (by decide) rfl
            · rcases r0sign with r0sign|r0sign|r0sign|r0sign|r0sign
              · exact finish 128 ⟨0,0,0,0,496,0,0,0⟩ hu
                  (mul (mul (raise 22 h13) (mul (raise 9 h15) (raise 170 z2signed))) (mul (mul (raise 74 z2r) (raise 36 r0all)) (mul (raise 119 joint2) (raise 72 r0sign)))) (by decide) rfl
              · exact finish 75 ⟨0,0,0,0,277,0,0,0⟩ hu
                  (mul (mul (raise 44 h3) (mul (raise 14 h11) (raise 108 z2signed))) (mul (mul (raise 68 z2r) (raise 7 r0all)) (mul (raise 61 joint2) (raise 70 r0sign)))) (by decide) rfl
              · exact finish 140 ⟨0,0,0,0,574,0,0,0⟩ hu
                  (mul (mul (raise 48 h11) (mul (raise 7 h13) (raise 203 z2signed))) (mul (mul (raise 146 z2r) (raise 24 r0all)) (mul (raise 122 joint2) (raise 30 r0sign)))) (by decide) rfl
              · exact finish 11 ⟨0,0,0,0,39,0,0,22⟩ hu
                  (mul (mul (raise 8 h11) (mul h16 (raise 19 z2signed))) (mul (raise 18 z2r) (mul (raise 8 joint2) (raise 4 r0sign)))) (by decide) rfl
              · exact finish 53 ⟨0,0,0,0,153,0,0,0⟩ hu
                  (mul (mul (raise 10 h3) (mul (raise 49 h16) (raise 71 z2signed))) (mul (mul (raise 60 z2r) (raise 28 r0all)) (mul (raise 46 joint2) (raise 56 r0sign)))) (by decide) rfl
            · exact finish 26 ⟨0,0,0,0,22,0,0,310⟩ hu
                (mul (mul (raise 54 h11) (mul (raise 23 h14) (raise 6 disc2))) (mul (raise 84 z2r) (mul (raise 15 r0all) (raise 15 joint2)))) (by decide) rfl
            · exact finish 96 ⟨0,0,132,0,0,0,0,1314⟩ hu
                (mul (mul (raise 240 h11) (mul h13 (raise 60 disc2))) (mul (raise 137 z2signed) (mul (raise 24 joint) (raise 80 joint2)))) (by decide) rfl
        · exact finish 8 ⟨0,0,0,0,0,0,0,48⟩ hu
            (mul (mul (raise 20 h11) (mul (raise 2 h14) (raise 9 h16))) (mul (mul (raise 5 disc2) (raise 16 z2signed)) (mul (raise 38 z2r) (raise 11 joint)))) (by decide) rfl
        · exact finish 32 ⟨0,0,0,0,0,0,0,626⟩ hu
            (mul (mul (raise 80 h11) (mul (raise 65 h13) (raise 8 h14))) (mul (mul (raise 36 h16) (raise 20 disc2)) (mul (raise 21 z2signed) (raise 152 joint)))) (by decide) rfl
    · rcases joint with joint|joint|joint
      · rcases r0all with r0all|r0all|r0all|r0all|r0all|r0all
        · exact finish 8 ⟨0,0,0,0,0,0,0,171⟩ hu
            (mul (mul (raise 43 h3) (mul (raise 8 h11) (raise 9 h16))) (mul (mul (raise 5 disc2) (raise 13 z2signed)) (mul (raise 14 joint) (raise 12 r0all)))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,0,0,81⟩ hu
            (mul (mul (raise 23 h3) (mul (raise 4 h11) (raise 3 h16))) (mul (mul disc2 (raise 5 z2signed)) (mul (raise 4 joint) (raise 12 r0all)))) (by decide) rfl
        · exact finish 10 ⟨0,0,0,0,0,0,0,159⟩ hu
            (mul (mul (raise 16 h11) (mul (raise 19 h13) (raise 5 h14))) (mul (mul (raise 4 disc2) (raise 8 z2signed)) (mul (raise 11 joint) (raise 18 r0all)))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,0,0,137⟩ hu
            (mul (mul (raise 15 h3) (mul (raise 10 h11) (raise 2 h13))) (mul (mul (raise 2 h16) (raise 7 z2signed)) (mul joint (raise 5 r0all)))) (by decide) rfl
        · exact finish 54 ⟨0,0,0,0,0,0,0,522⟩ hu
            (mul (mul (raise 80 h11) (mul (raise 97 h13) (raise 102 h16))) (mul (mul (raise 20 disc2) (raise 87 z2signed)) (mul (raise 96 joint) (raise 110 r0all)))) (by decide) rfl
        · exact finish 92 ⟨0,0,0,0,0,0,0,3339⟩ hu
            (mul (mul (raise 476 h3) (mul (raise 280 h11) (raise 189 h16))) (mul (mul tail (raise 259 z2signed)) (mul (raise 28 joint) (raise 140 r0all)))) (by decide) rfl
      · exact finish 24 ⟨0,0,0,0,0,0,0,442⟩ hu
          (mul (mul (raise 60 h11) (mul (raise 35 h13) (raise 6 h14))) (mul (mul (raise 27 h16) (raise 15 disc2)) (mul (raise 57 z2signed) (raise 59 joint)))) (by decide) rfl
      · exact finish 8 ⟨0,0,0,0,0,0,0,253⟩ hu
          (mul (mul (raise 43 h3) (mul (raise 20 h11) (raise 2 h14))) (mul (mul (raise 9 h16) (raise 5 disc2)) (mul (raise 11 z2signed) (raise 16 joint)))) (by decide) rfl

set_option maxHeartbeats 2500000 in
lemma v_mid {a b W x m V H : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < W) (hx : 0 < x)
    (hm : 0 < m) (hv : 0 < V) (hh : 0 < H)
    (h3 : a*2 ≤ W)
    (h6 : a*2 ≤ V)
    (h11 : b^2*V ≤ W*x*H)
    (h13 : x ≤ W^2)
    (h14 : b^2 ≤ a^2*W*2^8)
    (h15 : H*2^2 ≤ x)
    (h16 : W*x ≤ H^2)
    (disc2 : a ≤ m^2*2^12 ∨ a*b^4 ≤ m^8*V^4*2^12)
    (z2signed : a^4 ≤ W^2*x*2^6 ∨ x*H^2 ≤ a^4*2^6)
    (z2r : b ≤ W*2^4 ∨ x*H ≤ a^3*2^4)
    (r0all : V ≤ a*2^2 ∨ b ≤ a*m*2^6 ∨ a ≤ m*2^7 ∨ a*b^2 ≤ m^4*V^2*2^7 ∨ a^2*H ≤ W*x*m*2^6 ∨ a^2*b^2*H ≤ W*x*m^4*V^2*2^6)
    (r0sign : V ≤ a*2^2 ∨ b ≤ a*m*2^6 ∨ a ≤ m*2^7 ∨ a*b^2 ≤ m^4*V^2*2^7 ∨ V*H ≤ W*x)
    (joint : b^2 ≤ W*x*2^9 ∨ a^3 ≤ W*x*2^4 ∨ H ≤ a*2^4)
    (joint2 : b^4*x ≤ W^4*H*2^18 ∨ x^5*H^3 ≤ a^12*2^18 ∨ a^2*b^8 ≤ W^6*x*H^3*2^42 ∨ b^8*x ≤ a^6*W^4*H*2^42 ∨ a^14 ≤ W^6*x*H^3*2^24 ∨ x^5*H^3 ≤ a^10*2^24)
    (tail : a^96*W^91*m^100*2^725 ≤ b^160)
    : b^8 ≤ a^2*W^7*m^5*2^52 := by
  have hu : ∀ r, 0 < val ⟨a,b,W,x,m,V,H,2⟩ r := by
    intro r
    simp only [val]
    positivity
  have h := v_mid_coeff hu
  simp only [cmp,val,pow_zero,pow_one,mul_one,one_mul] at h
  exact h h3 h6 h11 h13 h14 h15 h16 disc2 z2signed z2r r0all r0sign joint joint2 tail

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
private lemma v_low_coeff {u : Exp} (hu : ∀ r, 0 < val u r)
    (h3 : cmp u ⟨1,0,0,0,0,0,0,1⟩ ⟨0,0,1,0,0,0,0,0⟩)
    (h6 : cmp u ⟨1,0,0,0,0,0,0,1⟩ ⟨0,0,0,0,0,1,0,0⟩)
    (h7 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,0⟩)
    (h8 : cmp u ⟨0,0,0,0,0,0,2,2⟩ ⟨0,0,1,1,0,0,0,0⟩)
    (h11 : cmp u ⟨0,2,0,0,0,1,0,0⟩ ⟨0,0,1,1,0,0,1,0⟩)
    (h13 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,2,0,0,0,0,0⟩)
    (h14 : cmp u ⟨0,2,0,0,0,0,0,0⟩ ⟨2,0,1,0,0,0,0,8⟩)
    (h16 : cmp u ⟨96,0,91,0,100,0,0,725⟩ ⟨0,160,0,0,0,0,0,0⟩)
    (disc2 : cmp u ⟨1,0,0,0,0,0,4,0⟩ ⟨0,0,2,2,2,0,0,12⟩ ∨
      cmp u ⟨1,4,0,0,0,0,4,0⟩ ⟨0,0,2,2,8,4,0,12⟩)
    (vgeneral : cmp u ⟨4,0,0,0,0,0,1,0⟩ ⟨0,0,0,0,4,4,0,6⟩)
    (z2 : cmp u ⟨1,0,0,1,0,0,0,0⟩ ⟨0,0,1,0,0,0,1,0⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨3,0,0,0,0,0,0,2⟩)
    (quot1 : cmp u ⟨3,0,0,0,0,0,1,0⟩ ⟨0,0,0,0,5,3,0,10⟩ ∨
      cmp u ⟨0,0,0,0,0,0,1,0⟩ ⟨1,0,0,0,2,0,0,10⟩)
    (joint : cmp u ⟨0,2,0,0,0,0,0,0⟩ ⟨0,0,1,1,0,0,0,9⟩ ∨
      cmp u ⟨3,0,0,0,0,0,0,0⟩ ⟨0,0,1,1,0,0,0,3⟩)
    (joint2 : cmp u ⟨0,0,1,0,0,0,2,0⟩ ⟨0,0,0,2,0,0,0,0⟩ ∨
      cmp u ⟨2,8,0,0,0,0,0,0⟩ ⟨0,0,6,1,0,0,3,42⟩ ∨
      cmp u ⟨14,0,0,0,0,0,0,0⟩ ⟨0,0,6,1,0,0,3,15⟩ ∨
      cmp u ⟨0,8,0,1,0,0,0,0⟩ ⟨6,0,4,0,0,0,1,42⟩ ∨
      cmp u ⟨6,0,0,1,0,0,0,0⟩ ⟨0,0,4,0,0,0,1,15⟩ ∨
      cmp u ⟨0,4,0,1,0,0,0,0⟩ ⟨0,0,4,0,0,0,1,18⟩ ∨
      cmp u ⟨0,0,0,5,0,0,3,0⟩ ⟨12,0,0,0,0,0,0,18⟩)
    (joint2j : cmp u ⟨0,0,1,0,0,0,2,0⟩ ⟨0,0,0,2,0,0,0,0⟩ ∨
      cmp u ⟨2,8,0,0,0,0,0,0⟩ ⟨0,0,6,1,0,0,3,42⟩ ∨
      cmp u ⟨14,0,0,0,0,0,0,0⟩ ⟨0,0,6,1,0,0,3,15⟩ ∨
      cmp u ⟨0,8,0,1,0,0,0,0⟩ ⟨6,0,4,0,0,0,1,42⟩ ∨
      cmp u ⟨6,0,0,1,0,0,0,0⟩ ⟨0,0,4,0,0,0,1,15⟩ ∨
      cmp u ⟨4,0,0,1,0,0,0,0⟩ ⟨0,0,4,0,0,0,1,8⟩)
    (r0sign2 : cmp u ⟨0,0,0,0,0,1,2,0⟩ ⟨1,0,1,1,0,0,0,2⟩ ∨
      cmp u ⟨0,1,0,0,0,0,2,0⟩ ⟨1,0,1,1,1,0,0,6⟩ ∨
      cmp u ⟨1,0,0,0,0,0,2,0⟩ ⟨0,0,1,1,1,0,0,7⟩ ∨
      cmp u ⟨1,2,0,0,0,0,2,0⟩ ⟨0,0,1,1,4,2,0,7⟩ ∨
      cmp u ⟨0,0,0,0,1,1,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (joint4 : cmp u ⟨0,0,1,1,0,0,1,0⟩ ⟨4,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,0,2,0,0,0,2,0⟩ ⟨0,0,0,3,0,0,0,0⟩ ∨
      cmp u ⟨0,6,0,2,0,0,0,0⟩ ⟨4,0,4,0,0,0,2,31⟩ ∨
      cmp u ⟨0,6,0,0,0,0,1,0⟩ ⟨4,0,2,2,0,0,0,31⟩ ∨
      cmp u ⟨5,0,0,2,0,0,0,0⟩ ⟨0,0,4,0,0,0,2,11⟩ ∨
      cmp u ⟨5,0,0,0,0,0,1,0⟩ ⟨0,0,2,2,0,0,0,11⟩ ∨
      cmp u ⟨1,6,0,1,0,0,0,0⟩ ⟨0,0,5,0,0,0,3,31⟩ ∨
      cmp u ⟨1,6,0,0,0,0,0,0⟩ ⟨0,0,3,3,0,0,0,31⟩ ∨
      cmp u ⟨10,0,0,1,0,0,0,0⟩ ⟨0,0,5,0,0,0,3,11⟩ ∨
      cmp u ⟨10,0,0,0,0,0,0,0⟩ ⟨0,0,3,3,0,0,0,11⟩ ∨
      cmp u ⟨1,3,0,2,0,0,0,0⟩ ⟨0,0,4,0,0,0,2,15⟩ ∨
      cmp u ⟨1,3,0,0,0,0,1,0⟩ ⟨0,0,2,2,0,0,0,15⟩ ∨
      cmp u ⟨0,0,0,5,0,0,1,0⟩ ⟨8,0,1,0,0,0,0,15⟩ ∨
      cmp u ⟨0,0,1,1,0,0,4,0⟩ ⟨8,0,0,0,0,0,0,15⟩ ∨
      cmp u ⟨2,5,0,1,0,0,0,0⟩ ⟨0,0,5,0,0,0,3,24⟩ ∨
      cmp u ⟨2,5,0,0,0,0,0,0⟩ ⟨0,0,3,3,0,0,0,24⟩ ∨
      cmp u ⟨8,1,0,1,0,0,0,0⟩ ⟨0,0,5,0,0,0,3,11⟩ ∨
      cmp u ⟨8,1,0,0,0,0,0,0⟩ ⟨0,0,3,3,0,0,0,11⟩ ∨
      cmp u ⟨0,4,0,2,0,0,0,0⟩ ⟨1,0,4,0,0,0,2,24⟩ ∨
      cmp u ⟨0,4,0,0,0,0,1,0⟩ ⟨1,0,2,2,0,0,0,24⟩ ∨
      cmp u ⟨5,0,0,2,0,0,0,0⟩ ⟨0,0,4,0,0,0,2,11⟩ ∨
      cmp u ⟨5,0,0,0,0,0,1,0⟩ ⟨0,0,2,2,0,0,0,11⟩)
    (z2r : cmp u ⟨0,1,0,0,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,7⟩ ∨
      cmp u ⟨0,0,0,1,0,0,1,0⟩ ⟨3,0,0,0,0,0,0,1⟩)
    (quot2 : cmp u ⟨3,0,0,0,0,0,1,0⟩ ⟨0,0,0,0,3,3,0,8⟩ ∨
      cmp u ⟨1,0,0,0,0,0,1,0⟩ ⟨0,0,0,0,0,2,0,5⟩)
    : cmp u ⟨0,8,0,0,0,0,0,0⟩ ⟨2,0,7,0,5,0,0,52⟩ := by
  rcases disc2 with disc2|disc2
  · rcases z2 with z2|z2
    · rcases quot1 with quot1|quot1
      · rcases z2r with z2r|z2r
        · exact finish 1 ⟨0,0,0,0,5,0,0,2⟩ hu
            (mul h14 (raise 6 z2r)) (by decide) rfl
        · rcases joint with joint|joint
          · rcases joint2 with joint2|joint2|joint2|joint2|joint2|joint2|joint2
            · exact finish 17 ⟨0,0,0,0,0,0,0,423⟩ hu
                (mul (mul (raise 45 h11) (mul (raise 5 disc2) (raise 48 z2))) (mul (mul (raise 15 quot1) (raise 44 z2r)) (mul (raise 23 joint) (raise 7 joint2)))) (by decide) rfl
            · exact finish 95 ⟨0,0,0,0,213,0,0,0⟩ hu
                (mul (mul (raise 174 h7) (mul (raise 48 h11) (raise 91 disc2))) (mul (mul (raise 111 z2) (raise 16 quot1)) (mul (raise 202 z2r) (raise 83 joint2)))) (by decide) rfl
            · exact finish 16 ⟨0,0,0,0,0,0,0,152⟩ hu
                (mul (mul (raise 40 h7) (mul (raise 42 h11) (raise 5 disc2))) (mul (mul (raise 14 quot1) (raise 87 z2r)) (mul (raise 22 joint) (raise 13 joint2)))) (by decide) rfl
            · exact finish 51 ⟨0,0,14,0,145,0,0,450⟩ hu
                (mul (mul (raise 40 h11) (raise 10 vgeneral)) (mul (raise 35 disc2) (mul (raise 69 z2) (raise 41 joint2)))) (by decide) rfl
            · exact finish 4 ⟨0,0,0,0,5,0,0,65⟩ hu
                (mul (mul (raise 9 h11) (mul (raise 4 h14) (raise 3 quot1))) (mul (raise 9 z2r) (mul (raise 3 joint) (raise 3 joint2)))) (by decide) rfl
            · exact finish 20 ⟨0,0,0,3,88,0,0,271⟩ hu
                (mul (mul (raise 23 h14) (raise 6 disc2)) (mul (raise 9 joint) (raise 24 joint2))) (by decide) rfl
            · exact finish 15 ⟨0,0,0,0,0,0,0,145⟩ hu
                (mul (mul (raise 10 h7) (mul (raise 33 h11) (raise 10 disc2))) (mul (mul (raise 35 z2) (raise 11 quot1)) (mul (raise 27 joint) (raise 9 joint2)))) (by decide) rfl
          · rcases joint2 with joint2|joint2|joint2|joint2|joint2|joint2|joint2
            · exact finish 34 ⟨0,0,0,0,0,0,0,915⟩ hu
                (mul (mul (raise 90 h11) (mul (raise 46 h14) (raise 10 disc2))) (mul (mul (raise 119 z2) (raise 30 quot1)) (mul (raise 65 z2r) (raise 37 joint2)))) (by decide) rfl
            · exact finish 95 ⟨0,0,0,0,213,0,0,0⟩ hu
                (mul (mul (raise 174 h7) (mul (raise 48 h11) (raise 91 disc2))) (mul (mul (raise 111 z2) (raise 16 quot1)) (mul (raise 202 z2r) (raise 83 joint2)))) (by decide) rfl
            · rcases quot2 with quot2|quot2
              · exact finish 12 ⟨0,0,0,0,10,0,0,322⟩ hu
                  (mul (mul (raise 8 h7) (mul (raise 48 h11) disc2)) (mul (raise 57 z2r) (mul (raise 7 joint2) (raise 16 quot2)))) (by decide) rfl
              · rcases joint4 with joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4
                · exact finish 83 ⟨0,0,0,0,169,0,0,433⟩ hu
                    (mul (mul (raise 126 h11) (mul (raise 206 h14) (raise 18 disc2))) (mul (raise 42 quot1) (mul (raise 75 joint2) (raise 237 joint4)))) (by decide) rfl
                · exact finish 8 ⟨0,0,0,0,0,0,0,263⟩ hu
                    (mul (mul (raise 32 h11) (mul (raise 5 vgeneral) (raise 24 z2))) (mul (mul (raise 4 quot1) (raise 38 z2r)) (mul (raise 3 joint2) (raise 9 joint4)))) (by decide) rfl
                · exact finish 207 ⟨0,0,0,0,554,0,0,1312⟩ hu
                    (mul (mul (raise 141 h11) (mul (raise 21 vgeneral) (raise 151 disc2))) (mul (raise 19 quot1) (mul (raise 15 joint2) (raise 229 joint4)))) (by decide) rfl
                · exact finish 18 ⟨0,0,0,0,80,0,0,0⟩ hu
                    (mul (mul (raise 12 h7) (mul (raise 5 disc2) (raise 38 z2))) (mul (raise 27 z2r) (mul (raise 7 joint2) (raise 24 joint4)))) (by decide) rfl
                · exact finish 58 ⟨0,0,0,0,0,0,0,0⟩ hu
                    (mul (mul (mul (raise 386 h7) (raise 232 h11)) (mul (raise 17 vgeneral) (raise 106 disc2))) (mul (mul (raise 2 quot1) (raise 270 z2r)) (mul (raise 79 quot2) (raise 87 joint4)))) (by decide) rfl
                · exact finish 8 ⟨0,0,0,0,0,0,0,173⟩ hu
                    (mul (mul (raise 15 h7) (mul (raise 32 h11) (raise 5 vgeneral))) (mul (mul (raise 15 z2) (raise 4 quot1)) (mul (raise 41 z2r) (raise 12 joint4)))) (by decide) rfl
                · exact finish 10 ⟨0,0,0,0,38,0,0,62⟩ hu
                    (mul (mul (raise 13 h14) (raise 6 disc2)) (mul (raise 3 z2r) (raise 9 joint4))) (by decide) rfl
                · exact finish 3 ⟨0,0,0,0,15,0,0,27⟩ hu
                    (mul (mul (raise 2 h13) (raise 5 z2)) (mul (raise 5 z2r) (raise 4 joint4))) (by decide) rfl
                · exact finish 17 ⟨0,0,0,0,0,0,0,527⟩ hu
                    (mul (mul (raise 65 h11) (mul (raise 3 h14) (raise 11 vgeneral))) (mul (mul (raise 3 disc2) (raise 7 quot1)) (mul (raise 62 z2r) (raise 9 joint4)))) (by decide) rfl
                · exact finish 11 ⟨0,0,0,0,0,0,0,338⟩ hu
                    (mul (mul (raise 41 h11) (mul (raise 3 h14) (raise 5 vgeneral))) (mul (mul (raise 15 z2) (raise 7 quot1)) (mul (raise 44 z2r) (raise 6 joint4)))) (by decide) rfl
                · exact finish 65 ⟨0,0,0,0,85,0,0,1222⟩ hu
                    (mul (mul (raise 108 h11) (mul (raise 71 h14) (raise 30 disc2))) (mul (raise 36 quot1) (mul (raise 60 z2r) (raise 54 joint4)))) (by decide) rfl
                · exact finish 4 ⟨0,0,0,0,20,0,0,59⟩ hu
                    (mul (mul (raise 7 h14) (raise 9 z2)) (mul (raise 3 z2r) (raise 6 joint4))) (by decide) rfl
                · exact finish 4 ⟨0,0,0,0,0,0,0,42⟩ hu
                    (mul (mul (raise 7 h7) (mul (raise 16 h11) (raise 3 vgeneral))) (mul (mul (raise 4 disc2) joint2) (mul (raise 2 quot2) (raise 5 joint4)))) (by decide) rfl
                · exact finish 57 ⟨0,0,0,0,0,0,0,630⟩ hu
                    (mul (mul (raise 195 h11) (mul (raise 33 h14) (raise 15 vgeneral))) (mul (mul (raise 133 z2) (raise 45 quot1)) (mul (raise 20 joint2) (raise 82 joint4)))) (by decide) rfl
                · exact finish 65 ⟨0,0,0,0,85,0,0,1114⟩ hu
                    (mul (mul (raise 108 h11) (mul (raise 17 h14) (raise 30 disc2))) (mul (raise 36 quot1) (mul (raise 114 z2r) (raise 54 joint4)))) (by decide) rfl
                · exact finish 4 ⟨0,0,0,0,20,0,0,47⟩ hu
                    (mul (mul h14 (raise 9 z2)) (mul (raise 9 z2r) (raise 6 joint4))) (by decide) rfl
                · exact finish 7 ⟨0,0,0,0,0,0,0,134⟩ hu
                    (mul (mul (raise 16 h7) (mul (raise 25 h11) (raise 5 disc2))) (mul (mul (raise 5 quot1) (raise 29 z2r)) (mul (raise 5 quot2) (raise 6 joint4)))) (by decide) rfl
                · exact finish 14 ⟨0,0,0,0,0,0,0,401⟩ hu
                    (mul (mul (raise 9 h7) (mul (raise 50 h11) (raise 5 vgeneral))) (mul (mul (raise 21 z2) (raise 10 quot1)) (mul (raise 65 z2r) (raise 12 joint4)))) (by decide) rfl
                · exact finish 28 ⟨0,0,0,0,20,0,0,386⟩ hu
                    (mul (mul (raise 54 h11) (mul (raise 4 h14) (raise 15 disc2))) (mul (raise 18 quot1) (mul (raise 30 z2r) (raise 27 joint4)))) (by decide) rfl
                · exact finish 1 ⟨0,0,0,0,5,0,0,3⟩ hu
                    (mul (raise 3 z2) (mul z2r (raise 2 joint4))) (by decide) rfl
                · exact finish 58 ⟨0,0,0,0,0,0,0,0⟩ hu
                    (mul (mul (mul (raise 386 h7) (raise 232 h11)) (mul (raise 17 vgeneral) (raise 106 disc2))) (mul (mul (raise 2 quot1) (raise 270 z2r)) (mul (raise 79 quot2) (raise 87 joint4)))) (by decide) rfl
                · exact finish 8 ⟨0,0,0,0,0,0,0,173⟩ hu
                    (mul (mul (raise 15 h7) (mul (raise 32 h11) (raise 5 vgeneral))) (mul (mul (raise 15 z2) (raise 4 quot1)) (mul (raise 41 z2r) (raise 12 joint4)))) (by decide) rfl
            · exact finish 11 ⟨0,0,4,0,45,0,0,20⟩ hu
                (mul (mul (raise 5 disc2) (raise 9 z2)) (mul (raise 10 joint) (raise 11 joint2))) (by decide) rfl
            · exact finish 38 ⟨0,0,0,0,4,0,0,736⟩ hu
                (mul (mul (raise 108 h11) (mul (raise 44 h14) (raise 3 disc2))) (mul (raise 36 quot1) (mul (raise 87 z2r) (raise 27 joint2)))) (by decide) rfl
            · exact finish 34 ⟨0,0,0,3,134,0,0,536⟩ hu
                (mul (mul (raise 12 h11) (raise 46 h14)) (mul (raise 3 vgeneral) (mul (raise 12 disc2) (raise 39 joint2)))) (by decide) rfl
            · exact finish 8 ⟨0,0,0,0,0,0,0,37⟩ hu
                (mul (mul (raise 10 h7) (mul (raise 32 h11) (raise 5 vgeneral))) (mul (mul (raise 3 z2) (raise 4 quot1)) (mul (raise 31 joint) (raise 12 joint2)))) (by decide) rfl
      · rcases z2r with z2r|z2r
        · exact finish 1 ⟨0,0,0,0,5,0,0,2⟩ hu
            (mul h14 (raise 6 z2r)) (by decide) rfl
        · rcases joint with joint|joint
          · exact finish 84 ⟨0,0,0,0,24,0,0,0⟩ hu
              (mul (mul (raise 60 h11) (mul (raise 15 vgeneral) (raise 5 disc2))) (mul (mul (raise 242 z2) (raise 163 quot1)) (mul (raise 104 z2r) (raise 276 joint)))) (by decide) rfl
          · rcases joint2 with joint2|joint2|joint2|joint2|joint2|joint2|joint2
            · exact finish 52 ⟨0,0,0,0,0,0,0,420⟩ hu
                (mul (mul (raise 60 h11) (mul (raise 148 h14) (raise 15 vgeneral))) (mul (mul (raise 5 disc2) (raise 222 z2)) (mul (raise 95 quot1) (raise 76 joint2)))) (by decide) rfl
            · exact finish 75 ⟨0,0,0,0,189,0,0,0⟩ hu
                (mul (mul (raise 24 h11) (mul (raise 6 vgeneral) (raise 25 disc2))) (mul (mul (raise 37 z2) (raise 56 quot1)) (mul (raise 106 z2r) (raise 69 joint2)))) (by decide) rfl
            · rcases quot2 with quot2|quot2
              · exact finish 17 ⟨0,0,0,0,0,0,0,400⟩ hu
                  (mul (mul (raise 63 h11) (mul (raise 5 h14) (raise 9 z2))) (mul (mul (raise 11 quot1) (raise 61 z2r)) (mul (raise 7 joint2) (raise 21 quot2)))) (by decide) rfl
              · rcases joint4 with joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4|joint4
                · exact finish 33 ⟨0,0,0,0,93,0,0,257⟩ hu
                    (mul (mul (raise 56 h11) (mul (raise 76 h14) (raise 14 vgeneral))) (mul (raise 8 disc2) (mul (raise 31 joint2) (raise 103 joint4)))) (by decide) rfl
                · exact finish 6 ⟨0,0,0,0,0,0,0,189⟩ hu
                    (mul (mul (raise 24 h11) (mul (raise 6 vgeneral) (raise 20 z2))) (mul (mul (raise 3 quot1) (raise 27 z2r)) (mul (raise 2 joint2) (raise 7 joint4)))) (by decide) rfl
                · exact finish 178 ⟨0,0,0,0,474,0,0,1070⟩ hu
                    (mul (mul (raise 124 h11) (mul (raise 31 vgeneral) (raise 127 disc2))) (mul (raise 19 quot1) (mul (raise 14 joint2) (raise 196 joint4)))) (by decide) rfl
                · exact finish 9 ⟨0,0,0,0,41,0,0,3⟩ hu
                    (mul (mul (raise 15 z2) (raise 2 quot1)) (mul (raise 13 z2r) (mul (raise 4 joint2) (raise 12 joint4)))) (by decide) rfl
                · exact finish 40 ⟨0,0,0,0,0,0,0,0⟩ hu
                    (mul (mul (mul (raise 266 h7) (raise 160 h11)) (mul (raise 13 vgeneral) (raise 73 disc2))) (mul (mul quot1 (raise 186 z2r)) (mul (raise 54 quot2) (raise 60 joint4)))) (by decide) rfl
                · exact finish 2 ⟨0,0,0,0,0,0,0,39⟩ hu
                    (mul (mul (raise 4 h7) (mul (raise 8 h11) (raise 2 vgeneral))) (mul (mul (raise 4 z2) quot1) (mul (raise 10 z2r) (raise 3 joint4)))) (by decide) rfl
                · exact finish 10 ⟨0,0,0,0,38,0,0,62⟩ hu
                    (mul (mul (raise 13 h14) (raise 6 disc2)) (mul (raise 3 z2r) (raise 9 joint4))) (by decide) rfl
                · exact finish 3 ⟨0,0,0,0,15,0,0,27⟩ hu
                    (mul (mul (raise 2 h13) (raise 5 z2)) (mul (raise 5 z2r) (raise 4 joint4))) (by decide) rfl
                · exact finish 40 ⟨0,0,0,0,0,0,0,1114⟩ hu
                    (mul (mul (raise 148 h11) (mul (raise 12 h14) (raise 37 vgeneral))) (mul (mul (raise 5 disc2) (raise 21 quot1)) (mul (raise 136 z2r) (raise 22 joint4)))) (by decide) rfl
                · exact finish 2 ⟨0,0,0,0,0,0,0,63⟩ hu
                    (mul (mul (raise 8 h11) (mul (raise 2 vgeneral) (raise 3 z2))) (mul quot1 (mul (raise 8 z2r) joint4))) (by decide) rfl
                · exact finish 47 ⟨0,0,0,0,55,0,0,430⟩ hu
                    (mul (mul (raise 48 h11) (mul (raise 77 h14) (raise 12 vgeneral))) (mul (raise 18 disc2) (mul (raise 48 quot1) (raise 42 joint4)))) (by decide) rfl
                · exact finish 4 ⟨0,0,0,0,20,0,0,59⟩ hu
                    (mul (mul (raise 7 h14) (raise 9 z2)) (mul (raise 3 z2r) (raise 6 joint4))) (by decide) rfl
                · exact finish 4 ⟨0,0,0,0,0,0,0,42⟩ hu
                    (mul (mul (raise 7 h7) (mul (raise 16 h11) (raise 3 vgeneral))) (mul (mul (raise 4 disc2) joint2) (mul (raise 2 quot2) (raise 5 joint4)))) (by decide) rfl
                · exact finish 3 ⟨0,0,0,0,3,0,0,48⟩ hu
                    (mul (mul (raise 12 h11) (raise 3 vgeneral)) (mul (raise 8 z2) (mul joint2 (raise 5 joint4)))) (by decide) rfl
                · exact finish 505 ⟨0,0,0,0,429,0,0,0⟩ hu
                    (mul (mul (raise 236 h11) (mul (raise 619 h14) (raise 59 vgeneral))) (mul (mul (raise 175 disc2) (raise 755 quot1)) (mul (raise 120 z2r) (raise 466 joint4)))) (by decide) rfl
                · exact finish 4 ⟨0,0,0,0,20,0,0,47⟩ hu
                    (mul (mul h14 (raise 9 z2)) (mul (raise 9 z2r) (raise 6 joint4))) (by decide) rfl
                · exact finish 14 ⟨0,0,0,0,0,0,0,83⟩ hu
                    (mul (mul (raise 12 h7) (mul (raise 50 h11) (raise 35 quot1))) (mul (raise 38 z2r) (mul (raise 25 quot2) (raise 12 joint4)))) (by decide) rfl
                · exact finish 28 ⟨0,0,0,0,0,0,0,717⟩ hu
                    (mul (mul (raise 23 h7) (mul (raise 100 h11) (raise 25 vgeneral))) (mul (mul (raise 47 z2) (raise 20 quot1)) (mul (raise 125 z2r) (raise 24 joint4)))) (by decide) rfl
                · exact finish 20 ⟨0,0,0,0,10,0,0,40⟩ hu
                    (mul (mul (raise 24 h11) (mul (raise 14 h14) (raise 6 vgeneral))) (mul (raise 9 disc2) (mul (raise 24 quot1) (raise 21 joint4)))) (by decide) rfl
                · exact finish 1 ⟨0,0,0,0,5,0,0,3⟩ hu
                    (mul (raise 3 z2) (mul z2r (raise 2 joint4))) (by decide) rfl
                · exact finish 40 ⟨0,0,0,0,0,0,0,0⟩ hu
                    (mul (mul (mul (raise 266 h7) (raise 160 h11)) (mul (raise 13 vgeneral) (raise 73 disc2))) (mul (mul quot1 (raise 186 z2r)) (mul (raise 54 quot2) (raise 60 joint4)))) (by decide) rfl
                · exact finish 2 ⟨0,0,0,0,0,0,0,39⟩ hu
                    (mul (mul (raise 4 h7) (mul (raise 8 h11) (raise 2 vgeneral))) (mul (mul (raise 4 z2) quot1) (mul (raise 10 z2r) (raise 3 joint4)))) (by decide) rfl
            · exact finish 11 ⟨0,0,4,0,45,0,0,20⟩ hu
                (mul (mul (raise 5 disc2) (raise 9 z2)) (mul (raise 10 joint) (raise 11 joint2))) (by decide) rfl
            · exact finish 6 ⟨0,0,0,0,0,0,0,26⟩ hu
                (mul (mul (raise 2 h7) (mul (raise 12 h11) (raise 12 h14))) (mul (mul (raise 3 vgeneral) (raise 9 quot1)) (mul (raise 7 z2r) (raise 5 joint2)))) (by decide) rfl
            · exact finish 34 ⟨0,0,0,3,134,0,0,536⟩ hu
                (mul (mul (raise 12 h11) (raise 46 h14)) (mul (raise 3 vgeneral) (mul (raise 12 disc2) (raise 39 joint2)))) (by decide) rfl
            · exact finish 2 ⟨0,0,0,0,0,0,0,4⟩ hu
                (mul (mul (raise 3 h7) (mul (raise 8 h11) (raise 2 vgeneral))) (mul (mul z2 quot1) (mul (raise 8 joint) (raise 3 joint2)))) (by decide) rfl
    · exact finish 58 ⟨0,0,0,0,0,0,0,2590⟩ hu
        (mul (mul (raise 42 h3) (mul (raise 56 h6) (raise 392 h11))) (mul (mul (raise 2 h16) (raise 84 vgeneral)) (mul (raise 77 disc2) (raise 273 z2)))) (by decide) rfl
  · rcases z2 with z2|z2
    · rcases z2r with z2r|z2r
      · exact finish 1 ⟨0,0,0,0,5,0,0,2⟩ hu
          (mul h14 (raise 6 z2r)) (by decide) rfl
      · rcases joint with joint|joint
        · rcases r0sign2 with r0sign2|r0sign2|r0sign2|r0sign2|r0sign2
          · rcases joint2 with joint2|joint2|joint2|joint2|joint2|joint2|joint2
            · exact finish 16 ⟨0,0,0,0,0,0,0,594⟩ hu
                (mul (mul (raise 35 h11) (mul (raise 10 disc2) (raise 44 z2))) (mul (mul (raise 27 z2r) (raise 9 joint)) (mul (raise 5 r0sign2) joint2))) (by decide) rfl
            · exact finish 5 ⟨0,0,0,0,1,0,0,170⟩ hu
                (mul (mul (raise 10 h11) (mul (raise 3 disc2) (raise 11 z2))) (mul (raise 8 z2r) (mul (raise 2 r0sign2) joint2))) (by decide) rfl
            · exact finish 24 ⟨0,0,0,0,0,0,0,884⟩ hu
                (mul (mul (raise 60 h11) (mul (raise 2 h14) (raise 15 disc2))) (mul (mul (raise 42 z2) (raise 57 z2r)) (mul (raise 4 joint) (raise 5 joint2)))) (by decide) rfl
            · exact finish 12 ⟨0,0,3,0,20,0,0,250⟩ hu
                (mul (mul (raise 10 h11) (raise 5 disc2)) (mul (raise 23 z2) (mul (raise 10 r0sign2) (raise 7 joint2)))) (by decide) rfl
            · exact finish 8 ⟨0,0,0,0,16,0,0,152⟩ hu
                (mul (mul (raise 4 h7) (mul (raise 12 h11) (raise 14 h14))) (mul (raise 3 disc2) (mul (raise 11 z2r) (raise 7 joint2)))) (by decide) rfl
            · exact finish 14 ⟨9,0,0,0,46,0,0,292⟩ hu
                (mul (mul (raise 6 h11) (raise 8 h14)) (mul (raise 3 disc2) (mul (raise 6 r0sign2) (raise 18 joint2)))) (by decide) rfl
            · exact finish 208 ⟨0,0,0,0,0,0,0,6391⟩ hu
                (mul (mul (raise 433 h11) (mul (raise 18 h13) (raise 130 disc2))) (mul (mul (raise 501 z2) (raise 139 joint)) (mul (raise 87 r0sign2) (raise 80 joint2)))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,0,0,0,68⟩ hu
              (mul (mul h7 (mul (raise 4 h11) disc2)) (mul (mul (raise 6 z2) (raise 3 z2r)) (mul joint (raise 2 r0sign2)))) (by decide) rfl
          · exact finish 11 ⟨0,0,0,0,1,0,0,379⟩ hu
              (mul (mul (raise 24 h11) (mul (raise 8 h14) (raise 6 disc2))) (mul (raise 27 z2) (mul (raise 15 z2r) (raise 6 r0sign2)))) (by decide) rfl
          · exact finish 16 ⟨0,0,0,0,0,0,0,641⟩ hu
              (mul (mul (raise 3 h8) (mul (raise 40 h11) (raise 7 h13))) (mul (mul (raise 4 h14) (raise 31 z2)) (mul (raise 25 z2r) (raise 20 r0sign2)))) (by decide) rfl
          · rcases joint2 with joint2|joint2|joint2|joint2|joint2|joint2|joint2
            · exact finish 32 ⟨0,0,0,0,0,0,0,1313⟩ hu
                (mul (mul (raise 10 h8) (mul (raise 80 h11) (raise 20 disc2))) (mul (mul (raise 93 z2) (raise 59 z2r)) (mul (raise 8 joint) (raise 7 joint2)))) (by decide) rfl
            · exact finish 4 ⟨0,0,0,0,0,0,0,123⟩ hu
                (mul (mul (raise 8 h11) (mul (raise 3 disc2) (raise 8 z2))) (mul (raise 7 z2r) (mul (raise 4 r0sign2) joint2))) (by decide) rfl
            · exact finish 24 ⟨0,0,0,0,0,0,0,884⟩ hu
                (mul (mul (raise 60 h11) (mul (raise 2 h14) (raise 15 disc2))) (mul (mul (raise 42 z2) (raise 57 z2r)) (mul (raise 4 joint) (raise 5 joint2)))) (by decide) rfl
            · exact finish 39 ⟨0,0,0,0,103,0,0,782⟩ hu
                (mul (mul (raise 34 h8) (mul (raise 32 h11) (raise 15 disc2))) (mul (raise 69 z2) (mul (raise 28 r0sign2) (raise 27 joint2)))) (by decide) rfl
            · exact finish 8 ⟨0,0,0,0,16,0,0,152⟩ hu
                (mul (mul (raise 4 h7) (mul (raise 12 h11) (raise 14 h14))) (mul (raise 3 disc2) (mul (raise 11 z2r) (raise 7 joint2)))) (by decide) rfl
            · exact finish 10 ⟨1,0,0,0,42,0,0,224⟩ hu
                (mul (mul (raise 6 h8) (raise 4 h11)) (mul (raise 10 h14) (mul disc2 (raise 12 joint2)))) (by decide) rfl
            · exact finish 14 ⟨0,0,0,0,0,0,0,407⟩ hu
                (mul (mul (raise 3 h8) (mul (raise 30 h11) (raise 10 disc2))) (mul (mul (raise 34 z2) (raise 11 joint)) (mul (raise 10 r0sign2) (raise 6 joint2)))) (by decide) rfl
        · rcases quot2 with quot2|quot2
          · rcases joint2 with joint2|joint2|joint2|joint2|joint2|joint2|joint2
            · exact finish 32 ⟨0,0,0,0,0,0,0,1325⟩ hu
                (mul (mul (raise 10 h8) (mul (raise 80 h11) (raise 8 h14))) (mul (mul (raise 20 disc2) (raise 97 z2)) (mul (raise 55 z2r) (raise 11 joint2)))) (by decide) rfl
            · rcases r0sign2 with r0sign2|r0sign2|r0sign2|r0sign2|r0sign2
              · exact finish 5 ⟨0,0,0,0,1,0,0,170⟩ hu
                  (mul (mul (raise 10 h11) (mul (raise 3 disc2) (raise 11 z2))) (mul (raise 8 z2r) (mul joint2 (raise 2 r0sign2)))) (by decide) rfl
              · exact finish 6 ⟨0,0,0,0,2,0,0,201⟩ hu
                  (mul (mul (raise 12 h11) (mul (raise 3 disc2) (raise 14 z2))) (mul (raise 9 z2r) (mul joint2 (raise 4 r0sign2)))) (by decide) rfl
              · exact finish 7 ⟨0,0,0,0,30,0,0,24⟩ hu
                  (mul (mul h13 (raise 11 z2r)) (mul (raise 7 joint2) (raise 5 r0sign2))) (by decide) rfl
              · exact finish 9 ⟨0,0,0,0,29,0,0,135⟩ hu
                  (mul (mul (raise 8 h11) (mul (raise 5 z2) (raise 23 z2r))) (mul (raise 10 joint) (mul (raise 6 joint2) (raise 4 r0sign2)))) (by decide) rfl
              · exact finish 4 ⟨0,0,0,0,0,0,0,123⟩ hu
                  (mul (mul (raise 8 h11) (mul (raise 3 disc2) (raise 8 z2))) (mul (raise 7 z2r) (mul joint2 (raise 4 r0sign2)))) (by decide) rfl
            · exact finish 20 ⟨0,0,0,0,0,0,0,732⟩ hu
                (mul (mul (raise 56 h11) (mul (raise 2 h14) (raise 11 disc2))) (mul (mul (raise 30 z2) (raise 53 z2r)) (mul (raise 4 quot2) (raise 5 joint2)))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,5,0,0,9⟩ hu
                (mul (mul h8 z2) (mul joint joint2)) (by decide) rfl
            · exact finish 8 ⟨0,0,0,0,16,0,0,152⟩ hu
                (mul (mul (raise 4 h7) (mul (raise 12 h11) (raise 14 h14))) (mul (raise 3 disc2) (mul (raise 11 z2r) (raise 7 joint2)))) (by decide) rfl
            · exact finish 10 ⟨1,0,0,0,42,0,0,224⟩ hu
                (mul (mul (raise 6 h8) (raise 4 h11)) (mul (raise 10 h14) (mul disc2 (raise 12 joint2)))) (by decide) rfl
            · exact finish 96 ⟨0,0,0,0,0,0,0,2745⟩ hu
                (mul (mul (raise 240 h11) (mul (raise 7 h13) (raise 24 h14))) (mul (mul (raise 60 disc2) (raise 171 z2)) (mul (raise 103 joint) (raise 57 joint2)))) (by decide) rfl
          · rcases joint2 with joint2|joint2|joint2|joint2|joint2|joint2|joint2
            · exact finish 32 ⟨0,0,0,0,0,0,0,1325⟩ hu
                (mul (mul (raise 10 h8) (mul (raise 80 h11) (raise 8 h14))) (mul (mul (raise 20 disc2) (raise 97 z2)) (mul (raise 55 z2r) (raise 11 joint2)))) (by decide) rfl
            · rcases r0sign2 with r0sign2|r0sign2|r0sign2|r0sign2|r0sign2
              · exact finish 5 ⟨0,0,0,0,1,0,0,170⟩ hu
                  (mul (mul (raise 10 h11) (mul (raise 3 disc2) (raise 11 z2))) (mul (raise 8 z2r) (mul joint2 (raise 2 r0sign2)))) (by decide) rfl
              · exact finish 6 ⟨0,0,0,0,2,0,0,201⟩ hu
                  (mul (mul (raise 12 h11) (mul (raise 3 disc2) (raise 14 z2))) (mul (raise 9 z2r) (mul joint2 (raise 4 r0sign2)))) (by decide) rfl
              · exact finish 7 ⟨0,0,0,0,30,0,0,24⟩ hu
                  (mul (mul h13 (raise 11 z2r)) (mul (raise 7 joint2) (raise 5 r0sign2))) (by decide) rfl
              · exact finish 9 ⟨0,0,0,0,29,0,0,135⟩ hu
                  (mul (mul (raise 8 h11) (mul (raise 5 z2) (raise 23 z2r))) (mul (raise 10 joint) (mul (raise 6 joint2) (raise 4 r0sign2)))) (by decide) rfl
              · exact finish 4 ⟨0,0,0,0,0,0,0,123⟩ hu
                  (mul (mul (raise 8 h11) (mul (raise 3 disc2) (raise 8 z2))) (mul (raise 7 z2r) (mul joint2 (raise 4 r0sign2)))) (by decide) rfl
            · exact finish 8 ⟨0,0,0,0,0,0,0,300⟩ hu
                (mul (mul h7 (mul (raise 22 h11) (raise 5 disc2))) (mul (mul (raise 13 z2) (raise 21 z2r)) (mul quot2 (raise 2 joint2)))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,5,0,0,9⟩ hu
                (mul (mul h8 z2) (mul joint joint2)) (by decide) rfl
            · exact finish 8 ⟨0,0,0,0,16,0,0,152⟩ hu
                (mul (mul (raise 4 h7) (mul (raise 12 h11) (raise 14 h14))) (mul (raise 3 disc2) (mul (raise 11 z2r) (raise 7 joint2)))) (by decide) rfl
            · exact finish 10 ⟨1,0,0,0,42,0,0,224⟩ hu
                (mul (mul (raise 6 h8) (raise 4 h11)) (mul (raise 10 h14) (mul disc2 (raise 12 joint2)))) (by decide) rfl
            · exact finish 96 ⟨0,0,0,0,0,0,0,2745⟩ hu
                (mul (mul (raise 240 h11) (mul (raise 7 h13) (raise 24 h14))) (mul (mul (raise 60 disc2) (raise 171 z2)) (mul (raise 103 joint) (raise 57 joint2)))) (by decide) rfl
    · rcases joint with joint|joint
      · rcases joint2j with joint2j|joint2j|joint2j|joint2j|joint2j|joint2j
        · exact finish 2 ⟨0,0,0,0,2,0,0,87⟩ hu
            (mul (mul (raise 9 h3) (raise 8 h11)) (mul (raise 2 vgeneral) (mul (raise 7 z2) (raise 3 joint2j)))) (by decide) rfl
        · exact finish 25 ⟨0,0,0,0,217,0,0,4683⟩ hu
            (mul (mul (raise 84 h8) (mul (raise 504 h11) (raise 11 h16))) (mul (raise 126 disc2) (mul (raise 448 z2) (raise 56 joint2j)))) (by decide) rfl
        · exact finish 40 ⟨0,0,0,0,48,0,0,1138⟩ hu
            (mul (mul (raise 24 h8) (mul (raise 76 h11) (raise 46 h14))) (mul (raise 19 disc2) (mul (raise 77 z2) (raise 16 joint2j)))) (by decide) rfl
        · rcases quot1 with quot1|quot1
          · rcases r0sign2 with r0sign2|r0sign2|r0sign2|r0sign2|r0sign2
            · exact finish 37 ⟨0,0,0,0,0,0,0,882⟩ hu
                (mul (mul (raise 70 h3) (mul (raise 168 h11) (raise 2 h16))) (mul (mul (raise 98 z2) (raise 35 joint2j)) (mul (raise 77 quot1) (raise 63 r0sign2)))) (by decide) rfl
            · exact finish 230 ⟨0,0,0,0,0,0,0,14742⟩ hu
                (mul (mul (raise 665 h3) (mul (raise 3234 h11) (raise 55 h16))) (mul (mul (raise 2065 z2) (raise 364 joint2j)) (mul (raise 1078 quot1) (raise 1260 r0sign2)))) (by decide) rfl
            · exact finish 15 ⟨0,0,0,0,45,0,0,191⟩ hu
                (mul (mul (raise 35 h3) (mul (raise 12 h11) (raise 5 z2))) (mul (raise 12 joint2j) (mul (raise 4 quot1) (raise 10 r0sign2)))) (by decide) rfl
            · exact finish 13 ⟨0,0,0,0,17,0,0,431⟩ hu
                (mul (mul (raise 37 h3) (mul (raise 2 h8) (raise 24 h11))) (mul (raise 17 z2) (mul (raise 4 joint2j) (raise 12 r0sign2)))) (by decide) rfl
            · exact finish 444 ⟨0,0,0,0,364,0,0,0⟩ hu
                (mul (mul (raise 686 h3) (mul (raise 500 h11) (raise 121 disc2))) (mul (mul (raise 161 z2) (raise 420 joint2j)) (mul (raise 436 quot1) (raise 1292 r0sign2)))) (by decide) rfl
          · exact finish 418 ⟨0,0,0,0,0,0,0,0⟩ hu
              (mul (mul (mul (raise 4004 h3) (raise 9492 h11)) (mul (raise 250 h16) (raise 1463 vgeneral))) (mul (mul (raise 910 disc2) (raise 4361 z2)) (mul (raise 2590 joint2j) (raise 6979 quot1)))) (by decide) rfl
        · exact finish 24 ⟨0,0,0,0,48,0,0,534⟩ hu
            (mul (mul (raise 8 h8) (mul (raise 36 h11) (raise 42 h14))) (mul (raise 9 disc2) (mul (raise 23 z2) (raise 16 joint2j)))) (by decide) rfl
        · exact finish 16 ⟨0,0,0,0,0,0,0,13566⟩ hu
            (mul (mul (raise 42 h8) (mul (raise 1540 h11) (raise 30 h16))) (mul (mul (raise 385 disc2) (raise 1211 z2)) (mul (raise 154 joint) (raise 84 joint2j)))) (by decide) rfl
      · exact finish 24 ⟨0,0,0,0,0,0,0,786⟩ hu
          (mul (mul (raise 60 h11) (mul (raise 16 h13) (raise 6 h14))) (mul (raise 15 disc2) (mul (raise 57 z2) (raise 40 joint)))) (by decide) rfl

set_option maxHeartbeats 2500000 in
lemma v_low {a b W x m V H : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < W) (hx : 0 < x)
    (hm : 0 < m) (hv : 0 < V) (hh : 0 < H)
    (h3 : a*2 ≤ W)
    (h6 : a*2 ≤ V)
    (h7 : W ≤ H)
    (h8 : H^2*2^2 ≤ W*x)
    (h11 : b^2*V ≤ W*x*H)
    (h13 : x ≤ W^2)
    (h14 : b^2 ≤ a^2*W*2^8)
    (h16 : a^96*W^91*m^100*2^725 ≤ b^160)
    (disc2 : a*H^4 ≤ W^2*x^2*m^2*2^12 ∨ a*b^4*H^4 ≤ W^2*x^2*m^8*V^4*2^12)
    (vgeneral : a^4*H ≤ m^4*V^4*2^6)
    (z2 : a*x ≤ W*H ∨ x^2 ≤ a^3*2^2)
    (quot1 : a^3*H ≤ m^5*V^3*2^10 ∨ H ≤ a*m^2*2^10)
    (joint : b^2 ≤ W*x*2^9 ∨ a^3 ≤ W*x*2^3)
    (joint2 : W*H^2 ≤ x^2 ∨ a^2*b^8 ≤ W^6*x*H^3*2^42 ∨ a^14 ≤ W^6*x*H^3*2^15 ∨ b^8*x ≤ a^6*W^4*H*2^42 ∨ a^6*x ≤ W^4*H*2^15 ∨ b^4*x ≤ W^4*H*2^18 ∨ x^5*H^3 ≤ a^12*2^18)
    (joint2j : W*H^2 ≤ x^2 ∨ a^2*b^8 ≤ W^6*x*H^3*2^42 ∨ a^14 ≤ W^6*x*H^3*2^15 ∨ b^8*x ≤ a^6*W^4*H*2^42 ∨ a^6*x ≤ W^4*H*2^15 ∨ a^4*x ≤ W^4*H*2^8)
    (r0sign2 : V*H^2 ≤ a*W*x*2^2 ∨ b*H^2 ≤ a*W*x*m*2^6 ∨ a*H^2 ≤ W*x*m*2^7 ∨ a*b^2*H^2 ≤ W*x*m^4*V^2*2^7 ∨ m*V ≤ b)
    (joint4 : W*x*H ≤ a^4*2^2 ∨ W^2*H^2 ≤ x^3 ∨ b^6*x^2 ≤ a^4*W^4*H^2*2^31 ∨ b^6*H ≤ a^4*W^2*x^2*2^31 ∨ a^5*x^2 ≤ W^4*H^2*2^11 ∨ a^5*H ≤ W^2*x^2*2^11 ∨ a*b^6*x ≤ W^5*H^3*2^31 ∨ a*b^6 ≤ W^3*x^3*2^31 ∨ a^10*x ≤ W^5*H^3*2^11 ∨ a^10 ≤ W^3*x^3*2^11 ∨ a*b^3*x^2 ≤ W^4*H^2*2^15 ∨ a*b^3*H ≤ W^2*x^2*2^15 ∨ x^5*H ≤ a^8*W*2^15 ∨ W*x*H^4 ≤ a^8*2^15 ∨ a^2*b^5*x ≤ W^5*H^3*2^24 ∨ a^2*b^5 ≤ W^3*x^3*2^24 ∨ a^8*b*x ≤ W^5*H^3*2^11 ∨ a^8*b ≤ W^3*x^3*2^11 ∨ b^4*x^2 ≤ a*W^4*H^2*2^24 ∨ b^4*H ≤ a*W^2*x^2*2^24 ∨ a^5*x^2 ≤ W^4*H^2*2^11 ∨ a^5*H ≤ W^2*x^2*2^11)
    (z2r : b ≤ W*2^7 ∨ x*H ≤ a^3*2)
    (quot2 : a^3*H ≤ m^3*V^3*2^8 ∨ a*H ≤ V^2*2^5)
    : b^8 ≤ a^2*W^7*m^5*2^52 := by
  have hu : ∀ r, 0 < val ⟨a,b,W,x,m,V,H,2⟩ r := by
    intro r
    simp only [val]
    positivity
  have h := v_low_coeff hu
  simp only [cmp,val,pow_zero,pow_one,mul_one,one_mul] at h
  exact h h3 h6 h7 h8 h11 h13 h14 h16 disc2 vgeneral z2 quot1 joint joint2 joint2j r0sign2 joint4 z2r quot2

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
private lemma v_last_coeff {u : Exp} (hu : ∀ r, 0 < val u r)
    (h3 : cmp u ⟨0,0,0,0,0,0,1,2⟩ ⟨0,0,1,0,0,0,0,0⟩)
    (h4 : cmp u ⟨0,2,0,0,0,1,0,0⟩ ⟨0,0,1,1,0,0,1,0⟩)
    (h5 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,2,0,0,0,0,0⟩)
    (h6 : cmp u ⟨0,2,0,0,0,0,0,0⟩ ⟨2,0,1,0,0,0,0,8⟩)
    (disc2 : cmp u ⟨1,0,0,0,0,0,4,0⟩ ⟨0,0,2,2,2,0,0,12⟩ ∨
      cmp u ⟨1,4,0,0,0,0,4,0⟩ ⟨0,0,2,2,8,4,0,12⟩)
    (vgeneral : cmp u ⟨4,0,0,0,0,0,1,0⟩ ⟨0,0,0,0,4,4,0,6⟩)
    (z2 : cmp u ⟨1,0,0,1,0,0,0,0⟩ ⟨0,0,1,0,0,0,1,0⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨3,0,0,0,0,0,0,2⟩)
    (z2r : cmp u ⟨0,1,0,0,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,7⟩ ∨
      cmp u ⟨0,0,0,1,0,0,1,0⟩ ⟨3,0,0,0,0,0,0,1⟩)
    (quot1 : cmp u ⟨3,0,0,0,0,0,1,0⟩ ⟨0,0,0,0,5,3,0,10⟩ ∨
      cmp u ⟨0,0,0,0,0,0,1,0⟩ ⟨1,0,0,0,2,0,0,10⟩)
    (quot3 : cmp u ⟨0,0,0,0,0,0,1,0⟩ ⟨0,0,0,0,0,1,0,8⟩ ∨
      cmp u ⟨0,0,0,0,0,0,1,0⟩ ⟨1,0,0,0,1,0,0,8⟩ ∨
      cmp u ⟨2,0,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,2,0,8⟩ ∨
      cmp u ⟨1,0,0,0,0,0,1,0⟩ ⟨0,0,0,0,2,1,0,8⟩ ∨
      cmp u ⟨3,0,0,0,0,0,1,0⟩ ⟨0,0,0,0,4,3,0,10⟩)
    (zcut3 : cmp u ⟨0,0,2,0,0,0,2,0⟩ ⟨0,0,0,3,0,0,0,0⟩ ∨
      cmp u ⟨0,0,1,1,0,0,1,0⟩ ⟨4,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,0,0,10,0,0,0,0⟩ ⟨16,0,0,0,0,0,0,8⟩ ∨
      cmp u ⟨4,0,0,6,0,0,0,0⟩ ⟨0,0,4,0,0,0,4,8⟩ ∨
      cmp u ⟨10,0,0,4,0,0,0,0⟩ ⟨0,0,6,0,0,0,6,4⟩ ∨
      cmp u ⟨1,0,0,6,0,0,0,0⟩ ⟨0,0,4,0,0,0,4,5⟩ ∨
      cmp u ⟨6,0,0,5,0,0,0,0⟩ ⟨0,0,5,0,0,0,5,5⟩ ∨
      cmp u ⟨0,0,0,9,0,0,0,0⟩ ⟨12,0,1,0,0,0,1,9⟩ ∨
      cmp u ⟨3,0,0,6,0,0,0,0⟩ ⟨0,0,4,0,0,0,4,9⟩ ∨
      cmp u ⟨0,0,0,15,0,0,0,0⟩ ⟨16,0,3,0,0,0,3,8⟩ ∨
      cmp u ⟨4,0,0,11,0,0,0,0⟩ ⟨0,0,7,0,0,0,7,8⟩ ∨
      cmp u ⟨10,0,0,9,0,0,0,0⟩ ⟨0,0,9,0,0,0,9,4⟩ ∨
      cmp u ⟨1,0,0,11,0,0,0,0⟩ ⟨0,0,7,0,0,0,7,5⟩ ∨
      cmp u ⟨6,0,0,10,0,0,0,0⟩ ⟨0,0,8,0,0,0,8,5⟩ ∨
      cmp u ⟨0,0,0,14,0,0,0,0⟩ ⟨12,0,4,0,0,0,4,9⟩ ∨
      cmp u ⟨3,0,0,11,0,0,0,0⟩ ⟨0,0,7,0,0,0,7,9⟩)
    (Znext : cmp u ⟨0,0,2,0,0,0,2,0⟩ ⟨0,0,0,3,0,0,0,0⟩ ∨
      cmp u ⟨0,0,1,1,0,0,1,0⟩ ⟨4,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,0,1,8,0,0,1,0⟩ ⟨16,0,0,0,0,0,0,5⟩ ∨
      cmp u ⟨2,0,0,4,0,0,0,0⟩ ⟨0,0,3,0,0,0,3,3⟩)
    (parity2 : cmp u ⟨0,0,2,0,0,0,2,0⟩ ⟨0,0,0,3,0,0,0,0⟩ ∨
      cmp u ⟨0,0,1,1,0,0,1,0⟩ ⟨4,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨2,2,0,2,0,0,0,0⟩ ⟨0,0,4,0,0,0,2,8⟩ ∨
      cmp u ⟨0,1,0,4,0,0,0,0⟩ ⟨5,0,2,0,0,0,0,8⟩ ∨
      cmp u ⟨0,1,0,3,0,0,0,0⟩ ⟨0,0,3,0,0,0,1,8⟩ ∨
      cmp u ⟨0,1,0,3,0,0,0,0⟩ ⟨1,0,3,0,0,0,1,8⟩ ∨
      cmp u ⟨0,0,0,5,0,0,1,0⟩ ⟨8,0,1,0,0,0,0,8⟩ ∨
      cmp u ⟨0,0,0,4,0,0,0,0⟩ ⟨3,0,2,0,0,0,0,8⟩ ∨
      cmp u ⟨0,0,0,5,0,0,1,0⟩ ⟨8,0,1,0,0,0,0,8⟩ ∨
      cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨0,0,3,0,0,0,1,8⟩)
    (gapParity : cmp u ⟨0,3,0,0,0,0,0,0⟩ ⟨0,0,2,1,0,0,0,12⟩ ∨
      cmp u ⟨0,2,0,0,0,0,1,0⟩ ⟨3,0,1,0,0,0,0,12⟩ ∨
      cmp u ⟨2,2,0,0,0,0,0,0⟩ ⟨0,0,2,1,0,0,0,10⟩ ∨
      cmp u ⟨0,0,0,1,0,0,2,0⟩ ⟨4,0,0,0,0,0,0,10⟩ ∨
      cmp u ⟨3,1,0,0,0,0,0,0⟩ ⟨0,0,2,1,0,0,0,6⟩ ∨
      cmp u ⟨2,2,0,0,0,0,0,0⟩ ⟨0,0,2,1,0,0,0,11⟩ ∨
      cmp u ⟨0,1,0,0,0,0,1,0⟩ ⟨1,0,1,0,0,0,0,11⟩)
    (Y0 : cmp u ⟨3,0,0,0,0,0,0,0⟩ ⟨0,0,0,1,0,0,1,0⟩ ∨
      cmp u ⟨2,0,0,0,0,0,1,0⟩ ⟨0,0,1,0,0,1,0,16⟩ ∨
      cmp u ⟨0,2,0,0,0,0,1,0⟩ ⟨0,0,1,0,1,1,0,16⟩ ∨
      cmp u ⟨0,0,0,1,0,0,2,0⟩ ⟨1,1,0,0,0,1,0,16⟩ ∨
      cmp u ⟨0,1,0,1,0,0,2,0⟩ ⟨3,0,0,0,1,1,0,16⟩ ∨
      cmp u ⟨2,2,0,0,0,0,0,0⟩ ⟨0,0,2,1,0,0,0,16⟩ ∨
      cmp u ⟨0,0,0,1,0,0,2,0⟩ ⟨4,0,0,0,0,0,0,16⟩ ∨
      cmp u ⟨3,1,0,0,0,0,0,0⟩ ⟨0,0,2,1,0,0,0,16⟩ ∨
      cmp u ⟨2,2,0,0,0,0,0,0⟩ ⟨0,0,2,1,0,0,0,16⟩ ∨
      cmp u ⟨0,1,0,0,0,0,1,0⟩ ⟨1,0,1,0,0,0,0,16⟩ ∨
      cmp u ⟨3,1,0,0,0,0,1,0⟩ ⟨0,0,1,0,4,3,0,16⟩ ∨
      cmp u ⟨0,1,0,0,0,0,1,0⟩ ⟨1,0,1,0,1,0,0,16⟩ ∨
      cmp u ⟨1,1,0,0,0,0,1,0⟩ ⟨0,0,1,0,2,1,0,16⟩ ∨
      cmp u ⟨0,1,0,0,1,0,1,0⟩ ⟨1,0,1,0,0,0,0,16⟩ ∨
      cmp u ⟨2,1,0,0,0,0,1,0⟩ ⟨0,0,1,0,1,2,0,16⟩ ∨
      cmp u ⟨0,0,0,1,0,0,2,0⟩ ⟨0,0,0,0,4,3,0,16⟩ ∨
      cmp u ⟨0,0,0,1,0,0,2,0⟩ ⟨4,0,0,0,1,0,0,16⟩ ∨
      cmp u ⟨0,0,0,1,0,0,2,0⟩ ⟨2,0,0,0,2,1,0,16⟩ ∨
      cmp u ⟨0,0,0,1,1,0,2,0⟩ ⟨4,0,0,0,0,0,0,16⟩ ∨
      cmp u ⟨0,0,0,1,0,0,2,0⟩ ⟨1,0,0,0,1,2,0,16⟩)
    : cmp u ⟨0,8,0,0,0,0,0,0⟩ ⟨2,0,7,0,5,0,0,52⟩ := by
  rcases z2 with z2|z2
  · rcases disc2 with disc2|disc2
    · rcases z2r with z2r|z2r
      · exact finish 1 ⟨0,0,0,0,5,0,0,2⟩ hu
          (mul h6 (raise 6 z2r)) (by decide) rfl
      · rcases quot3 with quot3|quot3|quot3|quot3|quot3
        · rcases quot1 with quot1|quot1
          · rcases Znext with Znext|Znext|Znext|Znext
            · exact finish 17 ⟨0,0,0,0,0,0,0,439⟩ hu
                (mul (mul (raise 68 h4) (mul (raise 69 z2) (raise 5 disc2))) (mul (mul (raise 51 z2r) (raise 23 quot3)) (mul (raise 15 quot1) (raise 14 Znext)))) (by decide) rfl
            · exact finish 10 ⟨0,0,0,0,0,0,0,262⟩ hu
                (mul (mul (raise 32 h4) (mul (raise 8 h6) (raise 8 vgeneral))) (mul (raise 31 z2) (mul (raise 9 disc2) (raise 19 Znext)))) (by decide) rfl
            · rcases parity2 with parity2|parity2|parity2|parity2|parity2|parity2|parity2|parity2|parity2|parity2
              · exact finish 34 ⟨0,0,0,0,0,0,0,631⟩ hu
                  (mul (mul (raise 136 h4) (mul (raise 107 z2) (raise 25 disc2))) (mul (mul (raise 64 quot3) (raise 24 quot1)) (mul (raise 17 Znext) (raise 19 parity2)))) (by decide) rfl
              · exact finish 30 ⟨0,0,0,0,0,0,0,794⟩ hu
                  (mul (mul (raise 120 h4) (mul (raise 24 vgeneral) (raise 77 z2))) (mul (mul (raise 27 disc2) (raise 24 quot3)) (mul (raise 8 Znext) (raise 33 parity2)))) (by decide) rfl
              · exact finish 293 ⟨0,0,0,0,0,0,0,6146⟩ hu
                  (mul (mul (raise 940 h4) (mul (raise 25 h6) (raise 185 disc2))) (mul (mul (raise 283 quot3) (raise 219 quot1)) (mul (raise 112 Znext) (raise 207 parity2)))) (by decide) rfl
              · exact finish 58 ⟨0,0,3,0,26,0,0,1712⟩ hu
                  (mul (mul (raise 192 h4) (raise 7 h6)) (mul (raise 48 vgeneral) (mul (raise 36 disc2) (raise 66 parity2)))) (by decide) rfl
              · exact finish 313 ⟨0,0,0,0,395,0,0,5834⟩ hu
                  (mul (mul (raise 522 h4) (mul (raise 601 h6) (raise 150 disc2))) (mul (raise 174 quot1) (mul (raise 6 Znext) (raise 258 parity2)))) (by decide) rfl
              · rcases zcut3 with zcut3|zcut3|zcut3|zcut3|zcut3|zcut3|zcut3|zcut3|zcut3|zcut3|zcut3|zcut3|zcut3|zcut3|zcut3|zcut3
                · exact finish 311 ⟨0,0,0,0,0,0,0,6304⟩ hu
                    (mul (mul (raise 783 h4) (mul (raise 226 h6) (raise 125 disc2))) (mul (mul (raise 261 quot1) (raise 38 Znext)) (mul (raise 470 parity2) (raise 227 zcut3)))) (by decide) rfl
                · exact finish 227 ⟨0,0,0,0,0,0,0,5470⟩ hu
                    (mul (mul (raise 683 h4) (mul (raise 101 h6) (raise 101 vgeneral))) (mul (mul (raise 133 disc2) (raise 93 quot1)) (mul (raise 248 parity2) (raise 205 zcut3)))) (by decide) rfl
                · exact finish 238 ⟨0,0,0,0,0,0,0,5572⟩ hu
                    (mul (mul (raise 874 h4) (mul (raise 104 vgeneral) (raise 162 disc2))) (mul (mul (raise 188 quot3) (raise 90 quot1)) (mul (raise 156 parity2) (raise 73 zcut3)))) (by decide) rfl
                · exact finish 157 ⟨0,0,3,0,389,0,0,2636⟩ hu
                    (mul (mul (raise 192 h4) (raise 436 h6)) (mul (raise 48 vgeneral) (mul (raise 102 disc2) (raise 66 zcut3)))) (by decide) rfl
                · exact finish 164 ⟨0,0,0,0,0,0,0,2950⟩ hu
                    (mul (mul (raise 632 h4) (mul (raise 110 disc2) (raise 272 quot3))) (mul (mul (raise 120 quot1) (raise 70 Znext)) (mul (raise 48 parity2) (raise 37 zcut3)))) (by decide) rfl
                · rcases Y0 with Y0|Y0|Y0|Y0|Y0|Y0|Y0|Y0|Y0|Y0|Y0|Y0|Y0|Y0|Y0|Y0|Y0|Y0|Y0|Y0
                  · exact finish 26 ⟨0,0,0,0,0,0,0,309⟩ hu
                      (mul (mul (raise 104 h4) (mul (raise 25 disc2) (raise 56 quot3))) (mul (mul (raise 16 quot1) (raise 16 Znext)) (mul (raise 11 zcut3) (raise 40 Y0)))) (by decide) rfl
                  · exact finish 23 ⟨0,0,0,0,111,0,0,50⟩ hu
                      (mul (mul (raise 42 h4) (mul (raise 45 h6) (raise 2 disc2))) (mul (raise 2 Znext) (mul (raise 10 parity2) (raise 42 Y0)))) (by decide) rfl
                  · exact finish 613 ⟨0,0,1191,0,1809,0,0,10396⟩ hu
                      (mul (mul (raise 1164 h4) (raise 46 disc2)) (mul (raise 64 Znext) (mul (raise 248 parity2) (raise 1164 Y0)))) (by decide) rfl
                  · exact finish 311 ⟨0,0,0,0,0,0,0,4488⟩ hu
                      (mul (mul (raise 1010 h4) (mul (raise 226 h6) (raise 125 disc2))) (mul (mul (raise 261 quot1) (raise 38 Znext)) (mul (raise 243 parity2) (raise 227 Y0)))) (by decide) rfl
                  · exact finish 13 ⟨0,0,0,0,23,0,0,272⟩ hu
                      (mul (mul (raise 30 h4) (mul (raise 13 h6) (raise 6 vgeneral))) (mul (raise 6 disc2) (mul (raise 12 parity2) (raise 6 Y0)))) (by decide) rfl
                  · exact finish 953 ⟨0,0,225,0,4721,0,0,0⟩ hu
                      (mul (mul (raise 1570 h6) (raise 22 disc2)) (mul (raise 172 Znext) (mul (raise 260 parity2) (raise 2112 Y0)))) (by decide) rfl
                  · exact finish 213 ⟨0,0,0,0,0,0,0,3070⟩ hu
                      (mul (mul (raise 677 h4) (mul (raise 74 h6) (raise 74 vgeneral))) (mul (mul (raise 67 disc2) (raise 127 quot1)) (mul (raise 202 parity2) (raise 205 Y0)))) (by decide) rfl
                  · exact finish 78 ⟨0,0,0,0,0,0,0,275⟩ hu
                      (mul (mul (raise 230 h4) (mul (raise 3 h6) (raise 17 vgeneral))) (mul (mul (raise 26 disc2) (raise 54 quot1)) (mul (raise 55 Znext) (raise 158 Y0)))) (by decide) rfl
                  · exact finish 953 ⟨0,0,225,0,4721,0,0,0⟩ hu
                      (mul (mul (raise 1570 h6) (raise 22 disc2)) (mul (raise 172 Znext) (mul (raise 260 parity2) (raise 2112 Y0)))) (by decide) rfl
                  · exact finish 37 ⟨0,0,0,0,101,0,0,328⟩ hu
                      (mul (mul (raise 72 h4) (mul (raise 33 h6) (raise 18 vgeneral))) (mul (raise 6 disc2) (mul (raise 28 parity2) (raise 58 Y0)))) (by decide) rfl
                  · exact finish 66 ⟨0,0,0,0,2,0,0,1363⟩ hu
                      (mul (mul (raise 189 h4) (mul (raise 22 h6) (raise 38 disc2))) (mul (raise 17 Znext) (mul (raise 43 parity2) (raise 63 Y0)))) (by decide) rfl
                  · exact finish 37 ⟨0,0,0,0,43,0,0,328⟩ hu
                      (mul (mul (raise 72 h4) (mul (raise 33 h6) (raise 18 vgeneral))) (mul (raise 6 disc2) (mul (raise 28 parity2) (raise 58 Y0)))) (by decide) rfl
                  · exact finish 41 ⟨0,0,21,0,73,0,0,412⟩ hu
                      (mul (mul (raise 60 h4) (raise 62 h6)) (mul (raise 6 disc2) (mul (raise 24 parity2) (raise 60 Y0)))) (by decide) rfl
                  · exact finish 37 ⟨0,0,0,0,159,0,0,328⟩ hu
                      (mul (mul (raise 72 h4) (mul (raise 33 h6) (raise 18 vgeneral))) (mul (raise 6 disc2) (mul (raise 28 parity2) (raise 58 Y0)))) (by decide) rfl
                  · exact finish 129 ⟨0,0,0,0,415,0,0,2042⟩ hu
                      (mul (mul (raise 252 h4) (mul (raise 155 h6) (raise 52 disc2))) (mul (raise 10 Znext) (mul (raise 92 parity2) (raise 126 Y0)))) (by decide) rfl
                  · exact finish 50 ⟨0,0,0,0,0,0,0,857⟩ hu
                      (mul (mul (raise 192 h4) (mul (raise 29 disc2) (raise 48 quot3))) (mul (mul (raise 8 Znext) (raise 16 parity2)) (mul (raise 15 zcut3) (raise 48 Y0)))) (by decide) rfl
                  · exact finish 67 ⟨0,0,0,0,0,0,0,976⟩ hu
                      (mul (mul (raise 235 h4) (mul (raise 44 vgeneral) (raise 18 disc2))) (mul (mul (raise 29 quot3) (raise 10 quot1)) (mul (raise 66 parity2) (raise 73 Y0)))) (by decide) rfl
                  · exact finish 122 ⟨0,0,0,0,112,0,0,2218⟩ hu
                      (mul (mul (raise 315 h4) (mul (raise 119 h6) (raise 57 vgeneral))) (mul (raise 48 disc2) (mul (raise 108 parity2) (raise 87 Y0)))) (by decide) rfl
                  · exact finish 946 ⟨0,0,0,0,0,0,0,13510⟩ hu
                      (mul (mul (raise 2835 h4) (mul (raise 513 h6) (raise 343 disc2))) (mul (mul (raise 945 quot1) (raise 28 Znext)) (mul (raise 872 parity2) (raise 681 Y0)))) (by decide) rfl
                  · exact finish 61 ⟨0,0,0,0,143,0,0,1080⟩ hu
                      (mul (mul (raise 172 h4) (mul (raise 45 h6) (raise 14 vgeneral))) (mul (raise 24 disc2) (mul (raise 54 parity2) (raise 58 Y0)))) (by decide) rfl
                · exact finish 443 ⟨0,0,0,0,0,0,0,10987⟩ hu
                    (mul (mul (raise 1772 h4) (mul (raise 317 vgeneral) (raise 391 disc2))) (mul (mul (raise 405 quot3) (raise 33 quot1)) (mul (raise 223 Znext) (raise 154 zcut3)))) (by decide) rfl
                · exact finish 202 ⟨0,0,0,0,0,0,0,3617⟩ hu
                    (mul (mul (raise 751 h4) (mul (raise 3 vgeneral) (raise 124 disc2))) (mul (mul (raise 289 quot3) (raise 150 quot1)) (mul (raise 114 parity2) (raise 73 zcut3)))) (by decide) rfl
                · exact finish 102 ⟨0,0,0,0,68,0,0,1601⟩ hu
                    (mul (mul (raise 180 h4) (mul (raise 228 h6) (raise 71 disc2))) (mul (raise 60 quot1) (mul (raise 8 Znext) (raise 43 zcut3)))) (by decide) rfl
                · exact finish 56 ⟨0,0,0,0,0,0,0,1514⟩ hu
                    (mul (mul (raise 221 h4) (mul (raise 2 h6) (raise 45 vgeneral))) (mul (mul (raise 50 disc2) (raise 41 quot3)) (mul (raise 2 parity2) (raise 21 zcut3)))) (by decide) rfl
                · exact finish 544 ⟨0,0,0,0,119,0,0,9929⟩ hu
                    (mul (mul (raise 1089 h4) (mul (raise 1087 h6) (raise 393 disc2))) (mul (raise 363 quot1) (mul (raise 57 Znext) (raise 129 zcut3)))) (by decide) rfl
                · exact finish 713 ⟨0,0,0,0,0,0,0,13175⟩ hu
                    (mul (mul (raise 2763 h4) (mul (raise 485 disc2) (raise 1206 quot3))) (mul (mul (raise 519 quot1) (raise 275 Znext)) (mul (raise 178 parity2) (raise 111 zcut3)))) (by decide) rfl
                · rcases Y0 with Y0|Y0|Y0|Y0|Y0|Y0|Y0|Y0|Y0|Y0|Y0|Y0|Y0|Y0|Y0|Y0|Y0|Y0|Y0|Y0
                  · exact finish 43 ⟨0,0,0,0,0,0,0,701⟩ hu
                      (mul (mul (raise 172 h4) (mul (raise 35 disc2) (raise 85 quot3))) (mul (mul (raise 29 quot1) (raise 18 Znext)) (mul (raise 11 zcut3) (raise 23 Y0)))) (by decide) rfl
                  · exact finish 23 ⟨0,0,0,0,111,0,0,50⟩ hu
                      (mul (mul (raise 42 h4) (mul (raise 45 h6) (raise 2 disc2))) (mul (raise 2 Znext) (mul (raise 10 parity2) (raise 42 Y0)))) (by decide) rfl
                  · exact finish 613 ⟨0,0,1191,0,1809,0,0,10396⟩ hu
                      (mul (mul (raise 1164 h4) (raise 46 disc2)) (mul (raise 64 Znext) (mul (raise 248 parity2) (raise 1164 Y0)))) (by decide) rfl
                  · exact finish 311 ⟨0,0,0,0,0,0,0,4488⟩ hu
                      (mul (mul (raise 1010 h4) (mul (raise 226 h6) (raise 125 disc2))) (mul (mul (raise 261 quot1) (raise 38 Znext)) (mul (raise 243 parity2) (raise 227 Y0)))) (by decide) rfl
                  · exact finish 13 ⟨0,0,0,0,23,0,0,272⟩ hu
                      (mul (mul (raise 30 h4) (mul (raise 13 h6) (raise 6 vgeneral))) (mul (raise 6 disc2) (mul (raise 12 parity2) (raise 6 Y0)))) (by decide) rfl
                  · exact finish 953 ⟨0,0,225,0,4721,0,0,0⟩ hu
                      (mul (mul (raise 1570 h6) (raise 22 disc2)) (mul (raise 172 Znext) (mul (raise 260 parity2) (raise 2112 Y0)))) (by decide) rfl
                  · exact finish 213 ⟨0,0,0,0,0,0,0,3070⟩ hu
                      (mul (mul (raise 677 h4) (mul (raise 74 h6) (raise 74 vgeneral))) (mul (mul (raise 67 disc2) (raise 127 quot1)) (mul (raise 202 parity2) (raise 205 Y0)))) (by decide) rfl
                  · exact finish 78 ⟨0,0,0,0,0,0,0,275⟩ hu
                      (mul (mul (raise 230 h4) (mul (raise 3 h6) (raise 17 vgeneral))) (mul (mul (raise 26 disc2) (raise 54 quot1)) (mul (raise 55 Znext) (raise 158 Y0)))) (by decide) rfl
                  · exact finish 953 ⟨0,0,225,0,4721,0,0,0⟩ hu
                      (mul (mul (raise 1570 h6) (raise 22 disc2)) (mul (raise 172 Znext) (mul (raise 260 parity2) (raise 2112 Y0)))) (by decide) rfl
                  · exact finish 37 ⟨0,0,0,0,101,0,0,328⟩ hu
                      (mul (mul (raise 72 h4) (mul (raise 33 h6) (raise 18 vgeneral))) (mul (raise 6 disc2) (mul (raise 28 parity2) (raise 58 Y0)))) (by decide) rfl
                  · exact finish 66 ⟨0,0,0,0,2,0,0,1363⟩ hu
                      (mul (mul (raise 189 h4) (mul (raise 22 h6) (raise 38 disc2))) (mul (raise 17 Znext) (mul (raise 43 parity2) (raise 63 Y0)))) (by decide) rfl
                  · exact finish 37 ⟨0,0,0,0,43,0,0,328⟩ hu
                      (mul (mul (raise 72 h4) (mul (raise 33 h6) (raise 18 vgeneral))) (mul (raise 6 disc2) (mul (raise 28 parity2) (raise 58 Y0)))) (by decide) rfl
                  · exact finish 41 ⟨0,0,21,0,73,0,0,412⟩ hu
                      (mul (mul (raise 60 h4) (raise 62 h6)) (mul (raise 6 disc2) (mul (raise 24 parity2) (raise 60 Y0)))) (by decide) rfl
                  · exact finish 37 ⟨0,0,0,0,159,0,0,328⟩ hu
                      (mul (mul (raise 72 h4) (mul (raise 33 h6) (raise 18 vgeneral))) (mul (raise 6 disc2) (mul (raise 28 parity2) (raise 58 Y0)))) (by decide) rfl
                  · exact finish 129 ⟨0,0,0,0,415,0,0,2042⟩ hu
                      (mul (mul (raise 252 h4) (mul (raise 155 h6) (raise 52 disc2))) (mul (raise 10 Znext) (mul (raise 92 parity2) (raise 126 Y0)))) (by decide) rfl
                  · exact finish 52 ⟨0,0,0,0,0,0,0,943⟩ hu
                      (mul (mul (raise 195 h4) (mul (raise 28 disc2) (raise 42 quot3))) (mul (mul (raise 7 Znext) (raise 26 parity2)) (mul (raise 6 zcut3) (raise 51 Y0)))) (by decide) rfl
                  · exact finish 67 ⟨0,0,0,0,0,0,0,976⟩ hu
                      (mul (mul (raise 235 h4) (mul (raise 44 vgeneral) (raise 18 disc2))) (mul (mul (raise 29 quot3) (raise 10 quot1)) (mul (raise 66 parity2) (raise 73 Y0)))) (by decide) rfl
                  · exact finish 366 ⟨0,0,0,0,0,0,0,5870⟩ hu
                      (mul (mul (raise 889 h4) (mul (raise 413 h6) (raise 3 vgeneral))) (mul (mul (raise 144 disc2) (raise 224 quot1)) (mul (raise 324 parity2) (raise 205 Y0)))) (by decide) rfl
                  · exact finish 946 ⟨0,0,0,0,0,0,0,13510⟩ hu
                      (mul (mul (raise 2835 h4) (mul (raise 513 h6) (raise 343 disc2))) (mul (mul (raise 945 quot1) (raise 28 Znext)) (mul (raise 872 parity2) (raise 681 Y0)))) (by decide) rfl
                  · exact finish 61 ⟨0,0,0,0,143,0,0,1080⟩ hu
                      (mul (mul (raise 172 h4) (mul (raise 45 h6) (raise 14 vgeneral))) (mul (raise 24 disc2) (mul (raise 54 parity2) (raise 58 Y0)))) (by decide) rfl
                · exact finish 349 ⟨0,0,0,0,0,0,0,8076⟩ hu
                    (mul (mul (raise 1396 h4) (mul (raise 167 vgeneral) (raise 291 disc2))) (mul (mul (raise 431 quot3) (raise 99 quot1)) (mul (raise 151 Znext) (raise 77 zcut3)))) (by decide) rfl
                · exact finish 19 ⟨0,0,0,0,0,0,0,388⟩ hu
                    (mul (mul (raise 76 h4) (mul (raise 5 vgeneral) (raise 15 disc2))) (mul (mul (raise 29 quot3) (raise 9 quot1)) (mul Znext (raise 7 zcut3)))) (by decide) rfl
                · exact finish 850 ⟨0,0,0,0,0,0,0,15292⟩ hu
                    (mul (mul (raise 2219 h4) (mul (raise 1181 h6) (raise 625 disc2))) (mul (mul (raise 419 quot3) (raise 600 quot1)) (mul (raise 149 Znext) (raise 207 zcut3)))) (by decide) rfl
              · exact finish 32 ⟨0,0,0,0,0,0,0,648⟩ hu
                  (mul (mul (raise 128 h4) (mul (raise 4 vgeneral) (raise 37 z2))) (mul (mul (raise 17 disc2) (raise 46 quot3)) (mul (raise 22 quot1) (raise 25 parity2)))) (by decide) rfl
              · exact finish 23 ⟨0,0,1,0,27,0,0,556⟩ hu
                  (mul (mul (raise 64 h4) (raise 28 h6)) (mul (raise 16 vgeneral) (mul (raise 12 disc2) (raise 22 parity2)))) (by decide) rfl
              · exact finish 32 ⟨0,0,0,0,0,0,0,648⟩ hu
                  (mul (mul (raise 128 h4) (mul (raise 4 vgeneral) (raise 37 z2))) (mul (mul (raise 17 disc2) (raise 46 quot3)) (mul (raise 22 quot1) (raise 25 parity2)))) (by decide) rfl
              · exact finish 250 ⟨0,0,0,0,0,0,0,6745⟩ hu
                  (mul (mul (raise 989 h4) (mul (raise 11 h6) (raise 222 vgeneral))) (mul (mul (raise 181 disc2) (raise 101 quot3)) (mul (raise 107 Znext) (raise 165 parity2)))) (by decide) rfl
            · exact finish 61 ⟨0,0,0,0,0,0,0,1322⟩ hu
                (mul (mul (raise 205 h4) (mul (raise 39 h6) (raise 30 disc2))) (mul (mul (raise 101 z2r) (raise 58 quot3)) (mul (raise 49 quot1) (raise 41 Znext)))) (by decide) rfl
          · exact finish 12 ⟨0,0,0,0,0,0,0,60⟩ hu
              (mul (mul (raise 48 h4) (mul (raise 3 vgeneral) (raise 34 z2))) (mul (mul disc2 (raise 16 z2r)) (mul (raise 36 quot3) (raise 23 quot1)))) (by decide) rfl
        · rcases gapParity with gapParity|gapParity|gapParity|gapParity|gapParity|gapParity|gapParity
          · exact finish 3 ⟨0,0,0,0,13,0,0,41⟩ hu
              (mul (mul (raise 5 z2) (raise 3 z2r)) (mul (raise 2 quot3) (raise 8 gapParity))) (by decide) rfl
          · exact finish 16 ⟨0,0,0,0,9,0,0,174⟩ hu
              (mul (mul (raise 36 h4) (mul (raise 9 vgeneral) (raise 42 z2))) (mul (raise 3 disc2) (mul (raise 29 quot3) (raise 28 gapParity)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,5,0,0,15⟩ hu
              (mul (mul (raise 2 h6) z2) (mul z2r (raise 2 gapParity))) (by decide) rfl
          · exact finish 29 ⟨0,0,0,0,19,0,0,604⟩ hu
              (mul (mul (raise 108 h4) (mul (raise 8 h6) (raise 27 vgeneral))) (mul (raise 69 z2) (mul (raise 9 disc2) (raise 57 gapParity)))) (by decide) rfl
          · rcases Znext with Znext|Znext|Znext|Znext
            · exact finish 9 ⟨0,0,0,0,0,0,0,242⟩ hu
                (mul (mul (raise 32 h4) (mul (raise 8 vgeneral) (raise 17 z2))) (mul (mul (raise 26 z2r) (raise 13 quot3)) (mul (raise 8 gapParity) Znext))) (by decide) rfl
            · exact finish 7 ⟨0,0,0,0,27,0,0,124⟩ hu
                (mul (mul (raise 8 h4) (mul (raise 11 h6) (raise 2 vgeneral))) (mul (raise 10 z2) (mul (raise 18 gapParity) (raise 16 Znext)))) (by decide) rfl
            · exact finish 51 ⟨0,0,0,0,51,0,0,1175⟩ hu
                (mul (mul (raise 148 h4) (mul (raise 37 vgeneral) (raise 10 disc2))) (mul (raise 36 quot3) (mul (raise 112 gapParity) (raise 35 Znext)))) (by decide) rfl
            · exact finish 29 ⟨0,0,0,0,1,0,0,283⟩ hu
                (mul (mul (raise 60 h4) (mul (raise 56 h6) (raise 15 vgeneral))) (mul (raise 12 disc2) (mul (raise 60 quot3) (raise 21 Znext)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,5,0,0,13⟩ hu
              (mul (mul (raise 2 h6) z2) (mul z2r (raise 2 gapParity))) (by decide) rfl
          · exact finish 16 ⟨0,0,3,0,56,0,0,182⟩ hu
              (mul (mul (raise 24 h4) (raise 19 h6)) (mul (raise 6 vgeneral) (mul (raise 24 z2) (raise 42 gapParity)))) (by decide) rfl
        · exact finish 13 ⟨0,0,0,0,35,0,0,311⟩ hu
            (mul (mul (raise 36 h4) (mul (raise 16 h6) (raise 27 z2))) (mul (raise 6 disc2) (mul (raise 21 z2r) (raise 18 quot3)))) (by decide) rfl
        · exact finish 13 ⟨0,0,0,0,17,0,0,185⟩ hu
            (mul (mul (raise 18 h4) (mul (raise 34 h6) (raise 27 z2))) (mul (raise 6 disc2) (mul (raise 3 z2r) (raise 18 quot3)))) (by decide) rfl
        · rcases gapParity with gapParity|gapParity|gapParity|gapParity|gapParity|gapParity|gapParity
          · rcases Znext with Znext|Znext|Znext|Znext
            · exact finish 3 ⟨0,0,0,0,15,0,0,55⟩ hu
                (mul (mul (raise 9 z2) (raise 5 z2r)) (mul (raise 8 gapParity) (raise 2 Znext))) (by decide) rfl
            · exact finish 6 ⟨0,0,0,0,28,0,0,98⟩ hu
                (mul (mul (raise 11 z2) disc2) (mul (raise 4 z2r) (mul (raise 16 gapParity) (raise 3 Znext)))) (by decide) rfl
            · exact finish 27 ⟨0,0,0,0,15,0,0,563⟩ hu
                (mul (mul (raise 63 h4) (mul (raise 41 z2) (raise 18 disc2))) (mul (raise 21 quot3) (mul (raise 30 gapParity) (raise 11 Znext)))) (by decide) rfl
            · exact finish 147 ⟨0,0,13,0,707,0,0,2420⟩ hu
                (mul (mul (raise 14 disc2) (raise 148 z2r)) (mul (raise 392 gapParity) (raise 68 Znext))) (by decide) rfl
          · rcases Znext with Znext|Znext|Znext|Znext
            · exact finish 14 ⟨0,0,0,0,0,0,0,355⟩ hu
                (mul (mul (raise 45 h4) (mul (raise 48 z2) (raise 5 disc2))) (mul (mul (raise 31 z2r) (raise 15 quot3)) (mul (raise 11 gapParity) (raise 8 Znext)))) (by decide) rfl
            · exact finish 10 ⟨0,0,0,0,8,0,0,174⟩ hu
                (mul (mul (raise 24 h4) (mul (raise 27 z2) (raise 5 disc2))) (mul (raise 8 quot3) (mul (raise 16 gapParity) (raise 7 Znext)))) (by decide) rfl
            · rcases parity2 with parity2|parity2|parity2|parity2|parity2|parity2|parity2|parity2|parity2|parity2
              · exact finish 102 ⟨0,0,0,0,0,0,0,1993⟩ hu
                  (mul (mul (raise 288 h4) (mul (raise 301 z2) (raise 63 disc2))) (mul (mul (raise 96 quot3) (raise 120 gapParity)) (mul (raise 31 Znext) (raise 45 parity2)))) (by decide) rfl
              · exact finish 102 ⟨0,0,0,0,0,0,0,1978⟩ hu
                  (mul (mul (raise 288 h4) (mul (raise 241 z2) (raise 63 disc2))) (mul (mul (raise 96 quot3) (raise 120 gapParity)) (mul (raise 16 Znext) (raise 45 parity2)))) (by decide) rfl
              · exact finish 78 ⟨0,0,0,0,76,0,0,1579⟩ hu
                  (mul (mul (raise 180 h4) (mul (raise 37 disc2) (raise 60 quot3))) (mul (raise 73 gapParity) (mul (raise 17 Znext) (raise 59 parity2)))) (by decide) rfl
              · exact finish 165 ⟨0,0,13,0,73,0,0,4880⟩ hu
                  (mul (mul (raise 552 h4) (raise 138 vgeneral)) (mul (raise 100 disc2) (mul (raise 14 gapParity) (raise 188 parity2)))) (by decide) rfl
              · exact finish 108 ⟨0,0,35,0,258,0,0,2314⟩ hu
                  (mul (mul (raise 228 h4) (raise 57 vgeneral)) (mul (raise 27 disc2) (mul (raise 157 gapParity) (raise 94 parity2)))) (by decide) rfl
              · rcases zcut3 with zcut3|zcut3|zcut3|zcut3|zcut3|zcut3|zcut3|zcut3|zcut3|zcut3|zcut3|zcut3|zcut3|zcut3|zcut3|zcut3
                · exact finish 83 ⟨0,0,0,0,121,0,0,1506⟩ hu
                    (mul (mul (raise 189 h4) (mul (raise 21 disc2) (raise 63 quot3))) (mul (raise 90 gapParity) (mul (raise 106 parity2) (raise 29 zcut3)))) (by decide) rfl
                · exact finish 107 ⟨0,0,0,0,91,0,0,2040⟩ hu
                    (mul (mul (raise 273 h4) (mul (raise 40 disc2) (raise 91 quot3))) (mul (raise 101 gapParity) (mul (raise 108 parity2) (raise 29 zcut3)))) (by decide) rfl
                · exact finish 262 ⟨0,0,0,0,122,0,0,5148⟩ hu
                    (mul (mul (raise 714 h4) (mul (raise 118 disc2) (raise 238 quot3))) (mul (raise 224 gapParity) (mul (raise 220 parity2) (raise 29 zcut3)))) (by decide) rfl
                · exact finish 217 ⟨0,0,143,0,521,0,0,3860⟩ hu
                    (mul (mul (raise 432 h4) (raise 108 vgeneral)) (mul (raise 66 disc2) (mul (raise 436 gapParity) (raise 94 zcut3)))) (by decide) rfl
                · exact finish 156 ⟨0,0,0,0,152,0,0,2450⟩ hu
                    (mul (mul (raise 360 h4) (mul (raise 74 disc2) (raise 120 quot3))) (mul (raise 264 gapParity) (mul (raise 34 Znext) (raise 59 zcut3)))) (by decide) rfl
                · exact finish 122 ⟨0,0,0,0,16,0,0,2149⟩ hu
                    (mul (mul (raise 336 h4) (mul (raise 73 disc2) (raise 112 quot3))) (mul (raise 152 gapParity) (mul (raise 16 Znext) (raise 59 zcut3)))) (by decide) rfl
                · exact finish 87 ⟨0,0,0,0,207,0,0,1245⟩ hu
                    (mul (mul (raise 149 h4) (mul (raise 20 vgeneral) (raise 28 disc2))) (mul (raise 23 quot3) (mul (raise 199 gapParity) (raise 41 zcut3)))) (by decide) rfl
                · exact finish 155 ⟨0,0,0,0,31,0,0,3021⟩ hu
                    (mul (mul (raise 441 h4) (mul (raise 78 disc2) (raise 147 quot3))) (mul (raise 123 gapParity) (mul (raise 112 parity2) (raise 29 zcut3)))) (by decide) rfl
                · exact finish 101 ⟨0,0,41,0,223,0,0,1721⟩ hu
                    (mul (mul (raise 208 h4) (raise 52 vgeneral)) (mul (raise 37 disc2) (mul (raise 196 gapParity) (raise 47 zcut3)))) (by decide) rfl
                · exact finish 301 ⟨0,0,0,0,153,0,0,5878⟩ hu
                    (mul (mul (raise 807 h4) (mul (raise 138 disc2) (raise 269 quot3))) (mul (raise 289 gapParity) (mul (raise 216 parity2) (raise 29 zcut3)))) (by decide) rfl
                · exact finish 15 ⟨0,0,5,0,31,0,0,292⟩ hu
                    (mul (mul (raise 32 h4) (raise 8 vgeneral)) (mul (raise 6 disc2) (mul (raise 28 gapParity) (raise 4 zcut3)))) (by decide) rfl
                · exact finish 245 ⟨0,0,0,0,213,0,0,4142⟩ hu
                    (mul (mul (raise 579 h4) (mul (raise 120 disc2) (raise 193 quot3))) (mul (raise 401 gapParity) (mul (raise 36 Znext) (raise 59 zcut3)))) (by decide) rfl
                · exact finish 211 ⟨0,0,0,0,77,0,0,3841⟩ hu
                    (mul (mul (raise 555 h4) (mul (raise 119 disc2) (raise 185 quot3))) (mul (raise 289 gapParity) (mul (raise 18 Znext) (raise 59 zcut3)))) (by decide) rfl
                · exact finish 148 ⟨0,0,0,0,256,0,0,2371⟩ hu
                    (mul (mul (raise 294 h4) (mul (raise 18 vgeneral) (raise 58 disc2))) (mul (raise 74 quot3) (mul (raise 298 gapParity) (raise 41 zcut3)))) (by decide) rfl
                · exact finish 194 ⟨0,0,0,0,62,0,0,3751⟩ hu
                    (mul (mul (raise 534 h4) (mul (raise 98 disc2) (raise 178 quot3))) (mul (raise 188 gapParity) (mul (raise 108 parity2) (raise 29 zcut3)))) (by decide) rfl
                · exact finish 675 ⟨0,0,113,0,1307,0,0,12888⟩ hu
                    (mul (mul (raise 1472 h4) (raise 368 vgeneral)) (mul (raise 298 disc2) (mul (raise 1228 gapParity) (raise 188 zcut3)))) (by decide) rfl
              · exact finish 2 ⟨0,0,0,0,0,0,0,40⟩ hu
                  (mul (mul (raise 6 h4) (mul (raise 3 z2) disc2)) (mul (raise 2 quot3) (mul (raise 2 gapParity) parity2))) (by decide) rfl
              · exact finish 97 ⟨0,0,31,0,109,0,0,2396⟩ hu
                  (mul (mul (raise 304 h4) (raise 76 vgeneral)) (mul (raise 36 disc2) (mul (raise 84 gapParity) (raise 94 parity2)))) (by decide) rfl
              · exact finish 2 ⟨0,0,0,0,0,0,0,40⟩ hu
                  (mul (mul (raise 6 h4) (mul (raise 3 z2) disc2)) (mul (raise 2 quot3) (mul (raise 2 gapParity) parity2))) (by decide) rfl
              · exact finish 47 ⟨0,0,0,0,109,0,0,838⟩ hu
                  (mul (mul (raise 105 h4) (mul (raise 24 vgeneral) (raise 9 disc2))) (mul (raise 3 quot3) (mul (raise 83 gapParity) (raise 41 parity2)))) (by decide) rfl
            · exact finish 57 ⟨0,0,0,0,113,0,0,991⟩ hu
                (mul (mul (raise 116 h4) (mul (raise 23 vgeneral) (raise 24 disc2))) (mul (raise 8 quot3) (mul (raise 112 gapParity) (raise 41 Znext)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,5,0,0,15⟩ hu
              (mul (mul (raise 2 h6) z2) (mul z2r (raise 2 gapParity))) (by decide) rfl
          · exact finish 26 ⟨0,0,0,0,4,0,0,400⟩ hu
              (mul (mul (raise 81 h4) (mul (raise 23 h6) (raise 60 z2))) (mul (raise 9 disc2) (mul (raise 27 quot3) (raise 39 gapParity)))) (by decide) rfl
          · rcases Znext with Znext|Znext|Znext|Znext
            · exact finish 7 ⟨0,0,0,0,3,0,0,211⟩ hu
                (mul (mul (raise 24 h4) (mul (raise 13 z2) (raise 25 z2r))) (mul (raise 8 quot3) (mul (raise 8 gapParity) (raise 2 Znext)))) (by decide) rfl
            · exact finish 17 ⟨0,0,0,0,61,0,0,268⟩ hu
                (mul (mul (raise 18 h4) (mul (raise 29 h6) (raise 24 z2))) (mul (raise 6 quot3) (mul (raise 42 gapParity) (raise 36 Znext)))) (by decide) rfl
            · exact finish 125 ⟨0,0,0,0,97,0,0,2728⟩ hu
                (mul (mul (raise 342 h4) (mul (raise 29 h6) (raise 36 disc2))) (mul (raise 114 quot3) (mul (raise 258 gapParity) (raise 84 Znext)))) (by decide) rfl
            · exact finish 84 ⟨0,0,0,0,0,0,0,2102⟩ hu
                (mul (mul (raise 261 h4) (mul (raise 62 h6) (raise 36 disc2))) (mul (mul (raise 171 z2r) (raise 87 quot3)) (mul (raise 26 gapParity) (raise 47 Znext)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,5,0,0,13⟩ hu
              (mul (mul (raise 2 h6) z2) (mul z2r (raise 2 gapParity))) (by decide) rfl
          · exact finish 16 ⟨0,0,3,0,56,0,0,182⟩ hu
              (mul (mul (raise 24 h4) (raise 19 h6)) (mul (raise 6 vgeneral) (mul (raise 24 z2) (raise 42 gapParity)))) (by decide) rfl
    · rcases z2r with z2r|z2r
      · exact finish 1 ⟨0,0,0,0,5,0,0,2⟩ hu
          (mul h6 (raise 6 z2r)) (by decide) rfl
      · rcases gapParity with gapParity|gapParity|gapParity|gapParity|gapParity|gapParity|gapParity
        · rcases parity2 with parity2|parity2|parity2|parity2|parity2|parity2|parity2|parity2|parity2|parity2
          · exact finish 24 ⟨0,0,0,0,0,0,0,1010⟩ hu
              (mul (mul (raise 15 h3) (mul (raise 60 h4) (raise 57 z2))) (mul (mul (raise 15 disc2) (raise 40 z2r)) (mul (raise 4 gapParity) parity2))) (by decide) rfl
          · exact finish 3 ⟨0,0,0,0,15,0,0,59⟩ hu
              (mul (mul (raise 2 h3) (raise 5 z2)) (mul z2r (mul (raise 8 gapParity) (raise 2 parity2)))) (by decide) rfl
          · exact finish 10 ⟨0,0,0,0,34,0,0,264⟩ hu
              (mul (mul (raise 2 h3) (mul (raise 8 h4) (raise 2 disc2))) (mul (raise 12 z2r) (mul (raise 14 gapParity) (raise 7 parity2)))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,10,0,0,38⟩ hu
              (mul (mul h3 z2) (mul (raise 5 gapParity) parity2)) (by decide) rfl
          · exact finish 13 ⟨2,0,3,0,65,0,0,220⟩ hu
              (mul (raise 8 z2r) (mul (raise 32 gapParity) (raise 8 parity2))) (by decide) rfl
          · exact finish 8 ⟨0,0,0,0,16,0,0,242⟩ hu
              (mul (mul (raise 3 h3) (mul (raise 12 h4) (raise 3 disc2))) (mul (raise 4 z2r) (mul (raise 7 gapParity) (raise 7 parity2)))) (by decide) rfl
          · exact finish 12 ⟨0,0,0,0,36,0,0,324⟩ hu
              (mul (mul (raise 8 h3) (mul (raise 12 h4) (raise 13 z2))) (mul (raise 3 disc2) (mul (raise 20 gapParity) (raise 5 parity2)))) (by decide) rfl
          · exact finish 3 ⟨0,0,1,0,15,0,0,44⟩ hu
              (mul (raise 8 gapParity) (raise 2 parity2)) (by decide) rfl
          · exact finish 12 ⟨0,0,0,0,36,0,0,324⟩ hu
              (mul (mul (raise 8 h3) (mul (raise 12 h4) (raise 13 z2))) (mul (raise 3 disc2) (mul (raise 20 gapParity) (raise 5 parity2)))) (by decide) rfl
          · exact finish 5 ⟨0,0,0,0,25,0,0,73⟩ hu
              (mul (mul (raise 2 h6) (raise 3 z2r)) (mul (raise 12 gapParity) (raise 3 parity2))) (by decide) rfl
        · rcases parity2 with parity2|parity2|parity2|parity2|parity2|parity2|parity2|parity2|parity2|parity2
          · exact finish 8 ⟨0,0,0,0,0,0,0,330⟩ hu
              (mul (mul (raise 5 h3) (mul (raise 20 h4) (raise 21 z2))) (mul (mul (raise 5 disc2) (raise 12 z2r)) (mul (raise 2 gapParity) parity2))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,2,0,0,70⟩ hu
              (mul (mul (raise 2 h3) (mul (raise 4 h4) (raise 5 z2))) (mul disc2 (mul (raise 2 gapParity) parity2))) (by decide) rfl
          · exact finish 8 ⟨0,0,0,0,16,0,0,242⟩ hu
              (mul (mul (raise 3 h3) (mul (raise 12 h4) (raise 3 disc2))) (mul (raise 4 z2r) (mul (raise 7 gapParity) (raise 7 parity2)))) (by decide) rfl
          · exact finish 18 ⟨0,0,0,0,2,0,0,734⟩ hu
              (mul (mul (raise 13 h3) (mul (raise 44 h4) (raise 5 h5))) (mul (raise 13 z2) (mul (raise 11 disc2) (raise 12 parity2)))) (by decide) rfl
          · exact finish 11 ⟨0,0,7,0,15,0,0,326⟩ hu
              (mul (mul h3 (raise 20 h4)) (mul (raise 5 disc2) (mul (raise 9 gapParity) (raise 10 parity2)))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,2,0,0,66⟩ hu
              (mul (mul h3 (raise 4 h4)) (mul disc2 (mul gapParity (raise 2 parity2)))) (by decide) rfl
          · exact finish 40 ⟨0,0,0,0,0,0,0,1592⟩ hu
              (mul (mul (raise 34 h3) (mul (raise 100 h4) (raise 4 h5))) (mul (mul (raise 61 z2) (raise 25 disc2)) (mul (raise 10 gapParity) (raise 17 parity2)))) (by decide) rfl
          · exact finish 56 ⟨0,0,32,0,0,0,0,1996⟩ hu
              (mul (mul (raise 16 h3) (mul (raise 140 h4) (raise 30 z2))) (mul (raise 35 disc2) (mul (raise 14 gapParity) (raise 45 parity2)))) (by decide) rfl
          · exact finish 40 ⟨0,0,0,0,0,0,0,1592⟩ hu
              (mul (mul (raise 34 h3) (mul (raise 100 h4) (raise 4 h5))) (mul (mul (raise 61 z2) (raise 25 disc2)) (mul (raise 10 gapParity) (raise 17 parity2)))) (by decide) rfl
          · exact finish 13 ⟨0,0,3,0,17,0,0,332⟩ hu
              (mul (mul (raise 24 h4) (raise 4 h6)) (mul (raise 6 disc2) (mul (raise 12 gapParity) (raise 12 parity2)))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,5,0,0,15⟩ hu
            (mul (mul (raise 2 h6) z2) (mul z2r (raise 2 gapParity))) (by decide) rfl
        · exact finish 8 ⟨0,0,0,0,0,0,0,252⟩ hu
            (mul (mul h3 (mul (raise 20 h4) (raise 2 h5))) (mul (mul (raise 2 h6) (raise 19 z2)) (mul (raise 5 disc2) (raise 9 gapParity)))) (by decide) rfl
        · exact finish 10 ⟨0,0,0,0,2,0,0,383⟩ hu
            (mul (mul (raise 24 h4) (mul h6 (raise 21 z2))) (mul (raise 6 disc2) (mul (raise 21 z2r) (raise 6 gapParity)))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,5,0,0,13⟩ hu
            (mul (mul (raise 2 h6) z2) (mul z2r (raise 2 gapParity))) (by decide) rfl
        · exact finish 37 ⟨0,0,0,0,89,0,0,710⟩ hu
            (mul (mul (raise 48 h4) (mul (raise 6 h5) (raise 43 h6))) (mul (raise 66 z2) (mul (raise 12 disc2) (raise 66 gapParity)))) (by decide) rfl
  · exact finish 1 ⟨0,0,0,0,1,0,0,48⟩ hu
      (mul (mul (raise 3 h3) (raise 4 h4)) (mul vgeneral (raise 2 z2))) (by decide) rfl

set_option maxHeartbeats 2500000 in
lemma v_last {a b W x m V H : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < W) (hx : 0 < x)
    (hm : 0 < m) (hv : 0 < V) (hh : 0 < H)
    (h3 : H*2^2 ≤ W)
    (h4 : b^2*V ≤ W*x*H)
    (h5 : x ≤ W^2)
    (h6 : b^2 ≤ a^2*W*2^8)
    (disc2 : a*H^4 ≤ W^2*x^2*m^2*2^12 ∨ a*b^4*H^4 ≤ W^2*x^2*m^8*V^4*2^12)
    (vgeneral : a^4*H ≤ m^4*V^4*2^6)
    (z2 : a*x ≤ W*H ∨ x^2 ≤ a^3*2^2)
    (z2r : b ≤ W*2^7 ∨ x*H ≤ a^3*2)
    (quot1 : a^3*H ≤ m^5*V^3*2^10 ∨ H ≤ a*m^2*2^10)
    (quot3 : H ≤ V*2^8 ∨ H ≤ a*m*2^8 ∨ a^2*H ≤ m*V^2*2^8 ∨ a*H ≤ m^2*V*2^8 ∨ a^3*H ≤ m^4*V^3*2^10)
    (zcut3 : W^2*H^2 ≤ x^3 ∨ W*x*H ≤ a^4*2^2 ∨ x^10 ≤ a^16*2^8 ∨ a^4*x^6 ≤ W^4*H^4*2^8 ∨ a^10*x^4 ≤ W^6*H^6*2^4 ∨ a*x^6 ≤ W^4*H^4*2^5 ∨ a^6*x^5 ≤ W^5*H^5*2^5 ∨ x^9 ≤ a^12*W*H*2^9 ∨ a^3*x^6 ≤ W^4*H^4*2^9 ∨ x^15 ≤ a^16*W^3*H^3*2^8 ∨ a^4*x^11 ≤ W^7*H^7*2^8 ∨ a^10*x^9 ≤ W^9*H^9*2^4 ∨ a*x^11 ≤ W^7*H^7*2^5 ∨ a^6*x^10 ≤ W^8*H^8*2^5 ∨ x^14 ≤ a^12*W^4*H^4*2^9 ∨ a^3*x^11 ≤ W^7*H^7*2^9)
    (Znext : W^2*H^2 ≤ x^3 ∨ W*x*H ≤ a^4*2^2 ∨ W*x^8*H ≤ a^16*2^5 ∨ a^2*x^4 ≤ W^3*H^3*2^3)
    (parity2 : W^2*H^2 ≤ x^3 ∨ W*x*H ≤ a^4*2^2 ∨ a^2*b^2*x^2 ≤ W^4*H^2*2^8 ∨ b*x^4 ≤ a^5*W^2*2^8 ∨ b*x^3 ≤ W^3*H*2^8 ∨ b*x^3 ≤ a*W^3*H*2^8 ∨ x^5*H ≤ a^8*W*2^8 ∨ x^4 ≤ a^3*W^2*2^8 ∨ x^5*H ≤ a^8*W*2^8 ∨ a*x^3 ≤ W^3*H*2^8)
    (gapParity : b^3 ≤ W^2*x*2^12 ∨ b^2*H ≤ a^3*W*2^12 ∨ a^2*b^2 ≤ W^2*x*2^10 ∨ x*H^2 ≤ a^4*2^10 ∨ a^3*b ≤ W^2*x*2^6 ∨ a^2*b^2 ≤ W^2*x*2^11 ∨ b*H ≤ a*W*2^11)
    (Y0 : a^3 ≤ x*H ∨ a^2*H ≤ W*V*2^16 ∨ b^2*H ≤ W*m*V*2^16 ∨ x*H^2 ≤ a*b*V*2^16 ∨ b*x*H^2 ≤ a^3*m*V*2^16 ∨ a^2*b^2 ≤ W^2*x*2^16 ∨ x*H^2 ≤ a^4*2^16 ∨ a^3*b ≤ W^2*x*2^16 ∨ a^2*b^2 ≤ W^2*x*2^16 ∨ b*H ≤ a*W*2^16 ∨ a^3*b*H ≤ W*m^4*V^3*2^16 ∨ b*H ≤ a*W*m*2^16 ∨ a*b*H ≤ W*m^2*V*2^16 ∨ b*m*H ≤ a*W*2^16 ∨ a^2*b*H ≤ W*m*V^2*2^16 ∨ x*H^2 ≤ m^4*V^3*2^16 ∨ x*H^2 ≤ a^4*m*2^16 ∨ x*H^2 ≤ a^2*m^2*V*2^16 ∨ x*m*H^2 ≤ a^4*2^16 ∨ x*H^2 ≤ a*m*V^2*2^16)
    : b^8 ≤ a^2*W^7*m^5*2^52 := by
  have hu : ∀ r, 0 < val ⟨a,b,W,x,m,V,H,2⟩ r := by
    intro r
    simp only [val]
    positivity
  have h := v_last_coeff hu
  simp only [cmp,val,pow_zero,pow_one,mul_one,one_mul] at h
  exact h h3 h4 h5 h6 disc2 vgeneral z2 z2r quot1 quot3 zcut3 Znext parity2 gapParity Y0

end PairBudget

end RedBOneOutsideHighValuationAux
