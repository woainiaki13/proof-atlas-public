import Conjectures.OddPerfect.RedBOneOutsideHighValuation.BCCases2

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace AtBC

namespace stage1020
open PairBudget

private structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩
  v1 : cmp u ⟨0,0,1,0,0,0,0,1⟩ ⟨2,0,0,0,0,0,0,0⟩
  v2 : cmp u ⟨1,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩
  v4 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,0,0,1,0⟩
  v5 : cmp u ⟨9,0,0,0,0,0,0,33⟩ ⟨0,0,7,0,0,0,0,0⟩
  v7 : cmp u ⟨0,0,0,0,0,0,0,2⟩ ⟨0,0,0,0,0,1,0,0⟩
  v8 : cmp u ⟨0,4,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,4⟩
  v9 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,1,0,0,0,0⟩
  v10 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩
  v12 : cmp u ⟨0,2,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩
  v15 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,0,3,0,0,0,0⟩
  v16 : cmp u ⟨0,0,0,13,0,0,0,0⟩ ⟨0,16,0,0,0,6,0,48⟩
  v17 : cmp u ⟨0,0,0,2,1,0,0,0⟩ ⟨0,6,0,0,0,2,0,11⟩
  c1 : cmp u ⟨0,1,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,3⟩ ∨
    cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,2,0,0,0,1,0,3⟩
  c2 : cmp u ⟨0,4,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
    cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,3,0,0,0,2,0,6⟩
  c3 : cmp u ⟨0,4,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,10⟩ ∨
    cmp u ⟨0,0,0,0,2,0,0,0⟩ ⟨0,6,0,0,0,3,0,10⟩
  c4 : cmp u ⟨0,8,0,2,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,10⟩ ∨
    cmp u ⟨0,0,0,2,1,0,0,0⟩ ⟨0,4,0,0,0,4,0,10⟩
  c7 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,3,0,0,0,1,0,3⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨1,1,0,0,0,0,1,3⟩ ∨
    cmp u ⟨1,0,2,1,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,3⟩ ∨
    cmp u ⟨1,0,2,1,0,0,0,0⟩ ⟨1,1,0,0,0,0,1,3⟩
  c9 : cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,4⟩ ∨
    cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨0,1,0,0,0,1,0,4⟩ ∨
    cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨3,0,0,0,0,1,0,4⟩
  c14 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨2,2,0,0,0,1,0,5⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨3,1,0,0,0,0,1,5⟩ ∨
    cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨2,2,0,0,0,1,0,5⟩ ∨
    cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨3,1,0,0,0,0,1,5⟩ ∨
    cmp u ⟨1,0,3,1,0,0,0,0⟩ ⟨2,2,0,0,0,1,0,5⟩ ∨
    cmp u ⟨1,0,3,1,0,0,0,0⟩ ⟨3,1,0,0,0,0,1,5⟩
  c16 : cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,1,0,4⟩ ∨
    cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨2,0,0,0,0,0,1,4⟩ ∨
    cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨2,1,0,0,0,1,0,4⟩
  c17 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨1,3,0,0,0,1,0,6⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨2,1,0,0,0,0,1,6⟩ ∨
    cmp u ⟨1,0,3,1,0,0,0,0⟩ ⟨1,3,0,0,0,1,0,6⟩ ∨
    cmp u ⟨1,0,3,1,0,0,0,0⟩ ⟨2,1,0,0,0,0,1,6⟩
  c25 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,0,0,0,0,0,2,4⟩ ∨
    cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,1,0,0,0,1,1,4⟩
  c27 : cmp u ⟨0,0,1,0,1,0,0,0⟩ ⟨0,3,0,0,0,1,0,5⟩ ∨
    cmp u ⟨0,0,1,0,1,0,0,0⟩ ⟨1,2,0,0,0,0,1,5⟩ ∨
    cmp u ⟨0,0,1,0,1,0,0,0⟩ ⟨3,1,0,0,0,0,1,5⟩ ∨
    cmp u ⟨0,0,3,1,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,5⟩ ∨
    cmp u ⟨0,0,3,1,0,0,0,0⟩ ⟨1,2,0,0,0,0,1,5⟩ ∨
    cmp u ⟨0,0,3,1,0,0,0,0⟩ ⟨3,1,0,0,0,0,1,5⟩

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma step0 (f : Facts u)
    (t0 : cmp u ⟨0,0,0,2,1,0,0,0⟩ ⟨0,4,0,0,0,4,0,10⟩)
    (t1 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,0,0,0,0,0,2,4⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c1 with t2|t2
  · rcases f.c16 with t3|t3|t3
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,44⟩ f.hu
          (mul (mul (raise 10 f.v1) (mul (raise 2 f.v9) (raise 2 f.v12))) (mul (mul (raise 2 t0) t1) (mul (raise 4 t2) (raise 2 t3)))) (by decide) rfl
    · exact PairBudget.finish 4 ⟨6,0,0,0,0,0,0,47⟩ f.hu
          (mul (mul (raise 11 f.v1) (mul (raise 5 f.v2) (raise 4 f.v10))) (mul (raise 13 f.v12) (mul (raise 5 t0) (raise 13 t3)))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,1,0,0,0,0,0,16⟩ f.hu
          (mul (mul (raise 2 f.v1) (raise 2 f.v12)) (mul t1 (raise 5 t3))) (by decide) rfl
  · rcases f.c16 with t3|t3|t3
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,66⟩ f.hu
          (mul (mul (raise 16 f.v1) (mul (raise 8 f.v12) (raise 2 t0))) (mul (raise 4 t1) (mul (raise 2 t2) (raise 5 t3)))) (by decide) rfl
    · exact PairBudget.finish 4 ⟨6,0,0,0,0,0,0,47⟩ f.hu
          (mul (mul (raise 11 f.v1) (mul (raise 5 f.v2) (raise 4 f.v10))) (mul (raise 13 f.v12) (mul (raise 5 t0) (raise 13 t3)))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,1,0,0,0,0,0,16⟩ f.hu
          (mul (mul (raise 2 f.v1) (raise 2 f.v12)) (mul t1 (raise 5 t3))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step1 (f : Facts u)
    (t0 : cmp u ⟨0,0,0,2,1,0,0,0⟩ ⟨0,4,0,0,0,4,0,10⟩)
    (t1 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,1,0,0,0,1,1,4⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c1 with t2|t2
  · rcases f.c16 with t3|t3|t3
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,19⟩ f.hu
          (mul (mul (raise 5 f.v1) (mul f.v9 f.v15)) (mul t0 (mul (raise 4 t2) t3))) (by decide) rfl
    · exact PairBudget.finish 4 ⟨0,0,0,0,0,0,0,75⟩ f.hu
          (mul (mul (raise 17 f.v1) (mul (raise 3 f.v2) (raise 6 f.v9))) (mul (mul (raise 5 f.v12) (raise 5 t0)) (mul (raise 8 t2) (raise 5 t3)))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,21⟩ f.hu
          (mul (mul (raise 4 f.v1) (raise 2 f.v9)) (mul t0 (mul (raise 3 t2) t3))) (by decide) rfl
  · rcases f.c16 with t3|t3|t3
    · rcases f.c9 with t4|t4|t4
      · exact PairBudget.finish 20 ⟨0,0,0,0,0,0,0,435⟩ f.hu
            (mul (mul (raise 90 f.v1) (mul (raise 6 f.v8) (raise 39 f.v12))) (mul (mul (raise 11 t0) (raise 14 t1)) (mul (raise 42 t2) (raise 25 t4)))) (by decide) rfl
      · rcases f.c14 with t5|t5|t5|t5|t5|t5
        · rcases f.c27 with t6|t6|t6|t6|t6|t6
          · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,45⟩ f.hu
                (mul (mul (raise 9 f.v1) (mul (raise 5 f.v12) (raise 5 t1))) (mul (raise 2 t2) (mul (raise 2 t4) t6))) (by decide) rfl
          · exact PairBudget.finish 4 ⟨0,0,0,0,0,0,0,86⟩ f.hu
                (mul (mul (raise 17 f.v1) (mul (raise 10 f.v12) (raise 9 t1))) (mul (mul (raise 5 t2) (raise 5 t4)) (mul t5 t6))) (by decide) rfl
          · exact PairBudget.finish 6 ⟨0,0,0,0,0,0,0,133⟩ f.hu
                (mul (mul (raise 25 f.v1) (mul (raise 14 f.v12) (raise 13 t1))) (mul (mul (raise 8 t2) (raise 8 t4)) (mul t5 t6))) (by decide) rfl
          · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,19⟩ f.hu
                (mul (mul (raise 4 f.v1) (raise 3 f.v12)) (mul (raise 3 t1) (mul t5 t6))) (by decide) rfl
          · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,60⟩ f.hu
                (mul (mul (raise 12 f.v1) (mul (raise 8 f.v12) (raise 7 t1))) (mul (mul (raise 3 t2) (raise 3 t4)) (mul (raise 2 t5) t6))) (by decide) rfl
          · exact PairBudget.finish 5 ⟨0,0,0,0,0,0,0,107⟩ f.hu
                (mul (mul (raise 20 f.v1) (mul (raise 12 f.v12) (raise 11 t1))) (mul (mul (raise 6 t2) (raise 6 t4)) (mul (raise 2 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,41⟩ f.hu
              (mul (mul (raise 8 f.v1) (mul (raise 5 f.v12) (raise 4 t1))) (mul (raise 3 t2) (mul (raise 3 t4) t5))) (by decide) rfl
        · exact PairBudget.finish 8 ⟨0,0,0,0,0,0,0,185⟩ f.hu
              (mul (mul (raise 34 f.v1) (mul (raise 17 f.v12) t0)) (mul (mul (raise 17 t1) (raise 6 t2)) (mul (raise 9 t4) (raise 4 t5)))) (by decide) rfl
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,0,0,87⟩ f.hu
              (mul (mul (raise 16 f.v1) (mul (raise 9 f.v12) t0)) (mul (mul (raise 7 t1) (raise 4 t2)) (mul (raise 5 t4) (raise 2 t5)))) (by decide) rfl
        · exact PairBudget.finish 6 ⟨0,0,0,0,0,0,0,143⟩ f.hu
              (mul (mul (raise 26 f.v1) (mul (raise 13 f.v12) t0)) (mul (mul (raise 13 t1) (raise 6 t2)) (mul (raise 5 t4) (raise 2 t5)))) (by decide) rfl
        · exact PairBudget.finish 12 ⟨0,0,0,0,0,0,0,275⟩ f.hu
              (mul (mul (raise 50 f.v1) (mul (raise 27 f.v12) (raise 3 t0))) (mul (mul (raise 23 t1) (raise 14 t2)) (mul (raise 11 t4) (raise 4 t5)))) (by decide) rfl
      · rcases f.c14 with t5|t5|t5|t5|t5|t5
        · rcases f.c27 with t6|t6|t6|t6|t6|t6
          · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,21⟩ f.hu
                (mul (mul (raise 5 f.v1) (raise 3 f.v12)) (mul (raise 3 t1) (mul t3 t6))) (by decide) rfl
          · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,52⟩ f.hu
                (mul (mul (raise 14 f.v1) (mul (raise 10 f.v12) (raise 8 t1))) (mul (raise 5 t3) (mul (raise 2 t5) (raise 2 t6)))) (by decide) rfl
          · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,37⟩ f.hu
                (mul (mul (raise 9 f.v1) (mul (raise 6 f.v12) (raise 5 t1))) (mul (raise 4 t3) (mul t5 t6))) (by decide) rfl
          · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,19⟩ f.hu
                (mul (mul (raise 4 f.v1) (raise 3 f.v12)) (mul (raise 3 t1) (mul t5 t6))) (by decide) rfl
          · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,48⟩ f.hu
                (mul (mul (raise 12 f.v1) (mul (raise 10 f.v12) (raise 8 t1))) (mul (raise 3 t3) (mul (raise 4 t5) (raise 2 t6)))) (by decide) rfl
          · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,35⟩ f.hu
                (mul (mul (raise 8 f.v1) (mul (raise 6 f.v12) (raise 5 t1))) (mul (raise 3 t3) (mul (raise 2 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,10⟩ f.hu
              (mul (mul (raise 4 f.v1) (raise 4 f.v12)) (mul (raise 2 t1) (mul (raise 3 t3) (raise 2 t5)))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,20⟩ f.hu
              (mul (mul (raise 3 f.v1) (mul (raise 2 f.v12) (raise 2 t1))) (mul t3 (mul t4 t5))) (by decide) rfl
        · exact PairBudget.finish 3 ⟨1,0,0,0,0,0,0,37⟩ f.hu
              (mul (mul (raise 6 f.v12) (mul (raise 2 t1) (raise 3 t2))) (mul (raise 3 t3) (mul (raise 7 t4) (raise 4 t5)))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨1,0,0,0,0,0,0,20⟩ f.hu
              (mul (mul (raise 2 f.v1) (mul (raise 2 f.v12) (raise 2 t1))) (mul t2 (mul t4 t5))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨1,0,0,0,0,0,0,15⟩ f.hu
              (mul (mul (raise 2 f.v12) t1) (mul (raise 2 t2) (mul (raise 2 t4) t5))) (by decide) rfl
    · exact PairBudget.finish 4 ⟨0,0,0,2,0,0,0,53⟩ f.hu
          (mul (mul (raise 15 f.v1) (raise 7 f.v2)) (mul (raise 13 f.v12) (mul (raise 5 t0) (raise 13 t3)))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,16⟩ f.hu
          (mul (mul (raise 2 f.v1) f.v4) (mul (raise 2 f.v12) (mul t1 (raise 5 t3)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma conclude (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c4 with t0|t0
  · rcases f.c3 with t1|t1
    · rcases f.c1 with t2|t2
      · rcases f.c2 with t3|t3
        · rcases f.c17 with t4|t4|t4|t4
          · exact PairBudget.finish 39 ⟨51,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (raise 150 f.v1) (mul (raise 123 f.v10) (raise 21 f.v16))) (mul (raise 2 t1) (mul (raise 145 t3) (raise 69 t4)))) (by decide) rfl
          · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 7 f.v1) f.v2) (mul (raise 4 f.v7) (raise 7 f.v10))) (mul (mul (raise 5 f.v12) f.v16) (mul (raise 4 t3) (raise 5 t4)))) (by decide) rfl
          · exact PairBudget.finish 216 ⟨0,0,0,0,0,198,0,0⟩ f.hu
                (mul (mul (raise 972 f.v1) (mul (raise 63 f.v15) (raise 117 f.v16))) (mul (raise 269 t1) (mul (raise 226 t3) (raise 180 t4)))) (by decide) rfl
          · exact PairBudget.finish 62 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 248 f.v1) (raise 32 f.v7)) (mul (raise 62 f.v12) (raise 76 f.v15))) (mul (mul (raise 46 f.v16) f.v17) (mul (raise 139 t3) (raise 62 t4)))) (by decide) rfl
        · rcases f.c7 with t4|t4|t4|t4
          · exact PairBudget.finish 29 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (raise 137 f.v1) (mul (raise 66 f.v10) (raise 3 f.v16))) (mul (mul (raise 46 t1) (raise 82 t2)) (mul (raise 57 t3) (raise 13 t4)))) (by decide) rfl
          · exact PairBudget.finish 58 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 261 f.v1) (raise 145 f.v10)) (mul (raise 26 f.v12) (raise 6 f.v16))) (mul (mul (raise 79 t1) (raise 164 t2)) (mul (raise 127 t3) (raise 26 t4)))) (by decide) rfl
          · exact PairBudget.finish 100 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (raise 489 f.v1) (mul (raise 55 f.v10) (raise 22 f.v16))) (mul (mul (raise 177 t1) (raise 168 t2)) (mul (raise 145 t3) (raise 78 t4)))) (by decide) rfl
          · exact PairBudget.finish 50 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 225 f.v1) (raise 47 f.v10)) (mul (raise 39 f.v12) (raise 11 f.v16))) (mul (mul (raise 69 t1) (raise 84 t2)) (mul (raise 92 t3) (raise 39 t4)))) (by decide) rfl
      · exact PairBudget.finish 2 ⟨2,0,0,0,0,3,0,21⟩ f.hu
            (mul (mul (raise 8 f.v1) (raise 6 f.v10)) (mul (raise 4 t1) (raise 7 t2))) (by decide) rfl
    · rcases f.c1 with t2|t2
      · rcases f.c16 with t3|t3|t3
        · exact PairBudget.finish 63 ⟨0,0,0,0,0,0,0,820⟩ f.hu
              (mul (mul (raise 336 f.v1) (mul (raise 4 f.v16) (raise 54 t0))) (mul (raise 62 t1) (mul (raise 88 t2) (raise 105 t3)))) (by decide) rfl
        · exact PairBudget.finish 153 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 30 f.v0) (raise 413 f.v1)) (mul (raise 57 f.v2) (raise 10 f.v5))) (mul (mul (raise 728 f.v12) (raise 22 f.v16)) (mul (raise 211 t1) (raise 728 t3)))) (by decide) rfl
        · exact PairBudget.finish 3 ⟨8,0,0,0,0,0,0,38⟩ f.hu
              (mul (mul (raise 3 f.v1) (raise 2 f.v2)) (mul (raise 3 f.v10) (mul (raise 2 t0) (raise 15 t3)))) (by decide) rfl
      · rcases f.c16 with t3|t3|t3
        · exact PairBudget.finish 15 ⟨0,0,0,0,0,0,0,201⟩ f.hu
              (mul (mul (raise 80 f.v1) (mul (raise 2 f.v16) (raise 16 t0))) (mul (raise 9 t1) (mul (raise 11 t2) (raise 25 t3)))) (by decide) rfl
        · exact PairBudget.finish 153 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 30 f.v0) (raise 413 f.v1)) (mul (raise 57 f.v2) (raise 10 f.v5))) (mul (mul (raise 728 f.v12) (raise 22 f.v16)) (mul (raise 211 t1) (raise 728 t3)))) (by decide) rfl
        · exact PairBudget.finish 3 ⟨8,0,0,0,0,0,0,38⟩ f.hu
              (mul (mul (raise 3 f.v1) (raise 2 f.v2)) (mul (raise 3 f.v10) (mul (raise 2 t0) (raise 15 t3)))) (by decide) rfl
  · rcases f.c25 with t1|t1
    · exact step0 f t0 t1
    · exact step1 f t0 t1

set_option maxHeartbeats 5000000 in
lemma result {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (bk : AtCC.B2 b (q^β) (q^i) L)
    (hc : α ≤ β) (hr : q^(min α β) ∣ b-a) (_hk0 : 2*β ≤ i) (_hk1 : i ≤ 3*β) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hidx := d.index
  have u7 : a*(q^i) ≤ b^3*L*2^3 ∨
      a*(q^i) ≤ a*b*T*2^3 ∨
      a*(q^α)^2*(q^β) ≤ b^3*L*2^3 ∨
      a*(q^α)^2*(q^β) ≤ a*b*T*2^3 := by
    have hu := bc_10_2 d.d hr hc d.hbA d.ht d.h1
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u9 : (q^α)^2 ≤ T*2^4 ∨
      (q^α)^2 ≤ b*L*2^4 ∨
      (q^α)^2 ≤ a^3*L*2^4 := by
    have hu := bc_10_4 d.d hr hc d.ht d.h1
    have he : min (i) (α*2) = α*2 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u14 : a*(q^i) ≤ a^2*b^2*L*2^5 ∨
      a*(q^i) ≤ a^3*b*T*2^5 ∨
      a*(q^α)*(q^β)^2 ≤ a^2*b^2*L*2^5 ∨
      a*(q^α)*(q^β)^2 ≤ a^3*b*T*2^5 ∨
      a*(q^α)^3*(q^β) ≤ a^2*b^2*L*2^5 ∨
      a*(q^α)^3*(q^β) ≤ a^3*b*T*2^5 := by
    have hu := bc_10_9 d.d hr hc d.hbA d.ht d.h1
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u16 : a*(q^α)*(q^β) ≤ b^2*L*2^4 ∨
      a*(q^α)*(q^β) ≤ a^2*T*2^4 ∨
      a*(q^α)*(q^β) ≤ a^2*b*L*2^4 := by
    have hu := bc_10_11 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (α+β) = α+β := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u17 : a*(q^i) ≤ a*b^3*L*2^6 ∨
      a*(q^i) ≤ a^2*b*T*2^6 ∨
      a*(q^α)^3*(q^β) ≤ a*b^3*L*2^6 ∨
      a*(q^α)^3*(q^β) ≤ a^2*b*T*2^6 := by
    have hu := bc_10_12 d.d hr hc d.hbA d.ht d.h1
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u25 : (q^β)^2 ≤ T^2*2^4 ∨
      (q^β)^2 ≤ b*L*T*2^4 := by
    have hu := bc_10_20 d.d hr hc d.ht d.h1
    have he : min (i) (β*2) = β*2 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u27 : (q^α)*(q^i) ≤ b^3*L*2^5 ∨
      (q^α)*(q^i) ≤ a*b^2*T*2^5 ∨
      (q^α)*(q^i) ≤ a^3*b*T*2^5 ∨
      (q^α)^3*(q^β) ≤ b^3*L*2^5 ∨
      (q^α)^3*(q^β) ≤ a*b^2*T*2^5 ∨
      (q^α)^3*(q^β) ≤ a^3*b*T*2^5 := by
    have hu := bc_10_22 d.d hr hc d.ht d.h1
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have hf := Facts.mk d.hu
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hf
  have ho := conclude (hf d.d.hab.le d.bigA d.bigB d.ht d.h7 d.hl d.v12 (Nat.pow_le_pow_right d.d.pq.pos hc) (by simpa only [min_eq_left hc] using d.common) d.size bk.v14 bk.v17 bk.v18 bk.c15 bk.c16 bk.c21 bk.c22 u7 u9 u14 u16 u17 u25 u27)
  simpa only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ho

end stage1020

namespace stage1030
open PairBudget

private structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩
  v1 : cmp u ⟨0,0,1,0,0,0,0,1⟩ ⟨2,0,0,0,0,0,0,0⟩
  v2 : cmp u ⟨1,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩
  v7 : cmp u ⟨0,0,0,0,0,0,0,2⟩ ⟨0,0,0,0,0,1,0,0⟩
  v8 : cmp u ⟨0,4,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,4⟩
  v9 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,1,0,0,0,0⟩
  v10 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩
  v12 : cmp u ⟨0,2,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩
  v14 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩
  c1 : cmp u ⟨0,1,0,3,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,3⟩ ∨
    cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,4⟩
  c2 : cmp u ⟨0,6,0,6,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,14⟩ ∨
    cmp u ⟨0,1,0,6,0,0,0,0⟩ ⟨0,0,0,0,2,1,0,14⟩ ∨
    cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,7,0,0,0,3,0,14⟩
  c3 : cmp u ⟨0,4,0,3,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,7⟩ ∨
    cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,3,0,0,0,2,0,7⟩
  c4 : cmp u ⟨0,5,0,6,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,10⟩ ∨
    cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,3,0,0,1,2,0,10⟩ ∨
    cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,6,0,0,0,3,0,10⟩
  c5 : cmp u ⟨0,7,0,6,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,10⟩ ∨
    cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,2,0,0,1,3,0,10⟩
  c6 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,1⟩ ∨
    cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨1,0,0,0,0,1,0,1⟩
  c8 : cmp u ⟨1,0,2,1,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,3⟩ ∨
    cmp u ⟨1,0,2,1,0,0,0,0⟩ ⟨1,1,0,0,0,0,1,3⟩
  c9 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,1,0,4⟩ ∨
    cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨3,0,0,0,0,1,0,4⟩ ∨
    cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨0,1,0,0,0,1,0,4⟩ ∨
    cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨3,0,0,0,0,1,0,4⟩
  c10 : cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,4⟩ ∨
    cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨0,1,0,0,0,1,0,4⟩ ∨
    cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨3,0,0,0,0,1,0,4⟩
  c13 : cmp u ⟨0,0,1,2,0,0,0,0⟩ ⟨0,0,0,0,0,0,2,6⟩ ∨
    cmp u ⟨0,0,1,2,0,0,0,0⟩ ⟨1,1,0,0,0,1,1,6⟩ ∨
    cmp u ⟨0,0,1,2,0,0,0,0⟩ ⟨1,2,0,0,0,2,0,6⟩
  c18 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨1,3,0,0,0,1,0,6⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨2,1,0,0,0,0,1,6⟩ ∨
    cmp u ⟨1,0,3,1,0,0,0,0⟩ ⟨1,3,0,0,0,1,0,6⟩ ∨
    cmp u ⟨1,0,3,1,0,0,0,0⟩ ⟨2,1,0,0,0,0,1,6⟩
  c20 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,4,0,0,0,1,0,6⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨2,1,0,0,0,0,1,6⟩ ∨
    cmp u ⟨1,0,2,2,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,6⟩ ∨
    cmp u ⟨1,0,2,2,0,0,0,0⟩ ⟨2,1,0,0,0,0,1,6⟩

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma step0 (f : Facts u)
    (t0 : cmp u ⟨0,7,0,6,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,10⟩)
    (t1 : cmp u ⟨1,0,2,1,0,0,0,0⟩ ⟨1,1,0,0,0,0,1,3⟩)
    (t3 : cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,7,0,0,0,3,0,14⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c3 with t4|t4
  · rcases f.c4 with t5|t5|t5
    · rcases f.c20 with t6|t6|t6|t6
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,9,0,71⟩ f.hu
            (mul (mul (raise 15 f.v1) (mul (raise 3 f.v12) (raise 3 t1))) (mul t3 (mul (raise 2 t5) (raise 3 t6)))) (by decide) rfl
      · exact PairBudget.finish 39 ⟨0,0,0,0,0,108,0,784⟩ f.hu
            (mul (mul (raise 159 f.v1) (mul (raise 90 f.v12) (raise 57 t1))) (mul (raise 29 t3) (mul (raise 7 t5) (raise 33 t6)))) (by decide) rfl
      · exact PairBudget.finish 45 ⟨0,0,0,0,0,150,0,1315⟩ f.hu
            (mul (mul (raise 219 f.v1) (mul (raise 15 f.v12) (raise 15 t1))) (mul (raise 14 t3) (mul (raise 25 t5) (raise 33 t6)))) (by decide) rfl
      · exact PairBudget.finish 51 ⟨0,0,0,0,0,159,0,1318⟩ f.hu
            (mul (mul (raise 213 f.v1) (mul (raise 72 f.v12) (raise 39 t1))) (mul (raise 32 t3) (mul (raise 10 t5) (raise 33 t6)))) (by decide) rfl
    · rcases f.c20 with t6|t6|t6|t6
      · rcases f.c18 with t7|t7|t7|t7
        · exact PairBudget.finish 9 ⟨31,0,0,7,0,0,0,0⟩ f.hu
              (mul (mul (raise 25 f.v1) (mul (raise 10 f.v7) (raise 19 f.v12))) (mul (raise 19 t1) (mul (raise 17 t4) (raise 35 t7)))) (by decide) rfl
        · exact PairBudget.finish 9 ⟨17,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (raise 39 f.v1) (mul (raise 17 f.v7) (raise 26 f.v12))) (mul (mul (raise 12 t1) (raise 17 t4)) (mul (raise 28 t6) (raise 14 t7)))) (by decide) rfl
        · rcases f.c9 with t8|t8|t8|t8
          · exact PairBudget.finish 6 ⟨0,0,0,0,0,16,0,165⟩ f.hu
                (mul (mul (raise 27 f.v1) (raise 4 t4)) (mul (raise 4 t5) (mul (raise 5 t7) t8))) (by decide) rfl
          · exact PairBudget.finish 9 ⟨0,0,0,0,0,24,0,245⟩ f.hu
                (mul (mul (raise 39 f.v1) (raise 6 t4)) (mul (raise 6 t5) (mul (raise 8 t7) t8))) (by decide) rfl
          · exact PairBudget.finish 14 ⟨0,0,0,0,0,38,0,390⟩ f.hu
                (mul (mul (raise 63 f.v1) (raise 9 t4)) (mul (raise 10 t5) (mul (raise 11 t7) t8))) (by decide) rfl
          · exact PairBudget.finish 17 ⟨0,0,0,0,0,46,0,470⟩ f.hu
                (mul (mul (raise 75 f.v1) (raise 11 t4)) (mul (raise 12 t5) (mul (raise 14 t7) t8))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,27⟩ f.hu
              (mul (mul (raise 4 f.v1) f.v12) (mul t5 t7)) (by decide) rfl
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,11,0,50⟩ f.hu
            (mul (mul (raise 13 f.v1) (mul (raise 5 f.v2) (raise 10 f.v12))) (mul (raise 4 t1) (mul (raise 2 t5) (raise 6 t6)))) (by decide) rfl
      · rcases f.c18 with t7|t7|t7|t7
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,9,0,80⟩ f.hu
              (mul (mul (raise 15 f.v1) (raise 3 t4)) (mul t5 (mul (raise 3 t6) t7))) (by decide) rfl
        · exact PairBudget.finish 29 ⟨0,0,0,0,0,90,0,764⟩ f.hu
              (mul (mul (raise 141 f.v1) (mul (raise 10 f.v12) (raise 23 t4))) (mul (raise 12 t5) (mul (raise 31 t6) (raise 10 t7)))) (by decide) rfl
        · rcases f.c9 with t8|t8|t8|t8
          · exact PairBudget.finish 6 ⟨0,0,0,0,0,16,0,165⟩ f.hu
                (mul (mul (raise 27 f.v1) (raise 4 t4)) (mul (raise 4 t5) (mul (raise 5 t7) t8))) (by decide) rfl
          · exact PairBudget.finish 9 ⟨0,0,0,0,0,24,0,245⟩ f.hu
                (mul (mul (raise 39 f.v1) (raise 6 t4)) (mul (raise 6 t5) (mul (raise 8 t7) t8))) (by decide) rfl
          · exact PairBudget.finish 14 ⟨0,0,0,0,0,38,0,390⟩ f.hu
                (mul (mul (raise 63 f.v1) (raise 9 t4)) (mul (raise 10 t5) (mul (raise 11 t7) t8))) (by decide) rfl
          · exact PairBudget.finish 17 ⟨0,0,0,0,0,46,0,470⟩ f.hu
                (mul (mul (raise 75 f.v1) (raise 11 t4)) (mul (raise 12 t5) (mul (raise 14 t7) t8))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,27⟩ f.hu
              (mul (mul (raise 4 f.v1) f.v12) (mul t5 t7)) (by decide) rfl
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,11,0,84⟩ f.hu
            (mul (mul (raise 2 f.v0) (mul (raise 13 f.v1) f.v2)) (mul (raise 4 f.v12) (mul (raise 2 t5) (raise 4 t6)))) (by decide) rfl
    · exact PairBudget.finish 48 ⟨0,0,0,0,0,129,0,1376⟩ f.hu
          (mul (mul (raise 216 f.v1) (mul (raise 60 f.v12) (raise 60 t1))) (mul (raise 6 t3) (mul (raise 18 t4) (raise 31 t5)))) (by decide) rfl
  · rcases f.c13 with t5|t5|t5
    · exact PairBudget.finish 6 ⟨0,0,0,0,0,10,0,149⟩ f.hu
          (mul (mul (raise 27 f.v1) (raise 12 f.v12)) (mul (raise 6 t1) (mul (raise 10 t4) (raise 3 t5)))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,4,0,71⟩ f.hu
          (mul (mul (raise 12 f.v1) (raise 6 f.v12)) (mul (raise 3 t1) (mul (raise 4 t4) (raise 3 t5)))) (by decide) rfl
    · exact PairBudget.finish 5 ⟨0,0,0,0,0,9,0,133⟩ f.hu
          (mul (mul (raise 22 f.v1) (mul (raise 6 f.v12) t0)) (mul (raise 6 t1) (mul (raise 7 t4) t5))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step1 (f : Facts u)
    (t0 : cmp u ⟨0,7,0,6,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,10⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c8 with t1|t1
  · rcases f.c3 with t2|t2
    · rcases f.c4 with t3|t3|t3
      · rcases f.c1 with t4|t4
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,4,0,39⟩ f.hu
              (mul (mul (raise 5 f.v1) f.v14) (mul t1 t4)) (by decide) rfl
        · rcases f.c2 with t5|t5|t5
          · exact PairBudget.finish 3 ⟨0,0,0,0,0,10,0,94⟩ f.hu
                (mul (mul (raise 15 f.v1) (raise 3 t1)) (mul t3 (mul (raise 2 t4) t5))) (by decide) rfl
          · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,28⟩ f.hu
                (mul (raise 5 f.v1) (mul t1 t5)) (by decide) rfl
          · exact PairBudget.finish 3 ⟨0,0,0,0,0,9,0,92⟩ f.hu
                (mul (mul (raise 15 f.v1) (raise 3 t1)) (mul (raise 2 t3) t5)) (by decide) rfl
      · rcases f.c18 with t4|t4|t4|t4
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,5,0,54⟩ f.hu
              (mul (mul (raise 10 f.v1) (raise 2 t1)) (mul (raise 2 t2) (mul t3 t4))) (by decide) rfl
        · exact PairBudget.finish 28 ⟨0,0,0,0,0,73,0,743⟩ f.hu
              (mul (mul (raise 134 f.v1) (mul (raise 15 f.v12) (raise 31 t1))) (mul (raise 19 t2) (mul (raise 18 t3) (raise 15 t4)))) (by decide) rfl
        · rcases f.c9 with t5|t5|t5|t5
          · exact PairBudget.finish 6 ⟨0,0,0,0,0,16,0,165⟩ f.hu
                (mul (mul (raise 27 f.v1) (raise 4 t2)) (mul (raise 4 t3) (mul (raise 5 t4) t5))) (by decide) rfl
          · exact PairBudget.finish 9 ⟨0,0,0,0,0,24,0,245⟩ f.hu
                (mul (mul (raise 39 f.v1) (raise 6 t2)) (mul (raise 6 t3) (mul (raise 8 t4) t5))) (by decide) rfl
          · exact PairBudget.finish 14 ⟨0,0,0,0,0,38,0,390⟩ f.hu
                (mul (mul (raise 63 f.v1) (raise 9 t2)) (mul (raise 10 t3) (mul (raise 11 t4) t5))) (by decide) rfl
          · exact PairBudget.finish 17 ⟨0,0,0,0,0,46,0,470⟩ f.hu
                (mul (mul (raise 75 f.v1) (raise 11 t2)) (mul (raise 12 t3) (mul (raise 14 t4) t5))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,27⟩ f.hu
              (mul (mul (raise 4 f.v1) f.v12) (mul t3 t4)) (by decide) rfl
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,5,0,60⟩ f.hu
            (mul (mul (raise 10 f.v1) (raise 2 t1)) (mul (raise 2 t2) t3)) (by decide) rfl
    · rcases f.c10 with t3|t3|t3
      · rcases f.c13 with t4|t4|t4
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,2,0,43⟩ f.hu
              (mul (mul (raise 9 f.v1) (raise 4 f.v12)) (mul (raise 4 t2) (mul (raise 2 t3) t4))) (by decide) rfl
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,2,0,61⟩ f.hu
              (mul (mul (raise 12 f.v1) (raise 6 f.v12)) (mul (raise 5 t2) (mul (raise 3 t3) (raise 3 t4)))) (by decide) rfl
        · exact PairBudget.finish 5 ⟨0,0,0,0,0,5,0,113⟩ f.hu
              (mul (mul (raise 22 f.v1) (mul (raise 6 f.v12) t0)) (mul (raise 9 t2) (mul (raise 6 t3) t4))) (by decide) rfl
      · exact PairBudget.finish 18 ⟨0,0,0,0,0,25,0,482⟩ f.hu
            (mul (mul (raise 84 f.v1) (raise 9 t0)) (mul (raise 6 t1) (mul (raise 22 t2) (raise 15 t3)))) (by decide) rfl
      · exact PairBudget.finish 12 ⟨0,0,0,0,0,10,0,278⟩ f.hu
            (mul (mul (raise 36 f.v1) (raise 6 t0)) (mul (raise 9 t1) (mul (raise 13 t2) (raise 15 t3)))) (by decide) rfl
  · rcases f.c1 with t2|t2
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,5,0,36⟩ f.hu
          (mul (mul (raise 5 f.v1) f.v2) (mul (raise 2 f.v10) (raise 2 t2))) (by decide) rfl
    · rcases f.c2 with t3|t3|t3
      · rcases f.c20 with t4|t4|t4|t4
        · exact PairBudget.finish 21 ⟨0,0,0,0,0,81,0,539⟩ f.hu
              (mul (mul (raise 99 f.v1) (raise 48 f.v10)) (mul (raise 15 t2) (mul (raise 17 t3) (raise 9 t4)))) (by decide) rfl
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,12,0,62⟩ f.hu
              (mul (mul (raise 12 f.v1) (mul (raise 9 f.v10) (raise 3 f.v12))) (mul (raise 3 t2) (mul (raise 2 t3) (raise 3 t4)))) (by decide) rfl
        · exact PairBudget.finish 21 ⟨0,0,0,0,0,81,0,599⟩ f.hu
              (mul (mul (raise 99 f.v1) (raise 30 f.v10)) (mul (raise 15 t2) (mul (raise 14 t3) (raise 9 t4)))) (by decide) rfl
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,12,0,82⟩ f.hu
              (mul (mul (raise 12 f.v1) (mul (raise 3 f.v10) (raise 3 f.v12))) (mul (raise 3 t2) (mul t3 (raise 3 t4)))) (by decide) rfl
      · rcases f.c20 with t4|t4|t4|t4
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,21⟩ f.hu
              (mul (mul (raise 5 f.v1) f.v12) (mul t1 (mul t3 t4))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,4,0,12⟩ f.hu
              (mul (mul (raise 4 f.v1) (mul f.v2 (raise 3 f.v10))) (mul (raise 2 f.v12) (mul t3 (raise 2 t4)))) (by decide) rfl
        · exact PairBudget.finish 8 ⟨0,0,0,0,0,27,0,216⟩ f.hu
              (mul (mul (raise 39 f.v1) (mul f.v10 (raise 2 f.v12))) (mul (raise 2 t1) (mul (raise 7 t3) (raise 6 t4)))) (by decide) rfl
        · exact PairBudget.finish 7 ⟨0,0,0,0,0,29,0,190⟩ f.hu
              (mul (mul (raise 29 f.v1) (mul (raise 5 f.v2) (raise 10 f.v12))) (mul (raise 4 t2) (mul (raise 2 t3) (raise 10 t4)))) (by decide) rfl
      · exact step0 f t0 t1 t3

set_option maxHeartbeats 4000000 in
private lemma conclude (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c5 with t0|t0
  · exact step1 f t0
  · rcases f.c6 with t1|t1
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,1,0,57⟩ f.hu
          (mul (mul (raise 9 f.v1) (raise 4 f.v9)) (mul f.v12 (mul (raise 3 t0) t1))) (by decide) rfl
    · exact PairBudget.finish 4 ⟨0,0,0,0,0,0,0,111⟩ f.hu
          (mul (mul (raise 17 f.v1) f.v8) (mul (raise 9 f.v9) (mul (raise 6 t0) (raise 2 t1)))) (by decide) rfl

set_option maxHeartbeats 5000000 in
lemma result {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (bk : AtCC.B3 b (q^β) (q^i) L)
    (hc : α ≤ β) (hr : q^(min α β) ∣ b-a) (_hk0 : 3*β ≤ i) (_hk1 : i ≤ 4*β) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hidx := d.index
  have u6 : (q^α) ≤ T*2 ∨
      (q^α) ≤ a*L*2 := by
    have hu := bc_10_0 d.d hr hc d.ht d.h1
    have he : min (i) (α) = α := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u8 : a*(q^α)^2*(q^β) ≤ b^3*L*2^3 ∨
      a*(q^α)^2*(q^β) ≤ a*b*T*2^3 := by
    have hu := bc_10_2 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (α*2+β) = α*2+β := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u9 : (q^β) ≤ b*L*2^4 ∨
      (q^β) ≤ a^3*L*2^4 ∨
      (q^α)^2 ≤ b*L*2^4 ∨
      (q^α)^2 ≤ a^3*L*2^4 := by
    have hu := bc_10_3 d.d hr hc d.ht d.h1
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u10 : (q^α)^2 ≤ T*2^4 ∨
      (q^α)^2 ≤ b*L*2^4 ∨
      (q^α)^2 ≤ a^3*L*2^4 := by
    have hu := bc_10_4 d.d hr hc d.ht d.h1
    have he : min (i) (α*2) = α*2 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u13 : (q^α)*(q^β)^2 ≤ T^2*2^6 ∨
      (q^α)*(q^β)^2 ≤ a*b*L*T*2^6 ∨
      (q^α)*(q^β)^2 ≤ a*b^2*L^2*2^6 := by
    have hu := bc_10_7 d.d hr hc d.ht d.h1
    have he : min (i) (α+β*2) = α+β*2 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u18 : a*(q^i) ≤ a*b^3*L*2^6 ∨
      a*(q^i) ≤ a^2*b*T*2^6 ∨
      a*(q^α)^3*(q^β) ≤ a*b^3*L*2^6 ∨
      a*(q^α)^3*(q^β) ≤ a^2*b*T*2^6 := by
    have hu := bc_10_12 d.d hr hc d.hbA d.ht d.h1
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u20 : a*(q^i) ≤ b^4*L*2^6 ∨
      a*(q^i) ≤ a^2*b*T*2^6 ∨
      a*(q^α)^2*(q^β)^2 ≤ b^4*L*2^6 ∨
      a*(q^α)^2*(q^β)^2 ≤ a^2*b*T*2^6 := by
    have hu := bc_10_14 d.d hr hc d.hbA d.ht d.h1
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have hf := Facts.mk d.hu
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hf
  have ho := conclude (hf d.d.hab.le d.bigA d.bigB d.hl d.v12 (Nat.pow_le_pow_right d.d.pq.pos hc) (by simpa only [min_eq_left hc] using d.common) d.size bk.v13 bk.c15 bk.c16 bk.c17 bk.c19 bk.c20 u6 u8 u9 u10 u13 u18 u20)
  simpa only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ho

end stage1030

namespace stage1040
open PairBudget

private structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v1 : cmp u ⟨0,0,1,0,0,0,0,1⟩ ⟨2,0,0,0,0,0,0,0⟩
  v6 : cmp u ⟨0,0,0,7,0,0,0,0⟩ ⟨0,2,0,0,2,5,0,25⟩
  v9 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,1,0,0,0,0⟩
  v10 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩
  v14 : cmp u ⟨0,0,0,4,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma conclude (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  exact PairBudget.finish 6 ⟨0,0,0,0,0,25,0,232⟩ f.hu
      (mul (mul (raise 27 f.v1) f.v6) (mul (raise 5 f.v9) (mul (raise 10 f.v10) (raise 10 f.v14)))) (by decide) rfl

set_option maxHeartbeats 5000000 in
lemma result {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (bk : AtCC.B4 b (q^β) (q^i) L)
    (hc : α ≤ β) (_hk0 : 4*β ≤ i) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hf := Facts.mk d.hu
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hf
  have ho := conclude (hf d.bigA d.v8 (Nat.pow_le_pow_right d.d.pq.pos hc) (by simpa only [min_eq_left hc] using d.common) bk.v13)
  simpa only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ho

end stage1040

namespace stage1120
open PairBudget

private structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩
  v1 : cmp u ⟨0,0,1,0,0,0,0,1⟩ ⟨2,0,0,0,0,0,0,0⟩
  v2 : cmp u ⟨1,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩
  v4 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,0,0,1,0⟩
  v5 : cmp u ⟨9,0,0,0,0,0,0,33⟩ ⟨0,0,7,0,0,0,0,0⟩
  v7 : cmp u ⟨0,0,0,0,0,0,0,2⟩ ⟨0,0,0,0,0,1,0,0⟩
  v9 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,1,0,0,0,0⟩
  v10 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩
  v12 : cmp u ⟨0,2,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩
  v15 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,0,3,0,0,0,0⟩
  v16 : cmp u ⟨0,0,0,13,0,0,0,0⟩ ⟨0,16,0,0,0,6,0,48⟩
  v17 : cmp u ⟨0,0,0,2,1,0,0,0⟩ ⟨0,6,0,0,0,2,0,11⟩
  c1 : cmp u ⟨0,1,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,3⟩ ∨
    cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,2,0,0,0,1,0,3⟩
  c2 : cmp u ⟨0,4,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,1⟩ ∨
    cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,3,0,0,0,2,0,6⟩
  c3 : cmp u ⟨0,4,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,10⟩ ∨
    cmp u ⟨0,0,0,0,2,0,0,0⟩ ⟨0,6,0,0,0,3,0,10⟩
  c4 : cmp u ⟨0,8,0,2,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,10⟩ ∨
    cmp u ⟨0,0,0,2,1,0,0,0⟩ ⟨0,4,0,0,0,4,0,10⟩
  c14 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,3,0,0,0,1,0,5⟩ ∨
    cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨1,1,0,0,0,0,1,5⟩ ∨
    cmp u ⟨0,0,1,2,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,5⟩ ∨
    cmp u ⟨0,0,1,2,0,0,0,0⟩ ⟨1,1,0,0,0,0,1,5⟩
  c24 : cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,1,0,4⟩ ∨
    cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨2,0,0,0,0,0,1,4⟩ ∨
    cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨2,1,0,0,0,1,0,4⟩
  c25 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,0,0,0,0,0,2,4⟩ ∨
    cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,1,0,0,0,1,1,4⟩
  c26 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨2,0,0,0,0,0,1,4⟩ ∨
    cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨2,1,0,0,0,1,0,4⟩ ∨
    cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,1,4⟩ ∨
    cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨2,1,0,0,0,1,0,4⟩
  c27 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,1,0,0,0,0,2,5⟩ ∨
    cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,2,0,0,0,2,0,5⟩
  c28 : cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,1,4⟩ ∨
    cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨1,1,0,0,0,1,0,4⟩
  c29 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,2,0,0,0,2,0,7⟩ ∨
    cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨1,0,0,0,0,0,2,7⟩ ∨
    cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨1,1,0,0,0,1,1,7⟩ ∨
    cmp u ⟨0,0,1,2,0,0,0,0⟩ ⟨0,2,0,0,0,2,0,7⟩ ∨
    cmp u ⟨0,0,1,2,0,0,0,0⟩ ⟨1,0,0,0,0,0,2,7⟩ ∨
    cmp u ⟨0,0,1,2,0,0,0,0⟩ ⟨1,1,0,0,0,1,1,7⟩
  c30 : cmp u ⟨1,0,0,2,0,0,0,0⟩ ⟨0,2,0,0,0,1,0,4⟩ ∨
    cmp u ⟨1,0,0,2,0,0,0,0⟩ ⟨2,1,0,0,0,0,1,4⟩ ∨
    cmp u ⟨1,0,2,1,0,0,0,0⟩ ⟨0,2,0,0,0,1,0,4⟩ ∨
    cmp u ⟨1,0,2,1,0,0,0,0⟩ ⟨2,1,0,0,0,0,1,4⟩

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma step0 (f : Facts u)
    (t0 : cmp u ⟨0,8,0,2,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,10⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c3 with t1|t1
  · rcases f.c1 with t2|t2
    · rcases f.c2 with t3|t3
      · rcases f.c14 with t4|t4|t4|t4
        · exact PairBudget.finish 117 ⟨153,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (raise 450 f.v1) (mul (raise 369 f.v10) (raise 63 f.v16))) (mul (raise 29 t1) (mul (raise 412 t3) (raise 207 t4)))) (by decide) rfl
        · exact PairBudget.finish 26 ⟨0,0,0,0,0,27,0,0⟩ f.hu
              (mul (mul (raise 88 f.v1) (mul (raise 19 f.v7) (raise 94 f.v10))) (mul (mul (raise 58 f.v12) (raise 14 f.v16)) (mul (raise 52 t3) (raise 58 t4)))) (by decide) rfl
        · exact PairBudget.finish 32 ⟨0,0,0,1,0,50,0,144⟩ f.hu
              (mul (mul (raise 144 f.v1) (raise 5 f.v16)) (mul (raise 64 t1) (raise 80 t4))) (by decide) rfl
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 7 f.v1) (raise 5 f.v7)) (mul f.v10 (raise 13 f.v12))) (mul (mul (raise 5 f.v15) (raise 5 f.v17)) (mul (raise 3 t3) (raise 13 t4)))) (by decide) rfl
      · rcases f.c14 with t4|t4|t4|t4
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,1,0,0⟩ f.hu
              (mul (mul (raise 9 f.v1) (mul (raise 5 f.v10) (raise 3 t1))) (mul (raise 7 t2) (mul (raise 3 t3) (raise 3 t4)))) (by decide) rfl
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,2,0,0⟩ f.hu
              (mul (mul (raise 15 f.v1) (mul (raise 13 f.v10) (raise 6 f.v12))) (mul (mul (raise 3 t1) (raise 14 t2)) (mul (raise 9 t3) (raise 6 t4)))) (by decide) rfl
        · exact PairBudget.finish 170 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (raise 765 f.v1) (mul (raise 269 f.v10) (raise 14 f.v16))) (mul (mul (raise 297 t1) (raise 348 t2)) (mul (raise 305 t3) (raise 156 t4)))) (by decide) rfl
        · exact PairBudget.finish 170 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 687 f.v1) (raise 347 f.v10)) (mul (raise 156 f.v12) (raise 14 f.v16))) (mul (mul (raise 219 t1) (raise 348 t2)) (mul (raise 383 t3) (raise 156 t4)))) (by decide) rfl
    · exact PairBudget.finish 2 ⟨2,0,0,0,0,3,0,21⟩ f.hu
          (mul (mul (raise 8 f.v1) (raise 6 f.v10)) (mul (raise 4 t1) (raise 7 t2))) (by decide) rfl
  · rcases f.c1 with t2|t2
    · rcases f.c24 with t3|t3|t3
      · exact PairBudget.finish 63 ⟨0,0,0,0,0,0,0,820⟩ f.hu
            (mul (mul (raise 336 f.v1) (mul (raise 4 f.v16) (raise 54 t0))) (mul (raise 62 t1) (mul (raise 88 t2) (raise 105 t3)))) (by decide) rfl
      · exact PairBudget.finish 153 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (mul (raise 30 f.v0) (raise 413 f.v1)) (mul (raise 57 f.v2) (raise 10 f.v5))) (mul (mul (raise 728 f.v12) (raise 22 f.v16)) (mul (raise 211 t1) (raise 728 t3)))) (by decide) rfl
      · exact PairBudget.finish 3 ⟨8,0,0,0,0,0,0,38⟩ f.hu
            (mul (mul (raise 3 f.v1) (raise 2 f.v2)) (mul (raise 3 f.v10) (mul (raise 2 t0) (raise 15 t3)))) (by decide) rfl
    · rcases f.c24 with t3|t3|t3
      · exact PairBudget.finish 15 ⟨0,0,0,0,0,0,0,201⟩ f.hu
            (mul (mul (raise 80 f.v1) (mul (raise 2 f.v16) (raise 16 t0))) (mul (raise 9 t1) (mul (raise 11 t2) (raise 25 t3)))) (by decide) rfl
      · exact PairBudget.finish 153 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (mul (raise 30 f.v0) (raise 413 f.v1)) (mul (raise 57 f.v2) (raise 10 f.v5))) (mul (mul (raise 728 f.v12) (raise 22 f.v16)) (mul (raise 211 t1) (raise 728 t3)))) (by decide) rfl
      · exact PairBudget.finish 3 ⟨8,0,0,0,0,0,0,38⟩ f.hu
            (mul (mul (raise 3 f.v1) (raise 2 f.v2)) (mul (raise 3 f.v10) (mul (raise 2 t0) (raise 15 t3)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step1 (f : Facts u)
    (t0 : cmp u ⟨0,0,0,2,1,0,0,0⟩ ⟨0,4,0,0,0,4,0,10⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c25 with t1|t1
  · rcases f.c1 with t2|t2
    · rcases f.c24 with t3|t3|t3
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,44⟩ f.hu
            (mul (mul (raise 10 f.v1) (mul (raise 2 f.v9) (raise 2 f.v12))) (mul (mul (raise 2 t0) t1) (mul (raise 4 t2) (raise 2 t3)))) (by decide) rfl
      · exact PairBudget.finish 4 ⟨6,0,0,0,0,0,0,47⟩ f.hu
            (mul (mul (raise 11 f.v1) (mul (raise 5 f.v2) (raise 4 f.v10))) (mul (raise 13 f.v12) (mul (raise 5 t0) (raise 13 t3)))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,1,0,0,0,0,0,16⟩ f.hu
            (mul (mul (raise 2 f.v1) (raise 2 f.v12)) (mul t1 (raise 5 t3))) (by decide) rfl
    · rcases f.c24 with t3|t3|t3
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,66⟩ f.hu
            (mul (mul (raise 16 f.v1) (mul (raise 8 f.v12) (raise 2 t0))) (mul (raise 4 t1) (mul (raise 2 t2) (raise 5 t3)))) (by decide) rfl
      · exact PairBudget.finish 4 ⟨6,0,0,0,0,0,0,47⟩ f.hu
            (mul (mul (raise 11 f.v1) (mul (raise 5 f.v2) (raise 4 f.v10))) (mul (raise 13 f.v12) (mul (raise 5 t0) (raise 13 t3)))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,1,0,0,0,0,0,16⟩ f.hu
            (mul (mul (raise 2 f.v1) (raise 2 f.v12)) (mul t1 (raise 5 t3))) (by decide) rfl
  · rcases f.c1 with t2|t2
    · rcases f.c24 with t3|t3|t3
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,19⟩ f.hu
            (mul (mul (raise 5 f.v1) (mul f.v9 f.v15)) (mul t0 (mul (raise 4 t2) t3))) (by decide) rfl
      · exact PairBudget.finish 4 ⟨0,0,0,0,0,0,0,75⟩ f.hu
            (mul (mul (raise 17 f.v1) (mul (raise 3 f.v2) (raise 6 f.v9))) (mul (mul (raise 5 f.v12) (raise 5 t0)) (mul (raise 8 t2) (raise 5 t3)))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,21⟩ f.hu
            (mul (mul (raise 4 f.v1) (raise 2 f.v9)) (mul t0 (mul (raise 3 t2) t3))) (by decide) rfl
    · rcases f.c28 with t3|t3
      · rcases f.c24 with t4|t4|t4
        · rcases f.c26 with t5|t5|t5|t5
          · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,22⟩ f.hu
                (mul (mul (raise 4 f.v1) (raise 2 f.v12)) (mul (raise 3 t4) (raise 2 t5))) (by decide) rfl
          · rcases f.c27 with t6|t6
            · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,10⟩ f.hu
                  (mul (mul (raise 4 f.v1) (raise 4 f.v12)) (mul (raise 3 t4) (mul (raise 2 t5) (raise 2 t6)))) (by decide) rfl
            · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,16⟩ f.hu
                  (mul (mul (raise 4 f.v1) (mul (raise 3 f.v12) t1)) (mul (mul (raise 2 t3) t4) (mul t5 t6))) (by decide) rfl
          · exact PairBudget.finish 4 ⟨0,0,0,0,0,3,0,91⟩ f.hu
                (mul (mul (raise 13 f.v1) (mul (raise 9 f.v12) t0)) (mul (raise 4 t1) (mul (raise 9 t2) (raise 5 t5)))) (by decide) rfl
          · rcases f.c29 with t6|t6|t6|t6|t6|t6
            · rcases f.c30 with t7|t7|t7|t7
              · exact PairBudget.finish 2 ⟨0,0,0,0,0,1,0,49⟩ f.hu
                    (mul (mul (raise 8 f.v1) (mul (raise 4 f.v12) (raise 4 t1))) (mul t2 (mul (raise 2 t5) (raise 2 t7)))) (by decide) rfl
              · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,35⟩ f.hu
                    (mul (mul (raise 5 f.v1) (mul (raise 5 f.v12) (raise 3 t1))) (mul (mul (raise 2 t2) (raise 3 t5)) (mul t6 (raise 2 t7)))) (by decide) rfl
              · exact PairBudget.finish 1 ⟨0,0,0,0,0,1,0,28⟩ f.hu
                    (mul (mul (raise 5 f.v1) (raise 2 f.v12)) (mul (raise 2 t1) (mul t2 t7))) (by decide) rfl
              · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,42⟩ f.hu
                    (mul (mul (raise 7 f.v1) (mul (raise 5 f.v12) t0)) (mul (mul (raise 3 t1) (raise 2 t2)) (mul t5 (raise 2 t7)))) (by decide) rfl
            · exact PairBudget.finish 2 ⟨1,0,0,0,0,0,0,37⟩ f.hu
                  (mul (mul (raise 5 f.v1) (mul (raise 5 f.v12) (raise 3 t1))) (mul (raise 4 t2) (mul (raise 3 t5) t6))) (by decide) rfl
            · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,15⟩ f.hu
                  (mul (mul (raise 3 f.v1) (mul (raise 3 f.v12) t1)) (mul (mul (raise 2 t2) t3) (mul t5 t6))) (by decide) rfl
            · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,46⟩ f.hu
                  (mul (mul (raise 7 f.v1) (mul (raise 4 f.v12) (raise 4 t1))) (mul (raise 2 t2) (mul (raise 2 t5) t6))) (by decide) rfl
            · exact PairBudget.finish 2 ⟨0,0,0,0,0,3,0,45⟩ f.hu
                  (mul (mul (raise 6 f.v1) (raise 4 f.v12)) (mul (raise 5 t2) (mul (raise 2 t5) (raise 2 t6)))) (by decide) rfl
            · exact PairBudget.finish 2 ⟨0,0,0,0,0,1,0,43⟩ f.hu
                  (mul (mul (raise 6 f.v1) (mul (raise 4 f.v12) (raise 2 t1))) (mul (raise 3 t2) (mul (raise 2 t5) (raise 2 t6)))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,16⟩ f.hu
              (mul (mul (raise 4 f.v1) (mul (raise 3 f.v12) t0)) (mul t2 (mul (raise 2 t3) t4))) (by decide) rfl
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,54⟩ f.hu
              (mul (mul (raise 10 f.v1) (mul (raise 7 f.v12) t0)) (mul (mul (raise 3 t1) t2) (mul (raise 4 t3) (raise 7 t4)))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,16⟩ f.hu
            (mul (mul (raise 2 f.v1) f.v4) (mul (raise 2 f.v12) (mul t1 (raise 5 t3)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma conclude (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c4 with t0|t0
  · exact step0 f t0
  · exact step1 f t0

set_option maxHeartbeats 5000000 in
lemma result {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (bk : AtCC.B2 b (q^β) (q^i) L)
    (hc : α ≤ β) (hr : q^(min α β) ∣ a+b+1) (_hk0 : 2*β ≤ i) (_hk1 : i ≤ 3*β) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hidx := d.index
  have u14 : (q^i) ≤ b^3*L*2^5 ∨
      (q^i) ≤ a*b*T*2^5 ∨
      (q^α)*(q^β)^2 ≤ b^3*L*2^5 ∨
      (q^α)*(q^β)^2 ≤ a*b*T*2^5 := by
    have hu := bc_11_9 d.d hr hc d.ht d.h1
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u24 : a*(q^α)*(q^β) ≤ b^2*L*2^4 ∨
      a*(q^α)*(q^β) ≤ a^2*T*2^4 ∨
      a*(q^α)*(q^β) ≤ a^2*b*L*2^4 := by
    have hu := bc_11_19 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (α+β) = α+β := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u25 : (q^β)^2 ≤ T^2*2^4 ∨
      (q^β)^2 ≤ b*L*T*2^4 := by
    have hu := bc_11_20 d.d hr hc d.ht d.h1
    have he : min (i) (β*2) = β*2 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u26 : (q^β)^2 ≤ a^2*T*2^4 ∨
      (q^β)^2 ≤ a^2*b*L*2^4 ∨
      (q^α)^3 ≤ a^2*T*2^4 ∨
      (q^α)^3 ≤ a^2*b*L*2^4 := by
    have hu := bc_11_21 d.d hr hc d.ht d.h1
    have he : min (i) (min (β*2) (α*3)) = min (β*2) (α*3) := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u27 : (q^i) ≤ b*T^2*2^5 ∨
      (q^i) ≤ b^2*L^2*2^5 := by
    have hu := bc_11_22 d.d hr hc d.ht d.h1
    have he : min (i) (β*3) = i := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u28 : (q^α)*(q^β) ≤ b*T*2^4 ∨
      (q^α)*(q^β) ≤ a*b*L*2^4 := by
    have hu := bc_11_23 d.d hr hc d.ht d.h1
    have he : min (i) (α+β) = α+β := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u29 : (q^i) ≤ b^2*L^2*2^7 ∨
      (q^i) ≤ a*T^2*2^7 ∨
      (q^i) ≤ a*b*L*T*2^7 ∨
      (q^α)*(q^β)^2 ≤ b^2*L^2*2^7 ∨
      (q^α)*(q^β)^2 ≤ a*T^2*2^7 ∨
      (q^α)*(q^β)^2 ≤ a*b*L*T*2^7 := by
    have hu := bc_11_24 d.d hr hc d.ht d.h1
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u30 : a*(q^β)^2 ≤ b^2*L*2^4 ∨
      a*(q^β)^2 ≤ a^2*b*T*2^4 ∨
      a*(q^α)^2*(q^β) ≤ b^2*L*2^4 ∨
      a*(q^α)^2*(q^β) ≤ a^2*b*T*2^4 := by
    have hu := bc_11_25 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*2) (α*2+β)) = min (β*2) (α*2+β) := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have hf := Facts.mk d.hu
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hf
  have ho := conclude (hf d.d.hab.le d.bigA d.bigB d.ht d.h7 d.hl (Nat.pow_le_pow_right d.d.pq.pos hc) (by simpa only [min_eq_left hc] using d.common) d.size bk.v14 bk.v17 bk.v18 bk.c15 bk.c16 bk.c21 bk.c22 u14 u24 u25 u26 u27 u28 u29 u30)
  simpa only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ho

end stage1120

namespace stage1130
open PairBudget

private structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v1 : cmp u ⟨0,0,1,0,0,0,0,1⟩ ⟨2,0,0,0,0,0,0,0⟩
  v2 : cmp u ⟨1,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩
  v3 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨0,0,0,0,1,0,0,0⟩
  v8 : cmp u ⟨0,4,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,4⟩
  v9 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,1,0,0,0,0⟩
  v10 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩
  v12 : cmp u ⟨0,2,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩
  v14 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩
  c2 : cmp u ⟨0,6,0,6,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,14⟩ ∨
    cmp u ⟨0,1,0,6,0,0,0,0⟩ ⟨0,0,0,0,2,1,0,14⟩ ∨
    cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,7,0,0,0,3,0,14⟩
  c3 : cmp u ⟨0,4,0,3,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,7⟩ ∨
    cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,3,0,0,0,2,0,7⟩
  c4 : cmp u ⟨0,5,0,6,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,10⟩ ∨
    cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,3,0,0,1,2,0,10⟩ ∨
    cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,6,0,0,0,3,0,10⟩
  c5 : cmp u ⟨0,7,0,6,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,10⟩ ∨
    cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,2,0,0,1,3,0,10⟩
  c6 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,2⟩ ∨
    cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨1,0,0,0,0,1,0,2⟩
  c10 : cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,2,0,0,0,1,0,4⟩ ∨
    cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨2,1,0,0,0,1,0,4⟩ ∨
    cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨4,0,0,0,0,1,0,4⟩
  c11 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,1,0,0,0,0,1,5⟩ ∨
    cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,5⟩
  c12 : cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨1,2,0,0,0,1,0,7⟩ ∨
    cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨6,0,0,0,0,1,0,7⟩ ∨
    cmp u ⟨1,0,3,0,0,0,0,0⟩ ⟨1,2,0,0,0,1,0,7⟩ ∨
    cmp u ⟨1,0,3,0,0,0,0,0⟩ ⟨6,0,0,0,0,1,0,7⟩
  c22 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,6⟩ ∨
    cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,1,0,0,0,1,0,6⟩ ∨
    cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨5,0,0,0,0,1,0,6⟩ ∨
    cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,6⟩ ∨
    cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,1,0,0,0,1,0,6⟩ ∨
    cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨5,0,0,0,0,1,0,6⟩
  c23 : cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,6⟩ ∨
    cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨2,1,0,0,0,0,1,6⟩ ∨
    cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨2,3,0,0,0,1,0,6⟩ ∨
    cmp u ⟨1,0,2,2,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,6⟩ ∨
    cmp u ⟨1,0,2,2,0,0,0,0⟩ ⟨2,1,0,0,0,0,1,6⟩ ∨
    cmp u ⟨1,0,2,2,0,0,0,0⟩ ⟨2,3,0,0,0,1,0,6⟩
  c32 : cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,5⟩ ∨
    cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨0,1,0,0,0,1,0,5⟩ ∨
    cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨3,0,0,0,0,1,0,5⟩

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma step0 (f : Facts u)
    (t2 : cmp u ⟨0,1,0,6,0,0,0,0⟩ ⟨0,0,0,0,2,1,0,14⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c11 with t3|t3
  · exact PairBudget.finish 1 ⟨0,0,0,0,0,5,0,30⟩ f.hu
        (mul (mul (raise 5 f.v1) f.v2) (mul (raise 2 f.v10) (mul (raise 2 f.v12) (raise 2 t3)))) (by decide) rfl
  · rcases f.c10 with t4|t4|t4
    · rcases f.c12 with t5|t5|t5|t5
      · rcases f.c22 with t6|t6|t6|t6|t6|t6
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,7,0,53⟩ f.hu
              (mul (mul (raise 14 f.v1) (mul (raise 2 f.v12) (raise 2 t2))) (mul t4 (mul (raise 5 t5) (raise 2 t6)))) (by decide) rfl
        · exact PairBudget.finish 7 ⟨0,0,0,0,0,17,0,155⟩ f.hu
              (mul (mul (raise 34 f.v1) (raise 7 t2)) (mul (raise 5 t4) (mul (raise 5 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,4,0,42⟩ f.hu
              (mul (mul (raise 8 f.v1) (raise 2 t2)) (mul (raise 3 t4) t6)) (by decide) rfl
        · rcases f.c23 with t7|t7|t7|t7|t7|t7
          · exact PairBudget.finish 3 ⟨0,0,0,0,0,10,0,75⟩ f.hu
                (mul (mul (raise 15 f.v1) (raise 2 f.v12)) (mul (raise 2 t2) (mul (raise 2 t6) (raise 3 t7)))) (by decide) rfl
          · exact PairBudget.finish 3 ⟨0,0,0,0,0,8,0,48⟩ f.hu
                (mul (mul (raise 12 f.v1) (mul (raise 4 f.v12) t2)) (mul (raise 6 t5) (mul t6 (raise 3 t7)))) (by decide) rfl
          · exact PairBudget.finish 9 ⟨0,0,0,0,0,23,0,171⟩ f.hu
                (mul (mul (raise 39 f.v1) (mul (raise 4 f.v12) (raise 7 t2))) (mul (raise 12 t5) (mul (raise 4 t6) (raise 3 t7)))) (by decide) rfl
          · exact PairBudget.finish 9 ⟨0,0,0,0,0,25,0,195⟩ f.hu
                (mul (mul (raise 42 f.v1) (mul (raise 2 f.v12) (raise 8 t2))) (mul (raise 9 t5) (mul (raise 2 t6) (raise 3 t7)))) (by decide) rfl
          · exact PairBudget.finish 9 ⟨0,0,0,0,0,23,0,168⟩ f.hu
                (mul (mul (raise 39 f.v1) (mul (raise 4 f.v12) (raise 7 t2))) (mul (raise 15 t5) (mul t6 (raise 3 t7)))) (by decide) rfl
          · exact PairBudget.finish 15 ⟨0,0,0,0,0,38,0,291⟩ f.hu
                (mul (mul (raise 66 f.v1) (mul (raise 4 f.v12) (raise 13 t2))) (mul (raise 21 t5) (mul (raise 4 t6) (raise 3 t7)))) (by decide) rfl
        · exact PairBudget.finish 7 ⟨0,0,0,0,0,17,0,148⟩ f.hu
              (mul (mul (raise 33 f.v1) (raise 7 t2)) (mul (raise 3 t4) (mul (raise 7 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,4,0,35⟩ f.hu
              (mul (mul (raise 7 f.v1) (raise 2 t2)) (mul t4 (mul (raise 2 t5) t6))) (by decide) rfl
      · rcases f.c22 with t6|t6|t6|t6|t6|t6
        · exact PairBudget.finish 5 ⟨2,0,0,0,0,0,0,5⟩ f.hu
              (mul (mul (raise 6 f.v12) (raise 2 t2)) (mul (raise 12 t4) (mul (raise 11 t5) (raise 6 t6)))) (by decide) rfl
        · exact PairBudget.finish 7 ⟨0,0,0,0,0,12,0,125⟩ f.hu
              (mul (mul (raise 24 f.v1) (raise 7 t2)) (mul (raise 10 t4) (mul (raise 5 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,4,0,42⟩ f.hu
              (mul (mul (raise 8 f.v1) (raise 2 t2)) (mul (raise 3 t4) t6)) (by decide) rfl
        · rcases f.c23 with t7|t7|t7|t7|t7|t7
          · exact PairBudget.finish 21 ⟨0,0,0,0,0,10,0,75⟩ f.hu
                (mul (mul (raise 14 f.v12) (mul (raise 14 t2) (raise 30 t4))) (mul (raise 45 t5) (mul (raise 14 t6) (raise 6 t7)))) (by decide) rfl
          · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,13⟩ f.hu
                (mul (mul (raise 2 f.v1) (raise 2 f.v12)) (mul (raise 2 t4) (mul t5 (raise 2 t7)))) (by decide) rfl
          · exact PairBudget.finish 15 ⟨0,0,0,0,0,41,0,357⟩ f.hu
                (mul (mul (raise 69 f.v1) (mul (raise 4 f.v12) (raise 13 t2))) (mul (raise 12 t4) (mul (raise 4 t6) (raise 9 t7)))) (by decide) rfl
          · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,52⟩ f.hu
                (mul (mul (raise 10 f.v1) (raise 2 t2)) (mul t4 t7)) (by decide) rfl
          · exact PairBudget.finish 47 ⟨0,0,0,8,0,34,0,251⟩ f.hu
                (mul (mul (raise 38 f.v12) (raise 28 t2)) (mul (raise 80 t4) (mul (raise 93 t5) (raise 38 t7)))) (by decide) rfl
          · exact PairBudget.finish 3 ⟨0,0,0,0,0,7,0,65⟩ f.hu
                (mul (mul (raise 12 f.v1) (raise 3 t2)) (mul (raise 3 t4) (mul t5 t7))) (by decide) rfl
        · exact PairBudget.finish 5 ⟨0,4,7,4,0,0,0,1⟩ f.hu
              (mul (raise 5 t2) (mul (raise 9 t5) (raise 11 t6))) (by decide) rfl
        · exact PairBudget.finish 10 ⟨0,0,3,0,0,4,0,64⟩ f.hu
              (mul (mul (raise 10 t2) (raise 15 t4)) (mul (raise 10 t5) (raise 11 t6))) (by decide) rfl
      · exact PairBudget.finish 6 ⟨0,0,0,0,0,17,0,138⟩ f.hu
            (mul (mul (raise 27 f.v1) (raise 6 t2)) (mul (raise 2 t3) (raise 5 t5))) (by decide) rfl
      · exact PairBudget.finish 6 ⟨0,0,0,0,0,12,0,108⟩ f.hu
            (mul (mul (raise 17 f.v1) (raise 6 t2)) (mul (raise 2 t3) (mul (raise 5 t4) (raise 5 t5)))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,6,0,64⟩ f.hu
          (mul (mul (raise 11 f.v1) (raise 3 t2)) (mul t3 (raise 5 t4))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,18⟩ f.hu
          (mul (mul (raise 2 f.v1) f.v2) (mul f.v10 (mul t2 (raise 2 t4)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step1 (f : Facts u)
    (t0 : cmp u ⟨0,7,0,6,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,10⟩)
    (t1 : cmp u ⟨0,4,0,3,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,7⟩)
    (t2 : cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,7,0,0,0,3,0,14⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c10 with t3|t3|t3
  · rcases f.c4 with t4|t4|t4
    · rcases f.c22 with t5|t5|t5|t5|t5|t5
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,5,0,51⟩ f.hu
            (mul (mul (raise 10 f.v1) (mul f.v12 t2)) (mul (raise 2 t3) (mul t4 t5))) (by decide) rfl
      · exact PairBudget.finish 24 ⟨0,0,0,0,0,60,0,652⟩ f.hu
            (mul (mul (raise 120 f.v1) (raise 11 t2)) (mul (raise 24 t3) (mul (raise 16 t4) (raise 3 t5)))) (by decide) rfl
      · exact PairBudget.finish 6 ⟨0,0,0,0,0,12,0,142⟩ f.hu
            (mul (mul (raise 24 f.v1) (raise 2 t2)) (mul (raise 9 t3) (mul (raise 4 t4) (raise 3 t5)))) (by decide) rfl
      · exact PairBudget.finish 36 ⟨0,0,0,0,0,93,0,922⟩ f.hu
            (mul (mul (raise 171 f.v1) (mul (raise 15 f.v12) (raise 23 t2))) (mul (raise 18 t3) (mul (raise 19 t4) (raise 15 t5)))) (by decide) rfl
      · exact PairBudget.finish 42 ⟨0,0,0,0,0,106,0,1139⟩ f.hu
            (mul (mul (raise 207 f.v1) (raise 21 t2)) (mul (raise 36 t3) (mul (raise 28 t4) (raise 5 t5)))) (by decide) rfl
      · exact PairBudget.finish 12 ⟨0,0,0,0,0,26,0,289⟩ f.hu
            (mul (mul (raise 47 f.v1) (raise 6 t2)) (mul (raise 11 t3) (mul (raise 8 t4) (raise 5 t5)))) (by decide) rfl
    · rcases f.c22 with t5|t5|t5|t5|t5|t5
      · exact PairBudget.finish 8 ⟨5,0,0,0,0,19,0,192⟩ f.hu
            (mul (mul (raise 38 f.v1) (raise 10 f.v12)) (mul (raise 9 t3) (mul (raise 6 t4) (raise 10 t5)))) (by decide) rfl
      · exact PairBudget.finish 10 ⟨0,0,0,0,0,18,0,269⟩ f.hu
            (mul (mul (raise 45 f.v1) (raise 14 f.v3)) (mul (raise 3 f.v8) (mul (raise 11 f.v9) (raise 32 t5)))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,10⟩ f.hu
            (mul (mul f.v1 t1) (mul (raise 3 t3) (raise 2 t5))) (by decide) rfl
      · exact PairBudget.finish 12 ⟨5,0,0,0,0,31,0,318⟩ f.hu
            (mul (mul (raise 52 f.v1) (raise 10 f.v12)) (mul t3 (mul (raise 14 t4) (raise 10 t5)))) (by decide) rfl
      · exact PairBudget.finish 18 ⟨0,0,0,0,0,53,0,589⟩ f.hu
            (mul (mul (raise 81 f.v1) (raise 3 f.v8)) (mul (raise 19 f.v14) (mul (raise 11 t4) (raise 15 t5)))) (by decide) rfl
      · exact PairBudget.finish 39 ⟨0,0,0,0,0,34,0,614⟩ f.hu
            (mul (mul (raise 11 f.v14) (raise 9 t0)) (mul (raise 24 t3) (mul (raise 31 t4) (raise 75 t5)))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,6,0,82⟩ f.hu
          (mul (mul (raise 15 f.v1) (raise 3 t1)) (mul (raise 3 t3) (raise 2 t4))) (by decide) rfl
  · rcases f.c4 with t4|t4|t4
    · exact PairBudget.finish 9 ⟨0,0,0,0,0,15,0,202⟩ f.hu
          (mul (mul (raise 33 f.v1) (raise 3 t1)) (mul (raise 5 t2) (mul (raise 15 t3) (raise 4 t4)))) (by decide) rfl
    · rcases f.c22 with t5|t5|t5|t5|t5|t5
      · exact PairBudget.finish 15 ⟨0,0,0,0,0,24,0,355⟩ f.hu
            (mul (mul (raise 55 f.v1) (mul (raise 3 f.v12) (raise 7 t1))) (mul (raise 25 t3) (mul (raise 13 t4) (raise 3 t5)))) (by decide) rfl
      · exact PairBudget.finish 33 ⟨0,0,0,0,0,51,0,790⟩ f.hu
            (mul (mul (raise 121 f.v1) (raise 19 t1)) (mul (raise 55 t3) (mul (raise 28 t4) (raise 3 t5)))) (by decide) rfl
      · exact PairBudget.finish 5 ⟨0,0,0,0,0,6,0,108⟩ f.hu
            (mul (mul (raise 15 f.v1) (raise 3 t1)) (mul (raise 10 t3) (mul (raise 4 t4) t5))) (by decide) rfl
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,6,0,76⟩ f.hu
            (mul (mul (raise 12 f.v1) (mul f.v12 t1)) (mul (raise 3 t3) (mul (raise 3 t4) t5))) (by decide) rfl
      · exact PairBudget.finish 9 ⟨0,0,0,0,0,15,0,221⟩ f.hu
            (mul (mul (raise 34 f.v1) (raise 5 t1)) (mul (raise 13 t3) (mul (raise 8 t4) t5))) (by decide) rfl
      · exact PairBudget.finish 9 ⟨0,0,0,0,0,12,0,197⟩ f.hu
            (mul (mul (raise 26 f.v1) (raise 5 t1)) (mul (raise 14 t3) (mul (raise 8 t4) (raise 3 t5)))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,4,0,66⟩ f.hu
          (mul (mul (raise 11 f.v1) (raise 3 t1)) (mul t2 (mul (raise 5 t3) t4))) (by decide) rfl
  · exact PairBudget.finish 3 ⟨0,1,0,0,0,0,0,32⟩ f.hu
        (mul (mul (raise 3 f.v10) (raise 3 t1)) (mul (raise 2 t2) (raise 9 t3))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma conclude (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c5 with t0|t0
  · rcases f.c3 with t1|t1
    · rcases f.c2 with t2|t2|t2
      · rcases f.c11 with t3|t3
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,5,0,30⟩ f.hu
              (mul (mul (raise 5 f.v1) f.v2) (mul (raise 2 f.v10) (mul (raise 2 f.v12) (raise 2 t3)))) (by decide) rfl
        · rcases f.c10 with t4|t4|t4
          · exact PairBudget.finish 3 ⟨0,0,0,0,0,9,0,80⟩ f.hu
                (mul (mul (raise 15 f.v1) (raise 2 t2)) (mul (raise 3 t3) (raise 3 t4))) (by decide) rfl
          · exact PairBudget.finish 3 ⟨0,0,0,0,0,9,0,74⟩ f.hu
                (mul (mul (raise 12 f.v1) (raise 3 f.v10)) (mul (raise 2 t2) (mul (raise 3 t3) (raise 3 t4)))) (by decide) rfl
          · exact PairBudget.finish 3 ⟨0,0,0,0,0,9,0,68⟩ f.hu
                (mul (mul (raise 9 f.v1) (raise 6 f.v10)) (mul (raise 2 t2) (mul (raise 3 t3) (raise 3 t4)))) (by decide) rfl
      · exact step0 f t2
      · exact step1 f t0 t1 t2
    · rcases f.c32 with t2|t2|t2
      · rcases f.c22 with t3|t3|t3|t3|t3|t3
        · exact PairBudget.finish 36 ⟨0,0,0,0,0,40,0,761⟩ f.hu
              (mul (mul (raise 162 f.v1) (mul (raise 48 f.v12) (raise 6 t0))) (mul (raise 70 t1) (mul (raise 45 t2) (raise 3 t3)))) (by decide) rfl
        · exact PairBudget.finish 48 ⟨0,0,0,0,0,53,0,1024⟩ f.hu
              (mul (mul (raise 216 f.v1) (mul (raise 60 f.v12) (raise 9 t0))) (mul (raise 92 t1) (mul (raise 60 t2) (raise 3 t3)))) (by decide) rfl
        · exact PairBudget.finish 21 ⟨0,0,0,0,0,20,0,412⟩ f.hu
              (mul (mul (raise 87 f.v1) (mul (raise 30 f.v12) (raise 3 t0))) (mul (raise 41 t1) (mul (raise 30 t2) (raise 3 t3)))) (by decide) rfl
        · exact PairBudget.finish 30 ⟨0,0,0,0,0,34,0,650⟩ f.hu
              (mul (mul (raise 135 f.v1) (mul (raise 36 f.v12) (raise 6 t0))) (mul (raise 58 t1) (mul (raise 33 t2) (raise 3 t3)))) (by decide) rfl
        · exact PairBudget.finish 42 ⟨0,0,0,0,0,47,0,913⟩ f.hu
              (mul (mul (raise 189 f.v1) (mul (raise 48 f.v12) (raise 9 t0))) (mul (raise 80 t1) (mul (raise 48 t2) (raise 3 t3)))) (by decide) rfl
        · exact PairBudget.finish 15 ⟨0,0,0,0,0,14,0,301⟩ f.hu
              (mul (mul (raise 60 f.v1) (mul (raise 18 f.v12) (raise 3 t0))) (mul (raise 29 t1) (mul (raise 18 t2) (raise 3 t3)))) (by decide) rfl
      · exact PairBudget.finish 6 ⟨6,0,0,0,0,5,0,133⟩ f.hu
            (mul (mul (raise 24 f.v1) (raise 3 t0)) (mul (raise 8 t1) (raise 9 t2))) (by decide) rfl
      · exact PairBudget.finish 6 ⟨2,0,0,0,0,0,0,80⟩ f.hu
            (mul (mul (raise 5 f.v1) (raise 9 f.v10)) (mul (raise 3 t0) (mul (raise 8 t1) (raise 14 t2)))) (by decide) rfl
  · rcases f.c6 with t1|t1
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,1,0,56⟩ f.hu
          (mul (mul (raise 9 f.v1) (raise 4 f.v9)) (mul f.v12 (mul (raise 3 t0) t1))) (by decide) rfl
    · exact PairBudget.finish 4 ⟨0,0,0,0,0,0,0,109⟩ f.hu
          (mul (mul (raise 17 f.v1) f.v8) (mul (raise 9 f.v9) (mul (raise 6 t0) (raise 2 t1)))) (by decide) rfl

set_option maxHeartbeats 5000000 in
lemma result {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (bk : AtCC.B3 b (q^β) (q^i) L)
    (hc : α ≤ β) (hr : q^(min α β) ∣ a+b+1) (_hk0 : 3*β ≤ i) (_hk1 : i ≤ 4*β) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hidx := d.index
  have u6 : (q^α) ≤ T*2^2 ∨
      (q^α) ≤ a*L*2^2 := by
    have hu := bc_11_0 d.d hr hc d.ht d.h1
    have he : min (i) (α) = α := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u10 : a*(q^α)^2 ≤ b^2*L*2^4 ∨
      a*(q^α)^2 ≤ a^2*b*L*2^4 ∨
      a*(q^α)^2 ≤ a^4*L*2^4 := by
    have hu := bc_11_4 d.d hr hc d.hbA d.ht d.h1
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u11 : (q^β)^3 ≤ b*T*2^5 ∨
      (q^β)^3 ≤ b^4*L*2^5 := by
    have hu := bc_11_5 d.d hr hc d.ht d.h1
    have he : min (i) (β*3) = β*3 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u12 : a*(q^α)*(q^β) ≤ a*b^2*L*2^7 ∨
      a*(q^α)*(q^β) ≤ a^6*L*2^7 ∨
      a*(q^α)^3 ≤ a*b^2*L*2^7 ∨
      a*(q^α)^3 ≤ a^6*L*2^7 := by
    have hu := bc_11_6 d.d hr hc d.hbA d.ht d.h1
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u22 : (q^β)^2 ≤ T*2^6 ∨
      (q^β)^2 ≤ b*L*2^6 ∨
      (q^β)^2 ≤ a^5*L*2^6 ∨
      (q^α)^3 ≤ T*2^6 ∨
      (q^α)^3 ≤ b*L*2^6 ∨
      (q^α)^3 ≤ a^5*L*2^6 := by
    have hu := bc_11_16 d.d hr hc d.ht d.h1
    have he : min (i) (min (β*2) (α*3)) = min (β*2) (α*3) := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u23 : a*(q^β)^3 ≤ b^4*L*2^6 ∨
      a*(q^β)^3 ≤ a^2*b*T*2^6 ∨
      a*(q^β)^3 ≤ a^2*b^3*L*2^6 ∨
      a*(q^α)^2*(q^β)^2 ≤ b^4*L*2^6 ∨
      a*(q^α)^2*(q^β)^2 ≤ a^2*b*T*2^6 ∨
      a*(q^α)^2*(q^β)^2 ≤ a^2*b^3*L*2^6 := by
    have hu := bc_11_17 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*3) (α*2+β*2)) = min (β*3) (α*2+β*2) := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u32 : (q^α)^2 ≤ T*2^5 ∨
      (q^α)^2 ≤ b*L*2^5 ∨
      (q^α)^2 ≤ a^3*L*2^5 := by
    have hu := bc_11_26 d.d hr hc d.ht d.h1
    have he : min (i) (α*2) = α*2 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have hf := Facts.mk d.hu
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hf
  have ho := conclude (hf d.bigA d.bigB d.h3 d.v12 (Nat.pow_le_pow_right d.d.pq.pos hc) (by simpa only [min_eq_left hc] using d.common) d.size bk.v13 bk.c16 bk.c17 bk.c19 bk.c20 u6 u10 u11 u12 u22 u23 u32)
  simpa only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ho

end stage1130

namespace stage1010
open PairBudget

private structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v1 : cmp u ⟨0,0,1,0,0,0,0,1⟩ ⟨2,0,0,0,0,0,0,0⟩
  v4 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,0,0,1,0⟩
  v8 : cmp u ⟨0,4,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,4⟩
  v10 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩
  v12 : cmp u ⟨0,2,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩
  v14 : cmp u ⟨0,0,0,7,0,0,0,0⟩ ⟨0,4,0,0,0,6,0,23⟩

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma conclude (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  exact PairBudget.finish 8 ⟨0,0,0,0,0,0,0,145⟩ f.hu
      (mul (mul (raise 36 f.v1) (mul (raise 2 f.v4) (raise 7 f.v8))) (mul (raise 20 f.v10) (mul (raise 2 f.v12) (raise 7 f.v14)))) (by decide) rfl

set_option maxHeartbeats 5000000 in
lemma result {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (bk : AtCC.B1 b (q^β) (q^i) L)
    (hc : α ≤ β) (_hk0 : 1*β ≤ i) (_hk1 : i ≤ 2*β) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hf := Facts.mk d.hu
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hf
  have ho := conclude (hf d.bigA d.ht d.v12 (by simpa only [min_eq_left hc] using d.common) d.size bk.v17)
  simpa only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ho

end stage1010

end AtBC

end RedBOneOutsideHighValuationAux
