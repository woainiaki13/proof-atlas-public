import Conjectures.OddPerfect.RedBOneOutsideHighValuation.BCCases0

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace AtBC

namespace stage0043
open PairBudget

private structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩
  v1 : cmp u ⟨0,0,1,0,0,0,0,1⟩ ⟨2,0,0,0,0,0,0,0⟩
  v7 : cmp u ⟨0,0,0,0,0,0,0,2⟩ ⟨0,0,0,0,0,1,0,0⟩
  v12 : cmp u ⟨0,2,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩
  v18 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩
  c0 : cmp u ⟨3,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,1,0,0,7⟩ ∨
    cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩
  c4 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,4⟩ ∨
    cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨1,1,0,0,0,0,1,4⟩
  c5 : cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨0,3,0,0,0,2,0,8⟩ ∨
    cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨1,0,0,0,0,0,2,8⟩ ∨
    cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨1,1,0,0,0,1,1,8⟩
  c7 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,2,0,0,0,0,1,8⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩ ∨
    cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,8⟩ ∨
    cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩
  c8 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,2,0,0,0,0,1,7⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,4,0,0,0,1,0,7⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨2,1,0,0,0,0,1,7⟩ ∨
    cmp u ⟨1,0,0,6,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,7⟩ ∨
    cmp u ⟨1,0,0,6,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,7⟩ ∨
    cmp u ⟨1,0,0,6,0,0,0,0⟩ ⟨2,1,0,0,0,0,1,7⟩
  c12 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,8⟩ ∨
    cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨1,0,0,0,0,0,2,8⟩ ∨
    cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨3,0,0,0,0,2,0,8⟩
  c15 : cmp u ⟨1,0,0,1,1,0,0,0⟩ ⟨0,2,0,0,0,0,2,11⟩ ∨
    cmp u ⟨1,0,0,1,1,0,0,0⟩ ⟨0,3,0,0,0,1,1,11⟩ ∨
    cmp u ⟨1,0,0,1,1,0,0,0⟩ ⟨2,2,0,0,0,2,0,11⟩ ∨
    cmp u ⟨1,0,1,3,0,0,0,0⟩ ⟨0,2,0,0,0,0,2,11⟩ ∨
    cmp u ⟨1,0,1,3,0,0,0,0⟩ ⟨0,3,0,0,0,1,1,11⟩ ∨
    cmp u ⟨1,0,1,3,0,0,0,0⟩ ⟨2,2,0,0,0,2,0,11⟩
  c22 : cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,2,7⟩
  c27 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,3,0,0,0,2,0,10⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨1,0,0,0,0,0,2,10⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨1,1,0,0,0,1,1,10⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨2,2,0,0,0,2,0,10⟩ ∨
    cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨0,3,0,0,0,2,0,10⟩ ∨
    cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨1,0,0,0,0,0,2,10⟩ ∨
    cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨1,1,0,0,0,1,1,10⟩ ∨
    cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨2,2,0,0,0,2,0,10⟩

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma step0 (f : Facts u)
    (t1 : cmp u ⟨3,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,1,0,0,7⟩)
    (t2 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,8⟩)
    (t3 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c4 with t4|t4
  · rcases f.c5 with t5|t5|t5
    · rcases f.c15 with t6|t6|t6|t6|t6|t6
      · exact PairBudget.finish 8 ⟨0,0,0,0,0,20,0,195⟩ f.hu
            (mul (mul (raise 49 f.v1) (mul (raise 14 f.v12) (raise 3 t1))) (mul (raise 12 t2) (mul (raise 4 t5) t6))) (by decide) rfl
      · exact PairBudget.finish 4 ⟨0,0,0,0,0,11,0,97⟩ f.hu
            (mul (mul (raise 25 f.v1) (mul (raise 7 f.v12) (raise 2 t1))) (mul (raise 6 t2) (mul t5 t6))) (by decide) rfl
      · exact PairBudget.finish 4 ⟨0,0,0,0,0,12,0,99⟩ f.hu
            (mul (mul (raise 25 f.v1) (raise 6 f.v12)) (mul (raise 3 t1) (mul (raise 6 t2) t6))) (by decide) rfl
      · exact PairBudget.finish 7 ⟨0,0,0,0,0,17,0,173⟩ f.hu
            (mul (mul (raise 42 f.v1) (mul (raise 12 f.v12) (raise 2 t1))) (mul (raise 10 t2) (mul (raise 4 t5) t6))) (by decide) rfl
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,8,0,75⟩ f.hu
            (mul (mul (raise 18 f.v1) (mul (raise 5 f.v12) t1)) (mul (raise 4 t2) (mul t5 t6))) (by decide) rfl
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,9,0,77⟩ f.hu
            (mul (mul (raise 18 f.v1) (raise 4 f.v12)) (mul (raise 2 t1) (mul (raise 4 t2) t6))) (by decide) rfl
    · exact PairBudget.finish 29 ⟨3,0,0,0,0,103,0,846⟩ f.hu
          (mul (mul (raise 168 f.v1) (raise 46 f.v12)) (mul (raise 12 t1) (mul (raise 42 t4) (raise 23 t5)))) (by decide) rfl
    · exact PairBudget.finish 12 ⟨6,0,0,0,0,22,0,266⟩ f.hu
          (mul (mul (raise 60 f.v1) (raise 23 f.v12)) (mul t1 (mul (raise 15 t4) (raise 23 t5)))) (by decide) rfl
  · rcases f.c5 with t5|t5|t5
    · exact PairBudget.finish 6 ⟨0,0,0,0,0,26,0,172⟩ f.hu
          (mul (mul (raise 36 f.v1) (mul (raise 9 f.v12) (raise 5 t1))) (mul (raise 2 t3) (mul (raise 9 t4) t5))) (by decide) rfl
    · exact PairBudget.finish 4 ⟨0,0,0,0,0,17,0,99⟩ f.hu
          (mul (mul (raise 24 f.v1) (mul (raise 8 f.v12) (raise 3 t1))) (mul (raise 3 t3) (mul (raise 6 t4) t5))) (by decide) rfl
    · exact PairBudget.finish 6 ⟨0,0,0,0,0,26,0,163⟩ f.hu
          (mul (mul (raise 36 f.v1) (mul (raise 10 f.v12) (raise 5 t1))) (mul (raise 3 t3) (mul (raise 9 t4) t5))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step1 (f : Facts u)
    (t1 : cmp u ⟨3,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,1,0,0,7⟩)
    (t2 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,8⟩)
    (t3 : cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c4 with t4|t4
  · rcases f.c5 with t5|t5|t5
    · rcases f.c15 with t6|t6|t6|t6|t6|t6
      · exact PairBudget.finish 8 ⟨0,0,0,0,0,20,0,195⟩ f.hu
            (mul (mul (raise 49 f.v1) (mul (raise 14 f.v12) (raise 3 t1))) (mul (raise 12 t2) (mul (raise 4 t5) t6))) (by decide) rfl
      · exact PairBudget.finish 4 ⟨0,0,0,0,0,11,0,97⟩ f.hu
            (mul (mul (raise 25 f.v1) (mul (raise 7 f.v12) (raise 2 t1))) (mul (raise 6 t2) (mul t5 t6))) (by decide) rfl
      · exact PairBudget.finish 4 ⟨0,0,0,0,0,12,0,99⟩ f.hu
            (mul (mul (raise 25 f.v1) (raise 6 f.v12)) (mul (raise 3 t1) (mul (raise 6 t2) t6))) (by decide) rfl
      · exact PairBudget.finish 7 ⟨0,0,0,0,0,17,0,173⟩ f.hu
            (mul (mul (raise 42 f.v1) (mul (raise 12 f.v12) (raise 2 t1))) (mul (raise 10 t2) (mul (raise 4 t5) t6))) (by decide) rfl
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,8,0,75⟩ f.hu
            (mul (mul (raise 18 f.v1) (mul (raise 5 f.v12) t1)) (mul (raise 4 t2) (mul t5 t6))) (by decide) rfl
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,9,0,77⟩ f.hu
            (mul (mul (raise 18 f.v1) (raise 4 f.v12)) (mul (raise 2 t1) (mul (raise 4 t2) t6))) (by decide) rfl
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,7,0,58⟩ f.hu
          (mul (mul (raise 12 f.v1) (mul (raise 3 f.v12) t1)) (mul t2 (mul (raise 2 t4) t5))) (by decide) rfl
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,54⟩ f.hu
          (mul (mul (raise 12 f.v1) (mul (raise 3 f.v12) t1)) (mul (raise 2 t2) (mul t4 t5))) (by decide) rfl
  · rcases f.c8 with t5|t5|t5|t5|t5|t5
    · exact PairBudget.finish 6 ⟨0,0,0,0,0,27,0,175⟩ f.hu
          (mul (mul (raise 35 f.v1) (mul (raise 9 f.v12) (raise 4 t1))) (mul (raise 3 t3) (mul (raise 8 t4) t5))) (by decide) rfl
    · rcases f.c5 with t6|t6|t6
      · exact PairBudget.finish 6 ⟨0,0,0,0,0,26,0,174⟩ f.hu
            (mul (mul (raise 36 f.v1) (mul (raise 9 f.v12) (raise 5 t1))) (mul (raise 9 t4) (mul (raise 2 t5) t6))) (by decide) rfl
      · exact PairBudget.finish 4 ⟨0,0,0,0,0,17,0,102⟩ f.hu
            (mul (mul (raise 24 f.v1) (mul (raise 8 f.v12) (raise 3 t1))) (mul (raise 6 t4) (mul (raise 3 t5) t6))) (by decide) rfl
      · exact PairBudget.finish 6 ⟨0,0,0,0,0,26,0,166⟩ f.hu
            (mul (mul (raise 36 f.v1) (mul (raise 10 f.v12) (raise 5 t1))) (mul (raise 9 t4) (mul (raise 3 t5) t6))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,4,0,1⟩ f.hu
          (mul (mul (raise 5 f.v1) (mul (raise 4 f.v12) t1)) (mul t3 (mul t4 (raise 3 t5)))) (by decide) rfl
    · exact PairBudget.finish 7 ⟨0,0,0,0,0,32,0,214⟩ f.hu
          (mul (mul (raise 41 f.v1) (mul (raise 9 f.v12) (raise 5 t1))) (mul (raise 3 t3) (mul (raise 8 t4) t5))) (by decide) rfl
    · rcases f.c5 with t6|t6|t6
      · exact PairBudget.finish 8 ⟨0,0,0,0,0,36,0,252⟩ f.hu
            (mul (mul (raise 48 f.v1) (mul (raise 9 f.v12) (raise 7 t1))) (mul (raise 9 t4) (mul (raise 2 t5) t6))) (by decide) rfl
      · exact PairBudget.finish 7 ⟨0,0,0,0,0,32,0,219⟩ f.hu
            (mul (mul (raise 42 f.v1) (mul (raise 8 f.v12) (raise 6 t1))) (mul (raise 6 t4) (mul (raise 3 t5) t6))) (by decide) rfl
      · exact PairBudget.finish 9 ⟨0,0,0,0,0,41,0,283⟩ f.hu
            (mul (mul (raise 54 f.v1) (mul (raise 10 f.v12) (raise 8 t1))) (mul (raise 9 t4) (mul (raise 3 t5) t6))) (by decide) rfl
    · exact PairBudget.finish 4 ⟨0,0,0,0,0,19,0,118⟩ f.hu
          (mul (mul (raise 23 f.v1) (mul (raise 4 f.v12) (raise 4 t1))) (mul t3 (mul t4 (raise 3 t5)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step2 (f : Facts u)
    (t1 : cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩)
    (t2 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,8⟩)
    (t4 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,4⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c5 with t5|t5|t5
  · rcases f.c15 with t6|t6|t6|t6|t6|t6
    · exact PairBudget.finish 13 ⟨0,0,0,0,0,31,0,324⟩ f.hu
          (mul (mul (raise 77 f.v1) (mul (raise 22 f.v12) (raise 3 t1))) (mul (raise 18 t2) (mul (raise 8 t5) (raise 2 t6)))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,8,0,75⟩ f.hu
          (mul (mul (raise 18 f.v1) (mul (raise 5 f.v12) t1)) (mul (raise 4 t2) (mul t5 t6))) (by decide) rfl
    · exact PairBudget.finish 5 ⟨0,0,0,0,0,15,0,132⟩ f.hu
          (mul (mul (raise 29 f.v1) (raise 6 f.v12)) (mul (raise 3 t1) (mul (raise 6 t2) (raise 2 t6)))) (by decide) rfl
    · exact PairBudget.finish 6 ⟨0,0,0,0,0,14,0,151⟩ f.hu
          (mul (mul (raise 35 f.v1) (mul (raise 10 f.v12) t1)) (mul (raise 8 t2) (mul (raise 4 t5) t6))) (by decide) rfl
    · exact PairBudget.finish 5 ⟨0,0,0,0,0,13,0,128⟩ f.hu
          (mul (mul (raise 29 f.v1) (mul (raise 8 f.v12) t1)) (mul (raise 6 t2) (mul (raise 2 t5) (raise 2 t6)))) (by decide) rfl
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,55⟩ f.hu
          (mul (mul (raise 11 f.v1) (raise 2 f.v12)) (mul t1 (mul (raise 2 t2) t6))) (by decide) rfl
  · exact PairBudget.finish 3 ⟨0,0,0,0,0,11,0,94⟩ f.hu
        (mul (mul (raise 17 f.v1) (raise 4 f.v12)) (mul t1 (mul (raise 4 t4) (raise 2 t5)))) (by decide) rfl
  · exact PairBudget.finish 3 ⟨0,0,0,0,0,9,0,86⟩ f.hu
        (mul (mul (raise 17 f.v1) (mul (raise 4 f.v12) t1)) (mul (raise 2 t2) (mul (raise 2 t4) (raise 2 t5)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step3 (f : Facts u)
    (t1 : cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩)
    (t3 : cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩)
    (t4 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨1,1,0,0,0,0,1,4⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c5 with t5|t5|t5
  · exact PairBudget.finish 13 ⟨0,0,0,0,0,47,0,396⟩ f.hu
        (mul (mul (raise 71 f.v1) (mul (raise 16 f.v12) (raise 5 t1))) (mul (raise 2 t3) (mul (raise 16 t4) (raise 8 t5)))) (by decide) rfl
  · rcases f.c15 with t6|t6|t6|t6|t6|t6
    · exact PairBudget.finish 10 ⟨1,0,0,0,0,37,0,157⟩ f.hu
          (mul (mul (raise 57 f.v1) (raise 32 f.v12)) (mul (raise 13 t3) (mul (raise 8 t4) (raise 12 t6)))) (by decide) rfl
    · exact PairBudget.finish 245 ⟨267,0,0,0,0,439,0,0⟩ f.hu
          (mul (mul (raise 1362 f.v1) (mul (raise 1096 f.v12) (raise 180 t3))) (mul (raise 144 t4) (mul (raise 173 t5) (raise 606 t6)))) (by decide) rfl
    · exact PairBudget.finish 324 ⟨0,0,0,0,177,22,0,0⟩ f.hu
          (mul (mul (raise 1432 f.v1) (mul (raise 772 f.v12) (raise 249 t1))) (mul (raise 96 t4) (mul (raise 338 t5) (raise 799 t6)))) (by decide) rfl
    · rcases f.c8 with t7|t7|t7|t7|t7|t7
      · exact PairBudget.finish 5 ⟨0,0,0,0,0,20,0,120⟩ f.hu
            (mul (mul (raise 27 f.v1) (mul (raise 11 f.v12) (raise 5 t3))) (mul (raise 4 t4) (mul (raise 3 t6) t7))) (by decide) rfl
      · exact PairBudget.finish 5 ⟨0,0,0,0,0,19,0,99⟩ f.hu
            (mul (mul (raise 28 f.v1) (mul (raise 14 f.v12) (raise 2 t3))) (mul (raise 4 t4) (mul (raise 5 t6) (raise 4 t7)))) (by decide) rfl
      · rcases f.c27 with t8|t8|t8|t8|t8|t8|t8|t8
        · exact PairBudget.finish 274 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 1195 f.v1) (raise 877 f.v7)) (mul (raise 1369 f.v12) (raise 471 t3))) (mul (mul (raise 55 t4) (raise 252 t6)) (mul (raise 810 t7) (raise 11 t8)))) (by decide) rfl
        · exact PairBudget.finish 14 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 61 f.v1) (raise 45 f.v7)) (mul (raise 70 f.v12) (raise 25 t3))) (mul (mul (raise 3 t4) (raise 12 t6)) (mul (raise 41 t7) t8))) (by decide) rfl
        · exact PairBudget.finish 218 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 949 f.v1) (raise 698 f.v7)) (mul (raise 1088 f.v12) (raise 381 t3))) (mul (mul (raise 44 t4) (raise 196 t6)) (mul (raise 641 t7) (raise 11 t8)))) (by decide) rfl
        · exact PairBudget.finish 59 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 258 f.v1) (raise 177 f.v7)) (mul (raise 288 f.v12) (raise 96 t3))) (mul (mul (raise 11 t4) (raise 59 t6)) (mul (raise 159 t7) (raise 11 t8)))) (by decide) rfl
        · exact PairBudget.finish 227 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 985 f.v1) (raise 725 f.v7)) (mul (raise 1131 f.v12) (raise 388 t3))) (mul (mul (raise 44 t4) (raise 205 t6)) (mul (raise 677 t7) (raise 11 t8)))) (by decide) rfl
        · exact PairBudget.finish 107 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 461 f.v1) (raise 343 f.v7)) (mul (raise 532 f.v12) (raise 192 t3))) (mul (mul (raise 22 t4) (raise 85 t6)) (mul (raise 318 t7) (raise 11 t8)))) (by decide) rfl
        · exact PairBudget.finish 171 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 739 f.v1) (raise 546 f.v7)) (mul (raise 850 f.v12) (raise 298 t3))) (mul (mul (raise 33 t4) (raise 149 t6)) (mul (raise 508 t7) (raise 11 t8)))) (by decide) rfl
        · exact PairBudget.finish 12 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (raise 48 f.v1) (mul (raise 25 f.v7) (raise 50 f.v12))) (mul (mul (raise 13 t3) (raise 12 t6)) (mul (raise 26 t7) (raise 11 t8)))) (by decide) rfl
      · exact PairBudget.finish 23 ⟨0,0,0,0,0,93,0,581⟩ f.hu
            (mul (mul (raise 124 f.v1) (mul (raise 46 f.v12) (raise 22 t3))) (mul (raise 12 t4) (mul (raise 15 t6) (raise 4 t7)))) (by decide) rfl
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,8,0,50⟩ f.hu
            (mul (mul (raise 11 f.v1) (raise 4 f.v12)) (mul t3 (mul (raise 2 t6) t7))) (by decide) rfl
      · rcases f.c27 with t8|t8|t8|t8|t8|t8|t8|t8
        · exact PairBudget.finish 23 ⟨0,0,0,0,0,89,0,517⟩ f.hu
              (mul (mul (raise 120 f.v1) (mul (raise 48 f.v12) (raise 22 t3))) (mul (raise 19 t6) (mul (raise 10 t7) (raise 2 t8)))) (by decide) rfl
        · exact PairBudget.finish 27 ⟨0,0,0,0,0,105,0,589⟩ f.hu
              (mul (mul (raise 140 f.v1) (mul (raise 58 f.v12) (raise 30 t3))) (mul (raise 19 t6) (mul (raise 12 t7) (raise 4 t8)))) (by decide) rfl
        · exact PairBudget.finish 37 ⟨0,0,0,0,0,143,0,819⟩ f.hu
              (mul (mul (raise 192 f.v1) (mul (raise 78 f.v12) (raise 38 t3))) (mul (raise 29 t6) (mul (raise 16 t7) (raise 4 t8)))) (by decide) rfl
        · exact PairBudget.finish 11 ⟨0,0,0,0,0,37,0,201⟩ f.hu
              (mul (mul (raise 56 f.v1) (mul (raise 26 f.v12) (raise 10 t3))) (mul (raise 11 t6) (mul (raise 4 t7) (raise 4 t8)))) (by decide) rfl
        · exact PairBudget.finish 37 ⟨0,0,0,0,0,143,0,855⟩ f.hu
              (mul (mul (raise 192 f.v1) (mul (raise 74 f.v12) (raise 34 t3))) (mul (raise 29 t6) (mul (raise 16 t7) (raise 4 t8)))) (by decide) rfl
        · exact PairBudget.finish 9 ⟨0,0,0,0,0,35,0,205⟩ f.hu
              (mul (mul (raise 46 f.v1) (mul (raise 18 f.v12) (raise 10 t3))) (mul (raise 5 t6) (mul (raise 4 t7) (raise 2 t8)))) (by decide) rfl
        · exact PairBudget.finish 7 ⟨0,0,0,0,0,27,0,160⟩ f.hu
              (mul (mul (raise 36 f.v1) (mul (raise 14 f.v12) (raise 7 t3))) (mul (raise 5 t6) (mul (raise 3 t7) t8))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,1,0,11⟩ f.hu
              (mul (mul (raise 4 f.v1) (raise 2 f.v12)) (mul t6 (raise 2 t8))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,4,0,29⟩ f.hu
          (mul (mul (raise 2 f.v0) (raise 6 f.v1)) (mul (raise 2 f.v12) (mul t4 t6))) (by decide) rfl
    · exact PairBudget.finish 5 ⟨0,2,0,8,0,0,0,27⟩ f.hu
          (mul (mul (raise 17 f.v1) (raise 10 f.v12)) (mul t3 (mul (raise 5 t5) (raise 12 t6)))) (by decide) rfl
  · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,23⟩ f.hu
        (mul (mul (raise 5 f.v1) (raise 2 f.v12)) (mul t3 (mul t4 t5))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step4 (f : Facts u)
    (t1 : cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩)
    (t3 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨1,1,0,0,0,0,1,4⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c7 with t4|t4|t4|t4
  · exact PairBudget.finish 5 ⟨0,16,0,0,0,25,0,24⟩ f.hu
        (mul (mul (raise 33 f.v1) (raise 26 f.v12)) (mul t1 (mul (raise 8 t3) (raise 18 t4)))) (by decide) rfl
  · rcases f.c5 with t5|t5|t5
    · exact PairBudget.finish 19 ⟨2,0,0,0,0,63,0,566⟩ f.hu
          (mul (mul (raise 103 f.v1) (raise 24 f.v12)) (mul (raise 7 t1) (mul (raise 24 t3) (raise 16 t5)))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,11,0,58⟩ f.hu
          (mul (mul (raise 17 f.v1) (mul (raise 8 f.v12) t1)) (mul (raise 4 t3) (mul (raise 4 t4) (raise 2 t5)))) (by decide) rfl
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,7,0,51⟩ f.hu
          (mul (mul (raise 5 f.v0) (mul (raise 12 f.v1) (raise 5 f.v12))) (mul (raise 3 t3) (mul t4 (raise 2 t5)))) (by decide) rfl
  · exact PairBudget.finish 2 ⟨0,0,0,0,0,10,0,69⟩ f.hu
        (mul (mul (raise 7 f.v0) (raise 13 f.v1)) (mul (raise 4 f.v12) (mul (raise 3 t3) t4))) (by decide) rfl
  · rcases f.c5 with t5|t5|t5
    · exact PairBudget.finish 19 ⟨2,0,0,0,0,63,0,566⟩ f.hu
          (mul (mul (raise 103 f.v1) (raise 24 f.v12)) (mul (raise 7 t1) (mul (raise 24 t3) (raise 16 t5)))) (by decide) rfl
    · rcases f.c15 with t6|t6|t6|t6|t6|t6
      · exact PairBudget.finish 10 ⟨1,0,0,0,0,37,0,157⟩ f.hu
            (mul (mul (raise 57 f.v1) (raise 32 f.v12)) (mul (raise 8 t3) (mul (raise 13 t4) (raise 12 t6)))) (by decide) rfl
      · exact PairBudget.finish 245 ⟨267,0,0,0,0,439,0,0⟩ f.hu
            (mul (mul (raise 1362 f.v1) (mul (raise 1096 f.v12) (raise 144 t3))) (mul (raise 180 t4) (mul (raise 173 t5) (raise 606 t6)))) (by decide) rfl
      · exact PairBudget.finish 324 ⟨0,0,0,0,177,22,0,0⟩ f.hu
            (mul (mul (raise 1432 f.v1) (mul (raise 772 f.v12) (raise 249 t1))) (mul (raise 96 t3) (mul (raise 338 t5) (raise 799 t6)))) (by decide) rfl
      · rcases f.c8 with t7|t7|t7|t7|t7|t7
        · exact PairBudget.finish 5 ⟨0,0,0,0,0,20,0,120⟩ f.hu
              (mul (mul (raise 27 f.v1) (mul (raise 11 f.v12) (raise 4 t3))) (mul (raise 5 t4) (mul (raise 3 t6) t7))) (by decide) rfl
        · exact PairBudget.finish 5 ⟨0,0,0,0,0,19,0,99⟩ f.hu
              (mul (mul (raise 28 f.v1) (mul (raise 14 f.v12) (raise 4 t3))) (mul (raise 2 t4) (mul (raise 5 t6) (raise 4 t7)))) (by decide) rfl
        · rcases f.c27 with t8|t8|t8|t8|t8|t8|t8|t8
          · exact PairBudget.finish 274 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 1195 f.v1) (raise 877 f.v7)) (mul (raise 1369 f.v12) (raise 55 t3))) (mul (mul (raise 471 t4) (raise 252 t6)) (mul (raise 810 t7) (raise 11 t8)))) (by decide) rfl
          · exact PairBudget.finish 14 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 61 f.v1) (raise 45 f.v7)) (mul (raise 70 f.v12) (raise 3 t3))) (mul (mul (raise 25 t4) (raise 12 t6)) (mul (raise 41 t7) t8))) (by decide) rfl
          · exact PairBudget.finish 218 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 949 f.v1) (raise 698 f.v7)) (mul (raise 1088 f.v12) (raise 44 t3))) (mul (mul (raise 381 t4) (raise 196 t6)) (mul (raise 641 t7) (raise 11 t8)))) (by decide) rfl
          · exact PairBudget.finish 59 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 258 f.v1) (raise 177 f.v7)) (mul (raise 288 f.v12) (raise 11 t3))) (mul (mul (raise 96 t4) (raise 59 t6)) (mul (raise 159 t7) (raise 11 t8)))) (by decide) rfl
          · exact PairBudget.finish 227 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 985 f.v1) (raise 725 f.v7)) (mul (raise 1131 f.v12) (raise 44 t3))) (mul (mul (raise 388 t4) (raise 205 t6)) (mul (raise 677 t7) (raise 11 t8)))) (by decide) rfl
          · exact PairBudget.finish 107 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 461 f.v1) (raise 343 f.v7)) (mul (raise 532 f.v12) (raise 22 t3))) (mul (mul (raise 192 t4) (raise 85 t6)) (mul (raise 318 t7) (raise 11 t8)))) (by decide) rfl
          · exact PairBudget.finish 171 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 739 f.v1) (raise 546 f.v7)) (mul (raise 850 f.v12) (raise 33 t3))) (mul (mul (raise 298 t4) (raise 149 t6)) (mul (raise 508 t7) (raise 11 t8)))) (by decide) rfl
          · exact PairBudget.finish 12 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (raise 48 f.v1) (mul (raise 25 f.v7) (raise 50 f.v12))) (mul (mul (raise 13 t4) (raise 12 t6)) (mul (raise 26 t7) (raise 11 t8)))) (by decide) rfl
        · exact PairBudget.finish 23 ⟨0,0,0,0,0,93,0,581⟩ f.hu
              (mul (mul (raise 124 f.v1) (mul (raise 46 f.v12) (raise 12 t3))) (mul (raise 22 t4) (mul (raise 15 t6) (raise 4 t7)))) (by decide) rfl
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,8,0,50⟩ f.hu
              (mul (mul (raise 11 f.v1) (raise 4 f.v12)) (mul t4 (mul (raise 2 t6) t7))) (by decide) rfl
        · rcases f.c27 with t8|t8|t8|t8|t8|t8|t8|t8
          · exact PairBudget.finish 23 ⟨0,0,0,0,0,89,0,517⟩ f.hu
                (mul (mul (raise 120 f.v1) (mul (raise 48 f.v12) (raise 22 t4))) (mul (raise 19 t6) (mul (raise 10 t7) (raise 2 t8)))) (by decide) rfl
          · exact PairBudget.finish 27 ⟨0,0,0,0,0,105,0,589⟩ f.hu
                (mul (mul (raise 140 f.v1) (mul (raise 58 f.v12) (raise 30 t4))) (mul (raise 19 t6) (mul (raise 12 t7) (raise 4 t8)))) (by decide) rfl
          · exact PairBudget.finish 37 ⟨0,0,0,0,0,143,0,819⟩ f.hu
                (mul (mul (raise 192 f.v1) (mul (raise 78 f.v12) (raise 38 t4))) (mul (raise 29 t6) (mul (raise 16 t7) (raise 4 t8)))) (by decide) rfl
          · exact PairBudget.finish 11 ⟨0,0,0,0,0,37,0,201⟩ f.hu
                (mul (mul (raise 56 f.v1) (mul (raise 26 f.v12) (raise 10 t4))) (mul (raise 11 t6) (mul (raise 4 t7) (raise 4 t8)))) (by decide) rfl
          · exact PairBudget.finish 37 ⟨0,0,0,0,0,143,0,855⟩ f.hu
                (mul (mul (raise 192 f.v1) (mul (raise 74 f.v12) (raise 34 t4))) (mul (raise 29 t6) (mul (raise 16 t7) (raise 4 t8)))) (by decide) rfl
          · exact PairBudget.finish 9 ⟨0,0,0,0,0,35,0,205⟩ f.hu
                (mul (mul (raise 46 f.v1) (mul (raise 18 f.v12) (raise 10 t4))) (mul (raise 5 t6) (mul (raise 4 t7) (raise 2 t8)))) (by decide) rfl
          · exact PairBudget.finish 7 ⟨0,0,0,0,0,27,0,160⟩ f.hu
                (mul (mul (raise 36 f.v1) (mul (raise 14 f.v12) (raise 7 t4))) (mul (raise 5 t6) (mul (raise 3 t7) t8))) (by decide) rfl
          · exact PairBudget.finish 1 ⟨0,0,0,0,0,1,0,11⟩ f.hu
                (mul (mul (raise 4 f.v1) (raise 2 f.v12)) (mul t6 (raise 2 t8))) (by decide) rfl
      · exact PairBudget.finish 3 ⟨1,0,0,0,0,9,0,64⟩ f.hu
            (mul (mul (raise 16 f.v1) (raise 6 f.v12)) (mul f.v18 (raise 6 t6))) (by decide) rfl
      · exact PairBudget.finish 5 ⟨0,2,0,8,0,0,0,27⟩ f.hu
            (mul (mul (raise 17 f.v1) (raise 10 f.v12)) (mul t4 (mul (raise 5 t5) (raise 12 t6)))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,23⟩ f.hu
          (mul (mul (raise 5 f.v1) (raise 2 f.v12)) (mul t3 (mul t4 t5))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step5 (f : Facts u)
    (t1 : cmp u ⟨3,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,1,0,0,7⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c12 with t2|t2|t2
  · rcases f.c7 with t3|t3|t3|t3
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,10,0,79⟩ f.hu
          (mul (mul (raise 4 f.v0) (mul (raise 20 f.v1) (raise 6 f.v12))) (mul t1 (mul (raise 5 t2) t3))) (by decide) rfl
    · exact step0 f t1 t2 t3
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,7,0,57⟩ f.hu
          (mul (mul (raise 4 f.v0) (raise 13 f.v1)) (mul (raise 4 f.v12) (mul (raise 3 t2) t3))) (by decide) rfl
    · exact step1 f t1 t2 t3
  · rcases f.c4 with t3|t3
    · rcases f.c5 with t4|t4|t4
      · exact PairBudget.finish 10 ⟨0,0,0,0,0,34,0,284⟩ f.hu
            (mul (mul (raise 60 f.v1) (mul (raise 14 f.v12) (raise 6 t1))) (mul (raise 7 t2) (mul (raise 8 t3) (raise 4 t4)))) (by decide) rfl
      · exact PairBudget.finish 10 ⟨0,0,0,0,0,38,0,300⟩ f.hu
            (mul (mul (raise 60 f.v1) (mul (raise 14 f.v12) (raise 6 t1))) (mul (raise 3 t2) (mul (raise 12 t3) (raise 4 t4)))) (by decide) rfl
      · exact PairBudget.finish 6 ⟨0,0,0,0,0,22,0,176⟩ f.hu
            (mul (mul (raise 36 f.v1) (mul (raise 8 f.v12) (raise 4 t1))) (mul (raise 3 t2) (mul (raise 6 t3) (raise 2 t4)))) (by decide) rfl
    · rcases f.c7 with t4|t4|t4|t4
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,15,0,93⟩ f.hu
            (mul (mul (raise 20 f.v1) (mul (raise 3 f.v12) (raise 3 f.v18))) (mul (raise 4 t1) (mul (raise 2 t3) t4))) (by decide) rfl
      · rcases f.c5 with t5|t5|t5
        · exact PairBudget.finish 6 ⟨0,0,0,0,0,26,0,172⟩ f.hu
              (mul (mul (raise 36 f.v1) (mul (raise 9 f.v12) (raise 5 t1))) (mul (raise 9 t3) (mul (raise 2 t4) t5))) (by decide) rfl
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,17,0,99⟩ f.hu
              (mul (mul (raise 24 f.v1) (mul (raise 8 f.v12) (raise 3 t1))) (mul (raise 6 t3) (mul (raise 3 t4) t5))) (by decide) rfl
        · exact PairBudget.finish 6 ⟨0,0,0,0,0,26,0,163⟩ f.hu
              (mul (mul (raise 36 f.v1) (mul (raise 10 f.v12) (raise 5 t1))) (mul (raise 9 t3) (mul (raise 3 t4) t5))) (by decide) rfl
      · exact PairBudget.finish 6 ⟨0,0,0,0,0,30,0,193⟩ f.hu
            (mul (mul (raise 39 f.v1) (mul (raise 5 f.v12) (raise 7 f.v18))) (mul (raise 7 t1) (mul (raise 2 t3) (raise 3 t4)))) (by decide) rfl
      · rcases f.c8 with t5|t5|t5|t5|t5|t5
        · exact PairBudget.finish 6 ⟨0,0,0,0,0,27,0,175⟩ f.hu
              (mul (mul (raise 35 f.v1) (mul (raise 9 f.v12) (raise 4 t1))) (mul (raise 8 t3) (mul (raise 3 t4) t5))) (by decide) rfl
        · rcases f.c5 with t6|t6|t6
          · exact PairBudget.finish 6 ⟨0,0,0,0,0,26,0,174⟩ f.hu
                (mul (mul (raise 36 f.v1) (mul (raise 9 f.v12) (raise 5 t1))) (mul (raise 9 t3) (mul (raise 2 t5) t6))) (by decide) rfl
          · exact PairBudget.finish 4 ⟨0,0,0,0,0,17,0,102⟩ f.hu
                (mul (mul (raise 24 f.v1) (mul (raise 8 f.v12) (raise 3 t1))) (mul (raise 6 t3) (mul (raise 3 t5) t6))) (by decide) rfl
          · exact PairBudget.finish 6 ⟨0,0,0,0,0,26,0,166⟩ f.hu
                (mul (mul (raise 36 f.v1) (mul (raise 10 f.v12) (raise 5 t1))) (mul (raise 9 t3) (mul (raise 3 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,4,0,1⟩ f.hu
              (mul (mul (raise 5 f.v1) (mul (raise 4 f.v12) t1)) (mul t3 (mul t4 (raise 3 t5)))) (by decide) rfl
        · exact PairBudget.finish 7 ⟨0,0,0,0,0,32,0,214⟩ f.hu
              (mul (mul (raise 41 f.v1) (mul (raise 9 f.v12) (raise 5 t1))) (mul (raise 8 t3) (mul (raise 3 t4) t5))) (by decide) rfl
        · rcases f.c5 with t6|t6|t6
          · exact PairBudget.finish 8 ⟨0,0,0,0,0,36,0,252⟩ f.hu
                (mul (mul (raise 48 f.v1) (mul (raise 9 f.v12) (raise 7 t1))) (mul (raise 9 t3) (mul (raise 2 t5) t6))) (by decide) rfl
          · exact PairBudget.finish 7 ⟨0,0,0,0,0,32,0,219⟩ f.hu
                (mul (mul (raise 42 f.v1) (mul (raise 8 f.v12) (raise 6 t1))) (mul (raise 6 t3) (mul (raise 3 t5) t6))) (by decide) rfl
          · exact PairBudget.finish 9 ⟨0,0,0,0,0,41,0,283⟩ f.hu
                (mul (mul (raise 54 f.v1) (mul (raise 10 f.v12) (raise 8 t1))) (mul (raise 9 t3) (mul (raise 3 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,19,0,118⟩ f.hu
              (mul (mul (raise 23 f.v1) (mul (raise 4 f.v12) (raise 4 t1))) (mul t3 (mul t4 (raise 3 t5)))) (by decide) rfl
  · exact PairBudget.finish 3 ⟨0,0,0,0,0,7,0,67⟩ f.hu
        (mul (mul (raise 16 f.v1) (raise 2 f.v12)) (mul f.c22 (mul (raise 4 t1) (raise 4 t2)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step6 (f : Facts u)
    (t1 : cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c12 with t2|t2|t2
  · rcases f.c7 with t3|t3|t3|t3
    · exact PairBudget.finish 5 ⟨0,0,0,0,0,17,0,136⟩ f.hu
          (mul (mul (raise 8 f.v0) (mul (raise 33 f.v1) (raise 10 f.v12))) (mul t1 (mul (raise 8 t2) (raise 2 t3)))) (by decide) rfl
    · rcases f.c5 with t4|t4|t4
      · rcases f.c15 with t5|t5|t5|t5|t5|t5
        · exact PairBudget.finish 13 ⟨0,0,0,0,0,31,0,324⟩ f.hu
              (mul (mul (raise 77 f.v1) (mul (raise 22 f.v12) (raise 3 t1))) (mul (raise 18 t2) (mul (raise 8 t4) (raise 2 t5)))) (by decide) rfl
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,8,0,75⟩ f.hu
              (mul (mul (raise 18 f.v1) (mul (raise 5 f.v12) t1)) (mul (raise 4 t2) (mul t4 t5))) (by decide) rfl
        · exact PairBudget.finish 5 ⟨0,0,0,0,0,15,0,132⟩ f.hu
              (mul (mul (raise 29 f.v1) (raise 6 f.v12)) (mul (raise 3 t1) (mul (raise 6 t2) (raise 2 t5)))) (by decide) rfl
        · exact PairBudget.finish 6 ⟨0,0,0,0,0,14,0,151⟩ f.hu
              (mul (mul (raise 35 f.v1) (mul (raise 10 f.v12) t1)) (mul (raise 8 t2) (mul (raise 4 t4) t5))) (by decide) rfl
        · exact PairBudget.finish 5 ⟨0,0,0,0,0,13,0,128⟩ f.hu
              (mul (mul (raise 29 f.v1) (mul (raise 8 f.v12) t1)) (mul (raise 6 t2) (mul (raise 2 t4) (raise 2 t5)))) (by decide) rfl
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,55⟩ f.hu
              (mul (mul (raise 11 f.v1) (raise 2 f.v12)) (mul t1 (mul (raise 2 t2) t5))) (by decide) rfl
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,4,0,21⟩ f.hu
            (mul (mul (raise 12 f.v1) (raise 7 f.v12)) (mul (raise 3 t2) (mul (raise 3 t3) (raise 2 t4)))) (by decide) rfl
      · exact PairBudget.finish 5 ⟨0,0,0,0,0,11,0,99⟩ f.hu
            (mul (mul (raise 29 f.v1) (mul (raise 11 f.v12) t1)) (mul (raise 7 t2) (mul (raise 3 t3) (raise 4 t4)))) (by decide) rfl
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,7,0,57⟩ f.hu
          (mul (mul (raise 4 f.v0) (raise 13 f.v1)) (mul (raise 4 f.v12) (mul (raise 3 t2) t3))) (by decide) rfl
    · rcases f.c4 with t4|t4
      · exact step2 f t1 t2 t4
      · exact step3 f t1 t3 t4
  · rcases f.c4 with t3|t3
    · rcases f.c5 with t4|t4|t4
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,9,0,86⟩ f.hu
            (mul (mul (raise 17 f.v1) (mul (raise 4 f.v12) t1)) (mul (raise 2 t2) (mul (raise 2 t3) (raise 2 t4)))) (by decide) rfl
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,11,0,94⟩ f.hu
            (mul (mul (raise 17 f.v1) (raise 4 f.v12)) (mul t1 (mul (raise 4 t3) (raise 2 t4)))) (by decide) rfl
      · exact PairBudget.finish 10 ⟨0,0,0,0,0,34,0,304⟩ f.hu
            (mul (mul (raise 56 f.v1) (mul (raise 12 f.v12) (raise 4 t1))) (mul (raise 3 t2) (mul (raise 10 t3) (raise 6 t4)))) (by decide) rfl
    · exact step4 f t1 t3
  · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,30⟩ f.hu
        (mul (raise 5 f.v1) (mul t1 t2)) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma conclude (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c0 with t1|t1
  · exact step5 f t1
  · exact step6 f t1

set_option maxHeartbeats 5000000 in
lemma result {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (_bk : AtCC.B4 b (q^β) (q^i) L)
    (hc : β ≤ α) (hr : q^(min α β) ∣ b-a) (_hk0 : 4*β ≤ i) (hj0 : 3*β ≤ α) (_hj1 : α ≤ 4*β) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hidx := d.index
  have u4 : a*(q^β)^4 ≤ b^3*L*2^4 ∨
      a*(q^β)^4 ≤ a*b*T*2^4 := by
    have hu := bc_00_3 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*4) (α+β)) = β*4 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u5 : a*(q^α)*(q^β) ≤ b^3*L^2*2^8 ∨
      a*(q^α)*(q^β) ≤ a*T^2*2^8 ∨
      a*(q^α)*(q^β) ≤ a*b*L*T*2^8 := by
    have hu := bc_00_4 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*5) (α+β)) = α+β := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u7 : a*(q^i) ≤ b^2*T*2^8 ∨
      a*(q^i) ≤ b^4*L*2^8 ∨
      a*(q^α)*(q^β)^2 ≤ b^2*T*2^8 ∨
      a*(q^α)*(q^β)^2 ≤ b^4*L*2^8 := by
    have hu := bc_00_6 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*6) (min (α+β*2) (α*2))) = min (i) (α+β*2) := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u8 : a*(q^i) ≤ b^2*T*2^7 ∨
      a*(q^i) ≤ b^4*L*2^7 ∨
      a*(q^i) ≤ a^2*b*T*2^7 ∨
      a*(q^β)^6 ≤ b^2*T*2^7 ∨
      a*(q^β)^6 ≤ b^4*L*2^7 ∨
      a*(q^β)^6 ≤ a^2*b*T*2^7 := by
    have hu := bc_00_7 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*6) (min (α+β*3) (α*2))) = min (i) (β*6) := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u12 : a*(q^β)^4 ≤ b^2*L*T*2^8 ∨
      a*(q^β)^4 ≤ a*T^2*2^8 ∨
      a*(q^β)^4 ≤ a^3*L^2*2^8 := by
    have hu := bc_00_11 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*4) (α+β)) = β*4 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u15 : a*(q^β)*(q^i) ≤ b^2*T^2*2^11 ∨
      a*(q^β)*(q^i) ≤ b^3*L*T*2^11 ∨
      a*(q^β)*(q^i) ≤ a^2*b^2*L^2*2^11 ∨
      a*(q^α)*(q^β)^3 ≤ b^2*T^2*2^11 ∨
      a*(q^α)*(q^β)^3 ≤ b^3*L*T*2^11 ∨
      a*(q^α)*(q^β)^3 ≤ a^2*b^2*L^2*2^11 := by
    have hu := bc_00_14 d.d hr hc d.hbA d.ht d.h1
    have he : min (i*2) (min (β+i) (min (β*7) (min (α+β*3) (α*2)))) = min (β+i) (α+β*3) := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u22 : a*(q^α)*(q^β) ≤ b^2*T^2*2^7 := by
    have hu := bc_00_21 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*5) (α+β)) = α+β := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u27 : a*(q^i) ≤ b^3*L^2*2^10 ∨
      a*(q^i) ≤ a*T^2*2^10 ∨
      a*(q^i) ≤ a*b*L*T*2^10 ∨
      a*(q^i) ≤ a^2*b^2*L^2*2^10 ∨
      a*(q^α)*(q^β)^2 ≤ b^3*L^2*2^10 ∨
      a*(q^α)*(q^β)^2 ≤ a*T^2*2^10 ∨
      a*(q^α)*(q^β)^2 ≤ a*b*L*T*2^10 ∨
      a*(q^α)*(q^β)^2 ≤ a^2*b^2*L^2*2^10 := by
    have hu := bc_00_26 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*6) (min (α+β*2) (α*2))) = min (i) (α+β*2) := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have hf := Facts.mk d.hu
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hf
  have ho := conclude (hf d.d.hab.le d.bigA d.hl d.size (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.d.pq.pos hj0) d.small u4 u5 u7 u8 u12 u15 u22 u27)
  simpa only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ho

end stage0043

namespace stage0044
open PairBudget

private structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v1 : cmp u ⟨0,0,1,0,0,0,0,1⟩ ⟨2,0,0,0,0,0,0,0⟩
  v12 : cmp u ⟨0,2,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩
  v18 : cmp u ⟨0,0,0,4,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩
  c0 : cmp u ⟨3,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,1,0,0,7⟩ ∨
    cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩
  c22 : cmp u ⟨1,0,0,5,0,0,0,0⟩ ⟨0,2,0,0,0,0,2,7⟩

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma conclude (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c0 with t1|t1
  · exact PairBudget.finish 3 ⟨0,0,0,0,0,15,0,103⟩ f.hu
        (mul (mul (raise 20 f.v1) (raise 2 f.v12)) (mul (raise 3 f.v18) (mul f.c22 (raise 4 t1)))) (by decide) rfl
  · exact PairBudget.finish 1 ⟨0,0,0,0,0,5,0,39⟩ f.hu
        (mul (raise 6 f.v1) (mul f.v18 t1)) (by decide) rfl

set_option maxHeartbeats 5000000 in
lemma result {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (_bk : AtCC.B4 b (q^β) (q^i) L)
    (hc : β ≤ α) (hr : q^(min α β) ∣ b-a) (_hk0 : 4*β ≤ i) (hj0 : 4*β ≤ α) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hidx := d.index
  have u22 : a*(q^β)^5 ≤ b^2*T^2*2^7 := by
    have hu := bc_00_21 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*5) (α+β)) = β*5 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have hf := Facts.mk d.hu
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hf
  have ho := conclude (hf d.bigA d.size (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.d.pq.pos hj0) d.small u22)
  simpa only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ho

end stage0044

namespace stage0121
open PairBudget

private structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩
  v1 : cmp u ⟨0,0,1,0,0,0,0,1⟩ ⟨2,0,0,0,0,0,0,0⟩
  v2 : cmp u ⟨1,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩
  v3 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨0,0,0,0,1,0,0,0⟩
  v4 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,0,0,1,0⟩
  v7 : cmp u ⟨0,0,0,0,0,0,0,2⟩ ⟨0,0,0,0,0,1,0,0⟩
  v8 : cmp u ⟨0,4,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,4⟩
  v9 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩
  v10 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩
  v12 : cmp u ⟨0,2,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩
  v15 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,0,3,0,0,0,0⟩
  c0 : cmp u ⟨3,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,1,0,0,7⟩ ∨
    cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩
  c4 : cmp u ⟨0,8,0,2,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,10⟩ ∨
    cmp u ⟨0,0,0,2,1,0,0,0⟩ ⟨0,4,0,0,0,4,0,10⟩
  c6 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,4⟩ ∨
    cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,1,0,4⟩
  c23 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨1,1,0,0,0,0,1,3⟩ ∨
    cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨3,1,0,0,0,1,0,3⟩
  c25 : cmp u ⟨1,0,0,2,0,0,0,0⟩ ⟨0,2,0,0,0,1,0,4⟩ ∨
    cmp u ⟨1,0,0,2,0,0,0,0⟩ ⟨1,0,0,0,0,0,1,4⟩ ∨
    cmp u ⟨1,0,0,2,0,0,0,0⟩ ⟨2,1,0,0,0,1,0,4⟩
  c31 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨1,1,0,0,0,1,1,8⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨1,2,0,0,0,2,0,8⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨2,0,0,0,0,0,2,8⟩
  c36 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,2,0,0,0,1,1,6⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨1,1,0,0,0,0,2,6⟩
  c38 : cmp u ⟨1,0,0,2,0,0,0,0⟩ ⟨0,2,0,0,0,2,0,5⟩ ∨
    cmp u ⟨1,0,0,2,0,0,0,0⟩ ⟨1,0,0,0,0,0,2,5⟩
  c39 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,1,0,0,0,0,1,5⟩ ∨
    cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨2,0,0,0,0,1,0,5⟩
  c40 : cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,4⟩ ∨
    cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨1,2,0,0,0,1,0,4⟩
  c42 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,2,0,0,0,0,1,7⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨1,2,0,0,0,1,0,7⟩ ∨
    cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,7⟩ ∨
    cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨1,2,0,0,0,1,0,7⟩
  c44 : cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨0,3,0,0,0,2,0,8⟩ ∨
    cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨1,1,0,0,0,0,2,8⟩ ∨
    cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨1,2,0,0,0,1,1,8⟩

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma step0 (f : Facts u)
    (t2 : cmp u ⟨1,0,0,2,0,0,0,0⟩ ⟨0,2,0,0,0,2,0,5⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c39 with t3|t3
  · rcases f.c40 with t4|t4
    · rcases f.c31 with t5|t5|t5
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,2⟩ f.hu
            (mul (mul (raise 4 f.v0) (mul (raise 7 f.v1) f.v10)) (mul (mul (raise 5 f.v12) t2) (mul (raise 2 t3) (raise 3 t5)))) (by decide) rfl
      · exact PairBudget.finish 8 ⟨0,0,0,0,0,0,0,17⟩ f.hu
            (mul (mul (raise 43 f.v1) (mul f.v8 (raise 33 f.v12))) (mul (mul t2 (raise 20 t3)) (mul (raise 13 t4) (raise 19 t5)))) (by decide) rfl
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,1⟩ f.hu
            (mul (mul (raise 11 f.v1) (mul (raise 10 f.v10) (raise 11 f.v12))) (mul (mul (raise 3 f.v15) (raise 5 t2)) (mul (raise 3 t4) (raise 4 t5)))) (by decide) rfl
    · rcases f.c31 with t5|t5|t5
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,2⟩ f.hu
            (mul (mul (raise 4 f.v0) (mul (raise 7 f.v1) f.v10)) (mul (mul (raise 5 f.v12) t2) (mul (raise 2 t3) (raise 3 t5)))) (by decide) rfl
      · rcases f.c36 with t6|t6
        · exact PairBudget.finish 4 ⟨0,1,0,0,0,0,0,12⟩ f.hu
              (mul (mul (raise 22 f.v1) (mul (raise 19 f.v12) (raise 11 t3))) (mul (raise 6 t4) (mul (raise 3 t5) (raise 8 t6)))) (by decide) rfl
        · rcases f.c42 with t7|t7|t7|t7
          · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (raise 14 f.v1) (mul (raise 14 f.v12) (raise 7 t3))) (mul (mul (raise 7 t4) (raise 4 t5)) (mul (raise 3 t6) t7))) (by decide) rfl
          · exact PairBudget.finish 18 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 82 f.v1) (raise 85 f.v12)) (mul (raise 2 t2) (raise 39 t3))) (mul (mul (raise 44 t4) (raise 16 t5)) (mul (raise 23 t6) (raise 10 t7)))) (by decide) rfl
          · exact PairBudget.finish 9 ⟨1,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (raise 42 f.v1) (mul (raise 39 f.v12) (raise 25 t3))) (mul (mul (raise 13 t4) (raise 16 t5)) (mul (raise 5 t6) (raise 4 t7)))) (by decide) rfl
          · exact PairBudget.finish 13 ⟨1,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (raise 58 f.v1) (mul (raise 55 f.v12) (raise 37 t3))) (mul (mul (raise 17 t4) (raise 20 t5)) (mul (raise 9 t6) (raise 8 t7)))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,5⟩ f.hu
            (mul (mul (raise 4 f.v1) (mul (raise 2 f.v10) (raise 4 f.v12))) (mul t2 (mul (raise 3 t4) (raise 2 t5)))) (by decide) rfl
  · rcases f.c36 with t4|t4
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,3⟩ f.hu
          (mul (mul (raise 6 f.v1) (mul f.v3 f.v4)) (mul (mul (raise 4 f.v10) (raise 6 f.v12)) (mul t3 (raise 5 t4)))) (by decide) rfl
    · rcases f.c40 with t5|t5
      · exact PairBudget.finish 6 ⟨0,0,0,0,0,0,0,71⟩ f.hu
            (mul (mul (raise 27 f.v1) (mul (raise 19 f.v12) (raise 5 f.v15))) (mul (mul (raise 9 t2) (raise 12 t3)) (mul (raise 2 t4) (raise 15 t5)))) (by decide) rfl
      · rcases f.c42 with t6|t6|t6|t6
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,8⟩ f.hu
              (mul (mul (raise 10 f.v1) (mul (raise 2 f.v10) (raise 13 f.v12))) (mul (mul (raise 4 t3) (raise 6 t4)) (mul (raise 11 t5) t6))) (by decide) rfl
        · rcases f.c44 with t7|t7|t7
          · exact PairBudget.finish 13 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 46 f.v1) (raise 19 f.v10)) (mul (raise 64 f.v12) (raise 13 t3))) (mul (mul (raise 32 t4) (raise 44 t5)) (mul (raise 6 t6) t7))) (by decide) rfl
          · exact PairBudget.finish 38 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 132 f.v1) (raise 53 f.v10)) (mul (raise 186 f.v12) (raise 39 t3))) (mul (mul (raise 92 t4) (raise 133 t5)) (mul (raise 18 t6) t7))) (by decide) rfl
          · exact PairBudget.finish 8 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 28 f.v1) (raise 11 f.v10)) (mul (raise 39 f.v12) (raise 8 t3))) (mul (mul (raise 19 t4) (raise 27 t5)) (mul (raise 4 t6) t7))) (by decide) rfl
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,15⟩ f.hu
              (mul (mul (raise 9 f.v1) (mul f.v10 (raise 11 f.v12))) (mul (mul (raise 5 t3) (raise 5 t4)) (mul (raise 10 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,6⟩ f.hu
              (mul (mul (raise 6 f.v1) (mul (raise 2 f.v10) (raise 8 f.v12))) (mul (mul (raise 3 t3) (raise 4 t4)) (mul (raise 6 t5) t6))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step1 (f : Facts u)
    (t1 : cmp u ⟨0,0,0,2,1,0,0,0⟩ ⟨0,4,0,0,0,4,0,10⟩)
    (t2 : cmp u ⟨1,0,0,2,0,0,0,0⟩ ⟨1,0,0,0,0,0,2,5⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c40 with t3|t3
  · rcases f.c31 with t4|t4|t4
    · exact PairBudget.finish 18 ⟨0,0,0,0,0,0,0,153⟩ f.hu
          (mul (mul (raise 96 f.v1) (mul (raise 42 f.v10) (raise 78 f.v12))) (mul (mul (raise 16 t1) (raise 11 t2)) (mul (raise 30 t3) (raise 26 t4)))) (by decide) rfl
    · exact PairBudget.finish 6 ⟨0,0,0,0,0,0,0,38⟩ f.hu
          (mul (mul (raise 32 f.v1) (mul (raise 14 f.v10) (raise 26 f.v12))) (mul (mul t1 (raise 8 t2)) (mul (raise 10 t3) (raise 13 t4)))) (by decide) rfl
    · rcases f.c6 with t5|t5
      · exact PairBudget.finish 4 ⟨0,0,0,0,0,0,0,34⟩ f.hu
            (mul (mul (raise 17 f.v1) (mul (raise 18 f.v10) (raise 15 f.v12))) (mul (raise 5 t1) (mul (raise 2 t4) (raise 11 t5)))) (by decide) rfl
      · rcases f.c25 with t6|t6|t6
        · exact PairBudget.finish 1 ⟨1,0,0,0,0,0,0,1⟩ f.hu
              (mul (mul (raise 4 f.v1) (mul (raise 3 f.v10) (raise 4 f.v12))) (mul (raise 2 t4) (mul (raise 3 t5) (raise 2 t6)))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,12⟩ f.hu
              (mul (mul (raise 4 f.v1) (mul (raise 5 f.v10) (raise 3 f.v12))) (mul t4 (mul (raise 3 t5) t6))) (by decide) rfl
        · rcases f.c42 with t7|t7|t7|t7
          · exact PairBudget.finish 64 ⟨39,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (raise 232 f.v1) (mul (raise 255 f.v12) (raise 80 t3))) (mul (mul (raise 48 t4) (raise 136 t5)) (mul (raise 184 t6) (raise 79 t7)))) (by decide) rfl
          · exact PairBudget.finish 75 ⟨42,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (raise 262 f.v1) (mul (raise 305 f.v12) (raise 153 t3))) (mul (mul (raise 76 t4) (raise 110 t5)) (mul (raise 186 t6) (raise 79 t7)))) (by decide) rfl
          · exact PairBudget.finish 4 ⟨0,0,0,0,0,0,0,22⟩ f.hu
                (mul (mul (raise 12 f.v1) (mul (raise 11 f.v12) (raise 3 t4))) (mul (raise 6 t5) (mul (raise 14 t6) (raise 5 t7)))) (by decide) rfl
          · exact PairBudget.finish 13 ⟨0,5,0,0,0,0,0,7⟩ f.hu
                (mul (mul (raise 34 f.v1) (mul (raise 43 f.v12) (raise 9 t3))) (mul (raise 17 t4) (mul (raise 41 t6) (raise 24 t7)))) (by decide) rfl
  · rcases f.c31 with t4|t4|t4
    · exact PairBudget.finish 6 ⟨0,0,0,0,0,0,0,66⟩ f.hu
          (mul (mul (raise 27 f.v1) (mul (raise 9 f.v10) (raise 21 f.v12))) (mul (mul (raise 2 t1) (raise 7 t2)) (mul (raise 15 t3) (raise 7 t4)))) (by decide) rfl
    · rcases f.c42 with t5|t5|t5|t5
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,27⟩ f.hu
            (mul (mul (raise 14 f.v1) (mul (raise 4 f.v10) (raise 11 f.v12))) (mul (mul (raise 5 t2) (raise 7 t3)) (mul (raise 4 t4) t5))) (by decide) rfl
      · exact PairBudget.finish 4 ⟨0,0,0,0,0,0,0,39⟩ f.hu
            (mul (mul (raise 18 f.v1) (mul (raise 4 f.v10) (raise 14 f.v12))) (mul (mul (raise 7 t2) (raise 10 t3)) (mul (raise 4 t4) (raise 2 t5)))) (by decide) rfl
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,25⟩ f.hu
            (mul (mul (raise 14 f.v1) (mul (raise 6 f.v10) (raise 11 f.v12))) (mul (mul (raise 5 t2) (raise 5 t3)) (mul (raise 5 t4) t5))) (by decide) rfl
      · exact PairBudget.finish 4 ⟨0,0,0,0,0,0,0,35⟩ f.hu
            (mul (mul (raise 18 f.v1) (mul (raise 8 f.v10) (raise 14 f.v12))) (mul (mul (raise 7 t2) (raise 6 t3)) (mul (raise 6 t4) (raise 2 t5)))) (by decide) rfl
    · rcases f.c25 with t5|t5|t5
      · exact PairBudget.finish 57 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (mul (raise 194 f.v1) (raise 144 f.v10)) (mul (raise 262 f.v12) (raise 19 t1))) (mul (mul (raise 2 t2) (raise 205 t3)) (mul (raise 129 t4) (raise 4 t5)))) (by decide) rfl
      · exact PairBudget.finish 32 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (mul (raise 108 f.v1) (raise 82 f.v10)) (mul (raise 147 f.v12) (raise 11 t1))) (mul (mul t2 (raise 116 t3)) (mul (raise 72 t4) t5))) (by decide) rfl
      · exact PairBudget.finish 4 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (raise 13 f.v1) (mul (raise 9 f.v10) (raise 18 f.v12))) (mul (mul t1 (raise 15 t3)) (mul (raise 9 t4) t5))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma conclude (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c0 with t0|t0
  · rcases f.c4 with t1|t1
    · rcases f.c6 with t2|t2
      · exact PairBudget.finish 26 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (mul (raise 141 f.v1) (raise 130 f.v7)) (mul (raise 574 f.v10) (raise 25 f.v12))) (mul (mul (raise 178 f.v15) (raise 16 t0)) (mul (raise 63 t1) (raise 25 t2)))) (by decide) rfl
      · exact PairBudget.finish 36 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (raise 201 f.v1) (mul (raise 155 f.v7) (raise 739 f.v10))) (mul (mul (raise 233 f.v15) (raise 26 t0)) (mul (raise 93 t1) (raise 25 t2)))) (by decide) rfl
    · rcases f.c38 with t2|t2
      · exact step0 f t2
      · exact step1 f t1 t2
  · rcases f.c4 with t1|t1
    · exact PairBudget.finish 7 ⟨0,0,0,0,0,13,0,0⟩ f.hu
          (mul (mul (raise 39 f.v1) (mul (raise 22 f.v7) (raise 148 f.v10))) (mul (raise 50 f.v15) (mul (raise 5 t0) (raise 18 t1)))) (by decide) rfl
    · rcases f.c36 with t2|t2
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,2⟩ f.hu
            (mul (mul (raise 7 f.v1) f.v8) (mul (raise 6 f.v10) (mul (raise 5 f.v12) (raise 5 t2)))) (by decide) rfl
      · rcases f.c6 with t3|t3
        · rcases f.c23 with t4|t4
          · exact PairBudget.finish 4 ⟨0,0,0,0,0,0,0,38⟩ f.hu
                (mul (mul (raise 17 f.v1) (mul (raise 2 f.v9) (raise 16 f.v10))) (mul (mul (raise 15 f.v12) (raise 5 t1)) (mul (raise 13 t3) (raise 2 t4)))) (by decide) rfl
          · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,5⟩ f.hu
                (mul (mul (raise 3 f.v1) (mul (raise 5 f.v10) (raise 4 f.v12))) (mul t1 (mul (raise 4 t3) t4))) (by decide) rfl
        · rcases f.c38 with t4|t4
          · rcases f.c31 with t5|t5|t5
            · exact PairBudget.finish 2 ⟨1,0,0,0,0,0,0,0⟩ f.hu
                  (mul (mul (raise 11 f.v1) (mul (raise 5 f.v2) (raise 4 f.v3))) (mul (mul f.v9 (raise 4 f.v10)) (mul (raise 10 f.v12) (raise 10 t5)))) (by decide) rfl
            · rcases f.c39 with t6|t6
              · rcases f.c42 with t7|t7|t7|t7
                · exact PairBudget.finish 16 ⟨0,7,0,0,0,0,0,0⟩ f.hu
                      (mul (mul (raise 9 f.v0) (mul (raise 128 f.v1) (raise 16 f.v8))) (mul (mul (raise 16 f.v9) (raise 63 f.v12)) (mul (raise 40 t4) (raise 63 t7)))) (by decide) rfl
                · exact PairBudget.finish 33 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                      (mul (mul (mul (raise 215 f.v1) (raise 40 f.v9)) (mul (raise 9 f.v10) (raise 154 f.v12))) (mul (mul (raise 28 t0) (raise 77 t2)) (mul (raise 49 t4) (raise 67 t7)))) (by decide) rfl
                · exact PairBudget.finish 16 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                      (mul (mul (mul (raise 88 f.v1) (raise 62 f.v10)) (mul (raise 87 f.v12) (raise 35 t2))) (mul (mul (raise 20 t4) (raise 20 t5)) (mul (raise 5 t6) (raise 12 t7)))) (by decide) rfl
                · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                      (mul (mul (mul (raise 5 f.v1) (raise 3 f.v10)) (mul (raise 5 f.v12) (raise 2 t2))) (mul (mul t4 t5) (mul t6 t7))) (by decide) rfl
              · exact PairBudget.finish 20 ⟨0,1,0,0,0,0,0,90⟩ f.hu
                    (mul (mul (raise 92 f.v1) (mul (raise 50 f.v12) (raise 24 t0))) (mul (raise 25 t2) (mul (raise 33 t5) (raise 34 t6)))) (by decide) rfl
            · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,2⟩ f.hu
                  (mul (mul (raise 4 f.v1) (mul (raise 5 f.v10) (raise 4 f.v12))) (mul (raise 3 t3) (mul t4 (raise 2 t5)))) (by decide) rfl
          · rcases f.c31 with t5|t5|t5
            · exact PairBudget.finish 2 ⟨0,2,0,0,0,0,0,0⟩ f.hu
                  (mul (mul (raise 9 f.v1) (mul (raise 10 f.v10) (raise 9 f.v12))) (mul (raise 5 t3) (mul (raise 2 t4) (raise 5 t5)))) (by decide) rfl
            · rcases f.c42 with t6|t6|t6|t6
              · exact PairBudget.finish 20 ⟨0,0,0,0,0,0,0,145⟩ f.hu
                    (mul (mul (raise 112 f.v1) (mul (raise 36 f.v10) (raise 64 f.v12))) (mul (mul (raise 14 t0) (raise 31 t4)) (mul (raise 50 t5) (raise 2 t6)))) (by decide) rfl
              · exact PairBudget.finish 7 ⟨0,0,0,0,0,0,0,52⟩ f.hu
                    (mul (mul (raise 39 f.v1) (mul (raise 12 f.v10) (raise 22 f.v12))) (mul (mul (raise 5 t0) (raise 11 t4)) (mul (raise 17 t5) t6))) (by decide) rfl
              · exact PairBudget.finish 16 ⟨0,0,0,0,0,0,0,115⟩ f.hu
                    (mul (mul (raise 88 f.v1) (mul (raise 32 f.v10) (raise 52 f.v12))) (mul (mul (raise 10 t0) (raise 25 t4)) (mul (raise 40 t5) (raise 2 t6)))) (by decide) rfl
              · exact PairBudget.finish 5 ⟨0,0,0,0,0,0,0,37⟩ f.hu
                    (mul (mul (raise 27 f.v1) (mul (raise 10 f.v10) (raise 16 f.v12))) (mul (mul (raise 3 t0) (raise 8 t4)) (mul (raise 12 t5) t6))) (by decide) rfl
            · rcases f.c25 with t6|t6|t6
              · exact PairBudget.finish 63 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                    (mul (mul (mul (raise 236 f.v1) (raise 321 f.v10)) (mul (raise 268 f.v12) (raise 21 t1))) (mul (mul (raise 205 t3) (raise 13 t4)) (mul (raise 121 t5) (raise 26 t6)))) (by decide) rfl
              · exact PairBudget.finish 68 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                    (mul (mul (mul (raise 244 f.v1) (raise 370 f.v10)) (mul (raise 287 f.v12) (raise 27 t1))) (mul (mul (raise 232 t3) (raise 13 t4)) (mul (raise 124 t5) (raise 13 t6)))) (by decide) rfl
              · rcases f.c42 with t7|t7|t7|t7
                · exact PairBudget.finish 5 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                      (mul (mul (mul (raise 16 f.v1) (raise 21 f.v10)) (mul (raise 19 f.v12) (raise 19 t3))) (mul (mul t4 (raise 8 t5)) (mul (raise 6 t6) t7))) (by decide) rfl
                · exact PairBudget.finish 21 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                      (mul (mul (mul (raise 67 f.v1) (raise 93 f.v10)) (mul (raise 80 f.v12) (raise 80 t3))) (mul (mul (raise 6 t4) (raise 34 t5)) (mul (raise 21 t6) (raise 4 t7)))) (by decide) rfl
                · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                      (mul (mul (raise 9 f.v1) (mul (raise 11 f.v10) (raise 11 f.v12))) (mul (mul (raise 10 t3) (raise 5 t5)) (mul (raise 5 t6) t7))) (by decide) rfl
                · exact PairBudget.finish 13 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                      (mul (mul (mul (raise 39 f.v1) (raise 53 f.v10)) (mul (raise 48 f.v12) (raise 44 t3))) (mul (mul (raise 2 t4) (raise 22 t5)) (mul (raise 17 t6) (raise 4 t7)))) (by decide) rfl

set_option maxHeartbeats 5000000 in
lemma result {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (bk : AtCC.B2 b (q^β) (q^i) L)
    (hc : β ≤ α) (hr : q^(min α β) ∣ a+b+1) (_hk0 : 2*β ≤ i) (_hk1 : i ≤ 3*β) (_hj0 : 1*β ≤ α) (_hj1 : α ≤ 2*β) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hidx := d.index
  have u6 : (q^α) ≤ T*2^4 ∨
      (q^α) ≤ b*L*2^4 := by
    have hu := bc_01_1 d.d hr hc d.ht d.h1
    have he : min (i) (min (β*2) (α)) = α := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u23 : (q^i) ≤ a*b*T*2^3 ∨
      (q^i) ≤ a^3*b*L*2^3 := by
    have hu := bc_01_18 d.d hr hc d.ht d.h1
    have he : min (i) (β*3) = i := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u25 : a*(q^β)^2 ≤ b^2*L*2^4 ∨
      a*(q^β)^2 ≤ a*T*2^4 ∨
      a*(q^β)^2 ≤ a^2*b*L*2^4 := by
    have hu := bc_01_20 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (β*2) = β*2 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u31 : a*(q^i) ≤ a*b*L*T*2^8 ∨
      a*(q^i) ≤ a*b^2*L^2*2^8 ∨
      a*(q^i) ≤ a^2*T^2*2^8 := by
    have hu := bc_01_26 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (β*3) = i := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u36 : a*(q^i) ≤ b^2*L*T*2^6 ∨
      a*(q^i) ≤ a*b*T^2*2^6 := by
    have hu := bc_01_31 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (β*3) = i := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u38 : a*(q^β)^2 ≤ b^2*L^2*2^5 ∨
      a*(q^β)^2 ≤ a*T^2*2^5 := by
    have hu := bc_01_33 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (β*2) = β*2 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u39 : (q^β)^2 ≤ b*T*2^5 ∨
      (q^β)^2 ≤ a^2*L*2^5 := by
    have hu := bc_01_34 d.d hr hc d.ht d.h1
    have he : min (i) (β*2) = β*2 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u40 : a*(q^α)*(q^β) ≤ b^2*T*2^4 ∨
      a*(q^α)*(q^β) ≤ a*b^2*L*2^4 := by
    have hu := bc_01_35 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*3) (α+β)) = α+β := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u42 : a*(q^i) ≤ b^2*T*2^7 ∨
      a*(q^i) ≤ a*b^2*L*2^7 ∨
      a*(q^α)^2 ≤ b^2*T*2^7 ∨
      a*(q^α)^2 ≤ a*b^2*L*2^7 := by
    have hu := bc_01_37 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*3) (α*2)) = min (i) (α*2) := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u44 : a*(q^α)*(q^β)^2 ≤ b^3*L^2*2^8 ∨
      a*(q^α)*(q^β)^2 ≤ a*b*T^2*2^8 ∨
      a*(q^α)*(q^β)^2 ≤ a*b^2*L*T*2^8 := by
    have hu := bc_01_39 d.d hr hc d.hbA d.ht d.h1
    have he : min (i*2) (min (β+i) (min (β*4) (α+β*2))) = α+β*2 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have hf := Facts.mk d.hu
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hf
  have ho := conclude (hf d.d.hab.le d.bigA d.bigB d.h3 d.ht d.hl d.v12 (Nat.pow_le_pow_right d.d.pq.pos hc) (by simpa only [min_eq_right hc] using d.common) d.size bk.v14 d.small bk.c22 u6 u23 u25 u31 u36 u38 u39 u40 u42 u44)
  simpa only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ho

end stage0121

namespace stage0131
open PairBudget

private structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩
  v1 : cmp u ⟨0,0,1,0,0,0,0,1⟩ ⟨2,0,0,0,0,0,0,0⟩
  v2 : cmp u ⟨1,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩
  v7 : cmp u ⟨0,0,0,0,0,0,0,2⟩ ⟨0,0,0,0,0,1,0,0⟩
  v9 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩
  v10 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩
  v12 : cmp u ⟨0,2,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩
  v14 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩
  v19 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,0,4,0,0,0,0⟩
  c5 : cmp u ⟨0,7,0,6,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,10⟩ ∨
    cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,2,0,0,1,3,0,10⟩
  c6 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,2⟩ ∨
    cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,0,0,0,0,1,0,2⟩
  c7 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,4⟩ ∨
    cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,1,0,4⟩
  c8 : cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,7⟩ ∨
    cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨1,0,0,0,0,0,1,7⟩
  c17 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,2,0,0,0,0,1,8⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨2,1,0,0,0,0,1,8⟩
  c24 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨1,1,0,0,0,0,1,3⟩ ∨
    cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨3,1,0,0,0,1,0,3⟩
  c26 : cmp u ⟨1,0,0,2,0,0,0,0⟩ ⟨0,2,0,0,0,1,0,4⟩ ∨
    cmp u ⟨1,0,0,2,0,0,0,0⟩ ⟨1,0,0,0,0,0,1,4⟩ ∨
    cmp u ⟨1,0,0,2,0,0,0,0⟩ ⟨2,1,0,0,0,1,0,4⟩
  c27 : cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,6⟩ ∨
    cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨1,1,0,0,0,0,1,6⟩ ∨
    cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,6⟩ ∨
    cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨1,1,0,0,0,0,1,6⟩
  c28 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,1,0,0,0,0,1,4⟩ ∨
    cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,2,0,0,0,1,0,4⟩ ∨
    cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨3,0,0,0,0,1,0,4⟩ ∨
    cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,1,4⟩ ∨
    cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨0,2,0,0,0,1,0,4⟩ ∨
    cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨3,0,0,0,0,1,0,4⟩
  c29 : cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,1,0,6⟩ ∨
    cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨1,0,0,0,0,0,1,6⟩ ∨
    cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨3,0,0,0,0,1,0,6⟩
  c31 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,2,0,0,0,0,1,8⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨2,2,0,0,0,1,0,8⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨3,0,0,0,0,0,1,8⟩ ∨
    cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,8⟩ ∨
    cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨2,2,0,0,0,1,0,8⟩ ∨
    cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨3,0,0,0,0,0,1,8⟩
  c32 : cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨1,1,0,0,0,1,1,8⟩ ∨
    cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨1,2,0,0,0,2,0,8⟩ ∨
    cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨2,0,0,0,0,0,2,8⟩
  c37 : cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,6⟩ ∨
    cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨1,1,0,0,0,0,2,6⟩
  c43 : cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,7⟩ ∨
    cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨1,2,0,0,0,1,0,7⟩ ∨
    cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,7⟩ ∨
    cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨1,2,0,0,0,1,0,7⟩

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma step0 (f : Facts u)
    (t0 : cmp u ⟨0,7,0,6,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,10⟩)
    (t2 : cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,1,0,6⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c24 with t3|t3
  · rcases f.c26 with t4|t4|t4
    · rcases f.c7 with t5|t5
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,7,0,74⟩ f.hu
            (mul (mul (raise 16 f.v1) (mul (raise 6 f.v12) t2)) (mul (raise 2 t3) (mul (raise 7 t4) (raise 4 t5)))) (by decide) rfl
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,3,0,53⟩ f.hu
            (mul (mul (raise 11 f.v1) t0) (mul (raise 4 t4) (raise 3 t5))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨1,0,0,0,0,2,0,16⟩ f.hu
          (mul (mul (raise 4 f.v1) (raise 2 f.v12)) (mul (raise 3 t2) (raise 2 t4))) (by decide) rfl
    · rcases f.c7 with t5|t5
      · rcases f.c31 with t6|t6|t6|t6|t6|t6
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,2,0,29⟩ f.hu
              (mul (mul (raise 10 f.v1) (mul (raise 7 f.v12) (raise 5 t2))) (mul (raise 8 t4) (mul (raise 6 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,1,0,24⟩ f.hu
              (mul (mul (raise 9 f.v1) (mul (raise 7 f.v12) (raise 5 t2))) (mul (raise 8 t4) (mul (raise 7 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,2,0,35⟩ f.hu
              (mul (mul (raise 12 f.v1) (mul (raise 9 f.v12) (raise 8 t2))) (mul (raise 10 t4) (mul (raise 8 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,16⟩ f.hu
              (mul (mul (raise 4 f.v1) (mul (raise 2 f.v12) t2)) (mul (raise 2 t4) (mul t5 t6))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,1,0,11⟩ f.hu
              (mul (mul (raise 3 f.v1) (mul (raise 2 f.v12) t2)) (mul (raise 2 t4) (mul (raise 2 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,2,0,22⟩ f.hu
              (mul (mul (raise 6 f.v1) (mul (raise 4 f.v12) (raise 4 t2))) (mul (raise 4 t4) (mul (raise 3 t5) t6))) (by decide) rfl
      · rcases f.c31 with t6|t6|t6|t6|t6|t6
        · exact PairBudget.finish 6 ⟨0,0,0,0,0,0,0,96⟩ f.hu
              (mul (mul (raise 21 f.v1) (mul (raise 5 f.v12) (raise 2 t0))) (mul (mul (raise 4 t3) (raise 9 t4)) (mul (raise 21 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,44⟩ f.hu
              (mul (mul (raise 10 f.v1) (mul (raise 3 f.v12) t0)) (mul (mul (raise 3 t3) (raise 3 t4)) (mul (raise 11 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 8 ⟨0,0,0,0,0,0,0,125⟩ f.hu
              (mul (mul (raise 26 f.v1) (mul (raise 9 f.v12) (raise 2 t0))) (mul (mul (raise 8 t3) (raise 10 t4)) (mul (raise 30 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 5 ⟨0,0,0,0,0,0,0,85⟩ f.hu
              (mul (mul (raise 18 f.v1) (mul (raise 2 f.v12) (raise 2 t0))) (mul (mul t3 (raise 9 t4)) (mul (raise 16 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,33⟩ f.hu
              (mul (mul (raise 7 f.v1) t0) (mul (raise 3 t4) (mul (raise 6 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 7 ⟨0,0,0,0,0,0,0,114⟩ f.hu
              (mul (mul (raise 23 f.v1) (mul (raise 6 f.v12) (raise 2 t0))) (mul (mul (raise 5 t3) (raise 10 t4)) (mul (raise 25 t5) t6))) (by decide) rfl
  · rcases f.c26 with t4|t4|t4
    · rcases f.c7 with t5|t5
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,5,0,64⟩ f.hu
            (mul (mul (raise 14 f.v1) (mul (raise 6 f.v12) t2)) (mul (raise 2 t3) (mul (raise 7 t4) (raise 6 t5)))) (by decide) rfl
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,3,0,53⟩ f.hu
            (mul (mul (raise 11 f.v1) t0) (mul (raise 4 t4) (raise 3 t5))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨1,0,0,0,0,2,0,16⟩ f.hu
          (mul (mul (raise 4 f.v1) (raise 2 f.v12)) (mul (raise 3 t2) (raise 2 t4))) (by decide) rfl
    · rcases f.c7 with t5|t5
      · rcases f.c31 with t6|t6|t6|t6|t6|t6
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,2,0,29⟩ f.hu
              (mul (mul (raise 10 f.v1) (mul (raise 7 f.v12) (raise 5 t2))) (mul (raise 8 t4) (mul (raise 6 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,1,0,24⟩ f.hu
              (mul (mul (raise 9 f.v1) (mul (raise 7 f.v12) (raise 5 t2))) (mul (raise 8 t4) (mul (raise 7 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,2,0,35⟩ f.hu
              (mul (mul (raise 12 f.v1) (mul (raise 9 f.v12) (raise 8 t2))) (mul (raise 10 t4) (mul (raise 8 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,16⟩ f.hu
              (mul (mul (raise 4 f.v1) (mul (raise 2 f.v12) t2)) (mul (raise 2 t4) (mul t5 t6))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,1,0,11⟩ f.hu
              (mul (mul (raise 3 f.v1) (mul (raise 2 f.v12) t2)) (mul (raise 2 t4) (mul (raise 2 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,2,0,22⟩ f.hu
              (mul (mul (raise 6 f.v1) (mul (raise 4 f.v12) (raise 4 t2))) (mul (raise 4 t4) (mul (raise 3 t5) t6))) (by decide) rfl
      · rcases f.c28 with t6|t6|t6|t6|t6|t6
        · exact PairBudget.finish 9 ⟨0,0,0,0,0,0,0,157⟩ f.hu
              (mul (mul (raise 33 f.v1) (mul (raise 2 f.v12) (raise 4 t0))) (mul (mul (raise 3 t2) (raise 15 t4)) (mul (raise 27 t5) (raise 2 t6)))) (by decide) rfl
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,0,0,73⟩ f.hu
              (mul (mul (raise 15 f.v1) (mul (raise 2 t0) t2)) (mul (raise 6 t4) (mul (raise 12 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,0,0,68⟩ f.hu
              (mul (mul (raise 14 f.v1) (mul (raise 2 t0) (raise 3 t2))) (mul (raise 5 t4) (mul (raise 11 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 5 ⟨0,0,0,0,0,0,0,85⟩ f.hu
              (mul (mul (raise 17 f.v1) (mul (raise 2 f.v12) (raise 2 t0))) (mul (mul t2 (raise 11 t4)) (mul (raise 13 t5) (raise 2 t6)))) (by decide) rfl
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,37⟩ f.hu
              (mul (mul (raise 7 f.v1) t0) (mul (raise 4 t4) (mul (raise 5 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,32⟩ f.hu
              (mul (mul (raise 6 f.v1) (mul t0 (raise 2 t2))) (mul (raise 3 t4) (mul (raise 4 t5) t6))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step1 (f : Facts u)
    (t1 : cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,7⟩)
    (t2 : cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨1,0,0,0,0,0,1,6⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c17 with t3|t3|t3
  · exact PairBudget.finish 2 ⟨0,0,0,0,0,9,0,18⟩ f.hu
        (mul (mul (raise 9 f.v1) (mul (raise 9 f.v10) (raise 7 f.v12))) (mul t1 (mul (raise 4 t2) (raise 3 t3)))) (by decide) rfl
  · rcases f.c26 with t4|t4|t4
    · exact PairBudget.finish 1 ⟨1,0,0,0,0,2,0,7⟩ f.hu
          (mul (mul (raise 4 f.v1) (raise 3 f.v12)) (mul (raise 3 t2) (mul t3 (raise 2 t4)))) (by decide) rfl
    · exact PairBudget.finish 13 ⟨6,0,0,0,0,0,0,0⟩ f.hu
          (mul (mul (raise 52 f.v1) (mul (raise 33 f.v7) (raise 14 f.v10))) (mul (mul (raise 58 f.v12) (raise 39 t2)) (mul (raise 32 t3) (raise 19 t4)))) (by decide) rfl
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,0⟩ f.hu
          (mul (mul (raise 6 f.v1) (mul (raise 3 f.v7) (raise 7 f.v12))) (mul (mul t1 (raise 7 t2)) (mul (raise 3 t3) (raise 3 t4)))) (by decide) rfl
  · rcases f.c26 with t4|t4|t4
    · exact PairBudget.finish 23 ⟨0,0,0,0,0,0,0,0⟩ f.hu
          (mul (mul (mul (raise 78 f.v1) (raise 69 f.v7)) (mul (raise 60 f.v10) (raise 97 f.v12))) (mul (mul (raise 37 t1) (raise 46 t2)) (mul (raise 51 t3) (raise 9 t4)))) (by decide) rfl
    · exact PairBudget.finish 13 ⟨0,0,0,0,0,0,0,0⟩ f.hu
          (mul (mul (mul (raise 48 f.v1) (raise 39 f.v7)) (mul (raise 30 f.v10) (raise 56 f.v12))) (mul (mul (raise 26 t1) (raise 17 t2)) (mul (raise 30 t3) (raise 9 t4)))) (by decide) rfl
    · rcases f.c27 with t5|t5|t5|t5
      · exact PairBudget.finish 34 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (mul (raise 105 f.v1) (raise 54 f.v7)) (mul (raise 116 f.v12) (raise 65 t1))) (mul (mul (raise 68 t2) (raise 48 t3)) (mul (raise 48 t4) (raise 3 t5)))) (by decide) rfl
      · exact PairBudget.finish 14 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (mul (raise 45 f.v1) (raise 24 f.v7)) (mul (raise 49 f.v12) (raise 28 t1))) (mul (mul (raise 25 t2) (raise 21 t3)) (mul (raise 18 t4) (raise 3 t5)))) (by decide) rfl
      · exact PairBudget.finish 44 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (mul (raise 132 f.v1) (raise 66 f.v7)) (mul (raise 148 f.v12) (raise 82 t1))) (mul (mul (raise 88 t2) (raise 60 t3)) (mul (raise 69 t4) (raise 3 t5)))) (by decide) rfl
      · exact PairBudget.finish 8 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (mul (raise 24 f.v1) (raise 12 f.v7)) (mul (raise 27 f.v12) (raise 15 t1))) (mul (mul (raise 15 t2) (raise 11 t3)) (mul (raise 13 t4) t5))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step2 (f : Facts u)
    (t0 : cmp u ⟨0,7,0,6,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,10⟩)
    (t1 : cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,7⟩)
    (t2 : cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨3,0,0,0,0,1,0,6⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c7 with t3|t3
  · rcases f.c27 with t4|t4|t4|t4
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,16⟩ f.hu
          (mul (mul (raise 4 f.v1) (raise 2 f.v12)) (mul t2 (mul (raise 2 t3) (raise 2 t4)))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,0⟩ f.hu
          (mul (mul (raise 4 f.v1) (mul (raise 2 f.v7) (raise 4 f.v12))) (mul (mul (raise 2 f.v19) (raise 2 t1)) (mul t2 (raise 4 t4)))) (by decide) rfl
    · rcases f.c26 with t5|t5|t5
      · exact PairBudget.finish 19 ⟨6,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (raise 36 f.v10) (mul (raise 34 f.v12) t0)) (mul (mul (raise 65 t2) (raise 34 t3)) (mul (raise 17 t4) (raise 13 t5)))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨2,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (raise 2 f.v12) (raise 3 t2)) (mul (raise 2 t4) (raise 2 t5))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (raise 2 f.v10) (mul (raise 2 f.v12) (raise 3 t2))) (mul (raise 2 t3) (mul t4 t5))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,4⟩ f.hu
          (mul (mul (raise 4 f.v10) (raise 2 f.v12)) (mul (raise 3 t2) (raise 2 t4))) (by decide) rfl
  · rcases f.c28 with t4|t4|t4|t4|t4|t4
    · exact PairBudget.finish 9 ⟨0,0,0,0,0,0,0,100⟩ f.hu
          (mul (mul (raise 18 f.v1) (mul (raise 18 f.v10) (raise 2 f.v12))) (mul (mul (raise 4 t0) (raise 15 t2)) (mul (raise 30 t3) (raise 2 t4)))) (by decide) rfl
    · exact PairBudget.finish 4 ⟨0,0,0,0,0,0,0,50⟩ f.hu
          (mul (mul (raise 9 f.v1) (mul (raise 7 f.v10) (raise 2 t0))) (mul (raise 6 t2) (mul (raise 13 t3) t4))) (by decide) rfl
    · exact PairBudget.finish 4 ⟨0,0,0,0,0,0,0,51⟩ f.hu
          (mul (mul (raise 9 f.v1) (mul (raise 8 f.v10) (raise 2 t0))) (mul (raise 5 t2) (mul (raise 14 t3) t4))) (by decide) rfl
    · exact PairBudget.finish 5 ⟨0,0,0,0,0,0,0,42⟩ f.hu
          (mul (mul (raise 6 f.v1) (mul (raise 12 f.v10) (raise 2 f.v12))) (mul (mul (raise 2 t0) (raise 11 t2)) (mul (raise 14 t3) (raise 2 t4)))) (by decide) rfl
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,21⟩ f.hu
          (mul (mul (raise 3 f.v1) (mul (raise 4 f.v10) t0)) (mul (raise 4 t2) (mul (raise 5 t3) t4))) (by decide) rfl
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,22⟩ f.hu
          (mul (mul (raise 3 f.v1) (mul (raise 5 f.v10) t0)) (mul (raise 3 t2) (mul (raise 6 t3) t4))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step3 (f : Facts u)
    (t1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,1,0,4⟩)
    (t2 : cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,6⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c26 with t3|t3|t3
  · rcases f.c32 with t4|t4|t4
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,1,0,18⟩ f.hu
          (mul (mul (raise 5 f.v1) f.v2) (mul (raise 2 f.v12) (mul (raise 2 t1) (raise 2 t4)))) (by decide) rfl
    · rcases f.c6 with t5|t5
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,19⟩ f.hu
            (mul (mul (raise 5 f.v1) (mul (raise 2 f.v12) (raise 2 t1))) (mul t2 (mul t4 t5))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,21⟩ f.hu
            (mul (mul (raise 5 f.v1) (raise 2 f.v12)) (mul (raise 2 t1) (mul (raise 2 t2) t5))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,1,0,19⟩ f.hu
          (mul (mul (raise 5 f.v1) (raise 2 f.v12)) (mul (raise 2 t1) (mul (raise 2 t3) t4))) (by decide) rfl
  · exact PairBudget.finish 1 ⟨1,0,0,0,0,0,0,13⟩ f.hu
        (mul (mul (raise 4 f.v1) (mul (raise 2 f.v9) f.v10)) (mul (raise 2 f.v12) (mul (raise 5 t1) (raise 2 t3)))) (by decide) rfl
  · rcases f.c32 with t4|t4|t4
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,1,0,18⟩ f.hu
          (mul (mul (raise 5 f.v1) f.v2) (mul (raise 2 f.v12) (mul (raise 2 t1) (raise 2 t4)))) (by decide) rfl
    · rcases f.c6 with t5|t5
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,19⟩ f.hu
            (mul (mul (raise 5 f.v1) (mul (raise 2 f.v12) (raise 2 t1))) (mul t2 (mul t4 t5))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,21⟩ f.hu
            (mul (mul (raise 5 f.v1) (raise 2 f.v12)) (mul (raise 2 t1) (mul (raise 2 t2) t5))) (by decide) rfl
    · rcases f.c31 with t5|t5|t5|t5|t5|t5
      · exact PairBudget.finish 4 ⟨0,0,0,0,0,0,0,56⟩ f.hu
            (mul (mul (raise 17 f.v1) (mul (raise 9 f.v12) (raise 11 t1))) (mul (mul (raise 4 t2) (raise 5 t3)) (mul (raise 2 t4) t5))) (by decide) rfl
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,26⟩ f.hu
            (mul (mul (raise 9 f.v1) (mul (raise 5 f.v12) (raise 5 t1))) (mul (mul (raise 3 t2) t3) (mul t4 t5))) (by decide) rfl
      · exact PairBudget.finish 6 ⟨0,0,0,0,0,0,0,93⟩ f.hu
            (mul (mul (raise 26 f.v1) (mul (raise 13 f.v12) (raise 16 t1))) (mul (mul (raise 8 t2) (raise 6 t3)) (mul (raise 2 t4) t5))) (by decide) rfl
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,39⟩ f.hu
            (mul (mul (raise 11 f.v1) (mul (raise 6 f.v12) (raise 9 t1))) (mul (mul t2 (raise 5 t3)) (mul (raise 2 t4) t5))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,9⟩ f.hu
            (mul (mul (raise 3 f.v1) (mul (raise 2 f.v12) (raise 3 t1))) (mul t3 (mul t4 t5))) (by decide) rfl
      · exact PairBudget.finish 5 ⟨0,0,0,0,0,0,0,76⟩ f.hu
            (mul (mul (raise 20 f.v1) (mul (raise 10 f.v12) (raise 14 t1))) (mul (mul (raise 5 t2) (raise 6 t3)) (mul (raise 2 t4) t5))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step4 (f : Facts u)
    (t0 : cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,2,0,0,1,3,0,10⟩)
    (t1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,1,0,4⟩)
    (t2 : cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨1,1,0,0,0,0,2,6⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c32 with t3|t3|t3
  · exact PairBudget.finish 6 ⟨0,0,0,0,0,0,0,115⟩ f.hu
        (mul (mul (raise 27 f.v1) (mul (raise 8 f.v12) f.v14)) (mul (mul (raise 3 t0) (raise 15 t1)) (mul t2 (raise 6 t3)))) (by decide) rfl
  · rcases f.c43 with t4|t4|t4|t4
    · rcases f.c6 with t5|t5
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,49⟩ f.hu
            (mul (mul (raise 14 f.v1) (mul (raise 6 f.v12) (raise 7 t1))) (mul (mul t2 (raise 4 t3)) (mul t4 (raise 3 t5)))) (by decide) rfl
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,47⟩ f.hu
            (mul (mul (raise 13 f.v1) (mul (raise 6 f.v12) (raise 8 t1))) (mul (mul (raise 2 t2) (raise 2 t3)) (mul (raise 2 t4) (raise 3 t5)))) (by decide) rfl
    · rcases f.c6 with t5|t5
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,32⟩ f.hu
            (mul (mul (raise 9 f.v1) (mul (raise 4 f.v12) (raise 5 t1))) (mul (mul t2 (raise 2 t3)) (mul t4 (raise 2 t5)))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,15⟩ f.hu
            (mul (mul (raise 4 f.v1) (mul (raise 2 f.v12) (raise 3 t1))) (mul t2 (mul t4 t5))) (by decide) rfl
    · rcases f.c6 with t5|t5
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,49⟩ f.hu
            (mul (mul (raise 14 f.v1) (mul (raise 6 f.v12) (raise 5 t1))) (mul (mul t2 (raise 5 t3)) (mul t4 (raise 3 t5)))) (by decide) rfl
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,47⟩ f.hu
            (mul (mul (raise 13 f.v1) (mul (raise 6 f.v12) (raise 4 t1))) (mul (mul (raise 2 t2) (raise 4 t3)) (mul (raise 2 t4) (raise 3 t5)))) (by decide) rfl
    · rcases f.c6 with t5|t5
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,32⟩ f.hu
            (mul (mul (raise 9 f.v1) (mul (raise 4 f.v12) (raise 3 t1))) (mul (mul t2 (raise 3 t3)) (mul t4 (raise 2 t5)))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,15⟩ f.hu
            (mul (mul (raise 4 f.v1) (mul (raise 2 f.v12) t1)) (mul (mul t2 t3) (mul t4 t5))) (by decide) rfl
  · rcases f.c26 with t4|t4|t4
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,1,0,19⟩ f.hu
          (mul (mul (raise 5 f.v1) (raise 2 f.v12)) (mul (raise 2 t1) (mul t3 (raise 2 t4)))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨1,0,0,0,0,2,0,19⟩ f.hu
          (mul (mul (raise 4 f.v1) (raise 3 f.v10)) (mul (raise 2 f.v12) (mul (raise 3 t1) (raise 2 t4)))) (by decide) rfl
    · rcases f.c43 with t5|t5|t5|t5
      · rcases f.c28 with t6|t6|t6|t6|t6|t6
        · exact PairBudget.finish 7 ⟨0,0,0,0,0,0,0,86⟩ f.hu
              (mul (mul (raise 25 f.v1) (mul (raise 14 f.v12) (raise 24 t1))) (mul (mul (raise 5 t3) (raise 11 t4)) (mul (raise 3 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 5 ⟨0,0,0,0,0,0,0,62⟩ f.hu
              (mul (mul (raise 18 f.v1) (mul (raise 10 f.v12) (raise 17 t1))) (mul (mul (raise 4 t3) (raise 7 t4)) (mul (raise 2 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 11 ⟨0,0,0,0,0,0,0,131⟩ f.hu
              (mul (mul (raise 39 f.v1) (mul (raise 22 f.v12) (raise 38 t1))) (mul (mul (raise 8 t3) (raise 16 t4)) (mul (raise 6 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,37⟩ f.hu
              (mul (mul (raise 10 f.v1) (mul (raise 6 f.v12) (raise 9 t1))) (mul (mul (raise 2 t3) (raise 6 t4)) (mul t5 t6))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,13⟩ f.hu
              (mul (mul (raise 3 f.v1) (mul (raise 2 f.v12) (raise 2 t1))) (mul t3 (mul (raise 2 t4) t6))) (by decide) rfl
        · exact PairBudget.finish 7 ⟨0,0,0,0,0,0,0,82⟩ f.hu
              (mul (mul (raise 24 f.v1) (mul (raise 14 f.v12) (raise 23 t1))) (mul (mul (raise 5 t3) (raise 11 t4)) (mul (raise 4 t5) t6))) (by decide) rfl
      · exact PairBudget.finish 3 ⟨2,0,0,0,0,1,0,33⟩ f.hu
            (mul (mul (raise 11 f.v1) (raise 6 f.v12)) (mul (raise 10 t1) (mul (raise 3 t3) (raise 4 t5)))) (by decide) rfl
      · rcases f.c28 with t6|t6|t6|t6|t6|t6
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,37⟩ f.hu
              (mul (mul (raise 10 f.v1) (mul (raise 6 f.v12) (raise 9 t1))) (mul (mul (raise 2 t3) (raise 6 t4)) (mul t5 t6))) (by decide) rfl
        · exact PairBudget.finish 7 ⟨0,0,0,0,0,0,0,88⟩ f.hu
              (mul (mul (raise 24 f.v1) (mul (raise 14 f.v12) (raise 21 t1))) (mul (mul (raise 6 t3) (raise 11 t4)) (mul (raise 2 t5) (raise 3 t6)))) (by decide) rfl
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,33⟩ f.hu
              (mul (mul (raise 9 f.v1) (mul (raise 6 f.v12) (raise 8 t1))) (mul (mul (raise 2 t3) (raise 6 t4)) (mul (raise 2 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 5 ⟨0,0,0,0,0,0,0,62⟩ f.hu
              (mul (mul (raise 15 f.v1) (mul (raise 10 f.v12) (raise 12 t1))) (mul (mul (raise 3 t3) (raise 13 t4)) (mul t5 (raise 3 t6)))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,13⟩ f.hu
              (mul (mul (raise 3 f.v1) (mul (raise 2 f.v12) (raise 2 t1))) (mul t3 (mul (raise 2 t4) t6))) (by decide) rfl
        · exact PairBudget.finish 5 ⟨0,0,0,0,0,0,0,50⟩ f.hu
              (mul (mul (raise 12 f.v1) (mul (raise 10 f.v12) (raise 9 t1))) (mul (mul (raise 3 t3) (raise 13 t4)) (mul (raise 4 t5) (raise 3 t6)))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,10⟩ f.hu
            (mul (mul (raise 3 f.v1) (mul (raise 2 f.v12) (raise 2 t1))) (mul t3 (mul (raise 2 t4) t5))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma conclude (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c5 with t0|t0
  · rcases f.c8 with t1|t1
    · rcases f.c29 with t2|t2|t2
      · exact step0 f t0 t2
      · exact step1 f t1 t2
      · exact step2 f t0 t1 t2
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,5,0,24⟩ f.hu
          (mul (mul f.v0 (raise 5 f.v1)) (mul (raise 5 f.v10) (mul (raise 2 f.v12) (raise 2 t1)))) (by decide) rfl
  · rcases f.c7 with t1|t1
    · rcases f.c8 with t2|t2
      · rcases f.c29 with t3|t3|t3
        · rcases f.c26 with t4|t4|t4
          · exact PairBudget.finish 2 ⟨0,0,0,0,0,3,0,50⟩ f.hu
                (mul (mul (raise 11 f.v1) (raise 3 f.v12)) (mul t0 (mul (raise 3 t1) (raise 4 t4)))) (by decide) rfl
          · exact PairBudget.finish 2 ⟨0,0,0,0,0,3,0,40⟩ f.hu
                (mul (mul (raise 9 f.v1) (mul (raise 3 f.v12) t0)) (mul t1 (mul (raise 4 t3) (raise 2 t4)))) (by decide) rfl
          · rcases f.c31 with t5|t5|t5|t5|t5|t5
            · exact PairBudget.finish 3 ⟨0,0,0,0,0,2,0,29⟩ f.hu
                  (mul (mul (raise 10 f.v1) (mul (raise 7 f.v12) (raise 6 t1))) (mul (raise 5 t3) (mul (raise 8 t4) t5))) (by decide) rfl
            · exact PairBudget.finish 3 ⟨0,0,0,0,0,1,0,24⟩ f.hu
                  (mul (mul (raise 9 f.v1) (mul (raise 7 f.v12) (raise 7 t1))) (mul (raise 5 t3) (mul (raise 8 t4) t5))) (by decide) rfl
            · exact PairBudget.finish 4 ⟨0,0,0,0,0,2,0,35⟩ f.hu
                  (mul (mul (raise 12 f.v1) (mul (raise 9 f.v12) (raise 8 t1))) (mul (raise 8 t3) (mul (raise 10 t4) t5))) (by decide) rfl
            · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,16⟩ f.hu
                  (mul (mul (raise 4 f.v1) (mul (raise 2 f.v12) t1)) (mul t3 (mul (raise 2 t4) t5))) (by decide) rfl
            · exact PairBudget.finish 1 ⟨0,0,0,0,0,1,0,11⟩ f.hu
                  (mul (mul (raise 3 f.v1) (mul (raise 2 f.v12) (raise 2 t1))) (mul t3 (mul (raise 2 t4) t5))) (by decide) rfl
            · exact PairBudget.finish 2 ⟨0,0,0,0,0,2,0,22⟩ f.hu
                  (mul (mul (raise 6 f.v1) (mul (raise 4 f.v12) (raise 3 t1))) (mul (raise 4 t3) (mul (raise 4 t4) t5))) (by decide) rfl
        · rcases f.c17 with t4|t4|t4
          · exact PairBudget.finish 11 ⟨0,0,0,0,0,18,0,135⟩ f.hu
                (mul (mul (raise 54 f.v1) (mul (raise 25 f.v12) (raise 9 t0))) (mul (raise 10 t2) (mul (raise 13 t3) (raise 12 t4)))) (by decide) rfl
          · rcases f.c26 with t5|t5|t5
            · exact PairBudget.finish 2 ⟨0,0,0,0,0,3,0,8⟩ f.hu
                  (mul (mul (raise 8 f.v1) (mul (raise 6 f.v12) t0)) (mul (raise 6 t3) (mul (raise 3 t4) t5))) (by decide) rfl
            · exact PairBudget.finish 19 ⟨5,0,0,0,0,0,0,0⟩ f.hu
                  (mul (mul (raise 76 f.v1) (mul (raise 31 f.v7) (raise 74 f.v12))) (mul (mul (raise 7 t0) (raise 57 t3)) (mul (raise 43 t4) (raise 17 t5)))) (by decide) rfl
            · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                  (mul (mul (raise 6 f.v1) (mul (raise 3 f.v7) (raise 7 f.v12))) (mul (mul t2 (raise 7 t3)) (mul (raise 3 t4) (raise 3 t5)))) (by decide) rfl
          · rcases f.c27 with t5|t5|t5|t5
            · exact PairBudget.finish 98 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                  (mul (mul (mul (raise 369 f.v1) (raise 150 f.v7)) (mul (raise 340 f.v12) (raise 48 t0))) (mul (mul (raise 169 t2) (raise 148 t3)) (mul (raise 192 t4) (raise 27 t5)))) (by decide) rfl
            · exact PairBudget.finish 16 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                  (mul (mul (mul (raise 63 f.v1) (raise 30 f.v7)) (mul (raise 59 f.v12) (raise 6 t0))) (mul (mul (raise 32 t2) (raise 17 t3)) (mul (raise 33 t4) (raise 9 t5)))) (by decide) rfl
            · exact PairBudget.finish 97 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                  (mul (mul (mul (raise 360 f.v1) (raise 111 f.v7)) (mul (raise 320 f.v12) (raise 69 t0))) (mul (mul (raise 140 t2) (raise 125 t3)) (mul (raise 195 t4) (raise 27 t5)))) (by decide) rfl
            · exact PairBudget.finish 47 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                  (mul (mul (mul (raise 180 f.v1) (raise 51 f.v7)) (mul (raise 157 f.v12) (raise 39 t0))) (mul (mul (raise 67 t2) (raise 28 t3)) (mul (raise 102 t4) (raise 27 t5)))) (by decide) rfl
        · rcases f.c27 with t4|t4|t4|t4
          · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul f.v1 (mul (raise 2 f.v12) (raise 2 t1))) (mul t2 (mul (raise 3 t3) t4))) (by decide) rfl
          · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (raise 4 f.v1) (mul (raise 2 f.v7) (raise 4 f.v12))) (mul (mul (raise 2 f.v19) (raise 2 t2)) (mul t3 (raise 4 t4)))) (by decide) rfl
          · rcases f.c26 with t5|t5|t5
            · exact PairBudget.finish 11 ⟨0,0,0,0,0,0,0,6⟩ f.hu
                  (mul (mul (raise 24 f.v10) (mul (raise 20 f.v12) (raise 2 t0))) (mul (mul (raise 20 t1) (raise 37 t3)) (mul (raise 10 t4) (raise 2 t5)))) (by decide) rfl
            · exact PairBudget.finish 9 ⟨0,0,0,0,0,0,0,7⟩ f.hu
                  (mul (mul (raise 19 f.v10) (mul (raise 16 f.v12) (raise 2 t0))) (mul (mul (raise 15 t1) (raise 30 t3)) (mul (raise 9 t4) t5))) (by decide) rfl
            · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                  (mul (mul (raise 2 f.v10) (mul (raise 2 f.v12) (raise 2 t1))) (mul (raise 3 t3) (mul t4 t5))) (by decide) rfl
          · exact PairBudget.finish 19 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 2 f.v1) (raise 20 f.v10)) (mul (raise 32 f.v12) (raise 6 t0))) (mul (mul (raise 10 t1) (raise 16 t2)) (mul (raise 61 t3) (raise 22 t4)))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,5,0,24⟩ f.hu
            (mul (mul (raise 5 f.v1) f.v2) (mul (raise 4 f.v10) (mul (raise 2 f.v12) (raise 2 t2)))) (by decide) rfl
    · rcases f.c37 with t2|t2
      · exact step3 f t1 t2
      · exact step4 f t0 t1 t2

set_option maxHeartbeats 5000000 in
lemma result {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (bk : AtCC.B3 b (q^β) (q^i) L)
    (hc : β ≤ α) (hr : q^(min α β) ∣ a+b+1) (_hk0 : 3*β ≤ i) (hk1 : i ≤ 4*β) (_hj0 : 1*β ≤ α) (_hj1 : α ≤ 2*β) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hidx := d.index
  have u6 : (q^β) ≤ T*2^2 ∨
      (q^β) ≤ a*L*2^2 := by
    have hu := bc_01_0 d.d hr hc d.ht d.h1
    have he : min (i) (β) = β := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u7 : (q^α) ≤ T*2^4 ∨
      (q^α) ≤ b*L*2^4 := by
    have hu := bc_01_1 d.d hr hc d.ht d.h1
    have he : min (i) (min (β*2) (α)) = α := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u8 : a*(q^α)*(q^β) ≤ b^3*L*2^7 ∨
      a*(q^α)*(q^β) ≤ a*T*2^7 := by
    have hu := bc_01_2 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*3) (α+β)) = α+β := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u17 : a*(q^i) ≤ b^2*T*2^8 ∨
      a*(q^i) ≤ b^4*L*2^8 ∨
      a*(q^i) ≤ a^2*b*T*2^8 := by
    have hu := bc_01_11 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (β*4) = i := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u24 : (q^β)^3 ≤ a*b*T*2^3 ∨
      (q^β)^3 ≤ a^3*b*L*2^3 := by
    have hu := bc_01_18 d.d hr hc d.ht d.h1
    have he : min (i) (β*3) = β*3 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u26 : a*(q^β)^2 ≤ b^2*L*2^4 ∨
      a*(q^β)^2 ≤ a*T*2^4 ∨
      a*(q^β)^2 ≤ a^2*b*L*2^4 := by
    have hu := bc_01_20 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (β*2) = β*2 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u27 : a*(q^β)^3 ≤ b^3*L*2^6 ∨
      a*(q^β)^3 ≤ a*b*T*2^6 ∨
      a*(q^α)^2 ≤ b^3*L*2^6 ∨
      a*(q^α)^2 ≤ a*b*T*2^6 := by
    have hu := bc_01_21 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*3) (α*2)) = min (β*3) (α*2) := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u28 : (q^β)^3 ≤ b*T*2^4 ∨
      (q^β)^3 ≤ b^2*L*2^4 ∨
      (q^β)^3 ≤ a^3*L*2^4 ∨
      (q^α)^2 ≤ b*T*2^4 ∨
      (q^α)^2 ≤ b^2*L*2^4 ∨
      (q^α)^2 ≤ a^3*L*2^4 := by
    have hu := bc_01_22 d.d hr hc d.ht d.h1
    have he : min (i) (min (β*3) (α*2)) = min (β*3) (α*2) := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u29 : (q^α)*(q^β) ≤ b^2*L*2^6 ∨
      (q^α)*(q^β) ≤ a*T*2^6 ∨
      (q^α)*(q^β) ≤ a^3*L*2^6 := by
    have hu := bc_01_23 d.d hr hc d.ht d.h1
    have he : min (i) (min (β*3) (α+β)) = α+β := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u31 : a*(q^i) ≤ b^2*T*2^8 ∨
      a*(q^i) ≤ a^2*b^2*L*2^8 ∨
      a*(q^i) ≤ a^3*T*2^8 ∨
      a*(q^α)*(q^β)^2 ≤ b^2*T*2^8 ∨
      a*(q^α)*(q^β)^2 ≤ a^2*b^2*L*2^8 ∨
      a*(q^α)*(q^β)^2 ≤ a^3*T*2^8 := by
    have hu := bc_01_25 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*4) (α+β*2)) = min (i) (α+β*2) := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u32 : a*(q^β)^3 ≤ a*b*L*T*2^8 ∨
      a*(q^β)^3 ≤ a*b^2*L^2*2^8 ∨
      a*(q^β)^3 ≤ a^2*T^2*2^8 := by
    have hu := bc_01_26 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (β*3) = β*3 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u37 : a*(q^β)^3 ≤ b^2*L*T*2^6 ∨
      a*(q^β)^3 ≤ a*b*T^2*2^6 := by
    have hu := bc_01_31 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (β*3) = β*3 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u43 : a*(q^β)^3 ≤ b^2*T*2^7 ∨
      a*(q^β)^3 ≤ a*b^2*L*2^7 ∨
      a*(q^α)^2 ≤ b^2*T*2^7 ∨
      a*(q^α)^2 ≤ a*b^2*L*2^7 := by
    have hu := bc_01_37 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*3) (α*2)) = min (β*3) (α*2) := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have hf := Facts.mk d.hu
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hf
  have ho := conclude (hf d.d.hab.le d.bigA d.bigB d.hl (Nat.pow_le_pow_right d.d.pq.pos hc) (by simpa only [min_eq_right hc] using d.common) d.size bk.v13 (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.d.pq.pos hk1) bk.c20 u6 u7 u8 u17 u24 u26 u27 u28 u29 u31 u32 u37 u43)
  simpa only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ho

end stage0131

namespace stage0132
open PairBudget

private structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩
  v1 : cmp u ⟨0,0,1,0,0,0,0,1⟩ ⟨2,0,0,0,0,0,0,0⟩
  v8 : cmp u ⟨0,4,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,4⟩
  v10 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩
  v12 : cmp u ⟨0,2,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩
  v19 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,0,4,0,0,0,0⟩
  v20 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩
  c0 : cmp u ⟨3,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,1,0,0,7⟩ ∨
    cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩
  c7 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,4⟩ ∨
    cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,1,0,0,0,1,0,4⟩
  c8 : cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,7⟩ ∨
    cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨1,0,0,0,0,0,1,7⟩
  c33 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,1,0,0,0,0,2,7⟩
  c34 : cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,2,8⟩
  c36 : cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,9⟩ ∨
    cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨1,1,0,0,0,0,2,9⟩

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma conclude (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c0 with t0|t0
  · rcases f.c7 with t1|t1
    · rcases f.c8 with t2|t2
      · exact PairBudget.finish 5 ⟨0,0,0,0,0,15,0,76⟩ f.hu
            (mul (mul (raise 32 f.v1) (mul (raise 13 f.v12) (raise 6 f.v19))) (mul (raise 3 t0) (mul (raise 13 t1) (raise 10 t2)))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,5,0,30⟩ f.hu
            (mul (mul (raise 5 f.v0) (raise 7 f.v1)) (mul f.v10 (mul (raise 2 f.v12) (raise 2 t2)))) (by decide) rfl
    · rcases f.c36 with t3|t3
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,30⟩ f.hu
            (mul (mul (raise 16 f.v1) (mul (raise 9 f.v12) (raise 3 f.v19))) (mul (raise 14 t1) (mul (raise 4 f.c34) t3))) (by decide) rfl
      · exact PairBudget.finish 6 ⟨0,0,0,0,0,0,0,53⟩ f.hu
            (mul (mul (raise 32 f.v1) (mul (raise 18 f.v12) (raise 7 f.v19))) (mul (mul t0 (raise 30 t1)) (mul (raise 7 f.c34) (raise 2 t3)))) (by decide) rfl
  · rcases f.c7 with t2|t2
    · rcases f.c8 with t3|t3
      · exact PairBudget.finish 7 ⟨0,0,0,0,0,21,0,119⟩ f.hu
            (mul (mul (raise 43 f.v1) (mul (raise 17 f.v12) (raise 9 f.v19))) (mul (raise 3 t0) (mul (raise 17 t2) (raise 14 t3)))) (by decide) rfl
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,10,0,63⟩ f.hu
            (mul (mul (raise 12 f.v0) (raise 15 f.v1)) (mul (raise 4 f.v12) (mul f.v20 (raise 4 t3)))) (by decide) rfl
    · exact PairBudget.finish 7 ⟨0,0,0,0,0,0,0,59⟩ f.hu
          (mul (mul (raise 39 f.v1) (mul f.v8 (raise 18 f.v12))) (mul (mul (raise 16 f.v19) (raise 5 t0)) (mul (raise 9 f.c33) (raise 35 t2)))) (by decide) rfl

set_option maxHeartbeats 5000000 in
lemma result {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (_bk : AtCC.B3 b (q^β) (q^i) L)
    (hc : β ≤ α) (hr : q^(min α β) ∣ a+b+1) (_hk0 : 3*β ≤ i) (hk1 : i ≤ 4*β) (hj0 : 2*β ≤ α) (_hj1 : α ≤ 3*β) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hidx := d.index
  have u7 : (q^β)^2 ≤ T*2^4 ∨
      (q^β)^2 ≤ b*L*2^4 := by
    have hu := bc_01_1 d.d hr hc d.ht d.h1
    have he : min (i) (min (β*2) (α)) = β*2 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u8 : a*(q^β)^3 ≤ b^3*L*2^7 ∨
      a*(q^β)^3 ≤ a*T*2^7 := by
    have hu := bc_01_2 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*3) (α+β)) = β*3 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u33 : (q^β)^3 ≤ b*T^2*2^7 := by
    have hu := bc_01_27 d.d hr hc d.ht d.h1
    have he : min (i) (min (β*3) (α+β)) = β*3 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u34 : a*(q^α)*(q^β) ≤ b^2*T^2*2^8 := by
    have hu := bc_01_28 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*4) (α+β)) = α+β := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u36 : a*(q^α)*(q^β) ≤ b^2*L*T*2^9 ∨
      a*(q^α)*(q^β) ≤ a*b*T^2*2^9 := by
    have hu := bc_01_30 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*4) (α+β)) = α+β := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have hf := Facts.mk d.hu
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hf
  have ho := conclude (hf d.d.hab.le d.bigA d.v12 (by simpa only [min_eq_right hc] using d.common) d.size (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.d.pq.pos hk1) (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.d.pq.pos hj0) d.small u7 u8 u33 u34 u36)
  simpa only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ho

end stage0132

end AtBC

end RedBOneOutsideHighValuationAux
