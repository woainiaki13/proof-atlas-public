import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Tail

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

/-! A comparison of products of eight positive integers.
The last coordinate will be used for powers of two. -/
namespace PairBudget

structure Exp where
  a : ℕ
  b : ℕ
  x : ℕ
  r : ℕ
  d : ℕ
  h : ℕ
  e : ℕ
  k : ℕ

def val (u p : Exp) : ℕ :=
  u.a^p.a * u.b^p.b * u.x^p.x * u.r^p.r * u.d^p.d * u.h^p.h * u.e^p.e * u.k^p.k

def add (p t : Exp) : Exp :=
  ⟨p.a+t.a,p.b+t.b,p.x+t.x,p.r+t.r,p.d+t.d,p.h+t.h,p.e+t.e,p.k+t.k⟩

def scale (n : ℕ) (p : Exp) : Exp :=
  ⟨p.a*n,p.b*n,p.x*n,p.r*n,p.d*n,p.h*n,p.e*n,p.k*n⟩

def cmp (u p t : Exp) : Prop := val u p ≤ val u t

lemma val_add (u p t : Exp) : val u (add p t) = val u p * val u t := by
  simp only [val, add, pow_add]
  ring

lemma val_scale (u p : Exp) (n : ℕ) : val u (scale n p) = (val u p)^n := by
  simp only [val, scale, pow_mul, mul_pow]

variable {u p t i j : Exp}

lemma mul (h : cmp u p t) (g : cmp u i j) : cmp u (add p i) (add t j) := by
  unfold cmp
  rw [val_add,val_add]
  exact Nat.mul_le_mul h g

lemma raise (n : ℕ) (h : cmp u p t) : cmp u (scale n p) (scale n t) := by
  unfold cmp
  rw [val_scale,val_scale]
  exact Nat.pow_le_pow_left h n

/-- Multiply the selected inequalities, use the nonnegative excess exponents,
and cancel the common factor and the positive power. -/
lemma finish (n : ℕ) (excess : Exp) (hu : ∀ r, 0 < val u r)
    (h : cmp u i j) (hn : 0 < n)
    (he : add (scale n t) i = add (add (scale n p) j) excess) :
    cmp u p t := by
  have h1 := congrArg (val u) he
  simp only [val_add,val_scale] at h1
  have h2 : (val u p)^n ≤ (val u t)^n := by
    apply Nat.le_of_mul_le_mul_right _ (hu i)
    rw [h1]
    exact (Nat.mul_le_mul_left _ h).trans (Nat.le_mul_of_pos_right _ (hu excess))
  exact le_of_not_gt (fun ht => (Nat.pow_lt_pow_left ht hn.ne').not_ge h2)

/- A finite product argument for c and b² from the high row and a from C. -/
set_option maxHeartbeats 4000000 in
lemma product_bound (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v3 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v4 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩)
    (v5 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,0⟩)
    (v6 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,2,0,0,1,0,0,0⟩)
    (v7 : cmp u ⟨1,0,1,0,0,1,0,0⟩ ⟨0,2,0,0,1,0,1,2⟩)
    (v8 : cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨0,2,0,0,1,0,1,0⟩)
    (c0 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩)
    (c1 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (c2 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    (c3 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨1,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨1,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,2⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,2⟩ ∨
      cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,2⟩)
    (c4 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,1,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,3⟩)
    (c5 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩ ∨
      cmp u ⟨0,0,0,0,0,2,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩ ∨
      cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,0,0,0,2,0,0⟩ ⟨1,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,3⟩)
    (c6 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,4⟩ ∨
      cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨0,0,0,0,4,0,0,4⟩ ∨
      cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,4⟩ ∨
      cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨1,0,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,4⟩)
    (c7 : cmp u ⟨0,0,0,4,0,0,0,0⟩ ⟨0,2,0,0,1,1,1,0⟩ ∨
      cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,5,0,0,0,0,0,5⟩)
    (c8 : cmp u ⟨0,0,0,0,0,2,0,0⟩ ⟨0,0,0,0,0,0,1,7⟩ ∨
      cmp u ⟨0,0,0,0,0,8,0,0⟩ ⟨0,4,0,0,2,0,3,2⟩ ∨
      cmp u ⟨0,0,0,0,0,8,0,0⟩ ⟨0,10,0,0,5,0,0,5⟩)
    (c9 : cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,4,0,0,0,0,0,6⟩ ∨
      cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨0,4,0,0,0,0,0,6⟩ ∨
      cmp u ⟨2,0,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,0⟩)
    (c10 : cmp u ⟨0,0,3,0,0,2,0,0⟩ ⟨2,2,0,0,1,0,2,6⟩ ∨
      cmp u ⟨0,0,3,0,0,3,0,0⟩ ⟨2,4,0,0,2,0,1,6⟩ ∨
      cmp u ⟨1,0,3,0,0,2,0,0⟩ ⟨0,4,0,0,2,0,2,6⟩)
    (c11 : cmp u ⟨1,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩ ∨
      cmp u ⟨2,0,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,0⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨2,16,0,0,7,0,2,40⟩ := by
  rcases c0 with v9|v9
  · rcases c1 with v10|v10|v10|v10
    · rcases c2 with v11|v11
      · exact finish 8 ⟨0,0,0,0,0,0,0,222⟩ hu
          (mul (mul (raise 10 v3) (mul (raise 27 v4) (raise 4 v7))) (mul (mul (raise 12 v8) (raise 11 v9)) (mul (raise 18 v10) (raise 42 v11)))) (by decide) rfl
      · rcases c4 with v12|v12|v12|v12|v12|v12
        · exact finish 8 ⟨0,0,0,0,0,0,0,138⟩ hu
            (mul (mul (raise 10 v3) (mul (raise 27 v4) (raise 4 v7))) (mul (mul (raise 12 v8) (raise 11 v9)) (mul (raise 18 v10) (raise 42 v12)))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,20⟩ hu
            (mul (mul (raise 6 v0) (mul (raise 5 v3) v4)) (mul (mul (raise 2 v7) (raise 5 v10)) (mul v11 (raise 3 v12)))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,0,0,114⟩ hu
            (mul (mul (raise 39 v0) (mul (raise 25 v3) (raise 2 v6))) (mul (mul (raise 3 v7) (raise 5 v8)) (mul (raise 18 v10) (raise 5 v12)))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,0,0,0,31⟩ hu
            (mul (mul v0 (mul (raise 3 v3) (raise 9 v4))) (mul (mul v7 (raise 3 v8)) (mul (raise 5 v11) (raise 10 v12)))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,17⟩ hu
            (mul (mul (raise 6 v0) (mul (raise 5 v3) v4)) (mul (mul (raise 2 v7) (raise 2 v10)) (mul (raise 4 v11) (raise 3 v12)))) (by decide) rfl
        · exact finish 4 ⟨0,3,0,0,0,0,0,85⟩ hu
            (mul (mul (raise 33 v0) (mul (raise 23 v3) (raise 6 v6))) (mul (raise 5 v7) (mul (raise 3 v8) (raise 14 v12)))) (by decide) rfl
    · rcases c2 with v11|v11
      · rcases c7 with v12|v12
        · exact finish 2 ⟨0,0,0,0,0,0,0,56⟩ hu
            (mul (mul (raise 2 v3) (mul (raise 6 v4) (raise 3 v8))) (mul (mul (raise 4 v9) (raise 2 v10)) (mul (raise 12 v11) v12))) (by decide) rfl
        · exact finish 5 ⟨0,0,0,0,0,0,0,114⟩ hu
            (mul (mul (raise 7 v3) (mul (raise 4 v5) (raise 6 v8))) (mul (mul (raise 11 v9) (raise 7 v10)) (mul (raise 28 v11) (raise 8 v12)))) (by decide) rfl
      · exact finish 1 ⟨0,0,0,0,0,0,0,24⟩ hu
          (mul (mul (raise 6 v0) (mul (raise 5 v3) (raise 2 v7))) (mul v9 (mul (raise 3 v10) (raise 6 v11)))) (by decide) rfl
    · rcases c4 with v11|v11|v11|v11|v11|v11
      · exact finish 4 ⟨0,0,0,0,0,0,0,69⟩ hu
          (mul (mul (raise 5 v3) (mul (raise 9 v4) (raise 2 v7))) (mul (mul (raise 6 v8) (raise 10 v9)) (mul (raise 9 v10) (raise 21 v11)))) (by decide) rfl
      · rcases c5 with v12|v12|v12|v12|v12|v12
        · exact finish 2 ⟨0,2,0,0,0,0,0,34⟩ hu
            (mul (mul (raise 2 v0) (mul (raise 5 v3) (raise 4 v7))) (mul (raise 14 v10) (mul (raise 6 v11) (raise 5 v12)))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,0,0,0,51⟩ hu
            (mul (mul (raise 12 v0) (mul (raise 10 v3) (raise 4 v7))) (mul (raise 2 v9) (mul (raise 12 v10) (raise 3 v12)))) (by decide) rfl
        · exact finish 2 ⟨0,2,0,0,0,0,0,29⟩ hu
            (mul (mul (raise 12 v0) (mul (raise 10 v3) (raise 4 v7))) (mul (raise 4 v10) (mul (raise 6 v11) (raise 5 v12)))) (by decide) rfl
        · exact finish 1 ⟨0,1,0,0,0,0,0,12⟩ hu
            (mul (mul v0 (raise 2 v7)) (mul (raise 7 v10) (mul (raise 3 v11) (raise 5 v12)))) (by decide) rfl
        · rcases c9 with v13|v13|v13
          · exact finish 22 ⟨0,0,0,0,0,0,0,441⟩ hu
              (mul (mul (raise 47 v3) (mul (raise 29 v7) (raise 15 v8))) (mul (mul (raise 46 v9) (raise 108 v10)) (mul (raise 18 v12) (raise 39 v13)))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,3,0,0,33⟩ hu
              (mul (mul (raise 12 v0) (mul (raise 10 v3) (raise 4 v7))) (mul (raise 2 v9) (mul (raise 3 v12) (raise 3 v13)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,24⟩ hu
              (mul (mul (raise 9 v0) (mul (raise 6 v3) v7)) (mul (mul (raise 2 v9) (raise 5 v10)) (mul (raise 2 v12) v13))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,12⟩ hu
            (mul (mul (raise 9 v0) (mul (raise 5 v3) (raise 2 v7))) (mul v9 (mul (raise 3 v11) (raise 3 v12)))) (by decide) rfl
      · rcases c6 with v12|v12|v12|v12|v12|v12
        · exact finish 8 ⟨0,0,0,0,0,0,0,147⟩ hu
            (mul (mul (raise 60 v0) (mul (raise 41 v3) (raise 4 v6))) (mul (mul (raise 6 v7) (raise 10 v8)) (mul (raise 28 v11) (raise 9 v12)))) (by decide) rfl
        · exact finish 2 ⟨0,5,0,0,2,0,0,33⟩ hu
            (mul (mul (raise 12 v0) (raise 10 v3)) (mul (raise 4 v7) (mul (raise 7 v11) (raise 2 v12)))) (by decide) rfl
        · rcases c8 with v13|v13|v13
          · exact finish 7 ⟨0,0,0,0,0,0,0,152⟩ hu
              (mul (mul (raise 75 v0) (mul (raise 46 v3) (raise 3 v7))) (mul (mul (raise 10 v8) (raise 11 v11)) (mul (raise 9 v12) v13))) (by decide) rfl
          · exact finish 21 ⟨0,0,0,0,0,0,0,455⟩ hu
              (mul (mul (raise 225 v0) (mul (raise 138 v3) (raise 8 v6))) (mul (mul (raise 9 v7) (raise 33 v11)) (mul (raise 27 v12) (raise 11 v13)))) (by decide) rfl
          · rcases c10 with v14|v14|v14
            · exact finish 64 ⟨0,19,0,0,0,0,0,1161⟩ hu
                (mul (mul (raise 512 v0) (mul (raise 256 v3) (raise 125 v11))) (mul (raise 66 v12) (mul (raise 24 v13) (raise 64 v14)))) (by decide) rfl
            · exact finish 8 ⟨0,13,0,0,0,8,0,135⟩ hu
                (mul (mul (raise 32 v0) (raise 8 v3)) (mul (raise 19 v11) (mul (raise 6 v12) (raise 16 v14)))) (by decide) rfl
            · exact finish 64 ⟨0,59,0,0,0,0,0,1153⟩ hu
                (mul (mul (raise 320 v0) (mul (raise 256 v3) (raise 149 v11))) (mul (raise 50 v12) (mul (raise 24 v13) (raise 64 v14)))) (by decide) rfl
        · exact finish 2 ⟨0,6,0,0,0,0,0,14⟩ hu
            (mul (mul (raise 11 v0) (mul (raise 3 v3) v7)) (mul (raise 3 v8) (mul (raise 7 v11) (raise 10 v12)))) (by decide) rfl
        · exact finish 2 ⟨0,3,0,0,8,0,0,33⟩ hu
            (mul (mul (raise 14 v0) (raise 10 v3)) (mul (raise 4 v7) (mul (raise 7 v11) (raise 2 v12)))) (by decide) rfl
        · rcases c8 with v13|v13|v13
          · exact finish 7 ⟨0,0,0,0,0,0,0,147⟩ hu
              (mul (mul (raise 90 v0) (mul (raise 47 v3) (raise 2 v7))) (mul (mul (raise 9 v8) (raise 13 v9)) (mul (raise 12 v12) (raise 3 v13)))) (by decide) rfl
          · exact finish 7 ⟨0,0,0,0,0,0,0,160⟩ hu
              (mul (mul (raise 90 v0) (mul (raise 47 v3) v6)) (mul (mul (raise 2 v7) (raise 13 v9)) (mul (raise 12 v12) (raise 4 v13)))) (by decide) rfl
          · exact finish 8 ⟨0,0,0,0,3,0,0,159⟩ hu
              (mul (mul (raise 66 v0) (mul (raise 40 v3) (raise 16 v7))) (mul (raise 2 v9) (mul (raise 18 v12) (raise 3 v13)))) (by decide) rfl
      · exact finish 2 ⟨0,0,0,0,0,0,0,36⟩ hu
          (mul (mul v0 (mul (raise 3 v3) (raise 9 v4))) (mul (mul v7 (raise 3 v8)) (mul (raise 5 v10) (raise 10 v11)))) (by decide) rfl
      · exact finish 1 ⟨0,0,0,0,0,0,0,21⟩ hu
          (mul (mul (raise 6 v0) (mul (raise 5 v3) (raise 2 v7))) (mul v9 (mul (raise 6 v10) (raise 3 v11)))) (by decide) rfl
      · exact finish 3 ⟨0,0,0,0,0,0,0,64⟩ hu
          (mul (mul (raise 24 v0) (mul (raise 17 v3) v4)) (mul (mul (raise 5 v6) (raise 4 v7)) (mul (raise 2 v8) (raise 10 v11)))) (by decide) rfl
    · rcases c2 with v11|v11
      · rcases c7 with v12|v12
        · exact finish 8 ⟨0,20,0,0,0,0,0,244⟩ hu
            (mul (mul (raise 8 v3) (mul (raise 7 v8) (raise 20 v9))) (mul (raise 28 v10) (mul (raise 48 v11) (raise 9 v12)))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,0,0,94⟩ hu
            (mul (mul (raise 7 v3) (mul (raise 6 v5) (raise 2 v8))) (mul (mul (raise 13 v9) (raise 14 v10)) (mul (raise 21 v11) (raise 5 v12)))) (by decide) rfl
      · rcases c5 with v12|v12|v12|v12|v12|v12
        · exact finish 2 ⟨0,0,0,0,0,0,0,38⟩ hu
            (mul (mul (raise 2 v0) (mul (raise 5 v3) (raise 2 v4))) (mul (mul (raise 4 v7) (raise 6 v10)) (mul (raise 12 v11) (raise 5 v12)))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,0,0,0,39⟩ hu
            (mul (mul (raise 12 v0) (mul (raise 10 v3) (raise 4 v7))) (mul (raise 2 v9) (mul (raise 12 v11) (raise 3 v12)))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,0,0,0,43⟩ hu
            (mul (mul (raise 12 v0) (mul (raise 10 v3) (raise 2 v4))) (mul (mul (raise 4 v7) (raise 6 v10)) (mul (raise 2 v11) (raise 5 v12)))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,14⟩ hu
            (mul (mul v0 (mul v4 (raise 2 v7))) (mul (raise 3 v10) (mul (raise 6 v11) (raise 5 v12)))) (by decide) rfl
        · rcases c9 with v13|v13|v13
          · exact finish 22 ⟨0,0,0,0,0,0,0,333⟩ hu
              (mul (mul (raise 47 v3) (mul (raise 29 v7) (raise 15 v8))) (mul (mul (raise 46 v9) (raise 108 v11)) (mul (raise 18 v12) (raise 39 v13)))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,3,0,0,33⟩ hu
              (mul (mul (raise 12 v0) (mul (raise 10 v3) (raise 4 v7))) (mul (raise 2 v9) (mul (raise 3 v12) (raise 3 v13)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,19⟩ hu
              (mul (mul (raise 9 v0) (mul (raise 6 v3) v7)) (mul (mul (raise 2 v9) (raise 5 v11)) (mul (raise 2 v12) v13))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,21⟩ hu
            (mul (mul (raise 9 v0) (mul (raise 5 v3) (raise 2 v7))) (mul v9 (mul (raise 3 v10) (raise 3 v12)))) (by decide) rfl
  · rcases c2 with v10|v10
    · rcases c3 with v11|v11|v11|v11|v11|v11
      · exact finish 3 ⟨0,0,0,0,1,0,0,55⟩ hu
          (mul (mul (raise 10 v4) (mul (raise 5 v7) v8)) (mul (raise 7 v9) (mul (raise 16 v10) (raise 11 v11)))) (by decide) rfl
      · rcases c5 with v12|v12|v12|v12|v12|v12
        · rcases c7 with v13|v13
          · exact finish 8 ⟨0,0,0,0,0,0,0,168⟩ hu
              (mul (mul (raise 28 v4) (mul (raise 9 v8) (raise 4 v9))) (mul (mul (raise 40 v10) (raise 16 v11)) (mul (raise 16 v12) (raise 7 v13)))) (by decide) rfl
          · rcases c11 with v14|v14
            · exact finish 11 ⟨0,0,0,0,0,0,0,72⟩ hu
                (mul (mul (raise 19 v5) (mul (raise 3 v8) (raise 40 v10))) (mul (mul (raise 46 v11) (raise 37 v12)) (mul (raise 24 v13) (raise 5 v14)))) (by decide) rfl
            · exact finish 6 ⟨0,0,0,0,0,0,0,54⟩ hu
                (mul (mul (raise 5 v3) (mul (raise 4 v8) (raise 18 v10))) (mul (mul (raise 18 v11) (raise 19 v12)) (mul (raise 14 v13) (raise 8 v14)))) (by decide) rfl
        · rcases c7 with v13|v13
          · exact finish 2 ⟨4,6,0,0,0,0,0,49⟩ hu
              (mul (mul (raise 2 v4) v8) (mul (raise 14 v10) (mul (raise 5 v12) (raise 3 v13)))) (by decide) rfl
          · rcases c11 with v14|v14
            · exact finish 2 ⟨0,0,0,0,4,0,0,33⟩ hu
                (mul (mul (raise 8 v3) (mul (raise 4 v5) (raise 6 v10))) (mul (raise 5 v12) (mul (raise 2 v13) (raise 8 v14)))) (by decide) rfl
            · exact finish 6 ⟨0,0,0,0,12,0,2,83⟩ hu
                (mul (mul (raise 16 v3) (raise 26 v10)) (mul (raise 15 v12) (mul (raise 14 v13) (raise 10 v14)))) (by decide) rfl
        · exact finish 3 ⟨0,10,0,0,0,0,1,70⟩ hu
            (mul (mul (raise 3 v3) (raise 5 v4)) (mul (raise 5 v8) (mul (raise 18 v10) (raise 8 v12)))) (by decide) rfl
        · rcases c7 with v13|v13
          · exact finish 8 ⟨0,0,0,0,16,0,0,200⟩ hu
              (mul (mul (raise 20 v4) (mul (raise 7 v8) (raise 12 v9))) (mul (raise 56 v10) (mul (raise 16 v11) (raise 9 v13)))) (by decide) rfl
          · rcases c11 with v14|v14
            · exact finish 6 ⟨0,0,0,0,0,0,0,46⟩ hu
                (mul (mul (raise 7 v5) (mul (raise 5 v8) (raise 5 v10))) (mul (mul (raise 15 v11) (raise 37 v12)) (mul (raise 3 v13) (raise 33 v14)))) (by decide) rfl
            · exact finish 15 ⟨0,0,0,0,0,0,0,124⟩ hu
                (mul (mul (raise 3 v8) (mul (raise 28 v9) (raise 59 v10))) (mul (mul (raise 38 v11) (raise 46 v12)) (mul (raise 35 v13) (raise 27 v14)))) (by decide) rfl
        · rcases c6 with v13|v13|v13|v13|v13|v13
          · rcases c7 with v14|v14
            · exact finish 4 ⟨0,16,0,0,8,0,0,96⟩ hu
                (mul (mul (raise 4 v0) v8) (mul (raise 28 v10) (mul (raise 12 v12) (raise 7 v14)))) (by decide) rfl
            · rcases c11 with v15|v15
              · exact finish 8 ⟨0,0,0,0,0,0,0,109⟩ hu
                  (mul (mul (raise 25 v3) (mul (raise 16 v5) (raise 22 v10))) (mul (mul (raise 20 v12) (raise 9 v13)) (mul (raise 6 v14) (raise 38 v15)))) (by decide) rfl
              · exact finish 66 ⟨0,0,0,0,0,0,0,699⟩ hu
                  (mul (mul (raise 113 v3) (mul (raise 10 v7) (raise 266 v10))) (mul (mul (raise 160 v12) (raise 73 v13)) (mul (raise 154 v14) (raise 122 v15)))) (by decide) rfl
          · rcases c7 with v14|v14
            · exact finish 20 ⟨4,100,0,0,0,0,0,488⟩ hu
                (mul (mul (raise 5 v8) (raise 140 v10)) (mul (raise 36 v12) (mul (raise 16 v13) (raise 35 v14)))) (by decide) rfl
            · rcases c11 with v15|v15
              · exact finish 3 ⟨0,0,0,0,1,0,0,52⟩ hu
                  (mul (mul (raise 12 v3) (mul (raise 6 v5) (raise 9 v10))) (mul (raise 5 v13) (mul (raise 3 v14) (raise 12 v15)))) (by decide) rfl
              · exact finish 3 ⟨0,0,0,0,1,0,1,44⟩ hu
                  (mul (mul (raise 8 v3) (raise 13 v10)) (mul (raise 5 v13) (mul (raise 7 v14) (raise 5 v15)))) (by decide) rfl
          · exact finish 3 ⟨4,0,0,0,0,0,1,74⟩ hu
              (mul (mul v3 (raise 9 v4)) (mul (raise 5 v8) (mul (raise 20 v10) (raise 4 v13)))) (by decide) rfl
          · rcases c7 with v14|v14
            · exact finish 4 ⟨0,16,0,0,8,0,0,96⟩ hu
                (mul (mul (raise 4 v0) v8) (mul (raise 28 v10) (mul (raise 12 v12) (raise 7 v14)))) (by decide) rfl
            · rcases c11 with v15|v15
              · exact finish 7 ⟨0,0,0,0,0,0,0,23⟩ hu
                  (mul (mul (raise 9 v5) (mul (raise 5 v7) (raise 15 v10))) (mul (mul (raise 15 v12) (raise 29 v13)) (mul (raise 11 v14) (raise 16 v15)))) (by decide) rfl
              · exact finish 18 ⟨0,0,0,0,0,0,0,77⟩ hu
                  (mul (mul (raise 13 v7) (mul (raise 9 v9) (raise 52 v10))) (mul (mul (raise 34 v12) (raise 61 v13)) (mul (raise 42 v14) (raise 23 v15)))) (by decide) rfl
          · rcases c7 with v14|v14
            · exact finish 12 ⟨1,63,0,0,34,0,0,289⟩ hu
                (mul (mul (raise 3 v7) (raise 81 v10)) (mul (raise 26 v13) (raise 21 v14))) (by decide) rfl
            · rcases c11 with v15|v15
              · exact finish 5 ⟨0,0,0,0,0,0,0,98⟩ hu
                  (mul (mul (raise 23 v3) (mul (raise 10 v5) (raise 16 v9))) (mul (mul (raise 12 v10) (raise 3 v13)) (mul (raise 2 v14) (raise 29 v15)))) (by decide) rfl
              · exact finish 3 ⟨0,0,0,0,1,0,0,47⟩ hu
                  (mul (mul (raise 8 v3) (mul (raise 9 v9) (raise 13 v10))) (mul (raise 2 v13) (mul (raise 7 v14) (raise 6 v15)))) (by decide) rfl
          · exact finish 6 ⟨1,33,0,0,16,0,0,139⟩ hu
              (mul (mul (raise 3 v7) (raise 9 v8)) (mul (raise 39 v10) (raise 14 v13))) (by decide) rfl
        · exact finish 8 ⟨0,42,0,0,0,0,0,167⟩ hu
            (mul (mul (raise 5 v0) (mul (raise 7 v7) (raise 9 v8))) (mul (raise 6 v9) (mul (raise 49 v10) (raise 28 v12)))) (by decide) rfl
      · rcases c1 with v12|v12|v12|v12
        · exact finish 4 ⟨0,11,0,0,0,0,0,122⟩ hu
            (mul (mul (raise 5 v3) (mul (raise 8 v4) (raise 2 v7))) (mul (raise 6 v8) (mul (raise 21 v10) (raise 20 v12)))) (by decide) rfl
        · rcases c7 with v13|v13
          · exact finish 8 ⟨0,0,0,0,0,0,0,200⟩ hu
              (mul (mul (raise 28 v4) (mul (raise 9 v8) (raise 20 v9))) (mul (raise 40 v10) (mul (raise 16 v11) (raise 7 v13)))) (by decide) rfl
          · exact finish 3 ⟨0,0,0,0,0,0,0,42⟩ hu
              (mul (mul (raise 2 v5) (mul (raise 4 v7) (raise 6 v9))) (mul (mul (raise 5 v10) (raise 12 v11)) (mul (raise 5 v12) (raise 7 v13)))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,10,0,0,64⟩ hu
            (mul (mul (raise 2 v3) (mul v7 (raise 3 v8))) (mul (raise 10 v10) (mul v11 (raise 14 v12)))) (by decide) rfl
        · rcases c7 with v13|v13
          · exact finish 8 ⟨0,0,0,0,0,0,0,200⟩ hu
              (mul (mul (raise 28 v4) (mul (raise 9 v8) (raise 20 v9))) (mul (raise 40 v10) (mul (raise 16 v11) (raise 7 v13)))) (by decide) rfl
          · rcases c11 with v14|v14
            · exact finish 18 ⟨0,0,0,0,0,0,0,232⟩ hu
                (mul (mul (raise 2 v5) (mul (raise 29 v7) (raise 5 v8))) (mul (mul (raise 46 v9) (raise 97 v11)) (mul (raise 32 v13) (raise 30 v14)))) (by decide) rfl
            · exact finish 9 ⟨0,0,0,0,0,0,0,120⟩ hu
                (mul (mul (raise 7 v7) (mul (raise 4 v8) (raise 26 v9))) (mul (mul (raise 17 v10) (raise 39 v11)) (mul (raise 21 v13) (raise 7 v14)))) (by decide) rfl
      · exact finish 8 ⟨0,0,0,0,11,0,0,175⟩ hu
          (mul (mul (raise 10 v3) (mul (raise 27 v4) (raise 4 v7))) (mul (raise 12 v8) (mul (raise 42 v10) (raise 29 v11)))) (by decide) rfl
      · rcases c7 with v12|v12
        · exact finish 1 ⟨0,0,0,0,0,0,0,26⟩ hu
            (mul (mul v3 (mul (raise 3 v4) v8)) (mul (mul (raise 2 v9) (raise 6 v10)) (mul v11 v12))) (by decide) rfl
        · rcases c11 with v13|v13
          · exact finish 1 ⟨0,0,0,0,2,0,0,14⟩ hu
              (mul (mul (raise 4 v3) (mul (raise 2 v5) (raise 3 v10))) (mul (raise 5 v11) (mul v12 (raise 4 v13)))) (by decide) rfl
          · exact finish 9 ⟨0,0,0,0,18,0,0,104⟩ hu
              (mul (mul (raise 26 v3) (mul (raise 2 v7) (raise 35 v10))) (mul (raise 43 v11) (mul (raise 21 v12) (raise 16 v13)))) (by decide) rfl
      · rcases c7 with v12|v12
        · rcases c1 with v13|v13|v13|v13
          · exact finish 4 ⟨0,0,0,0,0,0,0,96⟩ hu
              (mul (mul (raise 4 v3) (mul (raise 20 v4) (raise 7 v8))) (mul (mul (raise 8 v10) (raise 16 v11)) (mul v12 (raise 4 v13)))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,0,0,0,48⟩ hu
              (mul (mul (raise 2 v3) (mul (raise 10 v4) (raise 3 v8))) (mul (mul (raise 4 v10) (raise 8 v11)) (mul v12 (raise 2 v13)))) (by decide) rfl
          · exact finish 4 ⟨0,0,0,0,0,0,0,92⟩ hu
              (mul (mul (raise 4 v3) (mul (raise 20 v4) (raise 7 v8))) (mul (mul (raise 4 v10) (raise 20 v11)) (mul v12 (raise 4 v13)))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,0,0,0,46⟩ hu
              (mul (mul (raise 2 v3) (mul (raise 10 v4) (raise 3 v8))) (mul (mul (raise 2 v10) (raise 10 v11)) (mul v12 (raise 2 v13)))) (by decide) rfl
        · exact finish 12 ⟨0,0,0,0,1,0,0,191⟩ hu
            (mul (mul (raise 15 v3) (mul (raise 6 v7) (raise 18 v8))) (mul (raise 4 v10) (mul (raise 59 v11) (raise 28 v12)))) (by decide) rfl
    · rcases c4 with v11|v11|v11|v11|v11|v11
      · exact finish 3 ⟨0,0,0,0,13,0,0,45⟩ hu
          (mul (mul (raise 4 v3) (mul (raise 2 v7) (raise 4 v8))) (mul v9 (mul (raise 21 v10) (raise 15 v11)))) (by decide) rfl
      · rcases c5 with v12|v12|v12|v12|v12|v12
        · exact finish 2 ⟨0,2,0,0,0,0,0,20⟩ hu
            (mul (mul (raise 2 v0) (mul (raise 5 v3) (raise 4 v7))) (mul (raise 14 v10) (mul (raise 6 v11) (raise 5 v12)))) (by decide) rfl
        · rcases c9 with v13|v13|v13
          · exact finish 12 ⟨0,0,0,0,26,0,0,178⟩ hu
              (mul (mul (raise 31 v3) (mul (raise 23 v7) v8)) (mul (raise 84 v10) (mul (raise 17 v12) (raise 15 v13)))) (by decide) rfl
          · exact finish 4 ⟨0,3,0,0,8,0,0,64⟩ hu
              (mul (mul (raise 17 v0) (raise 20 v3)) (mul (raise 8 v7) (mul (raise 6 v12) (raise 7 v13)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,2,0,0,19⟩ hu
              (mul (mul (raise 7 v0) (mul (raise 6 v3) v7)) (mul (raise 7 v10) (mul (raise 2 v12) v13))) (by decide) rfl
        · exact finish 2 ⟨0,2,0,0,0,0,0,25⟩ hu
            (mul (mul (raise 12 v0) (mul (raise 10 v3) (raise 4 v7))) (mul (raise 4 v10) (mul (raise 6 v11) (raise 5 v12)))) (by decide) rfl
        · exact finish 1 ⟨0,1,0,0,0,0,0,5⟩ hu
            (mul (mul v0 (raise 2 v7)) (mul (raise 7 v10) (mul (raise 3 v11) (raise 5 v12)))) (by decide) rfl
        · rcases c6 with v13|v13|v13|v13|v13|v13
          · rcases c9 with v14|v14|v14
            · exact finish 8 ⟨0,0,0,0,8,0,0,101⟩ hu
                (mul (mul (raise 15 v3) (mul (raise 16 v7) (raise 56 v10))) (mul (raise 12 v12) (mul (raise 5 v13) (raise 10 v14)))) (by decide) rfl
            · exact finish 4 ⟨0,1,0,0,0,0,0,31⟩ hu
                (mul (mul (raise 7 v0) (mul (raise 15 v3) (raise 8 v7))) (mul (raise 12 v11) (mul (raise 5 v13) (raise 7 v14)))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,0,0,0,16⟩ hu
                (mul (mul (raise 7 v0) (mul (raise 5 v3) v7)) (mul (mul (raise 7 v10) (raise 2 v12)) (mul v13 v14))) (by decide) rfl
          · rcases c9 with v14|v14|v14
            · exact finish 6 ⟨0,0,0,0,5,0,3,83⟩ hu
                (mul (mul (raise 15 v3) (raise 9 v7)) (mul (raise 42 v10) (mul (raise 7 v13) (raise 9 v14)))) (by decide) rfl
            · exact finish 4 ⟨0,3,0,0,4,0,0,66⟩ hu
                (mul (mul (raise 17 v0) (raise 20 v3)) (mul (raise 8 v7) (mul (raise 4 v13) (raise 7 v14)))) (by decide) rfl
            · exact finish 3 ⟨0,0,0,0,2,0,0,59⟩ hu
                (mul (mul (raise 21 v0) (mul (raise 18 v3) (raise 3 v7))) (mul (raise 21 v10) (mul (raise 4 v13) (raise 3 v14)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,17⟩ hu
              (mul (mul (raise 7 v0) (mul (raise 5 v3) (raise 2 v7))) (mul (mul (raise 4 v10) v11) (mul v12 v13))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,0⟩ hu
              (mul (mul v0 (mul v4 (raise 2 v7))) (mul (raise 6 v10) (mul (raise 3 v11) (raise 5 v13)))) (by decide) rfl
          · rcases c9 with v14|v14|v14
            · exact finish 4 ⟨0,0,0,0,1,0,0,63⟩ hu
                (mul (mul (raise 10 v3) (mul (raise 8 v7) (raise 9 v9))) (mul (raise 28 v10) (mul v13 (raise 5 v14)))) (by decide) rfl
            · exact finish 4 ⟨0,0,0,0,11,0,0,67⟩ hu
                (mul (mul (raise 20 v0) (mul (raise 20 v3) (raise 8 v7))) (mul (raise 3 v9) (mul (raise 3 v13) (raise 7 v14)))) (by decide) rfl
            · exact finish 2 ⟨0,0,0,0,0,0,0,41⟩ hu
                (mul (mul (raise 16 v0) (mul (raise 13 v3) v7)) (mul (mul (raise 6 v9) (raise 14 v10)) (mul v13 (raise 3 v14)))) (by decide) rfl
          · exact finish 3 ⟨0,2,0,0,8,0,0,38⟩ hu
              (mul (mul (raise 25 v0) (raise 15 v3)) (mul (raise 6 v7) (mul (raise 9 v11) (raise 7 v13)))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,14⟩ hu
            (mul (mul (raise 9 v0) (mul (raise 5 v3) (raise 2 v7))) (mul (mul v9 v10) (mul (raise 2 v11) (raise 3 v12)))) (by decide) rfl
      · exact finish 2 ⟨0,1,0,0,0,0,0,37⟩ hu
          (mul (mul (raise 12 v0) (mul (raise 10 v3) (raise 2 v6))) (mul (raise 4 v7) (mul (raise 4 v9) (raise 7 v11)))) (by decide) rfl
      · exact finish 2 ⟨0,0,0,0,0,0,0,31⟩ hu
          (mul (mul v0 (mul (raise 3 v3) (raise 9 v4))) (mul (mul v7 (raise 3 v8)) (mul (raise 5 v10) (raise 10 v11)))) (by decide) rfl
      · rcases c9 with v12|v12|v12
        · exact finish 12 ⟨0,0,0,0,0,0,0,179⟩ hu
            (mul (mul (raise 31 v3) (mul (raise 23 v7) v8)) (mul (mul (raise 26 v9) (raise 84 v10)) (mul (raise 8 v11) (raise 15 v12)))) (by decide) rfl
        · exact finish 8 ⟨0,0,0,0,0,0,0,133⟩ hu
            (mul (mul (raise 34 v0) (mul (raise 40 v3) (raise 3 v6))) (mul (mul (raise 16 v7) (raise 16 v9)) (mul (raise 5 v11) (raise 14 v12)))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,17⟩ hu
            (mul (mul (raise 7 v0) (mul (raise 6 v3) v7)) (mul (mul (raise 2 v9) (raise 7 v10)) (mul (raise 2 v11) v12))) (by decide) rfl
      · exact finish 4 ⟨0,3,0,0,0,0,0,85⟩ hu
          (mul (mul (raise 33 v0) (mul (raise 23 v3) (raise 6 v6))) (mul (raise 5 v7) (mul (raise 3 v8) (raise 14 v11)))) (by decide) rfl


lemma pair_cost {a b X R D H E : ℕ}
    (ha : 11 ≤ a) (hab : a < b) (hd : 6 ≤ D)
    (hx : 0 < X) (hr : 0 < R) (hh : 0 < H) (he : 2 ≤ E)
    (hx2 : X ≤ 2*a^2) (hr2 : R ≤ 2*b^2)
    (haE : a ≤ E) (hV : H ≤ D*b^2)
    (hy : a*H*X ≤ 4*(D*b^2)*E) (hh3 : H^3 ≤ D*b^2*E)
    (h0 : R ≤ 2*D^2 ∨ H ≤ 2*D^2)
    (h1 : R ≤ D ∨ H ≤ D ∨ R ≤ b ∨ H ≤ b)
    (h2 : X ≤ 2*b ∨ R ≤ 2*b)
    (h3 : R ≤ 4*a ∨ H ≤ 4*a ∨ X ≤ 4*a ∨ R ≤ 4*D ∨ H ≤ 4*D ∨ X ≤ 4*D)
    (h4 : X ≤ 8*b ∨ H ≤ 8*b ∨ R^2 ≤ 8*b ∨ X ≤ 8*D ∨ H ≤ 8*D ∨ R^2 ≤ 8*D)
    (h5 : X ≤ 8*D^2 ∨ H^2 ≤ 8*D^2 ∨ R^2 ≤ 8*D^2 ∨
      X ≤ 8*D*a ∨ H^2 ≤ 8*D*a ∨ R^2 ≤ 8*D*a)
    (h6 : X ≤ 16*D^4 ∨ H^3 ≤ 16*D^4 ∨ R^3 ≤ 16*D^4 ∨
      X ≤ 16*D*a ∨ H^3 ≤ 16*D*a ∨ R^3 ≤ 16*D*a)
    (h8 : R^4 ≤ D*b^2*H*E ∨ R^3 ≤ 32*b^5)
    (h9 : H^2 ≤ 128*E ∨ H^8 ≤ 4*(D*b^2)^2*E^3 ∨ H^8 ≤ 32*(D*b^2)^5)
    (h10 : a*X^2 ≤ 64*b^4 ∨ a*R^4 ≤ 64*b^4 ∨ a^2 ≤ E)
    (h11 : X^3*H^2 ≤ 64*(D*b^2)*E^2*a^2 ∨ X^3*H^3 ≤ 64*(D*b^2)^2*E*a^2 ∨
      X^3*H^2*a ≤ 64*(D*b^2)^2*E^2)
    (h12 : a*R ≤ 2*b^2 ∨ a^2 ≤ E) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^2*E^2*(D*b^2)^7 := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hd0 : 0 < D := by omega
  have he0 : 0 < E := by omega
  have hu : ∀ r, 0 < val ⟨a,b,X,R,D,H,E,2⟩ r := by
    intro r
    simp only [val]
    positivity
  have h := product_bound hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul,
    show (2:ℕ)^2 = 4 by decide, show (2:ℕ)^3 = 8 by decide,
    show (2:ℕ)^4 = 16 by decide, show (2:ℕ)^5 = 32 by decide,
    show (2:ℕ)^6 = 64 by decide, show (2:ℕ)^7 = 128 by decide, mul_pow, ← pow_mul, Nat.reduceMul, mul_comm, mul_left_comm, mul_assoc] at h hy hh3 h0 h1 h2 h3 h4 h5 h6 h8 h9 h10 h11 h12 hx2 hr2 hV
  have hc := h hab.le hx2 hr2 haE hV hy hh3 h0 h1 h2 h3 h4 h5 h6 h8 h9 h10 h11 h12
  rw [show 2^40*a^2*b^2*E^2*(D*b^2)^7 = 2^40*a^2*b^16*E^2*D^7 by ring,
    show H^5*X^7*R^7 = X^7*R^7*H^5 by ring]
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

end PairBudget

lemma high_common {a b q α β γ D : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (hd : 6 ≤ D) (ha : 0 < a) (hab : a < b) (hA : q^α ∣ row a)
    (hB : q^β ∣ row b) (hH : q^γ ∣ D*a*b-1) :
    min (q^γ) (min (q^α) (q^β)) ≤ 2*D^2 := by
  let n := min γ (min α β)
  have hA' := (pow_dvd_pow q (show n ≤ α by unfold n;omega)).trans hA
  have hB' := (pow_dvd_pow q (show n ≤ β by unfold n;omega)).trans hB
  have hH' : q^n ∣ D*a^1*b^1-1 := by
    rw [pow_one,pow_one]
    exact (pow_dvd_pow q (show n ≤ γ by unfold n;omega)).trans hH
  have hle : min (q^γ) (min (q^α) (q^β)) ≤ q^n := by
    rcases (show n=γ ∨ n=α ∨ n=β by unfold n;omega) with h|h|h <;> rw [h] <;> omega
  apply hle.trans
  rcases inverse_row_split pq hq (by omega) ha (ha.trans hab) hA' hB' hH' with h|h
  · exact (Nat.le_of_dvd (show 0 < D-1 by omega) h).trans
      ((Nat.sub_le _ _).trans (by nlinarith))
  exact (Nat.le_of_dvd (show 0 < row D by unfold row;omega) h).trans (by unfold row;nlinarith)

lemma small_common {b q β γ D : ℕ}
    (hd : 6 ≤ D) (hb : 0 < b) (hB : q^β ∣ row b) (hH : q^γ ∣ D*b-1) :
    q^(min γ β) ∣ row D := by
  have hB' := (pow_dvd_pow q (min_le_right γ β)).trans hB
  have hH' := (pow_dvd_pow q (min_le_left γ β)).trans hH
  have hDb : 1 ≤ D*b := Nat.mul_pos (by omega) hb
  have hi : D^2*row b=(D*b-1)*(D*b+D+1)+row D := by
    unfold row
    linarith only [congrArg (fun x => x*(D*b+D+1)) (Nat.sub_add_cancel hDb)]
  have h := dvd_mul_of_dvd_right hB' (D^2)
  rw [hi] at h
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hH' _)).mp h

private lemma pl_int_le {n B : ℕ} {t : ℤ} (hd : (n : ℤ) ∣ t)
    (hne : t ≠ 0) (hlo : -(B:ℤ) ≤ t) (hhi : t ≤ B) : n ≤ B := by
  rcases lt_or_gt_of_ne hne with h|h
  · have := Int.le_of_dvd (show 0 < -t by omega) (dvd_neg.mpr hd)
    omega
  · have := Int.le_of_dvd h hd
    omega

private lemma pl_choose {a b q n : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (hab : a < b) (ha : q^n ∣ row a) (hb : q^n ∣ row b) :
    ∃ u : ℤ, (u = a ∨ u = -(a : ℤ)-1) ∧ (q : ℤ)^n ∣ (b : ℤ)-u := by
  have hrow : row b = row a+(b-a)*(a+b+1) := by
    unfold row
    linarith only [congrArg (fun t => t*(a+b+1)) (Nat.sub_add_cancel hab.le)]
  rw [hrow] at hb
  have hd := (Nat.dvd_add_right ha).mp hb
  by_cases he : q ∣ b-a
  · by_cases hn : n = 0
    · exact ⟨a,.inl rfl,by rw [hn,pow_zero];exact one_dvd _⟩
    have hnot : ¬ q ∣ a+b+1 := by
      intro h
      have h0 : q ∣ 2*a+1 := by
        rw [show 2*a+1 = a+b+1-(b-a) by omega]
        exact Nat.dvd_sub h he
      have h1 := (dvd_pow_self q hn).trans ha
      have heq : 4*row a = (2*a+1)^2+3 := by unfold row; ring
      have h2 := dvd_mul_of_dvd_right h1 4
      rw [heq] at h2
      have := Nat.le_of_dvd (by decide : 0 < 3)
        ((Nat.dvd_add_right (h0.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))).mp h2)
      omega
    have hv := ((pq.coprime_iff_not_dvd.mpr hnot).pow_left n).dvd_of_dvd_mul_right hd
    refine ⟨a,.inl rfl,?_⟩
    have ht := Int.ofNat_dvd.mpr hv
    rw [Int.ofNat_sub hab.le] at ht
    simpa using ht
  have hv := ((pq.coprime_iff_not_dvd.mpr he).pow_left n).dvd_of_dvd_mul_left hd
  refine ⟨-(a : ℤ)-1,.inr rfl,?_⟩
  rw [show (b : ℤ)-(-(a : ℤ)-1) = a+b+1 by ring]
  exact_mod_cast hv

private lemma pl_disj {X H R B D : ℕ}
    (h : min X (min H R) ≤ max B D) :
    X ≤ B ∨ H ≤ B ∨ R ≤ B ∨ X ≤ D ∨ H ≤ D ∨ R ≤ D := by
  omega

private lemma pl_le {q i B : ℕ} {t : ℤ}
    (hd : (q : ℤ)^i ∣ t) (hne : t ≠ 0)
    (hlo : -(B:ℤ) ≤ t) (hhi : t ≤ B) : q^i ≤ B := by
  exact pl_int_le (by simpa using hd) hne hlo hhi

lemma pair_lift4 {a b q α β γ D : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (hd : 6 ≤ D) (hed : Even D) (ha : 11 ≤ a) (hab : a < b) (hoa : Odd a)
    (hA : q^α ∣ row a) (hB : q^β ∣ row b) (hH : q^γ ∣ D*b^2-1) :
    q^α ≤ 8*b ∨ q^γ ≤ 8*b ∨ (q^β)^2 ≤ 8*b ∨
    q^α ≤ 8*D ∨ q^γ ≤ 8*D ∨ (q^β)^2 ≤ 8*D := by
  let n := min α β
  let m := min α (min γ (β*2))
  obtain ⟨u,hu,hbu⟩ := pl_choose pq hq hab
    ((pow_dvd_pow q (show n ≤ α by unfold n;omega)).trans hA)
    ((pow_dvd_pow q (show n ≤ β by unfold n;omega)).trans hB)
  have hU : u^2+u+1 = (a : ℤ)^2+a+1 := by rcases hu with rfl|rfl <;> ring
  have hA' : (q : ℤ)^m ∣ u^2+u+1 := by
    have hv := (pow_dvd_pow q (show m ≤ α by unfold m;omega)).trans hA
    rw [hU]
    unfold row at hv
    exact_mod_cast hv
  have hH' : (q : ℤ)^m ∣ (D : ℤ)*b^2-1 := by
    have hv := Int.ofNat_dvd.mpr ((pow_dvd_pow q (show m ≤ γ by unfold m;omega)).trans hH)
    have : 1 ≤ D*b^2 := by
      have hb : 0 < b := by omega
      have hd0 : 0 < D := by omega
      exact Nat.succ_le_of_lt (by positivity)
    rw [Int.ofNat_sub this] at hv
    simpa using hv
  have hs : (q : ℤ)^m ∣ ((b : ℤ)-u)^2 := by
    have ht := pow_dvd_pow_of_dvd hbu 2
    rw [← pow_mul] at ht
    exact (pow_dvd_pow _ (by unfold m n;omega : m ≤ n*2)).trans ht
  let F : ℤ := D+2*(b : ℤ)-3*u
  have hf : (q : ℤ)^m ∣ F := by
    have h1 : (q : ℤ)^m ∣ (b : ℤ)^2*F := by
      rw [show (b : ℤ)^2*F = ((D : ℤ)*b^2-1) - (u^2+u+1)*(u-1) +
          ((b : ℤ)-u)^2*(2*b+u) by unfold F;ring]
      exact dvd_add (dvd_sub hH' (dvd_mul_of_dvd_left hA' _)) (dvd_mul_of_dvd_left hs _)
    rw [show F = (D : ℤ)*((b : ℤ)^2*F) - ((D : ℤ)*b^2-1)*F by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_left hH' _)
  have hn : F ≠ 0 := by
    unfold F
    obtain ⟨v,hv⟩ := hed
    obtain ⟨w,hw⟩ := hoa
    rcases hu with h|h <;> omega
  have ht : q^m ≤ max (8*b) (8*D) := by
    apply pl_le hf hn <;> unfold F <;> rcases hu with h|h <;> omega
  apply pl_disj
  rw [← pow_mul]
  rcases (show m=α ∨ m=γ ∨ m=β*2 by unfold m;omega) with h|h|h <;> rw [h] at ht <;> omega

private lemma pl_inputs {a q α β γ D : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (hA : q^α ∣ row a) (hD : q^(min γ β) ∣ row D) :
    ∃ r : ℤ, -(a : ℤ)-1 ≤ r+D ∧ r+D ≤ a ∧ (q : ℤ)^(min α (min γ β)) ∣ r ∧
      (q : ℤ)^α ∣ ((D : ℤ)^2+D+1)+(2*(D : ℤ)+1)*r+r^2 := by
  let n := min α (min γ β)
  have hA' := (pow_dvd_pow q (min_le_left α (min γ β))).trans hA
  have hD' := (pow_dvd_pow q (min_le_right α (min γ β))).trans hD
  obtain ⟨u,hu,hDu⟩ : ∃ u : ℤ, (u = a ∨ u = -(a : ℤ)-1) ∧ (q : ℤ)^n ∣ (D : ℤ)-u := by
    rcases lt_trichotomy a D with h|h|h
    · exact pl_choose pq hq h hA' hD'
    · exact ⟨a,.inl rfl,by rw [h,sub_self]; exact dvd_zero _⟩
    obtain ⟨u,hu,hau⟩ := pl_choose pq hq h hD' hA'
    rcases hu with h|h
    · rw [h] at hau
      exact ⟨a,.inl rfl,by rw [← neg_sub];exact dvd_neg.mpr hau⟩
    · rw [h] at hau
      exact ⟨-(a : ℤ)-1,.inr rfl,by rw [show (D : ℤ)-(-a-1) = (a : ℤ)-(-D-1) by ring];exact hau⟩
  refine ⟨u-D,?_,?_,?_,?_⟩
  · rcases hu with h|h <;> omega
  · rcases hu with h|h <;> omega
  · rw [← neg_sub];exact dvd_neg.mpr hDu
  · have heq : ((D : ℤ)^2+D+1)+(2*(D : ℤ)+1)*(u-D)+(u-D)^2 = (a : ℤ)^2+a+1 := by
      rcases hu with rfl|rfl <;> ring
    rw [heq]
    unfold row at hA
    exact_mod_cast hA

private lemma pl_f_bound {a D : ℕ} (hd : 6 ≤ D) (ha : 11 ≤ a) {r : ℤ}
    (h1 : -(a : ℤ)-1 ≤ r+D) (h2 : r+D ≤ a) :
    let F := ((D : ℤ)^2+D+1)+(2*(D : ℤ)+1)*r;
    -((D : ℤ)^2+3*D*a) ≤ F ∧ F ≤ (D : ℤ)^2+3*D*a := by
  have hd' : (6 : ℤ) ≤ D := by omega
  have ha' : (11 : ℤ) ≤ a := by omega
  dsimp only
  constructor
  · nlinarith only [hd',ha',mul_nonneg (show (0 : ℤ) ≤ 2*D+1 by omega)
      (show (0 : ℤ) ≤ (r+D)+(a : ℤ)+1 by omega),mul_nonneg
      (show (0 : ℤ) ≤ (D : ℤ)-6 by omega) (show (0 : ℤ) ≤ (a : ℤ)-11 by omega)]
  · nlinarith only [hd',ha',mul_nonneg (show (0 : ℤ) ≤ 2*D+1 by omega)
      (show (0 : ℤ) ≤ (a : ℤ)-(r+D) by omega),mul_nonneg
      (show (0 : ℤ) ≤ (D : ℤ)-6 by omega) (show (0 : ℤ) ≤ (a : ℤ)-11 by omega),
      sq_nonneg (D : ℤ)]

private lemma pl_out {q α β γ i B C : ℕ}
    (h : q^(min α (min (γ*i) (β*i))) ≤ max B C) :
    q^α ≤ B ∨ (q^γ)^i ≤ B ∨ (q^β)^i ≤ B ∨ q^α ≤ C ∨
      (q^γ)^i ≤ C ∨ (q^β)^i ≤ C := by
  apply pl_disj
  rw [← pow_mul,← pow_mul]
  let n := min α (min (γ*i) (β*i))
  change q^n ≤ _ at h
  rcases (show n=α ∨ n=γ*i ∨ n=β*i by unfold n;omega) with ht|ht|ht <;>
    rw [ht] at h <;> omega

lemma pair_lift5 {a q α β γ D : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (hd : 6 ≤ D) (ha : 11 ≤ a)
    (hA : q^α ∣ row a) (hD : q^(min γ β) ∣ row D) :
    q^α ≤ 8*D^2 ∨ (q^γ)^2 ≤ 8*D^2 ∨ (q^β)^2 ≤ 8*D^2 ∨
    q^α ≤ 8*D*a ∨ (q^γ)^2 ≤ 8*D*a ∨ (q^β)^2 ≤ 8*D*a := by
  obtain ⟨r,h1,h2,hr,hf⟩ := pl_inputs pq hq hA hD
  let n := min α (min γ β)
  let m := min α (min (γ*2) (β*2))
  let f : ℤ := (D : ℤ)^2+D+1
  let k : ℤ := 2*(D : ℤ)+1
  let F := f+k*r
  change (q : ℤ)^n ∣ r at hr
  change (q : ℤ)^α ∣ F+r^2 at hf
  have hdv : (q : ℤ)^m ∣ F := by
    have hr2 := pow_dvd_pow_of_dvd hr 2
    rw [← pow_mul] at hr2
    have hr2' := (pow_dvd_pow (q:ℤ) (show m ≤ n*2 by unfold m n;omega)).trans hr2
    have hfm := (pow_dvd_pow (q:ℤ) (show m ≤ α by unfold m;omega)).trans hf
    simpa using dvd_sub hfm hr2'
  have hne : F ≠ 0 := by
    intro hz
    have h3 : k ∣ (3 : ℤ) := by
      refine ⟨-(k+4*r),?_⟩
      unfold F f k at hz
      unfold k
      linarith only [hz]
    have := Int.le_of_dvd (by decide : (0:ℤ) < 3) h3
    unfold k at this
    omega
  obtain ⟨hl,hu⟩ := pl_f_bound hd ha h1 h2
  have hc : q^m ≤ D^2+3*D*a := by
    apply pl_le hdv hne
    · push_cast; exact hl
    · push_cast; exact hu
  apply pl_out
  refine hc.trans ?_
  linarith only [Nat.zero_le (max (8*D^2) (8*D*a)),le_max_left (8*D^2) (8*D*a), le_max_right (8*D^2) (8*D*a)]

lemma pair_lift6 {a q α β γ D : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (hd : 6 ≤ D) (h3D : 3 ∣ D) (ha : 11 ≤ a)
    (hA : q^α ∣ row a) (hD : q^(min γ β) ∣ row D) :
    q^α ≤ 16*D^4 ∨ (q^γ)^3 ≤ 16*D^4 ∨ (q^β)^3 ≤ 16*D^4 ∨
    q^α ≤ 16*D*a ∨ (q^γ)^3 ≤ 16*D*a ∨ (q^β)^3 ≤ 16*D*a := by
  obtain ⟨r,h1,h2,hr,hf⟩ := pl_inputs pq hq hA hD
  let n := min α (min γ β)
  let m := min α (min (γ*3) (β*3))
  let f : ℤ := (D : ℤ)^2+D+1
  let k : ℤ := 2*(D : ℤ)+1
  let F := f+k*r
  change (q : ℤ)^n ∣ r at hr
  change (q : ℤ)^α ∣ F+r^2 at hf
  have hfr : (q : ℤ)^n ∣ f := by
    have hn := (pow_dvd_pow (q:ℤ) (show n ≤ α by unfold n;omega)).trans hf
    rw [show f = (F+r^2) - r*(k+r) by unfold F; ring]
    exact dvd_sub hn (dvd_mul_of_dvd_left hr _)
  have hdv : (q : ℤ)^m ∣ f^2-3*F := by
    have hfr2 : (q : ℤ)^(n*3) ∣ f*r^2 := by
      rw [show n*3 = n+n*2 by omega, pow_add, pow_mul]
      exact mul_dvd_mul hfr (pow_dvd_pow_of_dvd hr 2)
    have hr3 := pow_dvd_pow_of_dvd hr 3
    rw [← pow_mul] at hr3
    have hmn := pow_dvd_pow (q:ℤ) (show m ≤ n*3 by unfold m n;omega)
    have hfm := (pow_dvd_pow (q:ℤ) (show m ≤ α by unfold m;omega)).trans hf
    rw [show f^2-3*F = (f-k*r-3)*(F+r^2) + 3*(f*r^2) + k*r^3 by unfold F f k;ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hfm _)
      (dvd_mul_of_dvd_right (hmn.trans hfr2) _)) (dvd_mul_of_dvd_right (hmn.trans hr3) _)
  have hne : f^2-3*F ≠ 0 := by
    obtain ⟨d,hdd⟩ := h3D
    have hh : (D:ℤ) = 3*(d:ℤ) := by exact_mod_cast hdd
    let z := 3*(d:ℤ)^2+d
    have he : f^2 = 3*(3*z^2+2*z)+1 := by unfold f z; rw [hh];ring
    omega
  obtain ⟨hl,hu⟩ := pl_f_bound hd ha h1 h2
  change -((D : ℤ)^2+3*D*a) ≤ F at hl
  change F ≤ (D : ℤ)^2+3*D*a at hu
  have hd' : (6:ℤ) ≤ D := by omega
  have hf0 : 0 ≤ f := by unfold f; positivity
  have hf2 : f ≤ 2*(D:ℤ)^2 := by unfold f; nlinarith only [hd']
  have hf4 : f^2 ≤ 4*(D:ℤ)^4 := by
    linarith only [pow_le_pow_left₀ hf0 hf2 2]
  have hd4 : (D:ℤ)^2 ≤ (D:ℤ)^4 := by
    nlinarith only [show 1 ≤ (D:ℤ)^2 by nlinarith only [hd']]
  have hc : q^m ≤ 7*D^4+9*D*a := by
    apply pl_le hdv hne <;> push_cast <;>
      linarith only [hl,hu,hf4,hd4,sq_nonneg f,sq_nonneg ((D:ℤ)^2)]
  apply pl_out
  refine hc.trans ?_
  linarith only [le_max_left (16*D^4) (16*D*a), le_max_right (16*D^4) (16*D*a)]

lemma pg_pow {H q n γ h : ℕ} (pq : q.Prime) (hh : H=q^γ)
    (hle : H^n ≤ q^h) : n*γ ≤ h ∧ H^n*q^(h-n*γ) = q^h := by
  have heq : H^n=q^(n*γ) := by rw [hh,← pow_mul,mul_comm γ n]
  rw [heq] at hle ⊢
  have h1 := (Nat.pow_le_pow_iff_right pq.one_lt).mp hle
  exact ⟨h1, by rw [← pow_add,Nat.add_sub_of_le h1]⟩

lemma pg_mod_small {a b d u v : ℕ} (h : a+d*u = b+d*v)
    (ha : a < d) (hb : b < d) : a = b := by
  have he := congrArg (fun x => x % d) h
  change (a+d*u) % d = (b+d*v) % d at he
  rwa [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at he

lemma pg_high {H k L t P : ℕ} (ht : 0 < t) (hp : 0 < P)
    (he : k+L^2=H*t) (hw : k*L+t=H*P) (hne : P^3 ≠ t^4) :
    L ≤ 2*P^3 ∨ L ≤ 2*t^3 := by
  by_contra! hc
  obtain ⟨h1,h2⟩ := hc
  have hp3 : P ≤ P^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp (by decide : 1 ≤ 3)
  have h3 := Nat.le_mul_of_pos_left L ht
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show P ≤ t*L by omega)
  have he' : P*L^2=t^2+k*d := by
    linarith only [congrArg (fun x => x*P) he,congrArg (fun x => x*t) hw,
      congrArg (fun x => x*k) hd]
  have hx : P^3+d*(P*(t*L+P))=t^4+d*(k*t^2) := by
    calc
      _ = P*(t*L)^2 := by rw [hd];ring
      _ = (P*L^2)*t^2 := by ring
      _ = _ := by rw [he'];ring
  have hd1 : P^3 < d := by omega
  have hd2 : t^4 < d := by
    have ht2 := Nat.mul_lt_mul_of_pos_left h2 ht
    rw [pow_succ]
    linarith only [ht2,hd,hp3,hd1]
  exact hne (pg_mod_small hx hd1 hd2)

lemma pg_getL {H E V q γ h : ℕ} (pq : q.Prime) (hv : 2 ≤ V) (he : 2 ≤ E)
    (hh : H=q^γ) (hz : q^h+V=1+H*E*V) :
    ∃ L : ℕ, 0 < L ∧ V=1+H*L ∧ 2*γ ≤ h ∧ H^2*q^(h-2*γ)=q^h := by
  have hp : 0 < H := by rw [hh];exact pow_pos pq.pos _
  have hv0 : 0 < V := by omega
  have hbig : H*V ≤ q^h := by
    have h1 := Nat.mul_le_mul_right V (Nat.mul_le_mul_left H he)
    linarith only [hz,h1,Nat.le_mul_of_pos_left V hp]
  have hl : H^1 ≤ q^h := by
    rw [pow_one]
    exact (Nat.le_mul_of_pos_right _ hv0).trans hbig
  obtain ⟨_,hpow⟩ := pg_pow pq hh hl
  rw [pow_one] at hpow
  have hd : H ∣ q^h+(V-1) := ⟨E*V,by
    linarith only [hz,Nat.sub_add_cancel (show 1 ≤ V by omega)]⟩
  obtain ⟨L,hL⟩ := (Nat.dvd_add_right (show H ∣ q^h from ⟨_,hpow.symm⟩)).mp hd
  have hvL : V=1+H*L := by omega
  have hl0 : 0 < L := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hvL;omega)
  have hle : H ≤ V := by have := Nat.le_mul_of_pos_right H hl0;omega
  have h2 : H^2 ≤ q^h := by
    rw [sq]
    exact (Nat.mul_le_mul_left _ hle).trans hbig
  exact ⟨L,hl0,hvL,pg_pow pq hh h2⟩

lemma pg_getkt {H E V L q γ h : ℕ} (pq : q.Prime)
    (evenE : Even E) (cop : ¬ q ∣ E) (hh : H=q^γ) (hz : q^h+V=1+H*E*V)
    (hl : 0 < L) (hlh : L < H) (hvL : V=1+H*L) (h2 : H^2*q^(h-2*γ)=q^h) :
    ∃ k t : ℕ, 0 < k ∧ 0 < t ∧ E=L+H*k ∧ k+L^2=H*t ∧
      3*γ ≤ h ∧ H^3*q^(h-3*γ)=q^h ∧ k*L+t=q^(h-3*γ) := by
  have hp : 0 < H := by omega
  let N := q^(h-2*γ)
  have hn : H*N+L=E+H*(L*E) := by
    apply Nat.eq_of_mul_eq_mul_left hp
    unfold N
    linarith only [hz,hvL,congrArg (fun x => H*E*x) hvL,h2]
  have hn' : L*E < N := by
    by_contra! hnle
    rcases hnle.eq_or_lt with hx|hy
    · have hodd : Odd q := Nat.odd_iff.mpr <| pq.eq_two_or_odd.resolve_left (by
        intro heq
        apply cop
        rw [heq]
        obtain ⟨u,hu⟩ := evenE
        exact ⟨u,by omega⟩)
      have heq : q^h=E*(H^2*L) := by
        change H^2*N=q^h at h2
        rw [hx] at h2
        rw [← h2]
        ring
      have hodd' : Odd (q^h) := hodd.pow
      rw [heq] at hodd'
      exact Nat.not_even_iff_odd.mpr hodd' (evenE.mul_right _)
    · have h1 := Nat.mul_le_mul_left H (show N+1 ≤ L*E from hy)
      linarith only [h1,hn,hlh,Nat.zero_le E]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn'.le
  have hk0 : 0 < k := by omega
  have hE : E=L+H*k := by linarith only [hn,congrArg (fun x => H*x) hk]
  have hle : H ≤ E := by have := Nat.le_mul_of_pos_right H hk0;omega
  have hN : H ≤ N := by have := Nat.le_mul_of_pos_left E hl;omega
  have h3 : H^3 ≤ q^h := by
    rw [pow_succ,← h2]
    exact Nat.mul_le_mul_left _ hN
  obtain ⟨hgh,hpow⟩ := pg_pow pq hh h3
  let W := q^(h-3*γ)
  have hW : H*W=N := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp 2)
    unfold N W
    rw [← mul_assoc,← pow_succ,hpow,h2]
  have hW' : k*L < W := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ H by omega)
    linarith only [hW,hk,congrArg (fun x => L*x) hE,hk0,Nat.zero_le (L^2)]
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hW'.le
  refine ⟨k,t,hk0,by omega,hE,?_,hgh,hpow,ht.symm⟩
  linarith only [hW,hk,congrArg (fun x => L*x) hE,congrArg (fun x => H*x) ht]

lemma pg_cost_high {H E V P L t : ℕ} (hp : 0 < H) (he : 0 < E)
    (hvl : H ≤ V) (hvu : V ≤ 2*H*L) (hP : P*H^3 ≤ V*E)
    (ht : t*H^2 ≤ 2*E ∨ t*H^3 ≤ 2*V^2)
    (hl : L ≤ 2*P^3 ∨ L ≤ 2*t^3) :
    H^2 ≤ 128*E ∨ H^8 ≤ 4*V^2*E^3 ∨ H^8 ≤ 32*V^5 := by
  have hv := hp.trans_le hvl
  rcases hl with h|h
  · right;left
    apply Nat.le_of_mul_le_mul_left _ (show 0 < V*H by positivity)
    linarith only [Nat.mul_le_mul_right (H^9) hvu,Nat.mul_le_mul_left (2*H^10) h,
      Nat.mul_le_mul_left (4*H) (Nat.pow_le_pow_left hP 3)]
  · have hb : V ≤ 4*H*t^3 := by linarith only [hvu,Nat.mul_le_mul_left (2*H) h]
    rcases ht with h|h
    · left
      by_contra! hc
      have hcb := Nat.pow_lt_pow_left hc (by decide : 3 ≠ 0)
      linarith only [Nat.mul_le_mul_right (H^5) (hvl.trans hb),Nat.pow_le_pow_left h 3,
        pow_pos he 3,hcb]
    · right;right
      apply Nat.le_of_mul_le_mul_left _ (show 0 < V*H by positivity)
      linarith only [Nat.mul_le_mul_right (H^9) hb,
        Nat.mul_le_mul_left (4*H) (Nat.pow_le_pow_left h 3)]

lemma pg_ne {H L k E t q P : ℕ} (pq : q.Prime)
    (hd : q ∣ H) (hdP : q ∣ P) (cop : ¬ q ∣ E) (hE : E=L+H*k)
    (he : k+L^2=H*t) (hw : k*L+t=H*P) : P^3 ≠ t^4 := by
  have hL : ¬ q ∣ L := fun h => cop (hE.symm ▸ dvd_add h (dvd_mul_of_dvd_left hd k))
  intro hx
  have ht : q ∣ t := pq.dvd_of_dvd_pow <| by
    rw [← hx]
    exact hdP.trans (dvd_pow_self P (by decide))
  have hkL : q ∣ k*L := (Nat.dvd_add_left ht).mp (hw.symm ▸ dvd_mul_of_dvd_left hd P)
  have hk := (pq.dvd_mul.mp hkL).resolve_right hL
  exact hL (pq.dvd_of_dvd_pow ((Nat.dvd_add_right hk).mp
    (he.symm ▸ dvd_mul_of_dvd_left hd t)))

lemma pg_k_coprime {H L k E t q : ℕ} (pq : q.Prime) (hd : q ∣ H)
    (cop : ¬ q ∣ E) (hE : E=L+H*k) (he : k+L^2=H*t) : ¬ q ∣ k := by
  intro hk
  have hL : q ∣ L := pq.dvd_of_dvd_pow ((Nat.dvd_add_right hk).mp
    (he.symm ▸ dvd_mul_of_dvd_left hd t))
  exact cop (hE.symm ▸ dvd_add hL (dvd_mul_of_dvd_left hd k))

lemma pg_descent {P k y z : ℕ} (hp : 2 ≤ P) (hk : 0 < k) (hy : 0 < y)
    (he : k+z^2=P*y*(y+k*z)) : P ∣ k := by
  have hp0 : 0 < P := by omega
  induction y using Nat.strong_induction_on generalizing z with
  | ind y ih =>
    rcases le_or_gt z (P*k*y) with hz|hz
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hz
      have h1 : k=P*y^2+z*d := by
        linarith only [he,congrArg (fun a => a*z) hd]
      by_cases h0 : z*d=0
      · exact ⟨y^2,by omega⟩
      have hz0 : 0 < z := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at h0;contradiction)
      have hd0 : 0 < d := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at h0;contradiction)
      have hzd : z+d ≤ z*d+1 := by
        obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hz0
        obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hd0
        rw [hu,hv]
        linarith only [Nat.zero_le (u*v)]
      have hky := (Nat.le_mul_of_pos_left k hp0).trans (Nat.le_mul_of_pos_right _ hy)
      have hsq := Nat.le_mul_of_pos_right P (pow_pos hy 2)
      omega
    · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hz.le
      have ht0 : 0 < t := by omega
      have h1 : k+t^2+P*y*(k*t)=P*y*y := by
        rw [ht] at he
        linarith only [he]
      have hlt : k*t < y := by
        apply lt_of_mul_lt_mul_left _ (show 0 ≤ P*y by omega)
        linarith only [h1,hk,Nat.zero_le (t^2)]
      obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hlt.le
      have hu0 : 0 < u := by omega
      have huly : u < y := by have := Nat.mul_pos hk ht0;omega
      apply ih u huly hu0 (z := t)
      rw [hu] at h1
      linarith only [h1]

lemma pg_no_low {H k L t P q : ℕ} (pq : q.Prime) (hp : 2 ≤ P) (hd : q ∣ P)
    (hc : ¬ q ∣ k) (hk : 0 < k) (ht : 0 < t) (he : k+L^2=H*t)
    (hw : H=P*(k*L+t)) : False := by
  have hp2 := pq.two_le.trans (Nat.le_of_dvd (show 0 < P by omega) hd)
  apply hc
  apply hd.trans
  apply pg_descent hp2 hk ht (z := L)
  rw [hw] at he
  linarith only [he]
private lemma pg_minus_dvd {P m y z : ℕ} (hp : 2 ≤ P) (hm : 0 < m) (hy : 0 < y)
    (he : z^2 = m+P*y*(y+m*z)) : m ∣ y := by
  induction y using Nat.strong_induction_on generalizing z with
  | ind y ih =>
    have hz : P*m*y < z := by
      by_contra! h
      linarith only [he, hm, Nat.mul_le_mul_right z h, Nat.zero_le (P*y^2)]
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hz.le
    have hu0 : 0 < u := by omega
    have h1 : u^2 + P*y*(m*u) = m + P*y^2 := by
      rw [hu] at he
      linarith only [he]
    rcases lt_trichotomy (m*u) y with h|h|h
    · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le h.le
      have hv0 : 0 < v := by omega
      have hvy : v < y := by
        have : 0 < m*u := by positivity
        omega
      have h2 : u^2 = m+P*v*(v+m*u) := by
        rw [hv] at h1
        linarith only [h1]
      rw [hv]
      exact dvd_add (dvd_mul_right m u) (ih v hvy hv0 h2)
    · exact ⟨u,h.symm⟩
    · obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le h.le
      have hs0 : 0 < s := by omega
      have h2 : m = u^2+P*(s*y) := by
        linarith only [h1,congrArg (fun v => P*y*v) hs]
      have hsy : s+y ≤ s*y+1 := by
        obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hs0
        obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hy
        rw [ha,hb]
        linarith only [Nat.zero_le (a*b)]
      have h3 := Nat.le_mul_of_pos_right m hu0
      have h4 := Nat.mul_le_mul_right (s*y) hp
      have h5 : 0 < s*y := by positivity
      have h6 : 0 < u^2 := by positivity
      omega

lemma pg_minus {P m t E q H : ℕ} (pq : q.Prime) (ho : Odd q) (hp : 2 ≤ P)
    (hm : 0 < m) (he : 2 ≤ E) (hel : E < H) (ht : 0 < t) (hc : ¬ q ∣ m)
    (hh : ∃ γ : ℕ, H = q^γ) (hw : H = P*(m*E+t)) (hk : E^2 = m+H*t) : False := by
  obtain ⟨γ,hγ⟩ := hh
  have hm1 : m = 1 := by
    have hmt : m ∣ t := by
      apply pg_minus_dvd (z := E) hp hm ht
      rw [hw] at hk
      linarith only [hk]
    have hdiv : m ∣ q^γ := by
      rw [← hγ,hw]
      exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_right m E) hmt) _
    have hd := Nat.dvd_gcd hdiv (dvd_refl m)
    have hcop : Nat.gcd (q^γ) m = 1 := (pq.coprime_iff_not_dvd.mpr hc).pow_left γ
    rw [hcop] at hd
    exact Nat.dvd_one.mp hd
  subst m
  rw [one_mul] at hw
  have hdiv : q^γ ∣ (E-1)*(E+1) := by
    rw [← hγ]
    refine ⟨t,?_⟩
    linarith only [hk,congrArg (fun v => v*(E+1)) (Nat.sub_add_cancel (show 1 ≤ E by omega))]
  have hlt : E+1 < H := by
    have := Nat.mul_le_mul_right (E+t) hp
    omega
  by_cases hd : q ∣ E-1
  · have hn : ¬ q ∣ E+1 := by
      intro h
      have h2 : q ∣ 2 := by
        rw [show 2 = (E+1)-(E-1) by omega]
        exact Nat.dvd_sub h hd
      have := Nat.le_of_dvd (by decide : 0 < 2) h2
      have := pq.two_le
      obtain ⟨j,hj⟩ := ho
      omega
    have := Nat.le_of_dvd (show 0 < E-1 by omega)
      (((pq.coprime_iff_not_dvd.mpr hn).pow_left γ).dvd_of_dvd_mul_right hdiv)
    omega
  · have := Nat.le_of_dvd (show 0 < E+1 by omega)
      (((pq.coprime_iff_not_dvd.mpr hd).pow_left γ).dvd_of_dvd_mul_left hdiv)
    omega
/-- An odd divisor c of a geometric sum at an odd prime q with odd
length h has 4 v_q(c+1) < h. Here H is the q-part of c+1. -/
lemma pg_quarter {H E V q γ h : ℕ} (pq : q.Prime) (oq : Odd q)
    (ho : Odd h) (hv : 2 ≤ V) (he : 2 ≤ E) (evenE : Even E)
    (cop : ¬ q ∣ E) (hh : H=q^γ) (hz : q^h+V=1+H*E*V) :
    4*γ < h := by
  have hp : 0 < H := by rw [hh]; exact pow_pos pq.pos _
  obtain ⟨L,hl,hvL,_,h2⟩ := pg_getL pq hv he hh hz
  by_contra! hx
  have hlt : h < 4*γ := by obtain ⟨i,hi⟩ := ho;omega
  let P := q^(γ-(h-3*γ))
  have hdP : q ∣ P := dvd_pow_self q (show γ-(h-3*γ) ≠ 0 by omega)
  have hp2 : 2 ≤ P := pq.two_le.trans (Nat.le_of_dvd (pow_pos pq.pos _) hdP)
  have hd : q ∣ H := by rw [hh]; exact dvd_pow_self _ (by omega)
  have hcomp : H = P*q^(h-3*γ) := by
    unfold P
    rw [hh,← pow_add,Nat.sub_add_cancel (by omega : h-3*γ ≤ γ)]
  by_cases hlh : L < H
  · obtain ⟨k,t,hk0,ht,hE,hk,_,_,hw⟩ := pg_getkt pq evenE cop hh hz hl hlh hvL h2
    rw [← hw] at hcomp
    exact pg_no_low pq hp2 hdP (pg_k_coprime pq hd cop hE hk) hk0 ht hk hcomp
  have hel : E < H := by
    by_contra! hle
    have h1 : H^2 ≤ H*E := by rw [sq]; exact Nat.mul_le_mul_left _ hle
    have h2' : H^2-1 ≤ H*E-1 := by omega
    have hv' : H^2+1 ≤ V := by nlinarith [Nat.mul_le_mul_left H (le_of_not_gt hlh)]
    have hsub := Nat.sub_add_cancel (show 1 ≤ H^2 by exact pow_pos hp _)
    have hs := Nat.sub_add_cancel (show 1 ≤ H*E by exact Nat.mul_pos hp (by omega))
    have hsmall : q^h < H^4 := by
      rw [hh,← pow_mul,mul_comm γ]
      exact (Nat.pow_lt_pow_iff_right pq.one_lt).mpr hlt
    linarith only [hsmall,hz,Nat.mul_le_mul h2' hv',
      congrArg (fun x => x*(H^2+1)) hsub,congrArg (fun x => x*V) hs]
  let N := q^(h-2*γ)
  have hn : H*N+L=E+H*(L*E) := by
    apply Nat.eq_of_mul_eq_mul_left hp
    unfold N
    linarith only [hz,hvL,congrArg (fun x => H*E*x) hvL,h2]
  have hn' : N < L*E := by
    by_contra! hle
    have := Nat.mul_le_mul_left H hle
    omega
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hn'.le
  have hm0 : 0 < m := by omega
  have hL : L = E+H*m := by linarith only [hn,congrArg (fun x => H*x) hm]
  have hnm : N+m=E^2+H*(m*E) := by linarith only [hm,congrArg (fun x => x*E) hL]
  have hmH : H*m ≤ N := by
    linarith only [hnm,Nat.mul_le_mul_left (H*m) he,Nat.le_mul_of_pos_left m hp,
      Nat.zero_le (E^2)]
  have h3 : H^3 ≤ q^h := by
    rw [pow_succ,← h2]
    exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_right H hm0).trans hmH)
  obtain ⟨_,hpow⟩ := pg_pow pq hh h3
  let W := q^(h-3*γ)
  have hW : H*W=N := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp 2)
    unfold N W
    rw [← mul_assoc,← pow_succ,hpow,h2]
  have hmh : m < H := by
    have h1 : m ≤ W := Nat.le_of_mul_le_mul_left (by rw [hW];exact hmH) hp
    have h2' : 2*W ≤ H := by rw [hcomp]; exact Nat.mul_le_mul_right _ hp2
    omega
  have ht0 : m*E < W := by
    rcases lt_trichotomy (m*E) W with h|h|h
    · exact h
    · have how : Odd W := oq.pow
      rw [← h] at how
      exact (Nat.not_even_iff_odd.mpr how (evenE.mul_left _)).elim
    · have := Nat.mul_le_mul_left H (show W+1 ≤ m*E from h)
      linarith only [this,hmh,hW,hnm,Nat.zero_le (E^2)]
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le ht0.le
  have hme : E^2 = m+H*t := by
    linarith only [hW,hnm,congrArg (fun x => H*x) ht]
  have hmc : ¬ q ∣ m := by
    intro hm'
    exact cop (pq.dvd_of_dvd_pow (show q ∣ E^2 by rw [hme];exact dvd_add hm' (dvd_mul_of_dvd_left hd _)))
  exact pg_minus pq oq hp2 hm0 he hel (by omega : 0 < t) hmc ⟨γ,hh⟩
    (by rw [← ht];exact hcomp) hme

/-- A valuation bound independent of perfectness. The exponent of q in
one more than an odd divisor of σ(q^e) is at most e/4 for even e. -/
theorem geometric_valuation {q c e : ℕ} (pq : q.Prime) (oq : Odd q)
    (ev : Even e) (oc : Odd c) (hc : c ∣ sig (q^e)) :
    4*(c+1).factorization q ≤ e := by
  obtain ⟨v,hv⟩ := hc
  let H := q^(c+1).factorization q
  let E := (c+1)/H
  let V := v*(q-1)
  have hvp : 0 < v := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hv;exact (sig_pos (pow_pos pq.pos e)).ne' hv)
  have hv2 : 2 ≤ V := by
    have h3 := odd_prime_ge_three pq oq
    exact le_trans (by omega : 2 ≤ q-1) (Nat.le_mul_of_pos_left _ hvp)
  have hE : c+1 = H*E := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hev : Even E := by
    have h : Even (H*E) := by rw [← hE];obtain ⟨i,hi⟩ := oc;exact ⟨i+1,by omega⟩
    apply (Nat.even_mul.mp h).resolve_left
    exact Nat.not_even_iff_odd.mpr (oq.pow : Odd H)
  have he : 2 ≤ E := by
    have h0 : 0 < E := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hE;omega)
    obtain ⟨i,hi⟩ := hev
    omega
  have cop : ¬ q ∣ E := pq.coprime_iff_not_dvd.mp
    (coprime_div_pow_factorization pq (by omega : c+1 ≠ 0)).symm
  have ho : Odd (e+1) := by obtain ⟨i,hi⟩ := ev; exact ⟨i,by omega⟩
  have hz : q^(e+1)+V = 1+H*E*V := by
    have h1 : sig (q^e)*(q-1)+1 = q^(e+1) := by
      rw [sig_pp pq]
      simpa only [Nat.sub_add_cancel (show 1 ≤ q from pq.pos)] using
        geom_sum_mul_add (q-1) (e+1)
    rw [← hE,← h1,hv]
    unfold V
    ring
  exact Nat.le_of_lt_succ (pg_quarter pq oq ho hv2 he hev cop (show H=q^(c+1).factorization q from rfl) hz)

lemma pair_geometry {H E V q γ h : ℕ} (pq : q.Prime) (oq : Odd q) (ho : Odd h) (hv : 2 ≤ V)
    (he : 2 ≤ E) (evenE : Even E) (cop : ¬ q ∣ E) (hh : H=q^γ)
    (hz : q^h=1+(H*E-1)*V) :
    H^2 ≤ 128*E ∨ H^8 ≤ 4*V^2*E^3 ∨ H^8 ≤ 32*V^5 := by
  have hp : 0 < H := by rw [hh];exact pow_pos pq.pos _
  have he0 : 0 < E := by omega
  have hv0 : 0 < V := by omega
  have hz' : q^h+V=1+H*E*V := by
    have h1 := Nat.sub_add_cancel (show 1 ≤ H*E from Nat.mul_pos hp he0)
    linarith only [hz,congrArg (fun x => x*V) h1]
  obtain ⟨L,hl,hvL,_,h2⟩ := pg_getL pq hv he hh hz'
  have hvl : H ≤ V := by have := Nat.le_mul_of_pos_right H hl;omega
  have hvu : V ≤ 2*H*L := by linarith only [hvL,hv]
  by_cases h1 : H ≤ L
  · right;right
    have hH : H^2 ≤ V := by linarith only [hvL,Nat.mul_le_mul_left H h1]
    linarith only [Nat.pow_le_pow_left hH 4,Nat.pow_le_pow_right hv0 (by decide : 4 ≤ 5),
      pow_pos hv0 5]
  have hlh : L < H := by omega
  obtain ⟨k,t,_,ht,hE,hk,hgh,hpow,hw⟩ :=
    pg_getkt pq evenE cop hh hz' hl hlh hvL h2
  have htc : t*H^2 ≤ 2*E ∨ t*H^3 ≤ 2*V^2 := by
    have hb : t*H^3 ≤ E*H+V^2 := by
      linarith only [congrArg (fun x => H^2*x) hk,congrArg (fun x => H*x) hE,
        Nat.pow_le_pow_left (show H*L ≤ V by omega) 2,Nat.zero_le (H*L)]
    rcases le_total (E*H) (V^2) with h|h
    · right;linarith only [hb,h]
    · left
      apply Nat.le_of_mul_le_mul_left _ hp
      linarith only [hb,h]
  have hgh' := pg_quarter pq oq ho hv he evenE cop hh hz'
  have hgt : γ < h-3*γ := by omega
  let P := q^(h-3*γ-γ)
  have hp0 : 0 < P := pow_pos pq.pos _
  have hw' : k*L+t=H*P := by
    unfold P
    rw [hh,hw,← pow_add,Nat.add_sub_of_le hgt.le]
  have hd : q ∣ H := by
    rw [hh]
    apply dvd_pow_self
    intro hg
    rw [hg,pow_zero] at hh
    omega
  have hdP : q ∣ P := dvd_pow_self q (show h-3*γ-γ ≠ 0 by omega)
  have hP : P*H^3 ≤ V*E := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [← hw,hw'] at hpow
    linarith only [hz',hpow,hv]
  have hl' := pg_high ht hp0 hk hw' (pg_ne pq hd hdP cop hE hk hw')
  exact pg_cost_high hp he0 hvl hvu hP htc hl'

lemma pair_absorb {a b q V D H X R E U M G : ℕ}
    (hq : 7 ≤ q) (ha0 : 0 < a) (hb0 : 0 < b) (hg : 0 < G)
    (hv : V = D*b^2) (ha : a^2 ≤ X*U) (hb : b^2 ≤ R*M)
    (h : H^5*X^7*R^7 ≤ 2^40*a^2*b^2*E^2*V^7) :
    H^5*a^12 ≤ q^21*E^2*(V*D^6*U^7*M^7*G^7) := by
  have hq' : 2^40 ≤ q^21*G^7 :=
    (show 2^40 ≤ 7^21 by decide).trans ((Nat.pow_le_pow_left hq _).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hg _)))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a^2*b^14 by positivity)
  rw [hv] at h ⊢
  linarith only [Nat.mul_le_mul_left (H^5) (Nat.pow_le_pow_left (Nat.mul_le_mul ha hb) 7),
    Nat.mul_le_mul_right (U^7*M^7) h,
    Nat.mul_le_mul_right (a^2*b^2*E^2*(D*b^2)^7*U^7*M^7) hq']

lemma Data.high_c_square (d : Data a b c q e s) (bad : ¬ Bound a b c q s) :
    16*a^2 < c := by
  have hq := d.large_q bad
  have ha := d.pa.pos
  have hb := d.ab
  have hs := d.ps
  have h1 : 16^5*20^6 ≤ 2^7*q^22 := by
    exact le_trans (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 22))
  by_contra! hc
  apply bad
  unfold Bound
  have ht : 16^5*20^6*a^2 < 2^7*q^22*b^2*s := by
    exact (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hb (by decide : 2 ≠ 0))
      (by decide : 0 < 16^5*20^6)).trans_le ((Nat.mul_le_mul_right _ h1).trans
        (Nat.le_mul_of_pos_right _ hs))
  linarith only [Nat.pow_le_pow_left hc 5,Nat.mul_le_mul_left (16^5*a^4) (Nat.pow_le_pow_left d.size_a_all.le 6),
    Nat.mul_lt_mul_of_pos_right ht (show 0 < q^6*s^6*a^2 by positivity)]

lemma pair_cross_roots {a b q n : ℕ} (pq : q.Prime) (hq : 7 ≤ q) (hab : a < b)
    (ha : q^n ∣ row a) (hb : q^n ∣ row b) :
    q^n ∣ b-a ∨ q^n ∣ a+b+1 := by
  have hd : q^n ∣ (b-a)*(a+b+1) := by
    have h : row b = row a+(b-a)*(a+b+1) := by
      unfold row
      linarith only [congrArg (fun t => t*(a+b+1)) (Nat.sub_add_cancel hab.le)]
    rw [h] at hb
    exact (Nat.dvd_add_right ha).mp hb
  by_cases h : q ∣ b-a
  · left
    by_cases hn : n = 0
    · rw [hn,pow_zero];exact one_dvd _
    have hnot : ¬ q ∣ a+b+1 := by
      intro h'
      have h0 : q ∣ 2*a+1 := by
        rw [show 2*a+1 = a+b+1-(b-a) by omega]
        exact Nat.dvd_sub h' h
      have h1 := (dvd_pow_self q hn).trans ha
      have heq : 4*row a = (2*a+1)^2+3 := by unfold row; ring
      have h2 := dvd_mul_of_dvd_right h1 4
      rw [heq] at h2
      have := Nat.le_of_dvd (by decide : 0 < 3)
        ((Nat.dvd_add_right (h0.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))).mp h2)
      omega
    exact ((pq.coprime_iff_not_dvd.mpr hnot).pow_left n).dvd_of_dvd_mul_right hd
  exact .inr (((pq.coprime_iff_not_dvd.mpr h).pow_left n).dvd_of_dvd_mul_left hd)

lemma pair_cross_norm {a b w : ℕ} (hab : a < b) (habB : a ∣ row b)
    (hw : w=b-a ∨ w=a+b+1) : a ∣ w^4+w^2*row a+(row a)^2 := by
  have hw4 : a ∣ w^4+w^2+1 := by
    rcases hw with h|h
    · have hb : b=a+w := by omega
      have h1 : a ∣ row w := by
        rw [hb,show row (a+w)=a*(a+2*w+1)+row w by unfold row;ring] at habB
        exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp habB
      have h2 := dvd_mul_of_dvd_left h1 (w^2+1)
      rw [show row w*(w^2+1)=row w*w+(w^4+w^2+1) by unfold row;ring] at h2
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left h1 _)).mp h2
    · have h1 : a ∣ row (a+b) := by
        rw [show row (a+b)=a*(a+2*b+1)+row b by unfold row;ring]
        exact dvd_add (dvd_mul_right _ _) habB
      rw [h,show (a+b+1)^4+(a+b+1)^2+1=row (a+b)*row (a+b+1) by unfold row;ring]
      exact dvd_mul_of_dvd_left h1 _
  rw [show w^4+w^2*row a+(row a)^2=w^4+w^2+1+a*((a+1)*(w^2+row a+1)) by
    unfold row;ring]
  exact dvd_add hw4 (dvd_mul_right _ _)

lemma pair_cross {a b q α β : ℕ} (pq : q.Prime) (hq : 7 ≤ q) (ha : 11 ≤ a)
    (hab : a < b) (pa : a.Prime) (hqa : q < a) (hA : q^α ∣ row a)
    (hB : q^β ∣ row b) (habB : a ∣ row b) :
    a*(q^α)^2 ≤ 64*b^4 ∨ a*(q^β)^4 ≤ 64*b^4 := by
  let n := min α β
  let m := min α (β*2)
  have hN := pair_cross_roots pq hq hab
    ((pow_dvd_pow q (show n ≤ α by unfold n;omega)).trans hA)
    ((pow_dvd_pow q (show n ≤ β by unfold n;omega)).trans hB)
  obtain ⟨w,hw,hd⟩ : ∃ w : ℕ, (w=b-a ∨ w=a+b+1) ∧ q^n ∣ w := by
    rcases hN with h|h
    · exact ⟨_,.inl rfl,h⟩
    · exact ⟨_,.inr rfl,h⟩
  have hw2 : q^m ∣ w^2 := by
    have ht := pow_dvd_pow_of_dvd hd 2
    rw [← pow_mul] at ht
    exact (pow_dvd_pow _ (show m ≤ n*2 by unfold m n;omega)).trans ht
  have hm := (pow_dvd_pow q (show m ≤ α by unfold m;omega)).trans hA
  have hd2 : (q^m)^2 ∣ w^4+w^2*row a+(row a)^2 := by
    rw [show w^4=(w^2)^2 by ring]
    exact dvd_add (dvd_add (pow_dvd_pow_of_dvd hw2 2)
      (by rw [sq (q^m)];exact mul_dvd_mul hw2 hm)) (pow_dvd_pow_of_dvd hm 2)
  have hcop := (((Nat.coprime_primes pa pq).mpr hqa.ne').pow_right m).pow_right 2
  have hbound : a*(q^m)^2 ≤ 64*b^4 := by
    have hp : 0 < row a := by unfold row;positivity
    have hwu : w ≤ 2*b := by rcases hw with h|h <;> omega
    have hau : row a ≤ 2*b^2 := by
      unfold row
      nlinarith only [ha,hab,Nat.pow_le_pow_left hab.le 2]
    apply (Nat.le_of_dvd (by positivity) (hcop.mul_dvd_of_dvd_of_dvd
      (pair_cross_norm hab habB hw) hd2)).trans
    linarith only [Nat.pow_le_pow_left hwu 4,Nat.pow_le_pow_left hau 2,
      Nat.mul_le_mul (Nat.pow_le_pow_left hwu 2) hau,Nat.zero_le (b^4)]
  rcases (show m=α ∨ m=β*2 by unfold m;omega) with h|h
  · left; rwa [h] at hbound
  · right
    rw [h,pow_mul] at hbound
    linarith only [hbound]

private lemma pair_quot_gap {a n Y q α β : ℕ} (hq : 0 < q) (ha : 11 ≤ a)
    (hn : 0 < n) (hY : Y = q^β) (hA : q^α ∣ row a)
    (hhi : 4*(a*n) ≤ 5*Y) :
    row a*n^2 + q^α ≤ Y^2 ∨ Y^2 + q^α ≤ row a*n^2 := by
  have hy : 0 < Y := hY.symm ▸ pow_pos hq _
  have hne : row a*n^2 ≠ Y^2 := by
    intro h
    have hnd : n^2 ∣ Y^2 := by rw [← h]; exact dvd_mul_left _ _
    have hny : n ∣ Y := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hnd
    obtain ⟨i, hi⟩ := hny
    have hsq : row a = i^2 := by
      apply Nat.eq_of_mul_eq_mul_right (pow_pos hn 2)
      rw [h, hi, mul_pow, mul_comm]
    unfold row at hsq
    rcases le_or_gt i a with hl | hl
    · nlinarith
    · nlinarith
  have hsmall : row a*n^2 < 2*Y^2 := by
    have h1 : 9*row a ≤ 10*a^2 := by unfold row; nlinarith
    linarith only [Nat.mul_le_mul_right (n^2) h1, Nat.pow_le_pow_left hhi 2, pow_pos hy 2]
  have hdiv : q^α ∣ row a*n^2 := dvd_mul_of_dvd_left hA _
  rcases le_total α (β*2) with h | h
  · have hyd : q^α ∣ Y^2 := by rw [hY, ← pow_mul]; exact pow_dvd_pow q h
    rcases lt_or_gt_of_ne hne with hl | hl
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) (Nat.dvd_sub hyd hdiv)
      omega
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) (Nat.dvd_sub hdiv hyd)
      omega
  · have hyd : Y^2 ∣ row a*n^2 := by
      rw [hY, ← pow_mul]
      exact (pow_dvd_pow q h).trans hdiv
    rcases lt_or_gt_of_ne hne with hl | hl
    · have hpos : 0 < row a*n^2 := by unfold row; positivity
      exact False.elim (hl.not_ge (Nat.le_of_dvd hpos hyd))
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) (Nat.dvd_sub hyd (dvd_refl _))
      omega

private lemma pair_quot_cost {a n Y H M X U E L V : ℕ}
    (ha : 11 ≤ a) (hv : 0 < V) (he : 0 < E)
    (hMH : M = Y*H) (hMX : M*X ≤ V*E)
    (hE : U*E*V ≤ 2*M*a^2) (hL : H*L ≤ V)
    (hn : a*H*n + U*E = M + U*L) (hm : 4*(a*H*n) ≤ 5*M)
    (hgap : row a*n^2 + X ≤ Y^2 ∨ Y^2 + X ≤ row a*n^2) :
    X^3*H^2 ≤ 64*V*E^2*a^2 ∨ X^3*H^3 ≤ 64*V^2*E*a^2 ∨
      X^3*H^2*a ≤ 64*V^2*E^2 := by
  have hs : M + a*H*n ≤ 3*M := by omega
  have h1 : X*H^2 ≤ 3*M*(U*E) ∨ X*H^2 ≤ 6*M*(U*L) ∨ X*H^2*a ≤ 8*M^2 := by
    unfold row at hgap
    rcases hgap with hg | hg
    · left
      linarith only [Nat.mul_le_mul_right (H^2) hg,
        congrArg (fun t => t*(M+a*H*n)) hn,
        congrArg (fun t => t^2) hMH, Nat.mul_le_mul_right (U*E) hs,
        Nat.zero_le (U*L*(M+a*H*n)), Nat.zero_le ((a+1)*n^2*H^2)]
    right
    have h2 : X*H^2 ≤ 3*M*(U*L)+(a+1)*n^2*H^2 := by
      linarith only [Nat.mul_le_mul_right (H^2) hg,
        congrArg (fun t => t*(M+a*H*n)) hn,
        congrArg (fun t => t^2) hMH, Nat.mul_le_mul_right (U*L) hs,
        Nat.zero_le (U*E*(M+a*H*n))]
    by_cases h3 : X*H^2 ≤ 6*M*(U*L)
    · exact .inl h3
    right
    have h4 : X*H^2 ≤ 2*((a+1)*n^2*H^2) := by linarith only [h2, h3]
    linarith only [Nat.mul_le_mul_right a h4, Nat.pow_le_pow_left hm 2,
      Nat.mul_le_mul_right (n^2*H^2) (show a*(a+1) ≤ 2*a^2 by nlinarith),
      Nat.zero_le (M^2)]
  have hsq := Nat.pow_le_pow_left hMX 2
  rcases h1 with h | h | h
  · left
    apply Nat.le_of_mul_le_mul_left _ hv
    linarith only [Nat.mul_le_mul_right (X^2*V) h, Nat.mul_le_mul_right (3*M*X^2) hE,
      Nat.mul_le_mul_right (6*a^2) hsq, Nat.zero_le (V^2*E^2*a^2)]
  · right; left
    apply Nat.le_of_mul_le_mul_left _ he
    have hu : U*L*H*E ≤ 2*M*a^2 := by
      linarith only [Nat.mul_le_mul_right (U*E) hL, hE]
    linarith only [Nat.mul_le_mul_right (X^2*H*E) h, Nat.mul_le_mul_right (6*M*X^2) hu,
      Nat.mul_le_mul_right (12*a^2) hsq, Nat.zero_le (V^2*E^2*a^2)]
  · right; right
    linarith only [Nat.mul_le_mul_right (X^2) h, hsq, Nat.zero_le (V^2*E^2)]

set_option maxHeartbeats 750000 in
lemma pair_quot {a b q α H E V γ h : ℕ}
    (pq : q.Prime) (hq : 7 ≤ q) (ha : 11 ≤ a) (hab : a < b) (hv : 6*b^2 ≤ V)
    (hc : 16*a^2 ≤ H*E) (hE : a ∣ E) (hh : H = q^γ) (hA : q^α ∣ row a)
    (hz : q^h = 1+(H*E-1)*V) (h4 : 4*γ < h) :
    a*H*q^α ≤ 4*V*E ∧ ((q^α)^3*H^2 ≤ 64*V*E^2*a^2 ∨
      (q^α)^3*H^3 ≤ 64*V^2*E*a^2 ∨ (q^α)^3*H^2*a ≤ 64*V^2*E^2) := by
  have hp : 0 < H := hh.symm ▸ pow_pos pq.pos _
  have hV : 6*a^2 ≤ V := by nlinarith
  have hv0 : 0 < V := by nlinarith
  have he0 : 0 < E := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hc; nlinarith)
  have he : 11 ≤ E := ha.trans (Nat.le_of_dvd he0 hE)
  have haA : 9*row a ≤ 10*a^2 := by unfold row; nlinarith
  have ha0 : 0 < row a := by unfold row; positivity
  let I := q^(h-γ)
  have hi : I*H = q^h := by
    unfold I
    rw [hh, ← pow_add, Nat.sub_add_cancel (by omega : γ ≤ h)]
  have hz1 : I*H+(V-1) = H*(E*V) := by
    linarith only [hi, hz, Nat.sub_add_cancel hv0,
      congrArg (fun t => t*V) (Nat.sub_add_cancel (show 1 ≤ H*E from Nat.mul_pos hp he0))]
  have hd : H ∣ V-1 := by
    apply (Nat.dvd_add_right (dvd_mul_left H I)).mp
    rw [hz1]
    exact dvd_mul_right _ _
  obtain ⟨L, hL⟩ := hd
  have hvL : V = 1+H*L := by omega
  have hL1 : H*L ≤ V := by omega
  have hlV : L ≤ V := (Nat.le_mul_of_pos_left _ hp).trans hL1
  have hI : I + L = V*E := by
    apply Nat.eq_of_mul_eq_mul_left hp
    linarith only [hz1, hL]
  have hE4 : 4*(row a*E) ≤ I := by
    linarith only [hI, hlV, Nat.mul_le_mul_right V he, Nat.mul_le_mul_right E haA,
      Nat.mul_le_mul_right E hV, Nat.zero_le (V*E)]
  have hL4 : 4*(row a*L) ≤ I := by
    linarith only [hI, Nat.mul_le_mul_right L hc, Nat.mul_le_mul_right E hL1,
      Nat.mul_le_mul_right L haA, Nat.mul_le_mul_right L (show 1 ≤ a^2 by nlinarith),
      Nat.zero_le (L*a^2)]
  have hγ : α ≤ h-γ := by
    apply (Nat.pow_le_pow_iff_right pq.one_lt).mp
    have h1 := Nat.le_of_dvd ha0 hA
    have h2 := Nat.le_mul_of_pos_right (row a) he0
    change q^α ≤ I
    omega
  let M := q^(h-γ-α)
  have hM : M*q^α = I := by
    unfold M I
    rw [← pow_add, Nat.sub_add_cancel hγ]
  have hm0 : 0 < M := pow_pos pq.pos _
  have hmx : M*q^α ≤ V*E := by omega
  obtain ⟨U,hu⟩ := hA
  have hma : M*row a = I*U := by rw [hu, ← mul_assoc, hM]
  have heu : 4*(U*E) ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos pq.pos α)
    rw [hu] at hE4
    linarith only [hE4, hM]
  have hlu : 4*(U*L) ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos pq.pos α)
    rw [hu] at hL4
    linarith only [hL4, hM]
  have hEV : U*E*V ≤ 2*M*a^2 := by
    linarith only [congrArg (fun t => t*U) hI, hma, hlu,
      Nat.mul_le_mul_right M haA, Nat.mul_le_mul_right M (show 1 ≤ a^2 by nlinarith),
      Nat.zero_le M]
  by_cases hzero : α = 0
  · subst α
    rw [pow_zero]
    have hh2 : H^2 ≤ V*E := by
      have h3 : H^3 ≤ q^h := by
        rw [hh, ← pow_mul]
        exact Nat.pow_le_pow_right pq.pos (by omega)
      apply Nat.le_of_mul_le_mul_left _ hp
      linarith only [h3, hi, Nat.mul_le_mul_left H (show I ≤ V*E by omega)]
    constructor
    · have hhV : H ≤ V := by
        have h1 : 0 < L := Nat.pos_of_ne_zero (by
          intro hn; rw [hn,mul_zero] at hvL; nlinarith only [hvL,hV,ha])
        exact (Nat.le_mul_of_pos_right _ h1).trans hL1
      have h2 : a*H ≤ V*E := by
        rw [mul_comm]
        exact Nat.mul_le_mul hhV (Nat.le_of_dvd he0 hE)
      simpa using h2.trans (show V*E ≤ 4*V*E by nlinarith)
    · left
      simpa using (show H^2 ≤ 64*V*E^2*a^2 by
        linarith only [hh2, Nat.mul_le_mul_left (V*E) (show 1 ≤ E*a^2 from Nat.mul_pos he0 (pow_pos (by omega) _)),
          Nat.zero_le (V*E^2*a^2)])
  have hcop : a.Coprime q := by
    apply Nat.Coprime.symm
    apply pq.coprime_iff_not_dvd.mpr
    intro had
    have hqA : q ∣ row a := (dvd_pow_self q hzero).trans (show q^α ∣ row a from ⟨U,hu⟩)
    unfold row at hqA
    have hq1 : q ∣ 1 := (Nat.dvd_add_right
      (dvd_add (dvd_pow had (by decide : 2 ≠ 0)) had)).mp hqA
    have := Nat.le_of_dvd (by decide : 0 < 1) hq1
    omega
  let D := M+U*L-U*E
  have hD : D+U*E = M+U*L := Nat.sub_add_cancel (by omega)
  have hd0 : 0 < D := by omega
  have hd1 : D+M*(a^2+a) = U*H*L*E := by
    unfold row at hma
    linarith only [hD, hma, congrArg (fun t => t*U) hI,
      congrArg (fun t => t*(U*E)) hvL]
  have hDa : a ∣ D := by
    apply (Nat.dvd_add_left (dvd_mul_of_dvd_right
      (dvd_add (dvd_pow_self a (by decide : 2 ≠ 0)) (dvd_refl a)) M)).mp
    rw [hd1]
    exact dvd_mul_of_dvd_right hE _
  have hdiv : ∀ P : ℕ, P ∣ M → P ∣ H → P ∣ D := by
    intro P hm hp'
    apply (Nat.dvd_add_left (dvd_mul_of_dvd_left hm (a^2+a))).mp
    rw [hd1]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp' U) L) E
  have hβ : γ ≤ h-γ-α := by
    by_contra! hn
    have hMH : M ∣ H := by rw [hh]; exact pow_dvd_pow q hn.le
    have h1 := Nat.le_of_dvd hd0 ((hcop.pow_right _).mul_dvd_of_dvd_of_dvd
      hDa (hdiv M (dvd_refl M) hMH))
    change a*M ≤ D at h1
    have h2 := Nat.mul_le_mul_right M ha
    omega
  let Y := q^(h-γ-α-γ)
  have hMH : M = Y*H := by unfold M Y; rw [hh, ← pow_add, Nat.sub_add_cancel hβ]
  have hHD := hdiv H (hMH.symm ▸ dvd_mul_left H Y) (dvd_refl H)
  have hcH : a.Coprime H := by rw [hh]; exact hcop.pow_right _
  obtain ⟨n,hn⟩ := hcH.mul_dvd_of_dvd_of_dvd hDa hHD
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hn; omega)
  have hn1 : a*H*n + U*E = M + U*L := by omega
  have hhi : 4*(a*H*n) ≤ 5*M := by omega
  have hhi' : 4*(a*n) ≤ 5*Y := by
    apply Nat.le_of_mul_le_mul_right _ hp
    linarith only [hhi,hMH]
  have hgap := pair_quot_gap pq.pos ha hn0 (show Y = q^(h-γ-α-γ) from rfl)
    (show q^α ∣ row a from ⟨U,hu⟩) hhi'
  constructor
  · have h1 : a*H ≤ 4*M := by
      have := Nat.le_mul_of_pos_right (a*H) hn0
      omega
    linarith only [Nat.mul_le_mul_right (q^α) h1, hmx]
  · exact pair_quot_cost ha hv0 he0 hMH hmx hEV hL1 hn1 hhi hgap

lemma Data.pair_C_cost (d : Data a b c q e s)
    {D V U M G : ℕ} (hq : 7 ≤ q) (hd : 6 ≤ D) (ed : Even D)
    (h3D : 3 ∣ D) (hV : V = D*b^2) (hv : 2 ≤ V) (hz : q^(e+1) = 1+c*V)
    (hγ : (c+1).factorization q ≤ e) (hg : 0 < G)
    (hc16 : 16*a^2 < c) (haC : a ∣ (c+1)/2) (haBC : a^2 ∣ row b*((c+1)/2))
    (hA : row a = q^(row a).factorization q*U)
    (hB : row b = q^(row b).factorization q*M) :
    let H := q^(c+1).factorization q
    let E := (c+1)/H
    H^5*a^12 ≤ q^21*E^2*(V*D^6*U^7*M^7*G^7) := by
  let γ := (c+1).factorization q
  let α := (row a).factorization q
  let β := (row b).factorization q
  let H := q^γ
  let E := (c+1)/H
  have hE : c+1 = H*E := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hp : 0 < H := pow_pos d.pq.pos _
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
  obtain ⟨he,hh,hve,_⟩ := d.geo_inputs hv hz hγ
  change 2 ≤ E at he
  change H ∣ V-1 at hh
  rw [hV] at hh
  have hab := d.ab
  have ha : 11 ≤ a := by
    have := odd_lt_add_two d.oq d.oa d.qa
    have hn : a ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ d.pa)
    obtain ⟨i,hi⟩ := d.oa
    omega
  have hxa : q^α ∣ row a := Nat.ordProj_dvd _ _
  have hrb : q^β ∣ row b := Nat.ordProj_dvd _ _
  have hxa2 := (Nat.le_of_dvd (by unfold row;omega : 0 < row a) hxa).trans (row_bound (by omega)).le
  have hrb2 := (Nat.le_of_dvd (by unfold row;omega : 0 < row b) hrb).trans (row_bound (by omega)).le
  obtain ⟨h0,h1,h2,h3⟩ := pair_basic d.pq hq hd hab d.oa d.ob ed hxa hrb (γ := γ) hh
  have h4 := pair_lift4 d.pq hq hd ed ha hab d.oa hxa hrb (γ := γ) hh
  have hrD := small_common hd (pow_pos d.pb.pos 2)
    (hrb.trans (factor_row d.pb.pos (.inr (rfl : b^2=b^2))).2.2) (γ := γ) hh
  have h5 := pair_lift5 d.pq hq hd ha hxa hrD
  have h6 := pair_lift6 d.pq hq hd h3D ha hxa hrD
  have ho : Odd (e+1) := by obtain ⟨i,hi⟩ := d.even;exact ⟨i,by omega⟩
  have hz' : q^(e+1)=1+(H*E-1)*V := by rw [← hE,Nat.add_sub_cancel,hz]
  have hz₀ : q^(e+1)+V=1+H*E*V := by rw [hz,← hE];ring
  have h4γ := pg_quarter d.pq d.oq ho hv he he2 hcop (show H = q^γ from rfl) hz₀
  have hv6 : 6*b^2 ≤ V := by rw [hV]; exact Nat.mul_le_mul_right _ hd
  obtain ⟨hy,h11⟩ := pair_quot d.pq hq ha hab hv6 (by rw [← hE];omega) haE
    (show H=q^γ from rfl) hxa hz' h4γ
  have hc₁ :
      (a*(q^α)^2 ≤ 64*b^4 ∨ a*(q^β)^4 ≤ 64*b^4 ∨ a^2 ≤ E) ∧
      (a*q^β ≤ 2*b^2 ∨ a^2 ≤ E) := by
    by_cases h : a ∣ row b
    · have hcross := pair_cross d.pq hq ha hab d.pa d.qa hxa hrb h
      have hdiv := ((Nat.coprime_primes d.pa d.pq).mpr d.qa.ne').pow_right β
      have hbr : a*q^β ≤ 2*b^2 := (Nat.le_of_dvd (by unfold row;omega : 0 < row b)
        (hdiv.mul_dvd_of_dvd_of_dvd h hrb)).trans (row_bound (by omega)).le
      exact ⟨hcross.imp id (fun h => Or.inl h), Or.inl hbr⟩
    have ha2 : a^2 ∣ (c+1)/2 :=
      ((d.pa.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_left haBC
    have ha2E := Nat.le_of_dvd (by omega : 0 < E)
      ((haH.pow_left 2).dvd_of_dvd_mul_left (ha2.trans hCH))
    exact ⟨.inr (.inr ha2E), .inr ha2E⟩
  have h9 := pair_geometry d.pq d.oq ho hv he he2 hcop (show H = q^γ from rfl) hz'
  have hb2 : b^2 ∣ q^(e+1)-1 := by
    rw [hz,add_comm,Nat.add_sub_cancel,hV]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hZ : q^(e+1) ≤ V*H*E := by
    rw [hz,mul_assoc,← hE]
    linarith only [hv]
  have hβ : β ≤ e+1 := by
    have hvb : b^2 ≤ V := by rw [hV]; exact Nat.le_mul_of_pos_left _ (by omega)
    have hbc := d.bc
    apply (Nat.pow_le_pow_iff_right d.pq.one_lt).mp
    rw [hz]
    linarith only [hrb2,Nat.mul_le_mul_left c hvb,
      Nat.mul_le_mul_right (b^2) (show 2 ≤ c by omega)]
  have h8 := pair_hill d.b7 d.pq.pos hrb hb2 hβ hZ
  have ha' : a^2 ≤ q^α*U := by change row a = q^α*U at hA;rw [← hA];unfold row;omega
  have hb' : b^2 ≤ q^β*M := by change row b = q^β*M at hB;rw [← hB];unfold row;omega
  apply pair_absorb hq d.pa.pos d.pb.pos hg hV ha' hb'
  have hh3 : H^3 ≤ V*E := by
    apply Nat.le_of_mul_le_mul_left _ hp
    have hle : H^4 ≤ q^(e+1) := by
      unfold H
      rw [← pow_mul,mul_comm γ]
      exact Nat.pow_le_pow_right d.pq.pos h4γ.le
    linarith only [hle,hZ]
  rw [hV] at hy hh3 h8 h9 h11 hve ⊢
  exact PairBudget.pair_cost ha hab hd (pow_pos d.pq.pos _) (pow_pos d.pq.pos _) hp he
    hxa2 hrb2 (Nat.le_of_dvd (by omega : 0 < E) haE) hve hy hh3 h0 h1 h2 h3 h4 h5 h6 h8 h9
    hc₁.1 h11 hc₁.2

lemma Data.with_both_b (d : Data a b c q e s) (hq : 7 ≤ q)
    {r R v : ℕ} (hr : r*R=a^2)
    (hcase : r=a ∨ (r=1 ∧ ((a^2 ∣ row b*sig s ∨ a ∣ sig s) ∨ (3 ∣ q-1 ∧ 16*a^2 < c ∧ a ∣ (c+1)/2 ∧ a^2 ∣ row b*((c+1)/2))))) (hS : sig (q^e)=c*r*b^2*v) :
    Bound a b c q s := by
  let γ := (c+1).factorization q
  let α := (row a).factorization q
  let β := (row b).factorization q
  let H := q^γ
  let E := (c+1)/H
  let U := row a / q^α
  let M := row b / q^β
  let G := sig s/q^(sig s).factorization q
  let D := (q-1)*v
  let V := D*r*b^2
  have ha := d.pa.pos
  have hb := d.pb.pos
  have hA : row a = q^α*U := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hB : row b = q^β*M := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hE : c+1 = H*E := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hu : 0 < U := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hA; unfold row at hA;omega)
  have hm : 0 < M := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hB; unfold row at hB;omega)
  have hg : 0 < G := Nat.pos_of_ne_zero (by
    intro h
    have h1 : sig s = q^(sig s).factorization q*G :=
      (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
    rw [h,mul_zero] at h1
    exact (sig_pos d.ps).ne' h1)
  have hR : R ∣ a^2 := ⟨r,hr.symm.trans (mul_comm _ _)⟩
  have hR0 := Nat.pos_of_dvd_of_pos hR (pow_pos ha 2)
  have hr0 := Nat.pos_of_dvd_of_pos (show r ∣ a^2 from ⟨R,hr.symm⟩) (pow_pos ha 2)
  have hv0 : 0 < v := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hS;exact (sig_pos (pow_pos d.pq.pos e)).ne' hS)
  have hd : 6 ≤ D := le_trans (by omega : 6 ≤ q-1) (Nat.le_mul_of_pos_right _ hv0)
  have heD : Even D := by
    obtain ⟨i,hi⟩ := d.oq
    unfold D
    rw [show q-1=i+i by omega,add_mul]
    exact ⟨i*v,rfl⟩
  have hv : 2 ≤ V := le_trans (by omega : 2 ≤ D)
    ((Nat.le_mul_of_pos_right _ hr0).trans (Nat.le_mul_of_pos_right _ (pow_pos hb _)))
  have hz : q^(e+1) = 1+c*V := by rw [← d.geom,hS];unfold V D;ring
  obtain ⟨hγ,hbal⟩ := d.residual_budget (v := v) hR (by rw [hS,← hr];ring)
  change v*E*U*M*G = 2*s*R at hbal
  obtain ⟨he,hh,hgeo⟩ := d.geo_inputs hv hz hγ
  have hp : 0 < H := pow_pos d.pq.pos _
  have h5 := (geo_bounds hp hv he hgeo).1
  have hcost : D*E*U*M*G ≤ 2*q*s*R := by
    unfold D
    linarith only [congrArg (fun t => (q-1)*t) hbal,
      Nat.mul_le_mul_right (2*s*R) (Nat.sub_le q 1)]
  have hVR : V*R=D*a^2*b^2 := by unfold V; rw [← hr]; ring
  apply absorb_residual hR0 hE hVR hcost
  have hB2 : b^2 ≤ q^β*M := by rw [← hB]; unfold row;omega
  rcases hcase with h|⟨h,hmg⟩
  case inr =>
    have hr' : R = a^2 := by rwa [h,one_mul] at hr
    have hV : V = D*b^2 := by unfold V; rw [h,mul_one]
    change H ∣ V-1 at hh
    rw [hV] at hh
    have hsmall : min H (q^β) ≤ D+b+1 := by
      have hs := no_a_small (by omega : 0 < D) d.ob heD (γ := γ) hh (Nat.ordProj_dvd (row b) q)
      change min H (q^β) ≤ max D b at hs
      omega
    have hmin : min H (q^β) ≤ 3*D^2 := by
      have hdv : H ∣ D*b*b-1 := by rw [mul_assoc,← pow_two]; exact hh
      have hl := min_three (a := b) (b := b) d.pq hq hd (Nat.ordProj_dvd _ _)
        (Nat.ordProj_dvd _ _) (γ := γ) hdv
      change H ≤ 3*D^2 ∨ q^β ≤ 3*D^2 ∨ q^β ≤ 3*D^2 at hl
      omega
    rw [hr',← pow_mul a 2 6]
    rcases hmg with hmg|⟨h3,hc16,haC,haBC⟩
    case inr =>
      exact d.pair_C_cost hq hd heD (dvd_mul_of_dvd_left h3 v) hV hv hz hγ hg hc16 haC haBC hA hB
    rcases hmg with hmg|hat
    · exact no_a_cost ha hb hq hd hu he hm hg hV hB2 (d.clean_rows hmg) hmin hsmall h5
    have hga : a ≤ G := by
      have h1 : a ∣ q^(sig s).factorization q*G := by
        unfold G
        rwa [Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)]
      exact Nat.le_of_dvd hg ((((Nat.coprime_primes d.pa d.pq).mpr d.qa.ne').pow_right _
        ).dvd_of_dvd_mul_left h1)
    have h13 : a^13 ≤ 2*(80*(D*U*M)*E*G)^4 := by
      have hc : c ∣ sig (q^e) := by
        rw [hS]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
      have h1 := d.tail_source_fifth hc d.pa hat
      have h2 : q*s*a^2 ≤ D*U*M*E*G := by
        rw [hr'] at hbal
        unfold D
        linarith only [congrArg (fun t => (q-1)*t) hbal,
          Nat.mul_le_mul_right (s*a^2) (show q ≤ 2*(q-1) by omega)]
      linarith only [Nat.mul_le_mul_right (a^8) h1,
        Nat.mul_le_mul_left (2*80^4) (Nat.pow_le_pow_left h2 4)]
    exact from_a_tail_cost ha d.ab hq hd hu he hm hga hV hB2 h13
      (row_product_loss d.ab d.pq hq hu hm hA hB) hmin hsmall h5
      (geographic_lift d.pq hd (γ := γ) hh hB)

  have hr' : R = a := by
    apply Nat.eq_of_mul_eq_mul_left ha
    rw [h] at hr
    exact hr.trans (pow_two a)
  have hV : V = D*a*b^2 := by unfold V;rw [h]
  change H ∣ V-1 at hh
  rw [hV] at hh
  have hsmall := min_a d.pq hq hd d.oa heD (Nat.ordProj_dvd _ _)
    (Nat.ordProj_dvd _ _) (γ := γ) (i := 1) (by simpa only [pow_one] using hh) hb
  have hmin : min H (min (q^α) (q^β)) ≤ 3*D^2 := by
    have hdB := (factor_row d.pb.pos (r := b^2) (.inr rfl)).2.2
    have hl := min_three d.pq hq hd (Nat.ordProj_dvd (row a) q)
      ((Nat.ordProj_dvd (row b) q).trans hdB) (γ := γ) hh
    change H ≤ 3*D^2 ∨ q^α ≤ 3*D^2 ∨ q^β ≤ 3*D^2 at hl
    omega
  have hA2 : a^2 ≤ q^α*U := by rw [← hA];unfold row;omega
  have habu := row_product_loss d.ab d.pq hq hu hm hA hB
  have ha2 : a^2 ≤ 20*q*D*E*U*M*G := by
    rw [hr'] at hbal
    unfold D
    linarith only [Nat.mul_le_mul_right a d.size_a_all.le,
      congrArg (fun t => (q-1)*q*t) hbal,
      Nat.mul_le_mul_right (q*s*a) (by omega : 1 ≤ 2*(q-1))]
  have hb2 : b^2 ∣ q^(e+1)-1 := by
    rw [hz,add_comm,Nat.add_sub_cancel,hV]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hZ : q^(e+1) ≤ V*H*E := by
    rw [hz,mul_assoc,← hE]
    linarith only [hv]
  have hβ : β ≤ e+1 := by
    have h2 : q^β ≤ row b := (Nat.le_mul_of_pos_right (q^β) hm).trans hB.ge
    have h3 := d.b7
    have h4 := d.bc
    have h5 : b^2 ≤ V := by rw [hV]; exact Nat.le_mul_of_pos_left _ (by positivity)
    apply (Nat.pow_le_pow_iff_right d.pq.one_lt).mp
    unfold row at h2
    rw [hz]
    linarith only [h2,Nat.mul_le_mul_left c h5,
      Nat.mul_le_mul_right (b^2) (show 2 ≤ c by omega),show b ≤ b^2 by nlinarith]
  have hJ := repeated_b_cost (L := D*a) d.b7 d.pq.pos hp hv he hm
    (by positivity) (by linarith only [hV,hv]) hB hb2 hβ hZ hgeo
  rw [hr']
  exact share_a_cost ha d.ab hd hu hm hg hq hV hA2 hB2 habu ha2 hmin hsmall h5 hJ

lemma Data.three_of_a_row (d : Data a b c q e s) (hB : a ∣ row b) :
    3 ∣ q^e*s*a^2*b^2*c := by
  have hi : 3 ∣ a-1 := by
    have heq : sig (b^2) = row b := by
      rw [sig_pp d.pb]
      simp [Finset.sum_range_succ,row]
      ring
    rw [← heq] at hB
    have := d.a5
    exact (prime_index d.pb d.pa (by decide) hB).resolve_left (by omega)
  have h3 : 3 ∣ row a := by
    obtain ⟨k,hk⟩ := hi
    have := d.a5
    exact ⟨3*k^2+3*k+1,by unfold row; rw [show a=3*k+1 by omega];ring⟩
  rw [← d.bal]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 _) _) _

theorem Data.both_b (d : Data a b c q e s)
    (hc : c ∣ sig (q^e)) (hb2 : b^2 ∣ sig (q^e)) : Bound a b c q s := by
  by_contra bad
  have hq := d.large_q bad
  have hs := (((Nat.coprime_primes d.pc d.pb).mpr d.bc.ne').pow_right 2).mul_dvd_of_dvd_of_dvd hc hb2
  have hna : ¬ a ∣ sig (q^e) := by
    intro h
    have hcop := ((Nat.coprime_primes d.pa d.pc).mpr (d.ab.trans d.bc).ne).mul_right
      (((Nat.coprime_primes d.pa d.pb).mpr d.ab.ne).pow_right 2)
    obtain ⟨v,hv⟩ := hcop.mul_dvd_of_dvd_of_dvd h hs
    exact bad (d.with_both_b hq (r := a) (R := a) (v := v) (pow_two a).symm (.inl rfl)
      (by rw [hv];ring))
  obtain ⟨v,hv⟩ := hs
  have hno : ¬ (a^2 ∣ row b*sig s ∨ a ∣ sig s) := by
    intro h
    exact bad (d.with_both_b hq (r := 1) (R := a^2) (v := v) (one_mul _) (.inr ⟨rfl,.inl h⟩)
      (by rw [hv]; ring))
  have hnt : ¬ a ∣ sig s := fun h => hno (.inr h)
  have hA : ¬ a ∣ row a := not_dvd_sq_add_self_add_one d.pa
  have hB : a^2 ∣ row b*((c+1)/2) := by
    apply ((((d.pa.coprime_iff_not_dvd.mpr hna).mul_right (d.pa.coprime_iff_not_dvd.mpr hnt)
      ).mul_right (d.pa.coprime_iff_not_dvd.mpr hA)).pow_left 2).dvd_of_dvd_mul_left
    rw [← mul_assoc, d.bal]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have haC : a ∣ (c+1)/2 := by
    by_contra hn
    exact hno (.inl (dvd_mul_of_dvd_left
      (((d.pa.coprime_iff_not_dvd.mpr hn).pow_left 2).dvd_of_dvd_mul_right hB) _))
  exact bad (d.with_both_b hq (r := 1) (R := a^2) (v := v) (one_mul _)
    (.inr ⟨rfl,.inr ⟨d.q_mod_three bad,d.high_c_square bad,haC,hB⟩⟩) (by rw [hv]; ring))

lemma Data.high_exact (d : Data a b c q e s) :
    q^(e+1) = q^(c+1).factorization q *
      (q * tailQ q s * q^(row a).factorization q * q^(row b).factorization q) := by
  have hq := d.q3
  have ha := d.pa.pos
  have hb := d.pb.pos
  have hc := d.pc.pos
  have hs := d.ps
  have hT := sig_pos d.ps
  have hS := sig_pos (pow_pos d.pq.pos e)
  have hA : 0 < row a := by unfold row; omega
  have hB : 0 < row b := by unfold row; omega
  have hns : ¬ q ∣ sig (q^e) := by
    intro hd
    have h1 : q ∣ sig (q^e)*(q-1)+1 := by rw [d.geom]; exact dvd_pow_self _ (by omega)
    exact d.pq.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left hd _)).mp h1)
  have hn : ¬ q ∣ 2*s*(a^2*b^2*c) := by
    have h2 : q.Coprime 2 := d.pq.coprime_iff_not_dvd.mpr fun h =>
      (show 2 < q by omega).not_ge (Nat.le_of_dvd (by decide) h)
    have hqa := (Nat.coprime_primes d.pq d.pa).mpr d.qa.ne
    have hqb := (Nat.coprime_primes d.pq d.pb).mpr (d.qa.trans d.ab).ne
    have hqc := (Nat.coprime_primes d.pq d.pc).mpr ((d.qa.trans d.ab).trans d.bc).ne
    exact d.pq.coprime_iff_not_dvd.mp ((h2.mul_right d.cop.symm).mul_right
      (((hqa.pow_right 2).mul_right (hqb.pow_right 2)).mul_right hqc))
  have heq := congrArg (fun n : ℕ => n.factorization q) d.full
  rw [show 2*q^e*s*(a^2*b^2*c) = q^e*(2*s*(a^2*b^2*c)) by ring,
    Nat.factorization_mul (Nat.mul_pos hS hT).ne' (by positivity),
    Nat.factorization_mul hS.ne' hT.ne',
    Nat.factorization_mul (Nat.mul_pos hA hB).ne' (by positivity),
    Nat.factorization_mul hA.ne' hB.ne',
    Nat.factorization_mul (pow_pos d.pq.pos e).ne' (by positivity)] at heq
  simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hns,
    Nat.factorization_eq_zero_of_not_dvd hn, Nat.factorization_pow,
    d.pq.factorization, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul] at heq
  unfold tailQ
  rw [← pow_succ', ← pow_add, ← pow_add, ← pow_add]
  congr 1
  omega

lemma pair_cross_lift {a b q α β : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (ha : 0 < a) (hab : a < b) (hA : q^α ∣ row a) (hB : q^β ∣ row b) :
    min (q^β) ((q^α)^2) ≤ 8*a*b := by
  let n := min α β
  let m := min β (α*2)
  have hN := pair_cross_roots pq hq hab
    ((pow_dvd_pow q (show n ≤ α by unfold n;omega)).trans hA)
    ((pow_dvd_pow q (show n ≤ β by unfold n;omega)).trans hB)
  have hB' := (pow_dvd_pow q (show m ≤ β by unfold m;omega)).trans hB
  have hm : min (q^β) ((q^α)^2) ≤ q^m := by
    rw [← pow_mul]
    rcases (show m=β ∨ m=α*2 by unfold m;omega) with h|h <;> rw [h] <;> omega
  have hs : ∀ w : ℕ, q^n ∣ w → q^m ∣ w^2 := by
    intro w hw
    have ht := pow_dvd_pow_of_dvd hw 2
    rw [← pow_mul] at ht
    exact (pow_dvd_pow _ (show m ≤ n*2 by unfold m n;omega)).trans ht
  have hsq : a^2 ≤ a*b := by rw [sq];exact Nat.mul_le_mul_left _ hab.le
  have h1 := Nat.le_mul_of_pos_left b ha
  apply hm.trans
  rcases hN with h|h
  · have hd := Nat.dvd_sub hB' (hs _ h)
    have hi : row b+a^2=(b-a)^2+2*a*b+b+1 := by
      unfold row
      linarith only [congrArg (fun x => x^2) (Nat.sub_add_cancel hab.le),
        congrArg (fun x => 2*a*x) (Nat.sub_add_cancel hab.le)]
    have h2 : (b-a)^2 < row b := by
      linarith only [hi,hsq,Nat.zero_le (a*b),Nat.zero_le b]
    apply (Nat.le_of_dvd (Nat.sub_pos_of_lt h2) hd).trans
    linarith only [hi,Nat.sub_add_cancel h2.le,h1,hab,ha,Nat.zero_le (a^2)]
  · have hd := Nat.dvd_sub (hs _ h) hB'
    have hi : (a+b+1)^2=row b+a^2+2*a*b+2*a+b := by unfold row;ring
    have h2 : row b < (a+b+1)^2 := by
      linarith only [hi,ha,Nat.zero_le (a^2),Nat.zero_le (a*b),Nat.zero_le b]
    apply (Nat.le_of_dvd (Nat.sub_pos_of_lt h2) hd).trans
    linarith only [hi,Nat.sub_add_cancel h2.le,h1,hab,hsq,ha]

namespace PairBudget

variable {u : Exp}
set_option maxHeartbeats 4000000 in
private lemma split_ab_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v2 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨1,1,0,0,1,0,1,0⟩)
    (v4 : cmp u ⟨0,0,1,1,0,0,0,0⟩ ⟨1,1,0,0,1,0,1,0⟩)
    (c0 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩ ∨
      cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩)
    (c1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨9,16,0,0,7,0,2,40⟩ := by
  rcases c0 with v5|v5|v5
  · rcases c1 with v6|v6
    · exact finish 6 ⟨0,0,0,0,0,0,0,155⟩ hu
        (mul (mul (raise 21 v1) (mul (raise 35 v2) (raise 5 v3))) (mul (raise 7 v4) (mul (raise 15 v5) (raise 14 v6)))) (by decide) rfl
    · exact finish 6 ⟨0,0,0,0,0,0,0,155⟩ hu
        (mul (mul (raise 28 v0) (mul (raise 35 v1) (raise 21 v2))) (mul (mul (raise 5 v3) (raise 7 v4)) (mul (raise 15 v5) (raise 14 v6)))) (by decide) rfl
  · rcases c1 with v6|v6
    · exact finish 6 ⟨0,0,0,0,0,0,0,160⟩ hu
        (mul (mul (raise 21 v1) (mul (raise 40 v2) (raise 10 v3))) (mul (raise 2 v4) (mul (raise 15 v5) (raise 4 v6)))) (by decide) rfl
    · exact finish 6 ⟨0,0,0,0,0,0,0,160⟩ hu
        (mul (mul (raise 8 v0) (mul (raise 25 v1) (raise 36 v2))) (mul (mul (raise 10 v3) (raise 2 v4)) (mul (raise 15 v5) (raise 4 v6)))) (by decide) rfl
  · rcases c1 with v6|v6
    · exact finish 6 ⟨30,0,0,0,0,0,0,160⟩ hu
        (mul (mul (raise 6 v1) (mul (raise 25 v2) (raise 10 v3))) (mul (raise 2 v4) (mul (raise 15 v5) (raise 34 v6)))) (by decide) rfl
    · exact finish 6 ⟨0,0,0,0,0,0,0,160⟩ hu
        (mul (mul (raise 38 v0) (mul (raise 40 v1) (raise 21 v2))) (mul (mul (raise 10 v3) (raise 2 v4)) (mul (raise 15 v5) (raise 4 v6)))) (by decide) rfl

set_option maxHeartbeats 900000 in
lemma split_ab {a b X R D H E : ℕ}
    (ha : 11 ≤ a) (hab : a < b) (hd : 6 ≤ D)
    (hx : 0 < X) (hr : 0 < R) (hh : 0 < H) (he : 2 ≤ E)
    (hx2 : X ≤ 2*a^2) (hr2 : R ≤ 2*b^2) (hh3 : H^3 ≤ D*a*b*E)
    (hxr : X*R ≤ D*a*b*E)
    (h0 : H ≤ 2*D^2 ∨ X ≤ 2*D^2 ∨ R ≤ 2*D^2)
    (h1 : X ≤ 2*b ∨ R ≤ 2*b) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*(D*a*b)^7 := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hd0 : 0 < D := by omega
  have he0 : 0 < E := by omega
  have hu : ∀ r, 0 < val ⟨a,b,X,R,D,H,E,2⟩ r := by
    intro r
    simp only [val]
    positivity
  have h := split_ab_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul,
    mul_comm, mul_left_comm, mul_assoc] at h hh3 hx2 hr2 hxr h0 h1
  have hc := h hab.le hx2 hr2 hh3 hxr h0 h1
  rw [show 2^40*a^2*b^9*E^2*(D*a*b)^7 = 2^40*a^9*b^16*E^2*D^7 by ring]
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 4000000 in
private lemma split_b_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v2 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨0,1,0,0,1,0,1,0⟩)
    (v4 : cmp u ⟨8,43,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,20,20,0⟩)
    (c0 : cmp u ⟨1,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩ ∨
      cmp u ⟨2,0,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,0⟩)
    (c1 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩)
    (c2 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    (c3 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,1,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨1,1,0,0,0,0,0,3⟩)
    (c4 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩ ∨
      cmp u ⟨0,0,0,0,0,2,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩ ∨
      cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,0,0,0,2,0,0⟩ ⟨1,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,3⟩)
    (c5 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,4⟩ ∨
      cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨0,0,0,0,4,0,0,4⟩ ∨
      cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,4⟩ ∨
      cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨1,0,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,4⟩)
    (c6 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩ ∨
      cmp u ⟨0,0,0,0,0,2,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,0,0,0,2,0,0⟩ ⟨0,1,0,0,1,0,0,3⟩)
    (c7 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,4⟩ ∨
      cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨0,0,0,0,4,0,0,4⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨0,1,0,0,1,0,0,4⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨2,16,0,0,7,0,2,40⟩ := by
  rcases c0 with v5|v5
  · rcases c1 with v6|v6
    · rcases c4 with v7|v7|v7|v7|v7|v7
      · exact finish 6 ⟨0,2,0,0,2,0,2,126⟩ hu
          (mul (mul (raise 27 v1) (raise 10 v3)) (mul (raise 42 v5) (raise 15 v7))) (by decide) rfl
      · exact finish 142 ⟨0,0,0,0,252,0,0,2705⟩ hu
          (mul (mul (raise 630 v0) (mul (raise 994 v1) (raise 84 v3))) (mul (raise 10 v4) (mul (raise 994 v5) (raise 329 v7)))) (by decide) rfl
      · exact finish 160 ⟨0,0,0,0,182,0,0,3831⟩ hu
          (mul (mul (raise 1442 v0) (mul (raise 1120 v1) (raise 280 v3))) (mul (raise 2 v4) (mul (raise 462 v5) (raise 329 v7)))) (by decide) rfl
      · exact finish 3 ⟨0,1,0,0,1,0,1,48⟩ hu
          (mul (mul (raise 6 v1) (raise 5 v3)) (mul (raise 21 v5) (raise 15 v7))) (by decide) rfl
      · exact finish 12 ⟨0,0,0,0,0,0,0,210⟩ hu
          (mul (mul (raise 109 v0) (mul (raise 84 v1) (raise 4 v3))) (mul (mul v4 (raise 61 v5)) (mul (raise 23 v6) (raise 34 v7)))) (by decide) rfl
      · rcases c5 with v8|v8|v8|v8|v8|v8
        · exact finish 160 ⟨0,0,0,0,0,0,0,3411⟩ hu
            (mul (mul (raise 2030 v0) (mul (raise 1029 v1) (raise 280 v3))) (mul (mul (raise 2 v4) (raise 168 v5)) (mul (raise 476 v7) (raise 91 v8)))) (by decide) rfl
        · exact finish 260 ⟨0,49,0,0,0,0,0,5080⟩ hu
            (mul (mul (raise 1148 v0) (mul (raise 1820 v1) (raise 140 v3))) (mul (raise 19 v4) (mul (raise 1820 v5) (raise 420 v8)))) (by decide) rfl
        · exact finish 80 ⟨0,0,0,0,0,0,0,1933⟩ hu
            (mul (mul (raise 833 v0) (mul (raise 560 v1) (raise 140 v3))) (mul (mul v4 (raise 175 v5)) (mul (raise 56 v7) (raise 91 v8)))) (by decide) rfl
        · exact finish 12 ⟨0,8,0,0,0,0,4,122⟩ hu
            (mul (mul (raise 21 v1) (raise 20 v3)) (mul (raise 82 v5) (mul v7 (raise 63 v8)))) (by decide) rfl
        · exact finish 30 ⟨0,0,0,0,126,0,0,500⟩ hu
            (mul (mul (raise 203 v0) (mul (raise 210 v1) (raise 3 v4))) (mul (raise 203 v5) (mul (raise 7 v6) (raise 70 v8)))) (by decide) rfl
        · exact finish 160 ⟨0,0,0,0,511,0,0,3831⟩ hu
            (mul (mul (raise 2100 v0) (mul (raise 1120 v1) (raise 280 v3))) (mul (raise 2 v4) (mul (raise 133 v5) (raise 329 v8)))) (by decide) rfl
    · rcases c4 with v7|v7|v7|v7|v7|v7
      · exact finish 3 ⟨1,1,0,0,0,0,1,62⟩ hu
          (mul (mul (raise 13 v1) (raise 5 v3)) (mul (raise 21 v5) (raise 8 v7))) (by decide) rfl
      · exact finish 142 ⟨0,0,0,0,252,0,0,2705⟩ hu
          (mul (mul (raise 630 v0) (mul (raise 994 v1) (raise 84 v3))) (mul (raise 10 v4) (mul (raise 994 v5) (raise 329 v7)))) (by decide) rfl
      · exact finish 160 ⟨0,0,0,0,182,0,0,3831⟩ hu
          (mul (mul (raise 1442 v0) (mul (raise 1120 v1) (raise 280 v3))) (mul (raise 2 v4) (mul (raise 462 v5) (raise 329 v7)))) (by decide) rfl
      · exact finish 3 ⟨0,1,0,0,0,0,1,46⟩ hu
          (mul (mul (raise 5 v1) v2) (mul (raise 5 v3) (mul (raise 20 v5) (raise 16 v7)))) (by decide) rfl
      · rcases c5 with v8|v8|v8|v8|v8|v8
        · exact finish 24 ⟨0,0,0,0,0,0,0,351⟩ hu
            (mul (mul (raise 126 v0) (mul (raise 145 v1) (raise 8 v3))) (mul (mul (raise 2 v4) (raise 168 v5)) (mul (raise 68 v7) (raise 23 v8)))) (by decide) rfl
        · exact finish 260 ⟨0,49,0,0,0,0,0,5080⟩ hu
            (mul (mul (raise 1148 v0) (mul (raise 1820 v1) (raise 140 v3))) (mul (raise 19 v4) (mul (raise 1820 v5) (raise 420 v8)))) (by decide) rfl
        · exact finish 128 ⟨0,0,0,0,0,0,0,2999⟩ hu
            (mul (mul (raise 1155 v0) (mul (raise 896 v1) (raise 196 v3))) (mul (mul (raise 3 v4) (raise 413 v5)) (mul (raise 56 v7) (raise 161 v8)))) (by decide) rfl
        · exact finish 3 ⟨0,1,0,0,0,0,1,30⟩ hu
            (mul (mul (raise 5 v1) v2) (mul (raise 5 v3) (mul (raise 20 v5) (raise 16 v8)))) (by decide) rfl
        · exact finish 10 ⟨0,0,0,0,35,0,0,169⟩ hu
            (mul (mul (raise 63 v0) (mul (raise 70 v1) v4)) (mul (raise 70 v5) (mul (raise 7 v6) (raise 21 v8)))) (by decide) rfl
        · exact finish 209 ⟨0,0,0,0,0,0,0,4720⟩ hu
            (mul (mul (raise 1785 v0) (mul (raise 1463 v1) (raise 238 v3))) (mul (mul (raise 9 v4) (raise 854 v5)) (mul (raise 511 v6) (raise 203 v8)))) (by decide) rfl
      · exact finish 69 ⟨0,0,0,0,0,0,0,1500⟩ hu
          (mul (mul (raise 938 v0) (mul (raise 483 v1) (raise 98 v3))) (mul (mul (raise 2 v4) (raise 77 v5)) (mul (raise 91 v6) (raise 203 v7)))) (by decide) rfl
  · rcases c1 with v6|v6
    · rcases c2 with v7|v7
      · exact finish 101 ⟨0,0,0,0,0,0,7,2626⟩ hu
          (mul (mul (raise 105 v1) (mul (raise 441 v2) (raise 175 v3))) (mul v4 (mul (raise 266 v6) (raise 602 v7)))) (by decide) rfl
      · rcases c4 with v8|v8|v8|v8|v8|v8
        · exact finish 3 ⟨0,0,0,0,0,0,0,62⟩ hu
            (mul (mul (raise 18 v0) (mul (raise 13 v1) (raise 4 v2))) (mul (mul (raise 5 v3) v5) (mul (raise 17 v7) (raise 8 v8)))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,0,0,0,37⟩ hu
            (mul (mul (raise 16 v0) (mul (raise 14 v1) (raise 4 v2))) (mul (mul (raise 4 v5) (raise 2 v6)) (mul (raise 8 v7) (raise 5 v8)))) (by decide) rfl
        · exact finish 3 ⟨0,0,0,0,0,0,0,70⟩ hu
            (mul (mul (raise 34 v0) (mul (raise 21 v1) (raise 4 v2))) (mul (mul (raise 5 v3) v5) (mul v7 (raise 8 v8)))) (by decide) rfl
        · exact finish 3 ⟨0,0,0,0,0,0,0,46⟩ hu
            (mul (mul (raise 18 v0) (mul (raise 5 v1) (raise 4 v2))) (mul (mul (raise 5 v3) v5) (mul (raise 17 v7) (raise 16 v8)))) (by decide) rfl
        · exact finish 5 ⟨0,0,0,0,0,0,0,106⟩ hu
            (mul (mul (raise 54 v0) (mul (raise 35 v1) (raise 3 v3))) (mul (mul (raise 7 v5) (raise 12 v6)) (mul (raise 23 v7) (raise 8 v8)))) (by decide) rfl
        · exact finish 3 ⟨0,0,0,0,0,0,0,70⟩ hu
            (mul (mul (raise 42 v0) (mul (raise 21 v1) (raise 5 v3))) (mul (mul v5 (raise 4 v6)) (mul v7 (raise 8 v8)))) (by decide) rfl
    · rcases c2 with v7|v7
      · rcases c3 with v8|v8
        · rcases c6 with v9|v9|v9|v9
          · exact finish 3 ⟨2,0,0,0,0,0,1,54⟩ hu
              (mul (mul (raise 9 v2) (raise 5 v3)) (mul (raise 21 v7) (mul (raise 4 v8) (raise 8 v9)))) (by decide) rfl
          · exact finish 142 ⟨0,0,0,0,252,0,0,1977⟩ hu
              (mul (mul (raise 630 v2) (mul (raise 84 v3) (raise 10 v4))) (mul (raise 994 v7) (mul (raise 364 v8) (raise 329 v9)))) (by decide) rfl
          · exact finish 3 ⟨0,0,0,0,2,0,1,38⟩ hu
              (mul (mul v2 (raise 5 v3)) (mul (raise 21 v7) (mul (raise 6 v8) (raise 14 v9)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,8⟩ hu
              (mul (mul v2 (mul (raise 2 v5) (raise 3 v6))) (mul (raise 7 v7) (mul (raise 6 v8) v9))) (by decide) rfl
        · rcases c6 with v9|v9|v9|v9
          · exact finish 3 ⟨0,0,0,0,4,0,0,58⟩ hu
              (mul (mul (raise 15 v2) (mul (raise 5 v3) v5)) (mul (raise 5 v7) (mul (raise 8 v8) (raise 6 v9)))) (by decide) rfl
          · exact finish 472 ⟨0,0,0,0,980,0,0,7491⟩ hu
              (mul (mul (raise 3304 v2) (mul (raise 238 v3) (raise 22 v4))) (mul (raise 266 v5) (mul (raise 1652 v8) (raise 1043 v9)))) (by decide) rfl
          · exact finish 3 ⟨0,0,0,0,4,0,0,46⟩ hu
              (mul (mul (raise 9 v2) (mul (raise 5 v3) v5)) (mul (raise 5 v7) (mul (raise 8 v8) (raise 12 v9)))) (by decide) rfl
          · rcases c7 with v10|v10|v10|v10
            · exact finish 512 ⟨0,0,0,0,0,0,0,6291⟩ hu
                (mul (mul (raise 3045 v2) (mul (raise 224 v3) (raise 26 v4))) (mul (mul (raise 280 v5) (raise 1792 v8)) (mul (raise 1204 v9) (raise 539 v10)))) (by decide) rfl
            · exact finish 1228 ⟨0,0,0,0,0,0,427,19342⟩ hu
                (mul (mul (raise 8596 v2) (mul (raise 308 v3) (raise 50 v4))) (mul (raise 721 v5) (mul (raise 4298 v8) (raise 2072 v10)))) (by decide) rfl
            · exact finish 8 ⟨0,0,0,0,14,0,0,84⟩ hu
                (mul (mul (raise 29 v2) (mul (raise 10 v3) (raise 6 v5))) (mul (raise 28 v8) (mul (raise 5 v9) (raise 27 v10)))) (by decide) rfl
            · exact finish 64 ⟨0,0,0,0,203,0,0,901⟩ hu
                (mul (mul (raise 448 v2) (mul (raise 5 v4) (raise 28 v5))) (mul (raise 63 v6) (mul (raise 224 v8) (raise 119 v10)))) (by decide) rfl
      · rcases c4 with v8|v8|v8|v8|v8|v8
        · exact finish 3 ⟨0,0,0,0,0,0,0,62⟩ hu
            (mul (mul (raise 18 v0) (mul (raise 13 v1) (raise 4 v2))) (mul (mul (raise 5 v3) v5) (mul (raise 17 v7) (raise 8 v8)))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,4,0,0,37⟩ hu
            (mul (mul (raise 16 v0) (mul (raise 14 v1) (raise 2 v2))) (mul (raise 4 v5) (mul (raise 12 v7) (raise 5 v8)))) (by decide) rfl
        · exact finish 3 ⟨0,0,0,0,0,0,0,70⟩ hu
            (mul (mul (raise 34 v0) (mul (raise 21 v1) (raise 4 v2))) (mul (mul (raise 5 v3) v5) (mul v7 (raise 8 v8)))) (by decide) rfl
        · exact finish 3 ⟨0,0,0,0,0,0,0,46⟩ hu
            (mul (mul (raise 18 v0) (mul (raise 5 v1) (raise 4 v2))) (mul (mul (raise 5 v3) v5) (mul (raise 17 v7) (raise 16 v8)))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,20⟩ hu
            (mul (mul (raise 9 v0) (mul (raise 7 v1) (raise 2 v5))) (mul (raise 3 v6) (mul (raise 7 v7) v8))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,2,0,0,44⟩ hu
            (mul (mul (raise 29 v0) (mul (raise 14 v1) (raise 3 v3))) (mul v5 (mul v6 (raise 7 v8)))) (by decide) rfl

set_option maxHeartbeats 900000 in
lemma split_b {a b X R D H E : ℕ}
    (ha : 11 ≤ a) (hab : a < b) (hd : 6 ≤ D)
    (hx : 0 < X) (hr : 0 < R) (hh : 0 < H) (he : 2 ≤ E)
    (hx2 : X ≤ 2*a^2) (hr2 : R ≤ 2*b^2) (hh3 : H^3 ≤ D*b*E)
    (hxr : a^8*b^43 ≤ (H*E)^20)
    (h0 : a*R ≤ 2*b^2 ∨ a^2 ≤ E)
    (h1 : R ≤ 2*D^2 ∨ H ≤ 2*D^2)
    (h2 : X ≤ 2*b ∨ R ≤ 2*b)
    (h3 : R ≤ 8*a*b ∨ X^2 ≤ 8*a*b)
    (h4 : X ≤ 8*D^2 ∨ H^2 ≤ 8*D^2 ∨ R^2 ≤ 8*D^2 ∨
      X ≤ 8*D*a ∨ H^2 ≤ 8*D*a ∨ R^2 ≤ 8*D*a)
    (h5 : X ≤ 16*D^4 ∨ H^3 ≤ 16*D^4 ∨ R^3 ≤ 16*D^4 ∨
      X ≤ 16*D*a ∨ H^3 ≤ 16*D*a ∨ R^3 ≤ 16*D*a)
    (h6 : R ≤ 8*D^2 ∨ H^2 ≤ 8*D^2 ∨ R ≤ 8*D*b ∨ H^2 ≤ 8*D*b)
    (h7 : R ≤ 16*D^4 ∨ H^3 ≤ 16*D^4 ∨ R ≤ 16*D*b ∨ H^3 ≤ 16*D*b) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*(D*b)^7 := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hd0 : 0 < D := by omega
  have he0 : 0 < E := by omega
  have hu : ∀ r, 0 < val ⟨a,b,X,R,D,H,E,2⟩ r := by
    intro r
    simp only [val]
    positivity
  have h := split_b_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul,
    show (2:ℕ)^3 = 8 by decide, show (2:ℕ)^4 = 16 by decide, mul_pow,
    mul_comm, mul_left_comm, mul_assoc] at h hh3 hx2 hr2 hxr h0 h1 h2 h3 h4 h5 h6 h7
  have hc := h hab.le hx2 hr2 hh3 hxr h0 h1 h2 h3 h4 h5 h6 h7
  rw [show 2^40*a^2*b^9*E^2*(D*b)^7 = 2^40*a^2*b^16*E^2*D^7 by ring]
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

end PairBudget

lemma Data.b_load_floor (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) (ht : b ∣ sig s) :
    a^8*b^43 ≤ (c+1)^20 := by
  have hq := d.large_q bad
  have hconst : 2*80^4 ≤ q^12 :=
    (show 2*80^4 ≤ 7^12 by decide).trans (Nat.pow_le_pow_left hq _)
  have hb : b^5 ≤ q^16*s^4 := by
    linarith only [d.tail_source_fifth hc d.pb ht,
      Nat.mul_le_mul_right (q^4*s^4) hconst]
  unfold Bound at bad
  calc
    a^8*b^43 = (a^8*b^8)*(b^5)^7 := by ring
    _ ≤ (a^8*b^8)*(q^16*s^4)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 7)
    _ ≤ c^20 := by
      linarith only [Nat.pow_le_pow_left (le_of_not_gt bad) 4,
        Nat.zero_le (a^8*b^8*q^112*s^28)]
    _ ≤ (c+1)^20 := Nat.pow_le_pow_left (Nat.le_succ c) _

lemma split_absorb {a b c q s H E V X R : ℕ} (hq : 7 ≤ q) (hb : 0 < b)
    (hp : 0 < H) (hv : 0 < V) (he : 0 < E) (hc : c+1 = H*E)
    (hst : b*V*E ≤ 4*q*s*X*R)
    (hcost : H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*V^7) : Bound a b c q s := by
  have hconst : 4^7*2^40 ≤ 2^7*q^21 :=
    (show 4^7*2^40 ≤ 2^7*7^21 by decide).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _))
  unfold Bound
  refine lt_of_lt_of_le (Nat.pow_lt_pow_left (show c < H*E by omega) (by decide : 5 ≠ 0)) ?_
  apply Nat.le_of_mul_le_mul_left _ (show 0 < H*b^7*V^7*E^2 by positivity)
  linarith only [Nat.mul_le_mul_left (H^6) (Nat.pow_le_pow_left hst 7),
    Nat.mul_le_mul_left (H*(4*q*s)^7) hcost,
    Nat.mul_le_mul_right (H*b^9*V^7*E^2*a^2*q^7*s^7) hconst]

/- A copy of b from the high row and another from the other outside rows. -/
set_option maxHeartbeats 1400000 in
theorem Data.split_b (d : Data a b c q e s) (hc : c ∣ sig (q^e))
    (hb : b ∣ sig (q^e)) (ht : b ∣ sig s) : Bound a b c q s := by
  by_contra bad
  have hq := d.large_q bad
  have h3 := d.q_mod_three bad
  have hab := d.ab
  have ha : 11 ≤ a := by
    have := odd_lt_add_two d.oq d.oa d.qa
    have hn : a ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ d.pa)
    obtain ⟨i,hi⟩ := d.oa
    omega
  obtain ⟨v,hS⟩ := ((Nat.coprime_primes d.pc d.pb).mpr d.bc.ne').mul_dvd_of_dvd_of_dvd hc hb
  have hv0 : 0 < v := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hS;exact (sig_pos (pow_pos d.pq.pos e)).ne' hS)
  let D := (q-1)*v
  let V := D*b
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
  have hx : 0 < X := pow_pos d.pq.pos _
  have hr : 0 < R := pow_pos d.pq.pos _
  have hxa : q^α ∣ row a := Nat.ordProj_dvd _ _
  have hrb : q^β ∣ row b := Nat.ordProj_dvd _ _
  have hx2 := (Nat.le_of_dvd (by unfold row;omega : 0 < row a) hxa).trans (row_bound (by omega)).le
  have hr2 := (Nat.le_of_dvd (by unfold row;omega : 0 < row b) hrb).trans (row_bound (by omega)).le
  have hd : 6 ≤ D := le_trans (by omega : 6 ≤ q-1) (Nat.le_mul_of_pos_right _ hv0)
  have hv : 2 ≤ V := le_trans (by omega : 2 ≤ D) (Nat.le_mul_of_pos_right _ d.pb.pos)
  have hz : q^(e+1) = 1+c*V := by rw [← d.geom,hS];unfold V D;ring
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
  have hbt := ((Nat.coprime_primes d.pb d.pq).mpr (d.qa.trans hab).ne').pow_right
    ((sig s).factorization q)
  have htq : b*tailQ q s ≤ 2*s := (Nat.le_of_dvd (sig_pos d.ps)
    (hbt.mul_dvd_of_dvd_of_dvd ht (Nat.ordProj_dvd _ _))).trans d.size_sig.le
  have hst : b*V*E ≤ 4*q*s*X*R := by
    have hu := Nat.mul_le_mul_left b hy.2
    unfold Y at hu
    linarith only [hu,Nat.mul_le_mul_right (2*q*X*R) htq]
  have hxR : X ≤ 2*b ∨ R ≤ 2*b := by
    let n := min α β
    have h1 := (pow_dvd_pow q (show n ≤ α by unfold n;omega)).trans hxa
    have h2 := (pow_dvd_pow q (show n ≤ β by unfold n;omega)).trans hrb
    have hl := common_row_sum hab d.pq hq h1 h2
    unfold X R
    rcases (show n=α ∨ n=β by unfold n;omega) with h|h <;> rw [h] at hl <;> omega
  apply bad
  apply split_absorb hq d.pb.pos hp (by omega : 0 < V) (by omega : 0 < E) hE hst
  by_cases h : a ∣ v
  · obtain ⟨w,hw⟩ := h
    have hw0 : 0 < w := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hw;omega)
    let F := (q-1)*w
    have hf : 6 ≤ F := le_trans (by omega : 6 ≤ q-1) (Nat.le_mul_of_pos_right _ hw0)
    have hV : V = F*a*b := by unfold V D F; rw [hw];ring
    have hxr : X*R ≤ V*E := le_trans
      (show X*R ≤ Y by
        unfold Y
        rw [mul_assoc (q * tailQ q s)]
        exact Nat.le_mul_of_pos_left _ d.weight_pos) hy.1
    rw [hV] at hh hh3 hxr ⊢
    have hm := high_common d.pq hq hf d.pa.pos hab hxa hrb hh
    exact PairBudget.split_ab ha hab hf hx hr hp he hx2 hr2 hh3 hxr
      (by simpa only [min_le_iff] using hm) hxR
  have h0 : a*R ≤ 2*b^2 ∨ a^2 ≤ E := by
    by_cases hB : a ∣ row b
    · have hdiv := ((Nat.coprime_primes d.pa d.pq).mpr d.qa.ne').pow_right β
      exact .inl ((Nat.le_of_dvd (by unfold row;omega : 0 < row b)
        (hdiv.mul_dvd_of_dvd_of_dvd hB hrb)).trans (row_bound (by omega)).le)
    have hna : ¬ a ∣ sig (q^e) := by
      rw [hS]
      exact (d.pa.coprime_iff_not_dvd.mp (((Nat.coprime_primes d.pa d.pc).mpr
        (hab.trans d.bc).ne).mul_right ((Nat.coprime_primes d.pa d.pb).mpr hab.ne)
        |>.mul_right (d.pa.coprime_iff_not_dvd.mpr h)))
    have hnt : ¬ a ∣ sig s := fun h => bad (d.both_tail hc h ht)
    have hA : ¬ a ∣ row a := not_dvd_sq_add_self_add_one d.pa
    have haC : a^2 ∣ (c+1)/2 := by
      apply (((((d.pa.coprime_iff_not_dvd.mpr hna).mul_right (d.pa.coprime_iff_not_dvd.mpr hnt)
        ).mul_right (d.pa.coprime_iff_not_dvd.mpr hA)).mul_right
        (d.pa.coprime_iff_not_dvd.mpr hB)).pow_left 2).dvd_of_dvd_mul_left
      rw [d.bal]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    have haH := ((Nat.coprime_primes d.pa d.pq).mpr d.qa.ne').pow_right γ
    have hCH : (c+1)/2 ∣ H*E := by
      rw [← hE]
      exact Nat.div_dvd_of_dvd (by obtain ⟨i,hi⟩ := d.oc;exact ⟨i+1,by omega⟩)
    exact .inr (Nat.le_of_dvd (by omega : 0 < E)
      ((haH.pow_left 2).dvd_of_dvd_mul_left (haC.trans hCH)))
  have hd3 : 3 ∣ D := dvd_mul_of_dvd_left h3 v
  have hrD := small_common hd d.pb.pos hrb (γ := γ) hh
  have h1 : R ≤ 2*D^2 ∨ H ≤ 2*D^2 := by
    have hu := (Nat.le_of_dvd (by unfold row;omega : 0 < row D) hrD).trans (row_bound (by omega)).le
    unfold H R
    rcases (show min γ β = γ ∨ min γ β = β by omega) with h|h <;> rw [h] at hu <;> omega
  have h3' := pair_cross_lift d.pq hq d.pa.pos hab hxa hrb
  have h4 := pair_lift5 d.pq hq hd ha hxa hrD
  have h5 := pair_lift6 d.pq hq hd hd3 ha hxa hrD
  have h6 := pair_lift5 d.pq hq hd (by omega : 11 ≤ b) hrb hrD
  have h7 := pair_lift6 d.pq hq hd hd3 (by omega : 11 ≤ b) hrb hrD
  have hlow := d.b_load_floor bad hc ht
  rw [hE] at hlow
  refine PairBudget.split_b ha hab hd hx hr hp he hx2 hr2 hh3 hlow h0 h1 hxR
    (min_le_iff.mp h3') h4 h5 ?_ ?_
  · rcases h6 with h|h|h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inl ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inl ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans h)))
  · rcases h7 with h|h|h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inl ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inl ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans h)))

end RedBOneOutsideHighValuationAux
