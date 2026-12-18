import Conjectures.OddPerfect.RedBOneOutsideHighValuation.ACDigits
import Mathlib.Tactic.FieldSimp

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace TailAC

namespace Cost

structure Exp where
  c : ℕ
  x : ℕ
  l : ℕ
  u : ℕ
  y : ℕ
  w : ℕ
  t : ℕ

structure Bases where
  x : ℚ
  l : ℚ
  u : ℚ
  y : ℚ
  w : ℚ
  t : ℚ

def val (v : Bases) (p : Exp) : ℚ :=
  2^p.c*v.x^p.x*v.l^p.l*v.u^p.u*v.y^p.y*v.w^p.w*v.t^p.t

def add (p q : Exp) : Exp :=
  ⟨p.c+q.c,p.x+q.x,p.l+q.l,p.u+q.u,p.y+q.y,p.w+q.w,p.t+q.t⟩

def scale (n : ℕ) (p : Exp) : Exp :=
  ⟨p.c*n,p.x*n,p.l*n,p.u*n,p.y*n,p.w*n,p.t*n⟩

def ok (v : Bases) : Prop := ∀ p, 1 ≤ val v p
def cmp (v : Bases) (p q : Exp) : Prop := val v p ≤ val v q
def rep (v : Bases) (z : ℚ) (p q : Exp) : Prop := z=val v p / val v q

variable {v : Bases} {p q i j : Exp} {a b : ℚ}

lemma val_add (v : Bases) (p q : Exp) : val v (add p q)=val v p*val v q := by
  simp only [val,add,pow_add]
  ring

lemma val_scale (v : Bases) (p : Exp) (n : ℕ) : val v (scale n p)=(val v p)^n := by
  simp only [val,scale,pow_mul,mul_pow]

lemma ok.pos (h : ok v) (p : Exp) : 0 < val v p := lt_of_lt_of_le zero_lt_one (h p)

lemma combine (hv : ok v) (h : cmp v p q) (g : cmp v i j) :
    cmp v (add p i) (add q j) := by
  unfold cmp
  rw [val_add,val_add]
  exact mul_le_mul h g (hv.pos i).le (hv.pos q).le

lemma raiseCost (hv : ok v) (n : ℕ) (h : cmp v p q) : cmp v (scale n p) (scale n q) := by
  unfold cmp
  rw [val_scale,val_scale]
  exact pow_le_pow_left₀ (hv.pos p).le h n

lemma finish (d : ℕ) (ex : Exp) (hv : ok v) (h : cmp v i j) (hd : 0 < d)
    (he : add (scale d q) i=add (add (scale d p) j) ex) : cmp v p q := by
  have h1 := congrArg (val v) he
  simp only [val_add,val_scale] at h1
  have h2 : (val v p)^d ≤ (val v q)^d := by
    apply le_of_mul_le_mul_right _ (hv.pos i)
    rw [h1]
    have h3 := mul_le_mul_of_nonneg_left h (pow_nonneg (hv.pos p).le d)
    have h4 := mul_le_mul_of_nonneg_left (hv ex) (mul_nonneg (pow_nonneg (hv.pos p).le d) (hv.pos j).le)
    rw [mul_one] at h4
    exact h3.trans h4
  exact le_of_not_gt (fun hq => (pow_lt_pow_left₀ hq (hv.pos q).le hd.ne').not_ge h2)

lemma rep.mul (ha : rep v a p q) (hb : rep v b i j) :
    rep v (a*b) (add p i) (add q j) := by
  unfold rep at *
  rw [ha,hb,val_add,val_add]
  exact div_mul_div_comm _ _ _ _

lemma rep.div (ha : rep v a p q) (hb : rep v b i j) :
    rep v (a/b) (add p j) (add q i) := by
  unfold rep at *
  rw [ha,hb,val_add,val_add]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

lemma rep.pow (n : ℕ) (ha : rep v a p q) : rep v (a^n) (scale n p) (scale n q) := by
  unfold rep at *
  rw [ha,val_scale,val_scale,div_pow]

lemma rep.le (hv : ok v) (ha : rep v a p q) (hb : rep v b i j) (h : a ≤ b) :
    cmp v (add p j) (add i q) := by
  unfold rep at ha hb
  unfold cmp
  rw [val_add,val_add]
  rw [ha,hb] at h
  exact (div_le_div_iff₀ (hv.pos q) (hv.pos j)).mp h

lemma sel_max (P : ℚ → Prop) {a b : ℚ} (h : P (max a b)) : P a ∨ P b := by
  rcases le_total a b with e|e
  · rw [max_eq_right e] at h
    exact .inr h
  · rw [max_eq_left e] at h
    exact .inl h

lemma sel_min (P : ℚ → Prop) {a b : ℚ} (h : P (min a b)) : P a ∨ P b := by
  rcases le_total a b with e|e
  · rw [min_eq_left e] at h
    exact .inl h
  · rw [min_eq_right e] at h
    exact .inr h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma cert (hv : ok v)
    (v0 : cmp v ⟨1,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,1,0⟩)
    (v1 : cmp v ⟨0,0,0,0,1,0,0⟩ ⟨2,0,1,0,0,0,0⟩)
    (v2 : cmp v ⟨0,1,0,0,0,0,0⟩ ⟨3,0,1,0,2,0,0⟩)
    (v3 : cmp v ⟨0,0,0,1,0,0,0⟩ ⟨3,0,2,0,0,0,0⟩)
    (v4 : cmp v ⟨0,1,0,0,0,0,0⟩ ⟨6,0,0,2,1,0,0⟩)
    (c0 : cmp v ⟨0,1,0,1,0,0,0⟩ ⟨10,0,1,0,0,0,0⟩ ∨
      cmp v ⟨0,1,1,0,0,0,0⟩ ⟨10,0,0,3,0,2,0⟩ ∨
      cmp v ⟨0,1,0,0,0,0,0⟩ ⟨10,0,0,1,2,1,0⟩ ∨
      cmp v ⟨0,1,0,1,0,0,1⟩ ⟨10,0,2,0,0,0,0⟩ ∨
      cmp v ⟨0,1,0,0,0,0,1⟩ ⟨10,0,0,3,0,2,0⟩ ∨
      cmp v ⟨0,1,0,0,0,0,1⟩ ⟨10,0,1,1,2,1,0⟩)
    (c1 : cmp v ⟨0,1,0,1,0,0,1⟩ ⟨14,0,2,0,0,0,0⟩ ∨
      cmp v ⟨0,1,0,0,0,0,1⟩ ⟨14,0,0,3,0,2,0⟩ ∨
      cmp v ⟨0,1,0,0,0,0,1⟩ ⟨14,0,1,1,2,1,0⟩ ∨
      cmp v ⟨0,0,0,0,2,0,1⟩ ⟨14,0,2,0,0,0,0⟩)
    (c2 : cmp v ⟨0,0,0,0,3,0,1⟩ ⟨16,0,3,0,0,0,0⟩ ∨
      cmp v ⟨0,1,0,1,0,0,1⟩ ⟨16,0,3,0,1,0,0⟩ ∨
      cmp v ⟨0,1,0,0,0,0,1⟩ ⟨16,0,2,1,0,1,0⟩)
    (c3 : cmp v ⟨0,0,0,0,5,0,1⟩ ⟨32,0,3,0,0,0,0⟩ ∨
      cmp v ⟨0,1,0,1,0,0,1⟩ ⟨32,0,3,0,1,0,0⟩ ∨
      cmp v ⟨0,1,0,0,0,0,1⟩ ⟨32,0,2,1,0,1,0⟩ ∨
      cmp v ⟨0,2,0,0,0,0,1⟩ ⟨32,0,2,0,4,1,0⟩)
    (c4 : cmp v ⟨0,0,0,0,1,0,0⟩ ⟨16,0,0,0,0,0,0⟩ ∨
      cmp v ⟨0,1,0,1,0,0,0⟩ ⟨16,0,0,0,2,0,0⟩ ∨
      cmp v ⟨0,1,2,0,0,0,0⟩ ⟨16,0,0,3,2,2,0⟩ ∨
      cmp v ⟨0,1,1,0,0,0,0⟩ ⟨16,0,0,1,4,1,0⟩ ∨
      cmp v ⟨0,1,0,0,1,0,1⟩ ⟨16,0,3,0,0,0,0⟩ ∨
      cmp v ⟨0,2,0,1,0,0,1⟩ ⟨16,0,3,0,2,0,0⟩ ∨
      cmp v ⟨0,2,0,0,0,0,1⟩ ⟨16,0,1,3,2,2,0⟩ ∨
      cmp v ⟨0,2,0,0,0,0,1⟩ ⟨16,0,2,1,4,1,0⟩)
    (c5 : cmp v ⟨0,0,0,0,2,0,0⟩ ⟨24,0,0,0,0,0,0⟩ ∨
      cmp v ⟨0,1,1,0,0,0,0⟩ ⟨24,0,0,1,3,1,0⟩ ∨
      cmp v ⟨0,1,0,1,0,0,0⟩ ⟨24,0,0,0,1,0,0⟩ ∨
      cmp v ⟨0,1,0,0,2,0,2⟩ ⟨24,0,5,0,0,0,0⟩ ∨
      cmp v ⟨0,2,0,0,0,0,2⟩ ⟨24,0,4,1,3,1,0⟩ ∨
      cmp v ⟨0,2,0,1,0,0,2⟩ ⟨24,0,5,0,1,0,0⟩ ∨
      cmp v ⟨0,0,0,0,2,0,1⟩ ⟨24,0,2,0,0,0,0⟩ ∨
      cmp v ⟨0,1,0,0,0,0,1⟩ ⟨24,0,1,1,3,1,0⟩ ∨
      cmp v ⟨0,1,0,1,0,0,1⟩ ⟨24,0,2,0,1,0,0⟩)
    (c6 : cmp v ⟨0,1,0,1,0,0,0⟩ ⟨9,0,1,0,0,0,0⟩ ∨
      cmp v ⟨0,1,1,0,0,0,0⟩ ⟨9,0,0,3,0,2,0⟩ ∨
      cmp v ⟨0,0,0,0,2,0,0⟩ ⟨9,0,1,0,0,0,0⟩ ∨
      cmp v ⟨0,1,0,0,1,0,0⟩ ⟨9,0,0,1,0,1,0⟩)
    (c7 : cmp v ⟨0,1,0,1,0,0,1⟩ ⟨14,0,2,0,0,0,0⟩ ∨
      cmp v ⟨0,1,0,0,0,0,1⟩ ⟨14,0,0,3,0,2,0⟩ ∨
      cmp v ⟨0,0,0,0,1,0,1⟩ ⟨14,0,2,0,0,0,0⟩ ∨
      cmp v ⟨0,1,0,0,0,0,1⟩ ⟨14,0,1,1,1,1,0⟩)
    (c8 : cmp v ⟨0,0,2,0,0,0,0⟩ ⟨0,0,0,0,0,0,1⟩ ∨
      cmp v ⟨0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1⟩ ∨
      cmp v ⟨0,0,0,2,4,0,0⟩ ⟨2,0,1,0,0,1,1⟩) :
    cmp v ⟨0,2,0,0,0,0,0⟩ ⟨42,0,2,1,0,5,0⟩ := by
  rcases c8 with z0|z0|z0
  · rcases c2 with z1|z1|z1
    · rcases c1 with z2|z2|z2|z2
      · exact finish 8 ⟨215,0,0,0,0,0,0⟩ hv
            (combine hv (combine hv (raiseCost hv 40 v0) (combine hv (raiseCost hv 13 v1) (raiseCost hv 3 v2))) (combine hv (raiseCost hv 7 v4) (combine hv (raiseCost hv 6 z0) (raiseCost hv 6 z2)))) (by decide) rfl
      · rcases c3 with z3|z3|z3|z3
        · exact finish 6 ⟨108,0,0,0,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 26 v0) (combine hv (raiseCost hv 10 v2) (raiseCost hv 8 z0))) (combine hv (raiseCost hv 5 z1) (combine hv (raiseCost hv 2 z2) z3))) (by decide) rfl
        · exact finish 14 ⟨240,0,0,0,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 60 v0) (combine hv (raiseCost hv 22 v2) (raiseCost hv 21 z0))) (combine hv (raiseCost hv 15 z1) (combine hv (raiseCost hv 5 z2) z3))) (by decide) rfl
        · exact finish 4 ⟨57,0,0,0,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 17 v0) (combine hv (raiseCost hv 6 v2) (raiseCost hv 6 z0))) (combine hv (raiseCost hv 4 z1) (combine hv z2 z3))) (by decide) rfl
        · exact finish 18 ⟨313,0,0,0,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 77 v0) (combine hv (raiseCost hv 28 v2) (raiseCost hv 27 z0))) (combine hv (raiseCost hv 20 z1) (combine hv (raiseCost hv 6 z2) z3))) (by decide) rfl
      · exact finish 4 ⟨57,0,0,0,0,0,0⟩ hv
            (combine hv (combine hv (raiseCost hv 18 v0) (combine hv (raiseCost hv 5 v2) v4)) (combine hv (raiseCost hv 7 z0) (combine hv (raiseCost hv 5 z1) (raiseCost hv 2 z2)))) (by decide) rfl
      · exact finish 2 ⟨35,0,0,0,0,0,0⟩ hv
            (combine hv (combine hv (raiseCost hv 10 v0) (combine hv (raiseCost hv 3 v2) v4)) (combine hv (raiseCost hv 3 z0) (combine hv z1 (raiseCost hv 2 z2)))) (by decide) rfl
    · rcases c7 with z2|z2|z2|z2
      · exact finish 8 ⟨215,0,0,0,0,0,0⟩ hv
            (combine hv (combine hv (raiseCost hv 40 v0) (combine hv (raiseCost hv 13 v1) (raiseCost hv 3 v2))) (combine hv (raiseCost hv 7 v4) (combine hv (raiseCost hv 6 z0) (raiseCost hv 6 z2)))) (by decide) rfl
      · exact finish 8 ⟨142,0,0,0,0,0,0⟩ hv
            (combine hv (combine hv (raiseCost hv 30 v0) (combine hv (raiseCost hv 15 v1) (raiseCost hv 4 v2))) (combine hv (raiseCost hv 12 z0) (combine hv (raiseCost hv 7 z1) (raiseCost hv 5 z2)))) (by decide) rfl
      · exact finish 1 ⟨9,0,0,0,0,0,0⟩ hv
            (combine hv (combine hv (raiseCost hv 5 v0) (combine hv v1 v4)) (combine hv (raiseCost hv 2 z0) (combine hv z1 z2))) (by decide) rfl
      · exact finish 4 ⟨71,0,0,0,0,0,0⟩ hv
            (combine hv (combine hv (raiseCost hv 15 v0) (combine hv (raiseCost hv 10 v1) (raiseCost hv 2 v2))) (combine hv (raiseCost hv 6 z0) (combine hv z1 (raiseCost hv 5 z2)))) (by decide) rfl
    · exact finish 1 ⟨10,0,0,0,0,0,0⟩ hv
          (combine hv (combine hv (raiseCost hv 3 v0) v3) (combine hv (raiseCost hv 2 z0) (raiseCost hv 2 z1))) (by decide) rfl
  · rcases c2 with z1|z1|z1
    · rcases c3 with z2|z2|z2|z2
      · rcases c0 with z3|z3|z3|z3|z3|z3
        · exact finish 5 ⟨146,0,0,0,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 25 v0) (combine hv v2 (raiseCost hv 4 v4))) (combine hv (raiseCost hv 2 z0) (combine hv (raiseCost hv 2 z1) (raiseCost hv 3 z3)))) (by decide) rfl
        · rcases c4 with z4|z4|z4|z4|z4|z4|z4|z4
          · exact finish 3 ⟨37,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 13 v0) (combine hv (raiseCost hv 4 v2) z0)) (combine hv z2 (combine hv z3 (raiseCost hv 3 z4)))) (by decide) rfl
          · exact finish 29 ⟨708,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 119 v0) (combine hv (raiseCost hv 17 v2) (raiseCost hv 18 z0))) (combine hv (raiseCost hv 18 z1) (combine hv (raiseCost hv 13 z3) (raiseCost hv 10 z4)))) (by decide) rfl
          · rcases c1 with z5|z5|z5|z5
            · exact finish 1 ⟨33,0,0,2,0,0,0⟩ hv
                  (combine hv (raiseCost hv 5 v0) (combine hv z0 z5)) (by decide) rfl
            · rcases c5 with z6|z6|z6|z6|z6|z6|z6|z6|z6
              · exact finish 6 ⟨144,0,0,0,0,0,0⟩ hv
                    (combine hv (combine hv (raiseCost hv 26 v0) (combine hv (raiseCost hv 6 v2) (raiseCost hv 4 z0))) (combine hv (raiseCost hv 2 z2) (combine hv (raiseCost hv 2 z5) z6))) (by decide) rfl
              · exact finish 7 ⟨158,0,0,0,0,0,0⟩ hv
                    (combine hv (combine hv (raiseCost hv 30 v0) (combine hv (raiseCost hv 6 v2) (raiseCost hv 5 z0))) (combine hv (raiseCost hv 3 z2) (combine hv (raiseCost hv 2 z5) z6))) (by decide) rfl
              · exact finish 13 ⟨363,0,0,0,0,0,0⟩ hv
                    (combine hv (combine hv (raiseCost hv 55 v0) (combine hv (raiseCost hv 8 v2) (raiseCost hv 11 z0))) (combine hv (raiseCost hv 6 z1) (combine hv (raiseCost hv 5 z5) (raiseCost hv 2 z6)))) (by decide) rfl
              · exact finish 3 ⟨98,0,0,0,0,0,0⟩ hv
                    (combine hv (combine hv (raiseCost hv 13 v0) v2) (combine hv (raiseCost hv 3 z0) (combine hv z5 z6))) (by decide) rfl
              · exact finish 18 ⟨520,0,0,0,0,0,0⟩ hv
                    (combine hv (combine hv (raiseCost hv 76 v0) (combine hv (raiseCost hv 20 z0) z1)) (combine hv (raiseCost hv 3 z2) (combine hv (raiseCost hv 4 z5) (raiseCost hv 6 z6)))) (by decide) rfl
              · exact finish 3 ⟨99,0,0,1,0,0,0⟩ hv
                    (combine hv (combine hv (raiseCost hv 13 v0) v1) (combine hv (raiseCost hv 3 z0) (combine hv z5 z6))) (by decide) rfl
              · exact finish 3 ⟨71,0,0,0,0,0,0⟩ hv
                    (combine hv (combine hv (raiseCost hv 13 v0) (raiseCost hv 2 v2)) (combine hv (raiseCost hv 3 z0) (combine hv z5 (raiseCost hv 2 z6)))) (by decide) rfl
              · exact finish 5 ⟨99,0,0,0,0,0,0⟩ hv
                    (combine hv (combine hv (raiseCost hv 21 v0) (combine hv (raiseCost hv 2 v2) (raiseCost hv 5 z0))) (combine hv (raiseCost hv 2 z2) (combine hv z5 (raiseCost hv 2 z6)))) (by decide) rfl
              · exact finish 18 ⟨523,0,0,0,0,0,0⟩ hv
                    (combine hv (combine hv (raiseCost hv 76 v0) (combine hv (raiseCost hv 9 v2) (raiseCost hv 17 z0))) (combine hv (raiseCost hv 7 z1) (combine hv (raiseCost hv 7 z5) (raiseCost hv 3 z6)))) (by decide) rfl
            · exact finish 22 ⟨594,0,0,0,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 90 v0) (combine hv (raiseCost hv 26 z0) (raiseCost hv 9 z1))) (combine hv z2 (combine hv (raiseCost hv 2 z3) (raiseCost hv 16 z5)))) (by decide) rfl
            · exact finish 3 ⟨75,0,0,0,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 13 v0) (raiseCost hv 2 v2)) (combine hv (raiseCost hv 3 z0) (combine hv z4 (raiseCost hv 3 z5)))) (by decide) rfl
          · exact finish 6 ⟨79,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 25 v0) (combine hv (raiseCost hv 4 v2) (raiseCost hv 4 z0))) (combine hv (raiseCost hv 4 z2) (combine hv z3 (raiseCost hv 3 z4)))) (by decide) rfl
          · exact finish 3 ⟨94,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 13 v0) v2) (combine hv (raiseCost hv 2 z0) (combine hv z3 (raiseCost hv 2 z4)))) (by decide) rfl
          · exact finish 2 ⟨62,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 8 v0) (raiseCost hv 2 v1)) (combine hv z0 (combine hv z3 z4))) (by decide) rfl
          · rcases c5 with z5|z5|z5|z5|z5|z5|z5|z5|z5
            · exact finish 6 ⟨146,0,0,0,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 26 v0) (combine hv (raiseCost hv 4 v2) (raiseCost hv 4 z0))) (combine hv (raiseCost hv 2 z2) (combine hv (raiseCost hv 2 z4) z5))) (by decide) rfl
            · exact finish 7 ⟨160,0,0,0,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 30 v0) (combine hv (raiseCost hv 4 v2) (raiseCost hv 5 z0))) (combine hv (raiseCost hv 3 z2) (combine hv (raiseCost hv 2 z4) z5))) (by decide) rfl
            · exact finish 13 ⟨368,0,0,0,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 55 v0) (combine hv (raiseCost hv 3 v2) (raiseCost hv 11 z0))) (combine hv (raiseCost hv 6 z1) (combine hv (raiseCost hv 5 z4) (raiseCost hv 2 z5)))) (by decide) rfl
            · exact finish 3 ⟨99,0,0,0,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 13 v0) (raiseCost hv 3 z0)) (combine hv z4 z5)) (by decide) rfl
            · exact finish 4 ⟨113,0,0,0,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 17 v0) (raiseCost hv 4 z0)) (combine hv z2 (combine hv z4 z5))) (by decide) rfl
            · exact finish 21 ⟨673,0,0,0,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 89 v0) (combine hv v1 (raiseCost hv 20 z0))) (combine hv (raiseCost hv 6 z1) (combine hv (raiseCost hv 8 z4) (raiseCost hv 3 z5)))) (by decide) rfl
            · exact finish 3 ⟨72,0,0,0,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 13 v0) v2) (combine hv (raiseCost hv 3 z0) (combine hv z4 (raiseCost hv 2 z5)))) (by decide) rfl
            · exact finish 5 ⟨100,0,0,0,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 21 v0) (combine hv v2 (raiseCost hv 5 z0))) (combine hv (raiseCost hv 2 z2) (combine hv z4 (raiseCost hv 2 z5)))) (by decide) rfl
            · exact finish 18 ⟨530,0,0,0,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 76 v0) (combine hv (raiseCost hv 2 v2) (raiseCost hv 17 z0))) (combine hv (raiseCost hv 7 z1) (combine hv (raiseCost hv 7 z4) (raiseCost hv 3 z5)))) (by decide) rfl
          · exact finish 34 ⟨854,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 142 v0) (combine hv (raiseCost hv 30 z0) (raiseCost hv 3 z1))) (combine hv (raiseCost hv 11 z2) (combine hv (raiseCost hv 6 z3) (raiseCost hv 16 z4)))) (by decide) rfl
        · rcases c1 with z4|z4|z4|z4
          · exact finish 1 ⟨33,0,0,2,0,0,0⟩ hv
                (combine hv (raiseCost hv 5 v0) (combine hv z0 z4)) (by decide) rfl
          · rcases c5 with z5|z5|z5|z5|z5|z5|z5|z5|z5
            · exact finish 6 ⟨144,0,0,0,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 26 v0) (combine hv (raiseCost hv 6 v2) (raiseCost hv 4 z0))) (combine hv (raiseCost hv 2 z2) (combine hv (raiseCost hv 2 z4) z5))) (by decide) rfl
            · exact finish 7 ⟨158,0,0,0,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 30 v0) (combine hv (raiseCost hv 6 v2) (raiseCost hv 5 z0))) (combine hv (raiseCost hv 3 z2) (combine hv (raiseCost hv 2 z4) z5))) (by decide) rfl
            · exact finish 13 ⟨363,0,0,0,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 55 v0) (combine hv (raiseCost hv 8 v2) (raiseCost hv 11 z0))) (combine hv (raiseCost hv 6 z1) (combine hv (raiseCost hv 5 z4) (raiseCost hv 2 z5)))) (by decide) rfl
            · exact finish 3 ⟨98,0,0,0,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 13 v0) v2) (combine hv (raiseCost hv 3 z0) (combine hv z4 z5))) (by decide) rfl
            · exact finish 18 ⟨520,0,0,0,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 76 v0) (combine hv (raiseCost hv 20 z0) z1)) (combine hv (raiseCost hv 3 z2) (combine hv (raiseCost hv 4 z4) (raiseCost hv 6 z5)))) (by decide) rfl
            · exact finish 3 ⟨99,0,0,1,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 13 v0) v1) (combine hv (raiseCost hv 3 z0) (combine hv z4 z5))) (by decide) rfl
            · exact finish 3 ⟨71,0,0,0,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 13 v0) (raiseCost hv 2 v2)) (combine hv (raiseCost hv 3 z0) (combine hv z4 (raiseCost hv 2 z5)))) (by decide) rfl
            · exact finish 5 ⟨99,0,0,0,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 21 v0) (combine hv (raiseCost hv 2 v2) (raiseCost hv 5 z0))) (combine hv (raiseCost hv 2 z2) (combine hv z4 (raiseCost hv 2 z5)))) (by decide) rfl
            · exact finish 18 ⟨523,0,0,0,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 76 v0) (combine hv (raiseCost hv 9 v2) (raiseCost hv 17 z0))) (combine hv (raiseCost hv 7 z1) (combine hv (raiseCost hv 7 z4) (raiseCost hv 3 z5)))) (by decide) rfl
          · exact finish 7 ⟨184,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 30 v0) (combine hv v4 (raiseCost hv 8 z0))) (combine hv (raiseCost hv 2 z1) (combine hv z2 (raiseCost hv 5 z4)))) (by decide) rfl
          · exact finish 1 ⟨22,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 4 v0) z0) (combine hv z3 z4)) (by decide) rfl
        · exact finish 1 ⟨37,0,0,2,0,0,0⟩ hv
              (combine hv (raiseCost hv 5 v0) (combine hv z0 z3)) (by decide) rfl
        · rcases c5 with z4|z4|z4|z4|z4|z4|z4|z4|z4
          · exact finish 6 ⟨152,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 26 v0) (combine hv (raiseCost hv 6 v2) (raiseCost hv 4 z0))) (combine hv (raiseCost hv 2 z2) (combine hv (raiseCost hv 2 z3) z4))) (by decide) rfl
          · exact finish 7 ⟨166,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 30 v0) (combine hv (raiseCost hv 6 v2) (raiseCost hv 5 z0))) (combine hv (raiseCost hv 3 z2) (combine hv (raiseCost hv 2 z3) z4))) (by decide) rfl
          · exact finish 13 ⟨383,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 55 v0) (combine hv (raiseCost hv 8 v2) (raiseCost hv 11 z0))) (combine hv (raiseCost hv 6 z1) (combine hv (raiseCost hv 5 z3) (raiseCost hv 2 z4)))) (by decide) rfl
          · exact finish 3 ⟨102,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 13 v0) v2) (combine hv (raiseCost hv 3 z0) (combine hv z3 z4))) (by decide) rfl
          · exact finish 18 ⟨536,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 76 v0) (combine hv (raiseCost hv 20 z0) z1)) (combine hv (raiseCost hv 3 z2) (combine hv (raiseCost hv 4 z3) (raiseCost hv 6 z4)))) (by decide) rfl
          · exact finish 7 ⟨241,0,2,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 29 v0) (raiseCost hv 2 v1)) (combine hv (raiseCost hv 7 z0) (combine hv (raiseCost hv 3 z3) (raiseCost hv 2 z4)))) (by decide) rfl
          · exact finish 3 ⟨75,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 13 v0) (raiseCost hv 2 v2)) (combine hv (raiseCost hv 3 z0) (combine hv z3 (raiseCost hv 2 z4)))) (by decide) rfl
          · exact finish 5 ⟨103,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 21 v0) (combine hv (raiseCost hv 2 v2) (raiseCost hv 5 z0))) (combine hv (raiseCost hv 2 z2) (combine hv z3 (raiseCost hv 2 z4)))) (by decide) rfl
          · exact finish 18 ⟨551,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 76 v0) (combine hv (raiseCost hv 9 v2) (raiseCost hv 17 z0))) (combine hv (raiseCost hv 7 z1) (combine hv (raiseCost hv 7 z3) (raiseCost hv 3 z4)))) (by decide) rfl
        · exact finish 7 ⟨204,0,0,0,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 30 v0) (combine hv v4 (raiseCost hv 8 z0))) (combine hv (raiseCost hv 2 z1) (combine hv z2 (raiseCost hv 5 z3)))) (by decide) rfl
      · rcases c1 with z3|z3|z3|z3
        · exact finish 1 ⟨33,0,0,2,0,0,0⟩ hv
              (combine hv (raiseCost hv 5 v0) (combine hv z0 z3)) (by decide) rfl
        · exact finish 7 ⟨179,0,0,0,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 29 v0) (combine hv (raiseCost hv 2 v2) (raiseCost hv 7 z0))) (combine hv (raiseCost hv 2 z1) (combine hv (raiseCost hv 2 z2) (raiseCost hv 3 z3)))) (by decide) rfl
        · rcases c6 with z4|z4|z4|z4
          · exact finish 1 ⟨30,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 5 v0) v1) (combine hv v4 z4)) (by decide) rfl
          · exact finish 3 ⟨67,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 12 v0) (combine hv (raiseCost hv 3 z0) z1)) (combine hv z2 (combine hv z3 z4))) (by decide) rfl
          · exact finish 1 ⟨23,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 4 v0) z0) (combine hv z3 z4)) (by decide) rfl
          · exact finish 1 ⟨32,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 4 v0) v1) (combine hv v2 z4)) (by decide) rfl
        · rcases c0 with z4|z4|z4|z4|z4|z4
          · exact finish 3 ⟨88,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 15 v0) (combine hv v2 (raiseCost hv 2 v4))) (combine hv (raiseCost hv 2 z0) (combine hv (raiseCost hv 2 z3) z4))) (by decide) rfl
          · exact finish 7 ⟨164,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 29 v0) (combine hv (raiseCost hv 3 v2) (raiseCost hv 6 z0))) (combine hv (raiseCost hv 2 z2) (combine hv (raiseCost hv 4 z3) (raiseCost hv 3 z4)))) (by decide) rfl
          · exact finish 1 ⟨22,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 4 v0) z0) (combine hv z3 z4)) (by decide) rfl
          · exact finish 1 ⟨37,0,0,2,0,0,0⟩ hv
                (combine hv (raiseCost hv 5 v0) (combine hv z0 z4)) (by decide) rfl
          · exact finish 3 ⟨95,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 13 v0) (raiseCost hv 2 v2)) (combine hv (raiseCost hv 3 z0) (combine hv (raiseCost hv 2 z3) z4))) (by decide) rfl
          · exact finish 5 ⟨152,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 22 v0) (combine hv v1 v4)) (combine hv (raiseCost hv 6 z0) (combine hv (raiseCost hv 3 z3) (raiseCost hv 3 z4)))) (by decide) rfl
      · exact finish 1 ⟨14,0,0,0,0,0,0⟩ hv
            (combine hv (raiseCost hv 4 v0) (combine hv z0 z2)) (by decide) rfl
      · rcases c1 with z3|z3|z3|z3
        · exact finish 1 ⟨33,0,0,2,0,0,0⟩ hv
              (combine hv (raiseCost hv 5 v0) (combine hv z0 z3)) (by decide) rfl
        · exact finish 9 ⟨239,0,0,0,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 37 v0) (combine hv (raiseCost hv 2 v2) (raiseCost hv 9 z0))) (combine hv (raiseCost hv 4 z1) (combine hv (raiseCost hv 2 z2) (raiseCost hv 3 z3)))) (by decide) rfl
        · rcases c6 with z4|z4|z4|z4
          · exact finish 1 ⟨30,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 5 v0) v1) (combine hv v4 z4)) (by decide) rfl
          · exact finish 4 ⟨97,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 16 v0) (combine hv (raiseCost hv 4 z0) (raiseCost hv 2 z1))) (combine hv z2 (combine hv z3 z4))) (by decide) rfl
          · exact finish 1 ⟨23,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 4 v0) z0) (combine hv z3 z4)) (by decide) rfl
          · exact finish 1 ⟨32,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 4 v0) v1) (combine hv v2 z4)) (by decide) rfl
        · exact finish 4 ⟨101,0,0,0,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 19 v0) (raiseCost hv 2 v4)) (combine hv (raiseCost hv 4 z0) (combine hv z2 (raiseCost hv 3 z3)))) (by decide) rfl
    · rcases c6 with z2|z2|z2|z2
      · exact finish 1 ⟨30,0,0,0,0,0,0⟩ hv
            (combine hv (combine hv (raiseCost hv 5 v0) v1) (combine hv v4 z2)) (by decide) rfl
      · rcases c7 with z3|z3|z3|z3
        · exact finish 1 ⟨33,0,0,2,0,0,0⟩ hv
              (combine hv (raiseCost hv 5 v0) (combine hv z0 z3)) (by decide) rfl
        · exact finish 2 ⟨60,0,0,0,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 8 v0) v1) (combine hv (raiseCost hv 2 z0) (combine hv z1 z3))) (by decide) rfl
        · exact finish 2 ⟨53,0,0,0,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 8 v0) (raiseCost hv 2 z0)) (combine hv z1 (combine hv z2 z3))) (by decide) rfl
        · exact finish 1 ⟨30,0,0,0,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 4 v0) v1) (combine hv z0 z3)) (by decide) rfl
      · rcases c1 with z3|z3|z3|z3
        · exact finish 1 ⟨33,0,0,2,0,0,0⟩ hv
              (combine hv (raiseCost hv 5 v0) (combine hv z0 z3)) (by decide) rfl
        · exact finish 2 ⟨60,0,0,0,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 8 v0) v1) (combine hv (raiseCost hv 2 z0) (combine hv z1 z3))) (by decide) rfl
        · exact finish 1 ⟨23,0,0,0,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 4 v0) z0) (combine hv z2 z3)) (by decide) rfl
        · rcases c0 with z4|z4|z4|z4|z4|z4
          · exact finish 3 ⟨88,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 15 v0) (combine hv v2 (raiseCost hv 2 v4))) (combine hv (raiseCost hv 2 z0) (combine hv (raiseCost hv 2 z3) z4))) (by decide) rfl
          · exact finish 7 ⟨196,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 29 v0) (combine hv (raiseCost hv 3 v2) (raiseCost hv 6 z0))) (combine hv (raiseCost hv 2 z1) (combine hv (raiseCost hv 4 z3) (raiseCost hv 3 z4)))) (by decide) rfl
          · exact finish 1 ⟨22,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 4 v0) z0) (combine hv z3 z4)) (by decide) rfl
          · exact finish 1 ⟨37,0,0,2,0,0,0⟩ hv
                (combine hv (raiseCost hv 5 v0) (combine hv z0 z4)) (by decide) rfl
          · exact finish 2 ⟨64,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 8 v0) v1) (combine hv (raiseCost hv 2 z0) (combine hv z1 z4))) (by decide) rfl
          · exact finish 5 ⟨152,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 22 v0) (combine hv v1 v4)) (combine hv (raiseCost hv 6 z0) (combine hv (raiseCost hv 3 z3) (raiseCost hv 3 z4)))) (by decide) rfl
      · exact finish 1 ⟨32,0,0,0,0,0,0⟩ hv
            (combine hv (combine hv (raiseCost hv 4 v0) v1) (combine hv v2 z2)) (by decide) rfl
    · exact finish 1 ⟨30,0,0,0,0,0,0⟩ hv
          (combine hv (raiseCost hv 4 v0) (combine hv z0 z1)) (by decide) rfl
  · rcases c2 with z1|z1|z1
    · rcases c3 with z2|z2|z2|z2
      · rcases c0 with z3|z3|z3|z3|z3|z3
        · exact finish 1 ⟨29,0,0,0,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 5 v0) v1) (combine hv v4 z3)) (by decide) rfl
        · rcases c1 with z4|z4|z4|z4
          · exact finish 7 ⟨217,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 32 v0) (combine hv (raiseCost hv 2 v1) (raiseCost hv 3 v2))) (combine hv (raiseCost hv 8 v4) (combine hv (raiseCost hv 3 z0) (raiseCost hv 3 z4)))) (by decide) rfl
          · exact finish 5 ⟨152,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 16 v0) (combine hv v1 (raiseCost hv 6 v2))) (combine hv v4 (combine hv (raiseCost hv 3 z0) (raiseCost hv 3 z4)))) (by decide) rfl
          · exact finish 19 ⟨514,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 68 v0) (combine hv (raiseCost hv 8 v2) (raiseCost hv 17 v4))) (combine hv (raiseCost hv 14 z0) (combine hv z1 (raiseCost hv 13 z4)))) (by decide) rfl
          · rcases c4 with z5|z5|z5|z5|z5|z5|z5|z5
            · exact finish 5 ⟨112,0,0,0,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 17 v0) (combine hv (raiseCost hv 7 v2) (raiseCost hv 2 z0))) (combine hv (raiseCost hv 3 z3) (combine hv (raiseCost hv 2 z4) (raiseCost hv 2 z5)))) (by decide) rfl
            · exact finish 20 ⟨537,0,0,0,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 65 v0) (combine hv (raiseCost hv 26 v2) (raiseCost hv 9 z0))) (combine hv (raiseCost hv 13 z3) (combine hv (raiseCost hv 9 z4) z5))) (by decide) rfl
            · exact finish 6 ⟨153,0,0,0,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 19 v0) (combine hv (raiseCost hv 8 v2) (raiseCost hv 3 z0))) (combine hv (raiseCost hv 3 z3) (combine hv (raiseCost hv 3 z4) z5))) (by decide) rfl
            · exact finish 8 ⟨201,0,0,0,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 25 v0) (combine hv (raiseCost hv 10 v2) (raiseCost hv 4 z0))) (combine hv (raiseCost hv 5 z3) (combine hv (raiseCost hv 4 z4) z5))) (by decide) rfl
            · exact finish 5 ⟨146,0,0,0,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 17 v0) (raiseCost hv 5 v2)) (combine hv (raiseCost hv 2 z0) (combine hv (raiseCost hv 3 z3) (raiseCost hv 2 z5)))) (by decide) rfl
            · exact finish 2 ⟨63,0,0,1,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 9 v0) (raiseCost hv 2 v4)) (combine hv z0 z5)) (by decide) rfl
            · exact finish 3 ⟨93,0,0,1,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 9 v0) (raiseCost hv 2 v2)) (combine hv (raiseCost hv 2 z0) (raiseCost hv 2 z5))) (by decide) rfl
            · exact finish 23 ⟨638,0,0,0,0,0,0⟩ hv
                  (combine hv (combine hv (raiseCost hv 82 v0) (combine hv (raiseCost hv 18 v4) (raiseCost hv 16 z0))) (combine hv (raiseCost hv 2 z3) (combine hv (raiseCost hv 3 z4) (raiseCost hv 13 z5)))) (by decide) rfl
        · exact finish 7 ⟨91,0,0,0,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 21 v0) (combine hv (raiseCost hv 2 v2) v4)) (combine hv (raiseCost hv 3 z0) (combine hv (raiseCost hv 3 z2) (raiseCost hv 11 z3)))) (by decide) rfl
        · exact finish 2 ⟨66,0,0,1,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 9 v0) v2) (combine hv (raiseCost hv 2 v4) (combine hv z0 z3))) (by decide) rfl
        · exact finish 3 ⟨99,0,0,1,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 9 v0) (raiseCost hv 4 v2)) (combine hv (raiseCost hv 2 z0) (raiseCost hv 2 z3))) (by decide) rfl
        · exact finish 8 ⟨239,0,0,0,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 28 v0) (combine hv v1 (raiseCost hv 3 v2))) (combine hv (raiseCost hv 7 v4) (combine hv (raiseCost hv 6 z0) (raiseCost hv 6 z3)))) (by decide) rfl
      · rcases c0 with z3|z3|z3|z3|z3|z3
        · exact finish 1 ⟨29,0,0,0,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 5 v0) v1) (combine hv v4 z3)) (by decide) rfl
        · exact finish 31 ⟨668,0,0,0,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 95 v0) (combine hv (raiseCost hv 29 v2) (raiseCost hv 14 z0))) (combine hv (raiseCost hv 4 z1) (combine hv (raiseCost hv 10 z2) (raiseCost hv 23 z3)))) (by decide) rfl
        · rcases c1 with z4|z4|z4|z4
          · exact finish 7 ⟨217,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 32 v0) (combine hv (raiseCost hv 2 v1) (raiseCost hv 3 v2))) (combine hv (raiseCost hv 8 v4) (combine hv (raiseCost hv 3 z0) (raiseCost hv 3 z4)))) (by decide) rfl
          · exact finish 5 ⟨152,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 16 v0) (combine hv v1 (raiseCost hv 6 v2))) (combine hv v4 (combine hv (raiseCost hv 3 z0) (raiseCost hv 3 z4)))) (by decide) rfl
          · exact finish 19 ⟨514,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 68 v0) (combine hv (raiseCost hv 8 v2) (raiseCost hv 17 v4))) (combine hv (raiseCost hv 14 z0) (combine hv z1 (raiseCost hv 13 z4)))) (by decide) rfl
          · exact finish 5 ⟨92,0,0,0,0,0,0⟩ hv
                (combine hv (combine hv (raiseCost hv 15 v0) (combine hv v2 (raiseCost hv 2 v4))) (combine hv (raiseCost hv 3 z0) (combine hv (raiseCost hv 7 z3) (raiseCost hv 3 z4)))) (by decide) rfl
        · exact finish 2 ⟨66,0,0,1,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 9 v0) v2) (combine hv (raiseCost hv 2 v4) (combine hv z0 z3))) (by decide) rfl
        · exact finish 3 ⟨99,0,0,1,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 9 v0) (raiseCost hv 4 v2)) (combine hv (raiseCost hv 2 z0) (raiseCost hv 2 z3))) (by decide) rfl
        · exact finish 8 ⟨239,0,0,0,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 28 v0) (combine hv v1 (raiseCost hv 3 v2))) (combine hv (raiseCost hv 7 v4) (combine hv (raiseCost hv 6 z0) (raiseCost hv 6 z3)))) (by decide) rfl
      · rcases c0 with z3|z3|z3|z3|z3|z3
        · exact finish 1 ⟨29,0,0,0,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 5 v0) v1) (combine hv v4 z3)) (by decide) rfl
        · exact finish 2 ⟨40,0,0,0,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 6 v0) (raiseCost hv 2 v2)) (combine hv z0 (combine hv z2 z3))) (by decide) rfl
        · exact finish 5 ⟨68,0,0,0,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 15 v0) (combine hv v2 (raiseCost hv 2 v4))) (combine hv (raiseCost hv 3 z0) (combine hv (raiseCost hv 3 z2) (raiseCost hv 4 z3)))) (by decide) rfl
        · exact finish 2 ⟨66,0,0,1,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 9 v0) v2) (combine hv (raiseCost hv 2 v4) (combine hv z0 z3))) (by decide) rfl
        · exact finish 3 ⟨99,0,0,1,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 9 v0) (raiseCost hv 4 v2)) (combine hv (raiseCost hv 2 z0) (raiseCost hv 2 z3))) (by decide) rfl
        · exact finish 8 ⟨239,0,0,0,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 28 v0) (combine hv v1 (raiseCost hv 3 v2))) (combine hv (raiseCost hv 7 v4) (combine hv (raiseCost hv 6 z0) (raiseCost hv 6 z3)))) (by decide) rfl
      · exact finish 30 ⟨646,0,0,0,0,0,0⟩ hv
            (combine hv (combine hv (raiseCost hv 119 v0) (combine hv v2 (raiseCost hv 33 v4))) (combine hv (raiseCost hv 18 z0) (combine hv (raiseCost hv 5 z1) (raiseCost hv 13 z2)))) (by decide) rfl
    · rcases c0 with z2|z2|z2|z2|z2|z2
      · exact finish 1 ⟨29,0,0,0,0,0,0⟩ hv
            (combine hv (combine hv (raiseCost hv 5 v0) v1) (combine hv v4 z2)) (by decide) rfl
      · exact finish 2 ⟨54,0,0,0,0,0,0⟩ hv
            (combine hv (combine hv (raiseCost hv 7 v0) (combine hv v2 v4)) (combine hv z0 (combine hv z1 z2))) (by decide) rfl
      · rcases c1 with z3|z3|z3|z3
        · exact finish 2 ⟨62,0,0,1,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 9 v0) v2) (combine hv (raiseCost hv 2 v4) (combine hv z0 z3))) (by decide) rfl
        · exact finish 5 ⟨152,0,0,0,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 16 v0) (combine hv v1 (raiseCost hv 6 v2))) (combine hv v4 (combine hv (raiseCost hv 3 z0) (raiseCost hv 3 z3)))) (by decide) rfl
        · exact finish 7 ⟨190,0,0,0,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 26 v0) (combine hv (raiseCost hv 2 v2) (raiseCost hv 7 v4))) (combine hv (raiseCost hv 5 z0) (combine hv z1 (raiseCost hv 4 z3)))) (by decide) rfl
        · exact finish 5 ⟨98,0,0,0,0,0,0⟩ hv
              (combine hv (combine hv (raiseCost hv 16 v0) (combine hv (raiseCost hv 3 v4) (raiseCost hv 3 z0))) (combine hv z1 (combine hv (raiseCost hv 6 z2) (raiseCost hv 2 z3)))) (by decide) rfl
      · exact finish 2 ⟨66,0,0,1,0,0,0⟩ hv
            (combine hv (combine hv (raiseCost hv 9 v0) v2) (combine hv (raiseCost hv 2 v4) (combine hv z0 z2))) (by decide) rfl
      · exact finish 3 ⟨99,0,0,1,0,0,0⟩ hv
            (combine hv (combine hv (raiseCost hv 9 v0) (raiseCost hv 4 v2)) (combine hv (raiseCost hv 2 z0) (raiseCost hv 2 z2))) (by decide) rfl
      · exact finish 8 ⟨239,0,0,0,0,0,0⟩ hv
            (combine hv (combine hv (raiseCost hv 28 v0) (combine hv v1 (raiseCost hv 3 v2))) (combine hv (raiseCost hv 7 v4) (combine hv (raiseCost hv 6 z0) (raiseCost hv 6 z2)))) (by decide) rfl
    · rcases c0 with z2|z2|z2|z2|z2|z2
      · exact finish 7 ⟨204,0,0,0,0,0,0⟩ hv
            (combine hv (combine hv (raiseCost hv 29 v0) (combine hv (raiseCost hv 3 v2) (raiseCost hv 6 v4))) (combine hv (raiseCost hv 3 z0) (combine hv (raiseCost hv 3 z1) (raiseCost hv 2 z2)))) (by decide) rfl
      · exact finish 2 ⟨56,0,0,0,0,0,0⟩ hv
            (combine hv (combine hv (raiseCost hv 6 v0) (raiseCost hv 2 v2)) (combine hv z0 (combine hv z1 z2))) (by decide) rfl
      · exact finish 5 ⟨116,0,0,0,0,0,0⟩ hv
            (combine hv (combine hv (raiseCost hv 15 v0) (combine hv v2 (raiseCost hv 2 v4))) (combine hv (raiseCost hv 3 z0) (combine hv (raiseCost hv 3 z1) (raiseCost hv 4 z2)))) (by decide) rfl
      · exact finish 2 ⟨66,0,0,1,0,0,0⟩ hv
            (combine hv (combine hv (raiseCost hv 9 v0) v2) (combine hv (raiseCost hv 2 v4) (combine hv z0 z2))) (by decide) rfl
      · exact finish 3 ⟨99,0,0,1,0,0,0⟩ hv
            (combine hv (combine hv (raiseCost hv 9 v0) (raiseCost hv 4 v2)) (combine hv (raiseCost hv 2 z0) (raiseCost hv 2 z2))) (by decide) rfl
      · exact finish 8 ⟨239,0,0,0,0,0,0⟩ hv
            (combine hv (combine hv (raiseCost hv 28 v0) (combine hv v1 (raiseCost hv 3 v2))) (combine hv (raiseCost hv 7 v4) (combine hv (raiseCost hv 6 z0) (raiseCost hv 6 z2)))) (by decide) rfl

end Cost

end TailAC

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace TailAC

lemma scaled_rows {t r w e N P : ℚ}
    (ht : 0 < t) (ht1 : 128*t ≤ 1) (hr : 0 < r) (hr1 : 1024*r ≤ 1)
    (he : 0 < e) (her : e ≤ r)
    (hw : 0 ≤ w) (hw1 : 1024*w ≤ 1)
    (heq : e=t*(1+e+e^2)*r)
    (hn : N=(1+e+e^2)+t*(1+e+e^2)^2+(2+e)*(1+e+e^2)*r+e*(1+e+e^2)*(1+w))
    (hp : P=2+e+t*(1+e+e^2)*(1+w)+(1+e)*t+t^2*(1+e+e^2)*(1+e)) :
    0 ≤ N-(1+t) ∧ N-(1+t) ≤ 3*r ∧ N ≤ 33/32 ∧
    0 ≤ P-(2+2*t+t^2) ∧ P-(2+2*t+t^2) ≤ 2*t*(r+w) ∧ P ≤ 33/16 := by
  let C := 1+e+e^2
  have hc : 1 ≤ C := by unfold C;nlinarith only [he,sq_nonneg e]
  have hc' : C-1 ≤ 2*e := by unfold C;nlinarith only [he,her,hr1]
  have hc1 : C ≤ 33/32 := by linarith only [hc',her,hr1]
  have het : e ≤ 33/32*(t*r) := by
    change e=t*C*r at heq
    linarith only [heq,mul_le_mul_of_nonneg_right hc1 (show 0 ≤ t*r by positivity)]
  have he1 : e ≤ r/64 := by linarith only [het,mul_le_mul_of_nonneg_right ht1 hr.le,hr]
  have he2 : e ≤ 1/32 := by linarith only [her,hr1]
  have hn0 : N-(1+t) = (C-1)*(1+t*(C+1))+(2+e)*C*r+e*C*(1+w) := by
    unfold C;rw [hn];ring
  have hn1 : 0 ≤ N-(1+t) := by
    rw [hn0]
    have hc0 : 0 ≤ C-1 := by linarith only [hc]
    have hc2 : 0 < C := by linarith only [hc]
    positivity
  have hnr : N-(1+t) ≤ 3*r := by
    have hh : 1+t*(C+1) ≤ 2 := by nlinarith only [ht,ht1,hc1]
    have hhr : (2+e)*C ≤ 5/2 := by nlinarith only [he,he2,hc,hc1]
    have hhw : C*(1+w) ≤ 4 := by nlinarith only [hc,hc1,hw,hw1]
    linarith only [hn0,he1,hr,mul_le_mul hc' hh (by nlinarith only [ht,hc]) (by positivity),
      mul_le_mul_of_nonneg_right hhr hr.le,mul_le_mul_of_nonneg_left hhw he.le]
  have hp0 : P-(2+2*t+t^2) =
      e*(1+t*(2+e)+t^2*(1+e+C))+t*C*w := by unfold C;rw [hp];ring
  have hp1 : 0 ≤ P-(2+2*t+t^2) := by
    rw [hp0]
    have hc2 : 0 < C := by linarith only [hc]
    positivity
  have hpr : P-(2+2*t+t^2) ≤ 2*t*(r+w) := by
    have h1 : t^2 ≤ t := by nlinarith only [ht,ht1]
    have h2 : 1+t*(2+e)+t^2*(1+e+C) ≤ 3/2 := by
      linarith only [h1,ht1,mul_le_mul_of_nonneg_left he2 ht.le,
        mul_le_mul_of_nonneg_left he2 (sq_nonneg t),
        mul_le_mul_of_nonneg_left hc1 (sq_nonneg t)]
    linarith only [hp0,het,mul_le_mul_of_nonneg_left h2 he.le,
      mul_le_mul_of_nonneg_right hc1 (show 0 ≤ t*w by positivity),
      mul_nonneg ht.le hr.le,mul_nonneg ht.le hw]
  refine ⟨hn1,hnr,by linarith only [hnr,ht1,hr1],hp1,hpr,?_⟩
  nlinarith only [ht,ht1,hr1,hw1,hpr]

end TailAC

namespace TailAC

lemma scaled_polynomials {t r w N P J F : ℚ} (ht : 0 < t) (ht1 : 128*t ≤ 1)
    (hr : 0 < r) (hw : 0 ≤ w)
    (hn : 0 ≤ N-(1+t)) (hnr : N-(1+t) ≤ 3*r) (hn1 : N ≤ 33/32)
    (hp : 0 ≤ P-(2+2*t+t^2)) (hpr : P-(2+2*t+t^2) ≤ 2*t*(r+w)) (hp1 : P ≤ 33/16)
    (hj : J=N*P-2-4*N*t+N^2*t^2) (hf : F=(P-t)*(N*(P-2*t)-2)-t*(N*t+2)^2) :
    0 ≤ J-t^3*(3+t) ∧ J-t^3*(3+t) ≤ 10*r+4*t*w ∧
    0 ≤ F ∧ F ≤ 16*r+6*t*w ∧
    |(-9*(t*N)^3+8*t*N*J+3*J)-t^5*(5-t)| ≤ 64*r+16*t*w := by
  let n := 1+t
  let p := 2+2*t+t^2
  have hn0 : 1 ≤ n := by unfold n;linarith only [ht]
  have hp0 : 2 ≤ p := by unfold p;nlinarith only [ht,sq_nonneg t]
  have hn' : n ≤ N := sub_nonneg.mp hn
  have hp' : p ≤ P := sub_nonneg.mp hp
  change N-n ≤ 3*r at hnr
  change P-p ≤ 2*t*(r+w) at hpr
  have hts : t^2 ≤ t := by nlinarith only [ht,ht1]
  have hnt : t*N ≤ 1/64 := by nlinarith only [hn1,ht,ht1]
  have hnt' : t*n ≤ t*N := mul_le_mul_of_nonneg_left hn' ht.le
  have hJ : J-t^3*(3+t)=(N-n)*(P-4*t+t^2*(N+n))+n*(P-p) := by
    unfold n p;rw [hj];ring
  have hcoef : 0 ≤ P-4*t+t^2*(N+n) ∧ P-4*t+t^2*(N+n) ≤ 3 := by
    have h1 := mul_le_mul_of_nonneg_left (show 2 ≤ N+n by linarith only [hn',hn0]) (sq_nonneg t)
    have h2 := mul_le_mul_of_nonneg_left (show N+n ≤ 3 by linarith only [hn',hn1]) (sq_nonneg t)
    constructor <;> linarith only [ht1,ht,h1,h2,hp0,hp',hp1,hts,sq_nonneg t]
  have hJ0 : 0 ≤ J-t^3*(3+t) := by
    rw [hJ]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hn') hcoef.1)
      (mul_nonneg (by linarith only [hn0]) (sub_nonneg.mpr hp'))
  have hJu : J-t^3*(3+t) ≤ 10*r+4*t*w := by
    linarith only [hJ,mul_le_mul hnr hcoef.2 hcoef.1 (by positivity),
      mul_le_mul (show n ≤ 2 by linarith only [hn',hn1]) hpr (sub_nonneg.mpr hp') (by decide),
      mul_le_mul_of_nonneg_right ht1 hr.le,hr]
  let B := (P-t)*(P-2*t)-t^2*(t*(N+n)+4)
  let C := n*(P+p-3*t)-2
  have hf' : F=(N-n)*B+(P-p)*C := by unfold B C n p;rw [hf];ring
  have hB : 0 ≤ B ∧ B ≤ 5 := by
    have h1 := mul_le_mul (show (1:ℚ) ≤ P-t by linarith only [hp0,hp',ht1])
      (show (1:ℚ) ≤ P-2*t by linarith only [hp0,hp',ht1]) (by decide) (by linarith only [hp0,hp',ht1])
    have h2 := mul_le_mul (show P-t ≤ 33/16 by linarith only [hp1,ht])
      (show P-2*t ≤ 33/16 by linarith only [hp1,ht])
      (by linarith only [hp0,hp',ht1]) (by norm_num)
    have h3 : t*(N+n)+4 ≤ 5 := by linarith only [hnt,hnt']
    have h4 : 0 ≤ t*(N+n)+4 := by nlinarith only [ht,hn0,hn']
    unfold B
    constructor <;> linarith only [h1,h2,mul_nonneg (sq_nonneg t) h4,
      mul_le_mul_of_nonneg_left h3 (sq_nonneg t),hts,ht1]
  have hC : 0 ≤ C ∧ C ≤ 3 := by
    have h1 : 3 ≤ P+p-3*t := by linarith only [hp0,hp',ht1]
    have h2 : P+p-3*t ≤ 33/8 := by linarith only [hp1,hp',ht]
    unfold C
    constructor <;> nlinarith only [hn0,hn',hn1,h1,h2]
  have hf0 : 0 ≤ F := by
    rw [hf']
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hn') hB.1) (mul_nonneg (sub_nonneg.mpr hp') hC.1)
  have hfu : F ≤ 16*r+6*t*w := by
    linarith only [hf',mul_le_mul hnr hB.2 hB.1 (by positivity),
      mul_le_mul hpr hC.2 hC.1 (by positivity),mul_le_mul_of_nonneg_right ht1 hr.le,hr]
  refine ⟨hJ0,hJu,hf0,hfu,?_⟩
  let D := 8*t^3*(3+t)-9*((t*N)^2+(t*N)*(t*n)+(t*n)^2)
  have hc : -1 ≤ D ∧ D ≤ 1 := by
    have h1 : 0 ≤ t*n := mul_nonneg ht.le (by linarith only [hn0])
    have h2 : 0 ≤ t^3 := by positivity
    have h3 : t^3 ≤ t := by linarith only [hts,mul_le_mul_of_nonneg_left hts ht.le]
    unfold D
    constructor <;> nlinarith only [h1,h2,h3,hnt',hnt,ht,ht1]
  have he : -9*(t*N)^3+8*t*N*J+3*J-t^5*(5-t)=
      (8*t*N+3)*(J-t^3*(3+t))+t*(N-n)*D := by unfold D n;ring
  have hn2 : 0 ≤ t*(N-n) := mul_nonneg ht.le (sub_nonneg.mpr hn')
  have h3 : t*(N-n) ≤ 3*r := by
    linarith only [mul_le_mul_of_nonneg_left hnr ht.le,mul_le_mul_of_nonneg_right ht1 hr.le,hr]
  have hu : 8*t*N+3 ≤ 4 := by linarith only [hnt]
  have hl : 0 ≤ 8*t*N+3 := by nlinarith only [ht,hn0,hn']
  rw [he,abs_le]
  constructor <;> linarith only [h3,mul_nonneg hl hJ0,mul_nonneg ht.le hw,
    mul_le_mul hu hJu hJ0 (by decide),mul_le_mul_of_nonneg_left hc.1 hn2,
    mul_le_mul_of_nonneg_left hc.2 hn2,hr]

end TailAC

namespace TailAC

set_option maxHeartbeats 900000 in
lemma scaled_v {t r w N P z η : ℚ}
    (ht : 0 < t) (ht1 : 128*t ≤ 1) (hr : 0 < r) (hr1 : 1024*r ≤ 1)
    (hw : 0 ≤ w) (hw1 : 1024*w ≤ 1)
    (hn : 0 ≤ N-(1+t)) (hn1 : N ≤ 33/32)
    (hp : 0 ≤ P-(2+2*t+t^2)) (hpr : P-(2+2*t+t^2) ≤ 2*t*(r+w)) (hp1 : P ≤ 33/16)
    (hη : -2 ≤ η) (hη1 : η ≤ 1)
    (hz : z=P^2+(N*t-1)*P*t+((N*t)^2+η*N*t+1)*t^2) :
    1 ≤ z ∧ z ≤ 8 ∧ 0 ≤ z-4 ∧ z-4 ≤ 7*t ∧
    0 ≤ z-4-6*t ∧ z-4-6*t ≤ 18*t^2+10*t*(r+w) ∧ P-2 ≤ 4*t := by
  have hN : 1 ≤ N := by linarith only [hn,ht]
  have hP : 2 ≤ P := by linarith only [hp,ht,sq_nonneg t]
  have hN' : 0 ≤ N := by linarith only [hN]
  have hP' : 0 ≤ P := by linarith only [hP]
  have hnt : 0 ≤ N*t := mul_nonneg hN' ht.le
  have hnt1 : N*t ≤ 1 := by nlinarith only [ht,ht1,hn1]
  have hu : P-2 ≤ 4*t := by
    linarith only [hpr,mul_le_mul_of_nonneg_left hr1 ht.le,mul_le_mul_of_nonneg_left hw1 ht.le,
      mul_le_mul_of_nonneg_left ht1 ht.le,ht]
  let C := N*P+(N*t)^2+η*N*t+1
  have hc0 : 0 ≤ C := by
    unfold C
    linarith only [mul_nonneg hN' hP',sq_nonneg (N*t-1),
      mul_le_mul_of_nonneg_right hη hnt]
  have hc1 : C ≤ 9 := by
    have h1 := mul_le_mul (show N ≤ 2 by linarith only [hn1])
      (show P ≤ 3 by linarith only [hp1]) hP' (by norm_num)
    have h2 : (N*t)^2 ≤ 1 := by nlinarith only [hnt,hnt1]
    unfold C
    linarith only [h1,h2,hnt1,mul_le_mul_of_nonneg_right hη1 hnt]
  have he : z-4-6*t=(P-2-2*t)*(P+2)+(P-2)*t+C*t^2 := by
    unfold C;rw [hz];ring
  have h0 : 0 ≤ z-4-6*t := by
    rw [he]
    exact add_nonneg (add_nonneg
      (mul_nonneg (by linarith only [hp,sq_nonneg t]) (by linarith only [hP]))
      (mul_nonneg (sub_nonneg.mpr hP) ht.le)) (mul_nonneg hc0 (sq_nonneg t))
  have h1 : z-4-6*t ≤ 18*t^2+10*t*(r+w) := by
    have hmul := mul_le_mul (show P-2-2*t ≤ t^2+2*t*(r+w) by linarith only [hpr])
      (show P+2 ≤ 5 by linarith only [hp1]) (by linarith only [hP]) (by positivity)
    linarith only [he,hmul,mul_le_mul_of_nonneg_right hu ht.le,
      mul_le_mul_of_nonneg_right hc1 (sq_nonneg t)]
  have h2 : z-4 ≤ 7*t := by
    linarith only [h1,mul_le_mul_of_nonneg_left hr1 ht.le,mul_le_mul_of_nonneg_left hw1 ht.le,
      mul_le_mul_of_nonneg_left ht1 ht.le,ht]
  exact ⟨by linarith only [h0,ht],by linarith only [h2,ht1],by linarith only [h0,ht],
    h2,h0,h1,hu⟩

set_option maxHeartbeats 900000 in
lemma scaled_V {t r N P z s d c : ℚ}
    (ht : 0 < t) (ht1 : 128*t ≤ 1) (hr : 0 < r) (hr2 : 128*r ≤ t)
    (hn : 0 ≤ N-(1+t)) (hnr : N-(1+t) ≤ 3*r) (hn1 : N ≤ 33/32)
    (hp : 0 ≤ P-(2+2*t+t^2)) (hpu : P-2 ≤ 4*t)
    (hz : 0 ≤ z-4) (hz1 : z-4 ≤ 7*t) (hz2 : z ≤ 8)
    (hs : t*s=z*r)
    (hd : (d=3*(s+3*P+N*t^2-t) ∧ c=9) ∨ (d=3*(s+P+N*t^2) ∧ c=3)) :
    0 ≤ d ∧ |d| ≤ 32 ∧ |t*(2*d-c*N*z)| ≤ 320*t^2+48*r := by
  have hN : 1 ≤ N := by linarith only [hn,ht]
  have hP : 2 ≤ P := by linarith only [hp,ht,sq_nonneg t]
  have hz0 : 0 ≤ z := by linarith only [hz]
  have hs0 : 0 ≤ s := by
    apply le_of_mul_le_mul_left _ ht
    rw [hs,mul_zero]
    exact mul_nonneg hz0 hr.le
  have hs1 : s ≤ 1/16 := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [hs,hr2,mul_le_mul_of_nonneg_right hz2 hr.le]
  have hN2 : 0 ≤ N*t^2 := mul_nonneg (by linarith only [hN]) (sq_nonneg t)
  have hN3 : N*t^2 ≤ 2*t := by
    linarith only [ht,mul_le_mul_of_nonneg_left ht1 ht.le,
      mul_le_mul_of_nonneg_right hn1 (sq_nonneg t)]
  have hnz0 : 0 ≤ N*z-4 := by
    linarith only [hz,mul_le_mul_of_nonneg_right hN hz0]
  have hnz1 : N*z-4 ≤ 23*t := by
    linarith only [hz1,mul_le_mul (show N-1 ≤ 2*t by linarith only [hnr,hr2,hr])
      hz2 hz0 (by positivity)]
  have hd0 : 0 ≤ d ∧ d ≤ 32 ∧ |2*d-c*N*z| ≤ 320*t+6*s := by
    rcases hd with ⟨he,rfl⟩|⟨he,rfl⟩ <;>
      rw [abs_le] <;> constructor
    · linarith only [he,hs0,hP,hN2,ht1]
    · refine ⟨?_,?_,?_⟩ <;>
        linarith only [he,hpu,hP,hs0,hs1,hN2,hN3,hnz0,hnz1,ht,ht1]
    · linarith only [he,hs0,hP,hN2]
    · refine ⟨?_,?_,?_⟩ <;>
        linarith only [he,hpu,hP,hs0,hs1,hN2,hN3,hnz0,hnz1,ht,ht1]
  refine ⟨hd0.1,by rw [abs_of_nonneg hd0.1];exact hd0.2.1,?_⟩
  rw [abs_mul,abs_of_pos ht]
  linarith only [mul_le_mul_of_nonneg_left hd0.2.2 ht.le,hs,
    mul_le_mul_of_nonneg_right hz2 hr.le]

set_option maxHeartbeats 900000 in
lemma scaled_K {t r w N J f z A B d c H K : ℚ}
    (ht : 0 < t) (ht1 : 128*t ≤ 1)
    (hn : 0 ≤ N-(1+t)) (hn1 : N ≤ 33/32)
    (hz : 1 ≤ z) (hz1 : z ≤ 8) (hd : 0 ≤ d) (hd1 : |d| ≤ 32)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hpol : |(-9*(t*N)^3+8*t*N*J+3*J)-t^5*(5-t)| ≤ 64*r+16*t*w)
    (hV : |t*(2*d-c*N*z)| ≤ 320*t^2+48*r)
    (h1 : t^5 ≤ H) (h2 : r ≤ H) (h3 : t*w ≤ H)
    (h4 : t^2*A ≤ H) (h5 : A*r ≤ H) (h6 : B ≤ H) (h7 : |f| ≤ H)
    (hK : (c=9 ∧ K= -5364*(t*N)^3+4768*(t*N)*J+1788*J+1194*(t*N)*(t*A*d)
        +689*(B*z^2)+7007*f+231*(2*(t*A*d)-9*(t*N)*(A*z))) ∨
      (c=3 ∧ K=27*(t*N)^3-24*(t*N)*J-9*J+66*(t*N)*(t*A*d)
        +143*(B*z^2)-167*f+31*(2*(t*A*d)-3*(t*N)*(A*z)))) :
    |K| ≤ 2^24*H := by
  have h0 : 0 ≤ H := (abs_nonneg _).trans h7
  have hp : 0 ≤ t^5*(5-t) := mul_nonneg (by positivity) (by linarith only [ht1])
  have hpu : t^5*(5-t) ≤ 5*H := by
    linarith only [h1,show 0 ≤ t^6 by positivity]
  rw [abs_le] at hpol hV h7
  have hc : |(-9*(t*N)^3+8*t*N*J+3*J)| ≤ 85*H := by
    rw [abs_le]
    constructor <;> linarith only [hpol.1,hpol.2,h2,h3,hp,hpu,h0]
  have he : |2*(t*A*d)-c*(t*N)*(A*z)| ≤ 368*H := by
    rw [abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left hV.1 ha,
      mul_le_mul_of_nonneg_left hV.2 ha,h4,h5]
  have hn0 : 0 ≤ N := by linarith only [hn,ht]
  have hx : 0 ≤ (t*N)*(t*A*d) := by positivity
  have hy : (t*N)*(t*A*d) ≤ 64*H := by
    have hnd := mul_le_mul (show N ≤ 2 by linarith only [hn1])
      (show d ≤ 32 by linarith only [le_abs_self d,hd1]) hd (by norm_num)
    linarith only [mul_le_mul h4 hnd (mul_nonneg hn0 hd) h0]
  have hb0 : 0 ≤ B*z^2 := by positivity
  have hb1 : B*z^2 ≤ 64*H := by
    have hz2 : z^2 ≤ 64 := by nlinarith only [hz,hz1]
    linarith only [mul_le_mul h6 hz2 (sq_nonneg z) h0]
  rw [abs_le] at hc he ⊢
  rcases hK with ⟨rfl,hK⟩|⟨rfl,hK⟩ <;> constructor <;>
    linarith only [hK,hc.1,hc.2,he.1,he.2,hx,hy,hb0,hb1,h7.1,h7.2,h0]

set_option maxHeartbeats 900000 in
lemma scaled_G {t r w N J z A I d G c H : ℚ}
    (ht : 0 < t) (ht1 : 128*t ≤ 1) (hr2 : 128*r ≤ t)
    (hn : 0 ≤ N-(1+t)) (hnr : N-(1+t) ≤ 3*r) (hn1 : N ≤ 33/32)
    (hz : 0 ≤ z-4) (hz1 : z-4 ≤ 7*t) (hz2 : z ≤ 8)
    (hd : 0 ≤ d) (hd1 : |d| ≤ 32) (ha : 0 ≤ A) (hi : 0 ≤ I)
    (hj : 0 ≤ J-t^3*(3+t)) (hj1 : J-t^3*(3+t) ≤ 10*r+4*t*w)
    (h1 : t^3 ≤ H) (h2 : r ≤ H) (h3 : t*w ≤ H) (h4 : A ≤ H) (h5 : I ≤ H)
    (hG : (c=7 ∧ G=3*(A*z)-I+J+7*(t*N)^2+2*(t*A*d)) ∨
      (c=1 ∧ G= -5*(A*z)-I+(t*N)^2+2*(t*A*d))) :
    |z*G-4*c*t^2| ≤ 2^11*H := by
  have h0 := ha.trans h4
  have hz0 : 0 ≤ z := by linarith only [hz]
  have hn0 : 0 ≤ N := by linarith only [ht,hn]
  have hn2 : 0 ≤ N^2-1 := by linarith only [ht,hn,sq_nonneg (N-1)]
  have hn3 : N^2-1 ≤ 6*t := by
    linarith only [mul_le_mul (show N-1 ≤ 2*t by linarith only [hnr,hr2,ht])
      (show N+1 ≤ 3 by linarith only [hn1]) (by linarith only [hn0]) (by positivity)]
  have hnu : (t*N)^2-t^2 ≤ 6*H := by
    linarith only [mul_le_mul_of_nonneg_left hn3 (sq_nonneg t),h1]
  have hnl : 0 ≤ (t*N)^2-t^2 := by
    linarith only [mul_nonneg (sq_nonneg t) hn2]
  have hj0 : 0 ≤ J := by linarith only [hj,show 0 ≤ t^3*(3+t) by positivity]
  have hju : J ≤ 18*H := by
    linarith only [hj1,h2,h3,mul_le_mul h1 (show 3+t ≤ 4 by linarith only [ht1])
      (by positivity) h0]
  have ha0 := mul_nonneg ha hz0
  have ha1 := mul_le_mul h4 hz2 hz0 h0
  have hd0 : 0 ≤ t*A*d := by positivity
  have hd2 : t*A*d ≤ H := by
    have htd := mul_le_mul (show t ≤ 1/32 by linarith only [ht1])
      (show d ≤ 32 by linarith only [le_abs_self d,hd1]) hd (by norm_num)
    linarith only [mul_le_mul h4 htd (mul_nonneg ht.le hd) h0]
  have hg : |G-c*t^2| ≤ 100*H := by
    rw [abs_le]
    rcases hG with ⟨rfl,h⟩|⟨rfl,h⟩ <;> constructor <;>
      linarith only [h,hnu,hnl,hj0,hju,ha0,ha1,hd0,hd2,h5,hi,h0]
  have hg' : |z*(G-c*t^2)| ≤ 800*H := by
    rw [abs_mul,abs_of_nonneg hz0]
    linarith only [mul_le_mul hz2 hg (abs_nonneg _) (by norm_num)]
  have ht0 := mul_nonneg hz (sq_nonneg t)
  have htu := mul_le_mul_of_nonneg_right hz1 (sq_nonneg t)
  rw [abs_le] at hg' ⊢
  rcases hG with ⟨rfl,_⟩|⟨rfl,_⟩ <;> constructor <;>
    linarith only [hg'.1,hg'.2,ht0,htu,h1,h0]

set_option maxHeartbeats 900000 in
private lemma scaled_Q_aux {t r w N J z A d Q c k H : ℚ}
    (ht : 0 < t) (ht1 : 128*t ≤ 1) (hr2 : 128*r ≤ t)
    (hn : 0 ≤ N-(1+t)) (hnr : N-(1+t) ≤ 3*r) (hn1 : N ≤ 33/32)
    (hz : 1 ≤ z) (hz1 : z ≤ 8)
    (hd : 0 ≤ d) (hd1 : |d| ≤ 32) (ha : 0 ≤ A)
    (hj : 0 ≤ J-t^3*(3+t)) (hj1 : J-t^3*(3+t) ≤ 10*r+4*t*w)
    (h1 : t^3 ≤ H) (h2 : r ≤ H) (h3 : w ≤ H) (h4 : A ≤ H)
    (hQ : (c=400 ∧ k=4 ∧ Q=6*(A*z)-5*J+17*(t*N)^2-10*(t*N)+t*A*d) ∨
      (c=16 ∧ k= -36 ∧ Q= -2*(A*z)+(t*N)^2+2*(t*N)+t*A*d)) :
    ∃ q : ℚ, |Q-q| ≤ 512*H ∧ |q| ≤ 11*t ∧ |k| ≤ 36 ∧
      |(4+6*t)*q^2-c*t^2+k*q*t^2| ≤ 1024*t*H := by
  have h0 := ha.trans h4
  have hz0 : 0 ≤ z := by linarith only [hz]
  have hn0 : 0 ≤ N := by linarith only [ht,hn]
  have hn2 : 0 ≤ N^2-1 := by linarith only [ht,hn,sq_nonneg (N-1)]
  have hn3 : N^2-1 ≤ 6*t := by
    linarith only [mul_le_mul (show N-1 ≤ 2*t by linarith only [hnr,hr2,ht])
      (show N+1 ≤ 3 by linarith only [hn1]) (by linarith only [hn0]) (by positivity)]
  have hnu : (t*N)^2-t^2 ≤ 6*H := by
    linarith only [mul_le_mul_of_nonneg_left hn3 (sq_nonneg t),h1]
  have hnl : 0 ≤ (t*N)^2-t^2 := by
    linarith only [mul_nonneg (sq_nonneg t) hn2]
  have hnt0 := mul_nonneg ht.le hn
  have hnt1 : t*(N-(1+t)) ≤ 3*H := by
    linarith only [mul_le_mul_of_nonneg_left hnr ht.le,
      mul_le_mul_of_nonneg_left h2 ht.le,mul_le_mul_of_nonneg_right ht1 h0,h0]
  have hj0 : 0 ≤ J := by linarith only [hj,show 0 ≤ t^3*(3+t) by positivity]
  have hju : J ≤ 18*H := by
    linarith only [hj1,h2,mul_le_mul_of_nonneg_left h3 ht.le,mul_le_mul_of_nonneg_right ht1 h0,
      h0,mul_le_mul h1 (show 3+t ≤ 4 by linarith only [ht1]) (by positivity) h0]
  have ha0 := mul_nonneg ha hz0
  have ha1 := mul_le_mul h4 hz1 hz0 h0
  have hd0 : 0 ≤ t*A*d := by positivity
  have hd2 : t*A*d ≤ H := by
    have htd := mul_le_mul (show t ≤ 1/32 by linarith only [ht1])
      (show d ≤ 32 by linarith only [le_abs_self d,hd1]) hd (by norm_num)
    linarith only [mul_le_mul h4 htd (mul_nonneg ht.le hd) h0]
  have ht2 := mul_le_mul_of_nonneg_left ht1 ht.le
  have ht4 : t^4 ≤ t*H := by linarith only [mul_le_mul_of_nonneg_left h1 ht.le]
  have ht5 : t^5 ≤ t^4 := by
    linarith only [mul_le_mul_of_nonneg_right ht1 (show 0 ≤ t^4 by positivity),
      show 0 ≤ t^4 by positivity]
  rcases hQ with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
  · refine ⟨-10*t+7*t^2,?_,?_,by norm_num,?_⟩
    · rw [abs_le]
      constructor <;> linarith only [h,hnu,hnl,hnt0,hnt1,hj0,hju,ha0,ha1,hd0,hd2,h0]
    · rw [abs_le]
      constructor <;> linarith only [ht,ht2,sq_nonneg t]
    · rw [abs_le]
      constructor <;> linarith only [ht4,ht5,show 0 ≤ t^5 by positivity]
  · refine ⟨2*t+3*t^2,?_,?_,by norm_num,?_⟩
    · rw [abs_le]
      constructor <;> linarith only [h,hnu,hnl,hnt0,hnt1,ha0,ha1,hd0,hd2,h0]
    · rw [abs_le]
      constructor <;> linarith only [ht,ht2,sq_nonneg t]
    · rw [abs_le]
      constructor <;> linarith only [ht4,ht5,show 0 ≤ t^5 by positivity]

set_option maxHeartbeats 800000 in
lemma scaled_Q {t r w N J z A d Q c k H : ℚ}
    (ht : 0 < t) (ht1 : 128*t ≤ 1) (hr2 : 128*r ≤ t)
    (hn : 0 ≤ N-(1+t)) (hnr : N-(1+t) ≤ 3*r) (hn1 : N ≤ 33/32)
    (hz : 1 ≤ z) (hz1 : z ≤ 8)
    (hz2 : 0 ≤ z-4-6*t) (hz3 : z-4-6*t ≤ 18*t^2+10*t*(r+w))
    (hd : 0 ≤ d) (hd1 : |d| ≤ 32) (ha : 0 ≤ A)
    (hj : 0 ≤ J-t^3*(3+t)) (hj1 : J-t^3*(3+t) ≤ 10*r+4*t*w)
    (h1 : t^3 ≤ H) (h2 : r ≤ H) (h3 : w ≤ H) (h4 : A ≤ H)
    (hQ : (c=400 ∧ k=4 ∧ Q=6*(A*z)-5*J+17*(t*N)^2-10*(t*N)+t*A*d) ∨
      (c=16 ∧ k= -36 ∧ Q= -2*(A*z)+(t*N)^2+2*(t*N)+t*A*d)) :
    t ≤ 2^19*H ∨ |z*Q^2-c*t^2+k*Q*t^2| ≤ 2^19*t*H := by
  have h0 := ha.trans h4
  rcases le_or_gt t (512*H) with h|h
  · left;linarith only [h,h0]
  right
  obtain ⟨q,hq1,hq2,hk,hq3⟩ := scaled_Q_aux ht ht1 hr2 hn hnr hn1 hz hz1 hd hd1
    ha hj hj1 h1 h2 h3 h4 hQ
  have hz0 : 0 ≤ z := by linarith only [hz]
  have ht2 : t^2 ≤ t := by nlinarith only [ht,ht1]
  have hu : |Q+q| ≤ 23*t := by
    rw [abs_le] at hq1 hq2 ⊢
    constructor <;> linarith only [hq1.1,hq1.2,hq2.1,hq2.2,h]
  have hb : |z*(Q+q)+k*t^2| ≤ 220*t := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hz0,abs_of_nonneg (sq_nonneg t)]
    linarith only [mul_le_mul hz1 hu (abs_nonneg _) (by norm_num),
      mul_le_mul hk ht2 (sq_nonneg t) (by norm_num)]
  have hl : |(Q-q)*(z*(Q+q)+k*t^2)| ≤ 112640*t*H := by
    rw [abs_mul]
    linarith only [mul_le_mul hq1 hb (abs_nonneg _) (by positivity)]
  have hq4 : q^2 ≤ 121*t^2 := by
    rw [abs_le] at hq2
    linarith only [mul_nonneg (sub_nonneg.mpr hq2.2) (sub_nonneg.mpr hq2.1)]
  have he : t*(z-4-6*t) ≤ 38*H := by
    linarith only [mul_le_mul_of_nonneg_left hz3 ht.le,h1,
      mul_le_mul_of_nonneg_left h2 (sq_nonneg t),mul_le_mul_of_nonneg_left h3 (sq_nonneg t),
      mul_le_mul_of_nonneg_right ht2 h0,mul_le_mul_of_nonneg_right ht1 h0,h0]
  have hq5 : |(z-4-6*t)*q^2| ≤ 4598*t*H := by
    rw [abs_of_nonneg (mul_nonneg hz2 (sq_nonneg q))]
    linarith only [mul_le_mul_of_nonneg_left hq4 hz2,mul_le_mul_of_nonneg_left he ht.le]
  rw [abs_le] at hl hq3 hq5 ⊢
  constructor <;> linarith only [hl.1,hl.2,hq3.1,hq3.2,hq5.1,hq5.2,mul_nonneg ht.le h0]


end TailAC

namespace TailAC

private lemma nonzero_floor {T : ℕ} {k : ℤ} (h : (T : ℤ) ∣ k) (hk : k ≠ 0) :
    (T : ℚ) ≤ |(k : ℚ)| := by
  have h0 : (T : ℤ) ≤ |k| := by
    apply Int.le_of_dvd (abs_pos.mpr hk)
    rcases le_total 0 k with h1|h1
    · rwa [abs_of_nonneg h1]
    · rw [abs_of_nonpos h1]
      exact dvd_neg.mpr h
  exact_mod_cast h0

private lemma floor_G {q α k τ X l T : ℕ} {v Gi s : ℤ} {t z G c : ℚ}
    (hXq : X=q^α) (hlq : l=q^k) (hTq : T=q^τ)
    (hv : z*(l : ℚ)=(v : ℚ)*(X : ℚ)*t^2) (hg : G*(l : ℚ)^2=Gi)
    (hgT : (T : ℤ) ∣ Gi) (hs : (s : ℚ)=4*c)
    (hne : v*(X : ℤ)*Gi-s*(l : ℤ)^3 ≠ 0) :
    min ((l : ℚ)^3) ((X : ℚ)*(T : ℚ))*t^2 ≤ (l : ℚ)^3*|z*G-4*c*t^2| := by
  let d := min (k*3) (α+τ)
  have hl : ((q^d : ℕ) : ℤ) ∣ (l : ℤ)^3 := by
    rw [hlq]
    push_cast
    rw [← pow_mul]
    exact pow_dvd_pow _ (min_le_left _ _)
  have hx : ((q^d : ℕ) : ℤ) ∣ (X : ℤ)*T := by
    rw [hXq,hTq]
    push_cast
    rw [← pow_add]
    exact pow_dvd_pow _ (min_le_right _ _)
  have hmin : min ((l : ℚ)^3) ((X : ℚ)*(T : ℚ)) ≤ ((q^d : ℕ) : ℚ) := by
    rw [hlq,hXq,hTq]
    push_cast
    rw [← pow_mul,← pow_add]
    unfold d
    rcases le_total (k*3) (α+τ) with h|h
    · rw [min_eq_left h]
      exact min_le_left _ _
    · rw [min_eq_right h]
      exact min_le_right _ _
  have hd : ((q^d : ℕ) : ℤ) ∣ v*(X : ℤ)*Gi-s*(l : ℤ)^3 := by
    refine dvd_sub ?_ (dvd_mul_of_dvd_right hl s)
    obtain ⟨u,hu⟩ := hgT
    rw [show v*(X : ℤ)*Gi=(X : ℤ)*T*(v*u) by rw [hu];ring]
    exact dvd_mul_of_dvd_left hx _
  have he := hmin.trans (nonzero_floor hd hne)
  push_cast at he
  have eq : ((v : ℚ)*X*Gi-s*(l : ℚ)^3)*t^2=(l : ℚ)^3*(z*G-4*c*t^2) := by
    rw [← hg,hs]
    linarith only [congrArg (fun e : ℚ => G*(l : ℚ)^2*e) hv]
  have hh := congrArg abs eq
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t),
    abs_of_nonneg (show (0 : ℚ) ≤ (l : ℚ)^3 by positivity)] at hh
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg t)).trans hh.le

set_option maxHeartbeats 800000 in
private lemma floor_Q {q α k τ X l T : ℕ} {v Qi s j : ℤ} {t z Q c k' : ℚ}
    (hXq : X=q^α) (hlq : l=q^k) (hTq : T=q^τ)
    (hv : z*(l : ℚ)=(v : ℚ)*(X : ℚ)*t^2) (hq : Q*(l : ℚ)^2=Qi)
    (hqT : (T : ℤ) ∣ Qi) (hs : (s : ℚ)=c) (hj : (j : ℚ)=k')
    (hne : v*(X : ℤ)*Qi^2-s*(l : ℤ)^5+j*Qi*(l : ℤ)^3 ≠ 0) :
    min ((l : ℚ)^5) (min ((X : ℚ)*(T : ℚ)^2) ((l : ℚ)^3*T))*t^2 ≤
      (l : ℚ)^5*|z*Q^2-c*t^2+k'*Q*t^2| := by
  let d := min (k*5) (min (α+τ*2) (k*3+τ))
  have hl : ((q^d : ℕ) : ℤ) ∣ (l : ℤ)^5 := by
    rw [hlq]
    push_cast
    rw [← pow_mul]
    exact pow_dvd_pow _ (min_le_left _ _)
  have hx : ((q^d : ℕ) : ℤ) ∣ (X : ℤ)*(T : ℤ)^2 := by
    rw [hXq,hTq]
    push_cast
    rw [← pow_mul,← pow_add]
    exact pow_dvd_pow _ ((min_le_right _ _).trans (min_le_left _ _))
  have ht : ((q^d : ℕ) : ℤ) ∣ (l : ℤ)^3*T := by
    rw [hlq,hTq]
    push_cast
    rw [← pow_mul,← pow_add]
    exact pow_dvd_pow _ ((min_le_right _ _).trans (min_le_right _ _))
  have hmin : min ((l : ℚ)^5) (min ((X : ℚ)*(T : ℚ)^2) ((l : ℚ)^3*T)) ≤
      ((q^d : ℕ) : ℚ) := by
    rw [hlq,hXq,hTq]
    push_cast
    rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]
    unfold d
    rcases le_total (k*5) (min (α+τ*2) (k*3+τ)) with h|h
    · rw [min_eq_left h]
      exact min_le_left _ _
    rw [min_eq_right h]
    apply (min_le_right _ _).trans
    rcases le_total (α+τ*2) (k*3+τ) with h1|h1
    · rw [min_eq_left h1]
      exact min_le_left _ _
    · rw [min_eq_right h1]
      exact min_le_right _ _
  have hd : ((q^d : ℕ) : ℤ) ∣ v*(X : ℤ)*Qi^2-s*(l : ℤ)^5+j*Qi*(l : ℤ)^3 := by
    obtain ⟨u,hu⟩ := hqT
    refine dvd_add (dvd_sub ?_ (dvd_mul_of_dvd_right hl s)) ?_
    · rw [show v*(X : ℤ)*Qi^2=(X : ℤ)*(T : ℤ)^2*(v*u^2) by rw [hu];ring]
      exact dvd_mul_of_dvd_left hx _
    · rw [show j*Qi*(l : ℤ)^3=(l : ℤ)^3*T*(j*u) by rw [hu];ring]
      exact dvd_mul_of_dvd_left ht _
  have he := hmin.trans (nonzero_floor hd hne)
  push_cast at he
  have eq : ((v : ℚ)*X*(Qi : ℚ)^2-s*(l : ℚ)^5+j*Qi*(l : ℚ)^3)*t^2=
      (l : ℚ)^5*(z*Q^2-c*t^2+k'*Q*t^2) := by
    rw [← hq,hs,hj]
    linarith only [congrArg (fun e : ℚ => Q^2*(l : ℚ)^4*e) hv]
  have hh := congrArg abs eq
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t),
    abs_of_nonneg (show (0 : ℚ) ≤ (l : ℚ)^5 by positivity)] at hh
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg t)).trans hh.le

lemma bridge_K {l T : ℕ} {Ki : ℤ} {t r w N J f z A B d c K F : ℚ}
    (hl : 0 < l)
    (ht : 0 < t) (ht1 : 128*t ≤ 1)
    (hn : 0 ≤ N-(1+t)) (hn1 : N ≤ 33/32)
    (hz : 1 ≤ z) (hz1 : z ≤ 8) (hd : 0 ≤ d) (hd1 : |d| ≤ 32)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hpol : |(-9*(t*N)^3+8*t*N*J+3*J)-t^5*(5-t)| ≤ 64*r+16*t*w)
    (hV : |t*(2*d-c*N*z)| ≤ 320*t^2+48*r)
    (ha' : t^2*A=w) (hf : |f| ≤ 32*F)
    (hk : K*(l : ℚ)^3=Ki) (hkT : (T : ℤ) ∣ Ki) (hk0 : Ki ≠ 0)
    (hK : (c=9 ∧ K= -5364*(t*N)^3+4768*(t*N)*J+1788*J+1194*(t*N)*(t*A*d)
        +689*(B*z^2)+7007*f+231*(2*(t*A*d)-9*(t*N)*(A*z))) ∨
      (c=3 ∧ K=27*(t*N)^3-24*(t*N)*J-9*J+66*(t*N)*(t*A*d)
        +143*(B*z^2)-167*f+31*(2*(t*A*d)-3*(t*N)*(A*z)))) :
    (T : ℚ) ≤ 2^32*(l : ℚ)^3*max (t^5) (max r (max (t*w) (max w (max (A*r) (max B F))))) := by
  let H := max (t^5) (max r (max (t*w) (max w (max (A*r) (max B F)))))
  have h1 : t^5 ≤ H := le_max_left _ _
  have h2 : max r (max (t*w) (max w (max (A*r) (max B F)))) ≤ H := le_max_right _ _
  have h3 := (le_max_right _ _).trans h2
  have h4 := (le_max_right _ _).trans h3
  have h5 := (le_max_right _ _).trans h4
  have h6 := (le_max_right _ _).trans h5
  have h0 : 0 ≤ H := le_trans (by positivity) h1
  have hu : H ≤ 32*H := by linarith only [h0]
  have h7 : |f| ≤ 32*H := hf.trans
    (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans h6) (by norm_num))
  have hx := scaled_K ht ht1 hn hn1 hz hz1 hd hd1 ha hb hpol hV (h1.trans hu)
    ((le_max_left _ _).trans (h2.trans hu)) ((le_max_left _ _).trans (h3.trans hu))
    (ha'.le.trans ((le_max_left _ _).trans (h4.trans hu)))
    ((le_max_left _ _).trans (h5.trans hu)) ((le_max_left _ _).trans (h6.trans hu)) h7 hK
  have hy := nonzero_floor hkT hk0
  rw [← hk,abs_mul,abs_of_nonneg (show (0 : ℚ) ≤ (l : ℚ)^3 by positivity)] at hy
  change (T : ℚ) ≤ 2^32*(l : ℚ)^3*H
  have hL : (0 : ℚ) < (l : ℚ)^3 := by positivity
  linarith only [hy,mul_le_mul_of_nonneg_right hx hL.le,mul_nonneg hL.le h0]

lemma bridge_G {q α k τ X l T : ℕ} {v Gi : ℤ} {t r w N J z A I d G c I0 : ℚ}
    (hl : 0 < l) (hXq : X=q^α) (hlq : l=q^k) (hTq : T=q^τ)
    (ht : 0 < t) (ht1 : 128*t ≤ 1) (hr2 : 128*r ≤ t)
    (hn : 0 ≤ N-(1+t)) (hnr : N-(1+t) ≤ 3*r) (hn1 : N ≤ 33/32)
    (hz : 0 ≤ z-4) (hz1 : z-4 ≤ 7*t) (hz2 : z ≤ 8)
    (hd : 0 ≤ d) (hd1 : |d| ≤ 32) (ha : 0 ≤ A) (hi : 0 ≤ I) (hi' : I ≤ 32*I0)
    (hj : 0 ≤ J-t^3*(3+t)) (hj1 : J-t^3*(3+t) ≤ 10*r+4*t*w)
    (hv : z*(l : ℚ)=(v : ℚ)*(X : ℚ)*t^2) (hg : G*(l : ℚ)^2=Gi) (hgT : (T : ℤ) ∣ Gi)
    (hG : (c=7 ∧ G=3*(A*z)-I+J+7*(t*N)^2+2*(t*A*d) ∧
        v*(X : ℤ)*Gi-28*(l : ℤ)^3 ≠ 0) ∨
      (c=1 ∧ G= -5*(A*z)-I+(t*N)^2+2*(t*A*d) ∧ v*(X : ℤ)*Gi-4*(l : ℤ)^3 ≠ 0)) :
    min ((l : ℚ)^3) ((X : ℚ)*(T : ℚ))*t^2 ≤ 2^16*(l : ℚ)^3*max (t^3) (max r (max (t*w) (max I0 A))) := by
  let H := max (t^3) (max r (max (t*w) (max I0 A)))
  have h1 : t^3 ≤ H := le_max_left _ _
  have h2 : max r (max (t*w) (max I0 A)) ≤ H := le_max_right _ _
  have h3 := (le_max_right _ _).trans h2
  have h4 := (le_max_right _ _).trans h3
  have h0 : 0 ≤ H := le_trans (by positivity) h1
  have hu : H ≤ 32*H := by linarith only [h0]
  have h5 : I ≤ 32*H := hi'.trans
    (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans h4) (by norm_num))
  have hg1 : (c=7 ∧ G=3*(A*z)-I+J+7*(t*N)^2+2*(t*A*d)) ∨
      (c=1 ∧ G= -5*(A*z)-I+(t*N)^2+2*(t*A*d)) := by
    rcases hG with ⟨e,h,_⟩|⟨e,h,_⟩
    · exact .inl ⟨e,h⟩
    · exact .inr ⟨e,h⟩
  have hx := scaled_G ht ht1 hr2 hn hnr hn1 hz hz1 hz2 hd hd1 ha hi hj hj1
    (h1.trans hu) ((le_max_left _ _).trans (h2.trans hu))
    ((le_max_left _ _).trans (h3.trans hu)) ((le_max_right _ _).trans (h4.trans hu)) h5 hg1
  have hy : min ((l : ℚ)^3) ((X : ℚ)*(T : ℚ))*t^2 ≤ (l : ℚ)^3*|z*G-4*c*t^2| := by
    rcases hG with ⟨rfl,_,h⟩|⟨rfl,_,h⟩
    · exact floor_G (s := 28) hXq hlq hTq hv hg hgT (by norm_num) h
    · exact floor_G (s := 4) hXq hlq hTq hv hg hgT (by norm_num) h
  apply hy.trans
  change (l : ℚ)^3*|z*G-4*c*t^2| ≤ 2^16*(l : ℚ)^3*H
  have hL : (0 : ℚ) < (l : ℚ)^3 := by positivity
  linarith only [mul_le_mul_of_nonneg_left hx hL.le]

set_option maxHeartbeats 900000 in
lemma bridge_Q {q α k τ X l T : ℕ} {v Qi : ℤ} {t r w N J z A d Q c k' : ℚ}
    (hl : 0 < l) (hX : 0 < X) (hT : 0 < T)
    (hXq : X=q^α) (hlq : l=q^k) (hTq : T=q^τ)
    (ht : 0 < t) (ht1 : 128*t ≤ 1) (hr2 : 128*r ≤ t)
    (hn : 0 ≤ N-(1+t)) (hnr : N-(1+t) ≤ 3*r) (hn1 : N ≤ 33/32)
    (hz : 1 ≤ z) (hz1 : z ≤ 8)
    (hz2 : 0 ≤ z-4-6*t) (hz3 : z-4-6*t ≤ 18*t^2+10*t*(r+w))
    (hd : 0 ≤ d) (hd1 : |d| ≤ 32) (ha : 0 ≤ A)
    (hj : 0 ≤ J-t^3*(3+t)) (hj1 : J-t^3*(3+t) ≤ 10*r+4*t*w)
    (hv : z*(l : ℚ)=(v : ℚ)*(X : ℚ)*t^2) (hq : Q*(l : ℚ)^2=Qi) (hqT : (T : ℤ) ∣ Qi)
    (hQ : (c=400 ∧ k'=4 ∧ Q=6*(A*z)-5*J+17*(t*N)^2-10*(t*N)+t*A*d ∧
        v*(X : ℤ)*Qi^2-400*(l : ℤ)^5+4*Qi*(l : ℤ)^3 ≠ 0) ∨
      (c=16 ∧ k'= -36 ∧ Q= -2*(A*z)+(t*N)^2+2*(t*N)+t*A*d ∧
        v*(X : ℤ)*Qi^2-16*(l : ℤ)^5-36*Qi*(l : ℤ)^3 ≠ 0)) :
    t ≤ 2^24*max 1 (max ((l : ℚ)^5/((X : ℚ)*(T : ℚ)^2)) ((l : ℚ)^2/T))*max (t^3) (max A (max w r)) := by
  let H := max (t^3) (max A (max w r))
  let m := min ((l : ℚ)^5) (min ((X : ℚ)*(T : ℚ)^2) ((l : ℚ)^3*T))
  let D := max 1 (max ((l : ℚ)^5/((X : ℚ)*(T : ℚ)^2)) ((l : ℚ)^2/T))
  have h1 : t^3 ≤ H := le_max_left _ _
  have h2 : max A (max w r) ≤ H := le_max_right _ _
  have h3 := (le_max_right _ _).trans h2
  have h0 : 0 ≤ H := le_trans (by positivity) h1
  have hD : 1 ≤ D := le_max_left _ _
  have hM : 0 < m := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hL : (l : ℚ)^5 ≤ D*m := by
    have hD' : max ((l : ℚ)^5/((X : ℚ)*(T : ℚ)^2)) ((l : ℚ)^2/T) ≤ D := le_max_right _ _
    unfold m
    rcases le_total ((l : ℚ)^5) (min ((X : ℚ)*(T : ℚ)^2) ((l : ℚ)^3*T)) with h|h
    · rw [min_eq_left h]
      linarith only [mul_le_mul_of_nonneg_right hD (show (0 : ℚ) ≤ (l : ℚ)^5 by positivity)]
    rw [min_eq_right h]
    rcases le_total ((X : ℚ)*(T : ℚ)^2) ((l : ℚ)^3*T) with h'|h'
    · rw [min_eq_left h']
      exact (div_le_iff₀ (by positivity)).mp ((le_max_left _ _).trans hD')
    · rw [min_eq_right h']
      have hu : (l : ℚ)^2 ≤ D*T :=
        (div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans hD')
      linarith only [mul_le_mul_of_nonneg_left hu (show (0 : ℚ) ≤ (l : ℚ)^3 by positivity)]
  have hq1 : (c=400 ∧ k'=4 ∧ Q=6*(A*z)-5*J+17*(t*N)^2-10*(t*N)+t*A*d) ∨
      (c=16 ∧ k'= -36 ∧ Q= -2*(A*z)+(t*N)^2+2*(t*N)+t*A*d) := by
    rcases hQ with ⟨e,h,h',_⟩|⟨e,h,h',_⟩
    · exact .inl ⟨e,h,h'⟩
    · exact .inr ⟨e,h,h'⟩
  have hx := scaled_Q ht ht1 hr2 hn hnr hn1 hz hz1 hz2 hz3 hd hd1 ha hj hj1 h1
    ((le_max_right _ _).trans h3) ((le_max_left _ _).trans h3) ((le_max_left _ _).trans h2) hq1
  change t ≤ 2^24*D*H
  rcases hx with h|h
  · linarith only [h,h0,mul_le_mul_of_nonneg_right hD h0]
  have hy : m*t^2 ≤ (l : ℚ)^5*|z*Q^2-c*t^2+k'*Q*t^2| := by
    rcases hQ with ⟨rfl,rfl,_,h'⟩|⟨rfl,rfl,_,h'⟩
    · exact floor_Q (s := 400) (j := 4) hXq hlq hTq hv hq hqT (by norm_num) (by norm_num) h'
    · refine floor_Q (s := 16) (j := -36) hXq hlq hTq hv hq hqT (by norm_num) (by norm_num) ?_
      intro he
      apply h'
      linarith only [he]
  have hD0 : 0 ≤ D := by linarith only [hD]
  apply le_of_mul_le_mul_left _ (mul_pos hM ht)
  have hz4 : (0 : ℚ) ≤ (l : ℚ)^5 := by positivity
  linarith only [hy,mul_le_mul_of_nonneg_left h hz4,
    mul_le_mul_of_nonneg_right hL (mul_nonneg ht.le h0),
    mul_nonneg (mul_nonneg hD0 hM.le) (mul_nonneg ht.le h0)]

end TailAC

namespace TailAC

lemma scale_eq {a b Z l w n p e t r N P : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hz : 0 < Z) (hl : 0 < l)
    (hA : a^2+a+1=b*Z)
    (hn : l*(1+Z+Z^2+a*(2+Z))+w*l*Z=a^2*n)
    (hp : n*b=p+l*(a+Z))
    (he : e=1/a) (ht : t=a/b) (hr : r=1/Z) (hN : N=n/l/t) (hP : P=p*t/l) :
    e=t*(1+e+e^2)*r ∧
    N=(1+e+e^2)+t*(1+e+e^2)^2+(2+e)*(1+e+e^2)*r+e*(1+e+e^2)*(1+w) ∧
    P=2+e+t*(1+e+e^2)*(1+w)+(1+e)*t+t^2*(1+e+e^2)*(1+e) := by
  have hC : 1+e+e^2=b*Z/a^2 := by
    rw [he,← hA]
    field_simp
  rw [hC,hN,hP,he,ht,hr]
  refine ⟨by field_simp,?_,?_⟩
  · field_simp
    linarith only [hn]
  · field_simp
    linarith only [congrArg (fun x => b*x) hn,congrArg (fun x => a^2*x) hp,
      congrArg (fun x => l*(Z+a)*x) hA]

lemma scale_jf {n p l t N P J F j f : ℚ}
    (hl : 0 < l) (ht : 0 < t) (hN : N=n/l/t) (hP : P=p*t/l)
    (hj : j=n*p-2*l^2-4*n*l+n^2)
    (hf : f=(p-l)*(n*(p-2*l)-2*l^2)-l*(n+2*l)^2)
    (hJ : J=j/l^2) (hF : F=f*t/l^3) :
    J=N*P-2-4*N*t+N^2*t^2 ∧ F=(P-t)*(N*(P-2*t)-2)-t*(N*t+2)^2 := by
  rw [hJ,hF,hj,hf,hN,hP]
  constructor <;> field_simp

lemma scale_i {r l n w Z i D : ℚ}
    (hr : 0 < r) (hl : 0 < l) (hw : 0 ≤ w) (hn : 0 ≤ n) (hn2 : n ≤ 2*l/3)
    (hr' : r=1/Z) (hD : D=w*l*Z) (hi : Z*i=n^2+3*n*l+3*l^2+n*D+D^2) :
    i ≤ 8*l^2*max r (w^2/r) := by
  let I := max r (w^2/r)
  have hrZ : r*Z=1 := by
    rw [hr']
    exact one_div_mul_cancel (by intro h;rw [h,div_zero] at hr';linarith only [hr,hr'])
  have hw' : w ≤ I := by
    rcases le_total w r with h|h
    · exact h.trans (le_max_left _ _)
    exact le_trans ((le_div_iff₀ hr).mpr (by nlinarith only [h,hw])) (le_max_right _ _)
  have h : i=r*n^2+3*r*n*l+3*r*l^2+n*w*l+w^2/r*l^2 := by
    rw [hD] at hi
    apply mul_left_cancel₀ hr.ne'
    have h1 : r^2*(Z*i)=r*i := by
      rw [show r^2*(Z*i)=r*(r*Z)*i by ring,hrZ,mul_one]
    rw [← h1,hi]
    field_simp
    linarith only [congrArg (fun x => n*l*r*w*x) hrZ,
      congrArg (fun x => l^2*w^2*x) (congrArg (fun x => x^2) hrZ)]
  have h1 : r ≤ I := le_max_left _ _
  have h2 : w^2/r ≤ I := le_max_right _ _
  have hn1 : n ≤ l := by linarith only [hn2,hl]
  have h3 := mul_le_mul h1 (pow_le_pow_left₀ hn hn1 2) (sq_nonneg n) (hr.le.trans h1)
  have h4 := mul_le_mul_of_nonneg_right (mul_le_mul h1 hn2 hn (hr.le.trans h1)) hl.le
  have h5 := mul_le_mul_of_nonneg_right (mul_le_mul hn1 hw' hw hl.le) hl.le
  change i ≤ 8*l^2*I
  linarith only [h,h3,h4,h5,mul_le_mul_of_nonneg_right h1 (sq_nonneg l),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg l)]

lemma scale_v {t n p l X N P v η z : ℚ} (ht : 0 < t) (hl : 0 < l)
    (hN : N=n/l/t) (hP : P=p*t/l) (hz : z=v*X*t^2/l)
    (hv : l*X*v=p^2+(n-l)*p+n^2+η*n*l+l^2) :
    z=P^2+(N*t-1)*P*t+((N*t)^2+η*N*t+1)*t^2 := by
  rw [hN,hP,hz]
  field_simp
  linarith only [hv]

lemma scale_V {t n p l X U N P v V z s d c r : ℚ} (ht : 0 < t) (hl : 0 < l)
    (hx : 0 < X) (hu : 0 < U)
    (hN : N=n/l/t) (hP : P=p*t/l) (hz : z=v*X*t^2/l)
    (hr : r=1/(X*U)) (hs : s=z*r/t) (hd : d=3*V*X*t/(U*l))
    (hV : (X*V=v+U*(3*p+n-l) ∧ c=9) ∨ (X*V=v+U*(p+n) ∧ c=3)) :
    (d=3*(s+3*P+N*t^2-t) ∧ c=9) ∨ (d=3*(s+P+N*t^2) ∧ c=3) := by
  rw [hs,hz,hr,hd,hN,hP]
  rcases hV with ⟨h,hc⟩|⟨h,hc⟩
  · left
    refine ⟨?_,hc⟩
    field_simp
    linarith only [h]
  right
  refine ⟨?_,hc⟩
  field_simp
  linarith only [h]

end TailAC

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace TailAC
open Cost

private lemma ac_mul {a b : ℚ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a*b := by
  nlinarith only [ha,hb]

private lemma ac_pow {a : ℚ} (ha : 1 ≤ a) (n : ℕ) : 1 ≤ a^n := by
  simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 1) ha n

set_option maxHeartbeats 500000 in
private lemma cut0 {v : Bases} {D l T r w A I : ℚ} (hv : ok v)
    (ml : rep v l ⟨0,0,1,0,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩)
    (mT : rep v T ⟨0,0,0,0,0,0,1⟩ ⟨0,0,0,0,0,0,0⟩)
    (m2 : rep v D ⟨1,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩)
    (mr : rep v r ⟨0,0,0,0,0,0,0⟩ ⟨0,1,0,1,0,0,0⟩)
    (mw : rep v w ⟨0,0,0,1,0,1,0⟩ ⟨0,1,1,0,0,0,0⟩)
    (mA : rep v A ⟨0,0,0,1,2,1,0⟩ ⟨0,1,1,0,0,0,0⟩)
    (hI : I=max r (w^2/r))
    (c0 : min l T ≤ D^10*l^2*max I A) :
    cmp v ⟨0,1,0,1,0,0,0⟩ ⟨10,0,1,0,0,0,0⟩ ∨
      cmp v ⟨0,1,1,0,0,0,0⟩ ⟨10,0,0,3,0,2,0⟩ ∨
      cmp v ⟨0,1,0,0,0,0,0⟩ ⟨10,0,0,1,2,1,0⟩ ∨
      cmp v ⟨0,1,0,1,0,0,1⟩ ⟨10,0,2,0,0,0,0⟩ ∨
      cmp v ⟨0,1,0,0,0,0,1⟩ ⟨10,0,0,3,0,2,0⟩ ∨
      cmp v ⟨0,1,0,0,0,0,1⟩ ⟨10,0,1,1,2,1,0⟩ := by
    rw [hI] at c0
    rcases sel_min (fun z => z ≤ (((D^10)*(l^2))*(max (max r ((w^2)/r)) A))) c0 with z0|z0
    · rcases sel_max (fun z => l ≤ (((D^10)*(l^2))*z)) z0 with z0|z0
      · rcases sel_max (fun z => l ≤ (((D^10)*(l^2))*z)) z0 with z0|z0
        · refine .inl ?_
          exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv ml (rep.mul (rep.mul (rep.pow 10 m2) (rep.pow 2 ml)) mr) z0) (by decide) rfl
        · refine .inr (.inl ?_)
          exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv ml (rep.mul (rep.mul (rep.pow 10 m2) (rep.pow 2 ml)) (rep.div (rep.pow 2 mw) mr)) z0) (by decide) rfl
      · refine .inr (.inr (.inl ?_))
        exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv ml (rep.mul (rep.mul (rep.pow 10 m2) (rep.pow 2 ml)) mA) z0) (by decide) rfl
    · rcases sel_max (fun z => T ≤ (((D^10)*(l^2))*z)) z0 with z0|z0
      · rcases sel_max (fun z => T ≤ (((D^10)*(l^2))*z)) z0 with z0|z0
        · refine .inr (.inr (.inr (.inl ?_)))
          exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 10 m2) (rep.pow 2 ml)) mr) z0) (by decide) rfl
        · refine .inr (.inr (.inr (.inr (.inl ?_))))
          exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 10 m2) (rep.pow 2 ml)) (rep.div (rep.pow 2 mw) mr)) z0) (by decide) rfl
      · refine .inr (.inr (.inr (.inr (.inr (?_)))))
        exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 10 m2) (rep.pow 2 ml)) mA) z0) (by decide) rfl

set_option maxHeartbeats 500000 in
private lemma cut1 {v : Bases} {D t l T r w A I J : ℚ} (hv : ok v)
    (ml : rep v l ⟨0,0,1,0,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩)
    (mT : rep v T ⟨0,0,0,0,0,0,1⟩ ⟨0,0,0,0,0,0,0⟩)
    (m2 : rep v D ⟨1,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩)
    (mt : rep v t ⟨0,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0⟩)
    (mr : rep v r ⟨0,0,0,0,0,0,0⟩ ⟨0,1,0,1,0,0,0⟩)
    (mw : rep v w ⟨0,0,0,1,0,1,0⟩ ⟨0,1,1,0,0,0,0⟩)
    (mA : rep v A ⟨0,0,0,1,2,1,0⟩ ⟨0,1,1,0,0,0,0⟩)
    (hI : I=max r (w^2/r))
    (hJ : J=max (t^3) (max r (t*w)))
    (c1 : T ≤ D^14*l^2*max J (max I (max A (t^2)))) :
    cmp v ⟨0,1,0,1,0,0,1⟩ ⟨14,0,2,0,0,0,0⟩ ∨
      cmp v ⟨0,1,0,0,0,0,1⟩ ⟨14,0,0,3,0,2,0⟩ ∨
      cmp v ⟨0,1,0,0,0,0,1⟩ ⟨14,0,1,1,2,1,0⟩ ∨
      cmp v ⟨0,0,0,0,2,0,1⟩ ⟨14,0,2,0,0,0,0⟩ := by
    rw [hJ,hI] at c1
    rcases sel_max (fun z => T ≤ (((D^14)*(l^2))*z)) c1 with z0|z0
    · rcases sel_max (fun z => T ≤ (((D^14)*(l^2))*z)) z0 with z0|z0
      · refine .inr (.inr (.inr (?_)))
        exact finish 1 ⟨0,0,0,0,1,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 14 m2) (rep.pow 2 ml)) (rep.pow 3 mt)) z0) (by decide) rfl
      · rcases sel_max (fun z => T ≤ (((D^14)*(l^2))*z)) z0 with z0|z0
        · refine .inl ?_
          exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 14 m2) (rep.pow 2 ml)) mr) z0) (by decide) rfl
        · refine .inr (.inr (.inl ?_))
          exact finish 1 ⟨0,0,0,0,3,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 14 m2) (rep.pow 2 ml)) (rep.mul mt mw)) z0) (by decide) rfl
    · rcases sel_max (fun z => T ≤ (((D^14)*(l^2))*z)) z0 with z0|z0
      · rcases sel_max (fun z => T ≤ (((D^14)*(l^2))*z)) z0 with z0|z0
        · refine .inl ?_
          exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 14 m2) (rep.pow 2 ml)) mr) z0) (by decide) rfl
        · refine .inr (.inl ?_)
          exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 14 m2) (rep.pow 2 ml)) (rep.div (rep.pow 2 mw) mr)) z0) (by decide) rfl
      · rcases sel_max (fun z => T ≤ (((D^14)*(l^2))*z)) z0 with z0|z0
        · refine .inr (.inr (.inl ?_))
          exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 14 m2) (rep.pow 2 ml)) mA) z0) (by decide) rfl
        · refine .inr (.inr (.inr (?_)))
          exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 14 m2) (rep.pow 2 ml)) (rep.pow 2 mt)) z0) (by decide) rfl

set_option maxHeartbeats 500000 in
private lemma cut2 {v : Bases} {D t y l T r w A J F : ℚ} (hv : ok v)
    (ml : rep v l ⟨0,0,1,0,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩)
    (my : rep v y ⟨0,0,0,0,1,0,0⟩ ⟨0,0,0,0,0,0,0⟩)
    (mT : rep v T ⟨0,0,0,0,0,0,1⟩ ⟨0,0,0,0,0,0,0⟩)
    (m2 : rep v D ⟨1,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩)
    (mt : rep v t ⟨0,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0⟩)
    (mr : rep v r ⟨0,0,0,0,0,0,0⟩ ⟨0,1,0,1,0,0,0⟩)
    (mw : rep v w ⟨0,0,0,1,0,1,0⟩ ⟨0,1,1,0,0,0,0⟩)
    (mA : rep v A ⟨0,0,0,1,2,1,0⟩ ⟨0,1,1,0,0,0,0⟩)
    (hJ : J=max (t^3) (max r (t*w)))
    (hF : F=max (r*y) w)
    (c2 : T ≤ D^16*l^3*max (t^3) (max J (max (t^2*A) F))) :
    cmp v ⟨0,0,0,0,3,0,1⟩ ⟨16,0,3,0,0,0,0⟩ ∨
      cmp v ⟨0,1,0,1,0,0,1⟩ ⟨16,0,3,0,1,0,0⟩ ∨
      cmp v ⟨0,1,0,0,0,0,1⟩ ⟨16,0,2,1,0,1,0⟩ := by
    rw [hJ,hF] at c2
    rcases sel_max (fun z => T ≤ (((D^16)*(l^3))*z)) c2 with z0|z0
    · refine .inl ?_
      exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 16 m2) (rep.pow 3 ml)) (rep.pow 3 mt)) z0) (by decide) rfl
    · rcases sel_max (fun z => T ≤ (((D^16)*(l^3))*z)) z0 with z0|z0
      · rcases sel_max (fun z => T ≤ (((D^16)*(l^3))*z)) z0 with z0|z0
        · refine .inl ?_
          exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 16 m2) (rep.pow 3 ml)) (rep.pow 3 mt)) z0) (by decide) rfl
        · rcases sel_max (fun z => T ≤ (((D^16)*(l^3))*z)) z0 with z0|z0
          · refine .inr (.inl ?_)
            exact finish 1 ⟨0,0,0,0,1,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 16 m2) (rep.pow 3 ml)) mr) z0) (by decide) rfl
          · refine .inr (.inr (?_))
            exact finish 1 ⟨0,0,0,0,1,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 16 m2) (rep.pow 3 ml)) (rep.mul mt mw)) z0) (by decide) rfl
      · rcases sel_max (fun z => T ≤ (((D^16)*(l^3))*z)) z0 with z0|z0
        · refine .inr (.inr (?_))
          exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 16 m2) (rep.pow 3 ml)) (rep.mul (rep.pow 2 mt) mA)) z0) (by decide) rfl
        · rcases sel_max (fun z => T ≤ (((D^16)*(l^3))*z)) z0 with z0|z0
          · refine .inr (.inl ?_)
            exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 16 m2) (rep.pow 3 ml)) (rep.mul mr my)) z0) (by decide) rfl
          · refine .inr (.inr (?_))
            exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 16 m2) (rep.pow 3 ml)) mw) z0) (by decide) rfl

set_option maxHeartbeats 500000 in
private lemma cut3 {v : Bases} {D t y l T r w A B F : ℚ} (hv : ok v)
    (ml : rep v l ⟨0,0,1,0,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩)
    (my : rep v y ⟨0,0,0,0,1,0,0⟩ ⟨0,0,0,0,0,0,0⟩)
    (mT : rep v T ⟨0,0,0,0,0,0,1⟩ ⟨0,0,0,0,0,0,0⟩)
    (m2 : rep v D ⟨1,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩)
    (mt : rep v t ⟨0,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0⟩)
    (mr : rep v r ⟨0,0,0,0,0,0,0⟩ ⟨0,1,0,1,0,0,0⟩)
    (mw : rep v w ⟨0,0,0,1,0,1,0⟩ ⟨0,1,1,0,0,0,0⟩)
    (mA : rep v A ⟨0,0,0,1,2,1,0⟩ ⟨0,1,1,0,0,0,0⟩)
    (mB : rep v B ⟨0,0,0,0,4,1,0⟩ ⟨0,2,1,0,0,0,0⟩)
    (hF : F=max (r*y) w)
    (c3 : T ≤ D^32*l^3*max (t^5) (max r (max (t*w) (max w (max (A*r) (max B F)))))) :
    cmp v ⟨0,0,0,0,5,0,1⟩ ⟨32,0,3,0,0,0,0⟩ ∨
      cmp v ⟨0,1,0,1,0,0,1⟩ ⟨32,0,3,0,1,0,0⟩ ∨
      cmp v ⟨0,1,0,0,0,0,1⟩ ⟨32,0,2,1,0,1,0⟩ ∨
      cmp v ⟨0,2,0,0,0,0,1⟩ ⟨32,0,2,0,4,1,0⟩ := by
    rw [hF] at c3
    rcases sel_max (fun z => T ≤ (((D^32)*(l^3))*z)) c3 with z0|z0
    · refine .inl ?_
      exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 32 m2) (rep.pow 3 ml)) (rep.pow 5 mt)) z0) (by decide) rfl
    · rcases sel_max (fun z => T ≤ (((D^32)*(l^3))*z)) z0 with z0|z0
      · refine .inr (.inl ?_)
        exact finish 1 ⟨0,0,0,0,1,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 32 m2) (rep.pow 3 ml)) mr) z0) (by decide) rfl
      · rcases sel_max (fun z => T ≤ (((D^32)*(l^3))*z)) z0 with z0|z0
        · refine .inr (.inr (.inl ?_))
          exact finish 1 ⟨0,0,0,0,1,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 32 m2) (rep.pow 3 ml)) (rep.mul mt mw)) z0) (by decide) rfl
        · rcases sel_max (fun z => T ≤ (((D^32)*(l^3))*z)) z0 with z0|z0
          · refine .inr (.inr (.inl ?_))
            exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 32 m2) (rep.pow 3 ml)) mw) z0) (by decide) rfl
          · rcases sel_max (fun z => T ≤ (((D^32)*(l^3))*z)) z0 with z0|z0
            · refine .inr (.inr (.inr (?_)))
              exact finish 1 ⟨0,0,0,0,2,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 32 m2) (rep.pow 3 ml)) (rep.mul mA mr)) z0) (by decide) rfl
            · rcases sel_max (fun z => T ≤ (((D^32)*(l^3))*z)) z0 with z0|z0
              · refine .inr (.inr (.inr (?_)))
                exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 32 m2) (rep.pow 3 ml)) mB) z0) (by decide) rfl
              · rcases sel_max (fun z => T ≤ (((D^32)*(l^3))*z)) z0 with z0|z0
                · refine .inr (.inl ?_)
                  exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 32 m2) (rep.pow 3 ml)) (rep.mul mr my)) z0) (by decide) rfl
                · refine .inr (.inr (.inl ?_))
                  exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 32 m2) (rep.pow 3 ml)) mw) z0) (by decide) rfl

set_option maxHeartbeats 500000 in
private lemma cut4 {v : Bases} {D t X l T r w A I : ℚ} (hv : ok v)
    (mX : rep v X ⟨0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩)
    (ml : rep v l ⟨0,0,1,0,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩)
    (mT : rep v T ⟨0,0,0,0,0,0,1⟩ ⟨0,0,0,0,0,0,0⟩)
    (m2 : rep v D ⟨1,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩)
    (mt : rep v t ⟨0,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0⟩)
    (mr : rep v r ⟨0,0,0,0,0,0,0⟩ ⟨0,1,0,1,0,0,0⟩)
    (mw : rep v w ⟨0,0,0,1,0,1,0⟩ ⟨0,1,1,0,0,0,0⟩)
    (mA : rep v A ⟨0,0,0,1,2,1,0⟩ ⟨0,1,1,0,0,0,0⟩)
    (hI : I=max r (w^2/r))
    (c4 : min (l^3) (X*T)*t^2 ≤ D^16*l^3*max (t^3) (max r (max (t*w) (max I A)))) :
    cmp v ⟨0,0,0,0,1,0,0⟩ ⟨16,0,0,0,0,0,0⟩ ∨
      cmp v ⟨0,1,0,1,0,0,0⟩ ⟨16,0,0,0,2,0,0⟩ ∨
      cmp v ⟨0,1,2,0,0,0,0⟩ ⟨16,0,0,3,2,2,0⟩ ∨
      cmp v ⟨0,1,1,0,0,0,0⟩ ⟨16,0,0,1,4,1,0⟩ ∨
      cmp v ⟨0,1,0,0,1,0,1⟩ ⟨16,0,3,0,0,0,0⟩ ∨
      cmp v ⟨0,2,0,1,0,0,1⟩ ⟨16,0,3,0,2,0,0⟩ ∨
      cmp v ⟨0,2,0,0,0,0,1⟩ ⟨16,0,1,3,2,2,0⟩ ∨
      cmp v ⟨0,2,0,0,0,0,1⟩ ⟨16,0,2,1,4,1,0⟩ := by
    rw [hI] at c4
    rcases sel_min (fun z => (z*(t^2)) ≤ (((D^16)*(l^3))*(max (t^3) (max r (max (t*w) (max (max r ((w^2)/r)) A)))))) c4 with z0|z0
    · rcases sel_max (fun z => ((l^3)*(t^2)) ≤ (((D^16)*(l^3))*z)) z0 with z0|z0
      · refine .inl ?_
        exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv (rep.mul (rep.pow 3 ml) (rep.pow 2 mt)) (rep.mul (rep.mul (rep.pow 16 m2) (rep.pow 3 ml)) (rep.pow 3 mt)) z0) (by decide) rfl
      · rcases sel_max (fun z => ((l^3)*(t^2)) ≤ (((D^16)*(l^3))*z)) z0 with z0|z0
        · refine .inr (.inl ?_)
          exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv (rep.mul (rep.pow 3 ml) (rep.pow 2 mt)) (rep.mul (rep.mul (rep.pow 16 m2) (rep.pow 3 ml)) mr) z0) (by decide) rfl
        · rcases sel_max (fun z => ((l^3)*(t^2)) ≤ (((D^16)*(l^3))*z)) z0 with z0|z0
          · refine .inr (.inr (.inr (.inl ?_)))
            exact finish 1 ⟨0,0,0,0,3,0,0⟩ hv (rep.le hv (rep.mul (rep.pow 3 ml) (rep.pow 2 mt)) (rep.mul (rep.mul (rep.pow 16 m2) (rep.pow 3 ml)) (rep.mul mt mw)) z0) (by decide) rfl
          · rcases sel_max (fun z => ((l^3)*(t^2)) ≤ (((D^16)*(l^3))*z)) z0 with z0|z0
            · rcases sel_max (fun z => ((l^3)*(t^2)) ≤ (((D^16)*(l^3))*z)) z0 with z0|z0
              · refine .inr (.inl ?_)
                exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv (rep.mul (rep.pow 3 ml) (rep.pow 2 mt)) (rep.mul (rep.mul (rep.pow 16 m2) (rep.pow 3 ml)) mr) z0) (by decide) rfl
              · refine .inr (.inr (.inl ?_))
                exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv (rep.mul (rep.pow 3 ml) (rep.pow 2 mt)) (rep.mul (rep.mul (rep.pow 16 m2) (rep.pow 3 ml)) (rep.div (rep.pow 2 mw) mr)) z0) (by decide) rfl
            · refine .inr (.inr (.inr (.inl ?_)))
              exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv (rep.mul (rep.pow 3 ml) (rep.pow 2 mt)) (rep.mul (rep.mul (rep.pow 16 m2) (rep.pow 3 ml)) mA) z0) (by decide) rfl
    · rcases sel_max (fun z => ((X*T)*(t^2)) ≤ (((D^16)*(l^3))*z)) z0 with z0|z0
      · refine .inr (.inr (.inr (.inr (.inl ?_))))
        exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv (rep.mul (rep.mul mX mT) (rep.pow 2 mt)) (rep.mul (rep.mul (rep.pow 16 m2) (rep.pow 3 ml)) (rep.pow 3 mt)) z0) (by decide) rfl
      · rcases sel_max (fun z => ((X*T)*(t^2)) ≤ (((D^16)*(l^3))*z)) z0 with z0|z0
        · refine .inr (.inr (.inr (.inr (.inr (.inl ?_)))))
          exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv (rep.mul (rep.mul mX mT) (rep.pow 2 mt)) (rep.mul (rep.mul (rep.pow 16 m2) (rep.pow 3 ml)) mr) z0) (by decide) rfl
        · rcases sel_max (fun z => ((X*T)*(t^2)) ≤ (((D^16)*(l^3))*z)) z0 with z0|z0
          · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (?_)))))))
            exact finish 1 ⟨0,0,0,0,3,0,0⟩ hv (rep.le hv (rep.mul (rep.mul mX mT) (rep.pow 2 mt)) (rep.mul (rep.mul (rep.pow 16 m2) (rep.pow 3 ml)) (rep.mul mt mw)) z0) (by decide) rfl
          · rcases sel_max (fun z => ((X*T)*(t^2)) ≤ (((D^16)*(l^3))*z)) z0 with z0|z0
            · rcases sel_max (fun z => ((X*T)*(t^2)) ≤ (((D^16)*(l^3))*z)) z0 with z0|z0
              · refine .inr (.inr (.inr (.inr (.inr (.inl ?_)))))
                exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv (rep.mul (rep.mul mX mT) (rep.pow 2 mt)) (rep.mul (rep.mul (rep.pow 16 m2) (rep.pow 3 ml)) mr) z0) (by decide) rfl
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))
                exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv (rep.mul (rep.mul mX mT) (rep.pow 2 mt)) (rep.mul (rep.mul (rep.pow 16 m2) (rep.pow 3 ml)) (rep.div (rep.pow 2 mw) mr)) z0) (by decide) rfl
            · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (?_)))))))
              exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv (rep.mul (rep.mul mX mT) (rep.pow 2 mt)) (rep.mul (rep.mul (rep.pow 16 m2) (rep.pow 3 ml)) mA) z0) (by decide) rfl

set_option maxHeartbeats 500000 in
private lemma cut5 {v : Bases} {D t X l T r w A : ℚ} (hv : ok v)
    (mX : rep v X ⟨0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩)
    (ml : rep v l ⟨0,0,1,0,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩)
    (mT : rep v T ⟨0,0,0,0,0,0,1⟩ ⟨0,0,0,0,0,0,0⟩)
    (m1 : rep v 1 ⟨0,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩)
    (m2 : rep v D ⟨1,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩)
    (mt : rep v t ⟨0,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0⟩)
    (mr : rep v r ⟨0,0,0,0,0,0,0⟩ ⟨0,1,0,1,0,0,0⟩)
    (mw : rep v w ⟨0,0,0,1,0,1,0⟩ ⟨0,1,1,0,0,0,0⟩)
    (mA : rep v A ⟨0,0,0,1,2,1,0⟩ ⟨0,1,1,0,0,0,0⟩)
    (c5 : t ≤ D^24*max 1 (max (l^5/(X*T^2)) (l^2/T))*max (t^3) (max A (max w r))) :
    cmp v ⟨0,0,0,0,2,0,0⟩ ⟨24,0,0,0,0,0,0⟩ ∨
      cmp v ⟨0,1,1,0,0,0,0⟩ ⟨24,0,0,1,3,1,0⟩ ∨
      cmp v ⟨0,1,0,1,0,0,0⟩ ⟨24,0,0,0,1,0,0⟩ ∨
      cmp v ⟨0,1,0,0,2,0,2⟩ ⟨24,0,5,0,0,0,0⟩ ∨
      cmp v ⟨0,2,0,0,0,0,2⟩ ⟨24,0,4,1,3,1,0⟩ ∨
      cmp v ⟨0,2,0,1,0,0,2⟩ ⟨24,0,5,0,1,0,0⟩ ∨
      cmp v ⟨0,0,0,0,2,0,1⟩ ⟨24,0,2,0,0,0,0⟩ ∨
      cmp v ⟨0,1,0,0,0,0,1⟩ ⟨24,0,1,1,3,1,0⟩ ∨
      cmp v ⟨0,1,0,1,0,0,1⟩ ⟨24,0,2,0,1,0,0⟩ := by
    rcases sel_max (fun z => t ≤ (((D^24)*z)*(max (t^3) (max A (max w r))))) c5 with z0|z0
    · rcases sel_max (fun z => t ≤ (((D^24)*1)*z)) z0 with z0|z0
      · refine .inl ?_
        exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mt (rep.mul (rep.mul (rep.pow 24 m2) m1) (rep.pow 3 mt)) z0) (by decide) rfl
      · rcases sel_max (fun z => t ≤ (((D^24)*1)*z)) z0 with z0|z0
        · refine .inr (.inl ?_)
          exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mt (rep.mul (rep.mul (rep.pow 24 m2) m1) mA) z0) (by decide) rfl
        · rcases sel_max (fun z => t ≤ (((D^24)*1)*z)) z0 with z0|z0
          · refine .inr (.inl ?_)
            exact finish 1 ⟨0,0,0,0,2,0,0⟩ hv (rep.le hv mt (rep.mul (rep.mul (rep.pow 24 m2) m1) mw) z0) (by decide) rfl
          · refine .inr (.inr (.inl ?_))
            exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mt (rep.mul (rep.mul (rep.pow 24 m2) m1) mr) z0) (by decide) rfl
    · rcases sel_max (fun z => t ≤ (((D^24)*z)*(max (t^3) (max A (max w r))))) z0 with z0|z0
      · rcases sel_max (fun z => t ≤ (((D^24)*((l^5)/(X*(T^2))))*z)) z0 with z0|z0
        · refine .inr (.inr (.inr (.inl ?_)))
          exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mt (rep.mul (rep.mul (rep.pow 24 m2) (rep.div (rep.pow 5 ml) (rep.mul mX (rep.pow 2 mT)))) (rep.pow 3 mt)) z0) (by decide) rfl
        · rcases sel_max (fun z => t ≤ (((D^24)*((l^5)/(X*(T^2))))*z)) z0 with z0|z0
          · refine .inr (.inr (.inr (.inr (.inl ?_))))
            exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mt (rep.mul (rep.mul (rep.pow 24 m2) (rep.div (rep.pow 5 ml) (rep.mul mX (rep.pow 2 mT)))) mA) z0) (by decide) rfl
          · rcases sel_max (fun z => t ≤ (((D^24)*((l^5)/(X*(T^2))))*z)) z0 with z0|z0
            · refine .inr (.inr (.inr (.inr (.inl ?_))))
              exact finish 1 ⟨0,0,0,0,2,0,0⟩ hv (rep.le hv mt (rep.mul (rep.mul (rep.pow 24 m2) (rep.div (rep.pow 5 ml) (rep.mul mX (rep.pow 2 mT)))) mw) z0) (by decide) rfl
            · refine .inr (.inr (.inr (.inr (.inr (.inl ?_)))))
              exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mt (rep.mul (rep.mul (rep.pow 24 m2) (rep.div (rep.pow 5 ml) (rep.mul mX (rep.pow 2 mT)))) mr) z0) (by decide) rfl
      · rcases sel_max (fun z => t ≤ (((D^24)*((l^2)/T))*z)) z0 with z0|z0
        · refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))
          exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mt (rep.mul (rep.mul (rep.pow 24 m2) (rep.div (rep.pow 2 ml) mT)) (rep.pow 3 mt)) z0) (by decide) rfl
        · rcases sel_max (fun z => t ≤ (((D^24)*((l^2)/T))*z)) z0 with z0|z0
          · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))
            exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mt (rep.mul (rep.mul (rep.pow 24 m2) (rep.div (rep.pow 2 ml) mT)) mA) z0) (by decide) rfl
          · rcases sel_max (fun z => t ≤ (((D^24)*((l^2)/T))*z)) z0 with z0|z0
            · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))
              exact finish 1 ⟨0,0,0,0,2,0,0⟩ hv (rep.le hv mt (rep.mul (rep.mul (rep.pow 24 m2) (rep.div (rep.pow 2 ml) mT)) mw) z0) (by decide) rfl
            · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (?_))))))))
              exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mt (rep.mul (rep.mul (rep.pow 24 m2) (rep.div (rep.pow 2 ml) mT)) mr) z0) (by decide) rfl

set_option maxHeartbeats 500000 in
private lemma cut6 {v : Bases} {D t l r w I J : ℚ} (hv : ok v)
    (ml : rep v l ⟨0,0,1,0,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩)
    (m2 : rep v D ⟨1,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩)
    (mt : rep v t ⟨0,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0⟩)
    (mr : rep v r ⟨0,0,0,0,0,0,0⟩ ⟨0,1,0,1,0,0,0⟩)
    (mw : rep v w ⟨0,0,0,1,0,1,0⟩ ⟨0,1,1,0,0,0,0⟩)
    (hI : I=max r (w^2/r))
    (hJ : J=max (t^3) (max r (t*w)))
    (c6 : l ≤ D^9*l^2*max J (max I (t^2))) :
    cmp v ⟨0,1,0,1,0,0,0⟩ ⟨9,0,1,0,0,0,0⟩ ∨
      cmp v ⟨0,1,1,0,0,0,0⟩ ⟨9,0,0,3,0,2,0⟩ ∨
      cmp v ⟨0,0,0,0,2,0,0⟩ ⟨9,0,1,0,0,0,0⟩ ∨
      cmp v ⟨0,1,0,0,1,0,0⟩ ⟨9,0,0,1,0,1,0⟩ := by
    rw [hJ,hI] at c6
    rcases sel_max (fun z => l ≤ (((D^9)*(l^2))*z)) c6 with z0|z0
    · rcases sel_max (fun z => l ≤ (((D^9)*(l^2))*z)) z0 with z0|z0
      · refine .inr (.inr (.inl ?_))
        exact finish 1 ⟨0,0,0,0,1,0,0⟩ hv (rep.le hv ml (rep.mul (rep.mul (rep.pow 9 m2) (rep.pow 2 ml)) (rep.pow 3 mt)) z0) (by decide) rfl
      · rcases sel_max (fun z => l ≤ (((D^9)*(l^2))*z)) z0 with z0|z0
        · refine .inl ?_
          exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv ml (rep.mul (rep.mul (rep.pow 9 m2) (rep.pow 2 ml)) mr) z0) (by decide) rfl
        · refine .inr (.inr (.inr (?_)))
          exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv ml (rep.mul (rep.mul (rep.pow 9 m2) (rep.pow 2 ml)) (rep.mul mt mw)) z0) (by decide) rfl
    · rcases sel_max (fun z => l ≤ (((D^9)*(l^2))*z)) z0 with z0|z0
      · rcases sel_max (fun z => l ≤ (((D^9)*(l^2))*z)) z0 with z0|z0
        · refine .inl ?_
          exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv ml (rep.mul (rep.mul (rep.pow 9 m2) (rep.pow 2 ml)) mr) z0) (by decide) rfl
        · refine .inr (.inl ?_)
          exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv ml (rep.mul (rep.mul (rep.pow 9 m2) (rep.pow 2 ml)) (rep.div (rep.pow 2 mw) mr)) z0) (by decide) rfl
      · refine .inr (.inr (.inl ?_))
        exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv ml (rep.mul (rep.mul (rep.pow 9 m2) (rep.pow 2 ml)) (rep.pow 2 mt)) z0) (by decide) rfl

set_option maxHeartbeats 500000 in
private lemma cut7 {v : Bases} {D t l T r w A I J : ℚ} (hv : ok v)
    (ml : rep v l ⟨0,0,1,0,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩)
    (mT : rep v T ⟨0,0,0,0,0,0,1⟩ ⟨0,0,0,0,0,0,0⟩)
    (m2 : rep v D ⟨1,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩)
    (mt : rep v t ⟨0,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0⟩)
    (mr : rep v r ⟨0,0,0,0,0,0,0⟩ ⟨0,1,0,1,0,0,0⟩)
    (mw : rep v w ⟨0,0,0,1,0,1,0⟩ ⟨0,1,1,0,0,0,0⟩)
    (mA : rep v A ⟨0,0,0,1,2,1,0⟩ ⟨0,1,1,0,0,0,0⟩)
    (hI : I=max r (w^2/r))
    (hJ : J=max (t^3) (max r (t*w)))
    (c7 : T ≤ D^14*l^2*max J (max I (max t (t*A)))) :
    cmp v ⟨0,1,0,1,0,0,1⟩ ⟨14,0,2,0,0,0,0⟩ ∨
      cmp v ⟨0,1,0,0,0,0,1⟩ ⟨14,0,0,3,0,2,0⟩ ∨
      cmp v ⟨0,0,0,0,1,0,1⟩ ⟨14,0,2,0,0,0,0⟩ ∨
      cmp v ⟨0,1,0,0,0,0,1⟩ ⟨14,0,1,1,1,1,0⟩ := by
    rw [hJ,hI] at c7
    rcases sel_max (fun z => T ≤ (((D^14)*(l^2))*z)) c7 with z0|z0
    · rcases sel_max (fun z => T ≤ (((D^14)*(l^2))*z)) z0 with z0|z0
      · refine .inr (.inr (.inl ?_))
        exact finish 1 ⟨0,0,0,0,2,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 14 m2) (rep.pow 2 ml)) (rep.pow 3 mt)) z0) (by decide) rfl
      · rcases sel_max (fun z => T ≤ (((D^14)*(l^2))*z)) z0 with z0|z0
        · refine .inl ?_
          exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 14 m2) (rep.pow 2 ml)) mr) z0) (by decide) rfl
        · refine .inr (.inr (.inr (?_)))
          exact finish 1 ⟨0,0,0,0,2,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 14 m2) (rep.pow 2 ml)) (rep.mul mt mw)) z0) (by decide) rfl
    · rcases sel_max (fun z => T ≤ (((D^14)*(l^2))*z)) z0 with z0|z0
      · rcases sel_max (fun z => T ≤ (((D^14)*(l^2))*z)) z0 with z0|z0
        · refine .inl ?_
          exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 14 m2) (rep.pow 2 ml)) mr) z0) (by decide) rfl
        · refine .inr (.inl ?_)
          exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 14 m2) (rep.pow 2 ml)) (rep.div (rep.pow 2 mw) mr)) z0) (by decide) rfl
      · rcases sel_max (fun z => T ≤ (((D^14)*(l^2))*z)) z0 with z0|z0
        · refine .inr (.inr (.inl ?_))
          exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 14 m2) (rep.pow 2 ml)) mt) z0) (by decide) rfl
        · refine .inr (.inr (.inr (?_)))
          exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mT (rep.mul (rep.mul (rep.pow 14 m2) (rep.pow 2 ml)) (rep.mul mt mA)) z0) (by decide) rfl

set_option maxHeartbeats 500000 in
private lemma cut8 {v : Bases} {y X U l W T : ℚ} (hv : ok v)
    (mX : rep v X ⟨0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩)
    (ml : rep v l ⟨0,0,1,0,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩)
    (mU : rep v U ⟨0,0,0,1,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩)
    (my : rep v y ⟨0,0,0,0,1,0,0⟩ ⟨0,0,0,0,0,0,0⟩)
    (mW : rep v W ⟨0,0,0,0,0,1,0⟩ ⟨0,0,0,0,0,0,0⟩)
    (mT : rep v T ⟨0,0,0,0,0,0,1⟩ ⟨0,0,0,0,0,0,0⟩)
    (m4 : rep v 4 ⟨2,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩)
    (hT : min (l^2) (min X (U^2*y^4/(4*W*l))) ≤ T) :
    cmp v ⟨0,0,2,0,0,0,0⟩ ⟨0,0,0,0,0,0,1⟩ ∨
      cmp v ⟨0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1⟩ ∨
      cmp v ⟨0,0,0,2,4,0,0⟩ ⟨2,0,1,0,0,1,1⟩ := by
    rcases sel_min (fun z => z ≤ T) hT with z0|z0
    · refine .inl ?_
      exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv (rep.pow 2 ml) mT z0) (by decide) rfl
    · rcases sel_min (fun z => z ≤ T) z0 with z0|z0
      · refine .inr (.inl ?_)
        exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv mX mT z0) (by decide) rfl
      · refine .inr (.inr (?_))
        exact finish 1 ⟨0,0,0,0,0,0,0⟩ hv (rep.le hv (rep.div (rep.mul (rep.pow 2 mU) (rep.pow 4 my)) (rep.mul (rep.mul m4 mW) ml)) mT z0) (by decide) rfl

set_option maxHeartbeats 1350000 in
lemma ac_product {t y X U l W T r w A B I J F : ℚ}
    (hy : 1 ≤ y) (hX : 1 ≤ X) (hu : 1 ≤ U) (hl : 1 ≤ l) (hw : 2 ≤ W) (ht : 1 ≤ T)
    (hy' : y ≤ 2^2*l) (hx' : X ≤ 2^3*l*y^2)
    (hu' : U ≤ 2^3*l^2) (hx3 : X ≤ 2^6*U^2*y)
    (ht' : t=1/y) (hr : r=1/(X*U)) (hw' : w=W*U/(l*X))
    (hA : A=w*y^2) (hB : B=W*y^4/(X^2*l))
    (hI : I=max r (w^2/r)) (hJ : J=max (t^3) (max r (t*w))) (hF : F=max (r*y) w)
    (hT : min (l^2) (min X (U^2*y^4/(4*W*l))) ≤ T)
    (c0 : min l T ≤ 2^10*l^2*max I A)
    (c1 : T ≤ 2^14*l^2*max J (max I (max A (t^2))))
    (c2 : T ≤ 2^16*l^3*max (t^3) (max J (max (t^2*A) F)))
    (c3 : T ≤ 2^32*l^3*max (t^5) (max r (max (t*w) (max w (max (A*r) (max B F))))))
    (c4 : min (l^3) (X*T)*t^2 ≤ 2^16*l^3*max (t^3) (max r (max (t*w) (max I A))))
    (c5 : t ≤ 2^24*max 1 (max (l^5/(X*T^2)) (l^2/T))*max (t^3) (max A (max w r)))
    (c6 : l ≤ 2^9*l^2*max J (max I (t^2)))
    (c7 : T ≤ 2^14*l^2*max J (max I (max t (t*A)))) :
    X^2 ≤ 2^42*l^2*U*W^5 := by
  let v : Bases := ⟨X,l,U,y,W,T⟩
  have hv : ok v := by
    intro p
    change 1 ≤ (2 : ℚ)^p.c*X^p.x*l^p.l*U^p.u*y^p.y*W^p.w*T^p.t
    have h0 : 1 ≤ W := by linarith only [hw]
    have h2 : (1 : ℚ) ≤ 2 := by norm_num
    exact ac_mul (ac_mul (ac_mul (ac_mul (ac_mul (ac_mul (ac_pow h2 _) (ac_pow hX _))
      (ac_pow hl _)) (ac_pow hu _)) (ac_pow hy _)) (ac_pow h0 _)) (ac_pow ht _)
  have mX : rep v X ⟨0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩ := by simp only [rep,val,v,pow_zero,pow_one,mul_one,one_mul,div_one]
  have ml : rep v l ⟨0,0,1,0,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩ := by simp only [rep,val,v,pow_zero,pow_one,mul_one,one_mul,div_one]
  have mU : rep v U ⟨0,0,0,1,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩ := by simp only [rep,val,v,pow_zero,pow_one,mul_one,one_mul,div_one]
  have my : rep v y ⟨0,0,0,0,1,0,0⟩ ⟨0,0,0,0,0,0,0⟩ := by simp only [rep,val,v,pow_zero,pow_one,mul_one,one_mul,div_one]
  have mW : rep v W ⟨0,0,0,0,0,1,0⟩ ⟨0,0,0,0,0,0,0⟩ := by simp only [rep,val,v,pow_zero,pow_one,mul_one,one_mul,div_one]
  have mT : rep v T ⟨0,0,0,0,0,0,1⟩ ⟨0,0,0,0,0,0,0⟩ := by simp only [rep,val,v,pow_zero,pow_one,mul_one,one_mul,div_one]
  have m1 : rep v 1 ⟨0,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩ := by simp only [rep,val,v,pow_zero,mul_one,div_one]
  have m2 : rep v 2 ⟨1,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩ := by simp only [rep,val,v,pow_zero,pow_one,mul_one,div_one]
  have m4 : rep v 4 ⟨2,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,0⟩ := by norm_num [rep,val,v]
  have mt : rep v t ⟨0,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0⟩ := by
    rw [ht']
    have eq := rep.div m1 my
    exact eq
  have mr : rep v r ⟨0,0,0,0,0,0,0⟩ ⟨0,1,0,1,0,0,0⟩ := by
    rw [hr]
    have eq := rep.div m1 (rep.mul mX mU)
    exact eq
  have mw : rep v w ⟨0,0,0,1,0,1,0⟩ ⟨0,1,1,0,0,0,0⟩ := by
    rw [hw']
    have eq := rep.div (rep.mul mW mU) (rep.mul ml mX)
    exact eq
  have mA : rep v A ⟨0,0,0,1,2,1,0⟩ ⟨0,1,1,0,0,0,0⟩ := by
    rw [hA]
    have eq := rep.mul mw (rep.pow 2 my)
    exact eq
  have mB : rep v B ⟨0,0,0,0,4,1,0⟩ ⟨0,2,1,0,0,0,0⟩ := by
    rw [hB]
    have eq := rep.div (rep.mul mW (rep.pow 4 my)) (rep.mul (rep.pow 2 mX) ml)
    exact eq
  have v0 : cmp v ⟨1,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,1,0⟩ := by
    have out := rep.le hv m2 mW hw
    exact out
  have v1 : cmp v ⟨0,0,0,0,1,0,0⟩ ⟨2,0,1,0,0,0,0⟩ := by
    have out := rep.le hv my (rep.mul (rep.pow 2 m2) ml) hy'
    exact out
  have v2 : cmp v ⟨0,1,0,0,0,0,0⟩ ⟨3,0,1,0,2,0,0⟩ := by
    have out := rep.le hv mX (rep.mul (rep.mul (rep.pow 3 m2) ml) (rep.pow 2 my)) hx'
    exact out
  have v3 : cmp v ⟨0,0,0,1,0,0,0⟩ ⟨3,0,2,0,0,0,0⟩ := by
    have out := rep.le hv mU (rep.mul (rep.pow 3 m2) (rep.pow 2 ml)) hu'
    exact out
  have v4 : cmp v ⟨0,1,0,0,0,0,0⟩ ⟨6,0,0,2,1,0,0⟩ := by
    have out := rep.le hv mX (rep.mul (rep.mul (rep.pow 6 m2) (rep.pow 2 mU)) my) hx3
    exact out
  have b0 := cut0 hv ml mT m2 mr mw mA hI c0
  have b1 := cut1 hv ml mT m2 mt mr mw mA hI hJ c1
  have b2 := cut2 hv ml my mT m2 mt mr mw mA hJ hF c2
  have b3 := cut3 hv ml my mT m2 mt mr mw mA mB hF c3
  have b4 := cut4 hv mX ml mT m2 mt mr mw mA hI c4
  have b5 := cut5 hv mX ml mT m1 m2 mt mr mw mA c5
  have b6 := cut6 hv ml m2 mt mr mw hI hJ c6
  have b7 := cut7 hv ml mT m2 mt mr mw mA hI hJ c7
  have b8 := cut8 hv mX ml mU my mW mT m4 hT
  have hf := cert hv v0 v1 v2 v3 v4 b0 b1 b2 b3 b4 b5 b6 b7 b8
  simpa only [Cost.cmp,Cost.val,v,pow_zero,pow_one,mul_one,one_mul] using hf

end TailAC

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace TailAC

lemma min_power {q : ℕ} (hq : 0 < q) (a b : ℕ) :
    q^(min a b) = min (q^a) (q^b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left (Nat.pow_le_pow_right hq h)]
  rw [min_eq_right h,min_eq_right (Nat.pow_le_pow_right hq h)]

lemma Seed.lifted {α β k U W M n p i : ℕ} (d : Seed a b q α β k U W M n p i)
    (hka : k ≤ α) (hb : k+2*α ≤ β) (hroot : q^α ∣ b-a ∨ q^α ∣ a+b+1) :
    ∃ τ : ℕ, min ((q^k)^2) (min (q^α) (q^(β-(k+2*α))))=q^τ ∧
      ∃ v V J F A B D G Q K : ℤ, ∃ c : ℚ, Cuts (q^α : ℕ) (q^k : ℕ) n p i W U v V J F A B D G Q K
        (q^τ) (min (q^k) (q^τ)) c := by
  let δ := β-(k+2*α)
  let τ := min (k*2) (min α δ)
  let X := q^α
  let l := q^k
  let T := q^τ
  let m := min l T
  have hq := d.pq.pos
  refine ⟨τ,?_,?_⟩
  · unfold τ δ
    rw [min_power hq,min_power hq,pow_mul]
  have hlx : l ∣ X := pow_dvd_pow q hka
  have ht : T ∣ X := pow_dvd_pow q (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht' : T ∣ l^2 := by unfold l;rw [← pow_mul];exact pow_dvd_pow q (min_le_left _ _)
  have htδ : T ∣ q^δ := pow_dvd_pow q (le_trans (min_le_right _ _) (min_le_right _ _))
  have hm : m ∣ T := by
    unfold m l T;rw [← min_power hq];exact pow_dvd_pow q (min_le_right _ _)
  have hm' : m ∣ l := by
    unfold m l T;rw [← min_power hq];exact pow_dvd_pow q (min_le_left _ _)
  have hB : l*X^2*T ∣ b^2+b+1 := by
    have hr : l*X^2*q^δ=q^β := by
      unfold l X δ
      rw [← pow_mul,← pow_add,← pow_add,mul_comm α 2,Nat.add_sub_of_le hb]
    apply (Nat.mul_dvd_mul_left _ htδ).trans
    rw [hr]
    exact ⟨M,d.hB⟩
  have ho : ∀ j : ℕ, (3:ℤ) ∣ ((q^j:ℕ):ℤ)-1 := by
    intro j
    have hq' : q ≡ 1 [MOD 3] :=
      ((Nat.modEq_iff_dvd' (show 1 ≤ q from hq)).mpr d.hq3).symm
    have he : 1 ≡ q^j [MOD 3] := by simpa only [one_pow] using (hq'.pow j).symm
    simpa only [Nat.cast_one,Nat.cast_ofNat] using Nat.modEq_iff_dvd.mp he
  have hroot' : (X:ℤ) ∣ (a:ℤ)-b ∨ (X:ℤ) ∣ -(a:ℤ)-1-b := by
    rcases hroot with h|h
    · left
      have hd := Int.ofNat_dvd.mpr h
      rw [Int.ofNat_sub d.hab.le] at hd
      simpa only [neg_sub] using dvd_neg.mpr hd
    right
    have hd : (X:ℤ) ∣ (a:ℤ)+b+1 := by exact_mod_cast h
    rw [show -(a:ℤ)-1-b=-(a+b+1:ℤ) by ring]
    exact dvd_neg.mpr hd
  have hA : a^2+a+1=b*X*U := d.hA.trans (mul_assoc _ _ _).symm
  have hb3 : (3:ℤ) ∣ (b:ℤ)-1 := by
    have h : 1 ≡ b [MOD 3] := (Nat.modEq_iff_dvd' (show 1 ≤ b by have := d.hab;omega)).mpr d.hb3
    simpa only [Nat.cast_one,Nat.cast_ofNat] using Nat.modEq_iff_dvd.mp h
  have oc : ∀ r : ℕ, Odd r → Odd (r:ℤ) := by
    rintro r ⟨k,h⟩
    exact ⟨k,by exact_mod_cast h⟩
  exact get_cuts (X:=(X:ℤ)) (l:=(l:ℤ)) (n:=(n:ℤ)) (p:=(p:ℤ)) (i:=(i:ℤ))
    (U:=(U:ℤ)) (W:=(W:ℤ)) (a:=(a:ℤ)) (b:=(b:ℤ)) (T:=T) (m:=m)
    (by exact_mod_cast pow_pos hq α) (by exact_mod_cast d.hu)
    (by exact_mod_cast pow_pos hq k) (by have := d.hn;omega) (by exact_mod_cast d.hp)
    (by exact_mod_cast d.hi) (by exact_mod_cast d.hm.trans_le d.hmw)
    (oc _ d.oq.pow) (oc _ d.ou) (oc _ d.ow) (oc _ d.oq.pow) (oc _ d.on') (oc _ d.op)
    (by exact_mod_cast d.ha3) hb3 (ho α) (ho k) (by exact_mod_cast d.hw3)
    (by exact_mod_cast d.hn3) d.hw9 (by exact_mod_cast hA) (by exact_mod_cast hB)
    (by exact_mod_cast d.he.symm) (by exact_mod_cast d.he') (by exact_mod_cast d.hi')
    (by exact_mod_cast hlx) (by exact_mod_cast ht) (by exact_mod_cast ht')
    (by exact_mod_cast hm) (by exact_mod_cast hm') hroot'

lemma Seed.modulus {α β k U W M n p i : ℕ} (d : Seed a b q α β k U W M n p i)
    (hb : k+2*α ≤ β) :
    U^2*b^4 ≤ 4*W*q^k*a^4*q^(β-(k+2*α)) := by
  have hA : b*(q^α*U) ≤ 2*a^2 := d.hA.ge.trans
    (row_bound (show 3 ≤ a by have := d.ha;omega)).le
  have hB : b^2 ≤ q^β*W := by
    apply le_trans _ (Nat.mul_le_mul_left _ d.hmw)
    rw [← d.hB]
    unfold row;omega
  have hr : q^β=q^k*(q^α)^2*q^(β-(k+2*α)) := by
    rw [← pow_mul,← pow_add,← pow_add,mul_comm α 2,Nat.add_sub_of_le hb]
  rw [hr] at hB
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (pow_pos d.pq.pos α) 2)
  linarith only [Nat.mul_le_mul (Nat.pow_le_pow_left hA 2) hB]

end TailAC

namespace TailAC

lemma parameters {a b X l U W T Y t y r w : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hl : 0 < l) (hu : 1 ≤ U) (hw : 0 < W)
    (h1 : 1024*W*U ≤ l*X) (h2 : 1024 ≤ X*U) (h3 : b ≤ 4*l*a) (h4 : 128*a ≤ b)
    (h5 : X*a ≤ 64*U^2*b) (h6 : 2^21*l*W ≤ X) (hw1 : 2 ≤ W) (hza : X*U ≤ a)
    (hT : min (l^2) (min X Y)=T) (hY : U^2*b^4 ≤ 4*W*l*a^4*Y)
    (ht : t=a/b) (hy : y=b/a) (hr : r=1/(X*U)) (hw' : w=W*U/(l*X)) :
    1 ≤ y ∧ y ≤ 2^2*l ∧ X ≤ 2^6*U^2*y ∧ t=1/y ∧ 128*t ≤ 1 ∧
    1024*r ≤ 1 ∧ 128*r ≤ t ∧ 1/a ≤ r ∧ 1024*w ≤ 1 ∧
    min (l^2) (min X (U^2*y^4/(4*W*l))) ≤ T := by
  have hx1 : 512*l ≤ X := by
    linarith only [h6,mul_le_mul_of_nonneg_left hw1 hl.le,hl]
  have hb1 : 128*b ≤ a*(X*U) := by
    linarith only [h3,mul_le_mul_of_nonneg_left hx1 ha.le,
      mul_le_mul_of_nonneg_left (show X ≤ X*U from le_mul_of_one_le_right hx.le hu) ha.le]
  have hu0 : 0 < U := by linarith only [hu]
  rw [hy,ht,hr,hw',← hT]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (one_le_div ha).mpr (by linarith only [ha,h4])
  · exact (div_le_iff₀ ha).mpr (by linarith only [h3])
  · field_simp
    linarith only [h5]
  · field_simp
  · field_simp
    linarith only [h4]
  · field_simp
    linarith only [h2]
  · field_simp
    linarith only [hb1]
  · exact one_div_le_one_div_of_le (by positivity) hza
  · field_simp
    linarith only [h1]
  apply min_le_min le_rfl
  apply min_le_min le_rfl
  field_simp
  linarith only [hY]

lemma scale_products {X l U W v V t y w A B z d : ℚ}
    (hx : 0 < X) (hl : 0 < l) (hu : 0 < U) 
    (hy : t=1/y) (hy0 : 0 < y) (hw : w=W*U/(l*X))
    (hA : A=w*y^2) (hB : B=W*y^4/(X^2*l))
    (hz : z=v*X*t^2/l) (hd : d=3*V*X*t/(U*l)) :
    t^2*A=w ∧ W*U*v=A*z*l^2 ∧ W*v^2=B*z^2*l^3 ∧ 3*W*V=t*A*d*l^2 ∧
      z*l=v*X*t^2 ∧ (1 ≤ v → z ≤ 8 → X ≤ 2^3*l*y^2) := by
  subst t
  rw [hA,hB,hz,hd,hw]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · field_simp
  · field_simp
  · field_simp
  · field_simp
  · field_simp
  intro hv hz'
  field_simp at hz'
  linarith only [hz',mul_le_mul_of_nonneg_right hv hx.le]

lemma sizes {l t r w y n i j f a d N J F I A z D : ℚ}
    (hl : 0 < l) (ht : 0 < t) (ht1 : 128*t ≤ 1) (hr : 0 < r) (hw : 0 ≤ w)
    (ha : 0 ≤ A) (hi : 0 ≤ i) (hy : t=1/y) (hy0 : 0 < y)
    (hn : n=t*N*l) (hi' : i=I*l^2) (hj : j=J*l^2) (hf : f=F*l^3)
    (ha' : a=A*z*l^2) (hd : d=t*A*D*l^2)
    (hn1 : N ≤ 33/32) (hI : i ≤ 8*l^2*max r (w^2/r))
    (hz : 1 ≤ z) (hz1 : z ≤ 8) (hd0 : 0 ≤ D) (hd1 : |D| ≤ 32)
    (hj0 : 0 ≤ J-t^3*(3+t)) (hj1 : J-t^3*(3+t) ≤ 10*r+4*t*w)
    (hf0 : 0 ≤ F*t) (hf1 : F*t ≤ 16*r+6*t*w) :
    n ≤ 2*l*t ∧ 0 ≤ a ∧ a ≤ 8*l^2*A ∧ 0 ≤ d ∧ d ≤ 32*l^2*(t*A) ∧
    0 ≤ j ∧ j ≤ 32*l^2*max (t^3) (max r (t*w)) ∧
    0 ≤ f ∧ f ≤ 32*l^3*max (r*y) w ∧ |F| ≤ 32*max (r*y) w ∧
    0 ≤ I ∧ I ≤ 32*max r (w^2/r) := by
  let H := max (t^3) (max r (t*w))
  have ht3 : t^3 ≤ H := le_max_left _ _
  have hr' : r ≤ H := le_trans (le_max_left _ _) (le_max_right _ _)
  have hw' : t*w ≤ H := le_trans (le_max_right _ _) (le_max_right _ _)
  have hJ : 0 ≤ J := by linarith only [hj0,show 0 < t^3*(3+t) by positivity]
  have hJ' : J ≤ 32*H := by
    linarith only [ht3,hr',hw',hj1,hr,mul_le_mul_of_nonneg_left ht1 (show 0 ≤ t^3 by positivity)]
  have hty : t*y=1 := by rw [hy,one_div_mul_cancel hy0.ne']
  have hF : 0 ≤ F := nonneg_of_mul_nonneg_left hf0 ht
  have hF' : F ≤ 32*max (r*y) w := by
    have h := mul_le_mul_of_nonneg_right hf1 hy0.le
    rw [mul_assoc,hty,mul_one,add_mul,show 6*t*w*y=6*w by
      rw [show 6*t*w*y=6*(t*y)*w by ring,hty];ring] at h
    linarith only [h,le_max_left (r*y) w,le_max_right (r*y) w,hw]
  have hi0 : 0 ≤ I := nonneg_of_mul_nonneg_left (by rw [← hi'];exact hi : 0 ≤ I*l^2) (pow_pos hl _)
  have hi1 : I ≤ 32*max r (w^2/r) := by
    apply le_of_mul_le_mul_right _ (pow_pos hl 2)
    linarith only [hI,hi',hi]
  have hz0 : 0 ≤ z := by linarith only [hz]
  refine ⟨?_,by rw [ha'];positivity,?_,by rw [hd];positivity,?_,by rw [hj];positivity,
    ?_,by rw [hf];positivity,?_,by rw [abs_of_nonneg hF];exact hF',hi0,hi1⟩
  · linarith only [hn,mul_le_mul_of_nonneg_right hn1 (show 0 ≤ t*l by positivity),
      show 0 < t*l by positivity]
  · linarith only [ha',mul_le_mul_of_nonneg_right hz1 (show 0 ≤ A*l^2 by positivity)]
  · linarith only [hd,mul_le_mul_of_nonneg_right (abs_le.mp hd1).2 (show 0 ≤ t*A*l^2 by positivity)]
  · change j ≤ 32*l^2*H
    linarith only [hj,mul_le_mul_of_nonneg_right hJ' (sq_nonneg l)]
  linarith only [hf,mul_le_mul_of_nonneg_right hF' (show 0 ≤ l^3 by positivity)]

end TailAC

namespace TailAC

set_option maxHeartbeats 5000000 in
lemma Cuts.close {X l T q α k τ : ℕ} {n p i W U v V j f ae be de ge qe ke : ℤ}
    {a b Y c : ℚ} (h : Cuts X l n p i W U v V j f ae be de ge qe ke T (min l T) c)
    (hxq : X=q^α) (hlq : l=q^k) (htq : T=q^τ)
    (hx : 0 < X) (hl : 0 < l) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b)
    (hu : (1:ℚ) ≤ U) (hw : (2:ℚ) ≤ W) (hn0 : (0:ℚ) ≤ n) (hi0 : (0:ℚ) ≤ i)
    (h1 : (1024:ℚ)*W*U ≤ (l:ℚ)*X) (h2 : (1024:ℚ) ≤ (X:ℚ)*U)
    (h3 : b ≤ 4*l*a) (h4 : 128*a ≤ b)
    (h5 : (X:ℚ)*a ≤ 64*(U:ℚ)^2*b) (h6 : (2:ℚ)^21*l*W ≤ X)
    (hza : (X:ℚ)*U ≤ a) (hu' : (U:ℚ) ≤ 2^3*(l:ℚ)^2)
    (hτ : min ((l:ℚ)^2) (min (X:ℚ) Y)=T) (hY : (U:ℚ)^2*b^4 ≤ 4*W*l*a^4*Y)
    (hA : a^2+a+1=b*(X*U : ℚ))
    (hn : l*(1+X*(U:ℚ)+(X*(U:ℚ))^2+a*(2+X*(U:ℚ)))+W*(U:ℚ)^2=a^2*n)
    (hp : (n:ℚ)*b=p+l*(a+X*(U:ℚ)))
    (hi : (X:ℚ)*U*i=(n:ℚ)^2+3*n*(l:ℚ)+3*(l:ℚ)^2+n*(W*(U:ℚ)^2)+(W*(U:ℚ)^2)^2) :
    (X:ℚ)^2 ≤ 2^42*(l:ℚ)^2*U*(W:ℚ)^5 := by
  let t := a/b
  let y := b/a
  let r := 1/((X:ℚ)*U)
  let w := (W:ℚ)*U/(l*(X:ℚ))
  let N := (n:ℚ)/l/t
  let P := (p:ℚ)*t/l
  let I := (i:ℚ)/(l:ℚ)^2
  let J := (j:ℚ)/(l:ℚ)^2
  let F := (f:ℚ)/(l:ℚ)^3
  let A := w*y^2
  let B := (W:ℚ)*y^4/((X:ℚ)^2*l)
  let z := (v:ℚ)*X*t^2/l
  let D := 3*(V:ℚ)*X*t/((U:ℚ)*l)
  let G := (ge:ℚ)/(l:ℚ)^2
  let Q := (qe:ℚ)/(l:ℚ)^2
  let K := (ke:ℚ)/(l:ℚ)^3
  have hx0 : (0:ℚ) < X := by exact_mod_cast hx
  have hl0 : (0:ℚ) < l := by exact_mod_cast hl
  have hu0 : (0:ℚ) < U := by linarith only [hu]
  have hw0 : (0:ℚ) < W := by linarith only [hw]
  have ht : 0 < t := div_pos ha hb
  have hy : 0 < y := div_pos hb ha
  have hr : 0 < r := one_div_pos.mpr (mul_pos hx0 hu0)
  have hw' : 0 ≤ w := (div_pos (mul_pos hw0 hu0) (mul_pos hl0 hx0)).le
  have hA0 : 0 ≤ A := mul_nonneg hw' (sq_nonneg y)
  have hB0 : 0 ≤ B := by unfold B;positivity
  obtain ⟨hy1,hy2,hx3,hty,ht1,hr1,hr2,her,hw1,hδ⟩ :=
    parameters ha hb hx0 hl0 hu hw0 h1 h2 h3 h4 h5 h6 hw hza hτ hY
      (rfl : t=a/b) (rfl : y=b/a) (rfl : r=_) (rfl : w=_)
  have he : w*l*(X*(U:ℚ))=W*(U:ℚ)^2 := by unfold w;field_simp
  rw [← he] at hn
  obtain ⟨heq,hN,hP⟩ := scale_eq ha hb (mul_pos hx0 hu0) hl0 hA hn hp
    rfl (rfl : t=_) (rfl : r=_) (rfl : N=_) (rfl : P=_)
  obtain ⟨hn1,hnr,hn2,hp1,hpr,hp2⟩ :=
    scaled_rows ht ht1 hr hr1 (one_div_pos.mpr ha) her hw' hw1 heq hN hP
  have hj := congrArg (fun x : ℤ => (x:ℚ)) h.hJ
  have hf := congrArg (fun x : ℤ => (x:ℚ)) h.hF
  push_cast at hj hf
  obtain ⟨hj',hf'⟩ := scale_jf hl0 ht (rfl : N=(n:ℚ)/l/t) (rfl : P=(p:ℚ)*t/l)
    hj hf (rfl : J=_) (show F*t=(f:ℚ)*t/(l:ℚ)^3 by unfold F;ring)
  obtain ⟨hj0,hj1,hf0,hf1,hpol⟩ :=
    scaled_polynomials ht ht1 hr hw' hn1 hnr hn2 hp1 hpr hp2 hj' hf'
  obtain ⟨η,hη,hη',hv⟩ : ∃ η : ℚ, -2 ≤ η ∧ η ≤ 1 ∧
      (l:ℚ)*X*v=(p:ℚ)^2+((n:ℚ)-l)*p+(n:ℚ)^2+η*n*l+(l:ℚ)^2 := by
    rcases h.ve with h|h
    · refine ⟨-2,by norm_num,by norm_num,?_⟩
      have h' := congrArg (fun x : ℤ => (x:ℚ)) h
      push_cast at h'
      linarith only [h']
    refine ⟨1,by norm_num,by norm_num,?_⟩
    have h' := congrArg (fun x : ℤ => (x:ℚ)) h
    push_cast at h'
    linarith only [h']
  have hz := scale_v ht hl0 (rfl : N=_) (rfl : P=_) (rfl : z=_) hv
  obtain ⟨hz0,hz1,hz2,hz3,hz4,hz5,hpu⟩ :=
    scaled_v ht ht1 hr hr1 hw' hw1 hn1 hn2 hp1 hpr hp2 hη hη' hz
  have hV := h.Ve
  have hV' : ((X:ℚ)*V=v+U*(3*(p:ℚ)+n-l) ∧ c=9) ∨
      ((X:ℚ)*V=v+U*((p:ℚ)+n) ∧ c=3) := by
    rcases hV with ⟨h,hc⟩|⟨h,hc⟩
    · refine .inl ⟨?_,hc⟩
      have h' := congrArg (fun x : ℤ => (x:ℚ)) h
      push_cast at h';exact h'
    refine .inr ⟨?_,hc⟩
    have h' := congrArg (fun x : ℤ => (x:ℚ)) h
    push_cast at h';exact h'
  have hD := scale_V ht hl0 hx0 hu0 (rfl : N=_) (rfl : P=_) (rfl : z=_)
    (rfl : r=_) (rfl : z*r/t=_) (rfl : D=_) hV'
  obtain ⟨hd0,hd1,hVd⟩ := scaled_V ht ht1 hr hr2 hn1 hnr hn2 hp1 hpu hz2 hz3 hz1
    (show t*(z*r/t)=z*r by field_simp) hD
  obtain ⟨haw,hae,hbe,hde,hvz,hx2⟩ := scale_products hx0 hl0 hu0 hty hy
    (rfl : w=(W:ℚ)*U/(l*(X:ℚ))) (rfl : A=_) (rfl : B=_) (rfl : z=_) (rfl : D=_)
  have hna : (n:ℚ)=t*N*l := by unfold N;field_simp
  have hia : (i:ℚ)=I*(l:ℚ)^2 := by unfold I;field_simp
  have hja : (j:ℚ)=J*(l:ℚ)^2 := by unfold J;field_simp
  have hfa : (f:ℚ)=F*(l:ℚ)^3 := by unfold F;field_simp
  have haa : (ae:ℚ)=A*z*(l:ℚ)^2 := by rw [h.hA];push_cast;exact hae
  have hba : (be:ℚ)=B*z^2*(l:ℚ)^3 := by rw [h.hB];push_cast;exact hbe
  have hda : (de:ℚ)=t*A*D*(l:ℚ)^2 := by rw [h.hD];push_cast;exact hde
  have hel : ((l:ℤ):ℚ)=l := by simp
  have hnl : (n:ℚ) ≤ 2*l/3 := by
    have h1 : t*N ≤ 2/3 := by linarith only [ht,ht1,mul_le_mul_of_nonneg_left hn2 ht.le]
    rw [hna]
    linarith only [mul_le_mul_of_nonneg_right h1 hl0.le]
  have hI := scale_i hr hl0 hw' hn0 hnl (rfl : r=1/((X:ℚ)*U)) he.symm hi
  obtain ⟨hns,hae0,haes,hde0,hdes,hj2,hjs,hf2,hfs,hF,hI0,hI1⟩ :=
    sizes hl0 ht ht1 hr hw' hA0 hi0 hty hy hna hia hja hfa haa hda
      hn2 hI hz0 hz1 hd0 hd1 hj0 hj1 hf0 hf1
  have hns' : (0:ℚ) ≤ ((n:ℤ):ℚ) := hn0
  obtain ⟨c0,c1,c2,c6,c7⟩ := h.simple hl0 hel ht.le (by linarith only [ht1])
    hns' hi0 hae0 hde0 hj2 hf2 hns hI haes hdes hjs hfs
  have hg : G*(l:ℚ)^2=ge := by unfold G;field_simp
  have hq : Q*(l:ℚ)^2=qe := by unfold Q;field_simp
  have hk : K*(l:ℚ)^3=ke := by unfold K;field_simp
  obtain ⟨hk',⟨c',hg'⟩,⟨c'',k',hq'⟩⟩ := h.normalized hl0 hel hna hia haa hba hda hja hfa hg hq hk
  have c3 := bridge_K hl ht ht1 hn1 hn2 hz0 hz1 hd0 hd1 hA0 hB0 hpol hVd haw hF hk
    h.hk.1 h.hk.2 hk'
  have c4 := bridge_G hl hxq hlq htq ht ht1 hr2 hn1 hnr hn2 hz2 hz3 hz1 hd0 hd1
    hA0 hI0 hI1 hj0 hj1 hvz hg h.hg.1 hg'
  have c5 := bridge_Q hl hx hT hxq hlq htq ht ht1 hr2 hn1 hnr hn2 hz0 hz1 hz4 hz5
    hd0 hd1 hA0 hj0 hj1 hvz hq h.hq hq'
  have hv' : (1:ℚ) ≤ v := by exact_mod_cast (show 1 ≤ v by have := h.hv;omega)
  have cm : ((min l T : ℕ):ℚ)=min (l:ℚ) (T:ℚ) := by exact_mod_cast (rfl : min l T=min l T)
  rw [cm] at c0
  exact ac_product hy1 (by exact_mod_cast (show 1 ≤ X from hx)) hu
    (by exact_mod_cast (show 1 ≤ l from hl)) hw (by exact_mod_cast (show 1 ≤ T from hT))
    hy2 (hx2 hv' hz1) hu' hx3 hty (rfl : r=_) (rfl : w=_) (rfl : A=_) (rfl : B=_)
    rfl rfl rfl hδ c0 c1 c2 c3 c4 c5 c6 c7

end TailAC

namespace TailAC

set_option maxHeartbeats 2200000 in
lemma Seed.impossible {α β k U W M n p i : ℕ} (d : Seed a b q α β k U W M n p i) :
    False := by
  obtain ⟨h1,h2,h3,h4,hu,h5,hka,hb,hroot⟩ := d.wide
  obtain ⟨τ,hτ,v,V,J,F,A,B,D,G,Q,K,c,h⟩ := d.lifted hka hb hroot
  have hw : 2 ≤ W := (show 2 ≤ 3 by decide).trans (Nat.le_of_dvd (d.hm.trans_le d.hmw) d.hw3)
  have hY := d.modulus hb
  have ha : 0 < a := lt_of_lt_of_le (by decide) d.ha
  have hB : 0 < b := ha.trans d.hab
  apply d.gap.not_ge
  have h' := h.close (Y:=((q^(β-(k+2*α)):ℕ):ℚ)) (a:=(a:ℚ)) (b:=(b:ℚ))
    (rfl : q^α=q^α) (rfl : q^k=q^k) (rfl : q^τ=q^τ)
    (pow_pos d.pq.pos _) (pow_pos d.pq.pos _) (pow_pos d.pq.pos _)
    (by exact_mod_cast ha) (by exact_mod_cast hB) (by exact_mod_cast d.hu)
    (by exact_mod_cast hw) (by positivity) (by positivity)
    (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3)
    (by exact_mod_cast h4) (by exact_mod_cast h5) (by exact_mod_cast d.big)
    (by exact_mod_cast d.hza) (by norm_num;exact_mod_cast hu)
    (by exact_mod_cast hτ) (by exact_mod_cast hY)
    (by exact_mod_cast d.hA) (by exact_mod_cast d.he)
    (by exact_mod_cast d.he') (by exact_mod_cast d.hi')
  exact_mod_cast h'

end TailAC

theorem Data.tail_no_b (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) (ht : b ∣ sig s) : False := by
  obtain ⟨α,β,η,U,L,M,h⟩ := d.tail_raw bad hc ht
  obtain ⟨k,n,p,i,z⟩ := h.seed
  exact z.impossible

end RedBOneOutsideHighValuationAux
