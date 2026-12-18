import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Interpolation
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Middle
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Reciprocity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace ELong
namespace Grid

structure Point where
  a : ℝ
  b : ℝ
  W : ℝ
  x : ℝ
  m : ℝ
  V : ℝ
  G : ℝ
  q : ℝ
  H : ℝ
  F : ℝ
  J : ℝ
  K : ℝ
  n : ℝ
  e : ℝ
  R : ℝ
  c : ℝ

structure Coef where
  v0 : ℤ
  v1 : ℤ
  v2 : ℤ
  v3 : ℤ
  v4 : ℤ
  v5 : ℤ
  v6 : ℤ
  v7 : ℤ
  v8 : ℤ
  v9 : ℤ
  v10 : ℤ
  v11 : ℤ
  v12 : ℤ
  v13 : ℤ
  v14 : ℤ
  v15 : ℤ

def Nonneg (y : Point) : Prop :=
  0 ≤ y.a ∧ 0 ≤ y.b ∧ 0 ≤ y.W ∧ 0 ≤ y.x ∧
  0 ≤ y.m ∧ 0 ≤ y.V ∧ 0 ≤ y.G ∧ 0 ≤ y.q ∧
  0 ≤ y.H ∧ 0 ≤ y.F ∧ 0 ≤ y.J ∧ 0 ≤ y.K ∧
  0 ≤ y.n ∧ 0 ≤ y.e ∧ 0 ≤ y.R ∧ 0 < y.c

def Ok (y : Point) (a : Coef) : Prop :=
  0 ≤ (a.v0 : ℝ)*y.a + (a.v1 : ℝ)*y.b + (a.v2 : ℝ)*y.W + (a.v3 : ℝ)*y.x +
      (a.v4 : ℝ)*y.m + (a.v5 : ℝ)*y.V + (a.v6 : ℝ)*y.G + (a.v7 : ℝ)*y.q +
      (a.v8 : ℝ)*y.H + (a.v9 : ℝ)*y.F + (a.v10 : ℝ)*y.J + (a.v11 : ℝ)*y.K +
      (a.v12 : ℝ)*y.n + (a.v13 : ℝ)*y.e + (a.v14 : ℝ)*y.R + (a.v15 : ℝ)*y.c

def combine (a b : Coef) : Coef :=
  ⟨a.v0+b.v0, a.v1+b.v1, a.v2+b.v2, a.v3+b.v3,
   a.v4+b.v4, a.v5+b.v5, a.v6+b.v6, a.v7+b.v7,
   a.v8+b.v8, a.v9+b.v9, a.v10+b.v10, a.v11+b.v11,
   a.v12+b.v12, a.v13+b.v13, a.v14+b.v14, a.v15+b.v15⟩

def scale (n : ℕ) (a : Coef) : Coef :=
  ⟨n*a.v0, n*a.v1, n*a.v2, n*a.v3,
   n*a.v4, n*a.v5, n*a.v6, n*a.v7,
   n*a.v8, n*a.v9, n*a.v10, n*a.v11,
   n*a.v12, n*a.v13, n*a.v14, n*a.v15⟩

variable {y : Point} {a b : Coef}

lemma plus (h : Ok y a) (k : Ok y b) : Ok y (combine a b) := by
  unfold Ok at *
  simp only [combine,Int.cast_add]
  linarith only [h,k]

lemma times (n : ℕ) (h : Ok y a) : Ok y (scale n a) := by
  unfold Ok at *
  simp only [scale,Int.cast_mul,Int.cast_natCast]
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h]

def Over (a : Coef) : Prop :=
  a.v0 ≤ 0 ∧ a.v1 ≤ 0 ∧ a.v2 ≤ 0 ∧ a.v3 ≤ 0 ∧
  a.v4 ≤ 0 ∧ a.v5 ≤ 0 ∧ a.v6 ≤ 0 ∧ a.v7 ≤ 0 ∧
  a.v8 ≤ 0 ∧ a.v9 ≤ 0 ∧ a.v10 ≤ 0 ∧ a.v11 ≤ 0 ∧
  a.v12 ≤ 0 ∧ a.v13 ≤ 0 ∧ a.v14 ≤ 0 ∧ a.v15 < 0

instance (a : Coef) : Decidable (Over a) := by unfold Over; infer_instance

set_option maxHeartbeats 800000 in
lemma reject (b : Coef) (hy : Nonneg y) (h : Ok y a) (ho : Over b)
    (he : a=b) : False := by
  subst b
  unfold Ok at h
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15⟩ := hy
  obtain ⟨q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15⟩ := ho
  linarith only [h,
    mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr q0 : (a.v0 : ℝ) ≤ 0) p0,
    mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr q1 : (a.v1 : ℝ) ≤ 0) p1,
    mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr q2 : (a.v2 : ℝ) ≤ 0) p2,
    mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr q3 : (a.v3 : ℝ) ≤ 0) p3,
    mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr q4 : (a.v4 : ℝ) ≤ 0) p4,
    mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr q5 : (a.v5 : ℝ) ≤ 0) p5,
    mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr q6 : (a.v6 : ℝ) ≤ 0) p6,
    mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr q7 : (a.v7 : ℝ) ≤ 0) p7,
    mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr q8 : (a.v8 : ℝ) ≤ 0) p8,
    mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr q9 : (a.v9 : ℝ) ≤ 0) p9,
    mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr q10 : (a.v10 : ℝ) ≤ 0) p10,
    mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr q11 : (a.v11 : ℝ) ≤ 0) p11,
    mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr q12 : (a.v12 : ℝ) ≤ 0) p12,
    mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr q13 : (a.v13 : ℝ) ≤ 0) p13,
    mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr q14 : (a.v14 : ℝ) ≤ 0) p14,
    mul_neg_of_neg_of_pos (show (a.v15 : ℝ) < 0 by exact_mod_cast q15) p15]

def tight (y : Point) : Prop :=
  Ok y ⟨0,1,0,0,0,0,0,0,-1,0,0,0,0,0,0,2⟩ ∨
  Ok y ⟨0,1,0,0,1,1,0,0,-2,0,0,0,0,0,0,5⟩

def gap_x (y : Point) : Prop :=
  Ok y ⟨-1,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,3⟩ ∨
  Ok y ⟨2,-1,1,-1,0,0,0,0,0,0,0,0,0,0,0,2⟩

def gap3 (y : Point) : Prop :=
  Ok y ⟨-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6⟩ ∨
  Ok y ⟨3,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,6⟩ ∨
  Ok y ⟨-1,0,2,-3,0,0,0,0,0,0,0,0,0,0,0,6⟩ ∨
  Ok y ⟨3,-1,2,-3,0,0,0,0,0,0,0,0,0,0,0,6⟩

def Lcost (y : Point) : Prop :=
  Ok y ⟨-2,1,1,-1,0,0,0,0,0,0,0,0,0,0,0,10⟩ ∨
  Ok y ⟨1,-1,1,-1,1,0,0,0,0,0,0,0,0,0,0,10⟩ ∨
  Ok y ⟨-2,1,2,-2,0,0,0,0,-1,0,0,0,0,0,0,10⟩ ∨
  Ok y ⟨1,-1,2,-2,1,0,0,0,-1,0,0,0,0,0,0,10⟩

def I (y : Point) : Prop :=
  Ok y ⟨0,0,1,-1,0,0,0,0,-1,0,0,0,0,0,0,0⟩ ∨
  Ok y ⟨1,0,2,-2,0,0,0,0,-1,0,0,0,0,0,0,8⟩ ∨
  Ok y ⟨1,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,8⟩ ∨
  Ok y ⟨-1,1,2,-2,0,0,0,0,-1,0,0,0,0,0,0,8⟩ ∨
  Ok y ⟨-1,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,8⟩ ∨
  Ok y ⟨2,-1,2,-2,1,0,0,0,-1,0,0,0,0,0,0,8⟩ ∨
  Ok y ⟨2,-1,0,-1,1,0,0,0,0,0,0,0,0,0,0,8⟩

def Dn (y : Point) : Prop :=
  Ok y ⟨-5,2,0,0,0,0,0,0,0,0,0,0,0,0,0,6⟩ ∨
  Ok y ⟨0,0,1,-1,0,0,0,0,-1,0,0,0,0,0,0,0⟩ ∨
  Ok y ⟨-1,0,3,-3,0,0,0,0,0,0,0,0,0,0,0,24⟩ ∨
  Ok y ⟨6,-4,3,-3,2,0,0,0,0,0,0,0,0,0,0,24⟩ ∨
  Ok y ⟨6,-3,3,-3,0,-1,0,0,0,0,0,0,0,0,0,24⟩ ∨
  Ok y ⟨3,-2,3,-3,1,0,0,0,0,0,0,0,0,0,0,24⟩

def DbHi (y : Point) : Prop :=
  Ok y ⟨-3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,4⟩ ∨
  Ok y ⟨0,0,1,-1,0,0,0,0,-1,0,0,0,0,0,0,0⟩ ∨
  Ok y ⟨-1,0,2,-2,1,0,0,0,0,0,0,0,0,0,0,22⟩ ∨
  Ok y ⟨-5,2,2,-2,0,0,0,0,0,0,0,0,0,0,0,22⟩ ∨
  Ok y ⟨4,-3,2,-2,2,0,0,0,0,0,0,0,0,0,0,22⟩ ∨
  Ok y ⟨4,-2,2,-2,0,-1,0,0,0,0,0,0,0,0,0,22⟩

def DbLo (y : Point) : Prop :=
  Ok y ⟨0,0,1,-1,0,0,0,0,-1,0,0,0,0,0,0,0⟩ ∨
  Ok y ⟨3,-2,2,-2,1,0,0,0,0,0,0,0,0,0,0,22⟩ ∨
  Ok y ⟨4,-3,2,-2,2,0,0,0,0,0,0,0,0,0,0,22⟩ ∨
  Ok y ⟨4,-2,2,-2,0,-1,0,0,0,0,0,0,0,0,0,22⟩

def Dhi (y : Point) : Prop :=
  Ok y ⟨1,-1,3,-3,1,0,0,0,0,0,0,0,0,0,0,17⟩ ∨
  Ok y ⟨-3,1,3,-3,0,0,0,0,0,0,0,0,0,0,0,17⟩ ∨
  Ok y ⟨1,-1,4,-4,1,0,0,0,-1,0,0,0,0,0,0,17⟩ ∨
  Ok y ⟨-3,1,4,-4,0,0,0,0,-1,0,0,0,0,0,0,17⟩

def Dlo (y : Point) : Prop :=
  Ok y ⟨5,-3,3,-3,1,0,0,0,0,0,0,0,0,0,0,17⟩ ∨
  Ok y ⟨5,-3,4,-4,1,0,0,0,-1,0,0,0,0,0,0,17⟩

def sq (y : Point) : Prop :=
  Ok y ⟨0,0,2,-2,0,0,0,0,-1,0,0,0,0,0,0,0⟩ ∨
  Ok y ⟨1,-1,0,0,1,0,0,0,0,0,0,0,0,0,0,0⟩ ∨
  Ok y ⟨-8,4,2,-2,0,0,0,0,0,0,0,0,0,0,0,58⟩ ∨
  Ok y ⟨4,-4,2,-2,4,0,0,0,0,0,0,0,0,0,0,58⟩ ∨
  Ok y ⟨5,-3,2,-2,2,0,0,0,0,0,0,0,0,0,0,23⟩

def Deltan (y : Point) : Prop :=
  Ok y ⟨0,0,1,-1,0,0,0,0,-1,0,0,0,0,0,0,0⟩ ∨
  Ok y ⟨-3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,4⟩ ∨
  Ok y ⟨8,0,1,-5,0,0,0,0,-1,0,0,0,0,0,0,7⟩ ∨
  Ok y ⟨2,-2,3,-3,2,0,0,0,1,0,0,0,0,0,0,31⟩ ∨
  Ok y ⟨8,-6,3,-3,4,0,0,0,1,0,0,0,0,0,0,31⟩

def Del (y : Point) : Prop :=
  Ok y ⟨-3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,4⟩ ∨
  Ok y ⟨1,-1,1,-1,0,0,0,0,1,0,0,0,0,0,0,10⟩ ∨
  Ok y ⟨1,-1,2,-2,0,0,0,0,0,0,0,0,0,0,0,10⟩ ∨
  Ok y ⟨4,-3,1,-1,1,0,0,0,1,0,0,0,0,0,0,10⟩ ∨
  Ok y ⟨4,-3,2,-2,1,0,0,0,0,0,0,0,0,0,0,10⟩

def disc (y : Point) : Prop :=
  Ok y ⟨0,0,0,0,0,0,0,0,-1,0,2,0,0,0,0,1⟩ ∨
  Ok y ⟨0,0,0,0,0,1,0,0,-1,0,0,0,1,0,0,3⟩

def discOdd (y : Point) : Prop :=
  Ok y ⟨0,0,1,1,0,-1,0,0,-2,0,0,0,0,0,0,2⟩ ∨
  Ok y ⟨0,0,0,0,0,-1,0,0,-1,0,2,0,0,0,0,2⟩ ∨
  Ok y ⟨0,0,0,0,0,0,0,0,-1,0,0,0,1,0,0,4⟩

def newKs (y : Point) : Prop :=
  Ok y ⟨0,0,-1,-1,0,-2,0,0,1,0,0,2,0,0,0,8⟩ ∨
  Ok y ⟨0,0,0,0,0,-2,0,0,0,0,0,2,0,0,-1,8⟩ ∨
  Ok y ⟨0,0,-1,-1,0,-2,0,0,1,0,2,0,0,0,0,8⟩ ∨
  Ok y ⟨0,0,0,0,0,-2,0,0,0,0,2,0,0,0,-1,8⟩ ∨
  Ok y ⟨0,0,-1,-1,0,0,0,0,1,0,0,0,1,0,0,8⟩ ∨
  Ok y ⟨0,0,0,0,0,0,0,0,0,0,0,0,1,0,-1,8⟩ ∨
  Ok y ⟨0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,8⟩ ∨
  Ok y ⟨0,0,1,1,0,-1,0,0,-1,0,0,0,0,0,-1,8⟩

def vR (y : Point) : Prop :=
  Ok y ⟨0,0,-1,-1,0,-2,0,0,0,0,4,0,0,0,0,11⟩ ∨
  Ok y ⟨0,0,-2,-2,0,-2,0,0,2,0,4,0,0,0,-1,11⟩ ∨
  Ok y ⟨0,0,-1,-1,0,0,0,0,0,0,0,0,2,0,0,11⟩ ∨
  Ok y ⟨0,0,-2,-2,0,0,0,0,2,0,0,0,2,0,-1,11⟩

def vR4 (y : Point) : Prop :=
  Ok y ⟨0,0,-1,-1,0,1,0,0,0,0,2,0,0,0,0,10⟩ ∨
  Ok y ⟨0,0,1,1,0,1,0,0,-3,0,2,0,0,0,0,10⟩ ∨
  Ok y ⟨0,0,0,0,0,1,0,0,-1,0,2,0,0,0,-1,10⟩ ∨
  Ok y ⟨0,0,-2,-2,0,-1,0,0,1,0,4,0,0,0,0,10⟩ ∨
  Ok y ⟨0,0,0,0,0,-1,0,0,-2,0,4,0,0,0,0,10⟩ ∨
  Ok y ⟨0,0,-1,-1,0,-1,0,0,0,0,4,0,0,0,-1,10⟩ ∨
  Ok y ⟨0,0,-2,-2,0,0,0,0,1,0,2,0,1,0,0,10⟩ ∨
  Ok y ⟨0,0,0,0,0,0,0,0,-2,0,2,0,1,0,0,10⟩ ∨
  Ok y ⟨0,0,-1,-1,0,0,0,0,0,0,2,0,1,0,-1,10⟩ ∨
  Ok y ⟨0,0,-1,-1,0,2,0,0,0,0,0,0,1,0,0,10⟩ ∨
  Ok y ⟨0,0,1,1,0,2,0,0,-3,0,0,0,1,0,0,10⟩ ∨
  Ok y ⟨0,0,0,0,0,2,0,0,-1,0,0,0,1,0,-1,10⟩ ∨
  Ok y ⟨0,0,-2,-2,0,0,0,0,1,0,2,0,1,0,0,10⟩ ∨
  Ok y ⟨0,0,0,0,0,0,0,0,-2,0,2,0,1,0,0,10⟩ ∨
  Ok y ⟨0,0,-1,-1,0,0,0,0,0,0,2,0,1,0,-1,10⟩ ∨
  Ok y ⟨0,0,-2,-2,0,1,0,0,1,0,0,0,2,0,0,10⟩ ∨
  Ok y ⟨0,0,0,0,0,1,0,0,-2,0,0,0,2,0,0,10⟩ ∨
  Ok y ⟨0,0,-1,-1,0,1,0,0,0,0,0,0,2,0,-1,10⟩ ∨
  Ok y ⟨0,0,-1,-1,0,-1,0,0,1,0,0,1,1,0,0,10⟩ ∨
  Ok y ⟨0,0,1,1,0,-1,0,0,-2,0,0,1,1,0,0,10⟩ ∨
  Ok y ⟨0,0,0,0,0,-1,0,0,0,0,0,1,1,0,-1,10⟩ ∨
  Ok y ⟨0,0,-1,-1,0,-1,0,0,1,0,1,0,1,0,0,10⟩ ∨
  Ok y ⟨0,0,1,1,0,-1,0,0,-2,0,1,0,1,0,0,10⟩ ∨
  Ok y ⟨0,0,0,0,0,-1,0,0,0,0,1,0,1,0,-1,10⟩

def discSuper4 (y : Point) : Prop :=
  Ok y ⟨0,0,0,0,0,-1,0,0,-1,0,1,0,1,0,0,9⟩ ∨
  Ok y ⟨0,0,0,0,0,-1,0,0,-1,0,3,0,0,0,0,9⟩

def discB3 (y : Point) : Prop :=
  Ok y ⟨0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,6⟩ ∨
  Ok y ⟨0,-2,0,0,6,3,0,0,0,0,0,0,0,0,0,24⟩

def sPos (y : Point) : Prop :=
  Ok y ⟨0,-1,0,0,2,2,0,0,0,0,0,0,0,0,0,16⟩ ∨
  Ok y ⟨0,-2,0,0,5,3,0,0,0,0,0,0,0,0,0,16⟩

def discB2 (y : Point) : Prop :=
  Ok y ⟨0,0,1,1,0,-1,0,0,-3,0,0,0,0,0,0,16⟩ ∨
  Ok y ⟨0,-1,1,1,2,2,0,0,-3,0,0,0,0,0,0,16⟩ ∨
  Ok y ⟨0,-2,1,1,5,3,0,0,-3,0,0,0,0,0,0,16⟩

def discUV2 (y : Point) : Prop :=
  Ok y ⟨0,-2,1,1,7,4,0,0,-3,0,0,0,0,0,0,32⟩ ∨
  Ok y ⟨0,-2,2,2,7,4,0,0,-7,0,0,0,0,0,0,32⟩ ∨
  Ok y ⟨0,-4,1,1,14,8,0,0,-3,0,0,0,0,0,0,32⟩ ∨
  Ok y ⟨0,-4,2,2,14,8,0,0,-7,0,0,0,0,0,0,32⟩

def g2b5 (y : Point) : Prop :=
  Ok y ⟨0,0,-1,-1,0,0,0,0,4,0,0,0,0,0,0,0⟩ ∨
  Ok y ⟨0,0,0,0,0,-2,0,0,0,0,5,0,0,0,0,26⟩ ∨
  Ok y ⟨0,0,0,0,1,2,0,0,-3,0,0,0,1,0,0,26⟩ ∨
  Ok y ⟨0,0,0,0,1,-1,0,0,-1,0,4,0,0,0,0,26⟩

def g2b6 (y : Point) : Prop :=
  Ok y ⟨0,0,-1,-1,0,0,0,0,5,0,0,0,0,0,0,0⟩ ∨
  Ok y ⟨0,0,0,0,0,-2,0,0,0,0,6,0,0,0,0,26⟩ ∨
  Ok y ⟨0,0,0,0,1,3,0,0,-4,0,0,0,1,0,0,26⟩ ∨
  Ok y ⟨0,0,0,0,1,-1,0,0,-1,0,5,0,0,0,0,26⟩

def pv3 (y : Point) : Prop :=
  Ok y ⟨0,0,1,0,0,0,0,0,0,-2,0,0,0,0,0,0⟩ ∨
  Ok y ⟨0,0,0,0,0,0,4,0,0,-1,0,0,0,0,0,1⟩ ∨
  Ok y ⟨0,0,4,0,4,0,0,0,-2,-5,0,0,0,0,0,40⟩ ∨
  Ok y ⟨0,0,2,0,4,0,0,0,0,-3,0,0,0,0,0,40⟩ ∨
  Ok y ⟨0,0,4,0,0,-4,0,0,-2,-4,0,0,0,0,0,40⟩ ∨
  Ok y ⟨0,0,2,0,0,-4,0,0,0,-2,0,0,0,0,0,40⟩ ∨
  Ok y ⟨0,0,4,4,0,0,0,0,4,-13,0,0,0,0,0,12⟩ ∨
  Ok y ⟨0,0,-4,-4,0,0,11,0,-4,11,0,0,0,0,0,12⟩ ∨
  Ok y ⟨0,0,0,0,0,0,12,0,0,-1,0,0,0,0,0,4⟩ ∨
  Ok y ⟨0,0,0,0,0,1,0,0,0,-1,0,0,0,0,0,1⟩ ∨
  Ok y ⟨0,-1,0,0,0,0,1,0,0,1,0,0,0,0,0,0⟩

def lin9 (y : Point) : Prop :=
  Ok y ⟨0,0,1,0,0,0,0,0,0,-2,0,0,0,0,0,0⟩ ∨
  Ok y ⟨0,0,0,0,0,0,4,0,0,-1,0,0,0,0,0,1⟩ ∨
  Ok y ⟨-4,0,4,0,0,0,1,0,0,-3,0,0,0,0,0,7⟩

def lin7 (y : Point) : Prop :=
  Ok y ⟨4,0,0,-3,0,0,0,0,0,0,0,0,0,0,0,10⟩ ∨
  Ok y ⟨1,0,0,-1,0,0,2,0,0,0,0,0,0,0,0,2⟩ ∨
  Ok y ⟨1,0,-1,0,0,0,2,1,0,0,0,0,0,0,0,3⟩ ∨
  Ok y ⟨0,0,-1,0,0,0,8,1,0,0,0,0,0,0,0,24⟩

structure Core (y : Point) : Prop where
  nn : Nonneg y
  h3 : Ok y ⟨0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,-2⟩
  h5 : Ok y ⟨2,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,1⟩
  h7 : Ok y ⟨-96,160,-91,0,-100,0,0,0,0,0,0,0,0,0,0,-725⟩
  h8 : Ok y ⟨0,0,1,-1,0,0,0,-1,0,0,0,0,0,0,0,0⟩
  h9 : Ok y ⟨0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,-14⟩
  h10 : Ok y ⟨0,-2,1,1,0,-1,0,0,1,0,0,0,0,0,0,0⟩
  h11 : Ok y ⟨0,2,-1,-1,0,1,0,0,-1,0,0,0,0,0,0,1⟩
  h12 : Ok y ⟨0,0,0,0,2,2,0,0,-1,0,-1,0,0,0,0,3⟩
  h13 : Ok y ⟨0,1,0,0,0,1,0,0,-1,0,0,-1,0,0,0,1⟩
  h14 : Ok y ⟨0,-3,2,2,1,0,0,0,0,0,0,0,-1,0,0,3⟩
  h15 : Ok y ⟨-2,0,1,1,0,-1,0,0,0,0,0,0,0,-1,0,1⟩
  h16 : Ok y ⟨0,0,0,0,-1,0,0,0,0,0,0,0,0,1,1,0⟩
  hbad : Ok y ⟨-2,8,-7,0,-5,0,-7,-21,0,0,0,0,0,0,0,5⟩

structure Cell0 (y : Point) : Prop extends Core y where
  z0 : Ok y ⟨0,0,-1,-1,0,0,0,0,2,0,0,0,0,0,0,0⟩
  ugap_x : gap_x y
  ulin7 : lin7 y
  uI : I y
  uvR4 : vR4 y
  uvR : vR y
  utight : tight y
  unewKs : newKs y

structure Cell1 (y : Point) : Prop extends Core y where
  z0 : Ok y ⟨0,0,1,1,0,0,0,0,-2,0,0,0,0,0,0,0⟩
  z2 : Ok y ⟨0,0,-1,-1,0,-1,0,0,2,0,1,0,1,0,0,1⟩
  z3 : Ok y ⟨-2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
  ugap_x : gap_x y
  ulin7 : lin7 y
  udisc : disc y
  udiscB3 : discB3 y
  udiscOdd : discOdd y

structure Cell2 (y : Point) : Prop extends Core y where
  z2 : Ok y ⟨0,0,-1,-1,0,-1,0,0,2,0,1,0,1,0,0,1⟩
  z3 : Ok y ⟨2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
  uLcost : Lcost y
  ulin7 : lin7 y
  udisc : disc y
  udiscOdd : discOdd y
  usPos : sPos y

structure Cell3 (y : Point) : Prop extends Core y where
  z0 : Ok y ⟨0,0,1,1,0,0,0,0,-3,0,0,0,0,0,0,0⟩
  z1 : Ok y ⟨-2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
  udiscUV2 : discUV2 y
  udiscSuper4 : discSuper4 y
  ulin7 : lin7 y

structure Cell4 (y : Point) : Prop extends Core y where
  z0 : Ok y ⟨0,0,1,1,0,0,0,0,-3,0,0,0,0,0,0,0⟩
  z1 : Ok y ⟨2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
  uDlo : Dlo y
  uLcost : Lcost y
  udiscUV2 : discUV2 y
  udiscSuper4 : discSuper4 y
  ulin7 : lin7 y

structure Cell5 (y : Point) : Prop extends Core y where
  z0 : Ok y ⟨0,0,-1,-1,0,0,0,0,2,0,0,0,0,0,0,0⟩
  z1 : Ok y ⟨0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,-59⟩
  z2 : Ok y ⟨7,0,0,-5,0,0,10,0,0,0,0,0,0,0,0,74⟩
  ugap_x : gap_x y
  uI : I y
  uvR4 : vR4 y
  uvR : vR y
  utight : tight y
  unewKs : newKs y

structure Cell6 (y : Point) : Prop extends Core y where
  z0 : Ok y ⟨0,0,1,1,0,0,0,0,-2,0,0,0,0,0,0,0⟩
  z2 : Ok y ⟨0,0,-1,-1,0,-1,0,0,2,0,1,0,1,0,0,1⟩
  z3 : Ok y ⟨-2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
  z4 : Ok y ⟨0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,-59⟩
  z5 : Ok y ⟨7,0,0,-5,0,0,10,0,0,0,0,0,0,0,0,74⟩
  uDbHi : DbHi y
  udisc : disc y
  udiscB3 : discB3 y
  udiscOdd : discOdd y

structure Cell7 (y : Point) : Prop extends Core y where
  z2 : Ok y ⟨0,0,-1,-1,0,-1,0,0,2,0,1,0,1,0,0,1⟩
  z3 : Ok y ⟨2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
  z4 : Ok y ⟨0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,-59⟩
  z5 : Ok y ⟨7,0,0,-5,0,0,10,0,0,0,0,0,0,0,0,74⟩
  uLcost : Lcost y
  udisc : disc y
  udiscOdd : discOdd y
  usPos : sPos y

structure Cell8 (y : Point) : Prop extends Core y where
  z0 : Ok y ⟨0,0,1,1,0,0,0,0,-3,0,0,0,0,0,0,0⟩
  z1 : Ok y ⟨-2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
  z2 : Ok y ⟨0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,-59⟩
  z3 : Ok y ⟨7,0,0,-5,0,0,10,0,0,0,0,0,0,0,0,74⟩
  uDhi : Dhi y
  udiscSuper4 : discSuper4 y

structure Cell9 (y : Point) : Prop extends Core y where
  z0 : Ok y ⟨0,0,1,1,0,0,0,0,-3,0,0,0,0,0,0,0⟩
  z1 : Ok y ⟨2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
  z2 : Ok y ⟨0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,-59⟩
  z3 : Ok y ⟨7,0,0,-5,0,0,10,0,0,0,0,0,0,0,0,74⟩
  uLcost : Lcost y
  udiscUV2 : discUV2 y
  udiscSuper4 : discSuper4 y

structure Cell10 (y : Point) : Prop extends Core y where
  z0 : Ok y ⟨0,0,-1,-1,0,0,0,0,2,0,0,0,0,0,0,0⟩
  z1 : Ok y ⟨0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,-59⟩
  z2 : Ok y ⟨60,0,-285,0,0,0,4560,285,0,323,0,0,0,0,0,30936⟩
  ugap_x : gap_x y
  ulin9 : lin9 y
  uI : I y
  uvR : vR y
  utight : tight y
  unewKs : newKs y
  ugap3 : gap3 y

structure Cell11 (y : Point) : Prop extends Core y where
  z0 : Ok y ⟨0,0,1,1,0,0,0,0,-2,0,0,0,0,0,0,0⟩
  z1 : Ok y ⟨0,0,-1,-1,0,0,0,0,3,0,0,0,0,0,0,0⟩
  z2 : Ok y ⟨0,0,-1,-1,0,-1,0,0,2,0,1,0,1,0,0,1⟩
  z3 : Ok y ⟨-2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
  z4 : Ok y ⟨0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,-59⟩
  z5 : Ok y ⟨60,0,-285,0,0,0,4560,285,0,323,0,0,0,0,0,30936⟩
  uDn : Dn y
  uDbHi : DbHi y
  ugap_x : gap_x y
  ulin9 : lin9 y
  udisc : disc y
  udiscB3 : discB3 y
  udiscOdd : discOdd y

structure Cell12 (y : Point) : Prop extends Core y where
  z2 : Ok y ⟨0,0,-1,-1,0,-1,0,0,2,0,1,0,1,0,0,1⟩
  z3 : Ok y ⟨2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
  z4 : Ok y ⟨0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,-59⟩
  z5 : Ok y ⟨60,0,-285,0,0,0,4560,285,0,323,0,0,0,0,0,30936⟩
  uDbLo : DbLo y
  uLcost : Lcost y
  ulin9 : lin9 y
  udisc : disc y
  udiscOdd : discOdd y
  usPos : sPos y

structure Cell13 (y : Point) : Prop extends Core y where
  z0 : Ok y ⟨0,0,1,1,0,0,0,0,-3,0,0,0,0,0,0,0⟩
  z1 : Ok y ⟨-2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
  z2 : Ok y ⟨0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,-59⟩
  z3 : Ok y ⟨60,0,-285,0,0,0,4560,285,0,323,0,0,0,0,0,30936⟩
  uDn : Dn y
  uDhi : Dhi y
  uDbHi : DbHi y
  uDel : Del y
  uDeltan : Deltan y
  udiscUV2 : discUV2 y
  udiscB2 : discB2 y
  ugap_x : gap_x y
  udiscSuper4 : discSuper4 y
  ulin9 : lin9 y
  upv3 : pv3 y

structure Cell14 (y : Point) : Prop extends Core y where
  z0 : Ok y ⟨0,0,1,1,0,0,0,0,-3,0,0,0,0,0,0,0⟩
  z1 : Ok y ⟨2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
  z2 : Ok y ⟨0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,-59⟩
  z3 : Ok y ⟨60,0,-285,0,0,0,4560,285,0,323,0,0,0,0,0,30936⟩
  uDlo : Dlo y
  usq : sq y
  uLcost : Lcost y
  udiscUV2 : discUV2 y
  ug2b5 : g2b5 y
  ug2b6 : g2b6 y
  udiscSuper4 : discSuper4 y
  ulin9 : lin9 y


end Grid
end ELong

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace ELong

noncomputable def p1 (r : ℝ) := 3*r+5*r^2+4*r^3
noncomputable def p2 (r : ℝ) := 2+8*r+12*r^2+8*r^3
noncomputable def p3 (r : ℝ) := 1+3*r+5*r^2+4*r^3

structure Arc (a b m V w l r u z L D B t d e v T : ℝ) : Prop where
  ha : 10 ≤ a
  hb : 5*a ≤ b
  hm : 1 ≤ m
  hmb : m+1 ≤ b
  hv : 6 ≤ V
  hw : 1 ≤ w
  hl : 1 ≤ l
  hr : 0 < r
  hu : 0 < u
  hz : 0 < z
  hL : 0 < L
  h1 : r*l = w
  h2 : u*a^2 = b
  h3 : z*b=m*a
  h4 : u*L=w
  h5 : t=a^2-r*(2*a+1)
  ht : 0 < t
  hd : d=b-r*a^2-2*r*(1+r)*a
  he : e*t=r*(a*p2 r+p3 r)
  he' : d=m+1+p1 r+e-v
  hb' : b*t ≤ 2*r*(a^2+a+1)^2
  hv0 : 0 < v
  hv1 : v < m+1
  hv2 : v ≤ 1/V+5*m^2/b
  hT : T*(r*a^2)=2*(1+r)*(2*d+1)*r*a+d^2+d+m+1
  hD : D = T*l^3
  hB : B = (e-v)*l^3

variable {a b m V w l r u z L D B t d e v T : ℝ}

set_option maxHeartbeats 800000 in
lemma Arc.basic (f : Arc a b m V w l r u z L D B t d e v T) :
    0 < e ∧ 0 < d ∧ r ≤ u ∧ L ≤ l ∧ 0 < T ∧ 0 < D ∧
    m=z*u*a ∧ m^2/b=z^2*u := by
  have ha : 0 < a := by linarith only [f.ha]
  have hb : 0 < b := by linarith only [f.hb,ha]
  have hm : 0 < m := by linarith only [f.hm]
  have hr := f.hr
  have hl : 0 < l := by linarith only [f.hl]
  have he : 0 < e := by
    apply pos_of_mul_pos_left _ f.ht.le
    rw [f.he]
    unfold p2 p3
    positivity
  have hd : 0 < d := by
    have hp : 0 < p1 r := by unfold p1; positivity
    linarith only [f.he',hp,he,f.hv1]
  have hru : r ≤ u := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ha)
    linarith only [f.h2,hd,f.hd,show 0 < 2*r*(1+r)*a by positivity]
  have hLl : L ≤ l := by
    apply le_of_mul_le_mul_left _ f.hu
    rw [f.h4,← f.h1]
    exact mul_le_mul_of_nonneg_right hru hl.le
  have ht : 0 < T := by
    apply pos_of_mul_pos_left _ (show 0 ≤ r*a^2 by positivity)
    rw [f.hT]
    positivity
  have hm' : m=z*u*a := by
    apply mul_right_cancel₀ ha.ne'
    linarith only [f.h3,congrArg (fun t => z*t) f.h2]
  refine ⟨he,hd,hru,hLl,ht,by rw [f.hD]; positivity,hm',?_⟩
  apply (div_eq_iff hb.ne').mpr
  rw [hm',← f.h2]
  ring

set_option maxHeartbeats 1300000 in
lemma Arc.local_bounds (f : Arc a b m V w l r u z L D B t d e v T)
    (hs : 8*r ≤ a) (h1 : 4*(1+r) ≤ a) :
    u ≤ 4*r ∧ l ≤ 4*L ∧ d ≤ 2*m+8*r*(1+r)^2 ∧
    T*(r*a^2) ≤ 12*m*r*(1+r)*a + 64*r^2*(1+r)^3*a+20*m^2 ∧
    0 < T-2*(e-v) ∧
    (T-2*(e-v))*(r*a^2) ≤
      (12*m*(1+r)+8*r+16*r^2+12*r^3)*r*a+2*v*r*a^2+20*m^2+160*r^2*(1+r)^4 := by
  have ha : 0 < a := by linarith only [f.ha]
  have hb : 0 < b := by linarith only [f.hb,ha]
  have hm : 0 < m := by linarith only [f.hm]
  have hr := f.hr
  have hl : 0 < l := by linarith only [f.hl]
  have hu := f.hu
  have hv := f.hv0
  obtain ⟨he,hd,_,_,_,_,_,_⟩ := f.basic
  have ht3 : 2*a^2 ≤ 3*t := by
    linarith only [f.h5,mul_le_mul_of_nonneg_right hs (show 0 ≤ 2*a+1 by positivity),
      mul_le_mul_of_nonneg_right f.ha ha.le,ha]
  have hA : 8*(a^2+a+1) ≤ 9*a^2 := by
    linarith only [f.ha,mul_le_mul_of_nonneg_right f.ha ha.le]
  have hur : u ≤ 4*r := by
    apply le_of_mul_le_mul_right _ (show 0 < a^4 by positivity)
    have hA' := pow_le_pow_left₀ (show 0 ≤ 8*(a^2+a+1) by positivity) hA 2
    linarith only [mul_le_mul_of_nonneg_left hA' hr.le, f.hb',
      mul_le_mul_of_nonneg_left ht3 hb.le,congrArg (fun y => y*a^2) f.h2,
      show 0 ≤ r*a^4 by positivity]
  have hl4 : l ≤ 4*L := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [f.h1,f.h4,mul_le_mul_of_nonneg_right hur f.hL.le]
  have hp1 : p1 r ≤ 4*r*(1+r)^2 := by
    unfold p1
    linarith only [hr,sq_nonneg r]
  have hp2 : p2 r ≤ 8*(1+r)^3 := by
    unfold p2
    linarith only [hr,sq_nonneg r]
  have hp3 : 2*p3 r ≤ p2 r := by
    unfold p2 p3
    linarith only [hr,sq_nonneg r]
  have he16 : e*a ≤ 16*r*(1+r)^3 := by
    apply le_of_mul_le_mul_right _ ha
    have h3 : 3*p3 r ≤ a*p2 r := by
      linarith only [hp3,mul_le_mul_of_nonneg_right f.ha (show 0 ≤ p2 r by unfold p2; positivity),
        show 0 ≤ p2 r by unfold p2; positivity]
    linarith only [f.he,mul_le_mul_of_nonneg_left ht3 he.le,
      mul_le_mul_of_nonneg_left hp2 (show 0 ≤ a*r by positivity),mul_le_mul_of_nonneg_left h3 hr.le]
  have he4 : e ≤ 4*r*(1+r)^2 := by
    apply le_of_mul_le_mul_right _ ha
    linarith only [he16,mul_le_mul_of_nonneg_right h1 (show 0 ≤ r*(1+r)^2 by positivity)]
  have hd2 : d ≤ 2*m+8*r*(1+r)^2 := by
    linarith only [f.he',hp1,he4,hv,f.hm]
  have hd3 : d^2+d+m+1 ≤ 20*m^2+128*r^2*(1+r)^4 := by
    have h3 := pow_le_pow_left₀ (show 0 ≤ d+1 by positivity)
      (show d+1 ≤ 3*m+8*r*(1+r)^2 by linarith only [hd2,f.hm]) 2
    linarith only [h3,sq_nonneg (3*m-8*r*(1+r)^2),hd,f.hm,
      mul_le_mul_of_nonneg_right f.hm hm.le]
  refine ⟨hur,hl4,hd2,?_,?_,?_⟩
  · have h3 := mul_le_mul_of_nonneg_right
      (show 2*d+1 ≤ 6*m+16*r*(1+r)^2 by linarith only [hd2,f.hm])
      (show 0 ≤ (1+r)*r*a by positivity)
    linarith only [f.hT,h3,hd3,mul_le_mul_of_nonneg_right h1
      (show 0 ≤ r^2*(1+r)^3 by positivity)]
  · have hc : 0 < 2*r*p2 r-(2*a-4*(1+r))*e := by
      apply pos_of_mul_pos_left _ f.ht.le
      have hid : (2*r*p2 r-(2*a-4*(1+r))*e)*t =
          2*r*(12*a*r^3+19*a*r^2+13*a*r+3*a+6*r^3+8*r^2+6*r+2) := by
        rw [sub_mul,mul_assoc _ e,f.he,f.h5]
        unfold p2 p3
        ring
      rw [hid]
      positivity
    apply pos_of_mul_pos_left _ (show 0 ≤ r*a^2 by positivity)
    have hv' : 0 < (2*a-4*(1+r))*v := mul_pos (by linarith only [h1,ha]) hv
    unfold p2 at hc
    have he' := f.he'
    unfold p1 at he'
    linarith only [f.hT,mul_pos hc (show 0 < r*a by positivity),
      mul_pos hv' (show 0 < r*a by positivity),congrArg (fun y => 4*(1+r)*y*r*a) he',
      show 0 < (8*r+16*r^2+12*r^3+4*(1+r)*(m+1)+2*(1+r))*r*a+d^2+d+m+1 by positivity]
  have he2 : r*p2 r ≤ e*a := by
    apply le_of_mul_le_mul_right _ ha
    linarith only [f.he,congrArg (fun y => e*y) f.h5,
      show 0 ≤ r*p3 r by unfold p3; positivity,show 0 ≤ r*(2*a+1)*e by positivity]
  have he3 : (2*r*p2 r-(2*a-4*(1+r))*e)*a ≤ 32*r*(1+r)^4 := by
    linarith only [mul_le_mul_of_nonneg_left he2
      (show 0 ≤ 2*a-4*(1+r) by linarith only [h1,ha]),
      mul_le_mul_of_nonneg_left hp2 (show 0 ≤ 4*r*(1+r) by positivity)]
  unfold p2 at he3
  have he' := f.he'
  unfold p1 at he'
  linarith only [f.hT,hd3,congrArg (fun y => 4*(1+r)*y*r*a) he',
    mul_le_mul_of_nonneg_left he3 hr.le,
    mul_le_mul_of_nonneg_right f.hm (show 0 ≤ (1+r)*r*a by positivity),
    show 0 ≤ (1+r)*v*r*a by positivity,show 0 ≤ (1+r)*r*a by positivity]

end ELong

namespace ELong

variable {a b m V w l r u z L D B t d e v T : ℝ}

set_option maxHeartbeats 1000000 in
lemma Arc.db (f : Arc a b m V w l r u z L D B t d e v T)
    (hr8 : 8*r ≤ a) (hr4 : 4*(1+r) ≤ a) :
    0 < D-B ∧ D-B ≤ D+64*L^3*(1/V+5*m^2/b) := by
  have hl : 0 < l := by linarith only [f.hl]
  have he := f.basic.1
  have ht := f.basic.2.2.2.2.1
  obtain ⟨_,hl4,_,_,hp,_⟩ := f.local_bounds hr8 hr4
  rw [f.hD,f.hB]
  constructor
  · linarith only [mul_pos hp (pow_pos hl 3),mul_pos ht (pow_pos hl 3)]
  have hv := f.hv0
  linarith only [mul_le_mul (pow_le_pow_left₀ hl.le hl4 3) f.hv2 hv.le
    (pow_nonneg (show 0 ≤ 4*L by linarith only [hl4,hl]) 3),mul_pos he (pow_pos hl 3)]

set_option maxHeartbeats 1200000 in
lemma Arc.low (f : Arc a b m V w l r u z L D B t d e v T)
    (hu1 : u ≤ 1) (hz1 : z ≤ 1) {k : ℝ}
    (hk : D=k*l^2-8*w^2*l-4*w^3) :
    D ≤ 2^14*w*L^2*z ∧ 0 < k ∧ k ≤ 2^10*w*max u z := by
  have ha : 0 < a := by linarith only [f.ha]
  have hm : 0 < m := by linarith only [f.hm]
  have hr := f.hr
  have hu := f.hu
  have hz := f.hz
  have hw : 0 < w := by linarith only [f.hw]
  have hl : 0 < l := by linarith only [f.hl]
  obtain ⟨_,_,hru,_,_,hd,hm',_⟩ := f.basic
  have hr1 := hru.trans hu1
  obtain ⟨hur,hl4,_,ht,_,_⟩ := f.local_bounds
    (by linarith only [hr1,f.ha]) (by linarith only [hr1,f.ha])
  have hm4 : m ≤ 4*z*r*a := by
    linarith only [hm',mul_le_mul_of_nonneg_left hur (show 0 ≤ z*a by positivity)]
  have hza : 1 ≤ z*a := by
    linarith only [f.hm,hm',mul_le_mul_of_nonneg_left hu1 (show 0 ≤ z*a by positivity)]
  have hs : T ≤ 928*r*z := by
    apply le_of_mul_le_mul_right _ (show 0 < r*a^2 by positivity)
    have h1 : m*(1+r) ≤ 8*z*r*a := by
      linarith only [mul_le_mul_of_nonneg_left hr1 hm.le,hm4]
    have h2 : (1+r)^3 ≤ 8*z*a := by
      linarith only [pow_le_pow_left₀ (show 0 ≤ 1+r by positivity)
        (show 1+r ≤ 2 by linarith only [hr1]) 3,hza]
    have h3 : m^2 ≤ 16*z*r^2*a^2 := by
      linarith only [pow_le_pow_left₀ hm.le hm4 2,mul_le_mul_of_nonneg_right hz1
        (show 0 ≤ z*r^2*a^2 by positivity)]
    linarith only [ht,mul_le_mul_of_nonneg_right h1 (show 0 ≤ r*a by positivity),
      mul_le_mul_of_nonneg_right h2 (show 0 ≤ r^2*a by positivity),h3]
  have hs' : D ≤ 928*w*z*l^2 := by
    linarith only [f.hD,mul_le_mul_of_nonneg_right hs (pow_nonneg hl.le 3),
      congrArg (fun y => y*z*l^2) f.h1]
  refine ⟨?_,?_,?_⟩
  · linarith only [hs',mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hl4 2)
      (show 0 ≤ 928*w*z by positivity),show 0 ≤ w*z*L^2 by positivity]
  · apply pos_of_mul_pos_left _ (sq_nonneg l)
    linarith only [hk,hd,show 0 ≤ 8*w^2*l+4*w^3 by positivity]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl)
  have hw1 : w ≤ u*l := f.h1.symm.le.trans (mul_le_mul_of_nonneg_right hru hl.le)
  have hw2 : w ≤ l := hw1.trans (by linarith only [mul_le_mul_of_nonneg_right hu1 hl.le])
  have hw3 : w^2 ≤ max u z*l^2 := by
    linarith only [mul_le_mul hw1 hw2 hw.le (show 0 ≤ u*l by positivity),
      mul_le_mul_of_nonneg_right (le_max_left u z) (sq_nonneg l)]
  linarith only [hk,hs',mul_le_mul_of_nonneg_left hw3 hw.le,
    mul_le_mul_of_nonneg_left (le_max_right u z) (show 0 ≤ w*l^2 by positivity),
    mul_le_mul_of_nonneg_left (hw1.trans (mul_le_mul_of_nonneg_right (le_max_left u z) hl.le))
      (show 0 ≤ w*l by positivity),mul_le_mul_of_nonneg_right (le_max_left u z)
      (show 0 ≤ w*l^2 by positivity),show 0 ≤ u*w*l^2 by positivity]

set_option maxHeartbeats 1200000 in
lemma Arc.high (f : Arc a b m V w l r u z L D B t d e v T)
    (hu1 : 1 ≤ u) (hu8 : 8*u ≤ a) (hz1 : z ≤ 1) :
    D ≤ 2^16*w^3*max z (u/a) := by
  have ha : 0 < a := by linarith only [f.ha]
  have hm : 0 < m := by linarith only [f.hm]
  have hr := f.hr
  have hu := f.hu
  have hz := f.hz
  have hw : 0 < w := by linarith only [f.hw]
  have hl : 0 < l := by linarith only [f.hl]
  have hL := f.hL
  obtain ⟨_,_,hru,_,_,_,hm',_⟩ := f.basic
  obtain ⟨hur,hl4,_,ht,_,_⟩ := f.local_bounds
    (by linarith only [hru,hu8]) (by linarith only [hru,hu1,hu8])
  let X := max z (u/a)
  have hx : z ≤ X := le_max_left _ _
  have hx0 := hz.trans_le hx
  have hxa : u ≤ X*a := (div_le_iff₀ ha).mp (le_max_right _ _)
  have hu2 : u ≤ u^2 := by linarith only [mul_le_mul_of_nonneg_right hu1 hu.le]
  have h1 : m*(1+r) ≤ 2*X*u^3*a := by
    have hma : m ≤ X*u*a := by rw [hm']; gcongr
    linarith only [mul_le_mul hma (show 1+r ≤ 2*u by linarith only [hu1,hru])
      (show 0 ≤ 1+r by positivity) (show 0 ≤ X*u*a by positivity),
      mul_le_mul_of_nonneg_left hu2 (show 0 ≤ X*u*a by positivity)]
  have h2 : r*(1+r)^3 ≤ 8*X*u^3*a := by
    linarith only [mul_le_mul (hru.trans hxa) (pow_le_pow_left₀ (show 0 ≤ 1+r by positivity)
      (show 1+r ≤ 2*u by linarith only [hu1,hru]) 3) (show 0 ≤ (1+r)^3 by positivity)
      (show 0 ≤ X*a by positivity)]
  have h3 : m^2 ≤ 4*X*r*u^3*a^2 := by
    have hma : m ≤ 4*X*r*a := by
      linarith only [hm',mul_le_mul_of_nonneg_right
        (mul_le_mul hx hur hu.le hx0.le) ha.le]
    have hmb : m ≤ u^3*a := by
      linarith only [hm',mul_le_mul_of_nonneg_right hz1 (show 0 ≤ u*a by positivity),
        mul_le_mul_of_nonneg_right hu2 ha.le,
        mul_le_mul_of_nonneg_right hu2 (show 0 ≤ u*a by positivity)]
    linarith only [mul_le_mul hma hmb hm.le (show 0 ≤ 4*X*r*a by positivity)]
  have hs : T ≤ 616*X*u^3 := by
    apply le_of_mul_le_mul_right _ (show 0 < r*a^2 by positivity)
    linarith only [ht,h3,mul_le_mul_of_nonneg_right h1 (show 0 ≤ r*a by positivity),
      mul_le_mul_of_nonneg_right h2 (show 0 ≤ r*a by positivity)]
  rw [f.hD,← f.h4]
  change T*l^3 ≤ 2^16*(u*L)^3*X
  linarith only [mul_le_mul hs (pow_le_pow_left₀ hl.le hl4 3) (pow_nonneg hl.le 3)
    (show 0 ≤ 616*X*u^3 by positivity),show 0 ≤ X*u^3*L^3 by positivity]

set_option maxHeartbeats 1500000 in
lemma Arc.narrow (f : Arc a b m V w l r u z L D B t d e v T)
    (hu1 : 1 ≤ u) (hu8 : 8*u ≤ a) (hu2 : u^2 ≤ a) :
    0 < D-2*B ∧ D-2*B ≤ 2^18*L^3*(u^3/a+m^2/b+1/V+m*u/a) := by
  have ha : 0 < a := by linarith only [f.ha]
  have hb : 0 < b := by linarith only [f.hb,ha]
  have hm : 0 < m := by linarith only [f.hm]
  have hv : 0 < V := by linarith only [f.hv]
  have hr := f.hr
  have hu := f.hu
  have hl : 0 < l := by linarith only [f.hl]
  have hL := f.hL
  obtain ⟨_,_,hru,_,_,_,_,_⟩ := f.basic
  obtain ⟨hur,hl4,_,_,ht,ht'⟩ := f.local_bounds
    (by linarith only [hru,hu8]) (by linarith only [hru,hu1,hu8])
  have h1 : 12*m*(1+r)+8*r+16*r^2+12*r^3 ≤ 24*m*u+36*u^3 := by
    have hru2 := pow_le_pow_left₀ hr.le hru 2
    have hru3 := pow_le_pow_left₀ hr.le hru 3
    linarith only [mul_le_mul_of_nonneg_left (show 1+r ≤ 2*u by linarith only [hru,hu1]) hm.le,
      hru,hru2,hru3,mul_le_mul_of_nonneg_right hu1 hu.le,mul_le_mul_of_nonneg_right hu1 (sq_nonneg u)]
  have h2 : m^2 ≤ 4*(m^2/b)*r*a^2 := by
    have hx : m^2/b*b=m^2 := div_mul_cancel₀ _ hb.ne'
    linarith only [hx,mul_le_mul_of_nonneg_left hur (show 0 ≤ m^2/b*a^2 by positivity),
      congrArg (fun y => m^2/b*y) f.h2]
  have h3 : r*(1+r)^4 ≤ 16*u^3*a := by
    linarith only [mul_le_mul hru (pow_le_pow_left₀ (show 0 ≤ 1+r by positivity)
      (show 1+r ≤ 2*u by linarith only [hu1,hru]) 4) (show 0 ≤ (1+r)^4 by positivity) hu.le,
      mul_le_mul_of_nonneg_left hu2 (show 0 ≤ u^3 by positivity)]
  let X := u^3/a+m^2/b+1/V+m*u/a
  have hx : 0 < X := by unfold X; positivity
  have h4 : T-2*(e-v) ≤ 4096*X := by
    apply le_of_mul_le_mul_right _ (show 0 < r*a^2 by positivity)
    have hv' : v ≤ 1/V+5*(m^2/b) := by
      simpa only [mul_div_assoc] using f.hv2
    have hx' : X*a=u^3+(m^2/b+1/V)*a+m*u := by
      unfold X
      rw [add_mul,add_mul,add_mul,div_mul_cancel₀ _ ha.ne',div_mul_cancel₀ _ ha.ne']
      ring
    linarith only [ht',h2,mul_le_mul_of_nonneg_right h1 (show 0 ≤ r*a by positivity),
      mul_le_mul_of_nonneg_left h3 hr.le,congrArg (fun y => y*r*a) hx',
      mul_le_mul_of_nonneg_right hv' (show 0 ≤ r*a^2 by positivity),
      show 0 ≤ r*a*u^3 by positivity,show 0 ≤ r*a*m*u by positivity,
      show 0 ≤ r*a^2*(m^2/b) by positivity,show 0 ≤ r*a^2*(1/V) by positivity]
  have eq : D-2*B=(T-2*(e-v))*l^3 := by rw [f.hD,f.hB];ring
  rw [eq]
  refine ⟨mul_pos ht (pow_pos hl 3),?_⟩
  change _ ≤ 2^18*L^3*X
  linarith only [mul_le_mul h4 (pow_le_pow_left₀ hl.le hl4 3) (pow_nonneg hl.le 3)
    (show 0 ≤ 4096*X by positivity)]

end ELong

namespace ELong

noncomputable def digit (a b w l F : ℝ) := F*l^2-(2*b+1)*l+w*a^2-4*w
noncomputable def second (a b w l F : ℝ) := digit a b w l F*l^2-8*w^2*l-4*w^3
noncomputable def third (a b m w l : ℝ) :=
  (b-m-1)*l^3-w*(a^2*l^2+2*a*(l^2+w*l)+3*l^2+5*w*l+4*w^2)

structure RIn (a b m V w l H U K x F : ℝ) : Prop where
  ha : 10 ≤ a
  hb : 5*a ≤ b
  hm : 1 ≤ m
  hmb : m+1 ≤ b
  hv : 6 ≤ V
  hw : 1 ≤ w
  hl : 1 ≤ l
  hH : 1 ≤ H
  hU : 1 ≤ U
  hK0 : 1 ≤ K
  hA : a^2+a+1=x*U
  hF : F*w*a^2=b^2+b+1+m
  hZ : w*x^2*H=1+b^2*V
  hK : K*H+1=V*(b+1+m)
  hlK : K*U^2+w*(2*a+1)=a^2*l

variable {a b m V w l r u z L D B t d e v T H U K x F : ℝ}

set_option maxHeartbeats 2200000 in
lemma RIn.arc (s : RIn a b m V w l H U K x F) :
    ∃ r u z L t d e v T : ℝ, Arc a b m V w l r u z L
      (second a b w l F) (third a b m w l) t d e v T := by
  have ha : 0 < a := by linarith only [s.ha]
  have hb : 0 < b := by linarith only [s.hb,ha]
  have hm : 0 < m := by linarith only [s.hm]
  have hw : 0 < w := by linarith only [s.hw]
  have hl : 0 < l := by linarith only [s.hl]
  have hH : 0 < H := by linarith only [s.hH]
  have hU : 0 < U := by linarith only [s.hU]
  have hK : 0 < K := by linarith only [s.hK0]
  have hV : 0 < V := by linarith only [s.hv]
  let r := w/l
  let u := b/a^2
  let z := m*a/b
  let L := w/u
  let t := a^2-r*(2*a+1)
  let d := b-r*a^2-2*r*(1+r)*a
  let v := (b+(m+1)*((m+1)*V-1)+1)/(K*H)
  let e := d-(m+1)-p1 r+v
  let T := F*l-(2*b+1)+r*a^2-4*r*(1+r)^2
  have hr : 0 < r := by unfold r; positivity
  have hu : 0 < u := by unfold u; positivity
  have hz : 0 < z := by unfold z; positivity
  have hL : 0 < L := by unfold L; positivity
  have hrw : r*l=w := div_mul_cancel₀ _ hl.ne'
  have htK : t*l=K*U^2 := by
    unfold t
    linarith only [s.hlK,congrArg (fun y => y*(2*a+1)) hrw]
  have ht : 0 < t := pos_of_mul_pos_left (by rw [htK]; positivity : 0 < t*l) hl.le
  have hv : v*(K*H)=b+(m+1)*((m+1)*V-1)+1 :=
    div_mul_cancel₀ _ (mul_pos hK hH).ne'
  have hM : 0 < (m+1)*V-1 := by
    linarith only [s.hv,mul_pos hm hV]
  have hv0 : 0 < v := pos_of_mul_pos_left (by rw [hv]; positivity : 0 < v*(K*H)) (mul_pos hK hH).le
  have hv1 : v < m+1 := by
    apply lt_of_mul_lt_mul_right _ (mul_pos hK hH).le
    have hb1 : 1 ≤ b := by linarith only [s.hb,s.ha]
    linarith only [hv,congrArg (fun y => (m+1)*y) s.hK,
      mul_le_mul_of_nonneg_left s.hv hb.le,show 0 ≤ b*m*V by positivity,hb1]
  have hv2 : v ≤ 1/V+5*m^2/b := by
    apply le_of_mul_le_mul_right _ (mul_pos hb hV)
    have h1 : v*(b*V) ≤ b+5*m^2*V := by
      have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (show 0 ≤ m+1 by positivity)
        (show m+1 ≤ 2*m by linarith only [s.hm]) 2) hV.le
      linarith only [h2,hv,congrArg (fun y => v*y) s.hK,mul_pos hv0 hM,hm,
        show 0 ≤ m^2*V by positivity]
    linarith only [h1,congrArg (fun y => b*y) (div_mul_cancel₀ (1:ℝ) hV.ne'),
      congrArg (fun y => V*y) (div_mul_cancel₀ (5*m^2) hb.ne')]
  have ht1 : (b+v-(m+1))*t=r*(a^2+a+1)^2 := by
    have hy : (b+v-(m+1))*K=w*x^2 := by
      apply mul_right_cancel₀ hH.ne'
      linarith only [hv,s.hZ,congrArg (fun y => (b-m-1)*y) s.hK]
    apply mul_right_cancel₀ hl.ne'
    rw [s.hA]
    linarith only [congrArg (fun y => (b+v-(m+1))*y) htK,
      congrArg (fun y => y*U^2) hy,congrArg (fun y => y*(x*U)^2) hrw]
  have hb2 : b*t ≤ 2*r*(a^2+a+1)^2 := by
    have hkb : b*K ≤ 2*(w*x^2) := by
      apply le_of_mul_le_mul_right _ hH
      linarith only [s.hZ,congrArg (fun y => b*y) s.hK,
        mul_le_mul_of_nonneg_left s.hmb (mul_pos hb hV).le,hb]
    apply le_of_mul_le_mul_right _ hl
    rw [s.hA]
    linarith only [mul_le_mul_of_nonneg_right hkb (sq_nonneg U),
      congrArg (fun y => b*y) htK,congrArg (fun y => y*(x*U)^2) hrw]
  refine ⟨r,u,z,L,t,d,e,v,T,s.ha,s.hb,s.hm,s.hmb,s.hv,s.hw,s.hl,hr,hu,hz,hL,hrw,
    div_mul_cancel₀ _ (sq_pos_of_pos ha).ne',div_mul_cancel₀ _ hb.ne',
    (by unfold L; rw [mul_comm]; exact div_mul_cancel₀ _ hu.ne'),rfl,ht,rfl,?_,?_,hb2,hv0,hv1,hv2,?_,?_,?_⟩
  · unfold e d p1 p2 p3
    unfold t at ht1 ⊢
    linarith only [ht1]
  · unfold e
    ring
  · have hf : F*(r*l)*a^2=b^2+b+1+m := by rw [hrw,s.hF]
    unfold T d
    linarith only [hf]
  · unfold second digit T
    rw [← hrw]
    ring
  · unfold third e d p1
    rw [← hrw]
    ring

set_option maxHeartbeats 1200000 in
lemma Arc.quot (f : Arc a b m V w l r u z L D B t d e v T)
    (hF : F*w*a^2=b^2+b+1+m) (hu8 : 8*u ≤ a) :
    0 < F*l^2-w*(a^2+a+1) ∧
    F*l^2-w*(a^2+a+1) ≤ 2^8*w*max (a*max 1 u) (m/u) := by
  have ha : 0 < a := by linarith only [f.ha]
  have hb : 0 < b := by linarith only [f.hb,ha]
  have hm : 0 < m := by linarith only [f.hm]
  have hr := f.hr
  have hu := f.hu
  have hw : 0 < w := by linarith only [f.hw]
  obtain ⟨_,hd,hru,_,_,_,_,_⟩ := f.basic
  have hr4 : 4*(1+r) ≤ a := by linarith only [f.ha,hru,hu8]
  obtain ⟨hur,_,hd2,_,_,_⟩ := f.local_bounds (by linarith only [hru,hu8]) hr4
  have hf : F*l^2*(r^2*a^2)=w*(b^2+b+1+m) := by
    linarith only [congrArg (fun y => F*a^2*y^2) f.h1,congrArg (fun y => w*y) hF]
  have hbb : r*(a^2+2*a) ≤ b := by
    linarith only [hd,f.hd,show 0 ≤ r^2*a by positivity]
  constructor
  · apply pos_of_mul_pos_left _ (show 0 ≤ r^2*a^2 by positivity)
    linarith only [hf,mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (show 0 ≤ r*(a^2+2*a) by positivity) hbb 2) hw.le,
      show 0 < 3*w*r^2*a^3+3*w*r^2*a^2+w*(b+1+m) by positivity]
  let X := max (a*max 1 u) (m/u)
  have hax : a*max 1 u ≤ X := le_max_left _ _
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hax
  have hmx : m ≤ X*u := (div_le_iff₀ hu).mp (le_max_right _ _)
  have hx2 : a*(1+r) ≤ 2*X := by
    linarith only [hax,mul_le_mul_of_nonneg_left (le_max_left 1 u) ha.le,
      mul_le_mul_of_nonneg_left (hru.trans (le_max_right 1 u)) ha.le]
  have hxr : m ≤ 4*X*r := by
    linarith only [hmx,mul_le_mul_of_nonneg_left hur hx.le]
  have h1 : b-r*a^2+2 ≤ 24*X*r := by
    linarith only [hd2,f.hd,f.hm,hxr,mul_le_mul_of_nonneg_left hr4
      (show 0 ≤ r*(1+r) by positivity),mul_le_mul_of_nonneg_left hx2 hr.le]
  have h2 : b+r*a^2 ≤ 8*r*a^2 := by
    linarith only [f.h2,mul_le_mul_of_nonneg_right hur (sq_nonneg a),mul_pos hr (sq_pos_of_pos ha)]
  have h3 : b^2+b+1+m ≤ r^2*a^4+192*X*r^2*a^2 := by
    have ht := mul_le_mul h1 h2 (show 0 ≤ b+r*a^2 by positivity) (show 0 ≤ 24*X*r by positivity)
    linarith only [ht,f.h2,f.hmb,
      show 0 ≤ r*a^2 by positivity]
  change _ ≤ 2^8*w*X
  apply le_of_mul_le_mul_right _ (show 0 < r^2*a^2 by positivity)
  linarith only [hf,mul_le_mul_of_nonneg_left h3 hw.le,show 0 ≤ w*r^2*a^2*(a+1) by positivity,
    show 0 ≤ w*r^2*a^2*X by positivity]

end ELong

namespace ELong

variable {a b m V w l r u z L D B t d e v T H U K x F : ℝ}

set_option maxHeartbeats 1500000 in
lemma Arc.del (f : Arc a b m V w l r u z L D B t d e v T)
    (s : RIn a b m V w l H U K x F) (hu1 : 1 ≤ u) (hu8 : 8*u ≤ a) :
    0 < H*l^2-w*V*U^2 ∧ H*l^2-w*V*U^2 ≤ 2^9*H*L^2*max (u/a) (m/b) := by
  have ha : 0 < a := by linarith only [f.ha]
  have hb : 0 < b := by linarith only [f.hb,ha]
  have hm : 0 < m := by linarith only [f.hm]
  have hv : 0 < V := by linarith only [f.hv]
  have hr := f.hr
  have hu := f.hu
  have hw : 0 < w := by linarith only [f.hw]
  have hl : 0 < l := by linarith only [f.hl]
  have hH : 0 < H := by linarith only [s.hH]
  have hU : 0 < U := by linarith only [s.hU]
  have hL := f.hL
  obtain ⟨_,hd,hru,_,_,_,_,_⟩ := f.basic
  have hr4 : 4*(1+r) ≤ a := by linarith only [f.ha,hru,hu8]
  obtain ⟨hur,hl4,hd2,_,_,_⟩ := f.local_bounds (by linarith only [hru,hu8]) hr4
  let X := max (u/a) (m/b)
  have hx : 0 < X := lt_of_lt_of_le (by positivity : 0 < u/a) (le_max_left _ _)
  have hxa : u ≤ X*a := (div_le_iff₀ ha).mp (le_max_left _ _)
  have hxb : m ≤ X*b := (div_le_iff₀ hb).mp (le_max_right _ _)
  let A := b-r*a^2+m+1
  have hA : 1 < A := by
    unfold A
    linarith only [f.hd,hd,hm,show 0 < 2*r*(1+r)*a by positivity]
  have hA24 : A ≤ 24*X*r*a^2 := by
    have hmx : m ≤ 4*X*r*a^2 := by
      linarith only [hxb,congrArg (fun y => X*y) f.h2,
        mul_le_mul_of_nonneg_right hur (show 0 ≤ X*a^2 by positivity)]
    have hu2 : 1+r ≤ 2*X*a := by linarith only [hxa,hru,hu1]
    unfold A
    linarith only [f.hd,hd2,f.hm,hmx,mul_le_mul_of_nonneg_right hr4
      (show 0 ≤ r*(1+r) by positivity),mul_le_mul_of_nonneg_right hu2
      (show 0 ≤ r*a by positivity)]
  have hident : (H*l^2-w*V*U^2)*a^2 = U^2*l*(V*A-1)+H*w*l*(2*a+1) := by
    unfold A
    linarith only [congrArg (fun y => U^2*l*y) s.hK,
      congrArg (fun y => H*l*y) s.hlK,congrArg (fun y => V*U^2*a^2*y) f.h1]
  have hp : 0 < H*l^2-w*V*U^2 := by
    apply pos_of_mul_pos_left _ (sq_nonneg a)
    have : 0 < V*A-1 := by linarith only [mul_lt_mul_of_pos_left hA hv,f.hv]
    rw [hident]
    positivity
  refine ⟨hp,?_⟩
  have hwu : U^2*l*(V*A-1) ≤ 24*X*H*l^2*a^2 := by
    linarith only [mul_le_mul_of_nonneg_right hA24 (show 0 ≤ U^2*l*V by positivity),
      congrArg (fun y => 24*X*U^2*V*a^2*y) f.h1,
      mul_pos hp (show 0 < 24*X*a^2 by positivity),show 0 ≤ U^2*l by positivity]
  have hwr : H*w*l*(2*a+1) ≤ 3*X*H*l^2*a^2 := by
    rw [← f.h1]
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul (hru.trans hxa)
      (show 2*a+1 ≤ 3*a by linarith only [f.ha]) (show 0 ≤ 2*a+1 by positivity)
      (mul_pos hx ha).le) (show 0 ≤ H*l^2 by positivity)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ha)
  change _ ≤ 2^9*H*L^2*X*a^2
  linarith only [hwu,hwr,hident,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hl4 2)
    (show 0 ≤ X*H*a^2 by positivity),show 0 ≤ X*H*L^2*a^2 by positivity]

set_option maxHeartbeats 1100000 in
lemma digit_square {m w l k D C E t : ℤ} (hm : 1 ≤ m) (hw : 1 ≤ w) (hl : 1 ≤ l)
    (hwl : w ≤ l) (hk : 1 ≤ k) (hd : 1 ≤ D)
    (hh : D=k*l^2-8*w^2*l-4*w^3)
    (hc : C=k*w-2*(k*l-8*w^2)) (he : E=k^2-16*C)
    (ht : w*t=k^3+(4*m+3)*D) (ho : Odd t) :
    w^2 ≤ 2^9*k^4 ∨ w ≤ 2^7*m*D := by
  have hm0 : 0 < m := by omega
  have hw0 : 0 < w := by omega
  have hl0 : 0 < l := by omega
  have hk0 : 0 < k := by omega
  have hd0 : 0 < D := by omega
  by_cases hkw : w ≤ k
  · left
    have hs := pow_le_pow_left₀ hw0.le hkw 2
    linarith only [hs,pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 1) hk 2,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 1) hk 2) (sq_nonneg k)]
  by_cases hdw : w ≤ D
  · right
    linarith only [hdw,mul_le_mul_of_nonneg_right hm hd0.le,hd0]
  have h1 : 8*w^2 ≤ k*l := by
    apply le_of_mul_le_mul_right _ hl0
    linarith only [hh,hd,show 0 < w^3 by positivity]
  have hc2 : C*l^2=4*w^4+D*w-2*D*l := by
    rw [hc,hh]
    ring
  have hcl : -4*k^2 ≤ C ∧ C ≤ 4*k^2 := by
    have hk2 := pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 1) hk 2
    have hdl := mul_le_mul_of_nonneg_right ((le_of_not_ge hdw).trans hwl) hl0.le
    constructor
    · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl0)
      linarith only [hc2,hdl,mul_le_mul_of_nonneg_right hk2 (sq_nonneg l),mul_pos hd0 hw0,
        show 0 ≤ w^4 by positivity,sq_nonneg l]
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl0)
    linarith only [hc2,hdl,mul_le_mul_of_nonneg_right hk2 (sq_nonneg l),
      mul_le_mul_of_nonneg_left hwl hd0.le,mul_pos hd0 hl0,pow_le_pow_left₀ (show 0 ≤ 8*w^2 by positivity) h1 2,
      sq_nonneg l,show 0 ≤ k^2*l^2 by positivity]
  have hc4 : C^2 ≤ 16*k^4 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hcl.2) (sub_nonneg.mpr hcl.1)]
  have he2 : w^2*E=2*k*w*C-C^2+4*k*D := by rw [he,hh,hc];ring
  have he3 : -28*k^3 ≤ E*w ∧ E*w ≤ 28*k^3 := by
    have hcc := mul_le_mul_of_nonneg_left (le_of_not_ge hkw) (show 0 ≤ k^3 by positivity)
    have hd3 : k*D ≤ k^3*w := by
      have hh' : k ≤ k^3 := by
        linarith only [mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 1) hk 2) hk0.le]
      exact mul_le_mul hh' (le_of_not_ge hdw) hd0.le (by positivity)
    constructor <;> apply le_of_mul_le_mul_right _ hw0 <;>
      linarith only [he2,hcc,hd3,hc4,sq_nonneg C,mul_pos hk0 hd0,
        mul_le_mul_of_nonneg_left hcl.1 (mul_pos hk0 hw0).le,
        mul_le_mul_of_nonneg_left hcl.2 (mul_pos hk0 hw0).le,show 0 ≤ k^3*w by positivity]
  have heq : w^2*(t-8*E)=k*E*w+8*C^2-32*k*D+(4*m+3)*w*D := by
    linarith only [congrArg (fun y => w*y) ht,congrArg (fun y => w*k*y) he,he2]
  have hb1 : 32*k*D ≤ 32*m*w*D := by
    linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge hkw) hd0.le,
      mul_le_mul_of_nonneg_right hm (mul_pos hw0 hd0).le]
  have hs : w^2 ≤ 156*k^4+40*m*w*D := by
    obtain ⟨i,hi⟩ := ho
    have hsplit : t-8*E ≤ -1 ∨ 1 ≤ t-8*E := by omega
    rcases hsplit with hs|hs <;>
      linarith only [heq,hb1,hc4,sq_nonneg C,mul_le_mul_of_nonneg_left hs (sq_nonneg w),
        mul_le_mul_of_nonneg_left he3.1 hk0.le,mul_le_mul_of_nonneg_left he3.2 hk0.le,
        mul_le_mul_of_nonneg_right hm (mul_pos hw0 hd0).le,mul_pos hk0 hd0,
        mul_pos hw0 hd0,show 0 ≤ k^4 by positivity]
  by_cases h : w^2 ≤ 2^9*k^4
  · exact Or.inl h
  right
  apply le_of_mul_le_mul_right _ hw0
  linarith only [hs,lt_of_not_ge h,show 0 ≤ k^4 by positivity,show 0 ≤ m*w*D by positivity]

end ELong

namespace ELong

structure Steps (a b m V w l H U x F : ℝ) : Prop where
  hx : 0 < x
  hI : w ≤ H → 0 < F*l^2-w*(a^2+a+1) → min (H/w) (w*x) ≤ F*l^2-w*(a^2+a+1)
  hk : 0 < digit a b w l F → 1 ≤ digit a b w l F*max 1 (w/H)
  hd : 0 < second a b w l F → 1 ≤ second a b w l F*max 1 (w/H)
  hb : w ≤ H → 0 < second a b w l F-third a b m w l →
    l ≤ second a b w l F-third a b m w l
  hn : w ≤ H → 0 < second a b w l F-2*third a b m w l →
    1 ≤ second a b w l F-2*third a b m w l
  hs : w^2 ≤ H → w ≤ l → 0 < digit a b w l F → 0 < second a b w l F →
    w^2 ≤ 2^9*(digit a b w l F)^4 ∨ w ≤ 2^7*m*second a b w l F
  hD : 0 < H*l^2-w*V*U^2 → min w H ≤ H*l^2-w*V*U^2
  hN : w ≤ H → 0 < H*l^2-w*V*U^2 →
    H/w ≤ ((m+1)*((H*l^2-w*V*U^2)/w)+U^2)^2

structure Discrete (a b m V w l H U x y : ℤ) : Prop where
  hm : 1 ≤ m
  hw : 1 ≤ w
  hl : 1 ≤ l
  hH : 1 ≤ H
  hx : 0 < x
  oa : Odd a
  ow : Odd w
  el : Even l
  hA : a^2+a+1=x*U
  hB : b^2+b+1+m=H*a^2*y
  hN : H ∣ ((m+1)*V-1)^2+V
  hwH : w ≤ H → w ∣ H
  hHw : H ≤ w → H ∣ w
  hw2 : w^2 ≤ H → w^2 ∣ H
  hR : ∀ r : ℤ, H=w*r → r ∣ w*x ∨ w*x ∣ r

variable {a b m V w l H U x y : ℤ}

private lemma one_le_cast {r : ℝ} (hr : 0 < r) {z : ℤ} (hz : (z:ℝ)=r) : (1:ℝ) ≤ r := by
  rw [← hz] at hr ⊢
  have : (0:ℤ) < z := by exact_mod_cast hr
  exact_mod_cast (show 1 ≤ z by omega)

private lemma dvd_real {x y : ℤ} (_hx : 0 < x) (h : x ∣ y) {t : ℝ}
    (he : (y:ℝ)=t) (ht : 0 < t) : (x:ℝ) ≤ t := by
  rw [← he] at ht ⊢
  have hh : (0:ℤ) < y := by exact_mod_cast ht
  exact_mod_cast (Int.le_of_dvd hh h)

set_option maxHeartbeats 1000000 in
lemma Discrete.square (s : Discrete a b m V w l H U x y)
    (h : w^2 ≤ H) (hwl : w ≤ l) {F k D : ℤ} (hF : F*w=H*y)
    (hk : k=F*l^2-(2*b+1)*l+w*a^2-4*w) (hd : D=k*l^2-8*w^2*l-4*w^3)
    (hk0 : 0 < k) (hd0 : 0 < D) :
    w^2 ≤ 2^9*k^4 ∨ w ≤ 2^7*m*D := by
  obtain ⟨g,hg⟩ := s.hw2 h
  have hw0 : 0 < w := s.hw
  have hF' : F=w*g*y := by
    apply mul_right_cancel₀ hw0.ne'
    rw [hF,hg];ring
  let Z := g*y*l^2+a^2-4
  have hZ : k=w*Z-(2*b+1)*l := by unfold Z;rw [hk,hF'];ring
  have h1 : w ∣ k^2+(4*m+3)*l^2 := by
    refine ⟨w*Z^2-2*Z*(2*b+1)*l+4*w*g*a^2*y*l^2,?_⟩
    rw [hZ]
    have hb := s.hB
    rw [hg] at hb
    linarith only [congrArg (fun q => 4*q*l^2) hb]
  obtain ⟨T,hT⟩ := h1
  let t := k*T-(4*m+3)*(8*w*l+4*w^2)
  have ht : w*t=k^3+(4*m+3)*D := by
    unfold t
    linarith only [congrArg (fun q => k*q) hT,congrArg (fun q => (4*m+3)*q) hd]
  have ho : Odd k := by
    obtain ⟨u,hu⟩ := s.el
    obtain ⟨z,hz⟩ := s.ow.mul (show Odd (a^2) from s.oa.pow)
    refine ⟨2*F*u^2-(2*b+1)*u+z-2*w,?_⟩
    rw [hk,hz,hu]
    ring
  have he : Even D := by
    obtain ⟨u,hu⟩ := s.el
    refine ⟨2*k*u^2-8*w^2*u-2*w^3,?_⟩
    rw [hd,hu]
    ring
  have hodd : Odd t := by
    have ht' : Odd (w*t) := by
      rw [ht]
      exact (show Odd (k^3) from ho.pow).add_even (he.mul_left _)
    exact Int.odd_mul.mp ht' |>.2
  exact digit_square s.hm s.hw s.hl hwl hk0 hd0 hd rfl rfl ht hodd

set_option maxHeartbeats 1000000 in
lemma Discrete.norm (s : Discrete a b m V w l H U x y)
    {r : ℤ} (hr : H=w*r) (hp : 0 < r*l^2-V*U^2) :
    r ≤ ((m+1)*(r*l^2-V*U^2)+U^2)^2 := by
  let D := r*l^2-V*U^2
  change 0 < D at hp
  have h1 : r ∣ ((m+1)*D+U^2)^2-D*U^2 := by
    obtain ⟨c,hc⟩ := s.hN
    rw [hr] at hc
    refine ⟨w*c*U^4 + (m+1)^2*r*l^4 - 2*(m+1)^2*l^2*V*U^2 +
      (2*(m+1)-1)*l^2*U^2,?_⟩
    unfold D
    linarith only [congrArg (fun q => q*U^4) hc]
  have hm := s.hm
  have h2 : 0 < ((m+1)*D+U^2)^2-D*U^2 := by
    have hm' := mul_le_mul_of_nonneg_right hm hp.le
    have hl := pow_le_pow_left₀ (show 0 ≤ D+U^2 by positivity)
      (show D+U^2 ≤ (m+1)*D+U^2 by linarith only [hm',hp]) 2
    linarith only [hl,sq_pos_of_pos hp,show 0 ≤ D*U^2 by positivity,show 0 ≤ U^4 by positivity]
  exact (Int.le_of_dvd h2 h1).trans (sub_le_self _ (by positivity))

set_option maxHeartbeats 2400000 in
lemma Discrete.steps (s : Discrete a b m V w l H U x y) {F : ℝ}
    (hF : F*w=(H:ℝ)*y) : Steps a b m V w l H U x F := by
  have hw : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w from s.hw)
  have hh : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H from s.hH)
  have hl : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l from s.hl)
  have hq : (w:ℝ) ≤ H → ∃ r : ℤ, H=w*r ∧ (H:ℝ)/w=r ∧ F=(r:ℝ)*y := by
    intro h
    obtain ⟨r,hr⟩ := s.hwH (by exact_mod_cast h)
    have hr' : (H:ℝ)=(w:ℝ)*r := by exact_mod_cast hr
    refine ⟨r,hr,(div_eq_iff hw.ne').mpr (by rw [hr',mul_comm]),?_⟩
    apply mul_right_cancel₀ hw.ne'
    rw [hF,hr'];ring
  have hZ : ∃ c d : ℤ, max 1 ((w:ℝ)/H) = c ∧ F*max 1 ((w:ℝ)/H)=d := by
    rcases le_total (w:ℝ) H with h|h
    · obtain ⟨r,_,_,hr⟩ := hq h
      rw [max_eq_left ((div_le_one hh).mpr h)]
      exact ⟨1,r*y,by norm_num,by push_cast;rw [mul_one,hr]⟩
    obtain ⟨r,hr⟩ := s.hHw (by exact_mod_cast h)
    rw [max_eq_right ((one_le_div hh).mpr h)]
    refine ⟨r,y,(div_eq_iff hh.ne').mpr (by rw [mul_comm];exact_mod_cast hr),?_⟩
    rw [← mul_div_assoc,hF,mul_comm, mul_div_cancel_right₀ _ hh.ne']
  obtain ⟨c,d,hc,hd⟩ := hZ
  refine ⟨by exact_mod_cast s.hx,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro h hpos
    obtain ⟨r,hr,he,hf⟩ := hq h
    rw [he]
    have hr0 : 0 < r := pos_of_mul_pos_right (by rw [← hr];exact s.hH) (by linarith only [s.hw])
    let z := r*y*l^2-w*(a^2+a+1)
    have hz : (z:ℝ)=F*l^2-w*((a:ℝ)^2+a+1) := by unfold z;push_cast;rw [hf]
    rcases s.hR r hr with h'|h'
    · apply (min_le_left _ _).trans
      apply dvd_real hr0 _ hz hpos
      unfold z
      rw [s.hA,← mul_assoc w x]
      exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_left h' _)
    apply (min_le_right _ _).trans
    rw [← Int.cast_mul]
    apply dvd_real (mul_pos (show 0 < w from s.hw) s.hx) _ hz hpos
    unfold z
    rw [s.hA,← mul_assoc w x]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h' _) _) (dvd_mul_right _ _)
  · intro h
    apply one_le_cast (mul_pos h (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
      (z := d*l^2+c*(-(2*b+1)*l+w*a^2-4*w))
    unfold digit
    push_cast
    rw [hc] at hd ⊢
    linarith only [congrArg (fun y : ℝ => y*l^2) hd]
  · intro h
    apply one_le_cast (mul_pos h (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
      (z := d*l^4+c*((-(2*b+1)*l+w*a^2-4*w)*l^2-8*w^2*l-4*w^3))
    unfold second digit
    push_cast
    rw [hc] at hd ⊢
    linarith only [congrArg (fun y : ℝ => y*l^4) hd]
  · intro h hpos
    obtain ⟨r,_,_,hf⟩ := hq h
    apply dvd_real (show 0 < l from s.hl)
      (dvd_mul_left l (((r*y*l^2-(2*b+1)*l+w*a^2-4*w)*l-8*w^2-
        (b-m-1)*l^2+w*(a^2*l+2*a*(l+w)+3*l+5*w)))) _ hpos
    unfold second digit third
    rw [hf]
    push_cast
    ring
  · intro h hpos
    obtain ⟨r,_,_,hf⟩ := hq h
    apply one_le_cast hpos (z := (r*y*l^2-(2*b+1)*l+w*a^2-4*w)*l^2-8*w^2*l-4*w^3-
      2*((b-m-1)*l^3-w*(a^2*l^2+2*a*(l^2+w*l)+3*l^2+5*w*l+4*w^2)))
    unfold second digit third
    rw [hf]
    push_cast
    ring
  · intro h hwl hk hd'
    have hw2 : w ≤ H := by
      have hw2 : w^2 ≤ H := by exact_mod_cast h
      nlinarith only [hw2,s.hw]
    obtain ⟨r,hr,_,hf⟩ := hq (by exact_mod_cast hw2)
    let k := r*y*l^2-(2*b+1)*l+w*a^2-4*w
    let D := k*l^2-8*w^2*l-4*w^3
    have hk' : digit a b w l F=(k:ℝ) := by unfold digit k;rw [hf];push_cast;ring
    have hD' : second a b w l F=(D:ℝ) := by unfold second D;rw [hk'];push_cast;ring
    rw [hk'] at hk ⊢
    rw [hD'] at hd' ⊢
    exact_mod_cast s.square (by exact_mod_cast h) (by exact_mod_cast hwl)
      (F := r*y) (k := k) (D := D) (by rw [hr];ring) rfl rfl
      (by exact_mod_cast hk) (by exact_mod_cast hd')
  · intro hd'
    let D := H*l^2-w*V*U^2
    have hD' : (D:ℝ)=(H:ℝ)*l^2-w*V*U^2 := by unfold D;push_cast;ring
    rcases le_total (w:ℝ) H with h|h
    · apply (min_le_left _ _).trans
      apply dvd_real (show 0 < w from s.hw) _ hD' hd'
      exact dvd_sub (dvd_mul_of_dvd_left (s.hwH (by exact_mod_cast h)) _)
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    apply (min_le_right _ _).trans
    apply dvd_real (show 0 < H from s.hH) _ hD' hd'
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (s.hHw (by exact_mod_cast h)) _) _)
  · intro h hd'
    obtain ⟨r,hr,he,_⟩ := hq h
    let S := r*l^2-V*U^2
    have hS : (H:ℝ)*l^2-w*V*U^2=(S:ℝ)*w := by
      unfold S
      have h1 : (H:ℝ)=(w:ℝ)*r := by exact_mod_cast hr
      rw [h1]
      push_cast
      ring
    rw [hS] at hd'
    rw [he,hS,mul_div_cancel_right₀ _ hw.ne']
    have hp : 0 < S := by exact_mod_cast (pos_of_mul_pos_left hd' hw.le)
    exact_mod_cast s.norm hr hp

end ELong

namespace ELong

structure AOut (a b m V w H x u z L : ℝ) : Prop where
  gap : a ≤ 2^3*w ∨ u ≤ 2^2*w
  quot : H ≤ w ∨ min (H/w) (w*x) ≤ 2^8*w*max (a*max 1 u) (m/u)
  dlo : u ≤ 1 → 1 ≤ 2^17*w*L^2*z*max 1 (w/H)
  kl : u ≤ 1 → 1 ≤ 2^10*w*max u z*max 1 (w/H)
  blo : u ≤ 1 → H ≤ w ∨ L ≤ 2^22*w*L^2*z ∨
    L ≤ 2^22*L^3*(m^2/b) ∨ L ≤ 2^22*L^3*(1/V)
  sq : u ≤ 1 → H ≤ w^2 ∨ 1 ≤ z ∨ w^2 ≤ 2^58*(w*max u z)^4 ∨ w ≤ 2^23*m*w*L^2*z
  dhi : 1 ≤ u → 1 ≤ 2^17*w^3*max z (u/a)*max 1 (w/H)
  bhi : 1 ≤ u → a ≤ 2^4*u ∨ H ≤ w ∨ L ≤ 2^22*w^3*max z (u/a) ∨
    L ≤ 2^22*L^3*(m^2/b) ∨ L ≤ 2^22*L^3*(1/V)
  dn : 1 ≤ u → a ≤ 2^6*u^2 ∨ H ≤ w ∨ 1 ≤ 2^24*L^3*(u^3/a) ∨
    1 ≤ 2^24*L^3*(m^2/b) ∨ 1 ≤ 2^24*L^3*(1/V) ∨ 1 ≤ 2^24*L^3*(m*u/a)
  dl : 1 ≤ u → a ≤ 2^4*u ∨ min w H ≤ 2^10*H*L^2*max (u/a) (m/b)
  dnrm : 1 ≤ u → H ≤ w ∨ a ≤ 2^4*u ∨ H/w ≤ 2^7*(a^2/x)^4 ∨
    H/w ≤ 2^31*(m*(H/w)*L^2*max (u/a) (m/b))^2

variable {a b m V w l r u z L t d e v T H U K x F : ℝ}

private lemma sumDb {L D B X m b V l : ℝ} (hL : 0 < L)
    (hLl : L ≤ l) (h0 : l ≤ D-B)
    (h1 : D ≤ 2^16*X) (h2 : D-B ≤ D+64*L^3*(1/V+5*m^2/b)) :
    L ≤ 2^22*X ∨ L ≤ 2^22*L^3*(m^2/b) ∨ L ≤ 2^22*L^3*(1/V) := by
  by_contra! h
  obtain ⟨h3,h4,h5⟩ := h
  rw [mul_div_assoc] at h2
  linarith only [h0,h1,h2,hLl,h3,h4,h5,hL]

set_option maxHeartbeats 3000000 in
lemma arc_out (s : RIn a b m V w l H U K x F) (i : Steps a b m V w l H U x F)
    (f : Arc a b m V w l r u z L (second a b w l F) (third a b m w l) t d e v T) :
    AOut a b m V w H x u z L := by
  have ha : 0 < a := by linarith only [f.ha]
  have hm : 0 < m := by linarith only [f.hm]
  have hr := f.hr
  have hu := f.hu
  have hz := f.hz
  have hL := f.hL
  have hw : 0 < w := by linarith only [f.hw]
  have hx := i.hx
  have hU : 0 < U := by linarith only [s.hU]
  obtain ⟨_,_,hru,hLl,_,hD,_,_⟩ := f.basic
  have hxu : x*U ≤ 2*a^2 := by
    linarith only [s.hA,s.ha,mul_le_mul_of_nonneg_right s.ha ha.le]
  have hwH := le_max_left (1:ℝ) (w/H)
  have hwH0 : 0 < max (1:ℝ) (w/H) := lt_of_lt_of_le zero_lt_one hwH
  have hlo : u ≤ 1 → w ≤ L := by
    intro h
    linarith only [f.h4,mul_le_mul_of_nonneg_right h hL.le]
  have hhi : 1 ≤ u → L ≤ w := by
    intro h
    linarith only [f.h4,mul_le_mul_of_nonneg_right h hL.le]
  have hbig : 1 ≤ z → u ≤ 1 → L ≤ 2^17*w*L^2*z := by
    intro h h1
    have h2 := hlo h1
    have h3 : 1 ≤ w*L*z := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le f.hw (f.hw.trans h2)) h
    linarith only [mul_le_mul_of_nonneg_right h3 hL.le,hL]
  have hs : z ≤ 1 → u ≤ 1 → second a b w l F ≤ 2^14*w*L^2*z ∧
      0 < digit a b w l F ∧ digit a b w l F ≤ 2^10*w*max u z :=
    fun h h1 => f.low h1 h rfl
  have hhh : z ≤ 1 → 1 ≤ u → 2^4*u ≤ a →
      second a b w l F ≤ 2^16*w^3*max z (u/a) :=
    fun h h1 h2 => f.high h1 (by linarith only [h2,hu]) h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rcases le_total a (2^3*w) with h|h
    · exact .inl h
    right
    have hrw : r ≤ w := by linarith only [f.h1,mul_le_mul_of_nonneg_left f.hl hr.le]
    have h1 := (f.local_bounds (by linarith only [h,hrw])
      (by linarith only [h,hrw,f.ha])).1
    linarith only [h1,hrw]
  · rcases le_total H w with h|h
    · exact .inl h
    right
    rcases le_total (8*u) a with h1|h1
    · obtain ⟨h2,h3⟩ := f.quot s.hF h1
      exact (i.hI h h2).trans h3
    apply (min_le_right _ _).trans
    have h2 : x ≤ 16*(a*u) := by
      linarith only [hxu,mul_le_mul_of_nonneg_left h1 ha.le,mul_le_mul_of_nonneg_left s.hU hx.le]
    have h3 : a*u ≤ max (a*max 1 u) (m/u) := (mul_le_mul_of_nonneg_left
      (le_max_right 1 u) ha.le).trans (le_max_left _ _)
    linarith only [mul_le_mul_of_nonneg_left h2 hw.le,mul_le_mul_of_nonneg_left h3 hw.le,
      show 0 ≤ w*a*u by positivity]
  · intro h
    rcases le_total z 1 with hz1|hz1
    · apply (i.hd hD).trans
      apply mul_le_mul_of_nonneg_right _ hwH0.le
      linarith only [(hs hz1 h).1,show 0 ≤ w*L^2*z by positivity]
    apply ((f.hw.trans (hlo h)).trans (hbig hz1 h)).trans
    exact le_mul_of_one_le_right (by positivity) hwH
  · intro h
    rcases le_total z 1 with hz1|hz1
    · obtain ⟨_,h1,h2⟩ := hs hz1 h
      exact (i.hk h1).trans (mul_le_mul_of_nonneg_right h2 hwH0.le)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) f.hw)
      (hz1.trans (le_max_right _ _))) hwH
  · intro h
    rcases le_total H w with h0|h0
    · exact .inl h0
    right
    rcases le_total z 1 with hz1|hz1
    · obtain ⟨hp,hb'⟩ := f.db (by linarith only [f.ha,hru,h])
        (by linarith only [f.ha,hru,h])
      have hdb := sumDb (X := w*L^2*z) hL hLl (i.hb h0 hp)
        (by linarith only [(hs hz1 h).1,show 0 ≤ w*L^2*z by positivity]) hb'
      simpa only [mul_assoc] using hdb
    left
    linarith only [hbig hz1 h,show 0 ≤ w*L^2*z by positivity]
  · intro h
    rcases le_total H (w^2) with h0|h0
    · exact .inl h0
    right
    rcases le_total 1 z with hz1|hz1
    · exact .inl hz1
    right
    obtain ⟨hd,hk,hk'⟩ := hs hz1 h
    rcases i.hs h0 ((hlo h).trans hLl) hk hD with h1|h1
    · left
      linarith only [h1,pow_le_pow_left₀ hk.le hk' 4,
        show 0 ≤ (w*max u z)^4 by positivity]
    right
    linarith only [h1,mul_le_mul_of_nonneg_left hd hm.le,show 0 ≤ m*w*L^2*z by positivity]
  · intro h
    rcases le_total (2^4*u) a with hu4|hu4
    · rcases le_total z 1 with hz1|hz1
      · apply (i.hd hD).trans
        apply mul_le_mul_of_nonneg_right _ hwH0.le
        linarith only [hhh hz1 h hu4,show 0 ≤ w^3*max z (u/a) by positivity]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ f.hw))
        (hz1.trans (le_max_left _ _))) hwH
    have h1 : 1 ≤ 2^4*max z (u/a) := by
      have h2 : 1 ≤ 2^4*(u/a) := by rw [← mul_div_assoc];exact (one_le_div ha).mpr hu4
      exact h2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    apply one_le_mul_of_one_le_of_one_le _ hwH
    linarith only [h1,mul_le_mul_of_nonneg_right (one_le_pow₀ f.hw (n:=3))
      (show 0 ≤ max z (u/a) by positivity),show 0 ≤ max z (u/a) by positivity]
  · intro h
    rcases le_total a (2^4*u) with h0|h0
    · exact .inl h0
    right
    rcases le_total H w with h1|h1
    · exact .inl h1
    right
    rcases le_total z 1 with hz1|hz1
    · obtain ⟨hp,hb'⟩ := f.db (by linarith only [h0,hru,h])
        (by linarith only [h0,hru,h])
      have hdb := sumDb (X := w^3*max z (u/a)) hL hLl (i.hb h1 hp)
        (by linarith only [hhh hz1 h h0]) hb'
      simpa only [mul_assoc] using hdb
    left
    have h2 : w ≤ w^3 := by
      linarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ f.hw (n:=2)) hw.le]
    linarith only [hhi h,h2,mul_le_mul_of_nonneg_left (hz1.trans (le_max_left z (u/a)))
      (show 0 ≤ w^3 by positivity),hw]
  · intro h
    rcases le_total a (2^6*u^2) with h0|h0
    · exact .inl h0
    right
    rcases le_total H w with h1|h1
    · exact .inl h1
    right
    have hu2 : u ≤ u^2 := by linarith only [mul_le_mul_of_nonneg_left h hu.le]
    obtain ⟨h2,h3⟩ := f.narrow h (by linarith only [h0,hu2,hu])
      (by linarith only [h0,sq_nonneg u])
    by_contra! h4
    obtain ⟨p1,p2,p3,p4⟩ := h4
    linarith only [i.hn h1 h2,h3,p1,p2,p3,p4]
  · intro h
    rcases le_total a (2^4*u) with h0|h0
    · exact .inl h0
    right
    obtain ⟨h1,h2⟩ := f.del s h (by linarith only [h0,hu])
    linarith only [i.hD h1,h1,h2]
  intro h
  rcases le_total H w with h0|h0
  · exact .inl h0
  right
  rcases le_total a (2^4*u) with h1|h1
  · exact .inl h1
  right
  obtain ⟨hp,hd⟩ := f.del s h (by linarith only [h1,hu])
  have hn := i.hN h0 hp
  have hU' : U ≤ 2*(a^2/x) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hx).mpr
    linarith only [hxu]
  let A := (m+1)*((H*l^2-w*V*U^2)/w)
  have hA : 0 < A := by unfold A;positivity
  change H/w ≤ (A+U^2)^2 at hn
  rcases le_total A (U^2) with h2|h2
  · left
    have h3 : A+U^2 ≤ 8*(a^2/x)^2 := by linarith only [h2,pow_le_pow_left₀ hU.le hU' 2]
    linarith only [hn,pow_le_pow_left₀ (by positivity) h3 2,show 0 ≤ (a^2/x)^4 by positivity]
  right
  let X := max (u/a) (m/b)
  change H*l^2-w*V*U^2 ≤ 2^9*H*L^2*X at hd
  have h3 : A+U^2 ≤ 2^11*(m*(H/w)*L^2*X) := by
    have hc : A*w=(m+1)*(H*l^2-w*V*U^2) := by
      unfold A
      rw [mul_assoc,div_mul_cancel₀ _ hw.ne']
    have h4 : H/w*w=H := div_mul_cancel₀ _ hw.ne'
    apply le_of_mul_le_mul_right _ hw
    linarith only [hc,mul_le_mul_of_nonneg_right h2 hw.le,
      mul_le_mul (show m+1 ≤ 2*m by linarith only [f.hm]) hd hp.le (by positivity),
      congrArg (fun t => t*m*L^2*X) h4]
  change H/w ≤ 2^31*(m*(H/w)*L^2*X)^2
  linarith only [hn,pow_le_pow_left₀ (by positivity) h3 2,sq_nonneg (m*(H/w)*L^2*X)]

end ELong

namespace ELong
namespace Grid

noncomputable def lg (x : ℕ) := Real.log (x:ℝ)
noncomputable def point (a b W x m V G q H F J K n f R : ℕ) : Point :=
  ⟨lg a,lg b,lg W,lg x,lg m,lg V,lg G,lg q,lg H,lg F,lg J,lg K,lg n,lg f,lg R,lg 2⟩

lemma lg_mono {x y : ℕ} (hx : 0 < x) (h : x ≤ y) : lg x ≤ lg y :=
  Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h)

lemma lg_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : lg (x*y) = lg x + lg y := by
  unfold lg
  push_cast
  exact Real.log_mul (by positivity) (by positivity)

lemma lg_pow (x k : ℕ) : lg (x^k) = k*lg x := by
  unfold lg
  push_cast
  exact Real.log_pow _ _

lemma lg_one : lg 1 = 0 := by simp [lg]
lemma lg_pos {x : ℕ} (hx : 0 < x) : 0 ≤ lg x := Real.log_nonneg
  (by exact_mod_cast (show 1 ≤ x from hx))

variable {a b W x m V G q H F J K n f R P Z : ℕ}
set_option maxHeartbeats 1800000 in
lemma discRule (hV : 0 < V) (hH : 0 < H) (hJ : 0 < J) (hn : 0 < n) 
    (h : H ≤ J^2+4*V*n) :
    disc (point a b W x m V G q H F J K n f R) := by
  have h0 : H ≤ 2*J^2 ∨
      H ≤ 2^3*V*n := by
    by_contra! he
    obtain ⟨z0,z1⟩ := he
    linarith only [h,z0,z1]
  rcases h0 with h1|h1
  · left; have hh := lg_mono (by positivity) h1
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · right; have hh := lg_mono (by positivity) h1
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]

set_option maxHeartbeats 1800000 in
lemma discOddRule (hW : 0 < W) (hx : 0 < x) (hV : 0 < V) (hH : 0 < H) (hJ : 0 < J) (hn : 0 < n) (hP : 0 < P) 
    (hy : W*x=P*H) 
    (h : V*H ≤ P+J^2+4*V*n) :
    discOdd (point a b W x m V G q H F J K n f R) := by
  have hy1 := congrArg lg hy
  rw [lg_mul hW hx,lg_mul hP hH] at hy1
  have h0 : V*H ≤ 2^2*P ∨
      V*H ≤ 2^2*J^2 ∨
      V*H ≤ 2^4*V*n := by
    by_contra! he
    obtain ⟨z0,z1,z2⟩ := he
    linarith only [h,z0,z1,z2]
  rcases h0 with h1|h1|h1
  · left; have hh := lg_mono (by positivity) h1
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh,hy1]
  · right; left; have hh := lg_mono (by positivity) h1
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh,hy1]
  · right; right; have hh := lg_mono (by positivity) h1
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh,hy1]

set_option maxHeartbeats 1800000 in
lemma discSuper4Rule (hV : 0 < V) (hH : 0 < H) (hJ : 0 < J) (hn : 0 < n) 
    (h : H*V ≤ 2^8*(J*n+J^3)) :
    discSuper4 (point a b W x m V G q H F J K n f R) := by
  have h0 : H*V ≤ 2^9*J*n ∨
      H*V ≤ 2^9*J^3 := by
    by_contra! he
    obtain ⟨z0,z1⟩ := he
    linarith only [h,z0,z1]
  rcases h0 with h1|h1
  · left; have hh := lg_mono (by positivity) h1
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · right; have hh := lg_mono (by positivity) h1
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]

set_option maxHeartbeats 1800000 in
lemma discB3Rule (hb : 0 < b) (hm : 0 < m) (hV : 0 < V) 
    (h : V ≤ 2^6*m ∨
      b^2 ≤ 2^24*m^6*V^3) :
    discB3 (point a b W x m V G q H F J K n f R) := by
  rcases h with h1|h1
  · left; have hh := lg_mono (by positivity) h1
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · right; have hh := lg_mono (by positivity) h1
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]

set_option maxHeartbeats 1800000 in
lemma sPosRule (hb : 0 < b) (hm : 0 < m) (hV : 0 < V) 
    (h : b ≤ 2^16*m^2*V^2 ∨
      b^2 ≤ 2^16*m^5*V^3) :
    sPos (point a b W x m V G q H F J K n f R) := by
  rcases h with h1|h1
  · left; have hh := lg_mono (by positivity) h1
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · right; have hh := lg_mono (by positivity) h1
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]

set_option maxHeartbeats 1800000 in
lemma discB2Rule (hb : 0 < b) (hW : 0 < W) (hx : 0 < x) (hm : 0 < m) (hV : 0 < V) (hH : 0 < H) (hP : 0 < P) (hZ : 0 < Z) 
    (hy : W*x=P*H) (hz : Z*H^2=P) 
    (h : V ≤ 2^16*Z ∨
      b ≤ 2^16*Z*m^2*V^2 ∨
      b^2 ≤ 2^16*Z*m^5*V^3) :
    discB2 (point a b W x m V G q H F J K n f R) := by
  have hy1 := congrArg lg hy
  rw [lg_mul hW hx,lg_mul hP hH] at hy1
  have hz1 := congrArg lg hz
  simp (disch := positivity) only [lg_mul,lg_pow] at hz1
  norm_num at hz1
  rcases h with h1|h1|h1
  · left; have hh := lg_mono (by positivity) h1
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh,hy1,hz1]
  · right; left; have hh := lg_mono (by positivity) h1
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh,hy1,hz1]
  · right; right; have hh := lg_mono (by positivity) h1
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh,hy1,hz1]

set_option maxHeartbeats 1800000 in
lemma vRRule (hW : 0 < W) (hx : 0 < x) (hV : 0 < V) (hH : 0 < H) (hJ : 0 < J) (hn : 0 < n) (hR : 0 < R) (hP : 0 < P) (hZ : 0 < Z) 
    (hy : W*x=P*H) (hz : Z*P=H) 
    (h : min Z R*P^2*V^2 ≤ 2^9*(J^2+V*n)^2) :
    vR (point a b W x m V G q H F J K n f R) := by
  have hy1 := congrArg lg hy
  rw [lg_mul hW hx,lg_mul hP hH] at hy1
  have hz1 := congrArg lg hz
  simp (disch := positivity) only [lg_mul] at hz1

  have h0 : min Z R*P^2*V^2 ≤ 2^11*J^4 ∨
      min Z R*P^2*V^2 ≤ 2^11*(V*n)^2 := by
    by_contra! he
    obtain ⟨z0,z1⟩ := he
    have hu : 2*J^2*(V*n) ≤ J^4+(V*n)^2 := by zify;linarith only [sq_nonneg ((J:ℤ)^2-V*n)]
    linarith only [h,z0,z1,hu]
  rcases h0 with h1|h1
  · have hsplit : min Z R=Z ∨ min Z R=R := min_choice _ _
    rcases hsplit with h2|h2
    · rw [h2] at h1
      left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
    · rw [h2] at h1
      right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
  · have hsplit : min Z R=Z ∨ min Z R=R := min_choice _ _
    rcases hsplit with h2|h2
    · rw [h2] at h1
      right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
    · rw [h2] at h1
      right; right; right; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]

set_option maxHeartbeats 1800000 in
lemma newKsRule (hW : 0 < W) (hx : 0 < x) (hV : 0 < V) (hH : 0 < H) (hJ : 0 < J) (hK : 0 < K) (hn : 0 < n) (hR : 0 < R) (hP : 0 < P) 
    (hy : W*x=P*H) 
    (h : min P R*V^2 ≤ 16*((K+J)^2+n*V^2+P*V)) :
    newKs (point a b W x m V G q H F J K n f R) := by
  have hy1 := congrArg lg hy
  rw [lg_mul hW hx,lg_mul hP hH] at hy1
  have h0 : min P R*V^2 ≤ 2^8*K^2 ∨
      min P R*V^2 ≤ 2^8*J^2 ∨
      min P R*V^2 ≤ 2^8*n*V^2 ∨
      min P R*V^2 ≤ 2^8*P*V := by
    by_contra! he
    obtain ⟨z0,z1,z2,z3⟩ := he
    have hu : 2*K*J ≤ K^2+J^2 := by zify;linarith only [sq_nonneg ((K:ℤ)-J)]
    linarith only [h,z0,z1,z2,z3,hu,Nat.zero_le (min P R*V^2)]
  rcases h0 with h1|h1|h1|h1
  · have hsplit : min P R=P ∨ min P R=R := min_choice _ _
    rcases hsplit with h2|h2
    · rw [h2] at h1
      left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1]
    · rw [h2] at h1
      right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1]
  · have hsplit : min P R=P ∨ min P R=R := min_choice _ _
    rcases hsplit with h2|h2
    · rw [h2] at h1
      right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1]
    · rw [h2] at h1
      right; right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1]
  · have hsplit : min P R=P ∨ min P R=R := min_choice _ _
    rcases hsplit with h2|h2
    · rw [h2] at h1
      right; right; right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1]
    · rw [h2] at h1
      right; right; right; right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1]
  · have hsplit : min P R=P ∨ min P R=R := min_choice _ _
    rcases hsplit with h2|h2
    · rw [h2] at h1
      right; right; right; right; right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1]
    · rw [h2] at h1
      right; right; right; right; right; right; right; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1]

set_option maxHeartbeats 4000000 in
lemma vR4Rule (hW : 0 < W) (hx : 0 < x) (hV : 0 < V) (hH : 0 < H) (hJ : 0 < J) (hK : 0 < K) (hn : 0 < n) (hR : 0 < R) (hP : 0 < P) (hZ : 0 < Z) 
    (hy : W*x=P*H) (hz : Z*P=H) 
    (h : min P (min Z R)*P*V*H ≤ 2^7*((J^2+V*n)*(J^2+V*n+P*V^2)+(K+J)*n*P*H)) :
    vR4 (point a b W x m V G q H F J K n f R) := by
  have hy1 := congrArg lg hy
  rw [lg_mul hW hx,lg_mul hP hH] at hy1
  have hz1 := congrArg lg hz
  simp (disch := positivity) only [lg_mul] at hz1

  have h0 : min P (min Z R)*P*V*H ≤ 2^10*(J^2)*(P*V^2) ∨
      min P (min Z R)*P*V*H ≤ 2^10*(J^2)*(J^2) ∨
      min P (min Z R)*P*V*H ≤ 2^10*(J^2)*(V*n) ∨
      min P (min Z R)*P*V*H ≤ 2^10*(V*n)*(P*V^2) ∨
      min P (min Z R)*P*V*H ≤ 2^10*(V*n)*(J^2) ∨
      min P (min Z R)*P*V*H ≤ 2^10*(V*n)*(V*n) ∨
      min P (min Z R)*P*V*H ≤ 2^10*K*n*P*H ∨
      min P (min Z R)*P*V*H ≤ 2^10*J*n*P*H := by
    by_contra! he
    obtain ⟨z0,z1,z2,z3,z4,z5,z6,z7⟩ := he
    linarith only [h,z0,z1,z2,z3,z4,z5,z6,z7]
  rcases h0 with h1|h1|h1|h1|h1|h1|h1|h1
  · have hsplit : min P (min Z R)=P ∨ min P (min Z R)=Z ∨ min P (min Z R)=R := by
      rcases min_choice P (min Z R) with g|g
      · exact Or.inl g
      right;rw [g];exact min_choice _ _
    rcases hsplit with h2|h2|h2
    · rw [h2] at h1
      left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
    · rw [h2] at h1
      right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
    · rw [h2] at h1
      right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
  · have hsplit : min P (min Z R)=P ∨ min P (min Z R)=Z ∨ min P (min Z R)=R := by
      rcases min_choice P (min Z R) with g|g
      · exact Or.inl g
      right;rw [g];exact min_choice _ _
    rcases hsplit with h2|h2|h2
    · rw [h2] at h1
      right; right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
    · rw [h2] at h1
      right; right; right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
    · rw [h2] at h1
      right; right; right; right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
  · have hsplit : min P (min Z R)=P ∨ min P (min Z R)=Z ∨ min P (min Z R)=R := by
      rcases min_choice P (min Z R) with g|g
      · exact Or.inl g
      right;rw [g];exact min_choice _ _
    rcases hsplit with h2|h2|h2
    · rw [h2] at h1
      right; right; right; right; right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
    · rw [h2] at h1
      right; right; right; right; right; right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
    · rw [h2] at h1
      right; right; right; right; right; right; right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
  · have hsplit : min P (min Z R)=P ∨ min P (min Z R)=Z ∨ min P (min Z R)=R := by
      rcases min_choice P (min Z R) with g|g
      · exact Or.inl g
      right;rw [g];exact min_choice _ _
    rcases hsplit with h2|h2|h2
    · rw [h2] at h1
      right; right; right; right; right; right; right; right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
    · rw [h2] at h1
      right; right; right; right; right; right; right; right; right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
    · rw [h2] at h1
      right; right; right; right; right; right; right; right; right; right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
  · have hsplit : min P (min Z R)=P ∨ min P (min Z R)=Z ∨ min P (min Z R)=R := by
      rcases min_choice P (min Z R) with g|g
      · exact Or.inl g
      right;rw [g];exact min_choice _ _
    rcases hsplit with h2|h2|h2
    · rw [h2] at h1
      right; right; right; right; right; right; right; right; right; right; right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
    · rw [h2] at h1
      right; right; right; right; right; right; right; right; right; right; right; right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
    · rw [h2] at h1
      right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
  · have hsplit : min P (min Z R)=P ∨ min P (min Z R)=Z ∨ min P (min Z R)=R := by
      rcases min_choice P (min Z R) with g|g
      · exact Or.inl g
      right;rw [g];exact min_choice _ _
    rcases hsplit with h2|h2|h2
    · rw [h2] at h1
      right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
    · rw [h2] at h1
      right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
    · rw [h2] at h1
      right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
  · have hsplit : min P (min Z R)=P ∨ min P (min Z R)=Z ∨ min P (min Z R)=R := by
      rcases min_choice P (min Z R) with g|g
      · exact Or.inl g
      right;rw [g];exact min_choice _ _
    rcases hsplit with h2|h2|h2
    · rw [h2] at h1
      right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
    · rw [h2] at h1
      right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
    · rw [h2] at h1
      right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
  · have hsplit : min P (min Z R)=P ∨ min P (min Z R)=Z ∨ min P (min Z R)=R := by
      rcases min_choice P (min Z R) with g|g
      · exact Or.inl g
      right;rw [g];exact min_choice _ _
    rcases hsplit with h2|h2|h2
    · rw [h2] at h1
      right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
    · rw [h2] at h1
      right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
    · rw [h2] at h1
      right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]

set_option maxHeartbeats 1800000 in
lemma discUV2Rule (hb : 0 < b) (hW : 0 < W) (hx : 0 < x) (hm : 0 < m) (hV : 0 < V) (hH : 0 < H) (hP : 0 < P) (hZ : 0 < Z) 
    (hy : W*x=P*H) (hz : Z*H^2=P) 
    (h : min H Z*b^4 ≤ 2^31*Z^2*(m^7*V^4*b^2+m^14*V^8)) :
    discUV2 (point a b W x m V G q H F J K n f R) := by
  have hy1 := congrArg lg hy
  rw [lg_mul hW hx,lg_mul hP hH] at hy1
  have hz1 := congrArg lg hz
  simp (disch := positivity) only [lg_mul,lg_pow] at hz1
  norm_num at hz1
  have h0 : min H Z*b^4 ≤ 2^32*Z^2*m^7*V^4*b^2 ∨
      min H Z*b^4 ≤ 2^32*Z^2*m^14*V^8 := by
    by_contra! he
    obtain ⟨z0,z1⟩ := he
    linarith only [h,z0,z1]
  rcases h0 with h1|h1
  · have hsplit : min H Z=Z ∨ min H Z=H := (min_choice _ _).symm
    rcases hsplit with h2|h2
    · rw [h2] at h1
      left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
    · rw [h2] at h1
      right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
  · have hsplit : min H Z=Z ∨ min H Z=H := (min_choice _ _).symm
    rcases hsplit with h2|h2
    · rw [h2] at h1
      right; right; left; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]
    · rw [h2] at h1
      right; right; right; have hh := lg_mono (by positivity) h1
      simp (disch := positivity) only [lg_mul,lg_pow] at hh
      norm_num [Ok,point] at hh ⊢
      linarith only [hh,hy1,hz1]

set_option maxHeartbeats 1800000 in
lemma g2b5Rule (hW : 0 < W) (hx : 0 < x) (hm : 0 < m) (hV : 0 < V) (hH : 0 < H) (hJ : 0 < J) (hn : 0 < n) (hP : 0 < P) (hZ : 0 < Z) 
    (hy : W*x=P*H) (hz : Z*H^2=P) 
    (h : H^1 ≤ Z → V^2*H^3 ≤ 2^24*(J^5*H^3+m*V*(n*V^3+J^4*H^2))) :
    g2b5 (point a b W x m V G q H F J K n f R) := by
  have hy1 := congrArg lg hy
  rw [lg_mul hW hx,lg_mul hP hH] at hy1
  have hz1 := congrArg lg hz
  simp (disch := positivity) only [lg_mul,lg_pow] at hz1
  norm_num at hz1
  rcases le_total Z (H^1) with h0|h0
  · left
    have hh := lg_mono hZ h0
    rw [lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh,hy1,hz1]
  replace h := h h0
  have h0 : V^2*H^3 ≤ 2^26*J^5*H^3 ∨
      V^2*H^3 ≤ 2^26*m*V*n*V^3 ∨
      V^2*H^3 ≤ 2^26*m*V*J^4*H^2 := by
    by_contra! he
    obtain ⟨z0,z1,z2⟩ := he
    linarith only [h,z0,z1,z2,Nat.zero_le (V^2*H^3)]
  rcases h0 with h1|h1|h1
  · right; left; have hh := lg_mono (by positivity) h1
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh,hy1,hz1]
  · right; right; left; have hh := lg_mono (by positivity) h1
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh,hy1,hz1]
  · right; right; right; have hh := lg_mono (by positivity) h1
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh,hy1,hz1]

set_option maxHeartbeats 1800000 in
lemma g2b6Rule (hW : 0 < W) (hx : 0 < x) (hm : 0 < m) (hV : 0 < V) (hH : 0 < H) (hJ : 0 < J) (hn : 0 < n) (hP : 0 < P) (hZ : 0 < Z) 
    (hy : W*x=P*H) (hz : Z*H^2=P) 
    (h : H^2 ≤ Z → V^2*H^4 ≤ 2^24*(J^6*H^4+m*V*(n*V^4+J^5*H^3))) :
    g2b6 (point a b W x m V G q H F J K n f R) := by
  have hy1 := congrArg lg hy
  rw [lg_mul hW hx,lg_mul hP hH] at hy1
  have hz1 := congrArg lg hz
  simp (disch := positivity) only [lg_mul,lg_pow] at hz1
  norm_num at hz1
  rcases le_total Z (H^2) with h0|h0
  · left
    have hh := lg_mono hZ h0
    rw [lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh,hy1,hz1]
  replace h := h h0
  have h0 : V^2*H^4 ≤ 2^26*J^6*H^4 ∨
      V^2*H^4 ≤ 2^26*m*V*n*V^4 ∨
      V^2*H^4 ≤ 2^26*m*V*J^5*H^3 := by
    by_contra! he
    obtain ⟨z0,z1,z2⟩ := he
    linarith only [h,z0,z1,z2,Nat.zero_le (V^2*H^4)]
  rcases h0 with h1|h1|h1
  · right; left; have hh := lg_mono (by positivity) h1
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh,hy1,hz1]
  · right; right; left; have hh := lg_mono (by positivity) h1
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh,hy1,hz1]
  · right; right; right; have hh := lg_mono (by positivity) h1
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh,hy1,hz1]


end Grid
end ELong

namespace ELong
namespace Grid

variable {a b m V w H x u z L : ℝ} {y : Point}

structure AC (y : Point) (a b m V w H x u z L : ℝ) : Prop where
  pa : 0 < a
  pb : 0 < b
  pm : 0 < m
  pV : 0 < V
  pw : 0 < w
  pH : 0 < H
  px : 0 < x
  pu : 0 < u
  pz : 0 < z
  pL : 0 < L
  ha : Real.log a = y.a
  hb : Real.log b = y.b
  hm : Real.log m = y.m
  hV : Real.log V = y.V
  hw : Real.log w = y.W-y.x
  hH : Real.log H = y.H
  hx : Real.log x = y.x
  hu : Real.log u = y.b-2*y.a
  hz : Real.log z = y.m+y.a-y.b
  hL : Real.log L = y.W-y.x+2*y.a-y.b
  h2 : Real.log 2 = y.c

structure ACosts (y : Point) : Prop where
  hgap : gap_x y
  hi : I y
  hlo : y.b ≤ 2*y.a → Lcost y ∧ Dlo y ∧ DbLo y ∧ sq y
  hhi : 2*y.a ≤ y.b → Dhi y ∧ DbHi y ∧ Dn y ∧ Deltan y ∧ Del y

set_option maxHeartbeats 1500000 in
lemma AC.gap_xRule (c : AC y a b m V w H x u z L)
    (o : AOut a b m V w H x u z L) : gap_x y := by
  obtain ⟨pa,pb,pm,pV,pw,pH,px,pu,pz,pL,ha,hb,hm,hV,hw,hH,hx,hu,hz,hL,h2⟩ := c
  rcases o.gap with h|h
  · left; have hs := Real.log_le_log (by positivity) h
    simp (disch := positivity) only [Real.log_mul,Real.log_pow,ha,hw,h2] at hs
    norm_num [Ok] at hs ⊢
    linarith only [hs]
  · right; have hs := Real.log_le_log (by positivity) h
    simp (disch := positivity) only [Real.log_mul,Real.log_pow,hw,hu,h2] at hs
    norm_num [Ok] at hs ⊢
    linarith only [hs]

set_option maxHeartbeats 1500000 in
lemma AC.IRule (c : AC y a b m V w H x u z L)
    (o : AOut a b m V w H x u z L) : I y := by
  obtain ⟨pa,pb,pm,pV,pw,pH,px,pu,pz,pL,ha,hb,hm,hV,hw,hH,hx,hu,hz,hL,h2⟩ := c
  rcases o.quot with h|h
  · left; have hs := Real.log_le_log (by positivity) h
    simp (disch := positivity) only [hw,hH] at hs
    norm_num [Ok] at hs ⊢
    linarith only [hs]
  · rcases max_choice (a*max 1 u) (m/u) with h1|h1
    · rw [h1] at h
      rcases max_choice 1 u with h1|h1
      · rw [h1] at h
        rcases min_choice (H/w) (w*x) with h1|h1
        · rw [h1] at h
          right; left; have hs := Real.log_le_log (by positivity) h
          simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,Real.log_one,ha,hw,hH,h2] at hs
          norm_num [Ok] at hs ⊢
          linarith only [hs]
        · rw [h1] at h
          right; right; left; have hs := Real.log_le_log (by positivity) h
          simp (disch := positivity) only [Real.log_mul,Real.log_pow,Real.log_one,ha,hw,hx,h2] at hs
          norm_num [Ok] at hs ⊢
          linarith only [hs]
      · rw [h1] at h
        rcases min_choice (H/w) (w*x) with h1|h1
        · rw [h1] at h
          right; right; right; left; have hs := Real.log_le_log (by positivity) h
          simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,ha,hw,hH,hu,h2] at hs
          norm_num [Ok] at hs ⊢
          linarith only [hs]
        · rw [h1] at h
          right; right; right; right; left; have hs := Real.log_le_log (by positivity) h
          simp (disch := positivity) only [Real.log_mul,Real.log_pow,ha,hw,hx,hu,h2] at hs
          norm_num [Ok] at hs ⊢
          linarith only [hs]
    · rw [h1] at h
      rcases min_choice (H/w) (w*x) with h1|h1
      · rw [h1] at h
        right; right; right; right; right; left; have hs := Real.log_le_log (by positivity) h
        simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,hm,hw,hH,hu,h2] at hs
        norm_num [Ok] at hs ⊢
        linarith only [hs]
      · rw [h1] at h
        right; right; right; right; right; right; have hs := Real.log_le_log (by positivity) h
        simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,hm,hw,hx,hu,h2] at hs
        norm_num [Ok] at hs ⊢
        linarith only [hs]

set_option maxHeartbeats 1500000 in
lemma AC.LcostRule (c : AC y a b m V w H x u z L)
    (o : AOut a b m V w H x u z L) (hlo : u ≤ 1) : Lcost y := by
  obtain ⟨pa,pb,pm,pV,pw,pH,px,pu,pz,pL,ha,hb,hm,hV,hw,hH,hx,hu,hz,hL,h2⟩ := c
  have h := o.kl hlo
  rcases max_choice 1 (w/H) with h1|h1
  · rw [h1] at h
    rcases max_choice u z with h1|h1
    · rw [h1] at h
      left; have hs := Real.log_le_log (by positivity) h
      simp (disch := positivity) only [Real.log_mul,Real.log_pow,Real.log_one,hw,hu,h2] at hs
      norm_num [Ok] at hs ⊢
      linarith only [hs]
    · rw [h1] at h
      right; left; have hs := Real.log_le_log (by positivity) h
      simp (disch := positivity) only [Real.log_mul,Real.log_pow,Real.log_one,hw,hz,h2] at hs
      norm_num [Ok] at hs ⊢
      linarith only [hs]
  · rw [h1] at h
    rcases max_choice u z with h1|h1
    · rw [h1] at h
      right; right; left; have hs := Real.log_le_log (by positivity) h
      simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,Real.log_one,hw,hH,hu,h2] at hs
      norm_num [Ok] at hs ⊢
      linarith only [hs]
    · rw [h1] at h
      right; right; right; have hs := Real.log_le_log (by positivity) h
      simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,Real.log_one,hw,hH,hz,h2] at hs
      norm_num [Ok] at hs ⊢
      linarith only [hs]

set_option maxHeartbeats 1500000 in
lemma AC.DloRule (c : AC y a b m V w H x u z L)
    (o : AOut a b m V w H x u z L) (hlo : u ≤ 1) : Dlo y := by
  obtain ⟨pa,pb,pm,pV,pw,pH,px,pu,pz,pL,ha,hb,hm,hV,hw,hH,hx,hu,hz,hL,h2⟩ := c
  have h := o.dlo hlo
  rcases max_choice 1 (w/H) with h1|h1
  · rw [h1] at h
    left; have hs := Real.log_le_log (by positivity) h
    simp (disch := positivity) only [Real.log_mul,Real.log_pow,Real.log_one,hw,hz,hL,h2] at hs
    norm_num [Ok] at hs ⊢
    linarith only [hs]
  · rw [h1] at h
    right; have hs := Real.log_le_log (by positivity) h
    simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,Real.log_one,hw,hH,hz,hL,h2] at hs
    norm_num [Ok] at hs ⊢
    linarith only [hs]

set_option maxHeartbeats 1500000 in
lemma AC.DbLoRule (c : AC y a b m V w H x u z L)
    (o : AOut a b m V w H x u z L) (hlo : u ≤ 1) : DbLo y := by
  obtain ⟨pa,pb,pm,pV,pw,pH,px,pu,pz,pL,ha,hb,hm,hV,hw,hH,hx,hu,hz,hL,h2⟩ := c
  rcases o.blo hlo with h|h|h|h
  · left; have hs := Real.log_le_log (by positivity) h
    simp (disch := positivity) only [hw,hH] at hs
    norm_num [Ok] at hs ⊢
    linarith only [hs]
  · right; left; have hs := Real.log_le_log (by positivity) h
    simp (disch := positivity) only [Real.log_mul,Real.log_pow,hw,hz,hL,h2] at hs
    norm_num [Ok] at hs ⊢
    linarith only [hs]
  · right; right; left; have hs := Real.log_le_log (by positivity) h
    simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,hb,hm,hL,h2] at hs
    norm_num [Ok] at hs ⊢
    linarith only [hs]
  · right; right; right; have hs := Real.log_le_log (by positivity) h
    simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,Real.log_one,hV,hL,h2] at hs
    norm_num [Ok] at hs ⊢
    linarith only [hs]

set_option maxHeartbeats 1500000 in
lemma AC.sqRule (c : AC y a b m V w H x u z L)
    (o : AOut a b m V w H x u z L) (hlo : u ≤ 1) : sq y := by
  obtain ⟨pa,pb,pm,pV,pw,pH,px,pu,pz,pL,ha,hb,hm,hV,hw,hH,hx,hu,hz,hL,h2⟩ := c
  rcases o.sq hlo with h|h|h|h
  · left; have hs := Real.log_le_log (by positivity) h
    simp (disch := positivity) only [Real.log_pow,hw,hH] at hs
    norm_num [Ok] at hs ⊢
    linarith only [hs]
  · right; left; have hs := Real.log_le_log (by positivity) h
    simp (disch := positivity) only [Real.log_one,hz] at hs
    norm_num [Ok] at hs ⊢
    linarith only [hs]
  · rcases max_choice u z with h1|h1
    · rw [h1] at h
      right; right; left; have hs := Real.log_le_log (by positivity) h
      simp (disch := positivity) only [Real.log_mul,Real.log_pow,hw,hu,h2] at hs
      norm_num [Ok] at hs ⊢
      linarith only [hs]
    · rw [h1] at h
      right; right; right; left; have hs := Real.log_le_log (by positivity) h
      simp (disch := positivity) only [Real.log_mul,Real.log_pow,hw,hz,h2] at hs
      norm_num [Ok] at hs ⊢
      linarith only [hs]
  · right; right; right; right; have hs := Real.log_le_log (by positivity) h
    simp (disch := positivity) only [Real.log_mul,Real.log_pow,hm,hw,hz,hL,h2] at hs
    norm_num [Ok] at hs ⊢
    linarith only [hs]

set_option maxHeartbeats 1500000 in
lemma AC.DhiRule (c : AC y a b m V w H x u z L)
    (o : AOut a b m V w H x u z L) (hhi : 1 ≤ u) : Dhi y := by
  obtain ⟨pa,pb,pm,pV,pw,pH,px,pu,pz,pL,ha,hb,hm,hV,hw,hH,hx,hu,hz,hL,h2⟩ := c
  have h := o.dhi hhi
  rcases max_choice 1 (w/H) with h1|h1
  · rw [h1] at h
    rcases max_choice z (u/a) with h1|h1
    · rw [h1] at h
      left; have hs := Real.log_le_log (by positivity) h
      simp (disch := positivity) only [Real.log_mul,Real.log_pow,Real.log_one,hw,hz,h2] at hs
      norm_num [Ok] at hs ⊢
      linarith only [hs]
    · rw [h1] at h
      right; left; have hs := Real.log_le_log (by positivity) h
      simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,Real.log_one,ha,hw,hu,h2] at hs
      norm_num [Ok] at hs ⊢
      linarith only [hs]
  · rw [h1] at h
    rcases max_choice z (u/a) with h1|h1
    · rw [h1] at h
      right; right; left; have hs := Real.log_le_log (by positivity) h
      simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,Real.log_one,hw,hH,hz,h2] at hs
      norm_num [Ok] at hs ⊢
      linarith only [hs]
    · rw [h1] at h
      right; right; right; have hs := Real.log_le_log (by positivity) h
      simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,Real.log_one,ha,hw,hH,hu,h2] at hs
      norm_num [Ok] at hs ⊢
      linarith only [hs]

set_option maxHeartbeats 1500000 in
lemma AC.DbHiRule (c : AC y a b m V w H x u z L)
    (o : AOut a b m V w H x u z L) (hhi : 1 ≤ u) : DbHi y := by
  obtain ⟨pa,pb,pm,pV,pw,pH,px,pu,pz,pL,ha,hb,hm,hV,hw,hH,hx,hu,hz,hL,h2⟩ := c
  rcases o.bhi hhi with h|h|h|h|h
  · left; have hs := Real.log_le_log (by positivity) h
    simp (disch := positivity) only [Real.log_mul,Real.log_pow,ha,hu,h2] at hs
    norm_num [Ok] at hs ⊢
    linarith only [hs]
  · right; left; have hs := Real.log_le_log (by positivity) h
    simp (disch := positivity) only [hw,hH] at hs
    norm_num [Ok] at hs ⊢
    linarith only [hs]
  · rcases max_choice z (u/a) with h1|h1
    · rw [h1] at h
      right; right; left; have hs := Real.log_le_log (by positivity) h
      simp (disch := positivity) only [Real.log_mul,Real.log_pow,hw,hz,hL,h2] at hs
      norm_num [Ok] at hs ⊢
      linarith only [hs]
    · rw [h1] at h
      right; right; right; left; have hs := Real.log_le_log (by positivity) h
      simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,ha,hw,hu,hL,h2] at hs
      norm_num [Ok] at hs ⊢
      linarith only [hs]
  · right; right; right; right; left; have hs := Real.log_le_log (by positivity) h
    simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,hb,hm,hL,h2] at hs
    norm_num [Ok] at hs ⊢
    linarith only [hs]
  · right; right; right; right; right; have hs := Real.log_le_log (by positivity) h
    simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,Real.log_one,hV,hL,h2] at hs
    norm_num [Ok] at hs ⊢
    linarith only [hs]

set_option maxHeartbeats 1500000 in
lemma AC.DnRule (c : AC y a b m V w H x u z L)
    (o : AOut a b m V w H x u z L) (hhi : 1 ≤ u) : Dn y := by
  obtain ⟨pa,pb,pm,pV,pw,pH,px,pu,pz,pL,ha,hb,hm,hV,hw,hH,hx,hu,hz,hL,h2⟩ := c
  rcases o.dn hhi with h|h|h|h|h|h
  · left; have hs := Real.log_le_log (by positivity) h
    simp (disch := positivity) only [Real.log_mul,Real.log_pow,ha,hu,h2] at hs
    norm_num [Ok] at hs ⊢
    linarith only [hs]
  · right; left; have hs := Real.log_le_log (by positivity) h
    simp (disch := positivity) only [hw,hH] at hs
    norm_num [Ok] at hs ⊢
    linarith only [hs]
  · right; right; left; have hs := Real.log_le_log (by positivity) h
    simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,Real.log_one,ha,hu,hL,h2] at hs
    norm_num [Ok] at hs ⊢
    linarith only [hs]
  · right; right; right; left; have hs := Real.log_le_log (by positivity) h
    simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,Real.log_one,hb,hm,hL,h2] at hs
    norm_num [Ok] at hs ⊢
    linarith only [hs]
  · right; right; right; right; left; have hs := Real.log_le_log (by positivity) h
    simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,Real.log_one,hV,hL,h2] at hs
    norm_num [Ok] at hs ⊢
    linarith only [hs]
  · right; right; right; right; right; have hs := Real.log_le_log (by positivity) h
    simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,Real.log_one,ha,hm,hu,hL,h2] at hs
    norm_num [Ok] at hs ⊢
    linarith only [hs]

set_option maxHeartbeats 1500000 in
lemma AC.DeltanRule (c : AC y a b m V w H x u z L)
    (o : AOut a b m V w H x u z L) (hhi : 1 ≤ u) : Deltan y := by
  obtain ⟨pa,pb,pm,pV,pw,pH,px,pu,pz,pL,ha,hb,hm,hV,hw,hH,hx,hu,hz,hL,h2⟩ := c
  rcases o.dnrm hhi with h|h|h|h
  · left; have hs := Real.log_le_log (by positivity) h
    simp (disch := positivity) only [hw,hH] at hs
    norm_num [Ok] at hs ⊢
    linarith only [hs]
  · right; left; have hs := Real.log_le_log (by positivity) h
    simp (disch := positivity) only [Real.log_mul,Real.log_pow,ha,hu,h2] at hs
    norm_num [Ok] at hs ⊢
    linarith only [hs]
  · right; right; left; have hs := Real.log_le_log (by positivity) h
    simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,ha,hw,hH,hx,h2] at hs
    norm_num [Ok] at hs ⊢
    linarith only [hs]
  · rcases max_choice (u/a) (m/b) with h1|h1
    · rw [h1] at h
      right; right; right; left; have hs := Real.log_le_log (by positivity) h
      simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,ha,hm,hw,hH,hu,hL,h2] at hs
      norm_num [Ok] at hs ⊢
      linarith only [hs]
    · rw [h1] at h
      right; right; right; right; have hs := Real.log_le_log (by positivity) h
      simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,hb,hm,hw,hH,hL,h2] at hs
      norm_num [Ok] at hs ⊢
      linarith only [hs]

set_option maxHeartbeats 1500000 in
lemma AC.DelRule (c : AC y a b m V w H x u z L)
    (o : AOut a b m V w H x u z L) (hhi : 1 ≤ u) : Del y := by
  obtain ⟨pa,pb,pm,pV,pw,pH,px,pu,pz,pL,ha,hb,hm,hV,hw,hH,hx,hu,hz,hL,h2⟩ := c
  rcases o.dl hhi with h|h
  · left; have hs := Real.log_le_log (by positivity) h
    simp (disch := positivity) only [Real.log_mul,Real.log_pow,ha,hu,h2] at hs
    norm_num [Ok] at hs ⊢
    linarith only [hs]
  · rcases max_choice (u/a) (m/b) with h1|h1
    · rw [h1] at h
      rcases min_choice w H with h1|h1
      · rw [h1] at h
        right; left; have hs := Real.log_le_log (by positivity) h
        simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,ha,hw,hH,hu,hL,h2] at hs
        norm_num [Ok] at hs ⊢
        linarith only [hs]
      · rw [h1] at h
        right; right; left; have hs := Real.log_le_log (by positivity) h
        simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,ha,hH,hu,hL,h2] at hs
        norm_num [Ok] at hs ⊢
        linarith only [hs]
    · rw [h1] at h
      rcases min_choice w H with h1|h1
      · rw [h1] at h
        right; right; right; left; have hs := Real.log_le_log (by positivity) h
        simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,hb,hm,hw,hH,hL,h2] at hs
        norm_num [Ok] at hs ⊢
        linarith only [hs]
      · rw [h1] at h
        right; right; right; right; have hs := Real.log_le_log (by positivity) h
        simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,hb,hm,hH,hL,h2] at hs
        norm_num [Ok] at hs ⊢
        linarith only [hs]

lemma AC.costs (c : AC y a b m V w H x u z L)
    (o : AOut a b m V w H x u z L) : ACosts y := by
  refine ⟨c.gap_xRule o,c.IRule o,?_,?_⟩
  · intro h
    have h' : u ≤ 1 := (Real.log_le_log_iff c.pu zero_lt_one).mp
      (by rw [c.hu,Real.log_one];linarith only [h])
    exact ⟨c.LcostRule o h',c.DloRule o h',c.DbLoRule o h',c.sqRule o h'⟩
  intro h
  have h' : 1 ≤ u := (Real.log_le_log_iff zero_lt_one c.pu).mp
    (by rw [c.hu,Real.log_one];linarith only [h])
  exact ⟨c.DhiRule o h',c.DbHiRule o h',c.DnRule o h',c.DeltanRule o h',c.DelRule o h'⟩

set_option maxHeartbeats 1200000 in
lemma a_costs {a b W x m V G q H F J K n f R l U w : ℕ} {Y : ℝ}
    (s : RIn a b m V w l H U K x Y)
    (i : Steps a b m V w l H U x Y) (hw : W=w*x) :
    ACosts (point a b W x m V G q H F J K n f R) := by
  obtain ⟨r,u,z,L,t,d,e,v,T,o⟩ := s.arc
  have ha := s.ha
  have hb := s.hb
  have hV := s.hv
  have hm := s.hm
  have hw' := s.hw
  have hH := s.hH
  have hx := i.hx
  have pa : 0 < (a:ℝ) := by linarith only [ha]
  have pb : 0 < (b:ℝ) := by linarith only [hb,pa]
  have pV : 0 < (V:ℝ) := by linarith only [hV]
  have pm : 0 < (m:ℝ) := by linarith only [hm]
  have pw : 0 < (w:ℝ) := by linarith only [hw']
  have pH : 0 < (H:ℝ) := by linarith only [hH]
  have hlog : lg w=lg W-lg x := by
    rw [hw, lg_mul (by exact_mod_cast pw) (by exact_mod_cast hx)]
    ring
  have pu := o.hu
  have pz := o.hz
  have pL := o.hL
  have h2 : Real.log u = lg b-2*lg a := by
    have eq := congrArg Real.log o.h2
    rw [Real.log_mul pu.ne' (sq_pos_of_pos pa).ne',Real.log_pow] at eq
    norm_num at eq
    unfold lg
    linarith only [eq]
  have h3 : Real.log z = lg m+lg a-lg b := by
    have eq := congrArg Real.log o.h3
    rw [Real.log_mul pz.ne' pb.ne',Real.log_mul pm.ne' pa.ne'] at eq
    unfold lg
    linarith only [eq]
  have h4 : Real.log L = lg W-lg x+2*lg a-lg b := by
    have eq := congrArg Real.log o.h4
    rw [Real.log_mul pu.ne' pL.ne'] at eq
    unfold lg at h2 hlog ⊢
    linarith only [eq,h2,hlog]
  have hc : AC (point a b W x m V G q H F J K n f R) a b m V w H x u z L :=
    ⟨pa,pb,pm,pV,pw,pH,hx,pu,pz,pL,rfl,rfl,rfl,rfl,hlog,rfl,rfl,h2,h3,h4,
      by simp [point,lg]⟩
  exact hc.costs (arc_out s i o)

end Grid
end ELong

namespace ELong
namespace Grid

def Supports (y : Point) : Prop :=
  lin7 y ∨
  (Ok y ⟨0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,-59⟩ ∧
    (Ok y ⟨7,0,0,-5,0,0,10,0,0,0,0,0,0,0,0,74⟩ ∨
     (Ok y ⟨60,0,-285,0,0,0,4560,285,0,323,0,0,0,0,0,30936⟩ ∧
      lin9 y ∧ pv3 y)))

def Shell (y : Point) : Prop :=
  (Ok y ⟨0,0,-1,-1,0,0,0,0,2,0,0,0,0,0,0,0⟩ ∧ vR y ∧ vR4 y ∧ newKs y) ∨
  (Ok y ⟨0,0,1,1,0,0,0,0,-2,0,0,0,0,0,0,0⟩ ∧
   Ok y ⟨0,0,-1,-1,0,0,0,0,3,0,0,0,0,0,0,0⟩ ∧
   Ok y ⟨0,0,-1,-1,0,-1,0,0,2,0,1,0,1,0,0,1⟩ ∧
   disc y ∧ discB3 y ∧ discOdd y ∧ sPos y) ∨
  (Ok y ⟨0,0,1,1,0,0,0,0,-3,0,0,0,0,0,0,0⟩ ∧
   discUV2 y ∧ discSuper4 y ∧ discB2 y ∧ g2b5 y ∧ g2b6 y)

lemma join {y : Point} (c : Core y) (a : ACosts y)
    (g : gap3 y) (h : tight y) (r : Supports y) (s : Shell y) :
    Cell0 y ∨ Cell1 y ∨ Cell2 y ∨ Cell3 y ∨ Cell4 y ∨ Cell5 y ∨ Cell6 y ∨ Cell7 y ∨
    Cell8 y ∨ Cell9 y ∨ Cell10 y ∨ Cell11 y ∨ Cell12 y ∨ Cell13 y ∨ Cell14 y := by
  have hi : 2*y.a ≤ y.b → Ok y ⟨-2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ :=
    fun hs => by norm_num [Ok];linarith only [hs]
  have lo : y.b ≤ 2*y.a → Ok y ⟨2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ :=
    fun hs => by norm_num [Ok];linarith only [hs]
  rcases s with ⟨h0,v,v4,k⟩|⟨h0,h1,h2,d,d3,d0,s0⟩|⟨h0,d,d4,d2,g5,g6⟩
  · rcases r with l|⟨q,t|⟨t,l,_⟩⟩
    · exact .inl ⟨c,h0,a.hgap,l,a.hi,v4,v,h,k⟩
    · right;right;right;right;right;left
      exact ⟨c,h0,q,t,a.hgap,a.hi,v4,v,h,k⟩
    right;right;right;right;right;right;right;right;right;right;left
    exact ⟨c,h0,q,t,a.hgap,l,a.hi,v,h,k,g⟩
  · rcases le_total (2*y.a) y.b with hb|hb
    · obtain ⟨_,db,dn,_,_⟩ := a.hhi hb
      rcases r with l|⟨q,t|⟨t,l,_⟩⟩
      · right;left
        exact ⟨c,h0,h2,hi hb,a.hgap,l,d,d3,d0⟩
      · right;right;right;right;right;right;left
        exact ⟨c,h0,h2,hi hb,q,t,db,d,d3,d0⟩
      right;right;right;right;right;right;right;right;right;right;right;left
      exact ⟨c,h0,h1,h2,hi hb,q,t,dn,db,a.hgap,l,d,d3,d0⟩
    obtain ⟨lc,_,db,_⟩ := a.hlo hb
    rcases r with l|⟨q,t|⟨t,l,_⟩⟩
    · right;right;left
      exact ⟨c,h2,lo hb,lc,l,d,d0,s0⟩
    · right;right;right;right;right;right;right;left
      exact ⟨c,h2,lo hb,q,t,lc,d,d0,s0⟩
    right;right;right;right;right;right;right;right;right;right;right;right;left
    exact ⟨c,h2,lo hb,q,t,db,lc,l,d,d0,s0⟩
  rcases le_total (2*y.a) y.b with hb|hb
  · obtain ⟨dh,db,dn,dv,dw⟩ := a.hhi hb
    rcases r with l|⟨q,t|⟨t,l,p⟩⟩
    · right;right;right;left
      exact ⟨c,h0,hi hb,d,d4,l⟩
    · right;right;right;right;right;right;right;right;left
      exact ⟨c,h0,hi hb,q,t,dh,d4⟩
    right;right;right;right;right;right;right;right;right;right;right;right;right;left
    exact ⟨c,h0,hi hb,q,t,dn,dh,db,dw,dv,d,d2,a.hgap,d4,l,p⟩
  obtain ⟨lc,dl,_,sq⟩ := a.hlo hb
  rcases r with l|⟨q,t|⟨t,l,_⟩⟩
  · right;right;right;right;left
    exact ⟨c,h0,lo hb,dl,lc,d,d4,l⟩
  · right;right;right;right;right;right;right;right;right;left
    exact ⟨c,h0,lo hb,q,t,lc,d,d4⟩
  right;right;right;right;right;right;right;right;right;right;right;right;right;right
  exact ⟨c,h0,lo hb,q,t,dl,sq,lc,d,g5,g6,d4,l⟩

end Grid
end ELong

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace Empty

structure Input (a b q α β i L : ℕ) : Prop where
  pa : a.Prime
  pb : b.Prime
  pq : q.Prime
  oa : Odd a
  ob : Odd b
  hq : 7 ≤ q
  hqa : q < a
  ha : 11 ≤ a
  hab : a < b
  hA : q^α ∣ row a
  hB : q^β ∣ row b
  hi : a*q^α*q^β ≤ q^i
  hl : 4 ≤ L
  hl3 : ¬ 3 ∣ L
  hlq : ¬ q ∣ L
  ol : Odd L
  hlb : b*L < q^i
  hla : 16*a^2*L ≤ q^i
  hlb' : ¬ b ∣ row a → 3*b*L ≤ 2*q^i
  h4 : 4 ∣ q^i+L
  hLq : q-2 ≤ L
  h3 : 3 ∣ q^i+L
  h2 : Even (q^i+L)
  hs : a^2 ∣ row b*(q^i+L)
  ht : b^2 ∣ row a*(q^i+L)
  hrec : b ∣ row a → ¬ a ∣ row b
  hbad : ¬ (q^α)^7*(q^β)^7 ≤ 2^58*a^2*b^2*(q^i)^2*L^5

lemma cost {X R I L : ℕ} (hq : 7 ≤ q) (hi : 0 < I) (hc : c*L < I)
    (hI : I ≤ 2*q*s*X*R)
    (hcost : X^7*R^7 ≤ 2^58*a^2*b^2*I^2*L^5) : Bound a b c q s := by
  have hq' : 2^58 ≤ q^21 :=
    (show 2^58 ≤ 7^21 by decide).trans (Nat.pow_le_pow_left hq _)
  unfold Bound
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ L^5 from Nat.zero_le _)
  rw [← mul_pow]
  refine lt_of_lt_of_le (Nat.pow_lt_pow_left hc (by decide : 5 ≠ 0)) ?_
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hi 2)
  calc
    _ = I^7 := by ring
    _ ≤ (2*q*s*X*R)^7 := Nat.pow_le_pow_left hI _
    _ = (2*q*s)^7*(X^7*R^7) := by ring
    _ ≤ (2*q*s)^7*(q^21*a^2*b^2*I^2*L^5) := by
      apply Nat.mul_le_mul_left
      exact hcost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq'))))
    _ = _ := by ring

lemma square {p A S T H E V v c q : ℕ} (pp : p.Prime)
    (hpc : p.Coprime c) (hph : p.Coprime H) (hpt : ¬ p ∣ T)
    (he : c+1=H*E) (hs : S=c*v) (hv : V=(q-1)*v)
    (h : p^2 ∣ S*T*A*((c+1)/2)) (ho : Odd c) : p^2 ∣ A*(V*E) := by
  have hd : 2 ∣ c+1 := by obtain ⟨n,hn⟩ := ho;exact ⟨n+1,by omega⟩
  have hu : p^2 ∣ A*(v*E)*(c*T*H) := by
    have hh := dvd_mul_of_dvd_right h 2
    rw [hs] at hh
    rw [show A*(v*E)*(c*T*H) = c*v*T*A*(H*E) by ring,← he]
    rw [mul_left_comm (2:ℕ) (c*v*T*A),Nat.mul_div_cancel' hd] at hh
    exact hh
  have h0 := ((hpc.mul_right (pp.coprime_iff_not_dvd.mpr hpt) |>.mul_right hph).pow_left 2).dvd_of_dvd_mul_right hu
  rw [hv,show A*((q-1)*v*E)=(q-1)*(A*(v*E)) by ring]
  exact dvd_mul_of_dvd_right h0 _

end Empty

set_option maxHeartbeats 2100000 in
theorem Data.empty_witness (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) (hat : ¬ a ∣ sig s) (hbt : ¬ b ∣ sig s) :
    ∃ α β i L : ℕ, q^i=weight q s*q^α*q^β ∧ c*L < q^i ∧
      (∃ H : ℕ, 0 < H ∧ q^(e+1)=H*q^i ∧
        c*H*(q^i+L)+(c+1)=(c+1)*q^(e+1)) ∧
      (α=(row a).factorization q ∧ β=(row b).factorization q ∧
       ∃ γ E : ℕ, 3*γ ≤ i ∧ i+γ=e+1 ∧ c+1=q^γ*E ∧ q^i+L=(1+q^γ*L)*E) ∧
      Empty.Input a b q α β i L := by
  have hq := d.large_q bad
  have hab := d.ab
  obtain ⟨v,hS⟩ := hc
  have hv0 : 0 < v := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hS;exact (sig_pos (pow_pos d.pq.pos e)).ne' hS)
  let V := (q-1)*v
  have hv : 2 ≤ V := le_trans (by omega : 2 ≤ q-1) (Nat.le_mul_of_pos_right _ hv0)
  have hz : q^(e+1) = 1+c*V := by rw [← d.geom,hS];unfold V;ring
  have hc : c ∣ sig (q^e) := ⟨v,hS⟩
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
  have hh' : H ∣ V-1 := hh
  obtain ⟨L,hL⟩ := hh'
  have hL0 : 0 < L := by by_contra! h;rw [show L=0 by omega,mul_zero] at hL;omega
  have hve : Y+L = V*E := by
    apply Nat.eq_of_mul_eq_mul_left hp
    have h1 : H*(V*E) = (c+1)*V := by rw [← mul_assoc,mul_comm H V,mul_assoc,← hE,mul_comm]
    have h2 := hY.symm.trans hz
    rw [h1,mul_add,h2]
    linarith only [show V = 1+H*L by omega]
  let i := 1+(sig s).factorization q+α+β
  have hi : Y=q^i := by unfold Y i X R tailQ;rw [pow_add,pow_add,pow_add,pow_one]
  rw [hi] at hve
  have h3 : 3 ∣ V := dvd_mul_of_dvd_left (d.q_mod_three bad) _
  have hlV : V=1+H*L := by omega
  have ho : Odd L := by
    have hh : Odd (H*L) := by
      rw [← hL]
      have ev : Even V := by
        obtain ⟨u,hu⟩ := d.oq
        exact (show Even (q-1) from ⟨u,by omega⟩).mul_right _
      obtain ⟨r,hr⟩ := ev
      exact ⟨r-1,by omega⟩
    exact hh.of_dvd_nat (dvd_mul_left _ _)
  have hq3 := d.q_mod_three bad
  have h4 : H % 3 = 1 := by
    have hq' : q ≡ 1 [MOD 3] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mpr hq3).symm
    simpa only [H,Nat.ModEq,one_pow,show 1 % 3=1 by decide] using hq'.pow γ
  have hl3 : ¬ 3 ∣ L := by
    intro h
    exact (by decide : ¬ 3 ∣ 1)
      ((Nat.dvd_add_left (dvd_mul_of_dvd_right h H)).mp (hlV ▸ h3))
  have hl4 : 4 ≤ L := by
    by_contra! h
    obtain ⟨u,hu⟩ := ho
    have : L=1 := by omega
    rw [this,mul_one] at hlV
    omega
  have hlq : ¬ q ∣ L := by
    intro h
    have hn : ¬ q ∣ E := d.pq.coprime_iff_not_dvd.mp
      (coprime_div_pow_factorization d.pq (by omega : c+1 ≠ 0)).symm
    have h' : q ∣ V*E := by
      rw [← hve]
      exact dvd_add (dvd_pow_self _ (by unfold i;omega)) h
    have h'' := (d.pq.dvd_mul.mp h').resolve_right hn
    rw [hlV] at h''
    exact d.pq.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_right h _)).mp h'')
  have hcL : c*L < q^i := by
    apply lt_of_mul_lt_mul_left _ hp.le
    rw [← hi,← hY,hz,hlV]
    nlinarith only [Nat.zero_le c]
  have hI : q^i ≤ 2*q*s*X*R := by
    rw [← hi]
    have ht : tailQ q s ≤ 2*s :=
      (Nat.le_of_dvd (sig_pos d.ps) (Nat.ordProj_dvd _ _)).trans d.size_sig.le
    unfold Y
    linarith only [Nat.mul_le_mul_right (q*X*R) ht]
  have hix : a*X*R ≤ q^i := by
    rw [← hi]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      ((d.a_tail_bound bad hc hat hbt).trans (Nat.mul_le_mul_right _ (show 4 ≤ q by omega))))
  have hA : a^2 ∣ sig (q^e)*sig s*row b*((c+1)/2) := by
    have ha : a.Coprime (row a) :=
      d.pa.coprime_iff_not_dvd.mpr (not_dvd_sq_add_self_add_one d.pa)
    apply (ha.pow_left 2).dvd_of_dvd_mul_right
    rw [show sig (q^e)*sig s*row b*((c+1)/2)*row a =
      sig (q^e)*sig s*row a*row b*((c+1)/2) by ring,d.bal]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hla := (Nat.mul_le_mul_right L (d.high_c_square bad).le).trans hcL.le
  have hlb' (hn : ¬ b ∣ row a) : 3*b*L ≤ 2*q^i := by
    have hc0 := d.pc.two_le
    have hb := Nat.le_of_dvd (show 0 < (c+1)/2 by omega)
      ((d.b_return bad hc).resolve_left hn)
    exact (Nat.mul_le_mul_right _ (show 3*b ≤ 2*c by omega)).trans
      (by rw [mul_assoc];exact Nat.mul_le_mul_left _ hcL.le)
  have h4 : 4 ∣ q^i+L := by
    rw [hve]
    have hv2 : 2 ∣ V := by
      have ev : Even (q-1) := by obtain ⟨u,hu⟩ := d.oq;exact ⟨u,by omega⟩
      exact even_iff_two_dvd.mp (ev.mul_right _)
    have he2 : 2 ∣ H*E := by rw [← hE]; obtain ⟨u,hu⟩ := d.oc;omega
    exact mul_dvd_mul hv2 ((Nat.coprime_two_left.mpr (show Odd H from d.oq.pow)).dvd_of_dvd_mul_left he2)
  have hLq : q-2 ≤ L := by
    have hq' : q ≡ 1 [MOD q-1] :=
      ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mpr (dvd_refl _)).symm
    have h0 : V ≡ 1+L [MOD q-1] := by
      rw [hlV]
      simpa only [H,one_pow,one_mul] using ((hq'.pow γ).mul_right L).add_left 1
    have h1 : q-1 ∣ V := dvd_mul_right _ _
    have h2 : q-1 ∣ 1+L := by
      rw [Nat.dvd_iff_mod_eq_zero,← show V % (q-1) = (1+L) % (q-1) from h0]
      exact Nat.dvd_iff_mod_eq_zero.mp h1
    have := Nat.le_of_dvd (by omega : 0 < 1+L) h2
    omega
  have htt : c*H*(q^i+L)+(c+1)=(c+1)*q^(e+1) := by
    rw [hve,hz, hE]
    ring
  have hgi : i+γ=e+1 := by
    apply le_antisymm
    · apply (Nat.pow_le_pow_iff_right d.pq.one_lt).mp
      rw [pow_add q i γ,mul_comm (q^i),← hi,hY]
    apply (Nat.pow_le_pow_iff_right d.pq.one_lt).mp
    rw [pow_add q i γ,mul_comm (q^i),← hi,hY]
  refine ⟨α,β,i,L,hi.symm,hcL,⟨H,hp,by rw [← hi,hY],htt⟩,
    ⟨rfl,rfl,γ,E,by omega,hgi,hE,by rw [hve,hlV]⟩,d.pa,d.pb,d.pq,d.oa,d.ob,hq,d.qa,d.tail_eleven bad,hab,hxa,hrb,hix,
    hl4,hl3,hlq,ho,(Nat.mul_le_mul_right _ d.bc.le).trans_lt hcL,hla,hlb',h4,hLq,?_,?_,?_,?_,
    d.reciprocal bad hc,fun h => bad (Empty.cost hq (pow_pos d.pq.pos i) hcL hI h)⟩
  · rw [hve]
    exact dvd_mul_of_dvd_left h3 _
  · rw [hve]
    have ev : Even (q-1) := by obtain ⟨u,hu⟩ := d.oq;exact ⟨u,by omega⟩
    exact (ev.mul_right v).mul_right E
  · rw [hve]
    exact Empty.square d.pa ((Nat.coprime_primes d.pa d.pc).mpr (hab.trans d.bc).ne)
      (((Nat.coprime_primes d.pa d.pq).mpr d.qa.ne').pow_right γ) hat hE hS
      (q:=q) rfl hA d.oc
  rw [hve]
  exact Empty.square d.pb ((Nat.coprime_primes d.pb d.pc).mpr d.bc.ne)
    (((Nat.coprime_primes d.pb d.pq).mpr (d.qa.trans hab).ne').pow_right γ) hbt hE hS
    (q:=q) rfl d.bsq d.oc

theorem Data.empty_input (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) (hat : ¬ a ∣ sig s) (hbt : ¬ b ∣ sig s) :
    ∃ α β i L : ℕ, Empty.Input a b q α β i L := by
  obtain ⟨α,β,i,L,_,_,_,_,h⟩ := d.empty_witness bad hc hat hbt
  exact ⟨α,β,i,L,h⟩

namespace Empty

variable {α β i L : ℕ}

lemma Input.make (d : Input a b q α β i L) {m n : ℕ}
    (ha : a^m ∣ q^i+L) (hb : b^n ∣ q^i+L) :
    ∃ T : ℕ, Interpolation.Setup a b q α β i T L m n := by
  have hc := ((Nat.coprime_primes d.pa d.pb).mpr d.hab.ne).pow_left m |>.pow_right n
  obtain ⟨T,hT⟩ := hc.mul_dvd_of_dvd_of_dvd ha hb
  have ha3 : ¬3 ∣ a := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) d.pa).mp h
    have := d.ha
    omega
  have hb3 : ¬3 ∣ b := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) d.pb).mp h
    have := d.ha
    have := d.hab
    omega
  refine ⟨T,d.pq,d.pa,d.hqa,d.hab,d.hA,d.hB,hT,d.oa,d.ob,d.ol,?_,?_,ha3,hb3,d.hl3⟩
  · have h2 : Nat.Coprime 2 (a^m*b^n) :=
      ((Nat.coprime_two_left.mpr d.oa).pow_right _).mul_right
        ((Nat.coprime_two_left.mpr d.ob).pow_right _)
    exact even_iff_two_dvd.mpr (h2.dvd_of_dvd_mul_left (hT ▸ even_iff_two_dvd.mp d.h2))
  have p3 : Nat.Prime 3 := by decide
  have h3 : Nat.Coprime 3 (a^m*b^n) :=
    ((p3.coprime_iff_not_dvd.mpr ha3).pow_right _).mul_right
      ((p3.coprime_iff_not_dvd.mpr hb3).pow_right _)
  exact h3.dvd_of_dvd_mul_left (hT ▸ d.h3)

private lemma strip_square {a A Z : ℕ} (pa : a.Prime) (h : a^2 ∣ A*Z) (hn : ¬a^2 ∣ A) :
    a ∣ Z := by
  by_contra h'
  exact hn ((pa.coprime_iff_not_dvd.mpr h').pow_left 2 |>.dvd_of_dvd_mul_right h)

theorem Input.split (d : Input a b q α β i L) :
    (b ∣ row a ∧ ∃ T, Interpolation.Setup a b q α β i T L 2 1) ∨
    (¬ b ∣ row a ∧
      ((¬ a ∣ row b ∧ ∃ T, Interpolation.Setup a b q α β i T L 2 2) ∨
       (a ∣ row b ∧ ¬a^2 ∣ row b ∧ ∃ T, Interpolation.Setup a b q α β i T L 1 2) ∨
       (a^2 ∣ row b ∧ ∃ T, Interpolation.Setup a b q α β i T L 0 2))) := by
  have ha : ¬ a ∣ row b → a^2 ∣ q^i+L := fun h =>
    ((d.pa.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_left d.hs
  by_cases h : b ∣ row a
  · have hn : ¬ b^2 ∣ row a := by
      intro h'
      have hu := Nat.le_of_dvd (show 0 < row a by unfold row;omega) h'
      unfold row at hu
      nlinarith only [hu,d.ha,Nat.pow_le_pow_left (show a+1 ≤ b from d.hab) 2]
    exact .inl ⟨h,d.make (ha (d.hrec h)) (by simpa only [pow_one] using strip_square d.pb d.ht hn)⟩
  have hb := ((d.pb.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_left d.ht
  refine .inr ⟨h,?_⟩
  by_cases h1 : a ∣ row b
  · by_cases h2 : a^2 ∣ row b
    · exact .inr (.inr ⟨h2,d.make (by rw [pow_zero];exact one_dvd _) hb⟩)
    exact .inr (.inl ⟨h1,h2,d.make (by simpa only [pow_one] using strip_square d.pa d.hs h2) hb⟩)
  exact .inl ⟨h1,d.make (ha h1) hb⟩

end Empty

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace Empty

structure Budget (a b q s α β i L G j : ℕ) : Prop where
  h : Input a b q α β i L
  hα : α=(row a).factorization q
  hβ : β=(row b).factorization q
  shape : ∃ γ E : ℕ, 3*γ ≤ i ∧ q^i+L=(1+q^γ*L)*E ∧ (¬ b ∣ row a → b ∣ E)
  hI : q^i = weight q s*q^α*q^β
  hg : 0 < G
  hG : sig s = tailQ q s*G
  hgs : G ∣ s
  hj : 5 ≤ j
  hjq : ¬q ∣ j
  haj : 2*a*j ≤ 5*weight q s
  hbal : G*(weight q s+j) = 2*(q-1)*s
  he : (weight q s+j)*a^2*b^2*(q^α*q^β) = row a*row b*(q^i+L)
  limit : ¬ (q^α)^7*(q^β)^7 ≤ (q^3*G)^7*a^2*b^2*(q^i)^2*L^5

set_option maxHeartbeats 1000000 in
lemma large_cost {X R I G L : ℕ} (hg : 0 < G) (hi : 0 < I) (hc : c*L < I)
    (hI : G*I ≤ 2*q*s*X*R)
    (h : X^7*R^7 ≤ (q^3*G)^7*a^2*b^2*I^2*L^5) : Bound a b c q s := by
  unfold Bound
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (L^5))
  rw [← mul_pow]
  refine lt_of_lt_of_le (Nat.pow_lt_pow_left hc (by decide : 5 ≠ 0)) ?_
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pow_pos hg 7) (pow_pos hi 2))
  calc
    _ = (G*I)^7 := by ring
    _ ≤ (2*q*s*X*R)^7 := Nat.pow_le_pow_left hI _
    _ = (2*q*s)^7*(X^7*R^7) := by ring
    _ ≤ (2*q*s)^7*((q^3*G)^7*a^2*b^2*I^2*L^5) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

end Empty

set_option maxHeartbeats 1400000 in
lemma Data.empty_gap (d : Data a b c q e s) (bad : ¬Bound a b c q s)
    (hc : c ∣ sig (q^e)) (hat : ¬ a ∣ sig s) (hbt : ¬ b ∣ sig s) :
    ∃ j : ℕ, 5 ≤ j ∧ ¬q ∣ j ∧ 2*a*j ≤ 5*weight q s ∧
      weight q s * (row a * row b * (c+1)) * q^(e+1) =
        (weight q s+j)*(a^2*b^2*c)*q^(e+1)+weight q s*(row a*row b*(c+1)) := by
  have hq := d.large_q bad
  have h10 : 10 ≤ a := by
    have hqa := odd_lt_add_two d.oq d.oa d.qa
    have hne : a ≠ 9 := by
      intro h
      exact (by decide : ¬ Nat.Prime 9) (h ▸ d.pa)
    omega
  have hct : ¬ c ∣ sig s := fun ht => bad (d.from_s ht)
  have hx := (d.ab.trans d.bc).trans ((Nat.le_of_dvd
    (sig_pos (pow_pos d.pq.pos e)) hc).trans_lt d.size_S)
  have hbig : 2*q^6*s < c := lt_of_not_ge (fun h => bad (d.small_c h))
  have hc1 : 100*a ≤ c := by
    have h : 2000 ≤ 2*q^5 := le_trans (by decide)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 5))
    linarith only [Nat.mul_le_mul_right (q*s) h,hbig,d.size_a_all]
  obtain ⟨j,_,_,hjq,hj,he⟩ := d.gap_eq_floor hat hbt hct hx
  let W := weight q s
  let P := row a * row b * (c+1)
  let M := a^2*b^2*c
  let Z := q^(e+1)
  have hab := d.ab
  have hM : 0 < M := by unfold M;have := d.pc.pos;have := d.pb.pos;positivity
  have h1 : ∀ x : ℕ, a ≤ x → 10*a*row x ≤ (10*a+11)*x^2 := by
    intro x h
    unfold row
    nlinarith [Nat.mul_le_mul_right (x+1) h]
  have ht := Nat.mul_le_mul (Nat.mul_le_mul (h1 a le_rfl) (h1 b hab.le))
    (show 100*a*(c+1) ≤ (100*a+1)*c by linarith only [hc1])
  have hz : 2*(10*a+11)^2*(100*a+1) ≤ (2*a+5)*10000*a^2 := by nlinarith
  have hp : 2*a*P ≤ (2*a+5)*M := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 10000*a^2 by positivity)
    unfold M P
    linarith only [Nat.mul_le_mul_right (a^2*b^2*c) hz,ht]
  have hu : (W+j)*M ≤ W*P := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < Z from pow_pos d.pq.pos _)
    change W*P*Z = (W+j)*M*Z+W*P at he
    linarith only [he,Nat.zero_le (W*P)]
  have haj : 2*a*j ≤ 5*W := by
    apply Nat.le_of_mul_le_mul_right _ hM
    linarith only [Nat.mul_le_mul_left W hp,Nat.mul_le_mul_left (2*a) hu]
  exact ⟨j,by omega,hjq,haj,he⟩

set_option maxHeartbeats 1600000 in
lemma Data.empty_budget (d : Data a b c q e s) (bad : ¬Bound a b c q s)
    (hc : c ∣ sig (q^e)) (hat : ¬ a ∣ sig s) (hbt : ¬ b ∣ sig s) :
    ∃ α β i L G j : ℕ, Empty.Budget a b q s α β i L G j := by
  obtain ⟨α,β,i,L,hI,hcL,⟨H,hH,hY,htt⟩,⟨hα,hβ,γ,E,hg3,_,hE,hve⟩,h⟩ := d.empty_witness bad hc hat hbt
  obtain ⟨j,hj,hjq,haj,he⟩ := d.empty_gap bad hc hat hbt
  let G := sig s / tailQ q s
  let W := weight q s
  let P := row a * row b * (c+1)
  let M := a^2*b^2*c
  have hp := d.pq.pos
  have ha := d.pa.pos
  have hb := d.pb.pos
  have hcp := d.pc.pos
  have hG : sig s = tailQ q s*G := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hg : 0 < G := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hG;exact (sig_pos d.ps).ne' hG)
  have hw : 0 < W := d.weight_pos
  have hgw : G*W = q*sig s := by unfold W weight;rw [mul_left_comm,mul_comm G,← hG]
  have hd : G*(W+j)=2*(q-1)*s := by
    have hM : 0 < M := by unfold M;positivity
    have hfull := d.full
    change sig (q^e)*sig s*P = 2*q^e*s*M at hfull
    change W*P*q^(e+1) = (W+j)*M*q^(e+1)+W*P at he
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hM (pow_pos hp (e+1)))
    have hu : (G*W)*P*q^(e+1) = q*(q-1)*(sig (q^e)*sig s*P)+(G*W)*P := by
      rw [hgw,← d.geom];ring
    rw [hfull] at hu
    have h2 := congrArg (fun z => G*z) he
    rw [pow_succ q e] at hu h2 ⊢
    linarith only [hu,h2]
  have hgs : G ∣ s := by
    have hdv : G ∣ sig s := ⟨_,hG.trans (mul_comm _ _)⟩
    have tmp : G ∣ q^e*s*a^2*b^2*c := by
      rw [← d.bal]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right hdv _) _) _) _
    have h1 := (d.pa.coprime_iff_not_dvd.mpr (fun h => hat (h.trans hdv))).symm
    have h2 := (d.pb.coprime_iff_not_dvd.mpr (fun h => hbt (h.trans hdv))).symm
    have h3 := (d.pc.coprime_iff_not_dvd.mpr (fun h => bad (d.from_s (h.trans hdv)))).symm
    have h4 : G.Coprime q := coprime_div_pow_factorization d.pq (sig_pos d.ps).ne'
    exact (h4.pow_right e).dvd_of_dvd_mul_left ((h1.pow_right 2).dvd_of_dvd_mul_right
      ((h2.pow_right 2).dvd_of_dvd_mul_right (h3.dvd_of_dvd_mul_right tmp)))
  have hbE (hf : ¬ b ∣ row a) : b ∣ E := by
    have hbC := (d.b_return bad hc).resolve_left hf
    have hb' : b ∣ q^γ*E := by
      rw [← hE]
      exact hbC.trans (Nat.div_dvd_of_dvd (by obtain ⟨t,ht⟩ := d.oc;exact ⟨t+1,by omega⟩))
    exact (((Nat.coprime_primes d.pb d.pq).mpr (d.qa.trans d.ab).ne').pow_right γ).dvd_of_dvd_mul_left hb'
  refine ⟨α,β,i,L,G,j,h,hα,hβ,⟨γ,E,hg3,hve,hbE⟩,hI,hg,hG,hgs,hj,hjq,haj,hd,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos d.weight_pos (Nat.mul_pos hcp hH))
    have ht := congrArg (fun z => weight q s*(row a*row b)*z) htt
    rw [hY,hI] at he
    rw [hY,hI] at ht
    rw [hI]
    linarith only [he,ht]
  intro hb'
  apply bad
  exact Empty.large_cost hg (pow_pos hp i) hcL (by
    rw [hI,← mul_assoc,← mul_assoc,hgw]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by
      linarith only [Nat.mul_le_mul_left q d.size_sig.le]))) hb'

theorem Empty.Budget.thin {α β i L G j : ℕ} (d : Empty.Budget a b q s α β i L G j)
    (hf : ¬ b ∣ row a) {T : ℕ} (ht : q^i+L=b^2*T) (_hl : L < b) (htl : T < L) :
    ∃ D F γ : ℕ, T=D*F ∧ b*D=1+q^γ*L ∧ 3*γ ≤ i := by
  obtain ⟨γ,E,hγ,he,hb⟩ := d.shape
  obtain ⟨F,rfl⟩ := hb hf
  have h1 : b*T=(1+q^γ*L)*F := by
    apply Nat.eq_of_mul_eq_mul_left d.h.pb.pos
    rw [← mul_assoc,← sq,← ht,he];ring
  have hd : b ∣ 1+q^γ*L := by
    by_contra hn
    have h : (1+q^γ*L) ∣ T :=
      (d.h.pb.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left ⟨_,h1⟩
    have hp := pow_pos d.h.pq.pos i
    have hT : 0 < T := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at ht;omega)
    have := Nat.le_of_dvd hT h
    have := Nat.le_mul_of_pos_left L (pow_pos d.h.pq.pos γ)
    omega
  obtain ⟨D,hD⟩ := hd
  exact ⟨D,F,γ,Nat.eq_of_mul_eq_mul_left d.h.pb.pos (by rw [h1,hD,mul_assoc]),hD.symm,hγ⟩

end RedBOneOutsideHighValuationAux
