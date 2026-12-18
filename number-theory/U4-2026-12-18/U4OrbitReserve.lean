import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Finset
namespace U4OrbitReserve

/-- The loss when a zero coordinate receives its nonnegativity multiplier. -/
theorem dropLower (y s l : ℝ) (hs : 0 ≤ s) (hl : 0 ≤ l) (zero : l * y = 0) :
    max 0 (y - s - l) = max 0 (y - s) := by
  rcases mul_eq_zero.mp zero with rfl | rfl
  · rw [sub_zero]
  · rw [max_eq_left (show (0:ℝ) - s - l ≤ 0 by linarith),
        max_eq_left (show (0:ℝ) - s ≤ 0 by linarith)]

/-- Cost saved by the orbit capacity, compared to taking both positive parts. -/
def saved (e a b : ℝ) : ℝ :=
  e + max 0 a + max 0 b - max 0 (e + max a b)

private theorem upper (e a b u v : ℝ)
    (hu : 0 ≤ u) (ha : a ≤ u) (za : u = 0 ∨ u - 1 ≤ a) (hb : v = 0 ∨ v - 1 ≤ b)
    (he : e = 0 ∨ u + v = 1) : saved e a b ≤ u := by
  have p := le_max_left (0:ℝ) (e + max a b)
  have q := le_max_right (0:ℝ) (e + max a b)
  have r := le_max_right a b
  have t := le_max_left a b
  unfold saved
  rcases le_total 0 b with h | h
  · rw [max_eq_right h]
    linarith only [q, r, max_le hu ha]
  rw [max_eq_left h]
  rcases le_total 0 a with k | k
  · rw [max_eq_right k]
    linarith only [q, t, hu]
  rw [max_eq_left k]
  rcases he with ez | es
  · linarith only [p, ez, hu]
  rcases hb with vz | vb
  · rcases za with uz | ua
    · linarith only [uz, vz, es]
    · linarith only [q, t, ua, vz, es, hu]
  · linarith only [q, r, es, vb]

/-- Both end points obey the same bound. -/
theorem pair (e y w s t l r : ℝ)
    (he : 0 ≤ e) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hly : l*y = 0) (hrw : r*w = 0) (hc : e*(1-y-w) = 0) :
    let A := e + max 0 (y-s) + max 0 (w-t) -
      max 0 (e + max (y-s-l) (w-t-r))
    0 ≤ A ∧ A ≤ min y w := by
  have cy : y = 0 ∨ y - 1 ≤ y-s-l := by
    rcases mul_eq_zero.mp hly with eq | eq
    · right; linarith
    exact Or.inl eq
  have cw : w = 0 ∨ w - 1 ≤ w-t-r := by
    rcases mul_eq_zero.mp hrw with eq | eq
    · right; linarith
    exact Or.inl eq
  have oc : e = 0 ∨ y+w=1 := by
    rcases mul_eq_zero.mp hc with eq | eq
    · exact Or.inl eq
    right; linarith
  dsimp only
  rw [← dropLower y s l hs hl hly, ← dropLower w t r ht hr hrw]
  set a := y - s - l
  set b := w - t - r
  have U : a ≤ y := by unfold a; linarith
  have V : b ≤ w := by unfold b; linarith
  constructor
  · have h₁ := le_max_left (0:ℝ) a
    have h₂ := le_max_left (0:ℝ) b
    apply sub_nonneg.mpr
    apply max_le
    · linarith
    · have h : max a b ≤ max 0 a + max 0 b := max_le
        (by linarith only [h₂, le_max_right (0:ℝ) a])
        (by linarith only [h₁, le_max_right (0:ℝ) b])
      linarith only [h]
  · change saved e a b ≤ min y w
    apply le_min
    · exact upper e a b y w hy U cy cw oc
    · have eq : saved e a b = saved e b a := by
        unfold saved
        rw [max_comm a b]
        ring
      rw [eq]
      exact upper e b a w y hw V cw cy (by rwa [add_comm w y])

/-- The scalar part of the two-threshold certificate.
    This theorem requires the stationarity and positive-part sum identities. -/
theorem net (B b L p k V D hP eta u v t excess rebate cost : ℝ)
    (hPsum : hP = B*L + (p-V) + t*(p-k) + eta)
    (hv : V = 2*k-D)
    (hcost : (1+t-u-v)*cost =
      b*L + eta + (u*p-k+excess) - rebate - hP + (1+t-u)*p) :
    (1+t-u-v)*cost = (1+t)*k-D+excess-rebate-(B-b)*L := by
  linarith only [hPsum,hv,hcost]

theorem quarter (d : ℝ) :
    d^2 - max 0 (d-1/4) = min (d^2) ((d-1/2)^2) := by
  rcases le_total d (1/4) with h | h
  · rw [max_eq_left (by linarith : d-1/4 ≤ 0),
        min_eq_left (by nlinarith : d^2 ≤ (d-1/2)^2), sub_zero]
  · rw [max_eq_right (by linarith : 0 ≤ d-1/4),
        min_eq_right (by nlinarith : (d-1/2)^2 ≤ d^2)]
    ring

#check @pair
#check @net
#print axioms dropLower
#print axioms pair
#print axioms net
#print axioms quarter
end U4OrbitReserve
