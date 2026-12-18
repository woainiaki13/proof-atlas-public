import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open Finset
namespace U4OrbitObstruction

def separate (x y : ℝ) : ℝ :=
  let m := max 0 (max x y)
  m + max 0 (1-m+x) + max 0 (1-m+y)

theorem nonconvex :
    separate 1 0 + separate 0 1 < 2 * separate (1/2) (1/2) := by
  norm_num [separate, max_def]

/-- A mixed orbit. The options are empty, retain the prime, retain the composite.
    The arbitrary input price cancels, including when the composite is retained. -/
theorem mixed (p q u v d a e : ℝ)
    (hempty : 1-u ≤ d+e) (hkeep : 0 ≤ e) (hmixed : 1-u+v ≤ a+e) :
    1-(p+u)+max 0 (max (p+u-1) (q+v)) ≤ max d (max p (q+a)) - p + e := by
  have hd := le_max_left d (max p (q+a))
  have hp := (le_max_left p (q+a)).trans (le_max_right d _)
  have hq := (le_max_right p (q+a)).trans (le_max_right d _)
  rw [← le_sub_iff_add_le' ]
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

theorem prime_pair (p q u v : ℝ) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    2-(p+u+q+v)+max 0 (max (p+u-1) (q+v-1)) ≤ max 0 (max p q) - p - q := by
  have hn := le_max_left (0:ℝ) (max p q)
  have hp := (le_max_left p q).trans (le_max_right 0 _)
  have hq := (le_max_right p q).trans (le_max_right 0 _)
  rw [← le_sub_iff_add_le']
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

theorem tag (d a b : ℝ) (h : 0 ≤ b) (k : b ≤ 1) :
    d - max 0 (d-a) ≤ b*d+(1-b)*a := by
  rcases le_total d a with ha | ha
  · have hm := mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr ha)
    linarith only [hm,le_max_left (0:ℝ) (d-a)]
  · have hm := mul_nonneg h (sub_nonneg.mpr ha)
    linarith only [hm,le_max_right (0:ℝ) (d-a)]

/-- A single fractional witness tests all orientations at once.
    'outside' is the fee from rows outside the chosen conductor family. -/
theorem obstruction {ι : Type*} (I : Finset ι) (d a b : ι → ℝ)
    (U W E₁ E₂ E₃ outside V : ℝ)
    (h : ∀ i ∈ I, 0 ≤ b i) (k : ∀ i ∈ I, b i ≤ 1)
    (mass : U-W-E₁ ≤ ∑ i ∈ I, d i)
    (loss : (∑ i ∈ I, max 0 (d i-a i)) ≤ E₂)
    (test : (∑ i ∈ I, (b i*d i+(1-b i)*a i)) ≤ V+E₃+outside) :
    U-W-(E₁+E₂+E₃) ≤ V+outside := by
  have hl := sum_le_sum (s:=I) (fun i hi => tag (d i) (a i) (b i) (h i hi) (k i hi))
  rw [sum_sub_distrib] at hl
  linarith only [hl, mass, loss, test]

#print axioms nonconvex
#print axioms mixed
#print axioms prime_pair
#print axioms tag
#print axioms obstruction
end U4OrbitObstruction
