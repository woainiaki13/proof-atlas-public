import SeparatedGMM.Statement
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A dimension-free Gaussian error estimate for comparing two fixed pilot centers (§8). -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace SeparatedGMM.Pilot

variable {d : ℕ}

def sphere (m : Point d) (v : NNReal) := Measure.pi (fun i => gaussianReal (m i) v)
instance (m : Point d) (v : NNReal) : IsProbabilityMeasure (sphere m v) := by unfold sphere; infer_instance

def linearNoise (m w x : Point d) := ∑ i, w i * (x i - m i)

def lengthSq (w : Point d) := ∑ i, w i ^ 2

private theorem centeredGaussianMGF (m a : ℝ) (v : NNReal) :
    ∫ x, Real.exp (a*(x-m)) ∂gaussianReal m v = Real.exp ((v:ℝ)*a^2/2) := by
  have eq (x : ℝ) : Real.exp (a*(x-m)) = Real.exp (-(a*m))*Real.exp (a*x) := by
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [eq]
  rw [integral_const_mul]
  have mg := congrFun (mgf_fun_id_gaussianReal (μ := m) (v := v)) a
  rw [show (∫ x, Real.exp (a*x) ∂gaussianReal m v) = _ from mg, ← Real.exp_add]
  congr 1; ring

theorem directionMGF (m w : Point d) (v : NNReal) (a : ℝ) :
    mgf (linearNoise m w) (sphere m v) a = Real.exp ((v:ℝ)*lengthSq w*a^2/2) := by
  unfold mgf linearNoise sphere
  have factor (x : Point d) : Real.exp (a * ∑ i, w i * (x i - m i)) =
      ∏ i, Real.exp ((a*w i)*(x i-m i)) := by
    rw [Finset.mul_sum, Real.exp_sum]; simp_rw [mul_assoc]
  simp_rw [factor]
  rw [integral_fintype_prod_eq_prod (fun i x => Real.exp ((a*w i)*(x-m i)))]
  simp_rw [centeredGaussianMGF]
  rw [← Real.exp_sum]
  congr 1
  simp only [lengthSq, mul_pow, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _; ring

theorem directionTail (m w : Point d) (v : NNReal) (u : ℝ) (hu : 0 ≤ u)
    (hv : 0 < (v:ℝ)*lengthSq w) :
    (sphere m v).real {x | u ≤ linearNoise m w x} ≤
      Real.exp (-(u^2)/(2*((v:ℝ)*lengthSq w))) := by
  let a := u/((v:ℝ)*lengthSq w)
  have pos : 0 < mgf (linearNoise m w) (sphere m v) a := by rw [directionMGF]; positivity
  refine (measure_ge_le_exp_mul_mgf u (div_nonneg hu hv.le) (mgf_pos_iff.1 pos)).trans_eq ?_
  rw [directionMGF, ← Real.exp_add]; congr 1
  dsimp [a]
  field_simp; ring

def midway (m c c' : Point d) := ((∑ i, (m i - c' i)^2) - ∑ i, (m i - c i)^2)/2

theorem wrongComparison (m c c' x : Point d) :
    (∑ i, (x i - c' i)^2) ≤ (∑ i, (x i - c i)^2) ↔
      midway m c c' ≤ linearNoise m (fun i => c' i - c i) x := by
  have id : (∑ i, (x i - c' i)^2) - (∑ i, (x i - c i)^2) =
      2 * midway m c c' - 2 * linearNoise m (fun i => c' i - c i) x := by
    unfold midway linearNoise
    rw [show 2 * (((∑ i, (m i - c' i)^2) - ∑ i, (m i - c i)^2)/2) =
        (∑ i, (m i - c' i)^2) - ∑ i, (m i-c i)^2 by ring]
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _; ring
  constructor <;> intro h <;> linarith

theorem misclassification (m c c' : Point d) (v : NNReal) (u : ℝ) (hu : 0 ≤ u)
    (hgap : u ≤ midway m c c') (hv : 0 < (v:ℝ)*lengthSq (fun i => c' i-c i)) :
    (sphere m v).real {x | (∑ i, (x i-c' i)^2) ≤ (∑ i, (x i-c i)^2)} ≤
      Real.exp (-(u^2)/(2*((v:ℝ)*lengthSq (fun i => c' i-c i)))) := by
  refine (measureReal_mono ?_).trans (directionTail m _ v u hu hv)
  intro x hx
  exact hgap.trans ((wrongComparison m c c' x).1 hx)

/-- The midpoint gap when both rough centers are within one sixteenth of the
true separation. Variables are Euclidean points with their actual distances. -/
theorem roughGap {E : Type*} [PseudoMetricSpace E] (m m' c c' : E)
    (h : dist m c ≤ dist m m' / 16) (h' : dist m' c' ≤ dist m m' / 16) :
    7/16 * dist m m' * dist c c' ≤ (dist m c'^2 - dist m c^2)/2 := by
  have tri := dist_triangle m c' m'
  rw [dist_comm c' m'] at tri
  have line := dist_triangle c m c'
  rw [dist_comm c m] at line
  have sep := dist_nonneg (x := m) (y := m')
  have dif : 7/8 * dist m m' ≤ dist m c' - dist m c := by linarith
  have prod := mul_le_mul dif line (dist_nonneg (x := c) (y := c')) (by linarith)
  nlinarith

private theorem sqdist (a b : EuclideanSpace ℝ (Fin d)) :
    dist a b ^ 2 = ∑ i, (a i-b i)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs]

/-- One erroneous comparison on a fresh sample from component `m`. The bound depends on
true separation and component variance. Dimension and the size of the centers do not enter. -/
theorem roughCenterTail (m m' c c' : EuclideanSpace ℝ (Fin d))
    (v : NNReal) (hv : 0 < (v:ℝ)) (hsep : 0 < dist m m')
    (h : dist m c ≤ dist m m' / 16) (h' : dist m' c' ≤ dist m m' / 16) :
    (sphere (fun i => m i) v).real
        {x | (∑ i, (x i-c' i)^2) ≤ (∑ i, (x i-c i)^2)} ≤
      Real.exp (-(49 * dist m m'^2)/(512*(v:ℝ))) := by
  have dc : 0 < dist c c' := by
    have t1 := dist_triangle m c m'
    have t2 := dist_triangle c c' m'
    rw [dist_comm c' m'] at t2
    linarith
  have hn : lengthSq (fun i => c' i - c i) = dist c c'^2 := by
    rw [dist_comm c c', sqdist]; rfl
  have hm : 7/16 * dist m m' * dist c c' ≤
      midway (fun i => m i) (fun i => c i) (fun i => c' i) := by
    simpa only [midway, sqdist] using roughGap m m' c c' h h'
  have bound := misclassification (fun i => m i) (fun i => c i) (fun i => c' i) v _
    (by positivity) hm (by rw [hn]; positivity)
  rw [hn] at bound
  refine bound.trans_eq ?_
  congr 1
  field_simp; ring

end SeparatedGMM.Pilot
