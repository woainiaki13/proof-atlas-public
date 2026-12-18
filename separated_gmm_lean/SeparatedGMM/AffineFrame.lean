import SeparatedGMM.AffineReindex
import SeparatedGMM.AffineData

/-! The bounded reference fit. Its input consists of the unmarked sample and
a rectangular tape of standard normals. All the fitted quantities and the
accuracy event are Borel functions of these physical inputs. -/
noncomputable section
open Matrix MeasureTheory InnerProductSpace Set
open scoped Matrix ENNReal
namespace SeparatedGMM.AffineFit

abbrev Draws (d N : ℕ) := Fin N → Point d
abbrev Seed (d p : ℕ) := Fin d → Point p

def tolerance (s : ℕ) : ℝ := 1/(1000000*(s:ℝ))

def rawRows {d p N : ℕ} (s R : ℕ) (X : Draws d N) (G : Seed d p) : Fin p → Point d :=
  fittedRows ((covariance X)^(steps d R (tolerance s))* Matrix.of G)

def fallback {p d : ℕ} (h : p ≤ d) : Matrix (Fin p) (Fin d) ℝ :=
  fun i j => if j=i.castLE h then 1 else 0

theorem fallbackOrthogonal {p d : ℕ} (h : p ≤ d) : fallback h*(fallback h)ᵀ=1 := by
  ext i j
  simp [Matrix.mul_apply,Matrix.one_apply,fallback,eq_comm]

def checkedRows {p d : ℕ} (h : p ≤ d) (U : Matrix (Fin p) (Fin d) ℝ) : Matrix (Fin p) (Fin d) ℝ :=
  if U*Uᵀ=1 then U else fallback h

theorem checkedOrthogonal {p d : ℕ} (h : p ≤ d) (U : Matrix (Fin p) (Fin d) ℝ) :
    checkedRows h U * (checkedRows h U)ᵀ=1 := by
  by_cases hg : U*Uᵀ=1 <;> simp [checkedRows,hg,fallbackOrthogonal]

def fit {p d N : ℕ} (h : p ≤ d) (s R : ℕ) (X : Draws d N) (G : Seed d p) : Fin p → Point d :=
  checkedRows h (rawRows s R X G)

def error {d p : ℕ} (U : Matrix (Fin p) (Fin d) ℝ) (o μ : Point d) : ℝ :=
  ‖liftVec ((μ-o)-Uᵀ *ᵥ (U *ᵥ (μ-o)))‖

def failure {d p k N : ℕ} (h : p ≤ d) (s R : ℕ) (θ : Parameters k d) (lo : ℝ) :
    Set (Draws d N × Seed d p) := {t | ∃ i, lo/100 < error (fit h s R t.1 t.2) (origin t.1) (θ.center i)}

private theorem mGS {Ω : Type*} [MeasurableSpace Ω] {d p : ℕ} (f : Ω → Fin p → E (Fin d))
   (mf : ∀ i, Measurable (fun ω => f ω i)) (i : Fin p) :
    Measurable (fun ω => gramSchmidt ℝ (f ω) i) := by
  apply WellFoundedLT.induction i
  intro t ih
  have formula (ω : Ω) : gramSchmidt ℝ (f ω) t = f ω t -
      ∑ j ∈ Finset.Iio t, (inner ℝ (gramSchmidt ℝ (f ω) j) (f ω t)/‖gramSchmidt ℝ (f ω) j‖^2) •
        gramSchmidt ℝ (f ω) j := eq_sub_of_add_eq (gramSchmidt_def'' ℝ (f ω) t).symm
  simp only [formula]
  apply (mf t).sub
  apply Finset.measurable_sum
  intro j hj
  have prev := ih j (Finset.mem_Iio.mp hj)
  exact ((Continuous.measurable2 continuous_inner prev (mf t)).div (prev.norm.pow_const 2)).smul prev

theorem measurableFit {n d N : ℕ} (h : n ≤ d) (s R : ℕ) :
    Measurable (fun t : Draws d N × Seed d n => fit h s R t.1 t.2) := by
  classical
  let q := steps d R (tolerance s)
  let A (t : (Draws d N × Seed d n)) := (covariance t.1)^q*Matrix.of t.2
  have cov (a b : Fin d) : Measurable (fun t : (Draws d N × Seed d n) => covariance t.1 a b) := by
    simp only [covariance,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,Matrix.vecMulVec_apply,origin,
      Pi.sub_apply,Pi.smul_apply,Finset.sum_apply]; fun_prop
  have pw (u : ℕ) (a b : Fin d) : Measurable (fun t : (Draws d N × Seed d n) => ((covariance t.1)^u) a b) := by
    induction u generalizing a b with
    | zero => simp
    | succ u ih =>
      simp only [pow_succ, Matrix.mul_apply]
      exact Finset.measurable_sum _ (fun i _ => (ih _ _).mul (cov _ _))
  have cols (i : Fin n) : Measurable (fun t => sketchColumns (A t) i) := by
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    apply measurable_pi_lambda; intro j
    change Measurable (fun t : (Draws d N × Seed d n) => ∑ a, ((covariance t.1)^q) j a * t.2 a i)
    exact Finset.measurable_sum _ (fun a _ => (pw q _ _).mul (by fun_prop))
  have mr (i : Fin n) : Measurable (fun t : (Draws d N × Seed d n) => rawRows s R t.1 t.2 i) := by
    have m := mGS (fun t => sketchColumns (A t)) cols i
    exact (PiLp.continuous_ofLp 2 _).measurable.comp (m.norm.inv.smul m)
  have guard : MeasurableSet {t : (Draws d N × Seed d n) | (Matrix.of (rawRows s R t.1 t.2)) * (Matrix.of (rawRows s R t.1 t.2))ᵀ=1} := by
    change MeasurableSet {t : Draws d N × Seed d n | (fun i j => ∑ a,
      rawRows s R t.1 t.2 i a * rawRows s R t.1 t.2 j a) = (fun i j => (1:Matrix (Fin n) (Fin n) ℝ) i j)}
    apply measurableSet_eq_fun _ measurable_const
    apply measurable_pi_lambda; intro i
    apply measurable_pi_lambda; intro j
    exact Finset.measurable_sum _ fun a _ =>
      ((measurable_pi_apply a).comp (mr i)).mul ((measurable_pi_apply a).comp (mr j))
  apply measurable_pi_lambda; intro i
  convert Measurable.ite guard (mr i) (measurable_const (a:=fallback h i)) using 1
  funext t
  change (if (Matrix.of (rawRows s R t.1 t.2)) * (Matrix.of (rawRows s R t.1 t.2))ᵀ=1 then
    Matrix.of (rawRows s R t.1 t.2) else fallback h) i = _
  split_ifs <;> rfl
  exact Classical.decPred _

theorem failureMeasurable {d p k N : ℕ} (h : p ≤ d) (s R : ℕ) (θ : Parameters k d) (lo : ℝ) :
    MeasurableSet (failure (N:=N) h s R θ lo) := by
  have mU := measurableFit (N:=N) h s R
  have m (i : Fin p) (j : Fin d) := (measurable_pi_apply j).comp ((measurable_pi_apply i).comp mU)
  have mo (j : Fin d) : Measurable (fun t : (Draws d N × Seed d p) => origin t.1 j) := by
    simp only [origin,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]; fun_prop
  change MeasurableSet {t : (Draws d N × Seed d p) | ∃ i, lo/100 < error (fit h s R t.1 t.2) (origin t.1) (θ.center i)}
  rw [show {t : (Draws d N × Seed d p) | ∃ i, lo/100 < error (fit h s R t.1 t.2) (origin t.1) (θ.center i)} =
    ⋃ i, {t : (Draws d N × Seed d p) | lo/100 < error (fit h s R t.1 t.2) (origin t.1) (θ.center i)} by ext; simp]
  apply MeasurableSet.iUnion; intro i
  apply measurableSet_lt measurable_const
  apply Measurable.norm
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply measurable_pi_lambda; intro j
  simp only [Matrix.mulVec,dotProduct,Pi.sub_apply,Matrix.transpose_apply]
  exact (measurable_const.sub (mo j)).sub (Finset.measurable_sum _ fun a _ => (m a j).mul
    (Finset.measurable_sum _ fun g _ => (m a g).mul (measurable_const.sub (mo g))))

end SeparatedGMM.AffineFit
