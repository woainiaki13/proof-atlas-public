import SeparatedGMM.Machine
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.NormNum

/-! Distribution and resource semantics of the separated spherical mixture question. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace SeparatedGMM

abbrev Point (d : ℕ) := Fin d → ℝ

structure Parameters (k d : ℕ) where
  weight : Fin k → ℝ≥0
  center : Fin k → Point d
  scale : Fin k → ℝ≥0
  total : ∑ i, weight i = 1
  positive : ∀ i, 0 < scale i

namespace Parameters
variable {k d : ℕ}

def law (p : Parameters k d) : Measure (Point d) :=
  ∑ i, (p.weight i : ℝ≥0∞) • Measure.pi (fun j => gaussianReal (p.center i j) (p.scale i ^ 2))

instance (p : Parameters k d) : IsProbabilityMeasure p.law := by
  constructor
  simp [law, Measure.finset_sum_apply, Measure.smul_apply, ← ENNReal.coe_finset_sum, p.total]

def words (p : Parameters k d) : List ℝ :=
  (List.ofFn (fun i => [(p.weight i : ℝ)] ++ List.ofFn (p.center i) ++ [(p.scale i : ℝ)])).flatten

@[simp] theorem words_length (p : Parameters k d) : p.words.length = k * (d+2) := by
  simp [words, List.length_flatten, List.map_ofFn, Function.comp_def, List.ofFn_const, List.sum_replicate]

def dist₂ (x y : Point d) : ℝ := Real.sqrt (∑ j, (x j-y j)^2)

def Promised (p : Parameters k d) (s R C : ℕ) : Prop :=
  (∀ i, 1 / (s : ℝ) ≤ p.weight i) ∧
  (∀ i j, (p.scale i : ℝ) ≤ (R : ℝ) * (p.scale j : ℝ)) ∧
  ∀ i j, i ≠ j → (C : ℝ) * max (p.scale i : ℝ) (p.scale j : ℝ) *
      Real.sqrt (Real.log ((s : ℝ) * R)) ≤ dist₂ (p.center i) (p.center j)

def Accurate (p estimated : Parameters k d) (t : ℕ) : Prop :=
  ∃ perm : Equiv.Perm (Fin k), ∀ i,
    |(estimated.weight (perm i) : ℝ) - p.weight i| ≤ (p.weight i : ℝ) / t ∧
    dist₂ (estimated.center (perm i)) (p.center i) ≤ (p.scale i : ℝ) / t ∧
    |(estimated.scale (perm i) : ℝ) - p.scale i| ≤ (p.scale i : ℝ) / ((t : ℝ) * d)
end Parameters

/-- Each observation and each coin has its own coordinate in an independent product law. -/
abbrev History (d n : ℕ) := (Fin n → Point d) × (Fin n → Bool)

def fair : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false

instance : IsProbabilityMeasure fair := by
  constructor
  simp [fair, Measure.add_apply, Measure.smul_apply, ← two_mul, ENNReal.mul_inv_cancel]

def historyLaw {k d : ℕ} (p : Parameters k d) (n : ℕ) : Measure (History d n) :=
  (Measure.pi (fun _ : Fin n => p.law)).prod (Measure.pi (fun _ : Fin n => fair))

instance {k d : ℕ} (p : Parameters k d) (n : ℕ) : IsProbabilityMeasure (historyLaw p n) := by
  unfold historyLaw
  infer_instance

def output (program : Machine.Program) (k d s R t n : ℕ) (h : History d n) : Option (List ℝ) :=
  Machine.run program k d s R t n ⟨h.1,h.2⟩

def good {k d : ℕ} (p : Parameters k d) (program : Machine.Program) (s R t n : ℕ) : Set (History d n) :=
  {h | ∃ estimated : Parameters k d, output program k d s R t n h = some estimated.words ∧
    p.Accurate estimated t}

/-- Target proposition. The same finite code and constants precede all public and private inputs.
The run returns `none` on a guard fault, an exhausted budget or failure to halt. -/
def UniformRecovery : Prop :=
  ∃ (program : Machine.Program) (C B a : ℕ), 1 ≤ C ∧ 1 ≤ B ∧ 1 ≤ a ∧
  ∀ (k d s R t : ℕ), 3 ≤ k → 1 ≤ d → k ≤ s → 1 ≤ R → 3 ≤ t →
  ∀ p : Parameters k d, p.Promised s R C →
  let n := B * (d+k+s+R+t)^a
  (∀ h : History d n, ∃ est : Parameters k d, output program k d s R t n h = some est.words) ∧
  MeasurableSet (good p program s R t n) ∧
  (2 / 3 : ℝ≥0∞) ≤ historyLaw p n (good p program s R t n)

end SeparatedGMM
