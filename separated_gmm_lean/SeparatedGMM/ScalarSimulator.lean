import SeparatedGMM.SmoothingTransfer
import SeparatedGMM.Empirical
import SeparatedGMM.Statement

/-! Normalized fair Rademacher sum and actual capped mixture-coordinate jitter of §7. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace SeparatedGMM.ScalarSimulator

def sign (b : Bool) : ℝ := if b then 1 else -1

def signs (n : ℕ) (b : Fin n → Bool) : ℝ :=
  Real.sqrt n * Empirical.batchMean sign b

theorem signs_eq (n : ℕ) (hn : 0 < n) (b : Fin n → Bool) :
    signs n b = (∑ i, sign (b i))/Real.sqrt n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  unfold signs Empirical.batchMean
  rw [smul_eq_mul]; field_simp [hp.ne', (Real.sqrt_pos.mpr hp).ne']
  nlinarith only [congrArg (fun x : ℝ => x*(∑ i, sign (b i))) (Real.sq_sqrt hp.le)]

private theorem msigns (n : ℕ) : Measurable (signs n) := by
  unfold signs Empirical.batchMean
  have mf : Measurable sign := Measurable.of_discrete
  fun_prop

def signsLaw (n : ℕ) := (Empirical.batchLaw fair n).map (signs n)

instance (n : ℕ) : IsProbabilityMeasure (signsLaw n) := Measure.isProbabilityMeasure_map (msigns n).aemeasurable

theorem signsMoments (n : ℕ) (hn : 0 < n) :
    Integrable (fun x : ℝ => x^2) (signsLaw n) ∧ (∫ x, x^2 ∂signsLaw n) ≤ 1 := by
  have fp : MemLp sign 2 fair := MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
    (ae_of_all _ (fun b => by cases b <;> norm_num [sign]))
  have f0 : ∫ x, sign x ∂fair = 0 := by
    have int (b : Bool) : Integrable sign ((2:ℝ≥0∞)⁻¹ • Measure.dirac b) :=
      (integrable_dirac (by finiteness)).smul_measure (by finiteness)
    rw [fair,integral_add_measure (int true) (int false)]
    simp [integral_smul_measure,sign]
  have f2 (b : Bool) : (sign b)^2=1 := by cases b <;> norm_num [sign]
  have ms := Empirical.scalar_batchMean_mse fp hn
  simp_rw [f0,sub_zero,f2] at ms
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at ms
  have fp' := (Empirical.batchMean_memLp (n:=n) fp).integrable_sq
  have eq (b : Fin n → Bool) : (signs n b)^2 = n*(Empirical.batchMean sign b)^2 := by
    simp [signs,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  constructor
  · apply (integrable_map_measure (by fun_prop) (msigns n).aemeasurable).2
    change Integrable (fun b => (signs n b)^2) _
    simp_rw [eq]; exact fp'.const_mul _
  · rw [signsLaw,integral_map (msigns n).aemeasurable (by fun_prop)]
    simp_rw [eq,integral_const_mul]
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hp] at ms
    linarith only [ms]

/-- The ideal rescaled draw is obtained by conditioning a raw draw on the
acceptance set, followed by the same arithmetic rescaling as the capped procedure. -/
def ideal (μ : Measure ℝ) (A : Set ℝ) (scale : ℝ → ℝ) : Measure ℝ :=
  ((μ A)⁻¹ • μ.restrict A).map scale

def capped (μ : Measure ℝ) (A : Set ℝ) [DecidablePred (· ∈ A)] (scale : ℝ → ℝ) (N : ℕ) : Measure ℝ :=
  (Sampling.tape μ N).map (scale ∘ Sampling.firstHit A 0 N)

theorem cappedLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (A : Set ℝ) [DecidablePred (· ∈ A)]
    (hA : MeasurableSet A) (hpos : 0 < μ.real A) (scale : ℝ → ℝ) (ms : Measurable scale) (N : ℕ) :
    SimulatorTransfer.EventBound (capped μ A scale N) (ideal μ A scale)
      (ENNReal.ofReal ((1-μ.real A)^N)) := by
  classical
  intro S hS
  let B := scale ⁻¹' S
  have mB := ms hS
  have hb := (abs_le.mp (Sampling.firstHitError μ A B hA mB 0 hpos N)).2
  have hq : 0 ≤ (1-μ.real A)^N := pow_nonneg (sub_nonneg.mpr
    ((measureReal_mono (μ:=μ) (subset_univ A)).trans_eq measureReal_univ_eq_one)) _
  have hcap : (Sampling.tape μ N).real (Sampling.firstHit A 0 N ⁻¹' B) ≤ μ.real (A∩B)/μ.real A+(1-μ.real A)^N := by linarith
  rw [capped,ideal,Measure.map_apply (ms.comp (Sampling.measurableFirstHit A hA 0 N)) hS,
    Measure.map_apply ms hS,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply mB,inter_comm]
  change (Sampling.tape μ N) (Sampling.firstHit A 0 N ⁻¹' B) ≤ _
  have h2 : ENNReal.ofReal (μ.real (A∩B)/μ.real A) = (μ A)⁻¹ * μ (A∩B) := by
    rw [ENNReal.ofReal_div_of_pos hpos,ofReal_measureReal,ofReal_measureReal,div_eq_mul_inv,mul_comm]
  rw [←h2,←ENNReal.ofReal_add (div_nonneg measureReal_nonneg hpos.le) hq,←ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hcap

/-- A deterministic cutoff L with L p η ≥ 1 suffices for rejection failure ≤ η. -/
theorem rejectionBudget {p η : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (he : 0 < η) (L : ℕ)
    (hl : 1 ≤ L*p*η) : (1-p)^L ≤ η := by
  have q : 0 ≤ (1-p)^L := pow_nonneg (sub_nonneg.mpr hp') _
  have b := one_add_mul_le_pow (by linarith : -2 ≤ p) L
  have key : (1-p)^L*(1+L*p) ≤ 1 := calc
    _ ≤ (1-p)^L*(1+p)^L := mul_le_mul_of_nonneg_left b q
    _ = ((1-p)*(1+p))^L := (mul_pow ..).symm
    _ ≤ 1 := pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg p])
  have pos : 0 < 1+(L:ℝ)*p := by positivity
  apply (le_div_iff₀ pos).2 key |>.trans
  apply (div_le_iff₀ pos).2
  nlinarith

/-- Strict §7 scalar generator using its actual finite fair-bit and capped-rejection
laws. The CDF hypothesis concerns only `signsLaw n`. The good pilot enters
through its acceptance probability, ideal conditional density and peak bound. -/
theorem implemented {ι : Type*} [Fintype ι] (raw : Measure ℝ) [IsProbabilityMeasure raw]
    (A : Set ℝ) [DecidablePred (· ∈ A)] (hA : MeasurableSet A) (hp : 0 < raw.real A)
    (scale : ℝ → ℝ) (mScale : Measurable scale) (n L : ℕ) (hn : 0 < n)
    (peak a c : ι → ℝ) (hP : ∀ i, 0 < peak i) (ha : ∀ i, 0 < a i)
    {η V C : ℝ} (he : 0 < η) (he' : η ≤ 1/10) (hV : 0 < V)
    (reject : 1 ≤ L*raw.real A*η) (grid : (C*V/η^3)^2 ≤ (n:ℝ))
    (peaks : ∑ i, peak i ≤ V/η)
    (condLaw : ideal raw A scale = volume.withDensity (fun y => ENNReal.ofReal
      (GaussianSmoothing.jitter peak a c η y)))
    (berry : ∀ x, |(signsLaw n).real (Iic x) - (gaussianReal 0 1).real (Iic x)| ≤ C/Real.sqrt n) :
    SimulatorTransfer.EventBound (SmoothingTransfer.addNoise (signsLaw n) (capped raw A scale L))
      (gaussianReal 0 1) (ENNReal.ofReal (8*η)) := by
  have hraw : raw A ≠ 0 := (ENNReal.toReal_pos_iff.mp hp).1.ne'
  haveI : IsProbabilityMeasure ((raw A)⁻¹ • raw.restrict A) := by
    constructor
    simp [Measure.smul_apply, smul_eq_mul,ENNReal.inv_mul_cancel hraw (measure_ne_top _ _)]
  haveI : IsProbabilityMeasure (ideal raw A scale) := Measure.isProbabilityMeasure_map mScale.aemeasurable
  haveI : IsProbabilityMeasure (capped raw A scale L) :=
    Measure.isProbabilityMeasure_map (mScale.comp (Sampling.measurableFirstHit A hA 0 L)).aemeasurable
  have cap := cappedLaw raw A hA hp scale mScale L
  have p1 : raw.real A ≤ 1 := (measureReal_mono (μ:=raw) (subset_univ _)).trans_eq measureReal_univ_eq_one
  have rej := rejectionBudget hp.le p1 he L reject
  have cap' : SimulatorTransfer.EventBound (capped raw A scale L) (ideal raw A scale) (ENNReal.ofReal η) :=
    fun S ms => (cap S ms).trans (add_le_add_left (ENNReal.ofReal_le_ofReal rej) _)
  have sp : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have g : C*V/η^3 ≤ Real.sqrt (n:ℝ) := (le_abs_self _).trans (Real.abs_le_sqrt grid)
  have cdf : C/Real.sqrt n ≤ η^3/V := by
    rw [div_le_div_iff₀ sp hV]
    exact (div_le_iff₀ (pow_pos he 3)).mp g |>.trans_eq (mul_comm _ _)
  have mid : η ≤ (1/η)/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    apply (le_div_iff₀ he).mpr
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr he')]
  obtain ⟨m2,mom⟩ := signsMoments n hn
  have step := SmoothingTransfer.scalar (signsLaw n) (ideal raw A scale) (capped raw A scale L)
    peak a c hP ha (show 0 < 1/η by positivity) he.le (by linarith) mid
    (show 0 ≤ η^3/V by positivity) he.le condLaw cap' m2 mom (fun t => (berry t).trans cdf)
  intro S ms
  apply (step S ms).trans
  apply add_le_add_left
  apply ENNReal.ofReal_le_ofReal
  have cost : 4*(1/η)*(η^3/V)*(∑ i, peak i) ≤ 4*η := calc
    _ ≤ 4*(1/η)*(η^3/V)*(V/η) := mul_le_mul_of_nonneg_left peaks (by positivity)
    _ = _ := by field_simp
  have tail : 4/(1/η)^2=4*η^2 := by field_simp
  rw [tail]
  nlinarith [mul_nonneg he.le (sub_nonneg.mpr he')]

end SeparatedGMM.ScalarSimulator
