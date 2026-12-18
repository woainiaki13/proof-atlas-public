import SeparatedGMM.BasinNearest
import SeparatedGMM.BasinScatter

/-! # Count and projected-mean events of a true-label pilot -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators Matrix ENNReal
namespace SeparatedGMM.BasinStats
open AffineSampling BasinNearest
variable {k d p N : ℕ}

def projected (U : Matrix (Fin p) (Fin d) ℝ) (o x : Point d) := back U o (AffineFit.project U o x)

theorem groupMap (U : Matrix (Fin p) (Fin d) ℝ) (F : Finset (Fin N)) (g : Fin N → Point d) :
    U.toEuclideanLin (group F vec g) = group F (fun x => vec (U *ᵥ x)) g := by
  unfold group
  rw [map_smul,map_sum]
  rfl

theorem projectionMean (U : Matrix (Fin p) (Fin d) ℝ) (orth : U*Uᵀ=1) (o : Point d)
    (P : Parameters k d) (l : Fin N → Fin k) (i : Fin k) (hi : 0<(fiber l i).card) (g : Fin N → Point d) :
    Parameters.dist₂ (P.center i) (projected U o (center l (obs l P.center P.scale g) i)) ≤
      AffineFit.error U o (P.center i) + (P.scale i:ℝ)*‖group (fiber l i) (fun x => vec (U *ᵥ x)) g‖ := by
  let avg := center l (obs l P.center P.scale g) i
  have h := centerObs l P.center P.scale g i hi
  have diff : vec (P.center i-avg) = -(P.scale i:ℝ) • group (fiber l i) vec g := by
    change vec (P.center i)-vec avg=_
    rw [show vec avg = _ from h,neg_smul]; abel
  apply (liftError U orth o (P.center i) (AffineFit.project U o avg)).trans
  apply add_le_add_left
  rw [AffineFit.dist_eq]
  change ‖vec (U*ᵥ(P.center i-o) - U*ᵥ(avg-o))‖ ≤ _
  rw [←Matrix.mulVec_sub,sub_sub_sub_cancel_right]
  change ‖U.toEuclideanLin (vec (P.center i-avg))‖ ≤ _
  rw [diff,map_smul,groupMap,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (P.scale i).coe_nonneg]

theorem meanTail (U : Matrix (Fin p) (Fin d) ℝ) (orth : U*Uᵀ=1) (o : Point d)
    (P : Parameters k d) (l : Fin N → Fin k) (i : Fin k) (hi : 0<(fiber l i).card)
    (res : AffineFit.error U o (P.center i)≤(P.scale i:ℝ)/100) :
    (Sampling.tape (Screen.gaussianPanel d) N).real {g | (P.scale i:ℝ)/10 <
      Parameters.dist₂ (P.center i) (projected U o (center l (obs l P.center P.scale g) i))} ≤
      256*(p:ℝ)/(fiber l i).card := by
  let Y := fun x : Point d => vec (U*ᵥx)
  have law : MeasurePreserving U.mulVec (Screen.gaussianPanel d) (Screen.gaussianPanel p) :=
    AffineFit.standardProjection U orth
  have lm : MemLp Y 2 (Screen.gaussianPanel d) := (vecMoments p).1.comp_measurePreserving law
  have mY : Measurable Y := (mvec p).comp law.measurable
  have mean : (∫ x, Y x ∂Screen.gaussianPanel d) = 0 :=
    by
      rw [←(vecMoments p).2.1,←law.map_eq,integral_map law.measurable.aemeasurable ((mvec p).aestronglyMeasurable)]
  have second : (∫ x, ‖Y x‖^2 ∂Screen.gaussianPanel d) = (p:ℝ) :=
    by
      rw [←(vecMoments p).2.2,←law.map_eq,integral_map law.measurable.aemeasurable (((mvec p).norm.pow_const 2).aestronglyMeasurable)]
  have b := groupTail (fiber l i) hi Y mY lm second.le (by norm_num : (0:ℝ)<1/16)
  rw [mean] at b; simp only [sub_zero] at b
  apply (measureReal_mono _).trans (b.trans_eq (by ring))
  intro g hg
  have upper := projectionMean U orth o P l i hi g
  change (P.scale i:ℝ)/10 < _ at hg
  change 1/16 ≤ ‖group (fiber l i) Y g‖
  by_contra! small
  have σ : 0<(P.scale i:ℝ) := P.positive i
  exact (not_lt_of_ge (upper.trans (by change _ ≤ (P.scale i:ℝ)/10; nlinarith only [res,σ,mul_lt_mul_of_pos_left small σ]))) hg

/-- Chebyshev at a relative error of one quarter for every component count. -/
theorem weightTail (P : Parameters k d) (hN : 0<N) {s : ℕ} (hs : 0<s)
    (weights : ∀ i, 1/(s:ℝ)≤P.weight i) :
    (Sampling.tape (PhaseRecovery.labelLaw P) N).real {l | ∃ i, (P.weight i:ℝ)/4 < |weight l i-P.weight i|} ≤
      k*(16*(s:ℝ)^2/N) := by
  let ν := PhaseRecovery.labelLaw P
  have sR : (0:ℝ)<s := by exact_mod_cast hs
  have pd : (0:ℝ)<N := by exact_mod_cast hN
  let B (i : Fin k) := {l : Fin N → Fin k | (P.weight i:ℝ)/4 < |weight l i-P.weight i|}
  have per (i) : (Sampling.tape ν N).real (B i) ≤ 16*(s:ℝ)^2/N := by
    let Y := ({i}:Set (Fin k)).indicator (fun _ => (1:ℝ))
    have bo (j) : ‖Y j‖ ≤ 1 := by by_cases h : j=i <;> simp [Y,h]
    have hY : MemLp Y 2 ν := MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1 (ae_of_all _ bo)
    have μ : (∫ z, Y z ∂ν) = (P.weight i:ℝ) := by
      rw [show Y = ({i}:Set (Fin k)).indicator 1 from rfl,integral_indicator_one (measurableSet_singleton i)]
      simp [ν,measureReal_def,PhaseRecovery.labelMass]
    have v : ProbabilityTheory.variance Y ν ≤ 1 := by
      apply (variance_le_expectation_sq hY.aestronglyMeasurable).trans
      have term (j) : Y j ^ 2 ≤ 1 := by simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) (bo j) 2
      exact (integral_mono hY.integrable_sq (integrable_const (1:ℝ)) term).trans_eq (by simp)
    have av (l : Fin N → Fin k) : Empirical.batchMean Y l = weight l i := by
      simp [Empirical.batchMean,Y,Set.indicator_apply,weight,fiber,div_eq_inv_mul]
    have c := meas_ge_le_variance_div_sq (Empirical.batchMean_memLp (n:=N) hY) (by positivity : (0:ℝ)<1/(4*s))
    rw [Empirical.scalar_batchMean_expectation hY hN,μ,Empirical.scalar_batchMean_variance hY hN] at c
    have pv := ENNReal.toReal_mono ENNReal.ofReal_ne_top c
    rw [ENNReal.toReal_ofReal (div_nonneg (div_nonneg (variance_nonneg Y ν) pd.le) (sq_nonneg _))] at pv
    apply (measureReal_mono (μ:=Sampling.tape ν N) (s₁:=B i) _).trans (pv.trans ?_)
    · intro l hl
      change (P.weight i:ℝ)/4 < _ at hl
      change 1/(4*(s:ℝ)) ≤ |Empirical.batchMean Y l-P.weight i|
      rw [av]
      calc _ = (1/(s:ℝ))/4 := by ring
           _ ≤ _ := (div_le_div_of_nonneg_right (weights i) (by norm_num : (0:ℝ)≤4)).trans hl.le
    · apply ((div_le_div_of_nonneg_right (div_le_div_of_nonneg_right v pd.le) (sq_nonneg _))).trans
      exact le_of_eq (by field_simp; norm_num)
  rw [show {l | ∃ i, (P.weight i:ℝ)/4 < |weight l i-P.weight i|} = ⋃ i,B i by ext; simp [B]]
  exact (measureReal_iUnion_fintype_le B).trans ((Finset.sum_le_sum fun i _ => per i).trans_eq (by simp))

end SeparatedGMM.BasinStats
