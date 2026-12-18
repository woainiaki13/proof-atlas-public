import SeparatedGMM.Coupling
import SeparatedGMM.ClippedGram

/-! The Hermite expansion for the physical signal and injected noise of §5. Each test
function can include the common mean shift, scaling and nonlinear radial clipping. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SeparatedGMM.SumDifference
open GaussianOperator Coupling
variable {d : ℕ}
abbrev coords (v : NNReal) := Measure.pi (fun _ : Fin d => gaussianReal 0 v)

private theorem scaledPreserves (v : NNReal) :
    MeasurePreserving (fun x : Fin d → ℝ => fun i => Real.sqrt (v:ℝ)*x i) (γ (Fin d)) (coords v) := by
  apply measurePreserving_pi
  intro i
  refine ⟨by fun_prop, ?_⟩
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · apply NNReal.eq; simp [Real.sq_sqrt v.coe_nonneg]

def actual (t v : NNReal) (p : (Fin d → ℝ) × (Fin d → ℝ)) :=
  (fun i => (p.1 i+p.2 i)/Real.sqrt ((t:ℝ)+v), fun i => (p.1 i-p.2 i)/Real.sqrt ((t:ℝ)+v))

theorem actualLaw (t v : NNReal) (hs : 0 < (t:ℝ)+v) :
    let a := Real.sqrt (t:ℝ)/Real.sqrt ((t:ℝ)+v)
    let b := Real.sqrt (v:ℝ)/Real.sqrt ((t:ℝ)+v)
    ((coords (d := d) t).prod (coords v)).map (actual t v) =
    ((γ (Fin d)).prod (γ (Fin d))).map (fun p => (p.1, second (((t:ℝ)-v)/((t:ℝ)+v)) (2*a*b) p)) := by
  dsimp only
  let a := Real.sqrt (t:ℝ)/Real.sqrt ((t:ℝ)+v)
  let b := Real.sqrt (v:ℝ)/Real.sqrt ((t:ℝ)+v)
  have w := varianceWeights (t:ℝ) (v:ℝ) t.coe_nonneg v.coe_nonneg hs
  have scale := (scaledPreserves (d := d) t).prod (scaledPreserves (d := d) v)
  rw [← w.2.1, ← scale.map_eq, Measure.map_map (by unfold actual; fun_prop) scale.measurable]
  convert sumDifferenceLaw (ι := Fin d) a b w.1 using 2
  funext p
  apply Prod.ext <;> funext i <;> dsimp [actual,a,b,Function.comp_def] <;> ring

/-- Mehler's identity for the actual plus/minus realization. No covariance-kernel
identification or completeness assumption remains in this theorem. -/
theorem actualMehler (t v : NNReal) (hs : 0 < (t:ℝ)+v) (f g : GaussianL2 (Fin d)) :
    let ρ := ((t:ℝ)-v)/((t:ℝ)+v)
    HasSum (fun α => ((ρ ^ (∑ i, α i) : ℝ) : ℂ) *
      (inner ℂ f (hermiteVector α) * inner ℂ (hermiteVector α) g))
    (∫ p, inner ℂ (f (actual t v p).1) (g (actual t v p).2) ∂(coords t).prod (coords v)) := by
  dsimp only
  let a := Real.sqrt (t:ℝ)/Real.sqrt ((t:ℝ)+v)
  let b := Real.sqrt (v:ℝ)/Real.sqrt ((t:ℝ)+v)
  let ρ := ((t:ℝ)-v)/((t:ℝ)+v)
  have w := varianceWeights (t:ℝ) (v:ℝ) t.coe_nonneg v.coe_nonneg hs
  have hunit : ρ^2+(2*a*b)^2=1 := by dsimp [ρ]; rw [← w.2.1]; exact w.2.2
  have base := Mehler.mehler ρ (2*a*b) hunit f g
  let evalPair := fun p : (Fin d → ℝ) × (Fin d → ℝ) => inner ℂ (f p.1) (g p.2)
  have mev : Measurable evalPair := by
    have hf := (Lp.stronglyMeasurable f).measurable
    have hg := (Lp.stronglyMeasurable g).measurable
    simp only [evalPair, RCLike.inner_apply']; fun_prop
  have hv : Measurable (actual (d := d) t v) := by unfold actual; fun_prop
  let K := fun p : (Fin d → ℝ) × (Fin d → ℝ) => (p.1, second ρ (2*a*b) p)
  have hk : Measurable K := measurable_fst.prodMk (measurable_pi_lambda _ (fun i => by unfold second; fun_prop))
  have law : ((coords (d := d) t).prod (coords v)).map (actual t v) =
      ((γ (Fin d)).prod (γ (Fin d))).map K := actualLaw t v hs
  have same := congrArg (fun M => ∫ p, evalPair p ∂M) law
  dsimp only at same
  rw [integral_map hv.aemeasurable mev.aestronglyMeasurable, integral_map hk.aemeasurable mev.aestronglyMeasurable] at same
  change HasSum _ (∫ p, evalPair (actual t v p) ∂(coords t).prod (coords v))
  rw [same]
  exact base

end SeparatedGMM.SumDifference
