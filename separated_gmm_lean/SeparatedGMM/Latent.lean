import SeparatedGMM.Statement
import SeparatedGMM.Screen
import SeparatedGMM.Recovery
import SeparatedGMM.OutputRegion

/-! A labeled analysis experiment whose observation and coin marginal is exactly the
unlabeled input law of the finite register program. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace SeparatedGMM.Latent
variable {k d : ℕ} (p : Parameters k d)

/-- The analysis samples the hidden label together with its spherical observation. -/
def oneDraw : Measure (Fin k × Point d) :=
  ∑ i, (p.weight i : ℝ≥0∞) • (Screen.spherical (p.center i) (p.scale i)).map (Prod.mk i)

theorem forgetOne : MeasurePreserving Prod.snd (oneDraw p) p.law := by
  refine ⟨measurable_snd, ?_⟩
  ext S hS
  rw [Measure.map_apply measurable_snd hS]
  simp only [oneDraw, Parameters.law, Measure.finset_sum_apply, Measure.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.map_apply (show Measurable (Prod.mk i : Point d → _) from
    measurable_const.prodMk measurable_id) (measurable_snd hS)]
  rfl

instance : IsProbabilityMeasure (oneDraw p) := by
  constructor
  have h := (forgetOne p).measure_preimage (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
  simpa only [Set.preimage_univ,measure_univ] using h

/-- Joint probability of a particular label and an observation event on a fresh draw. -/
theorem labelAndObservation (i : Fin k) (S : Set (Point d)) (hS : MeasurableSet S) :
    oneDraw p ({i} ×ˢ S) =
      (p.weight i : ℝ≥0∞) * Screen.spherical (p.center i) (p.scale i) S := by
  classical
  have hm : MeasurableSet ({i} ×ˢ S) := (measurableSet_singleton _).prod hS
  have calcMap (j : Fin k) : (Screen.spherical (p.center j) (p.scale j)).map (Prod.mk j)
      ({i} ×ˢ S) = Screen.spherical (p.center j) (p.scale j) (Prod.mk j ⁻¹' ({i} ×ˢ S)) :=
    Measure.map_apply (show Measurable (Prod.mk j : Point d → _) from
      measurable_const.prodMk measurable_id) hm
  simp only [oneDraw, Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul, calcMap]
  rw [Finset.sum_eq_single i]
  · have he : Prod.mk i ⁻¹' ({i} ×ˢ S) = S := by ext x; simp
    rw [he]
  · intro j _ hji
    have he : Prod.mk j ⁻¹' ({i} ×ˢ S) = ∅ := by ext x; simp [hji]
    rw [he, measure_empty, mul_zero]
  · simp

abbrev FullHistory (k d n : ℕ) := (Fin n → Fin k × Point d) × (Fin n → Bool)

def fullLaw (n : ℕ) : Measure (FullHistory k d n) :=
  (Measure.pi (fun _ : Fin n => oneDraw p)).prod (Measure.pi (fun _ : Fin n => fair))

instance (n : ℕ) : IsProbabilityMeasure (fullLaw p n) := by unfold fullLaw; infer_instance

def erase (n : ℕ) (h : FullHistory k d n) : History d n := (fun j => (h.1 j).2,h.2)

/-- For any finite worst-case budget, all labels may be erased simultaneously. -/
theorem forgetHistory (n : ℕ) : MeasurePreserving (erase (k:=k) (d:=d) n)
    (fullLaw p n) (historyLaw p n) := by
  exact (measurePreserving_pi (fun _ : Fin n => oneDraw p) (fun _ => p.law)
    (fun _ => forgetOne p)).prod (MeasurePreserving.id _)

/-- Apply the budget to a specific program using the canonical labeled probability space.
Latent labels are unavailable to that program on every history. The initializer,
refinement bounds, and program correctness remain explicit hypotheses. -/
theorem ofLabeledStageBounds {s R t n : ℕ} (code : Machine.Program)
    (coarse pilot refine : Set (FullHistory k d n))
    (hc : (fullLaw p n).real coarseᶜ ≤ 18/100)
    (hp : (fullLaw p n).real (coarse ∩ pilotᶜ) ≤ 6/100)
    (hf : (fullLaw p n).real ((coarse ∩ pilot) ∩ refineᶜ) ≤ 3/100)
    (hout : ∀ x ∈ coarse ∩ pilot ∩ refine, ∃ q : Parameters k d,
      output code k d s R t n (erase n x) = some q.words ∧ p.Accurate q t) :
    (2/3 : ℝ≥0∞) ≤ historyLaw p n (good p code s R t n) :=
  Recovery.fromReferenceAndRefinement (fullLaw p n) p code (erase n) (forgetHistory p n)
    coarse pilot refine (17/100) (by norm_num) (by linarith) hp hf (OutputRegion.good_measurable p code s R t n) hout

end SeparatedGMM.Latent
