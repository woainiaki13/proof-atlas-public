import SeparatedGMM.EdgePanel
import SeparatedGMM.FreshBatches
import SeparatedGMM.GlobalBands

/-! A physical phase sees its training draws before the fresh graph panel.
We integrate the conditional two-draw error over the observed training history.
Shared panel vertices and earlier phase outcomes require no independence of the
pair tests. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SeparatedGMM.HistoryPanels
open PhaseRecovery EdgePanel
variable {k d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private theorem allM {ι : Type*} [Countable ι] {P : ι → Ω → Prop}
    (h : ∀ i, MeasurableSet {x | P i x}) : MeasurableSet {x | ∀ i, P i x} := by
  rw [show {x | ∀ i, P i x} = ⋂ i, {x | P i x} by ext; simp]
  exact MeasurableSet.iInter h

private theorem impM {P Q : Ω → Prop} (hp : MeasurableSet {x | P x})
    (hq : MeasurableSet {x | Q x}) : MeasurableSet {x | P x → Q x} := by
  convert hp.compl.union hq using 1
  ext; simp [imp_iff_not_or]

private theorem constM (P : Prop) : MeasurableSet {_x : Ω | P} := by
  by_cases h : P <;> simp [h]

/-- Borel dependence of every acceptance condition on the observations, target
interval, labels, and trained graph. -/
theorem panelMeasurable (μ : Fin k → Vec d) (σ : Fin k → ℝ)
    (P : Ω → Panel (Vec d) m) (label : Ω → Fin m → Fin k) (target : Ω → Fin k → Prop)
    (h : ℕ) (rad a b : ℝ) (y : ∀ j, Measurable fun ω => (P ω).sample j)
    (adj : ∀ i j, MeasurableSet {ω | (P ω).graph.Adj i j})
    (ml : Measurable label) (mt : ∀ i, MeasurableSet {ω | target ω i}) :
    MeasurableSet {ω | PanelGood μ σ (P ω) (label ω) (target ω) h rad a b} := by
  classical
  have single (i : Fin m) := (measurable_pi_apply i).comp ml
  have fixed (j : Fin m) (i : Fin k) : MeasurableSet {ω | label ω j = i} :=
    (single j) (measurableSet_singleton i)
  have trueM (i : Fin k) (U : Finset (Fin m)) :
      MeasurableSet {ω | dist (groupMean (P ω).sample U) (μ i) ≤ a*σ i} := by
    apply measurableSet_le _ measurable_const
    apply Measurable.dist _ measurable_const
    unfold groupMean
    fun_prop
  have h₁ := allM (fun i => allM (fun j => impM (adj i j)
      (measurableSet_eq_fun_of_countable (single i) (single j))))
  have h₂ := allM (fun i => impM (mt i) (allM (fun x => allM (fun z =>
    impM (fixed x i) (impM (fixed z i) (impM (constM (x≠z)) (adj x z)))))))
  have h₃ := allM (fun i => impM (mt i)
    (ml ((Set.toFinite {l : Fin m → Fin k | h ≤ (Finset.univ.filter (fun j => l j=i)).card}).measurableSet)))
  have h₄ := allM (fun i => allM (fun U : Finset (Fin m) =>
    impM (constM (h ≤ U.card)) (impM (allM (fun j => impM (constM (j ∈ U)) (fixed j i))) (trueM i U))))
  have h₅ := allM (fun j => allM (fun i => impM (fixed j i)
    (show MeasurableSet {ω | |dist ((P ω).sample j) (μ i) - rad*σ i| ≤ b*σ i} from
      measurableSet_le (((y j).dist measurable_const).sub measurable_const).abs measurable_const)))
  convert h₁.inter (h₂.inter (h₃.inter (h₄.inter h₅))) using 1
  ext ω
  change PanelGood .. ↔ _ ∧ _ ∧ _ ∧ _ ∧ _
  constructor
  · intro good
    exact ⟨fun _ _ hadj => good.pure hadj,fun i hi _ _ hx hy hne => good.clique i hi hx hy hne,good.count,good.means,
      fun j i eq => eq ▸ good.radii j⟩
  · rintro ⟨a₁,a₂,a₃,a₄,a₅⟩
    exact ⟨fun {_ _} => a₁ _ _,fun i hi {_ _} => a₂ i hi _ _,a₃,a₄,fun j => a₅ j _ rfl⟩

abbrev Observations (k d m : ℕ) := Fin m → Tagged k d

def readPanel (test : Ω → Test d) (t : Ω × Observations k d m) : Panel (Vec d) m :=
  panel (test t.1) (fun j => WithLp.toLp 2 (t.2 j).2)

def failure (p : Parameters k d) (test : Ω → Test d) (target : Ω → Fin k → Prop)
    (m h : ℕ) (a ε : ℝ) : Set (Ω × Observations k d m) :=
  {t | ¬ PanelGood (fun i => WithLp.toLp 2 (p.center i)) (fun i => (p.scale i:ℝ))
    (readPanel test t) (fun j => (t.2 j).1) (target t.1) h (Real.sqrt d) a (Real.sqrt d*ε)}

theorem failureMeasurable (p : Parameters k d) (test : Ω → Test d) (target : Ω → Fin k → Prop)
    (mt : Measurable (Function.uncurry test)) (mg : ∀ i, MeasurableSet {t | target t i})
    (m h : ℕ) (a ε : ℝ) : MeasurableSet (failure p test target m h a ε) := by
  apply MeasurableSet.compl
  apply panelMeasurable
  · intro j
    exact (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd))
  · intro i j
    have value (v : Fin m) : Measurable (fun t : Ω × Observations k d m => (t.2 v).2) :=
      measurable_snd.comp ((measurable_pi_apply v).comp measurable_snd)
    exact (constM (i≠j)).inter ((mt.comp (measurable_fst.prodMk
      ((value (min i j)).prodMk (value (max i j))))) (measurableSet_singleton true))
  · exact measurable_pi_lambda _ (fun j => measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd))
  · exact fun i => measurable_fst (mg i)

/-- Charge a bad training history once, even if many pairs will be tested. -/
theorem integrateTraining {T : Type*} [MeasurableSpace T] (π : Measure Ω) (ν : Measure T)
    [IsProbabilityMeasure π] [IsProbabilityMeasure ν] (S : Set (Ω × T)) (ms : MeasurableSet S)
    (G : Set Ω) (mg : MeasurableSet G) {cost δ : ℝ} (hc : 0 ≤ cost)
    (hg : π.real Gᶜ ≤ δ) (bound : ∀ x ∈ G, ν.real (Prod.mk x ⁻¹' S) ≤ cost) :
    (π.prod ν).real S ≤ δ+cost := by
  have who : (π.prod ν) S ≤ π Gᶜ + ENNReal.ofReal cost := by
    rw [Measure.prod_apply ms]
    calc
      _ ≤ ∫⁻ x, Gᶜ.indicator (fun _ => (1:ℝ≥0∞)) x + ENNReal.ofReal cost ∂π := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ G
        · simp only [Set.mem_compl_iff, hx, not_true_eq_false, Set.indicator_of_notMem,
            not_false_eq_true,zero_add]
          rw [←ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (bound x hx)
        · simp only [Set.mem_compl_iff,hx,not_false_eq_true,Set.indicator_of_mem]
          exact ((measure_mono (Set.subset_univ _) (μ:=ν)).trans_eq measure_univ).trans (le_add_right le_rfl)
      _ = π Gᶜ + ENNReal.ofReal cost := by
        rw [lintegral_add_right _ measurable_const,lintegral_indicator_const mg.compl]
        simp
  have realBound := ENNReal.toReal_mono (by finiteness : π Gᶜ+ENNReal.ofReal cost ≠ ⊤) who
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hc] at realBound
  exact realBound.trans (add_le_add_right hg _)

/-- The graph, count and empirical center conditions on the joint law of the
training history and the fresh panel. Only the bad training mass costs δ;
the m² factor applies to a fresh two-draw error on the good histories. -/
theorem trainedPanel (π : Measure Ω) [IsProbabilityMeasure π] (p : Parameters k d)
    (test : Ω → Test d) (target : Ω → Fin k → Prop)
    (mt : Measurable (Function.uncurry test)) (mg : ∀ i, MeasurableSet {t | target t i})
    (m h : ℕ) (w : ℝ) (hw : ∀ i, w ≤ p.weight i) (hh : 0<h) (hd : d≤h)
    {a u ε risk δ : ℝ} (ha : 0≤a) (hu : 0≤u) (sched : 4*(Real.log (m+1:ℝ)+u+1) ≤ a^2)
    (hp : 0<ε) (he : ε≤1) (hr : 0 ≤ risk) (G : Set Ω) (mG : MeasurableSet G)
    (hg : π.real Gᶜ ≤ δ) (pair : ∀ ω ∈ G,
      ((Latent.oneDraw p).prod (Latent.oneDraw p)).real (badPair (test ω) (target ω)) ≤ risk) :
    (π.prod (Sampling.tape (Latent.oneDraw p) m)).real (failure p test target m h a ε) ≤
      δ + ((m:ℝ)^2*risk + k*Real.exp ((h:ℝ)-m*w/2) + (m+1:ℝ)*Real.exp (-u) +
        m*(2*Real.exp (-(d:ℝ)*ε^2/16))) := by
  apply integrateTraining π _ _ (failureMeasurable p test target mt mg m h a ε) G mG (by positivity) hg
  intro x hx
  have one := iidPanelGood p m h (test x) (mt.comp measurable_prodMk_left) (target x)
    w hw hh hd ha hu sched hp he
  exact one.trans (by gcongr; exact pair x hx)

end SeparatedGMM.HistoryPanels
