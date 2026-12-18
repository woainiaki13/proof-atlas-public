import SeparatedGMM.SavedRecords
import SeparatedGMM.PhysicalViews

/-! # Borel dependence of a complete physical band experiment on the saved records -/
noncomputable section
open MeasureTheory Set
namespace SeparatedGMM.SavedExperiment
open PhaseRecovery
variable {k d m r n J N T : ℕ}

def observations (x : ((EdgePanel.Tagged k d × EdgePanel.Tagged k d) × Point (r+r))) :
    Point d × Point d := (x.1.1.2,x.1.2.2)
abbrev Row := PhysicalViews.Row

/-- The algorithm reads the two observed vectors and fresh perturbation only. -/
def read (Q : PhysicalSplit.Rotation d) (dim : (r+r)+m≤d) (F : List (Estimate (Vec d)))
    (b C e S g : ℝ) (x : Row k d r) : TrainingViews.View r :=
  PhysicalViews.observe (SavedPhase.mask Q dim F b C e) Q dim S g x

def test (c : RecursiveTraining.Schedule) (Q : PhysicalSplit.Rotation d) (dim : (r+r)+m≤d)
    (F : List (Estimate (Vec d))) (b C e S₀ g : ℝ) (t : GridTraining.Tape (Row k d r) n N) : EdgePanel.Test d :=
  GridTraining.test (J:=J) c (fun i => read Q dim F b C e (PhysicalEdge.grid S₀ i) g)
    Q dim (SavedPhase.mask Q dim F b C e) S₀ t

variable {Ω : Type*} [MeasurableSpace Ω]
theorem measurableRead (Q : Ω → PhysicalSplit.Rotation d) (dim : (r+r)+m≤d)
    (F : Ω → List (Estimate (Vec d))) (b C e S g : Ω → ℝ)
    (mQ : ∀ i j, Measurable (fun w => Q w i j)) (mF : SavedRecords.Borel F)
    (mb : Measurable b) (mC : Measurable C) (me : Measurable e) (mS : Measurable S) (mg : Measurable g)
    (x : Ω → Row k d r) (mx : Measurable x) :
    Measurable (fun w => read (Q w) dim (F w) (b w) (C w) (e w) (S w) (g w) (x w)) := by
  let z := fun w => observations (x w)
  have mz : Measurable z := (mx.fst.fst.snd).prodMk mx.fst.snd.snd
  have scr := (SavedRecords.screen Q dim F mF b C e mQ mb mC me).comp (measurable_id.prodMk mz)
  have sig := (PhysicalEdge.observedSignalFamily Q dim mQ).comp (measurable_id.prodMk mz)
  have perturbation := mg.smul ((PhysicalSplit.mchart r).comp mx.snd)
  have pair := (mS.inv.smul (sig.add perturbation)).prodMk (mS.inv.smul (sig.sub perturbation))
  exact Measurable.ite (scr (measurableSet_singleton true)) ((TrainingViews.msome r).comp pair) measurable_const

/-- Joint Borel decision as the rotation, list length, active mask, grid, and
perturbation amplitude all vary with the observations already consumed. -/
theorem measurableTest (c : RecursiveTraining.Schedule) (Q : Ω → PhysicalSplit.Rotation d) (dim : (r+r)+m≤d)
    (F : Ω → List (Estimate (Vec d))) (b C e S₀ g : Ω → ℝ)
    (mQ : ∀ i j, Measurable (fun w => Q w i j)) (mF : SavedRecords.Borel F)
    (mb : Measurable b) (mC : Measurable C) (me : Measurable e) (mS : Measurable S₀) (mg : Measurable g)
    (t : Ω → GridTraining.Tape (Row k d r) n N) (mt : Measurable t) :
    Measurable (Function.uncurry (fun w => test (J:=J) c (Q w) dim (F w) (b w) (C w) (e w) (S₀ w) (g w) (t w))) := by
  let row := fun (w : Ω) (a : Fin (J+1)) => read (k:=k) (Q w) dim (F w) (b w) (C w) (e w) (PhysicalEdge.grid (S₀ w) a) (g w)
  let A := fun w => SavedPhase.mask (Q w) dim (F w) (b w) (C w) (e w)
  let K := fun w => GridTraining.spaces (J:=J) c (row w) (t w)
  have scen : (fun w => test (J:=J) c (Q w) dim (F w) (b w) (C w) (e w) (S₀ w) (g w) (t w)) =
      (fun w => PhysicalEdge.test ((A w).screen (Q w) dim) (PhysicalEdge.observedSignal (Q w) dim)
        (PhysicalEdge.normCut (b w) d n) (K w) (PhysicalEdge.grid (S₀ w))) := by
    funext w
    exact congrFun (GridTraining.testFamily c (row w) (Q w) dim (A w) (S₀ w)) (t w)
  rw [scen]
  apply PhysicalEdge.decisionFamily _ (SavedRecords.screen Q dim F mF b C e mQ mb mC me)
    _ (PhysicalEdge.observedSignalFamily Q dim mQ) _ _ _ _ _ _
  · unfold PhysicalEdge.normCut; fun_prop
  · intro a; unfold PhysicalEdge.grid; exact mS.mul_const _
  · intro a j
    have raw : Measurable (fun w => GridTraining.readTape (row w a) (t w)) := by
      apply measurable_pi_lambda; intro l
      apply measurable_pi_lambda; intro i
      exact measurableRead Q dim F b C e _ g mQ mF mb mC me (mS.mul_const _) mg _
        ((measurable_pi_apply i).comp ((measurable_pi_apply l).comp mt))
    exact GridTraining.stateProjection _ ((RecursiveTraining.runMeasurable c n).comp raw) _

/-- The phase consumes one finite training tape and a fresh independent graph panel. -/
abbrev Packet (k d r n N T : ℕ) := GridTraining.Tape (Row k d r) n N × HistoryPanels.Observations k d T

def panel (c : RecursiveTraining.Schedule) (Q : PhysicalSplit.Rotation d) (dim : (r+r)+m≤d)
    (F : List (Estimate (Vec d))) (b C e S₀ g : ℝ) (x : Packet k d r n N T) : PhaseRecovery.Panel (Vec d) T :=
  EdgePanel.panel (test (J:=J) c Q dim F b C e S₀ g x.1) (fun i => WithLp.toLp 2 (x.2 i).2)

theorem measurablePanel (c : RecursiveTraining.Schedule) (Q : Ω → PhysicalSplit.Rotation d) (dim : (r+r)+m≤d)
    (F : Ω → List (Estimate (Vec d))) (b C e S₀ g : Ω → ℝ)
    (mQ : ∀ i j, Measurable (fun w => Q w i j)) (mF : SavedRecords.Borel F)
    (mb : Measurable b) (mC : Measurable C) (me : Measurable e) (mS : Measurable S₀) (mg : Measurable g)
    (x : Ω → Packet k d r n N T) (mx : Measurable x) :
    let P := fun w => panel (J:=J) c (Q w) dim (F w) (b w) (C w) (e w) (S₀ w) (g w) (x w)
    (∀ i, Measurable (fun w => (P w).sample i)) ∧ (∀ i j, MeasurableSet {w | (P w).graph.Adj i j}) := by
  intro P
  have coords (i : Fin T) := ((measurable_pi_apply i).comp mx.snd).snd
  constructor
  · intro i; exact (PiLp.continuous_toLp 2 _).measurable.comp (coords i)
  · intro i j
    have dec := measurableTest (J:=J) c Q dim F b C e S₀ g mQ mF mb mC me mS mg _ mx.fst
    have ed := (dec.comp (measurable_id.prodMk ((coords (min i j)).prodMk (coords (max i j))))) (measurableSet_singleton true)
    by_cases eq : i=j
    · subst j; simp
    · exact ed.congr (by ext; simp [P,panel,EdgePanel.panel,EdgePanel.graph,eq])

end SeparatedGMM.SavedExperiment
