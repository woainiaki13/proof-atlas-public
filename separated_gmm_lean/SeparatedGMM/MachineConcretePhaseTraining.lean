import SeparatedGMM.MachineConcretePhasePrep
import SeparatedGMM.MachineConcretePhaseGraph
import SeparatedGMM.MachinePhaseTrainerInterface

/-! Bind the public design and the protected rows to the phase trainer. -/
noncomputable section
namespace SeparatedGMM.MachineConcretePhase
open MachineSigns Machine MachineCompiler MachineOuterResources MachineBandEnvironment MachineObservedPhases
open MachinePhaseTrainer PhaseRecovery MachineGroupRecords

variable {u : Input} {hi : ProjectedCoarse.high (p u) u.s u.R} {b : ℕ} {X : ℕ → Point (p u)} {g : ℕ → ℝ}
  {ref s t : State}
theorem Source.start (src : Source u hi b X g ref) (j : Fin (Plan u hi).L) (F : List (Estimate (Vec (p u))))
    (mem : Memory b ref s) (a : At (addresses b) (first u X) (PhaseBudget.relative (p u) (z u)) j F s)
    (clip : s.reals 20=(Plan u hi).C.c.clip) (theta : s.reals 21=(Plan u hi).C.c.threshold)
    (base : s.reals (b+13)=(context u hi b X g ref j F).model.base) :
    Start (context u hi b X g ref j F) s src.haar := by
  let x := context u hi b X g ref j F
  obtain ⟨haar,qr,zero⟩ := src.basis mem
  have lo := src.lo
  obtain ⟨layout,_,values⟩ := bundle src.header mem (by omega)
  have bandPtr : s.ints 1070=b := layout 0 (by decide)
  have epsPtr : s.ints 1081=b+11 := layout 11 (by decide)
  have basePtr : s.ints 1083=b+13 := layout 13 (by decide)
  have past : x.past=b+16 := rfl
  have cert := MachinePhaseModel.designValid u.hk u.ks u.hr hi
  refine ⟨rfl,src.inputs j F mem a,cert.depthPos,?_,src.cache j F mem,haar,qr,zero,
    MachinePhaseModel.rotation u.hk u.ks u.hr hi X g j F,src.qrLo,src.zeroLo,
    src.qrEnd.trans (by change b≤b+16; omega),src.zeroEnd.trans (by change b≤b+16;omega),
    a.saved,clip,theta,by omega,by omega,by omega,?_,?_,?_,?_,?_,?_⟩
  · change 0 ≤ TrainingSchedule.radius _ _ _
    unfold TrainingSchedule.radius Capture.clippingTolerance
    positivity
  · change s.ints 1083 < b+16;omega
  · change s.ints 1070 < b+16;omega
  · change s.ints 1081 < b+16;omega
  · unfold realReg;rw [bandPtr]
    exact a.current.trans (MachinePhaseModel.observedBand u.hk u.ks u.hr hi X g j).symm
  · unfold realReg;rw [epsPtr];exact values.e
  · unfold realReg;rw [basePtr];exact base

theorem Source.afterTrainer (src : Source u hi b X g ref) (j : Fin (Plan u hi).L) (F : List (Estimate (Vec (p u))))
    (mem : Memory b ref s) (old : At (addresses b) (first u X) (PhaseBudget.relative (p u) (z u)) j F s)
    (v : MachinePhaseLayout.Valid (context u hi b X g ref j F).sizes)
    (fr : Frame (context u hi b X g ref j F) s t) :
    let x := context u hi b X g ref j F
    At (addresses b) (first u X) (PhaseBudget.relative (p u) (z u)) j F t ∧
    Memory b ref t ∧ MachineConcretePhaseGraph.Ports x b t ∧ t.ints 1067=s.ints 1067 ∧
    MachineBasin.Stable s t := by
  intro x
  change Frame x s t at fr
  have lo := src.lo
  have e := (MachinePhaseLayout.maskBounds x.sizes v).old
  change b+16+F.length*(p u+1)≤x.plan.scalar at e
  have it (i : ℕ) (h : MachineBandEnvironment.held i) := (fr.ints i (Or.inl h)).trans (mem.ints _ h)
  have mt : Memory b ref t := ⟨it,fun i l h n=>(fr.mem i l (by omega)).trans (mem.cells i l h n)⟩
  obtain ⟨layout,_,_⟩ := bundle src.header mt (by omega)
  refine ⟨carryAt old (fun i l h=>fr.ints i (by unfold MachinePhaseTrainer.held MachineBandEnvironment.held;omega))
    (fr.mem b (by omega) (by omega)) (fr.mem (b+1) (by omega) (by omega)) ?_,mt,
    ⟨(it _ (by decide)).trans src.pub.panel,(it _ (by decide)).trans src.pub.p_,
    fr.group.2.1,fr.group.1,fr.group.2.2.1,layout 7 (by decide),layout 6 (by decide),layout 8 (by decide)⟩,
    fr.ints _ (by decide),fr.samples,fr.coins,fr.output,fr.inputPos⟩
  intro i h
  rw [wordsLength] at h
  exact fr.mem _ (by omega) (by omega)

end SeparatedGMM.MachineConcretePhase
