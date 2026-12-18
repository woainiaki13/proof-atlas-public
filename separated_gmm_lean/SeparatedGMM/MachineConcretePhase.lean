import SeparatedGMM.MachineConcretePhaseTraining
import SeparatedGMM.MachinePhaseTrainer
import SeparatedGMM.MachineConcretePhaseCost

/-! One high-dimensional phase on the actual reference arrays, from the packed
history through the recursively trained tests to the committed component list. -/
noncomputable section
namespace SeparatedGMM.MachineConcretePhase
open Machine MachineCompiler MachineOuterResources MachineBandEnvironment MachineObservedPhases
open MachinePhaseTrainer PhaseRecovery

def code := Stmt.seq prep (.seq MachinePhaseTrainer.code MachinePhaseGraphOutput.code)

theorem step {d n} (xs : List Bool) (tape : Tape d n) (u : Input) (hi : ProjectedCoarse.high (p u) u.s u.R)
    (b : ℕ) (X : ℕ → Point (p u)) (g : ℕ → ℝ) (ref : State) (src : Source u hi b X g ref) :
    Step xs tape (addresses b) (first u X) (PhaseBudget.relative (p u) (z u)) (Real.sqrt (p u))
      (p u) (Plan u hi).L (reader u hi X g) (Memory b ref) code (MachineHighControllerResources.step u) := by
  intro j hj s F atS memS
  let J : Fin (Plan u hi).L := ⟨j,hj⟩
  let x := context u hi b X g ref J F
  have oldLen : F.length ≤ (Plan u hi).L*(Plan u hi).T :=
    (SeededPhysical.historyCount (reader u hi X g) (Real.sqrt (p u)) (p u) j).trans
      (Nat.mul_le_mul_right _ hj.le)
  let v := src.valid J F oldLen
  obtain ⟨a,ca,ea,ba,atA,ma,clip,theta,base,indexA,ioA⟩ := prepare xs tape src J F memS atS
  let init := src.start J F ma atA clip theta base
  obtain ⟨w,cw,ew,bw,regs,bank,frame⟩ := MachinePhaseTrainer.execute xs tape x v a src.haar init
  obtain ⟨atW,mw,ports,indexW,ioW⟩ := src.afterTrainer J F ma atA v frame
  have lo := src.lo
  obtain ⟨_,_,vals⟩ := bundle src.header mw (by omega)
  have pp : 0<p u := by
    have hm := (MachinePhaseModel.designValid u.hk u.ks u.hr hi).tagPos
    change 0 < p u-(p u/4+p u/4) at hm;omega
  have pos : 0<x.design.T := by
    change 0 < 8*u.s*(p u+PhaseBudget.depth (z u))
    have su : 0<u.s := by have := u.ks;have := u.hk; omega
    exact Nat.mul_pos (Nat.mul_pos (by decide) su) (by omega)
  obtain ⟨t,c,ex,fee,atT,mt,indexT,_,ioT⟩ := MachineConcretePhaseGraph.execute xs tape w x v b
    (by omega) rfl ports regs bank _ _ atW _ (Real.sqrt_pos.mpr (by exact_mod_cast pp)).ne'
    (p u) pos (src.orig J F mw) vals.zero vals.group vals.radius
  let P := MachinePhaseModel.panel (Plan u hi) x.positive X g J F
  let G := entries P (Real.sqrt (p u)) (p u)
  have nextEq : x.saved++G=next (reader u hi X g) (Real.sqrt (p u)) (p u) j F := by
    change F++entries (MachinePhaseModel.panel (Plan u hi) x.positive X g J F) _ _=_
    unfold MachinePhaseModel.panel
    rw [MachinePhaseModel.reader u.hk u.ks u.hr hi X g J F]
    rfl
  change At (addresses b) (first u X) (PhaseBudget.relative (p u) (z u)) j (x.saved++G) t at atT
  rw [nextEq] at atT
  have budget := charge u hi b X g ref J F v init.depthPos G.length (SeededPhysical.entriesCount P _ _)
  exact ⟨t,_,ea.seq (ew.seq ex),(Nat.add_le_add ba (Nat.add_le_add bw fee)).trans budget,atT,
    mw.trans mt,indexT.trans (indexW.trans indexA),ioA.trans (ioW.trans ioT)⟩

end SeparatedGMM.MachineConcretePhase
