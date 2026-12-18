import SeparatedGMM.MachineConcretePhaseSource
import SeparatedGMM.MachineConcretePhaseGraph
import SeparatedGMM.MachinePhaseTrainerInterface
import SeparatedGMM.MachineHighScalePriceBridge
import SeparatedGMM.MachineHighControllerResources

/-! The public clock pays for every executed operation of a phase, including
the saved-mask materialization, training at each grid value, the full pair
graph, component scan and variable-length record commit. -/
noncomputable section
namespace SeparatedGMM.MachineConcretePhase
open Machine MachineOuterResources MachineHighPhaseResources MachineHighControllerResources
  MachinePhaseTrainer MachinePhaseLayout PhaseRecovery

theorem charge (u : Input) (hi : ProjectedCoarse.high (p u) u.s u.R) (b : ℕ)
    (X : ℕ → Point (p u)) (g : ℕ → ℝ) (ref : State) (j : Fin (Plan u hi).L)
    (F : List (Estimate (Vec (p u)))) (v : Valid (context u hi b X g ref j F).sizes)
    (hn : 0 < (Plan u hi).n) (G : ℕ) (hG : G ≤ (Plan u hi).T) :
    let x := context u hi b X g ref j F
    72+(MachinePhaseTrainer.cost x v hn+MachineConcretePhaseGraph.cost x G)≤MachineHighControllerResources.step u := by
  intro x
  let y := MachineHighControllerResources.header u hi
  have ll : x.sizes.last+1=y.plan.L := x.last
  have ph : x.sizes.phase≤y.plan.L := j.isLt.le
  have hist := v.history
  change x.sizes.H≤(x.sizes.last+1)*y.plan.T at hist
  rw [ll] at hist
  have saved : x.saved.length≤MachineHighPhaseResources.recordCap y := hist
  have dims := x.model.shape
  change x.design.r+x.design.r+x.design.m≤y.p at dims
  have rr : x.design.r≤y.p := by omega
  have mm : x.design.m≤y.p := by omega
  have width : x.sizes.M+1=y.K := rfl
  have ports := MachinePhasePortResources.charge_le y x.sizes rfl rfl rr mm rfl rfl rfl rfl
    (by omega) (by omega) rfl ph saved
  have mask := mask_le y rr mm saved
  have scales := MachineGridOneScale.capBound (family x v hn) (U:=singleScale y)
    (fun a=>singleScale_le y _ _ ((family x v hn).banks a) rr mm saved)
  have grid : gridCost x v hn≤gridCharge y (128+singleScale y) :=
    grid_le y x.model _ _ le_rfl le_rfl le_rfl scales
  have graph := graph_le y x.model saved le_rfl le_rfl le_rfl
  have panel := panelEq y x.plan.tail
  have cap : MachinePhaseAccounting.recordCap u=MachineHighPhaseResources.recordCap y := by
    unfold MachinePhaseAccounting.recordCap MachineHighPhaseResources.recordCap last
    rw [dif_pos hi]
    rfl
  have commit : MachinePhaseCommit.cost x.saved.length G (p u)≤MachinePhaseAccounting.commitCharge u :=
    MachinePhaseAccounting.commitMono (cap ▸ saved) hG le_rfl
  unfold MachinePhaseTrainer.cost MachineConcretePhaseGraph.cost
  change 72+(Ports.headerCost.eval (Ports.values x.sizes)+((32*y.plan.N+120)+
    (MachineSavedMaskBank.cost y.p y.plan.n x.design.r x.design.m x.saved.length+gridCost x v hn))+
    (MachineGroupGraph.cap x.model y.plan.T+MachineGroupReadPanel.cost y.plan.T y.p x.plan.tail+
      MachinePhaseCommit.cost x.saved.length G (p u)))≤_
  rw [panel]
  unfold MachineHighControllerResources.step highOnly
  simp only [dif_pos hi]
  change _≤(maskCharge y+gridCharge y (128+singleScale y)+graphCharge y+MachineGroupScan.cost y.plan.T y.p)+
    MachinePhasePortResources.charge y+(32*y.plan.N+120)+panelExtra y+MachinePhaseAccounting.commitCharge u+(40+32)
  omega

end SeparatedGMM.MachineConcretePhase
