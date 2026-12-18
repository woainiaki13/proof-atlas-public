import SeparatedGMM.MachineHighPhasePrice
import SeparatedGMM.MachineScaleTraining

/-! Resource bound for the executable one-scale recursion. -/
noncomputable section
namespace SeparatedGMM.MachineHighPhaseResources

theorem singleScale_le {r m H} (x : Header) (L : MachineTrainingRowsPorts.Arena x.p r m H x.plan.N)
    (z : MachineTrainingStage.Layout) (b : MachineScaleControl.Banks L z x.plan.n x.K)
    (rr : r≤x.p) (mm : m≤x.p) (hh : H≤recordCap x) :
    MachineScaleTraining.cost x.schedule b≤singleScale x := by
  apply le_trans _ (singleScaleFormula_le x b.atLevel z rr mm hh)
  unfold MachineScaleTraining.cost MachineScaleTraining.bodyCap
  gcongr <;> first | exact le_rfl | omega

end SeparatedGMM.MachineHighPhaseResources
