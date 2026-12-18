import SeparatedGMM.MachineHighCoarse
import SeparatedGMM.MachineConcretePhase

/-! The single uniform real-RAM learner for separated spherical mixtures. -/
namespace SeparatedGMM

theorem uniformRecovery : UniformRecovery := by
  apply MachineAffineDimensionJoin.uniform_of_high
  intro A _
  have trained : MachineHighCoarse.Phase MachineConcretePhase.code := by
    intro u hi n xs ts b X g ref src
    exact MachineConcretePhase.step xs ts u hi b X g ref src
  obtain ⟨K,e,bound⟩ := MachineHighCoarse.high MachineConcretePhase.code trained A
  exact ⟨MachineHighCoarse.code MachineConcretePhase.code,K,e,bound⟩

end SeparatedGMM
