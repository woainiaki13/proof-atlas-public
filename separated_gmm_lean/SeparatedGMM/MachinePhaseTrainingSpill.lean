import SeparatedGMM.MachineTrainingSpill
import SeparatedGMM.MachinePhaseLayoutGeometry
import SeparatedGMM.MachinePhaseLayoutPorts

/-! Materialize the public training scalars at the actual addresses derived
from the phase parameters. Every dyadic scale shares the three scalar cells. -/
noncomputable section
namespace SeparatedGMM.MachinePhaseTrainingSpill
open Machine MachineCompiler MachinePhaseLayout

theorem execute {d n} (xs : List Bool) (tape : Tape d n) (s : State) (a : Sizes ℕ) (valid : Valid a)
    (pt : Ports.Bound a s) (p k S z : ℕ) (pub : MachineTrainingConstants.Data s p k S z) :
    ∃ t k', Executes xs tape MachineTrainingSpill.code s t k' ∧ k'≤32*PhaseBudget.batch z+120 ∧
      t.reals (layout a).clip=(MachineTrainingConstants.schedule p k z).clip ∧
      t.reals (layout a).reciprocal=((PhaseBudget.batch z:ℕ):ℝ)⁻¹ ∧
      t.reals (layout a).theta=(MachineTrainingConstants.schedule p k z).threshold ∧
      (∀ i, MachineTrainingSpill.Frame s t (stage a i)) ∧ Ports.Bound a t := by
  let b := layout a
  have hp : s.ints 1617=b.clip := pt (1617,b.clip) (by simp [Ports.wiring,b])
  have ip : s.ints 1618=b.reciprocal := pt (1618,b.reciprocal) (by simp [Ports.wiring,b])
  have tp : s.ints 1622=b.theta := pt (1622,b.theta) (by simp [Ports.wiring,b])
  have lo : 30≤b.clip := by have := valid.past; simp only [b,layout]; omega
  have iEq : b.reciprocal=b.clip+1 := rfl
  have tEq : b.theta=b.reciprocal+1 := rfl
  obtain ⟨t,c,ex,bd,h,i,th,fr⟩ := MachineTrainingSpill.execute xs tape s (stage a 0) _ _ (PhaseBudget.batch z)
    pub.rows pub.clip pub.threshold hp ip tp lo (show 30≤b.theta by omega)
    (show b.clip≠b.reciprocal by omega) (show b.clip≠b.theta by omega) (show b.reciprocal≠b.theta by omega)
  refine ⟨t,c,ex,bd,h,i,th,fun _=>⟨fr.toIO,fr.ints,fr.real⟩,?_⟩
  intro v hv
  have high : 55<v.1 := by
    have remain : ∀ v∈Ports.wiring a,55 < v.1 := by simp [Ports.wiring]
    exact remain v hv
  exact (fr.ints _ high).trans (pt v hv)

end SeparatedGMM.MachinePhaseTrainingSpill
