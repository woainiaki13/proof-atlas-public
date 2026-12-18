import SeparatedGMM.MachinePhaseLayoutGeometry
import SeparatedGMM.MachineScaleArena

namespace SeparatedGMM.MachinePhaseLayout
open MachineScaleControl
/-- All training levels at a given scale fit their public geometry. -/
theorem banks (a : Sizes ℕ) (v : Valid a) (i : Fin (a.J+1)) (hn : 0<a.levels) :
    Banks (rows a v i ⟨0,hn⟩) (stage a i) a.levels (a.M+1) := by
  let last : Fin a.levels := ⟨a.levels-1,by omega⟩
  have ⟨r,g⟩ := trainingLimit a v last
  have next : last.val+1=a.levels := by dsimp [last]; omega
  have rEq : (layout a).rx+a.levels*(a.N*(a.p+a.p))≤a.past := by
    rw [←next,Nat.succ_mul]; omega
  have gEq : (layout a).rg+a.levels*(a.N*(a.r+a.r))≤a.past := by
    rw [←next,Nat.succ_mul]; omega
  have cap := v.history
  have cen := Nat.mul_le_mul_right a.m cap
  have idx := i.isLt
  constructor <;> simp only [rows,stage,layout,Fin.val_mk,Nat.zero_mul,Nat.add_zero] at * <;> first | omega | exact Or.inl (by omega)

end SeparatedGMM.MachinePhaseLayout
