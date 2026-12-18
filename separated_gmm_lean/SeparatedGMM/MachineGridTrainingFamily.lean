import SeparatedGMM.MachineGridOneScale
import SeparatedGMM.MachinePhaseLayoutBindings
import SeparatedGMM.MachinePhaseLayoutBanks

/-! The concrete family of per-scale row and tensor buffers obtained from the
phase allocator. The tag and view scratch precedes the permanent coefficient
array, while the Jacobi workspace follows the entire grid. -/
namespace SeparatedGMM.MachineGridTrainingFamily
open MachinePhaseLayout MachineGridOneScale MachineScaleControl
open RecursiveTraining

def baseRow (a : Sizes ℕ) (v : Valid a) (hn : 0<a.levels) (i : Fin (a.J+1)) :=
  rows a v i ⟨0,hn⟩

def family (a : Sizes ℕ) (valid : Valid a) (hn : 0<a.levels) (c : Schedule) (wc : c.width=a.M) :
    Family a.p a.r a.m a.H a.levels a.N a.J c (layout a).coeff (layout a).inverse := by
  let b := layout a
  refine ⟨baseRow a valid hn,fun i=>stage a i,fun i=>by rw [wc]; exact MachinePhaseLayout.banks a valid i hn,?_,b.g1,fun _=>rfl,fun _=>rfl,?_,?_,?_,?_,?_,?_⟩
  · intro i j h hh
    rw [wc] at hh ⊢
    exact stageMemory a valid i j h hh
  · intro i
    change b.coeff+i.val*b.stride=b.coeff+i.val*MachineScoreGrid.stride (c.width+1) a.r a.levels
    rw [wc]; rfl
  · change b.inverse+(a.J+1)≤b.inverse+(a.J+1)+1+1+1
    omega
  · intro i
    change b.g<b.tags+a.N+(a.N*(2*a.r))+2*a.r+a.N*(2*a.r)+2*a.r
    change b.g<b.g+1+a.N+a.N*(2*a.r)+2*a.r+a.N*(2*a.r)+2*a.r
    omega
  · intro i
    right
    change b.minus+a.N*(2*a.r)≤b.minus+a.N*(2*a.r)+2*a.r
    omega
  · intro i
    have e := Nat.mul_le_mul_right b.stride i.isLt.le
    change b.coeff+i.val*b.stride≤b.coeff+(a.J+1)*b.stride+a.T*a.T+2*a.r+2*b.K+2*b.K
    omega
  · intro i
    have p := valid.past
    have s := afterInput a
    change a.past≤b.scalar at s
    have z : b.scalar≤b.clip := by dsimp [b,layout]; omega
    change 30≤b.clip ∧ b.clip<b.clip+1+1+1 ∧ 30≤b.clip+1 ∧ b.clip+1<b.clip+1+1+1 ∧
      30≤b.clip+1+1 ∧ b.clip+1+1<b.clip+1+1+1
    omega

end SeparatedGMM.MachineGridTrainingFamily
