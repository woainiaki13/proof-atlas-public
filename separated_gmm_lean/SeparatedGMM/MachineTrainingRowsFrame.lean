import SeparatedGMM.MachineAtScale
import SeparatedGMM.MachineEMTrace
import SeparatedGMM.MachineUpperFrame

namespace SeparatedGMM.MachineTrainingRowsFrame
open Machine MachineCompiler MachineViewPart MachinePhysicalViews MachinePairStats MachineAtScale
open PhysicalSplit PhysicalEdge TensorPhysicalArray

theorem viewKeeps {D n r} (xs : List Bool) (tape : Tape D n) (s t : State) {c X Y G gain inv P M : ℕ}
    (b : Bank s r X Y G gain inv P M) (m : Mem r X Y G gain inv P M)
    (ev : Executes xs tape MachinePhysicalViews.code s t c) (j : ℕ) (lo : 30≤j)
    (p : j<P ∨ P+2*r≤j) (v : j<M ∨ M+2*r≤j) : t.reals j=s.reals j := by
  obtain ⟨a,ex,ea,_⟩ := Half xs tape true s X Y G gain inv P M b m
  obtain ⟨u,ey,eb,_⟩ := Half xs tape false a X Y G gain inv P M (b.carry ea.regs) m
  have eq := (MachineEMTrace.unique (show Executes xs tape MachinePhysicalViews.code s u _ from ex.seq ey) ev).1
  subst t
  exact (eb.reals j lo v).trans (ea.reals j lo p)

theorem keeps {D n d k r m H} (xs : List Bool) (tape : Tape D n) (s t : State) (c : ℕ)
    (screen : PhysicalMask.Mask m H) (Q : Rotation d) (h : (r+r)+m≤d)
    (row : PhysicalViews.Row k d r) (X Y G gain inv P M : ℕ)
    (b : Bank s r X Y G gain inv P M) (mem : Mem r X Y G gain inv P M)
    (mb : MaskBank s screen X Y r) (rx : reads s X (rotated Q row.1.1.2)) (ry : reads s Y (rotated Q row.1.2.2))
    (ex : Executes xs tape MachineAtScale.code s t c) :
    ∀ j,30≤j → (j<P ∨ P+2*r≤j) → (j<M ∨ M+2*r≤j) → t.reals j=s.reals j := by
  obtain ⟨a,c,ea,_,_,f⟩ := MachineMask.maskExec xs tape screen _ _ s mb.size mb.dim
    (by rw [mb.x]; exact mem.lx.trans (Nat.le_add_right ..)) (by rw [mb.y]; exact mem.ly.trans (Nat.le_add_right ..))
    mb.center mb.radii mb.limit (mb.x ▸ panelAt s X _ h rx) (mb.y ▸ panelAt s Y _ h ry)
    mb.centersAt mb.radiiAt mb.limitAt
  have compat (j : ℕ) (hj : j<50) (away : j<30 ∨ 38<j) : a.ints j=s.ints j :=
    f.regs j hj (by omega) (by omega) (by omega) (by omega) (by omega)
  have ba : Bank a r X Y G gain inv P M := by
    cases b; constructor <;> rw [compat _ (by decide) (by decide)] <;> assumption
  cases ex with
  | seq first branch =>
    obtain ⟨rfl,rfl⟩ := MachineEMTrace.unique ea first
    cases branch with
    | yes _ stop => cases stop; exact fun j lo _ _ => f.reals j lo
    | no _ run => exact fun j lo p v => (viewKeeps xs tape _ _ ba mem run j lo p v).trans (f.reals j lo)

end SeparatedGMM.MachineTrainingRowsFrame
