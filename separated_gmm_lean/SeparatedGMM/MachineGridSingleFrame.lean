import SeparatedGMM.MachineGridTrainingPhysical
import SeparatedGMM.MachineScaleArena

/-! The physical address frame that permits reuse of one recursive training
workspace across all scales. The live scalar scratch sits in the gap between
the inverse table and the saved tensor array. -/
namespace SeparatedGMM.MachineGridSingleFrame
open Machine MachineTrainingRowsPorts MachineTrainingStage MachineScaleControl MachineGridTraining
variable {p r m H N n K : ℕ}

theorem guardedCell {L : Arena p r m H N} {z : MachineTrainingStage.Layout}
    (a : Banks L z n K) (coeff stop : ℕ) (early : stop≤z.G1) (start : z.G<coeff)
    (space : z.C≤L.tags ∨ L.minus+N*(2*r)≤coeff) (top : z.C≤z.P) {i : ℕ} (lo : 30 ≤ i) (h : i<stop ∨ coeff ≤ i ∧ i<z.C) :
    Protected L z n K i := by
  obtain h|h := h
  · exact a.low lo (h.trans_le early)
  have t := L.tagEnd
  have w := L.plusEnd
  have first := a.first
  have second := a.second
  refine ⟨lo,?_,Or.inl ⟨by omega,by omega,by omega,by omega,Or.inl h.2⟩⟩
  unfold MachineTrainingRows.Outside
  rcases space with lt|gt <;> omega

open MachineTrainingRowsData
theorem carryInputs {p r m H N n K k J} {L : Arena p r m H N} {z : Layout} (q : Banks L z n K)
    (i : Fin n) {s t : State} {screen : PhysicalMask.Mask m H} {Q : PhysicalSplit.Rotation p} {base : ℝ}
    {a : Fin (J+1)} {rows : Fin N → PhysicalViews.Row k p r} (input : Inputs s (q.atLevel i) screen Q base a rows)
    (keep : ∀ x,30≤x → x<z.G1 → t.reals x=s.reals x) : Inputs t (q.atLevel i) screen Q base a rows := by
  have xlo := L.rotatedLo; have glo := L.noiseLo
  have xhi := q.rotEnd; have ghi := q.noiseEnd
  have rx := Nat.mul_le_mul_right (N*(p+p)) i.isLt
  have rg := Nat.mul_le_mul_right (N*(r+r)) i.isLt
  rw [Nat.succ_mul] at rx rg
  constructor
  · intro u a
    have e := rowEnd (a:=p+p) u
    exact (keep _ (by dsimp [x, Banks.atLevel]; omega) (by dsimp [x, Banks.atLevel]; omega)).trans (input.left u a)
  · intro u a
    have e := rowEnd (a:=p+p) u
    exact (keep _ (by dsimp [x, Banks.atLevel]; omega) (by dsimp [x, Banks.atLevel]; omega)).trans (input.right u a)
  · intro u a
    have e := rowEnd (a:=r+r) u
    exact (keep _ (by dsimp [g, Banks.atLevel]; omega) (by dsimp [g, Banks.atLevel]; omega)).trans (input.gaussian u a)
  · intro u a; have := rowEnd (a:=m) u; have := L.centersLo; have := q.centersEnd
    exact (keep _ (by dsimp [Banks.atLevel]; omega) (by dsimp [Banks.atLevel]; omega)).trans (input.center u a)
  · intro u; have := L.radiiLo; have := q.radiiEnd
    exact (keep _ (by dsimp [Banks.atLevel]; omega) (by dsimp [Banks.atLevel]; omega)).trans (input.radius u)
  · exact (keep _ L.limitLo q.limitEnd).trans input.threshold
  · exact (keep _ L.invLo q.invEnd).trans input.inverse
  · exact (keep _ L.gainLo q.gainEnd).trans input.jitter

end SeparatedGMM.MachineGridSingleFrame
