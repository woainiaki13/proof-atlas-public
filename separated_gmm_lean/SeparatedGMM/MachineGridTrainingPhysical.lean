import SeparatedGMM.MachineGridTraining
import SeparatedGMM.MachineTrainingRowsPhysical
import SeparatedGMM.MachinePhaseScales

/-! The graph model and every scale's recursive training tape for one decoded
phase packet. The same pair and Gaussian perturbation occur at all scales. -/
noncomputable section
namespace SeparatedGMM.MachineGridTrainingPhysical
open Machine MachineGroupGraph MachineGridTraining MachinePhysicalOffsets PhysicalSplit MachinePairStats
open TensorPhysicalArray
variable {p k r m H J n N T phases : ℕ}

def packet (X : ℕ→Point p) (g : ℕ→ℝ) (l : Fin phases) : HighPhysical.RawPacket p r n N T :=
  (atOffset (HighPhysical.layout k p r n N T phases) X g 0 0).2 l

def model (hk : 0<k) (Q : Rotation p) (shape : (r+r)+m≤p) (mask : PhysicalMask.Mask m H)
    (scale : ℝ) (schedule : RecursiveTraining.Schedule) (X : ℕ→Point p) (g : ℕ→ℝ) (l : Fin phases)
    (J n N T : ℕ) : Model p (PhysicalViews.Row k p r) where
  r := r
  m := m
  H := H
  J := J
  n := n
  N := N
  schedule := schedule
  read := PhysicalGrid.atScale mask Q shape (MachinePhaseScales.guarded scale)
  rotation := Q
  shape := shape
  mask := mask
  base := MachinePhaseScales.guarded scale
  pos := MachinePhaseScales.positive scale
  batch := (HighPhysical.inject hk (packet (k:=k) (n:=n) (N:=N) (T:=T) X g l)).1

theorem rows (hk : 0<k) (Q : Rotation p) (shape : r+r+m≤p) (mask : PhysicalMask.Mask m H)
    (scale : ℝ) (schedule : RecursiveTraining.Schedule) (X : ℕ→Point p) (g : ℕ→ℝ) (l : Fin phases)
    (a : Fin (J+1)) (j : Fin n) (u : Fin N) :
    let M := model hk Q shape mask scale schedule X g l J n N T
    GridTraining.readTape (M.read a) M.batch j u = PhysicalGrid.atScale mask Q shape (MachinePhaseScales.guarded scale) a
      (MachineTrainingRowsPhysical.row hk l j u X g n N T r) := by
  intro M
  exact congrArg (PhysicalGrid.atScale mask Q shape _ a)
    (MachineTrainingRowsPhysical.layoutEq hk l j u r T X g)

theorem fresh (X : ℕ→Point p) (g : ℕ→ℝ) (l : Fin phases) (i : Fin T) :
    (packet (k:=k) (r:=r) (n:=n) (N:=N) X g l).2 i=X (testPoint k n N T l i) := by
  unfold packet; rw [highBlock]

/-- The fresh panel and the training packet are two distinct intervals of
the observed arrays. This realizes the model's panel after rotation. -/
theorem panelData (Q : Rotation p) (s : State) (rot : ℕ) (X : ℕ→Point p) (g : ℕ→ℝ)
    (l : Fin phases) (bank : ∀ i : Fin T, reads s (rot+testPoint k n N T l i*p) (rotated Q (X (testPoint k n N T l i)))) :
    ∀ i : Fin T, reads s ((rot+testPoint k n N T l 0*p)+i.val*p)
      (rotated Q ((packet (k:=k) (r:=r) (n:=n) (N:=N) X g l).2 i)) := by
  intro i
  rw [fresh,show testPoint k n N T l i=testPoint k n N T l 0+i by unfold testPoint; omega] at *
  convert bank i using 1
  unfold testPoint
  ring

end SeparatedGMM.MachineGridTrainingPhysical
