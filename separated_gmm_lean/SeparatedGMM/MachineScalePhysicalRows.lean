import SeparatedGMM.MachineTrainingRowsArena
import SeparatedGMM.MachineTrainingRowsPhysical

/-! Discharge all row inputs of the full scale recursion from one physical
Haar-rotated bank and its matching Gaussian array. A single mask belongs to
the phase, and distinct levels use disjoint, advancing training packets. -/
noncomputable section
namespace SeparatedGMM.MachineScalePhysicalRows
open Machine MachineTrainingRowsPorts MachineTrainingRowsData MachineTrainingRowsPhysical MachineTrainingRowsArena
  TensorPhysicalArray PhysicalSplit MachinePhysicalOffsets
open MachineAffinePower (inVec)
variable {p r m H N n K k J phases tests : ℕ}

theorem inputs (s : State) (L : Heap k p r m H phases n N tests)
    (screen : PhysicalMask.Mask m H) (Q : Rotation p) (base : ℝ) (a : Fin (J+1))
    (hk : 0 < k) (phase : Fin phases) (raw : ℕ → Point p) (gauss : ℕ → ℝ)
    (read : ∀ (lvl : Fin n) (u : Fin N) (side : Fin 2),let idx := trainPoint k n N tests phase lvl u side
      inVec s (L.rot+idx*p) (rotated Q (raw idx)))
    (gmem : ∀ i : Fin (highNormals p r phases n N),s.reals (L.normals+i)=gauss i.val)
    (center : MachineMask.centersAt s L.centers screen.c) (radius : MachinePairStats.reads s L.radii (TensorPhysicalArray.radii screen))
    (limit : s.reals L.limit=pairLimit screen) (gain : s.reals L.gain=Real.sqrt (PhysicalGrid.variance screen:ℝ))
    (inverse : s.reals L.inv=(PhysicalEdge.grid base a)⁻¹) :
    let rows := (HighPhysical.inject hk ((atOffset (HighPhysical.layout k p r n N tests phases) raw gauss 0 0).2 phase)).1
    ∀ i : Fin n,Inputs s (atLevel L phase i) screen Q base a (rows i) := by
  intro rows i
  have M : MaskData s (atLevel L phase i) screen base a := ⟨center,radius,limit,gain,inverse⟩
  have data_ := MachineTrainingRowsPhysical.inputs s (atLevel L phase i) screen Q base a hk phase i raw gauss L.rot L.normals
    rfl rfl (read i) gmem M
  have eq : rows i=(fun u : Fin N => row hk phase i u raw gauss n N tests r) :=
    funext (fun u=>MachineTrainingRowsPhysical.layoutEq hk phase i u r tests raw gauss)
  exact eq ▸ data_

end SeparatedGMM.MachineScalePhysicalRows
