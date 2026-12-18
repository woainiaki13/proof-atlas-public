import SeparatedGMM.MachineScaleTraining

/-! The learned coefficient slabs belong to the exact high-branch decoder at
its source offsets in the normal tape and rotation cache. -/
noncomputable section
namespace SeparatedGMM.MachineScalePhysical
open Machine MachineCompiler MachineTrainingRowsPorts MachineTrainingRowsData MachineTrainingRowsPhysical
open MachineScaleControl MachineScaleTraining MachineTrainingStage RecursiveTraining TensorPacked MachineTensorNetwork
open PhysicalSplit MachinePhysicalOffsets TensorPhysicalArray MachinePairStats
open MachineAffinePower (inVec)

theorem execute {d obs p r m H N n k J phases tests} (xs : List Bool) (tape : Tape d obs) (s : Machine.State)
    (L : Arena p r m H N) (z : Layout) (c : Schedule) (b : Banks L z n (c.width+1))
    (screen : PhysicalMask.Mask m H) (Q : Rotation p) (hd : r+r+m≤p) (base : ℝ) (scale : Fin (J+1))
    (hk : 0<k) (l : Fin phases) (X : ℕ→Point p) (gauss : ℕ→ℝ) (rot normal : ℕ)
    (xr : L.rotated=rot+trainPoint k n N tests l 0 0 0*p) (ng : L.noise=normal+perturbation p r n N l 0 0 0)
    (rs : rowStatic L s) (ss : stageStatic z r N c.width c.sweeps s)
    (rxp : s.ints 1800=L.rotated) (rgp : s.ints 1801=L.noise) (ip : s.ints 2006=L.inv)
    (cp : s.ints 2005=z.C) (np : s.ints 1030=n)
    (mem : ∀ i : Fin n, ∀ h≤c.width+1,Memory z r h (c.width+1) i.val N)
    (bank : ∀ (i : Fin n) (u : Fin N) (side : Fin 2), let j := trainPoint k n N tests l i u side
      inVec s (rot+j*p) (rotated Q (X j)))
    (gm : ∀ i : Fin (highNormals p r phases n N),s.reals (normal+i)=gauss i.val)
    (mask : MaskData s L screen base scale)
    (hv : s.reals z.H=c.clip) (iv : s.reals z.I=(N:ℝ)⁻¹) (tv : s.reals z.θ=c.threshold) (hn : 0≤c.clip) :
    let raw := atOffset (HighPhysical.layout k p r n N tests phases) X gauss 0 0
    let v := fun i u => PhysicalGrid.atScale screen Q hd base scale ((HighPhysical.inject hk (raw.2 l)).1 i u)
    ∃ t k,Executes xs tape MachineScaleTraining.code s t k ∧ k≤MachineScaleTraining.cost c b ∧
      Matrices t z.C (trained c v) ∧ t.ints 1601=(RecursiveTraining.run c n v).1 ∧ MachineScaleTraining.Frame s t L z n (c.width+1) := by
  intro raw v
  let rows := fun (i : Fin n) (u : Fin N) => row hk l i u X gauss n N tests r
  have inp (i : Fin n) : Inputs s (b.atLevel i) screen Q base scale (rows i) := by
    apply MachineTrainingRowsPhysical.inputs s (b.atLevel i) screen Q base scale hk l i X gauss rot normal
    · change L.rotated+i.val*(N*(p+p))=_; rw [xr]; unfold trainPoint; ring
    · change L.noise+i.val*(N*(r+r))=_; rw [ng]; unfold perturbation; ring
    · exact bank i
    · exact gm
    · exact ⟨mask.center,mask.radii,mask.limit,mask.gain,mask.inv⟩
  have eq : v=(fun i u => PhysicalGrid.atScale screen Q hd base scale (rows i u)) := by
    funext i u
    exact congrArg (PhysicalGrid.atScale screen Q hd base scale) (layoutEq hk l i u r tests X gauss)
  rw [eq]
  exact MachineScaleTraining.execute xs tape s L z c b screen Q hd base scale rows rs ss rxp rgp ip cp np mem inp hv iv tv hn

end SeparatedGMM.MachineScalePhysical
