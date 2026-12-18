import SeparatedGMM.MachinePhaseModelHistory

/-! Coordinate identities consumed by the Haar, training and fresh-panel
machines for the specific public design. -/
noncomputable section
namespace SeparatedGMM.MachinePhaseModel
open MachinePhysicalOffsets PhaseRecovery
variable {k p s R : ℕ}

theorem packetRows (A : HighPhysical.Design k p) (hk : 0 < k) (X : ℕ → Point p) (g : ℕ → ℝ) (j : Fin A.L)
    (F : List (Estimate (Vec p))) (l : Fin A.n) (u : Fin A.N) :
    (model A hk X g j F).batch l u=MachineTrainingRowsPhysical.row hk j l u X g A.n A.N A.T A.r :=
  MachineTrainingRowsPhysical.layoutEq hk j l u A.r A.T X g

theorem seed (A : HighPhysical.Design k p) (X : ℕ → Point p) (g : ℕ → ℝ) :
    (tape A X g).1 = ((fun i => X i.val),(fun i => g i.val)) := by
  unfold tape; rw [highBlock]

theorem rotation (hk : 3 ≤ k) (ks : k ≤ s) (hr : 1 ≤ R) (high : ProjectedCoarse.high p s R)
    (X : ℕ → Point p) (g : ℕ → ℝ) (j : Fin (ProjectedCoarse.design hk ks hr high).L)
    (F : List (Estimate (Vec p))) :
    let A := ProjectedCoarse.design hk ks hr high
    (model A (by omega) X g j F).rotation=HaarGS.fromTape p (fun i => g i.val) := by
  intro A
  change SeededPhysical.seedQ (tape A X g).1 j=_
  rw [seed];rfl

theorem observedBand (hk : 3 ≤ k) (ks : k ≤ s) (hr : 1 ≤ R) (high : ProjectedCoarse.high p s R)
    (X : ℕ → Point p) (g : ℕ → ℝ) (j : Fin (ProjectedCoarse.design hk ks hr high).L) :
    let A := ProjectedCoarse.design hk ks hr high
    band A X g j=SavedPhase.band (GlobalBands.first k p R (by omega) (fun i=>X i.val))
      (PhaseBudget.relative p (ProjectedCoarse.z s R)) j := by
  intro A
  unfold band;rw [seed];rfl

/-- The exact saved-record model supplies its own batched physical-view inputs
from the cached rotations and the unlabelled Gaussian tape. -/
theorem inputs (A : HighPhysical.Design k p) (hk : 0 < k) (X : ℕ → Point p) (g : ℕ → ℝ) (j : Fin A.L)
    (F : List (Estimate (Vec p))) (l : Fin A.n) (a : Fin (A.J+1))
    (s₀ : Machine.State) (L : MachineTrainingRowsPorts.Arena p A.r A.m F.length A.N) (rot normal : ℕ)
    (xr : L.rotated=rot+trainPoint k A.n A.N A.T j l 0 0*p)
    (ng : L.noise=normal+perturbation p A.r A.n A.N j l 0 0)
    (read : ∀ (u : Fin A.N) (side : Fin 2),let idx := trainPoint k A.n A.N A.T j l u side
      MachineAffinePower.inVec s₀ (rot+idx*p) (TensorPhysicalArray.rotated (model A hk X g j F).rotation (X idx)))
    (gmem : ∀ i : Fin (highNormals p A.r A.L A.n A.N),s₀.reals (normal+i)=g i.val)
    (stored : MachineTrainingRowsPhysical.MaskData s₀ L (model A hk X g j F).mask (model A hk X g j F).base a) :
    let M := model A hk X g j F
    MachineTrainingRowsData.Inputs s₀ L M.mask M.rotation M.base a (M.batch l) := by
  intro M
  have data_ := MachineTrainingRowsPhysical.inputs s₀ L M.mask M.rotation M.base a hk j l X g rot normal
    xr ng read gmem stored
  have eq : M.batch l=(fun u : Fin A.N=>MachineTrainingRowsPhysical.row hk j l u X g A.n A.N A.T A.r) :=
    funext (packetRows A hk X g j F l)
  exact eq ▸ data_

end SeparatedGMM.MachinePhaseModel
