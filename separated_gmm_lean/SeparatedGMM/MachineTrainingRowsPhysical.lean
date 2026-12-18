import SeparatedGMM.MachineTrainingRows
import SeparatedGMM.MachineHaarPhysical

/-! Identify the training machine's input rows with the observed high-branch
decoder, at its actual offsets in the rotation cache and the Gaussian array. -/
noncomputable section
namespace SeparatedGMM.MachineTrainingRowsPhysical
open Machine MachineCompiler MachineSigns MachinePairStats PhysicalSplit TensorPhysicalArray MachinePhysicalOffsets
open MachineTrainingRowsPorts MachineTrainingRowsData
open MachineAffinePower (inVec)
variable {D obs k p r m H N levels tests phases J : ℕ}

def row (hk : 0<k) (l j u : ℕ) (X : ℕ→Point p) (gauss : ℕ→ℝ) (levels N tests r : ℕ) :
    PhysicalViews.Row k p r := HighPhysical.injectRow hk
  ((X (trainPoint k levels N tests l j u 0),X (trainPoint k levels N tests l j u 1)),
   fun a => gauss (perturbation p r levels N l j u a))

theorem layoutEq (hk : 0<k) (l : Fin phases) (j : Fin levels) (u : Fin N) (r tests : ℕ)
    (X : ℕ→Point p) (gauss : ℕ→ℝ) :
    let t := atOffset (HighPhysical.layout k p r levels N tests phases) X gauss 0 0
    (HighPhysical.inject hk (t.2 l)).1 j u=row hk l j u X gauss levels N tests r := by
  intro t
  dsimp only [t]
  rw [highBlock]
  rfl

structure MaskData (s : State) (L : Arena p r m H N) (screen : PhysicalMask.Mask m H)
    (base : ℝ) (a : Fin (J+1)) : Prop where
  center : MachineMask.centersAt s L.centers screen.c
  radii : reads s L.radii (TensorPhysicalArray.radii screen)
  limit : s.reals L.limit=pairLimit screen
  gain : s.reals L.gain=Real.sqrt (PhysicalGrid.variance screen:ℝ)
  inv : s.reals L.inv=(PhysicalEdge.grid base a)⁻¹

theorem inputs (s : State) (L : Arena p r m H N) (screen : PhysicalMask.Mask m H)
    (Q : Rotation p) (base : ℝ) (a : Fin (J+1)) (hk : 0<k) (l : Fin phases) (j : Fin levels)
    (X : ℕ→Point p) (gauss : ℕ→ℝ) (rot normal : ℕ)
    (xr : L.rotated=rot+(trainPoint k levels N tests l j 0 0)*p)
    (ng : L.noise=normal+perturbation p r levels N l j 0 0)
    (bank : ∀ (u : Fin N) (side : Fin 2),let idx := trainPoint k levels N tests l j u side
      inVec s (rot+idx*p) (rotated Q (X idx)))
    (gmem : ∀ i : Fin (highNormals p r phases levels N),s.reals (normal+i)=gauss i.val)
    (M : MaskData s L screen base a) :
    Inputs s L screen Q base a (fun u : Fin N => row hk l j u X gauss levels N tests r) := by
  refine ⟨?_,?_,?_,M.center,M.radii,M.limit,M.inv,M.gain⟩
  · intro u
    have eq : x L u=rot+trainPoint k levels N tests l j u 0*p := by
      unfold x; rw [xr]; unfold trainPoint; ring
    rw [eq]; exact bank u 0
  · intro u
    have eq : x L u+p=rot+trainPoint k levels N tests l j u 1*p := by
      unfold x; rw [xr]; unfold trainPoint; ring
    rw [eq]; exact bank u 1
  · intro u b
    let addr := perturbation p r levels N l j u b
    have lo := MachineTapeLayout.indexBound u b
    have je := Nat.mul_le_mul_right (N*(r+r)) j.isLt
    have le := Nat.mul_le_mul_right (levels*(N*(r+r))) l.isLt
    rw [Nat.succ_mul] at je le
    have bound : addr<highNormals p r phases levels N := by unfold addr perturbation highNormals; omega
    have ptr : g L u+b=normal+addr := by unfold g addr perturbation; rw [ng]; unfold perturbation; ring
    rw [ptr]; exact gmem ⟨addr,bound⟩

theorem execute (xs : List Bool) (tape : Tape D obs) (s : State) (L : Arena p r m H N)
    (screen : PhysicalMask.Mask m H) (Q : Rotation p) (hd : r+r+m≤p) (base : ℝ) (a : Fin (J+1))
    (hk : 0<k) (l : Fin phases) (j : Fin levels) (X : ℕ→Point p) (gauss : ℕ→ℝ) (rot normal : ℕ)
    (xr : L.rotated=rot+trainPoint k levels N tests l j 0 0*p) (ng : L.noise=normal+perturbation p r levels N l j 0 0)
    (bank : ∀ (u : Fin N) (side : Fin 2),let idx := trainPoint k levels N tests l j u side
      inVec s (rot+idx*p) (rotated Q (X idx)))
    (gmem : ∀ i : Fin (highNormals p r phases levels N),s.reals (normal+i)=gauss i.val)
    (M : MaskData s L screen base a) (ports : Fixed L s) :
    let t := atOffset (HighPhysical.layout k p r levels N tests phases) X gauss 0 0
    let views := fun u => PhysicalGrid.atScale screen Q hd base a ((HighPhysical.inject hk (t.2 l)).1 j u)
    ∃ v c,Executes xs tape MachineTrainingRows.code s v c ∧ c≤MachineTrainingRows.cap L ∧
      MachineTrainingBatch.Rows v L.tags L.plus L.minus views ∧
      (∀ z,MachineTrainingRows.Kept z → v.ints z=s.ints z) ∧
      (∀ z,30≤z → MachineTrainingRows.Outside L N z → v.reals z=s.reals z) ∧
      v.samples=s.samples ∧ v.coins=s.coins ∧ v.outputRev=s.outputRev := by
  intro t views
  have data := inputs s L screen Q base a hk l j X gauss rot normal xr ng bank gmem M
  obtain ⟨v,c,ex,cb,encoded,rest⟩ := MachineTrainingRows.execute xs tape s L screen Q hd base a _ ports data
  have eq : views=(fun u : Fin N => PhysicalGrid.atScale screen Q hd base a (row hk l j u X gauss levels N tests r)) :=
    funext fun u => congrArg (PhysicalGrid.atScale screen Q hd base a) (layoutEq hk l j u r tests X gauss)
  exact ⟨v,c,ex,cb,eq ▸ encoded,rest⟩

end SeparatedGMM.MachineTrainingRowsPhysical
