import SeparatedGMM.MachineAffineLowRAMPlan
import SeparatedGMM.MachineAffineGlobalFitLayout
import SeparatedGMM.MachinePhysicalOffsets

/-! Identify the exact raw stage rows of the shared prefix in memory, and verify
the layout of the low continuation after the global affine fit allocation. -/
namespace SeparatedGMM.MachineAffineLowRAMInput
open Machine MachineAffineLowRAMPlan MachineAffineGlobalFit MachinePhysicalOffsets ProjectedCoarse

/-- Coordinates of the stage panel in the original decoded prefix, for either global branch. -/
theorem stageRow {d k sc R : ℕ} (A : ProjectedCoarse.Stage k (min d k)) (s : State) (i : Fin A.raw) (j : Fin d) :
    let L := FullInitialization.prefixLayout k d sc R A
    let N := AffineSampling.sampleSize k d sc R
    (MachinePhysicalInput.readBank L s).2.1 i j = s.reals (30+L.scalars+(N+i.val)*d+j.val) := by
  intro L N
  rw [bankAt]
  change ((atOffset (PhysicalLayout.pair (IdealPlane.layout k d sc R) (FullInitialization.batch d A)) _ _ 0 0).2.1 i j)=_
  rw [pairAt]
  simp [atOffset,FullInitialization.batch,PhysicalLayout.pair,PhysicalLayout.draws,IdealPlane.layout,
    PhysicalLayout.array,PhysicalLayout.normals,TapeLayout.split,N]

/-- The dependency on physical memory addresses disappears when the five public
parameters and the cache/fit size fields are supplied by the common prefix reader. -/
def arguments (d k sc R t raw normals : ℕ) : Vars :=
  let N := AffineSampling.sampleSize k d sc R
  ![d,k,sc,R,t,raw,normals,min d k,meanBase d raw normals N,basisBase d k raw normals N,
    tailBase d k raw normals N]

theorem safe {d k sc R t raw normals} (hd : 0<d) (hs : 0<sc) (hr : 0<R)
    (room : AffineSampling.sampleSize k d sc R+LowInitializer.sampleCount k (min d k) sc≤raw) :
    Safe (arguments d k sc R t raw normals) := by
  let N := AffineSampling.sampleSize k d sc R
  let M := LowInitializer.sampleCount k (min d k) sc
  let v := arguments d k sc R t raw normals
  have dd : v 0=d := rfl
  have rank : v 7=min d k := rfl
  have n : empirical.eval v=N := empiricalEq v
  have m : lowQ.eval v=M := lowQEq v
  have den : 0<AffineSampling.toleranceDen sc R := by unfold AffineSampling.toleranceDen; positivity
  have gr : 1000≤AffineSampling.groupSize k d sc R := calc
    _ ≤ 1000*(1+k+k*d*(d+3)) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos den 2)
  have nlo : 1000≤N := gr.trans (Nat.le_mul_of_pos_left _ (by positivity : 0<2*sc))
  have sp := nlo.trans (Nat.le_mul_of_pos_left _ hd)
  have o : 128≤v 8 := by change 128≤meanBase d raw normals N; unfold meanBase; omega
  have ob : v 8+d≤v 9 := by
    change meanBase d raw normals N+d≤basisBase d k raw normals N
    dsimp [basisBase,poweredBase,tempBase,seedWork,matrixBase]; omega
  have bt : v 9+k*d=v 10 := rfl
  have r : src v=30+normals+N*d := by change 30+normals+empirical.eval v*d=_; rw [n]
  have extra : 30+normals+raw*d≤v 8 := Nat.le_add_right _ _
  have ro : (N+M)*d≤raw*d := Nat.mul_le_mul_right d room
  rw [Nat.add_mul] at ro
  have wk := Nat.mul_le_mul_right d (Nat.min_le_right d k)
  change Safe v
  exact ⟨o,by omega,by omega,by rw [r,m,dd]; omega,by rw [dd]; omega,by rw [rank,dd]; omega,
    by rw [m]; dsimp [M,LowInitializer.sampleCount,LowInitializer.threshold]; positivity⟩
end SeparatedGMM.MachineAffineLowRAMInput
