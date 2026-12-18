import SeparatedGMM.MachineGridTrainingSource

/-! End-to-end dyadic training on a decoded high-dimensional phase packet.
Only actual source arrays, scalar values and public integer registers occur
in the precondition. No recursive training execution is supplied. -/
noncomputable section
namespace SeparatedGMM.MachineGridPhase
open Machine MachineCompiler MachineSigns MachinePhaseLayout MachineGridTrainingFamily MachineGridTrainingSource
open MachineGroupGraph MachinePhysicalOffsets PhysicalSplit RecursiveTraining

def code := MachineGridTraining.code MachineGridSavedScale.code

def phaseModel (a : Sizes ℕ) (v : Valid a) (hk : 0<a.k) (Q : Rotation a.p)
    (shape : a.r+a.r+a.m≤a.p) (mask : PhysicalMask.Mask a.m a.H) (base : ℝ) (hp : 0<base) (c : Schedule)
    (raw : ℕ→Point a.p) (gauss : ℕ→ℝ) :=
  MachineGridOneScale.model Q shape mask base hp c (phaseRows a v hk raw gauss) a.J

@[reducible] def shapeEq (a : Sizes ℕ) (v : Valid a) (hk : 0<a.k) (Q : Rotation a.p) (shape : a.r+a.r+a.m≤a.p)
    (mask : PhysicalMask.Mask a.m a.H) (base : ℝ) (hp : 0<base) (c : Schedule) (wc : c.width=a.M)
    (raw : ℕ→Point a.p) (gauss : ℕ→ℝ) :
    modelSizes (phaseModel a v hk Q shape mask base hp c raw gauss) a.T a :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,wc.symm,rfl⟩

def cost (a : Sizes ℕ) (v : Valid a) (hn : 0<a.levels) (c : Schedule) (wc : c.width=a.M) :=
  MachineGridTraining.cost a.levels (a.J+1) (layout a).stride (MachineGridOneScale.cap (family a v hn c wc))

theorem execute {d obs} (xs : List Bool) (tape : Tape d obs) (s : State) (a : Sizes ℕ) (v : Valid a)
    (hk : 0<a.k) (hn : 0<a.levels) (c : Schedule) (wc : c.width=a.M) (ws : c.sweeps=a.sweeps) (clip : 0≤c.clip)
    (Q : Rotation a.p) (shape : a.r+a.r+a.m≤a.p) (mask : PhysicalMask.Mask a.m a.H) (base : ℝ) (hp : 0<base)
    (raw : ℕ→Point a.p) (gauss : ℕ→ℝ) (facts : Facts a s Q mask raw gauss c) (ports : Ports.Bound a s)
    (depth : s.ints 1030=a.levels) (lo : 30≤s.ints 1083) (before : s.ints 1083<(layout a).cutoffs)
    (bp : realReg s 1083=base) :
    let M := phaseModel a v hk Q shape mask base hp c raw gauss
    let L := graph M a v (shapeEq a v hk Q shape mask base hp c wc raw gauss)
    let Y := fun i : Fin a.T=>raw (testPoint a.k a.levels a.N a.T (phase a v) i)
    ∃ t f, Executes xs tape code s t f ∧ f≤cost a v hn c wc ∧ Registers L t ∧ Bank L Y t ∧
      MachineGridTraining.Frame s t (layout a).cutoffs := by
  intro M L Y
  let F := family a v hn c wc
  let rows_ := phaseRows a v hk raw gauss
  let sz := shapeEq a v hk Q shape mask base hp c wc raw gauss
  have store : MachineGridTraining.Stored L Y s := by
    refine ⟨?_,facts.centers,facts.radii,facts.limit,facts.norm⟩
    intro i
    let idx := testPoint a.k a.levels a.N a.T (phase a v) i
    have eq : L.panel+i.val*a.p=a.rot+idx*a.p := by
      change (layout a).panel+i.val*a.p=a.rot+idx*a.p
      dsimp [layout,idx,testPoint,phase]; ring
    rw [eq]
    exact facts.rotation ⟨idx,MachineHaarPhysical.testBound a.k (phase a v) i⟩
  have geo := grids M a v sz
  have single := MachineGridOneScale.single xs tape F Q shape mask base hp rows_ clip
  have st : MachineGridBankLoop.Stable (MachineGridOneScale.Ready F Q mask base rows_) := MachineGridOneScale.stable (k:=a.k) (Q:=Q) (mask:=mask) (base:=base) (rows:=rows_) F
  have result := MachineGridTraining.execute xs tape s M L Y (graphPorts M a v sz ports) store geo
    lo before bp MachineGridSavedScale.code (MachineGridOneScale.cap F) _ st
    (fun t fr iv=>ready a v hk hn c wc ws s t Q mask raw gauss base facts ports depth fr iv) single
  have stride : M.stride=(layout a).stride := by
    change MachineScoreGrid.stride (c.width+1) a.r a.levels=(layout a).stride
    rw [wc]; rfl
  simpa only [cost,←stride] using result

end SeparatedGMM.MachineGridPhase
