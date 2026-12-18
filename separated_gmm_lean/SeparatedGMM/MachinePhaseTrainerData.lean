import SeparatedGMM.MachinePhaseModel
import SeparatedGMM.MachinePhaseLayoutGeometry
import SeparatedGMM.MachineSavedMaskBank

/-! Observable data and canonical dimensions of the compiled pre-graph phase.
All source arrays refer to the same decoded mixture observations and normal
tape, at the addresses provided by the runtime header. -/
noncomputable section
namespace SeparatedGMM.MachinePhaseTrainer
open Machine MachinePhaseLayout MachineGroupGraph MachinePhysicalOffsets PhysicalSplit TensorPhysicalArray PhaseRecovery
open MachineAffinePower (inVec)

structure Context (k p : ℕ) where
  design : HighPhysical.Design k p
  positive : 0<k
  phase : Fin design.L
  saved : List (Estimate (Vec p))
  points : ℕ → Point p
  gauss : ℕ → ℝ
  past : ℕ
  rot : ℕ
  raw : ℕ
  normal : ℕ

namespace Context
variable {k p : ℕ}
def sizes (x : Context k p) : Sizes ℕ :=
  let A := x.design
  ⟨k,p,A.r,A.m,A.n,A.N,A.T,A.J,A.L-1,A.C.c.width,A.C.c.sweeps,x.phase,x.saved.length,x.past,x.rot,x.raw,x.normal⟩
def plan (x : Context k p) := MachinePhaseLayout.layout x.sizes
def model (x : Context k p) := MachinePhaseModel.model x.design x.positive x.points x.gauss x.phase x.saved
def rotation (x : Context k p) := x.design.C.Q (MachinePhaseModel.tape x.design x.points x.gauss).1 x.phase
def band (x : Context k p) := MachinePhaseModel.band x.design x.points x.gauss x.phase
def fresh (x : Context k p) (i : Fin x.design.T) := x.points (testPoint k x.design.n x.design.N x.design.T x.phase i)
@[reducible] def sizesEq (x : Context k p) : modelSizes x.model x.design.T x.sizes := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
def graph (x : Context k p) (v : Valid x.sizes) := MachinePhaseLayout.graph x.model x.sizes v x.sizesEq
theorem last (x : Context k p) : x.sizes.last+1=x.design.L := by
  have := x.phase.isLt; change x.design.L-1+1=x.design.L; omega
end Context

structure Cache {k p} (x : Context k p) (s : State) : Prop where
  rotated : ∀ i : Fin (highRaw k x.design.L x.design.n x.design.N x.design.T),
    inVec s (x.rot+i.val*p) (TensorPhysicalArray.rotated x.rotation (x.points i))
  normal : ∀ i : Fin (highNormals p x.design.r x.design.L x.design.n x.design.N),s.reals (x.normal+i)=x.gauss i

theorem Cache.carry {k p s t} {x : Context k p} (v : Valid x.sizes) (c : Cache x s)
    (same : ∀ i, 30 ≤ i → i < x.past → t.reals i=s.reals i) : Cache x t := by
  have lo : 30≤x.rot := v.rotLo
  have no : 30≤x.normal := v.normalLo
  have rh := v.rotEnd; have nh := v.normalEnd
  rw [x.last] at rh nh
  change x.rot+highRaw k x.design.L x.design.n x.design.N x.design.T*p≤x.past at rh
  change x.normal+highNormals p x.design.r x.design.L x.design.n x.design.N≤x.past at nh
  constructor
  · intro i j
    have lim := MachineTapeLayout.indexBound i j
    exact (same _ (by omega) (by omega)).trans (c.rotated i j)
  · intro i; exact (same _ (by omega) (by have := i.isLt; omega)).trans (c.normal i)

theorem Cache.panel {k p s} {x : Context k p} (v : Valid x.sizes) (cache : Cache x s) :
    ∀ i : Fin x.design.T,MachinePairStats.reads s ((x.graph v).panel+i.val*p)
      (TensorPhysicalArray.rotated x.model.rotation (x.fresh i)) := by
  intro i j
  have h := cache.rotated ⟨_,MachineHaarPhysical.testBound (n:=x.design.n) (N:=x.design.N) k x.phase i⟩ j
  change s.reals (x.plan.panel+i.val*p+j.val)=_
  have pp : x.plan.panel+i.val*p=x.rot+testPoint k x.design.n x.design.N x.design.T x.phase i*p := by
    change x.rot+((6800*k+x.phase.val*(x.design.n*(x.design.N*2)+x.design.T)+x.design.n*(x.design.N*2))*p)+i.val*p=_
    unfold testPoint; ring
  rw [pp]; exact h

structure Mask {k p} (x : Context k p) (s : State) : Prop where
  centers : MachineMask.centersAt s x.plan.centers x.model.mask.c
  radii : MachinePairStats.reads s x.plan.radii (TensorPhysicalArray.radii x.model.mask)
  limit : s.reals (x.plan.scalar+2)=pairLimit x.model.mask
  norm : s.reals (x.plan.scalar+3)=PhysicalEdge.normCut x.model.mask.b p x.design.n
  gain : s.reals (x.plan.scalar+4)=Real.sqrt (PhysicalGrid.variance x.model.mask:ℝ)

theorem Mask.carry {k p s t} {x : Context k p} (v : Valid x.sizes) (m : Mask x s)
    (same : ∀ i, 30 ≤ i → i < x.plan.cutoffs → t.reals i=s.reals i) : Mask x t := by
  have b := maskBounds x.sizes v
  change MaskBounds x.sizes x.plan at b
  have end_ := b.centers; have radius := b.radii; have start := b.scalars; have next := b.unpack
  have first := b.unpack; have second := b.radii; have third := b.radii; have fourth := b.centers
  have final_ := b.transposed
  have cut := b.thresholds
  constructor
  · intro i j
    have lim := MachineTapeLayout.indexBound i j
    change i.val*x.sizes.m+j.val<x.sizes.H*x.sizes.m at lim
    exact (same (x.plan.centers+i.val*x.sizes.m+j.val) (by omega) (by omega)).trans (m.centers i j)
  · intro i
    have idx : i.val<x.sizes.H := i.isLt
    exact (same _ (by omega) (by omega)).trans (m.radii i)
  · exact (same _ (by omega) (by omega)).trans m.limit
  · exact (same _ (by omega) (by omega)).trans m.norm
  · exact (same _ (by omega) (by omega)).trans m.gain

theorem facts {k p s} {x : Context k p} (valid : Valid x.sizes) (m : Mask x s) (c : Cache x s) :
    MachineGridTraining.Stored (x.graph valid) x.fresh s := ⟨c.panel valid,m.centers,m.radii,m.limit,m.norm⟩
end SeparatedGMM.MachinePhaseTrainer
