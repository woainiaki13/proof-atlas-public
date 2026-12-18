import SeparatedGMM.MachinePhaseModelCoordinates
import SeparatedGMM.MachinePhaseTrainerData
import SeparatedGMM.MachinePhaseLayoutPhysical
import SeparatedGMM.MachineBandEnvironment
import SeparatedGMM.MachineOuterResources

/-! Immutable numerical and physical inputs of the high phase countdown.
All array coordinates are facts about the single prepared reference state. -/
noncomputable section
namespace SeparatedGMM.MachineConcretePhase
open Machine MachineOuterResources MachineBandEnvironment MachineObservedPhases MachinePhysicalOffsets
open MachinePhaseTrainer PhaseRecovery
open MachineAffinePower (inVec)

abbrev Plan (u : Input) (h : ProjectedCoarse.high (p u) u.s u.R) := ProjectedCoarse.design u.hk u.ks u.hr h
def count (u : Input) (h : ProjectedCoarse.high (p u) u.s u.R) :=
  let a := Plan u h
  highRaw u.k a.L a.n a.N a.T
def normals (u : Input) (h : ProjectedCoarse.high (p u) u.s u.R) :=
  let a := Plan u h
  highNormals (p u) a.r a.L a.n a.N
def reader (u : Input) (h : ProjectedCoarse.high (p u) u.s u.R) (X : ℕ → Point (p u)) (g : ℕ → ℝ) :=
  let a := Plan u h
  let t := MachinePhaseModel.tape a X g
  SeededBands.reader (J:=a.J) a.C t.1 (fun j=>HighPhysical.inject (k:=u.k) (by have :=u.hk;omega) (t.2 j)) (a.first t.1)

structure Source (u : Input) (h : ProjectedCoarse.high (p u) u.s u.R) (b : ℕ)
    (X : ℕ → Point (p u)) (g : ℕ → ℝ) (ref : State) : Type where
  lo : 32 ≤ b
  header : MachineBandPreparation.Header (R:=u.R) ref b (ref.ints 1244) (z u)
    (show 0 < u.k by have := u.hk;omega) (fun i=>X i.val)
  pub : MachineBandPreparation.Public ref (p u) u.k u.s u.R (z u) (count u h)
  last : ref.ints 1043=(Plan u h).L-1
  grid : ref.ints 1044=(Plan u h).J
  rawLo : 30 ≤ ref.ints 1244
  rotLo : 30 ≤ ref.ints 1246
  normalLo : 30 ≤ ref.ints 1241
  rawEnd : ref.ints 1244+count u h*p u ≤ b
  rotEnd : ref.ints 1246+count u h*p u ≤ b
  normalEnd : ref.ints 1241+normals u h ≤ b
  raw : ∀ i : Fin (count u h),inVec ref (ref.ints 1244+i.val*p u) (X i)
  rotated : ∀ i : Fin (count u h),inVec ref (ref.ints 1246+i.val*p u)
    (TensorPhysicalArray.rotated (HaarGS.fromTape (p u) (fun j=>g j.val)) (X i))
  normal : ∀ i : Fin (normals u h),ref.reals (ref.ints 1241+i.val)=g i.val
  haar : MachineHaarCache.Layout (p u)
  haarPorts : MachineHaarCache.Ports haar ref
  qrLo : 30 ≤ haar.rotation
  zeroLo : 30 ≤ haar.origin
  qrEnd : haar.rotation+p u*p u ≤ b
  zeroEnd : haar.origin+p u ≤ b
  qr : MachineHaarCache.QR ref haar (fun j=>g j.val)
  zero : inVec ref haar.origin (0 : Point (p u))

def context (u : Input) (hi : ProjectedCoarse.high (p u) u.s u.R) (b : ℕ) (X : ℕ → Point (p u))
    (g : ℕ → ℝ) (ref : State) (j : Fin (Plan u hi).L) (F : List (Estimate (Vec (p u)))) : Context u.k (p u) :=
  ⟨Plan u hi,by have := u.hk;omega,j,F,X,g,b+16,ref.ints 1246,ref.ints 1244,ref.ints 1241⟩

variable {u : Input} {hi : ProjectedCoarse.high (p u) u.s u.R} {b : ℕ} {X : ℕ → Point (p u)} {g : ℕ → ℝ} {ref s : State}

theorem Source.valid (src : Source u hi b X g ref) (j : Fin (Plan u hi).L) (F : List (Estimate (Vec (p u))))
    (size : F.length ≤ (Plan u hi).L*(Plan u hi).T) :
    MachinePhaseLayout.Valid (context u hi b X g ref j F).sizes := by
  let x := context u hi b X g ref j F
  have e := x.last
  have a : x.sizes.last+1=(Plan u hi).L := e
  have tr := src.rotEnd
  have rr := src.rawEnd
  have nr := src.normalEnd
  dsimp only [count,normals] at tr rr nr
  refine ⟨?_,?_,by change 30 ≤ b+16;have := src.lo;omega,src.rawLo,src.rotLo,src.normalLo,?_,?_,?_⟩
  · change j.val < x.sizes.last+1;rw [a];exact j.isLt
  · change F.length ≤ (x.sizes.last+1)*(Plan u hi).T; rwa [a]
  · change ref.ints 1244+highRaw u.k (x.sizes.last+1) (Plan u hi).n (Plan u hi).N (Plan u hi).T*p u ≤ b+16
    rw [a]; exact rr.trans (by omega)
  · change ref.ints 1246+highRaw u.k (x.sizes.last+1) (Plan u hi).n (Plan u hi).N (Plan u hi).T*p u ≤ b+16
    rw [a]; exact tr.trans (by omega)
  · change ref.ints 1241+highNormals (p u) (Plan u hi).r (x.sizes.last+1) (Plan u hi).n (Plan u hi).N ≤ b+16
    rw [a]; exact nr.trans (by omega)

theorem Source.cache (src : Source u hi b X g ref) (j : Fin (Plan u hi).L) (F : List (Estimate (Vec (p u))))
    (mem : Memory b ref s) : Cache (context u hi b X g ref j F) s := by
  let x := context u hi b X g ref j F
  have rr := src.rotEnd
  have nr := src.normalEnd
  constructor
  · intro i a
    have idx := MachineTapeLayout.indexBound i a
    have eq := MachinePhaseModel.rotation u.hk u.ks u.hr hi X g j F
    change s.reals (ref.ints 1246+i.val*p u+a.val)=(TensorPhysicalArray.rotated x.model.rotation (X i.val)) a
    rw [show x.model.rotation=HaarGS.fromTape (p u) (fun j=>g j.val) from eq]
    have end_ : i.val*p u+a.val<count u hi*p u := idx
    exact (mem.cells _ (by have := src.rotLo;omega) (by omega) (by omega)).trans (src.rotated i a)
  · intro i
    have lt : i.val<normals u hi := i.isLt
    exact (mem.cells (ref.ints 1241+i.val) (by have := src.normalLo;omega) (by omega) (by omega)).trans (src.normal i)

theorem Source.orig (src : Source u hi b X g ref) (j : Fin (Plan u hi).L) (F : List (Estimate (Vec (p u))))
    (mem : Memory b ref s) :
    let x := context u hi b X g ref j F
    ∀ i : Fin x.design.T,MachinePairStats.reads s (x.plan.unrotated+i.val*p u) (x.fresh i) := by
  intro x i a
  let idx := testPoint u.k x.design.n x.design.N x.design.T j i
  have lt : idx<count u hi := MachineHaarPhysical.testBound u.k j i
  have row : x.plan.unrotated+i.val*p u=ref.ints 1244+idx*p u := by
    change ref.ints 1244+((6800*u.k+j.val*(x.design.n*(x.design.N*2)+x.design.T)+x.design.n*(x.design.N*2))*p u)+i.val*p u=_
    unfold idx testPoint;ring
  rw [row]
  have end_ := MachineTapeLayout.indexBound (⟨idx,lt⟩:Fin (count u hi)) a
  change idx*p u+a.val<count u hi*p u at end_
  have re := src.rawEnd
  exact (mem.cells _ (by have := src.rawLo;omega) (by omega) (by omega)).trans (src.raw ⟨idx,lt⟩ a)

end SeparatedGMM.MachineConcretePhase
