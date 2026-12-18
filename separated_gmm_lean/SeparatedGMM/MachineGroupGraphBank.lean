import SeparatedGMM.MachineGroupGraphSignal
import SeparatedGMM.MachineAnnulusAdjacency

/-! Runtime ports and memory geometry for graph construction with a trained
grid. All immutable observations and learned parameters precede the signal and
tensor scratch. The new adjacency table follows those immutable inputs. -/
noncomputable section
namespace SeparatedGMM.MachineGroupGraph
open Machine MachineCompiler MachineInput MachineOutput MachineGaussianBatch
open TensorPhysicalArray PhysicalSplit MachinePairStats MachineTensorNetwork MachineTensorScore MachineScoreGrid
open RecursiveTraining Training Capture TensorPacked

structure Model (d : ℕ) (X : Type*) where
  r : ℕ
  m : ℕ
  H : ℕ
  J : ℕ
  n : ℕ
  N : ℕ
  schedule : Schedule
  read : Fin (J+1) → X → TrainingViews.View r
  rotation : Rotation d
  shape : (r+r)+m≤d
  mask : PhysicalMask.Mask m H
  base : ℝ
  pos : 0<base
  batch : GridTraining.Tape X n N

def Model.test {d X} (M : Model d X) :=
  GridTraining.test M.schedule M.read M.rotation M.shape M.mask M.base M.batch

def Model.width {d X} (M : Model d X) := M.schedule.width+1
def Model.stride {d X} (M : Model d X) := MachineScoreGrid.stride M.width M.r M.n

structure Layout {d X} (M : Model d X) (T : ℕ) where
  panel : ℕ
  adjacency : ℕ
  centers : ℕ
  radii : ℕ
  limit : ℕ
  norm : ℕ
  signal : ℕ
  coeffs : ℕ
  work : ℕ
  next : ℕ
  thresholds : ℕ
  panelLo : 30≤panel
  cenLo : 30≤centers
  radLo : 30≤radii
  limLo : 30≤limit
  normLo : 30≤norm
  coeffLo : 30≤coeffs
  thLo : 30≤thresholds
  panelEnd : panel+T*d≤adjacency
  cenEnd : centers+M.H*M.m≤adjacency
  radEnd : radii+M.H≤adjacency
  limEnd : limit<adjacency
  normEnd : norm<adjacency
  coeffEnd : coeffs+(M.J+1)*M.stride≤adjacency
  thEnd : thresholds+(M.J+1)≤adjacency
  adjEnd : adjacency+T*T≤signal
  sigEnd : signal+2*M.r≤work
  workEnd : work+2*M.width≤next

structure Registers {d X T} {M : Model d X} (L : Layout M T) (s : State) : Prop where
  graph : s.ints 379=L.adjacency
  dim : s.ints 1200=d
  count : s.ints 1201=T
  panel : s.ints 1202=L.panel
  r : s.ints 1203=M.r
  m : s.ints 1204=M.m
  H : s.ints 1205=M.H
  centers : s.ints 1206=L.centers
  radii : s.ints 1207=L.radii
  limit : s.ints 1208=L.limit
  norm : s.ints 1209=L.norm
  width : s.ints 1210=M.width
  depth : s.ints 1211=M.n
  signal : s.ints 1212=L.signal
  coeff : s.ints 1213=L.coeffs
  work : s.ints 1214=L.work
  next : s.ints 1215=L.next
  grid : s.ints 1216=L.thresholds
  length : s.ints 1217=M.J+1
  stride : s.ints 1218=M.stride

theorem Registers.transfer {d X T s t} {M : Model d X} {L : Layout M T} (h : Registers L s)
    (keep : ∀ j,j=379 ∨ (1200≤j ∧ j≤1218) → t.ints j=s.ints j) : Registers L t := by
  cases h
  constructor <;> (rw [keep _ (by decide)]; assumption)

structure Bank {d X T} {M : Model d X} (L : Layout M T) (Y : Fin T → Point d) (s : State) : Prop where
  panel : ∀ i : Fin T,reads s (L.panel+i.val*d) (rotated M.rotation (Y i))
  centers : MachineMask.centersAt s L.centers M.mask.c
  radii : reads s L.radii (TensorPhysicalArray.radii M.mask)
  limit : s.reals L.limit=pairLimit M.mask
  norm : s.reals L.norm=PhysicalEdge.normCut M.mask.b d M.n
  thresholds : ∀ i : Fin (M.J+1),s.reals (L.thresholds+i)=MachineGridTest.cutoff M.n (PhysicalEdge.grid M.base i)
  matrices : ∀ i : Fin (M.J+1),Matrices s (L.coeffs+i*M.stride)
    (trained M.schedule (GridTraining.readTape (M.read i) M.batch))

theorem Bank.transfer {d X T s t} {M : Model d X} {L : Layout M T} {Y : Fin T → Point d}
    (h : Bank L Y s) (keep : ∀ j,30≤j → j<L.adjacency → t.reals j=s.reals j) : Bank L Y t := by
  refine ⟨?_,?_,?_,(keep _ L.limLo L.limEnd).trans h.limit,(keep _ L.normLo L.normEnd).trans h.norm,?_,?_⟩
  · intro i j
    have hi := Nat.mul_le_mul_right d i.isLt
    rw [Nat.succ_mul] at hi
    exact (keep _ (by have := L.panelLo; omega) (by have := L.panelEnd; have := j.isLt; omega)).trans (h.panel i j)
  · intro i j
    have hi := Nat.mul_le_mul_right M.m i.isLt
    rw [Nat.succ_mul] at hi
    exact (keep _ (by have := L.cenLo; omega) (by have := L.cenEnd; have := j.isLt; omega)).trans (h.centers i j)
  · intro i
    exact (keep _ (by have := L.radLo; omega) (by have := L.radEnd; have := i.isLt; omega)).trans (h.radii i)
  · intro i
    exact (keep _ (by have := L.thLo; omega) (by have := L.thEnd; have := i.isLt; omega)).trans (h.thresholds i)
  · intro i
    apply matTransport keep (by have := L.coeffLo; omega) _ (h.matrices i)
    have hi := Nat.mul_le_mul_right M.stride i.isLt
    rw [Nat.succ_mul] at hi
    rw [show (trained M.schedule (GridTraining.readTape (M.read i) M.batch)).length=M.n from lengthData ..]
    change L.coeffs+i.val*M.stride+M.stride≤L.adjacency
    have := L.coeffEnd; omega

def outside (base len j : ℕ) := j<base ∨ base+len≤j

def pairCap {d X} (M : Model d X) := MachineGroupGraphSignal.cost M.r+152+
  (MachinePairStats.cost MachineRealFold.sqDist M.m+MachineMask.scanCost M.m*M.H+
    (MachineTensorNorm.stepCost+24)*M.r+(MachineScoreGrid.stepCost M.width M.r M.n+24)*(M.J+1)+160)

end SeparatedGMM.MachineGroupGraph
