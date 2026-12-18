import SeparatedGMM.MachineAffineGram
import SeparatedGMM.MachineAffineGramIdentity
import SeparatedGMM.MachineAffineProjectBatch
import SeparatedGMM.MachineUpperFrame
import SeparatedGMM.MachineAffineFrame
import SeparatedGMM.MachineTapeLayout
import SeparatedGMM.HaarGS
import SeparatedGMM.TensorPhysicalArray

/-! Row-oriented normalized Gram–Schmidt for the high-dimensional rotation
drawn from the physical scalar tape. Its behavior includes singular inputs. -/
namespace SeparatedGMM.MachineHaarCache
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineAffineTranspose
open MachineAffinePower (inVec apart)
open scoped Matrix

structure Layout (p : ℕ) where
  seed : ℕ
  rotation : ℕ
  origin : ℕ
  seedLo : 9≤seed
  qrLo : 9≤rotation
  zeroLo : 9≤origin
  seedQR : apart seed (p*p) rotation (p*p)
  seedZero : apart seed (p*p) origin p
  qrZero : apart rotation (p*p) origin p

structure Ports {p : ℕ} (L : Layout p) (s : State) : Prop where
  dim : s.ints 1240=p
  seed : s.ints 1241=L.seed
  rotation : s.ints 1242=L.rotation
  origin : s.ints 1243=L.origin

def QR {p} (s : State) (L : Layout p) (g : Fin (p*p) → ℝ) :=
  ∀ i : Fin p, inVec s (L.rotation+i.val*p) (HaarGS.fromTape p g i)

structure Frame (s t : State) : Prop extends Streams s t where
  regs : ∀ j, j<240 ∨ 340≤j → t.ints j=s.ints j

def setup : List Assignment := [.copy 240 1240,.copy 258 1240,.copy 259 1241,.copy 263 1242]
def code := Stmt.seq (assignments setup) (.seq MachineAffineGram.code
  (.seq (.prim (.icopy 272 1243) rfl) MachineAffineGramIdentity.zeroVector))
def cost (p : ℕ) := 40+MachineAffineGram.cap p p+MachineAffineGramIdentity.zeroCost p

theorem costEq (p : ℕ) : cost p=152*p^3+408*p^2+368*p+96 := by
  have dotCost : MachineAffineScan.unitCost .dot=72 := by decide
  simp only [cost,MachineAffineGram.cap,MachineAffineGram.bodyCap,MachineAffineGramRow.rowCost,
    MachineAffineGramRow.allCost,MachineAffineGramNorm.normalizeCost,MachineAffineGramStep.removeCost,
    MachineAffineGramStep.dotCost,MachineAffineGramStep.vecCost,MachineAffineGramMap.cost,MachineAffineGramMap.Op.cost,
    MachineAffineGramIdentity.zeroCost,MachineAffineMoments.reduceCost,dotCost]
  ring

theorem gramRows {p : ℕ} (g : Fin (p*p) → ℝ) :
    AffineFit.fittedRows (TapeLayout.blocks p p g)ᵀ=HaarGS.fromTape p g := rfl

/-- The scalar input is in tape order. One saved matrix is shared by all phases,
and the zero vector is prepared for subsequent direct matrix-vector products. -/
theorem run {d n p} (xs : List Bool) (tape : Tape d n) (s : State) (L : Layout p) (g : Fin (p*p) → ℝ)
    (ports : Ports L s) (values : ∀ i : Fin (p*p), s.reals (L.seed+i)=g i) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cost p ∧ QR t L g ∧ inVec t L.origin (0 : Point p) ∧ Frame s t ∧
      (∀ j, 9≤j → (j<L.rotation ∨ L.rotation+p*p≤j) → (j<L.origin ∨ L.origin+p≤j) → t.reals j=s.reals j) := by
  let M := TapeLayout.blocks p p g
  let a := assigned s setup
  have raw : MachineAffineGram.columns a L.seed Mᵀ := by
    intro i j
    change s.reals (L.seed+i.val*p+j)=TapeLayout.blocks p p g i j
    rw [MachineTapeLayout.blocksApply]
    simpa only [Nat.add_assoc] using values ⟨i.val*p+j,MachineTapeLayout.indexBound i j⟩
  obtain ⟨b,c,ex,cap,qr,fr⟩ := MachineAffineGram.gramExec xs tape a Mᵀ L.seed L.rotation raw L.seedLo L.qrLo
    L.seedQR ports.dim ports.dim ports.seed ports.rotation
  let u := setI b 272 (b.ints 1243)
  have bind_ : Executes xs tape (.prim (.icopy 272 1243) rfl) b u 8 := .prim rfl
  have rootPtr : b.ints 1243=L.origin := (MachineUpperFrame.keep ex (bound:=340) (by decide) (by decide)).trans ports.origin
  obtain ⟨t,zero,orig,_,fz⟩ := MachineAffineGramIdentity.zeroExec xs tape u L.origin rootPtr
    ((fr.regs 240 (by omega)).trans ports.dim)
  have full : Executes xs tape code s t (32+(c+(8+MachineAffineGramIdentity.zeroCost p))) :=
    (assignmentsExec xs tape setup s).seq (ex.seq (bind_.seq zero))
  have fp (j : ℕ) (hj : j<240 ∨ 340≤j) : t.ints j=s.ints j :=
    hj.elim (MachineFrame.intsKeep full (lo:=240) (by decide)) (MachineUpperFrame.keep full (bound:=340) (by decide))
  refine ⟨t,_,full,by unfold cost; omega,?_,orig,
    ⟨⟨fz.samples.trans fr.samples,fz.coins.trans fr.coins,fz.output.trans fr.output,MachineAffineFrame.inputPos full (by decide)⟩,fp⟩,
    fun j lo safe zero_=>(fz.data_ _ zero_).trans (fr.data_ _ lo safe)⟩
  intro i j
  have sep := L.qrZero
  have off := Nat.mul_le_mul_right p i.isLt
  rw [Nat.succ_mul] at off
  have small := j.isLt
  have mem := fz.data_ (L.rotation+i.val*p+j) (by unfold apart at sep; omega)
  exact mem.trans (qr i j)

end SeparatedGMM.MachineHaarCache
