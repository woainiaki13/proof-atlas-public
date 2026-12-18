import SeparatedGMM.MachineHaarCache

/-! Rotate an arbitrary row-major panel with the single Gaussian QR cache.
The same kernel applies to training pairs, test panels and saved center rows. -/
namespace SeparatedGMM.MachineHaarProject
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineAffineTranspose
open MachineAffinePower (inVec apart)
open MachineHaarCache (QR)
open scoped Matrix

structure Layout {p} (L : MachineHaarCache.Layout p) (m : ℕ) where
  input : ℕ
  output : ℕ
  inLo : 9≤ input
  outLo : 9≤output
  inOut : apart input (m*p) output (m*p)
  qrOut : apart L.rotation (p*p) output (m*p)
  zeroOut : apart L.origin p output (m*p)

structure Ports {p m} {L : MachineHaarCache.Layout p} (P : Layout L m) (s : State) extends MachineHaarCache.Ports L s where
  input : s.ints 1244=P.input
  count : s.ints 1245=m
  output : s.ints 1246=P.output

def setup : List Assignment := [.copy 277 1242,.copy 278 1240,.copy 279 1243,.copy 280 1244,.copy 281 1240,
  .copy 282 1245,.copy 283 1246]
def code := Stmt.seq (assignments setup) MachineAffineProjectBatch.code
def cost (p m : ℕ) := 56+MachineAffineProjectBatch.cost p p m

theorem costEq (p m : ℕ) : cost p m=(120*p^2+136*p+64)*m+88 := by
  rw [cost,MachineAffineProjectBatch.costFormula]; ring

theorem rotateZero {p} (Q : HaarGS.Mat p) (x : Point p) :
    AffineFit.project Q 0 x=TensorPhysicalArray.rotated Q x := by
  unfold AffineFit.project
  rw [sub_zero]; rfl

theorem run {d n p m} (xs : List Bool) (tape : Tape d n) (s : State) (L : MachineHaarCache.Layout p)
    (P : Layout L m) (g : Fin (p*p) → ℝ) (X : Fin m → Point p) (ports : Ports P s)
    (qr : QR s L g) (zero : inVec s L.origin (0 : Point p)) (raw : ∀ i : Fin m, inVec s (P.input+i.val*p) (X i)) :
    ∃ t, Executes xs tape code s t (cost p m) ∧
      (∀ i : Fin m, inVec t (P.output+i.val*p) (TensorPhysicalArray.rotated (HaarGS.fromTape p g) (X i))) ∧
      MachineHaarCache.Frame s t ∧ (∀ j, 9≤j → (j<P.output ∨ P.output+m*p≤j) → t.reals j=s.reals j) := by
  let a := assigned s setup
  let R : MachineAffineProjectBatch.Layout p p m := ⟨P.input,L.origin,L.rotation,P.output,P.inLo,L.zeroLo,L.qrLo,
    P.outLo,P.inOut,P.zeroOut,P.qrOut⟩
  have reg : MachineAffineProjectBatch.Registers R a := ⟨ports.rotation,ports.dim,ports.origin,ports.input,
    ports.dim,ports.count,ports.output⟩
  obtain ⟨t,ex,vals,fr⟩ := MachineAffineProjectBatch.batchExec xs tape a X (HaarGS.fromTape p g) 0 R raw qr zero reg
  have full : Executes xs tape code s t (cost p m) := (assignmentsExec xs tape setup s).seq ex
  refine ⟨t,full,?_,⟨⟨fr.io.samples,fr.io.coins,fr.io.output,fr.io.inputPos⟩,fun j hj=>
    hj.elim (MachineFrame.intsKeep full (lo:=240) (by decide)) (MachineUpperFrame.keep full (bound:=340) (by decide))⟩,fr.mem⟩
  intro i; simpa only [rotateZero] using vals i

end SeparatedGMM.MachineHaarProject
