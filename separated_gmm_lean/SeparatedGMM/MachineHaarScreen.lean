import SeparatedGMM.MachineHaarPhysical
import SeparatedGMM.SavedPhase

/-! Reproject saved physical centers directly into contiguous screening rows
using the same cached rotation as the training and testing records. -/
namespace SeparatedGMM.MachineHaarScreen
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch
open MachineAffinePower (inVec apart)
open MachineHaarCache (QR)
open scoped Matrix

def bind : List Assignment := [.copy 277 1242,.copy 278 1204,.copy 279 1243,.copy 280 1244,
  .copy 281 1240,.copy 282 1245,.copy 283 1246]
def code := Stmt.seq (MachineNatural.mul 1252 1203 1240 1253 1254) (.seq (assignments bind)
  (.seq (MachineNatural.add 277 1252 1253) (.seq (MachineNatural.add 277 1252 1253) MachineAffineProjectBatch.code)))
def cost (p r m H : ℕ) := (40+32*p)*r+24+56+2*(32*(r*p)+16)+MachineAffineProjectBatch.cost p m H

theorem costEq (p r m H : ℕ) : cost p r m H=
    96*p*r+40*r+144+((120*p+104)*m+32*p+64)*H := by
  rw [cost,MachineAffineProjectBatch.costFormula]; ring

theorem run {d n p r m H} (xs : List Bool) (tape : Tape d n) (s : State) (L : MachineHaarCache.Layout p)
    (g : Fin (p*p) → ℝ) (X : Fin H → Point p) (dim : r+r+m≤p)
    (qr : QR s L g) (zero : inVec s L.origin (0 : Point p))
    (ports : MachineHaarCache.Ports L s) (rr : s.ints 1203=r) (mm : s.ints 1204=m) (rows : s.ints 1245=H)
    (raw : ∀ i : Fin H,inVec s (s.ints 1244+i.val*p) (X i))
    (inLo : 9≤s.ints 1244) (outLo : 9≤s.ints 1246) (inOut : apart (s.ints 1244) (H*p) (s.ints 1246) (H*m))
    (qrOut : apart L.rotation (p*p) (s.ints 1246) (H*m)) (zeroOut : apart L.origin p (s.ints 1246) (H*m)) :
    ∃ t, Executes xs tape code s t (cost p r m H) ∧
      (∀ i : Fin H, inVec t (s.ints 1246+i.val*m) (PhysicalSplit.panel (HaarGS.fromTape p g) dim (X i))) ∧
      (∀ j, 9≤j → (j<s.ints 1246 ∨ s.ints 1246+H*m≤j) → t.reals j=s.reals j) ∧
      (∀ j, j<240 ∨ (340≤j ∧ j≠1252 ∧ j≠1253 ∧ j≠1254) → t.ints j=s.ints j) ∧ MachineAffineTranspose.Streams s t := by
  let Q := HaarGS.fromTape p g
  let U (j : Fin m) := Q ((Fin.natAdd (r+r) j).castLE dim)
  obtain ⟨a,ex,off,keep,da⟩ := MachineNatural.mulExec xs tape 1252 1203 1240 1253 1254 s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [rr,ports.dim] at ex off
  let b := assigned a bind
  have ai (j : ℕ) (hj : j<1252) : a.ints j=s.ints j := keep _ (by omega) (by omega) (by omega)
  have bo : b.ints 1252=r*p := off
  have bp : b.ints 277=L.rotation := (ai 1242 (by decide)).trans ports.rotation
  obtain ⟨v,add₁,ptr₁,vreg,dv⟩ := MachineNatural.addExec xs tape 277 1252 1253 b (by decide)
  rw [bo] at add₁ ptr₁
  have vo : v.ints 1252=r*p := (vreg _ (by decide) (by decide)).trans bo
  obtain ⟨u,add₂,ptr₂,ureg,du⟩ := MachineNatural.addExec xs tape 277 1252 1253 v (by decide)
  rw [vo] at add₂ ptr₂
  have shift : u.ints 277=L.rotation+(r+r)*p := by rw [ptr₂,ptr₁,bp,Nat.add_mul]; omega
  have ur (j : ℕ) (nj : j≠277) (nt : j≠1253) : u.ints j=b.ints j :=
    (ureg _ nt nj).trans (vreg _ nt nj)
  have mem : u.reals=s.reals := du.1.trans (dv.1.trans da.1)
  have inside := Nat.mul_le_mul_right p dim
  rw [Nat.add_mul] at inside
  have offsafe : apart (L.rotation+(r+r)*p) (m*p) (s.ints 1246) (H*m) := by unfold apart at *; omega
  let R : MachineAffineProjectBatch.Layout p m H := ⟨s.ints 1244,L.origin,L.rotation+(r+r)*p,s.ints 1246,
    inLo,L.zeroLo,by have := L.qrLo; omega,outLo,inOut,zeroOut,offsafe⟩
  have reg : MachineAffineProjectBatch.Registers R u := ⟨shift,(ur _ (by decide) (by decide)).trans ((ai _ (by decide)).trans mm),
    (ur _ (by decide) (by decide)).trans ((ai _ (by decide)).trans ports.origin),
    (ur _ (by decide) (by decide)).trans (ai _ (by decide)),(ur _ (by decide) (by decide)).trans ((ai _ (by decide)).trans ports.dim),
    (ur _ (by decide) (by decide)).trans ((ai _ (by decide)).trans rows),(ur _ (by decide) (by decide)).trans (ai _ (by decide))⟩
  have basis_ (j : Fin m) (z : Fin p) : u.reals (R.basis+j.val*p+z)=U j z := by
    let jj := (Fin.natAdd (r+r) j).castLE dim
    have val : jj.val=r+r+j.val := rfl
    have eq := qr jj z
    change s.reals (L.rotation+jj.val*p+z)=U j z at eq
    rw [val,Nat.add_mul] at eq
    change u.reals (L.rotation+(r+r)*p+j.val*p+z)=_
    simpa only [mem,Nat.add_assoc] using eq
  obtain ⟨t,proj,vals,fr⟩ := MachineAffineProjectBatch.batchExec xs tape u X U 0 R
    (fun i j=>(congrFun mem _).trans (raw i j)) basis_ (fun j=>(congrFun mem _).trans (zero j)) reg
  have whole : Executes xs tape code s t (cost p r m H) := by
    convert ex.seq ((assignmentsExec xs tape bind a).seq (add₁.seq (add₂.seq proj))) using 1
    change _=(40+32*p)*r+24+(56+((32*(r*p)+16)+(32*(r*p)+16+_))); unfold cost; ring
  refine ⟨t,whole,?_,fun j lo saf=>(fr.mem j lo saf).trans (congrFun mem j),?_,
    ⟨fr.io.samples.trans (du.2.2.1.trans (dv.2.2.1.trans da.2.2.1)),
      fr.io.coins.trans (du.2.2.2.1.trans (dv.2.2.2.1.trans da.2.2.2.1)),
      fr.io.output.trans (du.2.2.2.2.trans (dv.2.2.2.2.trans da.2.2.2.2)),
      MachineAffineFrame.inputPos whole (by decide)⟩⟩
  · intro i j; have hit := vals i j; simpa only [AffineFit.project,sub_zero] using hit
  · intro j hj
    rcases hj with small|big
    · exact MachineFrame.intsKeep whole (lo:=240) (by decide) small
    · rw [MachineUpperFrame.keep proj (bound:=340) (by decide) big.1,ur _ (by omega) (by omega)]
      have aj : a.ints j=s.ints j := keep _ big.2.1 big.2.2.1 big.2.2.2
      simp [b,bind,assigned,Assignment.act,setI,write,show j≠277 by omega,show j≠278 by omega,show j≠279 by omega,
        show j≠280 by omega,show j≠281 by omega,show j≠282 by omega,show j≠283 by omega,aj]

end SeparatedGMM.MachineHaarScreen
