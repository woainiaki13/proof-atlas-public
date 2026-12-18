import SeparatedGMM.MachineHaarBank
import SeparatedGMM.MachineSavedMask

/-! Reuse the original Gaussian rotation for the packed history while keeping
the global rotated-observation pointers live across each phase. -/
namespace SeparatedGMM.MachineSavedMaskRotate
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineAffineTranspose
open MachineAffinePower (inVec apart)
open MachineHaarCache (QR)
def bind : List Assignment := [.copy 1867 1244,.copy 1868 1245,.copy 1869 1246,
  .copy 1244 1863,.copy 1245 1068,.copy 1246 1206]
def restore : List Assignment := [.copy 1244 1867,.copy 1245 1868,.copy 1246 1869]
def code := Stmt.seq (assignments bind) (.seq MachineHaarScreen.code (assignments restore))
def cost (p r m H : ℕ) := 48+(MachineHaarScreen.cost p r m H+24)
abbrev fixed (i : ℕ) := (i<240 ∨ 340≤ i) ∧ (i<1252 ∨ 1254< i) ∧ (i<1867 ∨ 1869< i)

theorem execute {d n p r m} (xs : List Bool) (tape : Tape d n) (s : State) (L : MachineHaarCache.Layout p)
    (g : Fin (p*p)→ℝ) (F : List (PhaseRecovery.Estimate (PhaseRecovery.Vec p))) (dim : r+r+m≤p)
    (qr : QR s L g) (zero : inVec s L.origin (0 : Point p)) (ports : MachineHaarCache.Ports L s)
    (rr : s.ints 1203=r) (mm : s.ints 1204=m) (rows : s.ints 1068=F.length)
    (raw : ∀ i : Fin F.length,inVec s (s.ints 1863+i.val*p) (F.get i).center.ofLp)
    (inLo : 9≤s.ints 1863) (outLo : 9≤s.ints 1206) (endPt : s.ints 1863+F.length*p≤s.ints 1206)
    (endQ : L.rotation+p*p≤s.ints 1206) (endZ : L.origin+p≤s.ints 1206) :
    ∃ t,Executes xs tape code s t (cost p r m F.length) ∧
      MachineMask.centersAt t (s.ints 1206) (SavedPhase.centers (HaarGS.fromTape p g) dim F) ∧
      (∀ j,9≤j → (j<s.ints 1206 ∨ s.ints 1206+F.length*m≤j) → t.reals j=s.reals j) ∧
      (∀ j,fixed j → t.ints j=s.ints j) ∧ Streams s t := by
  let a:=assigned s bind
  have ea:=assignmentsExec xs tape bind s
  have keep (j : ℕ) (b : j<1244 ∨ 1246<j) (c : j<1867 ∨ 1869<j) : a.ints j=s.ints j := by
    have ne (i : ℕ) (h : 1244≤ i ∧ i≤1246 ∨ 1867≤ i ∧ i≤1869) : j≠i := by omega
    simp (disch:=decide) [a,bind,assigned,Assignment.act,setI,write,ne]
  obtain ⟨v,ex,cen,mem,regs,io⟩:=MachineHaarBank.savedExec xs tape a L g F dim qr zero
    (show MachineHaarCache.Ports L a from ⟨ports.dim,ports.seed,ports.rotation,ports.origin⟩)
    rr mm rows raw inLo outLo (Or.inl endPt) (Or.inl endQ) (Or.inl endZ)
  let t:=assigned v restore
  have et:=assignmentsExec xs tape restore v
  refine ⟨t,ea.seq (ex.seq et),cen,mem,?_,⟨io.samples,io.coins,io.output,io.inputPos⟩⟩
  intro j hj
  obtain ⟨lo,none,tmp⟩:=hj
  have others (i : ℕ) (h : i=1867 ∨ i=1868 ∨ i=1869) : v.ints i=a.ints i := regs i (by omega)
  by_cases old : 1244≤j ∧ j≤1246
  · have h : j=1244 ∨ j=1245 ∨ j=1246 := by omega
    rcases h with rfl|rfl|rfl <;> simp (disch:=decide) [t,restore,assigned,Assignment.act,setI,write,others,a,bind]
  · have restored : t.ints j=v.ints j := by
      simp [t,restore,assigned,Assignment.act,setI,write,show j≠1244 by omega,show j≠1245 by omega,show j≠1246 by omega]
    exact restored.trans ((regs j (by omega)).trans (keep j (by omega) tmp))

end SeparatedGMM.MachineSavedMaskRotate
