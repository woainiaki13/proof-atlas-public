import SeparatedGMM.MachineHaarCache
import SeparatedGMM.MachineNormalGenerator

/-! Sequential composition with the actual charged scalar generator. A square
Haar seed may start at any designated subsegment in the full normal bank. -/
namespace SeparatedGMM.MachineHaarGenerate
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch
open MachineAffinePower (inVec apart)
open MachineTapeLayout TapeLayout

def code (A : ℕ) := Stmt.seq (MachineNormalGenerator.code A) MachineHaarCache.code
def cost (A p : ℕ) (s : State) := (MachineNormalGenerator.budget A).eval (fun i=>s.ints i)+MachineHaarCache.cost p

theorem execute {d n p} (xs : List Bool) (tape : Tape d n) (s : State) (A k R Q off : ℕ)
    (L : MachineHaarCache.Layout p) (ports : MachineHaarCache.Ports L s)
    (location : L.seed=30+off) (width : off+p*p≤Q) (qrAfter : 30+Q≤L.rotation) (zeroAfter : 30+Q≤L.origin)
    (hk : 0<k) (hd : 0<d) (hR : 0<R) (hA : 0<A)
    (rd : s.ints 0=d) (rk : s.ints 1=k) (rR : s.ints 3=R) (rQ : s.ints 6=Q) (sc : s.samples=0) (bc : s.coins=0)
    (obs : nObs k Q (GaussianTape.rejectCount k Q)≤n) (bits : nBits Q (GaussianTape.rootCount A k R Q)≤n) :
    let Lr := GaussianTape.rejectCount k Q
    let root := GaussianTape.rootCount A k R Q
    let g := GaussianTape.output hk ⟨0,hd⟩ R root Lr Q (GaussianTape.eta Q) (layout k Q Lr root obs bits (history tape))
    let seed := fun i : Fin (p*p)=>g ⟨off+i.val,by have := i.isLt; omega⟩
    ∃ t c, Executes xs tape (code A) s t c ∧ c≤cost A p s ∧ MachineHaarCache.QR t L seed ∧ inVec t L.origin (0 : Point p) ∧
      (∀ i : Fin Q,t.reals (30+i.val)=g i) ∧ t.samples=nObs k Q Lr ∧ t.coins=nBits Q root ∧
      t.outputRev=s.outputRev ∧ t.inputPos=s.inputPos ∧ (∀ j, j<7 ∨ 1240≤j → t.ints j=s.ints j) := by
  intro Lr root g seed
  obtain ⟨a,c,gen,cap,bank,as_,ac,ao,ai⟩ := MachineNormalGenerator.generatorExec xs tape s A k R Q hk hd hR hA
    rd rk rR rQ sc bc obs bits
  have stable (j : ℕ) (high : 1240≤j) : a.ints j=s.ints j :=
    MachineUpperFrame.keep gen (bound:=1240) (by rfl) high
  have ap : MachineHaarCache.Ports L a := ⟨(stable _ (by decide)).trans ports.dim,(stable _ (by decide)).trans ports.seed,
    (stable _ (by decide)).trans ports.rotation,(stable _ (by decide)).trans ports.origin⟩
  have data_ (i : Fin (p*p)) : a.reals (L.seed+i)=seed i := by
    rw [location,Nat.add_assoc]; exact bank ⟨off+i.val,by have := i.isLt; omega⟩
  obtain ⟨t,f,qr_,cap',qr,z,fr,mem⟩ := MachineHaarCache.run xs tape a L seed ap data_
  refine ⟨t,c+f,gen.seq qr_,Nat.add_le_add cap cap',qr,z,?_,fr.samples.trans as_,fr.coins.trans ac,fr.output.trans ao,
    fr.inputPos.trans (MachineAffineFrame.inputPos gen (by rfl)),?_⟩
  · intro i
    have hi := i.isLt
    exact (mem _ (by omega) (Or.inl (by omega)) (Or.inl (by omega))).trans (bank i)
  · intro j hj; rw [fr.regs _ (by omega)]; exact hj.elim (ai j) (stable j)

end SeparatedGMM.MachineHaarGenerate
