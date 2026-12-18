import SeparatedGMM.MachineTensorSeed
import SeparatedGMM.MachineBilinearPlane

/-! Initialize the current training covariance from arbitrary prior contents.
The number of real words, twice the square of the active feature dimension,
is calculated by the machine. -/
noncomputable section
namespace SeparatedGMM.MachineZeroPlane
open Machine MachineCompiler MachineInput MachineNatural MachineTensorRow MachineBilinearPlane

def code := Stmt.seq (mul 65 18 18 67 68) (.seq (add 65 65 67) (.seq (.prim (.icopy 64 12) rfl) MachineTensorSeed.zeroWords))
def cost (m : ℕ) := ((40+32*m)*m+24)+(32*(m*m)+16)+(8+(40*(2*(m*m))+8))
theorem execute {d n m} (xs : List Bool) (tape : Tape d n) (s : State) (A : ℕ)
    (dim : s.ints 18=m) (addr : s.ints 12=A) :
    ∃ t, Executes xs tape code s t (cost m) ∧ plane t A (fun (_ _ : Fin m)=>0) ∧
      (∀ j,j<50 → t.ints j=s.ints j) ∧ (∀ j,j<A ∨ A+2*(m*m)≤j → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  obtain ⟨a,h1,sz,ai,ad⟩ := mulExec xs tape 65 18 18 67 68 s (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [dim] at h1 sz
  obtain ⟨b,h2,words,bi,bd⟩ := addExec xs tape 65 65 67 a (by decide)
  rw [sz] at h2 words
  let u := setI b 64 (b.ints 12)
  have cp : Executes xs tape (.prim (.icopy 64 12) rfl) b u 8 := .prim rfl
  have pos : u.ints 64=A := by simp [u,setI,write,bi 12 (by decide) (by decide),ai 12 (by decide) (by decide) (by decide),addr]
  have len : u.ints 65=2*(m*m) := by simp [u,setI,write,words,two_mul]
  obtain ⟨t,run,zero,fr,ti,ts,tc,to_⟩ := MachineTensorSeed.zeroExec xs tape (2*(m*m)) A u len pos
  refine ⟨t,?_,?_,?_,fun j h=>(fr j h).trans ((congrFun bd.1 j).trans (congrFun ad.1 j)),
    ts.trans (bd.2.2.1.trans ad.2.2.1),tc.trans (bd.2.2.2.1.trans ad.2.2.2.1),to_.trans (bd.2.2.2.2.trans ad.2.2.2.2)⟩
  · convert h1.seq (h2.seq (cp.seq run)) using 1; unfold cost; omega
  · intro i j
    have h := MachineTapeLayout.indexBound i j
    unfold cell atCell; rw [zero _ (by omega) (by omega),zero _ (by omega) (by omega)]; rfl
  · intro j hj
    rw [ti j (by omega) (by omega)]
    simp [u,setI,write,show j≠64 by omega,bi j (by omega) (by omega),ai j (by omega) (by omega) (by omega)]

end SeparatedGMM.MachineZeroPlane
