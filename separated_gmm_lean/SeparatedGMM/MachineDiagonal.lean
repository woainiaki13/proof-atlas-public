import SeparatedGMM.MachineNatural
import SeparatedGMM.MachineSigns

/-! Write the sentinel score at every diagonal address with a public row
stride. Exactly the selected arithmetic progression is overwritten. -/
noncomputable section
namespace SeparatedGMM.MachineDiagonal
open Machine MachineInput MachineCompiler MachineOutput MachineSigns

def body := Stmt.seq (.prim (.literal 52 (-1)) rfl) (MachineNatural.add 52 54 55)
def code := countdown 56 body
theorem execute {d n} (xs : List Bool) (tape : Tape d n) (m : ℕ) (s : State) (B stride : ℕ)
    (cnt : s.ints 56=m) (bp : s.ints 52=B) (st : s.ints 54=stride) :
    ∃ t, Executes xs tape code s t ((32*stride+48)*m+8) ∧
      (∀ j,t.reals j=if ∃ i : Fin m,j=B+i*stride then -1 else s.reals j) ∧
      (∀ j,j<50 → t.ints j=s.ints j) ∧ t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  classical
  induction m generalizing s B with
  | zero=> exact ⟨s,.untilDone (g:=.zero 56) (s:=s) cnt,by simp,fun _ _=>rfl,rfl,rfl,rfl⟩
  | succ m ih=>
    let a := setI s 56 m
    let b := setR a 52 (-1)
    have dec_ : Executes xs tape (.prim (.dec 56) rfl) s a 8 := by apply Executes.prim; simp [Machine.step,place,a,setI,cnt]
    have store_ : Executes xs tape (.prim (.literal 52 (-1)) rfl) a b 8 := by apply Executes.prim; simp [Machine.step,place,b,setR]
    obtain ⟨u,hu,up,ui,ud⟩ := MachineNatural.addExec xs tape 52 54 55 b (by decide)
    have b52 : b.ints 52=B := by simpa [b,a,setR,setI,write] using bp
    have b54 : b.ints 54=stride := by simpa [b,a,setR,setI,write] using st
    rw [b52,b54] at up; rw [b54] at hu
    obtain ⟨t,tail,out,keep,ts,tc,to_⟩ := ih u (B+stride) (by simp [ui 56 (by decide) (by decide),b,a,setI,setR,write]) up
      ((ui 54 (by decide) (by decide)).trans b54)
    have nz : ¬(Guard.zero 56).holds s := by change s.ints 56≠0; omega
    refine ⟨t,?_,?_,fun j hj=>(keep j hj).trans ((ui j (by omega) (by omega)).trans (by simp [b,a,setR,setI,write,show j≠56 by omega])),
      ts.trans ud.2.2.1,tc.trans ud.2.2.2.1,to_.trans ud.2.2.2.2⟩
    · convert Executes.untilIter nz (dec_.seq (store_.seq hu)) tail using 1; ring
    · intro j
      have equiv : (∃ i : Fin (m+1),j=B+i*stride) ↔ j=B ∨ ∃ i : Fin m,j=B+stride+i*stride := by
        rw [Fin.exists_fin_succ]
        simp only [Fin.val_zero,Nat.zero_mul,Nat.add_zero,Fin.val_succ,Nat.add_mul,one_mul]
        congr! 3 <;> omega
      rw [out,congrFun ud.1 j]
      simp only [equiv]
      change (if _ then -1 else write s.reals (a.ints 52) (-1) j)=_
      rw [show a.ints 52=B from b52]
      by_cases hit : ∃ i : Fin m,j=B+stride+i*stride <;> by_cases head : j=B <;> simp [hit,head,write]

end SeparatedGMM.MachineDiagonal
