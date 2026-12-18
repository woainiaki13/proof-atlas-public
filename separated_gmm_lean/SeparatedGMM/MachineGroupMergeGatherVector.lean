import SeparatedGMM.MachineGroupMergeEdgesRow

/-! A row transfer for the final group representatives. The same pointer
loop either copies an existing row or writes a zero padding row. -/
namespace SeparatedGMM.MachineGroupMergeGather
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineBasinNearest

def datum (read : Bool) : Atom := if read then .copy 1151 1150 else .lit 1151 0
def entry (read : Bool) := block [datum read,.inc 1151,.inc 1150]
def vector (read : Bool) := countdown 1155 (entry read)

structure VectorFrame (s t : State) (n : ℕ) : Prop extends IO s t where
  src : t.ints 1150=s.ints 1150+n
  out : t.ints 1151=s.ints 1151+n
  ints : ∀ z,z≠1150 → z≠1151 → z≠1155 → t.ints z=s.ints z
  cells : ∀ z,z<s.ints 1151 ∨ s.ints 1151+n≤z → t.reals z=s.reals z

theorem vectorExec {D n d} (xs : List Bool) (tape : Tape D n) (s : State) (read : Bool)
    (cnt : s.ints 1155=d) (sep : read=true → s.ints 1150+d≤s.ints 1151) :
    ∃ t, Executes xs tape (vector read) s t (48*d+8) ∧ VectorFrame s t d ∧
      ∀ j<d,t.reals (s.ints 1151+j)=(if read then s.reals (s.ints 1150+j) else 0) := by
  let inv (i : ℕ) (u : State) := VectorFrame s u i ∧
    ∀ j < i,u.reals (s.ints 1151+j)=(if read then s.reals (s.ints 1150+j) else 0)
  have start : inv 0 s := ⟨⟨IO.refl _,by simp,by simp,fun _ _ _ _=>rfl,fun _ _=>rfl⟩,by simp⟩
  have step (i : ℕ) (hi : i<d) (u : State) (ok : inv i u) (_ : u.ints 1155=d-i) :
      ∃ t, Executes xs tape (entry read) (setI u 1155 (d-(i+1))) t 24 ∧ inv (i+1) t ∧ t.ints 1155=d-(i+1) := by
    let v := setI u 1155 (d-(i+1))
    let cmd : List Atom := [datum read,.inc 1151,.inc 1150]
    let t := runBlock cmd v
    obtain ⟨f,past⟩:=ok
    have r (z : ℕ) (ne : z≠s.ints 1151+i) : t.reals z=u.reals z := by
      cases read <;> simp [t,cmd,v,datum,runBlock,Atom.act,setI,setR,write,f.out,ne]
    have val : t.reals (s.ints 1151+i)=(if read then s.reals (s.ints 1150+i) else 0) := by
      cases read with
      | false => simp [t,cmd,v,datum,runBlock,Atom.act,setI,setR,write,f.out]
      | true =>
        have lt : s.ints 1150+i<s.ints 1151 := by have := sep rfl;omega
        simp [t,cmd,v,datum,runBlock,Atom.act,setI,setR,realReg,write,f.src,f.out,f.cells _ (Or.inl lt)]
    refine ⟨t,blockExec xs tape cmd v,⟨⟨f.toIO.trans ((show IO u v from ⟨rfl,rfl,rfl,rfl⟩).trans (runIO cmd v)),?_,?_,?_,?_⟩,?_⟩,?_⟩
    · cases read <;> simp +arith [t,cmd,v,datum,runBlock,Atom.act,setI,setR,write,f.src]
    · cases read <;> simp +arith [t,cmd,v,datum,runBlock,Atom.act,setI,setR,write,f.out]
    · intro z n₀ n₁ n₅;cases read <;> simp [t,cmd,v,datum,runBlock,Atom.act,setI,setR,write,n₀,n₁,n₅,f.ints z n₀ n₁ n₅]
    · intro z out_;exact (r z (by omega)).trans (f.cells z (by omega))
    · intro j hj;by_cases eq : j=i
      · simpa [eq] using val
      · exact (r _ (by omega)).trans (past j (by omega))
    · cases read <;> simp [t,cmd,v,datum,runBlock,Atom.act,setI,setR,write]
  obtain ⟨t,ex,⟨f,vals⟩,_⟩:=MachineLoop.invariant xs tape (entry read) 1155 d 24 inv step 0 (by omega) s start (by simpa using cnt)
  exact ⟨t,by simpa [vector] using ex,f,vals⟩

end SeparatedGMM.MachineGroupMergeGather
