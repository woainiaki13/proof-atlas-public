import SeparatedGMM.MachineRealPower

/-! Materialize a real geometric progression in a contiguous destination
buffer. Multiplication, copying, and pointer increments are all charged. -/
noncomputable section
namespace SeparatedGMM.MachineGeometric
open Machine MachineCompiler MachineInput MachineOutput MachineSigns

def body := Stmt.seq (.prim (.copy 55 50) rfl) (.seq (.prim (.mul 50 50 51) rfl) (inc 55))
def code := countdown 56 body

theorem execute {d n} (xs : List Bool) (tape : Tape d n) (m : ℕ) (s : State) (D : ℕ) (x factor : ℝ)
    (cnt : s.ints 56=m) (dp : s.ints 55=D) (xp : s.ints 50=0) (fp : s.ints 51=1) (lo : 2≤D)
    (val : s.reals 0=x) (base : s.reals 1=factor) :
    ∃ t, Executes xs tape code s t (48*m+8) ∧ (∀ i : Fin m,t.reals (D+i)=x*factor^i.val) ∧
      (∀ j, j≠0 → (j<D ∨ D+m≤j) → t.reals j=s.reals j) ∧
      (∀ j, j≠55 → j≠56 → t.ints j=s.ints j) ∧ t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  induction m generalizing s D x with
  | zero => exact ⟨s,.untilDone (g:=.zero 56) (s:=s) cnt,fun i=>Fin.elim0 i,fun _ _ _=>rfl,fun _ _ _=>rfl,rfl,rfl,rfl⟩
  | succ m ih =>
    let a := setI s 56 m
    let b := setR a 55 x
    let u := setR b 50 (x*factor)
    let v := setI u 55 (D+1)
    have dec_ : Executes xs tape (.prim (.dec 56) rfl) s a 8 := by apply Executes.prim; simp [Machine.step,place,a,setI,cnt]
    have copy : Executes xs tape (.prim (.copy 55 50) rfl) a b 8 := by apply Executes.prim; simp [Machine.step,place,b,setR,a,setI,write,xp,val]
    have mul : Executes xs tape (.prim (.mul 50 50 51) rfl) b u 8 := by
      apply Executes.prim; simp [Machine.step,place,u,b,setR,a,setI,write,xp,fp,dp,val,base,show 0≠D by omega,show 1≠D by omega]
    have advance : Executes xs tape (inc 55) u v 8 := by apply Executes.prim; simp [Machine.step,place,v,u,b,setR,a,setI,write,dp]
    have stay (j : ℕ) (hj : j≠D) (z : j≠0) : v.reals j=s.reals j := by simp [v,u,b,setR,a,setI,write,dp,xp,hj,z]
    obtain ⟨t,run,out,frame,regs,ts,tc,to_⟩ := ih v (D+1) (x*factor)
      (by simp [v,u,b,setR,a,setI,write]) (by simp [v,setI,write]) (by simpa [v,u,b,setR,a,setI,write] using xp)
      (by simpa [v,u,b,setR,a,setI,write] using fp) (by omega)
      (by simp [v,u,b,setR,a,setI,write,xp]) ((stay 1 (by omega) (by decide)).trans base)
    have nz : ¬(Guard.zero 56).holds s := by change s.ints 56≠0; omega
    refine ⟨t,?_,?_,fun j z safe=>(frame j z (by omega)).trans (stay j (by omega) z),
      fun j h55 h56=>(regs j h55 h56).trans (by simp [v,u,b,setR,a,setI,write,h55,h56]),ts,tc,to_⟩
    · convert Executes.untilIter nz (dec_.seq (copy.seq (mul.seq advance))) run using 1; omega
    · intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · simp [frame D (by omega) (Or.inl (by omega)),v,u,b,setR,a,setI,write,dp,xp,show D≠0 by omega]
      · change t.reals (D+(j.val+1))=x*factor^(j.val+1)
        rw [show D+(j.val+1)=D+1+j.val by omega,out,pow_succ]; ring

end SeparatedGMM.MachineGeometric
