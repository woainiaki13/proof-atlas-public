import SeparatedGMM.MachineGaussianBatch

/-! Exact conversion of a public unary counter to a real scalar, using only
the register instructions listed in the card. -/
namespace SeparatedGMM.MachineCast
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch

def loop := countdown 51 (.prim (.add 49 49 50) rfl)

theorem loopExec {d n} (xs : List Bool) (tape : Tape d n) (m : ℕ) (s : State)
    (h : s.ints 51=m) (one : realReg s 50=1) (sep : s.ints 49≠s.ints 50) :
    ∃ t, Executes xs tape loop s t (32*m+8) ∧ realReg t 49=realReg s 49+(m:ℝ) ∧
      (∀ j, j≠51 → t.ints j=s.ints j) ∧ (∀ j, j≠s.ints 49 → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  induction m generalizing s with
  | zero => exact ⟨s,.untilDone (s:=s) (g:=.zero 51) h,by simp,fun _ _=>rfl,fun _ _=>rfl,rfl,rfl,rfl⟩
  | succ m ih =>
    let a := setI s 51 m
    let b := setR a 49 (realReg a 49+realReg a 50)
    have ha : Executes xs tape (.prim (.dec 51) rfl) s a 8 := by apply Executes.prim; simp [a,step,place,setI,h]
    have hb : Executes xs tape (.prim (.add 49 49 50) rfl) a b 8 := .prim rfl
    have ai49 : a.ints 49=s.ints 49 := by simp [a,setI,write]
    have ai50 : a.ints 50=s.ints 50 := by simp [a,setI,write]
    have bm : b.ints 51=m := by simp [b,a,setR,setI,write]
    have bo : realReg b 50=1 := by simpa [realReg,b,setR,write,ai49,ai50,Ne.symm sep,a,setI] using one
    have bp : b.ints 49≠b.ints 50 := by simpa [b,setR,ai49,ai50] using sep
    obtain ⟨t,tail,val,ti,tr,ts,tc,to_⟩ := ih b bm bo bp
    have test : ¬(Guard.zero 51).holds s := by change s.ints 51≠0; omega
    refine ⟨t,?_,?_,?_,?_,ts,tc,to_⟩
    · convert Executes.untilIter test (ha.seq hb) tail using 1; omega
    · have bval : realReg b 49=realReg s 49+1 := by
        have oa : realReg a 50=1 := by simpa [realReg,a,setI,write] using one
        simpa [b,setR,realReg,write,a,setI] using congrArg (fun z => s.reals (s.ints 49)+z) one
      rw [val,bval,Nat.cast_succ]; ring
    · intro j hj; simpa [b,a,setR,setI,write,hj] using ti j hj
    · intro j hj
      rw [tr j (by simpa [b,setR,ai49] using hj)]
      simp [b,a,setR,setI,write,hj]

def setup (src dst : ℕ) : List Assignment := [.copy 51 src,.const 49 dst,.const 50 9]

def cast (src dst : ℕ) := Stmt.seq (assignments (setup src dst)) (.seq (.prim (.literal 49 0) rfl)
  (.seq (.prim (.literal 50 1) rfl) loop))

theorem castExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (src dst : ℕ) (sep : dst≠9) :
    ∃ t, Executes xs tape (cast src dst) s t (32*s.ints src+48) ∧ t.reals dst=(s.ints src:ℝ) ∧
      t.reals 9=1 ∧ (∀ j, j<49 → t.ints j=s.ints j) ∧
      (∀ j, j≠dst → j≠9 → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let a := assigned s (setup src dst)
  let b := setR a 49 0
  let c := setR b 50 1
  have h49 : a.ints 49=dst := rfl
  have h50 : a.ints 50=9 := rfl
  have hb : Executes xs tape (.prim (.literal 49 0) rfl) a b 8 := by apply Executes.prim; simp [b,step,place,setR]
  have hc : Executes xs tape (.prim (.literal 50 1) rfl) b c 8 := by apply Executes.prim; simp [c,step,place,setR]
  have h0 : realReg c 49=0 := by simp [c,b,setR,realReg,write,h49,h50,sep]
  have h1 : realReg c 50=1 := by simp [c,setR,realReg,write]
  obtain ⟨t,ht,rv,ti,tr,ts,tc,tout⟩ := loopExec xs tape (s.ints src) c rfl h1 sep
  refine ⟨t,?_,?_,?_,?_,?_,ts,tc,tout⟩
  · convert (assignmentsExec xs tape (setup src dst) s).seq (hb.seq (hc.seq ht)) using 1
    change _=8*3+_; omega
  · rw [h0,zero_add] at rv
    simpa [realReg,ti 49 (by decide),c,b,setR,h49] using rv
  · rw [tr 9 (by change 9≠dst; exact Ne.symm sep)]
    simpa [realReg,c,b,setR,h50] using h1
  · intro j hj
    have keep (i : ℕ) (h : 49 ≤ i) : j≠i := by omega
    simpa [a,b,c,setR,assigned,setup,Assignment.act,setI,write,keep] using ti j (by omega)
  · intro j h₁ h₂
    rw [tr j (by simpa [c,b,setR,h49] using h₁)]
    simp [c,b,setR,write,h₁,h₂,a,assigned,setup,Assignment.act,setI]

end SeparatedGMM.MachineCast
