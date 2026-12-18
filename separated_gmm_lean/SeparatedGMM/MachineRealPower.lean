import SeparatedGMM.MachineArithmetic
import SeparatedGMM.MachineLoop

/-! Public-exponent real powering by a counted machine loop. -/
noncomputable section
namespace SeparatedGMM.MachineRealPower
open Machine MachineCompiler MachineInput MachineOutput MachineSigns

def code := countdown 56 (.prim (.mul 50 50 51) rfl)
theorem execute {d n} (xs : List Bool) (tape : Tape d n) (m : ℕ) (s : State) (D F : ℕ) (x factor : ℝ)
    (cnt : s.ints 56=m) (dp : s.ints 50=D) (fp : s.ints 51=F) (sep : D≠F)
    (val : s.reals D=x) (base : s.reals F=factor) :
    ∃ t, Executes xs tape code s t (32*m+8) ∧ t.reals D=x*factor^m ∧
      (∀ j, j≠D → t.reals j=s.reals j) ∧ (∀ j, j≠56 → t.ints j=s.ints j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  induction m generalizing s x with
  | zero => exact ⟨s,.untilDone (g:=.zero 56) (s:=s) cnt,by simpa using val,fun _ _=>rfl,fun _ _=>rfl,rfl,rfl,rfl⟩
  | succ m ih =>
    let a := setI s 56 m
    let b := setR a 50 (x*factor)
    have dec_ : Executes xs tape (.prim (.dec 56) rfl) s a 8 := by apply Executes.prim; simp [Machine.step,place,a,setI,cnt]
    have ai (j : ℕ) (h : j≠56) : a.ints j=s.ints j := by simp [a,setI,write,h]
    have op : Executes xs tape (.prim (.mul 50 50 51) rfl) a b 8 := by
      apply Executes.prim; simp [Machine.step,place,b,setR,dp,fp,a,setI,write,val,base]
    have br (j : ℕ) (hj : j≠D) : b.reals j=s.reals j := by simp [b,setR,a,setI,write,dp,hj]
    obtain ⟨t,run,v,tr,ti,ts,tc,to_⟩ := ih b (x*factor) (by simp [b,setR,a,setI,write])
      (by simpa [b,setR,ai] using dp) (by simpa [b,setR,ai] using fp)
      (by simp [b,setR,a,setI,write,dp]) ((br F sep.symm).trans base)
    have nz : ¬(Guard.zero 56).holds s := by change s.ints 56≠0; omega
    refine ⟨t,?_,?_,fun j hj=>(tr j hj).trans (br j hj),fun j hj=>(ti j hj).trans (ai j hj),ts,tc,to_⟩
    · convert Executes.untilIter nz (dec_.seq op) run using 1; omega
    · rw [v,pow_succ]; ring


open MachineGaussianBatch

def route (D F nr : ℕ) : List Assignment := [.const 50 D,.const 51 F,.copy 56 nr]
def power (D F nr : ℕ) := Stmt.seq (assignments (route D F nr)) code

theorem powerAt {d n} (xs : List Bool) (tape : Tape d n) (s : State) (D F nr m : ℕ) (x factor : ℝ)
    (small : nr<50) (cnt : s.ints nr=m) (sep : D≠F) (val : s.reals D=x) (base : s.reals F=factor) :
    ∃ t, Executes xs tape (power D F nr) s t (32*m+32) ∧ t.reals D=x*factor^m ∧
      (∀ j, j≠D → t.reals j=s.reals j) ∧ (∀ j, j<50 → t.ints j=s.ints j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let a := assigned s (route D F nr)
  have av (j : ℕ) (hj : j<50) : a.ints j=s.ints j := by
    simp [a,route,assigned,Assignment.act,setI,write,show j≠50 by omega,show j≠51 by omega,show j≠56 by omega]
  have an : a.ints 56=m := by
    simp [a,route,assigned,Assignment.act,setI,write,show nr≠50 by omega,show nr≠51 by omega,cnt]
  obtain ⟨t,run,v,tr,ti,ts,tc,to_⟩ := execute xs tape m a D F x factor an rfl rfl sep val base
  refine ⟨t,?_,v,tr,fun j hj=>(ti j (by omega)).trans (av j hj),ts,tc,to_⟩
  convert (assignmentsExec xs tape (route D F nr) s).seq run using 1
  change _=8*3+_; omega

end SeparatedGMM.MachineRealPower
