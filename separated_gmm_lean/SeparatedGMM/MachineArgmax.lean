import SeparatedGMM.MachineLoop
import SeparatedGMM.MachineGaussianBatch
import Mathlib.Data.List.MinMax

/-! A left-to-right real-array argmax that agrees with the first-maximizer tie
rule of List.argmax. The scan never writes real memory. -/
noncomputable section
namespace SeparatedGMM.MachineArgmax
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch

def best (f : ℕ → ℝ) : ℕ → ℕ
  | 0=>0
  | n+1=>if f (n+1)≤f (best f n) then best f n else n+1

theorem bestLe (f : ℕ → ℝ) (n : ℕ) : best f n≤n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [best]; split <;> omega

theorem argmaxEq (f : ℕ → ℝ) (n : ℕ) :
    (List.range (n+1)).argmax f=some (best f n) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [List.range_succ,List.argmax_concat,ih]
    by_cases yes : f (n+1)≤f (best f n)
    · simp [best,yes,not_lt.mpr yes]
    · simp [best,yes,lt_of_not_ge yes]

def noop : List Assignment := [.copy 53 53,.copy 53 53,.copy 53 53]
def replace : List Assignment := [.copy 51 50,.copy 53 52]
def select := Stmt.branch (.le 50 51) (assignments noop) (assignments replace)
def body := Stmt.seq select (.seq (inc 50) (inc 52))
def scan := countdown 56 body
def start : List Assignment := [.copy 50 20,.copy 51 20,.inc 50,.const 52 1,.const 53 0,.copy 56 21]
def code := Stmt.seq (assignments start) scan

theorem execute {d obs} (xs : List Bool) (tape : Tape d obs) (s : State) (A n : ℕ) (f : ℕ → ℝ)
    (ap : s.ints 20=A) (np : s.ints 21=n) (rd : ∀ j≤n,s.reals (A+j)=f j) :
    ∃ t, Executes xs tape code s t (72*n+56) ∧ t.ints 53=best f n ∧ t.ints 51=A+best f n ∧
      t.reals=s.reals ∧ (∀ j, j<50 → t.ints j=s.ints j) ∧ t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let a := assigned s start
  have ai (j : ℕ) (hj : j<50) : a.ints j=s.ints j := by
    simp [a,start,assigned,Assignment.act,setI,write,show j≠50 by omega,show j≠51 by omega,show j≠52 by omega,
      show j≠53 by omega,show j≠56 by omega]
  let inv (i : ℕ) (u : State) := u.ints 50=A+(i+1) ∧ u.ints 52=i+1 ∧ u.ints 53=best f i ∧
    u.ints 51=A+best f i ∧ u.reals=s.reals ∧ (∀ j,j<50 → u.ints j=s.ints j) ∧
    u.samples=s.samples ∧ u.coins=s.coins ∧ u.outputRev=s.outputRev
  have init : inv 0 a := by
    refine ⟨by simp [a,start,assigned,Assignment.act,setI,write,ap],rfl,rfl,by simp [a,start,assigned,Assignment.act,setI,write,ap,best],
      rfl,ai,rfl,rfl,rfl⟩
  have one (i : ℕ) (hi : i<n) (u : State) (iv : inv i u) (_cnt : u.ints 56=n-i) :
      ∃ t, Executes xs tape body (setI u 56 (n-(i+1))) t 48 ∧ inv (i+1) t ∧ t.ints 56=n-(i+1) := by
    obtain ⟨p50,p52,p53,p51,pr,pi,ps,pc,po⟩ := iv
    let b := setI u 56 (n-(i+1))
    have test : (Guard.le 50 51).holds b ↔ f (i+1)≤f (best f i) := by
      change u.reals (u.ints 50)≤u.reals (u.ints 51) ↔ _
      rw [pr,p50,p51,rd _ (by omega),rd _ ((bestLe f i).trans (by omega))]
    let choice := (if f (i+1)≤f (best f i) then noop else replace)
    let v := assigned b choice
    have choose : Executes xs tape select b v 32 := by
      by_cases ok : f (i+1)≤f (best f i)
      · simp only [v,choice,if_pos ok]; exact .yes (test.mpr ok) (assignmentsExec xs tape noop b)
      · simp only [v,choice,if_neg ok]; exact .no (test.not.mpr ok) (assignmentsExec xs tape replace b)
    let w := setI v 50 (v.ints 50+1)
    let t := setI w 52 (w.ints 52+1)
    have c50 : Executes xs tape (inc 50) v w 8 := .prim rfl
    have c52 : Executes xs tape (inc 52) w t 8 := .prim rfl
    have vd := assignedData choice b
    refine ⟨t,choose.seq (c50.seq c52),?_,?_⟩
    · have small (j : ℕ) (hj : j<50) : t.ints j=s.ints j := by
        by_cases ok : f (i+1)≤f (best f i) <;> simp [t,w,v,b,choice,ok,noop,replace,assigned,Assignment.act,setI,write,
          show j≠56 by omega,show j≠53 by omega,show j≠51 by omega,show j≠52 by omega,show j≠50 by omega,pi j hj]
      refine ⟨?_,?_,?_,?_,vd.1.trans pr,small,vd.2.2.1.trans ps,vd.2.2.2.1.trans pc,vd.2.2.2.2.trans po⟩
      all_goals by_cases ok : f (i+1)≤f (best f i) <;> simp [t,w,v,b,choice,ok,noop,replace,assigned,Assignment.act,
        setI,write,best,ok,p50,p51,p52,p53,Nat.add_assoc]
    · by_cases ok : f (i+1)≤f (best f i) <;> simp [t,w,v,b,choice,ok,noop,replace,assigned,Assignment.act,setI,write]
  obtain ⟨t,run,⟨_,_,idx,ptr,rest⟩,_⟩ := MachineLoop.invariant xs tape body 56 n 48 inv one 0 (Nat.zero_le _) a init (by exact np)
  refine ⟨t,?_,idx,ptr,rest⟩
  convert (assignmentsExec xs tape start s).seq run using 1
  change _=8*6+_; omega

end SeparatedGMM.MachineArgmax
