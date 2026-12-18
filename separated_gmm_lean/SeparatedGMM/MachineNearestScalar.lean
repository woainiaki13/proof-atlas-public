import SeparatedGMM.MachineLoop
import SeparatedGMM.MachineSigns
import SeparatedGMM.BasinNearest
/-! Straight-line real and integer instructions for the original-space nearest
center classifier and its squared-distance kernel. -/
namespace SeparatedGMM.MachineBasinNearest
open Machine MachineCompiler MachineInput MachineOutput MachineSigns

inductive Atom where
  | num (i n : ℕ) | mov (i j : ℕ) | inc (i : ℕ) | dec (i : ℕ)
  | lit (i : ℕ) (v : ℚ) | copy (i j : ℕ) | add (i j k : ℕ) | sub (i j k : ℕ) | mul (i j k : ℕ)

def Atom.cmd : Atom → Stmt
  | .num i n => .prim (.iconst i n) rfl
  | .mov i j => .prim (.icopy i j) rfl
  | .inc i => .prim (.inc i) rfl
  | .dec i => .prim (.dec i) rfl
  | .lit i v => .prim (.literal i v) rfl
  | .copy i j => .prim (.copy i j) rfl
  | .add i j k => .prim (.add i j k) rfl
  | .sub i j k => .prim (.sub i j k) rfl
  | .mul i j k => .prim (.mul i j k) rfl

def Atom.act (s : State) : Atom → State
  | .num i n => setI s i n
  | .mov i j => setI s i (s.ints j)
  | .inc i => setI s i (s.ints i+1)
  | .dec i => setI s i (s.ints i-1)
  | .lit i v => setR s i v
  | .copy i j => setR s i (realReg s j)
  | .add i j k => setR s i (realReg s j+realReg s k)
  | .sub i j k => setR s i (realReg s j-realReg s k)
  | .mul i j k => setR s i (realReg s j*realReg s k)

def block : List Atom → Stmt
  | [] => .skip
  | a::ops => .seq a.cmd (block ops)
def runBlock (ops : List Atom) (s : State) := ops.foldl Atom.act s

theorem blockExec {d n} (xs : List Bool) (tape : Tape d n) (ops : List Atom) (s : State) :
    Executes xs tape (block ops) s (runBlock ops s) (8*ops.length) := by
  induction ops generalizing s with
  | nil => exact .skip s
  | cons a more ih =>
    have first : Executes xs tape a.cmd s (a.act s) 8 := by cases a <;> exact .prim rfl
    convert first.seq (ih (a.act s)) using 1; simp +arith

structure IO (s t : State) : Prop where
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev
  inputPos : t.inputPos=s.inputPos

theorem IO.refl (s : State) : IO s s := ⟨rfl,rfl,rfl,rfl⟩
theorem IO.trans {s t u : State} (a : IO s t) (b : IO t u) : IO s u :=
  ⟨b.samples.trans a.samples,b.coins.trans a.coins,b.output.trans a.output,b.inputPos.trans a.inputPos⟩

theorem runIO (ops : List Atom) (s : State) : IO s (runBlock ops s) := by
  induction ops generalizing s with
  | nil => exact IO.refl _
  | cons a ops ih =>
    have h : IO s (a.act s) := by cases a <;> exact ⟨rfl,rfl,rfl,rfl⟩
    exact h.trans (ih _)

def coordOps : List Atom := [.sub 483 480 476,.mul 483 483 483,.add 482 482 483,.inc 480,.inc 476]
def distSetup : List Atom := [.mov 480 473,.mov 481 472,.lit 482 0]
def distance := Stmt.seq (block distSetup) (countdown 481 (block coordOps))
def distCost (d : ℕ) := 64*d+32

structure DistFrame (s t : State) (d : ℕ) : Prop extends IO s t where
  row : t.ints 480=s.ints 473+d
  center : t.ints 476=s.ints 476+d
  ints : ∀ j, j≠480 → j≠476 → j≠481 → t.ints j=s.ints j
  cells : ∀ j, 2≤j → t.reals j=s.reals j

theorem distanceExec {D n} (xs : List Bool) (tape : Tape D n) (d : ℕ) (s : State)
    (dim : s.ints 472=d) (acc : s.ints 482=0) (tmp : s.ints 483=1)
    (row : 2≤s.ints 473) (cent : 2≤s.ints 476) :
    ∃ t, Executes xs tape distance s t (distCost d) ∧ DistFrame s t d ∧
      t.reals 0=∑ j : Fin d, (s.reals (s.ints 473+j.val)-s.reals (s.ints 476+j.val))^2 := by
  let a := runBlock distSetup s
  let value (j : ℕ) := (s.reals (s.ints 473+j)-s.reals (s.ints 476+j))^2
  let inv (i : ℕ) (u : State) := u.ints 480=s.ints 473+i ∧ u.ints 476=s.ints 476+i ∧
    (∀ j, j≠480 → j≠476 → j≠481 → u.ints j=s.ints j) ∧
    (∀ j, 2≤j → u.reals j=s.reals j) ∧ IO s u ∧ u.reals 0=∑ j ∈ Finset.range i,value j
  have ia : inv 0 a := by
    refine ⟨by simp [a,distSetup,runBlock,Atom.act,setI,setR,write],by simp [a,distSetup,runBlock,Atom.act,setI,setR,write],?_,?_,runIO _ _,?_⟩
    · intro j h₁ h₂ h₃; simp [a,distSetup,runBlock,Atom.act,setI,setR,write,h₁,h₃]
    · intro j hj; simp [a,distSetup,runBlock,Atom.act,setI,setR,write,acc,show j≠0 by omega]
    · simp [a,distSetup,runBlock,Atom.act,setI,setR,write,acc]
  have ac : a.ints 481=d-0 := by simp [a,distSetup,runBlock,Atom.act,setI,setR,write,dim]
  have one (i : ℕ) (_ : i<d) (u : State) (hu : inv i u) (_ : u.ints 481=d-i) :
      ∃ t, Executes xs tape (block coordOps) (setI u 481 (d-(i+1))) t 40 ∧ inv (i+1) t ∧ t.ints 481=d-(i+1) := by
    let v := setI u 481 (d-(i+1))
    let t := runBlock coordOps v
    obtain ⟨ui,uc,keep,cells,io_,sum⟩ := hu
    have ua := (keep 482 (by decide) (by decide) (by decide)).trans acc
    have ub := (keep 483 (by decide) (by decide) (by decide)).trans tmp
    have x : u.reals (u.ints 480) = s.reals (s.ints 473+i) := by rw [ui,cells _ (by omega)]
    have y : u.reals (u.ints 476) = s.reals (s.ints 476+i) := by rw [uc,cells _ (by omega)]
    refine ⟨t,blockExec xs tape coordOps v,⟨?_,?_,?_,?_,io_.trans ((show IO u v from ⟨rfl,rfl,rfl,rfl⟩).trans (runIO _ _)),?_⟩,?_⟩
    · simp +arith [t,v,runBlock,coordOps,Atom.act,setI,setR,write,ui]
    · simp +arith [t,v,runBlock,coordOps,Atom.act,setI,setR,write,uc]
    · intro j h₁ h₂ h₃; simp [t,v,runBlock,coordOps,Atom.act,setI,setR,write,h₁,h₂,h₃,keep j h₁ h₂ h₃]
    · intro j hj; simp [t,v,runBlock,coordOps,Atom.act,setI,setR,write,ua,ub,show j≠0 by omega,show j≠1 by omega,cells j hj]
    · simp [t,v,runBlock,coordOps,Atom.act,setI,setR,realReg,write,ua,ub,sum,x,y,Finset.sum_range_succ,value,pow_two]
    · simp [t,v,runBlock,coordOps,Atom.act,setI,setR,write]
  obtain ⟨t,ex,iv,_⟩ := MachineLoop.invariant xs tape _ 481 d 40 inv one 0 (by omega) a ia ac
  refine ⟨t,?_,⟨iv.2.2.2.2.1,iv.1,iv.2.1,iv.2.2.1,iv.2.2.2.1⟩,?_⟩
  · convert (blockExec xs tape distSetup s).seq ex using 1; unfold distCost; simp [distSetup]; omega
  · rw [iv.2.2.2.2.2,← Fin.sum_univ_eq_sum_range]

end SeparatedGMM.MachineBasinNearest
