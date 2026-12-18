import SeparatedGMM.MachineAffineLowPanel
import SeparatedGMM.MachineAffineReadout
import SeparatedGMM.MachineAnnulusEnumeration
import SeparatedGMM.MachineUpperFrame

/-! Compute the disjoint scratch regions for all low-branch candidates and all k
readout rows. Public address calculations use only integer machine instructions. -/
namespace SeparatedGMM.MachineAffineLowLayout
open Machine MachineCompiler MachineInput MachineSchedule MachinePublicTape MachineGaussianBatch
open MachineAffineSchedule MachineAffineFresh MachineAffineSpatial MachineAffineTranspose

structure Buffers where
  old : ℕ
  dest : ℕ
  masks : ℕ
  cards : ℕ
  flags : ℕ
  output : ℕ
  count : ℕ
  transposed : ℕ
  means : ℕ
  result : ℕ

def buffers (mat k p m : ℕ) : Buffers :=
  let old := mat+m*m
  let dest := old+m
  let masks := dest+m
  let count := m*m*m
  let cards := masks+count*m
  let flags := cards+count
  let out := flags+count
  let tr := out+k*m
  let means := tr+p*m
  ⟨old,dest,masks,cards,flags,out,count,tr,means,means+k*p⟩

def scanLayout (mat k p m : ℕ) (lo : 32≤mat) : MachineAnnulusTable.Layout m :=
  ⟨mat,(buffers mat k p m).old,(buffers mat k p m).dest,11,(buffers mat k p m).masks,
    (buffers mat k p m).cards,(buffers mat k p m).flags,by omega,le_rfl,by dsimp [buffers]; omega,
    Or.inl le_rfl,by decide,by dsimp [buffers]; omega,by dsimp [buffers]; omega,
    by dsimp [buffers]; omega,le_rfl,le_rfl,le_rfl⟩

def metric (d k N m p : ℕ) := distanceBase d k N m p

theorem metricLo (d k N m p : ℕ) : 32≤metric d k N m p := by
  dsimp [metric,distanceBase,projectedBase,rawBase,basis,powered,work,source,cov,MachineAffineSchedule.means,transposed,base]; omega

def numbers (d k N m p : ℕ) := buffers (metric d k N m p) k p m

def numericalLayout (d k N m p : ℕ) (pk : p≤k) (pos : 0<m) : MachineAffineReadout.Layout k d p m := by
  let b := numbers d k N m p
  have originLo : 32≤MachineAffineSchedule.means d k N := by dsimp [MachineAffineSchedule.means,transposed,base]; omega
  have ob : MachineAffineSchedule.means d k N+d≤basis d k N := by dsimp [basis,powered,work,source,cov]; omega
  have bb : basis d k N+p*d≤projectedBase d k N m := by
    have := Nat.mul_le_mul_right d pk; dsimp [projectedBase,rawBase]; omega
  have pb : projectedBase d k N m+m*p≤b.output := by dsimp [b,numbers,metric,buffers,distanceBase]; omega
  have len : (m-1)*p+p=m*p := by rw [←Nat.succ_mul,show (m-1).succ=m by omega]
  have ot : b.output≤b.transposed := Nat.le_add_right _ _
  exact ⟨projectedBase d k N m,b.output,MachineAffineSchedule.means d k N,basis d k N,b.transposed,b.means,b.result,
    by omega,by omega,originLo,by omega,by rw [Nat.add_assoc,len]; omega,le_rfl,
    by omega,by omega,le_rfl,le_rfl⟩

def stage : List Assignment := [.copy 5 205,.copy 6 206,.copy 7 204]
def args (x : Fin 5 → ℕ) (m p mat : ℕ) : Fin 8 → ℕ := ![x 0,x 1,x 2,x 3,x 4,m,p,mat]
def table : List (Expr 8) :=
  let mat : Expr 8 := .var 7
  let k : Expr 8 := .var 1
  let m : Expr 8 := .var 5
  let p : Expr 8 := .var 6
  let old := Expr.plus mat (.times m m)
  let dest := Expr.plus old m
  let masks := Expr.plus dest m
  let count := Expr.times (.times m m) m
  let cards := Expr.plus masks (.times count m)
  let flags := Expr.plus cards count
  let out := Expr.plus flags count
  let tr := Expr.plus out (.times k m)
  let means := Expr.plus tr (.times p m)
  [old,dest,masks,cards,flags,out,count,tr,means,.plus means (.times k p)]

structure Book (s : State) (b : Buffers) : Prop where
  old : s.ints 210=b.old
  dest : s.ints 211=b.dest
  masks : s.ints 212=b.masks
  cards : s.ints 213=b.cards
  flags : s.ints 214=b.flags
  output : s.ints 215=b.output
  count : s.ints 216=b.count
  tr : s.ints 217=b.transposed
  means : s.ints 218=b.means
  result : s.ints 219=b.result

def plan := Stmt.seq (assignments stage) (compileList 210 table)

theorem planExec {d n N m p} (xs : List Bool) (tape : Tape d n) (s : State) (x : Fin 5 → ℕ)
    (regs : ∀ j : Fin 5,s.ints j=x j) (f : Stored s d (x 1) N m p) :
    let mat := metric d (x 1) N m p
    ∃ t, Executes xs tape plan s t (24+(costList table).eval (args x m p mat)) ∧
      Book t (buffers mat (x 1) p m) ∧ Stored t d (x 1) N m p ∧
      (∀ j : Fin 5,t.ints j=x j) ∧ t.reals=s.reals ∧ Streams s t := by
  intro mat
  let a := assigned s stage
  have keep (j : ℕ) (hj : j<5 ∨ 7<j) : a.ints j=s.ints j := by
    simp [a,stage,assigned,Assignment.act,setI,write,show j≠5 by omega,show j≠6 by omega,show j≠7 by omega]
  have ar (j : Fin 8) : a.ints j=args x m p mat j := by
    fin_cases j
    · exact (keep 0 (by decide)).trans (regs 0)
    · exact (keep 1 (by decide)).trans (regs 1)
    · exact (keep 2 (by decide)).trans (regs 2)
    · exact (keep 3 (by decide)).trans (regs 3)
    · exact (keep 4 (by decide)).trans (regs 4)
    · exact f.count
    · exact f.rank
    · exact f.distances
  obtain ⟨t,ht,value,ti,td⟩ := compileListExec xs tape table 210 (by decide) _ a ar
  have v (j : Fin 10) := value (show Fin table.length from j)
  have tr (j : ℕ) (hj : j<210) (safe : j<5 ∨ 7<j) := (ti j hj).trans (keep j safe)
  refine ⟨t,(assignmentsExec xs tape stage s).seq ht,⟨v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9⟩,
    ⟨(tr _ (by decide) (by decide)).trans f.origin,(tr _ (by decide) (by decide)).trans f.basis_,
    (tr _ (by decide) (by decide)).trans f.raw,(tr _ (by decide) (by decide)).trans f.projected,
    (tr _ (by decide) (by decide)).trans f.distances,(tr _ (by decide) (by decide)).trans f.count,
    (tr _ (by decide) (by decide)).trans f.rank⟩,fun j=>(tr _ (by omega) (by omega)).trans (regs j),td.1,
    td.2.2.1,td.2.2.2.1,td.2.2.2.2,td.2.1⟩
end SeparatedGMM.MachineAffineLowLayout
