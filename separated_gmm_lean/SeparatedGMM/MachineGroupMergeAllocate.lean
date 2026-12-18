import SeparatedGMM.MachineGroupMergeFlags
import SeparatedGMM.MachinePublicTape

/-! Public, address-independent allocation of a merge graph and its two masks. -/
namespace SeparatedGMM.MachineGroupMerge
open Machine MachineCompiler MachineSchedule MachinePublicTape MachineAnnulusFloodSweep

/-- Source inputs are saved by the preceding stage at 1090–1095. -/
def arguments (s : State) : Fin 6 → ℕ :=
  ![s.ints 1090,s.ints 1091,s.ints 1092,s.ints 1093,s.ints 1094,s.ints 1095]
def sourceReg : Fin 6 → Fin 1100 := ![1090,1091,1092,1093,1094,1095]

def flagBase (_m d k heap : ℕ) := heap+k*d
def adjBase (m d k heap : ℕ) := flagBase m d k heap+m
def auxBase (m d k heap : ℕ) := adjBase m d k heap+m*m
def radBase (m d k heap : ℕ) := auxBase m d k heap+m*m
def oldBase (m d k heap : ℕ) := radBase m d k heap+1
def destBase (m d k heap : ℕ) := oldBase m d k heap+m
def countBase (m d k heap : ℕ) := destBase m d k heap+m

def arena (m d k heap : ℕ) (safe : 32≤heap) : Addresses m where
  mat := auxBase m d k heap
  rad := radBase m d k heap
  old := oldBase m d k heap
  dest := destBase m d k heap
  matLow := by unfold auxBase adjBase flagBase;omega
  radLow := by unfold radBase auxBase adjBase flagBase;omega
  oldMatrix := by unfold oldBase radBase;omega
  destMatrix := by unfold destBase oldBase radBase;omega
  oldRad := by unfold oldBase;omega
  destRad := by unfold destBase oldBase;omega
  apart := Or.inl (le_refl _)

theorem safeArena (m d k heap : ℕ) (h : 32≤heap) : FlagLayout (arena m d k heap h) (adjBase m d k heap)
    (flagBase m d k heap) (countBase m d k heap) :=
  ⟨by unfold flagBase;omega,le_rfl,le_rfl,le_rfl,by change oldBase m d k heap + m ≤ countBase m d k heap;unfold countBase destBase;omega,le_rfl⟩

def mergeTable : List (Expr 6) :=
  let m : Expr 6 := .var 0
  let d : Expr 6 := .var 1
  let k : Expr 6 := .var 4
  let out : Expr 6 := .var 5
  let flags := .plus out (.times k d)
  let adj := .plus flags m
  let aux := .plus adj (.times m m)
  let rad := .plus aux (.times m m)
  let old := .plus rad (.nat 1)
  let dest := .plus old m
  [m,d,.var 2,adj,.var 3]++List.replicate 15 (.nat 0)++
  [k,out,flags,aux,old,dest,rad,.plus dest m]

def allocate := compileList 1100 (mergeTable.map (reindex sourceReg))
def allocationCost := costList mergeTable

private theorem renameCost {a b : ℕ} (r : Fin a → Fin b) (e : Expr a) :
    (reindex r e).cost=reindex r e.cost := by induction e <;> simp_all [reindex,Expr.cost]

private theorem renameList {a b : ℕ} (r : Fin a → Fin b) (es : List (Expr a)) :
    costList (es.map (reindex r))=reindex r (costList es) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [costList,reindex,ih,renameCost]

theorem allocationPolynomial : ∃ B e : ℕ,∀ a : Fin 6 → ℕ,
    allocationCost.eval a≤B*(a 0+a 1+a 4+1)^e := by
  obtain ⟨B,e,b⟩ := polynomialBound allocationCost
  refine ⟨B,e,fun a=>?_⟩
  have eq : allocationCost.eval a=allocationCost.eval ![a 0,a 1,0,0,a 4,0] := rfl
  rw [eq];apply b _ _ (by omega);intro j;fin_cases j <;> simp <;> omega

structure PortTable (s : State) (m d src dp k heap : ℕ) : Prop where
  size : s.ints 1100=m
  width : s.ints 1101=d
  source : s.ints 1102=src
  adjacency : s.ints 1103=adjBase m d k heap
  threshold : s.ints 1104=dp
  groups : s.ints 1120=k
  output : s.ints 1121=heap
  flags : s.ints 1122=flagBase m d k heap
  aux : s.ints 1123=auxBase m d k heap
  old : s.ints 1124=oldBase m d k heap
  dest : s.ints 1125=destBase m d k heap
  radius : s.ints 1126=radBase m d k heap
  count : s.ints 1127=countBase m d k heap

theorem PortTable.flagsReady {s m d src dp k heap} (v : PortTable s m d src dp k heap) (safe : 32≤heap) :
    FlagPorts s (arena m d k heap safe) (adjBase m d k heap) (flagBase m d k heap) (countBase m d k heap) :=
  ⟨v.size,v.adjacency,v.flags,v.aux,v.old,v.dest,v.radius,v.count⟩

theorem allocateExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) :
    let a := arguments s
    ∃ t, Executes xs tape allocate s t (allocationCost.eval a) ∧
      PortTable t (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) ∧
      (∀ j<1100,t.ints j=s.ints j) ∧ MachineNatural.SameData s t := by
  intro a
  let v := fun j : Fin 1100 => s.ints j.val
  obtain ⟨t,ex,vals,low,data_⟩ := compileListExec xs tape (mergeTable.map (reindex sourceReg)) 1100
    (le_refl _) v s (fun _ => rfl)
  have orig : (fun j => v (sourceReg j))=a := by funext j;fin_cases j <;> rfl
  rw [renameList,evalReindex,orig] at ex
  have out (j : Fin mergeTable.length) : t.ints (1100+j.val)=(mergeTable.get j).eval a := by
    have hj : j.val<(mergeTable.map (reindex sourceReg)).length := by simpa only [List.length_map] using j.isLt
    simpa [orig] using vals ⟨j.val,hj⟩
  have vout (j : Fin 28) := out (show Fin mergeTable.length from j)
  exact ⟨t,ex,⟨vout 0,vout 1,vout 2,vout 3,vout 4,vout 20,vout 21,vout 22,vout 23,vout 24,vout 25,vout 26,vout 27⟩,low,data_⟩

end SeparatedGMM.MachineGroupMerge
