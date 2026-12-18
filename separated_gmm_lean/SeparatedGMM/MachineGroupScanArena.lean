import SeparatedGMM.MachineGroupScan
import SeparatedGMM.MachinePublicTape
import SeparatedGMM.MachineBasinRegisters

/-! Allocate reusable flood masks and a temporary packed output after the graph.
The original raw panel and its reserved transpose remain before the adjacency. -/
noncomputable section
namespace SeparatedGMM.MachineGroupScanArena
open Machine MachineCompiler MachineInput MachineSigns MachineGaussianBatch MachineSchedule MachinePublicTape
open MachineGroupScan MachineAnnulusFloodSweep

structure Bounds (m q rows cols edges tail threshold rad zeroPtr : ℕ) : Prop where
  rowsLo : 30≤rows
  colsLo : 30≤cols
  rowsEnd : rows+m*q≤edges
  colsEnd : cols+q*m≤edges
  adj : 30≤edges
  sep : edges+m*m≤tail
  tLo : 30≤threshold
  tEnd : threshold<edges
  rLo : 30≤rad
  rEnd : rad<edges
  zLo : 30≤zeroPtr
  zEnd : zeroPtr<edges

def layout {m q rows cols edges tail threshold rad zeroPtr}
    (h : Bounds m q rows cols edges tail threshold rad zeroPtr) : Arena m q :=
  let pivot := tail+m*m
  let old := pivot+1
  let dest := old+m
  let count := dest+m
  let f : Addresses m := ⟨tail,old,dest,pivot,by have:=h.adj;have:=h.sep;omega,
    by have:=h.adj;have:=h.sep;omega,by dsimp [old,pivot];omega,by dsimp [dest,old,pivot];omega,
    by dsimp [old];omega,by dsimp [old,dest];omega,Or.inl (by rfl)⟩
  ⟨f,rows,cols,edges,rad,threshold,zeroPtr,count,count+1,h.rowsLo,h.colsLo,h.rowsEnd,h.colsEnd,h.adj,h.sep,le_rfl,
    by dsimp [f,count,dest];omega,le_rfl,h.rLo,h.rEnd,h.tLo,h.tEnd,h.zLo,h.zEnd,by omega⟩

def ports : Fin 2→Fin 942 := ![940,941]
def req : List Assignment := [.copy 940 1032,.copy 941 2104]
def params : List (Expr 2) :=
  let m := Expr.var 0
  let tail := Expr.var 1
  let pivot := Expr.plus tail (.times m m)
  let old := Expr.plus pivot (.nat 1)
  let dst := Expr.plus old m
  let count := Expr.plus dst m
  [pivot,old,dst,count,.plus count (.nat 1)]
def maps : List Assignment := [.copy 901 2103,.copy 902 2102,.copy 905 1032,.copy 906 1024,
  .copy 907 2104,.copy 908 951,.copy 909 952,.copy 910 950,.copy 911 379,
  .copy 913 1077,.copy 914 953,.copy 915 1078,.copy 916 1076,.copy 903 954]
def cmd := Stmt.seq (assignments req) (.seq (compileList 950 (params.map (reindex ports))) (assignments maps))
def cost (m tail : ℕ) := 16+(costList params).eval ![m,tail]+8*maps.length

structure Inputs (s : State) (m q rows cols edges tail threshold rad zeroPtr : ℕ) : Prop where
  mReg : s.ints 1032=m
  qReg : s.ints 1024=q
  rowsReg : s.ints 2103=rows
  colsReg : s.ints 2102=cols
  tailReg : s.ints 2104=tail
  edgesReg : s.ints 379=edges
  thresholdReg : s.ints 1077=threshold
  radiusReg : s.ints 1076=rad
  zeroReg : s.ints 1078=zeroPtr

set_option maxRecDepth 18000 in
private theorem frame : MachineBasinRegisters.safe (fun j => decide (j<900 ∨ 999<j)) cmd := by decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem execute {d n m q rows cols edges tail threshold rad zeroPtr} (xs : List Bool) (tape : Tape d n)
    (s : State) (h : Bounds m q rows cols edges tail threshold rad zeroPtr)
    (ins : Inputs s m q rows cols edges tail threshold rad zeroPtr) :
    ∃ t, Executes xs tape cmd s t (cost m tail) ∧ Fixed t (layout h) ∧
      t.ints 901=rows ∧ t.ints 903=(layout h).dst ∧
      (∀ j,j<900 ∨ 999<j → t.ints j=s.ints j) ∧ MachineNatural.SameData s t := by
  let a := assigned s req
  let input := fun i : Fin 942 => a.ints i
  obtain ⟨u,ex,get,low,dat⟩ := compileListExec xs tape (params.map (reindex ports)) 950 (by decide) input a (fun _=>rfl)
  let t := assigned u maps
  have e := (assignmentsExec xs tape req s).seq (ex.seq (assignmentsExec xs tape maps u))
  have keep {j : ℕ} (lt : j<900 ∨ 999<j) := MachineBasinRegisters.intsKeep e frame (j:=j) (by simpa only [decide_eq_true_eq] using lt)
  have first (j : Fin 2) : input (ports j)=(![m,tail] : Fin 2→ℕ) j := by
    fin_cases j
    · exact ins.mReg
    · exact ins.tailReg
  have vv (i : Fin 5) : u.ints (950+i.val)=((params.get ⟨i,i.isLt⟩).eval ![m,tail]) := by
    have w := get ⟨i,by simpa only [List.length_map] using (show i.val<params.length from i.isLt)⟩
    simpa only [List.get_eq_getElem,List.getElem_map,evalReindex,funext first] using w
  have hi (j : ℕ) (src : 999<j ∨ j=379) : u.ints j=s.ints j := by
    have fr : MachineBasinRegisters.safe (fun k => decide (999<k ∨ k=379))
        (.seq (assignments req) (compileList 950 (params.map (reindex ports)))) := by decide
    exact MachineBasinRegisters.intsKeep ((assignmentsExec xs tape req s).seq ex) fr (by simpa only [decide_eq_true_eq] using src)
  have fixed : Fixed t (layout h) := by
    refine ⟨(hi _ (by decide)).trans ins.mReg,(hi _ (by decide)).trans ins.qReg,(hi _ (by decide)).trans ins.colsReg,
      (hi _ (by decide)).trans ins.tailReg,vv 1,vv 2,vv 0,(hi _ (by decide)).trans ins.edgesReg,
      (hi _ (by decide)).trans ins.thresholdReg,vv 3,(hi _ (by decide)).trans ins.zeroReg,(hi _ (by decide)).trans ins.radiusReg⟩
  have fee : (costList (params.map (reindex ports))).eval input=(costList params).eval ![m,tail] := by
    rw [show costList (params.map (reindex ports))=reindex ports (costList params) from rfl,evalReindex,funext first]
  refine ⟨t,?_,fixed,(hi _ (by decide)).trans ins.rowsReg,vv 4,fun _ hp=>keep hp,dat⟩
  convert e using 1
  unfold cost; rw [fee];change 16+_+_=8*2+(_+_);omega

end SeparatedGMM.MachineGroupScanArena
