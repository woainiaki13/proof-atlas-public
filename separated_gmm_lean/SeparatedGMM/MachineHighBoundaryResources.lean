import SeparatedGMM.MachineHighPreludeResources
import SeparatedGMM.MachineHighScalarLayout
import SeparatedGMM.MachineHighScalars
import SeparatedGMM.MachineHighLiftOut

/-! Actual scalar ports and final coordinate lift of the high-dimensional
branch. The scalar allocator charge is independent of both physical pointers. -/
noncomputable section
namespace SeparatedGMM.MachineHighBoundaryResources
open MachineOuterResources MachineHighPreludeResources MachineJointResources MachineSchedule MachinePublicTape

private def normalizedTable : List (Expr 2) :=
  let marker : Expr 2 := .plus (.nat 0) (.times (.var 1) (.var 0))
  (List.range 16).map (fun i => if i=3 then .nat 0 else .plus marker (.nat i))

def scalarCells (x : Input) := (costList normalizedTable).eval ![p x,rawRows x]+128
theorem scalarCellsExact (x : Input) (s : Machine.State) (dim : s.ints 1240=p x) (rows : s.ints 1245=rawRows x) :
    (costList MachineHighScalarLayout.table).eval (fun i=>s.ints i)+128=scalarCells x := by
  have e : (costList MachineHighScalarLayout.table).eval (fun i=>s.ints i) =
      (costList normalizedTable).eval ![s.ints 1240,s.ints 1245] := rfl
  rw [e,dim,rows];rfl

theorem scalarCellsBound : Poly scalarCells := by
  have base : Poly (fun x=>(costList normalizedTable).eval ![p x,rawRows x]) := by
    apply Bounded.expression;intro i;fin_cases i;exacts [dims.2.2.2.2.2,rowsBound]
  exact base.addition (Bounded.numeral 128)

def scalarValues (x : Input) :=
  (32*p x+48+(32*PhaseBudget.depth (z x)+48))+(8*MachineHighScalars.ptrs.length+8*MachineHighScalars.ops_.length)
theorem scalarValuesBound : Poly scalarValues := by
  let C (c : ℕ) := Bounded.numeral (g:=gauge) c
  exact ((((C 32).multiplication dims.2.2.2.2.2).addition (C 48)).addition (((C 32).multiplication depthPoly).addition (C 48))).addition
    (C (8*MachineHighScalars.ptrs.length+8*MachineHighScalars.ops_.length))

theorem lift : Poly (fun x=>MachineHighLiftOut.cost x.k (p x) x.d) := by
  let C (c : ℕ) := Bounded.numeral (g:=gauge) c
  have r:=dims.2.2.2.2.2
  have d:=dims.1
  have k:=dims.2.1
  have one : Poly (fun x=>MachineAffineReadoutLift.cost (p x) x.d) := by
    simp only [MachineAffineReadoutLift.costFormula]
    exact (((((C 56).multiplication r).multiplication d).addition ((C 80).multiplication r)).addition
      ((C 48).multiplication d)).addition (C 88)
  have per : Poly (fun x=>MachineHighLift.per (p x) x.d) :=
    (((one.addition (((C 32).multiplication r).addition (C 16))).addition
      (((C 32).multiplication d).addition (C 16))).addition (C 24))
  exact (C (8*MachineHighLiftOut.init.length)).addition (((per.multiplication k).addition (C 8)).addition (C 8))

end SeparatedGMM.MachineHighBoundaryResources
