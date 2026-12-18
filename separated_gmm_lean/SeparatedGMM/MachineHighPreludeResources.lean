import SeparatedGMM.MachineGlobalResources
import SeparatedGMM.MachineHaarLayout
import SeparatedGMM.MachineInitialScale

/-! Uniform charges for the saved-input Haar chart and the original first
scale scan of the high branch. The matrix and panel arrays may be relocated. -/
noncomputable section
namespace SeparatedGMM.MachineHighPreludeResources
open MachineOuterResources MachineJointResources
open MachinePhysicalOffsets PhaseBudget

def rawRows (x : Input) := highRaw x.k (last x+1) (depth (z x)) (batch (z x)) (panel x.s (p x) (z x))
theorem rowsBound : Poly rawRows := ((Bounded.numeral 6800).multiplication dims.2.1).addition
  ((lastCost.1.addition (Bounded.numeral 1)).multiplication
    ((depthPoly.multiplication (batchPoly.multiplication (Bounded.numeral 2))).addition panelPoly))

/-- Every occurrence of the high layout count in this estimate is the
one from the stage's actual finite history. -/
theorem designRows (x : Input) (h : ProjectedCoarse.high (p x) x.s x.R) :
    let a:=ProjectedCoarse.design x.hk x.ks x.hr h
    rawRows x=(HighPhysical.layout x.k (p x) a.r a.n a.N a.T a.L).raw := by
  intro a
  rw [(highCounts x.k (p x) a.r a.L a.n a.N a.T).1]
  have size : 0<a.L := Nat.succ_pos _
  have eq : last x+1=a.L := by rw [last,dif_pos h,Nat.sub_add_cancel size]
  rw [rawRows,eq];rfl

def layoutCharge (p m : ℕ) := 128*p^2+192*p*m+112*p+120*m+352
def haar (x : Input) := layoutCharge (p x) (rawRows x)+MachineHaarPhysical.cost (p x) (rawRows x)

theorem haarExact (x : Input) (s : Machine.State) (dim : s.ints 1240=p x) (rows : s.ints 1245=rawRows x) :
    MachineHaarLayout.setupCost s+MachineHaarPhysical.cost (p x) (rawRows x)=haar x := by
  rw [MachineHaarLayout.setupCostEq s (p x) (rawRows x) dim rows];rfl

theorem haarBound : Poly haar := by
  let C (c : ℕ) := Bounded.numeral (g:=gauge) c
  have rank := dims.2.2.2.2.2
  have layout : Poly (fun x=>layoutCharge (p x) (rawRows x)) := by
    exact (((((C 128).multiplication (rank.power 2)).addition (((C 192).multiplication rank).multiplication rowsBound)).addition
      ((C 112).multiplication rank)).addition ((C 120).multiplication rowsBound)).addition (C 352)
  have qr : Poly (fun x=>MachineHaarPhysical.cost (p x) (rawRows x)) := by
    simp only [MachineHaarPhysical.costEq]
    exact (((((C 152).multiplication (rank.power 3)).addition ((C 408).multiplication (rank.power 2))).addition
      ((C 368).multiplication rank)).addition (C 184)).addition
      (((((C 120).multiplication (rank.power 2)).addition ((C 136).multiplication rank)).addition (C 64)).multiplication rowsBound)
  exact layout.addition qr

def firstScale (x : Input) :=
  (MachinePairStats.cost MachineRealFold.sqDist (p x)+8)+(8+(MachineInitialBand.per (p x)*(3400*x.k)+8))+
    (32*p x+48+(32*x.R+48)+64)

theorem firstScaleBound : Poly firstScale := by
  let C (c : ℕ) := Bounded.numeral (g:=gauge) c
  have rank := dims.2.2.2.2.2
  have sq : Poly (fun x=>MachinePairStats.cost MachineRealFold.sqDist (p x)) :=
    ((C (MachineRealFold.cost MachineRealFold.sqDist+24)).multiplication rank).addition (C 48)
  have per : Poly (fun x=>MachineInitialBand.per (p x)) :=
    ((((sq.addition (C 8)).addition (C 16)).addition ((C 2).multiplication (((C 32).multiplication rank).addition (C 16)))).addition (C 24))
  exact ((sq.addition (C 8)).addition ((C 8).addition ((per.multiplication ((C 3400).multiplication dims.2.1)).addition (C 8)))).addition
    (((((C 32).multiplication rank).addition (C 48)).addition (((C 32).multiplication dims.2.2.2.1).addition (C 48))).addition (C 64))

end SeparatedGMM.MachineHighPreludeResources
