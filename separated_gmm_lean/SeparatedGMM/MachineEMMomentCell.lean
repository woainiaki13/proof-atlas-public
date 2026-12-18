import SeparatedGMM.MachineEMArith
import SeparatedGMM.ObservedEM

/-! The physical cell operations for the three additive sufficient statistics
of the observed update. Each update reads the same normalized responsibility,
which is kept in scalar cell 10. -/
namespace SeparatedGMM.MachineEMMomentCell
open Machine MachineCompiler MachineEMLoops MachineEMArith ObservedEM

def mass : List Scalar := [.plus 46 46 10]
def coordinate : List Scalar := [.sub 6 47 48,.div 6 6 12,.mul 15 6 6,.plus 7 7 15,
  .mul 15 10 6,.plus 46 46 15]
def radial : List Scalar := [.mul 15 10 7,.plus 46 46 15]

theorem massSpec (s : State) :
    Valid s mass ∧ readR (MachineEMArith.run s mass) 46=readR s 46+readR s 10 := by
  simp [mass,Valid,MachineEMArith.run,Scalar.run,Scalar.valid]

theorem coordSpec (s : State) (f : Fixed s) (arr : 22<s.ints (ptr 46))
    (zero : readR s 0=0) (sp : 0<readR s 12) :
    let zc := (readR s 47-readR s 48)/readR s 12
    Valid s coordinate ∧
      readR (MachineEMArith.run s coordinate) 46=readR s 46+readR s 10*zc ∧
      readR (MachineEMArith.run s coordinate) 7=readR s 7+zc^2 := by
  have ne (j : ℕ) (hj : j≤22) : s.ints (ptr 46)≠j := by omega
  have en (j : ℕ) (hj : j≤22) : j≠s.ints (ptr 46) := by omega
  simp [coordinate,Valid,MachineEMArith.run,Scalar.run,Scalar.valid,f 0 (by decide),f 6 (by decide),
    f 7 (by decide),f 10 (by decide),f 12 (by decide),f 15 (by decide),zero,sp,sq,
    ne 6 (by decide),ne 7 (by decide),ne 15 (by decide),en 7 (by decide)]

theorem radialSpec (s : State) (f : Fixed s) (arr : 22<s.ints (ptr 46)) :
    Valid s radial ∧ readR (MachineEMArith.run s radial) 46=readR s 46+readR s 10*readR s 7 := by
  simp [radial,Valid,MachineEMArith.run,Scalar.run,Scalar.valid,f 15 (by decide),
    show s.ints (ptr 46)≠15 by omega]

/-- The concrete increments consumed by the batch scan are exactly the three
summands in the finite-sample probability theorem. -/
theorem physical {d k n} (xs : List Bool) (tape : Tape d n) (s : State) (dep H : ℕ)
    (q : Parameters k d) (i : Fin k) (x : Point d) (j : Fin d) (hmin : ℝ)
    (f : Fixed s) (arr : 22<s.ints (ptr 46)) (zero : readR s 0=0)
    (hs : readR s 12=q.scale i) (w : readR s 10=resp H q hmin i x)
    (xx : readR s 47=x j) (mm : readR s 48=q.center i j) :
    (∃ t c, Executes xs tape ((command mass).compile dep) s t c ∧
      readR t 46=readR s 46+resp H q hmin i x) ∧
    (∃ t c, Executes xs tape ((command coordinate).compile dep) s t c ∧
      readR t 46=readR s 46+resp H q hmin i x*z q i x j ∧ readR t 7=readR s 7+(z q i x j)^2) ∧
    (readR s 7=radiusSq q i x → ∃ t c, Executes xs tape ((command radial).compile dep) s t c ∧
      readR t 46=readR s 46+resp H q hmin i x*radiusSq q i x) := by
  obtain ⟨am,em⟩ := massSpec s
  obtain ⟨cm,rm,_⟩ := runExec xs tape mass s dep am
  obtain ⟨av,ev,er⟩ := coordSpec s f arr zero (by rw [hs]; exact q.positive i)
  obtain ⟨cv,rv,_⟩ := runExec xs tape coordinate s dep av
  obtain ⟨ar,ee⟩ := radialSpec s f arr
  obtain ⟨cr,rr,_⟩ := runExec xs tape radial s dep ar
  exact ⟨⟨_,cm,rm,by rwa [w] at em⟩,⟨_,cv,rv,by simpa [w,xx,mm,hs,z] using ev,
    by simpa [xx,mm,hs,z] using er⟩,fun h => ⟨_,cr,rr,by rwa [w,h] at ee⟩⟩

end SeparatedGMM.MachineEMMomentCell
