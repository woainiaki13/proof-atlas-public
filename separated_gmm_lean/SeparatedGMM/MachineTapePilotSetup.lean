import SeparatedGMM.MachinePublicTape
import SeparatedGMM.MachineTapeLayout

/-! Initialize the observable pilot from the public schedule and keep all
persistent counts in place for the subsequent Gaussian coordinates. -/
namespace SeparatedGMM.MachineTapePilotSetup
open Machine MachineCompiler MachineInput MachineSigns MachinePilot MachineGaussianBatch MachinePublicTape

theorem countsCongr {s t : State} {A k R Q : ℕ} (h : Counts s k R Q A)
    (eq : ∀ j, 31≤j → j≤45 → t.ints j=s.ints j) : Counts t k R Q A := by
  constructor
  all_goals rw [eq _ (by decide) (by decide)]
  all_goals (cases h; assumption)

def pilotPointers : List Assignment := [.copy 16 40,.copy 17 33,.copy 20 33,.copy 21 41,.const 22 2,.const 23 1,.copy 24 42]
def loadPilot := Stmt.seq (assignments pilotPointers) MachinePilot.code

theorem pilotExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (A k R Q : ℕ)
    (hk : 0<k) (hd : 0<d) (c : Counts s k R Q A) (cap : s.samples+(34000*k+34000*k)≤n) :
    ∃ t, Executes xs tape loadPilot s t ((40+4*d)*(34000*k+34000*k)+80*(34000*k)+104) ∧ Counts t k R Q A ∧
      t.reals 1=GaussianTape.pilot hk ⟨0,hd⟩ (observations tape s.samples _ cap) ∧
      t.samples=s.samples+(34000*k+34000*k) ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let a := assigned s pilotPointers
  have e (j : ℕ) (ge : 31≤j) : a.ints j=s.ints j := by
    have big (i : ℕ) (hi : i<31) : j≠i := by omega
    simp [a,assigned,pilotPointers,Assignment.act,setI,write,big]
  have base : a.ints 17=30+Q := by simpa [a,assigned,pilotPointers,Assignment.act,setI,write] using c.base
  obtain ⟨t,run,val,sc,bc,out,f⟩ := simulatorPilotExec xs tape a k (30+Q) hk hd cap
    (by simpa [a,assigned,pilotPointers,Assignment.act,setI,write] using c.pilotObs) base
    (by simpa [a,assigned,pilotPointers,Assignment.act,setI,write] using c.base)
    (by simpa [a,assigned,pilotPointers,Assignment.act,setI,write] using c.pilotRight)
    (by simpa [a,assigned,pilotPointers,Assignment.act,setI,write] using c.pilotPairs)
    (by change 2<30+Q; omega) (by change 1<30+Q; omega) (by change 1≠2; decide)
  refine ⟨t,?_,countsCongr c (fun j lo _ => (f.ints j (by omega) (by omega) (by omega) (by omega) (by omega)).trans (e j lo)),?_,sc,bc,out⟩
  · convert (assignmentsExec xs tape pilotPointers s).seq run using 1
    change _ = 8*7+_; omega
  · have tptr : t.ints 23=1 := f.ints 23 (by decide) (by decide) (by decide) (by decide) (by decide)
    simpa only [realReg,tptr] using val

end SeparatedGMM.MachineTapePilotSetup
