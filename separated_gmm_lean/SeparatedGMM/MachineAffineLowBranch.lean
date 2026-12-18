import SeparatedGMM.MachineAffineLowPilot

/-! The low continuation of the common global prefix reader. It begins with the
shared fitted plane and consumes exactly the stage's next raw observations. -/
namespace SeparatedGMM.MachineAffineLowBranch
open Machine MachineCompiler MachineAffineFresh MachineAffineLowLayout MachineAffineThin MachineAffineBatch
open MachineAffineLowPilot MachineAffineSchedule MachineAffineTranspose ProjectedCoarse

def code := Stmt.seq MachineAffineLowPanel.panel (.seq MachineAnnulusPhysical.code handoff)
def fuel (x : Fin 5 → ℕ) := MachineAffineLowPanel.panelFuel.eval x+MachineAffineLowCost.tail.eval x+handoffCost (x 0) (x 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
theorem untouched : MachineUpperFrame.privateBelow 1064 code := by decide

/-- Assemble the exact original-space fitted/coarse prefix expected by the basin
pilot, retaining the fixed high schedule registers and serial input cursor. -/
theorem fromPrefix {d n} (xs : List Bool) (tape : Tape d n) (s : State) (x : Fin 5 → ℕ)
    (rd : x 0=d) (regs : ∀ j : Fin 5,s.ints j=x j) (hd : 0<d) (hs : 0<x 2) (hr : 0<x 3)
    (A : Stage (x 1) (min d (x 1))) (low : A=lowStage (x 1) (min d (x 1)) (x 2))
    (w : FullInitialization.Prefix (x 1) d (x 2) (x 3) A)
    (ref : ReferenceOut (k:=x 1) s (AffineSampling.sampleSize (x 1) d (x 2) (x 3))
      (FullInitialization.fitted (x 1) d (x 2) (x 3) A w))
    (cap : s.samples+A.raw≤n) (next : rows tape s.samples A.raw cap=w.2.1) :
    ∃ t c, Executes xs tape code s t c ∧ c≤fuel x ∧
      MachinePilotAssembly.Materialized t (FullInitialization.fitted (x 1) d (x 2) (x 3) A w)
        (FullInitialization.coarse (x 1) d (x 2) (x 3) A w) ∧ (∀ j : Fin 5,t.ints j=x j) ∧
      t.samples=s.samples+A.raw ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev ∧ t.inputPos=s.inputPos ∧
      (∀ j,1064≤j → t.ints j=s.ints j) := by
  subst A
  let k := x 1
  let p := min d k
  let N := AffineSampling.sampleSize k d (x 2) (x 3)
  let M := LowInitializer.sampleCount k p (x 2)
  let A := lowStage k p (x 2)
  let P := FullInitialization.fitted k d (x 2) (x 3) A w
  let X := w.2.1
  have e : batchCount.eval x=N := by simpa only [rd] using countEq x
  have hP : ReferenceOut (k:=k) s (batchCount.eval x) P := by rw [e]; exact ref
  obtain ⟨u,c₁,hu,f₁,panel,store,ui,us,uc,uo,up⟩ := MachineAffineLowPanel.panelExec xs tape s x rd regs cap P hP
  change rows tape s.samples M cap=X at next
  rw [e,next] at panel
  rw [e] at store
  have pos : 0<M := by dsimp [M,LowInitializer.sampleCount,LowInitializer.threshold]; positivity
  obtain ⟨v,c₂,hv,f₂,vals,plane,vi,vs,book,ports⟩ := MachineAnnulusPhysical.runFrame xs tape u x N rd ui
    (Nat.min_le_right ..) pos P X panel store
  let centers := FullInitialization.coarse k d (x 2) (x 3) A w
  have values (i : Fin k) : MachineAffinePower.inVec v ((numbers d k N M p).result+i.val*d) (centers i) := vals i
  obtain ⟨t,ht,made,ti,ts⟩ := handoffExec xs tape v (Nat.min_le_right d k) ((vi 0).trans rd) (vi 1)
    (originLo hd hs hr) P centers values plane book ports
  have ex : Executes xs tape code s t (c₁+(c₂+handoffCost d k)) := hu.seq (hv.seq ht)
  have lim := f₂.trans (MachineAffineLowCost.bounds x d rd)
  refine ⟨t,_,ex,?_,made,fun j=>(ti _ (Or.inl (by omega))).trans (vi j),
    ts.samples.trans (vs.samples.trans us),ts.coins.trans (vs.coins.trans uc),
    ts.output.trans (vs.output.trans uo),ts.inputPos.trans (vs.inputPos.trans up),fun j hj=>MachineUpperFrame.keep ex untouched hj⟩
  unfold fuel; rw [rd]; dsimp only [k]; omega
end SeparatedGMM.MachineAffineLowBranch
