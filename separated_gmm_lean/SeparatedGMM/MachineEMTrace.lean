import SeparatedGMM.MachineEMLoops

/-! A numerical correctness execution and an independent worst-case trace
certificate for the same machine block describe the identical final state. -/
namespace SeparatedGMM.MachineEMTrace
open Machine MachineCompiler MachineEMLoops

theorem unique {d n} {tape : Tape d n} {xs : List Bool} {b : Stmt} {s t : State} {c : ℕ}
    (first : Executes xs tape b s t c) {u e} (second : Executes xs tape b s u e) :
    t=u ∧ c=e := by
  induction first generalizing u e with
  | skip => cases second; exact ⟨rfl,rfl⟩
  | prim ex => cases second with | prim ey => exact ⟨Step.next.inj (ex.symm.trans ey),rfl⟩
  | seq _ _ ih ik =>
    cases second with
    | seq ea eb =>
      obtain ⟨rfl,rfl⟩ := ih ea
      obtain ⟨rfl,rfl⟩ := ik eb
      exact ⟨rfl,rfl⟩
  | yes test _ ih =>
    cases second with
    | yes _ ey => obtain ⟨rfl,rfl⟩ := ih ey; exact ⟨rfl,rfl⟩
    | no contra _ => exact (contra test).elim
  | no test _ ih =>
    cases second with
    | no _ ey => obtain ⟨rfl,rfl⟩ := ih ey; exact ⟨rfl,rfl⟩
    | yes contra _ => exact (test contra).elim
  | stop test =>
    cases second with
    | stop => exact ⟨rfl,rfl⟩
    | iter contra _ _ => exact (test contra).elim
  | iter test _ _ ih ik =>
    cases second with
    | stop contra => exact (contra test).elim
    | iter _ ea eb =>
      obtain ⟨rfl,rfl⟩ := ih ea
      obtain ⟨rfl,rfl⟩ := ik eb
      exact ⟨rfl,rfl⟩
  | untilDone test =>
    cases second with
    | untilDone => exact ⟨rfl,rfl⟩
    | untilIter contra _ _ => exact (contra test).elim
  | untilIter test _ _ ih ik =>
    cases second with
    | untilDone contra => exact (test contra).elim
    | untilIter _ ea eb =>
      obtain ⟨rfl,rfl⟩ := ih ea
      obtain ⟨rfl,rfl⟩ := ik eb
      exact ⟨rfl,rfl⟩

theorem resources {d n} (xs : List Bool) (tape : Tape d n) (b : Block) (dep : ℕ)
    (N : Bound→ℕ) (s u : State) (c : ℕ) (schedule : ∀ i,s.ints i.reg=N i)
    (cap : s.samples+b.reads N≤n) (ex : Executes xs tape (b.compile dep) s u c) :
    c≤b.cost d N ∧ u.samples≤s.samples+b.reads N ∧ Frame dep s u ∧ s.samples+b.minReads N≤u.samples := by
  obtain ⟨v,e,ev,h⟩ := boundedReadsExec xs tape b dep N s schedule cap
  obtain ⟨rfl,rfl⟩ := unique ex ev
  exact h

def sampleFree : Block → Bool
  | .skip => true | .op (.sample _) => false | .op _ => true
  | .seq a b | .le _ _ a b => sampleFree a && sampleFree b
  | .bounded _ a => sampleFree a

theorem reads_zero (b : Block) (N : Bound→ℕ) (h : sampleFree b=true) : b.reads N=0 := by
  induction b with
  | skip => rfl
  | op a => cases a <;> simp_all [sampleFree,Block.reads,Op.reads]
  | seq a b ha hb | le _ _ a b ha hb => simp_all [sampleFree,Block.reads]
  | bounded b a ha => simp_all [sampleFree,Block.reads]

theorem preservesSample {d n} {xs : List Bool} {tape : Tape d n} {b : Block} {dep c : ℕ} {s t : State}
    (ex : Executes xs tape (b.compile dep) s t c) (h : sampleFree b=true) (cap : s.samples≤n) :
    t.samples=s.samples ∧ t.outputRev=s.outputRev ∧ t.coins=s.coins := by
  let N (i : Bound) := s.ints i.reg
  have z := reads_zero b N h
  obtain ⟨_,le_,fr,ge_⟩ := resources xs tape b dep N s t c (fun _ => rfl) (by simpa [z] using cap) ex
  exact ⟨by rw [z] at le_; omega,fr.output,fr.coins⟩

end SeparatedGMM.MachineEMTrace
