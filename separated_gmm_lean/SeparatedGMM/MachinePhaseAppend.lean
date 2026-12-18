import SeparatedGMM.MachineGroupScan
import SeparatedGMM.MachineObservedPhases

/-! Append this phase's records after the previous list, preserve the
real-valued geometric controls, and update the true variable record count. -/
noncomputable section
namespace SeparatedGMM.MachinePhaseAppend
open Machine MachineCompiler MachineBasin MachineNatural MachineGroupRecords MachinePairStats
open PhaseRecovery MachineObservedPhases

def code := Stmt.seq MachineGroupScan.command (add 1068 904 930)
def cost (T p : ℕ) := MachineGroupScan.cost T p+(32*T+16)

theorem execute {d n m p} (xs : List Bool) (tape : Tape d n) (s : State)
    (arena : MachineGroupScan.Arena m p) (A : Addresses) (F : List (Estimate (Vec p)))
    (P : Panel (Vec p) m) (f e rad : ℝ) (j h : ℕ) (rnz : rad≠0)
    (ready : At A f e j F s) (cfg : MachineGroupScan.Fixed s arena) (obs : MachineGroupScan.Data s arena P rad h)
    (raw : s.ints 901=arena.rows) (dst : s.ints 903=arena.dst)
    (ofs : arena.dst=A.data_+F.length*(p+1)) (untouched : arena.count<A.data_)
    (blo : 30≤A.band) (bhi : A.band<arena.edges) (rlo : 30≤A.ratio) (rhi : A.ratio<arena.edges) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cost m p ∧ At A f e j (F++entries P rad h) t ∧
      (∀ i,i<16 ∨ (930 < i ∧ i≠1068) → t.ints i=s.ints i) ∧
      (∀ i,30 ≤ i → i<arena.edges → t.reals i=s.reals i) ∧ Stable s t := by
  obtain ⟨u,cu,eu,bu,done_⟩ := MachineGroupScan.execute xs tape s arena P rad rnz h cfg obs raw dst
  obtain ⟨t,et,ct,ti,td⟩ := addExec xs tape 1068 904 930 u (by decide)
  rw [done_.count] at et ct
  rw [done_.ints 1068 (by decide),ready.count] at ct
  let new := entries P rad h
  have oldStore : stores u.reals A.data_ (words F) := by
    intro i hi
    have prior : A.data_+i<arena.dst := by rw [ofs];rw [wordsLength] at hi;omega
    have same := done_.cells (A.data_+i) (arena.safeAfter _ (by omega)) (by omega) (Or.inl prior)
    exact same.trans (ready.saved i hi)
  have added : stores u.reals (A.data_+(words F).length) (words new) := by
    rw [wordsLength,←ofs];exact done_.records
  have allData : stores t.reals A.data_ (words (F++new)) := by rw [td.1,words_append];exact storeAppend oldStore added
  have kept (i : ℕ) (hi : i<16 ∨ (930 < i ∧ i≠1068)) : t.ints i=s.ints i :=
    (ti i (by omega) (by omega)).trans (done_.ints i (by omega))
  have mem (i : ℕ) (lo : 30 ≤ i) (lt : i<arena.edges) : t.reals i=s.reals i := by
    have hs := MachineGroupMergeKey.below arena.flood i arena.edges lo lt arena.adjEnd arena.matEnd
    have hi := arena.edge_le_count
    rw [td.1];exact done_.cells i hs (by omega) (Or.inl (by omega))
  have n : new.length≤m := SeededPhysical.entriesCount P rad h
  refine ⟨t,_,eu.seq et,?_,⟨⟨(kept 1069 (by decide)).trans ready.ports.1,(kept 1070 (by decide)).trans ready.ports.2.1,
    (kept 1071 (by decide)).trans ready.ports.2.2⟩,(kept 1066 (by decide)).trans ready.phase,?_,
    (mem _ blo bhi).trans ready.current,(mem _ rlo rhi).trans ready.multiplier,allData⟩,kept,mem,
    td.2.2.1.trans done_.io.samples,td.2.2.2.1.trans done_.io.coins,td.2.2.2.2.trans done_.io.output,
    td.2.1.trans done_.io.inputPos⟩
  · change cu+(32*new.length+16)≤MachineGroupScan.cost m p+(32*m+16);omega
  · simpa only [List.length_append] using ct
end SeparatedGMM.MachinePhaseAppend
