import SeparatedGMM.MachineGroupGraphAmbient
import SeparatedGMM.MachineGroupReadPanel
import SeparatedGMM.MachinePhaseCommit

/-! From one trained, flattened grid on the current phase to the next saved
history. It uses the original projected observations for the centroids, the
rotated observations for edges, and a temporary record list before committing
to the persistent early table. -/
noncomputable section
namespace SeparatedGMM.MachinePhaseGraphOutput
open Machine MachineCompiler MachineInput MachineSigns MachineBasin MachinePairStats
open MachineObservedPhases MachineGroupRecords PhaseRecovery
open MachineGroupGraph MachineGroupReadPanel

def code := Stmt.seq MachineGroupGraph.code (.seq MachineGroupReadPanel.code MachinePhaseCommit.code)
def keeps (j : ℕ) := j<16 ∨ (1000≤j ∧ j<1420 ∧ j≠1068)

theorem graphKeeps (j : ℕ) (hj : j<16 ∨ (1000≤j ∧ j<1420) ∨ 1447<j ∨ j=379) : MachineGroupGraph.fixed j := by
  unfold fixed fixedRow fixedCell fixedDecision fixedPair;omega

theorem execute {d n p X T} (xs : List Bool) (tape : Tape d n) (s : State) (M : Model p X) (L : Layout M T)
    (Y : Fin T→Point p) (regs : Registers L s) (bank : Bank L Y s)
    (H : MachineObservedPhases.Addresses) (f e : ℝ) (j : ℕ) (F : List (Estimate (Vec p)))
    (old : At H f e j F s)
    {rows cols tail threshold div_ zeroPtr : ℕ} (b : MachineGroupScanArena.Bounds T p rows cols L.adjacency tail threshold div_ zeroPtr)
    (geo : MachineGroupScanArena.Inputs s T p rows cols L.adjacency tail threshold div_ zeroPtr)
    (rad : ℝ) (rnz : rad≠0) (h : ℕ) (pos : 0<T)
    (orig : ∀ i : Fin T,reads s (rows+i.val*p) (Y i))
    (rz : s.reals zeroPtr=0) (th : s.reals threshold=h) (radV : s.reals div_=rad)
    (ro : rows+T*p≤cols) (ht : threshold<cols) (hr : div_<cols) (hz : zeroPtr<cols)
    (start : 30≤H.data_) (capacity : H.data_+F.length*(p+1)≤cols)
    (bLow : 30≤H.band) (rLow : 30≤H.ratio) (bb : H.band<H.data_) (rb : H.ratio<H.data_) :
    let P := EdgePanel.panel M.test (fun i=>WithLp.toLp 2 (Y i))
    let G := entries P rad h
    ∃ t c, Executes xs tape code s t c ∧
      c≤MachineGroupGraph.cap M T + MachineGroupReadPanel.cost T p tail + MachinePhaseCommit.cost F.length G.length p ∧
      At H f e j (F++G) t ∧
      (∀ i,keeps i → t.ints i=s.ints i) ∧ (∀ i : ℕ, 30 ≤ i → i < H.data_ → t.reals i=s.reals i) ∧ Stable s t := by
  classical
  intro P G
  letI : DecidableRel (EdgePanel.graph M.test Y).Adj := P.test
  obtain ⟨u,cu,eu,bu,frame,edges⟩ := MachineGroupGraphAmbient.execute xs tape s M L Y regs bank
  have gi (i : ℕ) (keeps_ : i<16 ∨ (1000 ≤ i ∧ i<1420) ∨ 1447 < i ∨ i=379) := frame.ints i (graphKeeps i keeps_)
  have prefix_ (i : ℕ) (lo : 30 ≤ i) (lt : i<L.adjacency) : u.reals i=s.reals i :=
    frame.mem i lo (by have:=L.adjEnd;omega) (Or.inl lt)
  have up : MachineGroupScanArena.Inputs u T p rows cols L.adjacency tail threshold div_ zeroPtr := by
    cases geo;constructor <;> (rw [gi _ (by decide)];assumption)
  have be := b.colsEnd
  have pre : MachineGroupReadPanel.Before u P rad h rows L.adjacency threshold div_ zeroPtr := by
    refine ⟨?_,edges,(prefix_ _ b.zLo b.zEnd).trans rz,(prefix_ _ b.tLo b.tEnd).trans th,(prefix_ _ b.rLo b.rEnd).trans radV⟩
    intro i a
    have rowEnd := Nat.mul_le_mul_right p i.isLt
    rw [Nat.succ_mul] at rowEnd
    exact (prefix_ _ (by have:=b.rowsLo;omega) (by have:=a.isLt;omega)).trans (orig i a)
  obtain ⟨v,cv,ev,bv,done_⟩ := MachineGroupReadPanel.execute xs tape u b P rad rnz h up pre pos ro ht hr hz
  have vi (i : ℕ) (hi : i<16 ∨ (1000 ≤ i ∧ i<1420)) : v.ints i=s.ints i :=
    (done_.regs i (by omega)).trans (gi _ (by omega))
  have mem (i : ℕ) (lo : 30 ≤ i) (front : i<cols) : v.reals i=s.reals i :=
    (done_.mem i lo front).trans (prefix_ i lo (by omega))
  have atV : At H f e j F v := by
    refine ⟨⟨(vi _ (by decide)).trans old.ports.1,(vi _ (by decide)).trans old.ports.2.1,
      (vi _ (by decide)).trans old.ports.2.2⟩,(vi _ (by decide)).trans old.phase,(vi _ (by decide)).trans old.count,
      (mem _ bLow (by omega)).trans old.current,(mem _ rLow (by omega)).trans old.multiplier,?_⟩
    intro i hi;have lengthBound := hi; rw [wordsLength] at lengthBound
    rw [mem _ (by omega) (by omega)];exact old.saved i hi
  let A := MachineGroupScanArena.layout b
  have ec := A.edge_le_count
  have space := A.space
  change L.adjacency≤A.count at ec
  obtain ⟨t,et,atT,ti,tr,io⟩ := MachinePhaseCommit.execute xs tape v H F G j A.dst f e atV
    ((vi _ (by decide)).trans geo.qReg) done_.count done_.ptr done_.records (by omega) bb rb
  refine ⟨t,_,eu.seq (ev.seq et),by omega,atT,?_,?_,?_⟩
  · intro i hi
    unfold keeps at hi
    exact (ti i (by omega)).trans (vi _ (by omega))
  · intro i lo lt
    exact (tr i (Or.inl (by omega))).trans (mem i lo (by omega))
  · exact ⟨io.samples.trans (done_.io.samples.trans frame.samples),
      io.coins.trans (done_.io.coins.trans frame.coins),
      io.output.trans (done_.io.output.trans frame.output),
      io.input.trans (done_.io.inputPos.trans frame.inputPos)⟩

end SeparatedGMM.MachinePhaseGraphOutput
