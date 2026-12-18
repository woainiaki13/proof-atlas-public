import SeparatedGMM.MachineGroupKey
import SeparatedGMM.MachineBasinRegisters
import SeparatedGMM.MachineAffineFrame

/-! The graph flood and least-index test on one physical adjacency matrix.
The entire old record prefix and any suffix beyond the count are preserved. -/
noncomputable section
namespace SeparatedGMM.MachineGroupMergeKey
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineAnnulusScan
open MachineAnnulusWitness MachineAnnulusFloodSweep MachineAnnulusFloodTurns MachineAnnulusComponent
open PhaseRecovery

def runKey := Stmt.seq MachineAnnulusAdjacency.command
  (.seq (.prim (.icopy 21 367) rfl) MachineGroupKey.command)
def price (m x : ℕ) := MachineAnnulusAdjacency.encodeBudget m+MachineAnnulusComponent.budget m+8+MachineGroupKey.charge m x

def Safe {m} (A : Addresses m) (j : ℕ) : Prop :=
  30≤j ∧ j≠A.rad ∧ (j<A.mat ∨ A.mat+m*m≤j) ∧
    (j<A.old ∨ A.old+m≤j) ∧ (j<A.dest ∨ A.dest+m≤j)

theorem below {m} (A : Addresses m) (j src : ℕ) (lo : 30≤j) (lt : j<src)
    (bound : src+m*m≤A.mat) (after_ : A.mat+m*m≤A.rad) : Safe A j := by
  have old:=A.oldMatrix;have dest:=A.destMatrix
  exact ⟨lo,by omega,Or.inl (by omega),Or.inl (by omega),Or.inl (by omega)⟩

structure StateIn {m} (s : State) (A : Addresses m) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (x : Fin m) (h : ℕ) : Prop where
  count : s.ints 356=m
  matrix : s.ints 366=A.mat
  old : s.ints 367=A.old
  dest : s.ints 368=A.dest
  rad : s.ints 342=A.rad
  adjacency : 30≤s.ints 379
  apart : s.ints 379+m*m≤A.mat
  radEnd : A.mat+m*m≤A.rad
  seed : s.ints 369=A.old+x.val
  edges : ∀ i j : Fin m,s.reals (s.ints 379+i.val*m+j.val)=MachineAnnulusAdjacency.edge G i j
  length : s.ints 18=m
  index : s.ints 20=x.val
  threshold : Safe A (s.ints 26)
  zero : Safe A (s.ints 29)
  countLow : 30≤s.ints 27
  oldEnd : A.old+m≤s.ints 27
  destEnd : A.dest+m≤s.ints 27
  diff : s.ints 26≠s.ints 27
  zeroDiff : s.ints 29≠s.ints 27
  hreal : realReg s 26=(h:ℝ)
  zreal : realReg s 29=0

private def untouched (j : ℕ) : Bool := decide (j<18 ∨ 381<j)
set_option maxRecDepth 10000 in
private theorem checked : MachineBasinRegisters.safe untouched runKey := by decide
set_option maxRecDepth 10000 in
private theorem silentKey : MachineAffineFrame.noInput MachineGroupKey.command := by decide

private theorem ori {m} (A : Addresses m) (r : ℕ) :
    ((orientation A r).old=A.old ∨ (orientation A r).old=A.dest) ∧
    ((orientation A r).dest=A.old ∨ (orientation A r).dest=A.dest) := by
  induction r with
  | zero => exact ⟨Or.inl rfl,Or.inr rfl⟩
  | succ r ih => exact ⟨ih.2,ih.1⟩

structure Readout {m} (s t : State) (A : Addresses m) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (x : Fin m) (h : ℕ) : Prop where
  flag : t.ints 28=if x∈keys G h then 1 else 0
  divisor : t.reals (s.ints 27)=((component G x).card:ℝ)
  ptr : t.ints 21=(orientation A m).old
  retained : ∀ j : Fin m,t.reals (t.ints 21+j.val)=MachineGroupKey.bit (component G x) j
  ints : ∀ j : ℕ,j<18 ∨ 381<j → t.ints j=s.ints j
  keyPorts : ∀ j : ℕ,j<30 → j≠21 → j≠28 → t.ints j=s.ints j
  cells : ∀ j : ℕ,Safe A j → j≠s.ints 27 → t.reals j=s.reals j
  graph : ∀ i j : Fin m,t.reals (s.ints 379+i.val*m+j.val)=MachineAnnulusAdjacency.edge G i j
  io : MachineAnnulusScan.IO s t

theorem execute {d n m} (xs : List Bool) (tape : Tape d n) (s : State) (A : Addresses m)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (x : Fin m) (h : ℕ) (ins : StateIn s A G x h) :
    ∃ t c, Executes xs tape runKey s t c ∧ c≤price m x.val ∧ Readout s t A G x h := by
  obtain ⟨a,enc,raw,ai,ar,af⟩ := MachineAnnulusAdjacency.encodeExec xs tape s A G ins.count ins.matrix
    ins.old ins.dest ins.rad (by have:=ins.adjacency;omega) ins.apart ins.radEnd ins.edges
  have match_ : Encodes G (fun i j=>1-MachineAnnulusAdjacency.edge G i j) 0 := by
    intro i j _;by_cases e : G.Adj i j <;> simp [MachineAnnulusAdjacency.edge,e]
  obtain ⟨b,cb,eb,bb,mask,fr,rawB⟩ := componentRawExec xs tape a A G _ 0 x match_ raw ((ai 369 (by decide)).trans ins.seed)
  let u := setI b 21 (b.ints 367)
  have u21 : u.ints 21=(orientation A m).old := rawB.old
  have ui (j : ℕ) (lt : j<30) (ne : j≠21) : u.ints j=s.ints j := by
    simp [u,setI,write,ne,fr.stable j (Or.inl (by omega)),ai j (Or.inl (by omega))]
  have ur (j : ℕ) (safe : Safe A j) : u.reals j=s.reals j :=
    (fr.memory j ⟨by have:=safe.1;omega,safe.2.2.2⟩).trans
      (ar j (by have:=safe.1;omega) safe.2.1 safe.2.2.1)
  have which := (ori A m).1
  have size : u.ints 21+m≤s.ints 27 := by rw [u21];rcases which with h|h <;> rw [h]; exact ins.oldEnd;exact ins.destEnd
  have arr : 30≤u.ints 21 := by
    have oM:=A.oldMatrix;have dM:=A.destMatrix;have src:=ins.adjacency;have sep:=ins.apart;omega
  obtain ⟨t,ct,et,bt,key,divisor,ti,tr,ts,tc,to_⟩ := MachineGroupKey.execute xs tape u G x h
    ((ui _ (by decide) (by decide)).trans ins.length) ((ui _ (by decide) (by decide)).trans ins.index)
    arr (by rw [ui _ (by decide) (by decide)];exact ins.threshold.1) (by rw [ui _ (by decide) (by decide)];exact ins.zero.1)
    (by rw [ui _ (by decide) (by decide)];exact ins.countLow) (by rw [ui 27 (by decide) (by decide)];exact size)
    (by rw [ui _ (by decide) (by decide),ui _ (by decide) (by decide)];exact ins.diff)
    (by rw [ui _ (by decide) (by decide),ui _ (by decide) (by decide)];exact ins.zeroDiff)
    (by unfold realReg;rw [ui _ (by decide) (by decide),ur _ ins.threshold];exact ins.hreal)
    (by unfold realReg;rw [ui _ (by decide) (by decide),ur _ ins.zero];exact ins.zreal) mask
  have cp : Executes xs tape (.prim (.icopy 21 367) rfl) b u 8 := .prim rfl
  have ex := (enc.seq eb).seq (cp.seq et)
  have t27 : u.ints 27=s.ints 27 := ui _ (by decide) (by decide)
  have keep (j : ℕ) (safe : Safe A j) (ne : j≠s.ints 27) : t.reals j=s.reals j :=
    (tr _ safe.1 (by rwa [t27])).trans (ur _ safe)
  have t21 : t.ints 21=u.ints 21 := ti _ (by decide) (by decide)
  refine ⟨t,_,ex,by unfold price;omega,key,by simpa only [t27] using divisor,t21.trans u21,?_,
    fun j hj => MachineBasinRegisters.intsKeep ex checked (by simpa only [untouched,decide_eq_true_eq] using hj),
    fun j hj z b => (ti _ (by omega) b).trans (ui _ hj z),keep,?_,
    ⟨ts.trans (fr.samples.trans af.samples),tc.trans (fr.coins.trans af.coins),
      (MachineAffineFrame.inputPos et silentKey).trans (fr.inputPos.trans af.inputPos),to_.trans (fr.output.trans af.output)⟩⟩
  · intro j;have lt:=j.isLt;rw [t21,tr _ (by omega) (by rw [t27];omega)];exact mask j
  · intro i j;have off:=offset_lt i j;have lo:=ins.adjacency;have af:=ins.apart
    have orn:=A.oldMatrix;have one:=ins.oldEnd;have rad:=ins.radEnd;have dm:=A.destMatrix
    exact (keep _ ⟨by omega,by omega,Or.inl (by omega),Or.inl (by omega),Or.inl (by omega)⟩ (by omega)).trans (ins.edges i j)

end SeparatedGMM.MachineGroupMergeKey
