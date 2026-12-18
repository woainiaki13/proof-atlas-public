import SeparatedGMM.MachineGroupSaved
import SeparatedGMM.MachineGroupMergeKey

/-! Flood from one actual vertex and append precisely its observed saved record
when it is the first vertex of a sufficiently large component. -/
noncomputable section
namespace SeparatedGMM.MachineGroupVisit
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachinePairStats
open MachineAnnulusFloodSweep MachineAnnulusFloodTurns MachineGroupMergeKey PhaseRecovery

def command := Stmt.seq runKey (.branch (.zero 28) .skip MachineGroupSaved.command)
def price (m q x : ℕ) := MachineGroupMergeKey.price m x + 16 + MachineGroupSaved.price m q

private theorem maskSides {m} (A : Addresses m) (l : ℕ) :
    ((orientation A l).old=A.old ∨ (orientation A l).old=A.dest) ∧
    ((orientation A l).dest=A.old ∨ (orientation A l).dest=A.dest) := by
  induction l with
  | zero => exact ⟨Or.inl rfl,Or.inr rfl⟩
  | succ l ih => exact ⟨ih.2,ih.1⟩

structure PanelIn {m q} (s : State) (A : Addresses m) (P : Panel (Vec q) m) (x : Fin m) (divisor : ℝ) (h : ℕ) : Prop
    extends StateIn s A P.graph x h where
  dim : s.ints 16=q
  point : 30≤s.ints 17
  pointEnd : s.ints 17+q≤s.ints 379
  col : 30≤s.ints 22
  colEnd : s.ints 22+q*m≤s.ints 379
  radSafe : Safe A (s.ints 19)
  radBefore : s.ints 19<s.ints 27
  radV : realReg s 19=divisor
  appendAfter : s.ints 27<s.ints 24
  values : ∀ j : Fin q, reads s (s.ints 22+j.val*m) (fun i=>P.sample i j)
  row : reads s (s.ints 17) (fun j=>P.sample x j)

def takeKey {m q} (P : Panel (Vec q) m) (x : Fin m) (h : ℕ) : ℕ := if x∈keys P.graph h then 1 else 0
structure Result {m q} (s t : State) (A : Addresses m) (P : Panel (Vec q) m) (x : Fin m) (rad : ℝ) (h : ℕ) : Prop where
  dst : t.ints 24=s.ints 24+takeKey P x h*(q+1)
  keyBit : t.ints 28=takeKey P x h
  wrote : x∈keys P.graph h → reads t (s.ints 24) (fun j=>(saved P rad x).center j) ∧
    t.reals (s.ints 24+q)=(saved P rad x).scale
  keep : ∀ j : ℕ, Safe A j → j≠s.ints 27 → (j<s.ints 24 ∨ s.ints 24+takeKey P x h*(q+1)≤j) → t.reals j=s.reals j
  io : MachineAnnulusScan.IO s t

private def reserve (j : ℕ) := decide (j<16 ∨ 381<j)
set_option maxRecDepth 10000 in
private theorem checked : MachineBasinRegisters.safe reserve command := by decide
set_option maxRecDepth 10000 in
private theorem silent_ : MachineAffineFrame.noInput MachineGroupSaved.command := by decide

theorem ints {d n} {xs : List Bool} {tape : Tape d n} {s t : State} {c j : ℕ}
    (ex : Executes xs tape command s t c) (hj : j<16 ∨ 381<j) : t.ints j=s.ints j :=
  MachineBasinRegisters.intsKeep ex checked (by simpa only [reserve,decide_eq_true_eq] using hj)

theorem execute {d n m q} (xs : List Bool) (tape : Tape d n) (s : State) (A : Addresses m)
    (P : Panel (Vec q) m) (x : Fin m) (rad : ℝ) (rnz : rad≠0) (h : ℕ) (ins : PanelIn s A P x rad h) :
    ∃ t c, Executes xs tape command s t c ∧ c≤price m q x.val ∧ Result s t A P x rad h := by
  obtain ⟨u,c,ex,cap,got⟩ := MachineGroupMergeKey.execute xs tape s A P.graph x h ins.toStateIn
  have pt (j : ℕ) (h₀ : j<30) (h₁ : j≠21) (h₂ : j≠28) := got.keyPorts j h₀ h₁ h₂
  have C := ins.countLow
  have lower : s.ints 379 ≤ s.ints 27 := by
    have := ins.apart;have := ins.oldEnd;have := A.oldMatrix;omega
  have early (j : ℕ) (low : 30≤j) (hi : j<s.ints 379) : u.reals j=s.reals j :=
    got.cells j (below A j _ low hi ins.apart ins.radEnd) (by omega)
  have old := ins.oldEnd
  have dst := ins.destEnd
  have obs := ins.col
  have ce := ins.colEnd
  have point := ins.point
  have pe := ins.pointEnd
  have dc := ins.appendAfter
  have p24 := pt 24 (by decide) (by decide) (by decide)
  by_cases key : x∈keys P.graph h
  · have nz : ¬(Guard.zero 28).holds u := by change u.ints 28≠0;rw [got.flag,if_pos key];decide
    have take : takeKey P x h = 1 := if_pos key
    have reg (j : ℕ) (low : j<30) (one : j≠21) (two : j≠28) := pt j low one two
    have p16 := reg 16 (by decide) (by decide) (by decide)
    have p17 := reg 17 (by decide) (by decide) (by decide)
    have p18 := reg 18 (by decide) (by decide) (by decide)
    have p19 := reg 19 (by decide) (by decide) (by decide)
    have p22 := reg 22 (by decide) (by decide) (by decide)
    have p27 := reg 27 (by decide) (by decide) (by decide)
    have maskPtr := got.ptr
    have sides := (maskSides A m).1
    have ma := A.oldMatrix
    have md := A.destMatrix
    have low := ins.adjacency
    have apart := ins.apart
    have rz := ins.radBefore
    have radU : realReg u 19=rad := by unfold realReg;rw [p19,got.cells _ ins.radSafe (by omega)];exact ins.radV
    have valueU (j : Fin q) : reads u (u.ints 22+j.val*m) (fun i=>P.sample i j) := by
      intro i
      have a : (j.val+1)*m≤q*m := Nat.mul_le_mul_right _ j.isLt
      rw [Nat.add_mul,one_mul] at a
      rw [p22,early _ (by omega) (by have := i.isLt;omega)];exact ins.values j i
    have rowU : reads u (u.ints 17) (fun j=>P.sample x j) := by
      intro j;rw [p17,early _ (by omega) (by have := j.isLt;omega)];exact ins.row j
    obtain ⟨t,es,center,scale,end_,keepInts,frame,ss,cc,oo⟩ := MachineGroupSaved.execute xs tape u P x rad rnz
      (p16.trans ins.dim) (p18.trans ins.length) (by rw [p19];exact ins.radSafe.1)
      (by omega) radU (by omega) (by omega) (by rcases sides with z|z <;> omega) (by omega)
      (by omega) (by rcases sides with z|z <;> omega) (by omega) (by omega)
      (by unfold realReg; rw [p27,got.divisor]) got.retained valueU rowU
    refine ⟨t,_,ex.seq (.no nz es),by unfold price;omega,?_,?_,?_,?_,?_⟩
    · simpa only [take,one_mul,p24] using end_
    · exact (keepInts 28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans got.flag
    · intro _;simpa only [p24] using And.intro center scale
    · intro j safe ne scope
      rw [take,one_mul] at scope
      exact (frame j safe.1 (p24 ▸ scope)).trans (got.cells _ safe ne)
    · exact ⟨ss.trans got.io.samples,cc.trans got.io.coins,
        (MachineAffineFrame.inputPos es silent_).trans got.io.inputPos,oo.trans got.io.output⟩
  · have z : (Guard.zero 28).holds u := by change u.ints 28=0;rw [got.flag,if_neg key]
    have take : takeKey P x h = 0 := if_neg key
    exact ⟨u,_,ex.seq (.yes z (.skip u)),by unfold price;omega,by simpa only [take,zero_mul,add_zero] using p24,got.flag,
      fun hk=>False.elim (key hk),fun j sf ne _=>got.cells j sf ne,got.io⟩

end SeparatedGMM.MachineGroupVisit
