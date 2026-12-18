import SeparatedGMM.MachineAnnulusReadout

/-! Uniform strict-machine annulus initializer from a distance matrix to
the exact k-by-m binary group masks consumed by the numerical mean/lift. -/
namespace SeparatedGMM.MachineAnnulusLibrary
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch
open MachineAnnulusWitness MachineAnnulusTable MachineAnnulusRows

def command := Stmt.seq MachineAnnulusEnumeration.command MachineAnnulusReadout.command
def budget (k m : ℕ) := MachineAnnulusEnumeration.budget m+MachineAnnulusReadout.budget k m

theorem budgetEq (k m : ℕ) : budget k m =
    160*m^6+520*m^5+456*m^4+264*m^3+176*m^2+392*m+72*k*m+40*k+128 := by
  unfold budget MachineAnnulusEnumeration.budget MachineAnnulusEnumeration.rowBudget
    MachineAnnulusRecord.budget MachineAnnulusCandidate.budget MachineAnnulusComponent.budget
    MachineAnnulusFloodTurns.turnBudget MachineAnnulusNode.rowBudget MachineAnnulusReadout.budget
    MachineAnnulusReadout.initBudget MachineAnnulusReadoutStep.budget MachineAnnulusPick.budget MachineAnnulusTable.count
  ring

structure Output {m : ℕ} (L : Layout m) (s : State) (k base : ℕ) : Prop where
  masks : s.ints 430=L.masks
  cards : s.ints 431=L.cards
  flags : s.ints 432=L.flags
  count : s.ints 433=MachineAnnulusTable.count m
  width : s.ints 434=m
  groups : s.ints 437=k
  out : s.ints 438=base
  after_ : L.flags+MachineAnnulusTable.count m≤base

/-- No pass bits, components or selected nodes are supplied to the program.
The only empirical input is the ordinary row-major metric distance matrix. -/
theorem execute {d n m E} [PseudoMetricSpace E] (xs : List Bool) (tape : Tape d n) (s : State) (L : Layout m)
    (X : Fin m → E) (w k base : ℕ) (input : Inputs L X w s) (out : Output L s k base)
    (maskPtr : s.ints 401=L.masks) (card : s.ints 402=L.cards) (pass : s.ints 403=L.flags) :
    ∃ t c, Executes xs tape command s t c ∧ c≤budget k m ∧
      (∀ (r : Fin k) (i : Fin m),t.reals (base+r.val*m+i)=mask (rowAt (LowReadout.sorted (LowInitializer.selected X w)) r) i) ∧
      (∀ z, 8≤z → z<L.mat → t.reals z=s.reals z) ∧
      (∀ j, j<340 ∨ 436<j → t.ints j=s.ints j) ∧ MachineAnnulusScan.IO s t := by
  obtain ⟨a,ac,enum,cap,tab⟩ := MachineAnnulusEnumeration.execute xs tape L X w s input maskPtr card pass
  have same (j : ℕ) (hj : 415<j) : a.ints j=s.ints j := tab.regs _ (Or.inr hj)
  have p : a.ints 430=L.masks := (same _ (by decide)).trans out.masks
  have q : a.ints 431=L.cards := (same _ (by decide)).trans out.cards
  have r : a.ints 432=L.flags := (same _ (by decide)).trans out.flags
  have ml := L.matLow
  have om := L.oldMat
  have dm := L.destMat
  have mo := L.oldOut
  have fo := L.masksOut
  have co := L.cardsOut
  have bound := out.after_
  have h : MachineAnnulusPick.Tables a X w := by
    refine ⟨by omega,by omega,by omega,(same _ (by decide)).trans out.count,(same _ (by decide)).trans out.width,?_,?_,?_⟩
    · intro ix j; rw [p]; exact (tab.computed ix ix.isLt).1 j
    · intro ix; rw [q]; exact (tab.computed ix ix.isLt).2.1
    · intro ix; rw [r]; exact (tab.computed ix ix.isLt).2.2
  have bounds : MachineAnnulusReadoutStep.Bounds (m:=m) a base := ⟨by omega,by omega,by omega⟩
  obtain ⟨t,c,read,lim,rows,mem,regs,io⟩ := MachineAnnulusReadout.execute xs tape a X w k base h bounds
    ((same _ (by decide)).trans out.groups) ((same _ (by decide)).trans out.out)
  refine ⟨t,ac+c,enum.seq read,by unfold budget; omega,rows,?_,
    fun j hj=>(regs _ hj).trans (tab.regs _ (by omega)),tab.toIO.trans io⟩
  intro z lo lt
  exact (mem _ lo (Or.inl (by omega))).trans (tab.memory z ⟨lo,Or.inl (by omega),Or.inl (by omega)⟩
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))

theorem groupAtExec {d n m D} (xs : List Bool) (tape : Tape d n) (s : State) (L : Layout m)
    (X : Fin m → EuclideanSpace ℝ (Fin D)) (w k base : ℕ) (input : Inputs L X w s) (out : Output L s k base)
    (maskPtr : s.ints 401=L.masks) (card : s.ints 402=L.cards) (pass : s.ints 403=L.flags) :
    ∃ t c, Executes xs tape command s t c ∧ c≤budget k m ∧
      (∀ (r : Fin k) (i : Fin m),t.reals (base+r.val*m+i)=mask (LowReadout.groupAt w X r) i) ∧
      (∀ z, 8≤z → z<L.mat → t.reals z=s.reals z) ∧
      (∀ j, j<340 ∨ 436<j → t.ints j=s.ints j) ∧ MachineAnnulusScan.IO s t :=
  execute xs tape s L X w k base input out maskPtr card pass

end SeparatedGMM.MachineAnnulusLibrary
