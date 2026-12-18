import SeparatedGMM.MachineGroupScanArena
import SeparatedGMM.MachineAffineTranspose

/-! Prepare the unrotated sample columns and read every component of the fresh
panel's stored graph. All preparatory moves and resulting centroid/radius writes
are charged on the actual tape. -/
noncomputable section
namespace SeparatedGMM.MachineGroupReadPanel
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachinePairStats
open PhaseRecovery MachineGroupScanArena MachineAnnulusFloodSweep MachineGroupRecords

def txSetup : List Assignment := [.copy 289 1024,.copy 290 1032,.copy 287 1024,.copy 291 2103,.copy 286 2102]
def stage := Stmt.seq (assignments txSetup) MachineAffineTranspose.transpose
def code := Stmt.seq stage (.seq MachineGroupScanArena.cmd MachineGroupScan.command)
def cost (m q tail : ℕ) := (40+(((56+32*q)*m+56)*q+8))+
    (MachineGroupScanArena.cost m tail+MachineGroupScan.cost m q)

structure Before {m q} (s : State) (P : Panel (Vec q) m) (rad : ℝ) (h rows edges threshold div_ zeroPtr : ℕ) : Prop where
  panel : ∀ i : Fin m,reads s (rows+i.val*q) (fun j=>P.sample i j)
  graph : ∀ i j : Fin m,s.reals (edges+i.val*m+j.val)=MachineAnnulusAdjacency.edge P.graph i j
  zeroV : s.reals zeroPtr=0
  thresholdV : s.reals threshold=h
  radius : s.reals div_=rad

structure Out {m q rows cols edges tail threshold div_ zeroPtr} (s t : State) (P : Panel (Vec q) m) (rad : ℝ) (h : ℕ)
    (bounds : Bounds m q rows cols edges tail threshold div_ zeroPtr) : Prop where
  count : t.ints 904=(entries P rad h).length
  ptr : t.ints 903=(layout bounds).dst+(entries P rad h).length*(q+1)
  records : stores t.reals (layout bounds).dst (words (entries P rad h))
  mem : ∀ j,30≤j → j<cols → t.reals j=s.reals j
  regs : ∀ j : ℕ,j<16 ∨ 999<j → t.ints j=s.ints j
  io : MachineAnnulusScan.IO s t

private theorem readBefore {m q rows cols edges tail threshold div_ zeroPtr} {s a : State}
    (b : Bounds m q rows cols edges tail threshold div_ zeroPtr)
    (P : Panel (Vec q) m) (rad : ℝ) (h : ℕ)
    (bef : Before s P rad h rows edges threshold div_ zeroPtr)
    (low : ∀ j : ℕ,j<cols ∨ cols+q*m≤j → a.reals j=s.reals j)
    (vals : ∀ j : Fin q,∀ i : Fin m,a.reals (cols+j.val*m+i.val)=s.reals (rows+i.val*q+j.val))
    (ro : rows+m*q≤cols) (ht : threshold<cols) (hr : div_<cols) (hz : zeroPtr<cols) :
    MachineGroupScan.Data a (layout b) P rad h := by
  refine ⟨?_,?_,?_,(low _ (Or.inl hz)).trans bef.zeroV,(low _ (Or.inl ht)).trans bef.thresholdV,
    (low _ (Or.inl hr)).trans bef.radius⟩
  · intro i j;change a.reals (rows+i.val*q+j.val)=_
    have v := Nat.mul_le_mul_right q i.isLt
    rw [Nat.succ_mul] at v
    rw [low _ (Or.inl (by have := j.isLt;omega))];exact bef.panel i j
  · intro j i;exact (vals j i).trans (bef.panel i j)
  · intro i j;change a.reals (edges+i.val*m+j.val)=_
    rw [low _ (Or.inr (by have := b.colsEnd;omega))];exact bef.graph i j

theorem execute {d n m q rows cols edges tail threshold div_ zeroPtr} (xs : List Bool) (tape : Tape d n) (s : State)
    (b : Bounds m q rows cols edges tail threshold div_ zeroPtr)
    (P : Panel (Vec q) m) (rad : ℝ) (rnz : rad≠0) (h : ℕ)
    (ports : Inputs s m q rows cols edges tail threshold div_ zeroPtr)
    (bef : Before s P rad h rows edges threshold div_ zeroPtr)
    (pos : 0<m) (ro : rows+m*q≤cols) (ht : threshold<cols) (hr : div_<cols) (hz : zeroPtr<cols) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cost m q tail ∧ Out s t P rad h b := by
  let a := assigned s txSetup
  have ai (j : ℕ) (hj : j<284 ∨ 291<j) : a.ints j=s.ints j := by
    simp [a,txSetup,assigned,Assignment.act,setI,write,show j≠289 by omega,show j≠290 by omega,
      show j≠287 by omega,show j≠291 by omega,show j≠286 by omega]
  have it : a.ints 291=rows := ports.rowsReg
  have ot : a.ints 286=cols := ports.colsReg
  have rr : rows+(m-1)*q+q≤cols := by
    have eq : (m-1)*q+q=m*q := by rw [←Nat.succ_mul,show (m-1).succ=m by omega]
    omega
  obtain ⟨u,eu,transposeVals,mem,_,ui,io⟩ := MachineAffineTranspose.transposeExec xs tape m q q a
    ports.qReg ports.mReg ports.qReg (by rwa [it,ot])
  rw [it,ot] at transposeVals
  rw [ot] at mem
  have ui' (j : ℕ) (hj : j<284 ∨ 291<j) := (ui j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans (ai j hj)
  have up : Inputs u m q rows cols edges tail threshold div_ zeroPtr := by
    cases ports; constructor <;> (rw [ui' _ (by decide)];assumption)
  have dat := readBefore b P rad h bef mem transposeVals ro ht hr hz
  obtain ⟨v,ev,fix,row,dst,vi,vd⟩ := MachineGroupScanArena.execute xs tape u b up
  have same (z : ℕ) : v.reals z=u.reals z := congrFun vd.1 z
  have dataV : MachineGroupScan.Data v (layout b) P rad h := by
    refine ⟨fun i j=>(same _).trans (dat.rowData i j),fun j i=>(same _).trans (dat.colData j i),
      fun i j=>(same _).trans (dat.edgeData i j),(same _).trans dat.zero,(same _).trans dat.threshold,(same _).trans dat.radius⟩
  obtain ⟨t,c,es,bd,done_⟩ := MachineGroupScan.execute xs tape v (layout b) P rad rnz h fix dataV row dst
  have st : Executes xs tape stage s u (40+(((56+32*q)*m+56)*q+8)) :=
    (assignmentsExec xs tape txSetup s).seq eu
  refine ⟨t,_,st.seq (ev.seq es),by unfold cost;omega,done_.count,done_.ptr,done_.records,?_,?_,?_⟩
  · intro j lo front
    have ec := (layout b).edge_le_count
    have ce := b.colsEnd
    have bound : j<(layout b).edges := by change j<edges;omega
    have sf := MachineGroupMergeKey.below (layout b).flood j (layout b).edges lo bound (layout b).adjEnd (layout b).matEnd
    exact (done_.cells j sf (by omega) (Or.inl (by have:=(layout b).space;omega))).trans
       ((same _).trans (mem j (Or.inl front)))
  · intro j hj;exact (done_.ints j (by omega)).trans ((vi j (by omega)).trans (ui' j (by omega)))
  · exact ⟨done_.io.samples.trans (vd.2.2.1.trans io.samples),done_.io.coins.trans (vd.2.2.2.1.trans io.coins),
       done_.io.inputPos.trans (vd.2.1.trans io.inputPos),done_.io.output.trans (vd.2.2.2.2.trans io.output)⟩

end SeparatedGMM.MachineGroupReadPanel
