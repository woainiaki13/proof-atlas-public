import SeparatedGMM.MachineGroupScanStep
import SeparatedGMM.MachineSchedule

/-! Executed extraction of the entire variable-length list of saved records
from the actual adjacency matrix and both layouts of its observed panel. -/
noncomputable section
namespace SeparatedGMM.MachineGroupScan
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch
open MachineAnnulusFloodSweep MachineGroupMergeKey PhaseRecovery MachinePairStats MachineGroupRecords

def init : List Assignment := [.copy 900 905,.copy 912 908,.const 917 0,.const 904 0]
def command := Stmt.seq (assignments init) (countdown 900 body)
def cost (m q : ℕ) := 8*init.length+(price m q+24)*m+8

structure End {m q} (s t : State) (A : Arena m q) (P : Panel (Vec q) m) (rad : ℝ) (h : ℕ) : Prop where
  count : t.ints 904=(entries P rad h).length
  ptr : t.ints 903=A.dst+(entries P rad h).length*(q+1)
  records : stores t.reals A.dst (words (entries P rad h))
  data_ : Data t A P rad h
  cells : ∀ j, Safe A.flood j → j≠A.count →
    (j<A.dst ∨ A.dst+(entries P rad h).length*(q+1)≤j) → t.reals j=s.reals j
  ints : ∀ j : ℕ,j<16 ∨ 918<j → t.ints j=s.ints j
  io : MachineAnnulusScan.IO s t

theorem execute {d n m q} (xs : List Bool) (tape : Tape d n) (s : State) (A : Arena m q)
    (P : Panel (Vec q) m) (rad : ℝ) (rnz : rad≠0) (h : ℕ) (fixed : Fixed s A) (data_ : Data s A P rad h)
    (row : s.ints 901=A.rows) (dest : s.ints 903=A.dst) :
    ∃ t c, Executes xs tape command s t c ∧ c≤cost m q ∧ End s t A P rad h := by
  let a := assigned s init
  have ai (j : ℕ) (j1 : j≠900) (j2 : j≠912) (j3 : j≠917) (j4 : j≠904) : a.ints j=s.ints j := by
    simp [a,init,assigned,Assignment.act,setI,write,j1,j2,j3,j4]
  have fA : Fixed a A := fixed.of_frame (fun j lo hi n1 n2 n3=>ai j (by omega) n3 (by omega) n2)
  have cA : Cursors a A 0 0 := ⟨by simp only [zero_mul,add_zero];exact row,
    by simp only [add_zero];exact fixed.oldReg,rfl,by simp only [zero_mul,add_zero];exact dest,rfl⟩
  have initial : ScanState s a A P rad h 0 := by
    have dataA : Data a A P rad h := ⟨data_.rowData,data_.colData,data_.edgeData,data_.zero,data_.threshold,data_.radius⟩
    refine ⟨fA,dataA,by simpa using cA,?_,fun _ _ _ _=>rfl,fun j hj=>ai j (by omega) (by omega) (by omega) (by omega),⟨rfl,rfl,rfl,rfl⟩⟩
    intro i lt; simp [words] at lt
  have loopStep : ∀ b<m, ∀ u,ScanState s u A P rad h b → u.ints 900=m-b → ∃ t c,
      Executes xs tape body (setI u 900 (m-(b+1))) t c ∧ c≤price m q ∧
      ScanState s t A P rad h (b+1) ∧ t.ints 900=m-(b+1) := by
    intro b hb u inv _
    let v := setI u 900 (m-(b+1))
    have vi (j : ℕ) (hj : j≠900) : v.ints j=u.ints j := by simp [v,setI,write,hj]
    have dv : Data v A P rad h := ⟨inv.data_.rowData,inv.data_.colData,inv.data_.edgeData,inv.data_.zero,inv.data_.threshold,inv.data_.radius⟩
    have iv : ScanState s v A P rad h b := by
      refine ⟨inv.fixed.of_frame (fun j lo _ _ _ _=>vi j (by omega)),dv,?_,inv.stored,inv.kept,
        fun j hj=>(vi j (by omega)).trans (inv.stableInts j hj),⟨inv.io.samples,inv.io.coins,inv.io.inputPos,inv.io.output⟩⟩
      refine ⟨(vi _ (by decide)).trans inv.cur.row,(vi _ (by decide)).trans inv.cur.seed,
        (vi _ (by decide)).trans inv.cur.index,(vi _ (by decide)).trans inv.cur.dst,(vi _ (by decide)).trans inv.cur.used⟩
    obtain ⟨t,c,run,cap,st,ctr⟩ := step xs tape s v A P ⟨b,hb⟩ rad rnz h iv
    exact ⟨t,c,run,cap,st,ctr.trans (by simp [v,setI,write])⟩
  have cnt : a.ints 900=m := fixed.mReg
  obtain ⟨t,c,ex,bd,iv,_⟩ := boundedLoop xs tape body 900 m (price m q) (fun i u=>ScanState s u A P rad h i) loopStep
    0 (Nat.zero_le _) a initial (by simpa using cnt)
  rw [Nat.sub_zero] at bd
  refine ⟨t,_,(assignmentsExec xs tape init s).seq ex,by unfold cost;omega,?_,?_,?_,iv.data_,?_,iv.stableInts,iv.io⟩
  · simpa only [earlierAll] using iv.cur.used
  · simpa only [earlierAll] using iv.cur.dst
  · simpa only [earlierAll] using iv.stored
  · intro j safe ne hs;apply iv.kept j safe ne; simpa only [earlierAll,wordsLength] using hs

end SeparatedGMM.MachineGroupScan
