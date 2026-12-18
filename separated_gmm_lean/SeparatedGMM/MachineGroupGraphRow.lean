import SeparatedGMM.MachineGroupGraphCell

/-! Produce a complete contiguous row of the test graph, preserving the
immutable prefix and the other graph entries. -/
noncomputable section
namespace SeparatedGMM.MachineGroupGraph
open Machine MachineCompiler MachineInput MachineOutput MachineGaussianBatch

def rowSetup : List Assignment := [.copy 1421 1202,.copy 1427 1424,.const 1428 0,.copy 1426 1201]
def row := Stmt.seq (assignments rowSetup) (countdown 1426 cell)
def rowCap {d X} (M : Model d X) (T : ℕ) := (cellCap M+24)*T+40
abbrev fixedRow (z : ℕ) := fixedCell z ∧ z≠1426
structure RowFrame {d X T} {M : Model d X} (s t : State) (L : Layout M T) (dst len : ℕ) : Prop
    extends MachineBasinNearest.IO s t where
  ints : ∀ z,fixedRow z → t.ints z=s.ints z
  mem : ∀ z,30≤z → z<L.signal → outside dst len z → t.reals z=s.reals z

theorem rowExec {d X T n} (xs : List Bool) (tape : Tape d n) (s : State)
    (M : Model d X) (L : Layout M T) (Y : Fin T → Point d) (i : Fin T)
    (reg : Registers L s) (bank : Bank L Y s) (aa : s.ints 1420=L.panel+i.val*d)
    (idx : s.ints 1424=i.val) (wr : s.ints 1422=L.adjacency+i.val*T) :
    ∃ t c, Executes xs tape row s t c ∧ c≤rowCap M T ∧
      (∀ j : Fin T,t.reals (L.adjacency+i.val*T+j.val)=mark M Y i j) ∧
      t.ints 1422=L.adjacency+i.val*T+T ∧ RowFrame s t L (L.adjacency+i.val*T) T := by
  let b := L.adjacency+i.val*T
  let inv (j : ℕ) (u : State) := RowFrame s u L b j ∧ u.ints 1421=L.panel+j*d ∧ u.ints 1422=b+j ∧
    u.ints 1427=i.val-j ∧ u.ints 1428=(if i.val < j then 1 else 0) ∧
    ∀ z : Fin T,z.val < j → u.reals (b+z)=mark M Y i z
  let a := assigned s rowSetup
  have ri (z : ℕ) (h : fixedRow z) : a.ints z=s.ints z := by
    rcases h with ⟨⟨⟨_,_,_,h7,h8⟩,h1,_,_⟩,h6⟩
    simp [a,rowSetup,assigned,Assignment.act,setI,write,h1,h6,h7,h8]
  have init : inv 0 a := by
    refine ⟨⟨⟨rfl,rfl,rfl,rfl⟩,ri,fun _ _ _ _=>rfl⟩,?_,?_,?_,by simp [a,rowSetup,assigned,Assignment.act,setI,write],by simp⟩
    · simpa [a,rowSetup,assigned,Assignment.act,setI,write] using reg.panel
    · simpa [a,rowSetup,assigned,Assignment.act,setI,write] using wr
    · simpa [a,rowSetup,assigned,Assignment.act,setI,write] using idx
  have nrow := Nat.mul_le_mul_right T i.isLt
  rw [Nat.succ_mul] at nrow
  have e := L.adjEnd
  have lo := L.panelLo
  have pl := L.panelEnd
  have low : 30≤b := by dsimp [b]; omega
  have upper : b+T≤L.signal := by dsimp [b]; omega
  have each (j : ℕ) (hj : j<T) (u : State) (ok : inv j u) (_ : u.ints 1426=T-j) :
      ∃ t c, Executes xs tape cell (setI u 1426 (T-(j+1))) t c ∧ c≤cellCap M ∧
        inv (j+1) t ∧ t.ints 1426=T-(j+1) := by
    let q := setI u 1426 (T-(j+1))
    let jx : Fin T := ⟨j,hj⟩
    obtain ⟨fr,xp,op,be,af,past⟩ := ok
    have qi (z : ℕ) (hj : z≠1426) : q.ints z=u.ints z := by simp [q,setI,write,hj]
    have keep (z : ℕ) (hz : fixedRow z) := (qi z hz.2).trans (fr.ints z hz)
    have regQ := reg.transfer (fun z hz=>keep z (by unfold fixedRow fixedCell fixedDecision fixedPair; omega))
    have bankQ := bank.transfer (t:=q) (fun z zl zh=>fr.mem z zl (by omega) (Or.inl (by dsimp [b]; omega)))
    have arow := (keep 1420 (by decide)).trans aa
    obtain ⟨t,c,run,cap,val,td,tw,tb,ta,cf⟩ := cellExec xs tape q M L Y i jx regQ bankQ arow xp be af
    have out : q.ints 1422=b+j := op
    have cur : q.ints 1421=L.panel+j*d := xp
    refine ⟨t,c,run,cap,⟨⟨fr.toIO.trans (show MachineBasinNearest.IO u t from
      ⟨cf.samples,cf.coins,cf.output,cf.inputPos⟩),fun z hz=>(cf.ints z hz.1).trans (keep z hz),?_⟩,
      by rw [td,cur,Nat.succ_mul]; omega,by rw [tw,out]; omega,tb,ta,?_⟩,?_⟩
    · intro z zl zh om
      unfold outside at om
      exact (cf.mem z zl zh (by rw [out]; omega)).trans (fr.mem z zl zh (by unfold outside; omega))
    · intro z hz
      by_cases eq : z.val=j
      · simpa only [out,show z=jx from Fin.ext eq] using val
      exact (cf.mem _ (by omega) (by omega) (by rw [out]; omega)).trans (past z (by omega))
    · exact (cf.ints _ (by decide)).trans (by simp [q,setI,write])
  have cnt : a.ints 1426=T := reg.count
  obtain ⟨t,c,run,bd,⟨fr,_,out,_,_,vals⟩,_⟩ := MachineAffineGram.boundedCountdown xs tape cell 1426 T
    (cellCap M) inv each 0 (Nat.zero_le _) a init (by simpa using cnt)
  refine ⟨t,_,(assignmentsExec xs tape rowSetup s).seq run,?_,fun j=>vals j j.isLt,out,fr⟩
  change 32+c≤_; unfold rowCap
  simp only [Nat.sub_zero] at bd; omega

end SeparatedGMM.MachineGroupGraph
