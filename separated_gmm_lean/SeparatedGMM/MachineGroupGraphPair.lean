import SeparatedGMM.MachineGroupGraphBank

/-! Restore the mask, tensor and grid cursors for each ordered test, compute its
interleaved signal from the stored endpoints, and execute the trained test. -/
noncomputable section
namespace SeparatedGMM.MachineGroupGraph
open Machine MachineCompiler MachineInput MachineSigns MachineGaussianBatch
open TensorPhysicalArray MachinePairStats MachineTensorNetwork MachineTensorScore MachineScoreGrid

def testPorts : List Assignment := [.copy 36 1205,.copy 30 1204,.copy 31 1442,.copy 32 1443,
  .copy 33 1206,.copy 34 1207,.copy 35 1208,.copy 27 1209,.const 28 0,.copy 29 1218,.copy 39 1216,
  .copy 18 1217,.copy 40 1210,.copy 41 1203,.copy 42 1212,.copy 43 1213,.copy 44 1214,.copy 45 1215,.copy 46 1211]
def pair := Stmt.seq MachineGroupGraphSignal.code (.seq (assignments testPorts) MachineGridTest.code)

abbrev fixedPair (j : ℕ) := j<18 ∨ (300≤j ∧ (j<1440 ∨ 1446<j))

structure PairFrame {d X T} {M : Model d X} (s t : State) (L : Layout M T) : Prop extends MachineBasinNearest.IO s t where
  ints : ∀ j, fixedPair j → t.ints j=s.ints j
  mem : ∀ j, 30≤j → j<L.signal → t.reals j=s.reals j

theorem pairExec {d X T n} (xs : List Bool) (tape : Tape d n) (s : State) (M : Model d X)
    (L : Layout M T) (Y : Fin T → Point d) (i j : Fin T) (reg : Registers L s) (h : Bank L Y s)
    (aa : s.ints 1432=L.panel+i.val*d) (bb : s.ints 1433=L.panel+j.val*d) :
    ∃ t c, Executes xs tape pair s t c ∧ c≤pairCap M ∧
      t.ints 37=(M.test (Y i,Y j)).toNat ∧ PairFrame s t L := by
  let A := L.panel+i.val*d
  let B := L.panel+j.val*d
  have ax := Nat.mul_le_mul_right d i.isLt
  have bx := Nat.mul_le_mul_right d j.isLt
  rw [Nat.succ_mul] at ax bx
  have pe := L.panelEnd
  have ae := L.adjEnd
  have se := L.sigEnd
  have ll := L.panelLo
  obtain ⟨a,ea,fa,pa,pb,vec⟩ := MachineGroupGraphSignal.execute xs tape s
    (rotated M.rotation (Y i)) (rotated M.rotation (Y j)) M.shape A B L.signal aa bb reg.signal reg.r
    (h.panel i) (h.panel j) (by dsimp [A]; omega) (by dsimp [B]; omega)
  let b := assigned a testPorts
  have pre (z : ℕ) (lo : 30≤z) (hi : z<L.signal) : b.reals z=s.reals z := fa.mem z (Or.inl hi)
  have hb : Bank L Y b := h.transfer (fun z lo hi=>pre z lo (by omega))
  have ar : Registers L a := reg.transfer (fun z hz=>fa.regs z (Or.inl (by omega)))
  have mb : MachineAtScale.MaskBank b M.mask A B M.r :=
    ⟨ar.H,ar.m,pa,pb,by change 30≤a.ints 1206; rw [ar.centers]; exact L.cenLo,
      by change 30≤a.ints 1207; rw [ar.radii]; exact L.radLo,
      by change 30≤a.ints 1208; rw [ar.limit]; exact L.limLo,
      by change MachineMask.centersAt b (a.ints 1206) _; rw [ar.centers]; exact hb.centers,
      by change reads b (a.ints 1207) _; rw [ar.radii]; exact hb.radii,
      by change b.reals (a.ints 1208)=_; rw [ar.limit]; exact hb.limit⟩
  have pub : Inputs b M.width M.r M.n L.signal L.coeffs L.work L.next :=
    ⟨ar.width,ar.r,ar.signal,ar.coeff,ar.work,ar.next,ar.depth⟩
  have capAddr : b.ints 27=L.norm := ar.norm
  obtain ⟨t,c,et,bc,flag,mt,ts,tc,to_⟩ := MachineGridTest.execute xs tape b M.schedule M.read M.rotation
    M.shape M.mask M.base M.pos M.batch (Y i,Y j) A B L.signal L.coeffs L.work L.next L.thresholds mb
    (by dsimp [A]; omega) (by dsimp [B]; omega) (hb.panel i) (hb.panel j) pub rfl ar.stride ar.grid ar.length
    (by rw [capAddr]; exact L.normLo) (by rw [realReg,capAddr]; exact hb.norm) L.thLo
    (by have := L.thEnd; omega) L.coeffLo (by omega) (by change L.coeffs+(M.J+1)*M.stride≤L.work; have := L.coeffEnd; omega)
    se L.workEnd hb.thresholds hb.matrices vec
  have run := ea.seq ((assignmentsExec xs tape testPorts a).seq et)
  refine ⟨t,_,run,?_,flag,⟨⟨ts.trans fa.samples,tc.trans fa.coins,to_.trans fa.output,
    MachineAffineFrame.inputPos (f:=pair) run (by decide)⟩,?_,?_⟩⟩
  · change MachineGroupGraphSignal.cost M.r+(152+c)≤_
    unfold pairCap Model.width; omega
  · intro z hz
    exact MachineBasinRegisters.intsKeep (cmd:=pair) run (keep:=fun k=>decide (k<18 ∨
      (300≤k ∧ (k<1440 ∨ 1446<k)))) (by decide) (by simpa [fixedPair] using hz)
  · intro z lo hi; exact (mt z lo (by omega)).trans (pre z lo hi)

end SeparatedGMM.MachineGroupGraph
