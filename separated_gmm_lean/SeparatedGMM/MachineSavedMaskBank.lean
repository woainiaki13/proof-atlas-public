import SeparatedGMM.MachineSavedMaskScalars
import SeparatedGMM.MachineSavedMaskRows
import SeparatedGMM.MachineSavedMaskRotate
import SeparatedGMM.MachineTrainingRowsPhysical
import SeparatedGMM.MachineGroupGraphBank

/-! Materialize one complete fixed-order mask from the actual packed history
and the cached Haar rotation. Training and testing share these physical arrays. -/
noncomputable section
namespace SeparatedGMM.MachineSavedMaskBank
open Machine MachineCompiler MachineInput MachineSigns MachineGaussianBatch PhaseRecovery MachineGroupRecords
open MachineAffineTranspose TensorPhysicalArray
open MachineAffinePower (inVec)

def code := Stmt.seq MachineSavedMaskScalars.code (.seq MachineSavedMaskRows.code MachineSavedMaskRotate.code)
def cost (p n r m H : ℕ) := MachineSavedMaskScalars.charge p n m+
  (MachineSavedMaskRows.cost p H+MachineSavedMaskRotate.cost p r m H)

structure Layout (p m H : ℕ) (Q : MachineHaarCache.Layout p) where
  scalars : ℕ
  unpacked : ℕ
  centers : ℕ
  radii : ℕ
  source : ℕ
  scalarsLo : 30≤scalars
  qrLo : 30≤Q.rotation
  zeroLo : 30≤Q.origin
  qrEnd : Q.rotation+p*p≤scalars
  zeroEnd : Q.origin+p≤scalars
  sourceLo : 30≤source
  sourceEnd : source+H*(p+1)≤scalars
  scalarEnd : scalars+5≤unpacked
  unpackedEnd : unpacked+H*p≤radii
  radiiEnd : radii+H≤centers

structure Ports {p m H} {Q : MachineHaarCache.Layout p} (L : Layout p m H Q) (s : State) (n r : ℕ) : Prop where
  scalars : MachineSavedMaskScalars.Ports s L.scalars
  haar : MachineHaarCache.Ports Q s
  p_ : s.ints 1024=p
  n_ : s.ints 1030=n
  r_ : s.ints 1203=r
  m_ : s.ints 1204=m
  H_ : s.ints 1068=H
  src : s.ints 1069=L.source
  unpacked : s.ints 1863=L.unpacked
  centers : s.ints 1206=L.centers
  radii : s.ints 1207=L.radii

structure Values {p m H} {Q : MachineHaarCache.Layout p} (L : Layout p m H Q) (s : State) (n : ℕ)
    (M : PhysicalMask.Mask m H) : Prop where
  centers : MachineMask.centersAt s L.centers M.c
  radii : MachinePairStats.reads s L.radii (TensorPhysicalArray.radii M)
  pair : s.reals (L.scalars+2)=pairLimit M
  norm : s.reals (L.scalars+3)=PhysicalEdge.normCut M.b p n
  gain : s.reals (L.scalars+4)=Real.sqrt (PhysicalGrid.variance M:ℝ)

abbrev fixed (z : ℕ) := (z<49 ∨ 52≤z) ∧ (z<1870 ∨ 1888≤z) ∧ MachineSavedMaskRows.fixed z ∧ MachineSavedMaskRotate.fixed z

theorem execute {D obs p n r m} (xs : List Bool) (tape : Tape D obs) (s : State) (Q : MachineHaarCache.Layout p)
    (g : Fin (p*p)→ℝ) (F : List (Estimate (Vec p))) (shape : r+r+m≤p) (L : Layout p m F.length Q)
    (regs : Ports L s n r) (b e : ℝ) (pb : 30≤s.ints 1070) (pe : 30≤s.ints 1081)
    (band : realReg s 1070=b) (eps : realReg s 1081=e)
    (stored : stores s.reals L.source (words F)) (qr : MachineHaarCache.QR s Q g) (zero : inVec s Q.origin (0 : Point p)) :
    let M := MachineSavedMask.history (HaarGS.fromTape p g) shape F b e
    ∃ t c,Executes xs tape code s t c ∧ c≤cost p n r m F.length ∧ Values L t n M ∧
      (∀ z,30≤z → (z<L.scalars ∨ L.centers+F.length*m≤z) → t.reals z=s.reals z) ∧
      (∀ z,fixed z → t.ints z=s.ints z) ∧ Streams s t := by
  intro M
  have sl:=L.scalarsLo
  have sa:=L.scalarEnd
  have ue:=L.unpackedEnd
  have ce:=L.radiiEnd
  have sr:=L.sourceEnd
  have srcLo:=L.sourceLo
  obtain ⟨a,ea,vals,am,ai,as_⟩:=MachineSavedMaskScalars.execute xs tape s L.scalars p n m b e
    regs.p_ regs.n_ regs.m_ pb pe band eps sl regs.scalars
  have aData : stores a.reals L.source (words F) := by
    intro i hi; rw [wordsLength] at hi; exact (am _ (by omega) (Or.inl (by omega))).trans (stored i (by simpa using hi))
  have aact : a.ints 1860=L.scalars := (ai _ (by decide) (by decide)).trans regs.scalars.active
  have afac : a.ints 1861=L.scalars+1 := (ai _ (by decide) (by decide)).trans regs.scalars.factor
  obtain ⟨u,c,er,cb,rows⟩:=MachineSavedMaskRows.execute xs tape a F L.source L.unpacked L.radii
    ((ai _ (by decide) (by decide)).trans regs.p_) ((ai _ (by decide) (by decide)).trans regs.H_)
    ((ai _ (by decide) (by decide)).trans regs.src) ((ai _ (by decide) (by decide)).trans regs.unpacked)
    ((ai _ (by decide) (by decide)).trans regs.radii) (by omega) (by omega) (by rw [aact];omega)
    (by rw [afac];omega) aData
  have keep (j : ℕ) (lo : j<49 ∨ 52≤j) (up : j<1870 ∨ 1888≤j) (ok : MachineSavedMaskRows.fixed j) :
      u.ints j=s.ints j := (rows.regs j ok).trans (ai j lo up)
  have early (z : ℕ) (lo : 30≤z) (hi : z<L.scalars) : u.reals z=s.reals z :=
    (rows.mem _ (Or.inl (by omega)) (Or.inl (by omega))).trans (am _ lo (Or.inl hi))
  have uq : MachineHaarCache.QR u Q g := by
    intro i j
    have en:=Nat.mul_le_mul_right p i.isLt;rw [Nat.succ_mul] at en
    exact (early _ (by have := Q.qrLo;have := L.qrLo;omega) (by have := L.qrEnd;have := j.isLt;omega)).trans (qr i j)
  have uz : inVec u Q.origin (0 : Point p) := fun j=>(early _ (by have := L.zeroLo;omega)
    (by have := L.zeroEnd;have := j.isLt;omega)).trans (zero j)
  have pU : MachineHaarCache.Ports Q u := by
    have pt:=regs.haar; cases pt
    constructor <;> (rw [keep _ (by decide) (by decide) (by decide)];assumption)
  have ucr : u.ints 1206=L.centers := (keep _ (by decide) (by decide) (by decide)).trans regs.centers
  have uup : u.ints 1863=L.unpacked := (keep _ (by decide) (by decide) (by decide)).trans regs.unpacked
  obtain ⟨t,ex,cen,mem,ints,io⟩:=MachineSavedMaskRotate.execute xs tape u Q g F shape uq uz pU
    ((keep _ (by decide) (by decide) (by decide)).trans regs.r_) ((keep _ (by decide) (by decide) (by decide)).trans regs.m_)
    ((keep _ (by decide) (by decide) (by decide)).trans regs.H_)
    (fun i=>by rw [uup];exact rows.points i i.isLt) (by rw [uup];omega) (by rw [ucr];omega)
    (by rw [uup,ucr];omega) (by rw [ucr];have := L.qrEnd;omega) (by rw [ucr];have := L.zeroEnd;omega)
  rw [ucr] at cen mem
  have scal (j : ℕ) (h : j<5) : t.reals (L.scalars+j)=a.reals (L.scalars+j) :=
    (mem _ (by omega) (Or.inl (by omega))).trans (rows.mem _ (Or.inl (by omega)) (Or.inl (by omega)))
  have active : realReg a 1860=b*(1-Screen.activeSlack 16*e) := by unfold realReg;rw [aact,vals.active]
  have factor : realReg a 1861=Real.sqrt m*(1+Screen.radiusSlack 16*e) := by unfold realReg;rw [afac,vals.factor]
  refine ⟨t,_,ea.seq (er.seq ex),Nat.add_le_add_left (Nat.add_le_add_right cb _) _,⟨cen,?_,
    (scal 2 (by decide)).trans vals.pair,(scal 3 (by decide)).trans vals.norm,(scal 4 (by decide)).trans vals.gain⟩,?_,
    fun z h=>(ints _ h.2.2.2).trans (keep _ h.1 h.2.1 h.2.2.1),
    ⟨io.samples.trans (rows.samples.trans as_.samples),io.coins.trans (rows.coins.trans as_.coins),
      io.output.trans (rows.output.trans as_.output),io.inputPos.trans (rows.inputPos.trans as_.input)⟩⟩
  · intro i
    rw [mem _ (by omega) (Or.inl (by have := i.isLt;omega)),rows.values i i.isLt,active,factor]
    change _=MachineSavedMask.activeScale (F.get i).scale b e*Real.sqrt m*(1+Screen.radiusSlack 16*e)
    unfold MachineSavedMaskRecord.adjusted MachineSavedMask.activeScale;ring
  · intro z lo outside; exact (mem _ (by omega) (by omega)).trans ((rows.mem _ (by omega) (by omega)).trans (am _ lo (by omega)))

open MachineSchedule
local infixl:65 " +ₑ " => Expr.plus
local infixl:70 " *ₑ " => Expr.times

def costExpr {v} (p n r m H : Expr v) : Expr v :=
  let scal := Expr.nat 32 *ₑ (p +ₑ n +ₑ m) +ₑ Expr.nat (144+8*MachineSavedMaskScalars.ptrs.length+
    8*MachineSavedMaskScalars.arithmetic.length+8*MachineSavedMaskScalars.output.length)
  let records := (Expr.nat 48 *ₑ p +ₑ Expr.nat 88) *ₑ H +ₑ Expr.nat 40
  let projection := Expr.nat 96 *ₑ p *ₑ r +ₑ Expr.nat 40 *ₑ r +ₑ Expr.nat 216 +ₑ
    ((Expr.nat 120 *ₑ p +ₑ Expr.nat 104) *ₑ m +ₑ Expr.nat 32 *ₑ p +ₑ Expr.nat 64) *ₑ H
  scal +ₑ records +ₑ projection

theorem costEval {v} (x : Fin v→ℕ) (p n r m H : Expr v) :
    (costExpr p n r m H).eval x=cost (p.eval x) (n.eval x) (r.eval x) (m.eval x) (H.eval x) := by
  simp only [costExpr,Expr.eval,cost,MachineSavedMaskScalars.charge,MachineSavedMaskRows.cost,
    MachineSavedMaskRotate.cost,MachineHaarScreen.costEq];ring

theorem Values.training {p m H N n r J} {Q : MachineHaarCache.Layout p} {L : Layout p m H Q} {s : State}
    {M : PhysicalMask.Mask m H} (v : Values L s n M) (A : MachineTrainingRowsPorts.Arena p r m H N) (base : ℝ)
    (a : Fin (J+1)) (ce : A.centers=L.centers) (ra : A.radii=L.radii) (li : A.limit=L.scalars+2)
    (ga : A.gain=L.scalars+4) (inv : s.reals A.inv=(PhysicalEdge.grid base a)⁻¹) :
    MachineTrainingRowsPhysical.MaskData s A M base a :=
  ⟨ce ▸ v.centers,ra ▸ v.radii,li ▸ v.pair,ga ▸ v.gain,inv⟩

theorem Values.testing {p T : ℕ} {X : Type*} (G : MachineGroupGraph.Model p X)
    (A : MachineGroupGraph.Layout G T) {Q : MachineHaarCache.Layout p} {L : Layout p G.m G.H Q} {s : State}
    (v : Values L s G.n G.mask) (rows : Fin T → Point p)
    (ce : A.centers=L.centers) (ra : A.radii=L.radii) (li : A.limit=L.scalars+2) (no : A.norm=L.scalars+3)
    (panel : ∀ i : Fin T,MachinePairStats.reads s (A.panel+i.val*p) (rotated G.rotation (rows i)))
    (cutoffs : ∀ i : Fin (G.J+1),s.reals (A.thresholds+i)=MachineGridTest.cutoff G.n (PhysicalEdge.grid G.base i))
    (trained : ∀ i : Fin (G.J+1),MachineTensorNetwork.Matrices s (A.coeffs+i*G.stride)
      (TensorPacked.trained G.schedule (GridTraining.readTape (G.read i) G.batch))) :
    MachineGroupGraph.Bank A rows s :=
  ⟨panel,ce ▸ v.centers,ra ▸ v.radii,li ▸ v.pair,no ▸ v.norm,cutoffs,trained⟩

end SeparatedGMM.MachineSavedMaskBank
