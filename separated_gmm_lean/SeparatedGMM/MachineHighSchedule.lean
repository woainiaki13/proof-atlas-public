import SeparatedGMM.MachineOuterCounts
import SeparatedGMM.MachinePublicConversions
import SeparatedGMM.MachineOuterBands

/-! Executable high-branch preparation, from the integer size table through
the batch exponent, reduced slice dimension, real width and both grid lengths. -/
noncomputable section
namespace SeparatedGMM.MachineHighSchedule
open Machine MachineCompiler MachineNatural MachineOuterSizes MachineOuterCounts

def setup := Stmt.seq batchCode (.seq quarterCode (.seq MachinePublicConversions.setup MachineOuterBands.grids))

def cost (_d k _s R p z L J : ℕ) :=
  let n := PhaseBudget.depth z
  let e := (TrainingSchedule.sweepExponent PhaseBudget.aspect 1+4+1)*n
  (40+32*PhaseBudget.batch z)*e+24 + ((32*(4+p)+120)*(p+1)+80) +
  ((32*p+48)+(32*n+48)+(32*k+48)+(32*R+48)+8*17) +
  (8*MachineOuterBands.shared.length+((8+(32*L+8))+(8+(32*J+8))))

attribute [local irreducible] GlobalBands.lastPhase PhysicalEdge.gridLast PhaseBudget.batch
theorem run {d n} (xs : List Bool) (tape : Tape d n) (s : State) (k S R p z : ℕ)
    (rc : Public s d k S R p z) (pk : s.ints 1=k) (rR : s.ints 3=R) (pp : s.ints 1024=p)
    (hp : 0<p) (hn : 0<PhaseBudget.depth z) :
    let e := PhaseBudget.relative p z
    let L := GlobalBands.lastPhase k p R e (Real.sqrt_nonneg _) (GlobalBands.manuscriptWidth p PhaseBudget.aspect (PhaseBudget.depth z) hp (by decide) hn)
    let J := PhysicalEdge.gridLast p (PhaseBudget.depth z) ScheduledBands.multiplier (by exact_mod_cast ScheduledBands.multiplierSpec.1) hn
    ∃ t c, Executes xs tape setup s t c ∧ c≤cost d k S R p z L J ∧ t.ints 1043=L ∧ t.ints 1044=J ∧
      t.ints 1041=PhaseBudget.batch z ∧ t.ints 1042=p/4 ∧
      (∀ j,j<5 ∨ (1024≤j ∧ j≤1040) → t.ints j=s.ints j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  intro e L J
  obtain ⟨u,cu,eu,bu,ub,ui,ud⟩ := batchExec xs tape s z rc.exponent
  have keepU (i : ℕ) (h : i < 5 ∨ (1024 ≤ i ∧ i ≤ 1040)) : u.ints i=s.ints i := ui i (by omega) (by omega) (by omega)
  obtain ⟨v,cv,ev,bv,vr,vi,vd⟩ := quarterExec xs tape u p ((keepU _ (by decide)).trans pp) ((keepU _ (by decide)).trans rc.four)
  have vu (i : ℕ) (h : i < 5 ∨ (1024 ≤ i ∧ i ≤ 1041)) : v.ints i=u.ints i := by
    rcases h with sm|lg
    · exact MachineFrame.intsKeep ev (lo:=823) (by decide) (by omega)
    · exact vi i (by omega) (by omega)
  have pre (i : ℕ) (h : i < 5 ∨ (1024 ≤ i ∧ i ≤ 1040)) : v.ints i=s.ints i := (vu i (by omega)).trans (keepU i h)
  obtain ⟨w,ew,al,p2,n3,k4,r5,wi,ws,wc,wo⟩ := MachinePublicConversions.setupExec xs tape v
  have pv := (pre _ (by decide)).trans pp
  have nv := (pre _ (by decide)).trans rc.n
  have kv := (pre _ (by decide)).trans pk
  have rv := (pre _ (by decide)).trans rR
  rw [pv] at p2; rw [nv] at n3; rw [kv] at k4; rw [rv] at r5
  obtain ⟨t,et,tl,tj,ti,ts,tc,to_⟩ := MachineOuterBands.gridsExec xs tape w p (PhaseBudget.depth z) k R al hp hn p2 n3 k4 r5
  have pkp (i : ℕ) (h : i < 5 ∨ (1024 ≤ i ∧ i ≤ 1042)) : t.ints i=v.ints i :=
    (ti i (by omega) (by omega)).trans (wi i (by omega))
  refine ⟨t,_,eu.seq (ev.seq (ew.seq et)),?_,tl,tj,(pkp _ (by decide)).trans ((vu _ (by decide)).trans ub),
    (pkp _ (by decide)).trans vr,fun i h => (pkp i (by omega)).trans (pre i h),
    ts.trans (ws.trans (vd.2.2.1.trans ud.2.2.1)),tc.trans (wc.trans (vd.2.2.2.1.trans ud.2.2.2.1)),
    to_.trans (wo.trans (vd.2.2.2.2.trans ud.2.2.2.2))⟩
  have charge : MachinePublicConversions.cost v MachinePublicConversions.rows =
    (32*p+48)+(32*PhaseBudget.depth z+48)+(32*k+48)+(32*R+48) := by
    simp [MachinePublicConversions.cost,MachinePublicConversions.rows,pv,nv,kv,rv]; omega
  rw [charge]; rw [rc.exponent] at bu
  dsimp only [cost]
  have normal : MachinePublicConversions.pointers.length=17 := by decide
  rw [normal]; dsimp only [L,e,PhaseBudget.relative]; omega

end SeparatedGMM.MachineHighSchedule
