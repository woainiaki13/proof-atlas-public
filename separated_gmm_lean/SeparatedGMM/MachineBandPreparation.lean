import SeparatedGMM.MachineTrainingConstants
import SeparatedGMM.MachineHighScalars
import SeparatedGMM.MachineBasinRegisters

/-! Install the numerical schedule and persistent phase header after the
physical projection and rotation. The first band uses the unrotated observations. -/
noncomputable section
namespace SeparatedGMM.MachineBandPreparation
open Machine MachineCompiler MachineInput MachineNatural MachineSchedule MachinePublicTape MachineGaussianBatch
open MachineBasin MachineOutput MachineSigns

def recordBase := Stmt.seq (MachinePublicNat.copyI 1069 1085) (inc 1069)
def code := Stmt.seq MachineTrainingConstants.code (.seq MachineHighScalarLayout.code
  (.seq MachineHighScalars.code (.seq MachineBandSeed.code recordBase)))

def allocatorCost (p M : ℕ) := (costList MachineHighScalarLayout.table).eval
  (fun i => if i.val=1245 then M else if i.val=1240 then p else 0)+128
def cost (p k R z M : ℕ) :=
  MachineTrainingConstants.cap p k z+(allocatorCost p M+
  (((32*p+48+(32*PhaseBudget.depth z+48))+(8*MachineHighScalars.ptrs.length+8*MachineHighScalars.ops_.length))+
  (MachineBandSeed.cost k p R+16)))

def scalarBase (s : State) := s.ints 1246+s.ints 1245*s.ints 1240

structure Public (s : State) (p k S R z M : ℕ) : Prop where
  p_ : s.ints 1024=p
  k_ : s.ints 1=k
  R_ : s.ints 3=R
  z_ : s.ints 1026=z
  levels : s.ints 1030=PhaseBudget.depth z
  aspect : s.ints 1031=PhaseBudget.aspect*PhaseBudget.depth z
  rows : s.ints 1041=PhaseBudget.batch z
  radius : s.ints 1042=p/4
  panel : s.ints 1032=PhaseBudget.panel S p z
  dim : s.ints 1240=p
  total : s.ints 1245=M

abbrev kept (i : ℕ) := i<7 ∨ i=188 ∨ i=193 ∨
  (1024 ≤ i ∧ i<1069) ∨ (1232 ≤ i ∧ i<1280)

structure Header {k p R : ℕ} (s : State) (b unrot z : ℕ) (hk : 0 < k) (X : GlobalBands.Raw k p) : Prop where
  layout : MachineHighScalarLayout.layout s b unrot
  record : s.ints 1069=b+16
  seed : s.reals b=GlobalBands.first k p R hk X
  constants : MachineHighScalars.Values s b p (PhaseBudget.depth z)
    (MachineTrainingConstants.schedule p k z).clip (MachineTrainingConstants.schedule p k z).threshold
  width : s.ints 1230=(MachineTrainingConstants.schedule p k z).width
  sweeps : s.ints 1231=(MachineTrainingConstants.schedule p k z).sweeps
  gridExponent : s.ints 1219=RankCost.gridExponent p PhaseBudget.aspect (PhaseBudget.depth z)
  degree : s.ints 1222=RankCost.degree (TrainingSchedule.degreeConstant 1) (PhaseBudget.depth z)
    (RankCost.gridExponent p PhaseBudget.aspect (PhaseBudget.depth z))

private def planePorts (i : ℕ) : Bool := decide (i=188 ∨ i=193)
private theorem seedFrame : MachineBasinRegisters.safe planePorts MachineBandSeed.code=true := by decide

theorem execute {d n p k S R z M} (xs : List Bool) (tape : Tape d n) (s : State)
    (hk : 0 < k) (hp : 0 < p) (hr : 0 < R) (hz : 0 < z) (pub : Public s p k S R z M)
    (X : GlobalBands.Raw k p) (obs : MachineAffineBatch.rowMajor s (s.ints 1244) X)
    (rawLo : 30 ≤ s.ints 1244) (bLo : 32 ≤ scalarBase s)
    (initialRoom : s.ints 1244+(3400*k+3400*k)*p ≤ scalarBase s) :
    ∃ t c, Executes xs tape code s t c ∧ c ≤ cost p k R z M ∧
      Header (R:=R) t (scalarBase s) (s.ints 1244) z hk X ∧
      (∀ j, kept j → t.ints j=s.ints j) ∧
      (∀ j,30 ≤ j → j < scalarBase s → t.reals j=s.reals j) ∧ Stable s t := by
  let b := scalarBase s
  obtain ⟨u,cu,eu,bu,constants,frame⟩ := MachineTrainingConstants.execute xs tape s hz
    pub.p_ pub.k_ pub.z_ pub.levels pub.aspect pub.radius pub.rows pub.panel
  have holdU (i : ℕ) (h : kept i) : u.ints i=s.ints i := by
    unfold kept at h
    exact frame.regs _ (by unfold MachineRankSchedule.clean; omega) (by omega)
  have ub : u.ints 1246+u.ints 1245*u.ints 1240=b := by
    rw [holdU 1246 (by decide),holdU 1245 (by decide),holdU 1240 (by decide)];rfl
  obtain ⟨v,ev,layout,vi,vf⟩ := MachineHighScalarLayout.execute xs tape u
  rw [ub,holdU 1244 (by decide)] at layout
  have fee : (costList MachineHighScalarLayout.table).eval (fun i=>u.ints i)+128=allocatorCost p M := by
    change (costList MachineHighScalarLayout.table).eval (fun i=>if i.val=1245 then u.ints 1245 else if i.val=1240 then u.ints 1240 else 0)+128=_
    rw [holdU 1245 (by decide),pub.total,holdU 1240 (by decide),pub.dim];rfl
  rw [fee] at ev
  have holdV (i : ℕ) (h : kept i) : v.ints i=s.ints i := by
    unfold kept at h
    exact (vi _ (by omega)).trans (holdU _ h)
  obtain ⟨w,ew,values,wr,wi,wio⟩ := MachineHighScalars.execute xs tape v b _ p _ hp layout bLo
    ((holdV _ (by decide)).trans pub.p_) ((holdV _ (by decide)).trans pub.levels)
  rw [vf.1,constants.clip,constants.threshold] at values
  have holdW (i : ℕ) (h : kept i) : w.ints i=s.ints i := by
    unfold kept at h
    exact (wi _ (by omega)).trans (holdV _ h)
  have slot (i : ℕ) (hi : i<16) : w.ints (1070+i)=(if i=3 then s.ints 1244 else b+i) :=
    (wi _ (by omega)).trans (layout i hi)
  have start : w.ints 1070=b := slot 0 (by decide)
  have raw : w.ints 1073=s.ints 1244 := slot 3 (by decide)
  have readW (i : ℕ) (lo : 30 ≤ i) (hi : i < b) : w.reals i=s.reals i :=
    (wr i (by omega) (.inl hi)).trans ((congrFun vf.1 i).trans (frame.cells i (by omega)))
  have obsW : MachineAffineBatch.rowMajor w (w.ints 1073) X := by
    intro i j
    rw [raw,readW _ (by omega) (by have := MachineTapeLayout.indexBound i j;change _ < scalarBase s; omega)]
    exact obs i j
  obtain ⟨a,ea,correct,ar,ai,aio⟩ := MachineBandSeed.execute xs tape w X hk hp hr
    ((holdW _ (by decide)).trans pub.p_) ((holdW _ (by decide)).trans pub.k_)
    ((holdW _ (by decide)).trans pub.R_) (by rwa [raw]) (by rwa [raw,start]) obsW
  let v0 := setI a 1069 (a.ints 1085)
  let t := setI v0 1069 (v0.ints 1069+1)
  have er : Executes xs tape recordBase a t 16 := (show Executes xs tape (MachinePublicNat.copyI 1069 1085) a v0 8 from .prim rfl).seq
    (show Executes xs tape (inc 1069) v0 t 8 from .prim rfl)
  have finalI (i : ℕ) (d : i≠1069) : t.ints i=a.ints i := by simp [t,v0,setI,write,d]
  have large (i : ℕ) (h : 900 ≤ i) (ne : i≠1069) : t.ints i=w.ints i := (finalI _ ne).trans (ai _ (.inr h))
  have after (i : ℕ) (h : 1085 < i ∧ i<1280) : t.ints i=u.ints i := (large _ (by omega) (by omega)).trans
    ((wi _ (by omega)).trans (vi _ (.inr h)))
  have keepCells (i : ℕ) (h : 0 < i) : t.reals (b+i)=w.reals (b+i) := ar _ (by omega) (by rw [start];omega)
  have stored : MachineHighScalars.Values t b p (PhaseBudget.depth z) (MachineTrainingConstants.schedule p k z).clip
      (MachineTrainingConstants.schedule p k z).threshold := by
    obtain ⟨v1,v2,v4,v5,v6,v7,v8,v9,v10,v11⟩ := values
    constructor <;> rw [keepCells _ (by decide)] <;> assumption
  refine ⟨t,_,eu.seq (ev.seq (ew.seq (ea.seq er))),?_,⟨fun i hi=>(large _ (by omega) (by omega)).trans (slot _ hi),
    ?_,?_,stored,(after _ (by decide)).trans constants.width,(after _ (by decide)).trans constants.sweeps,
    (after _ (by decide)).trans constants.gridExponent,(after _ (by decide)).trans constants.degree⟩,?_,?_,?_⟩
  · unfold cost;omega
  · have h15 := (ai 1085 (.inr (by decide))).trans (slot 15 (by decide))
    change a.ints 1085+1=b+16
    rw [h15];rfl
  · change a.reals b=_
    rwa [start] at correct
  · intro i h
    rw [finalI _ (by unfold kept at h; omega)]
    refine Eq.trans ?_ (holdW _ h)
    rcases h with sm|orig|basis|lg|big
    · exact ai _ (.inl (by omega))
    · subst i; exact MachineBasinRegisters.intsKeep ea seedFrame (by decide)
    · subst i; exact MachineBasinRegisters.intsKeep ea seedFrame (by decide)
    · exact ai _ (.inr (by omega))
    · exact ai _ (.inr (by omega))
  · intro i lo hi
    exact (ar _ lo (by rw [start];omega)).trans (readW _ lo hi)
  · exact (show Stable s u from ⟨frame.samples,frame.coins,frame.output,frame.inputPos⟩).trans
      ((show Stable u v from ⟨vf.2.2.1,vf.2.2.2.1,vf.2.2.2.2,vf.2.1⟩).trans (wio.trans (aio.trans ⟨rfl,rfl,rfl,rfl⟩)))

end SeparatedGMM.MachineBandPreparation
