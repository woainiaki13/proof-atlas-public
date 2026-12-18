import SeparatedGMM.MachineOuterSchedule
import SeparatedGMM.MachinePostPilot

/-! Fixed public scheduling, suffix reservation, joint Gaussian simulation,
and loading of the raw prefix. The remaining source segment is the original
fresh pilot evaluated by the probabilistic theorem. -/
noncomputable section
namespace SeparatedGMM.MachineOuterSource
open Machine MachineCompiler MachineNatural MachineSchedule MachinePublicTape MachineStagedInput
open MachineOuterSchedule MachineOuterSizes MachinePhysicalInput

def program (A : ℕ) := Stmt.seq MachineOuterSchedule.program (.seq (MachinePostPilot.reserve A) (load A))

def shortPorts : Fin 8 → Fin 1036 := ![0,1,2,3,4,5,6,1035]
def seven : Fin 7 → Fin 8 := ![0,1,2,3,4,5,6]
def shortPad (A : ℕ) : List (Expr 8) :=
  let q : Expr 7 := .var 6
  let rt := reindex inputReg (MachineSchedule.rootCount A)
  let L := reindex inputReg MachineSchedule.rejectCount
  let bt := .times q (rt.power 2)
  let obs := .plus (.var 5) (.plus (.times (.nat 68000) (.var 1)) (.times q (.plus L L)))
  [reindex seven bt,.plus (reindex seven obs) (.var 7)]

theorem pad (A : ℕ) : MachinePostPilot.padding A=(shortPad A).map (reindex shortPorts) := rfl

private theorem reCost {a b : ℕ} (f : Fin a → Fin b) (es : List (Expr a)) :
    costList (es.map (reindex f))=reindex f (costList es) := by
  have one (e : Expr a) : (reindex f e).cost=reindex f e.cost := by
    induction e <;> simp_all [reindex,Expr.cost]
  induction es with
  | nil => rfl
  | cons e es ih => simp [costList,reindex,one,ih]

def rawArgs (k d S R t raw q : ℕ) : Fin 7 → ℕ := ![d,k,S,R,t,raw,q]
def padArgs (k d S R t raw q N : ℕ) : Fin 8 → ℕ := ![d,k,S,R,t,raw,q,N]

def cost (A k d S R t : ℕ) (hk : 3≤k) (ks : k≤S) (hr : 1≤R) :=
  let p := min d k
  let S0 := ProjectedCoarse.stage k p S R hk ks hr
  let L := FullInitialization.prefixLayout k d S R S0
  let N := BasinInitialization.pilotSize k S p
  MachineOuterSchedule.cost k d S R hk ks hr +
    ((costList (shortPad A)).eval (padArgs k d S R t L.raw L.scalars N) +
      ((MachineNormalGenerator.budget A).eval (rawArgs k d S R t L.raw L.scalars)+1000+((48+36*d)*L.raw+8)))

set_option maxRecDepth 12000 in
theorem localLoad (A : ℕ) : MachineUpperFrame.privateBelow 1024 (load A) = true := rfl

structure PublicState (t : State) (k d S R : ℕ) (hk : 3≤k) (ks : k≤S) (hr : 1≤R) : Prop where
  dims : t.ints 1024=min d k
  log : t.ints 1026=ProjectedCoarse.z S R
  flag : t.ints 1028=(if ProjectedCoarse.high (min d k) S R then 1 else 0)
  sizes : Public t d k S R (min d k) (ProjectedCoarse.z S R)
  bands : BandTable t k (min d k) S R hk ks hr

private theorem movePublic {u v : State} {k d S R : ℕ} {hk : 3≤k} {ks : k≤S} {hr : 1≤R}
    (a : PublicState u k d S R hk ks hr) (keep : ∀ j,1024≤j → j≤1044 → v.ints j=u.ints j) :
    PublicState v k d S R hk ks hr := by
  refine ⟨(keep 1024 (by decide) (by decide)).trans a.dims,(keep 1026 (by decide) (by decide)).trans a.log,
    (keep 1028 (by decide) (by decide)).trans a.flag,?_,?_⟩
  · have h := a.sizes; cases h; constructor <;> (rw [keep] <;> first | assumption | decide)
  · have h := a.bands; cases h; constructor <;> intro h <;> (rw [keep] <;> first | solve_by_elim | decide)

attribute [local irreducible] MachineStagedInput.readPhase
theorem execute {k d S R : ℕ} (A : ℕ) (hk : 3≤k) (hd : 0<d) (ks : k≤S) (hr : 1≤R) (hA : 0<A)
    (xs : List Bool) (tape : Tape d (FullInitialization.budget A k d S R hk ks hr)) (s : State)
    (rd : s.ints 0=d) (rk : s.ints 1=k) (rs : s.ints 2=S) (rR : s.ints 3=R)
    (cs : s.samples=0) (cb : s.coins=0) :
    let p := min d k
    let f := ProjectedCoarse.stage k p S R hk ks hr
    let L := FullInitialization.prefixLayout k d S R f
    let N := BasinInitialization.pilotSize k S p
    let w := readPhase (extended L N) A k R (by omega) hd tape
    ∃ t c, Executes xs tape (program A) s t c ∧ c≤cost A k d S R (s.ints 4) hk ks hr ∧
      readBank L t=w.1 ∧ t.samples=O k L.scalars+L.raw ∧ t.coins=B A k R L.scalars ∧
      t.outputRev=s.outputRev ∧ (∀ j<5,t.ints j=s.ints j) ∧
      t.ints 5=L.raw ∧ t.ints 6=L.scalars ∧ PublicState t k d S R hk ks hr ∧
      t.ints 1064=B A k R L.scalars ∧ t.ints 1065=O k L.scalars+L.raw+N ∧
      ∃ cap : t.samples+N≤FullInitialization.budget A k d S R hk ks hr,
        MachineAffineBatch.rows tape t.samples N cap=w.2 := by
  intro p f L N w
  obtain ⟨u,cu,eu,bu,rows,ns,up,uz,uf,ui,us,uc,uo,utab,band⟩ := MachineOuterSchedule.execute xs tape s k S R hk hd ks hr rd rk rs rR
  have pub : PublicState u k d S R hk ks hr := ⟨up,uz,uf,utab,band⟩
  have u0 := (ui 0 (by decide)).trans rd
  have u1 := (ui 1 (by decide)).trans rk
  have u2 := (ui 2 (by decide)).trans rs
  have u3 := (ui 3 (by decide)).trans rR
  have u4 := ui 4 (by decide)
  have ua : (fun i => u.ints (shortPorts i))=padArgs k d S R (s.ints 4) L.raw L.scalars N := by
    funext i; fin_cases i
    · exact u0
    · exact u1
    · exact u2
    · exact u3
    · exact u4
    · exact rows
    · exact ns
    · exact utab.pilot
  obtain ⟨v,ev,vbits,vobs,vi,vd⟩ := MachinePostPilot.reserveExec xs tape A u
  rw [pad,reCost,evalReindex,ua] at ev
  rw [u1,u3,ns] at vbits
  rw [u1,ns,rows,utab.pilot] at vobs
  have va : (fun (i : Fin 7) => v.ints i)=rawArgs k d S R (s.ints 4) L.raw L.scalars := by
    funext i; rw [vi _ (by have := i.isLt; omega)]; fin_cases i
    · exact u0
    · exact u1
    · exact u2
    · exact u3
    · exact u4
    · exact rows
    · exact ns
  let src : Tape d ((L.raw+N)+PhysicalLayout.simSize A k d R L.scalars) := tape
  obtain ⟨t,ce,ex,bc,bank,ts,tc,to_,ti,cap,re⟩ := prefixExec L N A k R xs (by omega) hd hr hA src v
    ((vi _ (by decide)).trans u0) ((vi _ (by decide)).trans u1) ((vi _ (by decide)).trans u3)
    ((vi _ (by decide)).trans rows) ((vi _ (by decide)).trans ns) (vd.2.2.1.trans (us.trans cs)) (vd.2.2.2.1.trans (uc.trans cb))
  rw [va] at bc
  have high (j : ℕ) (h : 1024≤j) : t.ints j=v.ints j := MachineUpperFrame.keep ex (localLoad A) h
  refine ⟨t,_,eu.seq (ev.seq ex),?_,bank,ts,tc,to_.trans (vd.2.2.2.2.trans uo),
    fun i h => (ti i (by omega)).trans ((vi i (by omega)).trans (ui i h)),
    (ti 5 (by decide)).trans ((vi 5 (by decide)).trans rows),(ti 6 (by decide)).trans ((vi 6 (by decide)).trans ns),
    movePublic pub (fun j a b => (high j a).trans (vi j (by omega))),(high 1064 (by decide)).trans vbits,
    (high 1065 (by decide)).trans vobs,cap,re⟩
  exact Nat.add_le_add bu (Nat.add_le_add_left bc _)
end SeparatedGMM.MachineOuterSource
