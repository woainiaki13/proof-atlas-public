import SeparatedGMM.MachineOuterSource

/-! Interface between the fitted-plane/coarse-center register code and the
actual full stream. All work before and after that numerical middle stage
is a fixed program, including consumption of the public padding. -/
noncomputable section
namespace SeparatedGMM.MachineOuterInitializer
open Machine MachineCompiler MachineBasin MachineStagedInput MachinePilotAssembly MachineOuterSource
open MachineBasinDispatch

def program (A : ℕ) (coarse : Stmt) := Stmt.seq (MachineOuterSource.program A)
  (.seq coarse (.seq MachineBasinPilot.program MachinePostPilot.program))

def pilotCost (d k S : ℕ) := MachineBasinPilot.bound ![k,d,min d k,S,0,0,0,0]

def total (A k d S R t C : ℕ) (hk : 3≤k) (ks : k≤S) (hr : 1≤R) :=
  let f := ProjectedCoarse.stage k (min d k) S R hk ks hr
  let L := FullInitialization.prefixLayout k d S R f
  let N := BasinInitialization.pilotSize k S (min d k)
  MachineOuterSource.cost A k d S R t hk ks hr+
    (C+(pilotCost d k S+MachinePostPilot.cost d (B A k R L.scalars) (O k L.scalars+L.raw+N) (k*(d+2))))

structure Ready {k d S R : ℕ} (hk : 3≤k) (ks : k≤S) (hr : 1≤R) (s : State) : Prop where
  d_ : s.ints 0=d
  k_ : s.ints 1=k
  s_ : s.ints 2=S
  R_ : s.ints 3=R
  raw : s.ints 5=(FullInitialization.prefixLayout k d S R (ProjectedCoarse.stage k (min d k) S R hk ks hr)).raw
  normal : s.ints 6=(FullInitialization.prefixLayout k d S R (ProjectedCoarse.stage k (min d k) S R hk ks hr)).scalars
  public_ : PublicState s k d S R hk ks hr

/-- The only stateful input to either numerical branch is the observed RAM.
Its time bound is uniform over contents; the saved pair of padding counters
and the five input words are preserved. -/
def Coarse {d n k S R : ℕ} (hk : 3≤k) (ks : k≤S) (hr : 1≤R) (xs : List Bool) (tape : Tape d n)
    (cmd : Stmt) (C : ℕ) :=
  let f := ProjectedCoarse.stage k (min d k) S R hk ks hr
  let L := FullInitialization.prefixLayout k d S R f
  ∀ u, Ready (d:=d) hk ks hr u → ∃ v c, Executes xs tape cmd u v c ∧ c≤C ∧
    Materialized v (FullInitialization.fitted k d S R f (MachinePhysicalInput.readBank L u))
      (FullInitialization.coarse k d S R f (MachinePhysicalInput.readBank L u)) ∧
    (∀ i<5,v.ints i=u.ints i) ∧ v.ints 1064=u.ints 1064 ∧ v.ints 1065=u.ints 1065 ∧ Stable u v

private theorem pilotExact {d k p S : ℕ} (v : State) {U : AffineFit.Plane d p} {c : Fin k → Point d}
    (store : Materialized v U c) (w : v.ints 2=S) (p_eq : p=min d k) :
    MachineBasinPilot.bound (arguments v)=pilotCost d k S := by
  unfold MachineBasinPilot.bound pilotCost
  simp only [MachineBasinPilot.bound]
  rw [costIgnoresAddresses (arguments v)]
  change allocateCost.eval ![v.ints 1,v.ints 0,v.ints 665,v.ints 2,0,0,0,0] + MachineBasinDispatch.cost _ _ _ + _ = _
  rw [show (arguments v) 0=v.ints 1 by rfl,show (arguments v) 1=v.ints 0 by rfl,
    show (arguments v) 2=v.ints 665 by rfl,show (arguments v) 3=v.ints 2 by rfl,store.dim,store.components,store.rank,w,p_eq]
  rfl

attribute [local irreducible] MachineStreamOrder.firstRead MachineStagedInput.readPhase
theorem execute {k d S R : ℕ} (A : ℕ) (hk : 3≤k) (hd : 0<d) (ks : k≤S) (hr : 1≤R) (hA : 0<A)
    (xs : List Bool) (tape : Tape d (FullInitialization.budget A k d S R hk ks hr)) (s : State)
    (rd : s.ints 0=d) (rk : s.ints 1=k) (rs : s.ints 2=S) (rR : s.ints 3=R)
    (cs : s.samples=0) (cb : s.coins=0) (coarse : Stmt) (C : ℕ) (run : Coarse hk ks hr xs tape coarse C) :
    ∃ t c, Executes xs tape (program A coarse) s t c ∧ c≤total A k d S R (s.ints 4) C hk ks hr ∧
      (∀ i<5,t.ints i=s.ints i) ∧ t.samples=FullInitialization.budget A k d S R hk ks hr ∧
      t.coins=FullInitialization.budget A k d S R hk ks hr ∧ t.outputRev=s.outputRev ∧
      t.ints 8=k*(d+2) ∧ 22<t.ints 9 ∧ MachineBasinFit.Result t (t.ints 9)
        (MachineStreamOrder.firstRead A k d S R hk hd ks hr (MachineTapeLayout.history tape)) := by
  let f := ProjectedCoarse.stage k (min d k) S R hk ks hr
  let L := FullInitialization.prefixLayout k d S R f
  let N := BasinInitialization.pilotSize k S (min d k)
  let w := readPhase (extended L N) A k R (by omega) hd tape
  let OB := O k L.scalars
  let BT := B A k R L.scalars
  obtain ⟨u,cu,eu,bu,bank,us,uc,uo,ui,raw,ns,pr,bit,obs,cap,fresh⟩ :=
    MachineOuterSource.execute A hk hd ks hr hA xs tape s rd rk rs rR cs cb
  obtain ⟨v,cv,ev,bv,store,vi,vb,vo,vio⟩ := run u ⟨(ui 0 (by decide)).trans rd,(ui 1 (by decide)).trans rk,
    (ui 2 (by decide)).trans rs,(ui 3 (by decide)).trans rR,raw,ns,pr⟩
  change MachinePhysicalInput.readBank L u=w.1 at bank
  change Materialized v (FullInitialization.fitted k d S R f (MachinePhysicalInput.readBank L u))
    (FullInitialization.coarse k d S R f (MachinePhysicalInput.readBank L u)) at store
  rw [bank] at store
  have ws : v.ints 2=S := (vi 2 (by decide)).trans ((ui 2 (by decide)).trans rs)
  have vcap : v.samples+N≤FullInitialization.budget A k d S R hk ks hr := vio.samples ▸ cap
  have next (hc : v.samples+N≤FullInitialization.budget A k d S R hk ks hr) :
      MachineAffineBatch.rows tape v.samples N hc=w.2 := by
    have eq : MachineAffineBatch.rows tape v.samples N hc=MachineAffineBatch.rows tape u.samples N cap := by
      funext i; unfold MachineAffineBatch.rows; congr 1; exact Fin.ext (show v.samples+i.val=u.samples+i.val by rw [vio.samples])
    exact eq.trans fresh
  obtain ⟨b,cp,ep,bp,result,fin,lo⟩ := MachinePilotAssembly.fromBranch A hk hd ks hr xs tape v store ws next vcap
  have after := MachinePostPilot.reserveSurvivesPilot ep
  have budgetEq : FullInitialization.budget A k d S R hk ks hr=(L.raw+N)+(OB+BT) := rfl
  have b1064 : b.ints 1064=BT := after.1.trans (vb.trans bit)
  have b1065 : b.ints 1065=OB+L.raw+N := after.2.trans (vo.trans obs)
  have cs' : b.samples=OB+L.raw+N := by rw [fin.samples,vio.samples,us]
  have cb' : b.coins=BT := fin.coins.trans (vio.coins.trans uc)
  obtain ⟨t,et,par,ti,ts,tc,to_,_⟩ := MachinePostPilot.run xs tape b k _ result fin.words
    (by rw [budgetEq,b1064,cs'];omega) (by rw [budgetEq,b1065,cb'];omega)
  have pc : cp≤pilotCost d k S := bp.trans_eq (pilotExact v store ws rfl)
  have br (i : ℕ) (h : i<5) : b.ints i=v.ints i := by
    interval_cases i
    · exact fin.dim
    all_goals exact fin.registers _ (by decide)
  rw [b1064,b1065,fin.words] at et
  refine ⟨t,_,eu.seq (ev.seq (ep.seq et)),?_,fun i hi=>(ti i (by omega)).trans ((br i hi).trans ((vi i hi).trans (ui i hi))),
    by rw [ts,budgetEq,b1064,cs'];omega,by rw [tc,budgetEq,b1065,cb'];omega,
    to_.trans (fin.output.trans (vio.output.trans uo)),(ti 8 (by decide)).trans fin.words,
    (ti 9 (by decide)) ▸ lo,par⟩
  exact Nat.add_le_add bu (Nat.add_le_add bv (Nat.add_le_add_right pc _))

end SeparatedGMM.MachineOuterInitializer
