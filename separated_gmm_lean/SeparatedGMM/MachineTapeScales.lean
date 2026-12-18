import SeparatedGMM.MachineCast
import SeparatedGMM.MachineTapePilotSetup

/-! Compute all real scalar constants and guard the pilot division on every
execution, including zero pilots on arbitrary input tapes. -/
namespace SeparatedGMM.MachineTapeScales
open Machine MachineCompiler MachineInput MachineSigns MachineGaussianBatch MachinePublicTape MachineTapePilotSetup

def convertInts := Stmt.seq (MachineCast.cast 43 10) (.seq (MachineCast.cast 44 4) (MachineCast.cast 45 6))

theorem convertExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (k R Q A : ℕ)
    (p : Counts s k R Q A) :
    let root := GaussianTape.rootCount A k R Q
    let D := GaussianTape.epsDen Q
    let F := 800000000*k*R
    ∃ t, Executes xs tape convertInts s t (32*(root+D+F)+144) ∧ Counts t k R Q A ∧
      t.reals 10=root ∧ t.reals 4=D ∧ t.reals 6=F ∧ t.reals 9=1 ∧ t.reals 1=s.reals 1 ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  intro root D F
  obtain ⟨a,ha,va,_,ia,ra,sa,ba,oa⟩ := MachineCast.castExec xs tape s 43 10 (by decide)
  obtain ⟨b,hb,vb,_,ib,rb,sb,bb,ob⟩ := MachineCast.castExec xs tape a 44 4 (by decide)
  obtain ⟨t,ht,vt,unit,it,rt,st,bt,ot⟩ := MachineCast.castExec xs tape b 45 6 (by decide)
  have eR : s.ints 43=root := p.norm
  have eD : a.ints 44=D := (ia _ (by decide)).trans p.denom
  have eF : b.ints 45=F := (ib _ (by decide)).trans ((ia _ (by decide)).trans p.factor)
  rw [eR] at ha va
  rw [eD] at hb vb
  rw [eF] at ht vt
  refine ⟨t,?_,countsCongr p (fun j _ hi => (it j (by omega)).trans ((ib j (by omega)).trans (ia j (by omega)))),
    (rt _ (by decide) (by decide)).trans ((rb _ (by decide) (by decide)).trans va),
    (rt _ (by decide) (by decide)).trans vb,vt,unit,
    (rt _ (by decide) (by decide)).trans ((rb _ (by decide) (by decide)).trans (ra _ (by decide) (by decide))),
    st.trans (sb.trans sa),bt.trans (bb.trans ba),ot.trans (ob.trans oa)⟩
  convert ha.seq (hb.seq ht) using 1; ring

def factorCode := Stmt.branch (.le 53 52) (.prim (.literal 55 0) rfl)
  (.seq (.prim (.mul 55 55 53) rfl) (.prim (.div 55 54 55) rfl))

theorem factorExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (F η ell : ℝ)
    (hF : 0<F) (dest : s.ints 55=6) (ellPtr : s.ints 53=1) (etaPtr : s.ints 54=4)
    (zero : realReg s 52=0) (scale : s.reals 1=ell) (eta : s.reals 4=η) (fac : s.reals 6=F) :
    ∃ t c, Executes xs tape factorCode s t c ∧ c≤32 ∧ t.ints=s.ints ∧
      (0<ell → t.reals 6=η/(F*ell)) ∧ (∀ j, j≠6 → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  have guard : (Guard.le 53 52).holds s ↔ ell≤0 := by change realReg s 53≤realReg s 52 ↔ _; rw [zero]; simp [realReg,ellPtr,scale]
  by_cases pos : 0<ell
  · let a := setR s 55 (F*ell)
    let b := setR a 55 (η/(F*ell))
    have m : Executes xs tape (.prim (.mul 55 55 53) rfl) s a 8 := by
      apply Executes.prim; simp [step,place,setR,a,dest,ellPtr,fac,scale]
    have div : Executes xs tape (.prim (.div 55 54 55) rfl) a b 8 := by
      apply Executes.prim
      simp [step,place,setR,a,b,dest,etaPtr,eta,write,(mul_pos hF pos).ne']
    refine ⟨b,_,Executes.no (guard.not.mpr pos.not_ge) (m.seq div),by decide,rfl,fun _=>?_,?_,rfl,rfl,rfl⟩
    · simp [b,a,setR,write,dest]
    · intro j hj; simp [b,a,setR,write,dest,hj]
  · let a := setR s 55 0
    have z : Executes xs tape (.prim (.literal 55 0) rfl) s a 8 := by apply Executes.prim; simp [step,place,setR,a]
    exact ⟨a,_,Executes.yes (guard.mpr (le_of_not_gt pos)) z,by decide,rfl,fun h=>False.elim (pos h),
      fun j hj=>by simp [a,setR,write,dest,hj],rfl,rfl,rfl⟩

def addresses : List Assignment := [.const 52 0,.const 53 1,.const 54 4,.const 55 6,.const 56 7,.const 57 9]
def setScales := Stmt.seq (assignments addresses) (.seq (.prim (.literal 52 0) rfl)
  (.seq (.prim (.div 54 57 54) rfl) (.seq (.prim (.mul 56 54 54) rfl) factorCode)))

theorem scalesExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (k R Q A : ℕ)
    (p : Counts s k R Q A) (hk : 0<k) (hR : 0<R)
    (vr : s.reals 10=GaussianTape.rootCount A k R Q) (vD : s.reals 4=GaussianTape.epsDen Q)
    (vF : s.reals 6=((800000000*k*R:ℕ):ℝ)) (one : s.reals 9=1) :
    ∃ t c, Executes xs tape setScales s t c ∧ c≤104 ∧ Counts t k R Q A ∧
      Storage t (30+Q) (GaussianTape.rootCount A k R Q) (GaussianTape.rejectCount k Q) k R
        (GaussianTape.eta Q) (s.reals 1) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let eta := GaussianTape.eta Q
  let a := assigned s addresses
  let b := setR a 52 0
  let u := setR b 54 eta
  let v := setR u 56 (eta^2)
  have za : Executes xs tape (.prim (.literal 52 0) rfl) a b 8 := by apply Executes.prim; simp [b,step,place,setR]
  have posD : 0<GaussianTape.epsDen Q := by unfold GaussianTape.epsDen; positivity
  have nonzero : ((GaussianTape.epsDen Q):ℝ)≠0 := by exact_mod_cast posD.ne'
  have div : Executes xs tape (.prim (.div 54 57 54) rfl) b u 8 := by
    apply Executes.prim
    simp [step,place,b,u,setR,eta,GaussianTape.eta,a,addresses,assigned,Assignment.act,setI,write,vD,nonzero,one]
  have sq : Executes xs tape (.prim (.mul 56 54 54) rfl) u v 8 := by
    apply Executes.prim
    simp [step,place,b,u,v,setR,a,addresses,assigned,Assignment.act,setI,write,pow_two]
  have vreal (i : ℕ) (h0 : i≠0) (h4 : i≠4) (h7 : i≠7) : v.reals i=s.reals i := by
    simp [v,u,b,setR,a,addresses,assigned,Assignment.act,setI,write,h0,h4,h7]
  have vi (j : ℕ) (hj : j≤45) : v.ints j=s.ints j := by
    have sm (i : ℕ) (hi : 52 ≤ i) : j≠i := by omega
    simp [v,u,b,setR,a,addresses,assigned,Assignment.act,setI,write,sm]
  have v0 : v.reals 0=0 := by simp [v,u,b,setR,a,addresses,assigned,Assignment.act,setI,write]
  have v4 : v.reals 4=eta := by simp [v,u,b,setR,a,addresses,assigned,Assignment.act,setI,write]
  have v7 : v.reals 7=eta^2 := by simp [v,u,b,setR,a,addresses,assigned,Assignment.act,setI,write]
  let F : ℝ := ((800000000*k*R:ℕ):ℝ)
  have fp : 0<F := by dsimp [F]; positivity
  obtain ⟨t,c,run,cb,ti,tf,keep,ts,tc,tout⟩ := factorExec xs tape v F eta (s.reals 1) fp
    rfl rfl rfl v0 (vreal 1 (by decide) (by decide) (by decide)) v4
    ((vreal 6 (by decide) (by decide) (by decide)).trans vF)
  have pc' := countsCongr p (t:=t) (fun j _ hi => (congrFun ti j).trans (vi j hi))
  refine ⟨t,_,(assignmentsExec xs tape addresses s).seq (za.seq (div.seq (sq.seq run))),?_,pc',
    ⟨by omega,pc'.signs,pc'.raw,pc'.base,pc'.left,pc'.right,pc'.Lreg,(keep 0 (by decide)).trans v0,
      (keep 1 (by decide)).trans (vreal 1 (by decide) (by decide) (by decide)),?_,
      (keep 7 (by decide)).trans v7,(keep 10 (by decide)).trans ((vreal 10 (by decide) (by decide) (by decide)).trans vr)⟩,ts,tc,tout⟩
  · change 8*6+(8+(8+(8+c)))≤104; omega
  · intro pos; simpa [F] using tf pos

end SeparatedGMM.MachineTapeScales
