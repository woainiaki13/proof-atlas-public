import SeparatedGMM.MachineHighSchedule

/-! One fixed initialization schedule. The schedule reads only parsed public
input registers and produces the exact two size arguments to the simulator. -/
noncomputable section
namespace SeparatedGMM.MachineOuterSchedule
open Machine MachineCompiler MachineNatural MachineSchedule MachinePublicTape MachineOuterSizes MachineOuterCounts

def program := Stmt.seq MachineDimensionDispatch.header (.seq rawCode
  (MachineDimensionDispatch.dispatch (commit false) (.seq MachineHighSchedule.setup (commit true))))

def headerCost (k S R p z : ℕ) := (32*k+48)+((40+32*R)*S+24)+(32*(S*R)+104+32*z)+
  ((40+32*z)*MachineDimensionDispatch.cutoffFactor+32*p+80)

def cost (k d S R : ℕ) (hk : 3≤k) (ks : k≤S) (hr : 1≤R) :=
  let p := min d k
  let z := ProjectedCoarse.z S R
  headerCost k S R p z + (costList expressions).eval (vars d k S R p z) + 16 +
    if h : ProjectedCoarse.high p S R then
      let A := ProjectedCoarse.design hk ks hr h
      MachineHighSchedule.cost d k S R p z (A.L-1) A.J +
        (costList (counts true)).eval (highs k d S R p z (A.L-1))+16
    else (costList (counts false)).eval (highs k d S R p z 0)+16

private theorem listCost {a b : ℕ} (f : Fin a → Fin b) (es : List (Expr a)) :
    costList (es.map (reindex f))=reindex f (costList es) := by
  have one (e : Expr a) : (reindex f e).cost=reindex f e.cost := by
    induction e <;> simp_all [reindex,Expr.cost]
  induction es with
  | nil => rfl
  | cons e es ih => simp [costList,reindex,one,ih]

private theorem layoutCounts {d k S R : ℕ} (A : ProjectedCoarse.Stage k (min d k)) :
    let L := FullInitialization.prefixLayout k d S R A
    (L.raw,L.scalars)=(AffineSampling.sampleSize k d S R+A.raw,d*(min d k)+A.scalars) := by
  change (_+d*0+(_+0),(0+d*(min d k))+(0+_))=_
  simp [PhysicalLayout.draws,PhysicalLayout.normals]

structure BandTable (s : State) (k p S R : ℕ) (hk : 3≤k) (ks : k≤S) (hr : 1≤R) : Prop where
  N : ∀ h : ProjectedCoarse.high p S R, s.ints 1041=(ProjectedCoarse.design hk ks hr h).N
  r : ∀ h : ProjectedCoarse.high p S R, s.ints 1042=(ProjectedCoarse.design hk ks hr h).r
  last : ∀ h : ProjectedCoarse.high p S R, s.ints 1043=(ProjectedCoarse.design hk ks hr h).L-1
  grid : ∀ h : ProjectedCoarse.high p S R, s.ints 1044=(ProjectedCoarse.design hk ks hr h).J

private theorem move {u v : State} {d k p S R z : ℕ} (a : Public u d k S R p z)
    (keep : ∀ j,1030≤j → j≤1040 → v.ints j=u.ints j) : Public v d k S R p z := by
  cases a; constructor <;> (rw [keep] <;> first | assumption | decide)

attribute [local irreducible] PhaseBudget.batch ProjectedCoarse.design PhysicalEdge.gridLast GlobalBands.lastPhase
  PhaseBudget.aspect PhaseBudget.cutoff
theorem execute {d n : ℕ} (xs : List Bool) (tape : Tape d n) (s : State) (k S R : ℕ)
    (hk : 3≤k) (hd : 0<d) (ks : k≤S) (hr : 1≤R)
    (rd : s.ints 0=d) (rk : s.ints 1=k) (rs : s.ints 2=S) (rR : s.ints 3=R) :
    let p := min d k
    let z := ProjectedCoarse.z S R
    let A := ProjectedCoarse.stage k p S R hk ks hr
    let L := FullInitialization.prefixLayout k d S R A
    ∃ t c, Executes xs tape program s t c ∧ c≤cost k d S R hk ks hr ∧
      t.ints 5=L.raw ∧ t.ints 6=L.scalars ∧ t.ints 1024=p ∧ t.ints 1026=z ∧
      t.ints 1028=(if ProjectedCoarse.high p S R then 1 else 0) ∧
      (∀ j<5,t.ints j=s.ints j) ∧ t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev ∧
      Public t d k S R p z ∧ BandTable t k p S R hk ks hr := by
  intro p z A L
  obtain ⟨u,cu,eu,bu,up,_,uz,uf,ui,us,uc,uo⟩ := MachineDimensionDispatch.headerExec xs tape s k S R rd rk rs rR
  have regs (i : Fin 6) : u.ints (input i)=vars d k S R p z i := by
    fin_cases i
    · exact (ui 0 (by decide)).trans rd
    · exact (ui 1 (by decide)).trans rk
    · exact (ui 2 (by decide)).trans rs
    · exact (ui 3 (by decide)).trans rR
    · exact up
    · exact uz
  obtain ⟨v,ev,tab,vi,vd⟩ := rawExec xs tape u k S R p z regs
  have vp := (vi 1024 (by decide)).trans up
  have vz := (vi 1026 (by decide)).trans uz
  have vf : v.ints 1028=(if ProjectedCoarse.high p S R then 1 else 0) := (vi 1028 (by decide)).trans uf
  have vi0 (i : ℕ) (h : i<5) := (vi i (by omega)).trans (ui i h)
  have ss := vd.2.2.1.trans us
  have bc := vd.2.2.2.1.trans uc
  have ot := vd.2.2.2.2.trans uo
  have pre : cu≤headerCost k S R p z := bu
  have countsL := layoutCounts (d:=d) (k:=k) (S:=S) (R:=R) A
  by_cases hh : ProjectedCoarse.high p S R
  · let D := ProjectedCoarse.design hk ks hr hh
    have pos : 2≤S*R := (show 2≤S by omega).trans (Nat.le_mul_of_pos_right _ hr)
    have hn : 0<PhaseBudget.depth z := Nat.mul_pos (by decide) (Nat.clog_pos (by decide) (by omega))
    obtain ⟨w,cw,ew,bw,rL,rJ,rN,rq,wi,ws,wc,wo⟩ := MachineHighSchedule.run xs tape v k S R p z tab
      ((vi0 1 (by decide)).trans rk) ((vi0 3 (by decide)).trans rR) vp (by dsimp [p]; omega) hn
    have last : w.ints 1043=D.L-1 := by simpa only [D,ProjectedCoarse.design,Nat.add_sub_cancel] using rL
    have costW : cw≤MachineHighSchedule.cost d k S R p z (D.L-1) D.J := by simpa only [D,ProjectedCoarse.design,Nat.add_sub_cancel] using bw
    have eq : values w=highs k d S R p z (D.L-1) := by
      funext i; fin_cases i
      · exact (wi 1030 (by decide)).trans tab.n
      · exact (wi 1032 (by decide)).trans tab.T
      · exact (wi 1034 (by decide)).trans tab.affine
      · exact (wi 1036 (by decide)).trans tab.low
      · exact (wi 1037 (by decide)).trans tab.sketch
      · exact (wi 1038 (by decide)).trans tab.qr
      · exact (wi 1039 (by decide)).trans tab.pilotPairs
      · exact rN
      · exact rq
      · exact last
    obtain ⟨t,ct,et,bnd,a,b,ti,td⟩ := commitExec xs tape w true
    rw [listCost,evalReindex] at bnd
    change ct=(costList (counts true)).eval (values w)+16 at bnd
    rw [eq] at a b bnd
    have stage : A=ProjectedCoarse.highStage hk ks hr hh := by dsimp only [A,ProjectedCoarse.stage]; rw [dif_pos hh]
    have ab : (_,_)=(L.raw,L.scalars) := (highExact (d:=d) hk ks hr hh).trans (by
      rw [countsL]; rw [stage]; rfl)
    have no : ¬(Guard.zero 1028).holds v := by change v.ints 1028≠0; rw [vf,if_pos hh]; decide
    have keeps (i : ℕ) (h : i<5 ∨ (1024 ≤ i ∧ i ≤ 1040)) : t.ints i=v.ints i :=
      (ti i (by omega) (by omega) (by omega)).trans (wi i h)
    refine ⟨t,_,eu.seq (ev.seq (.no no (ew.seq et))),?_,a.trans (congrArg Prod.fst ab),b.trans (congrArg Prod.snd ab),
      (keeps _ (by decide)).trans vp,(keeps _ (by decide)).trans vz,(keeps _ (by decide)).trans vf,
      fun i h => (keeps i (Or.inl h)).trans (vi0 i h),td.2.2.1.trans (ws.trans ss),td.2.2.2.1.trans (wc.trans bc),
      td.2.2.2.2.trans (wo.trans ot),move tab (fun i a b => keeps i (by omega)),?_⟩
    · dsimp only [cost]; rw [dif_pos hh]; dsimp only [D,p,z] at pre costW bnd ⊢; omega
    · refine ⟨fun _ => ?_,fun _ => ?_,fun _ => ?_,fun _ => ?_⟩
      · simpa only [ProjectedCoarse.design] using (ti 1041 (by decide) (by decide) (by decide)).trans rN
      · simpa only [ProjectedCoarse.design] using (ti 1042 (by decide) (by decide) (by decide)).trans rq
      · exact (ti 1043 (by decide) (by decide) (by decide)).trans last
      · simpa only [ProjectedCoarse.design] using (ti 1044 (by decide) (by decide) (by decide)).trans rJ
  · obtain ⟨t,ct,et,bnd,a,b,ti,td⟩ := commitExec xs tape v false
    rw [listCost,evalReindex] at bnd
    change ct=(costList (counts false)).eval (values v)+16 at bnd
    change t.ints 5=v.ints 1034+v.ints 1036 at a
    change t.ints 6=v.ints 1037 at b
    have ec : (costList (counts false)).eval (values v)=(costList (counts false)).eval (highs k d S R p z 0) := by
      simp [costList,counts,Expr.cost,Expr.eval,values,ports,highs,tab.low]
    rw [ec] at bnd
    rw [tab.affine,tab.low] at a
    rw [tab.sketch] at b
    have stage : A=ProjectedCoarse.lowStage k p S := by dsimp only [A,ProjectedCoarse.stage]; rw [dif_neg hh]
    have ab : (AffineSampling.sampleSize k d S R+LowInitializer.sampleCount k p S,d*p)=(L.raw,L.scalars) := by
      change _=((FullInitialization.prefixLayout k d S R A).raw,(FullInitialization.prefixLayout k d S R A).scalars)
      rw [countsL,stage]; rfl
    have yes : (Guard.zero 1028).holds v := by change v.ints 1028=0; rw [vf,if_neg hh]
    refine ⟨t,_,eu.seq (ev.seq (.yes yes et)),?_,a.trans (congrArg Prod.fst ab),b.trans (congrArg Prod.snd ab),
      (ti 1024 (by decide) (by decide) (by decide)).trans vp,(ti 1026 (by decide) (by decide) (by decide)).trans vz,
      (ti 1028 (by decide) (by decide) (by decide)).trans vf,fun i h => (ti i (by omega) (by omega) (by omega)).trans (vi0 i h),
      td.2.2.1.trans ss,td.2.2.2.1.trans bc,td.2.2.2.2.trans ot,move tab (fun i a b => ti i (by omega) (by omega) (by omega)),
      ⟨fun h => (hh h).elim,fun h => (hh h).elim,fun h => (hh h).elim,fun h => (hh h).elim⟩⟩
    dsimp only [cost]; rw [dif_neg hh]; dsimp only [p,z] at pre bnd ⊢; omega
end SeparatedGMM.MachineOuterSchedule
