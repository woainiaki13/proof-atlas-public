import SeparatedGMM.MachineAnnulusFloodSweep

/-! Repeated synchronous component expansions with two rotating mask buffers. -/
namespace SeparatedGMM.MachineAnnulusFloodTurns
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineAnnulusScan
open MachineAnnulusWitness MachineAnnulusFloodRow MachineAnnulusFloodSweep

structure Raw {m} (s : State) (A : Addresses m) (D : Fin m → Fin m → ℝ) (r : ℝ) : Prop where
  count : s.ints 356=m
  matrix : s.ints 366=A.mat
  old : s.ints 367=A.old
  dest : s.ints 368=A.dest
  radius : s.ints 342=A.rad
  r : s.reals A.rad=r
  values : ∀ i j : Fin m, s.reals (A.mat+i.val*m+j)=D i j

def Holds {m} (s : State) (A : Addresses m) (U : Finset (Fin m)) :=
  ∀ i : Fin m, s.reals (A.old+i)=mask U i

def Protected {m} (A : Addresses m) (j : ℕ) := 8≤j ∧
  (j<A.old ∨ A.old+m≤j) ∧ (j<A.dest ∨ A.dest+m≤j)

theorem protectedSwap {m} (A : Addresses m) (j : ℕ) : Protected A.swap j ↔ Protected A j := by
  simp [Protected,Addresses.swap,and_comm,and_assoc]

structure Frame {m} (s t : State) (A : Addresses m) : Prop extends MachineAnnulusScan.IO s t where
  stable : ∀ j, j<340 ∨ 375<j → t.ints j=s.ints j
  memory : ∀ j, Protected A j → t.reals j=s.reals j

def prep : List Assignment := [.copy 340 366,.copy 370 367,.copy 371 368,.copy 372 356,
  .const 344 0,.const 345 1,.const 346 2,.const 350 4]
def rotate : List Assignment := [.copy 373 367,.copy 367 368,.copy 368 373]
def turn := Stmt.seq (assignments prep) (.seq (.prim (.literal 350 0) rfl) (.seq sweep (assignments rotate)))
def turnBudget (m : ℕ) := (80*m+104)*m+104

theorem turnExec {d n m} (xs : List Bool) (tape : Tape d n) (s : State) (A : Addresses m)
    (D : Fin m → Fin m → ℝ) (r : ℝ) (U : Finset (Fin m)) (h : Raw s A D r) (u : Holds s A U) :
    ∃ t c, Executes xs tape turn s t c ∧ c≤turnBudget m ∧
      Raw t A.swap D r ∧ Holds t A.swap (grow D r U) ∧ Frame s t A ∧ t.ints 374=s.ints 374 := by
  let a := assigned s prep
  let b := setR a 350 0
  have bz : Executes xs tape (.prim (.literal 350 0) rfl) a b 8 := by
    apply Executes.prim; simp [b,setR,Machine.step,place]
  have bi (j : ℕ) (hj : j∉([340,370,371,372,344,345,346,350]:List ℕ)) : b.ints j=s.ints j := by
    simp at hj; obtain ⟨p,q,rr,v,x,y,z,ww⟩ := hj
    simp [b,a,prep,assigned,Assignment.act,setI,setR,write,p,q,rr,v,x,y,z,ww]
  have br (j : ℕ) (hj : 8≤j) : b.reals j=s.reals j := by
    change write s.reals 4 0 j=_; simp [write,show j≠4 by omega]
  have om := A.oldMatrix
  have dm := A.destMatrix
  have lo := A.matLow
  have rl := A.radLow
  have rr := A.destRad
  have bo : b.ints 367=A.old := (bi _ (by decide)).trans h.old
  have rad : b.ints 342=A.rad := (bi _ (by decide)).trans h.radius
  have dat : MachineAnnulusFloodRow.Data b r U := by
    refine ⟨(bi _ (by decide)).trans h.count,by omega,by omega,rfl,rfl,rfl,rfl,?_,?_,?_⟩
    · simp [realReg,rad,br _ A.radLow,h.r]
    · change write s.reals 4 0 4=0; simp [write]
    · intro j; rw [bo,br _ (by omega),u]
  obtain ⟨e,ce,run,cap,st⟩ := sweepExec xs tape b A D r U dat bo rad
    (fun i j=>by rw [br _ (by omega),h.values]) h.matrix h.old h.dest h.count
  let t := assigned e rotate
  have ei (j : ℕ) (hj : j∉([340,341,343,344,345,346,347,350,370,371,372]:List ℕ)) : e.ints j=s.ints j := by
    simp at hj
    rw [st.ints _ (by simp [changed]; tauto),bi _ (by simp; tauto)]
  have ti (j : ℕ) (hj : j∉([367,368,373]:List ℕ)) : t.ints j=e.ints j := by
    simp at hj; obtain ⟨p,q,rr⟩:=hj
    simp [t,rotate,assigned,Assignment.act,setI,write,p,q,rr]
  have er (j : ℕ) (big : 8≤j) (outside : j<A.dest ∨ A.dest+m≤j) : t.reals j=s.reals j :=
    (st.memory j (by omega) outside).trans (br j big)
  have raw : Raw t A.swap D r := by
    refine ⟨(ti 356 (by decide)).trans ((ei 356 (by decide)).trans h.count),
      (ti 366 (by decide)).trans ((ei 366 (by decide)).trans h.matrix),
      (ei 368 (by decide)).trans h.dest,(ei 367 (by decide)).trans h.old,
      (ti 342 (by decide)).trans ((ei 342 (by decide)).trans h.radius),
      (er A.rad rl (Or.inl rr)).trans h.r,?_⟩
    intro i j
    change t.reals (A.mat+i.val*m+j)=_
    have off := offset_lt i j
    exact (er (A.mat+i.val*m+j) (by omega) (Or.inl (by omega))).trans (h.values i j)
  have fk (j : ℕ) (safe : j<340 ∨ 375<j ∨ j=374) : t.ints j=s.ints j := by
    rw [ti _ (by simp; omega),ei _ (by simp; omega)]
  exact ⟨t,64+(8+(ce+24)),(assignmentsExec xs tape prep s).seq (bz.seq (run.seq (assignmentsExec xs tape rotate e))),
    by unfold turnBudget; omega,raw,fun j=>st.computed j j.isLt,
    ⟨⟨st.samples,st.coins,st.inputPos,st.output⟩,fun j hj=>fk j (by omega),fun j hj=>er j hj.1 hj.2.2⟩,
    fk 374 (by omega)⟩

def repeated := countdown 374 turn
def orientation {m} (A : Addresses m) : ℕ → Addresses m
  | 0 => A
  | i+1 => (orientation A i).swap

theorem protectAt {m} (A : Addresses m) (i j : ℕ) : Protected (orientation A i) j ↔ Protected A j := by
  induction i with
  | zero => rfl
  | succ i ih => exact (protectedSwap _ _).trans ih

noncomputable def layers {m} (D : Fin m → Fin m → ℝ) (r : ℝ) (U : Finset (Fin m)) : ℕ → Finset (Fin m)
  | 0 => U
  | i+1 => grow D r (layers D r U i)

theorem repeatedExec {d n m} (xs : List Bool) (tape : Tape d n) (s : State) (A : Addresses m)
    (D : Fin m → Fin m → ℝ) (r : ℝ) (U : Finset (Fin m)) (h : Raw s A D r) (u : Holds s A U)
    (count : s.ints 374=m) :
    ∃ t c, Executes xs tape repeated s t c ∧ c≤(turnBudget m+24)*m+8 ∧
      Raw t (orientation A m) D r ∧ Holds t (orientation A m) (layers D r U m) ∧ Frame s t A := by
  let I (i : ℕ) (z : State) := Raw z (orientation A i) D r ∧ Holds z (orientation A i) (layers D r U i) ∧ Frame s z A
  have init : I 0 s := ⟨h,u,⟨⟨rfl,rfl,rfl,rfl⟩,fun _ _=>rfl,fun _ _=>rfl⟩⟩
  have iterate (i : ℕ) (_ : i<m) (z : State) (p : I i z) (_ : z.ints 374=m-i) :
      ∃ t c, Executes xs tape turn (setI z 374 (m-(i+1))) t c ∧ c≤turnBudget m ∧ I (i+1) t ∧ t.ints 374=m-(i+1) := by
    let a := setI z 374 (m-(i+1))
    obtain ⟨raw,hold,fr⟩ := p
    have ar : Raw a (orientation A i) D r := ⟨raw.count,raw.matrix,raw.old,raw.dest,raw.radius,raw.r,raw.values⟩
    obtain ⟨t,c,ex,cap,rt,ht,ft,ctr⟩ := turnExec xs tape a (orientation A i) D r (layers D r U i) ar hold
    refine ⟨t,c,ex,cap,⟨rt,ht,⟨⟨ft.samples.trans fr.samples,ft.coins.trans fr.coins,ft.inputPos.trans fr.inputPos,
      ft.output.trans fr.output⟩,?_,?_⟩⟩,by simpa [a,setI,write] using ctr⟩
    · intro j hj; rw [ft.stable j hj]; change write z.ints 374 _ j=s.ints j
      simp [write,show j≠374 by omega,fr.stable j hj]
    · intro j hj; exact (ft.memory j ((protectAt A i j).mpr hj)).trans (fr.memory j hj)
  obtain ⟨t,c,run,cap,⟨raw,hold,frame⟩,_⟩ := boundedLoop xs tape turn 374 m (turnBudget m) I iterate 0
    (by omega) s init (by simpa using count)
  exact ⟨t,c,run,by simpa using cap,raw,hold,frame⟩

end SeparatedGMM.MachineAnnulusFloodTurns
