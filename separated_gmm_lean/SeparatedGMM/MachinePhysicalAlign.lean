import SeparatedGMM.MachinePhysicalInput

/-! Fill the unused fixed simulator slots before calling a fresh physical
pilot/EM suffix. The two bounded loops never overwrite the loaded arrays. -/
noncomputable section
namespace SeparatedGMM.MachinePhysicalAlign
open Machine MachineCompiler MachineInput MachineOutput MachineNatural MachineSamples MachineSchedule MachinePublicTape

def dummySamples := countdown 801 (.prim (.sample 803) rfl)
def dummyBits := countdown 802 (.prim (.coin 804) rfl)

theorem skipSamples {d n} (xs : List Bool) (tape : Tape d n) (m : ℕ) (s : State)
    (ctr : s.ints 801=m) (cap : s.samples+m≤n) :
    ∃ t, Executes xs tape dummySamples s t ((32+4*d)*m+8) ∧
      (∀ j<s.ints 803,t.reals j=s.reals j) ∧ (∀ i,i≠801→t.ints i=s.ints i) ∧
      t.samples=s.samples+m ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev ∧ t.inputPos=s.inputPos := by
  induction m generalizing s with
  | zero => exact ⟨s,.untilDone (g:=.zero 801) ctr,fun _ _=>rfl,fun _ _=>rfl,rfl,rfl,rfl,rfl⟩
  | succ m ih =>
    let u := setI s 801 m
    have eu : Executes xs tape (.prim (.dec 801) rfl) s u 8 := by apply Executes.prim; simp [step,place,u,setI,ctr]
    have pos : u.samples<n := by change s.samples<n; omega
    let v := load tape u 803 pos
    have ev := loadExec xs tape u 803 pos
    have cs : v.samples=s.samples+1 := rfl
    have cf : v.ints 801=m := by simp [v,load,u,setI,write]
    have si : v.ints 803=s.ints 803 := by simp [v,load,u,setI,write]
    obtain ⟨t,ex,rr,ii,ts,tc,to_,ti⟩ := ih v cf (by omega)
    have nz : ¬(Guard.zero 801).holds s := by change s.ints 801≠0; omega
    refine ⟨t,?_,?_,?_,by omega,tc,to_,ti⟩
    · convert Executes.untilIter nz (eu.seq ev) ex using 1
      ring
    · intro j hj; rw [rr j (si ▸ hj)]; simp [v,load,u,setI,write,not_le.mpr hj]
    · intro i ne; rw [ii i ne]; simp [v,load,u,setI,write,ne]

theorem skipCoins {d n} (xs : List Bool) (tape : Tape d n) (m : ℕ) (s : State)
    (ctr : s.ints 802=m) (cap : s.coins+m≤n) :
    ∃ t, Executes xs tape dummyBits s t (32*m+8) ∧ t.reals=s.reals ∧
      (∀ i,i≠802→i≠804→t.ints i=s.ints i) ∧
      t.samples=s.samples ∧ t.coins=s.coins+m ∧ t.outputRev=s.outputRev ∧ t.inputPos=s.inputPos := by
  induction m generalizing s with
  | zero => exact ⟨s,.untilDone (g:=.zero 802) ctr,rfl,fun _ _ _=>rfl,rfl,rfl,rfl,rfl⟩
  | succ m ih =>
    let u := setI s 802 m
    have eu : Executes xs tape (.prim (.dec 802) rfl) s u 8 := by apply Executes.prim; simp [step,place,u,setI,ctr]
    have pos : u.coins<n := by change s.coins<n; omega
    let v : State := {u with pc:=1,coins:=u.coins+1,ints:=write u.ints 804 (if tape.bits ⟨u.coins,pos⟩ then 1 else 0)}
    have ev : Executes xs tape (.prim (.coin 804) rfl) u v 8 := by apply Executes.prim; simp [v,step,place,pos]
    have cs : v.coins=s.coins+1 := rfl
    have cf : v.ints 802=m := by simp [v,u,setI,write]
    obtain ⟨t,ex,rr,ii,ts,tc,to_,ti⟩ := ih v cf (by omega)
    have nz : ¬(Guard.zero 802).holds s := by change s.ints 802≠0; omega
    refine ⟨t,?_,rr,?_,ts,by omega,to_,ti⟩
    · convert Executes.untilIter nz (eu.seq ev) ex using 1; omega
    · intro i n2 n4; rw [ii i n2 n4]; simp [v,u,setI,write,n2,n4]

def table (A : ℕ) : List (Expr 7) :=
  let q : Expr 7 := .var 6
  let f : Expr 7 := .var 5
  let rt := reindex inputReg (MachineSchedule.rootCount A)
  let L := reindex inputReg MachineSchedule.rejectCount
  [.times q (rt.power 2), .plus f (.plus (.times (.nat 68000) (.var 1)) (.times q (.plus L L))),
   .plus (.plus (.nat 30) q) (.times f (.var 0))]

def code (A : ℕ) := Stmt.seq (compileList 801 (table A)) (.seq dummySamples dummyBits)

theorem run {d n : ℕ} (xs : List Bool) (tape : Tape d n) (A : ℕ) (s : State) (k R raw q : ℕ)
    (rd : s.ints 0=d) (rk : s.ints 1=k) (rr : s.ints 3=R) (rf : s.ints 5=raw) (rq : s.ints 6=q)
    (sc : s.samples=TapeLayout.nObs k q (GaussianTape.rejectCount k q)+raw)
    (bc : s.coins=TapeLayout.nBits q (GaussianTape.rootCount A k R q))
    (hn : raw+PhysicalLayout.simSize A k d R q ≤ n) :
    let O := TapeLayout.nObs k q (GaussianTape.rejectCount k q)
    let B := TapeLayout.nBits q (GaussianTape.rootCount A k R q)
    ∃ t, Executes xs tape (code A) s t ((costList (table A)).eval (fun i => s.ints i)+(((32+4*d)*B+8)+(32*(raw+O)+8))) ∧
      (∀ j<30+q+raw*d,t.reals j=s.reals j) ∧ (∀ j<7,t.ints j=s.ints j) ∧
      t.samples=raw+(O+B) ∧ t.coins=raw+(O+B) ∧ t.outputRev=s.outputRev ∧ t.inputPos=s.inputPos := by
  intro O B
  obtain ⟨u,eu,values,keep,data_⟩ := compileListExec xs tape (table A) 801 (by decide) (fun i => s.ints i) s (fun _=>rfl)
  have take (i : Fin 3) := values (show Fin (table A).length from i)
  have u0 : u.ints 801=B := by
    simpa [table,B,TapeLayout.nBits,Expr.eval,inputReg,rk,rr,rq] using take 0
  have u1 : u.ints 802=raw+O := by
    have h := take 1
    simp [table,Expr.eval,inputReg,rk,rq,rf] at h
    rw [h]; unfold O TapeLayout.nObs; ring
  have u2 : u.ints 803=30+q+raw*d := by simpa [table,Expr.eval,rq,rf,rd] using take 2
  have us : u.samples=O+raw := data_.2.2.1.trans sc
  have ub : u.coins=B := data_.2.2.2.1.trans bc
  change raw+(O+B)≤n at hn
  obtain ⟨v,ev,vr,vi,vs,vb,vo,vp⟩ := skipSamples xs tape B u u0 (by omega)
  obtain ⟨t,et,tr,ti,ts,tb,to_,tp⟩ := skipCoins xs tape (raw+O) v ((vi 802 (by decide)).trans u1) (by omega)
  refine ⟨t,eu.seq (ev.seq et),?_,?_,by omega,by omega,to_.trans (vo.trans data_.2.2.2.2),tp.trans (vp.trans data_.2.1)⟩
  · intro j hj; rw [tr,vr j (u2 ▸ hj),data_.1]
  · intro j hj; exact (ti j (by omega) (by omega)).trans ((vi j (by omega)).trans (keep j (by omega)))

end SeparatedGMM.MachinePhysicalAlign
