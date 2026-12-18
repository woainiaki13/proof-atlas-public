import SeparatedGMM.MachineGroupMergeKey
import SeparatedGMM.MachineBasinCore

/-! The fixed least-index loop materializes one bit for every saved row. -/
noncomputable section
namespace SeparatedGMM.MachineGroupMerge
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch
open MachineAnnulusFloodSweep MachineGroupMergeKey MachineAnnulusAdjacency
open PhaseRecovery

structure FlagPorts {m} (s : State) (A : Addresses m) (adj flags count : ℕ) : Prop where
  n : s.ints 1100=m
  adjacency : s.ints 1103=adj
  flags : s.ints 1122=flags
  matrix : s.ints 1123=A.mat
  old : s.ints 1124=A.old
  dest : s.ints 1125=A.dest
  rad : s.ints 1126=A.rad
  count : s.ints 1127=count

theorem FlagPorts.transfer {m s t} {A : Addresses m} {adj flags count} (h : FlagPorts s A adj flags count)
    (f : ∀ j : ℕ,1100 ≤ j → j ≤ 1127 → t.ints j=s.ints j) : FlagPorts t A adj flags count :=
  ⟨(f _ (by decide) (by decide)).trans h.n,(f _ (by decide) (by decide)).trans h.adjacency,
    (f _ (by decide) (by decide)).trans h.flags,(f _ (by decide) (by decide)).trans h.matrix,
    (f _ (by decide) (by decide)).trans h.old,(f _ (by decide) (by decide)).trans h.dest,
    (f _ (by decide) (by decide)).trans h.rad,(f _ (by decide) (by decide)).trans h.count⟩

structure FlagLayout {m} (A : Addresses m) (adj flags count : ℕ) : Prop where
  lower : 32≤flags
  raw : flags+m≤adj
  matrix : adj+m*m≤A.mat
  radius : A.mat+m*m≤A.rad
  oldEnd : A.old+m≤count
  destEnd : A.dest+m≤count

def keyPorts : List Assignment := [.copy 356 1100,.copy 366 1123,.copy 367 1124,.copy 368 1125,
  .copy 342 1126,.copy 379 1103,.copy 369 1129,.copy 18 1100,.copy 20 1128,.const 26 30,
  .copy 27 1127,.const 29 31]
def writeFlag := Stmt.branch (.zero 28) (.prim (.literal 1130 0) rfl) (.prim (.literal 1130 1) rfl)
def advanceFlag : List Assignment := [.inc 1128,.inc 1129,.inc 1130]
def flagRow := Stmt.seq (assignments keyPorts) (.seq runKey (.seq writeFlag (assignments advanceFlag)))
def flagInit : List Assignment := [.const 1128 0,.copy 1129 1124,.copy 1130 1122,.copy 1131 1100,.const 26 30,.const 29 31]
def flagsProgram := Stmt.seq (assignments flagInit) (.seq (.prim (.literal 26 1) rfl)
  (.seq (.prim (.literal 29 0) rfl) (countdown 1131 flagRow)))
def flagsBound (m : ℕ) := 64+(price m m+184)*m+8

def flagReg (j : ℕ) : Prop := j<18 ∨ (381<j ∧ (j<1128 ∨ 1131<j))

private structure RowState {m} (s t : State) (A : Addresses m) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (adj flags count i : ℕ) : Prop where
  ports : FlagPorts t A adj flags count
  x : t.ints 1128=i
  seed : t.ints 1129=A.old+i
  ptr : t.ints 1130=flags+i
  one : t.reals 30=1
  zero : t.reals 31=0
  edges : ∀ a b : Fin m,t.reals (adj+a.val*m+b.val)=edge G a b
  saved : ∀ x : Fin m,x.val < i → t.reals (flags+x.val)=MachineGroupKey.bit (keys G 1) x
  ints : ∀ j,flagReg j → t.ints j=s.ints j
  cells : ∀ j : ℕ,32≤j → j<flags → t.reals j=s.reals j
  io : MachineAnnulusScan.IO s t

private def intact (j : ℕ) : Bool := decide (j<18 ∨ 381<j)
set_option maxRecDepth 10000 in
private theorem cfgSafe : MachineBasinRegisters.safe intact (assignments keyPorts) := by decide

theorem flagsExec {D n m} (xs : List Bool) (tape : Tape D n) (s : State) (A : Addresses m)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (adj flags count : ℕ) (ports : FlagPorts s A adj flags count)
    (L : FlagLayout A adj flags count) (given : ∀ a b : Fin m,s.reals (adj+a.val*m+b.val)=edge G a b) :
    ∃ t c,Executes xs tape flagsProgram s t c ∧ c≤flagsBound m ∧
      (∀ x : Fin m,t.reals (flags+x.val)=MachineGroupKey.bit (keys G 1) x) ∧
      (∀ j,flagReg j → t.ints j=s.ints j) ∧ (∀ j : ℕ,32≤j → j<flags → t.reals j=s.reals j) ∧ MachineAnnulusScan.IO s t := by
  obtain ⟨lo,adjLo,matLo,radLo,oldEnd,destEnd⟩ := L
  let a := assigned s flagInit
  let b := setR a 26 1
  let f := setR b 29 0
  have fi (j : ℕ) (hj : flagReg j) : f.ints j=s.ints j := by
    unfold flagReg at hj
    simp [f,b,a,flagInit,assigned,Assignment.act,setI,setR,write,show j≠1128 by omega,show j≠1129 by omega,
      show j≠1130 by omega,show j≠1131 by omega,show j≠26 by omega,show j≠29 by omega]
  have nr (j : ℕ) (h : 32≤j) : f.reals j=s.reals j := by
    have f26 : a.ints 26=30 := rfl
    have f29 : a.ints 29=31 := rfl
    simp [f,b,setR,write,f26,f29,show j≠30 by omega,show j≠31 by omega];rfl
  have initial : RowState s f A G adj flags count 0 := by
    refine ⟨ports.transfer (fun j a b=>fi j (Or.inr ⟨by omega,Or.inl (by omega)⟩)),rfl,?_,?_,?_,?_,
      fun a b=>(nr _ (by omega)).trans (given a b),by simp,fi,fun j lt _=>nr j lt,⟨rfl,rfl,rfl,rfl⟩⟩
    · simpa only [Nat.add_zero] using ports.old
    · simpa only [Nat.add_zero] using ports.flags
    · simp [f,b,setR,write,show a.ints 26=30 from rfl,show a.ints 29=31 from rfl]
    · simp [f,setR,write,show b.ints 29=31 from rfl]
  have fctr : f.ints 1131=m := ports.n
  have priceLe (x : Fin m) : price m x.val≤price m m := by
    unfold price MachineGroupKey.charge MachinePairStats.cost;gcongr;exact x.isLt.le
  have advance (i : ℕ) (im : i<m) (v : State) (inv : RowState s v A G adj flags count i) (_ : v.ints 1131=m-i) :
      ∃ t c, Executes xs tape flagRow (setI v 1131 (m-(i+1))) t c ∧ c≤price m m+160 ∧
        RowState s t A G adj flags count (i+1) ∧ t.ints 1131=m-(i+1) := by
    let x : Fin m := ⟨i,im⟩
    let u := setI v 1131 (m-(i+1))
    let z := assigned u keyPorts
    have ux (j : ℕ) (ne : j≠1131) : u.ints j=v.ints j := by simp [u,setI,write,ne]
    have zz := assignmentsExec xs tape keyPorts u
    have zi (j : ℕ) (hj : j<18 ∨ 381<j) : z.ints j=u.ints j :=
      MachineBasinRegisters.intsKeep zz cfgSafe (by simpa only [intact,decide_eq_true_eq] using hj)
    have h18 : z.ints 18=m := (ux _ (by decide)).trans inv.ports.n
    have h20 : z.ints 20=x.val := (ux _ (by decide)).trans inv.x
    have h26 : z.ints 26=30 := rfl
    have h29 : z.ints 29=31 := rfl
    have h27 : z.ints 27=count := (ux _ (by decide)).trans inv.ports.count
    have h379 : z.ints 379=adj := (ux _ (by decide)).trans inv.ports.adjacency
    have bo:=A.oldMatrix; have bd:=A.destMatrix
    have ins : StateIn z A G x 1 := by
      refine ⟨h18,?_,?_,?_,?_,by omega,by omega,radLo,?_,?_,h18,h20,?_,?_,by omega,by omega,by omega,by omega,by omega,by simpa only [Nat.cast_one] using inv.one,inv.zero⟩
      · exact (ux _ (by decide)).trans inv.ports.matrix
      · exact (ux _ (by decide)).trans inv.ports.old
      · exact (ux _ (by decide)).trans inv.ports.dest
      · exact (ux _ (by decide)).trans inv.ports.rad
      · exact (ux _ (by decide)).trans inv.seed
      · intro a b;rw [h379];exact inv.edges a b
      · exact below A _ adj (by omega) (by omega) matLo radLo
      · exact below A _ adj (by omega) (by omega) matLo radLo
    obtain ⟨y,cy,ey,bc,K⟩ := MachineGroupMergeKey.execute xs tape z A G x 1 ins
    have yi (j : ℕ) (hj : j<18 ∨ 381<j) : y.ints j=u.ints j := (K.ints _ hj).trans (zi _ hj)
    have y1130 : y.ints 1130=flags+i := (yi _ (by decide)).trans ((ux _ (by decide)).trans inv.ptr)
    have yr (j : ℕ) (hj : 30≤j) (ha : j<adj) : y.reals j=v.reals j :=
      K.cells j (below A _ _ hj ha matLo radLo) (by omega)
    let val := MachineGroupKey.bit (keys G 1) x
    let w := setR y 1130 val
    have ew : ∃ cw, Executes xs tape writeFlag y w cw ∧ cw≤24 := by
      by_cases mem : x∈keys G 1
      · have no : ¬(Guard.zero 28).holds y := by change y.ints 28≠0;rw [K.flag,if_pos mem];decide
        have wr : Executes xs tape (.prim (.literal 1130 1) rfl) y w 8 := by
          apply Executes.prim; simp [step,place,w,val,MachineGroupKey.bit,mem,setR]
        exact ⟨_,Executes.no no wr,by decide⟩
      · have yes : (Guard.zero 28).holds y := by change y.ints 28=0;rw [K.flag,if_neg mem]
        have wr : Executes xs tape (.prim (.literal 1130 0) rfl) y w 8 := by
          apply Executes.prim; simp [step,place,w,val,MachineGroupKey.bit,mem,setR]
        exact ⟨_,Executes.yes yes wr,by decide⟩
    obtain ⟨cw,ew,bw⟩ := ew
    let t := assigned w advanceFlag
    have ti (j : ℕ) (hj : flagReg j ∨ j=1131) : t.ints j=u.ints j := by
      unfold flagReg at hj
      simp [t,advanceFlag,assigned,Assignment.act,setI,w,setR,write,show j≠1128 by omega,show j≠1129 by omega,
        show j≠1130 by omega,yi j (by omega)]
    have prev (j : ℕ) (hj : flagReg j) : t.ints j=v.ints j :=
      (ti j (Or.inl hj)).trans (ux _ (by unfold flagReg at hj;omega))
    have tr (j : ℕ) (ne : j≠flags+i) : t.reals j=y.reals j := by
      change w.reals j=_; simp [w,setR,write,y1130,ne]
    have keep (j : ℕ) (hj : 30≤j) (ha : j<flags) : t.reals j=v.reals j :=
      (tr _ (by omega)).trans (yr _ hj (by omega))
    have idx : t.ints 1128=v.ints 1128+1 ∧ t.ints 1129=v.ints 1129+1 ∧ t.ints 1130=v.ints 1130+1 := by
      simp [t,advanceFlag,assigned,Assignment.act,setI,w,setR,write,yi 1128 (by decide),yi 1129 (by decide),
        yi 1130 (by decide),ux 1128 (by decide),ux 1129 (by decide),ux 1130 (by decide)]
    refine ⟨t,_,zz.seq (ey.seq (ew.seq (assignmentsExec xs tape advanceFlag w))),?_,
      ⟨inv.ports.transfer (fun j a b=>prev j (Or.inr ⟨by omega,Or.inl (by omega)⟩)),by rw [idx.1,inv.x],
      by rw [idx.2.1,inv.seed];omega,by rw [idx.2.2,inv.ptr];omega,(keep _ (by decide) (by omega)).trans inv.one,
      (keep _ (by decide) (by omega)).trans inv.zero,?_,?_,fun j h=>(prev j h).trans (inv.ints j h),
      fun j h l=>(keep _ (by omega) l).trans (inv.cells j h l),inv.io.trans ⟨K.io.samples,K.io.coins,K.io.inputPos,K.io.output⟩⟩,?_⟩
    · change 8*12+(cy+(cw+8*3))≤_;have le:=priceLe x;omega
    · intro a b;rw [tr _ (by omega),←h379];exact K.graph a b
    · intro y lt
      by_cases eq : y.val=i
      · have same : y=x := Fin.ext eq
        subst y;change w.reals (flags+i)=_
        simp [w,setR,write,y1130,val]
      · exact (tr _ (by omega)).trans ((yr _ (by omega) (by have lt:=y.isLt;omega)).trans (inv.saved _ (by omega)))
    · rw [ti _ (Or.inr rfl)];simp [u,setI,write]
  obtain ⟨t,ct,et,bt,final,_⟩ := MachineBasin.finiteLoop xs tape flagRow 1131 m (price m m+160)
    (fun i v=>RowState s v A G adj flags count i) advance 0 (Nat.zero_le _) f initial (by simpa using fctr)
  have eh : Executes xs tape (.prim (.literal 26 1) rfl) a b 8 := by apply Executes.prim; simp [b,step,place,setR]
  have ez : Executes xs tape (.prim (.literal 29 0) rfl) b f 8 := by apply Executes.prim; simp [f,step,place,setR]
  refine ⟨t,_,(assignmentsExec xs tape flagInit s).seq (eh.seq (ez.seq et)),?_,fun x=>final.saved x x.isLt,final.ints,final.cells,final.io⟩
  change 8*6+(8+(8+ct))≤_;simp only [Nat.sub_zero] at bt;unfold flagsBound
  rw [show price m m+160+24=price m m+184 by omega] at bt
  omega

end SeparatedGMM.MachineGroupMerge
