import SeparatedGMM.MachineAffineGlobalFit
import SeparatedGMM.MachineAffineLowRAMInput
import SeparatedGMM.MachineAffineProjectBatch
import SeparatedGMM.MachinePublicNat

/-! Project the complete coarse-stage observation block from the common cache.
The two stage arrays retain exactly the ordering of the decoded prefix. -/
namespace SeparatedGMM.MachineAffineHighProject
open Machine MachineCompiler MachineInput MachineGaussianBatch MachineSchedule MachinePublicTape
open MachineAffineGlobalFit MachineAffineTranspose
open MachineAffinePower (inVec)
open MachinePhysicalInput ProjectedCoarse

def rankPorts : List Assignment := [.copy 7 1024]
def addresses : List (Expr 195) := [.plus (.var 185) (.times (.var 194) (.var 0)),
  .plus (.nat 30) (.times (.var 0) (.var 7))]
def rowPorts : List Assignment := [.copy 277 193,.copy 278 7,.copy 279 188,.copy 280 210,
  .copy 281 0,.copy 282 212,.copy 283 197]
def haarPorts : List Assignment := [.copy 1240 7,.copy 1241 211,.copy 1244 197,.copy 1245 212]
def code := Stmt.seq (assignments rankPorts) (.seq (compileList 210 addresses)
  (.seq (MachinePublicNat.sub 212 5 194 213) (.seq (assignments rowPorts)
  (.seq MachineAffineProjectBatch.code (assignments haarPorts)))))
def cost (d p N M : ℕ) :=
  let x : Fin 195 → ℕ := fun i=>if i.val=0 then d else if i.val=7 then p else if i.val=194 then N else 0
  8+((costList addresses).eval x+((32*N+24)+(56+(MachineAffineProjectBatch.cost d p M+32))))

theorem counts (k d sc R : ℕ) (A : Stage k (min d k)) :
    let B := FullInitialization.prefixLayout k d sc R A
    B.raw=AffineSampling.sampleSize k d sc R+A.raw ∧ B.scalars=d*min d k+A.scalars := by
  dsimp [FullInitialization.prefixLayout,FullInitialization.batch,IdealPlane.layout,PhysicalLayout.pair,
    PhysicalLayout.array,PhysicalLayout.draws,PhysicalLayout.normals]
  simp

theorem stageNormal {d k sc R} (A : Stage k (min d k)) (s : State) (i : Fin A.scalars) :
    (readBank (FullInitialization.prefixLayout k d sc R A) s).2.2 i=s.reals (30+d*min d k+i.val) := by
  rw [MachinePhysicalOffsets.bankAt]
  unfold FullInitialization.prefixLayout
  rw [MachinePhysicalOffsets.pairAt]
  simp [MachinePhysicalOffsets.atOffset,FullInitialization.batch,PhysicalLayout.pair,PhysicalLayout.draws,
    IdealPlane.layout,PhysicalLayout.array,PhysicalLayout.normals,TapeLayout.split,Nat.add_assoc]

structure Result {k d sc R} (A : Stage k (min d k)) (w : FullInitialization.Prefix k d sc R A)
    (raw origin basis : ℕ) (s : State) : Prop where
  dimPort : s.ints 1240=min d k
  seedPort : s.ints 1241=30+d*min d k
  rawPort : s.ints 1244=raw
  countPort : s.ints 1245=A.raw
  originPort : s.ints 188=origin
  basisPort : s.ints 193=basis
  originAt : inVec s origin (FullInitialization.fitted k d sc R A w).1
  basisAt : ∀ i : Fin (min d k),inVec s (basis+i.val*d) ((FullInitialization.fitted k d sc R A w).2 i)
  projected : ∀ i : Fin A.raw,inVec s (raw+i.val*min d k)
    (AffineFit.project (FullInitialization.fitted k d sc R A w).2 (FullInitialization.fitted k d sc R A w).1 (w.2.1 i))
  normals : ∀ i : Fin A.scalars,s.reals (30+d*min d k+i.val)=w.2.2 i

theorem afterFit {d n} (xs : List Bool) (tape : Tape d n) (s u : State) (k sc R aux : ℕ)
    (A : Stage k (min d k)) (w : FullInitialization.Prefix k d sc R A)
    (regs : let B := FullInitialization.prefixLayout k d sc R A
            ∀ j : Fin 7,u.ints j=args d k sc R aux B.raw B.scalars j)
    (bank : readBank (FullInitialization.prefixLayout k d sc R A) u=w) :
    let B := FullInitialization.prefixLayout k d sc R A
    let N := AffineSampling.sampleSize k d sc R
    let L := allocate d k B.raw B.scalars N (prefixRoom k d sc R A).1 (prefixRoom k d sc R A).2
    let P := FullInitialization.fitted k d sc R A w
    ∀ {steps},MachineAffineGlobalFit.Result (steps:=steps) L s u P →
    ∃ t, Executes xs tape code u t (cost d (min d k) N A.raw) ∧ Result A w L.tail L.origin L.basis t ∧
      (∀ j,9≤j → j<L.tail → t.reals j=u.reals j) ∧
      (∀ j,j<7 ∨ (1024≤j ∧ j<1240) ∨ 1300≤j → t.ints j=u.ints j) ∧ Streams u t := by
  intro B N L P steps fit
  let p := min d k
  have nr : B.raw=N+A.raw := (counts k d sc R A).1
  have ng : B.scalars=d*p+A.scalars := (counts k d sc R A).2
  have hheap : 30+B.scalars+B.raw*d≤L.tail := by
    dsimp [L,allocate,tailBase,basisBase,poweredBase,tempBase,seedWork,matrixBase,meanBase,heapBase,rawBase]; omega
  have hor : 30+B.scalars+B.raw*d≤L.origin := Nat.le_add_right _ _
  have ob : L.origin+d≤L.basis := by
    dsimp [L,allocate,basisBase,poweredBase,tempBase,seedWork,matrixBase]; omega
  have bt := L.basisEnd
  have start : L.raw=30+B.scalars := rfl
  have re : B.raw*d=N*d+A.raw*d := by rw [nr,Nat.add_mul]
  let D : MachineAffineProjectBatch.Layout d p A.raw := ⟨L.raw+N*d,L.origin,L.basis,L.tail,
    by rw [start];omega,by omega,by omega,by omega,Or.inl (by rw [start];omega),
    Or.inl (by omega),Or.inl bt⟩
  let a := assigned u rankPorts
  have ar : a.ints 7=p := fit.ports.width
  have a0 : a.ints 0=d := regs 0
  have a5 : a.ints 5=B.raw := regs 5
  have an : a.ints 194=N := fit.ports.count
  obtain ⟨b,hb,vals,bi,dat⟩ := compileListExec xs tape addresses 210 (by decide) (fun i=>a.ints i) a (fun _=>rfl)
  have ptr : b.ints 210=L.raw+N*d := by
    have h := vals (show Fin addresses.length from (0 : Fin 2))
    change b.ints 210=a.ints 185+a.ints 194*a.ints 0 at h
    rwa [show a.ints 185=L.raw from fit.ports.raw,an,a0] at h
  have seed : b.ints 211=30+d*p := by
    have h := vals (show Fin addresses.length from (1 : Fin 2))
    change b.ints 211=30+a.ints 0*a.ints 7 at h
    rwa [a0,ar] at h
  have fee : (costList addresses).eval (fun i=>a.ints i)=(costList addresses).eval
      (fun i=>if i.val=0 then d else if i.val=7 then p else if i.val=194 then N else 0) := by
    simp [addresses,costList,Expr.cost,Expr.eval,a0,an,ar]
  rw [fee] at hb
  obtain ⟨c,hc,cc,ci,cd⟩ := MachinePublicNat.subExec xs tape 212 5 194 213 (by decide) (by decide) b
  rw [bi _ (by decide),an] at hc
  rw [bi _ (by decide),a5,bi _ (by decide),an,nr,Nat.add_sub_cancel_left] at cc
  let v := assigned c rowPorts
  have vr : MachineAffineProjectBatch.Registers D v := ⟨
    (ci _ (by decide) (by decide)).trans ((bi _ (by decide)).trans fit.ports.basis),
    (ci _ (by decide) (by decide)).trans ((bi _ (by decide)).trans ar),
    (ci _ (by decide) (by decide)).trans ((bi _ (by decide)).trans fit.ports.origin),
    (ci _ (by decide) (by decide)).trans ptr,(ci _ (by decide) (by decide)).trans ((bi _ (by decide)).trans a0),
    cc,(ci _ (by decide) (by decide)).trans ((bi _ (by decide)).trans fit.ports.tail)⟩
  have vm (j : ℕ) : v.reals j=u.reals j := congrFun (cd.1.trans dat.1) j
  have obs (i : Fin A.raw) (j : Fin d) : v.reals (D.raw+i.val*d+j.val)=w.2.1 i j := by
    rw [vm]
    have row := MachineAffineLowRAMInput.stageRow (sc:=sc) (R:=R) A u i j
    change (readBank B u).2.1 i j=u.reals (30+B.scalars+(N+i.val)*d+j.val) at row
    rw [bank] at row
    change u.reals (L.raw+N*d+i.val*d+j.val)=_
    rw [start,row,Nat.add_mul]; congr 1; omega
  obtain ⟨z,hz,rows,fr⟩ := MachineAffineProjectBatch.batchExec xs tape v w.2.1 P.2 P.1 D obs
    (fun i j=>(vm _).trans (fit.basis i j)) (fun j=>(vm _).trans (fit.origin j)) vr
  let t := assigned z haarPorts
  have dt (j : ℕ) (lo : 9≤j) (le : j<L.tail) : t.reals j=u.reals j := (fr.mem j lo (Or.inl le)).trans (vm j)
  have middle := (assignmentsExec xs tape rankPorts u).seq (hb.seq (hc.seq ((assignmentsExec xs tape rowPorts c).seq hz)))
  have zi (j : ℕ) (lo : j<210) (ne : j≠7) : z.ints j=u.ints j := by
    rw [fr.regs j (by omega)]
    have outside (i : ℕ) (hi : 277 ≤ i) : j≠i := by omega
    simp [v,rowPorts,assigned,Assignment.act,setI,write,outside,ci j (by omega) (by omega),bi j lo,
      a,rankPorts,ne]
  have z7 : z.ints 7=p := (fr.regs _ (by decide)).trans ((ci _ (by decide) (by decide)).trans ((bi _ (by decide)).trans ar))
  have z211 : z.ints 211=30+d*p := (fr.regs _ (by decide)).trans ((ci _ (by decide) (by decide)).trans seed)
  have z212 : z.ints 212=A.raw := (fr.regs _ (by decide)).trans cc
  have fin_ := middle.seq (assignmentsExec xs tape haarPorts z)
  refine ⟨t,?_,⟨z7,z211,(zi _ (by decide) (by decide)).trans fit.ports.tail,z212,
    (zi _ (by decide) (by decide)).trans fit.ports.origin,(zi _ (by decide) (by decide)).trans fit.ports.basis,
    ?_,?_,rows,?_⟩,dt,?_,?_,?_,?_,?_⟩
  · exact (assignmentsExec xs tape rankPorts u).seq (hb.seq (hc.seq ((assignmentsExec xs tape rowPorts c).seq (hz.seq (assignmentsExec xs tape haarPorts z)))))
  · intro j; exact (dt _ (by omega) (by have := j.isLt;omega)).trans (fit.origin j)
  · intro i j
    have ij := MachineTapeLayout.indexBound i j
    exact (dt _ (by omega) (by omega)).trans (fit.basis i j)
  · intro i; have row := stageNormal (sc:=sc) (R:=R) A u i; rw [bank] at row
    have hi : 30+d*p+i.val<30+B.scalars := by rw [ng];have := i.isLt;omega
    exact (dt (30+d*p+i.val) (by omega) (hi.trans_le ((Nat.le_add_right ..).trans hheap))).trans row.symm
  · intro j hj
    rcases hj with lo | mid | hi
    · simpa [t,haarPorts,assigned,Assignment.act,setI,write,show j≠1240 by omega,show j≠1241 by omega,
        show j≠1244 by omega,show j≠1245 by omega] using zi j (by omega) (by omega)
    · have h := MachineUpperFrame.keep middle (bound:=1024) (by decide) mid.1
      simpa [t,haarPorts,assigned,Assignment.act,setI,write,show j≠1240 by omega,show j≠1241 by omega,
        show j≠1244 by omega,show j≠1245 by omega] using h
    · exact MachineUpperFrame.keep fin_ (bound:=1300) (by decide) hi
  · exact fr.io.samples.trans (cd.2.2.1.trans dat.2.2.1)
  · exact fr.io.coins.trans (cd.2.2.2.1.trans dat.2.2.2.1)
  · exact fr.io.output.trans (cd.2.2.2.2.trans dat.2.2.2.2)
  · exact fr.io.inputPos.trans (cd.2.1.trans dat.2.1)
end SeparatedGMM.MachineAffineHighProject
