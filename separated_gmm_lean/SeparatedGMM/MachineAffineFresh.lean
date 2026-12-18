import SeparatedGMM.MachineAffineReference
import SeparatedGMM.LowBranch

/-! Reserve row-major storage following the fitted plane and collect a fresh batch.
Both its shape and every array address are computed from the five public integers. -/
namespace SeparatedGMM.MachineAffineFresh
open Machine MachineCompiler MachineInput MachineSchedule MachinePublicTape MachineGaussianBatch
open MachineAffineSchedule MachineAffineSpatial MachineAffineTranspose MachineAffineBatch MachineAffineThin

def lowCount (p : Expr 5) : Expr 5 :=
  let s : Expr 5 := .var 2
  let k : Expr 5 := .var 1
  let mesh := Expr.times (.times (.nat 3200) (s.power 2)) (.plus p (.nat 1))
  let den := Expr.times (.times (.nat 64) (s.power 2)) (.plus mesh (.nat 1))
  let threshold := Expr.plus (.plus (.plus (.nat 2) (.times (.nat 48) s))
    (.times (.times (.nat 10000) k) (den.power 6))) (.times (.times (.nat 1000000) k) (.plus p (.nat 1)))
  .times (.times (.nat 3) s) threshold

theorem lowCountEq (p : Expr 5) (x : Fin 5 → ℕ) :
    (lowCount p).eval x=LowInitializer.sampleCount (x 1) (p.eval x) (x 2) := by
  simp [lowCount,Expr.eval,LowInitializer.sampleCount,LowInitializer.threshold,LowEmpirical.massDen,LowGaussianAnnulus.meshCount]

def rawBase (d k N : ℕ) := basis d k N+k*d
def projectedBase (d k N m : ℕ) := rawBase d k N+m*d
def distanceBase (d k N m p : ℕ) := projectedBase d k N m+m*p

def table (q m : Expr 5) : List (Expr 5) :=
  let d : Expr 5 := .var 0
  let k : Expr 5 := .var 1
  let o := MachineAffineSchedule.table[3]
  let b := MachineAffineSpatial.table[4]
  let raw := Expr.plus b (.times k d)
  let projected := Expr.plus raw (.times m d)
  let distances := Expr.plus projected (.times m q)
  [o,b,raw,projected,distances,m,q]

structure Stored (s : State) (d k N m p : ℕ) : Prop where
  origin : s.ints 200=means d k N
  basis_ : s.ints 201=basis d k N
  raw : s.ints 202=rawBase d k N
  projected : s.ints 203=projectedBase d k N m
  distances : s.ints 204=distanceBase d k N m p
  count : s.ints 205=m
  rank : s.ints 206=p

private def readerSetup : List Assignment := [.copy 280 205,.copy 281 202]
def code (q m : Expr 5) := Stmt.seq (compileList 200 (table q m)) (.seq (assignments readerSetup) readRows)
def cost (q m : Expr 5) := Expr.plus (costList (table q m)) (.plus (.nat 16)
  (.plus (.times (.plus (.nat 48) (.times (.nat 36) (.var 0))) m) (.nat 8)))

theorem run {d n} (xs : List Bool) (tape : Tape d n) (s : State) (q m : Expr 5) (x : Fin 5 → ℕ)
    (rd : x 0=d) (regs : ∀ j : Fin 5,s.ints j=x j) (cap : s.samples+m.eval x≤n) :
    let N := batchCount.eval x
    let k := x 1
    let M := m.eval x
    let p := q.eval x
    ∃ t, Executes xs tape (code q m) s t ((cost q m).eval x) ∧ Stored t d k N M p ∧
      rowMajor t (rawBase d k N) (rows tape s.samples M cap) ∧
      (∀ j,j<rawBase d k N ∨ projectedBase d k N M≤j → t.reals j=s.reals j) ∧
      (∀ j : Fin 5,t.ints j=x j) ∧ t.samples=s.samples+M ∧ t.coins=s.coins ∧
      t.outputRev=s.outputRev ∧ t.inputPos=s.inputPos := by
  intro N k M p
  obtain ⟨a,ha,v,ai,ad⟩ := compileListExec xs tape (table q m) 200 (by decide) x s regs
  have val (i : Fin 7) := v (show Fin (table q m).length from i)
  have stored : Stored a d k N M p := by
    rw [←rd]; exact ⟨val 0,val 1,val 2,val 3,val 4,val 5,val 6⟩
  let b := assigned a readerSetup
  have bi (j : ℕ) (hj : j<280) : b.ints j=a.ints j := by
    simp [b,readerSetup,assigned,Assignment.act,setI,write,show j≠280 by omega,show j≠281 by omega]
  have bcnt : b.ints 280=M := by simpa [b,readerSetup,assigned,Assignment.act,setI,write] using stored.count
  have braw : b.ints 281=rawBase d k N := by simpa [b,readerSetup,assigned,Assignment.act,setI,write] using stored.raw
  have b0 := (bi 0 (by decide)).trans ((ai _ (by decide)).trans ((regs 0).trans rd))
  have bs : b.samples=s.samples := ad.2.2.1
  obtain ⟨t,ht,vals,frame,_,_,ti,ts,tc,to_,tp⟩ := readRowsExec xs tape M b b0 bcnt (by rw [bs]; exact cap)
  rw [braw] at vals frame
  have reg (j : ℕ) (hj : j<280) := (ti j (by omega) (by omega) (by omega)).trans (bi j hj)
  refine ⟨t,?_,⟨(reg _ (by decide)).trans stored.origin,(reg _ (by decide)).trans stored.basis_,
    (reg _ (by decide)).trans stored.raw,(reg _ (by decide)).trans stored.projected,
    (reg _ (by decide)).trans stored.distances,(reg _ (by decide)).trans stored.count,(reg _ (by decide)).trans stored.rank⟩,
    ?_,fun j hj=>(frame j hj).trans (congrFun ad.1 j),fun j=>(reg j (by omega)).trans ((ai j (by omega)).trans (regs j)),
    by rw [ts,bs],tc.trans ad.2.2.2.1,to_.trans ad.2.2.2.2,tp.trans ad.2.1⟩
  · convert ha.seq ((assignmentsExec xs tape readerSetup a).seq ht) using 1
    simp only [cost,Expr.eval,rd]; rfl
  · intro i j
    refine (vals i j).trans ?_
    apply congrArg (fun z => tape.observations z j)
    apply Fin.ext
    simp only [bs]
end SeparatedGMM.MachineAffineFresh
