import SeparatedGMM.MachineAffineGlobalFitMoments
import SeparatedGMM.MachineAffinePowerFit
import SeparatedGMM.MachineAffineGramDispatch
import SeparatedGMM.MachineUpperFrame
import SeparatedGMM.IdealPlane

/-! Fit workspace above both global cache arrays. The numerical blocks also
accept caller-selected gaps between the workspace buffers. -/
namespace SeparatedGMM.MachineAffineGlobalFit
open Machine MachineCompiler MachineInput MachineSchedule MachinePublicTape MachineGaussianBatch

structure Layout (d p N : ℕ) where
  raw : ℕ
  seed : ℕ
  heap : ℕ
  tran : ℕ
  origin : ℕ
  cov : ℕ
  src : ℕ
  temp : ℕ
  powered : ℕ
  basis : ℕ
  tail : ℕ
  rawLo : 30≤raw
  seedLo : 30≤seed
  rawEnd : raw+N*d≤heap
  seedEnd : seed+d*p≤heap
  heapEnd : heap≤tran
  tranEnd : tran+d*N≤origin
  originEnd : origin+d≤cov
  covEnd : cov+d*d≤src
  srcEnd : src+p*d≤temp
  tempEnd : temp+d≤powered
  poweredEnd : powered+p*d≤basis
  basisEnd : basis+p*d≤tail

structure Ports {d p N} (L : Layout d p N) (s : State) (m : ℕ) : Prop where
  raw : s.ints 185=L.raw
  seed : s.ints 186=L.seed
  tran : s.ints 187=L.tran
  origin : s.ints 188=L.origin
  cov : s.ints 189=L.cov
  src : s.ints 190=L.src
  temp : s.ints 191=L.temp
  powered : s.ints 192=L.powered
  basis : s.ints 193=L.basis
  count : s.ints 194=N
  steps : s.ints 196=m
  tail : s.ints 197=L.tail
  width : s.ints 1024=p

theorem Ports.transfer {d p N steps : ℕ} {L : Layout d p N} {s t : State} (h : Ports L s steps)
    (keep : ∀ j,(185≤j ∧ j≤197) ∨ j=1024 → t.ints j=s.ints j) : Ports L t steps := by
  cases h
  constructor <;> (rw [keep _ (by decide)]; assumption)

def rawBase (normals : ℕ) := 30+normals
def heapBase (d raw normals : ℕ) := rawBase normals+raw*d
def meanBase (d raw normals N : ℕ) := heapBase d raw normals+d*N
def matrixBase (d raw normals N : ℕ) := meanBase d raw normals N+d
def seedWork (d raw normals N : ℕ) := matrixBase d raw normals N+d*d
def tempBase (d k raw normals N : ℕ) := seedWork d raw normals N+k*d
def poweredBase (d k raw normals N : ℕ) := tempBase d k raw normals N+d
def basisBase (d k raw normals N : ℕ) := poweredBase d k raw normals N+k*d
def tailBase (d k raw normals N : ℕ) := basisBase d k raw normals N+k*d

def allocate (d k raw normals N : ℕ) (rawFit : N≤raw) (seedFit : d*min d k≤normals) : Layout d (min d k) N :=
  let p := min d k
  have block : p*d≤k*d := Nat.mul_le_mul_right d (Nat.min_le_right d k)
  ⟨rawBase normals,30,heapBase d raw normals,heapBase d raw normals,meanBase d raw normals N,
    matrixBase d raw normals N,seedWork d raw normals N,tempBase d k raw normals N,poweredBase d k raw normals N,
    basisBase d k raw normals N,tailBase d k raw normals N,by unfold rawBase; omega,by decide,
    Nat.add_le_add_left (Nat.mul_le_mul_right d rawFit) _,by unfold heapBase rawBase; omega,le_rfl,
    le_rfl,le_rfl,le_rfl,Nat.add_le_add_left block _,le_rfl,Nat.add_le_add_left block _,Nat.add_le_add_left block _⟩

def firstFive (i : Fin 5) : Fin 7 := i.castLE (by decide)
def countExpr := reindex firstFive MachineAffineSchedule.batchCount
def stepsExpr : Expr 7 := MachineAffinePowerFit.stepExpr (.var 0) (.var 3) (.var 2)

def table : List (Expr 7) :=
  let d : Expr 7 := .var 0
  let k : Expr 7 := .var 1
  let raw := Expr.plus (.nat 30) (.var 6)
  let heap := Expr.plus raw (.times (.var 5) d)
  let o := Expr.plus heap (.times d countExpr)
  let cov := Expr.plus o d
  let src := Expr.plus cov (.times d d)
  let temp := Expr.plus src (.times k d)
  let pow_ := Expr.plus temp d
  let basis := Expr.plus pow_ (.times k d)
  [raw,.nat 30,heap,o,cov,src,temp,pow_,basis,countExpr,.nat 0,stepsExpr,.plus basis (.times k d)]
def prepare := compileList 185 table

theorem prepareExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (x : Fin 7 → ℕ)
    (regs : ∀ i : Fin 7,s.ints i=x i) (dim : x 0=d) (sc : 0<x 2)
    (hp : s.ints 1024=min d (x 1)) (rc : countExpr.eval x≤x 5) (gc : d*min d (x 1)≤x 6) :
    let N := countExpr.eval x
    let L := allocate d (x 1) (x 5) (x 6) N rc gc
    ∃ t, Executes xs tape prepare s t ((costList table).eval x) ∧
      Ports L t (AffineFit.steps d (x 3) (AffineFit.tolerance (x 2))) ∧
      (∀ j : Fin 7,t.ints j=x j) ∧ (∀ j,1024≤j → t.ints j=s.ints j) ∧ MachineNatural.SameData s t := by
  intro N L
  obtain ⟨t,run,vals,kept,sd⟩ := compileListExec xs tape table 185 (by decide) x s regs
  have upper (j : ℕ) (hj : 1024≤j) := MachineUpperFrame.keep (cmd:=prepare) run (bound:=1024) (by decide) hj
  have v (i : Fin 13) := vals (show Fin table.length from i)
  have e : stepsExpr.eval x=AffineFit.steps d (x 3) (AffineFit.tolerance (x 2)) := by
    simpa [stepsExpr,Expr.eval,dim] using MachineAffinePowerFit.stepExprEval x (.var 0) (.var 3) (.var 2) sc
  refine ⟨t,run,?_,fun j=>(kept j (by omega)).trans (regs j),upper,sd⟩
  constructor
  · exact v 0
  · exact v 1
  · change t.ints 187=heapBase d (x 5) (x 6); rw [←dim]; exact v 2
  · change t.ints 188=meanBase d (x 5) (x 6) N; rw [←dim]; exact v 3
  · change t.ints 189=matrixBase d (x 5) (x 6) N; rw [←dim]; exact v 4
  · change t.ints 190=seedWork d (x 5) (x 6) N; rw [←dim]; exact v 5
  · change t.ints 191=tempBase d (x 1) (x 5) (x 6) N; rw [←dim]; exact v 6
  · change t.ints 192=poweredBase d (x 1) (x 5) (x 6) N; rw [←dim]; exact v 7
  · change t.ints 193=basisBase d (x 1) (x 5) (x 6) N; rw [←dim]; exact v 8
  · exact v 9
  · exact (v 11).trans e
  · change t.ints 197=tailBase d (x 1) (x 5) (x 6) N; rw [←dim]; exact v 12
  · exact (upper _ (by decide)).trans hp

end SeparatedGMM.MachineAffineGlobalFit
