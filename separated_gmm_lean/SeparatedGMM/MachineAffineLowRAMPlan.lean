import SeparatedGMM.MachineAffineLowLayout
import SeparatedGMM.MachineAffineLowCost
import SeparatedGMM.MachinePilotAssembly

/-! Absolute public addresses of the low continuation in the globally cached prefix.
The first write to an array is after the shared fit's entire allocation. -/
namespace SeparatedGMM.MachineAffineLowRAMPlan
open Machine MachineCompiler MachineInput MachineSchedule MachinePublicTape MachineNormalProgram MachineGaussianBatch
open MachineAffineFresh MachineAffineLowLayout MachineAffineSchedule

/-- Register arguments are d,k,s,R,t, raw count, scalar count, rank, origin, basis, and next unused cell. -/
abbrev Vars := Fin 11 → ℕ
def vars (s : State) : Vars := ![s.ints 0,s.ints 1,s.ints 2,s.ints 3,s.ints 4,s.ints 5,s.ints 6,
  s.ints 1024,s.ints 188,s.ints 193,s.ints 197]

def emb (i : Fin 5) : Fin 11 := i.castLE (by decide)
def lowQ : Expr 11 :=
  let s : Expr 11 := .var 2
  let k : Expr 11 := .var 1
  let p : Expr 11 := .var 7
  let mesh := Expr.times (.times (.nat 3200) (s.power 2)) (.plus p (.nat 1))
  let den := Expr.times (.times (.nat 64) (s.power 2)) (.plus mesh (.nat 1))
  .times (.times (.nat 3) s) (.plus (.plus (.plus (.nat 2) (.times (.nat 48) s))
    (.times (.times (.nat 10000) k) (den.power 6))) (.times (.times (.nat 1000000) k) (.plus p (.nat 1))))

theorem lowQEq (v : Vars) : lowQ.eval v=LowInitializer.sampleCount (v 1) (v 7) (v 2) := by
  simp [lowQ,Expr.eval,LowInitializer.sampleCount,LowInitializer.threshold,LowEmpirical.massDen,LowGaussianAnnulus.meshCount]

def empirical : Expr 11 := reindex emb batchCount
theorem empiricalEq (v : Vars) : empirical.eval v=AffineSampling.sampleSize (v 1) (v 0) (v 2) (v 3) := by
  rw [empirical,evalReindex,countEq]; rfl

def mat (v : Vars) := v 10+lowQ.eval v*v 7
def src (v : Vars) := 30+v 6+empirical.eval v*v 0
def numbers (v : Vars) := buffers (mat v) (v 1) (v 7) (lowQ.eval v)
def endAt (v : Vars) := (numbers v).result+v 1*v 0

structure Safe (v : Vars) : Prop where
  originLo : 128≤v 8
  basisLo : 128≤v 9
  heapLo : 128≤v 10
  rawEnd : src v+lowQ.eval v*v 0≤v 10
  originEnd : v 8+v 0≤v 10
  basisEnd : v 9+v 7*v 0≤v 10
  nonempty : 0<lowQ.eval v

def projLayout (v : Vars) (h : Safe v) : MachineAffineProjectBatch.Layout (v 0) (v 7) (lowQ.eval v) :=
  ⟨src v,v 8,v 9,v 10,by unfold src; omega,by have := h.originLo; omega,by have := h.basisLo; omega,
    by have := h.heapLo; omega,Or.inl h.rawEnd,Or.inl h.originEnd,Or.inl h.basisEnd⟩

def readoutLayout (v : Vars) (h : Safe v) : MachineAffineReadout.Layout (v 1) (v 0) (v 7) (lowQ.eval v) := by
  let B := numbers v
  have first : mat v≤B.output := by dsimp [B,numbers,buffers]; omega
  have trans : B.output≤B.transposed := Nat.le_add_right _ _
  have start : v 10+lowQ.eval v*v 7=mat v := rfl
  have pp := h.nonempty
  have id : (lowQ.eval v-1)*v 7+v 7=lowQ.eval v*v 7 := by rw [←Nat.succ_mul,show (lowQ.eval v-1).succ=lowQ.eval v by omega]
  exact ⟨v 10,B.output,v 8,v 9,B.transposed,B.means,B.result,by have := h.heapLo; omega,by have := h.heapLo; omega,
    by have := h.originLo; omega,by have := h.basisLo; omega,by rw [Nat.add_assoc,id]; omega,le_rfl,
    by have := h.originEnd; omega,by have := h.basisEnd; omega,le_rfl,le_rfl⟩

def stage : List Assignment := [.copy 7 1024,.copy 8 188,.copy 9 193,.copy 10 197]
def exprs : List (Expr 11) :=
  let d : Expr 11 := .var 0
  let k : Expr 11 := .var 1
  let p : Expr 11 := .var 7
  let m := lowQ
  let raw := Expr.plus (.plus (.nat 30) (.var 6)) (.times empirical d)
  let mat := Expr.plus (.var 10) (.times m p)
  let old := Expr.plus mat (.times m m)
  let dest := Expr.plus old m
  let masks := Expr.plus dest m
  let count := Expr.times (.times m m) m
  let cards := Expr.plus masks (.times count m)
  let flags := Expr.plus cards count
  let output := Expr.plus flags count
  let tr := Expr.plus output (.times k m)
  let means := Expr.plus tr (.times p m)
  let result := Expr.plus means (.times k p)
  [raw,m,mat,old,dest,masks,cards,flags,output,count,tr,means,result,.plus result (.times k d)]

structure Book (v : Vars) (s : State) : Prop where
  regs : ∀ i : Fin 11,s.ints i=v i
  raw : s.ints 210=src v
  count : s.ints 211=lowQ.eval v
  mat_ : s.ints 212=mat v
  old : s.ints 213=(numbers v).old
  dest : s.ints 214=(numbers v).dest
  masks : s.ints 215=(numbers v).masks
  cards : s.ints 216=(numbers v).cards
  flags : s.ints 217=(numbers v).flags
  ordered : s.ints 218=(numbers v).output
  cube : s.ints 219=(numbers v).count
  tr : s.ints 220=(numbers v).transposed
  means : s.ints 221=(numbers v).means
  result : s.ints 222=(numbers v).result
  end_ : s.ints 223=endAt v

def plan := Stmt.seq (assignments stage) (compileList 210 exprs)
def planCost := Expr.plus (.nat 32) (costList exprs)

theorem planExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) :
    ∃ t, Executes xs tape plan s t (planCost.eval (vars s)) ∧ Book (vars s) t ∧ MachineNatural.SameData s t := by
  let a := assigned s stage
  have ar (i : Fin 11) : a.ints i=vars s i := by fin_cases i <;> rfl
  obtain ⟨t,ht,vals,keep,same⟩ := compileListExec xs tape exprs 210 (by decide) (vars s) a ar
  have v (j : Fin 14) := vals (show Fin exprs.length from j)
  exact ⟨t,(assignmentsExec xs tape stage s).seq ht,
    ⟨fun i=>(keep i (by omega)).trans (ar i),v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13⟩,same⟩
end SeparatedGMM.MachineAffineLowRAMPlan
