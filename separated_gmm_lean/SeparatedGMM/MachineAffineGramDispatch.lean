import SeparatedGMM.MachineAffineSpatial

/-! A fixed runtime comparison of the public dimensions. Both continuation
programs use the original input and randomness cursors. The small-dimensional
continuation writes the full-space reference in the shared fit buffers. -/
namespace SeparatedGMM.MachineAffineGramDispatch
open Machine MachineCompiler MachineInput MachineSchedule MachinePublicTape MachineGaussianBatch
open MachineAffineSchedule MachineAffineTranspose MachineAffinePower

def guard : Guard := .le 52 53
def pointers : List Assignment := [.const 52 2,.const 53 3]
def prepare := Stmt.seq (MachineCast.cast 0 2) (.seq (MachineCast.cast 1 3) (assignments pointers))

def prepareCost : Expr 5 := .plus (.times (.nat 32) (.plus (.var 0) (.var 1))) (.nat 112)

structure Prepared (s t : State) : Prop where
  test : guard.holds t ↔ s.ints 0≤s.ints 1
  ints : ∀ j, j<49 → t.ints j=s.ints j
  reals : ∀ j, j≠2 → j≠3 → j≠9 → t.reals j=s.reals j
  streams : Streams s t

theorem prepareExec {d n} (xs : List Bool) (tape : Tape d n) (s : State)
    (x : Fin 5 → ℕ) (regs : ∀ j : Fin 5, s.ints j=x j) :
    ∃ t, Executes xs tape prepare s t (prepareCost.eval x) ∧ Prepared s t := by
  obtain ⟨a,ha,av,_,ai,am,as_,ac,ao⟩ := MachineCast.castExec xs tape s 0 2 (by decide)
  obtain ⟨b,hb,bv,_,_,bm,bs,bc,bo⟩ := MachineCast.castExec xs tape a 1 3 (by decide)
  have a1 := ai 1 (by decide)
  let t := assigned b pointers
  have cost : Executes xs tape prepare s t (prepareCost.eval x) := by
    convert ha.seq (hb.seq (assignmentsExec xs tape pointers b)) using 1
    change 32*(x 0+x 1)+112=32*s.ints 0+48+(32*a.ints 1+48+8*2)
    have s0 : s.ints 0=x 0 := regs 0
    have s1 : s.ints 1=x 1 := regs 1
    rw [a1,s0,s1]; omega
  refine ⟨t,cost,⟨?_,fun j hj=>MachineFrame.intsKeep cost (lo:=49) (by decide) hj,
    fun j j2 j3 j9=>(bm j j3 j9).trans (am j j2 j9),
    ⟨bs.trans as_,bc.trans ac,bo.trans ao,MachineAffineFrame.inputPos cost (by decide)⟩⟩⟩
  change b.reals 2≤b.reals 3 ↔ _
  rw [bm 2 (by decide) (by decide),av,bv,a1]
  exact Nat.cast_le

def dispatch (low high : Stmt) := Stmt.seq prepare (.branch guard low high)

def lowCharge (c : Expr 5) : Expr 5 := .plus prepareCost (.plus (.nat 8) c)
def highCharge (c : Expr 5) : Expr 5 := .plus prepareCost (.plus (.plus (.nat 8) c) (.nat 8))

theorem dispatchLow {d n xs} {tape : Tape d n} {s t u : State} {low high : Stmt} {f c}
    (prefix_ : Executes xs tape prepare s t f) (prepared : Prepared s t)
    (h : s.ints 0≤s.ints 1) (body : Executes xs tape low t u c) :
    Executes xs tape (dispatch low high) s u (f+(8+c)) :=
  prefix_.seq (.yes (prepared.test.mpr h) body)

theorem dispatchHigh {d n xs} {tape : Tape d n} {s t u : State} {low high : Stmt} {f c}
    (prefix_ : Executes xs tape prepare s t f) (prepared : Prepared s t)
    (h : s.ints 1<s.ints 0) (body : Executes xs tape high t u c) :
    Executes xs tape (dispatch low high) s u (f+(8+c+8)) :=
  prefix_.seq (.no (fun eq=>Nat.not_le_of_lt h (prepared.test.mp eq)) body)

/-- Use the same two public address expressions as the observed-sample and
power-fit stages. Computing addresses uses only integer operations. -/
def locations : List (Expr 5) :=
  [MachineAffineSchedule.table[3],MachineAffineSpatial.table[4]]
def lowSetup : List Assignment := [.copy 240 0,.copy 258 0,.copy 259 215,.copy 263 216]
def low := Stmt.seq (compileList 215 locations)
  (.seq (assignments lowSetup) MachineAffineGramIdentity.fullReference)

def lowCost : Expr 5 :=
  let D : Expr 5 := .var 0
  .plus (costList locations) (.plus (.nat 32) (.plus (.nat 8)
    (.plus (.plus (.times (.nat 40) D) (.nat 16))
      (.plus (.times (.plus (.times (.nat 72) D) (.nat 72)) D) (.nat 32)))))

theorem lowExec {d n} (xs : List Bool) (tape : Tape d n) (s : State)
    (x : Fin 5 → ℕ) (A : ℕ) (hk : 0<x 1) (hd : 0<d) (dim : x 0=d) (full : d≤x 1)
    (hist : History d (AffineFit.historySize A (x 1) d (x 2) (x 3)))
    (regs : ∀ j : Fin 5,s.ints j=x j) :
    let N := batchCount.eval x
    let o := means d (x 1) N
    let b := MachineAffineSpatial.basis d (x 1) N
    let ref := AffineFit.reference A (x 1) d (x 2) (x 3) hk hd hist
    ∃ t, Executes xs tape low s t (lowCost.eval x) ∧ inVec t o ref.1 ∧
      (∀ i : Fin (min d (x 1)), inVec t (b+i.val*d) (ref.2 i)) ∧
      (∀ j, (j<o ∨ o+d≤j) → (j<b ∨ b+min d (x 1)*d≤j) → t.reals j=s.reals j) ∧
      (∀ j : Fin 5,t.ints j=x j) ∧ Streams s t := by
  dsimp only
  let N := batchCount.eval x
  let o := means d (x 1) N
  let b := MachineAffineSpatial.basis d (x 1) N
  obtain ⟨a,ha,av,ai,ad⟩ := compileListExec xs tape locations 215 (by decide) x s regs
  have ao : a.ints 215=o := by
    have value : a.ints 215=means (x 0) (x 1) N := av (show Fin locations.length from (0 : Fin 2))
    simpa only [dim] using value
  have ab : a.ints 216=b := by
    have value : a.ints 216=MachineAffineSpatial.basis (x 0) (x 1) N := av (show Fin locations.length from (1 : Fin 2))
    simpa only [dim] using value
  have a0 : a.ints 0=d := (ai 0 (by decide)).trans ((regs 0).trans dim)
  let u := assigned a lowSetup
  have u240 : u.ints 240=d := by simpa [u,lowSetup,assigned,Assignment.act,setI,write] using a0
  have u258 : u.ints 258=min d (x 1) := by
    simpa [u,lowSetup,assigned,Assignment.act,setI,write,Nat.min_eq_left full] using a0
  have u259 : u.ints 259=o := by simpa [u,lowSetup,assigned,Assignment.act,setI,write] using ao
  have u263 : u.ints 263=b := by simpa [u,lowSetup,assigned,Assignment.act,setI,write] using ab
  have apart_ : apart o d b (min d (x 1)*d) := Or.inl (by
    dsimp [o,b,MachineAffineSpatial.basis,MachineAffineSpatial.powered,MachineAffineSpatial.work,
      MachineAffineSpatial.source,cov]
    omega)
  obtain ⟨t,ht,origin,basis,mem,ts,tc,to_⟩ :=
    MachineAffineGramIdentity.fullReferenceExec xs tape u A (x 2) (x 3) hk hd full hist o b
      u240 u258 u259 u263 apart_
  rw [Nat.min_eq_left full] at ht
  have run : Executes xs tape low s t (lowCost.eval x) := by
    convert ha.seq ((assignmentsExec xs tape lowSetup a).seq ht) using 1
    change _+ (32+(8+((40*x 0+16)+((72*x 0+72)*x 0+32))))=
      _+(32+MachineAffineGramIdentity.referenceCost d d)
    rw [dim]; rfl
  refine ⟨t,run,origin,basis,fun j jo jb=>(mem j jo jb).trans (congrFun ad.1 j),
    fun j=>?_,⟨ts.trans ad.2.2.1,tc.trans ad.2.2.2.1,to_.trans ad.2.2.2.2,
      MachineAffineFrame.inputPos ht (by decide) |>.trans ad.2.1⟩⟩
  have hi (i : ℕ) (h : 240 ≤ i) : j.val≠i := by omega
  have uj : u.ints j=a.ints j := by simp [u,lowSetup,assigned,Assignment.act,setI,write,hi]
  exact (MachineFrame.intsKeep ht (lo:=5) (by decide) j.isLt).trans
    (uj.trans ((ai j (by omega)).trans (regs j)))

/-- Entry from a state containing just the five decoded public integers. -/
theorem referenceLowExec {d n} (xs : List Bool) (tape : Tape d n) (s : State)
    (x : Fin 5 → ℕ) (A : ℕ) (hk : 0<x 1) (hd : 0<d) (dim : x 0=d) (full : d≤x 1)
    (hist : History d (AffineFit.historySize A (x 1) d (x 2) (x 3)))
    (regs : ∀ j : Fin 5,s.ints j=x j) (high : Stmt) :
    let N := batchCount.eval x
    let o := means d (x 1) N
    let b := MachineAffineSpatial.basis d (x 1) N
    let ref := AffineFit.reference A (x 1) d (x 2) (x 3) hk hd hist
    ∃ t, Executes xs tape (dispatch low high) s t ((lowCharge lowCost).eval x) ∧ inVec t o ref.1 ∧
      (∀ i : Fin (min d (x 1)), inVec t (b+i.val*d) (ref.2 i)) ∧
      (∀ j, j≠2 → j≠3 → j≠9 → (j<o ∨ o+d≤j) → (j<b ∨ b+min d (x 1)*d≤j) →
        t.reals j=s.reals j) ∧ (∀ j : Fin 5,t.ints j=x j) ∧ Streams s t := by
  obtain ⟨u,hu,p⟩ := prepareExec xs tape s x regs
  have ru (j : Fin 5) := (p.ints j (by omega)).trans (regs j)
  obtain ⟨t,ht,orig,basis,mem,rt,st⟩ := lowExec xs tape u x A hk hd dim full hist ru
  have s0 : s.ints 0=d := (regs 0).trans dim
  have s1 : s.ints 1=x 1 := regs 1
  refine ⟨t,dispatchLow hu p (by rwa [s0,s1]) ht,orig,basis,?_,rt,?_⟩
  · intro j j2 j3 j9 jo jb
    exact (mem j jo jb).trans (p.reals j j2 j3 j9)
  · exact ⟨st.samples.trans p.streams.samples,st.coins.trans p.streams.coins,
      st.output.trans p.streams.output,st.inputPos.trans p.streams.inputPos⟩

theorem lowCostPolynomial : ∃ B a : ℕ, ∀ T (x : Fin 5 → ℕ), 1≤T → (∀ j,x j≤T) →
    (lowCharge lowCost).eval x≤B*T^a := polynomialBound _

theorem highCostPolynomial (cost : Expr 5) : ∃ B a : ℕ, ∀ T (x : Fin 5 → ℕ),
    1≤T → (∀ j,x j≤T) → (highCharge cost).eval x≤B*T^a := polynomialBound _

end SeparatedGMM.MachineAffineGramDispatch
