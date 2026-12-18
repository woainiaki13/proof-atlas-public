import SeparatedGMM.MachineScalar
import SeparatedGMM.MachineGaussianBatch

/-! Scalar array reductions used by the empirical affine fit and the annulus distance
table. Three consecutive input streams can overlap each other. Real scratch uses cells
0 through 8. Integer pointers 300 through 302 advance, 303 and 304 hold fixed
scalar inputs, and 305 counts the iterations. -/
namespace SeparatedGMM.MachineAffineScan
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineScalar
open MachineGaussianBatch
open scoped BigOperators

inductive Kernel where
  | sum | dot | centeredProduct | project | squaredDistance

def Kernel.term : Kernel → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  | .sum, x, _, _, _, _ => x
  | .dot, x, y, _, _, _ => x*y
  | .centeredProduct, x, y, _, a, b => (x-a)*(y-b)
  | .project, x, y, o, _, _ => x*(y-o)
  | .squaredDistance, x, y, _, _, _ => (x-y)*(x-y)

private def expr : Kernel → Expr 5
  | .sum => .var 0
  | .dot => .bin .mul (.var 0) (.var 1)
  | .centeredProduct => .bin .mul (.bin .sub (.var 0) (.var 3)) (.bin .sub (.var 1) (.var 4))
  | .project => .bin .mul (.var 0) (.bin .sub (.var 1) (.var 2))
  | .squaredDistance => .bin .mul (.bin .sub (.var 0) (.var 1)) (.bin .sub (.var 0) (.var 1))

private def ptr (i : Fin 5) := 300+i.val
private def args (s : State) (i : Fin 5) := realReg s (ptr i)

private theorem evalKernel (f : Kernel) (s : State) : (expr f).eval (args s) =
    f.term (realReg s 300) (realReg s 301) (realReg s 302) (realReg s 303) (realReg s 304) := by
  cases f <;> rfl

private def moves : List Assignment := [.inc 300,.inc 301,.inc 302]
def body (f : Kernel) := Stmt.seq (MachineScalar.compile ptr 310 1 (expr f))
  (.seq (.prim (.add 306 306 310) rfl) (assignments moves))
def scan (f : Kernel) := countdown 305 (body f)
def unitCost (f : Kernel) := (expr f).cost + 32

structure Ready (s : State) : Prop where
  inputs : ∀ i : Fin 5, 9 ≤ s.ints (ptr i)
  accum : s.ints 306 = 0

structure Changes (s t : State) (m : ℕ) : Prop where
  advance : ∀ j, 300 ≤ j → j ≤ 302 → t.ints j = s.ints j + m
  ints : ∀ j, j < 310 → (j < 300 ∨ 302 < j) → j ≠ 305 → t.ints j = s.ints j
  data_ : ∀ j, 9 ≤ j → t.reals j = s.reals j
  samples : t.samples = s.samples
  coins : t.coins = s.coins
  output : t.outputRev = s.outputRev

def termAt (f : Kernel) (s : State) (i : ℕ) := f.term
  (s.reals (s.ints 300+i)) (s.reals (s.ints 301+i)) (s.reals (s.ints 302+i))
  (realReg s 303) (realReg s 304)

private theorem bodyExec {d n} (xs : List Bool) (tape : Tape d n) (f : Kernel) (s : State)
    (h : Ready s) : ∃ t, Executes xs tape (body f) s t (unitCost f) ∧
      Changes s t 1 ∧ t.ints 305 = s.ints 305 ∧ t.reals 0 = s.reals 0 + termAt f s 0 := by
  have w : (expr f).width ≤ 8 := by cases f <;> decide
  have vp (i : Fin 5) : ptr i < 310 := by unfold ptr; omega
  obtain ⟨a,ha,ar⟩ := MachineScalar.compileExec xs tape ptr (args s) (expr f) 310 1 s
    (fun i => Or.inl (vp i)) (fun i => Or.inr (by have := h.inputs i; omega)) (fun _ => rfl)
  have ai (j : ℕ) (hj : j < 310) := ar.ints j (Or.inl hj)
  have a306 := (ai 306 (by decide)).trans h.accum
  let b := setR a 306 (realReg a 306 + realReg a 310)
  have hb : Executes xs tape (.prim (.add 306 306 310) rfl) a b 8 := .prim rfl
  let t := assigned b moves
  have step := ha.seq (hb.seq (assignmentsExec xs tape moves b))
  have ti (j : ℕ) (hj : j < 310) (h1 : j≠300) (h2 : j≠301) (h3 : j≠302) :
      t.ints j = s.ints j := by simp [t,b,moves,assigned,Assignment.act,setI,setR,write,h1,h2,h3,ai j hj]
  refine ⟨t,?_,⟨?_,?_,?_,ar.samples,ar.coins,ar.output⟩,ti 305 (by decide) (by decide) (by decide) (by decide),?_⟩
  · exact step
  · intro j hj eq
    interval_cases j <;> simp [t,b,moves,assigned,Assignment.act,setI,setR,write,ai]
  · intro j hj h1 _
    exact ti j hj (by omega) (by omega) (by omega)
  · intro j hj
    change write a.reals (a.ints 306) _ j = _
    simp [write,a306,show j≠0 by omega,ar.reals j (Or.inr (by omega))]
  · change write a.reals (a.ints 306) _ 0 = _
    simp [write,a306,realReg,ar.points,ar.value,ar.reals 0 (Or.inl (by decide)),evalKernel,termAt]

private theorem readyNext {s t : State} {m} (h : Ready s) (q : Changes s t m) : Ready t := by
  refine ⟨?_,(q.ints _ (by decide) (Or.inr (by decide)) (by decide)).trans h.accum⟩
  intro i
  have hs := h.inputs i
  by_cases lo : ptr i ≤ 302
  · rw [q.advance _ (by unfold ptr; omega) lo]; omega
  · rw [q.ints _ (by unfold ptr; omega) (Or.inr (by omega)) (by unfold ptr; omega)]
    exact hs

private theorem nextTerm {s t : State} (h : Ready s) (q : Changes s t 1) (f : Kernel) (j : ℕ) :
    termAt f t j = termAt f s (j+1) := by
  have h0 := h.inputs 0
  have h1 := h.inputs 1
  have h2 := h.inputs 2
  have h3 := h.inputs 3
  have h4 := h.inputs 4
  change 9 ≤ s.ints 300 at h0
  change 9 ≤ s.ints 301 at h1
  change 9 ≤ s.ints 302 at h2
  change 9 ≤ s.ints 303 at h3
  change 9 ≤ s.ints 304 at h4
  simp only [termAt,realReg,q.advance 300 (by decide) (by decide),q.advance 301 (by decide) (by decide),
    q.advance 302 (by decide) (by decide),q.ints 303 (by decide) (Or.inr (by decide)) (by decide),
    q.ints 304 (by decide) (Or.inr (by decide)) (by decide)]
  rw [q.data_ _ (by omega),q.data_ _ (by omega),q.data_ _ (by omega),q.data_ _ h3,q.data_ _ h4]
  simp +arith

/-- Uniform command and exact fuel for any of the five real array reductions. -/
theorem scanExec {d n} (xs : List Bool) (tape : Tape d n) (f : Kernel) (m : ℕ) (s : State)
    (h : Ready s) (hm : s.ints 305 = m) :
    ∃ t, Executes xs tape (scan f) s t ((unitCost f+24)*m+8) ∧ Changes s t m ∧ t.ints 305=0 ∧
      t.reals 0 = s.reals 0 + ∑ i : Fin m, termAt f s i := by
  induction m generalizing s with
  | zero =>
    exact ⟨s,.untilDone (g:=.zero 305) (s:=s) hm,⟨by simp,fun _ _ _ _ => rfl,fun _ _ => rfl,rfl,rfl,rfl⟩,hm,by simp⟩
  | succ m ih =>
    let a := setI s 305 m
    have dec_ : Executes xs tape (.prim (.dec 305) rfl) s a 8 := by
      apply Executes.prim; simp [a,step,place,setI,hm]
    have ai (j : ℕ) (hj : j≠305) : a.ints j=s.ints j := by simp [a,setI,write,hj]
    have ah : Ready a := ⟨fun i=> by rw [ai _ (by unfold ptr; omega)]; exact h.inputs i,
      (ai _ (by decide)).trans h.accum⟩
    obtain ⟨b,hb,bc,b305,b0⟩ := bodyExec xs tape f a ah
    obtain ⟨t,ht,tc,t305,t0⟩ := ih b (readyNext ah bc) (by simpa [a,setI,write] using b305)
    have nz : ¬(Guard.zero 305).holds s := by change s.ints 305≠0; omega
    have same (i : ℕ) : termAt f a i = termAt f s i := by simp [termAt,realReg,a,setI,write]
    refine ⟨t,?_,⟨?_,?_,?_,tc.samples.trans bc.samples,tc.coins.trans bc.coins,tc.output.trans bc.output⟩,t305,?_⟩
    · convert Executes.untilIter nz (dec_.seq hb) ht using 1; ring
    · intro j lo hi
      rw [tc.advance _ lo hi,bc.advance _ lo hi,ai _ (by omega)]; omega
    · intro j hj eq ne
      exact (tc.ints j hj eq ne).trans ((bc.ints j hj eq ne).trans (ai j ne))
    · intro j hj
      exact (tc.data_ j hj).trans (bc.data_ j hj)
    · rw [t0,b0,Fin.sum_univ_succ]
      simp only [Fin.val_zero,Fin.val_succ,nextTerm ah bc,same]
      change s.reals 0 + _ + _ = _
      ring
end SeparatedGMM.MachineAffineScan
