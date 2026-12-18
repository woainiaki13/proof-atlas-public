import SeparatedGMM.MachineBasinCore

/-! A physical pass over one empirical coordinate and the observed assignments.
This accumulates the assigned count, coordinate sum and sum of squares together. -/
noncomputable section
namespace SeparatedGMM.MachineBasin
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch

def contributions (k y x : ℝ) : Fin 3 → ℝ :=
  if y=k then ![1,x,x^2] else 0

def accepted : RBlock := .ops [.add 524 524 528,.add 525 525 521,.mul 527 521 521,.add 526 526 527]
def update : RBlock := .le 520 523 (.le 523 520 accepted (.ops [])) (.ops [])
def next := Stmt.seq update.compile (assignments [.inc 520,.inc 521])
def accumulate := countdown 522 next

structure Fixed (s : State) : Prop where
  target : s.ints 523=10
  count : s.ints 524=11
  sum : s.ints 525=12
  squareSum : s.ints 526=13
  tmp : s.ints 527=14
  one : s.ints 528=15

private theorem fixedOf {s t : State} (f : Fixed s) (h : ∀ j : ℕ, 523 ≤ j → t.ints j = s.ints j) :
    Fixed t := ⟨(h _ (by decide)).trans f.target,(h _ (by decide)).trans f.count,
      (h _ (by decide)).trans f.sum,(h _ (by decide)).trans f.squareSum,
      (h _ (by decide)).trans f.tmp,(h _ (by decide)).trans f.one⟩

private theorem updateSpec (s : State) (h : Fixed s) (unit : s.reals 15=1) (src : 32≤s.ints 521) :
    update.valid s ∧
    ∀ a : Fin 3, (update.run s).reals (11+a.val)=s.reals (11+a.val)+
      contributions (s.reals 10) (realReg s 520) (realReg s 521) a := by
  obtain ⟨h523,h524,h525,h526,h527,h528⟩ := h
  have stay (i : ℕ) (hi : i<32) : s.ints 521≠i := by omega
  have ht : realReg s 523=s.reals 10 := congrArg s.reals h523
  rcases lt_trichotomy (realReg s 520) (s.reals 10) with less|same|more
  · simp [update,RBlock.valid,RBlock.run,ht,less.le,not_le.mpr less,validOps,evalOps,contributions,less.ne]
  · constructor
    · simp [update,RBlock.valid,ht,same,accepted,validOps,RealOp.ok]
    · intro a
      fin_cases a <;> simp [update,RBlock.run,accepted,contributions,evalOps,RealOp.eval,setR,realReg,
        write,h523,h524,h525,h526,h527,h528,unit,stay,show s.reals (s.ints 520)=s.reals 10 from same,pow_two]
  · simp [update,RBlock.valid,RBlock.run,ht,not_le.mpr more,validOps,evalOps,contributions,more.ne']

private theorem updateOther (s : State) (h : Fixed s) (j : ℕ) (lo : j<11 ∨ 14<j) :
    (update.run s).reals j=s.reals j := by
  apply (update.frame s).2.2
  intro p hp
  simp [RBlock.writes,update,accepted,RealOp.dest] at hp
  obtain rfl|rfl|rfl|rfl := hp <;>
    first | rw [h.count]; omega | rw [h.sum]; omega | rw [h.tmp]; omega | rw [h.squareSum]; omega

structure ScanResult (s t : State) (N : ℕ) : Prop where
  labels : t.ints 520=s.ints 520+N
  column : t.ints 521=s.ints 521+N
  counter : t.ints 522=0
  ints : ∀ j, j<520 ∨ 522<j → t.ints j=s.ints j
  other : ∀ j, j<11 ∨ 14<j → t.reals j=s.reals j
  unchanged : Stable s t
  sums : ∀ a : Fin 3, t.reals (11+a.val)=s.reals (11+a.val)+
    ∑ i : Fin N, contributions (s.reals 10) (s.reals (s.ints 520+i)) (s.reals (s.ints 521+i)) a

theorem accumulateExec {d n} (xs : List Bool) (tape : Tape d n) (N : ℕ) (s : State)
    (h : Fixed s) (unit : s.reals 15=1) (lab : 32≤s.ints 520) (col : 32≤s.ints 521) (cnt : s.ints 522=N) :
    ∃ t c, Executes xs tape accumulate s t c ∧ c≤112*N+8 ∧ ScanResult s t N := by
  induction N generalizing s with
  | zero =>
    exact ⟨s,8,.untilDone (g:=.zero 522) (s:=s) cnt,by simp,
      ⟨by simp,by simp,cnt,fun _ _ => rfl,fun _ _ => rfl,.refl _,by simp⟩⟩
  | succ N ih =>
    let a := setI s 522 N
    let b := update.run a
    let u := assigned b [.inc 520,.inc 521]
    have ai (j : ℕ) (ne : j≠522) : a.ints j=s.ints j := by simp [a,setI,write,ne]
    have fix := fixedOf h fun j hj => ai j (by omega)
    have up := updateSpec a fix unit (by simpa [a,setI,write] using col)
    obtain ⟨cb,eb,bound⟩ := update.exec xs tape a up.1
    have frame := update.frame a
    have bi (j : ℕ) : b.ints j = a.ints j := congrFun frame.1 j
    have ui (j : ℕ) (hj : j≠520) (hk : j≠521) : u.ints j=a.ints j := by
      simp [u,assigned,Assignment.act,setI,write,hj,hk,bi]
    have u520 : u.ints 520=s.ints 520+1 := by simp [u,assigned,Assignment.act,setI,write,bi,a]
    have u521 : u.ints 521=s.ints 521+1 := by simp [u,assigned,Assignment.act,setI,write,bi,a]
    have uc : u.ints 522=N := by rw [ui _ (by decide) (by decide)]; simp [a,setI,write]
    have keep (j) (lo : j<11 ∨ 14<j) : u.reals j = s.reals j := updateOther a fix _ lo
    have reg (j) (lo : j<520 ∨ 522<j) : u.ints j=s.ints j := (ui _ (by omega) (by omega)).trans (ai _ (by omega))
    have f' := fixedOf h (fun j hj => reg j (Or.inr (by omega)))
    obtain ⟨t,ct,et,bt,fr⟩ := ih u f' ((keep _ (by decide)).trans unit) (by omega) (by omega) uc
    have decr : Executes xs tape (.prim (.dec 522) rfl) s a 8 := by
      apply Executes.prim; simp [a,setI,Machine.step,place,cnt]
    have loop := Executes.untilIter (g:=.zero 522) (show ¬(Guard.zero 522).holds s by change s.ints 522≠0; omega)
      (decr.seq (eb.seq (assignmentsExec xs tape [.inc 520,.inc 521] b))) et
    have cap : update.cap=64 := by decide
    rw [cap] at bound
    refine ⟨t,_,loop,?_,⟨by rw [fr.labels,u520]; omega,by rw [fr.column,u521]; omega,fr.counter,
      fun j hj => (fr.ints j hj).trans (reg j hj),fun j hj => (fr.other j hj).trans (keep j hj),
      (show Stable s u from ⟨frame.2.1.samples,frame.2.1.coins,frame.2.1.output,frame.2.1.input⟩).trans fr.unchanged,?_⟩⟩
    · change 8+(8+(cb+8*2))+8+ct≤_
      omega
    · intro v
      have stepVal := up.2 v
      change u.reals (11+v.val)=s.reals (11+v.val)+
        contributions (s.reals 10) (s.reals (s.ints 520)) (s.reals (s.ints 521)) v at stepVal
      have later (i : Fin N) : contributions (u.reals 10) (u.reals (u.ints 520+i)) (u.reals (u.ints 521+i)) v =
          contributions (s.reals 10) (s.reals (s.ints 520+i.succ)) (s.reals (s.ints 521+i.succ)) v := by
        rw [u520,u521,keep _ (by decide),keep _ (Or.inr (by omega)),keep _ (Or.inr (by omega))]
        simp +arith
      rw [fr.sums,stepVal,Finset.sum_congr rfl (fun i _ => later i),Fin.sum_univ_succ]
      simp [add_assoc]

end SeparatedGMM.MachineBasin
