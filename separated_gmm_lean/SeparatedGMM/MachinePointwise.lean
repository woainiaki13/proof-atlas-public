import SeparatedGMM.MachineScalar
import SeparatedGMM.MachineGaussianBatch

/-! Coordinatewise real formulas for the physical signal and its two jittered
views. A stride of two places one part of a complex vector in interleaved
storage, leaving the other part intact. -/
noncomputable section
namespace SeparatedGMM.MachinePointwise
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineScalar MachineGaussianBatch

abbrev F := Expr 5
def inputs : Fin 5 → ℕ := ![50,51,52,53,54]
def advance : List Assignment := [.inc 50,.inc 51,.inc 52,.inc 55,.inc 55]
def body (f : F) := Stmt.seq (MachineScalar.compile inputs 100 2 f) (.seq (.prim (.copy 55 100) rfl) (assignments advance))
def code (f : F) := countdown 56 (body f)

def coord (s : State) (i : ℕ) : Fin 5 → ℝ := ![
  s.reals (s.ints 50+i),s.reals (s.ints 51+i),s.reals (s.ints 52+i),realReg s 53,realReg s 54]

def Safe (s : State) := ∀ j, 50≤j → j≤55 → 30≤s.ints j
def safePrefix (s : State) (m : ℕ) := s.ints 50+m≤s.ints 55 ∧ s.ints 51+m≤s.ints 55 ∧
  s.ints 52+m≤s.ints 55 ∧ s.ints 53<s.ints 55 ∧ s.ints 54<s.ints 55

structure Movement (s t : State) (m : ℕ) : Prop where
  positions : ∀ j, 50≤j → j≤52 → t.ints j=s.ints j+m
  dest : t.ints 55=s.ints 55+2*m
  regs : ∀ j, j<100 → (j<50 ∨ 52<j) → j≠55 → j≠56 → t.ints j=s.ints j
  reals : ∀ j, 30≤j → (∀ i : Fin m, j≠s.ints 55+2*i) → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

theorem one {d n} (xs : List Bool) (tape : Tape d n) (f : F) (s : State)
    (width : f.width≤28) (safe : Safe s) :
    ∃ t, Executes xs tape (body f) s t (f.cost+48) ∧
      t.reals (s.ints 55)=f.eval (coord s 0) ∧ Movement s t 1 ∧ t.ints 56=s.ints 56 := by
  have bounds (i : Fin 5) : 50 ≤ inputs i ∧ inputs i≤54 := by fin_cases i <;> decide
  have mem (i : Fin 5) : 30≤s.ints (inputs i) := safe _ (bounds i).1 ((bounds i).2.trans (by decide))
  obtain ⟨a,ha,fr⟩ := MachineScalar.compileExec xs tape inputs (fun i=>realReg s (inputs i)) f 100 2 s
    (fun i=>Or.inl (by have := bounds i; omega)) (fun i=>Or.inr (by have := mem i; omega)) (fun _=>rfl)
  let b := setR a 55 (realReg a 100)
  let t := assigned b advance
  have cp : Executes xs tape (.prim (.copy 55 100) rfl) a b 8 := .prim rfl
  have ai (j : ℕ) (hi : j<100) := fr.ints j (Or.inl hi)
  have eq : (fun i=>realReg s (inputs i))=coord s 0 := by funext i; fin_cases i <;> simp [inputs,coord,realReg]
  have ti (j : ℕ) (hi : j<100) (r : j<50 ∨ 52<j) (ne : j≠55) : t.ints j=s.ints j := by
    simp [t,b,setR,assigned,advance,Assignment.act,setI,write,show j≠50 by omega,show j≠51 by omega,show j≠52 by omega,ne,ai j hi]
  refine ⟨t,ha.seq (cp.seq (assignmentsExec xs tape advance b)),?_,⟨?_,?_,fun j hi r ne _=>ti j hi r ne,
    ?_,fr.samples,fr.coins,fr.output⟩,ti _ (by decide) (by decide) (by decide)⟩
  · change write a.reals (a.ints 55) _ (s.ints 55)=_
    rw [ai 55 (by decide),write,if_pos rfl]; change a.reals (a.ints 100)=_
    rw [fr.points,fr.value,eq]
  · intro j lo hi; interval_cases j <;> simp [t,b,setR,assigned,advance,Assignment.act,setI,write,ai]
  · simp [t,b,setR,assigned,advance,Assignment.act,setI,write,ai]
  · intro j hi h
    have neq : j≠s.ints 55 := by simpa using h 0
    change write a.reals (a.ints 55) _ j=_
    rw [ai 55 (by decide),write,if_neg neq]
    exact fr.reals j (Or.inr (by omega))

theorem mapExec {d n} (xs : List Bool) (tape : Tape d n) (f : F) (m : ℕ) (s : State)
    (width : f.width≤28) (safe : Safe s) (bounds : safePrefix s m) (cnt : s.ints 56=m) :
    ∃ t, Executes xs tape (code f) s t ((f.cost+72)*m+8) ∧ Movement s t m ∧
      (∀ i : Fin m, t.reals (s.ints 55+2*i)=f.eval (coord s i)) := by
  induction m generalizing s with
  | zero => exact ⟨s,.untilDone (s:=s) (g:=.zero 56) cnt,
      ⟨fun _ _ _=>by simp,by simp,fun _ _ _ _ _=>rfl,fun _ _ _=>rfl,rfl,rfl,rfl⟩,fun i=>Fin.elim0 i⟩
  | succ m ih =>
    let a := setI s 56 m
    have ai (j : ℕ) (ne : j≠56) : a.ints j=s.ints j := by simp [a,setI,write,ne]
    have safeA : Safe a := fun j lo hi=>by rw [ai j (by omega)]; exact safe j lo hi
    have dec_ : Executes xs tape (.prim (.dec 56) rfl) s a 8 := by apply Executes.prim; simp [Machine.step,place,a,setI,cnt]
    obtain ⟨b,run,val,mov,b56⟩ := one xs tape f a width safeA
    have pos (j : ℕ) (lo : 50≤j) (hi : j≤52) : b.ints j=s.ints j+1 := (mov.positions j lo hi).trans (by rw [ai j (by omega)])
    have dst : b.ints 55=s.ints 55+2 := by simpa [ai] using mov.dest
    have fixed (j : ℕ) (hi : j<100) (r : j<50 ∨ 52<j) (h55 : j≠55) (h56 : j≠56) :=
      (mov.regs j hi r h55 h56).trans (ai j h56)
    have p53 := fixed 53 (by decide) (by decide) (by decide) (by decide)
    have p54 := fixed 54 (by decide) (by decide) (by decide) (by decide)
    have safeB : Safe b := by
      intro j lo hi
      have bound := safe j lo hi
      by_cases h : j≤52
      · rw [pos j lo h]; omega
      · have hl : 53≤j := by omega
        interval_cases j <;> simp [p53,p54,dst] <;> omega
    obtain ⟨t,tail,mt,vals⟩ := ih b safeB (by rcases bounds with ⟨h₁,h₂,h₃,h₄,h₅⟩; unfold safePrefix; simp [pos,p53,p54,dst]; omega)
      (by simpa [a,setI,write] using b56)
    have nz : ¬(Guard.zero 56).holds s := by change s.ints 56≠0; omega
    refine ⟨t,?_,⟨fun j lo hi=>by rw [mt.positions j lo hi,pos j lo hi]; omega,by rw [mt.dest,dst]; omega,
      fun j hi r h55 h56=>(mt.regs j hi r h55 h56).trans (fixed j hi r h55 h56),?_,mt.samples.trans mov.samples,
      mt.coins.trans mov.coins,mt.output.trans mov.output⟩,?_⟩
    · convert Executes.untilIter nz (dec_.seq run) tail using 1; ring
    · intro j lo h
      refine (mt.reals j lo (fun i=>?_) ).trans (mov.reals j lo (fun i=>?_))
      · simpa +arith [dst] using h i.succ
      · have e : (i:ℕ)=0 := by omega
        simpa [ai,e] using h 0
    · intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
        rw [mt.reals _ (safe 55 (by decide) (by decide)) (by intro l; omega)]
        simpa [coord,ai,a,setI,write,realReg] using val
      · have v := vals j
        rw [dst] at v
        have before (u : ℕ) (lo : 30≤u) (small : u<s.ints 55) : b.reals u=s.reals u :=
          mov.reals u lo (fun l=>by rw [ai 55 (by decide)]; omega)
        have shift : coord b j=coord s j.succ := by
          rcases bounds with ⟨h₁,h₂,h₃,h₄,h₅⟩
          have l50 := safe 50 (by decide) (by decide)
          have l51 := safe 51 (by decide) (by decide)
          have l52 := safe 52 (by decide) (by decide)
          have l53 := safe 53 (by decide) (by decide)
          have l54 := safe 54 (by decide) (by decide)
          funext i
          fin_cases i <;> simp +arith [coord,realReg,pos,p53,p54] <;>
            apply before <;> omega
        simpa +arith [shift] using v

end SeparatedGMM.MachinePointwise
