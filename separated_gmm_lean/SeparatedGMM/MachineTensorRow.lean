import SeparatedGMM.MachineTensorCell

/-! The innermost contraction reads consecutive complex coefficients and
previous-layer coordinates while holding one signal coordinate fixed. -/
namespace SeparatedGMM.MachineTensorRow
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineTensorCell

def atCell (s : State) (a : ℕ) : ℂ := ⟨s.reals a,s.reals (a+1)⟩
def cell (s : State) (base i : ℕ) := atCell s (base+2*i)

structure Pointers (s : State) : Prop where
  accR : s.ints 60=0
  accI : s.ints 61=1
  coeff : 30≤s.ints 50
  signal : 30≤s.ints 52
  previous : 30≤s.ints 54
  coeffI : s.ints 51=s.ints 50+1
  signalI : s.ints 53=s.ints 52+1
  previousI : s.ints 55=s.ints 54+1

theorem valueEq (s : State) (p : Pointers s) :
    value s=atCell s 0+atCell s (s.ints 50)*(atCell s (s.ints 52)*atCell s (s.ints 54)) := by
  simp [value,atCell,complexAt,realReg,p.accR,p.accI,p.coeffI,p.signalI,p.previousI]

def advance : List Assignment := [.inc 50,.inc 50,.inc 51,.inc 51,.inc 54,.inc 54,.inc 55,.inc 55]
def body := Stmt.seq mac (assignments advance)
def row := countdown 56 body

structure Moved (s t : State) (m : ℕ) : Prop where
  coefficients : t.ints 50=s.ints 50+2*m
  previous : t.ints 54=s.ints 54+2*m
  regs : ∀ j, j<100 → j≠50 → j≠51 → j≠54 → j≠55 → j≠56 → t.ints j=s.ints j
  reals : ∀ j, 30≤j → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

theorem Moved.cell {s t : State} {m} (p : Moved s t m) (a : ℕ) (h : 30≤a) : atCell t a=atCell s a := by
  simp [atCell,p.reals _ h,p.reals _ (by omega : 30≤a+1)]

theorem runStep {d n} (xs : List Bool) (tape : Tape d n) (s : State) (p : Pointers s) :
    ∃ t, Executes xs tape body s t (cost+64) ∧ Pointers t ∧ Moved s t 1 ∧ t.ints 56=s.ints 56 ∧
      atCell t 0=value s := by
  have lc := p.coeff
  have ls := p.signal
  have lp := p.previous
  have arrays (j : ℕ) (lo : 50≤j) (hi : j≤55) :
      30≤s.ints j := by
    interval_cases j <;> first | exact p.coeff | exact p.signal | exact p.previous
                               | rw [p.coeffI]; omega | rw [p.signalI]; omega | rw [p.previousI]; omega
  obtain ⟨a,ha,ar,ai,regs,reals,sa,ca,oa⟩ := macExec xs tape s p.accR p.accI arrays
  let t := assigned a advance
  have keep (i : ℕ) (hi : i<100) (a50 : i≠50) (a51 : i≠51) (a54 : i≠54) (a55 : i≠55) :
      t.ints i=s.ints i := by simp [t,assigned,advance,Assignment.act,setI,write,a50,a51,a54,a55,regs i hi]
  have t50 : t.ints 50=s.ints 50+2 := by simp [t,assigned,advance,Assignment.act,setI,write,regs 50 (by decide)]
  have t51 : t.ints 51=s.ints 51+2 := by simp [t,assigned,advance,Assignment.act,setI,write,regs 51 (by decide)]
  have t54 : t.ints 54=s.ints 54+2 := by simp [t,assigned,advance,Assignment.act,setI,write,regs 54 (by decide)]
  have t55 : t.ints 55=s.ints 55+2 := by simp [t,assigned,advance,Assignment.act,setI,write,regs 55 (by decide)]
  have pt : Pointers t := by
    constructor
    · rw [keep 60 (by decide) (by decide) (by decide) (by decide) (by decide),p.accR]
    · rw [keep 61 (by decide) (by decide) (by decide) (by decide) (by decide),p.accI]
    · rw [t50]; omega
    · rw [keep 52 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact p.signal
    · rw [t54]; omega
    · rw [t51,t50,p.coeffI]
    · rw [keep 53 (by decide) (by decide) (by decide) (by decide) (by decide),
        keep 52 (by decide) (by decide) (by decide) (by decide) (by decide),p.signalI]
    · rw [t55,t54,p.previousI]
  exact ⟨t,ha.seq (assignmentsExec xs tape advance a),pt,
    ⟨t50,t54,fun i lim h50 h51 h54 h55 _=>keep i lim h50 h51 h54 h55,reals,sa,ca,oa⟩,
    keep 56 (by decide) (by decide) (by decide) (by decide) (by decide),Complex.ext ar ai⟩

def term (s : State) (i : ℕ) := cell s (s.ints 50) i*(atCell s (s.ints 52)*cell s (s.ints 54) i)

theorem runRow {d n} (xs : List Bool) (tape : Tape d n) (m : ℕ) (s : State)
    (p : Pointers s) (count : s.ints 56=m) :
    ∃ t, Executes xs tape row s t ((cost+88)*m+8) ∧ Pointers t ∧ Moved s t m ∧ t.ints 56=0 ∧
      atCell t 0=atCell s 0+∑ i : Fin m, term s i := by
  induction m generalizing s with
  | zero =>
    exact ⟨s,.untilDone (g:=.zero 56) (s:=s) count,p,
      ⟨by simp,by simp,fun _ _ _ _ _ _ _=>rfl,fun _ _=>rfl,rfl,rfl,rfl⟩,count,by simp⟩
  | succ m ih =>
    let a := setI s 56 m
    have ai (j : ℕ) (h : j≠56) : a.ints j=s.ints j := by simp [a,setI,write,h]
    have ap : Pointers a := by
      cases p; constructor <;> simpa [ai]
    have dec_ : Executes xs tape (.prim (.dec 56) rfl) s a 8 := by
      apply Executes.prim; simp [a,Machine.step,place,setI,count]
    obtain ⟨b,step,bp,bm,b56,vb⟩ := runStep xs tape a ap
    obtain ⟨t,tail,tp,tm,t56,vt⟩ := ih b bp (by simpa [a,setI,write] using b56)
    have b50 := bm.coefficients.trans (by simp [ai] : a.ints 50+2*1=s.ints 50+2)
    have b54 := bm.previous.trans (by simp [ai] : a.ints 54+2*1=s.ints 54+2)
    have b52 : b.ints 52=s.ints 52 := (bm.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ai _ (by decide))
    have nz : ¬(Guard.zero 56).holds s := by change s.ints 56≠0; omega
    refine ⟨t,?_,tp,⟨by rw [tm.coefficients,b50]; omega,by rw [tm.previous,b54]; omega,?_,?_,
      tm.samples.trans bm.samples,tm.coins.trans bm.coins,tm.output.trans bm.output⟩,t56,?_⟩
    · convert Executes.untilIter nz (dec_.seq step) tail using 1; ring
    · intro j hj a b c d e
      exact (tm.regs j hj a b c d e).trans ((bm.regs j hj a b c d e).trans (ai j e))
    · intro j hj; exact (tm.reals j hj).trans (bm.reals j hj)
    · have h50 := p.coeff
      have h54 := p.previous
      have shifted (i : Fin m) : term b i=term s i.succ := by
        unfold term cell
        rw [b50,b52,b54,bm.cell _ (by omega),bm.cell _ p.signal,bm.cell _ (by omega)]
        change atCell s _*(atCell s _*atCell s _)=_
        simp +arith
      rw [vt,vb,valueEq a ap,Fin.sum_univ_succ,Finset.sum_congr rfl (fun i _ => shifted i)]
      simp [a,setI,write,term,cell,atCell,add_assoc]

end SeparatedGMM.MachineTensorRow
