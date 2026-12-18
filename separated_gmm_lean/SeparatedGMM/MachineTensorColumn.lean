import SeparatedGMM.MachineTensorRow

/-! Scan all signal coordinates of one retained Jacobi column. Width K and the
base of the previous-level array belong to the preserved public integer bank. -/
namespace SeparatedGMM.MachineTensorColumn
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineTensorCell MachineTensorRow

def load : List Assignment := [.copy 56 80,.copy 54 81,.copy 55 81,.inc 55]
def advance : List Assignment := [.inc 52,.inc 52,.inc 53,.inc 53]
def body := Stmt.seq (assignments load) (.seq row (assignments advance))
def column := countdown 57 body

structure Layout (s : State) (K : ℕ) : Prop where
  accR : s.ints 60=0
  accI : s.ints 61=1
  Kreg : s.ints 80=K
  previous : 30≤s.ints 81
  coeff : 30≤s.ints 50
  signal : 30≤s.ints 52
  coeffI : s.ints 51=s.ints 50+1
  signalI : s.ints 53=s.ints 52+1

structure Moved (s t : State) (K m : ℕ) : Prop where
  coefficients : t.ints 50=s.ints 50+2*(m*K)
  signals : t.ints 52=s.ints 52+2*m
  regs : ∀ j, j<100 → (j<50 ∨ 57<j) → t.ints j=s.ints j
  reals : ∀ j, 30≤j → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

theorem Moved.cell {s t : State} {K m} (p : Moved s t K m) (a : ℕ) (h : 30≤a) : atCell t a=atCell s a := by
  simp [atCell,p.reals _ h,p.reals _ (by omega : 30≤a+1)]

noncomputable def term (s : State) (K i : ℕ) := ∑ j : Fin K,
  cell s (s.ints 50) (i*K+j)*(cell s (s.ints 52) i*cell s (s.ints 81) j)

theorem runStep {d n} (xs : List Bool) (tape : Tape d n) (s : State) (K : ℕ) (p : Layout s K) :
    ∃ t, Executes xs tape body s t ((cost+88)*K+72) ∧ Layout t K ∧ Moved s t K 1 ∧
      t.ints 57=s.ints 57 ∧ atCell t 0=atCell s 0+term s K 0 := by
  let a := assigned s load
  have ai (j : ℕ) (h : j≠54) (h' : j≠55) (h'' : j≠56) : a.ints j=s.ints j := by
    simp [a,assigned,load,Assignment.act,setI,write,h,h',h'']
  have ap : Pointers a := by
    constructor
    · exact (ai _ (by decide) (by decide) (by decide)).trans p.accR
    · exact (ai _ (by decide) (by decide) (by decide)).trans p.accI
    · simpa [ai] using p.coeff
    · simpa [ai] using p.signal
    · exact p.previous
    · simp [ai,p.coeffI]
    · simp [ai,p.signalI]
    · rfl
  obtain ⟨b,hb,bp,bm,_,val⟩ := runRow xs tape K a ap p.Kreg
  let t := assigned b advance
  have ti (j : ℕ) (h : j≠52) (h' : j≠53) : t.ints j=b.ints j := by
    simp [t,assigned,advance,Assignment.act,setI,write,h,h']
  have bi (j : ℕ) (hj : j<100) (out : j<50 ∨ 56<j) : b.ints j=s.ints j :=
    (bm.regs j hj (by omega) (by omega) (by omega) (by omega) (by omega)).trans (ai j (by omega) (by omega) (by omega))
  have t50 : t.ints 50=s.ints 50+2*K := by rw [ti _ (by decide) (by decide),bm.coefficients,ai _ (by decide) (by decide) (by decide)]
  have a52 : b.ints 52=s.ints 52 := (bm.regs 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ai 52 (by decide) (by decide) (by decide))
  have t52 : t.ints 52=s.ints 52+2 := by simp [t,assigned,advance,Assignment.act,setI,write,a52]
  have t53 : t.ints 53=t.ints 52+1 := by simp [t,assigned,advance,Assignment.act,setI,write,bp.signalI]
  have stable (j : ℕ) (hj : j<100) (out : j<50 ∨ 56<j) : t.ints j=s.ints j :=
    (ti j (by omega) (by omega)).trans (bi j hj out)
  have pt : Layout t K := by
    refine ⟨(stable 60 (by decide) (by decide)).trans p.accR,(stable 61 (by decide) (by decide)).trans p.accI,
      (stable 80 (by decide) (by decide)).trans p.Kreg,?_,?_,?_,?_,t53⟩
    · rw [stable 81 (by decide) (by decide)]; exact p.previous
    · rw [t50]; exact p.coeff.trans (Nat.le_add_right ..)
    · rw [t52]; exact p.signal.trans (Nat.le_add_right ..)
    · rw [ti 51 (by decide) (by decide),ti 50 (by decide) (by decide),bp.coeffI]
  refine ⟨t,?_,pt,⟨by simpa using t50,t52,fun j lim h=>stable j lim (by omega),bm.reals,bm.samples,bm.coins,bm.output⟩,
    stable 57 (by decide) (by decide),?_⟩
  · convert (assignmentsExec xs tape load s).seq (hb.seq (assignmentsExec xs tape advance b)) using 1
    change _=8*4+(_+8*4); omega
  · simpa [MachineTensorRow.term,term,cell,atCell,ai,show a.ints 54=s.ints 81 from rfl] using val

theorem runColumn {d n} (xs : List Bool) (tape : Tape d n) (K m : ℕ) (s : State) (p : Layout s K)
    (count : s.ints 57=m) :
    ∃ t, Executes xs tape column s t (((cost+88)*K+96)*m+8) ∧ Layout t K ∧ Moved s t K m ∧
      t.ints 57=0 ∧ atCell t 0=atCell s 0+∑ i : Fin m, term s K i := by
  induction m generalizing s with
  | zero =>
    exact ⟨s,.untilDone (g:=.zero 57) (s:=s) count,p,
      ⟨by simp,by simp,fun _ _ _=>rfl,fun _ _=>rfl,rfl,rfl,rfl⟩,count,by simp⟩
  | succ m ih =>
    let a := setI s 57 m
    have ai (j : ℕ) (h : j≠57) : a.ints j=s.ints j := by simp [a,setI,write,h]
    have ap : Layout a K := by cases p; constructor <;> simpa [ai]
    have dec_ : Executes xs tape (.prim (.dec 57) rfl) s a 8 := by
      apply Executes.prim; simp [a,Machine.step,place,setI,count]
    obtain ⟨b,step,bp,bm,b57,vb⟩ := runStep xs tape a K ap
    obtain ⟨t,tail,tp,tm,t57,vt⟩ := ih b bp (by simpa [a,setI,write] using b57)
    have b50 : b.ints 50=s.ints 50+2*K := by simpa [ai] using bm.coefficients
    have b52 : b.ints 52=s.ints 52+2 := by simpa [ai] using bm.signals
    have b81 : b.ints 81=s.ints 81 := (bm.regs _ (by decide) (by decide)).trans (ai _ (by decide))
    have nz : ¬(Guard.zero 57).holds s := by change s.ints 57≠0; omega
    refine ⟨t,?_,tp,⟨by rw [tm.coefficients,b50,Nat.succ_mul m K]; omega,by rw [tm.signals,b52]; omega,?_,?_,
      tm.samples.trans bm.samples,tm.coins.trans bm.coins,tm.output.trans bm.output⟩,t57,?_⟩
    · convert Executes.untilIter nz (dec_.seq step) tail using 1; ring
    · intro j hj out
      exact (tm.regs j hj out).trans ((bm.regs j hj out).trans (ai j (by omega)))
    · intro j hj; exact (tm.reals j hj).trans (bm.reals j hj)
    · have h50 := p.coeff
      have h52 := p.signal
      have h81 := p.previous
      have shifted (i : Fin m) : term b K i=term s K i.succ := by
        unfold term
        apply Finset.sum_congr rfl
        intro j _
        unfold cell
        rw [b50,b52,b81,bm.cell _ (by omega),bm.cell _ (by omega),bm.cell _ (by omega)]
        change atCell s _*(atCell s _*atCell s _)=_
        simp +arith [Nat.succ_mul]
      rw [vt,vb,Fin.sum_univ_succ,Finset.sum_congr rfl (fun i _=>shifted i)]
      simp [a,setI,write,term,cell,atCell,add_assoc]

end SeparatedGMM.MachineTensorColumn
