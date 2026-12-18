import SeparatedGMM.MachineTensorNetwork

/-! Score the learned complex coordinate vector from its interleaved real
registers. The reduction uses only real addition and multiplication. -/
noncomputable section
namespace SeparatedGMM.MachineTensorNorm
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineScalar MachineGaussianBatch
  MachineTensorRow

def inputs : Fin 3 → ℕ := ![50,51,60]
def formula : Expr 3 := .bin .add (.var 2) (.bin .add (.bin .mul (.var 0) (.var 0)) (.bin .mul (.var 1) (.var 1)))
def advance : List Assignment := [.inc 50,.inc 50,.inc 51,.inc 51]
def step := Stmt.seq (MachineScalar.compile inputs 100 2 formula) (.seq (.prim (.copy 60 100) rfl) (assignments advance))
def sumCode := countdown 56 step
def prep : List Assignment := [.copy 56 80,.copy 50 81,.copy 51 81,.inc 51,.const 60 0]
def code := Stmt.seq (assignments prep) (.seq (.prim (.literal 60 0) rfl) sumCode)
def stepCost := formula.cost+40

theorem stepExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (a : ℕ)
    (lo : 30≤a) (ar : s.ints 50=a) (ai : s.ints 51=a+1) (az : s.ints 60=0) :
    ∃ t, Executes xs tape step s t stepCost ∧ t.reals 0=s.reals 0+‖atCell s a‖^2 ∧
      t.ints 50=a+2 ∧ t.ints 51=(a+2)+1 ∧
      (∀ j, j<100 → j≠50 → j≠51 → t.ints j=s.ints j) ∧ (∀ j, 30≤j → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  have span : formula.width≤16 := by decide
  have low (i : Fin 3) : inputs i<100 := by fin_cases i <;> decide
  have space (i : Fin 3) : outside 2 formula.width (s.ints (inputs i)) := by
    fin_cases i <;> simp [inputs,outside,ar,ai,az] <;> omega
  obtain ⟨u,hu,f⟩ := MachineScalar.compileExec xs tape inputs (fun i=>realReg s (inputs i)) formula 100 2 s
    (fun i=>Or.inl (low i)) space (fun _=>rfl)
  let b := setR u 60 (realReg u 100)
  let t := assigned b advance
  have hb : Executes xs tape (.prim (.copy 60 100) rfl) u b 8 := .prim rfl
  have ui (j : ℕ) (hj : j<100) := f.ints j (Or.inl hj)
  have u60 := (ui 60 (by decide)).trans az
  have norm : (formula.eval (fun i=>realReg s (inputs i)))=s.reals 0+‖atCell s a‖^2 := by
    simp [formula,Expr.eval,Bin.val,inputs,realReg,ar,ai,az,Complex.sq_norm,Complex.normSq_apply,atCell]
  refine ⟨t,hu.seq (hb.seq (assignmentsExec xs tape advance b)),?_,?_,?_,?_,?_,f.samples,f.coins,f.output⟩
  · change write u.reals (u.ints 60) _ 0=_
    simp [write,realReg,u60,f.points,f.value]
    exact norm
  · simp [t,b,setR,assigned,advance,Assignment.act,setI,write,ui,ar]
  · simp [t,b,setR,assigned,advance,Assignment.act,setI,write,ui,ai]
  · intro j hj h50 h51
    simp [t,b,setR,assigned,advance,Assignment.act,setI,write,h50,h51,ui j hj]
  · intro j hj
    change write u.reals (u.ints 60) _ j=_
    rw [u60,write,if_neg (show j≠0 by omega)]
    exact f.reals j (Or.inr (by omega))

theorem runSum {d n} (xs : List Bool) (tape : Tape d n) (m a : ℕ) (s : State)
    (cnt : s.ints 56=m) (lo : 30≤a) (ar : s.ints 50=a) (ai : s.ints 51=a+1) (az : s.ints 60=0) :
    ∃ t, Executes xs tape sumCode s t ((stepCost+24)*m+8) ∧ t.reals 0=s.reals 0+∑ i : Fin m, ‖cell s a i‖^2 ∧
      (∀ j, j<100 → j≠50 → j≠51 → j≠56 → t.ints j=s.ints j) ∧ (∀ j, 30≤j → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  induction m generalizing a s with
  | zero => exact ⟨s,.untilDone (s:=s) (g:=.zero 56) cnt,by simp,fun _ _ _ _ _=>rfl,fun _ _=>rfl,rfl,rfl,rfl⟩
  | succ m ih =>
    let b := setI s 56 m
    have bi (i : ℕ) (hi : i≠56) : b.ints i=s.ints i := by simp [b,setI,write,hi]
    have dec_ : Executes xs tape (.prim (.dec 56) rfl) s b 8 := by apply Executes.prim; simp [Machine.step,place,b,setI,cnt]
    obtain ⟨u,run,val,ur,ui,regs,reals,us,uc,uo⟩ := stepExec xs tape b a lo
      ((bi 50 (by decide)).trans ar) ((bi 51 (by decide)).trans ai) ((bi 60 (by decide)).trans az)
    have um : u.ints 56=m := by simpa [b,setI,write] using regs 56 (by decide) (by decide) (by decide)
    have uz : u.ints 60=0 := (regs 60 (by decide) (by decide) (by decide)).trans ((bi 60 (by decide)).trans az)
    obtain ⟨t,tail,tv,ti,tr,ts,tc,to_⟩ := ih (a+2) u um (by omega) ur ui uz
    have nz : ¬(Guard.zero 56).holds s := by change s.ints 56≠0; omega
    refine ⟨t,?_,?_,fun j hi h50 h51 h56=>(ti j hi h50 h51 h56).trans ((regs j hi h50 h51).trans (bi j h56)),
      fun j hj=>(tr j hj).trans (reals j hj),ts.trans us,tc.trans uc,to_.trans uo⟩
    · convert Executes.untilIter nz (dec_.seq run) tail using 1; ring
    · have shift (i : Fin m) : cell u (a+2) i=cell s a i.succ := by
        unfold cell atCell
        rw [reals _ (by omega),reals _ (by omega)]
        simp +arith [b,setI]
      rw [tv,val,Fin.sum_univ_succ,Finset.sum_congr rfl (fun i _=>congrArg (fun z : ℂ=>‖z‖^2) (shift i))]
      simp [b,setI,cell,atCell,add_assoc]

theorem scoreExec {d n K} (xs : List Bool) (tape : Tape d n) (s : State) (P : ℕ)
    (ptr : s.ints 81=P) (count : s.ints 80=K) (lo : 30≤P) :
    ∃ t, Executes xs tape code s t ((stepCost+24)*K+56) ∧ t.reals 0=∑ i : Fin K, ‖cell s P i‖^2 ∧
      (∀ j, 30≤j → t.reals j=s.reals j) ∧ t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let a := assigned s prep
  let b := setR a 60 0
  have zero : Executes xs tape (.prim (.literal 60 0) rfl) a b 8 := by apply Executes.prim; simp [Machine.step,place,b,setR]
  obtain ⟨t,run,val,_,fr,ts,tc,to_⟩ := runSum xs tape K P b count lo ptr (by change s.ints 81+1=P+1; rw [ptr]) rfl
  have br (i : ℕ) (h : 30 ≤ i) : b.reals i=s.reals i := by
    change write s.reals 0 0 i=s.reals i
    simp [write,show i≠0 by omega]
  have same (i : Fin K) : cell b P i=cell s P i := by simp [cell,atCell,br (P+2*i) (by omega),br (P+2*i+1) (by omega)]
  refine ⟨t,?_,?_,fun j h=>(fr j h).trans (br j h),ts,tc,to_⟩
  · convert (assignmentsExec xs tape prep s).seq (zero.seq run) using 1
    change _=8*5+(8+_); omega
  · have z : b.reals 0=0 := by change write s.reals 0 0 0=0; simp [write]
    simpa [same,z] using val

end SeparatedGMM.MachineTensorNorm
