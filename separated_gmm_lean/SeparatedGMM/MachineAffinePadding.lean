import SeparatedGMM.MachineAffineObserved

/-! Pad the two independent random streams to the same public block boundaries
after generating the Gaussian sketch. Only discarded observations overwrite the
scratch row beginning after the sketch. -/
namespace SeparatedGMM.MachineAffinePadding
open Machine MachineCompiler MachineInput MachineOutput MachineSamples MachineAffineSchedule MachineSchedule MachinePublicTape
open MachineNormalProgram MachineNatural MachineAffineTranspose TapeLayout

def skipObs := countdown 208 (.prim (.sample 210) rfl)
def skipBits := countdown 209 (.prim (.coin 211) rfl)

theorem obsExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (m : ℕ)
    (h : s.ints 208=m) (cap : s.samples+m≤n) :
    ∃ t, Executes xs tape skipObs s t ((32+4*d)*m+8) ∧ t.samples=s.samples+m ∧
      (∀ j, j<s.ints 210 → t.reals j=s.reals j) ∧
      (∀ j, j≠208 → t.ints j=s.ints j) ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev ∧ t.inputPos=s.inputPos := by
  induction m generalizing s with
  | zero => exact ⟨s,.untilDone (s:=s) (g:=.zero 208) h,rfl,fun _ _=>rfl,fun _ _=>rfl,rfl,rfl,rfl⟩
  | succ m ih =>
    let a := setI s 208 m
    have ha : Executes xs tape (.prim (.dec 208) rfl) s a 8 := by apply Executes.prim; simp [a,step,place,setI,h]
    have avail : a.samples<n := by change s.samples<n; omega
    let b := load tape a 210 avail
    have hb := loadExec xs tape a 210 avail
    have bs : b.samples=s.samples+1 := rfl
    obtain ⟨t,ht,ts,tr,ti,bc,bo,bp⟩ := ih b (by simp [b,load,a,setI,write]) (by omega)
    have nz : ¬(Guard.zero 208).holds s := by change s.ints 208≠0; omega
    refine ⟨t,?_,by omega,?_,?_,bc,bo,bp⟩
    · convert Executes.untilIter nz (ha.seq hb) ht using 1; ring
    · intro j hj
      rw [tr j hj]
      simp [b,load,a,setI,write,not_le_of_gt hj]
    · intro j hj; simp [ti j hj,b,load,a,setI,write,hj]

theorem bitsExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (m : ℕ)
    (h : s.ints 209=m) (cap : s.coins+m≤n) :
    ∃ t, Executes xs tape skipBits s t (32*m+8) ∧ t.coins=s.coins+m ∧ t.reals=s.reals ∧
      (∀ j, j≠209 → j≠211 → t.ints j=s.ints j) ∧ t.samples=s.samples ∧ t.outputRev=s.outputRev ∧ t.inputPos=s.inputPos := by
  induction m generalizing s with
  | zero => exact ⟨s,.untilDone (s:=s) (g:=.zero 209) h,rfl,rfl,fun _ _ _=>rfl,rfl,rfl,rfl⟩
  | succ m ih =>
    let a := setI s 209 m
    have ha : Executes xs tape (.prim (.dec 209) rfl) s a 8 := by apply Executes.prim; simp [a,step,place,setI,h]
    have avail : a.coins<n := by change s.coins<n; omega
    let bit := tape.bits ⟨a.coins,avail⟩
    let b := {setI a 211 (if bit then 1 else 0) with coins:=a.coins+1}
    have hb : Executes xs tape (.prim (.coin 211) rfl) a b 8 := by
      apply Executes.prim; simp [b,setI,step,place,avail,bit]
    have bc : b.coins=s.coins+1 := rfl
    obtain ⟨t,ht,tc,tr,ti,bs,bo,bp⟩ := ih b (by simp [b,a,setI,write]) (by omega)
    have nz : ¬(Guard.zero 209).holds s := by change s.ints 209≠0; omega
    refine ⟨t,?_,by omega,tr,?_,bs,bo,bp⟩
    · convert Executes.untilIter nz (ha.seq hb) ht using 1; omega
    · intro j hj hk; simp [ti j hj hk,b,a,setI,write,hj,hk]

def Q : Expr 5 := .times (.var 0) (.var 1)
def table (A : ℕ) : List (Expr 5) := [bitsPoly A Q,.plus (obsPoly Q) batchCount,.plus (.nat 32) Q]
def pad (A : ℕ) := Stmt.seq (compileList 208 (table A)) (.seq skipObs skipBits)
def padCost (A : ℕ) : Expr 5 := .plus (costList (table A)) (.plus (.plus (.times (.plus (.nat 32) (.times (.nat 4) (.var 0))) (bitsPoly A Q)) (.nat 8))
  (.plus (.times (.nat 32) (.plus (obsPoly Q) batchCount)) (.nat 8)))

theorem padExec {d n} (xs : List Bool) (tape : Tape d n) (A : ℕ) (s : State) (x : Fin 5 → ℕ)
    (regs : ∀ j : Fin 5, s.ints j=x j) (dim : x 0=d)
    (sc : s.samples=(obsPoly Q).eval x) (bc : s.coins=(bitsPoly A Q).eval x)
    (cap : (obsPoly Q).eval x+(bitsPoly A Q).eval x+batchCount.eval x≤n) :
    ∃ t, Executes xs tape (pad A) s t ((padCost A).eval x) ∧
      t.samples=(obsPoly Q).eval x+(bitsPoly A Q).eval x ∧
      t.coins=(obsPoly Q).eval x+(bitsPoly A Q).eval x+batchCount.eval x ∧
      (∀ j, j<base d (x 1) → t.reals j=s.reals j) ∧
      (∀ j : Fin 5, t.ints j=x j) ∧ t.outputRev=s.outputRev ∧ t.inputPos=s.inputPos := by
  obtain ⟨a,ha,val,ai,dat⟩ := compileListExec xs tape (table A) 208 (by decide) x s regs
  have obsCt : a.ints 208=(bitsPoly A Q).eval x := val (0 : Fin 3)
  have bitsCt : a.ints 209=(obsPoly Q).eval x+batchCount.eval x := val (1 : Fin 3)
  have pointer : a.ints 210=base d (x 1) := by simpa [table,base,Q,Expr.eval,dim] using val (2 : Fin 3)
  have as_ := dat.2.2.1.trans sc
  have ac := dat.2.2.2.1.trans bc
  obtain ⟨b,hb,bs,br,bi,bcoin,bo,bp⟩ := obsExec xs tape a _ obsCt (by omega)
  obtain ⟨t,ht,tc,tr,ti,ts,out,pos⟩ := bitsExec xs tape b _ ((bi 209 (by decide)).trans bitsCt) (by omega)
  refine ⟨t,?_,by omega,by omega,?_,fun j=>(ti j (by omega) (by omega)).trans ((bi j (by omega)).trans
    ((ai j (by omega)).trans (regs j))),out.trans (bo.trans dat.2.2.2.2),pos.trans (bp.trans dat.2.1)⟩
  · simpa only [pad,padCost,Expr.eval,dim] using ha.seq (hb.seq ht)
  · intro j hj
    rw [tr,br j (by rwa [pointer]),dat.1]

end SeparatedGMM.MachineAffinePadding
