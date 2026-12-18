import SeparatedGMM.MachineGroupGraphPair

/-! The sampling order fixes the first argument of the observable test. A
countdown tracks how many column indices precede the row index, then a flag
marks the diagonal and the remaining columns follow in increasing order. -/
noncomputable section
namespace SeparatedGMM.MachineGroupGraph
open Machine MachineCompiler MachineInput MachineSigns MachineGaussianBatch

def call (reverse : Bool) := Stmt.seq (assignments
  (if reverse then [.copy 1432 1421,.copy 1433 1420] else [.copy 1432 1420,.copy 1433 1421])) pair
def diagonal := assignments [.const 37 0,.const 1428 1]
def decision := Stmt.branch (.zero 1427) (.branch (.zero 1428) diagonal (call false))
  (.seq (.prim (.dec 1427) rfl) (call true))

def tested {d X T} (M : Model d X) (Y : Fin T → Point d) (i j : Fin T) : Bool :=
  if i=j then false else M.test (Y (min i j),Y (max i j))

abbrev fixedDecision (z : ℕ) := fixedPair z ∧ z≠1432 ∧ z≠1433 ∧ z≠1427 ∧ z≠1428

structure DecisionFrame {d X T} {M : Model d X} (s t : State) (L : Layout M T) : Prop extends MachineBasinNearest.IO s t where
  ints : ∀ j, fixedDecision j → t.ints j=s.ints j
  mem : ∀ j, 30≤j → j<L.signal → t.reals j=s.reals j

private theorem callExec {d X T n} (xs : List Bool) (tape : Tape d n) (s : State)
    (M : Model d X) (L : Layout M T) (Y : Fin T → Point d) (i j : Fin T) (rev : Bool)
    (reg : Registers L s) (h : Bank L Y s) (aa : s.ints 1420=L.panel+i.val*d)
    (bb : s.ints 1421=L.panel+j.val*d) : ∃ t c, Executes xs tape (call rev) s t c ∧ c≤16+pairCap M ∧
      t.ints 37=(if rev then M.test (Y j,Y i) else M.test (Y i,Y j)).toNat ∧
      (∀ z,fixedPair z → z≠1432 → z≠1433 → t.ints z=s.ints z) ∧
      (∀ z,30≤z → z<L.signal → t.reals z=s.reals z) ∧ MachineBasinNearest.IO s t := by
  let ops : List Assignment := if rev then [.copy 1432 1421,.copy 1433 1420] else [.copy 1432 1420,.copy 1433 1421]
  let a := assigned s ops
  have ri (z : ℕ) (n1 : z≠1432) (n2 : z≠1433) : a.ints z=s.ints z := by
    cases rev <;> simp [a,ops,assigned,Assignment.act,setI,write,n1,n2]
  have regA := reg.transfer (fun z hz=>ri z (by omega) (by omega))
  have bankA : Bank L Y a := h.transfer (by intro z lo hi; cases rev <;> rfl)
  let lo := if rev then j else i
  let hi := if rev then i else j
  have al : a.ints 1432=L.panel+lo.val*d := by cases rev <;> simp_all [a,ops,lo,assigned,Assignment.act,setI,write]
  have ah : a.ints 1433=L.panel+hi.val*d := by cases rev <;> simp_all [a,ops,hi,assigned,Assignment.act,setI,write]
  obtain ⟨t,c,run,bd,flag,fr⟩ := pairExec xs tape a M L Y lo hi regA bankA al ah
  have len : ops.length=2 := by cases rev <;> rfl
  refine ⟨t,_,(assignmentsExec xs tape ops s).seq run,by rw [len]; omega,?_,
    fun z hz z1 z2=>(fr.ints z hz).trans (ri z z1 z2),?_,?_⟩
  · cases rev <;> exact flag
  · intro z zl zh
    rw [fr.mem z zl zh]; cases rev <;> rfl
  · have same : MachineBasinNearest.IO s a := by cases rev <;> exact ⟨rfl,rfl,rfl,rfl⟩
    exact same.trans fr.toIO

theorem decisionExec {d X T n} (xs : List Bool) (tape : Tape d n) (s : State)
    (M : Model d X) (L : Layout M T) (Y : Fin T → Point d) (i j : Fin T)
    (reg : Registers L s) (bank : Bank L Y s) (aa : s.ints 1420=L.panel+i.val*d)
    (bb : s.ints 1421=L.panel+j.val*d) (before : s.ints 1427=i.val-j.val)
    (after : s.ints 1428=if i.val < j.val then 1 else 0) :
    ∃ t c, Executes xs tape decision s t c ∧ c≤pairCap M+48 ∧ t.ints 37=(tested M Y i j).toNat ∧
      t.ints 1427=i.val-(j.val+1) ∧ t.ints 1428=(if i.val < j.val+1 then 1 else 0) ∧ DecisionFrame s t L := by
  rcases lt_trichotomy j i with lt|eq|gt
  · have earlier : j.val < i.val := lt
    have test : ¬(Guard.zero 1427).holds s := by change s.ints 1427≠0; omega
    let a := setI s 1427 (s.ints 1427-1)
    have ai (z : ℕ) (ne : z≠1427) : a.ints z=s.ints z := by simp [a,setI,write,ne]
    obtain ⟨t,c,ex,bd,val,ti,tm,io⟩ := callExec xs tape a M L Y i j true
      (reg.transfer (fun z hz=>ai z (by omega))) (bank.transfer (fun _ _ _=>rfl)) aa bb
    have dec_ : Executes xs tape (.prim (.dec 1427) rfl) s a 8 := .prim rfl
    refine ⟨t,_,Executes.no test (dec_.seq ex),by omega,?_,?_,?_,⟨⟨io.samples,io.coins,io.output,io.inputPos⟩,
      fun z hz=>(ti z hz.1 hz.2.1 hz.2.2.1).trans (ai z hz.2.2.2.1),tm⟩⟩
    · simpa [tested,lt.ne',min_eq_right lt.le,max_eq_left lt.le] using val
    · rw [ti _ (by decide) (by decide) (by decide)]; simp [a,setI,write,before]; omega
    · rw [ti _ (by decide) (by decide) (by decide),ai _ (by decide),after]; simp [show ¬i.val < j.val by omega,
        show ¬i.val < j.val+1 by omega]
  · subst j
    have first : (Guard.zero 1427).holds s := by simpa [Guard.holds] using before
    have second : (Guard.zero 1428).holds s := by simpa [Guard.holds] using after
    let ops : List Assignment := [.const 37 0,.const 1428 1]
    let t := assigned s ops
    refine ⟨t,_,Executes.yes first (Executes.yes second (assignmentsExec xs tape ops s)),by change 8+(8+16)≤_; omega,
      by simp [t,ops,tested,assigned,Assignment.act,setI,write],?_,by simp [t,ops,assigned,Assignment.act,setI,write],
      ⟨⟨rfl,rfl,rfl,rfl⟩,?_,fun _ _ _=>rfl⟩⟩
    · simp [t,ops,assigned,Assignment.act,setI,write,before]
    · intro z hz
      have n1 : z≠37 := by rcases hz.1 with a|a <;> omega
      simp [t,ops,assigned,Assignment.act,setI,write,n1,hz.2.2.2.2]
  · have later : i.val < j.val := gt
    have first : (Guard.zero 1427).holds s := by change s.ints 1427=0; omega
    have second : ¬(Guard.zero 1428).holds s := by change s.ints 1428≠0; rw [after,if_pos later]; decide
    obtain ⟨t,c,ex,bd,val,ti,tm,io⟩ := callExec xs tape s M L Y i j false reg bank aa bb
    refine ⟨t,_,Executes.yes first (Executes.no second ex),by omega,?_,?_,?_,
      ⟨io,fun z hz=>ti z hz.1 hz.2.1 hz.2.2.1,tm⟩⟩
    · simpa [tested,gt.ne,min_eq_left gt.le,max_eq_right gt.le] using val
    · rw [ti _ (by decide) (by decide) (by decide),before]; omega
    · rw [ti _ (by decide) (by decide) (by decide),after,if_pos later,if_pos (by omega)]

end SeparatedGMM.MachineGroupGraph
