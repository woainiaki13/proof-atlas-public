import SeparatedGMM.MachineGroupGraphDecision

/-! Write the binary result into the next adjacency cell and advance by one
sample row for the next comparison. -/
noncomputable section
namespace SeparatedGMM.MachineGroupGraph
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch

def emitFlag := Stmt.branch (.zero 37) (.prim (.literal 1422 0) rfl) (.prim (.literal 1422 1) rfl)
def cell := Stmt.seq decision (.seq emitFlag (.seq (MachineNatural.add 1421 1200 1447) (.prim (.inc 1422) rfl)))
def cellCap {d X} (M : Model d X) := pairCap M+32*d+96

def mark {d X T} (M : Model d X) (Y : Fin T → Point d) (i j : Fin T) : ℝ :=
  if tested M Y i j then 1 else 0

abbrev fixedCell (z : ℕ) := fixedDecision z ∧ z≠1421 ∧ z≠1422 ∧ z≠1447

structure CellFrame {d X T} {M : Model d X} (s t : State) (L : Layout M T) : Prop extends MachineBasinNearest.IO s t where
  ints : ∀ z,fixedCell z → t.ints z=s.ints z
  mem : ∀ z,30≤z → z<L.signal → z≠s.ints 1422 → t.reals z=s.reals z

private theorem emitExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (b : Bool)
    (flag : s.ints 37=b.toNat) :
    ∃ c, Executes xs tape emitFlag s (setR s 1422 (if b then 1 else 0)) c ∧ c≤24 := by
  cases b with
  | false =>
    have lit : Executes xs tape (.prim (.literal 1422 0) rfl) s (setR s 1422 0) 8 := by
      apply Executes.prim; simp [step,place,setR]
    exact ⟨_,Executes.yes (g:=.zero 37) flag lit,by decide⟩
  | true =>
    have lit : Executes xs tape (.prim (.literal 1422 1) rfl) s (setR s 1422 1) 8 := by
      apply Executes.prim; simp [step,place,setR]
    exact ⟨_,Executes.no (g:=.zero 37) (by change s.ints 37≠0; rw [flag]; decide) lit,by decide⟩

theorem cellExec {d X T n} (xs : List Bool) (tape : Tape d n) (s : State)
    (M : Model d X) (L : Layout M T) (Y : Fin T → Point d) (i j : Fin T)
    (reg : Registers L s) (bank : Bank L Y s) (aa : s.ints 1420=L.panel+i.val*d)
    (bb : s.ints 1421=L.panel+j.val*d) (before : s.ints 1427=i.val-j.val)
    (after : s.ints 1428=if i.val < j.val then 1 else 0) :
    ∃ t c, Executes xs tape cell s t c ∧ c≤cellCap M ∧ t.reals (s.ints 1422)=mark M Y i j ∧
      t.ints 1421=s.ints 1421+d ∧ t.ints 1422=s.ints 1422+1 ∧
      t.ints 1427=i.val-(j.val+1) ∧ t.ints 1428=(if i.val < j.val+1 then 1 else 0) ∧ CellFrame s t L := by
  obtain ⟨a,c,ea,bd,av,ab,af,fa⟩ := decisionExec xs tape s M L Y i j reg bank aa bb before after
  let b := setR a 1422 (mark M Y i j)
  obtain ⟨f,eb,bf⟩ := emitExec xs tape a (tested M Y i j) av
  obtain ⟨v,ev,vr,vi,vd⟩ := MachineNatural.addExec xs tape 1421 1200 1447 b (by decide)
  let t := setI v 1422 (v.ints 1422+1)
  have et : Executes xs tape (.prim (.inc 1422) rfl) v t 8 := .prim rfl
  have bi (z : ℕ) (hz : fixedDecision z) : b.ints z=s.ints z := fa.ints z hz
  have bp : a.ints 1422=s.ints 1422 := fa.ints _ (by decide)
  have dim : b.ints 1200=d := (bi _ (by decide)).trans reg.dim
  rw [dim] at ev vr
  refine ⟨t,_,ea.seq (eb.seq (ev.seq et)),?_,?_,?_,?_,?_,?_,⟨⟨vd.2.2.1.trans fa.samples,
    vd.2.2.2.1.trans fa.coins,vd.2.2.2.2.trans fa.output,vd.2.1.trans fa.inputPos⟩,?_,?_⟩⟩
  · unfold cellCap; omega
  · change v.reals _=_
    rw [vd.1]; simp [b,setR,write,bp]
  · simp [t,setI,write,vr,bi _ (by decide : fixedDecision 1421)]
  · simp [t,setI,write,vi 1422 (by decide) (by decide),bi _ (by decide : fixedDecision 1422)]
  · simp [t,setI,write,vi 1427 (by decide) (by decide),b,setR,ab]
  · simp [t,setI,write,vi 1428 (by decide) (by decide),b,setR,af]
  · intro z hz
    simp [t,setI,write,hz.2.2.1,vi z hz.2.2.2 hz.2.1,bi z hz.1]
  · intro z lo hi ne
    change v.reals z=_
    rw [vd.1]; simp [b,setR,write,bp,ne,fa.mem _ lo hi]

end SeparatedGMM.MachineGroupGraph
