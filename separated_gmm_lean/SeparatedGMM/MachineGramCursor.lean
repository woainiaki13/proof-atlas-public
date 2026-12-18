import SeparatedGMM.MachineGramObservation
import SeparatedGMM.MachineBoundedLoop

/-! Read one optional-view discriminant and advance to the next fixed-width
pair of view buffers without peeking at any Gaussian component label. -/
noncomputable section
namespace SeparatedGMM.MachineGramCursor
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch
def tag := Stmt.seq (.prim (.iconst 50 0) rfl) (.seq (.prim (.literal 50 0) rfl)
  (.branch (.le 35 50) (.prim (.iconst 37 0) rfl) (.prim (.iconst 37 1) rfl)))
def flag {r} (v : TrainingViews.View r) : ℝ := if v.isSome then 1 else 0

theorem tagExec {d n r} (xs : List Bool) (tape : Tape d n) (s : State) (T : ℕ) (row : TrainingViews.View r)
    (ptr : s.ints 35=T) (lo : 30≤T) (rv : s.reals T=flag row) :
    ∃ t c, Executes xs tape tag s t c ∧ c≤40 ∧ t.ints 37=row.isSome.toNat ∧
      (∀ j,j<50 → j≠37 → t.ints j=s.ints j) ∧ (∀ j,30≤j → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let a := setI s 50 0
  let b := setR a 50 0
  have ra : Executes xs tape (.prim (.iconst 50 0) rfl) s a 8 := .prim rfl
  have rb : Executes xs tape (.prim (.literal 50 0) rfl) a b 8 := by apply Executes.prim; simp [Machine.step,place,b,setR]
  have test : (Guard.le 35 50).holds b ↔ flag row≤0 := by simp [Guard.holds,b,a,setI,setR,write,ptr,show T≠0 by omega,rv]
  let t := setI b 37 row.isSome.toNat
  have init : ∃ c,Executes xs tape (.branch (.le 35 50) (.prim (.iconst 37 0) rfl) (.prim (.iconst 37 1) rfl)) b t c ∧ c≤24 := by
    cases row with
    | none=>exact ⟨_,Executes.yes (test.mpr (by simp [flag])) (.prim rfl),by norm_num [Instr.charge]⟩
    | some p=>exact ⟨_,Executes.no (test.not.mpr (by norm_num [flag])) (.prim rfl),by norm_num [Instr.charge]⟩
  obtain ⟨c,step,cb⟩ := init
  exact ⟨t,_,ra.seq (rb.seq step),by omega,by simp [t,setI,write],fun j hj ne=>by simp [t,b,a,setR,setI,write,ne,show j≠50 by omega],
    fun j hj=>by simp [t,b,a,setR,setI,write,show j≠0 by omega],rfl,rfl,rfl⟩

def advance := Stmt.seq (MachineNatural.add 26 34 39) (.seq (MachineNatural.add 27 34 39) (inc 35))
theorem advanceExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (width : ℕ) (cnt : s.ints 34=width) :
    ∃ t, Executes xs tape advance s t (64*width+40) ∧ t.ints 26=s.ints 26+width ∧ t.ints 27=s.ints 27+width ∧
      t.ints 35=s.ints 35+1 ∧ (∀ j,j≠26 → j≠27 → j≠35 → j≠39 → t.ints j=s.ints j) ∧ MachineNatural.SameData s t := by
  obtain ⟨a,ha,va,ai,ad⟩ := MachineNatural.addExec xs tape 26 34 39 s (by decide)
  have a34 := (ai 34 (by decide) (by decide)).trans cnt
  obtain ⟨b,hb,vb,bi,bd⟩ := MachineNatural.addExec xs tape 27 34 39 a (by decide)
  let t := setI b 35 (b.ints 35+1)
  have inc_ : Executes xs tape (inc 35) b t 8 := .prim rfl
  rw [cnt] at ha va; rw [a34] at hb vb
  refine ⟨t,?_,?_,?_,?_,?_,ad.trans bd⟩
  · convert ha.seq (hb.seq inc_) using 1; omega
  · simp [t,setI,write,bi 26 (by decide) (by decide),va]
  · simp [t,setI,write,vb,ai 27 (by decide) (by decide)]
  · simp [t,setI,write,bi 35 (by decide) (by decide),ai 35 (by decide) (by decide)]
  · intro j a b c d; simp [t,setI,write,c,bi j d b,ai j d a]

end SeparatedGMM.MachineGramCursor
