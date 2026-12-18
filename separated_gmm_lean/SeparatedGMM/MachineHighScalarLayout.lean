import SeparatedGMM.MachineBandSeed

/-! Persistent scalar cells start at the first free address beyond the
rotated high-data bank. The unrotated/projected pointer is kept alongside. -/
namespace SeparatedGMM.MachineHighScalarLayout
open Machine MachineCompiler MachineInput MachineNatural MachineSchedule MachinePublicTape MachineGaussianBatch

def marker : Expr 1247 := .plus (.var 1246) (.times (.var 1245) (.var 1240))
def table : List (Expr 1247) := (List.range 16).map (fun i => if i=3 then .var 1244 else .plus marker (.nat i))
def move : List Assignment := (List.range 16).map (fun i => .copy (1070+i) (1280+i))
def code := Stmt.seq (compileList 1280 table) (assignments move)
def layout (s : State) (base unrot : ℕ) :=
  ∀ i<16,s.ints (1070+i)=(if i=3 then unrot else base+i)

private theorem assignedIndex {n : ℕ} (ds src : ℕ) (h : ds+n≤src) (s : State) :
  let cmd := fun j => Assignment.copy (ds+j) (src+j)
  let t := assigned s ((List.range n).map cmd)
  (∀ i<n,t.ints (ds+i)=s.ints (src+i)) ∧ (∀ i,i<ds ∨ ds+n ≤ i →t.ints i=s.ints i) := by
  induction n with
  | zero => exact ⟨fun _ z=>(Nat.not_lt_zero _ z).elim,fun _ _=>rfl⟩
  | succ n ih =>
    intro cmd t
    let a := assigned s ((List.range n).map cmd)
    have prev := ih (by omega)
    have eq : t=setI a (ds+n) (a.ints (src+n)) := by
      dsimp only [t,assigned];rw [List.range_succ,List.map_append,List.foldl_append];rfl
    rw [eq]
    constructor
    · intro i hi
      by_cases last : i=n
      · subst i;simp [setI,write,prev.2 (src+n) (by omega),a,cmd] 
      · rw [show (setI a (ds+n) (a.ints (src+n))).ints (ds+i)=a.ints (ds+i) by simp [setI,write,last]]
        exact prev.1 i (by omega)
    · intro i outside
      rw [show (setI a (ds+n) (a.ints (src+n))).ints i=a.ints i by simp [setI,write,show i≠ds+n by omega]]
      exact prev.2 i (by omega)

theorem execute {d n} (xs : List Bool) (tape : Tape d n) (s : State) :
    let base := s.ints 1246+s.ints 1245*s.ints 1240
    ∃ t, Executes xs tape code s t ((costList table).eval (fun i=>s.ints i)+128) ∧ layout t base (s.ints 1244) ∧
      (∀ j,j<1070 ∨ (1085<j ∧ j<1280) → t.ints j=s.ints j) ∧ SameData s t := by
  intro base
  obtain ⟨u,eu,vals,ui,ud⟩ := compileListExec xs tape table 1280 (by decide) (fun i => s.ints i) s (fun _=>rfl)
  let t := assigned u move
  have et := assignmentsExec xs tape move u
  have word := assignedIndex (n:=16) 1070 1280 (by decide) u
  refine ⟨t,eu.seq et,?_,fun j hj => (word.2 j (by omega)).trans (ui j (by omega)),ud.trans (MachineGaussianBatch.assignedData move u)⟩
  intro i hi
  have w : t.ints (1070+i)=u.ints (1280+i) := word.1 i hi
  rw [w]
  have idx : i<table.length := by simpa [table] using hi
  have val := vals ⟨i,idx⟩
  by_cases special : i=3
  · simp [table,special,Expr.eval] at val; simpa [special] using val
  · simpa [table,special,marker,Expr.eval,base] using val

end SeparatedGMM.MachineHighScalarLayout
