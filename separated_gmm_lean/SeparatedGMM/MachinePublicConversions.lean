import SeparatedGMM.MachineCast
import SeparatedGMM.MachineUpperFrame

/-! Public unary natural parameters are converted to exact real scalars
before the geometric-grid setup. Permanent integer registers survive each cast. -/
noncomputable section
namespace SeparatedGMM.MachinePublicConversions
open Machine MachineCompiler MachineInput MachineGaussianBatch

def rows : List (ℕ × ℕ) := [(1024,2),(1030,3),(1,4),(3,5)]
def convertList : List (ℕ × ℕ) → Stmt
  | [] => .skip
  | (src,dst)::tail => .seq (MachineCast.cast src dst) (convertList tail)
def cost (s : State) (L : List (ℕ × ℕ)) := (L.map (fun x => 32*s.ints x.1+48)).sum

theorem calcExec {d n} (xs : List Bool) (tape : Tape d n) (R : List (ℕ × ℕ))
    (hi : ∀ u∈R, u.1<49 ∨ 52≤u.1)
    (safe : ∀ u∈R,u.2≠9) (distinct : (R.map Prod.snd).Nodup) (s : State) :
    ∃ t, Executes xs tape (convertList R) s t (cost s R) ∧
      (∀ u∈R,t.reals u.2=(s.ints u.1:ℝ)) ∧
      (∀ j,(j<49 ∨ 52≤j)→t.ints j=s.ints j) ∧
      (∀ j,j≠9→j∉R.map Prod.snd→t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  induction R generalizing s with
  | nil =>
    refine ⟨s,.skip _,?_,fun _ _=>rfl,fun _ _ _=>rfl,rfl,rfl,rfl⟩
    intro i h; simp at h
  | cons u tail ih =>
    obtain ⟨v,ev,cv,_,ii,rr,sv,bv,ov⟩ := MachineCast.castExec xs tape s u.1 u.2 (safe u List.mem_cons_self)
    have iv (j) (h : j<49 ∨ 52≤j) : v.ints j=s.ints j := by
      rcases h with h|h
      · exact ii j h
      · apply MachineUpperFrame.keep ev (bound:=52) _ h
        rfl
    have ends := List.nodup_cons.mp distinct
    obtain ⟨t,et,tr,ti,kr,ts,tb,to_⟩ := ih (fun i hi' => hi i (List.mem_cons_of_mem _ hi'))
      (fun i hi' => safe i (List.mem_cons_of_mem _ hi')) ends.2 v
    have costs : cost v tail=cost s tail := by
      apply congrArg List.sum; apply List.map_congr_left; intro i h; rw [iv _ (hi i (List.mem_cons_of_mem _ h))]
    rw [costs] at et
    refine ⟨t,ev.seq et,?_,fun j hj => (ti j hj).trans (iv j hj),?_,ts.trans sv,tb.trans bv,to_.trans ov⟩
    · intro i h
      rcases List.mem_cons.mp h with rfl|h
      · exact (kr _ (safe _ List.mem_cons_self) ends.1).trans cv
      · exact (tr i h).trans (by rw [iv i.1 (hi _ (List.mem_cons_of_mem _ h))])
    · intro j j9 h
      have h' : j≠u.2 ∧ j∉tail.map Prod.snd := by simpa using h
      exact (kr j j9 h'.2).trans (rr j h'.1 j9)

def pointers : List Assignment := (List.range 17).map (fun i => .const (850+i) i)
def setup := Stmt.seq (convertList rows) (assignments pointers)

private theorem indexed (s : State) (j : ℕ) (lb : 850≤j) (ub : j<867) :
    (assigned s pointers).ints j=j-850 := by
  interval_cases j <;> rfl

private theorem lower (s : State) (j : ℕ) (h : j<850 ∨ 867≤j) : (assigned s pointers).ints j=s.ints j := by
  let F := fun i : ℕ => Assignment.const (850+i) i
  have K (l : List ℕ) (nums : ∀ i∈l,i<17) (u : State) : (assigned u (l.map F)).ints j=u.ints j := by
    induction l generalizing u with
    | nil => rfl
    | cons a l ih =>
      have ne : j≠850+a := by have := nums a List.mem_cons_self; omega
      change (assigned (setI u (850+a) a) (l.map F)).ints j=_
      rw [ih (fun i hi => nums i (List.mem_cons_of_mem _ hi))]; simp [setI,write,ne]
  exact K (List.range 17) (fun _ h => List.mem_range.mp h) s

theorem setupExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) :
    ∃ t, Executes xs tape setup s t (cost s rows+8*pointers.length) ∧
      (∀ j,850≤j→j<867→t.ints j=j-850) ∧ t.reals 2=(s.ints 1024:ℝ) ∧ t.reals 3=(s.ints 1030:ℝ) ∧
      t.reals 4=(s.ints 1:ℝ) ∧ t.reals 5=(s.ints 3:ℝ) ∧
      (∀ j,(j<49 ∨ 867≤j)→t.ints j=s.ints j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  have H := calcExec xs tape rows (by decide) (by decide) (by decide) s
  obtain ⟨v,ev,val,keep,_,sv,bv,ov⟩ := H
  let t := assigned v pointers
  refine ⟨t,ev.seq (assignmentsExec xs tape pointers v),indexed v,val (1024,2) (by decide),val (1030,3) (by decide),
    val (1,4) (by decide),val (3,5) (by decide),?_,sv,bv,ov⟩
  intro j h; exact (lower v j (by omega)).trans (keep j (by omega))

end SeparatedGMM.MachinePublicConversions
