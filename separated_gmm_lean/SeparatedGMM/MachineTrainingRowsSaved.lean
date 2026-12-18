import SeparatedGMM.MachineTrainingRows

/-! Save the Gram caller's low integer ports across physical-view production.
The copy area starts above all integer destinations of the row serializer. -/
namespace SeparatedGMM.MachineTrainingRowsSaved
open Machine MachineCompiler MachineInput MachineGaussianBatch MachineTrainingRowsPorts MachineTrainingRowsData
open MachineTrainingBatch PhysicalSplit
variable {D obs p r m H N k J : ℕ}

def copy (dst src n : ℕ) := (List.range n).map fun j => Assignment.copy (dst+j) (src+j)

theorem copied (s : State) (dst src n : ℕ) (apart : dst+n≤src ∨ src+n≤dst) :
    let u := assigned s (copy dst src n)
    (∀ i<n,u.ints (dst+i)=s.ints (src+i)) ∧ (∀ j,j<dst ∨ dst+n≤j → u.ints j=s.ints j) := by
  induction n with
  | zero => exact ⟨fun _ h => False.elim (by omega),fun _ _ => rfl⟩
  | succ n ih =>
    intro u; let a := assigned s (copy dst src n)
    have prev := ih (by omega)
    have eq : u=setI a (dst+n) (a.ints (src+n)) := by
      dsimp only [u,a,copy,assigned]; rw [List.range_succ,List.map_append,List.foldl_append]; rfl
    rw [eq]
    constructor
    · intro j hj; by_cases last : j=n
      · subst j; simp [setI,write]; exact prev.2 _ (by omega)
      · rw [show (setI a (dst+n) (a.ints (src+n))).ints (dst+j)=a.ints (dst+j) by simp [setI,write,last]]
        exact prev.1 j (by omega)
    · intro j hj; simp [setI,write,show j≠dst+n by omega]; exact prev.2 _ (by omega)

def save := copy 1900 0 50
def restore := copy 0 1900 50
def code := Stmt.seq (assignments save) (.seq MachineTrainingRows.code (assignments restore))

theorem execute (xs : List Bool) (tape : Tape D obs) (s : State) (L : Arena p r m H N)
    (screen : PhysicalMask.Mask m H) (Q : Rotation p) (hd : r+r+m≤p) (base : ℝ) (a : Fin (J+1))
    (rows : Fin N→PhysicalViews.Row k p r) (fixed_ : Fixed L s) (input : Inputs s L screen Q base a rows) :
    let views := fun i => PhysicalGrid.atScale screen Q hd base a (rows i)
    ∃ v c,Executes xs tape code s v c ∧ c≤MachineTrainingRows.cap L+800 ∧ Rows v L.tags L.plus L.minus views ∧
      (∀ j,j<50 ∨ 200≤j ∧ j<1740 ∧ j≠1715 ∧ j≠1716 ∨ 1765≤j ∧ (j<1900 ∨ 1950≤j) → v.ints j=s.ints j) ∧
      (∀ j,30≤j → MachineTrainingRows.Outside L N j → v.reals j=s.reals j) ∧
      v.samples=s.samples ∧ v.coins=s.coins ∧ v.outputRev=s.outputRev := by
  intro views
  let z := assigned s save
  have sz := copied s 1900 0 50 (by decide)
  have zd := assignedData save s
  have zg : Fixed L z := fun i => (sz.2 _ (by omega)).trans (fixed_ i)
  obtain ⟨u,c,eu,bc,read,ui,ur,us,uc,uo⟩ := MachineTrainingRows.execute xs tape z L screen Q hd base a rows zg
    (input.carry (fun j _ _ => congrFun zd.1 j))
  let v := assigned u restore
  have vb := copied u 0 1900 50 (by decide)
  have vd := assignedData restore u
  have upper : MachineUpperFrame.privateBelow 1765 MachineTrainingRows.code := by decide
  have up (j : ℕ) (h : 1765≤j) := MachineUpperFrame.keep eu upper h
  have whole := (assignmentsExec xs tape save s).seq (eu.seq (assignmentsExec xs tape restore u))
  refine ⟨v,_,whole,?_,?_,?_,fun j hj out => (congrFun vd.1 j).trans ((ur j hj out).trans (congrFun zd.1 j)),
    vd.2.2.1.trans (us.trans zd.2.2.1),vd.2.2.2.1.trans (uc.trans zd.2.2.2.1),vd.2.2.2.2.trans (uo.trans zd.2.2.2.2)⟩
  · change 8*50+(c+8*50)≤_; omega
  · refine ⟨fun i => (congrFun vd.1 _).trans (read.tags i),fun i =>
      payloadAt (fun j _ _ => congrFun vd.1 j) (fun j _ _ => congrFun vd.1 j) (read.views i)⟩
  · intro j h; obtain lo|⟨hi,mid,n1,n2⟩|⟨high,away⟩ := h
    · have e := vb.1 j lo; simp only [zero_add] at e
      exact e.trans ((up _ (by omega)).trans (by simpa using sz.1 j lo))
    · exact (vb.2 _ (by omega)).trans ((ui _ ⟨Or.inr ⟨hi,mid⟩,n1,n2⟩).trans (sz.2 _ (by omega)))
    · exact (vb.2 _ (by omega)).trans ((up j high).trans (sz.2 _ (by omega)))

end SeparatedGMM.MachineTrainingRowsSaved
