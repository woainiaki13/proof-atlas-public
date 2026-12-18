import SeparatedGMM.EMValidationLayout

/-! The validator's row transition for arbitrary candidate real numbers. -/
namespace SeparatedGMM.EMValidationRow
open Machine MachineCompiler MachineInput MachineSigns MachineEMLoops MachineEMArith EMUpdateControl
variable {d n : ℕ}
def check (yes : Bool) (a b : ℕ) : Block :=
  .le a b (if yes then .skip else .op .fail) (if yes then .op .fail else .skip)
def Pass (yes : Bool) (x y : ℝ) := if yes then x≤y else ¬x≤y

theorem guard (xs : List Bool) (tape : Tape d n) (s : State) (dep a b : ℕ) (yes : Bool) :
    ∃ t,Runs xs tape (check yes a b) dep s t ∧ t.reals=s.reals ∧
      (∀ j,j≠10 → t.ints j=s.ints j) ∧ (t.ints 10=0 ↔ s.ints 10=0 ∧ Pass yes (readR s a) (readR s b)) := by
  have no : Runs xs tape (.op .fail) dep s (setI s 10 1) := ⟨8,.prim rfl⟩
  obtain ⟨c,fail⟩ := no
  cases yes <;> by_cases h : readR s a≤readR s b
  · exact ⟨_,⟨_,.yes (g:=.le (ptr a) (ptr b)) h fail⟩,rfl,
      fun j hj => by simp [setI,write,hj],by simp [setI,write,Pass,h]⟩
  · exact ⟨s,⟨_,.no (g:=.le (ptr a) (ptr b)) h (.skip _)⟩,rfl,fun _ _ => rfl,by simp [Pass,h]⟩
  · exact ⟨s,⟨_,.yes (g:=.le (ptr a) (ptr b)) h (.skip _)⟩,rfl,fun _ _ => rfl,by simp [Pass,h]⟩
  · exact ⟨_,⟨_,.no (g:=.le (ptr a) (ptr b)) h fail⟩,rfl,
      fun j hj => by simp [setI,write,hj],by simp [setI,write,Pass,h]⟩

def code := many [check true 0 45,.op (.plus 21 21 45),MachineEMLayout.scalePointer 49 45,
  check false 49 0,.op (.move 45 49),.op (.bump 45)]
structure Result (dep p e d : ℕ) (s t : State) : Prop where
  ints : ∀ j,j≠10 → j≠ptr 45 → j≠ptr 49 → j≠counter dep → t.ints j=s.ints j
  pc : t.ints (ptr 45)=p+1+d+1
  sum : readR t 21=readR s 21+s.reals p
  mem : ∀ j,j≠e+2 → t.reals j=s.reals j
  flag : t.ints 10=0 ↔ s.ints 10=0 ∧ 0≤s.reals p ∧ 0<s.reals (p+1+d)

theorem execute (xs : List Bool) (tape : Tape d n) (dep p e : ℕ) (s : State) (di : s.ints 0=d)
    (pc : s.ints (ptr 45)=p) (less : p+1+d<e) (zptr : s.ints (ptr 0)=e) (mptr : s.ints (ptr 21)=e+2)
    (zero : readR s 0=0) : ∃ t,Runs xs tape code dep s t ∧ Result dep p e d s t := by
  obtain ⟨a,ea,ar,ai,af⟩ := guard xs tape s dep 0 45 true
  have n10 (j : ℕ) : ptr j≠10 := by unfold ptr; omega
  have a45 : readR a 45=s.reals p := by change a.reals (a.ints (ptr 45))=_; rw [ai _ (n10 _),pc,ar]
  have a21 : readR a 21=readR s 21 := by change a.reals (a.ints (ptr 21))=_; rw [ai _ (n10 _),ar]; rfl
  let b := storeR a 21 (readR a 21+readR a 45)
  have eb : Runs xs tape (.op (.plus 21 21 45)) dep a b := ⟨8,.prim rfl⟩
  have am : a.ints (ptr 21)=e+2 := (ai _ (n10 _)).trans mptr
  have br (j : ℕ) (h : j≠e+2) : b.reals j=s.reals j := by
    change write a.reals (a.ints (ptr 21)) _ j=_; rw [am,write,if_neg h,ar]
  have bsum : b.reals (e+2)=readR s 21+s.reals p := by
    change write a.reals (a.ints (ptr 21)) (readR a 21+readR a 45) (e+2)=_; simp [am,write,a21,a45]
  obtain ⟨c,ec,pc49,ci,cr⟩ := MachineEMLayout.scalePtrExec xs tape b dep 49 45 ((ai 0 (by decide)).trans di)
  have c49 : c.ints (ptr 49)=p+1+d := pc49.trans (by change a.ints (ptr 45)+1+d=_; rw [ai _ (n10 _),pc])
  have cv (j : ℕ) (h49 : j≠49) : c.ints (ptr j)=s.ints (ptr j) :=
    (ci _ (ptr_ne_counter j dep) (by unfold ptr; omega)).trans (ai _ (n10 _))
  have c0 : readR c 0=0 := by
    change c.reals (c.ints (ptr 0))=0; rw [cv 0 (by decide),zptr,cr.1,br _ (by omega)]
    simpa [readR,realReg,zptr] using zero
  have cscale : readR c 49=s.reals (p+1+d) := by
    change c.reals (c.ints (ptr 49))=_; rw [c49,cr.1,br _ (by omega)]
  obtain ⟨u,eu,ur,ui,uf⟩ := guard xs tape c dep 49 0 false
  let v := move u 45 49
  let t := bump v 45
  have pre (j : ℕ) (h45 : j≠ptr 45) : t.ints j=u.ints j := by simp [t,v,bump,move,setI,write,h45]
  have tf : t.ints 10=u.ints 10 := pre _ (by decide)
  have cf : c.ints 10=a.ints 10 := ci _ (by unfold counter; omega) (by decide)
  have um : t.ints (ptr 21)=e+2 := (pre _ (by decide)).trans ((ui _ (n10 _)).trans ((cv 21 (by decide)).trans mptr))
  have s45 : readR s 45=s.reals p := by simp [readR,realReg,pc]
  refine ⟨t,ea.seq (eb.seq ((show Runs xs tape _ dep b c from ⟨_,ec⟩).seq
    (eu.seq ((runsMove u 45 49 dep).seq ((runsBump v 45 dep).seq (Runs.done t dep)))))),?_,?_,?_,?_,?_⟩
  · intro j h10 h45 h49 hc; exact (pre j h45).trans ((ui j h10).trans ((ci j hc h49).trans (ai j h10)))
  · simp [t,v,move,bump,setI,write,ui _ (n10 49),c49]
  · change u.reals (t.ints (ptr 21))=_; rw [um,ur,cr.1,bsum]
  · intro j h; exact (congrFun ur j).trans ((congrFun cr.1 j).trans (br j h))
  · rw [tf,uf,cscale,c0,cf,af,zero,s45]; simp [Pass,and_assoc]
end SeparatedGMM.EMValidationRow
