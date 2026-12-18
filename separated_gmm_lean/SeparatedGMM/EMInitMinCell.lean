import SeparatedGMM.EMInitPointers

/-! Positive weight/scale checks, minimum scale, and mass sum for one old row. -/
namespace SeparatedGMM.EMInitMinCell
open Machine MachineCompiler MachineInput MachineSigns MachineEMLoops MachineEMArith EMUpdateControl
variable {d n : ℕ}

def minCode := Block.le 49 4 (.op (.copy 4 49)) .skip

theorem minExec (xs : List Bool) (tape : Tape d n) (dep : ℕ) (s : State) (f : Fixed s) :
    ∃ t,Runs xs tape minCode dep s t ∧ t.ints=s.ints ∧ readR t 4=min (readR s 49) (readR s 4) ∧
      ∀ j,j≠4 → t.reals j=s.reals j := by
  by_cases h : readR s 49≤readR s 4
  · let t := storeR s 4 (readR s 49)
    obtain ⟨c,e⟩ := runsCopy (xs:=xs) (tape:=tape) s 4 49 dep
    refine ⟨t,⟨_,.yes (g:=.le (ptr 49) (ptr 4)) h e⟩,rfl,by simp [t,min_eq_left h],?_⟩
    intro j hj; simp [t,storeR,setR,write,f 4 (by decide),hj]
  · exact ⟨s,⟨_,.no (g:=.le (ptr 49) (ptr 4)) h (.skip _)⟩,rfl,(min_eq_right (le_of_not_ge h)).symm,fun _ _ => rfl⟩

def code := many [.op (.requirePos 45),.op (.plus 21 21 45),MachineEMLayout.scalePointer 49 45,
  .op (.requirePos 49),minCode,.op (.move 45 49),.op (.bump 45)]

structure Result (s t : State) (dep p d : ℕ) : Prop where
  ints : ∀ j,j≠ptr 45 → j≠ptr 49 → j≠counter dep → t.ints j=s.ints j
  pc : t.ints (ptr 45)=p+1+d+1
  weight : readR t 21=readR s 21+s.reals p
  minimum : readR t 4=min (s.reals (p+1+d)) (readR s 4)
  mem : ∀ j,j≠4 → j≠21 → t.reals j=s.reals j

theorem exec (xs : List Bool) (tape : Tape d n) (dep : ℕ) (s : State) {p : ℕ}
    (hp : 22<p) (hcur : s.ints (ptr 45)=p) (f : Fixed s) (z : readR s 0=0) (hd : s.ints 0=d)
    (w : 0<s.reals p) (scale : 0<s.reals (p+1+d)) :
    ∃ t,Runs xs tape code dep s t ∧ Result s t dep p d := by
  let a := place s 1
  have w45 : readR s 45=s.reals p := by change s.reals (s.ints (ptr 45))=_; rw [hcur]
  have ea := requires (xs:=xs) (tape:=tape) s dep 45 z (by rwa [w45])
  let b := storeR a 21 (readR a 21+readR a 45)
  have eb : Runs xs tape (.op (.plus 21 21 45)) dep a b := ⟨8,.prim rfl⟩
  have br (j : ℕ) (h : j≠21) : b.reals j=s.reals j := by
    change write s.reals (s.ints (ptr 21)) _ j=_; rw [f 21 (by decide),write,if_neg h]
  have b21 : b.reals 21=readR s 21+s.reals p := by
    change write s.reals (s.ints (ptr 21)) (readR s 21+readR s 45) 21=_; simp [f 21 (by decide),write,w45]
  obtain ⟨c,ec,c49,ci,cr⟩ := MachineEMLayout.scalePtrExec xs tape b dep 49 45 hd
  have c49' : c.ints (ptr 49)=p+1+d := c49.trans (by change s.ints (ptr 45)+1+d=_; rw [hcur])
  have cf : Fixed c := fun j hj => (ci _ (ptr_ne_counter j dep) (by unfold ptr; omega)).trans (f j hj)
  have cfirst (j : ℕ) (hj : j≤22) (h21 : j≠21) : readR c j=readR s j := by
    change c.reals (c.ints (ptr j))=s.reals (s.ints (ptr j)); rw [cf j hj,f j hj,cr.1,br j h21]
  have cv : readR c 49=s.reals (p+1+d) := by
    change c.reals (c.ints (ptr 49))=_; rw [c49',cr.1,br _ (by omega)]
  let e := place c 1
  have ee := requires (xs:=xs) (tape:=tape) c dep 49 ((cfirst 0 (by decide) (by decide)).trans z) (by rwa [cv])
  obtain ⟨u,eu,ui,umin,ur⟩ := minExec xs tape dep e cf
  let v := move u 45 49
  let t := bump v 45
  have ti (j : ℕ) (hj : j≠ptr 45) : t.ints j=c.ints j := by simp [t,v,bump,move,setI,write,hj,ui,e,place]
  have tf (j : ℕ) (hj : j≤22) : t.ints (ptr j)=j := (ti _ (by unfold ptr; omega)).trans (cf j hj)
  have eq : t.ints (ptr 4)=u.ints (ptr 4) := by rw [tf 4 (by decide),ui]; exact (cf 4 (by decide)).symm
  refine ⟨t,ea.seq (eb.seq ((show Runs xs tape _ dep b c from ⟨_,ec⟩).seq (ee.seq
    (eu.seq ((runsMove u 45 49 dep).seq ((runsBump v 45 dep).seq (Runs.done t dep))))))),?_,?_,?_,?_,?_⟩
  · intro j h45 h49 hc; exact (ti j h45).trans (ci j hc h49)
  · simp [t,v,bump,move,setI,write,ui,e,place,c49']
  · change u.reals (t.ints (ptr 21))=_; rw [tf 21 (by decide),ur 21 (by decide)]; change c.reals 21=_
    rw [cr.1,b21]
  · change u.reals (t.ints (ptr 4))=_; rw [eq]; change readR u 4=_
    simpa only [show readR e 49=_ from cv,show readR e 4=_ from cfirst 4 (by decide) (by decide)] using umin
  · intro j h4 h21; change u.reals j=_; rw [ur j h4]; change c.reals j=_; rw [cr.1,br j h21]

end SeparatedGMM.EMInitMinCell
