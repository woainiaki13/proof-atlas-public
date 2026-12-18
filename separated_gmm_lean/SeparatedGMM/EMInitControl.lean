import SeparatedGMM.EMUpdateControl
import SeparatedGMM.MachineEMLayout

/-! Counted real additions and row-address arithmetic used by the EM workspace
setup. Both routines preserve the input streams. -/
namespace SeparatedGMM.EMInitControl
open Machine MachineCompiler MachineInput MachineSigns MachineEMLoops MachineEMArith EMUpdateControl
variable {d n : ℕ}

def addCount (b : Bound) (v : ℕ) := Block.bounded b (.op (.plus v v 1))

theorem additions (xs : List Bool) (tape : Tape d n) (s : State) (dep v r : ℕ) (b : Bound)
    (vs : v≤22) (ne : v≠1) (f : Fixed s) (one : readR s 1=1) (cnt : s.ints b.reg=r) :
    ∃ t, Runs xs tape (addCount b v) dep s t ∧ readR t v=readR s v+r ∧
      (∀ j,j≠counter dep → t.ints j=s.ints j) ∧ ∀ j,j≠v → t.reals j=s.reals j := by
  let P := fun (i : ℕ) (a : State) => readR a v=readR s v+i ∧
    (∀ j,j≠counter dep → a.ints j=s.ints j) ∧ ∀ j,j≠v → a.reals j=s.reals j
  apply count cnt P
  · exact ⟨by simp,fun _ _ => rfl,fun _ _ => rfl⟩
  · intro j a r ha
    refine ⟨?_,fun l h => ?_,ha.2.2⟩
    · simpa [readR,realReg,setI,write,ptr_ne_counter] using ha.1
    · simpa [setI,write,h] using ha.2.1 l h
  intro i _ a ha
  let t := storeR a v (readR a v+readR a 1)
  have av := (ha.2.1 _ (ptr_ne_counter v dep)).trans (f v vs)
  have a1 := (ha.2.1 _ (ptr_ne_counter 1 dep)).trans (f 1 (by decide))
  have read1 : readR a 1=1 := by
    change a.reals (a.ints (ptr 1))=1; rw [a1,ha.2.2 1 ne.symm]; simpa [readR,realReg,f 1 (by decide)] using one
  refine ⟨t,⟨8,.prim rfl⟩,rfl,?_,ha.2.1,fun l h => ?_⟩
  · simp [t,read1,ha.1,Nat.cast_add,add_assoc]
  · change write a.reals (a.ints (ptr v)) _ l=_; rw [av,write,if_neg h,ha.2.2 l h]

def next (p : ℕ) := many [.op (.bump p),MachineEMLayout.advanceByDimension p,.op (.bump p)]
def advanceRows (p : ℕ) := Block.bounded .comps (next p)

theorem rows (xs : List Bool) (tape : Tape d n) (s : State) (dep p k : ℕ)
    (hd : s.ints 0=d) (hk : s.ints 1=k) :
    ∃ t, Runs xs tape (advanceRows p) dep s t ∧ t.ints (ptr p)=s.ints (ptr p)+k*(d+2) ∧
      (∀ j,j≠ptr p → j≠counter dep → j≠counter (dep+1) → t.ints j=s.ints j) ∧ t.reals=s.reals := by
  let P := fun (i : ℕ) (a : State) => a.ints (ptr p)=s.ints (ptr p)+i*(d+2) ∧
    (∀ j,j≠ptr p → j≠counter dep → j≠counter (dep+1) → a.ints j=s.ints j) ∧ a.reals=s.reals
  apply count hk P
  · exact ⟨by simp,fun _ _ _ _ => rfl,rfl⟩
  · intro j a r ha
    refine ⟨?_,fun l hn hc hcc => ?_,ha.2.2⟩
    · simpa [setI,write,ptr_ne_counter] using ha.1
    · simpa [setI,write,hc] using ha.2.1 l hn hc hcc
  intro i _ a h
  let u := bump a p
  have n0 : (0:ℕ)≠ptr p := by unfold ptr; omega
  have d0 (j : ℕ) : (0:ℕ)≠counter j := by unfold counter; omega
  have dim : u.ints 0=d := by simp [u,bump,setI,write,n0,h.2.1 0 n0 (d0 _) (d0 _),hd]
  obtain ⟨v,e,pv,iv,fv⟩ := MachineEMLayout.dimensionExec xs tape u (dep+1) p dim
  let t := bump v p
  have exec : Runs xs tape (next p) (dep+1) a t :=
    (runsBump a p _).seq ((show Runs xs tape _ (dep+1) u v from ⟨_,e⟩).seq ((runsBump v p _).seq (Runs.done t _)))
  have keepI (j : ℕ) (hp : j≠ptr p) (hj : j≠counter (dep+1)) : t.ints j=a.ints j := by
    simp [t,u,bump,setI,write,hp,iv j hj hp]
  have vv : v.ints (ptr p)=s.ints (ptr p)+i*(d+2)+1+d := by simpa [u,bump,setI,write,h.1] using pv
  refine ⟨t,exec,keepI _ (Ne.symm (ptr_ne_counter p dep)) (by unfold counter; omega),?_,
    fun j h1 h2 h3 => (keepI j h1 h3).trans (h.2.1 j h1 h2 h3),fv.1.trans h.2.2⟩
  simp [t,bump,setI,write,vv,Nat.succ_mul]; omega

end SeparatedGMM.EMInitControl
