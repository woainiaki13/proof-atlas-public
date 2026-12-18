import SeparatedGMM.EMInitClear
import SeparatedGMM.EMInitMinScan

/-! Initialize the round's moment panel and the first comparison weight and
scale, before the positive parameter and minimum scan. -/
namespace SeparatedGMM.EMRoundStart
open Machine MachineCompiler MachineInput MachineSigns MachineEMLoops MachineEMArith EMUpdateControl
open MachineEMLayout (Params row)
variable {d k n : ℕ}

def ops : List Block := [.op (.literal 1 1),.op (.move 46 41),EMInitClear.rows,.op (.move 45 40),
  MachineEMLayout.scalePointer 49 45,.op (.copy 4 49),.op (.literal 21 0)]
def Safe (dep j : ℕ) := j≠ptr 45 ∧ j≠ptr 46 ∧ j≠ptr 49 ∧ ∀ m,dep≤m → j≠counter m
theorem low {dep j : ℕ} (h : j<180) : Safe dep j := by
  refine ⟨?_,?_,?_,fun l _ => ?_⟩ <;> simp [ptr,counter] <;> omega
theorem scalar {dep j : ℕ} (h : j≤22) : Safe dep (ptr j) :=
  ⟨by unfold ptr; omega,by unfold ptr; omega,by unfold ptr; omega,fun l _ => ptr_ne_counter j l⟩
structure Started (dep p m : ℕ) (s t : State) (q : Parameters k d) (hk : 0<k) : Prop where
  ints : ∀ j,Safe dep j → t.ints j=s.ints j
  pc : t.ints (ptr 45)=p
  one : readR t 1=1
  min0 : readR t 4=q.scale ⟨0,hk⟩
  sum0 : readR t 21=0
  zeros : ∀ j,m≤j → j<m+k*(d+2) → t.reals j=0
  mem : ∀ j,j≠1 → j≠4 → j≠21 → (j<m ∨ m+k*(d+2)≤j) → t.reals j=s.reals j

theorem execute (xs : List Bool) (tape : Tape d n) (dep p m : ℕ) (s : State) (q : Parameters k d)
    (f : Fixed s) (di : s.ints 0=d) (ki : s.ints 1=k) (pc : s.ints (ptr 40)=p)
    (mc : s.ints (ptr 41)=m) (hp : 22<p) (hm : 22<m) (hk : 0<k)
    (apart : p+k*(d+2)≤m ∨ m+k*(d+2)≤p) (par : Params s p q) :
    ∃ t,Runs xs tape (many ops) dep s t ∧ Started dep p m s t q hk := by
  let a := storeR s 1 1
  let b := move a 46 41
  have eb : b.ints (ptr 46)=m := by simp [b,a,move,setI,write,storeR,setR,mc]
  have bx (j : ℕ) (h : j≠ptr 46) : b.ints j=s.ints j := by simp [b,a,move,storeR,setI,setR,write,h]
  have br (j : ℕ) (hne : j≠1) : b.reals j=s.reals j := by
    change write s.reals (s.ints (ptr 1)) _ j=_; rw [f 1 (by decide),write,if_neg hne]
  obtain ⟨c,ec,hc⟩ := EMInitClear.clear xs tape dep k b ((bx 0 (by decide)).trans di) ((bx 1 (by decide)).trans ki)
  rw [eb] at hc
  have ci (j : ℕ) (h : EMInitClear.Safe dep j) : c.ints j=s.ints j := (hc.1 j h).trans (bx j h.1)
  let e := move c 45 40
  have oi (j : ℕ) (h : j≠ptr 45) (h46 : j≠ptr 46) (ht : ∀ l,dep≤l → j≠counter l) : e.ints j=s.ints j := by
    simp [e,move,setI,write,h,ci j ⟨h46,ht⟩]
  have e45 : e.ints (ptr 45)=p := by
    simp [e,move,setI,write,ci (ptr 40) ⟨by decide,fun l _ => ptr_ne_counter 40 l⟩,pc]
  obtain ⟨u,eu,u49,ui,ur⟩ := MachineEMLayout.scalePtrExec xs tape e dep 49 45
    ((oi 0 (by decide) (by decide) (fun l _ => by unfold counter; omega)).trans di)
  rw [e45] at u49
  have ui' (j : ℕ) (h : Safe dep j) : u.ints j=s.ints j :=
    (ui j (h.2.2.2 dep le_rfl) h.2.2.1).trans (oi j h.1 h.2.1 h.2.2.2)
  have uf : Fixed u := fun j hj => (ui' _ (scalar hj)).trans (f j hj)
  have rm (j : ℕ) (h : j<m ∨ m+k*(d+2)≤j) : u.reals j=b.reals j :=
    (congrFun ur.1 j).trans (hc.2.2.2 j h)
  have endRow : p+1+d<p+k*(d+2) := by
    have := Nat.mul_le_mul_right (d+2) hk; simp only [Nat.one_mul] at this; omega
  have uold : readR u 49=q.scale ⟨0,hk⟩ := by
    change u.reals (u.ints (ptr 49))=_
    rw [u49,rm _ (by omega),br _ (by omega)]; simpa using par.scale ⟨0,hk⟩
  let v := storeR u 4 (readR u 49)
  let t := storeR v 21 0
  have finalMem (j : ℕ) (h4 : j≠4) (h21 : j≠21) : t.reals j=u.reals j := by
    simp [t,v,storeR,setR,write,uf 4 (by decide),uf 21 (by decide),h4,h21]
  have lp : Runs xs tape (.op (.literal 1 1)) dep s a := by simpa [a] using runsLit (xs:=xs) (tape:=tape) s 1 dep 1
  have le' : Runs xs tape (.op (.literal 21 0)) dep v t := by simpa [t] using runsLit (xs:=xs) (tape:=tape) v 21 dep 0
  refine ⟨t,lp.seq ((runsMove a 46 41 dep).seq (ec.seq ((runsMove c 45 40 dep).seq
    ((show Runs xs tape _ dep e u from ⟨_,eu⟩).seq ((runsCopy u 4 49 dep).seq (le'.seq (Runs.done t dep))))))),
    ui',(ui _ (ptr_ne_counter 45 dep) (by decide)).trans e45,?_,?_,?_,?_,?_⟩
  · change t.reals (u.ints (ptr 1))=1
    rw [uf 1 (by decide),finalMem _ (by decide) (by decide),rm _ (by omega)]
    change write s.reals (s.ints (ptr 1)) 1 1=1; simp [f 1 (by decide),write]
  · simp [t,v,uf 4 (by decide),uf 21 (by decide),uold]
  · simp [t]
  · intro j lo hi; rw [finalMem _ (by omega) (by omega),ur.1]; exact hc.2.2.1 j lo hi
  · intro j h1 h4 h21 ho; rw [finalMem j h4 h21,rm _ ho,br _ h1]

end SeparatedGMM.EMRoundStart
