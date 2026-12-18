import SeparatedGMM.MachineEMMomentCell

/-! One component's vector of empirical first moments, updated from a single
observation. The scan simultaneously accumulates the squared standardized
radius needed by the second-moment cell. -/
namespace SeparatedGMM.MachineEMMomentScan
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineEMLoops MachineEMArith

def body : Block := .seq (command MachineEMMomentCell.coordinate)
  (.seq (.op (.bump 46)) (.seq (.op (.bump 47)) (.op (.bump 48))))
def code := Block.bounded .dim body

def base (s : State) (j : ℕ) := s.ints (ptr j)
noncomputable def zc (s : State) (i : ℕ) :=
  (s.reals (base s 47+i)-s.reals (base s 48+i))/readR s 12

structure Layout (s : State) (d : ℕ) : Prop where
  stat : 22<base s 46
  x : 22<base s 47
  mean : 22<base s 48
  xApart : base s 47+d≤base s 46 ∨ base s 46+d≤base s 47
  meanApart : base s 48+d≤base s 46 ∨ base s 46+d≤base s 48

structure Slice (s v : State) (ctr i : ℕ) : Prop where
  ints : ∀ j,j≠ctr → j≠ptr 46 → j≠ptr 47 → j≠ptr 48 → v.ints j=s.ints j
  cursor : ∀ j, j∈([46,47,48]:List ℕ) → base v j=base s j+i
  memory : ∀ j,j≠6 → j≠7 → j≠15 → (j<base s 46 ∨ base s 46+i≤j) → v.reals j=s.reals j
  updated : ∀ l < i,v.reals (base s 46+l)=s.reals (base s 46+l)+readR s 10*zc s l
  radius : readR v 7=readR s 7+∑ l∈Finset.range i,(zc s l)^2

private theorem advance {d n} (xs : List Bool) (tape : Tape d n) (dep : ℕ)
    (s u : State) (i rem : ℕ) (lt : i<d) (f : Fixed s) (zero : readR s 0=0) (sp : 0<readR s 12)
    (layout : Layout s d) (h : Slice s u (counter dep) i) :
    let a := setI u (counter dep) rem
    ∃ w e, Executes xs tape (body.compile (dep+1)) a w e ∧ e≤216 ∧
      w.ints (counter dep)=rem ∧ Slice s w (counter dep) (i+1) := by
  intro a
  have dc (v : ℕ) : ptr v≠counter dep := by unfold ptr counter; omega
  have p (v : ℕ) (h46 : v≠46) (h47 : v≠47) (h48 : v≠48) : a.ints (ptr v)=s.ints (ptr v) := by
    change write u.ints (counter dep) rem (ptr v)=_
    rw [write,if_neg (dc v)]
    exact h.ints _ (dc v) (by unfold ptr; omega) (by unfold ptr; omega) (by unfold ptr; omega)
  have af : Fixed a := fun v hv => (p v (by omega) (by omega) (by omega)).trans (f v hv)
  have st := layout.stat
  have xlo := layout.x
  have mlo := layout.mean
  have xa := layout.xApart
  have ma := layout.meanApart
  have read (v : ℕ) (hv : v≤22) (a6 : v≠6) (a7 : v≠7) (a15 : v≠15) : readR a v=readR s v := by
    change u.reals (a.ints (ptr v))=s.reals (s.ints (ptr v))
    rw [af v hv,f v hv,h.memory v a6 a7 a15 (Or.inl (by omega))]
  have cur (j : ℕ) (hj : j∈([46,47,48]:List ℕ)) : a.ints (ptr j)=base s j+i := by
    simpa [base,a,setI,write,dc] using h.cursor j hj
  have wgt := read 10 (by decide) (by decide) (by decide) (by decide)
  have scale := read 12 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨good,cell,rad⟩ := MachineEMMomentCell.coordSpec a af (by rw [cur 46 (by decide)]; omega)
    ((read 0 (by decide) (by decide) (by decide) (by decide)).trans zero) (by rwa [scale])
  have xo : readR a 47=s.reals (base s 47+i) := by
    change u.reals (a.ints (ptr 47))=_; rw [cur 47 (by decide)]
    exact h.memory _ (by omega) (by omega) (by omega) (by omega)
  have mo : readR a 48=s.reals (base s 48+i) := by
    change u.reals (a.ints (ptr 48))=_; rw [cur 48 (by decide)]
    exact h.memory _ (by omega) (by omega) (by omega) (by omega)
  have so : readR a 46=s.reals (base s 46+i) := by
    change u.reals (a.ints (ptr 46))=_; rw [cur 46 (by decide)]
    exact h.memory _ (by omega) (by omega) (by omega) (Or.inr le_rfl)
  have changeZ : (readR a 47-readR a 48)/readR a 12=zc s i := by rw [xo,mo,scale]; rfl
  rw [changeZ] at cell rad
  rw [wgt,so] at cell
  let b := MachineEMArith.run a MachineEMMomentCell.coordinate
  let c := setI b (ptr 46) (b.ints (ptr 46)+1)
  let v := setI c (ptr 47) (c.ints (ptr 47)+1)
  let w := setI v (ptr 48) (v.ints (ptr 48)+1)
  have bv : b.ints=a.ints := sameInts .. 
  obtain ⟨e,ex,be⟩ := runExec xs tape MachineEMMomentCell.coordinate a (dep+1) good
  have inc0 : Executes xs tape (.prim (.inc (ptr 46)) rfl) b c 8 := .prim rfl
  have inc1 : Executes xs tape (.prim (.inc (ptr 47)) rfl) c v 8 := .prim rfl
  have inc2 : Executes xs tape (.prim (.inc (ptr 48)) rfl) v w 8 := .prim rfl
  have wi (j : ℕ) (h0 : j≠ptr 46) (h1 : j≠ptr 47) (h2 : j≠ptr 48) : w.ints j=a.ints j := by
    simp [w,v,c,setI,write,h0,h1,h2,bv]
  have wx (j : ℕ) (h6 : j≠6) (h7 : j≠7) (h15 : j≠15) (hh : j≠base s 46+i) :
      w.reals j=u.reals j := by
    change b.reals j=a.reals j
    apply runKeeps
    intro op ho; simp [MachineEMMomentCell.coordinate] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Scalar.dst,af 6 (by decide),af 7 (by decide),af 15 (by decide),cur 46 (by decide),h6,h7,h15,hh]
  refine ⟨w,_,ex.seq (inc0.seq (inc1.seq inc2)),?_,?_,?_⟩
  · change e≤32*6 at be; omega
  · rw [wi _ (Ne.symm (dc _)) (Ne.symm (dc _)) (Ne.symm (dc _))]; simp [a,setI,write]
  · constructor
    · intro j hc h46 h47 h48
      rw [wi j h46 h47 h48]; simpa [a,setI,write,hc] using h.ints j hc h46 h47 h48
    · intro j hj; simp at hj
      rcases hj with rfl | rfl | rfl
      all_goals
        simp [base,w,v,c,setI,write,bv,ptr]
        first
        | exact Nat.succ_eq_add_one _ ▸ congrArg (·+1) (cur _ (by decide))
        | first | simpa [base,ptr,Nat.add_assoc] using congrArg (·+1) (cur 46 (by decide))
                | simpa [base,ptr,Nat.add_assoc] using congrArg (·+1) (cur 47 (by decide))
                | simpa [base,ptr,Nat.add_assoc] using congrArg (·+1) (cur 48 (by decide))
    · intro j h6 h7 h15 outside
      exact (wx _ h6 h7 h15 (by omega)).trans (h.memory _ h6 h7 h15 (by omega))
    · intro l hl
      by_cases e' : l=i
      · subst l
        change b.reals (base s 46+i)=_
        change b.reals (b.ints (ptr 46))=_ at cell
        rwa [bv,cur 46 (by decide)] at cell
      · rw [wx _ (by omega) (by omega) (by omega) (by omega),h.updated l (by omega)]
    · have w7 : readR w 7=readR b 7 := by simp [readR,realReg,w,v,c,setI,write,ptr]
      have a7 : readR a 7=readR u 7 := by simp [readR,realReg,a,setI,write,dc]
      rw [w7,rad,a7,h.radius,Finset.sum_range_succ,add_assoc]

theorem scan {d n} (xs : List Bool) (tape : Tape d n) (s : State) (dep : ℕ)
    (f : Fixed s) (zero : readR s 0=0) (sp : 0<readR s 12) (hd : s.ints 0=d)
    (layout : Layout s d) :
    ∃ t c, Executes xs tape (code.compile dep) s t c ∧ c≤240*d+16 ∧ Slice s t (counter dep) d := by
  let u := setI s (counter dep) d
  have cp : Executes xs tape (.prim (.icopy (counter dep) 0) rfl) s u 8 := by
    apply Executes.prim; simp [step,place,u,setI,hd]
  have dc (j : ℕ) : ptr j≠counter dep := by unfold ptr counter; omega
  have inv : Slice s u (counter dep) 0 :=
    ⟨fun j h _ _ _ => by simp [u,setI,write,h], fun j _ => by simp [base,u,setI,write,dc],
     by simp [u,setI],by simp,by simp [u,setI,readR,realReg,write,dc]⟩
  have loop (m i : ℕ) (v : State) (ct : v.ints (counter dep)=m) (agree : Slice s v (counter dep) i) (sz : i+m=d) :
      ∃ z c, Executes xs tape (countdown (counter dep) (body.compile (dep+1))) v z c ∧
        c≤240*m+8 ∧ Slice s z (counter dep) d := by
    induction m generalizing i v with
    | zero => exact ⟨v,8,.untilDone (g:=.zero _) ct,by omega,by simpa using sz ▸ agree⟩
    | succ m ih =>
      obtain ⟨w,c,ex,bc,cc,wi⟩ := advance xs tape dep s v i m (by omega) f zero sp layout agree
      obtain ⟨z,e,ez,be,zi⟩ := ih (i+1) w cc wi (by omega)
      have dec_ : Executes xs tape (.prim (.dec (counter dep)) rfl) v (setI v (counter dep) m) 8 := by
        apply Executes.prim; simp [step,place,setI,ct]
      have nz : ¬(Guard.zero (counter dep)).holds v := by change v.ints _≠0; omega
      exact ⟨z,_,.untilIter nz (dec_.seq ex) ez,by omega,zi⟩
  obtain ⟨t,c,ex,bc,done_⟩ := loop d 0 u (by simp [u,setI,write]) inv (by simp)
  exact ⟨t,_,cp.seq ex,by omega,done_⟩

end SeparatedGMM.MachineEMMomentScan
