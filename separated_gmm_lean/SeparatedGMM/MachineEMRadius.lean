import SeparatedGMM.MachineEMArith
import SeparatedGMM.ObservedEM

/-! The actual scalar loop scans the two coordinate arrays from left to right
and accumulates the squared standardized norm; neither input array is changed. -/
namespace SeparatedGMM.MachineEMRadius
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineEMLoops MachineEMArith

def contribution : List Scalar := [.sub 6 47 48,.div 6 6 12,.mul 15 6 6,.plus 7 7 15]
def body : Block := .seq (command contribution) (.seq (.op (.bump 47)) (.op (.bump 48)))
def setup : Block := .seq (.op (.move 48 45)) (.seq (.op (.bump 48))
  (.seq (.op (.move 47 42)) (.op (.literal 7 0))))
def code := Block.seq setup (.bounded .dim body)

private theorem runContribution (s : State) (f : Fixed s) (z : readR s 0=0) (sp : 0<readR s 12)
    (x m : ℕ) (xp : s.ints (ptr 47)=x) (mp : s.ints (ptr 48)=m) :
    Valid s contribution ∧
      readR (MachineEMArith.run s contribution) 7=readR s 7+((s.reals x-s.reals m)/readR s 12)^2 := by
  have xr : readR s 47=s.reals x := by simp [readR,realReg,xp]
  have mr : readR s 48=s.reals m := by simp [readR,realReg,mp]
  simp [contribution,Valid,MachineEMArith.run,Scalar.valid,Scalar.run,f 0 (by decide),f 6 (by decide),
    f 7 (by decide),f 12 (by decide),f 15 (by decide),sq,z,sp,xr,mr]

structure Slice (s u : State) (ctr i : ℕ) : Prop where
  pointers : ∀ j, j≠ctr → j≠ptr 47 → j≠ptr 48 → u.ints j=s.ints j
  x : u.ints (ptr 47)=s.ints (ptr 42)+i
  mean : u.ints (ptr 48)=s.ints (ptr 45)+1+i
  memory : ∀ j,j≠6 → j≠7 → j≠15 → u.reals j=s.reals j
  sum : readR u 7=∑ l∈Finset.range i,
    ((s.reals (s.ints (ptr 42)+l)-s.reals (s.ints (ptr 45)+1+l))/readR s 12)^2

private theorem advance {d n} (xs : List Bool) (tape : Tape d n) (dep : ℕ)
    (s u : State) (i rem : ℕ) (f : Fixed s) (zero : readR s 0=0) (sp : 0<readR s 12)
    (hx : 22<s.ints (ptr 42)) (hm : 22<s.ints (ptr 45))
    (h : Slice s u (counter dep) i) (c : u.ints (counter dep)=rem+1) :
    let a := setI u (counter dep) rem
    ∃ w e, Executes xs tape (body.compile (dep+1)) a w e ∧ e≤144 ∧
      w.ints (counter dep)=rem ∧ Slice s w (counter dep) (i+1) := by
  intro a
  have dc (v : ℕ) : ptr v≠counter dep := by unfold ptr counter; omega
  have p (v : ℕ) (h47 : v≠47) (h48 : v≠48) : a.ints (ptr v)=s.ints (ptr v) := by
    change write u.ints (counter dep) rem (ptr v)=_
    rw [write,if_neg (dc v)]
    exact h.pointers _ (dc v) (by unfold ptr; omega) (by unfold ptr; omega)
  have af : Fixed a := fun v hv => (p v (by omega) (by omega)).trans (f v hv)
  have read (v : ℕ) (hv : v≤22) (a6 : v≠6) (a7 : v≠7) (a15 : v≠15) : readR a v=readR s v := by
    change u.reals (a.ints (ptr v))=s.reals (s.ints (ptr v))
    rw [af v hv,f v hv,h.memory v a6 a7 a15]
  have xp : a.ints (ptr 47)=s.ints (ptr 42)+i := by simpa [a,setI,write,dc] using h.x
  have mp : a.ints (ptr 48)=s.ints (ptr 45)+1+i := by simpa [a,setI,write,dc] using h.mean
  obtain ⟨valid,val⟩ := runContribution a af ((read 0 (by decide) (by decide) (by decide) (by decide)).trans zero)
    (by rw [read 12 (by decide) (by decide) (by decide) (by decide)]; exact sp) _ _ xp mp
  let b := MachineEMArith.run a contribution
  let v := setI b (ptr 47) (b.ints (ptr 47)+1)
  let w := setI v (ptr 48) (v.ints (ptr 48)+1)
  have bv : b.ints=a.ints := sameInts .. 
  obtain ⟨e,ex,be⟩ := runExec xs tape contribution a (dep+1) valid
  have inc1 : Executes xs tape (.prim (.inc (ptr 47)) rfl) b v 8 := .prim rfl
  have inc2 : Executes xs tape (.prim (.inc (ptr 48)) rfl) v w 8 := .prim rfl
  have wi (j : ℕ) (h1 : j≠ptr 47) (h2 : j≠ptr 48) : w.ints j=a.ints j := by
    simp [w,v,setI,write,h1,h2,bv]
  have wx (j : ℕ) (h6 : j≠6) (h7 : j≠7) (h15 : j≠15) : w.reals j=a.reals j := by
    change b.reals j=_
    apply runKeeps
    intro op ho
    simp [contribution] at ho
    rcases ho with rfl | rfl | rfl | rfl <;>
      simp [Scalar.dst,af 6 (by decide),af 7 (by decide),af 15 (by decide),h6,h7,h15]
  refine ⟨w,_,ex.seq (inc1.seq inc2),?_,?_,?_⟩
  · change e≤32*4 at be; omega
  · rw [wi _ (Ne.symm (dc _)) (Ne.symm (dc _))]; simp [a,setI,write]
  · constructor
    · intro j hc47 hj47 hj48
      rw [wi j hj47 hj48]
      simpa [a,setI,write,hc47] using h.pointers j hc47 hj47 hj48
    · simp [w,v,setI,write,ptr,bv,show (a.ints (180+2*47))=s.ints (ptr 42)+i from xp, Nat.add_assoc]
    · simp [w,v,setI,write,ptr,bv,show (a.ints (180+2*48))=s.ints (ptr 45)+1+i from mp, Nat.add_assoc]
    · exact fun j h6 h7 h15 => (wx j h6 h7 h15).trans (h.memory j h6 h7 h15)
    · have w7 : readR w 7=readR b 7 := by simp [readR,realReg,w,v,setI,write,ptr]
      have a7 : readR a 7=readR u 7 := by simp [readR,realReg,a,setI,write,dc]
      have u7 := h.sum
      have xM : a.reals (s.ints (ptr 42)+i)=s.reals (s.ints (ptr 42)+i) :=
        h.memory _ (by omega) (by omega) (by omega)
      have mM : a.reals (s.ints (ptr 45)+1+i)=s.reals (s.ints (ptr 45)+1+i) :=
        h.memory _ (by omega) (by omega) (by omega)
      rw [w7,val,a7,u7,xM,mM,read 12 (by decide) (by decide) (by decide) (by decide),
        Finset.sum_range_succ]

theorem runRadius {d n} (xs : List Bool) (tape : Tape d n) (s : State) (dep : ℕ)
    (f : Fixed s) (zero : readR s 0=0) (sp : 0<readR s 12) (hd : s.ints 0=d)
    (hx : 22<s.ints (ptr 42)) (hm : 22<s.ints (ptr 45)) :
    ∃ u c, Executes xs tape (code.compile dep) s u c ∧ c≤168*d+48 ∧ Slice s u (counter dep) d := by
  let a := setI s (ptr 48) (s.ints (ptr 45))
  let b := setI a (ptr 48) (a.ints (ptr 48)+1)
  let e := setI b (ptr 47) (b.ints (ptr 42))
  let v := setR e (ptr 7) 0
  let w := setI v (counter dep) d
  have ea : Executes xs tape (.prim (.icopy (ptr 48) (ptr 45)) rfl) s a 8 := .prim rfl
  have eb : Executes xs tape (.prim (.inc (ptr 48)) rfl) a b 8 := .prim rfl
  have ee : Executes xs tape (.prim (.icopy (ptr 47) (ptr 42)) rfl) b e 8 := .prim rfl
  have ev : Executes xs tape (.prim (.literal (ptr 7) 0) rfl) e v 8 := by apply Executes.prim; simp [v,step,place,setR]
  have ew : Executes xs tape (.prim (.icopy (counter dep) 0) rfl) v w 8 := by
    apply Executes.prim; simp [w,v,e,b,a,step,place,setR,setI,ptr,write,hd]
  have dc (j : ℕ) : ptr j≠counter dep := by unfold ptr counter; omega
  have start : Slice s w (counter dep) 0 := by
    constructor
    · intro j h h47 h48; simp [w,v,e,b,a,setI,setR,write,h,h47,h48]
    · simp [w,v,e,b,a,setI,setR,write,counter,ptr] <;> omega
    · simp [w,v,e,b,a,setI,setR,write,counter,ptr] <;> omega
    · intro j _ h7 _
      change write e.reals (e.ints (ptr 7)) 0 j=_
      have eq : e.ints (ptr 7)=7 := by simpa [e,b,a,setI,write,ptr] using f 7 (by decide)
      rw [eq,write,if_neg h7]; rfl
    · have q : w.ints (ptr 7)=e.ints (ptr 7) := by simp [w,v,setI,setR,write,dc]
      change write e.reals (e.ints (ptr 7)) 0 (w.ints (ptr 7))=_
      simp [q,write]
  have loop (m i : ℕ) (u : State) (ct : u.ints (counter dep)=m) (inv : Slice s u (counter dep) i) :
      ∃ z c, Executes xs tape (countdown (counter dep) (body.compile (dep+1))) u z c ∧ c≤168*m+8 ∧
        Slice s z (counter dep) (i+m) := by
    induction m generalizing i u with
    | zero => exact ⟨u,8,.untilDone (g:=.zero _) ct,by omega,by simpa using inv⟩
    | succ m ih =>
      obtain ⟨v,c,ex,bc,vc,vi⟩ := advance xs tape dep s u i m f zero sp hx hm inv ct
      obtain ⟨z,e,ez,be,zi⟩ := ih (i+1) v vc vi
      have dec : Executes xs tape (.prim (.dec (counter dep)) rfl) u (setI u (counter dep) m) 8 := by
        apply Executes.prim; simp [step,place,setI,ct]
      have nz : ¬(Guard.zero (counter dep)).holds u := by change u.ints _≠0; omega
      exact ⟨z,_,.untilIter nz (dec.seq ex) ez,by omega,by simpa +arith using zi⟩
  obtain ⟨t,c,ex,bc,inv⟩ := loop d 0 w (by simp [w,setI,write]) start
  exact ⟨t,_,(ea.seq (eb.seq (ee.seq ev))).seq (ew.seq ex),by omega,by simpa using inv⟩

theorem physical {d k n} (xs : List Bool) (tape : Tape d n) (s : State) (dep : ℕ)
    (f : Fixed s) (zero : readR s 0=0) (hd : s.ints 0=d)
    (hx : 22<s.ints (ptr 42)) (hm : 22<s.ints (ptr 45))
    (q : Parameters k d) (i : Fin k) (x : Point d) (hs : readR s 12=q.scale i)
    (sample : ∀ j : Fin d,s.reals (s.ints (ptr 42)+j)=x j)
    (mean : ∀ j : Fin d,s.reals (s.ints (ptr 45)+1+j)=q.center i j) :
    ∃ u c, Executes xs tape (code.compile dep) s u c ∧ c≤168*d+48 ∧
      readR u 7=ObservedEM.radiusSq q i x ∧ Slice s u (counter dep) d := by
  obtain ⟨u,c,e,b,inv⟩ := runRadius xs tape s dep f zero (by rw [hs]; exact q.positive i) hd hx hm
  refine ⟨u,c,e,b,?_,inv⟩
  rw [inv.sum,← Fin.sum_univ_eq_sum_range]
  simp only [sample,mean,hs,ObservedEM.radiusSq,ObservedEM.z]

end SeparatedGMM.MachineEMRadius
