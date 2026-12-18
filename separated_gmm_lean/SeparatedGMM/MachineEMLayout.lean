import SeparatedGMM.MachineEMTrace
import SeparatedGMM.MachineNatural
import SeparatedGMM.ObservedEM

/-! Contiguous component rows and counted address arithmetic for the EM sweeps. -/
namespace SeparatedGMM.MachineEMLayout
open Machine MachineCompiler MachineInput MachineOutput MachineEMLoops
variable {k d n : ℕ}

def row (base d i : ℕ) := base+i*(d+2)
@[simp] theorem row_zero (base d : ℕ) : row base d 0=base := by simp [row]
theorem row_succ (base d i : ℕ) : row base d (i+1)=row base d i+1+d+1 := by simp [row,Nat.add_mul]; omega

structure Params (s : State) (base : ℕ) (q : Parameters k d) : Prop where
  weight : ∀ i : Fin k,s.reals (row base d i)=(q.weight i:ℝ)
  center : ∀ (i : Fin k) (j : Fin d),s.reals (row base d i+1+j)=q.center i j
  scale : ∀ i : Fin k,s.reals (row base d i+1+d)=(q.scale i:ℝ)

theorem Params.move {s t : State} {b} {q : Parameters k d} (h : Params s b q)
    (mem : ∀ j,b≤j → j<b+k*(d+2) → t.reals j=s.reals j) : Params t b q := by
  have between (i : Fin k) : i.val*(d+2)+(d+2)≤k*(d+2) := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right (d+2) i.isLt
  constructor
  · intro i; rw [mem _ (by unfold row; omega) (by have := between i; unfold row; omega),h.weight i]
  · intro i j; rw [mem _ (by unfold row; omega) (by have := between i; unfold row; omega),h.center i j]
  · intro i; rw [mem _ (by unfold row; omega) (by have := between i; unfold row; omega),h.scale i]

theorem words_add (v : ℕ→ℝ) (b m a : ℕ) : MachineBuffer.words v b (m+a)=
    MachineBuffer.words v b m++MachineBuffer.words v (b+m) a := by
  simp [MachineBuffer.words,List.ofFn_add,Nat.add_assoc]

theorem Params.serial {s : State} {b} {q : Parameters k d} (h : Params s b q) :
    MachineBuffer.words s.reals b (k*(d+2))=q.words := by
  let items (i : Fin k) := [(q.weight i:ℝ)]++List.ofFn (q.center i)++[(q.scale i:ℝ)]
  have item (i : Fin k) : MachineBuffer.words s.reals (row b d i) (d+2)=items i := by
    rw [show d+2=1+(d+1) by omega,words_add,words_add]
    simp [items,MachineBuffer.words,h.weight,h.scale,h.center,List.ofFn_succ]
  have rec' (a l : ℕ) (eq : a+l=k) :
      MachineBuffer.words s.reals (row b d a) (l*(d+2))=
        (List.ofFn (fun j : Fin l => items ⟨a+j,by omega⟩)).flatten := by
    induction l generalizing a with
    | zero => simp
    | succ l ih =>
      rw [Nat.succ_mul,Nat.add_comm (l*(d+2)) _,words_add,List.ofFn_succ,List.flatten_cons]
      have hl : a<k := by omega
      rw [show (row b d a+(d+2))=row b d (a+1) by rw [row_succ]; omega]
      rw [show row b d a=row b d (⟨a,hl⟩:Fin k) from rfl,item,ih (a+1) (by omega)]
      congr 1
      apply congrArg List.flatten
      apply congrArg List.ofFn
      funext j
      congr 1; apply Fin.ext; simp; omega
  simpa [Parameters.words,items] using rec' 0 k (by omega)

def advanceByDimension (p : ℕ) := Block.bounded .dim (.op (.bump p))
def scalePointer (dst src : ℕ) : Block := .seq (.op (.move dst src)) (.seq (.op (.bump dst))
  (.seq (advanceByDimension dst) .skip))

/-- Consuming an integer dimension counter does not alter any real cell. The
only integer writes are the temporary counter and the specified pointer. -/
theorem dimensionExec (xs : List Bool) (tape : Tape d n) (s : State) (dep p : ℕ) (hd : s.ints 0=d) :
    ∃ t, Executes xs tape ((advanceByDimension p).compile dep) s t (32*d+16) ∧
      t.ints (ptr p)=s.ints (ptr p)+d ∧
      (∀ j,j≠counter dep → j≠ptr p → t.ints j=s.ints j) ∧ MachineNatural.SameData s t := by
  let a := setI s (counter dep) d
  have cp : Executes xs tape (.prim (.icopy (counter dep) 0) rfl) s a 8 := by
    apply Executes.prim; simp [a,setI,step,place,hd]
  obtain ⟨t,ex,val,_,keep,fr⟩ := MachineNatural.transferExec xs tape (counter dep) (ptr p)
    (by unfold counter ptr; omega) d a (by simp [a,setI,write])
  refine ⟨t,?_,?_,?_,fr⟩
  · convert cp.seq ex using 1; omega
  · simpa [a,setI,write,show ptr p≠counter dep by unfold ptr counter; omega] using val
  · intro j h1 h2; simpa [a,setI,write,h1] using keep j h1 h2

theorem scalePtrExec (xs : List Bool) (tape : Tape d n) (s : State) (dep dst src : ℕ) (hd : s.ints 0=d) :
    ∃ t, Executes xs tape ((scalePointer dst src).compile dep) s t (32*d+32) ∧
      t.ints (ptr dst)=s.ints (ptr src)+1+d ∧
      (∀ j,j≠counter dep → j≠ptr dst → t.ints j=s.ints j) ∧ MachineNatural.SameData s t := by
  let a := setI s (ptr dst) (s.ints (ptr src))
  let b := setI a (ptr dst) (a.ints (ptr dst)+1)
  have ea : Executes xs tape (.prim (.icopy (ptr dst) (ptr src)) rfl) s a 8 := .prim rfl
  have eb : Executes xs tape (.prim (.inc (ptr dst)) rfl) a b 8 := .prim rfl
  obtain ⟨t,ex,val,keep,fr⟩ := dimensionExec xs tape b dep dst (by simpa [b,a,setI,write,show 0≠ptr dst by unfold ptr; omega] using hd)
  refine ⟨t,?_,by simpa [b,a,setI,write] using val,?_,fr⟩
  · convert ea.seq (eb.seq (ex.seq (.skip t))) using 1; omega
  · intro j h1 h2; simpa [b,a,setI,write,h2] using keep j h1 h2

/-- Invariant rule for actual bounded blocks with data-dependent branches in
the body. The uniform charge certificate is independent of this value proof. -/
theorem counted (xs : List Bool) (tape : Tape d n) (dep : ℕ) (size : Bound) (body : Block)
    (s : State) (m : ℕ) (hm : s.ints size.reg=m) (I : ℕ→State→Prop)
    (start : I 0 (setI s (counter dep) m))
    (step_ : ∀ i < m,∀ u, I i u → u.ints (counter dep)=m-i →
      ∃ v c, Executes xs tape (body.compile (dep+1)) (setI u (counter dep) (m-(i+1))) v c ∧
        I (i+1) v ∧ v.ints (counter dep)=m-(i+1)) :
    ∃ t c, Executes xs tape ((Block.bounded size body).compile dep) s t c ∧ I m t := by
  let ctr := counter dep
  have loop (r i : ℕ) (u : State) (inv : I i u) (cnt : u.ints ctr=r) (eq : i+r=m) :
      ∃ t c, Executes xs tape (countdown ctr (body.compile (dep+1))) u t c ∧ I m t := by
    induction r generalizing i u with
    | zero => exact ⟨u,8,.untilDone (g:=.zero ctr) cnt,by simpa using eq ▸ inv⟩
    | succ r ih =>
      obtain ⟨v,c,ex,vi,vc⟩ := step_ i (by omega) u inv (by change u.ints ctr=_; omega)
      have rem : m-(i+1)=r := by omega
      rw [rem] at ex vc
      obtain ⟨t,e,et,it⟩ := ih (i+1) v vi vc (by omega)
      have dec : Executes xs tape (.prim (.dec ctr) rfl) u (setI u ctr r) 8 := by
        apply Executes.prim; simp [Machine.step,place,setI,cnt]
      have nz : ¬(Guard.zero ctr).holds u := by change u.ints ctr≠0; omega
      exact ⟨_,_,.untilIter nz (dec.seq ex) et,it⟩
  have cp : Executes xs tape (.prim (.icopy ctr size.reg) rfl) s (setI s ctr m) 8 := by
    apply Executes.prim; simp [Machine.step,place,setI,hm]
  obtain ⟨t,c,ex,inv⟩ := loop m 0 _ start (by simp [ctr,setI,write]) (by simp)
  exact ⟨t,_,cp.seq ex,inv⟩

end SeparatedGMM.MachineEMLayout
