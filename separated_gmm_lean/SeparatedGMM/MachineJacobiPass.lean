import SeparatedGMM.MachineJacobiPrepare

/-! Install the row or column pointers and execute one entire Jacobi matrix pass. -/
noncomputable section
namespace SeparatedGMM.MachineJacobiPass
open Machine MachineCompiler MachineInput MachineSigns MachineEMArith MachineEMLoops
open MachineBasinNearest (Atom block runBlock blockExec)
open MachineJacobiPlane (Stored address index start stride)
open MachineJacobiPivot (width)
open MachineJacobiStride (word active safeCell)
open JacobiLoop
variable {m : ℕ}

def setup (rows : Bool) (left right : ℕ) : List Atom :=
  [.mov 240 left,.mov 242 left,.inc 242,.mov 244 right,.mov 246 right,.inc 246,.mov 722 700,
    if rows then .num 721 2 else .mov 721 809]
def code (rows : Bool) (x y : ℕ) := Stmt.seq (block (setup rows x y)) MachineJacobiStride.code

structure Frame (s t : State) (base n : ℕ) : Prop extends MachineBasinNearest.IO s t where
  ints : ∀ j, ¬active j → (j<721 ∨ 723<j) → t.ints j=s.ints j
  cells : ∀ j, safeCell j → (j<base ∨ base+2*(n*n)≤j) → t.reals j=s.reals j

theorem Frame.fixed {s t : State} {b n : ℕ} (h : Frame s t b n) (f : Fixed s) : Fixed t := by
  intro j hj
  have le : ptr j≤224 := by unfold ptr; omega
  exact (h.ints _ (by unfold active;omega) (by omega)).trans (f j hj)

theorem Frame.coeff {s t : State} {b n : ℕ} (h : Frame s t b n) (lo : 22<b) :
    t.reals 7=s.reals 7 ∧ t.reals 8=s.reals 8 ∧ word t 9=word s 9 := by
  have keep (j : ℕ) (hj : 7≤j ∧ j≤10) : t.reals j=s.reals j :=
    h.cells j (by unfold safeCell;omega) (.inl (by omega))
  exact ⟨keep _ (by decide),keep _ (by decide),by simp [word,keep 9 (by decide),keep 10 (by decide)]⟩

theorem Frame.other {s t : State} {b v : ℕ} (h : Frame s t b (width m)) (lo : 22<v)
    (sep : b+2*(width m*width m)≤v ∨ v+2*(width m*width m)≤b)
    {A : Mat m} (st : Stored s v A) : Stored t v A := by
  intro i j
  have iv : index i<width m := (finSumFinEquiv i).isLt
  have jv : index j<width m := (finSumFinEquiv j).isLt
  have end_ : index i*width m+index j<width m*width m := by
    calc _ < (index i+1)*width m := by rw [Nat.add_mul,one_mul];omega
         _ ≤ _ := Nat.mul_le_mul_right _ iv
  have a : v≤address v i j := by simp [address]
  have bnd : address v i j+1<v+2*(width m*width m) := by unfold address;omega
  have same (p : ℕ) (hp : p=address v i j ∨ p=address v i j+1) : t.reals p=s.reals p :=
    h.cells p (.inr (.inr (.inr (.inr (by omega))))) (by omega)
  rw [←st i j]
  simp [word,same _ (.inl rfl),same _ (.inr rfl)]

theorem execute {d l} (xs : List Bool) (tape : Tape d l) (s : State) (rows : Bool) (base x y : ℕ)
    (A : Mat m) (i j : Idx m) (ne : i≠j) (lo : 22<base) (fx : Fixed s) (st : Stored s base A)
    (xl : 800≤x) (yl : 800≤y) (xi : s.ints x=start rows base (width m) (index i))
    (yj : s.ints y=start rows base (width m) (index j))
    (cnt : s.ints 700=width m) (stp : s.ints 809=2*width m) :
    ∃ t c, Executes xs tape (code rows x y) s t c ∧
      c≤(56*stride rows (width m)+872)*width m+72 ∧ Frame s t base (width m) ∧
      Stored t base (MachineJacobiPlane.updated rows A i j (s.reals 7) (s.reals 8) (word s 9)) := by
  let v := runBlock (setup rows x y) s
  have k (a : ℕ) (ha : ¬active a) (hb : a≠721) (hc : a≠722) : v.ints a=s.ints a := by
    simp only [active,not_or] at ha
    cases rows <;> simp [v,setup,runBlock,Atom.act,setI,write,ha,hb,hc]
  have vf : Fixed v := fun a ha => (k _ (by unfold active ptr;omega) (by unfold ptr;omega) (by unfold ptr;omega)).trans (fx a ha)
  have sep : index i≠index j := fun eq => ne (finSumFinEquiv.injective (Fin.ext eq))
  have pos : 0<width m := by unfold width;omega
  have separated : MachineJacobiStride.apart (start rows base (width m) (index i)) (start rows base (width m) (index j)) := by
    by_cases lt : index i < index j
    · have ord := Nat.mul_lt_mul_of_pos_right lt pos
      cases rows <;> simp [start,MachineJacobiStride.apart] <;> omega
    · have ord := Nat.mul_lt_mul_of_pos_right (show index j < index i by omega) pos
      cases rows <;> simp [start,MachineJacobiStride.apart] <;> omega
  have vp : MachineJacobiMix.Pointers v (start rows base (width m) (index i)) (start rows base (width m) (index j)) := by
    have n (n : ℕ) (hn : n≤722) : y≠n := by omega
    refine ⟨vf,?_,?_,?_,?_,?_,?_,separated⟩
    · cases rows <;> simpa [v,setup,runBlock,Atom.act,setI,write,ptr] using xi
    · cases rows <;> simp [v,setup,runBlock,Atom.act,setI,write,ptr,xi,show x≠240 by omega]
    · cases rows <;> simpa (disch := decide) [v,setup,runBlock,Atom.act,setI,write,ptr,n] using yj
    · cases rows <;> simp (disch := decide) [v,setup,runBlock,Atom.act,setI,write,ptr,n,yj]
    all_goals cases rows <;> simp [start] <;> omega
  have vc : v.ints 722=width m := by cases rows <;> simpa [v,setup,runBlock,Atom.act,setI,write] using cnt
  have vd : v.ints 721=stride rows (width m) := by cases rows <;> simp [v,setup,runBlock,Atom.act,setI,write,stride,stp]
  have ve : v.reals=s.reals := by cases rows <;> rfl
  have vw (k : ℕ) : word v k=word s k := by simp [word,ve]
  have vst : Stored v base A := fun i j => (vw _).trans (st i j)
  obtain ⟨t,c,e,cap,f,store⟩ := MachineJacobiPlane.execute xs tape v rows base A i j ne lo vst vp vc vd
  refine ⟨t,_,(blockExec xs tape (setup rows x y) s).seq e,?_,⟨(MachineBasinNearest.runIO _ _).trans f.toIO,
    fun j ha hb => (f.ints _ ha (by omega) (by omega)).trans (k j ha (by omega) (by omega)),
    fun j hj q => (f.cells j hj q).trans (congrFun ve j)⟩,?_⟩
  · change 64+c≤_;omega
  · simpa [ve,vw] using store

end SeparatedGMM.MachineJacobiPass
