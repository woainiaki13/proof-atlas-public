import SeparatedGMM.MachineAnnulusOrdering

/-! A physical prefix query decides whether a mask's queried member is its least. -/
namespace SeparatedGMM.MachineAnnulusPrefix
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineAnnulusScan
open MachineAnnulusWitness MachineAnnulusMaximal
open scoped BigOperators

def addCell := Stmt.seq (.prim (.add 419 419 416) rfl) (.prim (.inc 416) rfl)
def scan := countdown 418 addCell

theorem sumExec {d n l} (xs : List Bool) (tape : Tape d n) (s : State) (values : Fin l → ℝ)
    (ptr : s.ints 419=2) (src : 8≤s.ints 416) (count : s.ints 418=l)
    (vals : ∀ i : Fin l, s.reals (s.ints 416+i)=values i) :
    ∃ t, Executes xs tape scan s t (40*l+8) ∧ t.reals 2=s.reals 2+∑ i,values i ∧
      (∀ j, j≠416 → j≠418 → t.ints j=s.ints j) ∧ (∀ j, j≠2 → t.reals j=s.reals j) ∧
      MachineAnnulusScan.IO s t := by
  induction l generalizing s with
  | zero => exact ⟨s,.untilDone (g:=.zero 418) count,by simp,fun _ _ _=>rfl,fun _ _=>rfl,⟨rfl,rfl,rfl,rfl⟩⟩
  | succ l ih =>
    let a := setI s 418 l
    let b := setR a 419 (realReg a 419+realReg a 416)
    let e := setI b 416 (b.ints 416+1)
    have dec_ : Executes xs tape (.prim (.dec 418) rfl) s a 8 := by apply Executes.prim; simp [a,Machine.step,place,setI,count]
    have add_ : Executes xs tape (.prim (.add 419 419 416) rfl) a b 8 := .prim rfl
    have inc_ : Executes xs tape (.prim (.inc 416) rfl) b e 8 := .prim rfl
    have next : e.ints 416=s.ints 416+1 := rfl
    have mem (j : ℕ) (ne : j≠2) : e.reals j=s.reals j := by simp [e,b,a,setI,setR,write,ptr,ne]
    have v0 : e.reals 2=s.reals 2+values 0 := by
      change write s.reals (s.ints 419) (s.reals (s.ints 419)+s.reals (s.ints 416)) 2=_
      simp [write,ptr,show s.reals (s.ints 416)=values 0 by simpa using vals 0]
    obtain ⟨t,ex,total,regs,keep,io⟩ := ih e (fun i=>values i.succ) ptr (by omega) rfl (fun i=>by
      rw [next,mem _ (by omega)]; simpa +arith using vals i.succ)
    have nz : ¬(Guard.zero 418).holds s := by change s.ints 418≠0; omega
    refine ⟨t,?_,?_,?_,fun j ne=>(keep j ne).trans (mem j ne),⟨io.samples,io.coins,io.inputPos,io.output⟩⟩
    · convert Executes.untilIter nz (dec_.seq (add_.seq inc_)) ex using 1; omega
    · rw [total,v0,Fin.sum_univ_succ]; ring
    · intro j p q; simpa [e,b,a,setI,setR,write,p,q] using regs j p q

def setup : List Assignment := [.copy 416 417,.copy 418 422,.const 419 2]
def command := Stmt.seq (assignments setup) (.seq (.prim (.literal 419 0) rfl) scan)

/-- The zero-sum test is exact for the observed binary mask. -/
theorem firstExec {d n m} (xs : List Bool) (tape : Tape d n) (s : State) (U : Finset (Fin m)) (j : Fin m)
    (ptr : 8≤s.ints 417) (idx : s.ints 422=j) (vals : ∀ i : Fin m, s.reals (s.ints 417+i)=mask U i) :
    ∃ t, Executes xs tape command s t (40*j.val+40) ∧ 0≤t.reals 2 ∧
      (t.reals 2=0 ↔ ∀ i∈U,j≤ i) ∧
      (∀ a, a≠416 → a≠418 → a≠419 → t.ints a=s.ints a) ∧
      (∀ a, a≠2 → t.reals a=s.reals a) ∧ MachineAnnulusScan.IO s t ∧ t.ints 419=2 := by
  let a := assigned s setup
  let b := setR a 419 0
  have zero : Executes xs tape (.prim (.literal 419 0) rfl) a b 8 := by apply Executes.prim; simp [b,Machine.step,place,setR]
  have br (l : ℕ) (ne : l≠2) : b.reals l=s.reals l := by change write s.reals 2 0 l=_; simp [write,ne]
  let V (i : Fin j.val) := mask U ⟨i.val,i.isLt.trans j.isLt⟩
  have pos (i : Fin j.val) : 0≤V i := by simp [V,mask]; split <;> norm_num
  obtain ⟨t,ex,total,reg,mem,io⟩ := sumExec xs tape b V rfl ptr idx (fun i=>by
    change b.reals (s.ints 417+i)=_; rw [br _ (by omega)]; exact vals ⟨i.val,i.isLt.trans j.isLt⟩)
  have val : t.reals 2=∑ i,V i := by
    rw [total]; change write s.reals 2 0 2+_= _; simp [write]
  refine ⟨t,?_,val ▸ Finset.sum_nonneg (fun i _=>pos i),?_,?_,fun l ne=>(mem _ ne).trans (br _ ne),
    ⟨io.samples,io.coins,io.inputPos,io.output⟩,reg 419 (by decide) (by decide)⟩
  · convert (assignmentsExec xs tape setup s).seq (zero.seq ex) using 1; change _=24+(8+(40*j.val+8)); omega
  · rw [val,Finset.sum_eq_zero_iff_of_nonneg (fun i _=>pos i)]
    simp only [Finset.mem_univ,true_implies]
    constructor
    · intro h i hi
      by_contra! lt
      have v := h ⟨i.val,lt⟩
      simp [V,mask,hi] at v
    · intro h i
      have no_ : (⟨i.val,i.isLt.trans j.isLt⟩ : Fin m)∉U := fun hit=> (not_le_of_gt i.isLt) (h _ hit)
      simp [V,mask,no_]
  · intro l p q r; rw [reg l p q]; simp [b,a,setup,assigned,Assignment.act,setI,setR,write,p,q,r]

noncomputable def first? {m E} [PseudoMetricSpace E] (X : Fin m → E) (w : ℕ) (j : Fin m) : Option (Finset (Fin m)) := by
  classical
  exact if h : ∃ U, Winner X w j U ∧ ∀ i∈U,j≤ i then some h.choose else none

theorem firstSpec {m E} [PseudoMetricSpace E] (X : Fin m → E) (w : ℕ) (j : Fin m) (U : Finset (Fin m)) :
    first? X w j=some U ↔ Winner X w j U ∧ ∀ i∈U,j≤ i := by
  classical
  unfold first?
  split
  · rename_i h
    constructor
    · intro eq; cases Option.some.inj eq; exact h.choose_spec
    · intro ok; congr 1; exact uniqueWinner h.choose_spec.1 ok.1
  · rename_i h; simp only [reduceCtorEq,false_iff]; exact fun u=>h ⟨U,u⟩

end SeparatedGMM.MachineAnnulusPrefix
