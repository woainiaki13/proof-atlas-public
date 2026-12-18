import SeparatedGMM.MachineGroupMergeGatherVector
import SeparatedGMM.MachineGroupRecords
import SeparatedGMM.MachineSavedMask

/-! Read the centers and scales at their actual positions in the packed phase
history. One scan step removes the trailing scale from a point row and applies
the observed activation test to that scale. -/
noncomputable section
namespace SeparatedGMM.MachineSavedMaskRecord
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineGroupRecords PhaseRecovery MachineBasinNearest

theorem atPack {p start} (l : List (Estimate (Vec p))) (v : ℕ→ℝ) (saved : stores v start (words l))
    (i : Fin l.length) :
    (∀ j : Fin p,v (start+i.val*(p+1)+j.val)=(l.get i).center j) ∧
      v (start+i.val*(p+1)+p)=(l.get i).scale := by
  induction l generalizing start with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    change stores v start (pack x++words xs) at saved
    cases i using Fin.cases with
    | zero =>
      have a (j : ℕ) (h : j<p+1) : v (start+j)=(pack x)[j]'(by simpa using h) := by
        have lt : j<(pack x).length := by simpa using h
        rw [saved, List.getElem_append_left lt]; simp only [List.length_append]; omega
      constructor
      · intro j
        simpa [pack,List.getElem_append_left, j.isLt] using a j (by omega)
      · simpa [pack,List.getElem_append_right] using a p (by omega)
    | succ j =>
      have h : stores v (start+(p+1)) (words xs) := by
        intro x' hx
        have ok : p+1+x'<(pack x++words xs).length := by rw [List.length_append,packLength]; omega
        have val := saved _ ok
        rw [List.getElem_append_right (by simp)] at val
        simp only [packLength,Nat.add_sub_cancel_left] at val
        simpa only [Nat.add_assoc] using val
      have val := ih h j
      simpa [Fin.val_succ,Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using val

def choose := Stmt.branch (.le 1150 1860) (.prim (.copy 1864 1150) rfl) (.prim (.literal 1864 (-1)) rfl)
def radius := Stmt.seq choose (.prim (.mul 1864 1864 1861) rfl)
def bump : List Assignment := [.inc 1150,.inc 1864]
def one := Stmt.seq (.prim (.icopy 1155 1024) rfl) (.seq (MachineGroupMergeGather.vector true) (.seq radius (assignments bump)))
abbrev kept (j : ℕ) := j≠1150 ∧ j≠1151 ∧ j≠1155 ∧ j≠1864
def adjusted (value cut coef : ℝ) := (if value≤cut then value else -1)*coef

theorem radiusExec {D n} (xs : List Bool) (tape : Tape D n) (s : State)
    (sep : s.ints 1864≠s.ints 1861) : ∃ t c,Executes xs tape radius s t c ∧ c≤32 ∧ t.ints=s.ints ∧
      t.reals (s.ints 1864)=adjusted (realReg s 1150) (realReg s 1860) (realReg s 1861) ∧
      (∀ j,j≠s.ints 1864 → t.reals j=s.reals j) ∧ IO s t := by
  let σ := realReg s 1150
  let cut := realReg s 1860
  let u := setR s 1864 (if σ≤cut then σ else -1)
  have ch : ∃ c,Executes xs tape choose s u c ∧ c≤24 := by
    by_cases h : σ≤cut
    · refine ⟨_,.yes (g:=.le 1150 1860) (p:=8) h ?_,by decide⟩
      apply Executes.prim; simp only [u,if_pos h]; rfl
    · refine ⟨_,.no (g:=.le 1150 1860) (p:=8) h ?_,by decide⟩
      apply Executes.prim; simp [u,h,step,place,setR]
  obtain ⟨c,ex,b⟩:=ch
  let t := setR u 1864 (realReg u 1864*realReg u 1861)
  have mul_ : Executes xs tape (.prim (.mul 1864 1864 1861) rfl) u t 8 := .prim rfl
  exact ⟨t,_,ex.seq mul_,by omega,rfl,by simp [t,u,setR,realReg,write,Ne.symm sep,adjusted,σ,cut],
    fun j hj=>by simp [t,u,setR,write,hj],⟨rfl,rfl,rfl,rfl⟩⟩

structure Record (s t : State) (p : ℕ) : Prop extends IO s t where
  src : t.ints 1150=s.ints 1150+(p+1)
  dst : t.ints 1151=s.ints 1151+p
  rad : t.ints 1864=s.ints 1864+1
  regs : ∀ j,kept j → t.ints j=s.ints j
  cells : ∀ z,(z<s.ints 1151 ∨ s.ints 1151+p≤z) → z≠s.ints 1864 → t.reals z=s.reals z
  coords : ∀ j<p,t.reals (s.ints 1151+j)=s.reals (s.ints 1150+j)
  value : t.reals (s.ints 1864)=adjusted (s.reals (s.ints 1150+p)) (realReg s 1860) (realReg s 1861)

theorem oneExec {D n p} (xs : List Bool) (tape : Tape D n) (s : State) (dim : s.ints 1024=p)
    (srcEnd : s.ints 1150+p<s.ints 1151) (destEnd : s.ints 1151+p≤s.ints 1864)
    (cut : s.ints 1860<s.ints 1151) (factor : s.ints 1861<s.ints 1151) :
    ∃ t c,Executes xs tape one s t c ∧ c≤48*p+64 ∧ Record s t p := by
  let a := setI s 1155 p
  have ea : Executes xs tape (.prim (.icopy 1155 1024) rfl) s a 8 := by apply Executes.prim; simp [a,step,place,setI,dim]
  obtain ⟨v,ev,f,coords⟩ := MachineGroupMergeGather.vectorExec xs tape a true rfl (fun _=>by exact srcEnd.le)
  have vi (j : ℕ) (hs : j≠1150) (ho : j≠1151) (hc : j≠1155) : v.ints j=s.ints j := by
    rw [f.ints j hs ho hc]; simp [a,setI,write,hc]
  have next : v.ints 1150=s.ints 1150+p := f.src
  have dst : v.ints 1151=s.ints 1151+p := f.out
  have mem (j : ℕ) (hi : j<s.ints 1151 ∨ s.ints 1151+p≤j) : v.reals j=s.reals j := f.cells _ hi
  obtain ⟨w,c,ew,bc,wi,wv,wm,ws⟩ := radiusExec xs tape v (by rw [vi _ (by decide) (by decide) (by decide),vi _ (by decide) (by decide) (by decide)];omega)
  let t := assigned w bump
  have et := assignmentsExec xs tape bump w
  have q (j : ℕ) (h : j≠1864) : t.ints j=if j=1150 then v.ints 1150+1 else v.ints j := by
    simp [t,bump,assigned,Assignment.act,setI,write,h,wi]
  have rad : v.ints 1864=s.ints 1864 := vi _ (by decide) (by decide) (by decide)
  refine ⟨t,_,ea.seq (ev.seq (ew.seq et)),?_,⟨⟨ws.samples.trans f.samples,ws.coins.trans f.coins,ws.output.trans f.output,ws.inputPos.trans f.inputPos⟩,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · change 8+(48*p+8+(c+16))≤_; omega
  · simp [q 1150 (by decide),next,Nat.add_assoc]
  · simp [q 1151 (by decide),dst]
  · simp [t,bump,assigned,Assignment.act,setI,write,wi,rad]
  · intro j h; simpa [q j h.2.2.2,h.1] using vi j h.1 h.2.1 h.2.2.1
  · intro j h ne; exact (wm j (rad ▸ ne)).trans (mem j h)
  · intro j hj; exact (wm _ (by rw [rad];omega)).trans (coords j hj)
  · change w.reals (s.ints 1864)=_
    rw [←rad,wv]; unfold realReg; rw [next,vi 1860 (by decide) (by decide) (by decide),vi 1861 (by decide) (by decide) (by decide)]
    rw [mem _ (Or.inl srcEnd),mem _ (Or.inl cut),mem _ (Or.inl factor)]

end SeparatedGMM.MachineSavedMaskRecord
