import SeparatedGMM.MachineGroupMergeEdgesCell

/-! Fill a complete adjacency row by streaming over the coordinate-and-scale records. -/
noncomputable section
namespace SeparatedGMM.MachineGroupMergeEdges
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineBasin MachineBasinNearest

theorem Ready.transfer {s t : State} {d : ℕ} (r : Ready s d)
    (regs : ∀ z, z=472 ∨ z=482 ∨ z=483 ∨ (1110≤z ∧ z≤1113) → t.ints z=s.ints z)
    (unit : t.reals 3=s.reals 3) : Ready t d :=
  ⟨(regs _ (by decide)).trans r.width,(regs _ (by decide)).trans r.accum,(regs _ (by decide)).trans r.tmp,
    (regs _ (by decide)).trans r.limit,(regs _ (by decide)).trans r.unitPtr,(regs _ (by decide)).trans r.rowPtr,
    (regs _ (by decide)).trans r.colPtr,unit.trans r.unit⟩

def outside (base len z : ℕ) := z<base ∨ base+len≤z
abbrev keepRow (z : ℕ) := keepKernel z ∧ z≠1109

structure RowFrame (s t : State) (dst len : ℕ) : Prop extends IO s t where
  dest : t.ints 1107=dst+len
  ints : ∀ z, keepRow z → t.ints z=s.ints z
  cells : ∀ z, 3≤z → z≠6 → outside dst len z → t.reals z=s.reals z

def row := countdown 1109 cell
def rowBound (d m : ℕ) := (cellBound d+24)*m+8

theorem rowExec {dim n d m} (xs : List Bool) (tape : Tape dim n) (s : State) (i : ℕ)
    (x : Point d) (Y : Fin m → Point d) (sx : ℝ) (sc : Fin m → ℝ) (D : ℝ)
    (left src dst cm : ℕ) (r : Ready s d) (ll : 8≤left) (sl : 8≤src) (dl : 8≤dst) (cl : 8≤cm)
    (le_ : left+d<dst) (se : src+m*(d+1)≤dst) (de : cm<dst)
    (lp : s.ints 473=left) (rp : s.ints 476=src) (dp : s.ints 1107=dst) (cp : s.ints 1104=cm)
    (cnt : s.ints 1109=m) (ri : s.reals 5=(i:ℝ)) (ci : s.reals 6=0) (th : s.reals cm=D)
    (xv : ∀ z : Fin d,s.reals (left+z.val)=x z) (xsig : s.reals (left+d)=sx)
    (yv : ∀ b : Fin m,∀ z : Fin d,s.reals (src+b.val*(d+1)+z.val)=Y b z)
    (ysig : ∀ b : Fin m,s.reals (src+b.val*(d+1)+d)=sc b) :
    ∃ t c, Executes xs tape row s t c ∧ c≤rowBound d m ∧ RowFrame s t dst m ∧
      ∀ b : Fin m,t.reals (dst+b.val)=mark i b.val (Parameters.dist₂ x (Y b)) sx (sc b) D := by
  let inv (j : ℕ) (u : State) := RowFrame s u dst j ∧ u.ints 476=src+j*(d+1) ∧ u.reals 6=(j:ℝ) ∧
    ∀ z : Fin m,z.val<j → u.reals (dst+z.val)=mark i z.val (Parameters.dist₂ x (Y z)) sx (sc z) D
  have start : inv 0 s := ⟨⟨IO.refl _,by simpa using dp,fun _ _=>rfl,fun _ _ _ _=>rfl⟩,
    by simpa using rp,by simpa using ci,by simp⟩
  have step (j : ℕ) (hj : j<m) (u : State) (ok : inv j u) (_ : u.ints 1109=m-j) :
      ∃ t c, Executes xs tape cell (setI u 1109 (m-(j+1))) t c ∧ c≤cellBound d ∧
        inv (j+1) t ∧ t.ints 1109=m-(j+1) := by
    let v := setI u 1109 (m-(j+1))
    let b : Fin m := ⟨j,hj⟩
    obtain ⟨fr,sp,idx,old⟩ := ok
    have vi (z : ℕ) (ne : z≠1109) : v.ints z=u.ints z := by simp [v,setI,write,ne]
    have keep (z : ℕ) (hz : keepRow z) := (vi z hz.2).trans (fr.ints z hz)
    have mem (z : ℕ) (lo : 3≤z) (n6 : z≠6) (hi : z<dst) : v.reals z=s.reals z :=
      fr.cells _ lo n6 (Or.inl hi)
    have ready := r.transfer (fun z hz=>keep _ (by unfold keepRow keepKernel;omega)) (mem _ (by decide) (by decide) (by omega))
    have sr := (vi 476 (by decide)).trans sp
    have so := (vi 1107 (by decide)).trans fr.dest
    have leftEq := (keep 473 (by decide)).trans lp
    have thEq := (keep 1104 (by decide)).trans cp
    have top := Nat.mul_le_mul_right (d+1) hj
    rw [Nat.succ_mul] at top
    have xl' (a : Fin d) : v.reals (v.ints 473+a.val)=x a := by
      rw [leftEq]; exact (mem _ (by omega) (by omega) (by have := a.isLt;omega)).trans (xv a)
    have yr' (a : Fin d) : v.reals (v.ints 476+a.val)=Y b a := by
      rw [sr]; exact (mem _ (by omega) (by omega) (by have := a.isLt;omega)).trans (yv b a)
    have xsc : v.reals (v.ints 473+d)=sx := by rw [leftEq]; exact (mem _ (by omega) (by omega) le_).trans xsig
    have ysc : v.reals (v.ints 476+d)=sc b := by rw [sr];exact (mem _ (by omega) (by omega) (by omega)).trans (ysig b)
    have th' : realReg v 1104=D := by rw [realReg,thEq];exact (mem _ (by omega) (by omega) de).trans th
    obtain ⟨t,cost,ex,bd,val,f⟩ := cellExec xs tape v i j x (Y b) sx (sc b) D ready
      (by rw [leftEq];omega) (by rw [sr];omega) (by rw [so];omega) (by rw [thEq];omega)
      xl' yr' xsc ysc th' ((mem 5 (by decide) (by decide) (by omega)).trans ri) idx
    refine ⟨t,cost,ex,bd,⟨⟨fr.toIO.trans ((show IO u v from ⟨rfl,rfl,rfl,rfl⟩).trans f.toIO),
      by rw [f.dest,so];omega,fun z hz => (f.ints z hz.1).trans (keep z hz),?_⟩,?_,?_,?_⟩,?_⟩
    · intro z lo n6 out_;unfold outside at out_
      exact (f.cells _ (by omega) (by omega) n6 (by rw [so];omega)).trans (fr.cells _ lo n6 (by unfold outside;omega))
    · rw [f.column,sr,Nat.succ_mul];omega
    · rw [f.colIndex];change u.reals 6+1=_;simp [idx]
    · intro z hz
      by_cases eq : z.val=j
      · simpa [so,show z=b from Fin.ext eq,b] using val
      exact (f.cells _ (by omega) (by omega) (by omega) (by rw [so];omega)).trans (old z (by omega))
    · exact (f.ints 1109 (by decide)).trans (by simp [v,setI,write])
  obtain ⟨t,c,ex,bc,⟨f,_,_,vals⟩,_⟩ := finiteLoop xs tape cell 1109 m (cellBound d) inv step 0 (by omega) s start (by simpa using cnt)
  exact ⟨t,c,ex,by simpa [rowBound] using bc,f,fun b=>vals b b.isLt⟩

end SeparatedGMM.MachineGroupMergeEdges
