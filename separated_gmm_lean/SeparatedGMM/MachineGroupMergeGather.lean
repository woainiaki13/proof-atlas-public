import SeparatedGMM.MachineGroupMergeGatherScan

/-! Output the first k selected center vectors, in increasing record order,
and fill all unused rows with zero. Only the coordinate fields are copied. -/
noncomputable section
namespace SeparatedGMM.MachineGroupMergeGather
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineBasinNearest MachineGroupMerge

def setup : List Atom := [.mov 1150 1102,.mov 1151 1121,.mov 1152 1122,.mov 1153 1120,
  .mov 1154 1100,.num 1157 0,.lit 1157 0]
def pad := Stmt.seq (MachineNatural.mul 1155 1153 1101 1154 1156) (vector false)
def program := Stmt.seq (block setup) (.seq stage pad)
def bound (d m k : ℕ) := 56+stageBound d m+((40+32*d)*k+24)+(48*(k*d)+8)

/-- Read the 0/1 key vector and the original interleaved records; emit
exactly k center rows for every possible number of selected keys. -/
theorem execute {D n d m k} (xs : List Bool) (tape : Tape D n) (s : State) (U : Finset (Fin m))
    (X : Fin m → Point d) (src dst flags : ℕ) (size : s.ints 1100=m) (dim : s.ints 1101=d)
    (source : s.ints 1102=src) (num : s.ints 1120=k) (dest : s.ints 1121=dst) (bits : s.ints 1122=flags)
    (sl : 1≤src) (sep : src+m*(d+1)≤dst) (end_ : dst+k*d≤flags)
    (data_ : ∀ i : Fin m,∀ j : Fin d,s.reals (src+i.val*(d+1)+j.val)=X i j)
    (flag : ∀ i : Fin m,s.reals (flags+i.val)=(if i∈U then 1 else 0)) :
    ∃ t c, Executes xs tape program s t c ∧ c≤bound d m k ∧ Frame s t dst (k*d) ∧
      ∀ i : Fin k,∀ j : Fin d,t.reals (dst+i.val*d+j.val)=pick U X i.val j := by
  let a := runBlock setup s
  have ai (z : ℕ) (h : kept z) : a.ints z=s.ints z := by
    have ne (j : ℕ) (lo : 1150≤j) (hi : j≤1157) : z≠j := by omega
    simp [a,setup,runBlock,Atom.act,setI,setR,write,ne]
  have ar (z : ℕ) (pos : 1≤z) : a.reals z=s.reals z := by
    simp [a,setup,runBlock,Atom.act,setI,setR,write,show z≠0 by omega]
  obtain ⟨b,q,eb,bq,scan⟩:=scanExec xs tape a U X src dst flags ((ai _ (by decide)).trans dim)
    source dest bits num size rfl (by simp [a,setup,runBlock,Atom.act,setI,setR,write]) sl sep end_
    (fun i j=>(ar _ (by omega)).trans (data_ i j)) (fun i=>(ar _ (by omega)).trans (flag i))
  let f := min k U.card
  have fle : f≤k := min_le_left ..
  have dimb := (scan.ints _ (by decide)).trans ((ai _ (by decide)).trans dim)
  obtain ⟨u,eu,len,ui,dat⟩:=MachineNatural.mulExec xs tape 1155 1153 1101 1154 1156 b
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have rm : b.ints 1153=k-f := scan.remaining
  rw [rm,dimb] at len eu
  have out : u.ints 1151=dst+f*d := (ui _ (by decide) (by decide) (by decide)).trans scan.full
  obtain ⟨t,et,frame,zero⟩:=vectorExec xs tape u false len (by simp)
  have total : f*d+(k-f)*d=k*d := by rw [←Nat.add_mul, Nat.add_sub_of_le fle]
  have its (z : ℕ) (hz : kept z) := (frame.ints z (by omega) (by omega) (by omega)).trans
    ((ui z (by omega) (by omega) (by omega)).trans ((scan.ints z hz).trans (ai z hz)))
  have io : IO b u := ⟨dat.2.2.1,dat.2.2.2.1,dat.2.2.2.2,dat.2.1⟩
  refine ⟨t,_,(blockExec xs tape setup s).seq (eb.seq (eu.seq et)),?_,
    ⟨(((runIO setup s).trans scan.toFrame.toIO).trans io).trans frame.toIO,its,?_⟩,?_⟩
  · have a₁ := Nat.mul_le_mul_left (40+32*d) (show k-f≤k from Nat.sub_le ..)
    have a₂ := Nat.mul_le_mul_right d (show k-f≤k from Nat.sub_le ..)
    change 8*7+(q+((40+32*d)*(k-f)+24+(48*((k-f)*d)+8)))≤_;unfold bound;omega
  · intro z lo h; rw [frame.cells _ (by rw [out];omega),dat.1]
    exact (scan.cells _ lo (by change z<dst ∨ dst+f*d≤z;omega)).trans (ar _ lo)
  · intro i j
    by_cases old : i.val<f
    · have e := Nat.mul_le_mul_right d old;rw [Nat.succ_mul] at e
      rw [frame.cells _ (Or.inl (by rw [out];have := j.isLt;omega)),dat.1]
      exact scan.values i.val old j
    · have kEnd := Nat.mul_le_mul_right d i.isLt;rw [Nat.succ_mul] at kEnd
      have start := Nat.mul_le_mul_right d (show f ≤ i.val by omega)
      let offset := i.val*d+j.val-f*d
      have hj := j.isLt
      have oz : offset<(k-f)*d := by dsimp [offset];omega
      have at_ : u.ints 1151+offset=dst+i.val*d+j.val := by rw [out];dsimp [offset];omega
      have miss : ¬i.val<U.card := by dsimp [f] at old;have := i.isLt;omega
      simpa [at_,pick,miss] using zero offset oz

theorem polynomial (d m k : ℕ) : bound d m k≤900*(d+m+k+1)^2 := by
  unfold bound stageBound recordBound
  ring_nf;omega

end SeparatedGMM.MachineGroupMergeGather
