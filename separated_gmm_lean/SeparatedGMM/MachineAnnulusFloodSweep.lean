import SeparatedGMM.MachineAnnulusFloodRow

/-! One full out-of-place synchronous expansion of a threshold component.
The input and output masks occupy disjoint length-m slices above the distance
matrix. The radius can point directly into that matrix. -/
namespace SeparatedGMM.MachineAnnulusFloodSweep
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineAnnulusScan
open MachineAnnulusWitness MachineAnnulusFloodRow

/-- Counted-loop induction with data-dependent cost per iteration. -/
theorem boundedLoop {d n} (xs : List Bool) (tape : Tape d n) (body : Stmt) (ctr m B : ℕ)
    (I : ℕ → State → Prop)
    (step_ : ∀ i<m, ∀ s, I i s → s.ints ctr=m-i →
      ∃ t c, Executes xs tape body (setI s ctr (m-(i+1))) t c ∧ c≤B ∧ I (i+1) t ∧ t.ints ctr=m-(i+1)) :
    ∀ i≤m, ∀ s, I i s → s.ints ctr=m-i → ∃ t c, Executes xs tape (countdown ctr body) s t c ∧
      c≤(B+24)*(m-i)+8 ∧ I m t ∧ t.ints ctr=0 := by
  suffices rec : ∀ l i, i+l=m → ∀ s, I i s → s.ints ctr=l → ∃ t c,
      Executes xs tape (countdown ctr body) s t c ∧ c≤(B+24)*l+8 ∧ I m t ∧ t.ints ctr=0 by
    intro i hi s inv cn; exact rec (m-i) i (by omega) s inv cn
  intro l
  induction l with
  | zero =>
    intro i e s inv cn
    have eq : i=m := by omega
    exact ⟨s,8,.untilDone (g:=.zero ctr) cn,by simp,eq ▸ inv,cn⟩
  | succ l ih =>
    intro i e s inv cn
    obtain ⟨a,ca,ex,cap,ia,ac⟩ := step_ i (by omega) s inv (by omega)
    obtain ⟨t,c,tail,tc,fin,zc⟩ := ih (i+1) (by omega) a ia (by omega)
    have dec_ : Executes xs tape (.prim (.dec ctr) rfl) s (setI s ctr (m-(i+1))) 8 := by
      apply Executes.prim; simp [Machine.step,place,setI,cn,show m-(i+1)=l by omega]
    have nz : ¬(Guard.zero ctr).holds s := by change s.ints ctr≠0; omega
    exact ⟨t,8+(8+ca)+8+c,Executes.untilIter nz (dec_.seq ex) tail,by rw [Nat.mul_succ]; omega,fin,zc⟩

structure Addresses (m : ℕ) where
  mat : ℕ
  old : ℕ
  dest : ℕ
  rad : ℕ
  matLow : 8≤mat
  radLow : 8≤rad
  oldMatrix : mat+m*m≤old
  destMatrix : mat+m*m≤dest
  oldRad : rad<old
  destRad : rad<dest
  apart : old+m≤dest ∨ dest+m≤old

def Addresses.swap {m} (A : Addresses m) : Addresses m :=
  ⟨A.mat,A.dest,A.old,A.rad,A.matLow,A.radLow,A.destMatrix,A.oldMatrix,A.destRad,A.oldRad,A.apart.symm⟩

theorem offset_lt {m} (i j : Fin m) : i.val*m+j.val<m*m := by
  calc i.val*m+j.val < (i.val+1)*m := by rw [Nat.succ_mul]; omega
       _ ≤ m*m := Nat.mul_le_mul_right _ i.isLt

def changed : List ℕ := [340,341,343,347,370,371,372]

structure Status {m} (A : Addresses m) (D : Fin m → Fin m → ℝ) (r : ℝ)
    (U : Finset (Fin m)) (s t : State) (i : ℕ) : Prop extends MachineAnnulusScan.IO s t where
  row : t.ints 340=A.mat+i*m
  old : t.ints 370=A.old+i
  out : t.ints 371=A.dest+i
  ints : ∀ j, j∉changed → t.ints j=s.ints j
  computed : ∀ j : Fin m, j.val < i → t.reals (A.dest+j)=mask (grow D r U) j
  memory : ∀ j, 3≤j → (j<A.dest ∨ A.dest+i≤j) → t.reals j=s.reals j

def sweep := countdown 372 MachineAnnulusFloodRow.block

theorem sweepExec {d n m} (xs : List Bool) (tape : Tape d n) (s : State)
    (A : Addresses m) (D : Fin m → Fin m → ℝ) (r : ℝ) (U : Finset (Fin m))
    (h : MachineAnnulusFloodRow.Data s r U) (old : s.ints 367=A.old) (radius : s.ints 342=A.rad)
    (mtx : ∀ i j : Fin m, s.reals (A.mat+i.val*m+j)=D i j)
    (p : s.ints 340=A.mat) (q : s.ints 370=A.old) (v : s.ints 371=A.dest) (ctr : s.ints 372=m) :
    ∃ t c, Executes xs tape sweep s t c ∧ c≤(80*m+104)*m+8 ∧ Status A D r U s t m := by
  let I := Status A D r U s
  have start : I s 0 := ⟨⟨rfl,rfl,rfl,rfl⟩,by simpa using p,by simpa using q,by simpa using v,
    fun _ _=>rfl,fun _ hi=>by omega,fun _ _ _=>rfl⟩
  have ml := A.matLow
  have om := A.oldMatrix
  have nm := A.destMatrix
  have rr := A.destRad
  have rl := A.radLow
  have sep := A.apart
  have iterate (i : ℕ) (hi : i<m) (z : State) (inv : I z i) (_ : z.ints 372=m-i) :
      ∃ t c, Executes xs tape MachineAnnulusFloodRow.block (setI z 372 (m-(i+1))) t c ∧ c≤80*m+80 ∧
        I t (i+1) ∧ t.ints 372=m-(i+1) := by
    let a := setI z 372 (m-(i+1))
    let ix : Fin m := ⟨i,hi⟩
    have ai (j : ℕ) (ne : j≠372) : a.ints j=z.ints j := by simp [a,setI,write,ne]
    have fixed (j : ℕ) (hj : j∉changed) : a.ints j=s.ints j := by
      rw [ai _ (by intro eq; subst j; exact hj (by decide)),inv.ints j hj]
    have get (j : ℕ) (lo : 3≤j) (o : j<A.dest ∨ A.dest+i≤j) : a.reals j=s.reals j := inv.memory j lo o
    have a367 : a.ints 367=A.old := (fixed _ (by decide)).trans old
    have oldVal (j : Fin m) : a.reals (A.old+j)=mask U j := by
      rw [get _ (by omega) (by have := j.isLt; omega),←old,h.mask]
    have a342 : a.ints 342=A.rad := (fixed _ (by decide)).trans radius
    have ad : MachineAnnulusFloodRow.Data a r U := by
      refine ⟨(fixed _ (by decide)).trans h.count,by rw [a367]; omega,by rw [a342]; exact A.radLow,
        (fixed _ (by decide)).trans h.z,(fixed _ (by decide)).trans h.a,(fixed _ (by decide)).trans h.b,
        (fixed _ (by decide)).trans h.c,?_,?_,?_⟩
      · simpa [realReg,a342,radius,get A.rad (by omega) (Or.inl rr)] using h.radius
      · exact (get 4 (by decide) (Or.inl (by omega))).trans h.zero
      · simpa [a367] using oldVal
    have ar : a.ints 340=A.mat+i*m := (ai _ (by decide)).trans inv.row
    have ao : a.ints 370=A.old+i := (ai _ (by decide)).trans inv.old
    have an : a.ints 371=A.dest+i := (ai _ (by decide)).trans inv.out
    have rowRead (j : Fin m) : a.reals (a.ints 340+j)=D ix j := by
      have off : i*m+j.val<m*m := offset_lt ix j
      rw [ar,get _ (by omega) (Or.inl (by omega))]; exact mtx ix j
    obtain ⟨t,c,ex,cap,flag,f⟩ := MachineAnnulusFloodRow.blockExec xs tape a D r U ix ad
      (by omega) (by omega) (by omega) rowRead (by simpa [realReg,ao] using oldVal ix)
    have ct := f.integers 372 (by decide)
    have got (j : ℕ) (lo : 3≤j) (ne : j≠A.dest+i) := f.memory j lo (by rwa [an])
    refine ⟨t,c,ex,cap,⟨⟨f.samples.trans inv.samples,f.coins.trans inv.coins,
      f.inputPos.trans inv.inputPos,f.output.trans inv.output⟩,?_,?_,?_,?_,?_,?_⟩,by simpa [a,setI,write] using ct⟩
    · rw [f.row,ar,Nat.succ_mul]; omega
    · rw [f.old,ao]; omega
    · rw [f.dest,an]; omega
    · intro j hj; rw [f.integers _ (by simp [changed] at hj; simp; tauto),fixed j hj]
    · intro j hj
      by_cases eq : j.val=i
      · have eq' : j=ix := Fin.ext eq
        subst j
        simpa [an,ix] using flag
      · rw [got _ (by omega) (by omega)]; exact inv.computed j (by omega)
    · intro j lo outside
      exact (got j lo (by omega)).trans (get j lo (by omega))
  obtain ⟨t,c,ex,cap,st,_⟩ := boundedLoop xs tape MachineAnnulusFloodRow.block 372 m (80*m+80)
    (fun i z=>I z i) iterate 0 (by omega) s start (by simpa using ctr)
  exact ⟨t,c,ex,by simpa +arith using cap,st⟩

end SeparatedGMM.MachineAnnulusFloodSweep
