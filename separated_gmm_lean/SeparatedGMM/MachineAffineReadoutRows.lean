import SeparatedGMM.MachineAffineReadoutStep

/-! Iterate over every selected or padded mask. Projected and ambient centers
are materialized in two separate row-major tables. -/
namespace SeparatedGMM.MachineAffineReadout
open Machine MachineCompiler MachineInput MachineOutput MachineGaussianBatch MachineAffineTranspose
open MachineAffinePower (inVec)
open AffineSampling

def setupRows : List Assignment := [.copy 463 455,.copy 464 459,.copy 465 460,.copy 466 450]
def rows := Stmt.seq (assignments setupRows) (countdown 466 one)
def rowsCap (k d p m : ℕ) := (rowCap d p m+24)*k+40

structure Values {k d p m : ℕ} (s : State) (L : Layout k d p m) (P : AffineFit.Plane d p)
    (C : Fin k → Point p) (r : ℕ) : Prop where
  projected : ∀ j : Fin k,j.val < r → inVec s (L.means+j.val*p) (C j)
  ambient : ∀ j : Fin k,j.val < r → inVec s (L.result+j.val*d) (AffineFit.liftCenter P (C j))

theorem rowsExec {D n k d p m} (xs : List Bool) (tape : Tape D n) (s : State)
    (L : Layout k d p m) (P : AffineFit.Plane d p) (X : Fin m → Point p) (S : Fin k → Finset (Fin m))
    (reg : Registers L s)
    (mask : ∀ i : Fin k,∀ j : Fin m,s.reals (L.masks+i.val*m+j)=if j∈S i then 1 else 0)
    (data_ : ∀ a : Fin p,∀ j : Fin m,s.reals (L.transposed+a.val*m+j)=X j a)
    (origin : inVec s L.origin P.1) (basis : ∀ a : Fin p,inVec s (L.basis+a.val*d) (P.2 a)) :
    ∃ t c, Executes xs tape rows s t c ∧ c≤rowsCap k d p m ∧
      Values t L P (fun i=>meanU (S i) X) k ∧ Protected s t L k := by
  let C (j : Fin k) := meanU (S j) X
  let inv (i : ℕ) (u : State) := RowState u L i ∧ Values u L P C i ∧ Protected s u L i
  let a := assigned s setupRows
  have ai (j : ℕ) (hj : j<463) : a.ints j=s.ints j := by
    have ne (r : ℕ) (h : 463 ≤ r) : j≠r := by omega
    simp [a,setupRows,assigned,Assignment.act,setI,write,ne]
  have init : inv 0 a := by
    refine ⟨⟨reg.transfer (fun j _ hj=>ai j (by omega)),?_,?_,?_⟩,⟨by simp,by simp⟩,
      ⟨fun _ _ _ _=>rfl,ai,⟨rfl,rfl,rfl,rfl⟩⟩⟩
    · simpa [a,setupRows,assigned,Assignment.act,setI,write] using reg.masks
    · simpa [a,setupRows,assigned,Assignment.act,setI,write] using reg.means
    · simpa [a,setupRows,assigned,Assignment.act,setI,write] using reg.result
  have ac : a.ints 466=k := reg.rows
  have each (i : ℕ) (hi : i<k) (u : State) (ok : inv i u) (_ : u.ints 466=k-i) :
      ∃ t c, Executes xs tape one (setI u 466 (k-(i+1))) t c ∧ c≤rowCap d p m ∧
        inv (i+1) t ∧ t.ints 466=k-(i+1) := by
    let q := setI u 466 (k-(i+1))
    let ix : Fin k := ⟨i,hi⟩
    obtain ⟨st,prev,fr⟩ := ok
    have qi (j : ℕ) (hj : j≠466) : q.ints j=u.ints j := by simp [q,setI,write,hj]
    have rq : RowState q L i := ⟨st.fixed.transfer (fun j _ hj=>qi j (by omega)),st.label,st.mean,st.result⟩
    have ts := L.transposedEnd
    have es := L.meansEnd
    have ml := L.masksLo
    have me := L.masksEnd
    have mEnd := Nat.mul_le_mul_right m hi
    have pEnd := Nat.mul_le_mul_right p hi
    have dEnd := Nat.mul_le_mul_right d hi
    rw [Nat.succ_mul] at mEnd pEnd dEnd
    have read (j : ℕ) (lo : 30≤j) (upper : j<L.means) : q.reals j=s.reals j :=
      fr.mem j lo (Or.inl (by omega)) (Or.inl (by omega))
    have labels (j : Fin m) : q.reals (L.masks+i*m+j)=if j∈S ix then 1 else 0 := by
      rw [read _ (by omega) (by have := j.isLt; omega)]; exact mask ix j
    have coords (z : Fin p) (j : Fin m) : q.reals (L.transposed+z.val*m+j)=X j z := by
      have e := Nat.mul_le_mul_right m z.isLt
      rw [Nat.succ_mul] at e
      rw [read _ (by omega) (by have := j.isLt; omega)]; exact data_ z j
    have orig : inVec q L.origin P.1 := fun j =>
      (read _ (by have := L.originLo; omega) (by have := L.originEnd; have := j.isLt; omega)).trans (origin j)
    have mat (z : Fin p) : inVec q (L.basis+z.val*d) (P.2 z) := by
      intro j
      have e := Nat.mul_le_mul_right d z.isLt
      rw [Nat.succ_mul] at e
      exact (read _ (by have := L.basisLo; omega) (by have := L.basisEnd; have := j.isLt; omega)).trans (basis z j)
    obtain ⟨t,c,run,bd,rt,my,dy,mem,ints,io⟩ := rowExec xs tape q L P X (S ix) ix rq labels coords orig mat
    dsimp only [ix] at mem
    refine ⟨t,c,run,bd,⟨rt,⟨?_,?_⟩,⟨?_,fun j hj=>(ints j (Or.inl hj)).trans ((qi j (by omega)).trans
      (fr.regs j hj)),⟨io.samples.trans fr.io.samples,io.coins.trans fr.io.coins,io.output.trans fr.io.output,
      io.inputPos.trans fr.io.inputPos⟩⟩⟩,?_⟩
    · intro z hz j
      by_cases eq : z.val=i
      · simpa only [show z=ix from Fin.ext eq] using my j
      have e := Nat.mul_le_mul_right p (show z.val+1 ≤ i by omega)
      rw [Nat.succ_mul] at e
      exact (mem _ (by omega) (Or.inl (by have := j.isLt; omega)) (Or.inl (by have := j.isLt; omega))).trans
        (prev.projected z (by omega) j)
    · intro z hz j
      by_cases eq : z.val=i
      · simpa only [show z=ix from Fin.ext eq] using dy j
      have e := Nat.mul_le_mul_right d (show z.val+1 ≤ i by omega)
      rw [Nat.succ_mul] at e
      exact (mem _ (by omega) (Or.inr (by omega)) (Or.inl (by have := j.isLt; omega))).trans (prev.ambient z (by omega) j)
    · intro j hj om od
      unfold outside at om od
      rw [Nat.succ_mul] at om od
      exact (mem _ hj (by unfold outside; omega) (by unfold outside; omega)).trans
        (fr.mem _ hj (by unfold outside; omega) (by unfold outside; omega))
    · exact (ints _ (Or.inr rfl)).trans (by simp [q,setI,write])
  obtain ⟨t,c,run,bd,⟨_,result,fr⟩,_⟩ := MachineAffineGram.boundedCountdown xs tape one 466 k (rowCap d p m)
    inv each 0 (Nat.zero_le _) a init (by simpa using ac)
  refine ⟨t,_,(assignmentsExec xs tape setupRows s).seq run,?_,result,fr⟩
  change 32+c≤_
  simp only [Nat.sub_zero] at bd
  unfold rowsCap; omega

end SeparatedGMM.MachineAffineReadout
