import SeparatedGMM.MachineSamples
import SeparatedGMM.MachineNatural
import SeparatedGMM.AffineReference

/-! Store every coordinate of each unmarked observation in a consecutive row.
The run reads the exact prefix which the affine history partitions for its fit. -/
namespace SeparatedGMM.MachineAffineBatch
open Machine MachineCompiler MachineInput MachineOutput MachineSamples MachineNatural

def readRows := countdown 280 (.seq (.prim (.sample 281) rfl) (add 281 0 282))

def rows {d n} (tape : Tape d n) (start m : ℕ) (h : start+m≤n) : AffineFit.Draws d m :=
  fun i => tape.observations ⟨start+i,by omega⟩

def rowMajor {d m} (s : State) (base : ℕ) (X : AffineFit.Draws d m) :=
  ∀ i j, s.reals (base+i.val*d+j.val) = X i j

theorem readRowsExec {d n} (xs : List Bool) (tape : Tape d n) (m : ℕ) (s : State)
    (dim : s.ints 0=d) (cnt : s.ints 280=m) (cap : s.samples+m≤n) :
    ∃ t, Executes xs tape readRows s t ((48+36*d)*m+8) ∧
      rowMajor t (s.ints 281) (rows tape s.samples m cap) ∧
      (∀ j, j<s.ints 281 ∨ s.ints 281+m*d≤j → t.reals j=s.reals j) ∧
      t.ints 281=s.ints 281+m*d ∧ t.ints 280=0 ∧
      (∀ j, j≠280 → j≠281 → j≠282 → t.ints j=s.ints j) ∧
      t.samples=s.samples+m ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev ∧ t.inputPos=s.inputPos := by
  induction m generalizing s with
  | zero =>
    exact ⟨s,.untilDone (s:=s) (g:=.zero 280) cnt,fun i => Fin.elim0 i,fun _ _=>rfl,
      by simp,cnt,fun _ _ _ _=>rfl,by simp,rfl,rfl,rfl⟩
  | succ m ih =>
    let a := setI s 280 m
    have dec_ : Executes xs tape (.prim (.dec 280) rfl) s a 8 := by
      apply Executes.prim; simp [a,setI,place,step,cnt]
    have avail : a.samples<n := by change s.samples<n; omega
    let b := load tape a 281 avail
    have load_ := loadExec xs tape a 281 avail
    obtain ⟨c,add_,c281,ci,cd⟩ := addExec xs tape 281 0 282 b (by decide)
    have bdim : b.ints 0=d := by simpa [b,load,a,setI,write] using dim
    rw [bdim] at add_ c281
    have ptr : c.ints 281=s.ints 281+d := c281
    have cdim : c.ints 0=d := (ci 0 (by decide) (by decide)).trans bdim
    have c280 : c.ints 280=m := by simp [ci 280 (by decide) (by decide),b,load,a,setI,write]
    have cs : c.samples=s.samples+1 := cd.2.2.1
    obtain ⟨t,ex,inside,outside,tp,tc,ti,ts,coins,out,pos⟩ := ih c cdim c280 (by omega)
    have nz : ¬(Guard.zero 280).holds s := by change s.ints 280≠0; omega
    refine ⟨t,?_,?_,?_,?_,tc,?_,by omega,coins.trans cd.2.2.2.1,out.trans cd.2.2.2.2,pos.trans cd.2.1⟩
    · convert Executes.untilIter nz (dec_.seq (load_.seq add_)) ex using 1; ring
    · intro i j
      refine Fin.cases ?_ (fun q=>?_) i
      · simp only [Fin.val_zero,Nat.zero_mul,Nat.add_zero]
        rw [outside _ (Or.inl (by have := j.isLt; omega)),cd.1]
        simp [b,load,a,setI,write,rows]
      · have h := inside q j
        simpa +arith [ptr,cs,rows,Nat.add_mul] using h
    · intro j hj
      have far : j<c.ints 281 ∨ c.ints 281+m*d≤j := by
        rw [ptr]; simp only [Nat.succ_mul] at hj; omega
      rw [outside j far,cd.1]
      rcases hj with hj|hj
      · simp [b,load,a,setI,write,not_le_of_gt hj]
      · have lo : s.ints 281≤j := by omega
        have beyond : ¬j-s.ints 281<d := by simp only [Nat.succ_mul] at hj; omega
        simp [b,load,a,setI,write,lo,beyond]
    · rw [tp,ptr,Nat.succ_mul]; omega
    · intro j h1 h2 h3
      simp [ti j h1 h2 h3,ci j h3 h2,b,load,a,setI,write,h1]

/-- The first coordinates of the public history split supply exactly the observations
stored in the affine sample matrix, independently of the history's bit component. -/
theorem historyDraws {d k} (A scale R : ℕ) (hk : 0<k) (hd : 0<d)
    (h : History d (AffineFit.historySize A k d scale R)) :
    (AffineFit.input A k d scale R hk hd h).1 =
      fun i => h.1 (Fin.castAdd (AffineFit.seedSize A k d R) i) := rfl
end SeparatedGMM.MachineAffineBatch
