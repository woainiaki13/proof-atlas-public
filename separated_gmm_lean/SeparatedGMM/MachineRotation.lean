import SeparatedGMM.MachinePairStats
import SeparatedGMM.MachineTapeLayout
import SeparatedGMM.MachineNatural

/-! Ordinary matrix-vector multiplication on contiguous unmodified real
sample arrays. In the physical experiment this produces both signal and mask
coordinates of an observed endpoint. -/
noncomputable section
namespace SeparatedGMM.MachineRotation
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineNatural MachinePairStats

def body := Stmt.seq (reduce 32 31 30 MachineRealFold.dot) (.seq (.prim (.copy 33 60) rfl)
  (.seq (MachineNatural.add 32 30 35) (inc 33)))
def code := countdown 34 body
def per (d : ℕ) := MachinePairStats.cost MachineRealFold.dot d+32*d+56

structure Frame (s t : State) (d q start : ℕ) : Prop where
  coeff : t.ints 32=s.ints 32+q*d
  dst : t.ints 33=start+q
  regs : ∀ j, j<50 → j≠32 → j≠33 → j≠34 → j≠35 → t.ints j=s.ints j
  reals : ∀ j, 30≤j → j<start ∨ start+q≤j → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

theorem one {d n m} (xs : List Bool) (tape : Tape d n) (s : State) (row x : Point m)
    (dim : s.ints 30=m) (xlo : 30≤s.ints 31) (clo : 30≤s.ints 32)
    (rx : reads s (s.ints 31) x) (rr : reads s (s.ints 32) row) :
    ∃ t, Executes xs tape body s t (MachinePairStats.cost MachineRealFold.dot m+32*m+32) ∧
      t.reals (s.ints 33)=TensorPhysicalArray.dot row x ∧ Frame s t m 1 (s.ints 33) ∧ t.ints 34=s.ints 34 := by
  obtain ⟨u,run,val,pt,ui,ur,us,uc,uo⟩ := reduceExec xs tape MachineRealFold.dot (by decide) 32 31 30 s row x
    (by decide) (by decide) (by decide) dim clo xlo rr rx
  let a := setR u 33 (realReg u 60)
  have cp : Executes xs tape (.prim (.copy 33 60) rfl) u a 8 := .prim rfl
  obtain ⟨b,ha,bv,bi,bd⟩ := MachineNatural.addExec xs tape 32 30 35 a (by decide)
  have ad : a.ints 30=m := (ui 30 (by decide)).trans dim
  rw [ad] at ha bv
  let t := setI b 33 (b.ints 33+1)
  have inc_ : Executes xs tape (inc 33) b t 8 := .prim rfl
  have reg (j : ℕ) (hi : j<50) (h32 : j≠32) (h33 : j≠33) (h35 : j≠35) :
      t.ints j=s.ints j := by simp [t,setI,write,h33,bi j h35 h32,a,setR,ui j hi]
  refine ⟨t,?_,?_,⟨?_,?_,fun j hi h32 h33 _ h35=>reg j hi h32 h33 h35,?_,
    bd.2.2.1.trans us,bd.2.2.2.1.trans uc,bd.2.2.2.2.trans uo⟩,reg 34 (by decide) (by decide) (by decide) (by decide)⟩
  · convert run.seq (cp.seq (ha.seq inc_)) using 1; omega
  · change b.reals (s.ints 33)=_
    rw [bd.1]; simp [a,setR,realReg,write,ui 33 (by decide),pt,val,TensorPhysicalArray.dot]
  · simp [t,setI,write,bv,a,setR,ui]
  · simp [t,setI,write,bi 33 (by decide) (by decide),a,setR,ui]
  · intro j hi out
    change b.reals j=_
    rw [bd.1]
    simp [a,setR,ui 33 (by decide),write,show j≠s.ints 33 by omega,ur j hi]

theorem matrixExec {d n m} (xs : List Bool) (tape : Tape d n) (q : ℕ) (Q : Fin q → Point m) (x : Point m)
    (s : State) (cnt : s.ints 34=q) (dim : s.ints 30=m) (xlo : 30≤s.ints 31) (clo : 30≤s.ints 32)
    (safeX : s.ints 31+m≤s.ints 33) (safeC : s.ints 32+q*m≤s.ints 33) (rx : reads s (s.ints 31) x)
    (coeff : ∀ (i : Fin q) (j : Fin m), s.reals (s.ints 32+i*m+j)=Q i j) :
    ∃ t, Executes xs tape code s t (per m*q+8) ∧ Frame s t m q (s.ints 33) ∧
      reads t (s.ints 33) (fun i=>TensorPhysicalArray.dot (Q i) x) := by
  induction q generalizing s with
  | zero => exact ⟨s,.untilDone (s:=s) (g:=.zero 34) cnt,
      ⟨by simp,by simp,fun _ _ _ _ _ _=>rfl,fun _ _ _=>rfl,rfl,rfl,rfl⟩,fun i=>Fin.elim0 i⟩
  | succ q ih =>
    let a := setI s 34 q
    have ai (j : ℕ) (h : j≠34) : a.ints j=s.ints j := by simp [a,setI,write,h]
    have dec_ : Executes xs tape (.prim (.dec 34) rfl) s a 8 := by apply Executes.prim; simp [a,Machine.step,place,setI,cnt]
    have first (j : Fin m) : a.reals (a.ints 32+j)=Q 0 j := by simpa [a,setI,write] using coeff 0 j
    obtain ⟨b,run,value,bf,bc⟩ := one xs tape a (Q 0) x (by rwa [ai _ (by decide)])
      (by rwa [ai _ (by decide)]) (by rwa [ai _ (by decide)]) (by rwa [ai _ (by decide)]) first
    have bm : b.ints 34=q := by simpa [a,setI,write] using bc
    have b32 : b.ints 32=s.ints 32+m := by simpa [ai] using bf.coeff
    have b33 : b.ints 33=s.ints 33+1 := by simpa [ai] using bf.dst
    have bj (j : ℕ) (hi : j<50) (h32 : j≠32) (h33 : j≠33) (h34 : j≠34) (h35 : j≠35) :=
      (bf.regs j hi h32 h33 h34 h35).trans (ai j h34)
    have b31 := bj 31 (by decide) (by decide) (by decide) (by decide) (by decide)
    have before (j : ℕ) (lo : 30≤j) (upper : j<s.ints 33) : b.reals j=s.reals j :=
      bf.reals j lo (Or.inl (by rwa [ai _ (by decide)]))
    rw [Nat.succ_mul q m] at safeC
    obtain ⟨t,tail,tf,vals⟩ := ih (fun i=>Q i.succ) b bm
      ((bj 30 (by decide) (by decide) (by decide) (by decide) (by decide)).trans dim)
      (by omega) (by omega) (by omega) (by omega)
      (by intro j; rw [b31,before _ (by omega) (by omega)]; exact rx j)
      (by intro i j; have bound := MachineTapeLayout.indexBound i j; rw [b32,before _ (by omega) (by omega)]; simpa +arith [Nat.succ_mul] using coeff i.succ j)
    have nz : ¬(Guard.zero 34).holds s := by change s.ints 34≠0; omega
    refine ⟨t,?_,⟨by rw [tf.coeff,b32,Nat.succ_mul q m]; omega,by rw [tf.dst,b33]; omega,
      fun j hi h32 h33 h34 h35=>(tf.regs j hi h32 h33 h34 h35).trans (bj j hi h32 h33 h34 h35),?_,
      tf.samples.trans bf.samples,tf.coins.trans bf.coins,tf.output.trans bf.output⟩,?_⟩
    · convert Executes.untilIter nz (dec_.seq run) tail using 1; unfold per; ring
    · intro j lo out
      exact (tf.reals j lo (by omega)).trans (bf.reals j lo (by rw [ai _ (by decide)]; omega))
    · intro i
      refine Fin.cases ?_ (fun k=>?_) i
      · simp only [Fin.val_zero,Nat.add_zero]
        rw [tf.reals _ (by omega) (Or.inl (by omega))]
        simpa [ai] using value
      · simpa +arith [b33] using vals k

end SeparatedGMM.MachineRotation
