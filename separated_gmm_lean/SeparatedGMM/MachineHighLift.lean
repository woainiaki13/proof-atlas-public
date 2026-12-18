import SeparatedGMM.MachineAffineReadoutLift
import SeparatedGMM.MachinePilotAssembly
import SeparatedGMM.MachineUpperFrame

/-! Lift every merged projected representative to the ambient coordinates.
The output bank is contiguous, including zero-padded merge outcomes. -/
noncomputable section
namespace SeparatedGMM.MachineHighLift
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineBasinNearest MachineNatural MachineBasin

def step_ := Stmt.seq MachineAffineReadoutLift.program (.seq (add 612 611 808) (add 615 610 808))
def loop := countdown 809 step_
def per (p d : ℕ) := MachineAffineReadoutLift.cost p d+(32*p+16)+(32*d+16)+24

theorem run {D n p d : ℕ} (xs : List Bool) (tape : Tape D n) (k : ℕ) (s : State) (U : AffineFit.Plane d p)
    (Y : Fin k → Point p) (hd : s.ints 610=d) (hp : s.ints 611=p) (counter : s.ints 809=k)
    (bl : 28≤s.ints 612) (ol : 28≤s.ints 613) (ul : 28≤s.ints 614) (dl : 28≤s.ints 615)
    (byEnd : s.ints 612+k*p≤s.ints 615) (originEnd : s.ints 613+d≤s.ints 615)
    (matrixEnd : s.ints 614+p*d≤s.ints 615)
    (ys : MachineAffineBatch.rowMajor s (s.ints 612) Y)
    (os : ∀ j : Fin d, s.reals (s.ints 613+j.val)=U.1 j)
    (us : ∀ i : Fin p, ∀ j : Fin d,s.reals (s.ints 614+i.val*d+j.val)=U.2 i j) :
    ∃ t, Executes xs tape loop s t (per p d*k+8) ∧
      MachineAffineBatch.rowMajor t (s.ints 615) (fun i=>AffineFit.liftCenter U (Y i)) ∧
      (∀ j,28≤j → (j<s.ints 615 ∨ s.ints 615+k*d≤j) → t.reals j=s.reals j) ∧
      t.ints 615=s.ints 615+k*d ∧ Stable s t := by
  induction k generalizing s with
  | zero =>
    refine ⟨s,.untilDone (g:=.zero 809) counter,fun i=>Fin.elim0 i,fun _ _ _=>rfl,by simp,Stable.refl _⟩
  | succ k ih =>
    let a := setI s 809 k
    have ea : Executes xs tape (.prim (.dec 809) rfl) s a 8 := by apply Executes.prim;simp [step,place,a,setI,counter]
    have ai (i : ℕ) (ne : i≠809) : a.ints i=s.ints i := by simp [a,setI,write,ne]
    have first (j : Fin p) : a.reals (a.ints 612+j.val)=Y 0 j := by simpa [a,setI,write] using ys 0 j
    obtain ⟨u,eu,frame,val⟩ := MachineAffineReadoutLift.execute xs tape a (Matrix.of U.2) U.1 (Y 0)
      ((ai _ (by decide)).trans hd) ((ai _ (by decide)).trans hp)
      (by rwa [ai _ (by decide)]) (by rwa [ai _ (by decide)]) (by rwa [ai _ (by decide)]) (by rwa [ai _ (by decide)])
      (Or.inl (by rw [ai _ (by decide),ai _ (by decide)]; rw [Nat.succ_mul] at byEnd;omega))
      (Or.inl (by rwa [ai _ (by decide),ai _ (by decide)])) (Or.inl (by rwa [ai _ (by decide),ai _ (by decide)]))
      first (by simpa [a,setI,write] using os) (by simpa [a,setI,write] using us)
    have ui (i : ℕ) (le : i<616) := (frame.ints i (Or.inl le)).trans (ai i (by omega))
    have ub : u.ints 809=k := by rw [frame.ints _ (by decide)];simp [a,setI,write]
    obtain ⟨v,ev,vx,vi,vd⟩ := addExec xs tape 612 611 808 u (by decide)
    obtain ⟨w,ew,wo,wi,wd⟩ := addExec xs tape 615 610 808 v (by decide)
    have kp (i : ℕ) (le : i<616) (a : i≠612) (b : i≠615) := (wi i (by omega) b).trans ((vi i (by omega) a).trans (ui i le))
    have src : w.ints 612=s.ints 612+p := by rw [wi _ (by decide) (by decide),vx,ui 612 (by decide),ui 611 (by decide),hp]
    have out : w.ints 615=s.ints 615+d := by rw [wo,vi _ (by decide) (by decide),vi _ (by decide) (by decide),ui 610 (by decide),ui 615 (by decide),hd]
    have intact (j : ℕ) (lo : 28≤j) (saf : j<s.ints 615 ∨ s.ints 615+d≤j) : w.reals j=s.reals j := by
      rw [wd.1,vd.1,frame.cells j (by omega) (by unfold MachineBasinProject.Outside; rwa [ai _ (by decide)])];rfl
    have written (j : Fin d) : w.reals (s.ints 615+j.val)=AffineFit.liftCenter U (Y 0) j := by
      rw [wd.1,vd.1];simpa only [ai 615 (by decide)] using val j
    have later (i : Fin k) (j : Fin p) := MachineTapeLayout.indexBound i.succ j
    have readY : MachineAffineBatch.rowMajor w (w.ints 612) (fun i : Fin k => Y i.succ) := by
      intro i j
      rw [src,show s.ints 612+p+i.val*p=s.ints 612+i.succ.val*p by rw [Fin.val_succ,Nat.succ_mul];omega]
      rw [intact _ (by omega) (Or.inl (by have := later i j;omega))];exact ys i.succ j
    have readO (j : Fin d) : w.reals (w.ints 613+j.val)=U.1 j := by
      rw [kp 613 (by decide) (by decide) (by decide),intact _ (by omega) (Or.inl (by omega))];exact os j
    have readU (i : Fin p) (j : Fin d) : w.reals (w.ints 614+i.val*d+j.val)=U.2 i j := by
      rw [kp 614 (by decide) (by decide) (by decide),intact _ (by omega) (Or.inl (by have := MachineTapeLayout.indexBound i j;omega))]
      exact us i j
    have count : w.ints 809=k := (wi _ (by decide) (by decide)).trans ((vi _ (by decide) (by decide)).trans ub)
    obtain ⟨t,et,data_,tm,limit,io⟩ := ih w (fun i=>Y i.succ) ((kp _ (by decide) (by decide) (by decide)).trans hd)
      ((kp _ (by decide) (by decide) (by decide)).trans hp) count (by rw [src];omega)
      (by rwa [kp 613 (by decide) (by decide) (by decide)]) (by rwa [kp 614 (by decide) (by decide) (by decide)])
      (by rw [out];omega) (by rw [src,out];rw [Nat.succ_mul] at byEnd;omega)
      (by rw [out,kp 613 (by decide) (by decide) (by decide)];omega)
      (by rw [out,kp 614 (by decide) (by decide) (by decide)];omega) readY readO readU
    have nz : ¬(Guard.zero 809).holds s := by change s.ints 809≠0;omega
    have du := (ui 611 (by decide)).trans hp
    have dv := (vi 610 (by decide) (by decide)).trans ((ui 610 (by decide)).trans hd)
    rw [du] at ev;rw [dv] at ew
    refine ⟨t,?_,?_,?_,?_,io.samples.trans (wd.2.2.1.trans (vd.2.2.1.trans frame.samples)),
      io.coins.trans (wd.2.2.2.1.trans (vd.2.2.2.1.trans frame.coins)),
      io.output.trans (wd.2.2.2.2.trans (vd.2.2.2.2.trans frame.output)),
      io.input.trans (wd.2.1.trans (vd.2.1.trans frame.inputPos))⟩
    · convert Executes.untilIter nz (ea.seq (eu.seq (ev.seq ew))) et using 1
      dsimp only [per];ring
    · intro i; induction i using Fin.cases with
      | zero =>
        intro z;simp only [Fin.val_zero,zero_mul,add_zero]
        exact (tm _ (by omega) (Or.inl (by rw [out];omega))).trans (written z)
      | succ i =>
        intro z;have row := data_ i z;rw [out] at row
        simpa only [Fin.val_succ,Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using row
    · intro j lo ne
      rw [tm _ lo (by rw [out];rw [Nat.succ_mul] at ne;omega)]
      exact intact j lo (by rw [Nat.succ_mul] at ne;omega)
    · rw [limit,out,Nat.succ_mul];omega

end SeparatedGMM.MachineHighLift
