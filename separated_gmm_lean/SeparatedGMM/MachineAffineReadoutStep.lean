import SeparatedGMM.MachineAffineReadoutPorts

/-! Compute one projected mean from a physical group mask and lift it, then
advance all three output and mask cursors to their next rows. -/
namespace SeparatedGMM.MachineAffineReadout
open Machine MachineCompiler MachineInput MachineOutput MachineGaussianBatch MachineAffineTranspose
open MachineAffinePower (inVec)
open AffineSampling

def liftPorts : List Assignment := [.copy 610 453,.copy 611 452,.copy 612 464,
  .copy 613 456,.copy 614 457,.copy 615 465]
def one := Stmt.seq MachineAffineReadoutMean.code (.seq (assignments liftPorts)
  (.seq MachineAffineReadoutLift.program advance))
def rowCap (d p m : ℕ) := MachineAffineReadoutMean.cap p m+48+MachineAffineReadoutLift.cost p d+
  (32*m+32*p+32*d+48)

structure RowState {k d p m} (s : State) (L : Layout k d p m) (i : ℕ) : Prop where
  fixed : Registers L s
  label : s.ints 463=L.masks+i*m
  mean : s.ints 464=L.means+i*p
  result : s.ints 465=L.result+i*d

theorem rowExec {D n k d p m} (xs : List Bool) (tape : Tape D n) (s : State)
    (L : Layout k d p m) (P : AffineFit.Plane d p) (X : Fin m → Point p) (S : Finset (Fin m))
    (i : Fin k) (h : RowState s L i)
    (mask : ∀ j : Fin m,s.reals (L.masks+i.val*m+j)=if j∈S then 1 else 0)
    (data_ : ∀ a : Fin p,∀ j : Fin m,s.reals (L.transposed+a.val*m+j)=X j a)
    (origin : inVec s L.origin P.1)
    (basis : ∀ a : Fin p,inVec s (L.basis+a.val*d) (P.2 a)) :
    ∃ t c, Executes xs tape one s t c ∧ c≤rowCap d p m ∧ RowState t L (i.val+1) ∧
      inVec t (L.means+i.val*p) (meanU S X) ∧ inVec t (L.result+i.val*d) (AffineFit.liftCenter P (meanU S X)) ∧
      (∀ j, 30≤j → outside (L.means+i.val*p) p j → outside (L.result+i.val*d) d j → t.reals j=s.reals j) ∧
      (∀ j,j<463 ∨ j=466 → t.ints j=s.ints j) ∧ Streams s t := by
  have endM := Nat.mul_le_mul_right m i.isLt
  have endP := Nat.mul_le_mul_right p i.isLt
  have endD := Nat.mul_le_mul_right d i.isLt
  rw [Nat.succ_mul] at endM endP endD
  have ml := L.masksLo
  have mc := L.masksEnd
  have oc := L.originEnd
  have bc := L.basisEnd
  have tc := L.transposedEnd
  have ec := L.meansEnd
  have ol := L.originLo
  have bl := L.basisLo
  obtain ⟨a,c,ha,cap,vals,fr⟩ := MachineAffineReadoutMean.meanExec xs tape s X S L.transposed
    (L.masks+i.val*m) (L.means+i.val*p) (by omega) (by omega) (by omega) (by omega) (by omega)
    h.fixed.width h.fixed.size h.label h.fixed.transposed h.mean mask data_
  let b := assigned a liftPorts
  have bi (j : ℕ) (hj : j<520) : b.ints j=s.ints j := by
    have ne (r : ℕ) (h : 610 ≤ r) : j≠r := by omega
    simp [b,liftPorts,assigned,Assignment.act,setI,write,ne,fr.regs j hj]
  have bd : b.ints 610=d := (fr.regs _ (by decide)).trans h.fixed.dim
  have bp : b.ints 611=p := (fr.regs _ (by decide)).trans h.fixed.width
  have by_ : b.ints 612=L.means+i.val*p := (fr.regs _ (by decide)).trans h.mean
  have bo : b.ints 613=L.origin := (fr.regs _ (by decide)).trans h.fixed.origin
  have bu : b.ints 614=L.basis := (fr.regs _ (by decide)).trans h.fixed.basis
  have bz : b.ints 615=L.result+i.val*d := (fr.regs _ (by decide)).trans h.result
  have orig (j : Fin d) : b.reals (b.ints 613+j.val)=P.1 j := by
    rw [bo]
    exact (fr.mem _ (by omega) (Or.inl (by have := j.isLt; omega))).trans (origin j)
  have mat (a' : Fin p) (j : Fin d) : b.reals (b.ints 614+a'.val*d+j.val)=P.2 a' j := by
    rw [bu]
    have e := Nat.mul_le_mul_right d a'.isLt
    rw [Nat.succ_mul] at e
    exact (fr.mem _ (by omega) (Or.inl (by have := j.isLt; omega))).trans (basis a' j)
  obtain ⟨v,hv,vf,res⟩ := MachineAffineReadoutLift.execute xs tape b (Matrix.of P.2) P.1 (meanU S X)
    bd bp (by rw [by_]; omega) (by rw [bo]; omega) (by rw [bu]; omega) (by rw [bz]; omega)
    (Or.inl (by rw [by_,bz]; omega)) (Or.inl (by rw [bo,bz]; omega))
    (Or.inl (by rw [bu,bz]; omega)) (by rw [by_]; exact vals) orig mat
  have vi (j : ℕ) (hj : j<520) := (vf.ints j (Or.inl (by omega))).trans (bi j hj)
  obtain ⟨t,ht,tmask,tm,tz,ti,td⟩ := advanceExec xs tape v
  have fixed (j : ℕ) (h : j<463 ∨ j=466) :=
    (ti j (by omega) (by omega) (by omega) (by omega)).trans (vi j (by omega))
  have v451 := (vi 451 (by decide)).trans h.fixed.size
  have v452 := (vi 452 (by decide)).trans h.fixed.width
  have v453 := (vi 453 (by decide)).trans h.fixed.dim
  have ex := ha.seq ((assignmentsExec xs tape liftPorts a).seq (hv.seq ht))
  refine ⟨t,_,ex,?_,⟨h.fixed.transfer (fun j _ hj=>fixed j (Or.inl (by omega))),?_,?_,?_⟩,
    ?_,?_,?_,fixed,?_⟩
  · change c+(48+(_+_))≤_
    rw [v451,v452,v453]; unfold rowCap; omega
  · rw [tmask,vi _ (by decide),h.label,v451,Nat.succ_mul]; omega
  · rw [tm,vi _ (by decide),h.mean,v452,Nat.succ_mul]; omega
  · rw [tz,vi _ (by decide),h.result,v453,Nat.succ_mul]; omega
  · intro j
    rw [td.1,vf.cells _ (Or.inr (by omega)) (Or.inl (by rw [bz]; have := j.isLt; omega))]
    exact vals j
  · intro j; rw [td.1]
    simpa only [bz] using res j
  · intro j hj om dy
    rw [td.1,vf.cells _ (Or.inr (by omega)) (by rw [bz]; exact dy)]
    exact fr.mem j hj om
  · exact ⟨td.2.2.1.trans (vf.samples.trans fr.io.samples),td.2.2.2.1.trans (vf.coins.trans fr.io.coins),
      td.2.2.2.2.trans (vf.output.trans fr.io.output),td.2.1.trans (vf.inputPos.trans fr.io.input)⟩

end SeparatedGMM.MachineAffineReadout
