import SeparatedGMM.MachineAffineLowRAMPlan

/-! Project the selected rows of the already loaded global cache without drawing
again, and populate their complete pairwise distance matrix in the new heap. -/
namespace SeparatedGMM.MachineAffineLowRAMPanel
open Machine MachineCompiler MachineInput MachineSchedule MachineGaussianBatch MachineAffineTranspose
open MachineAffineLowRAMPlan
open MachineAffinePower (inVec)

def projectPorts : List Assignment := [.copy 277 9,.copy 278 7,.copy 279 8,.copy 280 210,.copy 281 0,.copy 282 211,.copy 283 10]
def distancePorts : List Assignment := [.copy 280 10,.copy 281 7,.copy 282 211,.copy 283 212]
def numeric := Stmt.seq (assignments projectPorts) (.seq MachineAffineProjectBatch.code
  (.seq (assignments distancePorts) MachineAffineDistance.code))
def cost : Expr 11 := .plus (.nat 56) (.plus (MachineAffineProjectBatch.costExpr (.var 0) (.var 7) lowQ)
  (.plus (.nat 32) (MachineAffineDistance.costExpr (.var 7) lowQ)))

structure Data (v : Vars) (s : State) (P : AffineFit.Plane (v 0) (v 7)) (X : Fin (lowQ.eval v) → Point (v 0)) : Prop where
  origin : inVec s (v 8) P.1
  basis : ∀ i : Fin (v 7),inVec s (v 9+i.val*v 0) (P.2 i)
  raw : ∀ i : Fin (lowQ.eval v),inVec s (src v+i.val*v 0) (X i)

structure Panel (v : Vars) (t : State) (P : AffineFit.Plane (v 0) (v 7)) (X : Fin (lowQ.eval v) → Point (v 0)) : Prop where
  projected : ∀ i : Fin (lowQ.eval v),inVec t (v 10+i.val*v 7) (AffineFit.project P.2 P.1 (X i))
  distances : ∀ i j : Fin (lowQ.eval v),t.reals (mat v+i.val*lowQ.eval v+j.val)=
    Parameters.dist₂ (AffineFit.project P.2 P.1 (X i)) (AffineFit.project P.2 P.1 (X j))

theorem Book.move {v : Vars} {s t : State} (h : Book v s) (g : ∀ j,j<277 → t.ints j=s.ints j) : Book v t := by
  cases h with
  | mk reg raw count mat old dest masks cards flags ordered cube tr means result end_ =>
    constructor
    · intro i; exact (g i (by omega)).trans (reg i)
    all_goals rw [g _ (by decide)]; assumption

theorem run {d n} (xs : List Bool) (tape : Tape d n) (s : State) (v : Vars) (safe : Safe v)
    (P : AffineFit.Plane (v 0) (v 7)) (X : Fin (lowQ.eval v) → Point (v 0)) (data_ : Data v s P X) (book : Book v s) :
    ∃ t, Executes xs tape numeric s t (cost.eval v) ∧ Panel v t P X ∧ Book v t ∧
      (∀ j,30≤j → j<v 10 → t.reals j=s.reals j) ∧ Streams s t := by
  let p := v 7
  let m := lowQ.eval v
  let L := projLayout v safe
  let a := assigned s projectPorts
  have ar : MachineAffineProjectBatch.Registers L a := ⟨book.regs 9,book.regs 7,book.regs 8,book.raw,book.regs 0,book.count,book.regs 10⟩
  obtain ⟨b,hb,vals,g⟩ := MachineAffineProjectBatch.batchExec xs tape a X P.2 P.1 L data_.raw data_.basis data_.origin ar
  have pre (j : ℕ) (hj : j<277) : b.ints j=s.ints j := by
    rw [g.regs j (by omega)]
    have ne (i : ℕ) (hi : 277 ≤ i) : j≠i := by omega
    simp [a,projectPorts,assigned,Assignment.act,setI,write,ne]
  let c := assigned b distancePorts
  have pt : c.ints 280=v 10 := (pre _ (by decide)).trans (book.regs 10)
  have wd : c.ints 281=p := (pre _ (by decide)).trans (book.regs 7)
  have cnt : c.ints 282=m := (pre _ (by decide)).trans book.count
  have dst : c.ints 283=mat v := (pre _ (by decide)).trans book.mat_
  have lo := safe.heapLo
  let Y (i : Fin m) := AffineFit.project P.2 P.1 (X i)
  obtain ⟨t,ht,dist,h⟩ := MachineAffineDistance.matrixExec xs tape c Y (v 10) (mat v) (by omega) (by unfold mat; omega)
    (Or.inl le_rfl) vals pt wd cnt dst
  have regs (j : ℕ) (hj : j<277) : t.ints j=s.ints j := by
    rw [h.regs j (by omega)]
    have ne (i : ℕ) (hi : 280 ≤ i) : j≠i := by omega
    simpa [c,distancePorts,assigned,Assignment.act,setI,write,ne] using pre j hj
  refine ⟨t,?_,⟨?_,dist⟩,Book.move book regs,?_,⟨h.io.samples.trans g.io.samples,h.io.coins.trans g.io.coins,
    h.io.output.trans g.io.output,h.io.inputPos.trans g.io.inputPos⟩⟩
  · convert (assignmentsExec xs tape projectPorts s).seq (hb.seq ((assignmentsExec xs tape distancePorts b).seq ht)) using 1
  · intro i j
    have bound := Nat.mul_le_mul_right (v 7) i.isLt
    rw [Nat.succ_mul] at bound
    exact (h.mem _ (by omega) (Or.inl (by unfold mat; have := j.isLt; omega))).trans (vals i j)
  · intro j hj before
    exact (h.mem j (by omega) (Or.inl (by unfold mat; omega))).trans (g.mem j (by omega) (Or.inl before))
end SeparatedGMM.MachineAffineLowRAMPanel
