import SeparatedGMM.MachineAffineLowRAMInput
import SeparatedGMM.MachineAffineLowRAMScan

/-! The complete low-dimensional continuation on the global fit and cached raw
panel. Every projected row, metric entry and selected mask is computed from RAM. -/
namespace SeparatedGMM.MachineAffineLowRAM
open Machine MachineCompiler MachineSchedule MachineAffineLowRAMPlan MachineAffineLowRAMPanel MachineAffineTranspose
open MachineAffinePower (inVec)

def prefix_ := Stmt.seq plan numeric
def code := Stmt.seq prefix_ MachineAffineLowRAMScan.code
def cost : Expr 11 := .plus (.plus planCost MachineAffineLowRAMPanel.cost) MachineAffineLowRAMScan.cost

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
private theorem safeRegs : MachineUpperFrame.privateBelow 1024 prefix_ := by decide

theorem run {D n} (xs : List Bool) (tape : Tape D n) (s : State) (v : Vars) (input : vars s=v) (safe : Safe v)
    (P : AffineFit.Plane (v 0) (v 7)) (X : Fin (lowQ.eval v) → Point (v 0)) (stored : Data v s P X) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cost.eval v ∧
      MachinePilotAssembly.Materialized t P (fun i=>AffineFit.liftCenter P
        (LowReadout.centers (v 1) (v 2) (fun j=>AffineFit.project P.2 P.1 (X j)) i)) ∧
      (∀ j,30≤j → j<v 10 → t.reals j=s.reals j) ∧ (∀ j,j<7 ∨ 1024≤j → t.ints j=s.ints j) ∧ Streams s t := by
  obtain ⟨a,plan_,book,same⟩ := MachineAffineLowRAMPlan.planExec xs tape s
  rw [input] at plan_ book
  have aData : Data v a P X := ⟨fun j=>(congrFun same.1 _).trans (stored.origin j),
    fun i j=>(congrFun same.1 _).trans (stored.basis i j),fun i j=>(congrFun same.1 _).trans (stored.raw i j)⟩
  obtain ⟨b,hb,panel,bk,mem,io⟩ := MachineAffineLowRAMPanel.run xs tape a v safe P X aData book
  have ex := plan_.seq hb
  have o : inVec b (v 8) P.1 := fun j=>(mem _ (by have := safe.originLo; omega)
    (by have := safe.originEnd; have := j.isLt; omega)).trans (aData.origin j)
  have mat (i : Fin (v 7)) : inVec b (v 9+i.val*v 0) (P.2 i) := by
    intro j
    have end_ := Nat.mul_le_mul_right (v 0) i.isLt; rw [Nat.succ_mul] at end_
    exact (mem _ (by have := safe.basisLo; omega) (by have := safe.basisEnd; have := j.isLt; omega)).trans (aData.basis i j)
  obtain ⟨t,c,ht,bound,vals,frame,keep,st⟩ := MachineAffineLowRAMScan.run xs tape b v safe P X panel bk o mat
  refine ⟨t,_,ex.seq ht,Nat.add_le_add_left bound _,vals,fun j hj hi=>(frame j hj hi).trans ((mem j hj hi).trans (congrFun same.1 j)),
    fun j hj=>(keep j hj).trans ?_,⟨st.samples.trans (io.samples.trans same.2.2.1),st.coins.trans (io.coins.trans same.2.2.2.1),
      st.output.trans (io.output.trans same.2.2.2.2),st.inputPos.trans (io.inputPos.trans same.2.1)⟩⟩
  rcases hj with lo|high
  · have orig (j : Fin 7) : v (j.castLE (by decide))=s.ints j := by
      rw [←input]; fin_cases j <;> rfl
    exact (bk.regs ⟨j,by omega⟩).trans (orig ⟨j,lo⟩)
  · exact MachineUpperFrame.keep ex safeRegs high

theorem shaped {ambient n d p k sc m} (xs : List Bool) (tape : Tape ambient n) (s : State) (v : Vars)
    (input : vars s=v) (safe : Safe v) (dim : v 0=d) (rank : v 7=p) (comps : v 1=k) (weight : v 2=sc)
    (len : lowQ.eval v=m) (P : AffineFit.Plane d p) (X : Fin m → Point d)
    (o : inVec s (v 8) P.1) (matrix : ∀ i : Fin p,inVec s (v 9+i.val*d) (P.2 i))
    (raw : ∀ i : Fin m,inVec s (src v+i.val*d) (X i)) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cost.eval v ∧
      MachinePilotAssembly.Materialized t P (fun i=>AffineFit.liftCenter P
        (LowReadout.centers k sc (fun j=>AffineFit.project P.2 P.1 (X j)) i)) ∧
      (∀ j,30≤j → j<v 10 → t.reals j=s.reals j) ∧ (∀ j,j<7 ∨ 1024≤j → t.ints j=s.ints j) ∧ Streams s t := by
  subst d; subst p; subst k; subst sc; subst m
  exact run xs tape s v input safe P X ⟨o,matrix,raw⟩

theorem costPolynomial : ∃ B a : ℕ, ∀ T (v : Vars),1≤T → (∀ i,v i≤T) → cost.eval v≤B*T^a := polynomialBound cost
end SeparatedGMM.MachineAffineLowRAM
