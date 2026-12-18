import SeparatedGMM.MachineZeroPlane
import SeparatedGMM.MachineEmpiricalCovariance

/-! From the stored physical view batch and the learned prefix directly to
the initialized covariance matrix expected by the Jacobi machine. -/
noncomputable section
namespace SeparatedGMM.MachineCovariance
open Machine MachineCompiler MachineInput MachineTensorNetwork MachineTensorRow MachineTensorScore TensorProgram TensorPacked
  MachineBilinearPlane MachineGramObservation MachineTrainingBatch TrainingArray RecursiveTraining Training Capture JacobiLoop

def code := Stmt.seq MachineZeroPlane.code MachineTrainingBatch.code

theorem execute {d obs r j n N} (xs : List Bool) (tape : Tape d obs) (s : Machine.State) (c : Schedule) (old : Fin j → Batch r n)
    (rows : Batch r N) (T W V C P O X Y A H G1 G2 G I : ℕ)
    (hd : 2≤r*(RecursiveTraining.run c j old).1)
    (hh : (RecursiveTraining.run c j old).1≤c.width+1)
    (buf : Buffers r (RecursiveTraining.run c j old).1 (c.width+1) j W V C P O X Y A H G1 G2 G I)
    (pre : PrefixBank s (c.width+1) r j (RecursiveTraining.run c j old).1 C P O G) (wg : s.ints 26=W) (vg : s.ints 27=V)
    (gb : MachineGramUpdate.Input s (r*(RecursiveTraining.run c j old).1) X Y A H G1 G2 G I)
    (tc : s.ints 35=T) (nc : s.ints 38=N) (st : s.ints 34=2*r) (cg : G<C) (wlo : G<W) (vlo : G<V) (tg : G<T)
    (tagTop : T+N≤P) (xTop : W+N*(2*r)+2*r≤P) (yTop : V+N*(2*r)+2*r≤P)
    (raw : Rows s T W V rows) (mat : Matrices s C (trained c old))
    (hv : s.reals H=c.clip) (iv : s.reals I=(N:ℝ)⁻¹) (hn : 0≤c.clip) :
    ∃ t cost, Executes xs tape code s t cost ∧
      cost≤MachineZeroPlane.cost (r*(RecursiveTraining.run c j old).1)+MachineTrainingBatch.per (c.width+1) r j (RecursiveTraining.run c j old).1*N+8 ∧
      MachineJacobiPlane.Stored t A (asMatrix (covariance (RecursiveTraining.run c j old).2 hd c rows)) ∧
      (∀ k,layoutReg k → t.ints k=s.ints k) ∧
      (∀ k,30≤k → k<P → k≠G1 → k≠G2 → k≠G → t.reals k=s.reals k) ∧
      (∀ k,A+2*((r*(RecursiveTraining.run c j old).1)*(r*(RecursiveTraining.run c j old).1))≤k → t.reals k=s.reals k) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let h := (RecursiveTraining.run c j old).1
  let D := trained c old
  have len : D.length=j := lengthData ..
  obtain ⟨u,init,z,ui,ur,us,uc,uo⟩ := MachineZeroPlane.execute xs tape s A gb.dim gb.out
  have before (k : ℕ) (lt : k<P) : u.reals k=s.reals k := ur k (Or.inl (by have := buf.seed; have := buf.x; have := buf.y; have := buf.out; omega))
  have um : Matrices u C D := matAt (fun k _ hi=>before _ (by have := buf.coeff; rw [len] at hi; omega)) mat
  have rawU : Rows u T W V rows := by
    constructor
    · intro i; rw [before _ (by omega)]; exact raw.tags i
    · intro i
      have b := Nat.mul_le_mul_right (2*r) (Nat.le_of_lt i.isLt)
      exact payloadAt (fun k _ hi=>before _ (by omega)) (fun k _ hi=>before _ (by omega)) (raw.views i)
  have preU : PrefixBank u (c.width+1) r D.length h C P O G := by rw [len]; exact pre.carry ui
  have gbU : MachineGramUpdate.Input u (r*h) X Y A H G1 G2 G I := by
    cases gb; constructor <;> rw [ui _ (by decide)] <;> assumption
  have hl : H<P := by have := buf.hg; have := buf.g12; have := buf.g2; have := buf.before; omega
  have il_ : I<P := by have := buf.ig; have := buf.g12; have := buf.g2; have := buf.before; omega
  obtain ⟨t,cost,loop_,bound,out,ti,tr,th,ts,tc',to_⟩ := MachineTrainingBatch.execute xs tape u D T W V C P O X Y A H G1 G2 G I
    c.clip (N:ℝ)⁻¹ rows (fun _ _=>0) (by omega) hh (by rwa [len]) preU ((ui _ (by decide)).trans wg) ((ui _ (by decide)).trans vg)
    gbU ((ui _ (by decide)).trans tc) ((ui _ (by decide)).trans nc) ((ui _ (by decide)).trans st) cg wlo vlo tg tagTop xTop yTop rawU um z
    ((before _ hl).trans hv) ((before _ il_).trans iv) hn
  rw [len] at bound
  refine ⟨t,_,init.seq loop_,by omega,MachineEmpiricalCovariance.stored c old hh hd rows t A (by simpa [D] using out),
    fun k ok=>(ti k ok).trans (ui k (by rcases ok with ⟨hi,_⟩; omega)),fun k lo hi n1 n2 ng=>(tr k lo hi n1 n2 ng).trans (before k hi),
    fun k hi=>(th k hi).trans (ur k (Or.inr hi)),ts.trans us,tc'.trans uc,to_.trans uo⟩

end SeparatedGMM.MachineCovariance
