import SeparatedGMM.MachineTrainingRowsPhysical
import SeparatedGMM.MachineTrainingRowsSaved
import SeparatedGMM.MachineCovariance

/-! Literal physical training-row production followed by the empirical covariance
machine. The supplied learned prefix, scalars and Gram ports are all read from
the initial state, while the option tags and interleaved view arrays are
written and read within the same execution. -/
noncomputable section
namespace SeparatedGMM.MachineTrainingRowsGram
open Machine MachineCompiler MachineInput MachineTensorNetwork MachineTensorRow MachineTensorScore TensorProgram TensorPacked
  MachineBilinearPlane MachineGramObservation MachineTrainingBatch TrainingArray RecursiveTraining Training Capture JacobiLoop
  MachineTrainingRowsPorts MachineTrainingRowsData PhysicalSplit
variable {d obs r j n N p m bins k J : ℕ}

def code := Stmt.seq MachineTrainingRowsSaved.code MachineCovariance.code
def cost (L : Arena p r m bins N) (width depth h : ℕ) := MachineTrainingRows.cap L+800+
  MachineZeroPlane.cost (r*h)+MachineTrainingBatch.per (width+1) r depth h*N+8

theorem execute (xs : List Bool) (tape : Tape d obs) (s : Machine.State) (c : Schedule) (old : Fin j → Batch r n)
    (L : Arena p r m bins N) (screen : PhysicalMask.Mask m bins) (Q : Rotation p) (hp : r+r+m≤p) (base : ℝ) (a : Fin (J+1))
    (points : Fin N→PhysicalViews.Row k p r) (fixed_ : Fixed L s) (input : Inputs s L screen Q base a points)
    (C P O X Y A H G1 G2 G I : ℕ)
    (hd : 2≤r*(RecursiveTraining.run c j old).1)
    (hh : (RecursiveTraining.run c j old).1≤c.width+1)
    (buf : Buffers r (RecursiveTraining.run c j old).1 (c.width+1) j L.plus L.minus C P O X Y A H G1 G2 G I)
    (pre : PrefixBank s (c.width+1) r j (RecursiveTraining.run c j old).1 C P O G) (wg : s.ints 26=L.plus) (vg : s.ints 27=L.minus)
    (gb : MachineGramUpdate.Input s (r*(RecursiveTraining.run c j old).1) X Y A H G1 G2 G I)
    (tc : s.ints 35=L.tags) (nc : s.ints 38=N) (st : s.ints 34=2*r) (cg : G<C) (tg : G<L.tags)
    (yTop : L.minus+N*(2*r)+2*r≤P)
    (coeffApart : C+2*(j*(c.width+1)*r*(c.width+1))≤L.tags ∨ L.minus+N*(2*r)≤C)
    (mat : Matrices s C (trained c old)) (hv : s.reals H=c.clip) (iv : s.reals I=(N:ℝ)⁻¹) (hn : 0≤c.clip) :
    let views := fun u => PhysicalGrid.atScale screen Q hp base a (points u)
    ∃ t clocks,Executes xs tape code s t clocks ∧ clocks≤cost L c.width j (RecursiveTraining.run c j old).1 ∧
      MachineJacobiPlane.Stored t A (asMatrix (covariance (RecursiveTraining.run c j old).2 hd c views)) ∧
      (∀ z,layoutReg z ∨ 1950≤z → t.ints z=s.ints z) ∧
      (∀ z,30≤z → MachineTrainingRows.Outside L N z →
        (z<P ∧ z≠G1 ∧ z≠G2 ∧ z≠G ∨ A+2*((r*(RecursiveTraining.run c j old).1)*(r*(RecursiveTraining.run c j old).1))≤z) →
        t.reals z=s.reals z) ∧ t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  intro views
  obtain ⟨u,clock,eu,bu,raw,ui,ur,us,uc,uo⟩ := MachineTrainingRowsSaved.execute xs tape s L screen Q hp base a points fixed_ input
  have low (z : ℕ) (h : z<50) := ui z (Or.inl h)
  have ug : MachineGramUpdate.Input u (r*(RecursiveTraining.run c j old).1) X Y A H G1 G2 G I := by
    cases gb; constructor <;> rw [low _ (by decide)] <;> assumption
  have tagEnd := L.tagEnd
  have plusEnd := L.plusEnd
  have outLo (z : ℕ) (h : z<L.tags) : MachineTrainingRows.Outside L N z :=
    ⟨Or.inl h,Or.inl (by omega),Or.inl (by omega)⟩
  have outHi (z : ℕ) (h : L.minus+N*(2*r)≤z) : MachineTrainingRows.Outside L N z :=
    ⟨Or.inr (by omega),Or.inr (by omega),Or.inr h⟩
  have umat : Matrices u C (trained c old) := by
    apply matAt _ mat
    intro z lo hi
    have len : (trained c old).length=j := lengthData ..
    rw [len] at hi
    apply ur _ (buf.lc.trans lo)
    exact coeffApart.elim (fun _ => outLo _ (by omega)) (fun _ => outHi _ (by omega))
  have hl := buf.hg
  have il_ := buf.ig
  have g1 := buf.g12
  have g2 := buf.g2
  obtain ⟨t,cc,et,bt,ok,ti,tr,th,ts,tcoin,to_⟩ := MachineCovariance.execute xs tape u c old views L.tags L.plus L.minus
    C P O X Y A H G1 G2 G I hd hh buf (pre.carry low) ((low _ (by decide)).trans wg) ((low _ (by decide)).trans vg)
    ug ((low _ (by decide)).trans tc) ((low _ (by decide)).trans nc) ((low _ (by decide)).trans st)
    cg (by omega) (by omega) tg (by omega) (by omega) yTop raw umat
    ((ur H buf.lh (outLo H (by omega))).trans hv) ((ur I buf.li (outLo I (by omega))).trans iv) hn
  refine ⟨t,_,eu.seq et,by unfold cost; omega,ok,?_,?_,ts.trans us,tcoin.trans uc,to_.trans uo⟩
  · intro z hz; obtain hz|hz := hz
    · exact (ti z hz).trans (low z (by rcases hz.1 with h|h <;> omega))
    · exact (MachineUpperFrame.keep et (show MachineUpperFrame.privateBelow 1950 MachineCovariance.code by decide) hz).trans
        (ui z (Or.inr (Or.inr ⟨by omega,Or.inr hz⟩)))
  · intro z l out f
    apply Eq.trans _ (ur z l out)
    obtain ⟨h,h1,h2,hg⟩|h := f
    · exact tr z l h h1 h2 hg
    · exact th z h

end SeparatedGMM.MachineTrainingRowsGram
