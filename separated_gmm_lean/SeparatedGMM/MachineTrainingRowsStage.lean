import SeparatedGMM.MachineTrainingRowsPhysical
import SeparatedGMM.MachineTrainingStage
import SeparatedGMM.MachineBasinRegisters

/-! Produce the option-valued physical batch, learn the next recursive layer,
and append its coefficients in one bounded program, including rank-zero paths. -/
noncomputable section
namespace SeparatedGMM.MachineTrainingRowsStage
open Machine MachineCompiler MachineInput MachineTensorNetwork TensorPacked TensorProgram Training RecursiveTraining RecursiveLayerData
  MachineTrainingRowsPorts MachineTrainingRowsData MachineTrainingBatch MachineTrainingStage PhysicalSplit
variable {d n r j N p m bins k J : ℕ}

def code := Stmt.seq MachineTrainingRows.code MachineTrainingStage.code
def cost (L : Arena p r m bins N) (z : Layout) (h depth width sweeps : ℕ) :=
  MachineTrainingRows.cap L+MachineTrainingStage.cap z r h depth N width sweeps

def stable (i : ℕ) := i < 7 ∨ i=379 ∨ (1000 ≤ i ∧ i < 1698) ∨ (1765 ≤ i)

structure Frame (s t : Machine.State) (L : Arena p r m bins N) (z : Layout) (depth K : ℕ) :
    Prop extends MachineAffineTranspose.Streams s t where
  ints : ∀ i,stable i → t.ints i=s.ints i
  low : ∀ i,30 ≤ i → MachineTrainingRows.Outside L N i → i < z.P → i ≠ z.G1 → i ≠ z.G2 → i ≠ z.G → 
    i < cursor z depth r K ∨ cursor z depth r K+MachinePackedLayer.words r K ≤ i → t.reals i=s.reals i
  high : ∀ i,MachineTrainingRows.Outside L N i → z.D+MachinePackedLayer.words r K ≤ i → t.reals i=s.reals i

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem execute (xs : List Bool) (tape : Tape d n) (s : Machine.State) (c : Schedule) (old : Fin j → Batch r N)
    (L : Arena p r m bins N) (z : Layout) (screen : PhysicalMask.Mask m bins) (Q : Rotation p) (hp : r+r+m ≤ p) (base : ℝ) (a : Fin (J+1))
    (points : Fin N → PhysicalViews.Row k p r) (fixed_ : Fixed L s) (input : Inputs s L screen Q base a points)
    (pt : Ports s z r (RecursiveTraining.run c j old).1 j N c.width c.sweeps)
    (mem : Memory z r (RecursiveTraining.run c j old).1 (c.width+1) j N)
    (tag : z.T=L.tags) (plus : z.W=L.plus) (minus : z.V=L.minus)
    (coeffApart : z.C+2*(j*(c.width+1)*r*(c.width+1)) ≤ L.tags ∨ L.minus+N*(2*r) ≤ z.C)
    (mat : Matrices s z.C (trained c old)) (hv : s.reals z.H=c.clip) (iv : s.reals z.I=(N:ℝ)⁻¹)
    (tv : s.reals z.θ=c.threshold) (hn : 0 ≤ c.clip) :
    let views := fun u => PhysicalGrid.atScale screen Q hp base a (points u)
    ∃ t clocks,Executes xs tape code s t clocks ∧ clocks ≤ cost L z (RecursiveTraining.run c j old).1 j c.width c.sweeps ∧
      t.ints 30=(RecursiveTraining.step c (RecursiveTraining.run c j old) views).1 ∧
      Matrices t z.C (trained c old ++ [nextMatrix c (RecursiveTraining.run c j old) views]) ∧
      Frame s t L z j (c.width+1) := by
  intro views
  obtain ⟨u,cu,eu,bu,raw,ui,ur,us,uc,uo⟩ := MachineTrainingRows.execute xs tape s L screen Q hp base a points fixed_ input
  have pts : Ports u z r (RecursiveTraining.run c j old).1 j N c.width c.sweeps := fun i lo hi =>
    (ui i (by unfold MachineTrainingRows.Kept;omega)).trans (pt i lo hi)
  have tagEnd := L.tagEnd
  have plusEnd := L.plusEnd
  have outLo (i : ℕ) (h : i < L.tags) : MachineTrainingRows.Outside L N i :=
    ⟨Or.inl h,Or.inl (by omega),Or.inl (by omega)⟩
  have outHi (i : ℕ) (h : L.minus+N*(2*r) ≤ i) : MachineTrainingRows.Outside L N i :=
    ⟨Or.inr (by omega),Or.inr (by omega),Or.inr h⟩
  have umat : Matrices u z.C (trained c old) := by
    apply matAt _ mat
    intro i lo hi
    have len : (trained c old).length=j := lengthData ..
    rw [len] at hi
    apply ur _ (mem.buf.lc.trans lo)
    exact coeffApart.elim (fun _ => outLo _ (by omega)) (fun _ => outHi _ (by omega))
  have hl := mem.buf.hg
  have il_ := mem.buf.ig
  have θl := mem.θhigh
  have g1 := mem.buf.g12
  have g2 := mem.buf.g2
  have tg : z.G < L.tags := tag ▸ mem.tg 
  obtain ⟨t,ct,et,bt,hit,written,fr⟩ := MachineTrainingStage.execute xs tape u z c old views pts mem
    (by rw [tag,plus,minus];exact raw) umat ((ur _ mem.buf.lh (outLo _ (by omega))).trans hv)
    ((ur _ mem.buf.li (outLo _ (by omega))).trans iv) ((ur _ mem.θlo (outLo _ (by omega))).trans tv) hn
  have ex := eu.seq et
  refine ⟨t,_,ex,Nat.add_le_add bu bt,hit,written,⟨⟨fr.samples.trans us,fr.coins.trans uc,fr.output.trans uo,
    MachineAffineFrame.inputPos ex (by decide)⟩,?_,?_,?_⟩⟩
  · intro i h
    obtain h|h|h|h := h
    · exact MachineBasinRegisters.intsKeep ex (keep:=fun a=>decide (a < 7 ∨ a=379)) (by decide) (by simp [h])
    · exact MachineBasinRegisters.intsKeep ex (keep:=fun a=>decide (a < 7 ∨ a=379)) (by decide) (by simp [h])
    · exact (fr.regs i h.1 (Or.inl h.2)).trans (ui i (by unfold MachineTrainingRows.Kept;omega))
    · exact (fr.regs i (by omega) (Or.inr (by omega))).trans (MachineUpperFrame.keep eu
        (show MachineUpperFrame.privateBelow 1765 MachineTrainingRows.code by decide) h)
  · intro i l o hp_ n1 n2 ng nc; exact (fr.low i l hp_ n1 n2 ng nc).trans (ur i l o)
  · intro i o hi
    have T := mem.buf.lc
    have Top := mem.buf.coeff
    have S := mem.buf.seed
    have X := mem.buf.x
    have Y := mem.buf.y
    have A := mem.buf.out
    have D := mem.aDiag
    exact (fr.high i hi).trans (ur i (by omega) o)

end SeparatedGMM.MachineTrainingRowsStage
