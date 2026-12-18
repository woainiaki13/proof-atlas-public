import SeparatedGMM.MachineGridTrainingFamily

/-! Exact source data needed by a phase. Each training row and fresh test
point is read from the same decoded physical packet. -/
noncomputable section
namespace SeparatedGMM.MachineGridTrainingSource
open Machine MachineSigns MachinePhaseLayout MachineGridTrainingFamily MachineGridOneScale
open MachinePhysicalOffsets MachinePairStats PhysicalSplit TensorPhysicalArray MachineTrainingRowsPhysical MachineTrainingRowsPorts
open RecursiveTraining
abbrev phase (a : Sizes ℕ) (v : Valid a) : Fin (a.last+1) := ⟨a.phase,v.phase⟩
abbrev phaseRows (a : Sizes ℕ) (v : Valid a) (hk : 0<a.k) (raw : ℕ→Point a.p) (gauss : ℕ→ℝ) :=
  (HighPhysical.inject hk (MachineGridTrainingPhysical.packet (k:=a.k) (r:=a.r) (n:=a.levels) (N:=a.N) (T:=a.T)
    raw gauss (phase a v))).1

structure Facts (a : Sizes ℕ) (s : State) (Q : Rotation a.p) (screen : PhysicalMask.Mask a.m a.H)
    (raw : ℕ→Point a.p) (gauss : ℕ→ℝ) (c : Schedule) : Prop where
  rotation : ∀ i : Fin (highRaw a.k (a.last+1) a.levels a.N a.T),
    reads s (a.rot+i.val*a.p) (rotated Q (raw i.val))
  gaussian : ∀ i : Fin (highNormals a.p a.r (a.last+1) a.levels a.N),s.reals (a.normal+i)=gauss i
  centers : MachineMask.centersAt s (layout a).centers screen.c
  radii : reads s (layout a).radii (radii screen)
  limit : s.reals ((layout a).scalar+2)=pairLimit screen
  gain : s.reals ((layout a).scalar+4)=Real.sqrt (PhysicalGrid.variance screen:ℝ)
  norm : s.reals ((layout a).scalar+3)=PhysicalEdge.normCut screen.b a.p a.levels
  clip : s.reals (layout a).clip=c.clip
  reciprocal : s.reals (layout a).reciprocal=(a.N:ℝ)⁻¹
  threshold : s.reals (layout a).theta=c.threshold

theorem ready (a : Sizes ℕ) (v : Valid a) (hk : 0<a.k) (hn : 0<a.levels) (c : Schedule)
    (wc : c.width=a.M) (ws : c.sweeps=a.sweeps) (s t : State) (Q : Rotation a.p) (mask : PhysicalMask.Mask a.m a.H)
    (raw : ℕ→Point a.p) (gauss : ℕ→ℝ) (base : ℝ) (facts : Facts a s Q mask raw gauss c)
    (ports : Ports.Bound a s) (depth : s.ints 1030=a.levels)
    (fr : MachineGridBankInputs.Frame s t (layout a).cutoffs (a.J+1))
    (inv : ∀ i : Fin (a.J+1),t.reals ((layout a).inverse+i)=(PhysicalEdge.grid base i)⁻¹) :
    Ready (family a v hn c wc) Q mask base (phaseRows a v hk raw gauss) t := by
  let F := family a v hn c wc
  let b := layout a
  let l := phase a v
  let rows_ := phaseRows a v hk raw gauss
  have before : MaskBounds a b := maskBounds a v
  have past : a.past≤b.scalar := afterInput a
  have cutBound : b.scalar+5≤b.cutoffs := by
    have u := before.unpack; have r := before.radii; have ce := before.centers
    have tr := before.transposed; have th := before.thresholds
    omega
  have f (j : ℕ) (lo : 100≤j) (hi : j<1900) : t.ints j=s.ints j := fr.regs _ (Or.inr ⟨lo,Or.inl (by omega)⟩)
  have pDone := phaseSources ports
  have early (j : ℕ) (lo : 30≤j) (hi : j<b.cutoffs) := fr.mem j lo (Or.inl hi)
  have cutLo : 30≤b.cutoffs := by have := before.scalars; omega
  have cEq : b.cutoffs+(a.J+1)+(a.J+1)=b.clip := by rw [before.inverse,before.constants]
  have late (j : ℕ) (hj : b.clip≤j) := fr.mem j (by omega) (Or.inr (by change b.cutoffs+(a.J+1)+(a.J+1)≤j; omega))
  have rot (i : Fin (highRaw a.k (a.last+1) a.levels a.N a.T)) :
      reads t (a.rot+i.val*a.p) (rotated Q (raw i.val)) := by
    intro j
    have idx := MachineTapeLayout.indexBound i j
    exact (early _ (by have := v.rotLo; omega) (by have := v.rotEnd; omega)).trans (facts.rotation i j)
  have noise (i : Fin (highNormals a.p a.r (a.last+1) a.levels a.N)) : t.reals (a.normal+i)=gauss i := by
    exact (early _ (by have := v.normalLo; omega) (by have := v.normalEnd; have := i.isLt; omega)).trans (facts.gaussian i)
  refine ⟨?_,?_,?_,?_,(f _ (by decide) (by decide)).trans depth,?_,
    fun i=>(late _ le_rfl).trans facts.clip,fun i=>(late _ (show b.clip≤b.clip+1 by omega)).trans facts.reciprocal,
    fun i=>(late _ (show b.clip≤b.clip+1+1 by omega)).trans facts.threshold⟩
  · intro i j h₁ h₂ h₃; exact (f _ (by omega) (by omega)).trans (rowPorts ports v i ⟨0,hn⟩ j h₁ h₂ h₃)
  · intro i j lo hi n1 n4 n9 n24
    have q := stagePorts ports i j lo hi n1 n4 n9 n24
    rw [←wc,←ws] at q
    exact (f _ (by omega) (by omega)).trans q
  · intro i; change t.ints 1800=b.rx+0*(a.N*(a.p+a.p))
    rw [zero_mul,add_zero]; exact (f _ (by decide) (by decide)).trans pDone.1
  · intro i; change t.ints 1801=b.rg+0*(a.N*(a.r+a.r))
    rw [zero_mul,add_zero]; exact (f _ (by decide) (by decide)).trans pDone.2.1
  · intro i j
    let q := F.banks i
    let B := q.atLevel j
    have eqr (u : Fin a.N) : rows_ j u=MachineTrainingRowsPhysical.row hk l j u raw gauss a.levels a.N a.T a.r :=
      layoutEq hk l j u a.r a.T raw gauss
    change MachineTrainingRowsData.Inputs t B mask Q base i (rows_ j)
    rw [show rows_ j=fun u : Fin a.N=>MachineTrainingRowsPhysical.row hk l j u raw gauss a.levels a.N a.T a.r from funext eqr]
    apply MachineTrainingRowsPhysical.inputs t B mask Q base i hk l j raw gauss a.rot a.normal
    · change b.rx+0*(a.N*(a.p+a.p))+j.val*(a.N*(a.p+a.p))=_
      simp [b,layout,trainPoint,l,phase]; ring
    · change b.rg+0*(a.N*(a.r+a.r))+j.val*(a.N*(a.r+a.r))=_
      simp [b,layout,perturbation,l,phase]; ring
    · intro u side
      exact rot ⟨_,MachineHaarPhysical.trainBound a.k l j u side⟩
    · exact noise
    · refine ⟨?_,?_,?_,?_,inv i⟩
      · intro z w
        have idx := MachineTapeLayout.indexBound z w
        exact (early _ (by have := before.scalars; have := before.unpack; have := before.radii; have := before.centers; change 30≤b.centers+z.val*a.m+w.val; omega)
          (by have := before.transposed; have := before.thresholds; change b.centers+z.val*a.m+w.val<b.cutoffs; omega)).trans (facts.centers z w)
      · intro z
        exact (early _ (by have := before.scalars; have := before.unpack; have := before.radii; change 30≤b.radii+z.val; omega)
          (by have := before.centers; have := before.transposed; have := before.thresholds; have := z.isLt; change b.radii+z.val<b.cutoffs; omega)).trans (facts.radii z)
      · exact (early _ (by have := before.scalars; change 30≤b.scalar+2; omega) (by change b.scalar+2<b.cutoffs; omega)).trans facts.limit
      · exact (early _ (by have := before.scalars; change 30≤b.scalar+4; omega) (by change b.scalar+4<b.cutoffs; omega)).trans facts.gain

end SeparatedGMM.MachineGridTrainingSource
