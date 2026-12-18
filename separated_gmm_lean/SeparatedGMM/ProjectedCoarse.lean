import SeparatedGMM.HighPhysical
import SeparatedGMM.LowPhysical
import SeparatedGMM.BasinHistory

/-! The public dimension test dispatches to the two observable flat readers.
The common guarantee is exactly the comparison margin required for the
original-space pilot after adding the affine-plane residual. -/
noncomputable section
set_option synthInstance.maxSize 1100
open MeasureTheory ProbabilityTheory Set
namespace SeparatedGMM.ProjectedCoarse
open PhysicalLayout PhaseBudget
variable {k p s R : ℕ}
local instance (d : ℕ) : MeasurableSpace (HaarGS.Mat d) := inferInstanceAs (MeasurableSpace (Fin d → Fin d → ℝ))

def z (s R : ℕ) := Nat.clog 2 (s*R)
def high (p s R : ℕ) := cutoff*(aspect*depth (z s R))≤p
instance : Decidable (high p s R) := inferInstanceAs (Decidable (cutoff*(aspect*depth (z s R))≤p))
def lowD : ℕ := cutoff*aspect*4096
def separation := max 8192 (max ScheduledBands.separation (LowReadout.separationConstant (lowD:ℝ)))
def fullSep := separation+1

theorem weaken {k d s R C c : ℕ} (P : Parameters k d) (p : P.Promised s R C) (le : c≤C) :
    P.Promised s R c := by
  refine ⟨p.1,p.2.1,fun i j h => ?_⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show (c:ℝ)≤C by exact_mod_cast le)
    ((P.scale i).coe_nonneg.trans (le_max_left _ _))) (Real.sqrt_nonneg _)).trans (p.2.2 i j h)

def design (hk : 3≤k) (ks : k≤s) (hr : 1≤R) (cond : high p s R) : HighPhysical.Design k p := by
  let n := depth (z s R)
  let e := relative p (z s R)
  have prod : 2≤s*R := (show 2≤s by omega).trans (Nat.le_mul_of_pos_right s hr)
  have hn : 0<n := Nat.mul_pos (by decide) (Nat.clog_pos (by decide) (by omega))
  have pp : 0<p := (Nat.mul_pos (by decide : 0<cutoff) (Nat.mul_pos (by decide : 0<aspect) hn)).trans_le cond
  let he := Real.sqrt_nonneg ((aspect:ℝ)*n/p)
  let hw := GlobalBands.manuscriptWidth p aspect n pp (by decide) hn
  let A := SeededPhysical.setup (@SeededPhysical.seedQ k p) (HaarRotation.splitSize p)
    k n aspect 1 (RankCost.gridExponent p aspect n) (low (z s R)) ScheduledBands.multiplier 16 e
  refine ⟨p/4,HaarRotation.screeningDim p,n,batch (z s R),panel s p (z s R),
    PhysicalEdge.gridLast p n ScheduledBands.multiplier (by exact_mod_cast ScheduledBands.multiplierSpec.1) hn,
    GlobalBands.lastPhase k p R e he hw+1,A,?_,fun x => GlobalBands.first k p R (by omega) x.1,?_,p,16*Real.sqrt n⟩
  · intro l i j; exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp ((HaarGS.fromTapeLaw p).measurable.comp measurable_snd))
  · exact (SeededBands.firstMeasurable k p R (by omega)).comp measurable_fst

structure Stage (k p : ℕ) where
  raw : ℕ
  scalars : ℕ
  read : (Fin raw → Point p) × (Fin scalars → ℝ) → Fin k → Point p
  mread : Measurable read
  a : ℝ

def highStage (hk : 3≤k) (ks : k≤s) (hr : 1≤R) (cond : high p s R) : Stage k p := by
  let A := design hk ks hr cond
  let S := HighPhysical.layout k p A.r A.n A.N A.T A.L
  exact ⟨S.raw,S.scalars,HighPhysical.output A (by omega) ∘ S.decode,(HighPhysical.measurableOutput A (by omega)).comp
    (S.exactLaw (Measure.dirac 0)).measurable,4*Real.sqrt (depth (z s R))⟩

def lowStage (k p s : ℕ) : Stage k p :=
  ⟨LowInitializer.sampleCount k p s,0,fun t => LowReadout.centers k s t.1,
    (LowReadout.centersMeasurable ..).comp measurable_fst,1/16⟩

def stage (k p s R : ℕ) (hk : 3≤k) (ks : k≤s) (hr : 1≤R) : Stage k p :=
  if h : high p s R then highStage hk ks hr h else lowStage k p s

theorem publicRisk (P : Parameters k p) (hk : 3≤k) (ks : k≤s) (hr : 1≤R) (pk : p≤k) (pp : 0<p)
    (prom : P.Promised s R separation) :
    let A := stage k p s R hk ks hr
    ((Sampling.tape P.law A.raw).prod (Sampling.tape (gaussianReal 0 1) A.scalars)).real
      {x | ¬LowReadout.matched P A.a (A.read x)}≤3/100 := by
  unfold stage; split
  next hh =>
    let A := design hk ks hr hh
    let S := HighPhysical.layout k p A.r A.n A.N A.T A.L
    have weak := weaken P prom (show ScheduledBands.separation≤separation from (le_max_left ..).trans (le_max_right ..))
    have bound := ScheduledBands.coarse P weak hk pk ks hr hh
    have r := HighPhysical.risk A P (by omega) (4*Real.sqrt (depth (z s R))) (5*relative p (z s R)) bound
    have m := ((HighPhysical.measurableOutput A (by omega)) (LowReadout.matchedMeasurable P (4*Real.sqrt (depth (z s R))))).compl
    exact ((S.exactLaw P.law).measureReal_preimage m.nullMeasurableSet).le.trans r
  next lo =>
    let A := lowStage k p s
    have prod : 2≤s*R := (show 2≤s by omega).trans (Nat.le_mul_of_pos_right s hr)
    have dim : (p:ℝ)≤(lowD:ℝ)*Real.log ((s:ℝ)*R) := by
      have cap : p≤cutoff*(aspect*depth (z s R)) := le_of_not_ge lo
      have cc : (p:ℝ)≤(cutoff:ℝ)*((aspect:ℝ)*(depth (z s R):ℝ)) := by exact_mod_cast cap
      have log := depthLog prod
      rw [Nat.cast_mul] at log
      have t := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left log (Nat.cast_nonneg (α:=ℝ) aspect)) (Nat.cast_nonneg (α:=ℝ) cutoff)
      unfold lowD; push_cast; exact cc.trans (t.trans_eq (by ring))
    have weak := weaken P prom (show LowReadout.separationConstant (lowD:ℝ)≤separation from (le_max_right ..).trans (le_max_right ..))
    have b := LowReadout.projectedRisk P (by omega) pp (by omega) hr pk ks (Nat.cast_nonneg (α:=ℝ) lowD) dim weak
    have m := ((LowReadout.centersMeasurable k s (LowInitializer.sampleCount k p s) p) (LowReadout.matchedMeasurable P (1/16))).compl
    have μ := (show MeasurePreserving Prod.fst ((Sampling.tape P.law A.raw).prod
      (Sampling.tape (gaussianReal 0 1) A.scalars)) (Sampling.tape P.law A.raw) from measurePreserving_fst)
    exact (μ.measureReal_preimage m.nullMeasurableSet).le.trans (b.trans (by norm_num))

theorem sepLarge : 8192≤fullSep := by
  unfold fullSep
  exact Nat.le_add_right_of_le (le_max_left _ _ : 8192≤separation)

attribute [local irreducible] fullSep separation

theorem margin {d : ℕ} (P : Parameters k d) (hk : 3≤k) (ks : k≤s) (hr : 1≤R) (prom : P.Promised s R fullSep)
    (i j : Fin k) (ij : i≠j) :
    16*((stage k p s R hk ks hr).a+1/100)*(P.scale i:ℝ)≤Parameters.dist₂ (P.center i) (P.center j) := by
  have prod : 2≤s*R := (show 2≤s by omega).trans (Nat.le_mul_of_pos_right s hr)
  let g := Real.sqrt (Real.log ((s:ℝ)*R))
  have big : (8192:ℝ)≤fullSep := by exact_mod_cast sepLarge
  have lg : (1/2:ℝ)≤g := by
    have lb := Real.log_le_log (by norm_num : 0<(2:ℝ)) (show 2≤(s:ℝ)*R by exact_mod_cast prod)
    apply Real.le_sqrt_of_sq_le; linarith only [lb,Real.log_two_gt_d9]
  have le : 16*((stage k p s R hk ks hr).a+1/100) ≤8192*g := by
    unfold stage; split
    · change 16*(4*Real.sqrt (depth (z s R))+1/100)≤8192*g
      have h := Real.sqrt_le_sqrt (depthLog prod)
      rw [Nat.cast_mul,Real.sqrt_mul (by norm_num : (0:ℝ)≤4096),
        show Real.sqrt 4096=64 by rw [show (4096:ℝ)=64^2 by norm_num,Real.sqrt_sq (by norm_num)]] at h
      dsimp [g,z] at lg ⊢; linarith only [h,lg]
    · change 16*(1/16+1/100)≤8192*g; linarith only [lg]
  have d := mul_le_mul le (le_max_left (P.scale i:ℝ) (P.scale j:ℝ)) (P.scale i).coe_nonneg
    (show 0≤8192*g by positivity)
  have C := mul_le_mul_of_nonneg_right big (show 0≤g from Real.sqrt_nonneg _)
  obtain h := (d.trans (mul_le_mul_of_nonneg_right C ((P.scale i).coe_nonneg.trans (le_max_left _ _))))
  exact h.trans ((by ring : (fullSep:ℝ)*g*max (P.scale i:ℝ) (P.scale j:ℝ)= _).trans_le (prom.2.2 i j ij))

end SeparatedGMM.ProjectedCoarse
