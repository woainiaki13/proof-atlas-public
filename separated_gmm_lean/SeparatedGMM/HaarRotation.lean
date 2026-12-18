import SeparatedGMM.HaarGS
import SeparatedGMM.PhysicalSplit
import SeparatedGMM.RotationTail
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! The directional distribution of the rotation used on the physical signal
coordinates. Right invariance acts on the fixed direction; averaging an
independent Gaussian direction identifies its complete law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Set
open scoped Matrix ENNReal
namespace SeparatedGMM.HaarRotation
open RotationTail
variable {d : ℕ}

local instance matrixMeas : MeasurableSpace (PhysicalSplit.Rotation d) :=
  inferInstanceAs (MeasurableSpace (Fin d → Fin d → ℝ))

theorem energyDot (x : Point d) : energy x = x ⬝ᵥ x := by
  simp [energy,Screen.sqDistance,dotProduct,sq]

theorem orthogonalEnergy (Q : PhysicalSplit.Rotation d) (hQ : Q*Qᵀ=1) (x : Point d) :
    energy (Q *ᵥ x) = energy x := by
  rw [energyDot,energyDot,Matrix.dotProduct_mulVec,Matrix.vecMul_mulVec,
    (mul_eq_one_comm.mp hQ),Matrix.vecMul_one]

private theorem normScale {x : Point d} (hx : x ≠ 0) :
    energy (RotationTail.normalize x) = 1 := by
  have ex : energy x ≠ 0 := by rwa [energyDot,Ne, dotProduct_self_eq_zero]
  have e : energy (RotationTail.normalize x) = energy x / (Real.sqrt (energy x))^2 := by
    simp [RotationTail.normalize,energy,Screen.sqDistance,div_pow,Finset.sum_div]
  rw [e,Real.sq_sqrt (show 0 ≤ energy x from Screen.sqDistance_nonneg 0 x),div_self ex]

private theorem normalizeRotate (Q : PhysicalSplit.Rotation d) (hQ : Q*Qᵀ=1) (x : Point d) :
    Q *ᵥ RotationTail.normalize x = RotationTail.normalize (Q*ᵥx) := by
  have h (v : Point d) : RotationTail.normalize v = (Real.sqrt (energy v))⁻¹ • v := by
    funext i; simp [RotationTail.normalize,div_eq_inv_mul]
  rw [h,h,Matrix.mulVec_smul,orthogonalEnergy Q hQ]

/-- Reflection across the hyperplane perpendicular to x−y sends x to y when
their squared norms agree. The identity handles a vanishing normal. -/
private theorem sameSphere {x y : Point d} (h : energy x = energy y) :
    ∃ O : PhysicalSplit.Rotation d, O*Oᵀ=1 ∧ O*ᵥx=y := by
  classical
  by_cases eq : x=y
  · exact ⟨1,by simp,by simpa using eq⟩
  let u := x-y
  let D := u ⬝ᵥ u
  let T := vecMulVec u u
  let c := 2/D
  have hu : u ≠ 0 := sub_ne_zero.mpr eq
  have hD : D ≠ 0 := fun hz => hu (dotProduct_self_eq_zero.mp hz)
  have ee : x ⬝ᵥ x = y ⬝ᵥ y := by simpa only [energyDot] using h
  have coeff : 2*(u ⬝ᵥ x) = D := by
    dsimp only [D,u]
    rw [sub_dotProduct, dotProduct_sub,sub_dotProduct,sub_dotProduct,dotProduct_comm y x,ee]
    ring
  have TT : T*T = D • T := by
    rw [show T*T = vecMulVec u ((u ⬝ᵥ u) • u) from vecMulVec_mul_vecMulVec .., vecMulVec_smul]
  have tr : Tᵀ = T := transpose_vecMulVec .. 
  refine ⟨1-c • T,?_,?_⟩
  · rw [transpose_sub,transpose_one,transpose_smul,tr,sub_mul,mul_sub,one_mul,one_mul,mul_sub,
      mul_one,smul_mul_assoc,mul_smul_comm,TT]
    ext i j
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    dsimp [c]
    field_simp
    ring
  · rw [sub_mulVec,one_mulVec,smul_mulVec]
    have act : T*ᵥx = (u ⬝ᵥ x) • u := by
      ext i
      change (∑ j, (u i*u j)*x j) = _ 
      simp only [Pi.smul_apply,smul_eq_mul,dotProduct,Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [act,smul_smul,show c*(u ⬝ᵥ x)=1 by dsimp [c]; field_simp; linarith only [coeff],one_smul]
    exact sub_sub_cancel x y

private theorem mact : Measurable (fun t : PhysicalSplit.Rotation d × Point d => t.1*ᵥt.2) := by
  unfold Matrix.mulVec dotProduct
  fun_prop

private theorem mNorm : Measurable (RotationTail.normalize (d:=d)) := by unfold RotationTail.normalize energy Screen.sqDistance; fun_prop

private theorem gaussianNeZero (hd : 0 < d) : ∀ᵐ x ∂Screen.gaussianPanel d, x ≠ 0 := by
  let i : Fin d := ⟨0,hd⟩
  haveI : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal (by norm_num)
  have ac : ∀ᵐ y ∂gaussianReal 0 1, y ≠ 0 := by rw [ae_iff]; simp
  have h := (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i).quasiMeasurePreserving.ae
    ac
  filter_upwards [h] with x hx
  exact fun eq => hx (congrFun eq i)

/-- Identifying the orbit distribution by averaging over a second, independent
Gaussian direction. This argument uses the full two-factor law, not any
independence between the effects of Q on different external directions. -/
theorem directionLaw (ρ : Measure (PhysicalSplit.Rotation d)) [IsProbabilityMeasure ρ] (hd : 0 < d)
    (orth : ∀ᵐ Q ∂ρ, Q*Qᵀ=1) (right : ∀ O : PhysicalSplit.Rotation d, O*Oᵀ=1 →
      MeasurePreserving (fun Q => Q*O) ρ ρ) {x : Point d} (hx : x ≠ 0) :
    MeasurePreserving (fun Q : PhysicalSplit.Rotation d => Q*ᵥRotationTail.normalize x)
      ρ ((Screen.gaussianPanel d).map RotationTail.normalize) := by
  let G := Screen.gaussianPanel d
  let v := RotationTail.normalize x
  have mv (w : Point d) : Measurable (fun Q : PhysicalSplit.Rotation d => Q*ᵥw) :=
    mact.comp (measurable_id.prodMk measurable_const)
  refine ⟨mv v,?_⟩
  ext S hS
  rw [Measure.map_apply (mv v) hS, Measure.map_apply mNorm hS]
  let T : Set (PhysicalSplit.Rotation d × Point d) := {p | p.1 *ᵥ RotationTail.normalize p.2 ∈ S}
  have mt : MeasurableSet T := (mact.comp (measurable_fst.prodMk (mNorm.comp measurable_snd))) hS
  have fixed (y : Point d) (hy : y≠0) :
      ρ ((fun Q : PhysicalSplit.Rotation d => (Q,y)) ⁻¹' T) =
        ρ ((fun Q : PhysicalSplit.Rotation d => Q*ᵥv) ⁻¹' S) := by
    obtain ⟨O,hO,hv⟩ := sameSphere ((normScale hx).trans (normScale hy).symm)
    have tr := (right O hO).measure_preimage ((mv v) hS).nullMeasurableSet
    apply Eq.trans _ tr
    congr 1
    ext Q
    change Q*ᵥRotationTail.normalize y ∈ S ↔ (Q*O)*ᵥv ∈ S
    rw [←Matrix.mulVec_mulVec,←hv]
  have fiber (Q : PhysicalSplit.Rotation d) (hQ : Q*Qᵀ=1) :
      G (Prod.mk Q ⁻¹' T) = G (RotationTail.normalize ⁻¹' S) := by
    have tr := (PhysicalSplit.standardRotation Q hQ).measure_preimage (mNorm hS).nullMeasurableSet
    apply Eq.trans _ tr
    congr 1
    ext y
    change Q*ᵥRotationTail.normalize y ∈ S ↔ RotationTail.normalize (Q*ᵥy) ∈ S
    rw [normalizeRotate Q hQ]
  have f₁ : (ρ.prod G) T = G (RotationTail.normalize ⁻¹' S) := by
    rw [Measure.prod_apply mt]
    calc
      _ = ∫⁻ _ : PhysicalSplit.Rotation d, G (RotationTail.normalize ⁻¹' S) ∂ρ :=
        lintegral_congr_ae (orth.mono fiber)
      _ = _ := by simp
  have f₂ : (ρ.prod G) T = ρ ((fun Q : PhysicalSplit.Rotation d => Q*ᵥv) ⁻¹' S) := by
    rw [Measure.prod_apply_symm mt]
    calc
      _ = ∫⁻ _ : Point d, ρ ((fun Q : PhysicalSplit.Rotation d => Q*ᵥv) ⁻¹' S) ∂G :=
        lintegral_congr_ae ((gaussianNeZero hd).mono fixed)
      _ = _ := by simp
  exact f₂.symm.trans f₁

private theorem sqrtScale (c : ℝ) (x : Point d) :
    Real.sqrt (energy (c • x)) = |c| * Real.sqrt (energy x) := by
  have e : energy (c • x) = c^2*energy x := by
    simp [energy,Screen.sqDistance,mul_pow,Finset.mul_sum]
  rw [e,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

private theorem weakNormalize (x : Point d) : x ∈ weak d ↔ RotationTail.normalize x ∈ weak d := by
  by_cases hx : x=0
  · simp [hx,RotationTail.normalize,weak,part,FreshBatches.pastTape,energy,Screen.sqDistance]
  have ex : energy x ≠ 0 := by rwa [energyDot,Ne,dotProduct_self_eq_zero]
  have cpos : 0 < (Real.sqrt (energy x))⁻¹ := inv_pos.mpr <| Real.sqrt_pos.mpr
    (lt_of_le_of_ne (Screen.sqDistance_nonneg 0 x) ex.symm)
  let c := (Real.sqrt (energy x))⁻¹
  have n : RotationTail.normalize x = c • x := by funext i; simp [RotationTail.normalize,c,div_eq_inv_mul]
  have p : part (c • x) = c • part x := rfl
  change _ ↔ Real.sqrt (energy (part (RotationTail.normalize x))) < Real.sqrt (energy (RotationTail.normalize x))/3
  rw [n,p,sqrtScale,sqrtScale,abs_of_pos cpos, mul_div_assoc, mul_lt_mul_iff_right₀ cpos]
  rfl

/-- The normalized image of a fixed nonzero vector by Gram–Schmidt on the
Gaussian matrix tape has exactly the normalized standard Gaussian law. -/
theorem gaussianQRDirection (hd : 0 < d) {x : Point d} (hx : x ≠ 0) :
    MeasurePreserving (fun G : HaarGS.Mat d => (HaarGS.qr d G)*ᵥRotationTail.normalize x)
      (HaarGS.input d) ((Screen.gaussianPanel d).map RotationTail.normalize) :=
  (directionLaw (HaarGS.law d) hd (HaarGS.orthogonal_ae d) (HaarGS.rightInvariant d) hx).comp
    (show MeasurePreserving (HaarGS.qr d) (HaarGS.input d) (HaarGS.law d) from ⟨HaarGS.measurableQR d,rfl⟩)

/-- The screening block contains exactly the coordinates left after the first
two blocks of floor(d/4) real coordinates have been combined into complex entries. -/
abbrev screeningDim (d : ℕ) := d - (d/4+d/4)
theorem splitSize (d : ℕ) : (d/4+d/4)+screeningDim d ≤ d := by unfold screeningDim; omega

private theorem prefixEnergy {a b : ℕ} (eq : a=b) (ha : a≤d) (hb : b≤d) (x : Point d) :
    energy (fun i : Fin a => x (i.castLE ha)) = energy (fun i : Fin b => x (i.castLE hb)) := by
  subst b
  rfl

private theorem physicalNorm (Q : PhysicalSplit.Rotation d) (x y : Point d) :
    ‖PhysicalSplit.signal Q (splitSize d) x - PhysicalSplit.signal Q (splitSize d) y‖ =
      Real.sqrt (energy (part (Q*ᵥ(x-y)))) := by
  let r := d/4
  let raw := PhysicalSplit.rawSignal Q (splitSize d) (x-y)
  have eq : PhysicalSplit.signal Q (splitSize d) x - PhysicalSplit.signal Q (splitSize d) y =
      PhysicalSplit.chart r raw := by
    ext i
    apply Complex.ext
    · change (PhysicalSplit.chart r _ i).re - (PhysicalSplit.chart r _ i).re = (PhysicalSplit.chart r _ i).re
      rw [PhysicalSplit.chartRe,PhysicalSplit.chartRe,PhysicalSplit.chartRe]
      dsimp [PhysicalSplit.rawSignal,raw]
      rw [Matrix.mulVec_sub]; rfl
    · change (PhysicalSplit.chart r _ i).im - (PhysicalSplit.chart r _ i).im = (PhysicalSplit.chart r _ i).im
      rw [PhysicalSplit.chartIm,PhysicalSplit.chartIm,PhysicalSplit.chartIm]
      dsimp [PhysicalSplit.rawSignal,raw]
      rw [Matrix.mulVec_sub]; rfl
  have prefEnergy := prefixEnergy (d:=d) (a:=r+r) (b:=signalDim d) (by exact (two_mul r).symm)
    (by dsimp [r]; omega) (by unfold signalDim; omega) (Q*ᵥ(x-y))
  rw [eq,←Real.sqrt_sq (norm_nonneg _)]
  exact congrArg Real.sqrt ((PhysicalSplit.chartNormSq r raw).trans prefEnergy)

private theorem distSqrt (x y : Point d) :
    Parameters.dist₂ x y = Real.sqrt (energy (x-y)) := by
  simp [Parameters.dist₂,energy,Screen.sqDistance]

/-- All ordered mean differences satisfy the physical one-third projection
bound outside one event on the original Gaussian tape. Singular arithmetic
inputs are included in the reported failure event. -/
theorem gaussianQRMeans {k : ℕ} (d : ℕ) (hd : 8 ≤ d) (μ : Fin k → Point d) :
    (HaarGS.input d).real {G | G.det=0 ∨ ∃ i j,
      ‖PhysicalSplit.signal (HaarGS.qr d G) (splitSize d) (μ i) -
        PhysicalSplit.signal (HaarGS.qr d G) (splitSize d) (μ j)‖ < Parameters.dist₂ (μ i) (μ j)/3} ≤
      (k:ℝ)^2*(2*Real.exp (-(d:ℝ)/432)) := by
  classical
  let v (ij : Fin k × Fin k) := μ ij.1 - μ ij.2
  let g (ij : Fin k × Fin k) : Point d := if v ij = 0 then fun _ => 1 else v ij
  have nonzero (ij) : g ij ≠ 0 := by
    by_cases eq : v ij=0
    · intro h
      have hh := congrFun h (⟨0,by omega⟩ : Fin d)
      simp [g,eq] at hh
    · simp [g,eq]
  let F (ij : Fin k × Fin k) (G : HaarGS.Mat d) := (HaarGS.qr d G)*ᵥRotationTail.normalize (g ij)
  have tail := RotationTail.simultaneous (ι:=Fin k × Fin k) (HaarGS.input d) d hd F
    (fun ij => gaussianQRDirection (by omega) (nonzero ij))
  apply le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (t:={G | ∃ ij, F ij G ∈ weak d}) _)) _
  · filter_upwards [HaarGS.determinant_ne_zero_ae d] with G full
    rintro (err | ⟨i,j,bad⟩)
    · exact False.elim (full err)
    · let w := v (i,j)
      let Q := HaarGS.qr d G
      have oq := HaarGS.orthogonal_of_det G full
      rw [physicalNorm,distSqrt] at bad
      change Real.sqrt (energy (part (Q*ᵥw))) < Real.sqrt (energy w)/3 at bad
      have nz : w ≠ 0 := by
        intro z
        simp [z,energy,part,FreshBatches.pastTape,Screen.sqDistance] at bad
      have weakW : Q*ᵥw ∈ weak d := by
        change Real.sqrt (energy (part (Q*ᵥw))) < Real.sqrt (energy (Q*ᵥw))/3
        rwa [orthogonalEnergy Q oq]
      refine ⟨(i,j),?_⟩
      change Q*ᵥRotationTail.normalize (g (i,j)) ∈ weak d
      rw [show g (i,j) = w from if_neg nz, normalizeRotate Q oq]
      exact (weakNormalize _).mp weakW
  · simpa [pow_two] using tail

local instance matrixBorel : BorelSpace (PhysicalSplit.Rotation d) :=
  inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))

/-- Observable matrix singularity and the analysis loss of a true pair's
signal energy are put in the same failure event. -/
def matrixBad {k d : ℕ} (μ : Fin k → Point d) : Set (HaarGS.Mat d) := {G |
    G.det=0 ∨ ∃ i j, ‖PhysicalSplit.signal (HaarGS.qr d G) (splitSize d) (μ i) -
      PhysicalSplit.signal (HaarGS.qr d G) (splitSize d) (μ j)‖ < Parameters.dist₂ (μ i) (μ j)/3}

theorem matrixBadMeasurable {k d : ℕ} (μ : Fin k → Point d) : MeasurableSet (matrixBad μ) := by
  let gap (i j : Fin k) := {G : HaarGS.Mat d | Real.sqrt (energy (part ((HaarGS.qr d G)*ᵥ(μ i-μ j)))) <
    Parameters.dist₂ (μ i) (μ j)/3}
  have m (i j) : MeasurableSet (gap i j) := by
    let h := mact.comp ((HaarGS.measurableQR d).prodMk (measurable_const (a:=μ i-μ j)))
    have h1 : Measurable (fun x : Point d => Real.sqrt (energy (part x))) := by
      unfold energy part FreshBatches.pastTape Screen.sqDistance
      fun_prop
    exact measurableSet_lt (h1.comp h) measurable_const
  have eq : matrixBad μ = {G | G.det = 0} ∪ ⋃ i, ⋃ j, gap i j := by
    ext G
    simp [matrixBad,gap,physicalNorm]
  rw [eq]
  exact (measurableSet_eq_fun continuous_id.matrix_det.measurable measurable_const).union
    (MeasurableSet.iUnion fun i => MeasurableSet.iUnion (m i))

/-- The bad rotation event is defined directly on exactly d² public scalar
coordinates; any simulator that is close to the Gaussian tape can be substituted. -/
def tapeBad {k d : ℕ} (μ : Fin k → Point d) : Set (Fin (d*d) → ℝ) :=
  (TapeLayout.blocks d d) ⁻¹' (matrixBad μ)

theorem tapeBadMeasurable {k d : ℕ} (μ : Fin k → Point d) : MeasurableSet (tapeBad μ) :=
  (TapeLayout.blocksLaw (gaussianReal 0 1) d d).measurable (matrixBadMeasurable μ)

theorem tapeRotation {k d : ℕ} (hd : 8 ≤ d) (μ : Fin k → Point d) :
    (Sampling.tape (gaussianReal 0 1) (d*d)).real (tapeBad μ) ≤
    (k:ℝ)^2*(2*Real.exp (-(d:ℝ)/432)) :=
  (congrArg ENNReal.toReal ((TapeLayout.blocksLaw (gaussianReal 0 1) d d).measure_preimage
    (matrixBadMeasurable μ).nullMeasurableSet)).trans_le (gaussianQRMeans d hd μ)

theorem simulatedRotation {k d : ℕ} (hd : 8 ≤ d) (μ : Fin k → Point d) (P : Measure (Fin (d*d) → ℝ))
    [IsProbabilityMeasure P] {δ : ℝ} (hδ : 0 ≤ δ)
    (tv : SimulatorTransfer.EventBound P (Sampling.tape (gaussianReal 0 1) (d*d)) (ENNReal.ofReal δ)) :
    P.real (tapeBad μ) ≤ (k:ℝ)^2*(2*Real.exp (-(d:ℝ)/432))+δ := by
  have e := (abs_le.mp (GaussianTape.absEvent _ _ hδ tv _ (tapeBadMeasurable μ))).2
  linarith only [e,tapeRotation hd μ]

theorem goodTape {k d : ℕ} (μ : Fin k → Point d) (z : Fin (d*d) → ℝ) (ok : z ∉ tapeBad μ) :
    let Q := HaarGS.fromTape d z
    Q*Qᵀ=1 ∧ ∀ i j, Parameters.dist₂ (μ i) (μ j)/3 ≤
      ‖PhysicalSplit.signal Q (splitSize d) (μ i)-PhysicalSplit.signal Q (splitSize d) (μ j)‖ := by
  intro Q
  have full : (Matrix.of (TapeLayout.blocks d d z)).det ≠ 0 := fun bad => ok (Or.inl bad)
  refine ⟨HaarGS.orthogonal_of_det _ full,fun i j => le_of_not_gt (fun bad => ok (Or.inr ⟨i,j,bad⟩))⟩

/-- Conditioning on a separately fitted projection is sound: arbitrary measurable
random projected means from the independent past have the same rotation guarantee. -/
theorem afterIndependentProjection {Ω : Type*} [MeasurableSpace Ω] {k d : ℕ}
    (π : Measure Ω) [IsProbabilityMeasure π] (μ : Ω → Fin k → Point d)
    (mμ : ∀ i, Measurable fun t => μ t i) (hd : 8 ≤ d) :
    (π.prod (Sampling.tape (gaussianReal 0 1) (d*d))).real
      {t | t.2 ∈ tapeBad (μ t.1)} ≤ (k:ℝ)^2*(2*Real.exp (-(d:ℝ)/432)) := by
  let G := Sampling.tape (gaussianReal 0 1) (d*d)
  let T : Set (Ω × (Fin (d*d) → ℝ)) := {t | t.2 ∈ tapeBad (μ t.1)}
  let raw (t : Ω × (Fin (d*d) → ℝ)) : HaarGS.Mat d := TapeLayout.blocks d d t.2
  have mraw : Measurable raw := (TapeLayout.blocksLaw (gaussianReal 0 1) d d).measurable.comp measurable_snd
  let Q := fun t => HaarGS.qr d (raw t)
  have mQ : Measurable Q := (HaarGS.measurableQR d).comp mraw
  have mev : MeasurableSet T := by
    let gap (i j : Fin k) := {t : Ω × (Fin (d*d) → ℝ) |
      Real.sqrt (energy (part (Q t*ᵥ(μ t.1 i-μ t.1 j)))) < Parameters.dist₂ (μ t.1 i) (μ t.1 j)/3}
    have good (i j : Fin k) : MeasurableSet (gap i j) := by
      have mv : Measurable (fun t : Ω × (Fin (d*d) → ℝ) => μ t.1 i-μ t.1 j) :=
        ((mμ i).sub (mμ j)).comp measurable_fst
      have root : Measurable (fun x : Point d => Real.sqrt (energy (part x))) := by
        unfold energy part FreshBatches.pastTape Screen.sqDistance; fun_prop
      apply measurableSet_lt (root.comp (mact.comp (mQ.prodMk mv)))
      have dist : Measurable (fun t : Ω => Parameters.dist₂ (μ t i) (μ t j)) := by
        simp_rw [distSqrt]; unfold energy Screen.sqDistance; fun_prop
      exact (dist.comp measurable_fst).div_const 3
    have eq : T = {t | (raw t).det=0} ∪ ⋃ i, ⋃ j, gap i j := by
      ext t
      simp [T,tapeBad,matrixBad,gap,physicalNorm,Q,raw]
      rfl
    rw [eq]
    exact (measurableSet_eq_fun (continuous_id.matrix_det.measurable.comp mraw) measurable_const).union
      (MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (good i)))
  have hpos : 0 ≤ (k:ℝ)^2*(2*Real.exp (-(d:ℝ)/432)) := by positivity
  apply (ENNReal.ofReal_le_ofReal_iff hpos).1
  rw [ofReal_measureReal,Measure.prod_apply mev]
  calc
    _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal ((k:ℝ)^2*(2*Real.exp (-(d:ℝ)/432))) ∂π := by
      apply lintegral_mono
      intro t
      change G (tapeBad (μ t)) ≤ _
      rw [←ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (tapeRotation hd (μ t))
    _ = _ := by simp

end SeparatedGMM.HaarRotation
