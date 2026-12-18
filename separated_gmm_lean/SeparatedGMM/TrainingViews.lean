import SeparatedGMM.JacobiLoop

/-! The clipped training matrix as a function of observed view pairs. The
labels occur in the probability model and do not enter the Gram computation. -/
noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace SeparatedGMM.TrainingViews
open Training Capture JacobiLoop GaussianOperator

abbrev View (r : ℕ) := Option (V (Fin r) × V (Fin r))
def encode {r : ℕ} (x : View r) := (x.isSome,x.getD (0,0))
instance viewSpace (r : ℕ) : MeasurableSpace (View r) := MeasurableSpace.comap encode inferInstance
theorem mencode (r : ℕ) : Measurable (@encode r) := comap_measurable _
theorem msome (r : ℕ) : Measurable (some : V (Fin r) × V (Fin r) → View r) := by
  apply Measurable.of_comap_le
  rw [viewSpace,MeasurableSpace.comap_comp]
  exact (show Measurable (fun x : V (Fin r) × V (Fin r) => (true,x)) from
    measurable_const.prodMk measurable_id).comap_le

variable {r m j : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
def featureGram (f : V (Fin r) → V ι) (H : ℝ) : View r → V (ι × ι)
  | none => 0
  | some (x,y) => symOuter (Clipping.clip H (f x)) (Clipping.clip H (f y))

private theorem symMeas {Ω : Type*} [MeasurableSpace Ω] {x y : Ω → V ι}
    (hx : Measurable x) (hy : Measurable y) : Measurable (fun t => symOuter (x t) (y t)) := by
  have outerM {a b : Ω → V ι} (ha : Measurable a) (hb : Measurable b) :
      Measurable (fun t => outer (a t) (b t)) := by
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    apply measurable_pi_lambda; intro ij
    exact (((PiLp.continuous_apply 2 _ ij.1).measurable.comp ha).mul
      (Complex.continuous_conj.measurable.comp ((PiLp.continuous_apply 2 _ ij.2).measurable.comp hb)))
  exact ((outerM hx hy).add (outerM hy hx)).const_smul (1/2:ℝ)

theorem jointFeatureGram {Ω : Type*} [MeasurableSpace Ω] (f : Ω → V (Fin r) → V ι)
    (hf : Measurable (Function.uncurry f)) (H : ℝ) :
    Measurable (Function.uncurry (fun ω => featureGram (f ω) H)) := by
  have row := (mencode r).comp (measurable_snd : Measurable (Prod.snd : Ω × View r → _))
  have c := Training.clipMeasurable (ι:=ι) H
  have fst := c.comp (hf.comp (measurable_fst.prodMk row.snd.fst))
  have snd := c.comp (hf.comp (measurable_fst.prodMk row.snd.snd))
  convert (Measurable.ite (row.fst (measurableSet_singleton true)) (symMeas fst snd)
    (measurable_const (a:=(0 : V (ι × ι))))) using 1
  funext t
  rcases t with ⟨ω,_ | ⟨x,y⟩⟩ <;> rfl

theorem gramMeasurable (f : V (Fin r) → V ι) (mf : Measurable f) (H : ℝ) :
    Measurable (featureGram f H) := by
  exact (jointFeatureGram (fun _ : Unit => f) (mf.comp measurable_snd) H).comp
    (measurable_const.prodMk measurable_id : Measurable (fun x : View r => ((),x)))

theorem gramNorm (f : V (Fin r) → V ι) {H : ℝ} (hH : 0 ≤ H) (v : View r) :
    ‖featureGram f H v‖ ≤ H^2 := by
  rcases v with _|⟨x,y⟩
  · simpa [featureGram] using sq_nonneg H
  · apply (normSymOuter ..).trans
    rw [Clipping.clipNorm H hH,Clipping.clipNorm H hH,pow_two]
    exact mul_le_mul (min_le_right ..) (min_le_right ..) (le_min (norm_nonneg _) hH) hH

theorem physicalHermitian {N : ℕ} (f : V (Fin r) → V (Idx m)) (H : ℝ) (t : Fin N → View r) :
    JacobiLoop.Hermitian (asMatrix (Empirical.batchMean (featureGram f H) t)) := by
  let F := fun j => featureGram f H (t j)
  have sym (l : Fin N) (a b : Idx m) : conj (F l (b,a)) = F l (a,b) := by
    dsimp [F]; cases t l with
    | none => simp [featureGram]
    | some v => exact JacobiLoop.symEntry _ _ _ _
  have ev (i : Idx m × Idx m) : (∑ j, F j) i = ∑ j, F j i :=
    map_sum (PiLp.proj (𝕜:=ℂ) 2 (fun _ : Idx m × Idx m => ℂ) i) F Finset.univ
  ext a b
  change conj (((N:ℝ)⁻¹ • ∑ j, F j) (b,a)) = ((N:ℝ)⁻¹ • ∑ j, F j) (a,b)
  simp only [PiLp.smul_apply,ev,Complex.real_smul,map_mul,Complex.conj_ofReal,map_sum,sym]

def shift (u : V (Fin r)) (scale : ℂ) (x : Point (r+r)) : V (Fin r) :=
  WithLp.toLp 2 (fun l => u l + scale*(complexCoords r x l))

theorem mshift (u : V (Fin r)) (scale : ℂ) : Measurable (shift u scale) := by
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  exact measurable_pi_lambda _ (fun i => measurable_const.add
    (measurable_const.mul ((measurable_pi_apply i).comp (complexCoords r).measurable)))

def views (u : κ → V (Fin r)) (scale : κ → ℂ) (ρ b : κ → ℝ)
    (row : Option κ × Pair (r+r)) : View r :=
  row.1.map (fun i => (shift (u i) (scale i) row.2.1,shift (u i) (scale i) (second (ρ i) (b i) row.2)))

variable [MeasurableSpace (Option κ)] [MeasurableSingletonClass (Option κ)]
theorem mviews (u : κ → V (Fin r)) (scale : κ → ℂ) (ρ b : κ → ℝ) :
    Measurable (views u scale ρ b) := by
  apply measurable_from_prod_countable_right
  rintro (_ | i)
  · exact measurable_const
  · let f := shift (u i) (scale i)
    have mf : Measurable f := mshift .. 
    exact (msome r).comp ((mf.comp measurable_fst).prodMk (mf.comp (Training.measurableSecond ..)))

def viewLaw (μ : Measure (Option κ)) (u : κ → V (Fin r)) (scale : κ → ℂ) (ρ b : κ → ℝ) :=
  (μ.prod (pairLaw (r+r))).map (views u scale ρ b)

instance (μ : Measure (Option κ)) [IsProbabilityMeasure μ] (u : κ → V (Fin r))
    (scale : κ → ℂ) (ρ b : κ → ℝ) : IsProbabilityMeasure (viewLaw μ u scale ρ b) :=
  Measure.isProbabilityMeasure_map (mviews ..).aemeasurable

def feature {n : ℕ} (e : V ι →ₗᵢ[ℂ] TensorSpace r n) (w : V (Fin r)) :=
  e.toContinuousLinearMap.adjoint (tensorPower n w)

theorem mfeature {n : ℕ} (e : V ι →ₗᵢ[ℂ] TensorSpace r n) : Measurable (feature e) := by
  apply e.toContinuousLinearMap.adjoint.continuous.measurable.comp
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply measurable_pi_lambda; intro j
  change Measurable (fun w : V (Fin r) => ∏ a, w (j a))
  exact Finset.measurable_prod _ (fun a _ => (PiLp.continuous_apply 2 _ (j a)).measurable)

omit [Fintype κ] [MeasurableSpace (Option κ)] [MeasurableSingletonClass (Option κ)] in
theorem viewGram {n : ℕ} (e : V ι →ₗᵢ[ℂ] TensorSpace r n) (u : κ → V (Fin r))
    (scale : κ → ℂ) (ρ b : κ → ℝ) (H : ℝ) (row : Option κ × Pair (r+r)) :
    featureGram (feature e) H (views u scale ρ b row) =
      masked (fun i => rawTensor e (u i) (scale i)) H ρ b row := by
  rcases row with ⟨_ | i,p⟩ <;> rfl

theorem viewMean {n : ℕ} (μ : Measure (Option κ)) [IsProbabilityMeasure μ]
    (e : V ι →ₗᵢ[ℂ] TensorSpace r n) (u : κ → V (Fin r))
    (scale : κ → ℂ) (ρ b : κ → ℝ) (H : ℝ) :
    (∫ v, featureGram (feature e) H v ∂viewLaw μ u scale ρ b) =
    ∫ t, masked (fun i => rawTensor e (u i) (scale i)) H ρ b t ∂μ.prod (pairLaw (r+r)) := by
  rw [viewLaw,integral_map (mviews ..).aemeasurable ((gramMeasurable _ (mfeature e) H).aestronglyMeasurable)]
  apply integral_congr_ae
  exact ae_of_all _ (fun row => viewGram e u scale ρ b H row)

/-- Conditional on the preceding levels the feature is fixed, while the
new block still has its iid law. The bound is uniform in this fixed feature. -/
theorem gramConcentration (ν : Measure (View r)) [IsProbabilityMeasure ν] {N : ℕ}
    (hN : 0 < N) (f : V (Fin r) → V ι) (mf : Measurable f)
    {H τ : ℝ} (hH : 0 ≤ H) (hτ : 0 < τ) :
    let Y := featureGram f H
    (Empirical.batchLaw ν N).real {t | τ ≤ ‖Empirical.batchMean Y t - ∫ x, Y x ∂ν‖}
      ≤ H^4/(N*τ^2) := by
  intro Y
  have hY : MemLp Y 2 ν := MemLp.of_bound (gramMeasurable f mf H).aestronglyMeasurable _
    (ae_of_all _ (gramNorm f hH))
  let Z (t : Fin N → View r) := Empirical.batchMean Y t - ∫ x, Y x ∂ν
  have hZ : MemLp Z 2 (Empirical.batchLaw ν N) := (Empirical.batchMean_memLp hY).sub (memLp_const _)
  have hsq := hZ.integrable_norm_pow (by decide : 2 ≠ 0)
  have hm := mul_meas_ge_le_integral_of_nonneg (μ:=Empirical.batchLaw ν N)
    (ae_of_all _ fun t => sq_nonneg ‖Z t‖) hsq (τ^2)
  have eq : {t | τ^2 ≤ ‖Z t‖^2} = {t | τ ≤ ‖Z t‖} := by ext t; exact sq_le_sq₀ hτ.le (norm_nonneg _)
  rw [eq] at hm
  have bound : (∫ x, ‖Y x‖^2 ∂ν) ≤ H^4 := by
    calc _ ≤ ∫ _x, (H^2)^2 ∂ν := integral_mono hY.norm.integrable_sq (integrable_const _)
           (fun x => pow_le_pow_left₀ (norm_nonneg _) (gramNorm f hH x) 2)
         _ = _ := by simp; ring
  change (Empirical.batchLaw ν N).real {t | τ ≤ ‖Z t‖} ≤ _
  rw [← div_div]
  apply (le_div_iff₀ (sq_pos_of_pos hτ)).2
  exact (mul_comm _ _).le.trans (hm.trans ((Empirical.hilbert_batchMean_mse hY hN).trans
    (div_le_div_of_nonneg_right bound (Nat.cast_nonneg _))))

theorem singleStep (μ : Measure (Option κ)) [IsProbabilityMeasure μ] {N M L n J : ℕ} (hN : 0 < N)
    (Hprev : Submodule ℂ (TensorSpace r j))
    (e : V (Idx m) →ₗᵢ[ℂ] TensorSpace r (j+1))
    (hrange : LinearMap.range e.toLinearMap = liftedSpace Hprev)
    (u : κ → V (Fin r)) (scale : κ → ℂ) (ρ b : κ → ℝ)
    {θ H q low tol s : ℝ} (hθ : 0 < θ) (hH : 0 < H) (hq₀ : 0 ≤ q) (hq : q ≤ 1)
    (hu : ∀ i, ρ i^2+b i^2=1) (hρ : ∀ i, 0 ≤ ρ i) (hρq : ∀ i, ρ i ≤ q)
    (hrank : 2*(Fintype.card κ*(r+r+L).choose L) ≤ M) (htrace : q^(L+1)*H^2 ≤ M*θ/100)
    (hlow : 0 < low) (htol : 0 ≤ tol) (hthresh : 3*θ/2 ≤ low*tol^2)
    (hj : j+1 ≤ n) (hs : 0 < s) (hcard : (Fintype.card (Idx m) : ℝ) ≤ s^2)
    (hbudget : s*5^n/H ≤ tol) (hrot : H^4 ≤ (2:ℝ)^J*(θ/4)^2)
    (t : Fin N → View r) :
    let Y := featureGram (feature e) H
    let emp := Empirical.batchMean Y t
    ‖emp - ∫ z, Y z ∂viewLaw μ u scale ρ b‖ ≤ θ/4 →
    let result := JacobiLoop.output (asMatrix emp) (physicalHermitian (feature e) H t) J
    let K := Jacobi.retained result.1 result.2 θ
    Module.finrank ℂ K ≤ M ∧
      ∀ i, low ≤ μ.real {some i} → 1 ≤ ‖u i‖ → ‖u i‖ ≤ 2 → 20*n*‖scale i‖^2 ≤ 1 →
        ‖tensorExtend (u i) (Hprev.starProjection (tensorPower j (u i))) -
          (K.map e.toLinearMap).starProjection (tensorPower (j+1) (u i))‖ ≤ 2*tol := by
  intro Y emp stat result K
  let X i := rawTensor e (u i) (scale i)
  have formStat (w : V (Idx m)) := maskedMeanForm μ X (fun _ => rawTensorMeas ..)
    (fun _ => rawTensorMem ..) hH.le ρ b hu w
  have empnorm : ‖emp‖ ≤ H^2 := by
    change ‖(N:ℝ)⁻¹ • ∑ i, Y (t i)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_le_iff₀ (by exact_mod_cast hN : (0:ℝ)<N)]
    apply (norm_sum_le _ _).trans
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => gramNorm (feature e) hH.le (t i))
  have energy := ((JacobiLoop.off_le_norm emp).trans (pow_le_pow_left₀ (norm_nonneg _) empnorm 2))
  have hdiag := JacobiLoop.cappedForm (asMatrix emp) (physicalHermitian (feature e) H t) J
    (by positivity : 0 ≤ θ/4) ((energy.trans_eq (by ring)).trans hrot)
  obtain ⟨hr,ha⟩ := trainedLevel X (fun _ => rawTensorMem ..) (fun i => μ.real {some i}) ρ b
    result.1 result.2 emp hθ hH hq₀ hq hu hρ hρq (fun _ => measureReal_nonneg) (massSum μ)
    hrank htrace (fun w => by
      rw [←formStat w, ←viewMean μ e u scale ρ b H,abs_sub_comm]
      exact (formError ..).trans (mul_le_mul_of_nonneg_right stat (sq_nonneg _))) hdiag hlow htol hthresh
  refine ⟨hr,?_⟩
  intro i hm hlo hhi hv
  have hn : u i ≠ 0 := by intro hz; rw [hz,norm_zero] at hlo; linarith
  have hV := (matchedMomentBudget (u i) (scale i) hlo hhi hj hv).trans
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) hj)
  obtain ⟨hdir,htot⟩ := rawTensorMoments e (u i) (scale i) hn hcard hV
  apply tensorLocal Hprev e K (u i) (∫ x, X i x ∂γ (Fin (r+r)))
  · intro z
    rw [←hrange]; exact ⟨z,rfl⟩
  · unfold X
    rw [rawTensorMean,embedAdjoint]
    exact congrArg (fun S : Submodule ℂ (Capture.TensorSpace r (j+1)) =>
      S.starProjection (Capture.tensorPower (j+1) (u i))) hrange
  · exact ha i hm s (5^n) hs (by positivity) hbudget hdir htot

end SeparatedGMM.TrainingViews
