import SeparatedGMM.Jacobi
import SeparatedGMM.Holomorphic
import SeparatedGMM.SumDifference
import SeparatedGMM.RankCost
import SeparatedGMM.Clipping
import SeparatedGMM.Capture
import SeparatedGMM.Empirical

/-! Training on one fresh batch at a fixed scale and level. Coordinates of a
Hermitian matrix are stored in a finite complex Euclidean space, whose norm
is its Frobenius norm. -/
noncomputable section
open MeasureTheory
open scoped ComplexConjugate BigOperators
namespace SeparatedGMM.Training
open GaussianOperator
variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
abbrev V (ι : Type*) := EuclideanSpace ℂ ι

def outer (x y : V ι) : V (ι × ι) :=
  WithLp.toLp 2 (fun ij => x ij.1 * conj (y ij.2))

theorem normOuter (x y : V ι) : ‖outer x y‖ = ‖x‖ * ‖y‖ := by
  have h : ‖outer x y‖ ^ 2 = (‖x‖ * ‖y‖)^2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change ‖x i * conj (y j)‖ ^ 2 = _
    simp [mul_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp h

def symOuter (x y : V ι) : V (ι × ι) := (1/2:ℝ) • (outer x y + outer y x)

theorem normSymOuter (x y : V ι) : ‖symOuter x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [symOuter,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have h := norm_add_le (outer x y) (outer y x)
  rw [normOuter,normOuter] at h
  linarith [mul_comm ‖x‖ ‖y‖]

def form (A : V (ι × ι)) (w : V ι) := inner ℝ (outer w w) A

theorem formError (A B : V (ι × ι)) (w : V ι) :
    |form A w - form B w| ≤ ‖A-B‖ * ‖w‖^2 := by
  rw [form,form,← inner_sub_right]
  have h := abs_real_inner_le_norm (outer w w) (A-B)
  simpa [normOuter, pow_two, mul_comm, mul_assoc, mul_left_comm] using h

private theorem outerInner (w x y : V ι) :
    inner ℂ (outer w w) (outer x y) = (inner ℂ w x) * conj (inner ℂ w y) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', map_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change conj (w i * conj (w j)) * (x i * conj (y j)) =
    (conj (w i) * x i) * conj (conj (w j) * y j)
  simp [mul_comm,mul_left_comm]

private theorem realComplex (u v : V ι) : inner ℝ u v = (inner ℂ u v).re := by
  simp only [PiLp.inner_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact real_inner_eq_re_inner ℂ _ _

theorem formSymOuter (w x y : V ι) : form (symOuter x y) w =
    (inner ℂ (inner ℂ w x) (inner ℂ w y)).re := by
  rw [form,symOuter,real_inner_smul_right,inner_add_right,
    realComplex,realComplex,outerInner,outerInner,RCLike.inner_apply]
  change _ = (inner ℂ w y * conj (inner ℂ w x)).re
  rw [show (inner ℂ w x * conj (inner ℂ w y)).re = (inner ℂ w y * conj (inner ℂ w x)).re by
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]; ring]
  ring

theorem clipMeasurable (H : ℝ) : Measurable (Clipping.clip (E := V ι) H) := by
  unfold Clipping.clip
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id
    ((measurable_const.div measurable_norm).smul measurable_id)

private theorem clipMem (X : (Fin d → ℝ) → V ι) (hX : MemLp X 2 (γ (Fin d))) {H : ℝ} (hH : 0 ≤ H) :
    MemLp (fun x => Clipping.clip H (X x)) 2 (γ (Fin d)) := by
  apply MemLp.of_bound (((clipMeasurable H).comp_aemeasurable hX.aemeasurable).aestronglyMeasurable) H
  exact ae_of_all _ fun x => by change ‖Clipping.clip H (X x)‖ ≤ H; rw [Clipping.clipNorm H hH]; exact min_le_right .. 

def clippedFeature (X : (Fin d → ℝ) → V ι) (hX : MemLp X 2 (γ (Fin d))) {H : ℝ}
    (hH : 0 ≤ H) (j : ι) : GaussianL2 (Fin d) :=
  ((clipMem X hX hH).continuousLinearMap_comp (PiLp.proj (𝕜:=ℂ) 2 (fun _ : ι => ℂ) j)).toLp _

theorem featureEqualsClip (X : (Fin d → ℝ) → V ι) (hX : MemLp X 2 (γ (Fin d))) {H : ℝ} (hH : 0 ≤ H) :
    ClippedGram.feature (clippedFeature X hX hH) =ᵐ[γ (Fin d)] fun x => Clipping.clip H (X x) := by
  have hj (j : ι) : (clippedFeature X hX hH j : _ → ℂ) =ᵐ[γ (Fin d)] fun x => Clipping.clip H (X x) j :=
    MemLp.coeFn_toLp _
  filter_upwards [ae_all_iff.2 hj] with x hx
  ext j
  exact hx j

theorem clippedCoefficient (X : (Fin d → ℝ) → V ι) (hX : MemLp X 2 (γ (Fin d))) {H : ℝ}
    (hH : 0 ≤ H) : ClippedGram.coeff (clippedFeature X hX hH) 0 = ∫ x, Clipping.clip H (X x) ∂γ (Fin d) := by
  ext j
  rw [ClippedGram.coeffZero]
  calc _ = ∫ x, Clipping.clip H (X x) j ∂γ (Fin d) := integral_congr_ae (MemLp.coeFn_toLp _)
       _ = _ := (PiLp.proj (𝕜:=ℂ) 2 (fun _ : ι => ℂ) j).integral_comp_comm ((clipMem X hX hH).integrable one_le_two)

/-- On the two distinct numerical error events (sample covariance and Jacobi diagonalization)
the thresholded basis has the prescribed rank and captures the *unclipped* matched mean.
The mean tolerance is derived from moment bounds on the actual pre-clipping features. -/
theorem trainedLevel {M L : ℕ} (X : κ → (Fin d → ℝ) → V ι)
    (hX : ∀ i, MemLp (X i) 2 (γ (Fin d))) (mass ρ b : κ → ℝ)
    (B : OrthonormalBasis ι ℂ (V ι)) (a : ι → ℝ) (empirical : V (ι × ι))
    {θ H q low tol : ℝ} (hθ : 0 < θ) (hH : 0 < H) (hq₀ : 0 ≤ q) (hq : q ≤ 1)
    (hu : ∀ i, ρ i^2+b i^2=1) (hρ : ∀ i, 0 ≤ ρ i) (hρq : ∀ i, ρ i ≤ q)
    (hm : ∀ i, 0 ≤ mass i) (hsub : ∑ i, mass i ≤ 1)
    (hrank : 2*(Fintype.card κ*(d+L).choose L) ≤ M)
    (htrace : q^(L+1)*H^2 ≤ M*θ/100)
    (hstat : ∀ w, |(∑ i, mass i * ClippedGram.gram (clippedFeature (X i) (hX i) hH.le)
      (ρ i) (b i) w) - form empirical w| ≤ θ/4 * ‖w‖^2)
    (hjac : ∀ w, |form empirical w - Jacobi.diagForm B a w| ≤ θ/4 * ‖w‖^2)
    (hlow : 0 < low) (htol : 0 ≤ tol) (hthresh : 3*θ/2 ≤ low*tol^2) :
    Module.finrank ℂ (Jacobi.retained B a θ) ≤ M ∧
      ∀ i, low ≤ mass i → ∀ (s V₀ : ℝ), 0 < s → 0 ≤ V₀ → s*V₀/H ≤ tol →
        (∀ w : V ι, ‖w‖=1 → (∫ x, (inner ℝ w (X i x))^2 ∂γ (Fin d)) ≤ V₀) →
        (∫ x, ‖X i x‖^2 ∂γ (Fin d)) ≤ s^2*V₀ →
        ‖(∫ x, X i x ∂γ (Fin d)) -
          (Jacobi.retained B a θ).starProjection (∫ x, X i x ∂γ (Fin d))‖ ≤ 2*tol := by
  let F := fun i => clippedFeature (X i) (hX i) hH.le
  have hclip (i) : ∀ᵐ x ∂γ (Fin d), ‖ClippedGram.feature (F i) x‖ ≤ H := by
    filter_upwards [featureEqualsClip (X i) (hX i) hH.le] with x hx
    change ‖ClippedGram.feature (clippedFeature (X i) (hX i) hH.le) x‖ ≤ _
    rw [hx,Clipping.clipNorm H hH.le]
    exact min_le_right ..
  have herr (w) : |(∑ i, mass i * ClippedGram.gram (F i) (ρ i) (b i) w) -
      Jacobi.diagForm B a w| ≤ θ/2*‖w‖^2 := by
    apply (abs_sub_le _ (form empirical w) _).trans
    linarith [hstat w,hjac w]
  obtain ⟨hr,hu'⟩ := Jacobi.maskedGramThreshold F mass ρ b L B a hθ hq₀ hq hu hρ hρq
    hm hsub hclip hrank htrace herr
  refine ⟨hr,?_⟩
  intro i hmi s V₀ hs hV hsV hdir htot
  let K := Jacobi.retained B a θ
  let c := ClippedGram.coeff (F i) 0
  have hmul : low * ‖Kᗮ.starProjection c‖ ^ 2 ≤ low * tol^2 :=
    (mul_le_mul_of_nonneg_right hmi (sq_nonneg _)).trans ((hu' i).trans hthresh)
  have hc : ‖c-K.starProjection c‖ ≤ tol := by
    have hn := (sq_le_sq₀ (norm_nonneg _) htol).mp (le_of_mul_le_mul_left hmul hlow)
    rwa [K.starProjection_orthogonal_val] at hn
  apply Capture.discardedUnclippedMean K _ c hc
  rw [show c = ∫ x, Clipping.clip H (X i x) ∂γ (Fin d) from clippedCoefficient (X i) (hX i) hH.le]
  exact (Clipping.meanBias _ (hX i) H s V₀ hH hs hdir htot hV).trans hsV

abbrev Pair (d : ℕ) := (Fin d → ℝ) × (Fin d → ℝ)
abbrev pairLaw (d : ℕ) := (γ (Fin d)).prod (γ (Fin d))

def increment (X : (Fin d → ℝ) → V ι) (H ρ b : ℝ) (p : Pair d) : V (ι × ι) :=
  symOuter (Clipping.clip H (X p.1)) (Clipping.clip H (X (second ρ b p)))

theorem normIncrement (X : (Fin d → ℝ) → V ι) {H : ℝ} (hH : 0 ≤ H) (ρ b : ℝ) (p : Pair d) :
    ‖increment X H ρ b p‖ ≤ H^2 := by
  apply (normSymOuter ..).trans
  rw [Clipping.clipNorm H hH,Clipping.clipNorm H hH,pow_two]
  apply mul_le_mul _ _ (le_min (norm_nonneg _) hH) hH <;> exact min_le_right .. 

theorem measurableSecond (ρ b : ℝ) : Measurable (second (ι:=Fin d) ρ b) := by
  apply measurable_pi_lambda
  intro i
  exact (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
    (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))

private theorem pairMeas (P Q : Pair d → V ι) (hP : Measurable P) (hQ : Measurable Q) :
    Measurable (fun p => symOuter (P p) (Q p)) := by
  have houter (P Q : Pair d → V ι) (hp : Measurable P) (hq : Measurable Q) :
      Measurable (fun p => outer (P p) (Q p)) := by
    unfold outer
    apply (PiLp.continuous_toLp 2 (fun _ : ι × ι => ℂ)).measurable.comp
    apply measurable_pi_lambda
    intro ij
    exact (((PiLp.continuous_apply 2 (fun _ : ι => ℂ) ij.1).measurable.comp hp).mul
      (Complex.continuous_conj.measurable.comp ((PiLp.continuous_apply 2 (fun _ : ι => ℂ)
        ij.2).measurable.comp hq)))
  exact ((houter P Q hP hQ).add (houter Q P hQ hP)).const_smul (1/2:ℝ)

private theorem incrementMeasurable (X : (Fin d → ℝ) → V ι) (hX : Measurable X) (H ρ b : ℝ) :
    Measurable (increment X H ρ b) := by
  let c := Clipping.clip (E:=V ι) H ∘ X
  have hc : Measurable c := (clipMeasurable (ι:=ι) H).comp hX
  unfold increment
  exact pairMeas (c ∘ Prod.fst) (c ∘ second ρ b) (hc.comp measurable_fst)
    (hc.comp (measurableSecond ρ b))

theorem atomGram (X : (Fin d → ℝ) → V ι) (hX : MemLp X 2 (γ (Fin d))) {H ρ b : ℝ}
    (hH : 0 ≤ H) (hu : ρ^2+b^2=1) (w : V ι) :
    (∫ p, form (increment X H ρ b p) w ∂pairLaw d) =
      ClippedGram.gram (clippedFeature X hX hH) ρ b w := by
  let c (x) := Clipping.clip H (X x)
  let f (x) := inner ℂ w (c x)
  have hf : MemLp f 2 (γ (Fin d)) := (clipMem X hX hH).const_inner (𝕜:=ℂ) w
  let ev₁ := measurePreserving_fst (μ:=γ (Fin d)) (ν:=γ (Fin d))
  let ev₂ := secondPreserves ρ b hu (ι:=Fin d)
  have hi : Integrable (fun p : Pair d => inner ℂ (f p.1) (f (second ρ b p))) (pairLaw d) := by
    let h₁ := hf.comp_measurePreserving ev₁
    let h₂ := hf.comp_measurePreserving ev₂
    have h := L2.integrable_inner (𝕜:=ℂ) (h₁.toLp _) (h₂.toLp _)
    apply h.congr
    filter_upwards [h₁.coeFn_toLp,h₂.coeFn_toLp] with p h₁' h₂'
    exact congrArg₂ (inner ℂ) h₁' h₂'
  unfold ClippedGram.gram
  have eq : (fun p : Pair d => inner ℂ (inner ℂ w (ClippedGram.feature (clippedFeature X hX hH) p.1))
      (inner ℂ w (ClippedGram.feature (clippedFeature X hX hH) (second ρ b p)))) =ᵐ[pairLaw d]
      fun p => inner ℂ (f p.1) (f (second ρ b p)) := by
    filter_upwards [ev₁.quasiMeasurePreserving.ae (featureEqualsClip X hX hH),
      ev₂.quasiMeasurePreserving.ae (featureEqualsClip X hX hH)] with p h₁ h₂
    exact congrArg₂ (inner ℂ) (congrArg (inner ℂ w) h₁) (congrArg (inner ℂ w) h₂)
  rw [integral_congr_ae eq]
  calc (∫ p, form (increment X H ρ b p) w ∂pairLaw d) =
      ∫ p : Pair d, (inner ℂ (f p.1) (f (second ρ b p))).re ∂pairLaw d := by
        apply integral_congr_ae
        exact ae_of_all _ fun p => formSymOuter w (c p.1) (c (second ρ b p))
    _ = _ := integral_re hi

/-- A rejected pair contributes zero, an accepted atom contributes its actual
symmetrized outer product. The innovation variables are independent of this
categorical mask in the reference experiment. -/
def masked (X : κ → (Fin d → ℝ) → V ι) (H : ℝ) (ρ b : κ → ℝ)
    (t : Option κ × Pair d) : V (ι × ι) :=
  match t.1 with
  | none => 0
  | some i => increment (X i) H (ρ i) (b i) t.2

omit [Fintype κ] in
private theorem normMasked (X : κ → (Fin d → ℝ) → V ι) {H : ℝ} (hH : 0 ≤ H)
    (ρ b : κ → ℝ) (t : Option κ × Pair d) : ‖masked X H ρ b t‖ ≤ H^2 := by
  rcases t with ⟨_ | i,p⟩
  · simpa [masked] using sq_nonneg H
  · exact normIncrement _ hH .. 

section Mask
variable [MeasurableSpace (Option κ)] [MeasurableSingletonClass (Option κ)]

private theorem measurableMasked (X : κ → (Fin d → ℝ) → V ι) (hX : ∀ i, Measurable (X i))
    (H : ℝ) (ρ b : κ → ℝ) : Measurable (masked X H ρ b) := by
  classical
  have hm (i : κ) : Measurable (fun t : Option κ × Pair d =>
      if t.1=some i then increment (X i) H (ρ i) (b i) t.2 else 0) :=
    Measurable.ite (measurable_fst (measurableSet_singleton (some i)))
      ((incrementMeasurable _ (hX i) ..).comp measurable_snd) measurable_const
  have heq : masked X H ρ b = fun t : Option κ × Pair d =>
    ∑ i, if t.1=some i then increment (X i) H (ρ i) (b i) t.2 else 0 := by
    funext t; rcases t with ⟨_ | i,p⟩ <;> simp [masked]
  rw [heq]
  exact Finset.measurable_sum _ (fun j _ => hm j)

variable (μ : Measure (Option κ)) [IsProbabilityMeasure μ]

theorem massSum : (∑ i : κ, μ.real {some i}) ≤ 1 := by
  have h := integral_fintype (μ:=μ) (fun _ : Option κ => (1:ℝ)) (integrable_const _)
  simp only [integral_const, measureReal_univ_eq_one, smul_eq_mul, mul_one,
    Fintype.sum_option] at h
  linarith [show 0 ≤ μ.real {none} from measureReal_nonneg]

private theorem maskedMem (X : κ → (Fin d → ℝ) → V ι) (hX : ∀ i, Measurable (X i))
    {H : ℝ} (hH : 0 ≤ H) (ρ b : κ → ℝ) :
    MemLp (masked X H ρ b) 2 (μ.prod (pairLaw d)) :=
  MemLp.of_bound (measurableMasked X hX H ρ b).aestronglyMeasurable _ (ae_of_all _ (normMasked X hH ρ b))

theorem maskedMeanForm (X : κ → (Fin d → ℝ) → V ι) (hXm : ∀ i, Measurable (X i))
    (hX : ∀ i, MemLp (X i) 2 (γ (Fin d))) {H : ℝ} (hH : 0 ≤ H) (ρ b : κ → ℝ)
    (hu : ∀ i, ρ i^2+b i^2=1) (w : V ι) :
    form (∫ t, masked X H ρ b t ∂μ.prod (pairLaw d)) w =
      ∑ i, μ.real {some i} * ClippedGram.gram (clippedFeature (X i) (hX i) hH) (ρ i) (b i) w := by
  have hi := (maskedMem μ X hXm hH ρ b).integrable one_le_two
  have hf : Integrable (fun t => form (masked X H ρ b t) w) (μ.prod (pairLaw d)) :=
    hi.const_inner (outer w w)
  rw [form,← integral_inner hi]
  change (∫ t, form (masked X H ρ b t) w ∂μ.prod (pairLaw d)) = _
  rw [integral_prod _ hf, integral_fintype _ hf.integral_prod_left,Fintype.sum_option]
  unfold form
  simp only [masked, inner_zero_right, integral_zero, smul_eq_mul,mul_zero,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (_ * ·) (atomGram (X i) (hX i) hH (hu i) w)

theorem batchFrobenius (X : κ → (Fin d → ℝ) → V ι) (hXm : ∀ i, Measurable (X i))
    {H : ℝ} (hH : 0 ≤ H) (ρ b : κ → ℝ) {N : ℕ} (hN : 0 < N) {τ : ℝ} (hτ : 0 < τ) :
    let ν := μ.prod (pairLaw d)
    let Y := masked X H ρ b
    (Empirical.batchLaw ν N).real {t | τ ≤ ‖Empirical.batchMean Y t - ∫ x, Y x ∂ν‖} ≤ H^4 / (N * τ^2) := by
  intro ν Y
  let hY := maskedMem μ X hXm hH ρ b
  let Z (t : Fin N → Option κ × Pair d) := Empirical.batchMean Y t - ∫ x, Y x ∂ν
  have hZ : MemLp Z 2 (Empirical.batchLaw ν N) := (Empirical.batchMean_memLp hY).sub (memLp_const _)
  have hsq := hZ.integrable_norm_pow (by decide : 2 ≠ 0)
  have hm := mul_meas_ge_le_integral_of_nonneg (μ:=Empirical.batchLaw ν N)
    (ae_of_all _ fun t => sq_nonneg ‖Z t‖) hsq (τ^2)
  have eq : {t | τ^2 ≤ ‖Z t‖^2} = {t | τ ≤ ‖Z t‖} := by ext t; exact sq_le_sq₀ hτ.le (norm_nonneg _)
  rw [eq] at hm
  have bound : (∫ x, ‖Y x‖^2 ∂ν) ≤ H^4 := by
    calc _ ≤ ∫ _x, (H^2)^2 ∂ν := integral_mono hY.norm.integrable_sq (integrable_const _)
           (fun x => pow_le_pow_left₀ (norm_nonneg _) (normMasked X hH ρ b x) 2)
         _ = _ := by simp [ν]; ring
  change (Empirical.batchLaw ν N).real {t | τ ≤ ‖Z t‖} ≤ _
  rw [← div_div]
  apply (le_div_iff₀ (sq_pos_of_pos hτ)).2
  exact (mul_comm _ _).le.trans (hm.trans ((Empirical.hilbert_batchMean_mse hY hN).trans
    (div_le_div_of_nonneg_right bound (Nat.cast_nonneg _))))

/-- Finite-sample trained level for all matched atoms on the same measurable good
event. The chosen basis and approximate eigenvalues may depend arbitrarily on the
batch; only the observable diagonalization accuracy is needed after the event. -/
theorem freshTrainedLevel {N M L : ℕ} (hN : 0 < N)
    (X : κ → (Fin d → ℝ) → V ι) (hXm : ∀ i, Measurable (X i))
    (hX : ∀ i, MemLp (X i) 2 (γ (Fin d))) (ρ b : κ → ℝ)
    {θ H q low tol : ℝ} (hθ : 0 < θ) (hH : 0 < H) (hq₀ : 0 ≤ q) (hq : q ≤ 1)
    (hu : ∀ i, ρ i^2+b i^2=1) (hρ : ∀ i, 0 ≤ ρ i) (hρq : ∀ i, ρ i ≤ q)
    (hrank : 2*(Fintype.card κ*(d+L).choose L) ≤ M) (htrace : q^(L+1)*H^2 ≤ M*θ/100)
    (hlow : 0 < low) (htol : 0 ≤ tol) (hthresh : 3*θ/2 ≤ low*tol^2) :
    let ν := μ.prod (pairLaw d)
    let Y := masked X H ρ b
    ∃ G : Set (Fin N → Option κ × Pair d), MeasurableSet G ∧
      (Empirical.batchLaw ν N).real Gᶜ ≤ 16*H^4/(N*θ^2) ∧
      ∀ t ∈ G, ∀ (B : OrthonormalBasis ι ℂ (V ι)) (a : ι → ℝ),
        (∀ w, |form (Empirical.batchMean Y t) w - Jacobi.diagForm B a w| ≤ θ/4*‖w‖^2) →
        Module.finrank ℂ (Jacobi.retained B a θ) ≤ M ∧
        ∀ i, low ≤ μ.real {some i} → ∀ (s V₀ : ℝ), 0 < s → 0 ≤ V₀ → s*V₀/H ≤ tol →
          (∀ w : V ι, ‖w‖=1 → (∫ x, (inner ℝ w (X i x))^2 ∂γ (Fin d)) ≤ V₀) →
          (∫ x, ‖X i x‖^2 ∂γ (Fin d)) ≤ s^2*V₀ →
          ‖(∫ x, X i x ∂γ (Fin d)) -
            (Jacobi.retained B a θ).starProjection (∫ x, X i x ∂γ (Fin d))‖ ≤ 2*tol := by
  intro ν Y
  let A := ∫ x, Y x ∂ν
  let G : Set (Fin N → Option κ × Pair d) := {t | ‖Empirical.batchMean Y t - A‖ < θ/4}
  have hmean : Measurable (Empirical.batchMean (n:=N) Y) := by
    unfold Empirical.batchMean
    apply Measurable.const_smul
    exact Finset.measurable_sum _ fun i _ => (measurableMasked X hXm H ρ b).comp (measurable_pi_apply i)
  refine ⟨G,measurableSet_lt ((hmean.sub measurable_const).norm) measurable_const,?_,?_⟩
  · have h := batchFrobenius μ X hXm hH.le ρ b hN (show 0 < θ/4 by positivity)
    have eq : Gᶜ = {t | θ/4 ≤ ‖Empirical.batchMean Y t-A‖} := by ext t; simp [G]
    rw [eq]
    apply le_trans h
    exact (by ring_nf : H^4/((N:ℝ)*(θ/4)^2) = 16*H^4/(N*θ^2)).le
  · intro t ht B a hjac
    apply trainedLevel X hX (fun i => μ.real {some i}) ρ b B a (Empirical.batchMean Y t)
      hθ hH hq₀ hq hu hρ hρq (fun _ => measureReal_nonneg) (massSum μ) hrank htrace ?_ hjac hlow htol hthresh
    intro w
    rw [← maskedMeanForm μ X hXm hX hH.le ρ b hu w]
    apply (formError _ _ w).trans
    exact mul_le_mul_of_nonneg_right (by rw [norm_sub_rev]; exact le_of_lt ht) (sq_nonneg _)

end Mask

/-- Transfer the coordinate error from the retained threshold subspace to the
full tensor loss in Capture.tensorCapture. The coordinate embedding is an
isometry into the inherited space. -/
theorem tensorLocal {r j : ℕ} (Hprev : Submodule ℂ (Capture.TensorSpace r j))
    (e : V ι →ₗᵢ[ℂ] Capture.TensorSpace r (j+1)) (K : Submodule ℂ (V ι))
    (u : V (Fin r)) (m : V ι) {δ : ℝ}
    (hin : ∀ z, e z ∈ Capture.liftedSpace Hprev)
    (hmean : e m = (Capture.liftedSpace Hprev).starProjection (Capture.tensorPower (j+1) u))
    (hlocal : ‖m - K.starProjection m‖ ≤ δ) :
    ‖Capture.tensorExtend u (Hprev.starProjection (Capture.tensorPower j u)) -
      (K.map e.toLinearMap).starProjection (Capture.tensorPower (j+1) u)‖ ≤ δ := by
  let S := K.map e.toLinearMap
  have hle : S ≤ Capture.liftedSpace Hprev := by rintro _ ⟨z,_,rfl⟩; exact hin z
  have heq : e (K.starProjection m) = S.starProjection (Capture.tensorPower (j+1) u) := by
    rw [e.map_starProjection, hmean]
    exact congrArg (fun f : Capture.TensorSpace r (j+1) →L[ℂ] _ => f (Capture.tensorPower (j+1) u))
      (Submodule.starProjection_comp_starProjection_of_le hle)
  have hext : e m = Capture.tensorExtend u (Hprev.starProjection (Capture.tensorPower j u)) := by
    have powSucc : Capture.tensorPower (j+1) u = Capture.tensorExtend u (Capture.tensorPower j u) := by
      ext p; simp [Capture.tensorPower,Capture.tensorExtend,Fin.prod_univ_succ,Fin.tail]
    rw [hmean,powSucc,Capture.projectExtendedTensor]
  rw [← hext,← heq,← e.map_sub,e.norm_map]
  exact hlocal

open ProbabilityTheory

/-- The standardized real input is paired into complex coordinates before
holomorphic lifting. The first block gives real parts and the second imaginary
parts. This is just a fixed relabeling of the independent signal coordinates. -/
def complexCoords (r : ℕ) : (Fin (r+r) → ℝ) ≃ᵐ (Fin r → ℂ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (r+r) => ℝ) finSumFinEquiv).symm.trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin r ⊕ Fin r => ℝ)).trans
      ((MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin r)).symm.trans
        (MeasurableEquiv.piCongrRight (fun _ => Complex.measurableEquivRealProd.symm))))

theorem complexCoordsPreserves (r : ℕ) : MeasurePreserving (complexCoords r)
    (γ (Fin (r+r))) (Holomorphic.noise r) := by
  let N := gaussianReal 0 1
  have h₁ := (measurePreserving_piCongrLeft (fun _ : Fin (r+r) => N)
    (finSumFinEquiv : Fin r ⊕ Fin r ≃ Fin (r+r))).symm
  have h₂ := measurePreserving_sumPiEquivProdPi (fun _ : Fin r ⊕ Fin r => N)
  have h₃ := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin r) (fun _ => N) (fun _ => N)).symm
  have hℂ : MeasurePreserving Complex.measurableEquivRealProd.symm (N.prod N) Holomorphic.circular :=
    ⟨Complex.measurableEquivRealProd.symm.measurable,rfl⟩
  exact (measurePreserving_pi (fun _ : Fin r => N.prod N) (fun _ => Holomorphic.circular) (fun _ => hℂ)).comp
    (h₃.comp (h₂.comp h₁))

def shiftedTensor {r : ℕ} (n : ℕ) (u : V (Fin r)) (scale : ℂ) (z : Fin r → ℂ) :=
  Capture.tensorPower n (WithLp.toLp 2 fun i => u i+scale*z i)

theorem shiftedTensorMeas {r n : ℕ} (u : V (Fin r)) (scale : ℂ) :
    Measurable (shiftedTensor n u scale) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n → Fin r => ℂ)).measurable.comp
  apply measurable_pi_lambda
  intro j
  change Measurable (fun z : Fin r → ℂ => ∏ a, (u (j a)+scale*z (j a)))
  fun_prop

theorem shiftedTensorMem {r n : ℕ} (u : V (Fin r)) (scale : ℂ) :
    MemLp (shiftedTensor n u scale) 2 (Holomorphic.noise r) := by
  classical
  apply (memLp_two_iff_integrable_sq_norm (shiftedTensorMeas u scale).aestronglyMeasurable).mpr
  simp_rw [EuclideanSpace.norm_sq_eq]
  apply integrable_finset_sum
  intro j _
  simpa only [shiftedTensor, EuclideanSpace.inner_single_left,map_one,one_mul] using
    Holomorphic.tensorShiftedSqIntegrable (EuclideanSpace.single j 1 : Capture.TensorSpace r n) u scale

theorem shiftedTensorMean {r n : ℕ} (u : V (Fin r)) (scale : ℂ) :
    (∫ z, shiftedTensor n u scale z ∂Holomorphic.noise r) = Capture.tensorPower n u := by
  ext j
  let L := PiLp.proj (𝕜:=ℂ) 2 (fun _ : Fin n → Fin r => ℂ) j
  change L (∫ z, shiftedTensor n u scale z ∂Holomorphic.noise r) = _
  rw [← L.integral_comp_comm ((shiftedTensorMem u scale).integrable one_le_two)]
  exact Holomorphic.shiftedTensorCoordinate j u scale

/-- One raw feature in compressed coordinates is the adjoint of the basis
embedding applied to the actual shifted tensor. -/
def rawTensor {r n : ℕ} (e : V ι →ₗᵢ[ℂ] Capture.TensorSpace r n)
    (u : V (Fin r)) (scale : ℂ) (x : Fin (r+r) → ℝ) :=
  e.toContinuousLinearMap.adjoint (shiftedTensor n u scale (complexCoords r x))

theorem rawTensorMeas {r n : ℕ} (e : V ι →ₗᵢ[ℂ] Capture.TensorSpace r n) (u : V (Fin r)) (scale : ℂ) :
    Measurable (rawTensor e u scale) :=
  e.toContinuousLinearMap.adjoint.continuous.measurable.comp ((shiftedTensorMeas u scale).comp (complexCoords r).measurable)

theorem rawTensorMem {r n : ℕ} (e : V ι →ₗᵢ[ℂ] Capture.TensorSpace r n) (u : V (Fin r)) (scale : ℂ) :
    MemLp (rawTensor e u scale) 2 (γ (Fin (r+r))) :=
  ((shiftedTensorMem u scale).comp_measurePreserving (complexCoordsPreserves r)).continuousLinearMap_comp _

theorem rawTensorMean {r n : ℕ} (e : V ι →ₗᵢ[ℂ] Capture.TensorSpace r n) (u : V (Fin r)) (scale : ℂ) :
    (∫ x, rawTensor e u scale x ∂γ (Fin (r+r))) = e.toContinuousLinearMap.adjoint (Capture.tensorPower n u) := by
  let T := shiftedTensor n u scale
  let hp := complexCoordsPreserves r
  have hT := (shiftedTensorMem (n:=n) u scale).comp_measurePreserving hp
  rw [show (∫ x, rawTensor e u scale x ∂γ (Fin (r+r))) =
    e.toContinuousLinearMap.adjoint (∫ x, T (complexCoords r x) ∂γ (Fin (r+r))) from
    e.toContinuousLinearMap.adjoint.integral_comp_comm (hT.integrable one_le_two)]
  rw [← integral_map_equiv (complexCoords r) T,hp.map_eq]
  exact congrArg _ (shiftedTensorMean u scale)

theorem complexDirection {r n : ℕ} (e : V ι →ₗᵢ[ℂ] Capture.TensorSpace r n) (u : V (Fin r))
    (scale : ℂ) (hn : u ≠ 0) (w : V ι) :
    (∫ x, ‖inner ℂ w (rawTensor e u scale x)‖^2 ∂γ (Fin (r+r))) ≤
      ‖w‖^2*(‖u‖^2)^n*Real.exp (2*(n:ℝ)^2*‖scale‖^2/‖u‖^2) := by
  simp_rw [rawTensor,ContinuousLinearMap.adjoint_inner_right]
  let f (z : Fin r → ℂ) := ‖inner ℂ (e w) (shiftedTensor n u scale z)‖^2
  change (∫ x, f (complexCoords r x) ∂γ (Fin (r+r))) ≤ _
  rw [← integral_map_equiv (complexCoords r) f,(complexCoordsPreserves r).map_eq]
  simpa only [f,shiftedTensor,e.norm_map] using Holomorphic.tensorShiftedSecondMoment (e w) u scale hn

theorem rawTensorMoments {r n : ℕ} (e : V ι →ₗᵢ[ℂ] Capture.TensorSpace r n) (u : V (Fin r))
    (scale : ℂ) (hn : u ≠ 0) {s V₀ : ℝ} (hc : (Fintype.card ι : ℝ) ≤ s^2)
    (hV : (‖u‖^2)^n*Real.exp (2*(n:ℝ)^2*‖scale‖^2/‖u‖^2) ≤ V₀) :
    (∀ w : V ι, ‖w‖=1 → (∫ x, (inner ℝ w (rawTensor e u scale x))^2 ∂γ (Fin (r+r))) ≤ V₀) ∧
    (∫ x, ‖rawTensor e u scale x‖^2 ∂γ (Fin (r+r))) ≤ s^2*V₀ := by
  have hv : 0 ≤ V₀ := le_trans (by positivity) hV
  have hm := rawTensorMem e u scale
  have hb (w : V ι) (hw : ‖w‖=1) :
      (∫ x, ‖inner ℂ w (rawTensor e u scale x)‖^2 ∂γ (Fin (r+r))) ≤ V₀ := by
    have h := complexDirection e u scale hn w
    simpa only [hw,one_pow,one_mul] using h.trans (by simpa only [hw,one_pow,one_mul] using hV)
  constructor
  · intro w hw
    apply le_trans ?_ (hb w hw)
    apply integral_mono ((hm.const_inner (𝕜:=ℝ) w).integrable_sq)
      ((hm.const_inner (𝕜:=ℂ) w).norm.integrable_sq)
    intro x
    change (inner ℝ w (rawTensor e u scale x)) ^ 2 ≤ ‖inner ℂ w (rawTensor e u scale x)‖^2
    rw [realComplex w _,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  · classical
    simp_rw [EuclideanSpace.norm_sq_eq]
    rw [integral_finset_sum]
    · apply le_trans (Finset.sum_le_sum (g:=fun _ => V₀) ?_)
      · simp; exact mul_le_mul_of_nonneg_right hc hv
      · intro j _
        simpa only [EuclideanSpace.inner_single_left,map_one,one_mul] using
          hb (EuclideanSpace.single j 1) (by simp)
    · intro j _
      exact (hm.continuousLinearMap_comp (PiLp.proj (𝕜:=ℂ) 2 (fun _ : ι => ℂ) j)).norm.integrable_sq

theorem matchedMomentBudget {r j n : ℕ} (u : V (Fin r)) (scale : ℂ)
    (hlo : 1 ≤ ‖u‖) (hhi : ‖u‖ ≤ 2) (hj : j ≤ n) (hv : 20*n*‖scale‖^2 ≤ 1) :
    (‖u‖^2)^j*Real.exp (2*(j:ℝ)^2*‖scale‖^2/‖u‖^2) ≤ (5:ℝ)^j := by
  have hU : 1 ≤ ‖u‖^2 := by nlinarith [sq_nonneg (‖u‖-1)]
  have hJ : (j:ℝ) ≤ n := by exact_mod_cast hj
  have hs : 20*(j:ℝ)*‖scale‖^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ (by norm_num)) (sq_nonneg _)).trans hv
  have harg : 2*(j:ℝ)^2*‖scale‖^2/‖u‖^2 ≤ (j:ℝ)*(1/10) := by
    apply (div_le_iff₀ (by linarith : 0 < ‖u‖^2)).2
    have h := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg j : 0 ≤ (j:ℝ))
    have h' := mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg j : 0 ≤ (j:ℝ))
    nlinarith only [h,h']
  have ht : Real.exp (1/10) ≤ 5/4 := by
    have he := Real.add_one_le_exp (-(1/10:ℝ))
    rw [Real.exp_neg] at he
    have h' := (le_div_iff₀ (Real.exp_pos (1/10))).mp (show -(1/10:ℝ)+1 ≤ 1/Real.exp (1/10) by simpa [one_div] using he)
    linarith
  have he := Real.exp_le_exp.mpr harg
  rw [Real.exp_nat_mul] at he
  have h₀ : ‖u‖^2 ≤ 4 := by nlinarith [sq_le_sq₀ (norm_nonneg u) (by norm_num : (0:ℝ)≤2) |>.mpr hhi]
  have prod := mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) h₀ j)
    (he.trans (pow_le_pow_left₀ (Real.exp_pos _).le ht j)) (Real.exp_pos _).le
    (by positivity : 0 ≤ (4:ℝ)^j)
  simpa only [← mul_pow,show (4:ℝ)*(5/4) = 5 by norm_num] using prod

theorem embedAdjoint {r n : ℕ} (e : V ι →ₗᵢ[ℂ] Capture.TensorSpace r n)
    (v : Capture.TensorSpace r n) :
    e (e.toContinuousLinearMap.adjoint v) = (LinearMap.range e.toLinearMap).starProjection v := by
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨_,rfl⟩
  · rintro _ ⟨z,rfl⟩
    rw [inner_sub_left]
    change inner ℂ v (e z) - inner ℂ (e (e.toContinuousLinearMap.adjoint v)) (e z) = 0
    rw [e.inner_map_map,ContinuousLinearMap.adjoint_inner_left]
    exact sub_self _

/-- At a genuine tensor level every directional/total moment, the clean mean and
its position in the inherited tensor subspace are computed from the Gaussian
model. The only batch-dependent hypothesis is the Jacobi diagonal residual. -/
theorem freshTensorStage [MeasurableSpace (Option κ)] [MeasurableSingletonClass (Option κ)]
    (μ : Measure (Option κ)) [IsProbabilityMeasure μ] {N M L n r j : ℕ} (hN : 0 < N)
    (Hprev : Submodule ℂ (Capture.TensorSpace r j))
    (e : V ι →ₗᵢ[ℂ] Capture.TensorSpace r (j+1))
    (hrange : LinearMap.range e.toLinearMap = Capture.liftedSpace Hprev)
    (u : κ → V (Fin r)) (scale : κ → ℂ) (ρ b : κ → ℝ)
    {θ H q low tol s : ℝ} (hθ : 0 < θ) (hH : 0 < H) (hq₀ : 0 ≤ q) (hq : q ≤ 1)
    (hu : ∀ i, ρ i^2+b i^2=1) (hρ : ∀ i, 0 ≤ ρ i) (hρq : ∀ i, ρ i ≤ q)
    (hrank : 2*(Fintype.card κ*(r+r+L).choose L) ≤ M) (htrace : q^(L+1)*H^2 ≤ M*θ/100)
    (hlow : 0 < low) (htol : 0 ≤ tol) (hthresh : 3*θ/2 ≤ low*tol^2)
    (hj : j+1 ≤ n) (hs : 0 < s) (hcard : (Fintype.card ι : ℝ) ≤ s^2)
    (hbudget : s*5^n/H ≤ tol) :
    let ν := μ.prod (pairLaw (r+r))
    let Y := masked (fun i => rawTensor e (u i) (scale i)) H ρ b
    ∃ G : Set (Fin N → Option κ × Pair (r+r)), MeasurableSet G ∧
      (Empirical.batchLaw ν N).real Gᶜ ≤ 16*H^4/(N*θ^2) ∧
      ∀ t ∈ G, ∀ (B : OrthonormalBasis ι ℂ (V ι)) (a : ι → ℝ),
        (∀ w, |form (Empirical.batchMean Y t) w - Jacobi.diagForm B a w| ≤ θ/4*‖w‖^2) →
        Module.finrank ℂ (Jacobi.retained B a θ) ≤ M ∧
        ∀ i, low ≤ μ.real {some i} → 1 ≤ ‖u i‖ → ‖u i‖ ≤ 2 → 20*n*‖scale i‖^2 ≤ 1 →
          ‖Capture.tensorExtend (u i) (Hprev.starProjection (Capture.tensorPower j (u i))) -
            ((Jacobi.retained B a θ).map e.toLinearMap).starProjection (Capture.tensorPower (j+1) (u i))‖ ≤ 2*tol := by
  intro ν Y
  let X (i) := rawTensor e (u i) (scale i)
  obtain ⟨G,hG,hp,good⟩ := freshTrainedLevel μ hN X (fun _ => rawTensorMeas ..)
    (fun _ => rawTensorMem ..) ρ b hθ hH hq₀ hq hu hρ hρq hrank htrace hlow htol hthresh
  refine ⟨G,hG,hp,?_⟩
  intro t ht B a hdiag
  obtain ⟨hr,ha⟩ := good t ht B a hdiag
  refine ⟨hr,?_⟩
  intro i hm hlo hhi hv
  have hn : u i ≠ 0 := by intro hz; rw [hz,norm_zero] at hlo; linarith
  have hV := (matchedMomentBudget (u i) (scale i) hlo hhi hj hv).trans
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) hj)
  obtain ⟨hdir,htot⟩ := rawTensorMoments e (u i) (scale i) hn hcard hV
  apply tensorLocal Hprev e (Jacobi.retained B a θ) (u i) (∫ x, X i x ∂γ (Fin (r+r)))
  · intro z
    rw [←hrange]; exact ⟨z,rfl⟩
  · unfold X
    rw [rawTensorMean,embedAdjoint]
    exact congrArg (fun S : Submodule ℂ (Capture.TensorSpace r (j+1)) =>
      S.starProjection (Capture.tensorPower (j+1) (u i))) hrange
  · exact ha i hm s (5^n) hs (by positivity) hbudget hdir htot

/-- Per accepted label pair, the physical sum/difference inputs and the Gaussian
innovation representation give the same law of the entire Hermitian matrix. -/
theorem physicalIncrementLaw (X : (Fin d → ℝ) → V ι) (hXm : Measurable X)
    (H : ℝ) (t v : NNReal) (hs : 0 < (t:ℝ)+v) :
    let a := Real.sqrt (t:ℝ)/Real.sqrt ((t:ℝ)+v)
    let b := Real.sqrt (v:ℝ)/Real.sqrt ((t:ℝ)+v)
    let Y (p : Pair d) := symOuter (Clipping.clip H (X (SumDifference.actual t v p).1))
      (Clipping.clip H (X (SumDifference.actual t v p).2))
    ((SumDifference.coords t).prod (SumDifference.coords v)).map Y =
      (pairLaw d).map (increment X H (((t:ℝ)-v)/((t:ℝ)+v)) (2*a*b)) := by
  intro a b Y
  let ρ := ((t:ℝ)-v)/((t:ℝ)+v)
  let std (p : Pair d) := (p.1,second ρ (2*a*b) p)
  let eval (p : Pair d) := symOuter (Clipping.clip H (X p.1)) (Clipping.clip H (X p.2))
  have hc : Measurable (Clipping.clip (E:=V ι) H ∘ X) := (clipMeasurable H).comp hXm
  have he : Measurable eval :=
    pairMeas _ _ (hc.comp measurable_fst) (hc.comp measurable_snd)
  have hm : Measurable std := measurable_fst.prodMk (measurableSecond ρ (2*a*b))
  have hp : Measurable (SumDifference.actual (d:=d) t v) := by unfold SumDifference.actual; fun_prop
  have id := congrArg (Measure.map eval) (SumDifference.actualLaw (d:=d) t v hs)
  change ((SumDifference.coords t).prod (SumDifference.coords v)).map (eval ∘ SumDifference.actual t v) =
    (pairLaw d).map (eval ∘ std)
  rw [← Measure.map_map he hp,← Measure.map_map he hm]
  exact id

/-- Screening on independent tag coordinates yields exactly the accepted
matrix law with its *unconditional* raw mass, together with an atom at zero
from the rejections. Later dividing by the number of raw pairs is therefore
the ordinary batch mean of this statistic. -/
theorem independentScreenLaw {S T W : Type*} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace W]
    (ν : Measure S) (τ : Measure T) [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    (A : Set T) [DecidablePred (· ∈ A)] (hA : MeasurableSet A) (f : S → W) (hf : Measurable f) (fallback : W) :
    (ν.prod τ).map (fun z => if z.2 ∈ A then f z.1 else fallback) =
      (τ A) • ν.map f + (τ Aᶜ) • Measure.dirac fallback := by
  classical
  have hm : Measurable (fun z : S × T => if z.2 ∈ A then f z.1 else fallback) :=
    Measurable.ite (measurable_snd hA) (hf.comp measurable_fst) measurable_const
  ext B hB
  rw [Measure.map_apply hm hB, Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    Measure.map_apply hf hB,Measure.dirac_apply' _ hB]
  by_cases hb : fallback ∈ B
  · have split : (fun z : S × T => if z.2 ∈ A then f z.1 else fallback) ⁻¹' B =
        ((f ⁻¹' B) ×ˢ A) ∪ ((Set.univ : Set S) ×ˢ Aᶜ) := by
      ext z; by_cases hz : z.2 ∈ A <;> simp [hz,hb]
    have dis : Disjoint ((f ⁻¹' B) ×ˢ A) ((Set.univ : Set S) ×ˢ Aᶜ) := by
      apply Set.disjoint_left.mpr; intro z h₁ h₂; exact h₂.2 h₁.2
    rw [split,measure_union dis (MeasurableSet.univ.prod hA.compl),Measure.prod_prod,Measure.prod_prod]
    simp [hb,mul_comm]
  · have split : (fun z : S × T => if z.2 ∈ A then f z.1 else fallback) ⁻¹' B =
        (f ⁻¹' B) ×ˢ A := by ext z; by_cases hz : z.2 ∈ A <;> simp [hz,hb]
    rw [split,Measure.prod_prod]
    simp [hb,mul_comm]

/-- The dyadic degree from the implemented schedule offsets every polynomial
factor of the raw mass and dimension bounds before the rank cap is selected. -/
private theorem degreeDecay {h D L : ℕ} (hh : 4*D ≤ h*L) {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hq4 : q^4 * 2^h ≤ 1) :
    q^(L+1) * 2^D ≤ 1 := by
  have hpow : (q^4 * 2^h)^L ≤ 1 := pow_le_one₀ (by positivity) hq4
  rw [mul_pow,← pow_mul,← pow_mul] at hpow
  have hh' := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hh
  have hf := (mul_le_mul_of_nonneg_left hh' (pow_nonneg hq (4*L))).trans hpow
  have he : (q^L*2^D)^4 = q^(4*L)*2^(4*D) := by
    simp only [mul_pow,← pow_mul,Nat.mul_comm L 4,Nat.mul_comm D 4]
  have hL := (pow_le_one_iff_of_nonneg (show 0 ≤ q^L*2^D by positivity) (by decide : 4 ≠ 0)).mp
    (show (q^L*2^D)^4 ≤ 1 from he.trans_le hf)
  calc q^(L+1)*2^D = (q^L*2^D)*q := by rw [pow_succ]; ring
       _ ≤ 1*1 := mul_le_mul hL hq₁ hq zero_le_one
       _ = 1 := by ring

private theorem dyadicAllowance {n E : ℕ} (hn : 0 < n) {r low : ℝ}
    (hr : 0 ≤ r) (hlo : 0 < low) (hsched : r / low ≤ (2:ℝ)^(E*n)) :
    38400*(n:ℝ)^2*(r/low)*(1000000:ℝ)^n ≤ (2:ℝ)^((E+38)*n) := by
  have hN : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  have hN2 := pow_le_pow_left₀ (Nat.cast_nonneg n : (0:ℝ)≤n) hN 2
  have h₁ : (38400:ℝ) ≤ 2^(16*n) :=
    (by norm_num : (38400:ℝ) ≤ 2^16).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have h₂ : (n:ℝ)^2 ≤ 2^(2*n) := by simpa only [←pow_mul,Nat.mul_comm n 2] using hN2
  have h₃ : (1000000:ℝ)^n ≤ 2^(20*n) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc _ ≤ 2^(16*n) * 2^(2*n) * 2^(E*n) * (2:ℝ)^(20*n) := by
            gcongr
       _ = _ := by rw [←pow_add,←pow_add,←pow_add]; congr 1; ring

/-- An explicit sufficient integer degree constant for the manuscript's exact
clipping radius and spectral threshold. If r/low ≤ 2^(E n), C_L = 4(E+38)
works independently of the design constant A and of the rank budget M. -/
theorem paperTraceSchedule {n h E M r : ℕ} (hn : 0 < n) (hh : 0 < h)
    {low q : ℝ} (hlo : 0 < low) (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (hq4 : q^4 * 2^h ≤ 1) (hsched : (r:ℝ)/low ≤ 2^(E*n)) :
    let L := RankCost.degree (4*(E+38)) n h
    let H := (5:ℝ)^n * Real.sqrt ((M:ℝ)*r) / Capture.clippingTolerance n
    let θ := low*(1/200:ℝ)^n/(24*n)
    q^(L+1)*H^2 ≤ M*θ/100 := by
  intro L H θ
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hdeg : 4*((E+38)*n) ≤ h*L := by
    have he := (RankCost.degree_spec (C:=4*(E+38)) (n:=n) hh).1
    simpa only [L,Nat.mul_assoc,Nat.mul_comm h (RankCost.degree _ _ _)] using he
  have hd := degreeDecay hdeg hq hq₁ hq4
  have he := dyadicAllowance hn (Nat.cast_nonneg r) hlo hsched
  have small := (mul_le_mul_of_nonneg_left he (pow_nonneg hq (L+1))).trans hd
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have id : H^2 = ((M:ℝ)*θ/100) * (38400*(n:ℝ)^2*((r:ℝ)/low)*(1000000:ℝ)^n) := by
    dsimp [H,θ,Capture.clippingTolerance]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity),div_pow,mul_pow,
      Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    rw [show (1000000:ℝ) = 5^2*200^2 by norm_num,mul_pow,←pow_mul,←pow_mul]
    simp only [one_div,inv_pow]
    field_simp
    ring_nf
    rw [show (40000:ℝ) = (200:ℝ)^2 by norm_num,←pow_mul,Nat.mul_comm 2 n]
  rw [id]
  have h := mul_le_mul_of_nonneg_left small (show 0 ≤ (M:ℝ)*θ/100 by positivity)
  nlinarith only [h]

end SeparatedGMM.Training
