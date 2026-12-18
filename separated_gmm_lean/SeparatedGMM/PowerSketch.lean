import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import SeparatedGMM.Pilot
import Mathlib.Tactic.GCongr

/-! # Gap-free range finding in an eigenbasis

The top and bottom eigenspaces are the two parts of a sum type. The
annihilation hypothesis is precisely that the unit row vector is
orthogonal to every column of the implemented power sketch.
-/

noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix
namespace SeparatedGMM.PowerSketch

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def energy (v : ι → ℝ) : ℝ := ∑ i, v i ^ 2
def frobSq (A : Matrix ι κ ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

theorem energy_nonneg (v : ι → ℝ) : 0 ≤ energy v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
theorem frobSq_nonneg (A : Matrix ι κ ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem vecMulEnergy (v : ι → ℝ) (A : Matrix ι κ ℝ) :
    energy (v ᵥ* A) ≤ energy v * frobSq A := by
  unfold energy frobSq
  rw [Finset.sum_comm (f := fun i j => A i j ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun i => A i j))

/-- The top block of any vector in the left kernel of `[G₁ ; G₂]`
is recovered from the bottom block by multiplication by `-G₂ G₁⁻¹`. -/
theorem blockKernel [DecidableEq ι] (G₁ I₁ : Matrix ι ι ℝ) (G₂ : Matrix κ ι ℝ)
    (hi : G₁ * I₁ = 1) (x : ι ⊕ κ → ℝ) (hx : x ᵥ* Matrix.fromRows G₁ G₂ = 0) :
    x ∘ Sum.inl = -(((x ∘ Sum.inr) ᵥ* G₂) ᵥ* I₁) := by
  have h := congrArg (fun y : ι → ℝ => y ᵥ* I₁) hx
  simp only [Matrix.vecMul_fromRows, Matrix.add_vecMul, Matrix.vecMul_vecMul, hi,
    Matrix.vecMul_one, Matrix.zero_vecMul] at h
  rw [Matrix.vecMul_vecMul]
  exact eq_neg_of_add_eq_zero_left h

/-- Deterministic gap-free estimate. The only comparison on the
eigenvalues is the stated upper bound on the bottom block. The product
of the two Frobenius bounds is a certificate for the block operator
norm. The power need only satisfy a public Bernoulli bound. -/
theorem powerSketchRayleigh [DecidableEq ι] [DecidableEq κ]
    (ev z : ι ⊕ κ → ℝ) (G₁ I₁ : Matrix ι ι ℝ) (G₂ : Matrix κ ι ℝ) (q : ℕ)
    {T C δ : ℝ} (hev : ∀ i, 0 ≤ ev i) (hT : 0 ≤ T) (hbottom : ∀ j, ev (.inr j) ≤ T)
    (hz : energy z = 1) (hi : G₁ * I₁ = 1) (hq : 0 < q)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hF : frobSq G₂ * frobSq I₁ ≤ C ^ 2)
    (hsteps : C ≤ q * δ)
    (hker : z ᵥ* ((Matrix.diagonal ev)^q * Matrix.fromRows G₁ G₂) = 0) :
    (∑ i, z i ^ 2 * ev i) ≤ (1 + δ) * T := by
  let x (i : ι ⊕ κ) := z i * ev i ^ q
  have hx : x ᵥ* Matrix.fromRows G₁ G₂ = 0 := by
    rw [← Matrix.vecMul_vecMul, Matrix.diagonal_pow] at hker
    have he : z ᵥ* Matrix.diagonal (ev ^ q) = x := by
      ext i
      exact Matrix.vecMul_diagonal _ _ _
    rwa [he] at hker
  have hx₁ := blockKernel G₁ I₁ G₂ hi x hx
  have he₁ : energy (x ∘ Sum.inl) ≤ energy (x ∘ Sum.inr) * C ^ 2 := by
    rw [hx₁]
    have h := (vecMulEnergy ((x ∘ Sum.inr) ᵥ* G₂) I₁).trans
      (mul_le_mul_of_nonneg_right (vecMulEnergy (x ∘ Sum.inr) G₂) (frobSq_nonneg I₁))
    simp only [mul_assoc] at h
    simpa [energy, Pi.neg_apply] using
      h.trans (mul_le_mul_of_nonneg_left hF (energy_nonneg _))
  have hz₂ : energy (z ∘ Sum.inr) ≤ 1 := by
    have hsum : energy (z ∘ Sum.inl) + energy (z ∘ Sum.inr) = 1 := by
      simpa [energy, Fintype.sum_sum_type] using hz
    linarith [energy_nonneg (z ∘ Sum.inl)]
  have he₂ : energy (x ∘ Sum.inr) ≤ (T ^ q) ^ 2 := by
    calc
      _ ≤ ∑ j, (z (.inr j) ^ 2 * (T ^ q) ^ 2) := Finset.sum_le_sum fun j _ => by
        change (z (.inr j) * ev (.inr j) ^ q) ^ 2 ≤ _
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (hev _) _)
          (pow_le_pow_left₀ (hev _) (hbottom j) _) _) (sq_nonneg _)
      _ = energy (z ∘ Sum.inr) * (T ^ q) ^ 2 := (Finset.sum_mul ..).symm
      _ ≤ 1 * (T ^ q) ^ 2 := mul_le_mul_of_nonneg_right hz₂ (sq_nonneg _)
      _ = _ := one_mul _
  have he : energy x ≤ ((1+C) * T^q)^2 := by
    have hsplit : energy x = energy (x ∘ Sum.inl) + energy (x ∘ Sum.inr) := by
      simp [energy, Fintype.sum_sum_type]
    rw [hsplit]
    nlinarith only [he₁, he₂, mul_le_mul_of_nonneg_right he₂ (sq_nonneg C),
      mul_nonneg hC (sq_nonneg (T^q))]
  let R := ∑ i, z i ^ 2 * ev i
  have hJ : (R^q)^2 ≤ energy x := by
    have h := Real.pow_arith_mean_le_arith_mean_pow Finset.univ
      (fun i => z i ^ 2) ev (fun _ _ => sq_nonneg _) hz (fun i _ => hev i) (q*2)
    simpa only [R, x, energy, pow_mul, mul_pow] using h
  have hRq := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
    (mul_nonneg (by linarith : 0 ≤ 1+C) (pow_nonneg hT q)) (hJ.trans he)
  have hb : 1+C ≤ (1+δ)^q := (add_le_add_left hsteps 1).trans
    (one_add_mul_le_pow (by linarith) q)
  apply le_of_pow_le_pow_left₀ hq.ne' (mul_nonneg (by linarith) hT)
  rw [mul_pow]
  exact hRq.trans (mul_le_mul_of_nonneg_right hb (pow_nonneg hT q))

/-- The manuscript's public power count covers the two Gaussian Frobenius estimates. -/
theorem publicPowerBudget {p d : ℕ} (hpd : p ≤ d) {b R : ℝ} (hb : 0 < b)
    (hR : 0 ≤ R) (G₂ : Matrix κ (Fin p) ℝ) (I₁ : Matrix (Fin p) (Fin p) ℝ)
    (h₂ : frobSq G₂ ≤ 10000 * d * p) (h₁ : frobSq I₁ ≤ 1000000 * p ^ 3) :
    let C := 1000000 * ((d:ℝ)+1)^3
    frobSq G₂ * frobSq I₁ ≤ C ^ 2 ∧
      C ≤ (⌈C * (R+1)^2 / b⌉₊ : ℝ) * (b / (R+1)^2) := by
  dsimp only
  have hd : (0:ℝ) ≤ d := by positivity
  have hp : (p:ℝ) ≤ d+1 := by exact_mod_cast (Nat.le_succ_of_le hpd)
  constructor
  · calc
      _ ≤ (10000 * (d:ℝ) * p) * (1000000 * (p:ℝ) ^ 3) :=
        mul_le_mul h₂ h₁ (frobSq_nonneg _) (by positivity)
      _ ≤ (10000 * ((d:ℝ)+1) * (d+1)) * (1000000 * (d+1)^3) := by gcongr; linarith
      _ ≤ _ := by nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4,
        pow_nonneg hd 5, pow_nonneg hd 6]
  · have h := Nat.le_ceil (1000000 * ((d:ℝ)+1)^3 * (R+1)^2 / b)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact (div_le_iff₀ hb).mp h

abbrev gaussianRows (m p : ℕ) : Measure (Fin m → Fin p → ℝ) :=
  Measure.pi (fun _ => Pilot.sphere (0 : Fin p → ℝ) 1)

/-- The exact first moment of the squared Frobenius norm of an iid standard Gaussian block. -/
theorem gaussianFrobMoment (m p : ℕ) :
    Integrable (fun G : Fin m → Fin p → ℝ => frobSq G) (gaussianRows m p) ∧
    (∫ G, frobSq G ∂gaussianRows m p) = (m:ℝ)*p := by
  let ν := gaussianReal 0 1
  have hI : Integrable (fun x : ℝ => x^2) ν := by
    simpa [ν, Real.norm_eq_abs] using
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).integrable_norm_pow
        (by decide : 2 ≠ 0)
  have hmoment : ∫ x : ℝ, x^2 ∂ν = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa [ν] using h
  have hE (i : Fin m) (j : Fin p) :
      MeasurePreserving (fun G : Fin m → Fin p → ℝ => G i j) (gaussianRows m p) ν :=
    (measurePreserving_eval (fun _ : Fin p => ν) j).comp
      (measurePreserving_eval (fun _ : Fin m => Pilot.sphere (0 : Fin p → ℝ) 1) i)
  have hints (i : Fin m) (j : Fin p) :
      Integrable (fun G : Fin m → Fin p → ℝ => G i j ^ 2) (gaussianRows m p) :=
    (hE i j).integrable_comp_of_integrable hI
  have hvals (i : Fin m) (j : Fin p) : (∫ G, G i j ^ 2 ∂gaussianRows m p) = 1 := by
    rw [← hmoment, ← (hE i j).map_eq, integral_map (hE i j).measurable.aemeasurable (by fun_prop)]
  unfold frobSq
  exact ⟨integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hints i j,
    by rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hints i j]
       simp_rw [integral_finset_sum _ fun j _ => hints _ j, hvals]
       simp⟩

/-- Gaussian lower-block Frobenius failure probability, valid for any positive ambient and
sketch dimensions, including an empty lower block. -/
theorem gaussianFrobTail {m p d : ℕ} (hmd : m ≤ d) (hd : 0 < d) (hp : 0 < p) :
    (gaussianRows m p).real {G | 10000*(d:ℝ)*p ≤ frobSq G} ≤ 1/10000 := by
  obtain ⟨hi, hv⟩ := gaussianFrobMoment m p
  have hm := mul_meas_ge_le_integral_of_nonneg
    (μ := gaussianRows m p) (ae_of_all _ frobSq_nonneg) hi (10000*(d:ℝ)*p)
  rw [hv] at hm
  have hpos : 0 < (d:ℝ)*p := by positivity
  have hle : (m:ℝ)*p ≤ (d:ℝ)*p := by gcongr
  nlinarith [hm.trans hle, hpos]

/-- Every unit linear projection of a standard Gaussian row has exactly the scalar standard law. -/
theorem gaussianDirection {p : ℕ} (w : Fin p → ℝ) (hw : energy w = 1) :
    MeasurePreserving (fun x : Fin p → ℝ => ∑ j, w j * x j)
      (Pilot.sphere 0 1) (gaussianReal 0 1) := by
  let X (x : Fin p → ℝ) := ∑ j, w j * x j
  have hX : Measurable X := by dsimp [X]; fun_prop
  have heq : X = Pilot.linearNoise 0 w := by funext x; simp [X, Pilot.linearNoise]
  have h : mgf X (Pilot.sphere 0 1) = mgf id (gaussianReal 0 1) := by
    funext a
    simpa [heq, mgf_id_gaussianReal, show Pilot.lengthSq w = 1 from hw]
      using Pilot.directionMGF 0 w 1 a
  have hD := (integrableExpSet_eq_of_mgf h).trans integrableExpSet_id_gaussianReal
  have he := Measure.ext_of_complexMGF_eq hX.aemeasurable aemeasurable_id
    (funext fun z => eqOn_complexMGF_of_mgf h (by simp [hD] : z.re ∈ interior _))
  exact ⟨hX, by simpa using he⟩

open scoped RealInnerProductSpace ENNReal

private theorem scalarSmallBall {ε : ℝ} (hε : 0 ≤ ε) :
    gaussianReal 0 1 (Set.Icc (-ε) ε) ≤ ENNReal.ofReal (2*ε) := by
  rw [gaussianReal_apply_eq_integral 0 (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have hs : 1 ≤ Real.sqrt (2*Real.pi) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    linarith [Real.two_le_pi]
  have hb (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    exact mul_le_one₀ (inv_le_one_of_one_le₀ hs) (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
  calc
    _ ≤ ∫ _ : ℝ in Set.Icc (-ε) ε, (1:ℝ) :=
      integral_mono (integrable_gaussianPDFReal _ _).restrict
        (by exact integrableOn_const (hs := by simp)) hb
    _ = _ := by simp [Real.volume_real_Icc]; rw [max_eq_left (by linarith)]; ring

private abbrev E (p : ℕ) := EuclideanSpace ℝ (Fin p)
private abbrev row {p : ℕ} (v : Fin p → ℝ) : E p := WithLp.toLp 2 v
private def spanRows {n : ℕ} (A : Fin n → Fin (n+1) → ℝ) : Submodule ℝ (E (n+1)) :=
  Submodule.span ℝ (Set.range (fun k => row (A k)))

private theorem unitNormal {n : ℕ} (A : Fin n → Fin (n+1) → ℝ) :
    ∃ w : E (n+1), ‖w‖ = 1 ∧ w ∈ (spanRows A)ᗮ := by
  let V := spanRows A
  have hdim := V.finrank_add_finrank_orthogonal
  have hv : Module.finrank ℝ V ≤ n := by
    simpa only [Fintype.card_fin] using finrank_range_le_card (R := ℝ) (fun k => row (A k))
  have ha : Module.finrank ℝ (E (n+1)) = n+1 := by simp [E]
  obtain ⟨v, h⟩ := Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := Vᗮ) |>.mp
    (by omega)
  have hne : (v : E (n+1)) ≠ 0 := by simpa using h
  refine ⟨‖(v:E (n+1))‖⁻¹ • (v:E (n+1)), ?_, Vᗮ.smul_mem _ v.property⟩
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

/-- The open event that one row lies within the stated radius of the span of all other rows. -/
def nearSpan {n : ℕ} (ε : ℝ) : Set ((Fin (n+1) → ℝ) × (Fin n → Fin (n+1) → ℝ)) :=
  {t | ∃ c : Fin n → ℝ, ‖row t.1 - ∑ k, c k • row (t.2 k)‖ < ε}

private theorem openNearSpan (n : ℕ) (ε : ℝ) : IsOpen (nearSpan (n := n) ε) := by
  rw [show nearSpan (n := n) ε = ⋃ c : Fin n → ℝ,
    {t | ‖row t.1 - ∑ k, c k • row (t.2 k)‖ < ε} by ext; simp [nearSpan]]
  apply isOpen_iUnion
  intro c
  apply isOpen_lt _ continuous_const
  apply Continuous.norm
  apply Continuous.sub
  · exact (PiLp.continuous_toLp 2 _).comp continuous_fst
  · exact continuous_finset_sum _ fun k _ =>
      ((PiLp.continuous_toLp 2 _).comp ((continuous_apply k).comp continuous_snd)).const_smul _

private theorem nearSpanSlice {n : ℕ} (A : Fin n → Fin (n+1) → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    Pilot.sphere 0 1 ((fun x => (x,A)) ⁻¹' nearSpan ε) ≤ ENNReal.ofReal (2*ε) := by
  obtain ⟨w, hw, hwV⟩ := unitNormal A
  have henergy : energy (fun i => w i) = 1 := by
    have he := EuclideanSpace.norm_sq_eq w
    rw [hw] at he
    simpa [energy, Real.norm_eq_abs] using he.symm
  have hpres := gaussianDirection (fun i => w i) henergy
  refine (measure_mono (t := (fun x => ∑ i, w i * x i) ⁻¹' Set.Icc (-ε) ε) ?_).trans ?_
  · rintro x ⟨c, hc⟩
    let v := ∑ k, c k • row (A k)
    have hv : v ∈ spanRows A := (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨c, rfl⟩
    have horth := hwV v hv
    have hcs := abs_real_inner_le_norm (row x - v) w
    have hid : inner ℝ (row x) w = ∑ i, w i * x i := by simp [PiLp.inner_apply, RCLike.inner_apply, row]
    rw [inner_sub_left, horth, sub_zero, hw, mul_one, hid] at hcs
    exact abs_le.mp (hcs.trans hc.le)
  · rw [hpres.measure_preimage measurableSet_Icc.nullMeasurableSet]
    exact scalarSmallBall hε

/-- Unconditional Gaussian leave-one-row-out probability, integrated over all other rows. -/
theorem leaveOneOutGaussian {n : ℕ} (i : Fin (n+1)) {ε : ℝ} (hε : 0 ≤ ε) :
    gaussianRows (n+1) (n+1)
      {G | (G i, fun j => G (i.succAbove j)) ∈ nearSpan ε} ≤ ENNReal.ofReal (2*ε) := by
  let γ := Pilot.sphere (0 : Fin (n+1) → ℝ) 1
  have hpres := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => γ) i
  have hm := (openNearSpan n ε).measurableSet
  change gaussianRows _ _ ((MeasurableEquiv.piFinSuccAbove _ i) ⁻¹' nearSpan ε) ≤ _
  rw [hpres.measure_preimage hm.nullMeasurableSet, Measure.prod_apply_symm hm]
  exact (lintegral_mono (fun A => nearSpanSlice A hε)).trans_eq (by simp)

private theorem dualColumn {n : ℕ} (G : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (i : Fin (n+1)) {ε : ℝ} (hε : 0 < ε)
    (hg : (G i, fun j => G (i.succAbove j)) ∉ nearSpan ε) :
    ∃ u : E (n+1), (∀ j, inner ℝ (row (G j)) u = if j = i then 1 else 0) ∧ ‖u‖ ≤ ε⁻¹ := by
  let A := fun j => G (i.succAbove j)
  let V := spanRows A
  let r := row (G i)
  let v := r - V.starProjection r
  have hvm : v ∈ Vᗮ := V.sub_starProjection_mem_orthogonal r
  have hp := V.starProjection_apply_mem r
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hp
  have hnorm : ε ≤ ‖v‖ := by
    by_contra! hn
    apply hg
    exact ⟨c, by change ‖r - ∑ k, c k • row (A k)‖ < ε; rwa [hc]⟩
  have hpos := lt_of_lt_of_le hε hnorm
  refine ⟨(‖v‖^2)⁻¹ • v, ?_, ?_⟩
  · intro j
    rw [real_inner_smul_right]
    by_cases h : j = i
    · subst j
      rw [if_pos rfl]
      have hself : inner ℝ r v = ‖v‖^2 := by
        calc
          _ = inner ℝ (v + V.starProjection r) v := by simp [v]
          _ = _ := by rw [inner_add_left, hvm _ hp, add_zero, real_inner_self_eq_norm_sq]
      change (‖v‖^2)⁻¹ * inner ℝ r v = 1
      rw [hself, inv_mul_cancel₀ (by positivity)]
    · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h
      have hm : row (G j) ∈ V := Submodule.subset_span ⟨k, by simp only [A, hk]⟩
      rw [hvm _ hm, mul_zero, if_neg h]
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (sq_nonneg _)]
    calc
      _ = ‖v‖⁻¹ := by field_simp
      _ ≤ _ := inv_anti₀ hε hnorm

/-- A simultaneous leave-one-out separation certificate gives a genuine matrix inverse and
its Frobenius estimate, including invertibility. -/
theorem inverseFromRowDistances {n : ℕ} (G : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    {ε : ℝ} (hε : 0 < ε) (hg : ∀ i, (G i, fun j => G (i.succAbove j)) ∉ nearSpan ε) :
    G*G⁻¹ = 1 ∧ frobSq G⁻¹ ≤ (n+1:ℝ)* (ε⁻¹)^2 := by
  choose u hu hnorm using fun i => dualColumn G i hε (hg i)
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun j i => u i j
  have hGB : G*B = 1 := by
    ext j i
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [PiLp.inner_apply, RCLike.inner_apply, B, row, mul_comm]
      using hu i j
  rw [Matrix.inv_eq_right_inv hGB]
  refine ⟨hGB, ?_⟩
  unfold frobSq
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Fin (n+1), (ε⁻¹)^2 := Finset.sum_le_sum fun i _ => by
      have hsq := EuclideanSpace.norm_sq_eq (u i)
      simpa [Real.norm_eq_abs, B] using
        (le_of_eq hsq.symm).trans (pow_le_pow_left₀ (norm_nonneg _) (hnorm i) 2)
    _ = _ := by simp

private def someNear {n : ℕ} (ε : ℝ) : Set (Fin (n+1) → Fin (n+1) → ℝ) :=
  ⋃ i, {G | (G i, fun j => G (i.succAbove j)) ∈ nearSpan ε}

/-- For a square iid Gaussian block, inversion or the manuscript's squared Frobenius bound
can fail on at most 0.002 of the draws. -/
theorem gaussianInverseTail (n : ℕ) :
    gaussianRows (n+1) (n+1)
      {G | let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := G
           ¬ (A*A⁻¹ = 1 ∧ frobSq A⁻¹ ≤ 1000000*((n:ℝ)+1)^3)} ≤ ENNReal.ofReal (1/500) := by
  let ε := (1000*((n:ℝ)+1))⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hu : gaussianRows (n+1) (n+1) (someNear ε) ≤ ENNReal.ofReal (1/500) := by
    calc
      _ ≤ ∑ i : Fin (n+1), gaussianRows (n+1) (n+1)
          {G | (G i, fun j => G (i.succAbove j)) ∈ nearSpan ε} := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _ : Fin (n+1), ENNReal.ofReal (2*ε) :=
        Finset.sum_le_sum fun i _ => leaveOneOutGaussian i hε.le
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        congr 1
        simp [ε]
        field_simp
        ring
  refine (measure_mono ?_).trans hu
  intro G hG
  by_contra h
  have hg : ∀ i, (G i, fun j => G (i.succAbove j)) ∉ nearSpan ε := by
    simpa [someNear] using h
  apply hG
  obtain ⟨hI, hB⟩ := inverseFromRowDistances G hε hg
  exact ⟨hI, hB.trans_eq (by dsimp [ε]; rw [inv_inv]; ring)⟩

/-- Positive top eigenvalues and an invertible leading Gaussian block guarantee that the
implemented sketch has full column rank for every power. -/
theorem powerSketchFullRank [DecidableEq ι] [DecidableEq κ] (ev : ι ⊕ κ → ℝ)
    (G₁ I₁ : Matrix ι ι ℝ) (G₂ : Matrix κ ι ℝ) (q : ℕ)
    (htop : ∀ i, 0 < ev (.inl i)) (hI : G₁*I₁ = 1) :
    LinearIndependent ℝ (fun i => (((Matrix.diagonal ev)^q * Matrix.fromRows G₁ G₂).col i)) := by
  let A := (Matrix.diagonal ev)^q * Matrix.fromRows G₁ G₂
  rw [Fintype.linearIndependent_iff]
  intro v hv
  have hker : A *ᵥ v = 0 := by
    ext j
    change ∑ x, A j x * v x = 0
    change ∑ i, v i • A.col i = 0 at hv
    have h := congrFun hv j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    simpa only [Matrix.col_apply, mul_comm] using h
  dsimp [A] at hker
  rw [← Matrix.mulVec_mulVec, Matrix.diagonal_pow] at hker
  have hg : G₁ *ᵥ v = 0 := by
    ext i
    have h := congrFun hker (.inl i)
    rw [Matrix.mulVec_diagonal] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (htop i).ne')
  have h := congrArg (fun x => I₁ *ᵥ x) hg
  change I₁ *ᵥ (G₁ *ᵥ v) = I₁ *ᵥ 0 at h
  rw [Matrix.mulVec_mulVec, Matrix.mul_eq_one_comm.mp hI, Matrix.one_mulVec, Matrix.mulVec_zero] at h
  exact fun i => congrFun h i

/-- For every fixed nonnegative spectrum with positive leading block, run the paper's exact
power count on independent Gaussian blocks in its eigenbasis. With failure probability at most
0.0021, the sketch has full column rank and every unit vector orthogonal to its entire range
satisfies the stated gap-free Rayleigh estimate. -/
theorem gaussianPowerSketch {n m d : ℕ} (hd : n+1+m = d) (ev : Fin (n+1) ⊕ Fin m → ℝ)
    {T R b : ℝ} (hb : 0 < b) (hR : 0 ≤ R) (hT : 0 ≤ T) (hev : ∀ i, 0 ≤ ev i)
    (htop : ∀ i, 0 < ev (.inl i)) (hbottom : ∀ j, ev (.inr j) ≤ T) :
    let q := ⌈1000000*((d:ℝ)+1)^3*(R+1)^2/b⌉₊
    ((gaussianRows (n+1) (n+1)).prod (gaussianRows m (n+1)))
      {t | let A := (Matrix.diagonal ev)^q * Matrix.fromRows t.1 t.2
           ¬ (LinearIndependent ℝ (fun i => A.col i) ∧
             ∀ z, energy z = 1 → z ᵥ* A = 0 → (∑ i, z i^2 * ev i) ≤ (1+b/(R+1)^2)*T)} ≤
       ENNReal.ofReal (21/10000) := by
  let μ := gaussianRows (n+1) (n+1)
  let ν := gaussianRows m (n+1)
  let S : Set (Fin (n+1) → Fin (n+1) → ℝ) :=
    {G | let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := G
         ¬ (A * A⁻¹ = 1 ∧ frobSq A⁻¹ ≤ 1000000*((n:ℝ)+1)^3)}
  let B : Set (Fin m → Fin (n+1) → ℝ) :=
    {G | 10000*(d:ℝ)*(n+1:ℕ) ≤ frobSq G}
  have hB : ν B ≤ ENNReal.ofReal (1/10000) := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (gaussianFrobTail (m := m) (p := n+1) (d := d)
      (by omega) (by omega) (by omega))
  have hu : μ.prod ν ((Prod.fst ⁻¹' S) ∪ (Prod.snd ⁻¹' B)) ≤ ENNReal.ofReal (21/10000) := by
    apply (measure_union_le _ _).trans
    exact (add_le_add (measurePreserving_fst.measure_preimage_le S |>.trans (gaussianInverseTail n))
      (measurePreserving_snd.measure_preimage_le B |>.trans hB)).trans_eq (by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
  apply (measure_mono ?_).trans hu
  intro t ht
  by_contra hbad
  have hpair : t.1 ∉ S ∧ t.2 ∉ B := not_or.mp hbad
  obtain ⟨hI, h₁⟩ := not_not.mp hpair.1
  have h₂ : frobSq t.2 ≤ 10000*(d:ℝ)*(n+1:ℕ) :=
    le_of_lt (lt_of_not_ge (show ¬ (10000*(d:ℝ)*(n+1:ℕ) ≤ frobSq t.2) from hpair.2))
  have h₁' : frobSq (t.1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)⁻¹ ≤ 1000000*((n+1:ℕ):ℝ)^3 := by
    simpa only [Nat.cast_add, Nat.cast_one] using h₁
  obtain ⟨hC, hsteps⟩ := publicPowerBudget (d := d) (p := n+1) (by omega) hb hR t.2
    (t.1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)⁻¹ h₂ h₁'
  apply ht
  refine ⟨powerSketchFullRank ev _ _ _ _ htop hI, ?_⟩
  intro z hz hker
  exact powerSketchRayleigh ev z _ _ _ _ hev hT hbottom hz hI (Nat.ceil_pos.mpr (by positivity))
    (by positivity) (by positivity) hC hsteps hker

end SeparatedGMM.PowerSketch
