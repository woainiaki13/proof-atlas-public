import SeparatedGMM.Mehler
import SeparatedGMM.Band
import Mathlib.Data.Sym.Card

/-! # The two-view Gram form and the clipped Hermite trace -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace SeparatedGMM.ClippedGram
open GaussianOperator Mehler
variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- A finite output feature, assembled from its square-integrable coordinates. -/
def feature (F : ι → GaussianL2 (Fin d)) (x : Fin d → ℝ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun i => F i x)

/-- The Hermite coefficient vector of the finite output feature. -/
def coeff (F : ι → GaussianL2 (Fin d)) (α : Fin d → ℕ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun i => inner ℂ (hermiteVector α) (F i))

private def direction (F : ι → GaussianL2 (Fin d)) (w : EuclideanSpace ℂ ι) :
    GaussianL2 (Fin d) := ∑ i, conj (w i) • F i

private theorem direction_ae (F : ι → GaussianL2 (Fin d)) (w : EuclideanSpace ℂ ι) :
    ⇑(direction F w) =ᵐ[γ (Fin d)] fun x => inner ℂ w (feature F x) := by
  classical
  have hs (s : Finset ι) : ⇑(∑ i ∈ s, conj (w i) • F i) =ᵐ[γ (Fin d)]
      fun x => ∑ i ∈ s, conj (w i) * F i x := by
    induction s using Finset.induction_on with
    | empty => simpa using (Lp.coeFn_zero ℂ 2 (γ (Fin d)))
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (conj (w i) • F i) (∑ j ∈ s, conj (w j) • F j),
        Lp.coeFn_smul (conj (w i)) (F i), ih] with x hx h1 h2
      simpa only [Pi.add_apply, h1, h2, Pi.smul_apply, smul_eq_mul] using hx
  simpa only [direction, PiLp.inner_apply, RCLike.inner_apply'] using hs Finset.univ

/-- The actual cross-moment form of the two views. -/
def gram (F : ι → GaussianL2 (Fin d)) (ρ b : ℝ) (w : EuclideanSpace ℂ ι) : ℝ :=
  (∫ p, inner ℂ (inner ℂ w (feature F p.1)) (inner ℂ w (feature F (second ρ b p)))
    ∂(γ (Fin d)).prod (γ (Fin d))).re

theorem gramExpansion (F : ι → GaussianL2 (Fin d)) (ρ b : ℝ) (h : ρ ^ 2 + b ^ 2 = 1)
    (w : EuclideanSpace ℂ ι) :
    HasSum (fun α => ρ ^ (∑ i, α i) * ‖inner ℂ w (coeff F α)‖ ^ 2) (gram F ρ b w) := by
  have hdir (α) : inner ℂ (hermiteVector α) (direction F w) = inner ℂ w (coeff F α) := by
    simp only [direction, inner_sum, inner_smul_right, PiLp.inner_apply, RCLike.inner_apply']
    rfl
  have hi := mehlerEnergy ρ b h (direction F w)
  simp only [hdir] at hi
  convert hi using 1
  unfold gram
  congr 1
  apply integral_congr_ae
  filter_upwards [(measurePreserving_fst (μ := γ (Fin d)) (ν := γ (Fin d))).quasiMeasurePreserving.ae
    (direction_ae F w), (secondPreserves ρ b h).quasiMeasurePreserving.ae (direction_ae F w)]
    with p h1 h2
  exact (congrArg₂ (inner ℂ) h1 h2).symm

private theorem coordinateParseval (f : GaussianL2 (Fin d)) :
    HasSum (fun α => ‖inner ℂ (hermiteVector α) f‖ ^ 2) (‖f‖ ^ 2) := by
  let B := HilbertBasis.mkOfOrthogonalEqBot hermiteVector_orthonormal (hermitesComplete (d := d))
  have hB (α) : B α = hermiteVector α := congrFun
    (HilbertBasis.coe_mkOfOrthogonalEqBot hermiteVector_orthonormal hermitesComplete) α
  have h := (B.hasSum_inner_mul_inner f f).mapL Complex.reCLM
  convert h using 1
  · ext α
    rw [hB, ← inner_conj_symm f (hermiteVector α), mul_comm (conj _), Complex.mul_conj]
    exact (Complex.normSq_eq_norm_sq _).symm
  · exact (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm

/-- Vector Parseval, with no restriction on the output dimension beyond finiteness. -/
theorem coeffParseval (F : ι → GaussianL2 (Fin d)) :
    HasSum (fun α => ‖coeff F α‖ ^ 2) (∑ i, ‖F i‖ ^ 2) := by
  simpa only [EuclideanSpace.norm_sq_eq, coeff] using
    (hasSum_sum (s := Finset.univ) (fun i _ => coordinateParseval (F i)))

private theorem normSqIntegral (f : GaussianL2 (Fin d)) :
    (∫ x, ‖f x‖ ^ 2 ∂γ (Fin d)) = ‖f‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) f, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  simp only [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rfl

theorem clippedParseval (F : ι → GaussianL2 (Fin d)) {H : ℝ}
    (hclip : ∀ᵐ x ∂γ (Fin d), ‖feature F x‖ ≤ H) :
    ∑' α, ‖coeff F α‖ ^ 2 ≤ H ^ 2 := by
  have hi (i) : Integrable (fun x => ‖F i x‖ ^ 2) (γ (Fin d)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  rw [(coeffParseval F).tsum_eq]
  simp_rw [← normSqIntegral, ← integral_finset_sum _ (fun i _ => hi i)]
  calc
    _ ≤ ∫ _x, H ^ 2 ∂γ (Fin d) := integral_mono_ae
      (integrable_finset_sum _ (fun i _ => hi i)) (integrable_const _) (by
        filter_upwards [hclip] with x hx
        exact (EuclideanSpace.norm_sq_eq (feature F x)).symm.le.trans
          (pow_le_pow_left₀ (norm_nonneg _) hx _))
    _ = H ^ 2 := by simp

/-- A pointwise clipping bound controls the trace of the entire
high-degree Gram tail, as a genuinely infinite coefficient series. -/
theorem clippedTrace (F : ι → GaussianL2 (Fin d)) (L : ℕ) {ρ q H : ℝ}
    (hρ : 0 ≤ ρ) (hρq : ρ ≤ q) (hq : q ≤ 1)
    (hclip : ∀ᵐ x ∂γ (Fin d), ‖feature F x‖ ≤ H) :
    Band.highTrace (fun α : Fin d → ℕ => ∑ i, α i) (fun α => ‖coeff F α‖ ^ 2) ρ L ≤
      q ^ (L + 1) * H ^ 2 := by
  exact Band.highTrace_le _ _ _ hρ hρq hq (fun _ => sq_nonneg _) (coeffParseval F).summable
    (clippedParseval F hclip)

/-- The actual Gram dominates the outer product of the constant coefficient. -/
theorem gramDominatesConstant (F : ι → GaussianL2 (Fin d)) (ρ b : ℝ)
    (h : ρ ^ 2 + b ^ 2 = 1) (hρ : 0 ≤ ρ) (w : EuclideanSpace ℂ ι) :
    ‖inner ℂ w (coeff F 0)‖ ^ 2 ≤ gram F ρ b w := by
  classical
  have hs := gramExpansion F ρ b h w
  have h0 := hs.summable.sum_le_tsum ({0} : Finset (Fin d → ℕ)) (fun a _ =>
    mul_nonneg (pow_nonneg hρ _) (sq_nonneg _))
  simpa [hs.tsum_eq] using h0

omit [Fintype ι] in
theorem coeffZero (F : ι → GaussianL2 (Fin d)) (i : ι) :
    coeff F 0 i = ∫ x, F i x ∂γ (Fin d) := by
  change inner ℂ (hermiteVector 0) (F i) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coe_hermiteVector (0 : Fin d → ℕ)] with x hx
  simp [hx, hermitePoint, Hermite.realHermite]

/-- The masked mixture Gram dominates the actual conditional mean outer
product of any one atom, with precisely its accepted mass. -/
theorem maskedGramDominatesMean {κ : Type*} [Fintype κ] (F : κ → ι → GaussianL2 (Fin d))
    (mass ρ b : κ → ℝ) (hm : ∀ i, 0 ≤ mass i) (hu : ∀ i, ρ i ^ 2 + b i ^ 2 = 1)
    (hρ : ∀ i, 0 ≤ ρ i) (i : κ) (w : EuclideanSpace ℂ ι) :
    mass i * ‖inner ℂ w (WithLp.toLp 2 (fun j => ∫ x, F i j x ∂γ (Fin d)))‖ ^ 2 ≤
      ∑ j, mass j * gram (F j) (ρ j) (b j) w := by
  have hmean : WithLp.toLp 2 (fun j => ∫ x, F i j x ∂γ (Fin d)) = coeff (F i) 0 := by
    ext j
    exact (coeffZero (F i) j).symm
  rw [hmean]
  have hdom (j) := gramDominatesConstant (F j) (ρ j) (b j) (hu j) (hρ j) w
  exact (mul_le_mul_of_nonneg_left (hdom i) (hm i)).trans
    (Finset.single_le_sum (fun j _ => mul_nonneg (hm j) ((sq_nonneg _).trans (hdom j)))
      (Finset.mem_univ i))

/-- Pad a low-degree multi-index with a dummy coordinate to obtain a
multiset of exactly `L` symbols. This covers all low-degree coefficients. -/
private theorem degreeCover (L : ℕ) (α : Fin d → ℕ) (hα : (∑ i, α i) ≤ L) :
    ∃ t : Sym (Option (Fin d)) L, (fun i => (t : Multiset _).count (some i)) = α := by
  classical
  let s : Multiset (Option (Fin d)) :=
    (∑ i, Multiset.replicate (α i) (some i)) + Multiset.replicate (L - ∑ i, α i) none
  have hcard : s.card = L := by
    simp [s, Multiset.card_sum, Nat.add_sub_of_le hα]
  refine ⟨⟨s, hcard⟩, ?_⟩
  funext i
  change s.count (some i) = _
  simp [s, Multiset.count_sum', Multiset.count_replicate, eq_comm]

/-- For any high-Rayleigh subspace of the actual masked Gram, its dimension
times the spectral threshold is bounded by the low-degree rank contribution
plus the tail trace. The number of atoms is explicit and the low-degree
factor is the sharp stars-and-bars count. -/
theorem clippedMixtureRank {κ : Type*} [Fintype κ]
    (F : κ → ι → GaussianL2 (Fin d)) (mass ρ b : κ → ℝ)
    (L : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ ι)) {θ H q : ℝ}
    (hθ : 0 ≤ θ) (hq₀ : 0 ≤ q) (hq : q ≤ 1)
    (hu : ∀ i, ρ i ^ 2 + b i ^ 2 = 1) (hρ : ∀ i, 0 ≤ ρ i) (hρq : ∀ i, ρ i ≤ q)
    (hm : ∀ i, 0 ≤ mass i) (hsub : ∑ i, mass i ≤ 1)
    (hclip : ∀ i, ∀ᵐ x ∂γ (Fin d), ‖feature (F i) x‖ ≤ H)
    (hS : ∀ w ∈ S, θ * ‖w‖ ^ 2 ≤ ∑ i, mass i * gram (F i) (ρ i) (b i) w) :
    (Module.finrank ℂ S : ℝ) * θ ≤
      ((Fintype.card κ * (d + L).choose L : ℕ) : ℝ) * θ + q ^ (L + 1) * H ^ 2 := by
  classical
  let gen (k : κ × Sym (Option (Fin d)) L) :=
    coeff (F k.1) (fun i => (k.2 : Multiset _).count (some i))
  let V := Submodule.span ℂ (Set.range gen)
  have hdim : Module.finrank ℂ V ≤ Fintype.card κ * (d + L).choose L := by
    have h := finrank_range_le_card (R := ℂ) gen
    simpa [V, Set.finrank, Fintype.card_prod, Sym.card_sym_eq_choose,
      show d + 1 + L - 1 = d + L by omega] using h
  have hV (i : κ) (α : Fin d → ℕ) (ha : (∑ j, α j) ≤ L) : coeff (F i) α ∈ V := by
    obtain ⟨t, ht⟩ := degreeCover L α ha
    exact Submodule.subset_span ⟨(i, t), by simp [gen, ht]⟩
  have hK (w : EuclideanSpace ℂ ι) :
      (∑' p : κ × (Fin d → ℕ), (mass p.1 * ρ p.1 ^ (∑ j, p.2 j)) *
        ‖inner ℂ w (coeff (F p.1) p.2)‖ ^ 2) = ∑ i, mass i * gram (F i) (ρ i) (b i) w := by
    let f (p : κ × (Fin d → ℕ)) := (mass p.1 * ρ p.1 ^ (∑ j, p.2 j)) *
      ‖inner ℂ w (coeff (F p.1) p.2)‖ ^ 2
    have hr (i) : HasSum (fun a => f (i, a)) (mass i * gram (F i) (ρ i) (b i) w) := by
      simpa only [f, mul_assoc] using (gramExpansion (F i) (ρ i) (b i) (hu i) w).mul_left (mass i)
    have hs : Summable f := (summable_prod_of_nonneg (fun p =>
      mul_nonneg (mul_nonneg (hm _) (pow_nonneg (hρ _) _)) (sq_nonneg _))).2
      ⟨fun i => (hr i).summable, Summable.of_finite⟩
    change (∑' p, f p) = _
    rw [hs.tsum_prod, tsum_fintype]
    exact Finset.sum_congr rfl fun i _ => (hr i).tsum_eq
  have h := Band.mixtureRank_le S V (fun α : Fin d → ℕ => ∑ j, α j) (fun i => coeff (F i))
    ρ mass L hθ hq₀ hq (sq_nonneg H) hρ hρq hm hsub
    (fun i => (coeffParseval (F i)).summable) (fun i => clippedParseval _ (hclip i))
    hV (fun w hw => (hS w hw).trans_eq (hK w).symm)
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hdim) hθ) _)

end SeparatedGMM.ClippedGram
