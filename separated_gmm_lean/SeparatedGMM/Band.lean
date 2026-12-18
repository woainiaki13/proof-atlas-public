import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correlated views and the Hermite coefficient bounds

Here `t` is the variance of the signal difference and `v` the injected
variance. The infinite sums below start from the Hermite coefficient
representation of a conditional cross moment. The index type may, for
example, be the full set of multivariate Hermite multi-indices. The Gaussian
expansion itself is a separate analytic input.
-/

namespace SeparatedGMM.Band

open scoped BigOperators

/-- The standardised correlation of the two views with noises added and
subtracted. The upper variance condition is written without division. -/
theorem viewCorrelation {t v q : ℝ} (hv : 0 < v) (hlo : v ≤ t)
    (hband : (1 - q) * t ≤ (1 + q) * v) :
    0 ≤ (t - v) / (t + v) ∧ (t - v) / (t + v) ≤ q := by
  have hden : 0 < t + v := by linarith
  exact ⟨div_nonneg (sub_nonneg.mpr hlo) hden.le,
    (div_le_iff₀ hden).2 (by linarith)⟩

/-- If the two variances lie in the common interval
`[a (1-d)^2, a (1+d)^2]`, the actual view correlation lies in
`[0, 2d]`. The squared endpoints yield this bound without a Taylor expansion. -/
theorem viewCorrelationOfBand {a t d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (hd' : d < 1)
    (hlo : a * (1 - d) ^ 2 ≤ t) (hhi : t ≤ a * (1 + d) ^ 2) :
    0 ≤ (t - a * (1 - d) ^ 2) / (t + a * (1 - d) ^ 2) ∧
    (t - a * (1 - d) ^ 2) / (t + a * (1 - d) ^ 2) ≤ 2 * d := by
  have hv : 0 < a * (1 - d) ^ 2 := mul_pos ha (sq_pos_of_pos (by linarith))
  apply viewCorrelation hv hlo
  by_cases h : 0 ≤ 1 - 2 * d
  · calc
      (1 - 2 * d) * t ≤ (1 - 2 * d) * (a * (1 + d) ^ 2) :=
        mul_le_mul_of_nonneg_left hhi h
      _ ≤ (1 + 2 * d) * (a * (1 - d) ^ 2) := by
        nlinarith [mul_nonneg ha.le (pow_nonneg hd 3)]
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (hv.le.trans hlo)).trans
      (mul_nonneg (by linarith) hv.le)

section Series

variable {ι : Type*}

/-- The trace contribution above a degree cutoff. Setting the low-degree
terms to zero keeps all sums on the same index type. -/
noncomputable def highTrace (degree : ι → ℕ) (energy : ι → ℝ) (ρ : ℝ) (L : ℕ) : ℝ :=
  ∑' a, if L < degree a then ρ ^ degree a * energy a else 0

theorem highTrace_summable (degree : ι → ℕ) (energy : ι → ℝ) (L : ℕ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hE : ∀ a, 0 ≤ energy a) (hsum : Summable energy) :
    Summable (fun a => if L < degree a then ρ ^ degree a * energy a else 0) := by
  apply Summable.of_nonneg_of_le _ _ hsum
  · intro a
    split <;> first | exact mul_nonneg (pow_nonneg hρ _) (hE a) | rfl
  · intro a
    split
    · exact mul_le_of_le_one_left (hE a) (pow_le_one₀ hρ hρ')
    · exact hE a

theorem highTrace_le (degree : ι → ℕ) (energy : ι → ℝ) (L : ℕ)
    {ρ q H₂ : ℝ} (hρ : 0 ≤ ρ) (hρq : ρ ≤ q) (hq : q ≤ 1)
    (hE : ∀ a, 0 ≤ energy a) (hsum : Summable energy)
    (hparseval : ∑' a, energy a ≤ H₂) :
    highTrace degree energy ρ L ≤ q ^ (L + 1) * H₂ := by
  let f := fun a => if L < degree a then ρ ^ degree a * energy a else 0
  have hq₀ := hρ.trans hρq
  have hf₀ (a) : 0 ≤ f a := by
    dsimp [f]
    split
    · exact mul_nonneg (pow_nonneg hρ _) (hE a)
    · rfl
  have hmajor (a) : f a ≤ q ^ (L + 1) * energy a := by
    dsimp [f]
    split
    · rename_i ha
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ hρ hρq _).trans (pow_le_pow_of_le_one hq₀ hq ha)) (hE a)
    · exact mul_nonneg (pow_nonneg hq₀ _) (hE a)
  have hs := hsum.mul_left (q ^ (L + 1))
  have hf : Summable f := Summable.of_nonneg_of_le hf₀ hmajor hs
  calc
    highTrace degree energy ρ L ≤ ∑' a, q ^ (L + 1) * energy a :=
      hf.tsum_le_tsum hmajor hs
    _ = q ^ (L + 1) * ∑' a, energy a := hsum.tsum_mul_left _
    _ ≤ q ^ (L + 1) * H₂ := mul_le_mul_of_nonneg_left hparseval (pow_nonneg hq₀ _)

/-- The same trace bound after summing over surviving ordered label pairs.
The weights are their unconditional accepted masses and can sum to less than one. -/
theorem mixtureHighTrace_le {κ : Type*} [Fintype κ] (degree : ι → ℕ)
    (energy : κ → ι → ℝ) (ρ mass : κ → ℝ) (L : ℕ) {q H₂ : ℝ}
    (hq₀ : 0 ≤ q) (hq : q ≤ 1) (hH : 0 ≤ H₂)
    (hρ : ∀ i, 0 ≤ ρ i) (hρq : ∀ i, ρ i ≤ q)
    (hm : ∀ i, 0 ≤ mass i) (hsub : ∑ i, mass i ≤ 1)
    (hE : ∀ i a, 0 ≤ energy i a) (hsum : ∀ i, Summable (energy i))
    (hparseval : ∀ i, ∑' a, energy i a ≤ H₂) :
    (∑ i, mass i * highTrace degree (energy i) (ρ i) L) ≤ q ^ (L + 1) * H₂ := by
  calc
    _ ≤ ∑ i, mass i * (q ^ (L + 1) * H₂) := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left
        (highTrace_le degree _ L (hρ i) (hρq i) hq (hE i) (hsum i) (hparseval i)) (hm i)
    _ = (∑ i, mass i) * (q ^ (L + 1) * H₂) := (Finset.sum_mul ..).symm
    _ ≤ 1 * (q ^ (L + 1) * H₂) :=
      mul_le_mul_of_nonneg_right hsub (mul_nonneg (pow_nonneg hq₀ _) hH)
    _ = _ := one_mul _

end Series

section Gram

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The real quadratic form of the Mehler coefficient expansion at `w`. -/
noncomputable def coeffForm (degree : ι → ℕ) (c : ι → E) (ρ : ℝ) (w : E) : ℝ :=
  ∑' a, ρ ^ degree a * ‖inner ℂ w (c a)‖ ^ 2

/-- Every constant coefficient rank-one form is dominated by the full form.
Square-summability of the vector coefficients suffices for convergence in
every direction, including when the correlation equals zero or one. -/
theorem constant_le_coeffForm (degree : ι → ℕ) (c : ι → E) (a₀ : ι)
    (ha₀ : degree a₀ = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hE : Summable fun a => ‖c a‖ ^ 2) (w : E) :
    ‖inner ℂ w (c a₀)‖ ^ 2 ≤ coeffForm degree c ρ w := by
  classical
  let f := fun a => ρ ^ degree a * ‖inner ℂ w (c a)‖ ^ 2
  have hnon (a) : 0 ≤ f a := mul_nonneg (pow_nonneg hρ _) (sq_nonneg _)
  have hmajor (a) : f a ≤ ‖w‖ ^ 2 * ‖c a‖ ^ 2 := calc
    f a ≤ 1 * ‖inner ℂ w (c a)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ hρ hρ') (sq_nonneg _)
    _ ≤ (‖w‖ * ‖c a‖) ^ 2 := by
      rw [one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm w (c a)) _
    _ = _ := mul_pow ..
  have hf : Summable f :=
    Summable.of_nonneg_of_le hnon hmajor (hE.mul_left (‖w‖ ^ 2))
  have h := hf.sum_le_tsum ({a₀} : Finset ι) (fun a _ => hnon a)
  simpa [f, ha₀, coeffForm] using h

/-- The quadratic form bound on a discarded subspace bounds the discarded
part of the mean vector. Both bounds are homogeneous in the test vector. -/
theorem discardedMean_sq (S : Submodule ℂ E) [S.HasOrthogonalProjection]
    (mean : E) (K : E → ℝ) {mass cutoff : ℝ} (hcut : 0 ≤ cutoff)
    (hdom : ∀ w, mass * ‖inner ℂ w mean‖ ^ 2 ≤ K w)
    (hdiscard : ∀ w ∈ S, K w ≤ cutoff * ‖w‖ ^ 2) :
    mass * ‖S.starProjection mean‖ ^ 2 ≤ cutoff := by
  let p := S.starProjection mean
  by_cases hp : p = 0
  · change mass * ‖p‖ ^ 2 ≤ cutoff
    simpa [hp] using hcut
  have hp_mem : p ∈ S := S.starProjection_apply_mem mean
  have hinner : inner ℂ p mean = inner ℂ p p := by
    conv_lhs => rw [← S.starProjection_eq_self_iff.mpr hp_mem]
    exact S.inner_starProjection_left_eq_right p mean
  have hnorm : ‖inner ℂ p mean‖ = ‖p‖ ^ 2 := by
    rw [hinner, inner_self_eq_norm_sq_to_K]
    simp
  have h := (hdom p).trans (hdiscard p hp_mem)
  rw [hnorm, pow_two (‖p‖ ^ 2), ← mul_assoc] at h
  exact le_of_mul_le_mul_right h (sq_pos_of_pos (norm_pos_iff.mpr hp))

/-- The total energy seen by any finite orthonormal family is at most the
coefficient trace. The vector `c a` may absorb the square root of a
nonnegative Mehler multiplier and the square root of an atom mass. -/
theorem orthonormalTrace_le {κ : Type*} [Fintype κ] (c : ι → E)
    (hc : Summable fun a => ‖c a‖ ^ 2) (v : κ → E) (hv : Orthonormal ℂ v) :
    (∑ j, ∑' a, ‖inner ℂ (v j) (c a)‖ ^ 2) ≤ ∑' a, ‖c a‖ ^ 2 := by
  have hb (a) : (∑ j, ‖inner ℂ (v j) (c a)‖ ^ 2) ≤ ‖c a‖ ^ 2 :=
    hv.sum_inner_products_le _
  have hj (j : κ) : Summable fun a => ‖inner ℂ (v j) (c a)‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun a => ?_) hc
    exact (Finset.single_le_sum (fun i _ => sq_nonneg ‖inner ℂ (v i) (c a)‖)
      (Finset.mem_univ j)).trans (hb a)
  have hsum : Summable (fun a => ∑ j, ‖inner ℂ (v j) (c a)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hb hc
  calc
    _ = ∑' a, ∑ j, ‖inner ℂ (v j) (c a)‖ ^ 2 :=
      (Summable.tsum_finsetSum (fun j _ => hj j)).symm
    _ ≤ _ := hsum.tsum_le_tsum hb hc

/-- Eigenvalue counting in its variational form. The Rayleigh quotient of
`K` is at least `θ` on `S`. Off the low-degree span `V`, a positive
rank-one tail bounds it from above. Thus any such `S` (in particular the
high-eigenvalue subspace) has dimension at most
`finrank V + (sum of squared tail norms) / θ` when `θ > 0`. -/
theorem spectralRank_le [FiniteDimensional ℂ E] (S V : Submodule ℂ E)
    (K : E → ℝ) (c : ι → E) {θ : ℝ} (hθ : 0 ≤ θ)
    (hc : Summable fun a => ‖c a‖ ^ 2)
    (hS : ∀ w ∈ S, θ * ‖w‖ ^ 2 ≤ K w)
    (hV : ∀ w ∈ Vᗮ, K w ≤ ∑' a, ‖inner ℂ w (c a)‖ ^ 2) :
    (Module.finrank ℂ S : ℝ) * θ ≤
      (Module.finrank ℂ V : ℝ) * θ + ∑' a, ‖c a‖ ^ 2 := by
  let W : Submodule ℂ E := S ⊓ Vᗮ
  let b := stdOrthonormalBasis ℂ W
  let v : Fin (Module.finrank ℂ W) → E := fun j => b j
  have hv : Orthonormal ℂ v := W.subtypeₗᵢ.orthonormal_comp_iff.mpr b.orthonormal
  have hsum (j) : θ ≤ ∑' a, ‖inner ℂ (v j) (c a)‖ ^ 2 := by
    have hm : v j ∈ W := (b j).property
    have h := (hS (v j) hm.1).trans (hV (v j) hm.2)
    simpa [hv.norm_eq_one j] using h
  have hbudget := (Finset.sum_le_sum (fun j _ => hsum j)).trans (orthonormalTrace_le c hc v hv)
  have hW : (Module.finrank ℂ W : ℝ) * θ ≤ ∑' a, ‖c a‖ ^ 2 := by
    simpa using hbudget
  have hinf := Submodule.finrank_sup_add_finrank_inf_eq S Vᗮ
  have hsup := (S ⊔ Vᗮ).finrank_le
  have hperp := V.finrank_add_finrank_orthogonal
  have hdim : Module.finrank ℂ S ≤ Module.finrank ℂ V + Module.finrank ℂ W := by
    dsimp [W]
    omega
  have hdimR : (Module.finrank ℂ S : ℝ) ≤ Module.finrank ℂ V + Module.finrank ℂ W :=
    by exact_mod_cast hdim
  calc
    _ ≤ ((Module.finrank ℂ V : ℝ) + Module.finrank ℂ W) * θ :=
      mul_le_mul_of_nonneg_right hdimR hθ
    _ ≤ _ := by rw [add_mul]; exact add_le_add_left hW _

/-- Apply the preceding dimension estimate directly to a coefficient
expansion. The index can bundle an ordered atom and its Hermite multi-index.
`weight` then includes both atom mass and the appropriate power of its
correlation. All low-degree coefficient vectors belong to `V`. -/
theorem coefficientRank_le [FiniteDimensional ℂ E] (S V : Submodule ℂ E)
    (degree : ι → ℕ) (c : ι → E) (weight : ι → ℝ) (L : ℕ) {θ : ℝ}
    (hθ : 0 ≤ θ) (hweight : ∀ a, 0 ≤ weight a)
    (hV : ∀ a, degree a ≤ L → c a ∈ V)
    (htrace : Summable fun a => if L < degree a then weight a * ‖c a‖ ^ 2 else 0)
    (hS : ∀ w ∈ S, θ * ‖w‖ ^ 2 ≤ ∑' a, weight a * ‖inner ℂ w (c a)‖ ^ 2) :
    (Module.finrank ℂ S : ℝ) * θ ≤ (Module.finrank ℂ V : ℝ) * θ +
      ∑' a, if L < degree a then weight a * ‖c a‖ ^ 2 else 0 := by
  let tail (a : ι) : E := if L < degree a then (Real.sqrt (weight a) : ℂ) • c a else 0
  have ht (a) : ‖tail a‖ ^ 2 =
      (if L < degree a then weight a * ‖c a‖ ^ 2 else 0) := by
    by_cases ha : L < degree a
    · simp [tail, ha, norm_smul, mul_pow, Real.sq_sqrt, hweight, Real.norm_eq_abs]
    · simp [tail, ha]
  have htail : Summable fun a => ‖tail a‖ ^ 2 := htrace.congr (fun a => (ht a).symm)
  have hGram (w : E) (hw : w ∈ Vᗮ) :
      (∑' a, weight a * ‖inner ℂ w (c a)‖ ^ 2) ≤ ∑' a, ‖inner ℂ w (tail a)‖ ^ 2 := by
    apply le_of_eq
    apply tsum_congr
    intro a
    by_cases ha : L < degree a
    · rw [show tail a = (Real.sqrt (weight a) : ℂ) • c a from if_pos ha,
        inner_smul_right, norm_mul, mul_pow]
      simp [Real.sq_sqrt, hweight, Real.norm_eq_abs]
    · have horth := (V.mem_orthogonal' _).1 hw (c a) (hV a (le_of_not_gt ha))
      simp [tail, ha, horth]
  have h := spectralRank_le S V _ tail hθ htail hS hGram
  simpa only [ht] using h

/-- The rank bound used in the variance band. This combines the conditional
square-energy bounds, the subprobability of the mask, and the dimension
estimate for a subspace above threshold. The Rayleigh hypothesis is stated
on the joint (atom, Hermite index) coefficient expansion. -/
theorem mixtureRank_le {κ : Type*} [Fintype κ] [FiniteDimensional ℂ E]
    (S V : Submodule ℂ E) (degree : ι → ℕ) (c : κ → ι → E)
    (ρ mass : κ → ℝ) (L : ℕ) {q H₂ θ : ℝ} (hθ : 0 ≤ θ)
    (hq₀ : 0 ≤ q) (hq : q ≤ 1) (hH : 0 ≤ H₂)
    (hρ : ∀ i, 0 ≤ ρ i) (hρq : ∀ i, ρ i ≤ q)
    (hm : ∀ i, 0 ≤ mass i) (hsub : ∑ i, mass i ≤ 1)
    (hE : ∀ i, Summable fun a => ‖c i a‖ ^ 2)
    (hparseval : ∀ i, ∑' a, ‖c i a‖ ^ 2 ≤ H₂)
    (hV : ∀ i a, degree a ≤ L → c i a ∈ V)
    (hS : ∀ w ∈ S, θ * ‖w‖ ^ 2 ≤
      ∑' p : κ × ι, (mass p.1 * ρ p.1 ^ degree p.2) * ‖inner ℂ w (c p.1 p.2)‖ ^ 2) :
    (Module.finrank ℂ S : ℝ) * θ ≤
      (Module.finrank ℂ V : ℝ) * θ + q ^ (L + 1) * H₂ := by
  let f (p : κ × ι) : ℝ := if L < degree p.2 then
    (mass p.1 * ρ p.1 ^ degree p.2) * ‖c p.1 p.2‖ ^ 2 else 0
  have hf (i : κ) (a : ι) : f (i, a) = mass i *
      (if L < degree a then ρ i ^ degree a * ‖c i a‖ ^ 2 else 0) := by
    by_cases ha : L < degree a <;> simp [f, ha, mul_assoc]
  have hs (i) := highTrace_summable degree (fun a => ‖c i a‖ ^ 2) L
    (hρ i) ((hρq i).trans hq) (fun _ => sq_nonneg _) (hE i)
  have hf₀ (p : κ × ι) : 0 ≤ f p := by
    dsimp [f]
    split <;> first | exact mul_nonneg (mul_nonneg (hm _) (pow_nonneg (hρ _) _)) (sq_nonneg _) | rfl
  have hfs : Summable f := (summable_prod_of_nonneg hf₀).2
    ⟨fun i => ((hs i).mul_left (mass i)).congr (fun a => (hf i a).symm), Summable.of_finite⟩
  have htrace : ∑' p, f p ≤ q ^ (L + 1) * H₂ := by
    rw [hfs.tsum_prod, tsum_fintype]
    calc
      _ = ∑ i, mass i * highTrace degree (fun a => ‖c i a‖ ^ 2) (ρ i) L := by
        apply Finset.sum_congr rfl
        intro i _
        rw [tsum_congr (hf i)]
        exact (hs i).tsum_mul_left _
      _ ≤ _ := mixtureHighTrace_le degree _ ρ mass L hq₀ hq hH hρ hρq hm hsub
        (fun _ _ => sq_nonneg _) hE hparseval
  exact (coefficientRank_le S V (fun p : κ × ι => degree p.2) (fun p => c p.1 p.2)
    (fun p => mass p.1 * ρ p.1 ^ degree p.2) L hθ
    (fun p => mul_nonneg (hm _) (pow_nonneg (hρ _) _)) (fun p => hV p.1 p.2) hfs hS).trans
      (add_le_add_left htrace _)

end Gram

end SeparatedGMM.Band
