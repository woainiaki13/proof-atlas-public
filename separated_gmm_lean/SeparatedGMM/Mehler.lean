import SeparatedGMM.GaussianOperator
import SeparatedGMM.Completeness

/-! # Mehler expansion for arbitrary square-integrable Gaussian features -/

noncomputable section
open MeasureTheory

namespace SeparatedGMM.Mehler
open GaussianOperator
variable {d : ℕ}

/-- Completeness for the concrete, normalized, complex Gaussian L²
Hermite family. Real-valued totality is applied to the two real
coordinates of an orthogonal complex function. -/
theorem hermitesComplete :
    (Submodule.span ℂ (Set.range (hermiteVector (ι := Fin d))))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  have hcoord (L : ℂ →L[ℝ] ℝ) : ∀ᵐ x ∂γ (Fin d), L (f x) = 0 := by
    apply Completeness.gaussianHermitesTotal (fun x => L (f x)) (L.comp_memLp f)
    intro α
    let s := Real.sqrt (∏ i, ((α i).factorial : ℝ))
    have hs : 0 < s := by dsimp [s]; positivity
    have horth : inner ℂ (hermiteVector α) f = 0 :=
      (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span (Set.mem_range_self α))
    rw [L2.inner_def] at horth
    have hi := L2.integrable_inner (𝕜 := ℂ) (hermiteVector α) f
    have hz : (∫ x, L (inner ℂ ((hermiteVector α) x) (f x)) ∂γ (Fin d)) = 0 := by
      rw [L.integral_comp_comm hi, horth, map_zero]
    have hag : (fun x => L (inner ℂ ((hermiteVector α) x) (f x))) =ᵐ[γ (Fin d)]
        fun x => (L (f x) * Completeness.H α x) / s := by
      filter_upwards [coe_hermiteVector α] with x hx
      rw [hx, RCLike.inner_apply', Complex.conj_ofReal, ← Complex.real_smul, L.map_smul]
      dsimp [hermitePoint, Completeness.H, s, smul_eq_mul]
      ring
    rw [integral_congr_ae hag, integral_div] at hz
    exact (div_eq_zero_iff.mp hz).resolve_right hs.ne'
  change f = 0
  apply Lp.ext
  filter_upwards [hcoord Complex.reCLM, hcoord Complex.imCLM,
    (Lp.coeFn_zero ℂ 2 (γ (Fin d)))] with x hx hy hz
  rw [hz]
  exact Complex.ext hx hy

/-- Unconditional two-view Hermite expansion for the actual Gaussian
innovation coupling, at every finite real dimension and every correlation
with `ρ² + b² = 1`. -/
theorem mehler (ρ b : ℝ) (h : ρ ^ 2 + b ^ 2 = 1) (f g : GaussianL2 (Fin d)) :
    HasSum (fun α => ((ρ ^ (∑ i, α i) : ℝ) : ℂ) *
      (inner ℂ f (hermiteVector α) * inner ℂ (hermiteVector α) g))
      (∫ p, inner ℂ (f p.1) (g (second ρ b p)) ∂(γ (Fin d)).prod (γ (Fin d))) :=
  mehlerOfComplete hermitesComplete ρ b h f g

/-- In particular the real part of the two-view energy is the weighted
sum of squared Hermite coefficients. -/
theorem mehlerEnergy (ρ b : ℝ) (h : ρ ^ 2 + b ^ 2 = 1) (f : GaussianL2 (Fin d)) :
    HasSum (fun α => ρ ^ (∑ i, α i) * ‖inner ℂ (hermiteVector α) f‖ ^ 2)
      ((∫ p, inner ℂ (f p.1) (f (second ρ b p)) ∂(γ (Fin d)).prod (γ (Fin d))).re) :=
  mehlerEnergyOfComplete hermitesComplete ρ b h f

end SeparatedGMM.Mehler
