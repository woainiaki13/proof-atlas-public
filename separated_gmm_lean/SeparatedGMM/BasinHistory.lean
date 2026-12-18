import SeparatedGMM.BasinInitialization
import SeparatedGMM.AffineReadout

/-! The explicit basin probability after a random, observable prefix and a
fresh original-space pilot. The permutation may depend on the prefix. -/
noncomputable section
set_option maxHeartbeats 2500000
open MeasureTheory Set Matrix
namespace SeparatedGMM.BasinInitialization
open BasinNearest AffineSampling
variable {k d s R C p : ℕ}

theorem rowBudget (hk : 3≤k) (ks : k≤s) (pk : p≤k) (hr : 1≤R) :
    (pilotSize k s p:ℝ)*(k*Real.exp (-(49*(32*Real.sqrt (Real.log ((s:ℝ)*R)))^2)/512))≤1/1000 := by
  let base : ℝ := (s:ℝ)*R
  have sb : (s:ℝ)≤base := by
    dsimp [base]; exact_mod_cast (show s≤s*R from Nat.le_mul_of_pos_right s (by omega))
  have three : 3≤base := (show (3:ℝ)≤s by exact_mod_cast hk.trans ks).trans sb
  have pos : 0<base := by linarith
  have logp : 0≤Real.log base := Real.log_nonneg (by linarith)
  have ex : Real.exp (-(49*(32*Real.sqrt (Real.log base))^2)/512) = (base^98)⁻¹ := by
    rw [show -(49*(32*Real.sqrt (Real.log base))^2)/512 = -(98*(Real.log base)) by
      rw [mul_pow, Real.sq_sqrt logp]; ring,Real.exp_neg]
    congr 1
    rw [show (98:ℝ)*Real.log base=((98:ℕ):ℝ)*Real.log base by norm_num,Real.exp_nat_mul,Real.exp_log pos]
  change (pilotSize k s p:ℝ)*(k*Real.exp (-(49*(32*Real.sqrt (Real.log base))^2)/512))≤_
  rw [ex,←mul_assoc,←div_eq_mul_inv]
  apply (div_le_iff₀ (pow_pos pos _)).mpr
  have ns : pilotSize k s p*k≤6000000*s^4 := by
    unfold pilotSize groupSize
    calc
      _ ≤ 2*s*(1000000*s*(s+s+s))*s := by gcongr <;> omega
      _ = _ := by ring
  have upper : (pilotSize k s p:ℝ)*k≤6000000*base^4 :=
    (show (pilotSize k s p:ℝ)*k≤6000000*(s:ℝ)^4 by exact_mod_cast ns).trans (by gcongr)
  have hi : (6000000000:ℝ)≤base^94 :=
    (by norm_num : (6000000000:ℝ)≤(3:ℝ)^94).trans (by gcongr)
  apply upper.trans
  rw [show base^98=base^4*base^94 from pow_add base 4 94]
  nlinarith only [mul_le_mul_of_nonneg_left hi (show 0≤base^4 by positivity)]

theorem physicalGap (P : Parameters k d) (prom : P.Promised s R C) (large : 32≤C)
    (i j : Fin k) (ne : i≠j) :
    (32*Real.sqrt (Real.log ((s:ℝ)*R)))*(P.scale i:ℝ)≤dist (vec (P.center i)) (vec (P.center j)) := by
  rw [←euclDist,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast large) (le_max_left _ _) (P.scale i).coe_nonneg
    (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)).trans (prom.2.2 i j ne)

theorem fixedPilot (P : Parameters k d) (U : Matrix (Fin p) (Fin d) ℝ) (orth : U*Uᵀ=1)
    (o : Point d) (c : Fin k → Point d) (τ : Equiv.Perm (Fin k)) (hk : 3≤k) (ks : k≤s)
    (pk : p≤k) (hd : 0<d) (hr : 1≤R) (large : 32≤C) (prom : P.Promised s R C)
    (rough : Rough P c τ) (res : ∀ i, AffineFit.error U o (P.center i)≤(P.scale i:ℝ)/100) :
    (Sampling.tape P.law (pilotSize k s p)).real {X | ¬Basin P
      (estimate U o (by omega) (pilotPositive (by omega) (by omega)) c X) τ} ≤ 1/100 := by
  have three : 3≤s*R := (hk.trans ks).trans (Nat.le_mul_of_pos_right s (by omega))
  have one : (1:ℝ)<(s:ℝ)*R := by exact_mod_cast (show 1<s*R by omega)
  have gap : 0<32*Real.sqrt (Real.log ((s:ℝ)*R)) := mul_pos (by norm_num) (Real.sqrt_pos.2 (Real.log_pos one))
  have h := observedPilot P U orth o c τ (by omega) hd (show 0<s by omega) prom.1 rough gap (physicalGap P prom large) res
  linarith only [h,rowBudget hk ks pk hr]

private theorem appendEvent {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (ν : Measure Ω) (ξ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    (P : Parameters k d) (F : Ω × X → Parameters k d) (m : BorelParameters F)
    (G : Set Ω) (mG : MeasurableSet G) {δ : ℝ} (prior : ν.real Gᶜ≤δ)
    (next : ∀ w∈G, ∃ τ, ξ.real {x | ¬Basin P (F (w,x)) τ}≤1/100) :
    (ν.prod ξ).real {z | ¬∃ τ, Basin P (F z) τ} ≤ δ+1/100 := by
  have mB : MeasurableSet {z | ∃ τ, Basin P (F z) τ} := by
    rw [setOf_exists]; exact MeasurableSet.iUnion (fun τ => measurableBasin P F m τ)
  apply HistoryPanels.integrateTraining ν ξ _ mB.compl G mG (by norm_num) prior
  intro w gw
  obtain ⟨τ,hτ⟩ := next w gw
  have inc : Prod.mk w ⁻¹' {z | ¬∃ τ, Basin P (F z) τ} ⊆ {x | ¬Basin P (F (w,x)) τ} :=
    fun x fail hit => fail ⟨τ,hit⟩
  exact (measureReal_mono (μ:=ξ) inc).trans hτ

attribute [local irreducible] estimate pilotSize Basin

/-- A previous observable history supplies an affine plane and a matched array
of coarse ambient centers. All refinements use only original unlabeled draws. -/
theorem afterHistory {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (P : Parameters k d) (plane : Ω → AffineFit.Plane d p) (c : Ω → Fin k → Point d)
    (mp : Measurable plane) (mc : Measurable c) (G : Set Ω) (mG : MeasurableSet G)
    {δ : ℝ} (prior : ν.real Gᶜ≤δ) (hk : 3≤k) (ks : k≤s) (pk : p≤k) (hd : 0<d)
    (hr : 1≤R) (large : 32≤C) (prom : P.Promised s R C)
    (orth : ∀ w∈G, (Matrix.of (plane w).2)*(Matrix.of (plane w).2)ᵀ=1)
    (rough : ∀ w∈G, ∃ τ, Rough P (c w) τ)
    (res : ∀ w∈G, ∀ i, AffineFit.error (plane w).2 (plane w).1 (P.center i)≤(P.scale i:ℝ)/100) :
    let Y := fun z : Ω × (Fin (pilotSize k s p) → Point d) =>
      estimate (Matrix.of (plane z.1).2) (plane z.1).1 (by omega) (pilotPositive (by omega) (by omega)) (c z.1) z.2
    (ν.prod (Sampling.tape P.law (pilotSize k s p))).real {z | ¬∃ τ, Basin P (Y z) τ} ≤δ+1/100 := by
  intro Y
  let N := pilotSize k s p
  let input := Ω × (Fin N → Point d)
  have mY : BorelParameters Y := measurableEstimate
    (fun z : input => Matrix.of (plane z.1).2) (fun z => (plane z.1).1)
    (show 0<k by omega) (pilotPositive (by omega) (by omega))
    (fun z => c z.1) Prod.snd
    (fun i j => (measurable_pi_apply j).comp ((measurable_pi_apply i).comp ((measurable_snd.comp mp).comp measurable_fst)))
    ((measurable_fst.comp mp).comp measurable_fst) (fun i => ((measurable_pi_apply i).comp mc).comp measurable_fst) measurable_snd
  apply appendEvent ν (Sampling.tape P.law (pilotSize k s p)) P Y mY G mG prior
  intro w gw
  obtain ⟨τ,hτ⟩ := rough w gw
  exact ⟨τ,fixedPilot P _ (orth w gw) _ _ τ hk ks pk hd hr large prom hτ (res w gw)⟩

end SeparatedGMM.BasinInitialization
