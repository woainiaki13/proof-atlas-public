import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped BigOperators

namespace KcNearPointArcEnvelope

theorem one_sided {K T : ℝ} (hK : 0 < K) (hT : 0 ≤ T) :
    (∫ x in (0 : ℝ)..T, 1/(1+K*x)^2) ≤ 1/K := by
  let f : ℝ → ℝ := fun x => 1/(1+K*x)^2
  have hne (x : ℝ) (hx : x ∈ Set.Icc 0 T) : 1+K*x ≠ 0 := by
    have hp := mul_nonneg hK.le hx.1
    linarith
  have hder (x : ℝ) (hx : x ∈ Set.uIcc 0 T) :
      HasDerivAt (fun u : ℝ => u/(1+K*u)) (f x) x := by
    rw [Set.uIcc_of_le hT] at hx
    have hid : HasDerivAt (fun u : ℝ => u) 1 x := hasDerivAt_id x
    have hb : HasDerivAt (fun u : ℝ => 1+K*u) K x := by
      simpa using ((hid.const_mul K).const_add (1 : ℝ))
    refine (hid.div hb (hne x hx)).congr_deriv ?_
    dsimp [f]
    ring
  have hint : IntervalIntegrable f volume 0 T := by
    apply ContinuousOn.intervalIntegrable_of_Icc hT
    exact continuousOn_const.div ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn.pow 2)
      (fun x hx => pow_ne_zero 2 (hne x hx))
  change (∫ x in (0 : ℝ)..T, f x) ≤ 1/K
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
  simp only [mul_zero, add_zero, zero_div, sub_zero]
  have hp : 0 < 1+K*T := by linarith [mul_nonneg hK.le hT]
  exact (div_le_div_iff₀ hp hK).mpr (by nlinarith)

noncomputable def kernel (K c x : ℝ) : ℝ := 1 / (1 + K * |x - c|)^2

theorem kernel_nonneg (K c x : ℝ) : 0 ≤ kernel K c x := by
  unfold kernel
  positivity

theorem continuous_kernel {K : ℝ} (hK : 0 ≤ K) (c : ℝ) : Continuous (kernel K c) := by
  unfold kernel
  refine continuous_const.div
    ((continuous_const.add (continuous_const.mul ((continuous_id.sub continuous_const).abs))).pow 2) ?_
  intro x
  have ht : 0 ≤ K * |x-c| := mul_nonneg hK (abs_nonneg _)
  change (1 + K * |x-c|)^2 ≠ 0
  exact pow_ne_zero 2 (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one ht))

private theorem left_kernel_le {K c l : ℝ} (hK : 0 < K) (hl : l ≤ c) :
    (∫ x in l..c, kernel K c x) ≤ 1/K := by
  let f : ℝ → ℝ := fun x => 1/(1+K*x)^2
  have h : (∫ x in l..c, kernel K c x) = ∫ x in l..c, f (c-x) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hl]
    intro x hx
    have hx' : x ≤ c := hx.2
    simp only [kernel, f, abs_of_nonpos (sub_nonpos.mpr hx'), neg_sub]
  rw [h, intervalIntegral.integral_comp_sub_left, sub_self]
  exact one_sided hK (sub_nonneg.mpr hl)

private theorem right_kernel_le {K c u : ℝ} (hK : 0 < K) (hu : c ≤ u) :
    (∫ x in c..u, kernel K c x) ≤ 1/K := by
  let f : ℝ → ℝ := fun x => 1/(1+K*x)^2
  have h : (∫ x in c..u, kernel K c x) = ∫ x in c..u, f (x-c) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hu]
    intro x hx
    have hx' : c ≤ x := hx.1
    simp only [kernel, f, abs_of_nonneg (sub_nonneg.mpr hx')]
  rw [h, intervalIntegral.integral_comp_sub_right, sub_self]
  exact one_sided hK (sub_nonneg.mpr hu)

theorem interval_kernel_le {K c l u : ℝ} (hK : 0 < K) (hlu : l ≤ u) :
    (∫ x in l..u, kernel K c x) ≤ 2/K := by
  let l' := min l c
  let u' := max u c
  have hf := continuous_kernel hK.le c
  have hi₁ : IntervalIntegrable (kernel K c) volume l' c := hf.intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (kernel K c) volume c u' := hf.intervalIntegrable _ _
  calc
    _ ≤ ∫ x in l'..u', kernel K c x :=
      intervalIntegral.integral_mono_interval (min_le_left _ _) hlu (le_max_left _ _)
        (Filter.Eventually.of_forall (kernel_nonneg K c)) (hi₁.trans hi₂)
    _ = (∫ x in l'..c, kernel K c x) + ∫ x in c..u', kernel K c x :=
      (intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂).symm
    _ ≤ 1/K + 1/K := add_le_add (left_kernel_le hK (min_le_right _ _)) (right_kernel_le hK (le_max_right _ _))
    _ = 2/K := by ring

theorem clipped_arc_le {Y radius : ℝ} {d q a : ℕ} (hY : 0 < Y) (hq : 0 < q)
    (ha : a ≤ q) (hr : 0 ≤ radius) :
    let c := (a : ℝ) / (q : ℝ)
    (∫ x in max 0 (c-radius)..min 1 (c+radius), kernel (Y^d) c x) ≤ 2 / Y^d := by
  intro c
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hc₀ : 0 ≤ c := div_nonneg (Nat.cast_nonneg _) hq'.le
  have hc₁ : c ≤ 1 := (div_le_one hq').2 (by exact_mod_cast ha)
  have hl : max 0 (c-radius) ≤ c := max_le hc₀ (by linarith)
  have hu : c ≤ min 1 (c+radius) := le_min hc₁ (by linarith)
  exact interval_kernel_le (pow_pos hY _) (hl.trans hu)

noncomputable def denominatorMass : ℝ := ∑' q : ℕ, (q : ℝ)^(-2 : ℝ)

theorem denominatorMass_nonneg : 0 ≤ denominatorMass :=
  tsum_nonneg (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem denominator_sum_le (p : ℝ) (hp : 3 ≤ p) (Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ^ (1-p)) ≤ denominatorMass := by
  have hsum : Summable (fun q : ℕ => (q : ℝ)^(-2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  refine (Finset.sum_le_sum ?_).trans
    (hsum.sum_le_tsum _ (fun q _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
  intro q hq
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
  exact Real.rpow_le_rpow_of_exponent_le hqR (by linarith)

theorem reciprocal_denominator_series (p : ℝ) (hp : 3 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : ℕ,
      (∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ^ (1-p)) ≤ C :=
  ⟨denominatorMass, denominatorMass_nonneg, denominator_sum_le p hp⟩

theorem finite_arc_mass_le {ι : Type*} {K p : ℝ} (hK : 0 < K) (hp : 3 ≤ p)
    (Q : ℕ) (A : ℕ → Finset ι) (c l u : ℕ → ι → ℝ)
    (hcard : ∀ q ∈ Finset.Icc 1 Q, (A q).card ≤ q+1)
    (hlen : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ A q, l q a ≤ u q a) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ A q,
      (q : ℝ)^(-p) * ∫ x in l q a..u q a, kernel K (c q a) x) ≤
      4 * denominatorMass / K := by
  have hinner (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) :
      (∑ a ∈ A q, (q:ℝ)^(-p) * ∫ x in l q a..u q a, kernel K (c q a) x) ≤
        (4/K)*(q:ℝ)^(1-p) := by
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
    have hqpos : (0:ℝ) < q := by linarith
    have hcard' : ((A q).card:ℝ) ≤ (q:ℝ)+1 := by exact_mod_cast hcard q hq
    have hle : ((A q).card:ℝ) ≤ 2*(q:ℝ) := by linarith
    have hn : 0 ≤ (q:ℝ)^(-p) := Real.rpow_nonneg hqpos.le _
    calc
      _ ≤ ∑ _a ∈ A q, (q:ℝ)^(-p)*(2/K) :=
        Finset.sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left (interval_kernel_le hK (hlen q hq a ha)) hn)
      _ = ((A q).card:ℝ) * ((q:ℝ)^(-p)*(2/K)) := by simp
      _ ≤ (2*(q:ℝ))*((q:ℝ)^(-p)*(2/K)) :=
        mul_le_mul_of_nonneg_right hle (mul_nonneg hn (by positivity))
      _ = (4/K)*(q:ℝ)^(1-p) := by
        rw [show (1-p:ℝ)=1+(-p) by ring, Real.rpow_add hqpos, Real.rpow_one]
        ring
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, (4/K)*(q:ℝ)^(1-p) := Finset.sum_le_sum hinner
    _ = (4/K) * ∑ q ∈ Finset.Icc 1 Q, (q:ℝ)^(1-p) := (Finset.mul_sum ..).symm
    _ ≤ (4/K)*denominatorMass :=
      mul_le_mul_of_nonneg_left (denominator_sum_le p hp Q) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 600000 in
theorem measurable_arc_cover_le {ι : Type*} {K p D : ℝ} (hK : 0 < K) (hp : 3 ≤ p)
    (hD : 0 ≤ D) (Q : ℕ) (A : ℕ → Finset ι) (c l u : ℕ → ι → ℝ)
    (hcard : ∀ q ∈ Finset.Icc 1 Q, (A q).card ≤ q+1)
    (hlen : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ A q, l q a ≤ u q a)
    {U : Set ℝ} {f : ℝ → ℝ} (hU : MeasurableSet U) (hf : IntegrableOn f U)
    (hcover : ∀ x ∈ U, ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ A q, x ∈ Set.Icc (l q a) (u q a) ∧
      f x ≤ D * (q:ℝ)^(-p) * kernel K (c q a) x) :
    (∫ x in U, f x) ≤ D * (4 * denominatorMass / K) := by
  classical
  let w := fun q : ℕ => D * (q:ℝ)^(-p)
  let g := fun (q : ℕ) (a : ι) =>
    (Set.Icc (l q a) (u q a)).indicator (fun x => w q * kernel K (c q a) x)
  let G := fun x => ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ A q, g q a x
  have hg₀ (q : ℕ) (a : ι) (x : ℝ) : 0 ≤ g q a x := by
    by_cases hx : x ∈ Set.Icc (l q a) (u q a)
    · dsimp only [g]
      rw [Set.indicator_of_mem hx]
      exact mul_nonneg (mul_nonneg hD (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (kernel_nonneg _ _ _)
    · dsimp only [g]
      rw [Set.indicator_of_notMem hx]
  have hg (q : ℕ) (a : ι) : Integrable (g q a) := by
    have hc : Continuous (fun x => w q * kernel K (c q a) x) :=
      continuous_const.mul (continuous_kernel hK.le _)
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
  have hG : Integrable G :=
    integrable_finsetSum _ (fun q _ => integrable_finsetSum _ (fun a _ => hg q a))
  have hdom : U.indicator f ≤ G := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨q,hq,a,ha,hxa,hf'⟩ := hcover x hx
      rw [Set.indicator_of_mem hx]
      have ha₁ : g q a x ≤ ∑ b ∈ A q, g q b x :=
        Finset.single_le_sum (fun b _ => hg₀ q b x) ha
      have hq₁ : (∑ b ∈ A q, g q b x) ≤ G x :=
        Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun b _ => hg₀ k b x)) hq
      have h := ha₁.trans hq₁
      dsimp only [g] at h
      rw [Set.indicator_of_mem hxa] at h
      exact hf'.trans h
    · rw [Set.indicator_of_notMem hx]
      exact Finset.sum_nonneg (fun q _ => Finset.sum_nonneg (fun a _ => hg₀ q a x))
  calc
    _ = ∫ x, U.indicator f x := (MeasureTheory.integral_indicator hU).symm
    _ ≤ ∫ x, G x := MeasureTheory.integral_mono (hf.integrable_indicator hU) hG hdom
    _ = ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ A q, ∫ x, g q a x := by
      dsimp only [G]
      rw [MeasureTheory.integral_finsetSum _ (fun q _ => integrable_finsetSum _ (fun a _ => hg q a))]
      exact Finset.sum_congr rfl (fun q _ => MeasureTheory.integral_finsetSum _ (fun a _ => hg q a))
    _ = D * ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ A q,
        (q:ℝ)^(-p) * ∫ x in l q a..u q a, kernel K (c q a) x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun q hq => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      dsimp only [g]
      rw [MeasureTheory.integral_indicator measurableSet_Icc,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hlen q hq a ha),
        intervalIntegral.integral_const_mul]
      dsimp [w]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (finite_arc_mass_le hK hp Q A c l u hcard hlen) hD

end KcNearPointArcEnvelope