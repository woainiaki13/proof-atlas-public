import Conjectures.Goldbach.KcDeviationNearPointGrh.ArcEnvelope
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open MeasureTheory
open scoped BigOperators

namespace KcNearPointMomentBudget

theorem minor_exponent_budget {d eta eps k m : ℝ}
    (_hm : k ≤ m) (hs : eps ≤ eta * (m-k)) :
    (1-eta)*(m-k) + (k-d+eps) ≤ m-d := by
  nlinarith only [hs]

theorem minor_power_budget {Y d eta eps k m : ℝ}
    (hY : 1 ≤ Y) (hm : k ≤ m) (hs : eps ≤ eta*(m-k)) :
    (Y ^ (1-eta)) ^ (m-k) * Y ^ (k-d+eps) ≤ Y ^ (m-d) := by
  have hYn : 0 ≤ Y := (zero_le_one : (0 : ℝ) ≤ 1).trans hY
  rw [← Real.rpow_mul hYn, ← Real.rpow_add (lt_of_lt_of_le zero_lt_one hY)]
  exact Real.rpow_le_rpow_of_exponent_le hY (minor_exponent_budget hm hs)

theorem major_remainder_power_budget {Y d eta width m : ℝ}
    (hY : 1 ≤ Y) (hs : width ≤ m*eta) :
    Y ^ (width-d) * (Y ^ (1-eta)) ^ m ≤ Y ^ (m-d) := by
  have hYn : 0 ≤ Y := (zero_le_one : (0 : ℝ) ≤ 1).trans hY
  rw [← Real.rpow_mul hYn, ← Real.rpow_add (lt_of_lt_of_le zero_lt_one hY)]
  apply Real.rpow_le_rpow_of_exponent_le hY
  nlinarith only [hs]

theorem choose_high_even_moment {eta eps k width kap : ℝ}
    (he : 0 < eta) (_hk : 0 ≤ k) (hc : 0 < kap) :
    ∃ s : ℕ, 2 ≤ s ∧ k ≤ (2*(s:ℝ)) ∧
      eps ≤ eta*(2*(s:ℝ)-k) ∧ width ≤ (2*(s:ℝ))*eta ∧
      3 < (2*(s:ℝ))*kap := by
  obtain ⟨s,hs⟩ := exists_nat_gt (max 2 (max k (max (k+eps/eta) (max (width/eta) (3/kap)))))
  have hs₂ : (2:ℝ) < (s:ℝ) := (le_max_left _ _).trans_lt hs
  have hsk : k < (s:ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hs
  have hse : k+eps/eta < (s:ℝ) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hs
  have hsw : width/eta < (s:ℝ) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans_lt hs
  have hsc : 3/kap < (s:ℝ) :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans_lt hs
  have hspos : 0 < (s:ℝ) := by linarith
  have heps := (div_lt_iff₀ he).mp (show eps/eta < (s:ℝ)-k by linarith)
  have hwidth := (div_lt_iff₀ he).mp hsw
  have hkap := (div_lt_iff₀ hc).mp hsc
  refine ⟨s,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (show (2:ℝ) ≤ (s:ℝ) from hs₂.le)
  · linarith
  · nlinarith only [heps,mul_nonneg hspos.le he.le]
  · nlinarith only [hwidth,mul_nonneg hspos.le he.le]
  · nlinarith only [hkap,mul_nonneg hspos.le hc.le]

end KcNearPointMomentBudget

namespace KcNearPointMomentCombine

private theorem residual_le {x a r : ℝ} (m : ℕ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hr : 0 ≤ r) (h : x ≤ a+r) :
    max (x ^ m - (2*r)^m) 0 ≤ (2*a)^m := by
  apply max_le _ (by positivity)
  by_cases har : a ≤ r
  · have hle : x ≤ 2*r := by linarith
    have H := pow_le_pow_left₀ hx hle m
    linarith [show 0 ≤ (2*a)^m by positivity]
  · have hle : x ≤ 2*a := by linarith [le_of_not_ge har]
    have H := pow_le_pow_left₀ hx hle m
    linarith [show 0 ≤ (2*r)^m by positivity]

private theorem envelope_pow {d m q : ℕ} {Y A κ c x : ℝ}
    (hY : 0 ≤ Y) (hA : 0 ≤ A) (hm : 2 ≤ m) :
    (2 * (A * Y * (q : ℝ)^(-κ) / (1 + Y^d * |x-c|)))^m ≤
      (2 * A * Y)^m * (q : ℝ)^(-(κ * (m : ℝ))) *
        KcNearPointArcEnvelope.kernel (Y^d) c x := by
  let u : ℝ := 1 + Y^d * |x-c|
  have hu : 1 ≤ u := by
    dsimp [u]
    have h : 0 ≤ Y^d * |x-c| := by positivity
    linarith
  have hp : u^2 ≤ u^m := pow_le_pow_right₀ hu hm
  have hj : 0 < u^2 := pow_pos (zero_lt_one.trans_le hu) _
  have hw : 0 ≤ (2 * A * Y)^m * (q : ℝ)^(-(κ * (m : ℝ))) := by positivity
  have hEq : (2 * (A * Y * (q : ℝ)^(-κ) / u))^m =
      ((2 * A * Y)^m * (q : ℝ)^(-(κ * (m : ℝ)))) / u^m := by
    calc
      _ = ((2 * A * Y) * (q : ℝ)^(-κ) / u)^m := by congr 1; ring
      _ = ((2 * A * Y)^m * ((q : ℝ)^(-κ))^m) / u^m := by rw [div_pow, mul_pow]
      _ = _ := by rw [← Real.rpow_mul_natCast (Nat.cast_nonneg q), neg_mul]
  have h : ((2 * A * Y)^m * (q : ℝ)^(-(κ * (m : ℝ)))) / u^m ≤
      ((2 * A * Y)^m * (q : ℝ)^(-(κ * (m : ℝ)))) / u^2 :=
    div_le_div_of_nonneg_left hw hj hp
  rw [← hEq] at h
  unfold KcNearPointArcEnvelope.kernel
  change (2 * (A * Y * (q : ℝ)^(-κ) / u))^m ≤ _ * (1 / u^2)
  rwa [mul_one_div]

private theorem integral_const01 (a : ℝ) :
    (∫ _x in Set.Icc (0 : ℝ) 1, a) = a := by
  rw [MeasureTheory.setIntegral_const]
  norm_num [Measure.real, Real.volume_Icc, smul_eq_mul]

private theorem constant_moment {T : ℝ → ℂ} (hT : Continuous T)
    {m : ℕ} {B : ℝ} (hB : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖T x‖ ≤ B) :
    (∫ x in Set.Icc (0 : ℝ) 1, ‖T x‖^m) ≤ B^m := by
  have hf : IntegrableOn (fun x => ‖T x‖^m) (Set.Icc (0 : ℝ) 1) :=
    (hT.norm.pow _).continuousOn.integrableOn_compact isCompact_Icc
  have hc : IntegrableOn (fun _ : ℝ => B^m) (Set.Icc (0 : ℝ) 1) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have H := setIntegral_mono_on hf hc measurableSet_Icc
    (fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hB x hx) m)
  rwa [integral_const01] at H

private theorem remainder_budget {d m : ℕ} {Y E η : ℝ}
    (hY : 1 ≤ Y) (hmd : d ≤ m) (hE : 0 ≤ E) (hηm : (d : ℝ) ≤ η * (m : ℝ)) :
    (2 * E * Y ^ (1-η))^m ≤ (2 * E)^m * Y^(m-d) := by
  have H := KcNearPointMomentBudget.major_remainder_power_budget
    (d := (d : ℝ)) (m := (m : ℝ)) (width := (d : ℝ)) (eta := η) hY
    (by simpa only [mul_comm] using hηm)
  rw [sub_self, Real.rpow_zero, one_mul, Real.rpow_natCast, ← Nat.cast_sub hmd, Real.rpow_natCast] at H
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left H (by positivity)

theorem moment_of_envelopes {ι : Type*}
    {d m : ℕ} (hm2 : 2 ≤ m) (hmd : d ≤ m)
    {Y A E κ η : ℝ} (hY : 1 ≤ Y) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hκm : 3 ≤ κ * (m : ℝ)) (hηm : (d : ℝ) ≤ η * (m : ℝ))
    (Q : ℕ) (S : ℕ → Finset ι) (c l u : ℕ → ι → ℝ)
    (hcard : ∀ q ∈ Finset.Icc 1 Q, (S q).card ≤ q+1)
    (hlen : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ S q, l q a ≤ u q a)
    {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ Set.Icc (0 : ℝ) 1)
    {T : ℝ → ℂ} (hT : Continuous T)
    (hcover : ∀ x ∈ U, ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ S q,
      x ∈ Set.Icc (l q a) (u q a) ∧
      ‖T x‖ ≤ A*Y*(q : ℝ)^(-κ)/(1+Y^d*|x-c q a|)+E*Y^(1-η))
    (hminor : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ∉ U → ‖T x‖ ≤ E*Y^(1-η)) :
    (∫ x in Set.Icc (0 : ℝ) 1, ‖T x‖^m) ≤
      ((2*A)^m * (4*KcNearPointArcEnvelope.denominatorMass) + (2*E)^m) * Y^(m-d) := by
  let F : ℝ → ℝ := fun x => ‖T x‖^m
  let L : ℝ := (2*E*Y^(1-η))^m
  let g : ℝ → ℝ := fun x => max (F x - L) 0
  let D : ℝ := (2*A*Y)^m
  let I : Set ℝ := Set.Icc 0 1
  have hI : MeasurableSet I := measurableSet_Icc
  have hYn := (zero_le_one : (0 : ℝ) ≤ 1).trans hY
  have hYp := (zero_lt_one : (0 : ℝ) < 1).trans_le hY
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hF : Continuous F := hT.norm.pow _
  have hg : Continuous g := (hF.sub continuous_const).max continuous_const
  have hFI : IntegrableOn F I := hF.continuousOn.integrableOn_compact isCompact_Icc
  have hgI : IntegrableOn g I := hg.continuousOn.integrableOn_compact isCompact_Icc
  have hgi : Integrable (U.indicator g) := (hgI.mono_set hUI).integrable_indicator hU
  have hgiI : IntegrableOn (U.indicator g) I := hgi.integrableOn
  have hLi : IntegrableOn (fun _ : ℝ => L) I :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have hgcover : ∀ x ∈ U, ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ S q, x ∈ Set.Icc (l q a) (u q a) ∧
      g x ≤ D * (q : ℝ)^(-(κ*(m : ℝ))) * KcNearPointArcEnvelope.kernel (Y^d) (c q a) x := by
    intro x hx
    obtain ⟨q,hq,a,ha,hxa,hmain⟩ := hcover x hx
    refine ⟨q,hq,a,ha,hxa,?_⟩
    have Hz := residual_le m (norm_nonneg (T x))
      (show 0 ≤ A*Y*(q : ℝ)^(-κ)/(1+Y^d*|x-c q a|) by positivity)
      (show 0 ≤ E*Y^(1-η) by positivity) hmain
    have Henv := envelope_pow (d := d) (m := m) (q := q) (κ := κ) (c := c q a) (x := x)
      hYn hA hm2
    dsimp only [g, F, L, D]
    rw [mul_assoc 2 E]
    exact Hz.trans Henv
  have hcoverInt := KcNearPointArcEnvelope.measurable_arc_cover_le (pow_pos hYp d) hκm hD
    Q S c l u hcard hlen hU (hgI.mono_set hUI) hgcover
  have hgIJ : (∫ x in I, U.indicator g x) = ∫ x in U, g x := by
    rw [← MeasureTheory.integral_indicator hI]
    have hrepr : I.indicator (U.indicator g) = U.indicator g := by
      ext x
      by_cases hx : x ∈ U
      · have hxI : x ∈ I := hUI hx
        rw [Set.indicator_of_mem hxI]
      · by_cases hxI : x ∈ I <;> simp [Set.indicator_of_notMem hx, hxI]
    rw [hrepr, MeasureTheory.integral_indicator hU]
  have hdom : ∀ x ∈ I, F x ≤ U.indicator g x + L := by
    intro x hx
    by_cases hu : x ∈ U
    · rw [Set.indicator_of_mem hu]
      have hh : F x-L ≤ g x := le_max_left _ _
      linarith
    · rw [Set.indicator_of_notMem hu, zero_add]
      have hm := hminor x hx hu
      have hE' : 0 ≤ E*Y^(1-η) := by positivity
      have hh : ‖T x‖ ≤ 2*E*Y^(1-η) := by nlinarith only [hm,hE']
      exact pow_le_pow_left₀ (norm_nonneg _) hh m
  have H := setIntegral_mono_on hFI (hgiI.add hLi) hI hdom
  simp only [Pi.add_apply] at H
  rw [MeasureTheory.integral_add hgiI hLi, hgIJ, integral_const01] at H
  have hYpow : Y^m = Y^(m-d) * Y^d := by rw [← pow_add, Nat.sub_add_cancel hmd]
  have hmain :
      D * (4*KcNearPointArcEnvelope.denominatorMass / Y^d) =
        (2*A)^m * (4*KcNearPointArcEnvelope.denominatorMass) * Y^(m-d) := by
    dsimp [D]
    rw [mul_pow, hYpow]
    field_simp [pow_ne_zero d hYp.ne']
    <;> ring
  rw [hmain] at hcoverInt
  have hL : L ≤ (2*E)^m * Y^(m-d) := remainder_budget hY hmd hE hηm
  calc
    _ ≤ (∫ x in U, g x) + L := H
    _ ≤ (2*A)^m * (4*KcNearPointArcEnvelope.denominatorMass) * Y^(m-d) +
        (2*E)^m * Y^(m-d) := add_le_add hcoverInt hL
    _ = _ := by ring

theorem moment_of_separate_envelopes {ι : Type*}
    {d m : ℕ} (hm2 : 2 ≤ m) (hmd : d ≤ m)
    {Y A E₀ E₁ κ η₀ η₁ : ℝ} (hY : 1 ≤ Y) (hA : 0 ≤ A)
    (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁)
    (hκm : 3 ≤ κ * (m : ℝ)) (hηm : (d : ℝ) ≤ min η₀ η₁ * (m : ℝ))
    (Q : ℕ) (S : ℕ → Finset ι) (c l u : ℕ → ι → ℝ)
    (hcard : ∀ q ∈ Finset.Icc 1 Q, (S q).card ≤ q+1)
    (hlen : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ S q, l q a ≤ u q a)
    {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ Set.Icc (0 : ℝ) 1)
    {T : ℝ → ℂ} (hT : Continuous T)
    (hcover : ∀ x ∈ U, ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ S q,
      x ∈ Set.Icc (l q a) (u q a) ∧
      ‖T x‖ ≤ A*Y*(q : ℝ)^(-κ)/(1+Y^d*|x-c q a|)+E₀*Y^(1-η₀))
    (hminor : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ∉ U → ‖T x‖ ≤ E₁*Y^(1-η₁)) :
    (∫ x in Set.Icc (0 : ℝ) 1, ‖T x‖^m) ≤
      ((2*A)^m * (4*KcNearPointArcEnvelope.denominatorMass) + (2*max E₀ E₁)^m) * Y^(m-d) := by
  let E := max E₀ E₁
  let η := min η₀ η₁
  have hE : 0 ≤ E := hE₀.trans (le_max_left _ _)
  have hcmp {B θ : ℝ} (hB : B ≤ E) (hθ : η ≤ θ) : B*Y^(1-θ) ≤ E*Y^(1-η) := by
    have hpow := Real.rpow_le_rpow_of_exponent_le hY
      (show 1-θ ≤ 1-η by linarith)
    exact mul_le_mul hB hpow (by positivity) hE
  have hMaj := hcmp (le_max_left E₀ E₁) (min_le_left η₀ η₁)
  have hMin := hcmp (le_max_right E₀ E₁) (min_le_right η₀ η₁)
  refine moment_of_envelopes hm2 hmd hY hA hE hκm hηm Q S c l u hcard hlen
    hU hUI hT ?_ ?_
  · intro x hx
    obtain ⟨q,hq,a,ha,hxa,H⟩ := hcover x hx
    exact ⟨q,hq,a,ha,hxa,H.trans (add_le_add le_rfl hMaj)⟩
  · intro x hx hxU
    exact (hminor x hx hxU).trans hMin

theorem extend_small_y {d m : ℕ} (_hmd : d ≤ m)
    {Y₀ C B : ℝ} (_hY₀ : 1 ≤ Y₀) (hC : 0 ≤ C)
    {T : ℝ → ℝ → ℂ} (hT : ∀ Y, Continuous (T Y))
    (hbig : ∀ Y, Y₀ ≤ Y → (∫ x in Set.Icc (0 : ℝ) 1, ‖T Y x‖^m) ≤ C*Y^(m-d))
    (hsmall : ∀ Y, 1 ≤ Y → Y ≤ Y₀ → ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖T Y x‖ ≤ B) :
    ∀ Y, 1 ≤ Y →
      (∫ x in Set.Icc (0 : ℝ) 1, ‖T Y x‖^m) ≤ max C (B^m)*Y^(m-d) := by
  intro Y hY
  by_cases h : Y₀ ≤ Y
  · exact (hbig Y h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hpow : 1 ≤ Y^(m-d) := one_le_pow₀ hY
    have hmax : 0 ≤ max C (B^m) := hC.trans (le_max_left _ _)
    exact (constant_moment (hT Y) (hsmall Y hY (le_of_not_ge h))).trans
      ((le_max_right _ _).trans (le_mul_of_one_le_right hmax hpow))

theorem interval01_eq (f : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..1, f x) = ∫ x in Set.Icc (0 : ℝ) 1, f x := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]

theorem choose_moment (d : ℕ) {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ) :
    ∃ s : ℕ, 2 ≤ s ∧ d ≤ s ∧ (d : ℝ) ≤ η * ((2*s : ℕ) : ℝ) ∧
      3 ≤ κ * ((2*s : ℕ) : ℝ) := by
  obtain ⟨s,hs,hsd,_,hwidth,hkap⟩ := KcNearPointMomentBudget.choose_high_even_moment
    (eta := η) (eps := 0) (k := 2*(d : ℝ)) (width := (d : ℝ)) (kap := κ)
    hη (by positivity) hκ
  have hsdr : (d : ℝ) ≤ (s : ℝ) := by linarith
  refine ⟨s, hs, by exact_mod_cast hsdr, ?_, ?_⟩
  · simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_comm] using hwidth
  · simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_comm] using hkap.le

end KcNearPointMomentCombine
