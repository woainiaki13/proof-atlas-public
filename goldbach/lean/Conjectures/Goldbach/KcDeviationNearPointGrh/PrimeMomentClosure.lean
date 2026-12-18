import Conjectures.Goldbach.KcDeviationNearPointGrh.MinorArcBound
import Conjectures.Goldbach.KcDeviationNearPointGrh.MomentCombine
import Conjectures.Goldbach.KcDeviationNearPointGrh.SelbergWeightedMajorant

namespace KcNearPrimeMoment

open Finset MeasureTheory KcNearMinor KcNearDenominator KcNearConcreteSelberg
open scoped BigOperators

private def numerators (q : ℕ) : Finset ℕ := (Icc 0 q).filter (Nat.Coprime · q)

noncomputable def boxWidth (d : ℕ) (Y : ℝ) : ℝ := 2 * Y^(kappa d/2-d)

private noncomputable def lower (d : ℕ) (Y : ℝ) (q a : ℕ) : ℝ :=
  (a:ℝ)/q - boxWidth d Y / q

private noncomputable def upper (d : ℕ) (Y : ℝ) (q a : ℕ) : ℝ :=
  (a:ℝ)/q + boxWidth d Y / q

noncomputable def majorSet (d : ℕ) (Y : ℝ) : Set ℝ :=
  Set.Icc 0 1 ∩
    ⋃ q ∈ (↑(Icc 1 ⌊Y^(kappa d)⌋₊) : Set ℕ),
      ⋃ a ∈ (↑(numerators q) : Set ℕ), Set.Icc (lower d Y q a) (upper d Y q a)

private theorem measurable_major (d : ℕ) (Y : ℝ) : MeasurableSet (majorSet d Y) :=
  measurableSet_Icc.inter
    (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Icc)

theorem cutoff_growth (d : ℕ) (hd : 2 ≤ d) :
    ∃ L : ℝ, 4 ≤ L ∧ ∀ Y : ℝ, L ≤ Y → 4 ≤ Y^(rho d) := by
  have hd' : 0 < (d:ℝ) := by
    have h : 0 < d := by omega
    exact_mod_cast h
  have hρ : 0 < rho d := by unfold rho kappa; positivity
  refine ⟨max 4 (4^(1/rho d)),le_max_left _ _,?_⟩
  intro Y hy
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 4) _)
    ((le_max_right _ _).trans hy) hρ.le
  rwa [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 4), one_div_mul_cancel hρ.ne', Real.rpow_one] at h


private theorem cutoff_bounds (d : ℕ) (hd : 2 ≤ d) {Y : ℝ} (hY : 1 ≤ Y) :
    1 ≤ ⌊Y^(rho d)⌋₊ ∧ (⌊Y^(rho d)⌋₊ : ℝ) ≤ Y := by
  have hy0 : 0 ≤ Y := by linarith
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd' : 0 < (d:ℝ) := by linarith
  have hk : 0 ≤ kappa d := by unfold kappa; positivity
  have hk1 : kappa d ≤ 1 := by
    unfold kappa
    apply (div_le_iff₀ (by positivity : (0:ℝ)<100*(d:ℝ))).mpr
    linarith
  have hp : (1:ℝ) ≤ 2^(d+8) := one_le_pow₀ (by norm_num)
  have hden : 1 ≤ (2:ℝ)^(d+8)*(d:ℝ) := by
    have h := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg d)
    linarith
  have hr : 0 ≤ rho d := by unfold rho; positivity
  have hr1 : rho d ≤ 1 := by
    unfold rho
    apply (div_le_iff₀ (by linarith : (0:ℝ)<2^(d+8)*(d:ℝ))).mpr
    linarith
  constructor
  · exact Nat.floor_pos.mpr (Real.one_le_rpow hY hr)
  · calc
      _ ≤ Y^(rho d) := Nat.floor_le (Real.rpow_nonneg hy0 _)
      _ ≤ Y^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hY hr1
      _ = _ := Real.rpow_one _

private theorem width_lt_one (d : ℕ) (hd : 2 ≤ d) {Y : ℝ} (hY : 4 ≤ Y) :
    boxWidth d Y < 1 := by
  have hy0 : 0 < Y := by linarith
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hk1 : kappa d ≤ 1 := by
    unfold kappa
    apply (div_le_iff₀ (by positivity : (0:ℝ)<100*(d:ℝ))).mpr
    linarith
  unfold boxWidth
  have he : Y^(kappa d/2-(d:ℝ)) ≤ Y^(-1:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [Real.rpow_neg_one] at he
  have hinv : Y⁻¹ ≤ (4:ℝ)⁻¹ := inv_anti₀ (by norm_num) hY
  linarith

private theorem eq_fraction (t : ℚ) (α : ℝ) :
    (t.den:ℝ)*(α-(t:ℝ)) = (t.den:ℝ)*α-t.num := by
  have hp : 0 < (t.den:ℝ) := Nat.cast_pos.mpr t.pos
  rw [Rat.cast_def]
  field_simp <;> ring

private theorem num_bounds_of_box {Y α : ℝ} {d : ℕ} (hw : boxWidth d Y < 1)
    (hα : α ∈ Set.Icc (0:ℝ) 1) (t : ℚ) (ha : |(t.den:ℝ)*α-t.num| ≤ boxWidth d Y) :
    0 ≤ t.num ∧ t.num ≤ (t.den:ℤ) := by
  have hb₁ : 0 ≤ (t.den:ℝ)*α := by have := hα.1; positivity
  have hb₂ : (t.den:ℝ)*α ≤ t.den := mul_le_of_le_one_right (by positivity) hα.2
  obtain ⟨hlo,hhi⟩ := abs_le.mp ha
  have hnum₁ : (-1:ℝ) < (t.num:ℝ) := by linarith
  have hnum₂ : (t.num:ℝ) < (t.den:ℝ)+1 := by linarith
  constructor
  · have h : (-1:ℤ) < t.num := by exact_mod_cast hnum₁
    omega
  · have h : t.num < (t.den:ℤ)+1 := by exact_mod_cast hnum₂
    omega

private theorem box_to_interval {d q a : ℕ} {Y α : ℝ} (hq : 0 < q) :
    α ∈ Set.Icc (lower d Y q a) (upper d Y q a) ↔
      |(q:ℝ)*α-(a:ℝ)| ≤ boxWidth d Y := by
  have hqr : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  rw [abs_le]
  change (a:ℝ)/q-boxWidth d Y/q ≤ α ∧ α ≤ (a:ℝ)/q+boxWidth d Y/q ↔ _
  rw [← sub_div, ← add_div, div_le_iff₀ hqr, le_div_iff₀ hqr]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

private theorem outside_major_is_minor (d : ℕ) (hd : 2 ≤ d) {Y α : ℝ} (hY : 4 ≤ Y)
    (hα : α ∈ Set.Icc (0:ℝ) 1) (hU : α ∉ majorSet d Y) :
    offRationalBoxes α (Y^(kappa d)) (boxWidth d Y) := by
  classical
  apply offRationalBoxes_iff_reduced.mpr
  intro t ht
  by_contra! hb
  obtain ⟨hn,hn'⟩ := num_bounds_of_box (width_lt_one d hd hY) hα t hb
  have ht' : t.den ≤ ⌊Y^(kappa d)⌋₊ :=
    (Nat.le_floor_iff (Real.rpow_nonneg (by linarith) _)).mpr ht
  have hnat : ((t.num.natAbs : ℕ) : ℤ) = t.num := Int.natAbs_of_nonneg hn
  have hnat' : (t.num.natAbs:ℝ) = (t.num:ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (fun n : ℤ => (n:ℝ)) hnat
  have hab : t.num.natAbs ≤ t.den := by
    exact_mod_cast (show (t.num.natAbs:ℤ) ≤ (t.den:ℤ) by rw [hnat]; exact hn')
  apply hU
  refine ⟨hα,?_⟩
  simp only [Set.mem_iUnion]
  refine ⟨t.den,mem_Icc.mpr ⟨t.pos,ht'⟩,t.num.natAbs,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hab⟩,t.reduced⟩,?_⟩
  apply (box_to_interval t.pos).mpr
  simpa only [hnat'] using hb

theorem haar_eq_unit_interval (f : AddCircle (1:ℝ) → ℝ) :
    (∫ x, f x ∂AddCircle.haarAddCircle) =
      ∫ x in Set.Icc (0:ℝ) 1, f (x : AddCircle (1:ℝ)) := by
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  simpa only [zero_add] using (AddCircle.integral_preimage 1 0 f).symm

private theorem continuous_signal (Y : ℝ) (B d : ℕ) :
    Continuous (fun α : ℝ => signal Y B d (α : AddCircle (1:ℝ))) := by
  let g (n : ℕ) (x : ℝ) : ℂ :=
    ((Real.log (2*Y)*(∑ i ∈ (Icc 1 B).filter (fun i => i ∣ n), lam B i)^2 : ℝ) : ℂ) *
      fourier (2*(n:ℤ)^d) (x : AddCircle (1:ℝ))
  have hg (n : ℕ) : Continuous (g n) :=
    continuous_const.mul ((fourier (2*(n:ℤ)^d)).continuous.comp (AddCircle.continuous_mk' 1))
  change Continuous (fun x : ℝ => ∑ n ∈ shell Y, g n x)
  generalize shell Y = S
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (continuous_const : Continuous (fun _ : ℝ => (0:ℂ)))
  | @insert n S hn ih =>
    simp only [Finset.sum_insert hn]
    exact (hg n).add ih

def RationalMajorBound (d : ℕ) (Ystart A E δ : ℝ) : Prop :=
  ∀ (Y α : ℝ) (t : ℚ), Ystart ≤ Y → α ∈ Set.Icc (0:ℝ) 1 →
    0 ≤ t.num → t.num ≤ (t.den:ℤ) → (t.den:ℝ) ≤ Y^(kappa d) →
    |(t.den:ℝ)*α-t.num| ≤ boxWidth d Y →
    ‖signal Y ⌊Y^(rho d)⌋₊ d (α : AddCircle (1:ℝ))‖ ≤
      A*Y*(t.den:ℝ)^(-δ)/(1+Y^d*|α-(t:ℝ)|)+E*Y^(1-saving d/2)

theorem signal_moment_of_rational_major (d : ℕ) (hd : 2 ≤ d) {Ystart A E δ : ℝ}
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hδ : 0 < δ)
    (hmajor : RationalMajorBound d Ystart A E δ) :
    ∃ (s : ℕ) (Y₀ C : ℝ), 2 ≤ s ∧ d ≤ s ∧ 4 ≤ Y₀ ∧ 0 < C ∧
      ∀ Y : ℝ, Y₀ ≤ Y →
        (∫ x : AddCircle (1:ℝ), ‖signal Y ⌊Y^(rho d)⌋₊ d x‖^(2*s)
          ∂AddCircle.haarAddCircle) ≤ C*Y^((2*s:ℕ)-d) := by
  classical
  have hη : 0 < saving d/2 := by linarith [(saving_bounds d hd).1]
  obtain ⟨s,hs,hsd,hmain,hden⟩ := KcNearPointMomentCombine.choose_moment d hη hδ
  obtain ⟨Ymin,Emin,hYmin,hEmin,hmin⟩ := real_selberg_signal_floor_minor d hd
  let Y₀ := max Ystart Ymin
  let C₀ := (2*A)^(2*s)*(4*KcNearPointArcEnvelope.denominatorMass)+(2*max E Emin)^(2*s)
  have hC₀ : 0 ≤ C₀ := by
    have := KcNearPointArcEnvelope.denominatorMass_nonneg
    dsimp [C₀]
    positivity
  refine ⟨s,Y₀,C₀+1,hs,hsd,hYmin.trans (le_max_right _ _),by linarith,?_⟩
  intro Y hy
  have hYu : Ymin ≤ Y := (le_max_right _ _).trans hy
  have hYstart : Ystart ≤ Y := (le_max_left _ _).trans hy
  have hY4 : 4 ≤ Y := hYmin.trans hYu
  have hY1 : 1 ≤ Y := by linarith
  have hY0 : 0 ≤ Y := by linarith
  let B := ⌊Y^(rho d)⌋₊
  obtain ⟨hB,hBY⟩ := cutoff_bounds d hd hY1
  let T := fun x : ℝ => signal Y B d (x : AddCircle (1:ℝ))
  let qmax := ⌊Y^(kappa d)⌋₊
  have hQ : (qmax:ℝ) ≤ Y^(kappa d) := Nat.floor_le (Real.rpow_nonneg hY0 _)
  have hM2 : 2 ≤ 2*s := by omega
  have hMd : d ≤ 2*s := by omega
  have hm := KcNearPointMomentCombine.moment_of_separate_envelopes
    (d := d) (m := 2*s) (Y := Y) (A := A) (E₀ := E) (E₁ := Emin) (κ := δ)
    (η₀ := saving d/2) (η₁ := saving d/2) hM2 hMd hY1 hA hE hEmin.le hden
    (by simpa only [min_self] using hmain) qmax numerators (fun q a => (a:ℝ)/q)
    (lower d Y) (upper d Y)
    (by
      intro q hq
      have hc := Finset.card_filter_le (s := Icc 0 q) (Nat.Coprime · q)
      simpa [numerators,Nat.card_Icc] using hc)
    (by
      intro q hq a ha
      have hw : 0 ≤ boxWidth d Y := by unfold boxWidth; positivity
      have hq' : 0 ≤ boxWidth d Y / (q:ℝ) := by positivity
      dsimp [lower,upper]
      linarith)
    (U := majorSet d Y) (measurable_major d Y) Set.inter_subset_left (T := T)
    (continuous_signal Y B d)
    (by
      intro x hx
      obtain ⟨hxI,hx⟩ := hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨q,hq,a,ha,hxq⟩ := hx
      have hqpos : 0 < q := (mem_Icc.mp hq).1
      have hqmax : q ≤ qmax := (mem_Icc.mp hq).2
      obtain ⟨haq,hac⟩ := mem_filter.mp ha
      have hale : a ≤ q := (mem_Icc.mp haq).2
      let t : ℚ := ⟨(a:ℤ),q,hqpos.ne',by simpa using hac⟩
      have hta : t.num = (a:ℤ) := rfl
      have htq : t.den = q := rfl
      have htr : (t:ℝ) = (a:ℝ)/q := by rw [Rat.cast_def,hta,htq]; push_cast; rfl
      have htbox : |(t.den:ℝ)*x-t.num| ≤ boxWidth d Y := by
        rw [htq,hta]
        push_cast
        exact (box_to_interval hqpos).mp hxq
      have hqY : (t.den:ℝ) ≤ Y^(kappa d) := by
        rw [htq]
        exact (Nat.cast_le.mpr hqmax).trans hQ
      have H := hmajor Y x t hYstart hxI (by rw [hta]; positivity)
        (by rw [hta,htq]; exact_mod_cast hale) hqY htbox
      rw [htq,htr] at H
      exact ⟨q,hq,a,ha,hxq,H⟩)
    (by
      intro x hI hnot
      have hbox := outside_major_is_minor d hd hY4 hI hnot
      have H := hmin Y x (lam B) hYu (fun i hi => lambda_abs B i hB) hbox
      exact H)
  rw [haar_eq_unit_interval]
  calc
    _ ≤ C₀*Y^((2*s:ℕ)-d) := hm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem r75_of_rational_major (d : ℕ) (hd : 2 ≤ d) {Ystart A E δ : ℝ}
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hδ : 0 < δ)
    (hmajor : RationalMajorBound d Ystart A E δ) :
    ∃ (s : ℕ) (Y₀ C : ℝ), 2 ≤ s ∧ d ≤ s ∧ 4 ≤ Y₀ ∧ 0 < C ∧
      ∀ (Y : ℝ), Y₀ ≤ Y → ∀ ph : ℕ → ℂ,
        (∀ r ∈ (shell Y).filter Nat.Prime, ‖ph r‖ ≤ 1) →
        (∫ x : AddCircle (1:ℝ), ‖∑ r ∈ (shell Y).filter Nat.Prime,
          (ph r*(Real.log r:ℝ))*fourier (2*(r:ℤ)^d) x‖^(2*s)
          ∂AddCircle.haarAddCircle) ≤ C*Y^((2*s:ℕ)-d) := by
  obtain ⟨s,Y₀,C,hs,hsd,h₀,hC,H⟩ := signal_moment_of_rational_major d hd hA hE hδ hmajor
  refine ⟨s,Y₀,C,hs,hsd,h₀,hC,?_⟩
  intro Y hy
  obtain ⟨hB,hBY⟩ := cutoff_bounds d hd (by linarith [h₀.trans hy] : 1 ≤ Y)
  exact r75_of_signal Y ⌊Y^(rho d)⌋₊ d s hB hBY C (H Y hy)

end KcNearPrimeMoment
