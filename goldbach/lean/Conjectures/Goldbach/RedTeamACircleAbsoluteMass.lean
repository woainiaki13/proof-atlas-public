import Mathlib
import Main
import Conjectures.Goldbach.ContinuousParseval
import Conjectures.Goldbach.ArcDisjoint
import Conjectures.Goldbach.GrhWindowsMajorPhase
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.RamanujanCoprimeMoebius

/-!
The two constant widths bound every admissible mask by monotonicity. On their
disjoint rational arcs the prime sum has the GRH approximation with coefficient
μ(q)/φ(q). Parseval and the kernel tail give the main mass n log Q up to O(n).
Squarefree denominators in the outer half supply a widening gain of at least
n/(768π²) after the uniform error estimate.
-/

namespace RedMassGeometry

open MeasureTheory Set Finset
open scoped BigOperators Interval

noncomputable section

def rad (n Q q : ℕ) (s : ℝ) : ℝ := s * Q / ((q : ℝ) * n)
def ctr (q a : ℕ) : ℝ := (a : ℝ) / q
def nums (q : ℕ) := (range q).filter (fun a => a.Coprime q)
def fullNums (q : ℕ) := (range (q+1)).filter (fun a => a.Coprime q)
def arc (n Q q a : ℕ) (s : ℝ) :=
  Icc (ctr q a - rad n Q q s) (ctr q a + rad n Q q s)
def mask (n Q : ℕ) (r : ℕ → ℕ → ℝ) := {t : ℝ | ∃ q a : ℕ,
  1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧ |t - ctr q a| ≤ rad n Q q (r q a)}
def mass (f : ℝ → ℝ) (n Q : ℕ) (r : ℕ → ℕ → ℝ) :=
  ∫ t in (0:ℝ)..1, (mask n Q r).indicator f t
def row (f : ℝ → ℝ) (n Q q : ℕ) (s : ℝ) :=
  ∑ a ∈ nums q, ∫ t in -(rad n Q q s)..rad n Q q s, f (ctr q a + t)

lemma mem_arc {n Q q a : ℕ} {s t : ℝ} :
    t ∈ arc n Q q a s ↔ |t - ctr q a| ≤ rad n Q q s := by
  rw [abs_le]; change (_ ≤ _ ∧ _ ≤ _) ↔ _
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

lemma mask_union (n Q : ℕ) (r : ℕ → ℕ → ℝ) :
    mask n Q r = ⋃ q ∈ Finset.Icc 1 Q, ⋃ a ∈ fullNums q, arc n Q q a (r q a) := by
  ext t
  simp only [mask, mem_ofPred_eq, mem_iUnion, Finset.mem_Icc, fullNums, mem_filter,
    Finset.mem_range, Nat.lt_succ_iff, mem_arc]
  aesop

lemma mask_meas (n Q : ℕ) (r : ℕ → ℕ → ℝ) : MeasurableSet (mask n Q r) := by
  rw [mask_union]
  exact Finset.measurableSet_biUnion _ fun q _ =>
    Finset.measurableSet_biUnion _ fun a _ => measurableSet_Icc

lemma mono_mass {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t) (n Q : ℕ)
    {r v : ℕ → ℕ → ℝ} (hrv : ∀ q a, r q a ≤ v q a) :
    mass f n Q r ≤ mass f n Q v := by
  have hint (u : ℕ → ℕ → ℝ) : IntervalIntegrable ((mask n Q u).indicator f) volume 0 1 := by
    have h := hf.intervalIntegrable (μ := volume) 0 1
    exact ⟨h.1.indicator (mask_meas ..), h.2.indicator (mask_meas ..)⟩
  apply intervalIntegral.integral_mono_on zero_le_one (hint _) (hint _)
  intro t _
  by_cases ht : t ∈ mask n Q r
  · have hv : t ∈ mask n Q v := by
      obtain ⟨q,a,hq,hQ,ha,hc,ht'⟩ := ht
      exact ⟨q,a,hq,hQ,ha,hc,ht'.trans (by unfold rad; gcongr; apply hrv)⟩
    simp [ht,hv]
  · simpa [ht] using Set.indicator_nonneg (fun _ _ => hf0 _) t

lemma fraction_unique {q d a b : ℕ} (hd : 0 < d) (ha : a.Coprime q)
    (hb : b.Coprime d) (h : a*d = b*q) : q = d ∧ a = b := by
  have h₁ : q ∣ a*d := ⟨b, by linarith⟩
  have h₂ : d ∣ b*q := ⟨a, by linarith⟩
  have hqd := Nat.dvd_antisymm (ha.symm.dvd_of_dvd_mul_left h₁)
    (hb.symm.dvd_of_dvd_mul_left h₂)
  subst q
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hd h⟩

lemma apart {n Q q d a b : ℕ} {s : ℝ} (hn : 2*(2*Q)^2 < n) (hs : s ≤ 2)
    (hq : q ∈ Finset.Icc 1 Q) (hd : d ∈ Finset.Icc 1 Q)
    (ha : a.Coprime q) (hb : b.Coprime d) (hne : ¬ (q = d ∧ a = b)) :
    Disjoint (arc n Q q a s) (arc n Q d b s) := by
  rw [Set.disjoint_left]
  intro t ht hu
  have widen (q a : ℕ) (h : t ∈ arc n Q q a s) :
      |t - (a:ℝ)/q| ≤ ((2*Q:ℕ):ℝ) / ((q:ℝ)*n) := by
    apply (mem_arc.mp h).trans
    unfold rad
    push_cast
    gcongr
  have h := Conjectures.Goldbach.ArcDisjoint a b q d (2*Q) n t
    (Finset.mem_Icc.mp hq).1 (Finset.mem_Icc.mp hd).1
    (by have := (Finset.mem_Icc.mp hq).2; omega)
    (by have := (Finset.mem_Icc.mp hd).2; omega) hn
    (fun h => hne (fraction_unique (Finset.mem_Icc.mp hd).1 ha hb h)) (widen q a ht)
  exact (not_lt_of_ge (widen d b hu)) h

def clip (n Q q a : ℕ) (s : ℝ) := (Icc 0 1 : Set ℝ) ∩ arc n Q q a s

lemma sum_clip (f : ℝ → ℝ) (hf : Continuous f) {n Q : ℕ} {s : ℝ}
    (hn : 2*(2*Q)^2 < n) (hs : s ≤ 2) :
    mass f n Q (fun _ _ => s) = ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ fullNums q,
      ∫ t in clip n Q q a s, f t := by
  let U (q : ℕ) := ⋃ a ∈ fullNums q, clip n Q q a s
  have hm (q a : ℕ) : MeasurableSet (clip n Q q a s) :=
    measurableSet_Icc.inter measurableSet_Icc
  have hU (q : ℕ) : MeasurableSet (U q) := Finset.measurableSet_biUnion _ fun a _ => hm q a
  have hsub (q : ℕ) : U q ⊆ Icc 0 1 := by
    intro t ht
    obtain ⟨a,ha,ht⟩ := mem_iUnion₂.mp ht
    exact ht.1
  have hdis {q d a b : ℕ} (hq : q ∈ Finset.Icc 1 Q) (hd : d ∈ Finset.Icc 1 Q)
      (ha : a ∈ fullNums q) (hb : b ∈ fullNums d) (hne : ¬ (q = d ∧ a = b)) :
      Disjoint (clip n Q q a s) (clip n Q d b s) :=
    (apart hn hs hq hd (mem_filter.mp ha).2 (mem_filter.mp hb).2 hne).mono
      inter_subset_right inter_subset_right
  unfold mass
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc, setIntegral_indicator (mask_meas ..), mask_union]
  have he : Icc (0:ℝ) 1 ∩ (⋃ q ∈ Finset.Icc 1 Q, ⋃ a ∈ fullNums q, arc n Q q a s) =
      ⋃ q ∈ Finset.Icc 1 Q, U q := by simp [U, clip, inter_iUnion]
  rw [he, integral_biUnion_finset _ (fun q _ => hU q) _ (fun q _ =>
    (hf.integrableOn_Icc).mono_set (hsub q))]
  · apply Finset.sum_congr rfl
    intro q hq
    apply integral_biUnion_finset _ (fun a _ => hm q a)
    · intro a ha b hb hab
      exact hdis hq hq ha hb (fun h => hab h.2)
    · exact fun a _ => hf.integrableOn_Icc.mono_set inter_subset_left
  · intro q hq d hd hqd
    apply Set.disjoint_iUnion_left.mpr
    intro a
    apply Set.disjoint_iUnion_left.mpr
    intro ha
    apply Set.disjoint_iUnion_right.mpr
    intro b
    apply Set.disjoint_iUnion_right.mpr
    intro hb
    exact hdis hq hd ha hb (fun h => hqd h.1)

lemma num_card (q : ℕ) : (nums q).card = q.totient := by
  rw [Nat.totient_eq_card_coprime]
  simp only [nums, Nat.coprime_comm]

lemma fullNums_eq {q : ℕ} (hq : 1 < q) : fullNums q = nums q := by
  ext a
  simp only [fullNums, nums, mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · intro ⟨ha,hc⟩
    refine ⟨lt_of_le_of_ne ha ?_, hc⟩
    rintro rfl
    simp_all
  · exact fun h => ⟨h.1.le,h.2⟩

lemma rad_bounds {n Q q : ℕ} {s : ℝ} (hn : 2*(2*Q)^2 < n) (hQ : 1 ≤ Q)
    (hq : 0 < q) (hs : 0 ≤ s) (hs' : s ≤ 2) :
    0 ≤ rad n Q q s ∧ rad n Q q s ≤ 1 / (q:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have h : 2*Q ≤ n := by nlinarith [Nat.one_le_pow 2 (2*Q) (by omega)]
  constructor
  · unfold rad; positivity
  · unfold rad
    apply (div_le_iff₀ (mul_pos hq' hn')).2
    calc
      _ ≤ 2 * (Q:ℝ) := by gcongr
      _ ≤ (n:ℝ) := by exact_mod_cast h
      _ = _ := by field_simp

lemma clip_interior {n Q q a : ℕ} {s : ℝ} (hq : 1 < q) (ha : a ∈ nums q)
    (hB : rad n Q q s ≤ 1 / (q:ℝ)) :
    clip n Q q a s = arc n Q q a s := by
  apply inter_eq_self_of_subset_right
  have ha' := Finset.mem_range.mp (mem_filter.mp ha).1
  have hap : 0 < a := by
    by_contra! hn
    have : a = 0 := by omega
    have hc := (mem_filter.mp ha).2
    simp_all [nums]
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hlo : 1 / (q:ℝ) ≤ ctr q a := by
    apply div_le_div_of_nonneg_right _ hq'.le
    exact_mod_cast hap
  have hhi : ctr q a + 1 / (q:ℝ) ≤ 1 := by
    rw [ctr, ← add_div, div_le_one hq']
    exact_mod_cast ha'
  rintro t ⟨hl,hu⟩
  exact ⟨by linarith, by linarith⟩

lemma clip_row (f : ℝ → ℝ) (hf : Continuous f) (hp : Function.Periodic f 1)
    {n Q q : ℕ} {s : ℝ} (hn : 2*(2*Q)^2 < n) (hq : q ∈ Finset.Icc 1 Q)
    (hs : 0 ≤ s) (hs' : s ≤ 2) :
    (∑ a ∈ fullNums q, ∫ t in clip n Q q a s, f t) = row f n Q q s := by
  obtain ⟨hq1,hqQ⟩ := Finset.mem_Icc.mp hq
  obtain ⟨hB,hB'⟩ := rad_bounds hn (hq1.trans hqQ) hq1 hs hs'
  rcases eq_or_lt_of_le hq1 with he|hg
  · subst q
    let b := rad n Q 1 s
    have hb : 0 ≤ b := hB
    have hb' : b ≤ 1 := by simpa [b] using hB'
    have h0 : clip n Q 1 0 s = Icc 0 b := by
      unfold clip arc ctr
      change _ ∩ Icc ((0:ℝ)/1-b) (0/1+b) = _
      rw [Icc_inter_Icc]
      simp [sup_eq_left.mpr (neg_nonpos.mpr hb), inf_eq_right.mpr hb']
    have h1 : clip n Q 1 1 s = Icc (1-b) 1 := by
      unfold clip arc ctr
      change _ ∩ Icc ((1:ℝ)/1-b) (1/1+b) = _
      rw [Icc_inter_Icc]
      simp [sup_eq_right.mpr (sub_nonneg.mpr hb'), inf_eq_left.mpr (by linarith : 1 ≤ 1+b)]
    have hn1 : fullNums 1 = {0,1} := by decide
    have hn0 : nums 1 = {0} := by decide
    simp only [hn1,row,hn0,Finset.sum_insert (by decide : (0:ℕ) ∉ {1}),
      Finset.sum_singleton,h0,h1,ctr,Nat.cast_zero,Nat.cast_one,zero_div,zero_add]
    change (∫ t in Icc 0 b, f t) + (∫ t in Icc (1-b) 1, f t) = ∫ t in -b..b, f t
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : 1-b ≤ 1)]
    have shift := intervalIntegral.integral_comp_add_right (a := -b) (b := 0) f 1
    simp only [hp _, zero_add] at shift
    rw [show 1-b = -b+1 by ring, ← shift, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable ..)
      (hf.intervalIntegrable ..)
  · rw [fullNums_eq hg]
    apply Finset.sum_congr rfl
    intro a ha
    rw [clip_interior hg ha hB',arc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : ctr q a - rad n Q q s ≤ ctr q a + rad n Q q s),
      intervalIntegral.integral_comp_add_left,sub_eq_add_neg]

lemma mass_rows (f : ℝ → ℝ) (hf : Continuous f) (hp : Function.Periodic f 1)
    {n Q : ℕ} {s : ℝ} (hn : 2*(2*Q)^2 < n) (hs : 0 ≤ s) (hs' : s ≤ 2) :
    mass f n Q (fun _ _ => s) = ∑ q ∈ Finset.Icc 1 Q, row f n Q q s := by
  rw [sum_clip f hf hn hs']
  exact Finset.sum_congr rfl fun q hq => clip_row f hf hp hn hq hs hs'

end

end RedMassGeometry

namespace RedMassKernel

open MeasureTheory Finset
open scoped BigOperators

noncomputable def E (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

noncomputable def I (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n, E ((k : ℝ) * t)

noncomputable def energy (n : ℕ) (t : ℝ) : ℝ := ‖I n t‖ ^ 2

theorem continuous_energy (n : ℕ) : Continuous (energy n) := by
  unfold energy I E
  fun_prop

private theorem phase_pow (k : ℕ) (x : ℝ) : E ((k : ℝ) * x) = E x ^ k := by
  unfold E
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

private theorem norm_phase (x : ℝ) : ‖E x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem norm_I_le (n : ℕ) (t : ℝ) : ‖I n t‖ ≤ n := by
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 n, ‖E ((k:ℝ)*t)‖ := norm_sum_le _ _
    _ = _ := by simp [norm_phase, Nat.card_Icc]

private theorem geom (n : ℕ) (x : ℝ) :
    I n x = E x * ∑ k ∈ Finset.range n, E x ^ k := by
  have h : Finset.Icc 1 n = Finset.Ico 1 (n+1) := by ext k; simp
  rw [I,h,Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [phase_pow, pow_add]
  simp

private theorem chord (x : ℝ) : ‖E x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  unfold E
  rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * x / 2 = Real.pi * x by ring, Real.norm_eq_abs, abs_mul]
  norm_num

theorem norm_times_sin (n : ℕ) (x : ℝ) :
    ‖I n x‖ * |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * ((n : ℝ) * x))| := by
  have h := congrArg norm (geom_sum_mul (E x) n)
  simp only [norm_mul, chord, ← phase_pow] at h
  rw [geom, norm_mul, norm_phase, one_mul]
  simp_rw [phase_pow] at h
  linarith

private theorem phase_periodic (x : ℝ) : E (x + 1) = E x := by
  unfold E
  rw [show ((2 * Real.pi * (x + 1) : ℝ) : ℂ) * Complex.I =
    ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem energy_periodic (n : ℕ) : Function.Periodic (energy n) 1 := by
  intro x
  simp only [energy, geom, phase_periodic]

theorem energy_even (n : ℕ) (x : ℝ) : energy n (-x) = energy n x := by
  have hc : ∀ t : ℝ, E (-t) = (starRingEnd ℂ) (E t) := by
    intro t
    unfold E
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    congr 1
    ring
  have hi : I n (-x) = (starRingEnd ℂ) (I n x) := by
    simp only [I, map_sum, mul_neg, hc]
  simp [energy, hi]

theorem neg_half (n : ℕ) (B : ℝ) :
    (∫ x in -B..0, energy n x) = ∫ x in 0..B, energy n x := by
  have h := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := B) (energy n)
  simpa only [energy_even, neg_zero] using h.symm

private theorem half_full (n : ℕ) : (∫ x in 0..(1/2:ℝ), energy n x) = n / 2 := by
  have full : (∫ x in 0..1, energy n x) = n := by
    have h := Conjectures.Goldbach.ContinuousParseval n (fun k => if k = 0 then 0 else 1)
    have hs : Finset.Icc 1 n = (Finset.range (n+1)).erase 0 := by ext k; simp; omega
    have hsplit := Finset.sum_erase_add (s := Finset.range (n+1))
      (fun k : ℕ => (if k = 0 then (0:ℝ) else 1)^2) (by simp : 0 ∈ Finset.range (n+1))
    have hpt (x : ℝ) : (∑ k ∈ Finset.range (n+1),
        (((if k = 0 then 0 else 1 : ℝ) : ℂ) * E ((k:ℝ) * x))) = I n x := by
      rw [I,hs,← Finset.sum_erase_add _ _ (by simp : 0 ∈ Finset.range (n+1))]
      simp only [ite_true, Complex.ofReal_zero, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro k hk
      simp [(Finset.mem_erase.mp hk).1]
    change (∫ x in 0..1, ‖∑ k ∈ Finset.range (n+1),
      (((if k = 0 then 0 else 1 : ℝ) : ℂ) * E ((k:ℝ) * x))‖^2) = _ at h
    simp_rw [hpt] at h
    have hsval : (∑ k ∈ Finset.range (n+1), (if k = 0 then (0:ℝ) else 1)^2) = n := by
      rw [← hsplit, ← hs]
      simp +contextual [show ∀ k ∈ Finset.Icc 1 n, k ≠ 0 by intro k hk; have := (Finset.mem_Icc.mp hk).1; omega]
    exact h.trans hsval
  have hh := (energy_periodic n).intervalIntegral_add_eq (-(1/2:ℝ)) 0
  norm_num at hh
  rw [← hh, ← intervalIntegral.integral_add_adjacent_intervals
    ((continuous_energy n).intervalIntegrable _ (0:ℝ)) ((continuous_energy n).intervalIntegrable 0 _),
    neg_half] at full
  linarith

theorem small_upper (n : ℕ) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) :
    ‖I n x‖ ≤ 1 / (2*x) := by
  have hs := Real.mul_le_sin (x := Real.pi*x) (by positivity)
    (by linarith [mul_le_mul_of_nonneg_left hx' Real.pi_pos.le])
  have hs' : 2*x ≤ |Real.sin (Real.pi*x)| := by
    rw [show 2 / Real.pi * (Real.pi*x) = 2*x by field_simp] at hs
    exact hs.trans (le_abs_self _)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖I n x‖ * |Real.sin (Real.pi*x)| := mul_le_mul_of_nonneg_left hs' (norm_nonneg _)
    _ = _ := norm_times_sin n x
    _ ≤ 1 := Real.abs_sin_le_one _

private theorem tail_bound (n : ℕ) {B : ℝ} (hB : 0 < B) (hB' : B ≤ 1/2) :
    (∫ x in B..(1/2 : ℝ), energy n x) ≤ 1/(4*B) := by
  have hz : (0:ℝ) ∉ Set.uIcc B (1/2) := by rw [Set.uIcc_of_le hB']; exact fun h => hB.not_ge h.1
  have h := intervalIntegral.integral_mono_on (μ := volume) hB'
    ((continuous_energy n).intervalIntegrable _ _)
    ((intervalIntegral.intervalIntegrable_zpow (n := (-2:ℤ)) (Or.inr hz)).const_mul (1/4:ℝ))
    (fun x (hx : x ∈ Set.Icc B (1/2:ℝ)) => show energy n x ≤ 1/4 * x^(-2:ℤ) by
      have hx0 : 0 < x := hB.trans_le hx.1
      unfold energy
      calc
        _ ≤ (1/(2*x))^2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (small_upper n hx0 hx.2)
        _ = _ := by rw [show (-2:ℤ) = -(2:ℕ) by decide, zpow_neg, zpow_natCast]; ring)
  rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by decide, hz⟩)] at h
  norm_num at h
  linarith [show 1/(4*B) = B⁻¹/4 by ring]

theorem half_mass (n : ℕ) {B : ℝ} (hB : 0 < B) (hB' : B ≤ 1/2) :
    n/2 - 1/(4*B) ≤ (∫ x in 0..B, energy n x) ∧
    (∫ x in 0..B, energy n x) ≤ n/2 := by
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((continuous_energy n).intervalIntegrable 0 B) ((continuous_energy n).intervalIntegrable B (1/2:ℝ))
  rw [half_full] at h
  have htail := tail_bound n hB hB'
  have hpos := intervalIntegral.integral_nonneg (μ := volume) hB' (fun x _ => sq_nonneg ‖I n x‖)
  constructor <;> dsimp [energy] at * <;> linarith

theorem center_mass (n : ℕ) {B : ℝ} (hB : 0 < B) (hB' : B ≤ 1/2) :
    n - 1/(2*B) ≤ (∫ x in -B..B, energy n x) ∧
    (∫ x in -B..B, energy n x) ≤ n := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((continuous_energy n).intervalIntegrable (-B) 0) ((continuous_energy n).intervalIntegrable 0 B), neg_half]
  have ⟨hl, hu⟩ := half_mass n hB hB'
  constructor <;> linarith [show 1/(2*B) = 2*(1/(4*B)) by ring]

private theorem band_sine {u : ℝ} (hu : 5/4 ≤ u) (hu' : u ≤ 7/4) :
    1/2 ≤ |Real.sin (Real.pi*u)| := by
  have ht {y : ℝ} (h1 : 1/4 ≤ y) (h2 : y ≤ 1/2) : 1/2 ≤ Real.sin (Real.pi*y) := by
    have h := Real.mul_le_sin (x := Real.pi * y)
      (mul_nonneg Real.pi_pos.le (by linarith))
      (by linarith [mul_le_mul_of_nonneg_left h2 Real.pi_pos.le])
    rw [show 2 / Real.pi * (Real.pi*y) = 2*y by field_simp] at h
    linarith
  rw [show Real.pi*u = Real.pi*(u-1) + Real.pi by ring, Real.sin_add_pi, abs_neg]
  apply le_trans _ (le_abs_self _)
  by_cases h : u ≤ 3/2
  · exact ht (by linarith) (by linarith)
  · rw [show Real.pi*(u-1) = Real.pi - Real.pi*(2-u) by ring, Real.sin_pi_sub]
    exact ht (by linarith) (by linarith)

theorem band_pointwise {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : 5/(4*(n:ℝ)) ≤ x) (hx' : x ≤ 7/(4*(n:ℝ))) :
    (n:ℝ)/(4*Real.pi) ≤ ‖I n x‖ := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ht : 0 < 4*(n:ℝ) := by positivity
  have hl := (div_le_iff₀ ht).mp hx
  have hu := (le_div_iff₀ ht).mp hx'
  have hnum := band_sine (u := (n:ℝ)*x) (by linarith) (by linarith)
  rw [← norm_times_sin n x] at hnum
  have hx0 : 0 ≤ x := (by positivity : 0 ≤ 5/(4*(n:ℝ))).trans hx
  have hden : |Real.sin (Real.pi*x)| ≤ Real.pi*x := by
    simpa only [abs_of_nonneg (mul_nonneg Real.pi_pos.le hx0)] using
      (Real.abs_sin_le_abs (x := Real.pi*x))
  have hprod := hnum.trans (mul_le_mul_of_nonneg_left hden (norm_nonneg (I n x)))
  rw [div_le_iff₀ (by positivity)]
  have htrans := mul_le_mul_of_nonneg_left (show x*(n:ℝ) ≤ 2 by linarith) (by positivity : 0 ≤ ‖I n x‖*Real.pi)
  nlinarith only [mul_le_mul_of_nonneg_right hprod hn'.le, htrans]

theorem band_mass {n : ℕ} (hn : 0 < n) :
    (n:ℝ)/(32*Real.pi^2) ≤ ∫ x in 5/(4*(n:ℝ))..7/(4*(n:ℝ)), energy n x := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hord : 5/(4*(n:ℝ)) ≤ 7/(4*(n:ℝ)) := by gcongr; norm_num
  have h := intervalIntegral.integral_mono_on (μ := volume) hord
    (intervalIntegrable_const (c := ((n:ℝ)/(4*Real.pi))^2))
    ((continuous_energy n).intervalIntegrable _ _)
    (fun x hx => (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr (band_pointwise hn hx.1 hx.2))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  convert h using 1
  field_simp
  ring

end RedMassKernel

namespace RedMassModel

open Finset MeasureTheory RedMassKernel
open RedMassGeometry (rad)

noncomputable def weight (q : ℕ) : ℝ := (ArithmeticFunction.moebius q : ℝ)^2 / q.totient

noncomputable def main (n Q : ℕ) (s : ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, weight q *
    (∫ t in -(rad n Q q s)..rad n Q q s, energy n t)

theorem weight_nonneg (q : ℕ) : 0 ≤ weight q := by unfold weight; positivity

private theorem local_bounds {n Q q : ℕ} {s : ℝ} (hQ : 0 < Q) (hn : 4*Q ≤ n)
    (hq : 1 ≤ q) (hs : 1/2 ≤ s) (hs' : s ≤ 2) :
    (n:ℝ) - ((n:ℝ)/Q) * q ≤ (∫ t in -(rad n Q q s)..rad n Q q s, energy n t) ∧
    (∫ t in -(rad n Q q s)..rad n Q q s, energy n t) ≤ n := by
  have hQ' : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hn' : 4*(Q:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hq0 : 0 < (q:ℝ) := by linarith
  have hs0 : 0 < s := by linarith
  have hr : 0 < rad n Q q s := by unfold rad; positivity
  have hr' : rad n Q q s ≤ 1/2 := by
    unfold rad
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hs' hQ'.le, hn',
      mul_le_mul_of_nonneg_right hq' hn0.le]
  obtain ⟨hl, hu⟩ := center_mass n hr hr'
  refine ⟨le_trans (sub_le_sub_left ?_ _) hl,hu⟩
  rw [div_le_iff₀ (by positivity)]
  unfold rad
  field_simp
  linarith only [hs]

theorem close {n Q : ℕ} {s A D : ℝ} (hQ : 0 < Q) (hn : 4*Q ≤ n)
    (hs : 1/2 ≤ s) (hs' : s ≤ 2)
    (hlog : |(∑ q ∈ Finset.Icc 1 Q, weight q) - Real.log Q| ≤ A)
    (htail : (∑ q ∈ Finset.Icc 1 Q, weight q * (q:ℝ)) ≤ D * Q) :
    |main n Q s - (n:ℝ)*Real.log Q| ≤ (A+D)*n := by
  have hQ' : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hn' : 0 ≤ (n:ℝ) := by positivity
  have hupper : main n Q s ≤ (∑ q ∈ Finset.Icc 1 Q, weight q) * n := by
    rw [main, Finset.sum_mul]
    exact Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
      (local_bounds hQ hn (Finset.mem_Icc.mp hq).1 hs hs').2 (weight_nonneg q)
  have hlower : (∑ q ∈ Finset.Icc 1 Q, weight q) * n -
      (n / (Q:ℝ)) * (∑ q ∈ Finset.Icc 1 Q, weight q * (q:ℝ)) ≤ main n Q s := by
    rw [main, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun q hq => ?_
    have h := mul_le_mul_of_nonneg_left
      (local_bounds hQ hn (Finset.mem_Icc.mp hq).1 hs hs').1 (weight_nonneg q)
    convert h using 1
    ring
  have he := mul_le_mul_of_nonneg_left htail (div_nonneg hn' hQ'.le)
  rw [show (n/(Q:ℝ))*(D*Q) = D*n by field_simp] at he
  obtain ⟨hll,hlu⟩ := abs_le.mp hlog
  have hd : 0 ≤ D := by
    have : 0 ≤ D * Q := (Finset.sum_nonneg (fun q _ =>
      mul_nonneg (weight_nonneg q) (Nat.cast_nonneg q))).trans htail
    exact nonneg_of_mul_nonneg_left this hQ'
  rw [abs_le]
  constructor
  · nlinarith only [hlower,he,mul_le_mul_of_nonneg_right hll hn']
  · nlinarith only [hupper,mul_le_mul_of_nonneg_right hlu hn',mul_nonneg hd hn']

private theorem int_mono (n : ℕ) {a b c d : ℝ} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
    (∫ t in a..b, energy n t) ≤ ∫ t in c..d, energy n t :=
  intervalIntegral.integral_mono_interval hca hab hbd
    (Filter.Eventually.of_forall (fun t => sq_nonneg ‖I n t‖))
    ((continuous_energy n).intervalIntegrable _ _)

private theorem band_le_delta {n Q q : ℕ} (hn : 0 < n) (hq : q ∈ Finset.Ioc (Q/2) Q) :
    (n:ℝ)/(32*Real.pi^2) ≤ (∫ t in -(rad n Q q 2)..rad n Q q 2, energy n t) -
      (∫ t in -(rad n Q q (1/2))..rad n Q q (1/2), energy n t) := by
  obtain ⟨hq₁,hq₂⟩ := Finset.mem_Ioc.mp hq
  have hq₀ : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq₃ : (Q:ℝ) ≤ 2*q := by exact_mod_cast (show Q ≤ 2*q by omega)
  have hq₄ : (q:ℝ) ≤ Q := by exact_mod_cast hq₂
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let b := rad n Q q (1/2)
  let d := rad n Q q 2
  have h0 : 0 ≤ b := by unfold b rad; positivity
  have h1 : b ≤ 5/(4*(n:ℝ)) := by
    unfold b rad
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hq₃ hn'.le, mul_nonneg hq₀.le hn'.le]
  have h2 : 5/(4*(n:ℝ)) ≤ 7/(4*(n:ℝ)) := by gcongr; norm_num
  have h3 : 7/(4*(n:ℝ)) ≤ d := by
    unfold d rad
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hq₄ hn'.le, mul_nonneg hq₀.le hn'.le]
  have hbd := h1.trans (h2.trans h3)
  have hsub := int_mono n (c := -d) (neg_le_neg hbd) (b := d) (by linarith) le_rfl
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((continuous_energy n).intervalIntegrable (-b) b) ((continuous_energy n).intervalIntegrable b d)
  have hb := (band_mass hn).trans (int_mono n h1 h2 h3)
  change _ ≤ (∫ t in -d..d, energy n t) - (∫ t in -b..b, energy n t)
  linarith

theorem gain {n Q : ℕ} {c : ℝ} (hn : 0 < n)
    (hband : c ≤ ∑ q ∈ Finset.Ioc (Q/2) Q, weight q) :
    c*((n:ℝ)/(32*Real.pi^2)) ≤ main n Q 2 - main n Q (1/2) := by
  let k := (n:ℝ)/(32*Real.pi^2)
  let F (s : ℝ) (q : ℕ) := ∫ t in -(rad n Q q s)..rad n Q q s, energy n t
  change c*k ≤ (∑ q ∈ Finset.Icc 1 Q, weight q * F 2 q) -
    (∑ q ∈ Finset.Icc 1 Q, weight q * F (1/2) q)
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ (∑ q ∈ Finset.Ioc (Q/2) Q, weight q)*k := by gcongr
    _ = _ := Finset.sum_mul ..
    _ ≤ ∑ q ∈ Finset.Ioc (Q/2) Q, (weight q * F 2 q - weight q * F (1/2) q) := by
      refine Finset.sum_le_sum fun q hq => ?_
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (band_le_delta hn hq) (weight_nonneg _)
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq =>
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hq).1; omega, (Finset.mem_Ioc.mp hq).2⟩) ?_
      intro q hq _
      rw [← mul_sub]
      apply mul_nonneg (weight_nonneg _) (sub_nonneg.mpr ?_)
      have h0 : 0 ≤ rad n Q q (1/2) := by unfold rad; positivity
      have h1 : rad n Q q (1/2) ≤ rad n Q q 2 := by unfold rad; gcongr; norm_num
      exact int_mono n (neg_le_neg h1) (by linarith) h1

end RedMassModel

namespace RedMassApprox

open Finset
noncomputable section

def E (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

def w (k : ℕ) : ℝ := if k.Prime then Real.log (k : ℝ) else 0

def S (n : ℕ) (t : ℝ) : ℂ := ∑ k ∈ range (n+1), (w k : ℂ) * E ((k : ℝ)*t)

private theorem prime_powers (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    ‖S n t - ∑ k ∈ Icc 1 n, (ArithmeticFunction.vonMangoldt k : ℂ) * E ((k : ℝ)*t)‖ ≤
      8 * Real.sqrt n * (Real.log n)^2 := by
  classical
  have hwn (k : ℕ) : w k ≤ ArithmeticFunction.vonMangoldt k := by
    by_cases hk : k.Prime
    · simp [w, hk, ArithmeticFunction.vonMangoldt_apply_prime hk]
    · simp [w, hk]
  have hset : range (n+1) = insert 0 (Icc 1 n) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have hR : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : (1/2 : ℝ) ≤ Real.log n := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at h
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hR]
  have hl4 : Real.log 4 ≤ 2 * Real.log n := by
    rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hR]
  have hpow : (n : ℝ)^(1/3:ℝ) ≤ Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hψ := (Conjectures.Goldbach.ExplicitPsiSubTheta (n:ℝ) hR).2
  simp only [Nat.floor_natCast, sum_filter] at hψ
  change (∑ k ∈ Icc 1 n, ArithmeticFunction.vonMangoldt k) - (∑ k ∈ Icc 1 n, w k) ≤ _ at hψ
  calc
    _ = ‖∑ k ∈ Icc 1 n, ((w k : ℂ) - (ArithmeticFunction.vonMangoldt k : ℂ)) * E ((k : ℝ)*t)‖ := by
      rw [S, hset, sum_insert (by simp), show w 0 = 0 by simp [w]]
      simp only [Complex.ofReal_zero, zero_mul, zero_add, sub_mul, sum_sub_distrib]
    _ ≤ ∑ k ∈ Icc 1 n, ‖((w k : ℂ) - (ArithmeticFunction.vonMangoldt k : ℂ)) * E ((k : ℝ)*t)‖ :=
      norm_sum_le _ _
    _ = ∑ k ∈ Icc 1 n, (ArithmeticFunction.vonMangoldt k - w k) := by
      apply sum_congr rfl
      intro k _
      rw [norm_mul, show ‖E ((k:ℝ)*t)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hwn k))]
      ring
    _ ≤ Real.log 4 * Real.sqrt n + 2 * (n:ℝ)^(1/3:ℝ) * Real.log n := by
      rw [sum_sub_distrib]
      exact hψ
    _ ≤ (2*Real.log n)*Real.sqrt n + 2*Real.sqrt n*Real.log n := by
      gcongr
    _ ≤ _ := by
      have h := mul_nonneg (mul_nonneg (Real.sqrt_nonneg (n:ℝ)) (by linarith : 0 ≤ Real.log n))
        (by linarith : 0 ≤ 2 * Real.log n - 1)
      nlinarith only [h]

theorem bound
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n Q q a : ℕ) (β : ℝ),
      2 ≤ n → 0 < q → q ≤ Q → Q ≤ n → a.Coprime q →
      |β| ≤ 2 * (Q:ℝ) / ((q:ℝ)*n) →
      ‖S n ((a:ℝ)/q+β) - ((ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)) *
        (∑ k ∈ Icc 1 n, E ((k:ℝ)*β))‖ ≤ C * (Q:ℝ) * Real.sqrt n * (Real.log n)^2 := by
  obtain ⟨D,hD,hestimate⟩ := Conjectures.Goldbach.GrhWindowsMajorPhase hGRH
  refine ⟨8+27*D,by positivity,?_⟩
  intro n Q q a β hn hq hqQ hQn ha hβ
  have hR : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hqone : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hqQR : (q:ℝ) ≤ Q := by exact_mod_cast hqQ
  have hqn : (q:ℝ) ≤ n := by exact_mod_cast hqQ.trans hQn
  have hwide := (le_div_iff₀ (show 0 < (q:ℝ)*n by positivity)).mp hβ
  have hfactor : (q:ℝ)*(1+n*|β|) ≤ 3*(Q:ℝ) := by linarith only [hwide, hqQR]
  have hlog : Real.log (2*(q:ℝ)*n) ≤ 3*Real.log n := by
    have hl := Real.log_le_log (show 0 < 2*(q:ℝ)*n by positivity)
      (show 2*(q:ℝ)*n ≤ (n:ℝ)^3 by calc
        _ ≤ (n:ℝ)*n*n := by gcongr
        _ = _ := by ring)
    simpa only [Real.log_pow, Nat.cast_ofNat] using hl
  have hl0 : 0 ≤ Real.log (2*(q:ℝ)*n) := Real.log_nonneg (by nlinarith)
  have hΛ := hestimate n q a β hn hq ha
  have hμ := Conjectures.Goldbach.RamanujanCoprimeMoebius q a hq ha
  change (∑ b ∈ (range q).filter (fun b => Nat.Coprime b q), E ((a:ℝ)*b/q)) = _ at hμ
  change ‖(∑ k ∈ Icc 1 n, (ArithmeticFunction.vonMangoldt k:ℂ) * E ((k:ℝ)*((a:ℝ)/q+β))) -
      ((∑ b ∈ (range q).filter (fun b => Nat.Coprime b q), E ((a:ℝ)*b/q))/(q.totient:ℂ)) *
        (∑ k ∈ Icc 1 n, E ((k:ℝ)*β))‖ ≤ _ at hΛ
  rw [hμ] at hΛ
  have hΛ' := le_trans hΛ (show D*(q:ℝ)*Real.sqrt n*(Real.log (2*(q:ℝ)*n))^2*(1+n*|β|) ≤
      (27*D) * (Q:ℝ) * Real.sqrt n * (Real.log n)^2 by
    calc
      _ = D*((q:ℝ)*(1+n*|β|))*Real.sqrt n*(Real.log (2*(q:ℝ)*n))^2 := by ring
      _ ≤ D*(3*(Q:ℝ))*Real.sqrt n*(3*Real.log n)^2 := by gcongr
      _ = _ := by ring)
  have hQone : (1:ℝ) ≤ Q := hqone.trans hqQR
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (prime_powers n hn ((a:ℝ)/q+β)) hΛ').trans ?_)
  have hsmall := mul_le_mul_of_nonneg_right hQone
    (show 0 ≤ 8*Real.sqrt n*(Real.log n)^2 by positivity)
  nlinarith only [hsmall]

private theorem prime_norm (n : ℕ) (t : ℝ) : ‖S n t‖ ≤ Real.log 4 * n := by
  have hsum : (∑ k ∈ range (n+1), w k) = Chebyshev.theta n := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range, sum_filter]
    rfl
  refine ((norm_sum_le _ _).trans ?_ : ‖S n t‖ ≤ ∑ k ∈ range (n+1), w k) |>.trans
    (hsum.le.trans (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)))
  apply sum_le_sum
  intro k _
  rw [norm_mul, show ‖E (k*t)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one]
  apply le_of_eq
  apply Complex.norm_of_nonneg
  by_cases hk : k.Prime
  · simpa [w,hk] using Real.log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hk.one_le)
  · simp [w, hk]

private theorem model_norm (n q : ℕ) (hq : 0 < q) (β : ℝ) :
    ‖((ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)) *
      (∑ k ∈ Icc 1 n, E ((k:ℝ)*β))‖ ≤ n := by
  have hcoeff : ‖(ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_intCast]
    apply (div_le_one (by exact_mod_cast Nat.totient_pos.mpr hq)).mpr
    have hmu : |((ArithmeticFunction.moebius q:ℤ):ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=q))
    exact hmu.trans (by exact_mod_cast Nat.totient_pos.mpr hq)
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hcoeff).trans ((norm_sum_le _ _).trans ?_)
  simp [show ∀ t : ℝ, ‖E t‖ = 1 from fun t => Complex.norm_exp_ofReal_mul_I _]

theorem sq_bound
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n Q q a : ℕ) (β : ℝ),
      2 ≤ n → 0 < q → q ≤ Q → Q ≤ n → a.Coprime q →
      |β| ≤ 2 * (Q:ℝ) / ((q:ℝ)*n) →
      |‖S n ((a:ℝ)/q+β)‖^2 - ‖((ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)) *
        (∑ k ∈ Icc 1 n, E ((k:ℝ)*β))‖^2| ≤
        C * (Q:ℝ) * n * Real.sqrt n * (Real.log n)^2 := by
  obtain ⟨D,hD,hest⟩ := bound hGRH
  have hl : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨D*(Real.log 4+1),by positivity,?_⟩
  intro n Q q a β hn hq hqQ hQn ha hβ
  let P := S n ((a:ℝ)/q+β)
  let M := ((ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)) * ∑ k ∈ Icc 1 n, E ((k:ℝ)*β)
  change |‖P‖^2-‖M‖^2| ≤ _
  have hd : |‖P‖-‖M‖| ≤ D*Q*Real.sqrt n*(Real.log n)^2 :=
    (abs_norm_sub_norm_le P M).trans (hest n Q q a β hn hq hqQ hQn ha hβ)
  have hp : ‖P‖+‖M‖ ≤ (Real.log 4+1)*n := by
    rw [add_mul, one_mul]
    exact add_le_add (prime_norm n _) (model_norm n q hq β)
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg P) (norm_nonneg M)), mul_comm (‖P‖ + ‖M‖)]
  calc
    _ ≤ (D*Q*Real.sqrt n*(Real.log n)^2)*((Real.log 4+1)*n) :=
      mul_le_mul hd hp (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    _ = _ := by ring

end
end RedMassApprox

namespace RedMassTransfer

open RedMassGeometry MeasureTheory Filter
open scoped BigOperators Interval Topology

noncomputable section

def energy (n : ℕ) (t : ℝ) := ‖RedMassApprox.S n t‖^2

lemma continuous_energy (n : ℕ) : Continuous (energy n) := by
  unfold energy RedMassApprox.S RedMassApprox.E
  fun_prop

lemma periodic_energy (n : ℕ) : Function.Periodic (energy n) 1 := by
  intro t
  have he (k : ℕ) : RedMassApprox.E ((k:ℝ)*(t+1)) = RedMassApprox.E ((k:ℝ)*t) := by
    unfold RedMassApprox.E
    rw [show ((2 * Real.pi * ((k:ℝ)*(t+1)) : ℝ):ℂ) * Complex.I =
      ((2 * Real.pi * ((k:ℝ)*t) : ℝ):ℂ) * Complex.I +
        (k:ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  simp only [energy, RedMassApprox.S, he]

lemma row_error {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {n Q q : ℕ} {s D : ℝ} (hq : 0 < q) (hn : 0 < n) (hD : 0 ≤ D)
    (hs : 0 ≤ s) (hs' : s ≤ 2)
    (h : ∀ a ∈ nums q, ∀ t, |t| ≤ rad n Q q s → |f (ctr q a+t)-g t| ≤ D) :
    |row f n Q q s - (q.totient:ℝ)*(∫ t in -(rad n Q q s)..rad n Q q s, g t)| ≤
      D * (4 * Q / n) := by
  let b := rad n Q q s
  have hb : 0 ≤ b := by dsimp [b,rad]; positivity
  have ha (a : ℕ) (ha : a ∈ nums q) :
      |(∫ t in -b..b, f (ctr q a+t)) - ∫ t in -b..b, g t| ≤ D*(2*b) := by
    have hfa : Continuous (fun t : ℝ => f (ctr q a + t)) := hf.comp (continuous_const.add continuous_id)
    rw [← intervalIntegral.integral_sub (hfa.intervalIntegrable ..) (hg.intervalIntegrable ..)]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := -b) (b := b)
      (f := fun t => f (ctr q a+t) - g t) (C := D) (by
        intro t ht
        rw [Set.uIoc_of_le (by linarith)] at ht
        exact (Real.norm_eq_abs _).trans_le (h a ha t (abs_le.mpr ⟨ht.1.le,ht.2⟩)))
    simpa only [Real.norm_eq_abs,sub_neg_eq_add,← two_mul,abs_of_nonneg (by positivity : 0 ≤ 2*b)] using hh
  have hcount : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  change |(∑ a ∈ nums q, _) - _| ≤ _
  rw [← num_card,← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ nums q, |(∫ t in -b..b, f (ctr q a+t)) - ∫ t in -b..b, g t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ nums q, D*(2*b) := Finset.sum_le_sum ha
    _ = (q.totient:ℝ)*(D*(2*b)) := by rw [Finset.sum_const,num_card,nsmul_eq_mul]
    _ ≤ (q:ℝ)*(D*(2*b)) := by gcongr
    _ = D*(2*s*(Q:ℝ)/n) := by dsimp [b,rad]; field_simp
    _ ≤ _ := by gcongr; linarith

lemma small_error (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ Q : ℕ, Q^12 ≤ n →
      4*C*(Q:ℝ)^3*Real.sqrt n*(Real.log n)^2 ≤ ε*n := by
  have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (show (0:ℝ)<1/4 by norm_num)).bound
    (show 0 < ε/(4*C) by positivity)
  have h' := tendsto_natCast_atTop_atTop.eventually h
  rw [Filter.eventually_atTop] at h'
  obtain ⟨N,hN⟩ := h'
  refine ⟨max N 1, ?_⟩
  intro n hn Q hQ
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl := hN n (by omega)
  simp only [Real.rpow_two,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.log (n:ℝ))),
    abs_of_nonneg (Real.rpow_nonneg hn'.le _)] at hl
  have hQ' : (Q:ℝ)^3 ≤ (n:ℝ)^(1/4:ℝ) := by
    calc
      _ = ((Q:ℝ)^12)^(1/4:ℝ) := by
        rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hQ) (by norm_num)
  calc
    _ ≤ 4*C*((n:ℝ)^(1/4:ℝ))*Real.sqrt n*(ε/(4*C)*(n:ℝ)^(1/4:ℝ)) := by gcongr
    _ = ε*n := by
      rw [Real.sqrt_eq_rpow]
      have he : (n:ℝ)^(1/4:ℝ) * (n:ℝ)^(1/2:ℝ) * (n:ℝ)^(1/4:ℝ) = n := by
        rw [← Real.rpow_add hn', ← Real.rpow_add hn']
        norm_num
      field_simp
      linear_combination he

lemma weighted_prefix {w : ℕ → ℝ} {A : ℝ} (hA : 0 < A) (hw : ∀ q, 0 ≤ w q)
    (hl : ∀ Q : ℕ, 1 ≤ Q → |(∑ q ∈ Finset.Icc 1 Q, w q) - Real.log Q| ≤ A) (Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, w q * (q:ℝ)) ≤ (4*A+4)*Q := by
  induction Q using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h0 : m = 0
    · simp [h0]
    by_cases h1 : m = 1
    · subst m
      have h := (abs_le.mp (hl 1 le_rfl)).2
      simp at h ⊢
      linarith
    have hm : 2 ≤ m := by omega
    let d := m / 2
    have hd : 1 ≤ d := by dsimp [d]; omega
    have hdm : d < m := by dsimp [d]; omega
    have hsplit (v : ℕ → ℝ) :
        (∑ q ∈ Finset.Icc 1 m, v q) = (∑ q ∈ Finset.Icc 1 d, v q) + ∑ q ∈ Finset.Ioc d m, v q := by
      rw [← Finset.sum_union]
      · congr 1
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
        omega
      · exact Finset.disjoint_left.mpr fun _ hk hk' => (Finset.mem_Ioc.mp hk').1.not_ge
          (Finset.mem_Icc.mp hk).2
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hratio : (m:ℝ)/(d:ℝ) ≤ 3 := by
      rw [div_le_iff₀ hd']; exact_mod_cast (show m ≤ 3*d by dsimp [d]; omega)
    have hlog : Real.log m - Real.log d ≤ 2 := by
      rw [← Real.log_div hm'.ne' hd'.ne']
      linarith [Real.log_le_sub_one_of_pos (div_pos hm' hd')]
    have hs := (abs_le.mp (hl m (by omega))).2
    rw [hsplit] at hs
    have hdy : (∑ q ∈ Finset.Ioc d m, w q) ≤ 2*A+2 := by
      linarith [(abs_le.mp (hl d hd)).1]
    have hhalf : 2 * (d:ℝ) ≤ m := by exact_mod_cast (show 2*d ≤ m by dsimp [d]; omega)
    rw [hsplit]
    calc
      _ ≤ (4*A+4)*(d:ℝ) + ∑ q ∈ Finset.Ioc d m, w q*(m:ℝ) := by
        apply add_le_add (ih d hdm)
        exact Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
          (by exact_mod_cast (Finset.mem_Ioc.mp hq).2) (hw q)
      _ ≤ (4*A+4)*(d:ℝ) + (2*A+2)*m := by rw [← Finset.sum_mul]; gcongr
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ 2*A+2)]

end

end RedMassTransfer

namespace RedMassComparison

open Finset RedMassGeometry
open scoped Interval

theorem compare
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1/2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ Q : ℕ, 1 ≤ Q → Q^12 ≤ n → 2*(2*Q)^2 < n →
      ∀ s : ℝ, 0 ≤ s → s ≤ 2 →
        |mass (RedMassTransfer.energy n) n Q (fun _ _ => s) - RedMassModel.main n Q s| ≤ ε*n := by
  obtain ⟨C,hC,hpoint⟩ := RedMassApprox.sq_bound hGRH
  obtain ⟨N,hN⟩ := RedMassTransfer.small_error C ε hC hε
  refine ⟨max N 2, ?_⟩
  intro n hn Q hQ hpow hsep s hs hs'
  have hn2 : 2 ≤ n := by omega
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hQn : Q ≤ n := (Nat.le_self_pow (by decide : 12 ≠ 0) Q).trans hpow
  let D := C * (Q:ℝ) * n * Real.sqrt n * (Real.log n)^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  rw [mass_rows _ (RedMassTransfer.continuous_energy n) (RedMassTransfer.periodic_energy n) hsep hs hs',
    RedMassModel.main, ← sum_sub_distrib]
  have hrow (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) :
      |row (RedMassTransfer.energy n) n Q q s -
          RedMassModel.weight q * (∫ t in -(rad n Q q s)..rad n Q q s, RedMassKernel.energy n t)| ≤
        D * (4*Q/n) := by
    obtain ⟨hq1,hqQ⟩ := mem_Icc.mp hq
    let v : ℂ := (ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)
    have hg : Continuous (fun t => ‖v‖^2 * RedMassKernel.energy n t) :=
      continuous_const.mul (RedMassKernel.continuous_energy n)
    have hp := RedMassTransfer.row_error (RedMassTransfer.continuous_energy n) hg hq1
      (show 0 < n by omega) hD hs hs' (Q := Q) (by
        intro a ha t ht
        have habs : |t| ≤ 2*(Q:ℝ)/((q:ℝ)*n) := ht.trans (by unfold rad; gcongr)
        have h := hpoint n Q q a t hn2 hq1 hqQ hQn (mem_filter.mp ha).2 habs
        change |‖RedMassApprox.S n (ctr q a+t)‖^2 - ‖v * RedMassKernel.I n t‖^2| ≤ D at h
        simpa only [norm_mul, mul_pow, RedMassTransfer.energy, RedMassKernel.energy] using h)
    rw [intervalIntegral.integral_const_mul, ← mul_assoc] at hp
    have hφ : (q.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq1).ne'
    have hweight : (q.totient:ℝ) * ‖v‖^2 = RedMassModel.weight q := by
      dsimp only [v, RedMassModel.weight]
      rw [norm_div, Complex.norm_intCast, Complex.norm_natCast, div_pow, sq_abs]
      field_simp
    rwa [hweight] at hp
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, |row (RedMassTransfer.energy n) n Q q s -
          RedMassModel.weight q * (∫ t in -(rad n Q q s)..rad n Q q s, RedMassKernel.energy n t)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q, D*(4*Q/n) := sum_le_sum hrow
    _ = 4*C*(Q:ℝ)^3*Real.sqrt n*(Real.log n)^2 := by
      simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, D]
      field_simp
    _ ≤ _ := hN n (by omega) Q hpow

end RedMassComparison

-- Coefficient convolution adapted from FixedModulusZeroClassSquare (qmhou).
namespace RedMassArithmetic
open ArithmeticFunction Finset Filter
open scoped ArithmeticFunction Moebius Topology
noncomputable section

private def natReciprocal : ArithmeticFunction ℝ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℝ).pdiv (ArithmeticFunction.id : ArithmeticFunction ℝ)

private def moebiusReciprocal : ArithmeticFunction ℝ :=
  (μ : ArithmeticFunction ℝ).pdiv (ArithmeticFunction.id : ArithmeticFunction ℝ)

private def totientReal : ArithmeticFunction ℝ :=
  ⟨fun n => n.totient,by simp⟩

def squarefreeTotientMass : ArithmeticFunction ℝ :=
  ((μ : ArithmeticFunction ℝ).ppow 2).pdiv totientReal

def totientMassCorrection : ArithmeticFunction ℝ := squarefreeTotientMass*moebiusReciprocal

theorem squarefreeTotientMass_apply (n : ℕ) :
    squarefreeTotientMass n = (moebius n:ℝ)^2/(n.totient:ℝ) := by
  simp only [squarefreeTotientMass,pdiv_apply,ppow_apply (by decide : 0 < 2),intCoe_apply]
  rfl

theorem natReciprocal_apply (n : ℕ) :
    natReciprocal n = (n:ℝ)⁻¹ := by
  by_cases h : n=0
  · simp [h]
  · simp [natReciprocal,zeta_apply_ne h,id_apply,one_div]

private theorem moebiusReciprocal_apply (n : ℕ) :
    moebiusReciprocal n = (moebius n:ℝ)/(n:ℝ) := by
  simp [moebiusReciprocal,id_apply]

theorem totientMassCorrection_multiplicative : totientMassCorrection.IsMultiplicative := by
  have hφ : totientReal.IsMultiplicative := by
    refine ⟨by simp [totientReal],?_⟩
    intro m n h
    simp [totientReal,Nat.totient_mul h]
  have hμ : (μ : ArithmeticFunction ℝ).IsMultiplicative := isMultiplicative_moebius.intCast
  exact ((hμ.ppow (k:=2)).pdiv hφ).mul (hμ.pdiv isMultiplicative_id.natCast)

private theorem product_pdiv_id (f g : ArithmeticFunction ℝ) :
    f.pdiv (ArithmeticFunction.id : ArithmeticFunction ℝ) *
      g.pdiv (ArithmeticFunction.id : ArithmeticFunction ℝ) =
      (f*g).pdiv (ArithmeticFunction.id : ArithmeticFunction ℝ) := by
  ext n
  rw [ArithmeticFunction.mul_apply,pdiv_apply,ArithmeticFunction.mul_apply,sum_div]
  apply sum_congr rfl
  intro m hm
  have h := (Nat.mem_divisorsAntidiagonal.mp hm).1
  simp only [pdiv_apply,natCoe_apply,id_apply,div_mul_div_comm]
  rw [← Nat.cast_mul,h]

private theorem reciprocal_mul_moebiusReciprocal :
    natReciprocal*moebiusReciprocal=1 := by
  rw [natReciprocal,moebiusReciprocal,product_pdiv_id,coe_zeta_mul_coe_moebius]
  ext n
  by_cases hn : n=1
  · simp [hn,id_apply]
  · simp [ArithmeticFunction.one_apply_ne hn]

theorem squarefreeTotientMass_eq_convolution :
    squarefreeTotientMass=natReciprocal*totientMassCorrection := by
  rw [totientMassCorrection,mul_left_comm,reciprocal_mul_moebiusReciprocal,mul_one]

theorem dirichlet_mul_apply_prime_pow (f g : ArithmeticFunction ℝ) {p : ℕ}
    (hp : p.Prime) (k : ℕ) :
    (f*g) (p^k)=∑ i ∈ range (k+1),f (p^i)*g (p^(k-i)) := by
  classical
  let e : ℕ ↪ ℕ := ⟨(p^·),Nat.pow_right_injective hp.one_lt⟩
  have he : (antidiagonal k).map (e.prodMap e) = (p^k).divisorsAntidiagonal := by
    apply le_antisymm (Nat.antidiagonal_map_subset_divisorsAntidiagonal_pow hp.one_lt k)
    intro m hm
    obtain ⟨hmul,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hm
    obtain ⟨i,hi,he1⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro m.2 hmul)
    obtain ⟨j,hj,he2⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro_left m.1 hmul)
    have hk : i+j=k := (Nat.pow_right_injective hp.one_lt) (by change p^(i+j)=p^k; rw [pow_add,← he1,← he2,hmul])
    exact mem_map.mpr ⟨(i,j),mem_antidiagonal.mpr hk,Prod.ext he1.symm he2.symm⟩
  rw [ArithmeticFunction.mul_apply,← he,sum_map,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

private theorem moebiusReciprocal_large_prime_pow {p k : ℕ}
    (hp : p.Prime) (hk : 2 ≤ k) : moebiusReciprocal (p^k)=0 := by
  rw [moebiusReciprocal_apply,moebius_apply_prime_pow hp (by omega),ite_eq_right (by omega)]
  simp

private theorem squarefreeTotientMass_large_prime_pow {p k : ℕ}
    (hp : p.Prime) (hk : 2 ≤ k) : squarefreeTotientMass (p^k)=0 := by
  rw [squarefreeTotientMass_apply,moebius_apply_prime_pow hp (by omega),ite_eq_right (by omega)]
  simp

theorem totientMassCorrection_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    totientMassCorrection (p^k) =
      if k=0 then 1 else if k=1 then 1/((p:ℝ)*(p-1))
      else if k=2 then -1/((p:ℝ)*(p-1)) else 0 := by
  rw [totientMassCorrection,dirichlet_mul_apply_prime_pow _ _ hp]
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hcast : ((p-1:ℕ):ℝ) = (p:ℝ)-1 := Nat.cast_sub (Nat.one_le_of_lt hp.one_lt)
  have hf : squarefreeTotientMass p = 1/((p:ℝ)-1) := by
    rw [squarefreeTotientMass_apply,moebius_apply_prime hp,Nat.totient_prime hp,hcast]
    norm_num
  have hg : moebiusReciprocal p = -1/(p:ℝ) := by
    rw [moebiusReciprocal_apply,moebius_apply_prime hp]
    norm_num
  have hf1 : squarefreeTotientMass 1=1 := by simp [squarefreeTotientMass_apply]
  have hg1 : moebiusReciprocal 1=1 := by simp [moebiusReciprocal_apply]
  rcases k with _|_|_|k
  · simp [hf1,hg1]
  · norm_num [sum_range_succ,hf,hg,hf1,hg1]
    field_simp [show (p:ℝ) ≠ 0 by positivity,sub_ne_zero.mpr hp1.ne']
    ring
  · norm_num [sum_range_succ,hf,hg,hf1,hg1,
      squarefreeTotientMass_large_prime_pow hp (show (2:ℕ) ≤ 2 by decide),
      moebiusReciprocal_large_prime_pow hp (show (2:ℕ) ≤ 2 by decide)]
    field_simp [show (p:ℝ) ≠ 0 by positivity,sub_ne_zero.mpr hp1.ne']
  · simp only [Nat.succ_ne_zero]
    apply sum_eq_zero
    intro i hi
    by_cases h : 2 ≤ i
    · rw [squarefreeTotientMass_large_prime_pow hp h,zero_mul]
    · rw [moebiusReciprocal_large_prime_pow hp (by omega),mul_zero]
private theorem totientMassCorrection_local_tsum {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, totientMassCorrection (p^k))=1 := by
  have hS : ∀ k ∉ range 3, totientMassCorrection (p^k)=0 := by
    intro k hk
    simp only [mem_range,not_lt] at hk
    rw [totientMassCorrection_prime_pow hp]
    simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega]
  rw [tsum_eq_sum hS]
  simp [sum_range_succ,totientMassCorrection_prime_pow hp]
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  field_simp [show (p:ℝ) ≠ 0 by positivity,sub_ne_zero.mpr hp1.ne']; ring

private theorem harmonic_eq_sum_reciprocals (N : ℕ) :
    (harmonic N:ℝ)=∑ d ∈ Icc 1 N, (d:ℝ)⁻¹ := by
  simp [harmonic_eq_sum_Icc]

theorem squarefreeTotientMass_sum_eq (N : ℕ) :
    (∑ d ∈ Icc 1 N, squarefreeTotientMass d) =
      ∑ d ∈ Icc 1 N, totientMassCorrection d*(harmonic (N/d):ℝ) := by
  classical
  let A := (Icc 1 N).sigma (fun d => Icc 1 (N/d))
  let B := (Icc 1 N).sigma Nat.divisorsAntidiagonal
  have hPair : (∑ a ∈ A, totientMassCorrection a.1*((a.2:ℝ)⁻¹)) =
      ∑ b ∈ B, totientMassCorrection b.2.1*((b.2.2:ℝ)⁻¹) := by
    refine sum_bij (fun a _ => ⟨a.1*a.2, (a.1,a.2)⟩) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨hd,hm⟩ := mem_sigma.mp ha
      obtain ⟨hd₀,_⟩ := mem_Icc.mp hd
      obtain ⟨hm₀,hm₁⟩ := mem_Icc.mp hm
      have hdm : a.1*a.2 ≤ N := by
        simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le (Nat.zero_lt_one.trans_le hd₀)).mp hm₁
      have hp : 0 < a.1*a.2 := Nat.mul_pos (Nat.zero_lt_one.trans_le hd₀) (Nat.zero_lt_one.trans_le hm₀)
      exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp,hdm⟩,Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hp.ne'⟩⟩
    · rintro ⟨d,m⟩ _ ⟨d',m'⟩ _ h
      have hp := congrArg (fun b : Σ _ : ℕ, ℕ × ℕ => b.2) h
      change (d,m) = (d',m') at hp
      cases hp
      rfl
    · rintro ⟨n,⟨d,m⟩⟩ hb
      obtain ⟨hn,hdm⟩ := mem_sigma.mp hb
      obtain ⟨he,_⟩ := Nat.mem_divisorsAntidiagonal.mp hdm
      have hd := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hdm)
      have hm := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hdm)
      have hn₁ := (mem_Icc.mp hn).2
      have hdN : d ≤ N := (Nat.le_mul_of_pos_right _ hm).trans (he.trans_le hn₁)
      have hmN : m ≤ N/d := (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm,he])
      refine ⟨⟨d,m⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd,hdN⟩,mem_Icc.mpr ⟨hm,hmN⟩⟩,?_⟩
      change (⟨d*m,(d,m)⟩ : Σ _ : ℕ, ℕ × ℕ) = ⟨n,(d,m)⟩
      rw [he]
    · intro a _
      rfl
  have hInner (n : ℕ) : (∑ a ∈ n.divisorsAntidiagonal,
      totientMassCorrection a.1*((a.2:ℝ)⁻¹)) = squarefreeTotientMass n := by
    rw [squarefreeTotientMass_eq_convolution,mul_comm,ArithmeticFunction.mul_apply]
    apply sum_congr rfl
    intro a ha
    rw [natReciprocal_apply]
  calc
    _ = ∑ b ∈ B, totientMassCorrection b.2.1*((b.2.2:ℝ)⁻¹) := by
      simp only [B,sum_sigma,hInner]
    _ = _ := by
      rw [← hPair]
      simp only [A,sum_sigma,harmonic_eq_sum_reciprocals,mul_sum]
private def wt (n : ℕ) := ‖totientMassCorrection n‖ * (n : ℝ) ^ (1 / 4 : ℝ)

private theorem wt_nonneg (n : ℕ) : 0 ≤ wt n := by unfold wt; positivity

private theorem wt_vanish {p k : ℕ} (hp : p.Prime) (hk : k ∉ range 3) :
    wt (p^k) = 0 := by
  simp only [mem_range, not_lt] at hk
  simp [wt, totientMassCorrection_prime_pow hp, show k ≠ 0 by omega,
    show k ≠ 1 by omega, show k ≠ 2 by omega]

private theorem wt_factor {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, wt (p^k)) ≤ 1 + 4 * (p : ℝ) ^ (-(3/2) : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpm : 0 < (p : ℝ) - 1 := by linarith
  have hbig : (p : ℝ) ^ (1/4 : ℝ) ≤ (p : ℝ) ^ (1/2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hconv : (p : ℝ) ^ (-(3/2) : ℝ) = (p : ℝ) ^ (1/2 : ℝ) / (p : ℝ)^2 := by
    rw [show (-(3/2) : ℝ) = 1/2 - (2:ℕ) by norm_num, Real.rpow_sub hp0, Real.rpow_natCast]
  rw [tsum_eq_sum (fun k hk => wt_vanish hp hk), hconv]
  simp only [sum_range_succ, sum_range_zero, wt, totientMassCorrection_prime_pow hp,
    Nat.cast_pow, pow_zero, pow_one]
  norm_num [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hp0, abs_of_pos hpm,
    ← Real.rpow_natCast_mul hp0.le]
  have hmain : 2 * (p : ℝ) ^ (1/2 : ℝ) / (p * ((p : ℝ)-1)) ≤
      4 * (p : ℝ) ^ (1/2 : ℝ) / (p : ℝ)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ (p:ℝ) ^ (1/2:ℝ) * p by positivity)
      (sub_nonneg.mpr hp2)]
  have haux := mul_le_mul_of_nonneg_right hbig
    (show 0 ≤ ((p:ℝ)-1)⁻¹ * (p:ℝ)⁻¹ by positivity)
  simp only [div_eq_mul_inv, mul_inv_rev] at hmain
  ring_nf at haux hmain ⊢
  linarith

private theorem summable_wt : Summable wt := by
  classical
  let g (p : ℕ) := 4 * (p : ℝ) ^ (-(3/2) : ℝ)
  have hg : Summable g := (Real.summable_nat_rpow.mpr (by norm_num : (-(3/2) : ℝ) < -1)).mul_left 4
  have h1 : wt 1 = 1 := by simp [wt,totientMassCorrection_multiplicative.map_one]
  have hmul {m n : ℕ} (h : m.Coprime n) : wt (m*n)=wt m*wt n := by
    simp [wt,totientMassCorrection_multiplicative.map_mul_of_coprime h,
      Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring
  have hS {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ => ‖wt (p^k)‖) := by
    apply summable_of_ne_finset_zero (s:=range 3)
    intro k hk
    simp [wt_vanish hp hk]
  apply summable_of_sum_range_le (c := Real.exp (∑' p, g p)) wt_nonneg
  intro N
  have hT := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum h1 hmul hS N).2
  let A := (range N).filter (fun n => n≠0)
  let e : {n : ℕ // n∈A} ↪ N.smoothNumbers :=
    ⟨fun n => ⟨n.val,Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero (mem_filter.mp n.property).2)
          (mem_range.mp (mem_filter.mp n.property).1)⟩,
      fun a b h => Subtype.ext (congrArg (fun n : N.smoothNumbers => n.val) h)⟩
  calc
    _ = ∑ n ∈ A,wt n := by
      symm
      apply sum_subset (filter_subset _ _)
      intro n hn hna
      have he : n=0 := by by_contra h; exact hna (mem_filter.mpr ⟨hn,h⟩)
      simp [wt,he]
    _ = ∑ n : {n : ℕ // n∈A}, wt n.val := sum_subtype A (fun _ => Iff.rfl) wt
    _ = ∑ m ∈ (univ : Finset {n : ℕ // n∈A}).map e,wt m := by rw [sum_map]; rfl
    _ ≤ ∑' m : N.smoothNumbers, wt m := hT.summable.sum_le_tsum _ (fun m _ => wt_nonneg m)
    _ = _ := hT.tsum_eq
    _ ≤ ∏ p ∈ N.primesBelow, (1 + g p) :=
      prod_le_prod₀ (fun _ _ => tsum_nonneg (fun _ => wt_nonneg _))
        (fun p h => wt_factor (Nat.mem_primesBelow.mp h).2)
    _ ≤ Real.exp (∑ p ∈ N.primesBelow, g p) :=
      Real.prod_one_add_le_exp_sum _ (fun i => by dsimp [g]; positivity)
    _ ≤ _ := Real.exp_le_exp.mpr (hg.sum_le_tsum _ (fun p _ => by dsimp [g]; positivity))

private theorem corr_le_wt (n : ℕ) : ‖totientMassCorrection n‖ ≤ wt n := by
  rcases n with _|n
  · simp [wt]
  · exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_rpow (by exact_mod_cast Nat.succ_pos n) (by norm_num))

private theorem sum_correction : (∑' n : ℕ, totientMassCorrection n) = 1 := by
  have hs : Summable (fun n : ℕ => ‖totientMassCorrection n‖) :=
    summable_wt.of_nonneg_of_le (fun _ => norm_nonneg _) corr_le_wt
  rw [← totientMassCorrection_multiplicative.eulerProduct_tprod hs]
  simp_rw [fun (p : Nat.Primes) => totientMassCorrection_local_tsum p.property, tprod_one]

private theorem harmonic_diff (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    |(harmonic (N/d):ℝ) - Real.log N| ≤ 1 + Real.log d := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hrd : 0 < (d : ℝ) := by exact_mod_cast hd
  have hlog := log_le_harmonic_floor ((N:ℝ)/d) (by positivity)
  rw [Nat.floor_div_natCast, Nat.floor_natCast, Real.log_div hn.ne' hrd.ne'] at hlog
  apply abs_le.mpr
  constructor
  · linarith
  · have hdl := Real.log_nonneg (by exact_mod_cast hd : 1 ≤ (d:ℝ))
    by_cases h : N < d
    · rw [Nat.div_eq_of_lt h, harmonic_zero]
      simp only [Rat.cast_zero]
      linarith [Real.log_nonneg (by exact_mod_cast hN : 1 ≤ (N:ℝ))]
    · have hdiv : 0 < N/d := Nat.div_pos (by omega) hd
      have hmono := Real.log_le_log (by exact_mod_cast hdiv) (show ((N/d:ℕ):ℝ) ≤ N by exact_mod_cast Nat.div_le_self N d)
      linarith [harmonic_le_one_add_log (N/d)]

private theorem prefix_error (N : ℕ) (hN : 1 ≤ N) :
    |(∑ d ∈ Icc 1 N, squarefreeTotientMass d) - Real.log N| ≤ ∑' d, 5 * wt d := by
  let b (d : ℕ) := totientMassCorrection d * (harmonic (N/d):ℝ)
  have hz (d : ℕ) (hd : d ∉ Icc 1 N) : b d = 0 := by
    rcases d with _|d
    · simp [b]
    · have hh : N < d+1 := by simpa using hd
      simp [b, Nat.div_eq_of_lt hh]
  have hs : Summable b := summable_of_ne_finset_zero (s := Icc 1 N) hz
  have ht := (summable_wt.of_norm_bounded corr_le_wt).mul_right (Real.log N)
  have hmajor (d : ℕ) : ‖b d - totientMassCorrection d * Real.log N‖ ≤ 5 * wt d := by
    rcases d with _|d
    · simp [b,wt]
    · set m := d+1
      have hm : 1 ≤ m := by omega
      have h1 : 1 ≤ (m:ℝ)^(1/4:ℝ) := Real.one_le_rpow (by exact_mod_cast hm) (by norm_num)
      have h2 := Real.log_le_rpow_div (Nat.cast_nonneg m) (by norm_num : 0 < (1/4:ℝ))
      have h3 := harmonic_diff N m hN hm
      change ‖totientMassCorrection m * (harmonic (N/m):ℝ) - _‖ ≤ 5 * wt m
      rw [← mul_sub, norm_mul, Real.norm_eq_abs ((harmonic (N/m):ℝ) - _)]
      calc
        _ ≤ ‖totientMassCorrection m‖ * (5 * (m:ℝ) ^ (1/4:ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ = _ := by unfold wt; ring
  have hb := summable_wt.mul_left 5
  have hnorm := hb.of_nonneg_of_le (fun _ => norm_nonneg _) hmajor
  rw [squarefreeTotientMass_sum_eq, show (∑ d ∈ Icc 1 N, totientMassCorrection d*(harmonic (N/d):ℝ)) = ∑' d, b d from (tsum_eq_sum hz).symm]
  have he : (∑' d, totientMassCorrection d * Real.log N) = Real.log N := by
    rw [tsum_mul_right, sum_correction, one_mul]
  rw [← he, ← hs.tsum_sub ht, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hmajor hb)

theorem prefix_bound : ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 1 ≤ Q →
    |(∑ d ∈ Icc 1 Q, squarefreeTotientMass d) - Real.log Q| ≤ C := by
  have h : 0 ≤ ∑' d, 5 * wt d := tsum_nonneg (fun d => mul_nonneg (by norm_num) (wt_nonneg d))
  exact ⟨(∑' d, 5 * wt d) + 1, by linarith, fun Q hQ => (prefix_error Q hQ).trans (by linarith)⟩

-- Squarefree dyadic counting argument from DeepArcSecondMomentFloor (qmhou).
private theorem card_mult_Ioc (T m : ℕ) (hm : 0 < m) :
    ((Finset.Ioc T (2 * T)).filter (fun x => m ∣ x)).card ≤ T / m + 1 := by
  have hinj : ((Finset.Ioc T (2 * T)).filter (fun x => m ∣ x)).card ≤
      (Finset.Ioc (T / m) (2 * T / m)).card := by
    apply Finset.card_le_card_of_injOn (fun x => x / m)
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq] at hx
      obtain ⟨⟨h1, h2⟩, ⟨k, rfl⟩⟩ := hx
      simp only [Finset.coe_Ioc, Set.mem_Ioc]
      rw [Nat.mul_div_cancel_left _ hm]
      constructor
      · rw [Nat.div_lt_iff_lt_mul hm]
        nlinarith
      · rw [Nat.le_div_iff_mul_le hm]
        nlinarith
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq] at hx hy
      obtain ⟨_, ⟨k, rfl⟩⟩ := hx
      obtain ⟨_, ⟨l, rfl⟩⟩ := hy
      simp only [Nat.mul_div_cancel_left _ hm] at hxy
      rw [hxy]
  refine hinj.trans ?_
  rw [Nat.card_Ioc]
  have h1 : 2 * T / m ≤ 2 * (T / m) + 1 := by
    have : 2 * T < (2 * (T / m) + 2) * m := by
      have := Nat.lt_mul_div_succ T hm
      nlinarith [Nat.div_add_mod T m, Nat.mod_lt T hm]
    have := (Nat.div_lt_iff_lt_mul hm).mpr this
    omega
  omega

private theorem harm_bound (M : ℕ) :
    ∑ i ∈ Finset.range M, (1:ℝ) / (((i:ℝ) + 2) ^ 2) ≤ 2 / 3 - 1 / ((M:ℝ) + 3 / 2) := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hM : (0:ℝ) ≤ M := Nat.cast_nonneg M
    have : (1:ℝ) / (((M:ℝ) + 2) ^ 2) ≤ 1 / ((M:ℝ) + 3 / 2) - 1 / (((M + 1 : ℕ) : ℝ) + 3 / 2) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

private theorem sqf_block_count (T : ℕ) (hT : 72 ≤ T) :
    (T:ℝ) / 6 ≤ ((Finset.Ioc T (2 * T)).filter (fun x => Squarefree x)).card := by
  set M := Nat.sqrt (2 * T) with hM
  have hTr : (72:ℝ) ≤ T := by exact_mod_cast hT
  have hcover : (Finset.Ioc T (2 * T)).filter (fun x => ¬ Squarefree x) ⊆
      (Finset.range M).biUnion (fun i => (Finset.Ioc T (2 * T)).filter (fun x => (i + 2) * (i + 2) ∣ x)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hx
    obtain ⟨⟨h1, h2⟩, hns⟩ := hx
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨y, hy, hyd⟩ := hns
    have hy2 := hy.two_le
    have hyx : y * y ≤ x := Nat.le_of_dvd (by omega) hyd
    have hyM : y ≤ M := by
      rw [hM]
      apply Nat.le_sqrt.mpr
      nlinarith
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨y - 2, by omega, ⟨h1, h2⟩, ?_⟩
    have : y - 2 + 2 = y := by omega
    rw [this]
    exact hyd
  have hcard : (((Finset.Ioc T (2 * T)).filter (fun x => ¬ Squarefree x)).card : ℝ) ≤
      ∑ i ∈ Finset.range M, ((T:ℝ) / (((i:ℝ) + 2) ^ 2) + 1) := by
    have h1 := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have h2 : ((Finset.range M).sum fun i => ((Finset.Ioc T (2 * T)).filter
        (fun x => (i + 2) * (i + 2) ∣ x)).card) ≤
        (Finset.range M).sum fun i => (T / ((i + 2) * (i + 2)) + 1) :=
      Finset.sum_le_sum (fun i _ => card_mult_Ioc T _ (by positivity))
    have h3 := h1.trans h2
    have h4 : (((Finset.Ioc T (2 * T)).filter (fun x => ¬ Squarefree x)).card : ℝ) ≤
        ((∑ i ∈ Finset.range M, (T / ((i + 2) * (i + 2)) + 1) : ℕ) : ℝ) := by exact_mod_cast h3
    refine h4.trans ?_
    push_cast
    apply Finset.sum_le_sum
    intro i _
    have : ((T / ((i + 2) * (i + 2)) : ℕ) : ℝ) ≤ (T:ℝ) / (((i:ℝ) + 2) ^ 2) := by
      have := Nat.cast_div_le (α := ℝ) (m := T) (n := (i + 2) * (i + 2))
      push_cast at this
      calc _ ≤ _ := this
        _ = _ := by ring
    linarith
  have hsum : ∑ i ∈ Finset.range M, ((T:ℝ) / (((i:ℝ) + 2) ^ 2) + 1) ≤ 2 * (T:ℝ) / 3 + (M:ℝ) := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have : ∑ i ∈ Finset.range M, (T:ℝ) / (((i:ℝ) + 2) ^ 2) =
        (T:ℝ) * ∑ i ∈ Finset.range M, (1:ℝ) / (((i:ℝ) + 2) ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [this]
    have h1 := harm_bound M
    have h2 : (0:ℝ) < 1 / ((M:ℝ) + 3 / 2) := by positivity
    nlinarith
  have hMT : (M:ℝ) ≤ T / 6 := by
    have h1 : M * M ≤ 2 * T := Nat.sqrt_le (2 * T)
    have h2 : (M:ℝ) * M ≤ 2 * T := by exact_mod_cast h1
    by_contra hcon
    push Not at hcon
    nlinarith
  have htot : ((Finset.Ioc T (2 * T)).filter (fun x => Squarefree x)).card +
      ((Finset.Ioc T (2 * T)).filter (fun x => ¬ Squarefree x)).card = T := by
    rw [Finset.card_filter_add_card_filter_not]
    simp
    omega
  have htot' : (((Finset.Ioc T (2 * T)).filter (fun x => Squarefree x)).card : ℝ) +
      (((Finset.Ioc T (2 * T)).filter (fun x => ¬ Squarefree x)).card : ℝ) = T := by
    exact_mod_cast htot
  linarith

private theorem block_sum (T : ℕ) (hT : 72 ≤ T) :
    (1:ℝ) / 12 ≤ ∑ q ∈ (Finset.Ioc T (2 * T)).filter (fun x => Squarefree x), (1:ℝ) / q := by
  have hTr : (72:ℝ) ≤ T := by exact_mod_cast hT
  have hc := sqf_block_count T hT
  have : ∑ q ∈ (Finset.Ioc T (2 * T)).filter (fun x => Squarefree x), (1:ℝ) / (2 * T) ≤
      ∑ q ∈ (Finset.Ioc T (2 * T)).filter (fun x => Squarefree x), (1:ℝ) / q := by
    apply Finset.sum_le_sum
    intro q hq
    have hq' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
    have : (q:ℝ) ≤ 2 * T := by exact_mod_cast hq'.2
    have : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    apply one_div_le_one_div_of_le this
    assumption
  refine le_trans ?_ this
  rw [Finset.sum_const, nsmul_eq_mul]
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  nlinarith
theorem band_lower (Q : ℕ) (hQ : 144 ≤ Q) :
    (1:ℝ)/12 ≤ ∑ q ∈ Ioc (Q/2) Q, squarefreeTotientMass q := by
  classical
  let D := (Ioc (Q/2) (2*(Q/2))).filter Squarefree
  calc
    _ ≤ ∑ q ∈ D, (1:ℝ)/q := block_sum _ (by omega)
    _ ≤ ∑ q ∈ D, squarefreeTotientMass q := by
      apply sum_le_sum
      intro q hq
      have hs := (mem_filter.mp hq).2
      have ht : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero)
      rw [squarefreeTotientMass_apply]
      have hsq : (moebius q : ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hs
      rw [hsq]
      exact one_div_le_one_div_of_le (by exact_mod_cast ht) (by exact_mod_cast Nat.totient_le q)
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro q hq
        obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hq).1
        exact mem_Ioc.mpr ⟨h₁,by omega⟩
      · intro q _ _
        rw [squarefreeTotientMass_apply]
        positivity

end
end RedMassArithmetic

theorem Conjectures.Goldbach.RedTeamACircleAbsoluteMass :
    by
      classical
      exact
        let w := fun k : ℕ => if k.Prime then Real.log k else 0
        let e := fun x : ℝ => Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)
        let S := fun (n : ℕ) (t : ℝ) => ∑ k ∈ Finset.range (n+1), (w k : ℂ) * e (k*t)
        let A := fun (n Q : ℕ) (r : ℕ → ℕ → ℝ) => {t : ℝ | ∃ q a : ℕ,
          1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧ |t - (a:ℝ)/q| ≤ r q a * Q / ((q:ℝ)*n)}
        let mass := fun (n Q : ℕ) (r : ℕ → ℕ → ℝ) =>
          intervalIntegral ((A n Q r).indicator (fun t => ‖S n t‖^2)) (0:ℝ) 1 MeasureTheory.volume
        ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
          ∀ Q : ℕ, (Nat.log 2 (n+2))^2 ≤ Q → Q^12 ≤ n →
            (∀ r : ℕ → ℕ → ℝ, (∀ q a, 1/2 ≤ r q a ∧ r q a ≤ 2) →
              |mass n Q r - n * Real.log Q| ≤ C*n) ∧
            c*n ≤ mass n Q (fun _ _ => 2) - mass n Q (fun _ _ => 1/2) := by
  classical
  obtain ⟨A,hA,hlog⟩ := RedMassArithmetic.prefix_bound
  have hw (q : ℕ) : RedMassArithmetic.squarefreeTotientMass q = RedMassModel.weight q :=
    RedMassArithmetic.squarefreeTotientMass_apply q
  simp only [hw] at hlog
  let g : ℝ := 1 / (384*Real.pi^2)
  have hg : 0 < g := by dsimp [g]; positivity
  let ε := g/4
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨N,hN⟩ := RedMassComparison.compare LFunction_eq_zero_re ε hε
  refine ⟨ε+A+(4*A+4),g/2,by positivity,by positivity,max N (2^12),?_⟩
  intro n hn _ Q hcut hcap
  have h12 : 12 ≤ Nat.log 2 (n+2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hQ : 144 ≤ Q := le_trans (by exact_mod_cast Nat.pow_le_pow_left h12 2) hcut
  have hn' : 0 < n := by omega
  have hsep : 2*(2*Q)^2 < n := by
    have hp := Nat.pow_le_pow_right (show 0 < Q by omega) (show 3 ≤ 12 by decide)
    nlinarith only [hcap,hp,Nat.mul_le_mul_right (Q^2) hQ,
      (show 0 < Q^2 by positivity)]
  have hfour : 4*Q ≤ n := by nlinarith [Nat.mul_le_mul_right Q hQ]
  have hposQ : 0 < Q := by omega
  have hcmp := hN n (by omega) Q hposQ hcap hsep
  let F := RedMassGeometry.mass (RedMassTransfer.energy n) n Q
  have herr (s : ℝ) (hs : 1/2 ≤ s) (hs' : s ≤ 2) :
      |F (fun _ _ => s) - (n:ℝ)*Real.log Q| ≤ (ε+A+(4*A+4))*n := by
    have hclose := RedMassModel.close hposQ hfour hs hs' (hlog Q hposQ)
      (RedMassTransfer.weighted_prefix hA RedMassModel.weight_nonneg hlog Q)
    calc
      _ ≤ |F (fun _ _ => s) - RedMassModel.main n Q s| +
          |RedMassModel.main n Q s - (n:ℝ)*Real.log Q| := abs_sub_le .. 
      _ ≤ _ := by linarith only [hclose,hcmp s (by linarith) hs']
  change (∀ r : ℕ → ℕ → ℝ, _ → |F r - (n:ℝ)*Real.log Q| ≤ _) ∧
    g/2*(n:ℝ) ≤ F (fun _ _ => 2) - F (fun _ _ => 1/2)
  constructor
  · intro r hr
    have mono {u v : ℕ → ℕ → ℝ} (huv : ∀ q a, u q a ≤ v q a) : F u ≤ F v :=
      RedMassGeometry.mono_mass (RedMassTransfer.continuous_energy n) (fun t => sq_nonneg _) n Q huv
    have hlo : F (fun _ _ => 1/2) ≤ F r := mono (fun q a => (hr q a).1)
    have hhi : F r ≤ F (fun _ _ => 2) := mono (fun q a => (hr q a).2)
    exact abs_le.mpr ⟨by linarith only [hlo,(abs_le.mp (herr (1/2) le_rfl (by norm_num))).1],
      by linarith only [hhi,(abs_le.mp (herr 2 (by norm_num) le_rfl)).2]⟩
  · have hb := RedMassArithmetic.band_lower Q hQ
    simp only [hw] at hb
    have hgain := RedMassModel.gain hn' hb
    have h1 := (abs_le.mp (hcmp (1/2) (by norm_num) (by norm_num))).2
    have h2 := (abs_le.mp (hcmp 2 (by norm_num) le_rfl)).1
    change g/2*(n:ℝ) ≤ RedMassGeometry.mass _ _ _ _ - RedMassGeometry.mass _ _ _ _
    change _ ≤ ε * (n:ℝ) at h1
    have hgn : g*(n:ℝ) = ((1:ℝ)/12)*((n:ℝ)/(32*Real.pi^2)) := by unfold g; ring
    rw [← hgn] at hgain
    dsimp only [ε] at h1 h2
    linarith only [h1,h2,hgain]
