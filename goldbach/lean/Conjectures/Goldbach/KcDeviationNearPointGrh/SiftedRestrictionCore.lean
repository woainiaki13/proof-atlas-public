import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Conjectures.Erdos.P12
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Nat.Totient

-- GridAverage

namespace KcNearPointGrid

open MeasureTheory
open scoped BigOperators

lemma integral_unit_eq_sum_grid {q : ℕ} (hq : 1 ≤ q) (f : ℝ → ℝ)
    (hf : Continuous f) (hper : ∀ x, f (x + 1) = f x) :
    (∫ x in (0 : ℝ)..1, f x) =
      ∑ b ∈ Finset.range q, ∫ u in (-1 / (2 * (q : ℝ)))..(1 / (2 * (q : ℝ))),
        f ((b : ℝ) / (q : ℝ) + u) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  let δ : ℝ := 1 / (2 * (q : ℝ))
  have hshift : (∫ x in (0 : ℝ)..1, f x) = ∫ x in (-δ)..(1 - δ), f x := by
    have h1 : Function.Periodic f 1 := hper
    have h2 := h1.intervalIntegral_add_eq (-δ) 0
    simp only [zero_add] at h2
    rw [← h2]
    congr 1; ring
  rw [hshift]
  have hstep : ∀ k : ℕ,
      (∫ x in (-δ)..((k : ℝ) / (q : ℝ) - δ), f x) =
      ∑ b ∈ Finset.range k, ∫ u in (-δ)..δ, f ((b : ℝ) / (q : ℝ) + u) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hsub : (∫ u in (-δ)..δ, f ((k : ℝ) / (q : ℝ) + u)) =
          ∫ x in ((k : ℝ) / (q : ℝ) - δ)..(((k + 1 : ℕ) : ℝ) / (q : ℝ) - δ), f x := by
        rw [intervalIntegral.integral_comp_add_left f ((k : ℝ) / (q : ℝ))]
        have hlo_e : (k : ℝ) / (q : ℝ) + -δ = (k : ℝ) / (q : ℝ) - δ := by ring
        have hhi_e : (k : ℝ) / (q : ℝ) + δ = ((k + 1 : ℕ) : ℝ) / (q : ℝ) - δ := by
          push_cast; dsimp only [δ]; field_simp [hqR.ne']; ring
        rw [hlo_e, hhi_e]
      rw [hsub, intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  have hq_end : (q : ℝ) / (q : ℝ) - δ = 1 - δ := by rw [div_self hqR.ne']
  have hres := hstep q
  rw [hq_end] at hres
  simpa only [δ, neg_div] using hres

theorem integral_unit_le_of_grid_sum_le {q : ℕ} (hq : 1 ≤ q) (f : ℝ → ℝ)
    (hf : Continuous f) (hper : Function.Periodic f 1) (B : ℝ)
    (hgrid : ∀ u : ℝ, (∑ b ∈ Finset.range q, f ((b : ℝ) / (q : ℝ) + u)) ≤ B) :
    (∫ x in (0 : ℝ)..1, f x) ≤ B / (q : ℝ) := by
  let δ : ℝ := 1 / (2 * (q : ℝ))
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδord : -δ ≤ δ := by linarith
  have intterm (b : ℕ) :
      IntervalIntegrable (fun u : ℝ => f ((b : ℝ) / (q : ℝ) + u)) volume (-δ) δ :=
    (hf.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hint : IntervalIntegrable
      (fun u => ∑ b ∈ Finset.range q, f ((b : ℝ) / (q : ℝ) + u)) volume (-δ) δ :=
    (continuous_finsetSum _ (fun _ _ => hf.comp (continuous_const.add continuous_id))).intervalIntegrable _ _
  have hsplit :
      (∫ x in (0 : ℝ)..1, f x) =
        ∑ b ∈ Finset.range q, ∫ u in (-δ)..δ, f ((b : ℝ) / (q : ℝ) + u) := by
    simpa only [δ, neg_div] using integral_unit_eq_sum_grid hq f hf hper
  rw [hsplit, ← intervalIntegral.integral_finsetSum (fun b _ => intterm b)]
  calc
    _ ≤ ∫ _ in (-δ)..δ, B := intervalIntegral.integral_mono_on hδord hint
      (continuous_const.intervalIntegrable _ _) (fun u _ => hgrid u)
    _ = B / (q : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      dsimp [δ]
      field_simp
      ring

end KcNearPointGrid

-- TranslatedRestriction

open scoped Classical BigOperators

namespace Erdos12Proof

variable {ι κ : Type*}

theorem translated_logarithmic_sifted_dual_bound (m : ι → ℕ) [Fintype ι] (S : Finset κ) (c : κ → ℂ) (a : κ → ℝ)
    (T : Finset ℤ) (hprime : ∀ i, (m i).Prime)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (hc : 0 < coefficientEnergy S c)
    (N δ z L : ℝ) (hδ : 0 < δ) (hz : 1 < z) (hN : z ^ 4 ≤ N)
    (hinterval : ∀ n ∈ T, L ≤ (n : ℝ) ∧ (n : ℝ) ≤ L + N)
    (hsifted : ∀ n ∈ T, ∀ i, (n : ZMod (m i)) ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      δ ≤ dist (a i : UnitAddCircle) (a j : UnitAddCircle)) :
    (∑ n ∈ T, ‖trigPolynomial S c a n‖ ^ 2) ≤
      dualRestrictionConstant * ((N + δ⁻¹) / sieveMass m z) *
        Real.log (2 * coefficientRatio S c) * coefficientEnergy S c := by
  classical
  let : ∀ i, NeZero (m i) := fun i => ⟨(hprime i).ne_zero⟩
  have hC := intervalMajorantConstant_pos
  let R := coefficientRatio S c
  let x := sieveRemovalCutoff R
  let small := Finset.univ.filter (fun i => (m i : ℝ) ≤ x)
  let mBig : {i // i ∉ small} → ℕ := fun i => m i
  have hR : 1 ≤ R := coefficientRatio_ge_one S c hc
  have hx25 : 25 ≤ x := by exact le_max_left 25 ((2 * R) ^ 2)
  have hxq : (2 * R) ^ 2 ≤ x := by exact le_max_right 25 ((2 * R) ^ 2)
  have hq : 0 < 2 * R := by linarith
  have hm1 : ∀ i, 1 < m i := fun i => (hprime i).one_lt
  have hinj : Function.Injective m := by
    intro i j hij
    by_contra hne
    have hself := hcop i j hne
    rw [← hij] at hself
    have hone : m i = 1 := by simpa only [Nat.coprime_self] using hself
    have := hm1 i
    omega
  have hbig (i : {i // i ∉ small}) : x < (mBig i : ℝ) := by
    have hi := i.property
    simpa only [small, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hi
  have hbig25 : ∀ i, 25 ≤ mBig i := by
    intro i
    exact_mod_cast hx25.trans (hbig i).le
  have hbigq : ∀ i, (2 * R) ^ 2 ≤ (mBig i : ℝ) := fun i => hxq.trans (hbig i).le
  have hbigcop : ∀ i j, i ≠ j → (mBig i).Coprime (mBig j) := by
    intro i j hij
    exact hcop i j (fun hval => hij (Subtype.ext hval))
  have hbase := translated_sifted_dual_bound mBig S c a T hbig25 hbigcop
    (2 * R) hq hbigq N δ z L hδ hz hN hinterval (fun n hn i => hsifted n hn i) hsep
  have hG := sieveMass_pos hm1 hz
  have hGbig := sieveMass_pos (m := mBig) (fun i => hm1 i) hz
  have hremove := sieveMass_small_prime_removal m hm1 small hinj.injOn
    (fun i _ => hprime i) x z (by linarith) hz
      (fun i hi => (Finset.mem_filter.mp hi).2)
  have hlog := sieveRemovalCutoff_log_bound hR
  have hcompare : sieveMass m z ≤
      (5 * primeRemovalConstant * Real.log (2 * R)) * sieveMass mBig z := by
    apply hremove.trans
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog primeRemovalConstant_pos.le) hGbig.le
    convert h using 1
    ring
  have hinverse : 1 / sieveMass mBig z ≤
      (5 * primeRemovalConstant * Real.log (2 * R)) / sieveMass m z := by
    apply (div_le_div_iff₀ hGbig hG).mpr
    simpa only [one_mul] using hcompare
  have hA : 0 ≤ N + δ⁻¹ := by
    have hN0 := (pow_nonneg (by linarith : (0 : ℝ) ≤ z) 4).trans hN
    exact add_nonneg hN0 (inv_nonneg.mpr hδ.le)
  have hfactor : 0 ≤ 5 * intervalMajorantConstant * (N + δ⁻¹) / sieveMass mBig z := by
    positivity
  have hbase2 : (∑ n ∈ T, ‖trigPolynomial S c a n‖ ^ 2) ≤
      (5 * intervalMajorantConstant * (N + δ⁻¹) / sieveMass mBig z) *
        (2 * coefficientEnergy S c) := by
    apply hbase.trans
    exact mul_le_mul_of_nonneg_left (coefficient_correction_bound S c hc) hfactor
  calc
    _ ≤ (5 * intervalMajorantConstant * (N + δ⁻¹) / sieveMass mBig z) *
        (2 * coefficientEnergy S c) := hbase2
    _ = (5 * intervalMajorantConstant * (N + δ⁻¹) * (2 * coefficientEnergy S c)) *
        (1 / sieveMass mBig z) := by ring
    _ ≤ (5 * intervalMajorantConstant * (N + δ⁻¹) * (2 * coefficientEnergy S c)) *
        ((5 * primeRemovalConstant * Real.log (2 * R)) / sieveMass m z) :=
      mul_le_mul_of_nonneg_left hinverse (by positivity)
    _ = _ := by unfold dualRestrictionConstant R; ring

theorem translated_fourier_level_set_bound (m : ι → ℕ) [Fintype ι] (S : Finset κ) (a : κ → ℝ) (T : Finset ℤ) (b : ℤ → ℂ)
    (hprime : ∀ i, (m i).Prime) (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (N δ z t L : ℝ) (hδ : 0 < δ) (hz : 1 < z) (hN : z ^ 4 ≤ N) (ht : 0 < t)
    (hS : S.Nonempty)
    (hinterval : ∀ n ∈ T, L ≤ (n : ℝ) ∧ (n : ℝ) ≤ L + N)
    (hsifted : ∀ n ∈ T, ∀ i, (n : ZMod (m i)) ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      δ ≤ dist (a i : UnitAddCircle) (a j : UnitAddCircle))
    (hlevel : ∀ i ∈ S, t ≤ ‖finiteFourierSum T b (a i)‖) :
    t ^ 2 * S.card ≤ dualRestrictionConstant * ((N + δ⁻¹) / sieveMass m z) *
      Real.log (2 * (S.card : ℝ)) * coefficientEnergy T b := by
  classical
  let F := fun i => finiteFourierSum T b (a i)
  let c := fun i => aligningPhase (F i)
  have hunit : ∀ i ∈ S, ‖c i‖ = 1 := by
    intro i hi
    apply aligningPhase_norm
    exact norm_ne_zero_iff.mp (ne_of_gt (ht.trans_le (hlevel i hi)))
  have hcard : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have henergy := coefficientEnergy_unit S c hunit
  have hratio := coefficientRatio_unit S c hS hunit
  have hdu := translated_logarithmic_sifted_dual_bound m S c a T hprime hcop
    (by rw [henergy]; exact hcard) N δ z L hδ hz hN hinterval hsifted hsep
  rw [henergy, hratio] at hdu
  have hnorm : ‖∑ i ∈ S, c i * F i‖ = ∑ i ∈ S, ‖F i‖ := by
    have heq : (∑ i ∈ S, c i * F i) = ((∑ i ∈ S, ‖F i‖ : ℝ) : ℂ) := by
      simp only [c, aligningPhase_mul, Complex.ofReal_sum]
    rw [heq]
    exact Complex.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg (F i))
  have hcs := finite_pairing_cauchy_sq T b (fun n => trigPolynomial S c a n)
  rw [← finiteFourier_pairing S c a T b] at hcs
  change ‖∑ i ∈ S, c i * F i‖ ^ 2 ≤ coefficientEnergy T b *
    (∑ n ∈ T, ‖trigPolynomial S c a n‖ ^ 2) at hcs
  rw [hnorm] at hcs
  have hlower : t * (S.card : ℝ) ≤ ∑ i ∈ S, ‖F i‖ := by
    calc
      _ = ∑ i ∈ S, t := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum hlevel
  have hfull := (pow_le_pow_left₀ (mul_nonneg ht.le hcard.le) hlower 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_left hdu (coefficientEnergy_nonneg T b)))
  apply (mul_le_mul_iff_of_pos_right hcard).mp
  calc
    (t ^ 2 * (S.card : ℝ)) * (S.card : ℝ) = (t * (S.card : ℝ)) ^ 2 := by ring
    _ ≤ _ := hfull
    _ = _ := by ring

theorem translated_fourier_normalized_log_levels {κ : Type*} (m : ι → ℕ) [Fintype ι]
    (S : Finset κ) (a : κ → ℝ) (T : Finset ℤ) (b : ℤ → ℂ)
    (hprime : ∀ i, (m i).Prime) (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (hb : 0 < coefficientEnergy T b)
    (N δ z L : ℝ) (hδ : 0 < δ) (hz : 1 < z) (hN : z ^ 4 ≤ N)
    (hinterval : ∀ n ∈ T, L ≤ (n : ℝ) ∧ (n : ℝ) ≤ L + N)
    (hsifted : ∀ n ∈ T, ∀ i, (n : ZMod (m i)) ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      δ ≤ dist (a i : UnitAddCircle) (a j : UnitAddCircle)) :
    HasLogarithmicLevels S
      (fun i => ‖finiteFourierSum T b (a i)‖ ^ 2 / fourierEnergyScale m T b N δ z) := by
  have hK := fourierEnergyScale_pos m T b hprime hb N δ z hδ hz hN
  intro E hES hE t ht hbound
  let level := Real.sqrt (fourierEnergyScale m T b N δ z * t)
  have hlevelpos : 0 < level := Real.sqrt_pos.mpr (mul_pos hK ht)
  have hlarge : ∀ i ∈ E, level ≤ ‖finiteFourierSum T b (a i)‖ := by
    intro i hi
    apply (Real.sqrt_le_left (norm_nonneg _)).mpr
    have h := (le_div_iff₀ hK).mp (hbound i hi)
    simpa only [mul_comm] using h
  have hlevel := translated_fourier_level_set_bound m E a T b hprime hcop N δ z level L hδ hz hN
    hlevelpos hE hinterval hsifted (fun i hi j hj hij => hsep i (hES hi) j (hES hj) hij) hlarge
  apply (mul_le_mul_iff_of_pos_left hK).mp
  calc
    fourierEnergyScale m T b N δ z * (t * E.card) = level ^ 2 * E.card := by
      dsimp [level]
      rw [Real.sq_sqrt (mul_nonneg hK.le ht.le)]
      ring
    _ ≤ _ := hlevel
    _ = _ := by unfold fourierEnergyScale; ring

theorem translated_sifted_restriction_positive_energy {κ : Type*} (m : ι → ℕ) [Fintype ι]
    (S : Finset κ) (a : κ → ℝ) (T : Finset ℤ) (b : ℤ → ℂ)
    (hprime : ∀ i, (m i).Prime) (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (hb : 0 < coefficientEnergy T b) (q : ℝ) (hq : 2 < q)
    (N δ z L : ℝ) (hδ : 0 < δ) (hz : 1 < z) (hN : z ^ 4 ≤ N)
    (hinterval : ∀ n ∈ T, L ≤ (n : ℝ) ∧ (n : ℝ) ≤ L + N)
    (hsifted : ∀ n ∈ T, ∀ i, (n : ZMod (m i)) ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      δ ≤ dist (a i : UnitAddCircle) (a j : UnitAddCircle)) :
    (∑ i ∈ S, ‖finiteFourierSum T b (a i)‖ ^ q) ≤
      normalizedMomentConstant q * (fourierEnergyScale m T b N δ z) ^ (q / 2) := by
  let K := fourierEnergyScale m T b N δ z
  let v := fun i => ‖finiteFourierSum T b (a i)‖ ^ 2 / K
  let r := q / 2
  let p := (r + 1) / 2
  have hr : 1 < r := by dsimp [r]; linarith
  have hp : 1 < p := by dsimp [p]; linarith
  have hpr : p < r := by dsimp [p]; linarith
  have hK : 0 < K := fourierEnergyScale_pos m T b hprime hb N δ z hδ hz hN
  have hv : ∀ i ∈ S, 0 ≤ v i := fun i _ => div_nonneg (sq_nonneg _) hK.le
  have hlevels : HasLogarithmicLevels S v :=
    translated_fourier_normalized_log_levels m S a T b hprime hcop hb N δ z L hδ hz hN hinterval hsifted hsep
  have hmoment := finite_logarithmic_level_moment S v hv hlevels hp hpr
  have hterm (i : κ) : ‖finiteFourierSum T b (a i)‖ ^ q = (v i) ^ r * K ^ r := by
    calc
      _ = (‖finiteFourierSum T b (a i)‖ ^ 2) ^ r := by
        rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
        congr 1
        dsimp [r]
        ring
      _ = (v i * K) ^ r := by rw [div_mul_cancel₀ _ hK.ne']
      _ = _ := Real.mul_rpow (div_nonneg (sq_nonneg _) hK.le) hK.le
  calc
    _ = (∑ i ∈ S, (v i) ^ r) * K ^ r := by simp only [hterm, Finset.sum_mul]
    _ ≤ ((logarithmicTailConstant p) ^ p / (1 - p / r)) * K ^ r :=
      mul_le_mul_of_nonneg_right hmoment (Real.rpow_nonneg hK.le _)
    _ = _ := rfl

theorem translated_sifted_restriction_moment {κ : Type*} (m : ι → ℕ) [Fintype ι]
    (S : Finset κ) (a : κ → ℝ) (T : Finset ℤ) (b : ℤ → ℂ)
    (hprime : ∀ i, (m i).Prime) (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (q : ℝ) (hq : 2 < q) (N δ z L : ℝ) (hδ : 0 < δ) (hz : 1 < z) (hN : z ^ 4 ≤ N)
    (hinterval : ∀ n ∈ T, L ≤ (n : ℝ) ∧ (n : ℝ) ≤ L + N)
    (hsifted : ∀ n ∈ T, ∀ i, (n : ZMod (m i)) ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      δ ≤ dist (a i : UnitAddCircle) (a j : UnitAddCircle)) :
    (∑ i ∈ S, ‖finiteFourierSum T b (a i)‖ ^ q) ≤
      restrictionMomentConstant q *
        (((N + δ⁻¹) / sieveMass m z) * coefficientEnergy T b) ^ (q / 2) := by
  classical
  have hG := sieveMass_pos (fun i => (hprime i).one_lt) hz
  have hN0 : 0 < N := lt_of_lt_of_le (pow_pos (by linarith : (0 : ℝ) < z) 4) hN
  have hX : 0 ≤ ((N + δ⁻¹) / sieveMass m z) * coefficientEnergy T b :=
    mul_nonneg (div_nonneg (add_nonneg hN0.le (inv_nonneg.mpr hδ.le)) hG.le)
      (coefficientEnergy_nonneg T b)
  by_cases hb : 0 < coefficientEnergy T b
  · have h := translated_sifted_restriction_positive_energy m S a T b hprime hcop hb q hq
      N δ z L hδ hz hN hinterval hsifted hsep
    convert h using 1
    unfold fourierEnergyScale restrictionMomentConstant
    rw [mul_assoc dualRestrictionConstant ((N + δ⁻¹) / sieveMass m z) (coefficientEnergy T b),
      Real.mul_rpow dualRestrictionConstant_pos.le hX]
    ring
  · have hzero : coefficientEnergy T b = 0 := le_antisymm (le_of_not_gt hb) (coefficientEnergy_nonneg T b)
    have hbzero : ∀ n ∈ T, b n = 0 := by
      intro n hn
      have hle := Finset.single_le_sum (fun i _ => sq_nonneg ‖b i‖) hn
      have hs : ‖b n‖ ^ 2 = 0 := by
        change ‖b n‖ ^ 2 ≤ coefficientEnergy T b at hle
        linarith [sq_nonneg ‖b n‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hs)
    have hFzero : ∀ x, finiteFourierSum T b x = 0 := by
      intro x
      exact Finset.sum_eq_zero (fun n hn => by rw [hbzero n hn, zero_mul])
    simp only [hFzero, norm_zero, Real.zero_rpow (by linarith : q ≠ 0), Finset.sum_const_zero]
    exact mul_nonneg (restrictionMomentConstant_pos hq).le (Real.rpow_nonneg hX _)

theorem translated_sifted_restriction_lq {ι κ : Type*} [Fintype ι] (m : ι → ℕ)
    (S : Finset κ) (a : κ → ℝ) (T : Finset ℤ) (b : ℤ → ℂ)
    (hprime : ∀ i, (m i).Prime) (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (q : ℝ) (hq : 2 < q) (N δ z L : ℝ) (hδ : 0 < δ) (hz : 1 < z) (hN : z ^ 4 ≤ N)
    (hinterval : ∀ n ∈ T, L ≤ (n : ℝ) ∧ (n : ℝ) ≤ L + N)
    (hsifted : ∀ n ∈ T, ∀ i, (n : ZMod (m i)) ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      δ ≤ dist (a i : UnitAddCircle) (a j : UnitAddCircle)) :
    (∑ i ∈ S, ‖finiteFourierSum T b (a i)‖ ^ q) ^ (1 / q) ≤
      (restrictionMomentConstant q) ^ (1 / q) *
        Real.sqrt (((N + δ⁻¹) / sieveMass m z) * coefficientEnergy T b) := by
  have hq0 : 0 < q := by linarith
  have hG := sieveMass_pos (fun i => (hprime i).one_lt) hz
  have hN0 : 0 < N := lt_of_lt_of_le (pow_pos (by linarith : (0 : ℝ) < z) 4) hN
  have hX : 0 ≤ ((N + δ⁻¹) / sieveMass m z) * coefficientEnergy T b :=
    mul_nonneg (div_nonneg (add_nonneg hN0.le (inv_nonneg.mpr hδ.le)) hG.le)
      (coefficientEnergy_nonneg T b)
  have hmoment := translated_sifted_restriction_moment m S a T b hprime hcop q hq
    N δ z L hδ hz hN hinterval hsifted hsep
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) q)) hmoment
    (one_div_pos.mpr hq0).le
  have hexponent : (q / 2) * (1 / q) = (1 / 2 : ℝ) := by field_simp
  rw [Real.mul_rpow (restrictionMomentConstant_pos hq).le (Real.rpow_nonneg hX (q / 2)),
    ← Real.rpow_mul hX, hexponent, ← Real.sqrt_eq_rpow] at h
  exact h

end Erdos12Proof

-- ContinuousRestriction

open scoped BigOperators Classical
open MeasureTheory Erdos12Proof

namespace KcNearContinuous

private theorem grid_separated {k : ℕ} (hk : 1 ≤ k) (u : ℝ)
    (i : ℕ) (hi : i ∈ Finset.range k) (j : ℕ) (hj : j ∈ Finset.range k)
    (hij : i ≠ j) :
    1 / (k : ℝ) ≤ dist (((i : ℝ) / k + u : ℝ) : UnitAddCircle)
      (((j : ℝ) / k + u : ℝ) : UnitAddCircle) := by
  letI : NeZero k := ⟨by omega⟩
  have hvi : (i : ZMod k).val = i := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
  have hvj : (j : ZMod k).val = j := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]
  have hne : (i : ZMod k) ≠ (j : ZMod k) := by
    intro h
    apply hij
    simpa only [hvi, hvj] using congrArg ZMod.val h
  have hs := cyclicFrequency_separated hne
  simpa only [cyclicFrequency, hvi, hvj, neg_div, AddCircle.coe_neg,
    dist_neg_neg, AddCircle.coe_add, dist_add_right] using hs

theorem integral_sifted_moment {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (T : Finset ℤ) (b : ℤ → ℂ)
    (hprime : ∀ i, (m i).Prime) (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (v : ℝ) (hv : 2 < v) (N z L : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hz : 1 < z) (hN : z ^ 4 ≤ N)
    (hinterval : ∀ n ∈ T, L ≤ (n : ℝ) ∧ (n : ℝ) ≤ L + N)
    (hsifted : ∀ n ∈ T, ∀ i, (n : ZMod (m i)) ≠ 0) :
    (∫ x in (0 : ℝ)..1, ‖finiteFourierSum T b x‖ ^ v) ≤
      restrictionMomentConstant v *
        (((N + k) / sieveMass m z) * coefficientEnergy T b) ^ (v/2) / k := by
  have hc : Continuous (finiteFourierSum T b) := by
    unfold finiteFourierSum unitExp
    fun_prop
  have hp : Function.Periodic (fun x ↦ ‖finiteFourierSum T b x‖ ^ v) 1 := by
    intro x
    have hx : finiteFourierSum T b (x+1) = finiteFourierSum T b x := by
      unfold finiteFourierSum
      apply Finset.sum_congr rfl
      intro n _
      simp only [add_mul, one_mul, unitExp_add, unitExp_int, mul_one]
    exact congrArg (fun y : ℂ => ‖y‖^v) hx
  have hv0 : 0 ≤ v := by linarith
  refine KcNearPointGrid.integral_unit_le_of_grid_sum_le hk _
    (hc.norm.rpow_const (fun _ => Or.inr hv0)) hp _ ?_
  intro u
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h := translated_sifted_restriction_moment m (Finset.range k)
    (fun i : ℕ ↦ (i : ℝ) / k + u) T b hprime hcop v hv N (1 / (k : ℝ)) z L
    (one_div_pos.mpr hkR) hz hN hinterval hsifted (grid_separated hk u)
  simpa only [one_div, inv_inv] using h

theorem log_free_integral {T : Finset ℤ} {b : ℤ → ℂ}
    {v D L B : ℝ} (k : ℕ) (hk : 1 ≤ k) (hv : 2 < v)
    (hD : roughSieveThreshold ≤ D) (hDk : D ≤ k) (hB : 0 ≤ B)
    (hinterval : ∀ n ∈ T, L ≤ (n:ℝ) ∧ (n:ℝ) ≤ L+k)
    (hsifted : ∀ n ∈ T, ∀ p ∈ primesThrough D, (n : ZMod p) ≠ 0)
    (hen : coefficientEnergy T b ≤ B*k*Real.log D) :
    (∫ x in (0:ℝ)..1, ‖finiteFourierSum T b x‖^v) ≤
      restrictionMomentConstant v * (2*B/(fullSieveDensityConstant/8))^(v/2) *
        (k:ℝ)^(v-1) := by
  classical
  let m := fun p : primesThrough D => (p:ℕ)
  let G := sieveMass m (restrictionSieveLevel D k)
  let c := fullSieveDensityConstant/8
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hcv : 0 < c := div_pos fullSieveDensityConstant_pos (by norm_num)
  have hd0 := roughSieveThreshold_pos.trans_le hD
  have hlog := (roughSieveThreshold_log hD).1
  have hlog0 : 0 < Real.log D := by linarith
  have hφ (p : primesThrough D) : (m p).Prime := ((mem_primesThrough hd0.le).mp p.property).1
  have hcop (p q : primesThrough D) (hn : p ≠ q) : (m p).Coprime (m q) := by
    exact (Nat.coprime_primes (hφ p) (hφ q)).mpr (fun h => hn (Subtype.ext h))
  obtain ⟨hs,_,hs4,_⟩ := restrictionSieveLevel_properties D k hd0 hDk hlog
  have hraw := integral_sifted_moment m T b hφ hcop v hv k _ L k hk hs hs4
    hinterval (fun n hn p => hsifted n hn p p.property)
  have hl : c * Real.log D ≤ G := by
    dsimp only [G,m,c]
    rw [finitePrimeSieveMass_eq]
    exact fullSieve_density_rough D k hD hDk
  have hG := (mul_pos hcv hlog0).trans_le hl
  have hdiv : coefficientEnergy T b / G ≤ B*k/c := by
    rw [div_le_div_iff₀ hG hcv]
    have h1 := mul_le_mul_of_nonneg_right hen hcv.le
    have h2 := mul_le_mul_of_nonneg_left hl (mul_nonneg hB hk0.le)
    linarith [show B*(k:ℝ)*Real.log D*c=B*k*(c*Real.log D) by ring]
  have hbase : (((k:ℝ)+k)/G)*coefficientEnergy T b ≤ (2*B/c)*(k:ℝ)^2 := by
    have h0 := mul_le_mul_of_nonneg_left hdiv (show (0:ℝ) ≤ k+k by positivity)
    convert h0 using 1 <;> ring
  have hrpow := Real.rpow_le_rpow
    (mul_nonneg (div_nonneg (by positivity : (0:ℝ) ≤ k+k) hG.le) (coefficientEnergy_nonneg T b))
    hbase (by linarith : 0 ≤ v/2)
  have hsimpl : ((2*B/c)*(k:ℝ)^2)^(v/2) = (2*B/c)^(v/2) * (k:ℝ)^v := by
    rw [Real.mul_rpow (by positivity) (sq_nonneg _)]
    congr 1
    rw [← Real.rpow_natCast (k:ℝ) 2, ← Real.rpow_mul hk0.le]
    congr 1
    push_cast
    ring
  calc
    _ ≤ restrictionMomentConstant v * ((((k:ℝ)+k)/G)*coefficientEnergy T b)^(v/2) / k :=
      hraw
    _ ≤ restrictionMomentConstant v * ((2*B/c)*(k:ℝ)^2)^(v/2) / k :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (restrictionMomentConstant_pos hv).le) hk0.le
    _ = _ := by rw [hsimpl,Real.rpow_sub_one hk0.ne']; dsimp [c]; ring

theorem lift_to_haar (T : Finset ℤ) (b : ℤ → ℂ) (v : ℝ) :
    (∫ x : UnitAddCircle, ‖∑ n ∈ T, b n * fourier n x‖ ^ v ∂AddCircle.haarAddCircle) =
      ∫ x in (0:ℝ)..1, ‖finiteFourierSum T b x‖ ^ v := by
  rw [AddCircle.integral_haarAddCircle]
  simp only [inv_one, one_smul]
  rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
  apply intervalIntegral.integral_congr
  intro x _
  apply congrArg (fun y : ℂ => ‖y‖ ^ v)
  unfold finiteFourierSum
  apply Finset.sum_congr rfl
  intro n _
  rw [fourier_coe_apply, unitExp]
  congr 2
  push_cast
  ring

end KcNearContinuous

-- WheelEnergy

open Finset Erdos12Proof
open scoped BigOperators
namespace KcNearWheelEnergy

theorem ratio_eq_inverse (z : ℕ) :
    ((primorial z : ℕ) : ℝ)/((primorial z).totient : ℝ) = (primeEulerProduct z)⁻¹ := by
  have hsets : (primorial z).primeFactors = primesThrough (z:ℝ) := by
    rw [primeFactors_primorial]
    ext p
    rw [Nat.mem_primesLE, mem_primesThrough (by positivity)]
    exact ⟨fun h => ⟨h.2,by exact_mod_cast h.1⟩, fun h => ⟨by exact_mod_cast h.2,h.1⟩⟩
  have hp : 0 < (primorial z : ℝ) := Nat.cast_pos.mpr (primorial_pos z)
  have he : 0 < primeEulerProduct z := primeEulerProduct_pos _
  have heq : ((primorial z).totient:ℝ) = (primorial z:ℝ)*
      ∏ p ∈ (primorial z).primeFactors, (1 - (p:ℝ)⁻¹) := by
    have hh := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors (primorial z))
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub,
      Rat.cast_one, Rat.cast_inv] using hh
  rw [hsets] at heq
  have heq' : ((primorial z).totient:ℝ) = (primorial z:ℝ)*primeEulerProduct z := by
    simpa only [primeEulerProduct,primesThrough,one_div] using heq
  rw [heq']
  field_simp

theorem ratio_bound : ∃ C : ℝ, 0 < C ∧ ∀ z : ℕ, 2 ≤ z →
    (primorial z:ℝ)/(primorial z).totient ≤ C*Real.log z := by
  obtain ⟨C,hC,hu⟩ := inverse_primeEulerProduct_bound
  exact ⟨C,hC,fun z hz => (ratio_eq_inverse z).le.trans (hu z (by exact_mod_cast hz))⟩

theorem energy (V N : ℕ) (hV : 0 < V) (hVN : V ≤ N)
    (T : Finset ℕ) (hT : T ⊆ Icc 1 N) :
    ∑ t ∈ T, (if t.Coprime V then (V:ℝ)/V.totient else 0)^2 ≤
      2*(N:ℝ)*((V:ℝ)/V.totient) := by
  classical
  let k := (V:ℝ)/V.totient
  have hp : (0:ℝ) < V.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hV)
  have hv : (0:ℝ) < V := Nat.cast_pos.mpr hV
  let S := T.filter fun t => V.Coprime t
  have hrew : (∑ t ∈ T, (if t.Coprime V then (V:ℝ)/V.totient else 0)^2) = S.card*k^2 := by
    change _ = (S.card:ℝ) * k^2
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t.Coprime V
    · have hrt : V.Coprime t := ht.symm
      split_ifs <;> first | rfl | contradiction
    · have hnt : ¬V.Coprime t := fun g => ht g.symm
      split_ifs <;> first | contradiction | norm_num [k]
  have hs : S ⊆ (Ico 1 (1+N)).filter (fun t => V.Coprime t) := by
    intro t ht
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp ht
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp (hT hm)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1,by omega⟩,hc⟩
  have hc := (Finset.card_le_card hs).trans (Nat.Ico_filter_coprime_le 1 N hV.ne')
  have hcR : (S.card:ℝ) ≤ (V.totient:ℝ)*(((N/V:ℕ):ℝ)+1) := by exact_mod_cast hc
  have hd : (((N/V:ℕ):ℝ))*(V:ℝ) ≤ (N:ℝ) := by exact_mod_cast Nat.div_mul_le_self N V
  have hnn : (V:ℝ) ≤ N := by exact_mod_cast hVN
  rw [hrew]
  calc
    _ ≤ ((V.totient:ℝ)*(((N/V:ℕ):ℝ)+1))*k^2 :=
      mul_le_mul_of_nonneg_right hcR (sq_nonneg _)
    _ = ((((N/V:ℕ):ℝ))*(V:ℝ)+V)*k := by dsimp [k]; field_simp <;> ring
    _ ≤ 2*(N:ℝ)*k := mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hv.le hp.le)

end KcNearWheelEnergy
