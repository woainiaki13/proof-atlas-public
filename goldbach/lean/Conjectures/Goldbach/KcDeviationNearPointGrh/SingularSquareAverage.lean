import Mathlib
import Conjectures.Erdos.P12
import Conjectures.Goldbach.KcDeviationNearPointGrh.SingularSampleExceptions

/-!
Adapted from the Goldbach proof repository module KcDeviationSingularSeriesSquareAverage,
commit dd7f781c708aae27f32ab7cb28596c44e7c6452e.
The residue-count argument uses the Brun--Titchmarsh theorem from Erdos P12.
-/

open scoped BigOperators

namespace KcNearPointSquare

noncomputable def twin (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

noncomputable def series (n : ℕ) : ℝ :=
  2 * (∏' p : ℕ, twin p) *
    ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

noncomputable def weight (q : ℕ) : ℝ := (9 : ℝ) ^ q.primeFactors.card / (q : ℝ)

noncomputable def moduli (n : ℕ) : Finset ℕ :=
  ((n.primeFactors.filter (fun p => 2 < p)).powerset).image fun s => ∏ p ∈ s, p

private theorem twin_bounds (p : ℕ) : 0 ≤ twin p ∧ twin p ≤ 1 := by
  unfold twin
  split_ifs with h
  · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p from h.2)
    have hsq : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hdiv : (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 := div_le_self zero_le_one hsq
    exact ⟨sub_nonneg.mpr hdiv, sub_le_self _ (by positivity)⟩
  · norm_num

private theorem twin_prod_bounds : 0 ≤ (∏' p : ℕ, twin p) ∧ (∏' p : ℕ, twin p) ≤ 1 := by
  refine ⟨tprod_nonneg (fun p => (twin_bounds p).1), ?_⟩
  by_cases h : Multipliable twin
  · have hbound : ∀ F : Finset ℕ, ∏ p ∈ F, twin p ≤ (1 : ℝ) := by
      intro F
      induction F using Finset.induction_on with
      | empty => simp
      | insert p F hp ih =>
        rw [Finset.prod_insert hp]
        have hnonneg := Finset.prod_nonneg (s := F) (fun p _ => (twin_bounds p).1)
        exact (mul_le_mul_of_nonneg_right (twin_bounds p).2 hnonneg).trans (by simpa using ih)
    exact le_of_tendsto' h.hasProd hbound
  · rw [tprod_eq_one_of_not_multipliable h]

private theorem prime_product_property {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s := Nat.primeFactors_prod hp

private theorem moduli_spec {n q : ℕ} (hq : q ∈ moduli n) :
    Squarefree q ∧ ¬ (2 ∣ q) ∧ q ∣ n := by
  classical
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hq
  have hsub : s ⊆ n.primeFactors.filter (fun p => 2 < p) := Finset.mem_powerset.mp hs
  have hsub' : s ⊆ n.primeFactors := fun p hp => (Finset.mem_filter.mp (hsub hp)).1
  have hprime : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hsub' hp)
  have hf := prime_product_property hprime
  refine ⟨?_, ?_, (Finset.prod_dvd_prod_of_subset s n.primeFactors id hsub').trans
    (Nat.prod_primeFactors_dvd n)⟩
  · simpa only [hf] using Nat.squarefree_prod_primeFactors (∏ p ∈ s, p)
  · intro htwo
    have hne : (∏ p ∈ s, p) ≠ 0 := (Finset.prod_pos (fun p hp => (hprime p hp).pos)).ne'
    have hmem := (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo, hne⟩)
    rw [hf] at hmem
    exact (lt_irrefl 2) (Finset.mem_filter.mp (hsub hmem)).2

private theorem card_moduli_le (n : ℕ) : (moduli n).card ≤ 2 ^ n.primeFactors.card := by
  classical
  calc
    (moduli n).card ≤ ((n.primeFactors.filter (fun p => 2 < p)).powerset).card :=
      Finset.card_image_le
    _ = 2 ^ (n.primeFactors.filter (fun p => 2 < p)).card := Finset.card_powerset _
    _ ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by decide) (Finset.card_filter_le _ _)

private theorem local_square_le (p : ℕ) (hp : 2 < p) :
    (((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 ≤ 1 + 9 / (p : ℝ) := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p from hp)
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  have he : (9 * (((p : ℝ) - 2) ^ 2) - (p : ℝ) * (2 * (p : ℝ) - 3)) =
      ((p : ℝ) - 3) * (7 * (p : ℝ) - 12) := by ring
  have h : 0 ≤ ((p : ℝ) - 3) * (7 * (p : ℝ) - 12) := mul_nonneg (by linarith) (by linarith)
  rw [div_pow, div_le_iff₀ (pow_pos hp2 _)]
  apply (le_of_mul_le_mul_right ?_ hp0)
  have hc : (9 / (p : ℝ)) * (p : ℝ) = 9 := div_mul_cancel₀ _ hp0.ne'
  rw [mul_right_comm, add_mul, one_mul, hc]
  nlinarith only [he, h]

private theorem prod_weight {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, 9 / (p : ℝ)) = weight (∏ p ∈ s, p) := by
  rw [Finset.prod_div_distrib, weight, prime_product_property hp, Finset.prod_const, Nat.cast_prod]

private theorem weight_nonneg (q : ℕ) : 0 ≤ weight q := by
  unfold weight
  positivity

private theorem series_sq_le (n : ℕ) : series n ^ 2 ≤ 4 * ∑ q ∈ moduli n, weight q := by
  classical
  let F := n.primeFactors.filter (fun p => 2 < p)
  have hF : ∀ p ∈ F, p.Prime ∧ 2 < p := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  have hB := twin_prod_bounds
  have hC : (2 * (∏' p : ℕ, twin p)) ^ 2 ≤ (4 : ℝ) := by nlinarith [mul_nonneg hB.1 (sub_nonneg.mpr hB.2)]
  have hprod : (∏ p ∈ F, (((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2) ≤
      ∏ p ∈ F, (1 + 9 / (p : ℝ)) := by
    exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun p hp => local_square_le p (hF p hp).2)
  have hsum : (∏ p ∈ F, (1 + 9 / (p : ℝ))) = ∑ q ∈ moduli n, weight q := by
    rw [Finset.prod_one_add]
    symm
    unfold moduli
    change (∑ q ∈ F.powerset.image (fun s => ∏ p ∈ s, p), weight q) = _
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro s hs
      exact (prod_weight (fun p hp => (hF p (Finset.mem_powerset.mp hs hp)).1)).symm
    · intro a ha b hb hab
      have hp₁ : ∀ p ∈ a, p.Prime := fun p hp => (hF p (Finset.mem_powerset.mp ha hp)).1
      have hp₂ : ∀ p ∈ b, p.Prime := fun p hp => (hF p (Finset.mem_powerset.mp hb hp)).1
      have he : (∏ p ∈ a, p) = ∏ p ∈ b, p := hab
      exact (prime_product_property hp₁).symm.trans (he ▸ prime_product_property hp₂)
  unfold series
  change ((2 * (∏' p : ℕ, twin p)) * ∏ p ∈ F, _) ^ 2 ≤ _
  rw [mul_pow, ← Finset.prod_pow]
  exact (mul_le_mul hC hprod (by positivity) (by norm_num)).trans_eq (congrArg (fun t => 4 * t) hsum)

end KcNearPointSquare

namespace KcNearPointSquareRoots

open scoped BigOperators

private theorem card_pow_eq_prime {p d : ℕ} [NeZero p] (hp : p.Prime)
    (hd : 0 < d) (b : ZMod p) :
    (Finset.univ.filter (fun r : ZMod p => r ^ d = b)).card ≤ d := by
  let : Fact p.Prime := ⟨hp⟩
  let P : Polynomial (ZMod p) := Polynomial.X ^ d - Polynomial.C b
  have hP : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hd b
  have hsub : (Finset.univ.filter (fun r : ZMod p => r ^ d = b)).val ≤ P.roots := by
    apply Finset.val_le_iff_val_subset.mpr
    intro r hr
    rw [Polynomial.mem_roots hP]
    change P.eval r = 0
    simpa [P, sub_eq_zero] using (Finset.mem_filter.mp hr).2
  exact (Multiset.card_le_card hsub).trans (Polynomial.card_roots_X_pow_sub_C hd b)

private theorem prime_residues_injective {q : ℕ} [NeZero q] (hq : Squarefree q) :
    Function.Injective (fun (r : ZMod q) (p : q.primeFactors) =>
      ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property) (ZMod (p : ℕ)) r) := by
  intro x y hxy
  let k := (x - y).val
  have hpdvd (p : ℕ) (hp : p ∈ q.primeFactors) : p ∣ k := by
    let f := ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p)
    have he : f x = f y := congrFun hxy ⟨p, hp⟩
    have hz : f (x - y) = 0 := by rw [map_sub, he, sub_self]
    apply (ZMod.natCast_eq_zero_iff k p).mp
    have hk : (k : ZMod q) = x - y := ZMod.natCast_zmod_val _
    rw [← map_natCast f, hk, hz]
  have hqk : q ∣ k := by
    by_cases hk : k = 0
    · simp [hk]
    · have hsub : q.primeFactors ⊆ k.primeFactors := by
        intro p hp
        exact (Nat.prime_of_mem_primeFactors hp).mem_primeFactors (hpdvd p hp) hk
      exact (Nat.prod_primeFactors_of_squarefree hq) ▸
        (Nat.prod_primeFactors_dvd_iff hk).mpr hsub
  exact sub_eq_zero.mp <| (ZMod.natCast_zmod_val (x - y)).symm.trans
    ((ZMod.natCast_eq_zero_iff k q).mpr hqk)

theorem card_pow_eq_squarefree {q d : ℕ} [NeZero q] (hq : Squarefree q)
    (hd : 0 < d) (b : ZMod q) :
    (Finset.univ.filter (fun r : ZMod q => r ^ d = b)).card ≤ d ^ q.primeFactors.card := by
  classical
  let s : Finset (ZMod q) := Finset.univ.filter (fun r : ZMod q => r ^ d = b)
  let (p : q.primeFactors) : NeZero (p : ℕ) :=
    ⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  let f (p : q.primeFactors) : ZMod q →+* ZMod (p : ℕ) :=
    ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property) _
  let t (p : q.primeFactors) : Finset (ZMod (p : ℕ)) :=
    Finset.univ.filter (fun r => r ^ d = f p b)
  let g (r : s) (p : q.primeFactors) : t p :=
    ⟨f p r, by
      have hr : (r : ZMod q) ^ d = b := (Finset.mem_filter.mp r.property).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((f p).map_pow r d).symm.trans
        (congrArg (f p) hr)⟩⟩
  have hg : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    apply prime_residues_injective hq
    funext p
    exact congrArg Subtype.val (congrFun hxy p)
  change s.card ≤ d ^ q.primeFactors.card
  calc
    s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ Fintype.card (∀ p : q.primeFactors, t p) := Fintype.card_le_of_injective g hg
    _ = ∏ p : q.primeFactors, (t p).card := by rw [Fintype.card_pi]; simp only [Fintype.card_coe]
    _ ≤ ∏ _p : q.primeFactors, d := by
      apply Finset.prod_le_prod
      intro p _
      exact card_pow_eq_prime (Nat.prime_of_mem_primeFactors p.property) hd (f p b)
    _ = d ^ q.primeFactors.card := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]

end KcNearPointSquareRoots

namespace KcNearPointSquareWeights

open scoped BigOperators

/-- A fixed weight per distinct prime factor grows more slowly than any positive power.
Adapted from `pow_card_primeFactors_le` in
`Conjectures/Cuts/Task0a83664c6fa01bf1c458c676.lean`. -/
theorem pow_primeFactors_card_le (K ε : ℝ) (hK : 1 ≤ K) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → K ^ n.primeFactors.card ≤ C * (n : ℝ) ^ ε := by
  let B : ℕ := ⌈K ^ (1 / ε)⌉₊
  refine ⟨K ^ B, by positivity, ?_⟩
  intro n hn
  let small := n.primeFactors.filter (fun p => p < B)
  let large := n.primeFactors.filter (fun p => ¬ p < B)
  have hcard : n.primeFactors.card = small.card + large.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hsmall : K ^ small.card ≤ K ^ B := by
    apply pow_le_pow_right₀ hK
    have hsub : small ⊆ Finset.range B := fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  have hlarge : K ^ large.card ≤ (n : ℝ) ^ ε := by
    rw [← Finset.prod_const]
    calc
      (∏ _p ∈ large, K) ≤ ∏ p ∈ large, (p : ℝ) ^ ε := by
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
        have hBp : B ≤ p := Nat.le_of_not_gt (Finset.mem_filter.mp hp).2
        have hthreshold : K ^ (1 / ε) ≤ (p : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hBp)
        have hb := Real.rpow_le_rpow (by positivity) hthreshold hε.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one] at hb
      _ = (∏ p ∈ large, (p : ℝ)) ^ ε := by
        have hprod (s : Finset ℕ) :
            (∏ p ∈ s, (p : ℝ) ^ ε) = (∏ p ∈ s, (p : ℝ)) ^ ε := by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
              Real.mul_rpow (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)]
        exact hprod large
      _ ≤ (n : ℝ) ^ ε := by
        apply Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) _ hε.le
        have hdvd : (∏ p ∈ large, p) ∣ n :=
          (Finset.prod_dvd_prod_of_subset large n.primeFactors id (Finset.filter_subset _ _)).trans
            (Nat.prod_primeFactors_dvd n)
        rw [← Nat.cast_prod]
        exact_mod_cast Nat.le_of_dvd hn hdvd
  rw [hcard, pow_add]
  exact mul_le_mul hsmall hlarge (by positivity) (by positivity)

/-- After division by the square, the weight is bounded by a summable power. -/
theorem pow_primeFactors_card_div_sq_le (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q →
      K ^ q.primeFactors.card / (q : ℝ) ^ (2 : ℕ) ≤ C * (q : ℝ) ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := pow_primeFactors_card_le K (1 / 2) hK (by norm_num)
  refine ⟨C, hC, fun q hq => ?_⟩
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  calc
    _ ≤ (C * (q : ℝ) ^ (1 / 2 : ℝ)) / (q : ℝ) ^ (2 : ℕ) :=
      div_le_div_of_nonneg_right (hbound q hq) (sq_nonneg _)
    _ = _ := by
      rw [mul_div_assoc, ← Real.rpow_sub_natCast hqR.ne' (1 / 2) 2]
      norm_num

/-- The singular-series weight bound applies to every positive modulus. -/
theorem singular_weight_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q →
      (18 * (d : ℝ)) ^ q.primeFactors.card / (q : ℝ) ^ (2 : ℕ) ≤
        C * (q : ℝ) ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := pow_primeFactors_card_div_sq_le
    (max 1 (18 * (d : ℝ))) (le_max_left _ _)
  refine ⟨C, hC, fun q hq => ?_⟩
  exact (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (le_max_right 1 (18 * (d : ℝ))) _)
    (sq_nonneg _)).trans (hbound q hq)

end KcNearPointSquareWeights

open MeasureTheory

namespace KcNearPointSquareAP

noncomputable def primes (Y : ℝ) : Finset ℕ :=
  (Finset.Icc (Nat.floor Y + 1) (Nat.floor (2 * Y))).filter (fun r : ℕ => Nat.Prime r)

def CountBound (K : ℝ) : Prop :=
  ∀ {Y : ℝ}, 2 ≤ Y → ∀ {q : ℕ}, Squarefree q → (q : ℝ) ≤ Y ^ (1 / 4 : ℝ) →
  ∀ a : ZMod q, (((primes Y).filter (fun r : ℕ => (r : ZMod q) = a)).card : ℝ) ≤
    K * (Y / ((q.totient : ℝ) * Real.log Y))

theorem card_primes_le {K : ℝ} (hK : CountBound K) {Y : ℝ} (hY : 2 ≤ Y) :
    ((primes Y).card : ℝ) ≤ K * (Y / Real.log Y) := by
  have h1 : (1 : ℝ) ≤ Y ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have h := hK hY (q := 1) squarefree_one (by simpa using h1) (1 : ZMod 1)
  have hfilter : (primes Y).filter (fun r : ℕ => (r : ZMod 1) = 1) = primes Y :=
    Finset.filter_true_of_mem (fun _ _ => Subsingleton.elim _ _)
  rwa [hfilter, Nat.totient_one, Nat.cast_one, one_mul] at h

theorem log_quotient_le_integral {Y : ℝ} (hY : 2 ≤ Y) :
    Y / Real.log Y ≤ 2 * ∫ z in Y..(2 * Y), (1 / Real.log z) := by
  have hYpos : 0 < Y := by linarith
  have hY1 : 1 < Y := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos hY1
  have hlog2Y : 0 < Real.log (2 * Y) := Real.log_pos (by linarith)
  have hlog : Real.log (2 * Y) ≤ 2 * Real.log Y := by
    rw [Real.log_mul (by norm_num) hYpos.ne']
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hY]
  have hends : Y ≤ 2 * Y := by linarith
  have hg : IntervalIntegrable (fun z : ℝ => 1 / Real.log z) volume Y (2 * Y) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hends]
    intro z hz
    have hz1 : 1 < z := hY1.trans_le hz.1
    exact (continuousAt_const.div (Real.continuousAt_log (by linarith))
      (Real.log_pos hz1).ne').continuousWithinAt
  have hc : IntervalIntegrable (fun _ : ℝ => 1 / Real.log (2 * Y)) volume Y (2 * Y) :=
    continuous_const.intervalIntegrable _ _
  have hi := intervalIntegral.integral_mono_on hends hc hg (fun z hz =>
    div_le_div_of_nonneg_left zero_le_one (Real.log_pos (hY1.trans_le hz.1))
      (Real.log_le_log (hYpos.trans_le hz.1) hz.2))
  rw [intervalIntegral.integral_const, show 2 * Y - Y = Y by ring] at hi
  have hi' : Y / Real.log (2 * Y) ≤ ∫ z in Y..(2 * Y), (1 / Real.log z) := by
    simpa [smul_eq_mul, div_eq_mul_inv] using hi
  have hhalf : Y / (2 * Real.log Y) ≤ Y / Real.log (2 * Y) :=
    div_le_div_of_nonneg_left hYpos.le hlog2Y hlog
  have heq : Y / Real.log Y = 2 * (Y / (2 * Real.log Y)) := by
    field_simp
  rw [heq]
  exact mul_le_mul_of_nonneg_left (hhalf.trans hi') (by norm_num)

end KcNearPointSquareAP

open scoped BigOperators

namespace KcNearPointSquare

private def shifted (d M : ℕ) (ν : ℤ) (r : ℕ) : ℕ :=
  ((M : ℤ) + 2 * ν * (r : ℤ) ^ d).natAbs

private theorem squarefree_totient_lower {q : ℕ} (hq : Squarefree q) :
    (q : ℝ) ≤ (2 : ℝ) ^ q.primeFactors.card * (q.totient : ℝ) := by
  have hqpos : 0 < q := Nat.pos_of_ne_zero hq.ne_zero
  have he : q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
    apply Nat.eq_of_mul_eq_mul_right hqpos
    simpa only [Nat.prod_primeFactors_of_squarefree hq, Nat.mul_comm] using
      Nat.totient_mul_prod_primeFactors q
  have hprod : (∏ p ∈ q.primeFactors, p) ≤ ∏ p ∈ q.primeFactors, 2 * (p - 1) := by
    refine Finset.prod_le_prod fun p hp => ?_
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  rw [Nat.prod_primeFactors_of_squarefree hq, Finset.prod_mul_distrib,
    Finset.prod_const, ← he] at hprod
  exact_mod_cast hprod

private theorem shift_residue_count {K Y : ℝ} (hK : 0 ≤ K) (hcount : KcNearPointSquareAP.CountBound K)
    (hY : 2 ≤ Y) {d M q : ℕ} (hd : 0 < d) (hq : Squarefree q) (hqOdd : ¬ (2 ∣ q))
    (hqY : (q : ℝ) ≤ Y ^ (1 / 4 : ℝ)) (ν : ℤ) (hν : ν = 1 ∨ ν = -1) :
    ((((KcNearPointSquareAP.primes Y).filter (fun r => q ∈ moduli (shifted d M ν r))).card : ℝ)) ≤
      (d : ℝ) ^ q.primeFactors.card * (K * (Y / ((q.totient : ℝ) * Real.log Y))) := by
  classical
  let : NeZero q := ⟨hq.ne_zero⟩
  have hu2 : IsUnit (2 : ZMod q) := by
    exact (ZMod.isUnit_iff_coprime 2 q).mpr (Nat.prime_two.coprime_iff_not_dvd.mpr hqOdd)
  have huν : IsUnit (ν : ZMod q) := by
    rcases hν with rfl | rfl <;> simp
  obtain ⟨u, hu⟩ : IsUnit ((2 : ZMod q) * (ν : ZMod q)) := hu2.mul huν
  let b : ZMod q := ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (-(M : ZMod q))
  let T := (Finset.univ : Finset (ZMod q)).filter (fun a => a ^ d = b)
  let R := KcNearPointSquareAP.primes Y
  let Rq := R.filter (fun r => q ∈ moduli (shifted d M ν r))
  let B (a : ZMod q) := R.filter (fun r : ℕ => (r : ZMod q) = a)
  have hmaps : ∀ r ∈ Rq, (r : ZMod q) ∈ T := by
    intro r hr
    have hmem := Finset.mem_filter.mp hr
    have hdiv := (moduli_spec hmem.2).2.2
    have hz : (M : ZMod q) + (u : ZMod q) * (r : ZMod q) ^ d = 0 := by
      rw [hu]
      have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd ((M : ℤ) + 2 * ν * (r : ℤ) ^ d) q).mpr
        (Int.natCast_dvd.mpr hdiv)
      push_cast at hh
      exact hh
    have hp : (u : ZMod q) * (r : ZMod q) ^ d = -(M : ZMod q) := by
      apply eq_neg_of_add_eq_zero_left
      simpa only [add_comm] using hz
    have hc : (r : ZMod q) ^ d = b := (Units.eq_inv_mul_iff_mul_eq u).2 hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
  have hsub : Rq ⊆ T.biUnion B := by
    intro r hr
    exact Finset.mem_biUnion.mpr ⟨(r : ZMod q), hmaps r hr,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, rfl⟩⟩
  have hT : T.card ≤ d ^ q.primeFactors.card := KcNearPointSquareRoots.card_pow_eq_squarefree hq hd b
  let U : ℝ := K * (Y / ((q.totient : ℝ) * Real.log Y))
  have hU0 : 0 ≤ U := by
    have hl : 0 < Real.log Y := Real.log_pos (by linarith)
    dsimp [U]
    positivity
  change (Rq.card : ℝ) ≤ (d : ℝ) ^ q.primeFactors.card * U
  calc
    (Rq.card : ℝ) ≤ ((T.biUnion B).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ a ∈ T, ((B a).card : ℝ) := by exact_mod_cast (Finset.card_biUnion_le (s := T) (t := B))
    _ ≤ ∑ _a ∈ T, U := Finset.sum_le_sum fun a _ => hcount hY hq hqY a
    _ = (T.card : ℝ) * U := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hT) hU0

end KcNearPointSquare

namespace KcNearPointSquare

private theorem small_moduli_sum_le (d : ℕ) (hd : 0 < d) :
    ∃ A : ℝ, 0 < A ∧ ∀ {K Y : ℝ}, 0 ≤ K → KcNearPointSquareAP.CountBound K →
      2 ≤ Y → ∀ (M : ℕ) (ν : ℤ), (ν = 1 ∨ ν = -1) →
      (∑ r ∈ KcNearPointSquareAP.primes Y,
        ∑ q ∈ (moduli (shifted d M ν r)).filter (fun q : ℕ => (q : ℝ) ≤ Y ^ (1 / 4 : ℝ)),
          weight q) ≤ K * (Y / Real.log Y) * A := by
  classical
  obtain ⟨F, hF, hf⟩ := KcNearPointSquareWeights.singular_weight_le d
  let f (q : ℕ) : ℝ := (q : ℝ) ^ (-(3 / 2) : ℝ)
  have hf0 (q : ℕ) : 0 ≤ f q := by
    dsimp [f]
    positivity
  have hfs : Summable f := by
    dsimp [f]
    exact Real.summable_nat_rpow.mpr (by norm_num)
  let A : ℝ := F * (1 + ∑' q : ℕ, f q)
  have hfs0 : 0 ≤ ∑' q : ℕ, f q := tsum_nonneg hf0
  have hA : 0 < A := mul_pos hF (by linarith only [hfs0])
  refine ⟨A, hA, ?_⟩
  intro K Y hK hcount_bound hY M ν hν
  let R := KcNearPointSquareAP.primes Y
  let B : ℝ := Y ^ (1 / 4 : ℝ)
  let Q := (Finset.Icc 1 ⌊B⌋₊).filter (fun q => Squarefree q ∧ ¬ (2 ∣ q))
  let G : ℝ := K * (Y / Real.log Y)
  have hlog : 0 < Real.log Y := Real.log_pos (by linarith)
  have hG : 0 ≤ G := by
    dsimp [G]
    positivity
  have hB0 : 0 ≤ B := Real.rpow_nonneg (by linarith) _
  have hsmall (r : ℕ) :
      (∑ q ∈ (moduli (shifted d M ν r)).filter (fun q : ℕ => (q : ℝ) ≤ B), weight q) =
        ∑ q ∈ Q, if q ∈ moduli (shifted d M ν r) then weight q else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext q
    simp only [Q, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hm, hle⟩
      obtain ⟨hs, ho, _⟩ := moduli_spec hm
      exact ⟨⟨⟨Nat.pos_of_ne_zero hs.ne_zero, Nat.le_floor hle⟩, hs, ho⟩, hm⟩
    · rintro ⟨⟨⟨_, hle⟩, _⟩, hm⟩
      exact ⟨hm, (Nat.cast_le.mpr hle).trans (Nat.floor_le hB0)⟩
  have hexchange :
      (∑ r ∈ R, ∑ q ∈ (moduli (shifted d M ν r)).filter (fun q : ℕ => (q : ℝ) ≤ B), weight q) =
      ∑ q ∈ Q, weight q * ((R.filter (fun r => q ∈ moduli (shifted d M ν r))).card : ℝ) := by
    simp_rw [hsmall]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_filter]
    simp [mul_comm]
  have hbound (q : ℕ) (hq : q ∈ Q) :
      weight q * ((R.filter (fun r => q ∈ moduli (shifted d M ν r))).card : ℝ) ≤ G * (F * f q) := by
    obtain ⟨hI, hsf, hodd⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1, hqB⟩ := Finset.mem_Icc.mp hI
    have hqpos : 0 < (q : ℝ) := Nat.cast_pos.mpr hq1
    have hφpos : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
    have hqY : (q : ℝ) ≤ B := (Nat.cast_le.mpr hqB).trans (Nat.floor_le hB0)
    have hcount := shift_residue_count hK hcount_bound hY (M := M) hd hsf hodd hqY ν hν
    have hφ : (q.totient : ℝ)⁻¹ ≤ (2 : ℝ) ^ q.primeFactors.card / (q : ℝ) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hφpos hqpos, one_mul]
      exact squarefree_totient_lower hsf
    calc
      _ ≤ weight q * ((d : ℝ) ^ q.primeFactors.card *
          (K * (Y / ((q.totient : ℝ) * Real.log Y)))) :=
        mul_le_mul_of_nonneg_left hcount (weight_nonneg q)
      _ = G * (((9 : ℝ) ^ q.primeFactors.card * (d : ℝ) ^ q.primeFactors.card / (q : ℝ)) *
          (q.totient : ℝ)⁻¹) := by
        dsimp [G, weight]
        field_simp
      _ ≤ G * (((9 : ℝ) ^ q.primeFactors.card * (d : ℝ) ^ q.primeFactors.card / (q : ℝ)) *
          ((2 : ℝ) ^ q.primeFactors.card / (q : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hφ (by positivity)) hG
      _ = G * ((18 * (d : ℝ)) ^ q.primeFactors.card / (q : ℝ) ^ 2) := by
        rw [show (18 : ℝ) * (d : ℝ) = 9 * (d : ℝ) * 2 by ring, mul_pow, mul_pow]
        field_simp
      _ ≤ G * (F * f q) := mul_le_mul_of_nonneg_left (hf q hq1) hG
  change (∑ r ∈ R, ∑ q ∈ (moduli (shifted d M ν r)).filter (fun q : ℕ => (q : ℝ) ≤ B), weight q) ≤ G * A
  rw [hexchange]
  calc
    _ ≤ ∑ q ∈ Q, G * (F * f q) := Finset.sum_le_sum hbound
    _ = G * (F * ∑ q ∈ Q, f q) := by rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ G * A := by
      apply mul_le_mul_of_nonneg_left _ hG
      apply mul_le_mul_of_nonneg_left _ hF.le
      exact (hfs.sum_le_tsum Q (fun q _ => hf0 q)).trans (by linarith)

end KcNearPointSquare

open scoped BigOperators

namespace KcNearPointSquare

private theorem large_moduli_sum_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Y : ℝ}, 2 ≤ Y → ∀ {M r : ℕ},
      (M : ℝ) ≤ Y ^ (4 * d) → (r : ℝ) ≤ 2 * Y →
      ∀ ν : ℤ, (ν = 1 ∨ ν = -1) →
        (∑ q ∈ (moduli (shifted d M ν r)).filter (fun q : ℕ => Y ^ (1 / 4 : ℝ) < (q : ℝ)),
          weight q) ≤ B := by
  let A : ℝ := 1 + 2 * (2 : ℝ) ^ d
  let ε : ℝ := 1 / (16 * (d : ℝ))
  have hdR : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨C, hC, hbound⟩ := KcNearPointSquareWeights.pow_primeFactors_card_le 18 ε (by norm_num) hε
  refine ⟨C * A ^ ε, by positivity, ?_⟩
  intro Y hY M r hM hr ν hν
  have hYp : 0 < Y := by linarith
  have hYone : 1 ≤ Y := by linarith
  have hT : 0 < Y ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hYp _
  let n := shifted d M ν r
  let F := (moduli n).filter (fun q : ℕ => Y ^ (1 / 4 : ℝ) < (q : ℝ))
  change (∑ q ∈ F, weight q) ≤ _
  by_cases h0 : n = 0
  · have hm : moduli n = {1} := by simp [h0, moduli]
    have ht : 1 ≤ Y ^ (1 / 4 : ℝ) := Real.one_le_rpow hYone (by norm_num)
    have hF : F = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hq, hqY⟩ := Finset.mem_filter.mp hq
      rw [hm, Finset.mem_singleton] at hq
      exact (not_lt_of_ge ht) (by simpa [hq] using hqY)
    rw [hF, Finset.sum_empty]
    positivity
  have hFcard : F.card ≤ 2 ^ n.primeFactors.card :=
    (Finset.card_filter_le _ _).trans (card_moduli_le n)
  have hFcardR : (F.card : ℝ) ≤ (2 : ℝ) ^ n.primeFactors.card := by exact_mod_cast hFcard
  have hterm {q : ℕ} (hq : q ∈ F) :
      weight q ≤ (9 : ℝ) ^ n.primeFactors.card / Y ^ (1 / 4 : ℝ) := by
    obtain ⟨hqm, hqY⟩ := Finset.mem_filter.mp hq
    have hcard := Finset.card_le_card (Nat.primeFactors_mono (moduli_spec hqm).2.2 h0)
    calc
      weight q ≤ (9 : ℝ) ^ n.primeFactors.card / (q : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hcard) (Nat.cast_nonneg _)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hT hqY.le
  have hshiftNat : n ≤ M + 2 * r ^ d := by
    have hνabs : ν.natAbs = 1 := by rcases hν with rfl | rfl <;> decide
    dsimp [n, shifted]
    simpa only [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow, hνabs, mul_one,
      show (2 : ℤ).natAbs = 2 from rfl] using
        (Int.natAbs_add_le (M : ℤ) (2 * ν * (r : ℤ) ^ d))
  have hshift : (n : ℝ) ≤ (M : ℝ) + 2 * (r : ℝ) ^ d := by exact_mod_cast hshiftNat
  have hrpow : (r : ℝ) ^ d ≤ (2 * Y) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hr _
  have hYpow : Y ^ d ≤ Y ^ (4 * d) := pow_le_pow_right₀ hYone (by omega)
  have hsize : (n : ℝ) ≤ A * Y ^ (4 * d) := calc
    _ ≤ (M : ℝ) + 2 * (r : ℝ) ^ d := hshift
    _ ≤ Y ^ (4 * d) + 2 * (2 * Y) ^ d := add_le_add hM (mul_le_mul_of_nonneg_left hrpow (by norm_num))
    _ = Y ^ (4 * d) + 2 * (2 : ℝ) ^ d * Y ^ d := by rw [mul_pow, mul_assoc]
    _ ≤ Y ^ (4 * d) + 2 * (2 : ℝ) ^ d * Y ^ (4 * d) := by
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hYpow (show 0 ≤ 2 * (2 : ℝ) ^ d by positivity))
    _ = _ := by dsimp [A]; ring
  have he : ((4 * d : ℕ) : ℝ) * ε = 1 / 4 := by
    push_cast
    dsimp [ε]
    field_simp [hdR.ne']
    ring
  have hpower : (Y ^ (4 * d)) ^ ε = Y ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hYp.le, he]
  have hnpower : (n : ℝ) ^ ε ≤ A ^ ε * Y ^ (1 / 4 : ℝ) := calc
    _ ≤ (A * Y ^ (4 * d)) ^ ε := Real.rpow_le_rpow (Nat.cast_nonneg _) hsize hε.le
    _ = _ := by rw [Real.mul_rpow hA.le (by positivity), hpower]
  calc
    _ ≤ ∑ _q ∈ F, (9 : ℝ) ^ n.primeFactors.card / Y ^ (1 / 4 : ℝ) :=
      Finset.sum_le_sum fun _ hq => hterm hq
    _ = (F.card : ℝ) * ((9 : ℝ) ^ n.primeFactors.card / Y ^ (1 / 4 : ℝ)) := by simp
    _ ≤ (2 : ℝ) ^ n.primeFactors.card * ((9 : ℝ) ^ n.primeFactors.card / Y ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_right hFcardR (div_nonneg (by positivity) hT.le)
    _ = (18 : ℝ) ^ n.primeFactors.card / Y ^ (1 / 4 : ℝ) := by
      rw [← mul_div_assoc, ← mul_pow]
      norm_num
    _ ≤ C * (A ^ ε * Y ^ (1 / 4 : ℝ)) / Y ^ (1 / 4 : ℝ) :=
      div_le_div_of_nonneg_right
        ((hbound n (Nat.pos_of_ne_zero h0)).trans (mul_le_mul_of_nonneg_left hnpower hC.le)) hT.le
    _ = C * A ^ ε := by rw [← mul_assoc, mul_div_cancel_right₀ _ hT.ne']

end KcNearPointSquare

open scoped BigOperators

namespace KcNearPointSquare

private theorem square_average (hAP : ∃ K : ℝ, 0 < K ∧ KcNearPointSquareAP.CountBound K)
    (d : ℕ) (hd : 2 ≤ d) :
    ∃ (C M0 : ℝ), 0 < C ∧ 3 ≤ M0 ∧ ∀ (M : ℕ), Even M → M0 ≤ (M : ℝ) →
      ∀ (Y : ℝ), (M : ℝ) ^ (1 / (4 * (d : ℝ))) ≤ Y → Y ≤ 3 * (M : ℝ) →
      ∀ ν : ℤ, (ν = 1 ∨ ν = -1) →
      (∑ r ∈ KcNearPointSquareAP.primes Y, series (shifted d M ν r) ^ 2) ≤
        C * ∫ z in Y..(2 * Y), (1 / Real.log z) := by
  classical
  obtain ⟨K, hK, hcount⟩ := hAP
  obtain ⟨A, hA, hsmall⟩ := small_moduli_sum_le d (by omega)
  obtain ⟨B, hB, hlarge⟩ := large_moduli_sum_le d hd
  refine ⟨8 * K * (A + B), max 3 ((2 : ℝ) ^ (4 * d)), by positivity, le_max_left _ _, ?_⟩
  intro M _hEven hM Y hYlo _hYhi ν hν
  have hdR : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h4d : 0 < 4 * (d : ℝ) := by positivity
  have hcast : ((4 * d : ℕ) : ℝ) = 4 * (d : ℝ) := by push_cast; rfl
  have hMtwo : (2 : ℝ) ^ (4 * d) ≤ (M : ℝ) := (le_max_right _ _).trans hM
  have hroot : (((2 : ℝ) ^ (4 * d)) ^ (1 / (4 * (d : ℝ)))) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hcast,
      mul_comm, one_div_mul_cancel h4d.ne', Real.rpow_one]
  have hY : 2 ≤ Y := by
    have h := Real.rpow_le_rpow (by positivity) hMtwo
      (show 0 ≤ (1 / (4 * (d : ℝ))) by positivity)
    exact (hroot ▸ h).trans hYlo
  have hMpow : (M : ℝ) ≤ Y ^ (4 * d) := by
    have he : ((M : ℝ) ^ (1 / (4 * (d : ℝ)))) ^ (4 * d) = (M : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M), hcast,
        one_div_mul_cancel h4d.ne', Real.rpow_one]
    rw [← he]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg M) _) hYlo _
  let R := KcNearPointSquareAP.primes Y
  let F (r : ℕ) := moduli (shifted d M ν r)
  let T := Y ^ (1 / 4 : ℝ)
  let small (r : ℕ) := (F r).filter (fun q : ℕ => (q : ℝ) ≤ T)
  let large (r : ℕ) := (F r).filter (fun q : ℕ => T < (q : ℝ))
  have hsplit (r : ℕ) :
      (∑ q ∈ F r, weight q) = (∑ q ∈ small r, weight q) + (∑ q ∈ large r, weight q) := by
    dsimp only [small, large]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : (q : ℝ) ≤ T
    · simp [h, not_lt.mpr h]
    · simp [h, lt_of_not_ge h]
  have htail : (∑ r ∈ R, ∑ q ∈ large r, weight q) ≤ (R.card : ℝ) * B := calc
    _ ≤ ∑ _r ∈ R, B := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hr' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
      have hrY : (r : ℝ) ≤ 2 * Y := (Nat.cast_le.mpr hr').trans (Nat.floor_le (by linarith))
      exact hlarge hY hMpow hrY ν hν
    _ = _ := by simp
  have hmain : (∑ r ∈ R, ∑ q ∈ F r, weight q) ≤ K * (Y / Real.log Y) * (A + B) := calc
    _ = (∑ r ∈ R, ∑ q ∈ small r, weight q) + ∑ r ∈ R, ∑ q ∈ large r, weight q := by
      simp only [hsplit, Finset.sum_add_distrib]
    _ ≤ K * (Y / Real.log Y) * A + (R.card : ℝ) * B := by
      exact add_le_add (hsmall hK.le hcount hY M ν hν) htail
    _ ≤ K * (Y / Real.log Y) * A + K * (Y / Real.log Y) * B := by
      exact add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_right (KcNearPointSquareAP.card_primes_le hcount hY) hB.le)
    _ = _ := by ring
  change (∑ r ∈ R, series (shifted d M ν r) ^ 2) ≤ _
  calc
    _ ≤ ∑ r ∈ R, 4 * ∑ q ∈ F r, weight q := Finset.sum_le_sum fun r _ => series_sq_le _
    _ = 4 * ∑ r ∈ R, ∑ q ∈ F r, weight q := (Finset.mul_sum ..).symm
    _ ≤ 4 * (K * (Y / Real.log Y) * (A + B)) := mul_le_mul_of_nonneg_left hmain (by norm_num)
    _ = (4 * K * (A + B)) * (Y / Real.log Y) := by ring
    _ ≤ (4 * K * (A + B)) * (2 * ∫ z in Y..(2 * Y), (1 / Real.log z)) :=
      mul_le_mul_of_nonneg_left (KcNearPointSquareAP.log_quotient_le_integral hY) (by positivity)
    _ = _ := by ring

end KcNearPointSquare

namespace KcNearPointSquareAP

theorem unconditional_count : ∃ K : ℝ, 0 < K ∧ CountBound K := by
  refine ⟨Erdos12Proof.brunTitchmarshConstant, Erdos12Proof.brunTitchmarshConstant_pos, ?_⟩
  intro Y hY q hq hqY a
  let P := (primes Y).filter (fun r : ℕ => (r : ZMod q) = a)
  have hR : ∀ p ∈ q.primeFactors, Nat.Prime p :=
    fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hmod : Erdos12Proof.primeModulus q.primeFactors = q :=
    Nat.prod_primeFactors_of_squarefree hq
  have hqpos : 0 < q := Nat.pos_of_ne_zero hq.ne_zero
  have hY0 : 0 ≤ Y := by linarith
  have hmodulus : (Erdos12Proof.primeModulus q.primeFactors : ℝ) ^ 2 ≤ Y := by
    rw [hmod]
    calc
      _ ≤ (Y ^ (1 / 4 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hqY 2
      _ = Y ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hY0]
        congr 1
        norm_num
      _ ≤ Y := Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
  have hP : ∀ r ∈ P, Nat.Prime r := fun r hr =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
  have hresidue : ∀ r ∈ P, Nat.mod r (Erdos12Proof.primeModulus q.primeFactors) = a.val := by
    intro r hr
    rw [hmod]
    exact (ZMod.val_natCast q r).symm.trans (congrArg ZMod.val (Finset.mem_filter.mp hr).2)
  have hinterval : ∀ r ∈ P, Y ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2 * Y := by
    intro r hr
    obtain ⟨hl, hu⟩ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)
    exact ⟨((Nat.floor_lt hY0).mp (Nat.lt_of_succ_le hl)).le,
      (Nat.le_floor_iff (by linarith)).mp hu⟩
  have htot : (q.totient : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    have hn : q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
      rw [Nat.totient_eq_div_primeFactors_mul q, Nat.prod_primeFactors_of_squarefree hq,
        Nat.div_self hqpos, one_mul]
    rw [hn, Nat.cast_prod]
    exact Finset.prod_congr rfl fun p hp => by
      rw [Nat.cast_sub (hR p hp).one_lt.le, Nat.cast_one]
  have hb := Erdos12Proof.prime_progression_count q.primeFactors hR P hP a.val Y hY
    hmodulus hresidue hinterval
  simpa only [← htot, mul_div_assoc] using hb

end KcNearPointSquareAP

theorem KcNearPointSquare.square_average_compiled : (by
  classical
  exact
    let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ d : ℕ, 2 ≤ d → ∃ (C M0 : ℝ), 0 < C ∧ 3 ≤ M0 ∧ ∀ (M : ℕ), Even M → M0 ≤ (M : ℝ) → ∀ (Y : ℝ), (M : ℝ) ^ (1 / (4 * (d : ℝ))) ≤ Y → Y ≤ 3 * (M : ℝ) → ∀ ν : ℤ, (ν = 1 ∨ ν = -1) → let R := (Finset.Icc (Nat.floor Y + 1) (Nat.floor (2 * Y))).filter (fun r : ℕ => Nat.Prime r); let n := fun r : ℕ => (M : ℤ) + 2 * ν * (r : ℤ) ^ d; (∑ r ∈ R, S (n r).natAbs ^ 2) ≤ C * ∫ z in Y..(2 * Y), (1 / Real.log z)) := by
  exact KcNearPointSquare.square_average KcNearPointSquareAP.unconditional_count


namespace KcNearPointGrh.SingularExceptions

open KcNearPointWheel KcNearPointGrh.SingularSamples

theorem verified_sample_singular_exception_count (d : ℕ) (hd : 2 ≤ d) :
    ∃ C M0 : ℝ, 0 < C ∧ 3 ≤ M0 ∧
    ∀ M : ℕ, Even M → M0 ≤ (M : ℝ) →
    ∀ Y : ℝ, 2 ≤ Y → (M : ℝ) ^ (1/(4*(d : ℝ))) ≤ Y → Y ≤ 3*(M:ℝ) →
    ∀ z : ℕ, 8 ≤ z → (z:ℝ) ≤ Real.log (3*(M:ℝ)) →
    ∀ ν : ℤ, (ν = 1 ∨ ν = -1) →
    (∀ r ∈ primes Y, (0 < shifted d M ν r ∧ Even (shifted d M ν r)) ∧
      (shifted d M ν r : ℝ) ≤ 2*(M:ℝ)) →
    ((((primes Y).filter (fun r =>
       (z:ℝ)^(-(1/8):ℝ) < |S (shifted d M ν r) - SV z (shifted d M ν r)|)).card : ℝ)) ≤
      C * (Y / Real.log Y) * (z:ℝ)^(-(1/8):ℝ) :=
  sample_singular_exception_count d hd KcNearPointSquareAP.unconditional_count
    (KcNearPointSquare.square_average_compiled d hd)

end KcNearPointGrh.SingularExceptions
