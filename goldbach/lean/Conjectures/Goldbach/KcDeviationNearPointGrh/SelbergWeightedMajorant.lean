import Conjectures.Goldbach.CentralSieveUpper
import Conjectures.Goldbach.KcDeviationNearPointGrh.WeightedPowerMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory

open Finset ArithmeticFunction
open OAI.Problem337.SelbergOptimal
open scoped BigOperators ArithmeticFunction.Moebius
noncomputable section

namespace KcNearConcreteSelberg

def sieve (B : ℕ) : BoundingSieve where
  support := ∅
  prodPrimes := primorial B
  prodPrimes_squarefree := squarefree_primorial B
  weights := fun _ => 0
  weights_nonneg := fun _ => le_rfl
  totalMass := 0
  nu := ⟨fun d => ((d : ℝ)⁻¹), by simp⟩
  nu_mult := ⟨by change ((1 : ℕ) : ℝ)⁻¹ = 1; norm_num, fun {d e} _ => by
    change ((↑(d * e) : ℝ)⁻¹) = (d : ℝ)⁻¹ * (e : ℝ)⁻¹
    simp only [Nat.cast_mul, mul_inv]⟩
  nu_pos_of_prime := fun p hp _ => by
    change 0 < (p : ℝ)⁻¹
    exact inv_pos.mpr (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := fun p hp _ => by
    change (p : ℝ)⁻¹ < 1
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

def D (B : ℕ) := (Icc 1 B).filter Squarefree
def G (B : ℕ) : ℝ := ∑ d ∈ D B, 1 / (d.totient : ℝ)
def lam (B : ℕ) := optimalWeight (sieve B) B

private theorem hset (B : ℕ) :
    ((primorial B).divisors.filter (fun d => d ≤ B)) = D B := by
  ext d
  simp only [D, mem_filter, mem_Icc, Nat.mem_divisors, primorial_ne_zero, ne_eq,
    not_false_eq_true, and_true]
  constructor
  · rintro ⟨hd,hB⟩
    have hs := (squarefree_primorial B).squarefree_of_dvd hd
    exact ⟨⟨Nat.pos_of_ne_zero hs.ne_zero,hB⟩,hs⟩
  · rintro ⟨⟨_, hB⟩,hs⟩
    exact ⟨hs.dvd_primorial.trans (primorial_dvd_primorial hB),hB⟩

theorem terms (B d : ℕ) : (sieve B).selbergTerms d = 1 / (d.totient : ℝ) := by
  rw [BoundingSieve.selbergTerms_apply]
  change (d : ℝ)⁻¹ * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ = _
  have h := congrArg (fun r : ℚ => (r : ℝ)) (Nat.totient_eq_mul_prod_factors d)
  push_cast at h
  rw [h, one_div, mul_inv, Finset.prod_inv_distrib]

theorem normalizer_eq (B : ℕ) : normalizer (sieve B) B = G B := by
  unfold normalizer G
  change (∑ d ∈ (primorial B).divisors, if d ≤ B then (sieve B).selbergTerms d else 0) = _
  rw [← Finset.sum_filter, hset]
  exact sum_congr rfl fun d _ => terms B d

theorem lambda_one (B : ℕ) (hB : 1 ≤ B) : lam B 1 = 1 := optimalWeight_one (sieve B) hB

theorem lambda_abs (B d : ℕ) (hB : 1 ≤ B) : |lam B d| ≤ 1 := by
  by_cases hd : d ∣ (sieve B).prodPrimes
  · unfold lam
    rw [optimalWeight_formula (sieve B) B d hd]
    convert abs_normalized_complement_le_one (sieve B) hB hd using 1
    unfold complementNormalizer
    congr 1
    ring
  · simp [lam, optimalWeight, hd]

theorem lambda_out (B d : ℕ) (hd : d ∉ D B) : lam B d = 0 := by
  by_cases hl : d ∣ (primorial B)
  · have hgt : B < d := by
      by_contra! hle
      apply hd
      rw [← hset]
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hl, primorial_ne_zero B⟩,hle⟩
    exact optimalWeight_eq_zero_of_lt (sieve B) hgt
  · change optimalWeight (sieve B) B d = 0
    have : ¬ d ∣ (sieve B).prodPrimes := hl
    simp [optimalWeight,this]

theorem coordinate (B t : ℕ) (ht : t ∣ primorial B) :
    (∑ d ∈ D B, if t ∣ d then lam B d / (d : ℝ) else 0) =
      if t ≤ B then (ArithmeticFunction.moebius t : ℝ) / ((t.totient : ℝ) * G B) else 0 := by
  have hy := optimalWeight_transform (sieve B) B t ht
  change (∑ d ∈ (primorial B).divisors, if t ∣ d then (d : ℝ)⁻¹ * lam B d else 0) = _ at hy
  have hs : D B ⊆ (primorial B).divisors := by rw [← hset]; exact filter_subset _ _
  rw [← Finset.sum_subset hs (fun i hi hnot => by
    by_cases hti : t ∣ i <;> simp [hti,lambda_out B i hnot])] at hy
  unfold optimalDiagonal at hy
  rw [terms, normalizer_eq] at hy
  simpa only [div_eq_mul_inv, one_mul, mul_inv, mul_assoc, mul_left_comm, mul_comm] using hy

theorem coordinate_bound (B t : ℕ) (hB : 1 ≤ B) :
    |∑ d ∈ D B, if t ∣ d then lam B d / (d : ℝ) else 0| ≤
      1 / ((t.totient : ℝ) * G B) := by
  have hp : 0 < G B := normalizer_eq B ▸ normalizer_pos (sieve B) hB
  have hden : 0 ≤ (t.totient : ℝ) * G B := mul_nonneg (Nat.cast_nonneg _) hp.le
  by_cases ht : t ∣ primorial B
  · rw [coordinate B t ht]
    split_ifs with hb
    · rw [abs_div, abs_of_nonneg hden]
      apply div_le_div_of_nonneg_right _ hden
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := t)
    · simpa using one_div_nonneg.mpr hden
  · have hsum : (∑ d ∈ D B, if t ∣ d then lam B d / (d : ℝ) else 0) = 0 := by
      apply sum_eq_zero
      intro d hd
      rw [← hset] at hd
      exact if_neg (fun htd => ht (htd.trans (Nat.mem_divisors.mp (mem_filter.mp hd).1).1))
    rw [hsum,abs_zero]; exact one_div_nonneg.mpr hden

theorem prime_square_weight (B r : ℕ) (hB : 1 ≤ B) (hr : r.Prime) (hBr : B < r) :
    (∑ d ∈ D B, if d ∣ r then lam B d else 0) ^ 2 = 1 := by
  classical
  have hone : 1 ∈ D B := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hB⟩,squarefree_one⟩
  have hsum : (∑ d ∈ D B, if d ∣ r then lam B d else 0) = lam B 1 := by
    rw [Finset.sum_eq_single_of_mem 1 hone]
    · simp
    · intro d hd hd1
      split_ifs with hdiv
      · rcases (Nat.dvd_prime hr).mp hdiv with eq | eq
        · exact False.elim (hd1 eq)
        · exact False.elim (Nat.not_lt_of_ge (eq ▸ (mem_Icc.mp (mem_filter.mp hd).1).2) hBr)
      · rfl
  rw [hsum,lambda_one B hB,one_pow]


theorem square_le_divisors (B n : ℕ) (hB : 1 ≤ B) (hn : 0 < n) :
    (∑ e ∈ D B, if e ∣ n then lam B e else 0)^2 ≤ (n.divisors.card : ℝ)^2 := by
  classical
  rw [← sq_abs,← Finset.sum_filter]
  apply pow_le_pow_left₀ (abs_nonneg _)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _e ∈ (D B).filter (fun e => e ∣ n), (1 : ℝ) :=
      Finset.sum_le_sum fun e _ => lambda_abs B e hB
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast Finset.card_le_card (show (D B).filter (fun e => e ∣ n) ⊆ n.divisors from
        fun e he => Nat.mem_divisors.mpr ⟨(mem_filter.mp he).2,hn.ne'⟩)

theorem square_expand (B n : ℕ) :
    (∑ e ∈ D B, if e ∣ n then lam B e else 0)^2 =
      ∑ e ∈ D B, ∑ f ∈ D B, if e.lcm f ∣ n then lam B e * lam B f else 0 := by
  rw [pow_two,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  by_cases he : e ∣ n <;> by_cases hf : f ∣ n <;> simp [Nat.lcm_dvd_iff,he,hf]

end KcNearConcreteSelberg

namespace KcSelbergConditioning

noncomputable def coordinate (D : Finset ℕ) (a : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ r ∈ D, if t ∣ r then a r else 0

noncomputable def conditioned (D : Finset ℕ) (a : ℕ → ℝ) (g t : ℕ) : ℝ :=
  coordinate D (fun r => (r.gcd g : ℝ) * a r) t

/-- A forced divisibility condition changes the diagonal coordinates by a divisor sum. -/
theorem conditioned_eq (D : Finset ℕ) (a : ℕ → ℝ) {g t : ℕ}
    (hg : 0 < g) (ht : t.Coprime g) :
    conditioned D a g t = ∑ e ∈ g.divisors, (e.totient : ℝ) * coordinate D a (t * e) := by
  classical
  have hgd (r : ℕ) : g.divisors.filter (fun e => e ∣ r) = (r.gcd g).divisors := by
    have hpos : 0 < r.gcd g := Nat.gcd_pos_of_pos_right r hg
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨fun h => ⟨Nat.dvd_gcd h.2 h.1.1, hpos.ne'⟩,
      fun h => ⟨⟨h.1.trans (Nat.gcd_dvd_right ..), hg.ne'⟩, h.1.trans (Nat.gcd_dvd_left ..)⟩⟩
  have coord_eq (e : ℕ) (he : e ∈ g.divisors) (r : ℕ) :
      (t * e ∣ r) ↔ (t ∣ r ∧ e ∣ r) := by
    have he' : e ∣ g := (Nat.mem_divisors.mp he).1
    have hte : t.Coprime e := ht.coprime_dvd_right he'
    exact ⟨fun h => ⟨(dvd_mul_right t e).trans h, (dvd_mul_left e t).trans h⟩,
      fun h => hte.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  have hsum (r : ℕ) : (∑ e ∈ g.divisors, (e.totient : ℝ) *
      (if t * e ∣ r then a r else 0)) = if t ∣ r then (r.gcd g : ℝ) * a r else 0 := by
    by_cases h : t ∣ r
    · simp only [ite_eq_left h]
      calc
        _ = ∑ e ∈ g.divisors.filter (fun e => e ∣ r), (e.totient : ℝ) * a r := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun e he => ?_
          by_cases hh : e ∣ r <;> simp [coord_eq e he, h, hh]
        _ = _ := by
          rw [hgd r, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_totient]
    · simp only [ite_eq_right h]
      apply Finset.sum_eq_zero
      intro e he
      simp [coord_eq e he, h]
  unfold conditioned coordinate
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => (hsum r).symm

/-- For optimal linear-sieve coordinates the conditional square mass has a divisor-count cost. -/
theorem conditioned_energy_le (D T : Finset ℕ) (a : ℕ → ℝ) {g : ℕ} (G : ℝ)
    (hg : 0 < g) (hG : 0 < G) (ht : ∀ t ∈ T, 0 < t ∧ t.Coprime g)
    (ha : ∀ t : ℕ, |coordinate D a t| ≤ 1 / ((t.totient : ℝ) * G))
    (hT : ∑ t ∈ T, 1 / (t.totient : ℝ) ≤ G) :
    (∑ t ∈ T, (t.totient : ℝ) * conditioned D a g t ^ 2) ≤
      ((g.divisors.card : ℝ) ^ 2) / G := by
  have pt (t : ℕ) (ht' : t ∈ T) :
      |conditioned D a g t| ≤ (g.divisors.card : ℝ) / ((t.totient : ℝ) * G) := by
    obtain ⟨htp, hc⟩ := ht t ht'
    have hφt : (0 : ℝ) < t.totient := by exact_mod_cast Nat.totient_pos.mpr htp
    rw [conditioned_eq D a hg hc]
    calc
      _ ≤ ∑ e ∈ g.divisors, |(e.totient : ℝ) * coordinate D a (t * e)| :=
        Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _e ∈ g.divisors, 1 / ((t.totient : ℝ) * G) := by
        refine Finset.sum_le_sum fun e he => ?_
        have he' := Nat.mem_divisors.mp he
        have hep : 0 < e := Nat.pos_of_dvd_of_pos he'.1 hg
        have hφe : (0 : ℝ) < e.totient := by exact_mod_cast Nat.totient_pos.mpr hep
        have hm := Nat.totient_mul (hc.coprime_dvd_right he'.1)
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ e.totient)]
        calc
          _ ≤ (e.totient : ℝ) * (1 / (((t * e).totient : ℝ) * G)) :=
            mul_le_mul_of_nonneg_left (ha _) hφe.le
          _ = _ := by rw [hm, Nat.cast_mul]; field_simp
      _ = _ := by simp [div_eq_mul_inv]
  have sqpt (t : ℕ) (ht' : t ∈ T) : (t.totient : ℝ) * conditioned D a g t ^ 2 ≤
      (((g.divisors.card : ℝ) / G) ^ 2) * (1 / (t.totient : ℝ)) := by
    have hp := (ht t ht').1
    have hφt : (0 : ℝ) < t.totient := by exact_mod_cast Nat.totient_pos.mpr hp
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (pt t ht') (2 : ℕ)
    rw [sq_abs] at hsq
    calc
      _ ≤ (t.totient : ℝ) * ((g.divisors.card : ℝ) / ((t.totient : ℝ) * G)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hφt.le
      _ = _ := by field_simp
  calc
    _ ≤ ∑ t ∈ T, (((g.divisors.card : ℝ) / G) ^ 2) * (1 / (t.totient : ℝ)) :=
      Finset.sum_le_sum sqpt
    _ = (((g.divisors.card : ℝ) / G) ^ 2) * (∑ t ∈ T, 1 / (t.totient : ℝ)) :=
      (Finset.mul_sum ..).symm
    _ ≤ (((g.divisors.card : ℝ) / G) ^ 2) * G := mul_le_mul_of_nonneg_left hT (sq_nonneg _)
    _ = _ := by field_simp


private def removeCommon (d g : ℕ) : ℕ := d / d.gcd g

private theorem removeCommon_pos {d : ℕ} (g : ℕ) (hd : 0 < d) :
    0 < removeCommon d g :=
  Nat.div_pos (Nat.gcd_le_left g hd) (Nat.gcd_pos_of_pos_left g hd)

private theorem removeCommon_coprime {d g : ℕ} (hd : Squarefree d) (hg : 0 < g) :
    (removeCommon d g).Coprime g := by
  have hc : (removeCommon d g).Coprime (d.gcd g) := by
    apply Nat.coprime_of_squarefree_mul
    simpa [removeCommon, Nat.div_mul_cancel (Nat.gcd_dvd_left d g)] using hd
  have hdg : (removeCommon d g).Coprime (g / d.gcd g) :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right d hg)
  simpa [Nat.div_mul_cancel (Nat.gcd_dvd_right d g)] using hdg.mul_right hc

private theorem divides_removeCommon (r : ℕ) {t g : ℕ} (ht : t.Coprime g) :
    t ∣ removeCommon r g ↔ t ∣ r := by
  have h := (ht.coprime_dvd_right (Nat.gcd_dvd_right r g)).dvd_mul_right (m := removeCommon r g)
  simpa [removeCommon, Nat.div_mul_cancel (Nat.gcd_dvd_left r g)] using h.symm

private theorem mul_removeCommon_eq_lcm (d : ℕ) {g : ℕ} (hg : 0 < g) :
    g * removeCommon d g = g.lcm d := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_right d hg)
  calc
    _ = g * (removeCommon d g * d.gcd g) := by ac_rfl
    _ = g * d := by rw [removeCommon, Nat.div_mul_cancel (Nat.gcd_dvd_left d g)]
    _ = _ := by rw [Nat.gcd_comm d g, Nat.gcd_mul_lcm]

private theorem lcm_removeCommon (r s : ℕ) {g : ℕ} (hg : 0 < g) :
    g.lcm (r.lcm s) = g * (removeCommon r g).lcm (removeCommon s g) := by
  rw [← Nat.lcm_mul_left, mul_removeCommon_eq_lcm r hg, mul_removeCommon_eq_lcm s hg]
  apply Nat.dvd_antisymm
  · have hrg := (Nat.dvd_lcm_left g r).trans (Nat.dvd_lcm_left (g.lcm r) (g.lcm s))
    have hrr := (Nat.dvd_lcm_right g r).trans (Nat.dvd_lcm_left (g.lcm r) (g.lcm s))
    have hrs := (Nat.dvd_lcm_right g s).trans (Nat.dvd_lcm_right (g.lcm r) (g.lcm s))
    exact Nat.lcm_dvd hrg (Nat.lcm_dvd hrr hrs)
  · have hgg := Nat.dvd_lcm_left g (r.lcm s)
    have hgr := (Nat.dvd_lcm_left r s).trans (Nat.dvd_lcm_right g (r.lcm s))
    have hgs := (Nat.dvd_lcm_right r s).trans (Nat.dvd_lcm_right g (r.lcm s))
    exact Nat.lcm_dvd (Nat.lcm_dvd hgg hgr) (Nat.lcm_dvd hgg hgs)

/-- The integers carrying diagonal coordinates after imposing g-divisibility. -/
def coprimeIndices (B g : ℕ) : Finset ℕ :=
  (Finset.Icc 1 B).filter (fun t => t.Coprime g)

private theorem conditioned_kernel (B : ℕ) {g r s : ℕ} (hg : 0 < g)
    (hr : Squarefree r) (hrB : r ≤ B) :
    (∑ t ∈ coprimeIndices B g, if t ∣ r ∧ t ∣ s then (t.totient : ℝ) else 0) =
      ((removeCommon r g).gcd (removeCommon s g) : ℕ) := by
  classical
  let l := (removeCommon r g).gcd (removeCommon s g)
  have hrp : 0 < r := Nat.pos_of_ne_zero hr.ne_zero
  have hlp : 0 < l := Nat.gcd_pos_of_pos_left _ (removeCommon_pos g hrp)
  have hs1 : (coprimeIndices B g).filter (fun t => t ∣ r ∧ t ∣ s) = l.divisors := by
    ext t
    constructor
    · intro h
      obtain ⟨ht, htr, hts⟩ := Finset.mem_filter.mp h
      have hcop := (Finset.mem_filter.mp ht).2
      refine Nat.mem_divisors.mpr ⟨?_, hlp.ne'⟩
      exact Nat.dvd_gcd ((divides_removeCommon r hcop).mpr htr)
        ((divides_removeCommon s hcop).mpr hts)
    · intro h
      have htl := (Nat.mem_divisors.mp h).1
      have htr := htl.trans (Nat.gcd_dvd_left (removeCommon r g) (removeCommon s g))
      have hts := htl.trans (Nat.gcd_dvd_right (removeCommon r g) (removeCommon s g))
      have hcop := Nat.Coprime.coprime_dvd_left htr (removeCommon_coprime hr hg)
      have htp := Nat.pos_of_dvd_of_pos htl hlp
      have htB := (Nat.le_of_dvd (removeCommon_pos g hrp) htr).trans ((Nat.div_le_self ..).trans hrB)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨htp, htB⟩, hcop⟩,
        (divides_removeCommon r hcop).mp htr, (divides_removeCommon s hcop).mp hts⟩
  rw [← Finset.sum_filter, hs1, ← Nat.cast_sum, Nat.sum_totient]

/-- Diagonalize the density of the divisor square on the multiples of g. -/
theorem conditioned_lcm_eq (D : Finset ℕ) (lam : ℕ → ℝ) {B g : ℕ} (hg : 0 < g)
    (hD : ∀ r ∈ D, Squarefree r ∧ r ≤ B) :
    (g : ℝ) * (∑ r ∈ D, ∑ s ∈ D, lam r * lam s / (g.lcm (r.lcm s) : ℕ)) =
      ∑ t ∈ coprimeIndices B g, (t.totient : ℝ) *
        conditioned D (fun r => lam r / r) g t ^ 2 := by
  classical
  let T := coprimeIndices B g
  let a (r : ℕ) : ℝ := (r.gcd g : ℝ) * (lam r / r)
  have diag : (∑ t ∈ T, (t.totient : ℝ) * conditioned D (fun r => lam r / r) g t ^ 2) =
      ∑ r ∈ D, ∑ s ∈ D, ∑ t ∈ T, if t ∣ r ∧ t ∣ s then (t.totient : ℝ) * (a r * a s) else 0 := by
    calc
      _ = ∑ t ∈ T, ∑ r ∈ D, ∑ s ∈ D,
          if t ∣ r ∧ t ∣ s then (t.totient : ℝ) * (a r * a s) else 0 := by
        refine Finset.sum_congr rfl fun t _ => ?_
        unfold conditioned coordinate
        rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hr' : t ∣ r <;> by_cases hs' : t ∣ s <;> simp [hr', hs', a]
      _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [diag, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hf : (∑ t ∈ T, if t ∣ r ∧ t ∣ s then (t.totient : ℝ) * (a r * a s) else 0) =
      (∑ t ∈ T, if t ∣ r ∧ t ∣ s then (t.totient : ℝ) else 0) * (a r * a s) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp
  rw [hf, conditioned_kernel B hg (hD r hr).1 (hD r hr).2,
    lcm_removeCommon r s hg, Nat.cast_mul]
  have ratio {d : ℕ} (h : Squarefree d) : a d = lam d / (removeCommon d g : ℕ) := by
    have hdp : 0 < d := Nat.pos_of_ne_zero h.ne_zero
    have hP : (0 : ℝ) < removeCommon d g := by exact_mod_cast removeCommon_pos g hdp
    have hQ : (0 : ℝ) < d.gcd g := by exact_mod_cast Nat.gcd_pos_of_pos_right d hg
    have hs : (d : ℝ) = (removeCommon d g : ℝ) * (d.gcd g : ℝ) := by
      exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_left d g)).symm
    calc
      a d = (d.gcd g : ℝ) * (lam d / ((removeCommon d g : ℝ) * (d.gcd g : ℝ))) := by
        unfold a
        rw [hs]
      _ = _ := by field_simp
  rw [ratio (hD r hr).1, ratio (hD s hs).1]
  set R := removeCommon r g
  set S := removeCommon s g
  have hR := removeCommon_pos g (Nat.pos_of_ne_zero (hD r hr).1.ne_zero)
  have hS := removeCommon_pos g (Nat.pos_of_ne_zero (hD s hs).1.ne_zero)
  have hgcd : (0 : ℝ) < R.gcd S := by exact_mod_cast Nat.gcd_pos_of_pos_left S hR
  have hmul : (R : ℝ) * (S : ℝ) = (R.gcd S : ℝ) * (R.lcm S : ℝ) := by
    exact_mod_cast (Nat.gcd_mul_lcm R S).symm
  have hrat : (R.gcd S : ℝ) / ((R : ℝ) * (S : ℝ)) = 1 / (R.lcm S : ℝ) := by
    rw [hmul]
    field_simp
  calc
    _ = lam r * lam s * (1 / (R.lcm S : ℝ)) := by
      have hgp : (0 : ℝ) < g := by exact_mod_cast hg
      field_simp
    _ = lam r * lam s * ((R.gcd S : ℝ) / ((R : ℝ) * (S : ℝ))) := by rw [hrat]
    _ = _ := by ring


/-- A squarefree divisor sieve has small mass on the multiples of g. -/
theorem conditioned_lcm_le (D : Finset ℕ) (lam : ℕ → ℝ) {B g : ℕ} (G : ℝ)
    (hg : 0 < g) (hG : 0 < G) (hD : ∀ r ∈ D, Squarefree r ∧ r ≤ B)
    (hdiag : ∀ t : ℕ, |coordinate D (fun r => lam r / r) t| ≤ 1 / ((t.totient : ℝ) * G))
    (hGsum : ∑ t ∈ (Finset.Icc 1 B).filter Squarefree, (1 : ℝ) / (t.totient : ℝ) ≤ G) :
    (∑ r ∈ D, ∑ s ∈ D, lam r * lam s / (g.lcm (r.lcm s) : ℕ)) ≤
      ((g.divisors.card : ℝ) ^ 2) / ((g : ℝ) * G) := by
  classical
  let T := (coprimeIndices B g).filter Squarefree
  have hsub : T ⊆ (Finset.Icc 1 B).filter Squarefree := by
    intro t ht
    obtain ⟨ht, hsf⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, hsf⟩
  have ht (t : ℕ) (ht : t ∈ T) : 0 < t ∧ t.Coprime g := by
    obtain ⟨hi, hc⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
    exact ⟨(Finset.mem_Icc.mp hi).1, hc⟩
  have hT : (∑ t ∈ T, (1 : ℝ) / (t.totient : ℝ)) ≤ G :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans hGsum
  have hf t (ht : ¬Squarefree t) : conditioned D (fun r => lam r / r) g t = 0 := by
    unfold conditioned coordinate
    refine Finset.sum_eq_zero fun r hr => ite_eq_right (fun htr => ht ((hD r hr).1.squarefree_of_dvd htr))
  have heq : (∑ t ∈ T, (t.totient : ℝ) * conditioned D (fun r => lam r / r) g t ^ 2) =
      ∑ t ∈ coprimeIndices B g, (t.totient : ℝ) * conditioned D (fun r => lam r / r) g t ^ 2 := by
    unfold T
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : Squarefree t <;> simp [ht, hf]
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  calc
    _ = (g : ℝ) * (∑ r ∈ D, ∑ s ∈ D, lam r * lam s / (g.lcm (r.lcm s) : ℕ)) / (g : ℝ) := by
      field_simp
    _ = (∑ t ∈ T, (t.totient : ℝ) * conditioned D (fun r => lam r / r) g t ^ 2) / (g : ℝ) := by
      rw [conditioned_lcm_eq D lam hg hD, heq]
    _ ≤ (((g.divisors.card : ℝ) ^ 2) / G) / (g : ℝ) :=
      div_le_div_of_nonneg_right (conditioned_energy_le D T _ G hg hG ht hdiag hT) hgR.le
    _ = _ := by ring

end KcSelbergConditioning

namespace KcNearConcreteSelberg

open KcNearGcdMass

def lcmPair (x : ℕ × ℕ) : ℕ := x.1.lcm x.2
def coeffPair (B : ℕ) (x : ℕ × ℕ) : ℝ := lam B x.1 * lam B x.2

theorem mass_condition (B g : ℕ) (hB : 1 ≤ B) (hg : 0 < g) :
    |(g : ℝ) * cMass ((D B) ×ˢ (D B)) lcmPair (coeffPair B) g| ≤
      (g.divisors.card : ℝ)^2 / G B := by
  have hG : 0 < G B := normalizer_eq B ▸ normalizer_pos (sieve B) hB
  have hD : ∀ r ∈ D B, Squarefree r ∧ r ≤ B := fun r hr =>
    ⟨(mem_filter.mp hr).2,(mem_Icc.mp (mem_filter.mp hr).1).2⟩
  rw [cMass, Finset.sum_product]
  change |(g : ℝ) * (∑ r ∈ D B, ∑ s ∈ D B, lam B r * lam B s / (g.lcm (r.lcm s) : ℕ))| ≤ _
  have h := KcSelbergConditioning.conditioned_lcm_le (D B) (lam B) (G B) hg hG hD
    (fun t => coordinate_bound B t hB) le_rfl
  have he := KcSelbergConditioning.conditioned_lcm_eq (D B) (lam B) hg hD
  have hn : 0 ≤ (g : ℝ) * (∑ r ∈ D B, ∑ s ∈ D B, lam B r * lam B s / (g.lcm (r.lcm s) : ℕ)) := by
    rw [he]; exact Finset.sum_nonneg (fun t _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  rw [abs_of_nonneg hn]
  have hgp : (0 : ℝ) < g := by exact_mod_cast hg
  apply (le_div_iff₀ hG).mpr
  have hx := (le_div_iff₀ (mul_pos hgp hG)).mp h
  convert hx using 1 <;> ring

theorem multiple_mass (B b : ℕ) (hB : 1 ≤ B) (hb : 0 < b) :
    |mMass ((D B) ×ˢ (D B)) lcmPair (coeffPair B) b| ≤
      (b.divisors.card : ℝ)^3 / (G B * b.totient) := by
  refine mass_conditioned _ _ _ ?_ b hb (G B) (normalizer_eq B ▸ normalizer_pos (sieve B) hB) ?_
  · intro x hx
    obtain ⟨hr,hs⟩ := Finset.mem_product.mp hx
    exact Nat.lcm_pos (mem_Icc.mp (mem_filter.mp hr).1).1 (mem_Icc.mp (mem_filter.mp hs).1).1
  · exact fun g hg => mass_condition B g hB (Nat.pos_of_mem_divisors hg)

end KcNearConcreteSelberg

namespace KcNearConcreteSelberg

theorem prime_moment_majorant (B : ℕ) (N : ℝ) (T : Finset ℕ) (s : ℕ)
    (f : ℕ → ℤ) (z : ℕ → ℂ) (hB : 1 ≤ B) (hN : 1 ≤ N)
    (hT : ∀ r ∈ T, B < r ∧ (r : ℝ) ≤ N) (hz : ∀ r ∈ T, r.Prime → ‖z r‖ ≤ 1) :
    (∫ t : AddCircle (1 : ℝ), ‖∑ r ∈ T.filter Nat.Prime,
      (z r * (Real.log r : ℝ)) * fourier (f r) t‖^(2*s) ∂AddCircle.haarAddCircle) ≤
      ∫ t : AddCircle (1 : ℝ), ‖∑ r ∈ T,
        ((Real.log N * (∑ e ∈ D B, if e ∣ r then lam B e else 0)^2 : ℝ) : ℂ) *
          fourier (f r) t‖^(2*s) ∂AddCircle.haarAddCircle := by
  classical
  let c : ℕ → ℂ := fun r => if r.Prime then z r * (Real.log r : ℝ) else 0
  let v : ℕ → ℝ := fun r => Real.log N * (∑ e ∈ D B, if e ∣ r then lam B e else 0)^2
  have hcv (r : ℕ) (hr : r ∈ T) : ‖c r‖ ≤ v r := by
    obtain ⟨hBr,hrN⟩ := hT r hr
    by_cases hp : r.Prime
    · have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hp.one_lt.le
      have hr0 : (0 : ℝ) < r := by exact_mod_cast hp.pos
      simp only [c,v,if_pos hp,prime_square_weight B r hB hp hBr,mul_one,norm_mul,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hr1)]
      exact (mul_le_of_le_one_left (Real.log_nonneg hr1) (hz r hr hp)).trans
        (Real.log_le_log hr0 hrN)
    · simp only [c,if_neg hp,norm_zero,v]
      exact mul_nonneg (Real.log_nonneg hN) (sq_nonneg _)
  have h := KcNearWeighted.weighted_moment_domination T f s c v hcv
  have eq (t : AddCircle (1 : ℝ)) :
      (∑ r ∈ T.filter Nat.Prime, (z r * (Real.log r : ℝ)) * fourier (f r) t) =
      ∑ r ∈ T, c r * fourier (f r) t := by
    rw [Finset.sum_filter]
    exact sum_congr rfl fun r _ => by by_cases hp : r.Prime <;> simp [c,hp]
  simp_rw [eq]
  exact h

end KcNearConcreteSelberg
namespace KcNearConcreteSelberg

def shell (Y : ℝ) : Finset ℕ :=
  (Icc 0 ⌊2*Y⌋₊).filter fun n : ℕ => Y < (n : ℝ) ∧ (n : ℝ) ≤ 2*Y

def signal (Y : ℝ) (B d : ℕ) (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑ n ∈ shell Y,
    ((Real.log (2*Y)*(∑ i ∈ (Icc 1 B).filter (fun i => i ∣ n), lam B i)^2 : ℝ) : ℂ) *
      fourier (2*(n : ℤ)^d) x

theorem lambda_sum_filter (B n : ℕ) :
    (∑ e ∈ D B, if e ∣ n then lam B e else 0) =
      ∑ i ∈ (Icc 1 B).filter (fun i => i ∣ n), lam B i := by
  calc
    _ = ∑ e ∈ Icc 1 B, if e ∣ n then lam B e else 0 := by
      exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => by
        by_cases h : i ∣ n <;> simp [h,lambda_out B i hi]
    _ = _ := by rw [Finset.sum_filter]

theorem r75_of_signal (Y : ℝ) (B d s : ℕ) (hB : 1 ≤ B) (hBY : (B : ℝ) ≤ Y)
    (C : ℝ) (hm : (∫ x : AddCircle (1 : ℝ), ‖signal Y B d x‖^(2*s)
      ∂AddCircle.haarAddCircle) ≤ C*Y^(2*s-d)) :
    ∀ ph : ℕ → ℂ, (∀ r ∈ (shell Y).filter Nat.Prime, ‖ph r‖ ≤ 1) →
      (∫ x : AddCircle (1 : ℝ), ‖∑ r ∈ (shell Y).filter Nat.Prime,
        (ph r*(Real.log r : ℝ))*fourier (2*(r : ℤ)^d) x‖^(2*s)
          ∂AddCircle.haarAddCircle) ≤ C*Y^(2*s-d) := by
  intro ph hph
  have hY : (1 : ℝ) ≤ Y := (by exact_mod_cast hB : (1 : ℝ) ≤ B).trans hBY
  have h := prime_moment_majorant B (2*Y) (shell Y) s (fun r => 2*(r : ℤ)^d) ph hB
    (by linarith) (fun r hr => ⟨by exact_mod_cast hBY.trans_lt (mem_filter.mp hr).2.1,
      (mem_filter.mp hr).2.2⟩) (fun r hr hp => hph r (mem_filter.mpr ⟨hr,hp⟩))
  simp_rw [lambda_sum_filter] at h
  exact h.trans hm

end KcNearConcreteSelberg