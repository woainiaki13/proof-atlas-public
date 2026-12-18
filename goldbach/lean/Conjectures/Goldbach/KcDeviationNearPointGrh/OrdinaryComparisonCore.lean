import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.VinogradovPolylogMinorSaving
import Conjectures.Goldbach.MajorArcAbelApproximation
import Conjectures.Goldbach.DiscreteParseval
import Conjectures.Goldbach.RamanujanCoprimeMoebius
import Conjectures.Erdos.P12

-- Adapted from KcDeviationNearPointComparison at cb78c99bae6782ad5439398f0709a99313d0ddd2.


-- @@ defs

namespace KcNearPointOrdinary

private theorem natmod_eq_of_lt {m q : ℕ} (h : m < q) : Nat.mod m q = m :=
  Nat.mod_eq_of_lt h

private theorem natmod_self (n : ℕ) : Nat.mod n n = 0 :=
  Nat.mod_self n

private theorem natmod_add_mod (m n k : ℕ) :
    Nat.mod (Nat.mod m n + k) n = Nat.mod (m + k) n :=
  Nat.mod_add_mod m n k

private theorem natmod_add_right (m n : ℕ) :
    Nat.mod (m + n) n = Nat.mod m n :=
  Nat.add_mod_right m n

private theorem natmod_eq_sub_mod {m n : ℕ} (h : n ≤ m) :
    Nat.mod m n = Nat.mod (m - n) n :=
  Nat.mod_eq_sub_mod h

/-- log-weight on primes (same as the template's local w) -/
noncomputable def pw (p : ℕ) : ℝ := if Nat.Prime p then Real.log (p : ℝ) else 0

/-- additive character e(x) (same as the library's E) -/
noncomputable def eK (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

/-- primorial of floor z (the template's V) -/
noncomputable def Vz (z : ℝ) : ℕ := ∏ p ∈ (Finset.range (Nat.floor z + 1)).filter (fun p : ℕ => Nat.Prime p), p

/-- V / phi V -/
noncomputable def kap (z : ℝ) : ℝ := (Vz z : ℝ) / (Nat.totient (Vz z) : ℝ)

/-- the deviation weight w t - kap * 1_{(t,V)=1} -/
noncomputable def Fw (z : ℝ) (t : ℕ) : ℝ := pw t - (if Nat.Coprime t (Vz z) then kap z else 0)

/-- deviation with n - t -/
noncomputable def devM (z : ℝ) (a0 b0 n : ℕ) : ℝ := ∑ t ∈ Finset.Icc a0 b0, Fw z t * pw (n - t)

/-- deviation with n + t -/
noncomputable def devP (z : ℝ) (a0 b0 n : ℕ) : ℝ := ∑ t ∈ Finset.Icc a0 b0, Fw z t * pw (n + t)

/-- major arc cut Q = floor ((log h)^30) -/
noncomputable def Qcut (h : ℝ) : ℕ := Nat.floor (Real.log h ^ (30 : ℕ))

/-- squarefree moduli up to Q not dividing V -/
noncomputable def Qset (z : ℝ) (Q : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 Q).filter (fun q => Squarefree q ∧ ¬ q ∣ Vz z)

/-- exponential sum over an integer interval -/
noncomputable def Kexp (a0 b0 : ℕ) (β : ℝ) : ℂ := ∑ t ∈ Finset.Icc a0 b0, eK ((t : ℝ) * β)

/-- Fourier transform of the deviation weight on Icc a0 b0 -/
noncomputable def fhat (z : ℝ) (a0 b0 : ℕ) (α : ℝ) : ℂ :=
  ∑ t ∈ Finset.Icc a0 b0, (Fw z t : ℂ) * eK ((t : ℝ) * α)

/-- initial-segment prime exponential sum (the library's S n w t) -/
noncomputable def Spre (b : ℕ) (α : ℝ) : ℂ := ∑ k ∈ Finset.range (b + 1), (pw k : ℂ) * eK ((k : ℝ) * α)

/-- the library's K1 -/
noncomputable def K1 (b : ℕ) (β : ℝ) : ℂ := ∑ k ∈ Finset.Icc 1 b, eK ((k : ℝ) * β)

/-- model exponential sum over t in Icc a0 b0 coprime to V -/
noncomputable def model (V a0 b0 : ℕ) (α : ℝ) : ℂ :=
  ∑ t ∈ (Finset.Icc a0 b0).filter (fun t => Nat.Coprime t V), eK ((t : ℝ) * α)

/-- discrete Fourier transform of length N -/
noncomputable def dft (N : ℕ) (u : ℕ → ℝ) (j : ℕ) : ℂ :=
  ∑ t ∈ Finset.range N, (u t : ℂ) * eK ((t : ℝ) * (j : ℝ) / (N : ℝ))

/-- the library's ap q r m (theta in a residue class) -/
noncomputable def thetaAP (q r m : ℕ) : ℝ :=
  ∑ k ∈ (Finset.range (m + 1)).filter (fun k => (Nat.mod k q) = r), pw k

/-- the template's NS -/
noncomputable def NSet (M h : ℝ) : Finset ℕ := Finset.Icc (Nat.ceil (M - h)) (Nat.floor (M + h))

/-- window containing all n - t and n + t -/
noncomputable def winLo (M h : ℝ) : ℕ := Nat.ceil (M - h) - Nat.floor h

noncomputable def winHi (M h : ℝ) : ℕ := Nat.floor (M + h) + Nat.floor h

-- @@ sieve

open Erdos12Proof in
theorem sieve_large_count (q b x y : ℕ) (hq : 1 ≤ q) (hsq : Squarefree q) (hy2 : 2 ≤ y)
    (hyx : y ≤ x)
    (hlarge : roughSieveThreshold ≤ ((y : ℝ) / q) / 2) :
    (((Finset.Ioc x (x + y)).filter (fun m => (Nat.mod m q) = b ∧ Nat.Prime m)).card : ℝ) ≤
      progressionPrimeCountConstant * ((y : ℝ) / q) * ((q : ℝ) / (Nat.totient q : ℝ)) /
        Real.log (((y : ℝ) / q) / 2) := by
  set P := (Finset.Ioc x (x + y)).filter (fun m => (Nat.mod m q) = b ∧ Nat.Prime m) with hPdef
  set R := q.primeFactors with hRdef
  have hR : ∀ p ∈ R, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hRq : (∏ p ∈ R, p) = q := Nat.prod_primeFactors_of_squarefree hsq
  set N : ℝ := (y : ℝ) / q with hNdef
  set D : ℝ := N / 2 with hDdef
  set z : ℝ := restrictionSieveLevel D N with hzdef
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hyR : (0:ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  have hN : 0 < N := div_pos hyR hqR
  have hDN : D ≤ N := by rw [hDdef]; linarith
  have hD : roughSieveThreshold ≤ D := hlarge
  have hD0 : 0 < D := lt_of_lt_of_le roughSieveThreshold_pos hD
  have hDy : D < y := by
    have : N ≤ y := div_le_self hyR.le (by exact_mod_cast hq)
    rw [hDdef]; linarith
  have hlogs := roughSieveThreshold_log hD
  have hlog : 0 < Real.log D := by linarith [hlogs.1]
  obtain ⟨hz, _, hzN, _⟩ := restrictionSieveLevel_properties D N hD0 hDN hlogs.1
  let m : progressionSievePrimes D R → ℕ := fun p => p.val
  have hprime : ∀ i, (m i).Prime := fun p =>
    (progressionSievePrimes_properties hD0.le R p.property).1
  have hm : ∀ i, 25 ≤ m i := fun p =>
    (progressionSievePrimes_properties hD0.le R p.property).2.1
  have hcop : ∀ i j, i ≠ j → (m i).Coprime (m j) := by
    intro p p' hpq
    exact (Nat.coprime_primes (hprime p) (hprime p')).mpr (fun h => hpq (Subtype.ext h))
  have hndiv : ∀ i, ¬m i ∣ q := by
    intro p
    have := progressionSievePrimes_not_dvd hD0.le R hR p.property
    rwa [hRq] at this
  have hsmall : ∀ i, (m i : ℝ) < y := fun p =>
    (progressionSievePrimes_properties hD0.le R p.property).2.2.1.trans_lt hDy
  have hresidue : ∀ p ∈ P, (Nat.mod p q) = b := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hvalues : ∀ n ∈ progressionQuotients P q, ∀ i,
      (((b : ℤ) + (q : ℤ) * n : ℤ) : ZMod (m i)) ≠ 0 := by
    intro n hn i
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    have hpId : b + q * (p / q) = p := by
      rw [← hresidue p hp]
      exact Nat.mod_add_div p q
    have hpInt : (b : ℤ) + (q : ℤ) * ((p / q : ℕ) : ℤ) = p := by exact_mod_cast hpId
    rw [hpInt, Int.cast_natCast]
    intro hzero
    have hdiv := (ZMod.natCast_eq_zero_iff p (m i)).mp hzero
    have hpP := Finset.mem_filter.mp hp
    have heq := (Nat.prime_dvd_prime_iff_eq (hprime i) hpP.2.2).mp hdiv
    have hlt := hsmall i
    have hpx := (Finset.mem_Ioc.mp hpP.1).1
    rw [heq] at hlt
    have h1 : (x:ℝ) < p := by exact_mod_cast hpx
    have h2 : (y:ℝ) ≤ x := by exact_mod_cast hyx
    linarith
  have hinterval : ∀ n ∈ progressionQuotients P q,
      ((x:ℝ) - b) / q ≤ (n : ℝ) ∧ (n : ℝ) ≤ ((x:ℝ) - b) / q + N := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    have hpId : b + q * (p / q) = p := by
      rw [← hresidue p hp]
      exact Nat.mod_add_div p q
    have hpReal : (b : ℝ) + (q : ℝ) * ((p / q : ℕ) : ℝ) = p := by exact_mod_cast hpId
    have hpI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have h1 : (x:ℝ) < p := by exact_mod_cast hpI.1
    have h2 : (p:ℝ) ≤ x + y := by exact_mod_cast hpI.2
    simp only [Int.cast_natCast]
    constructor
    · rw [div_le_iff₀ hqR]; nlinarith
    · rw [show ((x:ℝ) - b) / q + N = ((x:ℝ) - b + y) / q by rw [hNdef]; ring]
      rw [le_div_iff₀ hqR]; nlinarith
  have hraw := affine_sifted_cardinality m hprime hm hcop (b : ℤ) (q : ℤ)
    (fun i hdiv => hndiv i (Int.natCast_dvd_natCast.mp hdiv))
    (progressionQuotients P q) N z (((x:ℝ) - b) / q) hz hzN hinterval hvalues
  rw [progressionQuotients_card P b q hresidue] at hraw
  have hmass : ((fullSieveDensityConstant / 8) * Real.log D) /
      (smallPrimeSieveCost * primeSieveEulerCost R) ≤ sieveMass m z := by
    change _ ≤ sieveMass (fun p : progressionSievePrimes D R => (p : ℕ)) z
    rw [finitePrimeSieveMass_eq]
    exact progression_sieve_mass_lower D N hD hDN R hR
  have hden : 0 < ((fullSieveDensityConstant / 8) * Real.log D) /
      (smallPrimeSieveCost * primeSieveEulerCost R) := by
    exact div_pos (mul_pos (div_pos fullSieveDensityConstant_pos (by norm_num)) hlog)
      (mul_pos smallPrimeSieveCost_pos (primeSieveEulerCost_pos R hR))
  have hphi : (∏ p ∈ R, ((p : ℝ) - 1)) = (Nat.totient q : ℝ) := by
    have h := Nat.totient_mul_prod_primeFactors q
    rw [← hRdef, hRq] at h
    have hq0 : q ≠ 0 := by omega
    have h' : Nat.totient q = ∏ p ∈ R, (p - 1) := by
      rw [mul_comm] at h
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) h
    rw [h', Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (hR p hp).one_lt.le, Nat.cast_one]
  have hcost : primeSieveEulerCost R = (q : ℝ) / (Nat.totient q : ℝ) := by
    rw [primeSieveEulerCost_ratio R hR, hRq, hphi]
  calc
    _ ≤ 2 * translatedSieveCardinalityConstant * N / sieveMass m z := hraw
    _ ≤ 2 * translatedSieveCardinalityConstant * N /
        (((fullSieveDensityConstant / 8) * Real.log D) /
          (smallPrimeSieveCost * primeSieveEulerCost R)) :=
      div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg (by norm_num) translatedSieveCardinalityConstant_pos.le) hN.le)
        hden hmass
    _ = _ := by
      rw [← hcost]
      have := fullSieveDensityConstant_pos
      have := smallPrimeSieveCost_pos
      unfold progressionPrimeCountConstant; field_simp; ring

open Erdos12Proof in
theorem sieve_count : ∃ K : ℝ, 0 < K ∧ ∀ q b x y : ℕ, 1 ≤ q → Squarefree q → 2 ≤ y →
    q * q ≤ y → y ≤ x →
    (((Finset.Ioc x (x + y)).filter (fun m => (Nat.mod m q) = b ∧ Nat.Prime m)).card : ℝ) ≤
      K * (y : ℝ) / ((Nat.totient q : ℝ) * Real.log (y : ℝ)) := by
  set T := roughSieveThreshold with hT
  have hT0 : 0 < T := roughSieveThreshold_pos
  have hK0 := progressionPrimeCountConstant_pos
  refine ⟨max (3 * progressionPrimeCountConstant) (16 * T ^ 4), by positivity, ?_⟩
  intro q b x y hq hsq hy2 hqy hyx
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hqR1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hyR : (2:ℝ) ≤ y := by exact_mod_cast hy2
  have hqyR : (q:ℝ) * q ≤ y := by exact_mod_cast hqy
  have hphi0 : (0:ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hphiq : (Nat.totient q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hlogy : 0 < Real.log (y:ℝ) := Real.log_pos (by linarith)
  have hden : 0 < (Nat.totient q : ℝ) * Real.log (y : ℝ) := mul_pos hphi0 hlogy
  by_cases hlarge : T ≤ ((y : ℝ) / q) / 2
  · have h := sieve_large_count q b x y hq hsq hy2 hyx hlarge
    set D : ℝ := ((y : ℝ) / q) / 2 with hD
    have hD0 : 0 < D := lt_of_lt_of_le hT0 hlarge
    have hlogs := roughSieveThreshold_log hlarge
    have hD2 : (y : ℝ) / 4 ≤ D ^ 2 := by
      rw [hD, div_pow, div_pow, le_div_iff₀ (by norm_num), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    have hl := Real.log_le_log (by positivity) hD2
    rw [Real.log_pow, Real.log_div (by positivity) (by norm_num)] at hl
    have hlog4 : Real.log (4 : ℝ) ≤ 3 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      norm_num at h
      linarith
    have hlogD : Real.log (y:ℝ) ≤ 3 * Real.log D := by push_cast at hl; linarith
    have hlD0 : 0 < Real.log D := by linarith
    calc _ ≤ progressionPrimeCountConstant * ((y : ℝ) / q) * ((q : ℝ) / (Nat.totient q : ℝ)) /
          Real.log D := h
      _ = progressionPrimeCountConstant * (y : ℝ) / ((Nat.totient q : ℝ) * Real.log D) := by
          field_simp
      _ ≤ (3 * progressionPrimeCountConstant) * (y : ℝ) / ((Nat.totient q : ℝ) * Real.log (y:ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) hden]
          have : 0 ≤ progressionPrimeCountConstant * (y:ℝ) * (Nat.totient q : ℝ) := by positivity
          nlinarith
      _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ hden.le
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · replace hlarge := not_le.mp hlarge
    have hyq : (y:ℝ) < 2 * T * q := by
      rw [div_div, div_lt_iff₀ (by positivity)] at hlarge; linarith
    have hy4 : (y:ℝ) < 4 * T ^ 2 := by
      have h1 : (y:ℝ) * y < 4 * T ^ 2 * y := by
        have : (y:ℝ) * y < (2 * T * q) * (2 * T * q) := by
          apply mul_lt_mul'' hyq hyq (by positivity) (by positivity)
        nlinarith
      nlinarith
    have hcard : (((Finset.Ioc x (x + y)).filter (fun m => (Nat.mod m q) = b ∧ Nat.Prime m)).card : ℝ) ≤ y := by
      have := Finset.card_filter_le (Finset.Ioc x (x + y)) (fun m => (Nat.mod m q) = b ∧ Nat.Prime m)
      rw [Nat.card_Ioc, Nat.add_sub_cancel_left] at this
      exact_mod_cast this
    have hlogle : Real.log (y:ℝ) ≤ y := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
    have hprod : (Nat.totient q : ℝ) * Real.log (y : ℝ) ≤ 16 * T ^ 4 := by
      have h1 : (Nat.totient q : ℝ) * Real.log (y : ℝ) ≤ q * y :=
        mul_le_mul hphiq hlogle hlogy.le hqR.le
      have h2 : (q:ℝ) ≤ y := by nlinarith
      have h3 : (y:ℝ) * y ≤ 16 * T ^ 4 := by nlinarith
      nlinarith
    rw [le_div_iff₀ hden]
    calc _ ≤ (y:ℝ) * (16 * T ^ 4) := mul_le_mul hcard hprod hden.le (by linarith)
      _ = (16 * T ^ 4) * y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

theorem sieve_bt : ∃ C : ℝ, 0 < C ∧ ∀ q b x y : ℕ, 1 ≤ q → Squarefree q → 2 ≤ y → q * q ≤ y →
    y ≤ x →
    (∑ m ∈ (Finset.Ioc x (x + y)).filter (fun m => (Nat.mod m q) = b), pw m) ≤
      C * (y : ℝ) * Real.log ((x + y : ℕ) : ℝ) / ((Nat.totient q : ℝ) * Real.log (y : ℝ)) := by
  obtain ⟨K, hK, hcount⟩ := sieve_count
  refine ⟨K, hK, ?_⟩
  intro q b x y hq hsq hy2 hqy hyx
  have hL : 0 ≤ Real.log ((x + y : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x + y))
  have hsplit : (∑ m ∈ (Finset.Ioc x (x + y)).filter (fun m => (Nat.mod m q) = b), pw m) =
      ∑ m ∈ (Finset.Ioc x (x + y)).filter (fun m => (Nat.mod m q) = b ∧ Nat.Prime m), pw m := by
    rw [← Finset.filter_filter]
    symm
    apply Finset.sum_filter_of_ne
    intro m _ hm
    by_contra hp
    exact hm (by simp [pw, hp])
  rw [hsplit]
  have hphi0 : (0:ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hlogy : 0 < Real.log (y:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  calc _ ≤ ∑ m ∈ (Finset.Ioc x (x + y)).filter (fun m => (Nat.mod m q) = b ∧ Nat.Prime m),
          Real.log ((x + y : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro m hm
        have hm' := Finset.mem_filter.mp hm
        have hI := Finset.mem_Ioc.mp hm'.1
        simp only [pw, hm'.2.2, ↓reduceIte]
        apply Real.log_le_log (by exact_mod_cast hm'.2.2.pos)
        exact_mod_cast hI.2
    _ = (((Finset.Ioc x (x + y)).filter (fun m => (Nat.mod m q) = b ∧ Nat.Prime m)).card : ℝ) *
          Real.log ((x + y : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K * (y : ℝ) / ((Nat.totient q : ℝ) * Real.log (y : ℝ))) * Real.log ((x + y : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (hcount q b x y hq hsq hy2 hqy hyx) hL
    _ = _ := by ring

theorem sieve_pw_nonneg (m : ℕ) : 0 ≤ pw m := by
  unfold pw
  split_ifs with hm
  · exact Real.log_nonneg (by exact_mod_cast hm.one_lt.le)
  · exact le_refl 0

theorem sieve_pw_le (m v : ℕ) (hmv : m ≤ v) : pw m ≤ Real.log (v : ℝ) := by
  unfold pw
  split_ifs with hm
  · exact Real.log_le_log (by exact_mod_cast hm.pos) (by exact_mod_cast hmv)
  · exact Real.log_natCast_nonneg v

theorem sieve_bt1 : ∃ C : ℝ, 0 < C ∧ ∀ x y : ℕ, 2 ≤ y → y ≤ x →
    (∑ m ∈ Finset.Ioc x (x + y), pw m) ≤
      C * (y : ℝ) * Real.log ((x + y : ℕ) : ℝ) / Real.log (y : ℝ) := by
  obtain ⟨C, hC, hbt⟩ := sieve_bt
  refine ⟨C, hC, ?_⟩
  intro x y hy hyx
  have h := hbt 1 0 x y le_rfl squarefree_one hy (by omega) hyx
  have he : (Finset.Ioc x (x + y)).filter (fun m => Nat.mod m 1 = 0) =
      Finset.Ioc x (x + y) :=
    Finset.filter_true_of_mem (fun m _ => Nat.mod_one m)
  rw [he, Nat.totient_one, Nat.cast_one, one_mul] at h
  exact h

theorem sieve_qcut : ∃ H : ℝ, 3 ≤ H ∧ ∀ h : ℝ, H ≤ h → (Qcut h : ℝ) ^ 2 ≤ h / 2 := by
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := 60)).bound (by norm_num : (0:ℝ) < 1 / 2)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp h1
  refine ⟨max a 3, le_max_right _ _, ?_⟩
  intro h hh
  have hh3 : 3 ≤ h := le_trans (le_max_right _ _) hh
  have hb := ha h (le_trans (le_max_left _ _) hh)
  have hlog : 0 ≤ Real.log h := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog _), id,
    abs_of_nonneg (by linarith)] at hb
  have hq : (Qcut h : ℝ) ≤ Real.log h ^ (30 : ℕ) := Nat.floor_le (pow_nonneg hlog _)
  calc (Qcut h : ℝ) ^ 2 ≤ (Real.log h ^ (30 : ℕ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hq 2
    _ = Real.log h ^ 60 := by rw [← pow_mul]
    _ ≤ h / 2 := by linarith

theorem sieve_logM (ε M h v : ℝ) (hε : 0 < ε) (hh : 2 ≤ h) (hM : 0 < M) (hMh : M ^ ε ≤ h)
    (hv : 0 < v) (hvM : v ≤ 2 * M) : Real.log v ≤ (1 + 1 / ε) * Real.log h := by
  have h1 : ε * Real.log M ≤ Real.log h := by
    rw [← Real.log_rpow hM]
    exact Real.log_le_log (Real.rpow_pos_of_pos hM ε) hMh
  have h2 : Real.log M ≤ Real.log h / ε := by rw [le_div_iff₀ hε]; linarith
  have h3 : Real.log 2 ≤ Real.log h := Real.log_le_log (by norm_num) hh
  calc Real.log v ≤ Real.log (2 * M) := Real.log_le_log hv hvM
    _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) hM.ne'
    _ ≤ Real.log h + Real.log h / ε := by linarith
    _ = (1 + 1 / ε) * Real.log h := by ring

theorem sieve_win (M h : ℝ) (hh : 2 ≤ h) (hM : 10 * h ≤ M) :
    M - 2 * h ≤ (winLo M h : ℝ) ∧ (winLo M h : ℝ) ≤ M - 2 * h + 2 ∧
    M + 2 * h - 2 ≤ (winHi M h : ℝ) ∧ (winHi M h : ℝ) ≤ M + 2 * h := by
  have hf1 : (Nat.floor h : ℝ) ≤ h := Nat.floor_le (by linarith)
  have hf2 : h - 1 < (Nat.floor h : ℝ) := Nat.sub_one_lt_floor h
  have hc1 : M - h ≤ (Nat.ceil (M - h) : ℝ) := Nat.le_ceil _
  have hc2 : (Nat.ceil (M - h) : ℝ) < M - h + 1 := Nat.ceil_lt_add_one (by linarith)
  have hg1 : (Nat.floor (M + h) : ℝ) ≤ M + h := Nat.floor_le (by linarith)
  have hg2 : M + h - 1 < (Nat.floor (M + h) : ℝ) := Nat.sub_one_lt_floor _
  have hle : Nat.floor h ≤ Nat.ceil (M - h) := by
    have : (Nat.floor h : ℝ) ≤ (Nat.ceil (M - h) : ℝ) := by linarith
    exact_mod_cast this
  have hlo : (winLo M h : ℝ) = (Nat.ceil (M - h) : ℝ) - (Nat.floor h : ℝ) := by
    unfold winLo; rw [Nat.cast_sub hle]
  have hhi : (winHi M h : ℝ) = (Nat.floor (M + h) : ℝ) + (Nat.floor h : ℝ) := by
    unfold winHi; push_cast; ring
  rw [hlo, hhi]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem sieve_winxy (M h : ℝ) (hh : 3 ≤ h) (hM : 10 * h ≤ M) : ∃ x y : ℕ,
    Finset.Icc (winLo M h) (winHi M h) = Finset.Ioc x (x + y) ∧ x + y = winHi M h ∧
    2 ≤ y ∧ y ≤ x ∧ h ≤ (y : ℝ) ∧ (y : ℝ) ≤ 5 * h ∧ M - 2 * h ≤ (winLo M h : ℝ) ∧
    (winHi M h : ℝ) ≤ 2 * M ∧ (0 : ℝ) < winHi M h := by
  obtain ⟨wl1, wl2, wh1, wh2⟩ := sieve_win M h (by linarith) hM
  have hlo1 : 1 ≤ winLo M h := by
    have : (1:ℝ) ≤ winLo M h := by linarith
    exact_mod_cast this
  have hlohi : winLo M h ≤ winHi M h := by
    have : (winLo M h : ℝ) ≤ winHi M h := by linarith
    exact_mod_cast this
  refine ⟨winLo M h - 1, winHi M h + 1 - winLo M h, ?_, by omega, ?_, ?_, ?_, ?_, wl1,
    by linarith, by linarith⟩
  · ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  · have : (2:ℝ) ≤ ((winHi M h + 1 - winLo M h : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; linarith
    exact_mod_cast this
  · have : ((winHi M h + 1 - winLo M h : ℕ) : ℝ) ≤ ((winLo M h - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hlo1, Nat.cast_add, Nat.cast_one]; linarith
    exact_mod_cast this
  · rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; linarith
  · rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; linarith

theorem sieve_nset (M h : ℝ) (hh : 0 ≤ h) (hM : h ≤ M) (n : ℕ) (hn : n ∈ NSet M h) :
    M - h ≤ (n : ℝ) ∧ (n : ℝ) ≤ M + h := by
  unfold NSet at hn
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
  constructor
  · exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  · exact le_trans (by exact_mod_cast h2) (Nat.floor_le (by linarith))

theorem sieve_short_core (C ε h M : ℝ) (hC : 0 < C) (hε : 0 < ε) (hh : 4 ≤ h) (hM : 0 < M)
    (hMh : M ^ ε ≤ h)
    (hbt : ∀ x y : ℕ, 2 ≤ y → y ≤ x →
      (∑ m ∈ Finset.Ioc x (x + y), pw m) ≤
        C * (y : ℝ) * Real.log ((x + y : ℕ) : ℝ) / Real.log (y : ℝ))
    (x y L : ℕ) (hyx : y ≤ x) (hy1 : Real.sqrt h ≤ (y : ℝ)) (hy2 : (y : ℝ) ≤ L + Real.sqrt h + 1)
    (hxy : ((x + y : ℕ) : ℝ) ≤ 2 * M) :
    (∑ m ∈ Finset.Ioc x (x + y), pw m) ≤ (4 * C * (1 + 1 / ε)) * ((L : ℝ) + Real.sqrt h) := by
  have hs2 : 2 ≤ Real.sqrt h := by
    rw [show (2:ℝ) = Real.sqrt 4 by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hh
  have hy2' : 2 ≤ y := by
    have : (2:ℝ) ≤ y := by linarith
    exact_mod_cast this
  have hlogh : 0 < Real.log h := Real.log_pos (by linarith)
  have hly : Real.log h / 2 ≤ Real.log (y : ℝ) := by
    have := Real.log_le_log (by linarith) hy1
    rw [Real.log_sqrt (by linarith)] at this
    exact this
  have hly0 : 0 < Real.log (y : ℝ) := by linarith
  have hxy0 : (0:ℝ) < ((x + y : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < x + y)
  have hlxy := sieve_logM ε M h _ hε (by linarith) hM hMh hxy0 hxy
  have hlxy0 : 0 ≤ Real.log ((x + y : ℕ) : ℝ) := Real.log_natCast_nonneg _
  refine le_trans (hbt x y hy2' hyx) ?_
  rw [div_le_iff₀ hly0]
  have hA : (y : ℝ) ≤ 2 * ((L : ℝ) + Real.sqrt h) := by linarith
  have hε1 : 0 < 1 + 1 / ε := by positivity
  calc C * (y : ℝ) * Real.log ((x + y : ℕ) : ℝ)
      ≤ C * (2 * ((L : ℝ) + Real.sqrt h)) * ((1 + 1 / ε) * Real.log h) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hA hC.le) hlxy hlxy0 (by positivity)
    _ = (4 * C * (1 + 1 / ε)) * ((L : ℝ) + Real.sqrt h) * (Real.log h / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hly (by positivity)


/-- Brun-Titchmarsh in short intervals, squarefree modulus, log-weighted. -/
theorem bt_weighted : ∃ C : ℝ, 0 < C ∧ ∀ q b x y : ℕ, 1 ≤ q → Squarefree q → 2 ≤ y → q * q ≤ y →
    y ≤ x →
    (∑ m ∈ (Finset.Ioc x (x + y)).filter (fun m => (Nat.mod m q) = b), pw m) ≤
      C * (y : ℝ) * Real.log ((x + y : ℕ) : ℝ) / ((Nat.totient q : ℝ) * Real.log (y : ℝ)) := by
  exact sieve_bt

/-- residue-class mass of the prime window. -/
theorem window_classes : ∀ ε : ℝ, 0 < ε → ∃ C h0 : ℝ, 0 < C ∧ 0 < h0 ∧ ∀ M h : ℝ, h0 ≤ h →
    M ^ ε ≤ h → h ≤ M / 10 → ∀ q : ℕ, 1 ≤ q → Squarefree q → q ≤ Qcut h →
    (∑ r ∈ Finset.range q,
      (∑ m ∈ (Finset.Icc (winLo M h) (winHi M h)).filter (fun m => (Nat.mod m q) = r), pw m) ^ 2) ≤
      C * h ^ 2 / (Nat.totient q : ℝ) := by
  intro ε hε
  obtain ⟨Cb, hCb, hbt⟩ := sieve_bt
  obtain ⟨H, hH3, hQ⟩ := sieve_qcut
  set A := 5 * Cb * (1 + 1 / ε) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨A ^ 2, H, by positivity, by linarith, ?_⟩
  intro M h hh hMh hhM q hq hsq hqQ
  have hh3 : 3 ≤ h := le_trans hH3 hh
  have hM10 : 10 * h ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  obtain ⟨x, y, hIcc, hxy, hy2, hyx, hyh, hy5, wl1, wh2, wh0⟩ := sieve_winxy M h hh3 hM10
  have hQ2 := hQ h hh
  have hqR : (q : ℝ) ≤ Qcut h := by exact_mod_cast hqQ
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hqq : (q : ℝ) * q ≤ h / 2 := by nlinarith
  have hqh : (q : ℝ) ≤ h / 2 := by nlinarith
  have hqy : q * q ≤ y := by
    have : (q : ℝ) * q ≤ y := by linarith
    exact_mod_cast this
  have hphi0 : (0:ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hlogh : 0 < Real.log h := Real.log_pos (by linarith)
  have hly : Real.log h ≤ Real.log (y : ℝ) := Real.log_le_log (by linarith) hyh
  have hly0 : 0 < Real.log (y : ℝ) := by linarith
  have hL := sieve_logM ε M h ((x + y : ℕ) : ℝ) hε (by linarith) hM0 hMh
    (by rw [hxy]; exact wh0) (by rw [hxy]; exact wh2)
  have hL0 : 0 ≤ Real.log ((x + y : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hB : ∀ r, (∑ m ∈ (Finset.Icc (winLo M h) (winHi M h)).filter (fun m => (Nat.mod m q) = r), pw m) ≤
      A * h / (Nat.totient q : ℝ) := by
    intro r
    rw [hIcc]
    refine le_trans (hbt q r x y hq hsq hy2 hqy hyx) ?_
    rw [div_le_div_iff₀ (mul_pos hphi0 hly0) hphi0]
    have e1 : Cb * (y : ℝ) * Real.log ((x + y : ℕ) : ℝ) ≤
        Cb * (5 * h) * ((1 + 1 / ε) * Real.log (y : ℝ)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hy5 hCb.le) _ hL0 (by positivity)
      exact le_trans hL (mul_le_mul_of_nonneg_left hly (by positivity))
    calc Cb * (y : ℝ) * Real.log ((x + y : ℕ) : ℝ) * (Nat.totient q : ℝ)
        ≤ Cb * (5 * h) * ((1 + 1 / ε) * Real.log (y : ℝ)) * (Nat.totient q : ℝ) :=
          mul_le_mul_of_nonneg_right e1 hphi0.le
      _ = A * h * ((Nat.totient q : ℝ) * Real.log (y : ℝ)) := by rw [hA]; ring
  have hB0 : ∀ r, 0 ≤
      (∑ m ∈ (Finset.Icc (winLo M h) (winHi M h)).filter (fun m => (Nat.mod m q) = r), pw m) :=
    fun r => Finset.sum_nonneg (fun m _ => sieve_pw_nonneg m)
  have hzero : ∀ r ∈ Finset.range q, ¬ Nat.Coprime q r →
      (∑ m ∈ (Finset.Icc (winLo M h) (winHi M h)).filter (fun m => (Nat.mod m q) = r), pw m) = 0 := by
    intro r _ hcop
    apply Finset.sum_eq_zero
    intro m hm
    obtain ⟨hmI, hmr⟩ := Finset.mem_filter.mp hm
    unfold pw
    split_ifs with hp
    · exfalso
      have hg1 : Nat.gcd q r ∣ m := by
        have h1 : Nat.gcd q r ∣ q * (m / q) + (Nat.mod m q) :=
          dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left q r) _)
            (by rw [hmr]; exact Nat.gcd_dvd_right q r)
        have e : q * (m / q) + Nat.mod m q = m := Nat.div_add_mod m q
        rwa [e] at h1
      rcases (Nat.dvd_prime hp).mp hg1 with h1 | h1
      · exact hcop h1
      · have hmq : m ∣ q := h1 ▸ Nat.gcd_dvd_left q r
        have hmle : m ≤ q := Nat.le_of_dvd (by omega) hmq
        have hmlo := (Finset.mem_Icc.mp hmI).1
        have : (winLo M h : ℝ) ≤ q := by exact_mod_cast le_trans hmlo hmle
        linarith
    · rfl
  calc (∑ r ∈ Finset.range q,
        (∑ m ∈ (Finset.Icc (winLo M h) (winHi M h)).filter (fun m => (Nat.mod m q) = r), pw m) ^ 2)
      = ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime q r),
        (∑ m ∈ (Finset.Icc (winLo M h) (winHi M h)).filter (fun m => (Nat.mod m q) = r), pw m) ^ 2 := by
        symm
        apply Finset.sum_filter_of_ne
        intro r hr hne
        by_contra hc
        exact hne (by rw [hzero r hr hc]; ring)
    _ ≤ ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime q r),
        (A * h / (Nat.totient q : ℝ)) ^ 2 := by
        apply Finset.sum_le_sum
        intro r _
        exact pow_le_pow_left₀ (hB0 r) (hB r) 2
    _ = (Nat.totient q : ℝ) * (A * h / (Nat.totient q : ℝ)) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, ← Nat.totient_eq_card_coprime]
    _ = A ^ 2 * h ^ 2 / (Nat.totient q : ℝ) := by field_simp

/-- L2 mass of the prime window. -/
theorem window_sq : ∀ ε : ℝ, 0 < ε → ∃ C h0 : ℝ, 0 < C ∧ 0 < h0 ∧ ∀ M h : ℝ, h0 ≤ h →
    M ^ ε ≤ h → h ≤ M / 10 →
    (∑ m ∈ Finset.Icc (winLo M h) (winHi M h), pw m ^ 2) ≤ C * h * Real.log h := by
  intro ε hε
  obtain ⟨Cb, hCb, hbt⟩ := sieve_bt1
  refine ⟨5 * Cb * (1 + 1 / ε) ^ 2, 3, by positivity, by norm_num, ?_⟩
  intro M h hh hMh hhM
  have hM10 : 10 * h ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  obtain ⟨x, y, hIcc, hxy, hy2, hyx, hyh, hy5, wl1, wh2, wh0⟩ := sieve_winxy M h hh hM10
  have hlogh : 0 < Real.log h := Real.log_pos (by linarith)
  have hly : Real.log h ≤ Real.log (y : ℝ) := Real.log_le_log (by linarith) hyh
  have hly0 : 0 < Real.log (y : ℝ) := by linarith
  have hL := sieve_logM ε M h ((x + y : ℕ) : ℝ) hε (by linarith) hM0 hMh
    (by rw [hxy]; exact wh0) (by rw [hxy]; exact wh2)
  have hL0 : 0 ≤ Real.log ((x + y : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hpt : ∀ m ∈ Finset.Icc (winLo M h) (winHi M h),
      pw m ^ 2 ≤ Real.log ((x + y : ℕ) : ℝ) * pw m := by
    intro m hm
    rw [sq]
    apply mul_le_mul_of_nonneg_right _ (sieve_pw_nonneg m)
    rw [hxy]
    exact sieve_pw_le m _ (Finset.mem_Icc.mp hm).2
  have hε1 : 0 < 1 + 1 / ε := by positivity
  calc _ ≤ ∑ m ∈ Finset.Icc (winLo M h) (winHi M h), Real.log ((x + y : ℕ) : ℝ) * pw m :=
        Finset.sum_le_sum hpt
    _ = Real.log ((x + y : ℕ) : ℝ) * ∑ m ∈ Finset.Ioc x (x + y), pw m := by
        rw [← Finset.mul_sum, hIcc]
    _ ≤ Real.log ((x + y : ℕ) : ℝ) *
        (Cb * (y : ℝ) * Real.log ((x + y : ℕ) : ℝ) / Real.log (y : ℝ)) :=
        mul_le_mul_of_nonneg_left (hbt x y hy2 hyx) hL0
    _ ≤ _ := by
        rw [mul_div_assoc', div_le_iff₀ hly0]
        have hLL : Real.log ((x + y : ℕ) : ℝ) * Real.log ((x + y : ℕ) : ℝ) ≤
            ((1 + 1 / ε) * Real.log h) * ((1 + 1 / ε) * Real.log h) :=
          mul_le_mul hL hL hL0 (by positivity)
        calc Real.log ((x + y : ℕ) : ℝ) * (Cb * (y : ℝ) * Real.log ((x + y : ℕ) : ℝ))
            = (Cb * (y : ℝ)) * (Real.log ((x + y : ℕ) : ℝ) * Real.log ((x + y : ℕ) : ℝ)) := by
              ring
          _ ≤ (Cb * (5 * h)) * (((1 + 1 / ε) * Real.log h) * ((1 + 1 / ε) * Real.log h)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hy5 hCb.le) hLL
                (mul_nonneg hL0 hL0) (by positivity)
          _ = 5 * Cb * (1 + 1 / ε) ^ 2 * h * Real.log h * Real.log h := by ring
          _ ≤ 5 * Cb * (1 + 1 / ε) ^ 2 * h * Real.log h * Real.log (y : ℝ) :=
              mul_le_mul_of_nonneg_left hly (by positivity)

/-- primes near n in a sub-window (used for the model mass of a grid piece). -/
theorem short_window : ∀ ε : ℝ, 0 < ε → ∃ C h0 : ℝ, 0 < C ∧ 0 < h0 ∧ ∀ M h : ℝ, h0 ≤ h →
    M ^ ε ≤ h → h ≤ M / 10 → ∀ n ∈ NSet M h, ∀ a0 b0 : ℕ, 1 ≤ a0 → b0 ≤ Nat.floor h →
    (∑ t ∈ Finset.Icc a0 b0, pw (n - t)) ≤ C * (((b0 + 1 - a0 : ℕ) : ℝ) + Real.sqrt h) ∧
    (∑ t ∈ Finset.Icc a0 b0, pw (n + t)) ≤ C * (((b0 + 1 - a0 : ℕ) : ℝ) + Real.sqrt h) := by
  intro ε hε
  obtain ⟨Cb, hCb, hbt⟩ := sieve_bt1
  refine ⟨4 * Cb * (1 + 1 / ε), 4, by positivity, by norm_num, ?_⟩
  intro M h hh hMh hhM n hn a0 b0 ha0 hb0
  have hM0 : 0 < M := by linarith
  obtain ⟨hn1, hn2⟩ := sieve_nset M h (by linarith) (by linarith) n hn
  have hb0R : (b0 : ℝ) ≤ h := le_trans (by exact_mod_cast hb0) (Nat.floor_le (by linarith))
  have hsq0 := Real.sqrt_nonneg h
  have hsqh : Real.sqrt h ≤ h := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hnonneg : 0 ≤ 4 * Cb * (1 + 1 / ε) * (((b0 + 1 - a0 : ℕ) : ℝ) + Real.sqrt h) := by
    positivity
  rcases lt_or_ge b0 a0 with hab | hab
  · have hE : Finset.Icc a0 b0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hE, Finset.sum_empty, Finset.sum_empty]
    exact ⟨hnonneg, hnonneg⟩
  set L := b0 + 1 - a0 with hLdef
  set y := max L (Nat.ceil (Real.sqrt h)) with hydef
  have hyL : L ≤ y := le_max_left _ _
  have hy1 : Real.sqrt h ≤ (y : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right _ _)
  have hL0 : (0:ℝ) ≤ L := Nat.cast_nonneg _
  have hy2 : (y : ℝ) ≤ L + Real.sqrt h + 1 := by
    rcases le_total L (Nat.ceil (Real.sqrt h)) with hc | hc
    · rw [hydef, max_eq_right hc]
      have := Nat.ceil_lt_add_one hsq0
      linarith
    · rw [hydef, max_eq_left hc]
      linarith
  have hLR : (L : ℝ) ≤ h + 1 := by
    have : L ≤ b0 + 1 := by omega
    have : (L : ℝ) ≤ b0 + 1 := by exact_mod_cast this
    linarith
  have hyh : (y : ℝ) ≤ 2 * h + 2 := by linarith
  have ha0R : (a0 : ℝ) ≤ h := le_trans (by exact_mod_cast hab) hb0R
  refine ⟨?_, ?_⟩
  · have hbig : a0 + y + y ≤ n := by
      have : (a0 : ℝ) + y + y ≤ n := by linarith
      exact_mod_cast this
    have hsub : (Finset.Icc a0 b0).image (fun t => n - t) ⊆
        Finset.Ioc (n - a0 - y) (n - a0 - y + y) := by
      intro m hm
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
      have := Finset.mem_Icc.mp ht
      simp only [Finset.mem_Ioc]
      omega
    have hinj : Set.InjOn (fun t => n - t) (Finset.Icc a0 b0 : Set ℕ) := by
      intro t1 ht1 t2 ht2 he
      have := Finset.mem_Icc.mp ht1
      have := Finset.mem_Icc.mp ht2
      simp only at he
      omega
    rw [← Finset.sum_image (f := pw) hinj]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun m _ _ => sieve_pw_nonneg m)) ?_
    have hxyv : n - a0 - y + y ≤ n := by omega
    have hxyR : ((n - a0 - y + y : ℕ) : ℝ) ≤ 2 * M := by
      have : ((n - a0 - y + y : ℕ) : ℝ) ≤ n := by exact_mod_cast hxyv
      linarith
    exact sieve_short_core Cb ε h M hCb hε hh hM0 hMh hbt (n - a0 - y) y L (by omega) hy1 hy2
      hxyR
  · have hbig : y ≤ n := by
      have : (y : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hsub : (Finset.Icc a0 b0).image (fun t => n + t) ⊆
        Finset.Ioc (n + a0 - 1) (n + a0 - 1 + y) := by
      intro m hm
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
      have := Finset.mem_Icc.mp ht
      simp only [Finset.mem_Ioc]
      omega
    have hinj : Set.InjOn (fun t => n + t) (Finset.Icc a0 b0 : Set ℕ) := by
      intro t1 _ t2 _ he
      simp only at he
      omega
    rw [← Finset.sum_image (f := pw) hinj]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun m _ _ => sieve_pw_nonneg m)) ?_
    have hxyv : n + a0 - 1 + y ≤ n + a0 + y := by omega
    have hxyR : ((n + a0 - 1 + y : ℕ) : ℝ) ≤ 2 * M := by
      have : ((n + a0 - 1 + y : ℕ) : ℝ) ≤ (n : ℝ) + a0 + y := by exact_mod_cast hxyv
      linarith
    exact sieve_short_core Cb ε h M hCb hε hh hM0 hMh hbt (n + a0 - 1) y L (by omega) hy1 hy2
      hxyR

-- @@ parseval

theorem parseval_eK_add (x y : ℝ) : eK (x + y) = eK x * eK y := by
  unfold eK
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem parseval_eK_int (k : ℤ) : eK (k : ℝ) = 1 := by
  unfold eK
  have e : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [e, Complex.exp_int_mul_two_pi_mul_I]

theorem parseval_eK_shift (x : ℝ) (k : ℤ) : eK (x + k) = eK x := by
  rw [parseval_eK_add, parseval_eK_int, mul_one]

theorem parseval_norm_eK (x : ℝ) : ‖eK x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem parseval_eK_conj (x : ℝ) : eK x * (starRingEnd ℂ) (eK x) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, parseval_norm_eK]
  simp

theorem parseval_eK_mod (N c a b : ℕ) (hN : 1 ≤ N) (h : (Nat.mod a N) = (Nat.mod b N)) :
    eK ((c : ℝ) * (a : ℝ) / (N : ℝ)) = eK ((c : ℝ) * (b : ℝ) / (N : ℝ)) := by
  have hN' : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    exact this.ne'
  have key : ∀ x : ℕ, eK ((c : ℝ) * (x : ℝ) / (N : ℝ)) =
      eK ((c : ℝ) * (((Nat.mod x N) : ℕ) : ℝ) / (N : ℝ)) := by
    intro x
    have hx := Nat.div_add_mod x N
    have e : (c : ℝ) * (x : ℝ) / (N : ℝ) =
        (c : ℝ) * (((Nat.mod x N) : ℕ) : ℝ) / (N : ℝ) + (((c * (x / N) : ℕ) : ℤ) : ℝ) := by
      have hxr : (x : ℝ) = (N : ℝ) * ((x / N : ℕ) : ℝ) + (((Nat.mod x N) : ℕ) : ℝ) := by
        exact_mod_cast hx.symm
      rw [hxr, Int.cast_natCast, Nat.cast_mul]
      field_simp
      ring
    rw [e, parseval_eK_shift]
  rw [key a, key b, h]

theorem parseval_eK_mod' (N c a b : ℕ) (hN : 1 ≤ N) (h : (Nat.mod a N) = (Nat.mod b N)) :
    eK ((a : ℝ) * (c : ℝ) / (N : ℝ)) = eK ((b : ℝ) * (c : ℝ) / (N : ℝ)) := by
  rw [mul_comm (a : ℝ), mul_comm (b : ℝ)]
  exact parseval_eK_mod N c a b hN h

theorem parseval_rot1 {β : Type*} [AddCommMonoid β] (N : ℕ) (G : ℕ → β) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range N, G ((Nat.mod (n + 1) N)) = ∑ n ∈ Finset.range N, G n := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ' G, natmod_self]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have := Finset.mem_range.mp hn
  rw [natmod_eq_of_lt (by omega)]

theorem parseval_shift {β : Type*} [AddCommMonoid β] (N : ℕ) (hN : 1 ≤ N) :
    ∀ (s : ℕ) (F : ℕ → β), ∑ n ∈ Finset.range N, F ((Nat.mod (n + s) N)) = ∑ n ∈ Finset.range N, F n := by
  intro s
  induction s with
  | zero =>
    intro F
    apply Finset.sum_congr rfl
    intro n hn
    rw [Nat.add_zero, natmod_eq_of_lt (Finset.mem_range.mp hn)]
  | succ s ih =>
    intro F
    have e : ∀ n, (Nat.mod (n + (s + 1)) N) = (Nat.mod ((Nat.mod (n + 1) N) + s) N) := by
      intro n
      rw [natmod_add_mod]
      congr 1
      ring
    simp_rw [e]
    exact (parseval_rot1 N (fun m => F ((Nat.mod (m + s) N))) hN).trans (ih F)

theorem parseval_dft_mod (N : ℕ) (g : ℕ → ℝ) (hN : 1 ≤ N) (j : ℕ) :
    dft N g ((Nat.mod j N)) = dft N g j := by
  unfold dft
  apply Finset.sum_congr rfl
  intro t _
  rw [parseval_eK_mod N t ((Nat.mod j N)) j hN (Nat.mod_mod j N)]

theorem parseval_dft_conv (N : ℕ) (u g : ℕ → ℝ) (hN : 1 ≤ N) (j : ℕ) :
    dft N (fun n => ∑ t ∈ Finset.range N, u t * g ((Nat.mod (n + N - t) N))) j = dft N u j * dft N g j := by
  have inner : ∀ t ∈ Finset.range N,
      ∑ n ∈ Finset.range N, ((g ((Nat.mod (n + N - t) N)) : ℝ) : ℂ) * eK ((n : ℝ) * (j : ℝ) / (N : ℝ)) =
        eK ((t : ℝ) * (j : ℝ) / (N : ℝ)) *
          ∑ m ∈ Finset.range N, ((g m : ℝ) : ℂ) * eK ((m : ℝ) * (j : ℝ) / (N : ℝ)) := by
    intro t ht
    have htN := Finset.mem_range.mp ht
    have step : ∀ n ∈ Finset.range N,
        ((g ((Nat.mod (n + N - t) N)) : ℝ) : ℂ) * eK ((n : ℝ) * (j : ℝ) / (N : ℝ)) =
          (fun m => ((g m : ℝ) : ℂ) * eK (((m + t : ℕ) : ℝ) * (j : ℝ) / (N : ℝ)))
            ((Nat.mod (n + (N - t)) N)) := by
      intro n hn
      have e1 : n + (N - t) = n + N - t := by omega
      show _ = ((g ((Nat.mod (n + (N - t)) N)) : ℝ) : ℂ) *
        eK ((((Nat.mod (n + (N - t)) N) + t : ℕ) : ℝ) * (j : ℝ) / (N : ℝ))
      rw [e1]
      congr 1
      apply parseval_eK_mod' N j n _ hN
      rw [natmod_add_mod, Nat.sub_add_cancel (by omega : t ≤ n + N), natmod_add_right]
    rw [Finset.sum_congr rfl step]
    rw [parseval_shift N hN (N - t)
      (fun m => ((g m : ℝ) : ℂ) * eK (((m + t : ℕ) : ℝ) * (j : ℝ) / (N : ℝ)))]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [show (((m + t : ℕ) : ℝ) * (j : ℝ) / (N : ℝ)) =
      (m : ℝ) * (j : ℝ) / (N : ℝ) + (t : ℝ) * (j : ℝ) / (N : ℝ) by push_cast; ring, parseval_eK_add]
    ring
  unfold dft
  push_cast
  rw [Finset.sum_mul]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  have e2 : ∑ n ∈ Finset.range N, ((u t : ℝ) : ℂ) * ((g ((Nat.mod (n + N - t) N)) : ℝ) : ℂ) *
      eK ((n : ℝ) * (j : ℝ) / (N : ℝ)) =
      ((u t : ℝ) : ℂ) * ∑ n ∈ Finset.range N, ((g ((Nat.mod (n + N - t) N)) : ℝ) : ℂ) *
        eK ((n : ℝ) * (j : ℝ) / (N : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [e2, inner t ht]
  ring

theorem parseval_dft_corr (N : ℕ) (u g : ℕ → ℝ) (hN : 1 ≤ N) (j : ℕ) :
    dft N (fun n => ∑ t ∈ Finset.range N, u t * g ((Nat.mod (n + t) N))) j =
      (starRingEnd ℂ) (dft N u j) * dft N g j := by
  have inner : ∀ t ∈ Finset.range N,
      ∑ n ∈ Finset.range N, ((g ((Nat.mod (n + t) N)) : ℝ) : ℂ) * eK ((n : ℝ) * (j : ℝ) / (N : ℝ)) =
        (starRingEnd ℂ) (eK ((t : ℝ) * (j : ℝ) / (N : ℝ))) *
          ∑ m ∈ Finset.range N, ((g m : ℝ) : ℂ) * eK ((m : ℝ) * (j : ℝ) / (N : ℝ)) := by
    intro t _
    have step : ∀ n ∈ Finset.range N,
        ((g ((Nat.mod (n + t) N)) : ℝ) : ℂ) * eK ((n : ℝ) * (j : ℝ) / (N : ℝ)) =
          (fun m => ((g m : ℝ) : ℂ) * eK ((m : ℝ) * (j : ℝ) / (N : ℝ)) *
            (starRingEnd ℂ) (eK ((t : ℝ) * (j : ℝ) / (N : ℝ)))) ((Nat.mod (n + t) N)) := by
      intro n _
      show _ = ((g ((Nat.mod (n + t) N)) : ℝ) : ℂ) * eK ((((Nat.mod (n + t) N) : ℕ) : ℝ) * (j : ℝ) / (N : ℝ)) *
            (starRingEnd ℂ) (eK ((t : ℝ) * (j : ℝ) / (N : ℝ)))
      rw [parseval_eK_mod' N j ((Nat.mod (n + t) N)) (n + t) hN (Nat.mod_mod _ _)]
      rw [show (((n + t : ℕ) : ℝ) * (j : ℝ) / (N : ℝ)) =
        (n : ℝ) * (j : ℝ) / (N : ℝ) + (t : ℝ) * (j : ℝ) / (N : ℝ) by push_cast; ring, parseval_eK_add]
      rw [mul_assoc, mul_assoc, parseval_eK_conj, mul_one]
    rw [Finset.sum_congr rfl step]
    rw [parseval_shift N hN t
      (fun m => ((g m : ℝ) : ℂ) * eK ((m : ℝ) * (j : ℝ) / (N : ℝ)) *
            (starRingEnd ℂ) (eK ((t : ℝ) * (j : ℝ) / (N : ℝ))))]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  unfold dft
  push_cast
  rw [map_sum, Finset.sum_mul]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  have e2 : ∑ n ∈ Finset.range N, ((u t : ℝ) : ℂ) * ((g ((Nat.mod (n + t) N)) : ℝ) : ℂ) *
      eK ((n : ℝ) * (j : ℝ) / (N : ℝ)) =
      ((u t : ℝ) : ℂ) * ∑ n ∈ Finset.range N, ((g ((Nat.mod (n + t) N)) : ℝ) : ℂ) *
        eK ((n : ℝ) * (j : ℝ) / (N : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [e2, inner t ht, map_mul, Complex.conj_ofReal]
  ring

theorem parseval_K_shift (a0 b0 : ℕ) (x : ℝ) (k : ℤ) : Kexp a0 b0 (x + k) = Kexp a0 b0 x := by
  unfold Kexp
  apply Finset.sum_congr rfl
  intro t _
  rw [show (t : ℝ) * (x + k) = t * x + ((t * k : ℤ) : ℝ) by push_cast; ring, parseval_eK_shift]

theorem parseval_l2_aux (N : ℕ) (g : ℕ → ℝ) (hN : 1 ≤ N) :
    (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, ‖dft N g j‖ ^ 2 = ∑ m ∈ Finset.range N, g m ^ 2 := by
  have hN' : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    exact this.ne'
  have hP : ∑ j ∈ Finset.range N,
      ‖∑ k ∈ Finset.range N, ((g k : ℝ) : ℂ) * eK ((j : ℝ) * (k : ℝ) / (N : ℝ))‖ ^ 2 =
      (N : ℝ) * ∑ k ∈ Finset.range N, ‖((g k : ℝ) : ℂ)‖ ^ 2 :=
    Conjectures.Goldbach.DiscreteParseval N (fun k => ((g k : ℝ) : ℂ))
  have e1 : ∀ j, dft N g j =
      ∑ k ∈ Finset.range N, ((g k : ℝ) : ℂ) * eK ((j : ℝ) * (k : ℝ) / (N : ℝ)) := by
    intro j
    unfold dft
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm (k : ℝ)]
  simp_rw [e1]
  rw [hP]
  have e2 : ∀ k, ‖((g k : ℝ) : ℂ)‖ ^ 2 = g k ^ 2 := by
    intro k
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [e2]
  field_simp

theorem parseval_K_l2 (N a0 b0 : ℕ) (hb : b0 < N) :
    (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, ‖Kexp a0 b0 ((j : ℝ) / (N : ℝ))‖ ^ 2 =
      ((Finset.Icc a0 b0).card : ℝ) := by
  have hN : 1 ≤ N := by omega
  have hsub : Finset.Icc a0 b0 ⊆ Finset.range N := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    rw [Finset.mem_range]
    omega
  have h := parseval_l2_aux N (fun t => if t ∈ Finset.Icc a0 b0 then (1 : ℝ) else 0) hN
  have e1 : ∀ j, dft N (fun t => if t ∈ Finset.Icc a0 b0 then (1 : ℝ) else 0) j =
      Kexp a0 b0 ((j : ℝ) / (N : ℝ)) := by
    intro j
    unfold dft Kexp
    rw [← Finset.sum_subset hsub (fun x _ hx => by simp [hx])]
    apply Finset.sum_congr rfl
    intro t ht
    simp only [if_pos ht]
    push_cast
    rw [one_mul, mul_div_assoc]
  simp_rw [e1] at h
  rw [h]
  rw [← Finset.sum_subset hsub (fun x _ hx => by simp [hx])]
  rw [Finset.sum_congr rfl (fun x hx => by rw [if_pos hx, one_pow]), Finset.sum_const, nsmul_eq_mul,
    mul_one]

theorem parseval_fiber (N q m0 : ℕ) (g : ℕ → ℝ) (hq : 1 ≤ q) (hm : N = q * m0) (hm0 : 1 ≤ m0)
    (j : ℕ) :
    ∑ a ∈ Finset.range q, ‖dft N g (j + a * m0)‖ ^ 2 ≤
      (q : ℝ) * ∑ r ∈ Finset.range q,
        (∑ m ∈ (Finset.range N).filter (fun m => (Nat.mod m q) = r), |g m|) ^ 2 := by
  have hq' : (q : ℝ) ≠ 0 := by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    exact this.ne'
  have hm0' : (m0 : ℝ) ≠ 0 := by
    have : (0 : ℝ) < m0 := by exact_mod_cast hm0
    exact this.ne'
  have hNr : (N : ℝ) = (q : ℝ) * (m0 : ℝ) := by rw [hm]; push_cast; ring
  let G : ℕ → ℂ := fun r => ∑ t ∈ (Finset.range N).filter (fun t => (Nat.mod t q) = r),
    ((g t : ℝ) : ℂ) * eK ((t : ℝ) * (j : ℝ) / (N : ℝ))
  have hdec : ∀ a, dft N g (j + a * m0) =
      ∑ r ∈ Finset.range q, G r * eK ((a : ℝ) * (r : ℝ) / (q : ℝ)) := by
    intro a
    unfold dft
    have hterm : ∀ t, ((g t : ℝ) : ℂ) * eK ((t : ℝ) * ((j + a * m0 : ℕ) : ℝ) / (N : ℝ)) =
        ((g t : ℝ) : ℂ) * eK ((t : ℝ) * (j : ℝ) / (N : ℝ)) *
          eK ((a : ℝ) * (((Nat.mod t q) : ℕ) : ℝ) / (q : ℝ)) := by
      intro t
      have e1 : (t : ℝ) * ((j + a * m0 : ℕ) : ℝ) / (N : ℝ) =
          (t : ℝ) * (j : ℝ) / (N : ℝ) + (a : ℝ) * (t : ℝ) / (q : ℝ) := by
        rw [hNr]
        push_cast
        field_simp
      rw [e1, parseval_eK_add, parseval_eK_mod q a t ((Nat.mod t q)) hq (Nat.mod_mod t q).symm]
      ring
    rw [Finset.sum_congr rfl (fun t _ => hterm t)]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun t => (Nat.mod t q)) (t := Finset.range q)
      (fun t _ => Finset.mem_range.mpr (Nat.mod_lt t (by omega)))]
    apply Finset.sum_congr rfl
    intro r _
    simp only [G, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t ht
    rw [(Finset.mem_filter.mp ht).2]
  have hP : ∑ a ∈ Finset.range q,
      ‖∑ r ∈ Finset.range q, G r * eK ((a : ℝ) * (r : ℝ) / (q : ℝ))‖ ^ 2 =
      (q : ℝ) * ∑ r ∈ Finset.range q, ‖G r‖ ^ 2 :=
    Conjectures.Goldbach.DiscreteParseval q G
  rw [Finset.sum_congr rfl (fun a _ => by rw [hdec a]), hP]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro r _
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro t _
  rw [norm_mul, parseval_norm_eK, mul_one, Complex.norm_real, Real.norm_eq_abs]


theorem parseval_l2 : ∀ (N : ℕ) (g : ℕ → ℝ), 1 ≤ N →
    (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, ‖dft N g j‖ ^ 2 = ∑ m ∈ Finset.range N, g m ^ 2 := by
  intro N g hN
  exact parseval_l2_aux N g hN

theorem parseval_conv : ∀ (N : ℕ) (u g : ℕ → ℝ), 1 ≤ N →
    ∑ n ∈ Finset.range N, (∑ t ∈ Finset.range N, u t * g ((Nat.mod (n + N - t) N))) ^ 2 =
      (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, ‖dft N u j‖ ^ 2 * ‖dft N g j‖ ^ 2 := by
  intro N u g hN
  refine (parseval_l2_aux N (fun n => ∑ t ∈ Finset.range N, u t * g ((Nat.mod (n + N - t) N))) hN).symm.trans ?_
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [parseval_dft_conv N u g hN j, norm_mul, mul_pow]

theorem parseval_corr : ∀ (N : ℕ) (u g : ℕ → ℝ), 1 ≤ N →
    ∑ n ∈ Finset.range N, (∑ t ∈ Finset.range N, u t * g ((Nat.mod (n + t) N))) ^ 2 =
      (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, ‖dft N u j‖ ^ 2 * ‖dft N g j‖ ^ 2 := by
  intro N u g hN
  refine (parseval_l2_aux N (fun n => ∑ t ∈ Finset.range N, u t * g ((Nat.mod (n + t) N))) hN).symm.trans ?_
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [parseval_dft_corr N u g hN j, norm_mul, mul_pow, Complex.norm_conj]

theorem arc_shift : ∀ (N q a0 b0 : ℕ) (g : ℕ → ℝ), 1 ≤ q → q ∣ N → b0 < N →
    (1 / (N : ℝ)) * ∑ j ∈ Finset.range N,
      (∑ a ∈ Finset.range q, ‖Kexp a0 b0 ((j : ℝ) / (N : ℝ) - (a : ℝ) / (q : ℝ))‖ ^ 2) *
        ‖dft N g j‖ ^ 2 ≤
      ((Finset.Icc a0 b0).card : ℝ) * (q : ℝ) *
        ∑ r ∈ Finset.range q, (∑ m ∈ (Finset.range N).filter (fun m => (Nat.mod m q) = r), |g m|) ^ 2 := by
  intro N q a0 b0 g hq hqN hb
  have hN : 1 ≤ N := by omega
  obtain ⟨m0, hm⟩ := hqN
  have hm0 : 1 ≤ m0 := by
    rcases Nat.eq_zero_or_pos m0 with h0 | h0
    · rw [h0, Nat.mul_zero] at hm
      omega
    · exact h0
  have hq' : (q : ℝ) ≠ 0 := by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    exact this.ne'
  have hm0' : (m0 : ℝ) ≠ 0 := by
    have : (0 : ℝ) < m0 := by exact_mod_cast hm0
    exact this.ne'
  have hNr : (N : ℝ) = (q : ℝ) * (m0 : ℝ) := by rw [hm]; push_cast; ring
  have hA : ∀ a : ℕ, ∑ j ∈ Finset.range N,
      ‖Kexp a0 b0 ((j : ℝ) / (N : ℝ) - (a : ℝ) / (q : ℝ))‖ ^ 2 * ‖dft N g j‖ ^ 2 =
      ∑ j ∈ Finset.range N, ‖Kexp a0 b0 ((j : ℝ) / (N : ℝ))‖ ^ 2 * ‖dft N g (j + a * m0)‖ ^ 2 := by
    intro a
    refine (parseval_shift N hN (a * m0) (fun i =>
      ‖Kexp a0 b0 ((i : ℝ) / (N : ℝ) - (a : ℝ) / (q : ℝ))‖ ^ 2 * ‖dft N g i‖ ^ 2)).symm.trans ?_
    apply Finset.sum_congr rfl
    intro j _
    show ‖Kexp a0 b0 ((((Nat.mod (j + a * m0) N) : ℕ) : ℝ) / (N : ℝ) - (a : ℝ) / (q : ℝ))‖ ^ 2 *
      ‖dft N g ((Nat.mod (j + a * m0) N))‖ ^ 2 = _
    have hx := Nat.div_add_mod (j + a * m0) N
    generalize (j + a * m0) / N = k at hx
    have hr : (((Nat.mod (j + a * m0) N) : ℕ) : ℝ) =
        (j : ℝ) + (a : ℝ) * (m0 : ℝ) - (N : ℝ) * ((k : ℕ) : ℝ) := by
      have hx' : ((N * k + (Nat.mod (j + a * m0) N) : ℕ) : ℝ) = ((j + a * m0 : ℕ) : ℝ) := by
        exact congrArg (fun m : ℕ => (m : ℝ)) hx
      push_cast at hx'
      linarith
    have e : (((Nat.mod (j + a * m0) N) : ℕ) : ℝ) / (N : ℝ) - (a : ℝ) / (q : ℝ) =
        (j : ℝ) / (N : ℝ) + ((-((k : ℕ) : ℤ)) : ℝ) := by
      rw [hr, hNr]
      push_cast
      field_simp
      ring
    rw [parseval_dft_mod N g hN, e, ← Int.cast_neg, parseval_K_shift]
  have hB := parseval_fiber N q m0 g hq hm hm0
  calc (1 / (N : ℝ)) * ∑ j ∈ Finset.range N,
      (∑ a ∈ Finset.range q, ‖Kexp a0 b0 ((j : ℝ) / (N : ℝ) - (a : ℝ) / (q : ℝ))‖ ^ 2) *
        ‖dft N g j‖ ^ 2
      = (1 / (N : ℝ)) * ∑ a ∈ Finset.range q, ∑ j ∈ Finset.range N,
          ‖Kexp a0 b0 ((j : ℝ) / (N : ℝ) - (a : ℝ) / (q : ℝ))‖ ^ 2 * ‖dft N g j‖ ^ 2 := by
        congr 1
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
    _ = (1 / (N : ℝ)) * ∑ a ∈ Finset.range q, ∑ j ∈ Finset.range N,
          ‖Kexp a0 b0 ((j : ℝ) / (N : ℝ))‖ ^ 2 * ‖dft N g (j + a * m0)‖ ^ 2 := by
        rw [Finset.sum_congr rfl (fun a _ => hA a)]
    _ = (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, ‖Kexp a0 b0 ((j : ℝ) / (N : ℝ))‖ ^ 2 *
          ∑ a ∈ Finset.range q, ‖dft N g (j + a * m0)‖ ^ 2 := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, ‖Kexp a0 b0 ((j : ℝ) / (N : ℝ))‖ ^ 2 *
          ((q : ℝ) * ∑ r ∈ Finset.range q,
            (∑ m ∈ (Finset.range N).filter (fun m => (Nat.mod m q) = r), |g m|) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (hB j) (by positivity)
    _ = ((Finset.Icc a0 b0).card : ℝ) * (q : ℝ) *
        ∑ r ∈ Finset.range q, (∑ m ∈ (Finset.range N).filter (fun m => (Nat.mod m q) = r), |g m|) ^ 2 := by
        rw [← Finset.sum_mul, ← mul_assoc, parseval_K_l2 N a0 b0 hb, mul_assoc]

-- @@ lambda

theorem lambda_pw_nonneg (k : ℕ) : 0 ≤ pw k := by
  unfold pw
  split_ifs with hp
  · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  · exact le_refl 0

theorem lambda_pw_le_vm (k : ℕ) : pw k ≤ ArithmeticFunction.vonMangoldt k := by
  unfold pw
  split_ifs with hp
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem lambda_sum_range_vm_sub_pw (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (ArithmeticFunction.vonMangoldt k - pw k) =
      Chebyshev.psi (m : ℝ) - Chebyshev.theta (m : ℝ) := by
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Finset.sum_filter,
    Finset.sum_sub_distrib, Nat.range_succ_eq_Icc_zero]
  rfl

theorem lambda_sum_range_pw (b : ℕ) :
    ∑ k ∈ Finset.range (b + 1), pw k = Chebyshev.theta (b : ℝ) := by
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Finset.sum_filter, Nat.range_succ_eq_Icc_zero]
  rfl

theorem lambda_eK_add_int (x : ℝ) (n : ℤ) : eK (x + n) = eK x := by
  unfold eK
  have e : (((2 * Real.pi * (x + n) : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem lambda_norm_eK (x : ℝ) : ‖eK x‖ = 1 := by
  unfold eK
  exact Complex.norm_exp_ofReal_mul_I _

theorem lambda_Spre_fract (b : ℕ) (α : ℝ) : Spre b α = Spre b (Int.fract α) := by
  unfold Spre
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  have e : (k : ℝ) * α = (k : ℝ) * Int.fract α + (((k : ℤ) * ⌊α⌋ : ℤ) : ℝ) := by
    rw [Int.fract]
    push_cast
    ring
  rw [e, lambda_eK_add_int]

theorem lambda_Spre_triv (b : ℕ) (α : ℝ) : ‖Spre b α‖ ≤ Real.log 4 * (b : ℝ) := by
  unfold Spre
  refine le_trans (norm_sum_le _ _) ?_
  have h1 : ∀ k ∈ Finset.range (b + 1), ‖(pw k : ℂ) * eK ((k : ℝ) * α)‖ = pw k := by
    intro k _
    rw [norm_mul, lambda_norm_eK, mul_one, Complex.norm_real, Real.norm_of_nonneg (lambda_pw_nonneg k)]
  rw [Finset.sum_congr rfl h1, lambda_sum_range_pw]
  exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg b)

theorem lambda_natlog_le (n : ℕ) (hn : 1 ≤ n) : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
  have hp : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hp' : (2 : ℝ) ^ (Nat.log 2 n) ≤ n := by exact_mod_cast hp
  have h := Real.log_le_log (by positivity) hp'
  rw [Real.log_pow] at h
  have hl2 := Real.log_two_gt_d9
  have hk : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem theta_ap_grh : ∃ C : ℝ, 0 < C ∧ ∀ q r m : ℕ, 1 ≤ q → r < q → Nat.Coprime r q → 1 ≤ m →
    |thetaAP q r m - (m : ℝ) / (Nat.totient q : ℝ)| ≤
      C * Real.sqrt (m : ℝ) * Real.log (2 * (q : ℝ) * (m : ℝ)) ^ 2 := by
  obtain ⟨C0, hC0, hG⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨C0 + 3, by linarith, ?_⟩
  intro q r m hq hr hrq hm
  have hphi : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
    have : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
    exact_mod_cast this
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hl2 := Real.log_two_gt_d9
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · have hm1 : m = 1 := by omega
    subst hm1
    have h0 : thetaAP q r 1 = 0 := by
      unfold thetaAP
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      unfold pw
      rw [ite_eq_right_iff.mpr]
      intro hp
      have := hp.two_le
      omega
    rw [h0]
    have hL : Real.log 2 ≤ Real.log (2 * (q : ℝ) * ((1 : ℕ) : ℝ)) :=
      Real.log_le_log (by norm_num) (by push_cast; linarith)
    have hinv : (1 : ℝ) / (Nat.totient q : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hphi
    have hpos : 0 < (1 : ℝ) / (Nat.totient q : ℝ) := by positivity
    have hsq : Real.sqrt ((1 : ℕ) : ℝ) = 1 := by simp
    rw [hsq, zero_sub, abs_neg, Nat.cast_one, abs_of_pos hpos]
    simp only [Nat.cast_one, mul_one] at hL ⊢
    have h69 : (69 / 100 : ℝ) ≤ Real.log 2 := by norm_num at hl2 ⊢; linarith
    have hLL : (69 / 100 : ℝ) ^ 2 ≤ Real.log (2 * (q : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (le_trans h69 hL) 2
    nlinarith
  · have hG' := hG q r m (by omega) hrq hm2
    rw [Nat.mod_eq_of_lt hr] at hG'
    have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    set L := Real.log (2 * (q : ℝ) * (m : ℝ)) with hLdef
    have hD : (∑ k ∈ Finset.range (m + 1) with (Nat.mod k q) = r, ArithmeticFunction.vonMangoldt k) -
        thetaAP q r m =
        ∑ k ∈ Finset.range (m + 1) with (Nat.mod k q) = r, (ArithmeticFunction.vonMangoldt k - pw k) := by
      unfold thetaAP
      rw [Finset.sum_sub_distrib]
    have hD0 : 0 ≤ (∑ k ∈ Finset.range (m + 1) with (Nat.mod k q) = r, ArithmeticFunction.vonMangoldt k) -
        thetaAP q r m := by
      rw [hD]
      apply Finset.sum_nonneg
      intro k _
      linarith [lambda_pw_le_vm k]
    have hD1 : (∑ k ∈ Finset.range (m + 1) with (Nat.mod k q) = r, ArithmeticFunction.vonMangoldt k) -
        thetaAP q r m ≤ 2 * Real.sqrt (m : ℝ) * Real.log (m : ℝ) := by
      rw [hD]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_) ?_
      · intro k _ _
        linarith [lambda_pw_le_vm k]
      · rw [lambda_sum_range_vm_sub_pw]
        exact Chebyshev.psi_sub_theta_le (by linarith)
    have hlogm : Real.log (m : ℝ) ≤ L :=
      Real.log_le_log (by linarith) (by nlinarith)
    have hL1 : 1 ≤ L := by
      have h4 : Real.log 4 ≤ L := Real.log_le_log (by norm_num) (by nlinarith)
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast
        ring
      linarith
    have hLsq : L ≤ L ^ 2 := by nlinarith
    have hs : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
    have hfin : 2 * Real.sqrt (m : ℝ) * Real.log (m : ℝ) ≤ 3 * (Real.sqrt (m : ℝ) * L ^ 2) := by
      have := mul_le_mul_of_nonneg_left (le_trans hlogm hLsq) hs
      have hL2 : 0 ≤ Real.sqrt (m : ℝ) * L ^ 2 := by positivity
      nlinarith
    have hG'' : |(∑ k ∈ Finset.range (m + 1) with Nat.mod k q = r,
        ArithmeticFunction.vonMangoldt k) - (m : ℝ) / q.totient| ≤
        C0 * Real.sqrt (m : ℝ) * L ^ 2 := hG'
    have hab := abs_le.mp hG''
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith

theorem lam_major : ∃ C : ℝ, 0 < C ∧ ∀ (b q a : ℕ) (β : ℝ), 1 ≤ q → Nat.Coprime a q →
    ‖Spre b ((a : ℝ) / (q : ℝ) + β) -
        ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * K1 b β‖ ≤
      Real.log (q : ℝ) + (Nat.totient q : ℝ) *
        (C * Real.sqrt ((b : ℝ) + 1) * Real.log (2 * (q : ℝ) * ((b : ℝ) + 2)) ^ 2) *
        (1 + 2 * Real.pi * (b : ℝ) * |β|) := by
  obtain ⟨C, hC, hT⟩ := theta_ap_grh
  refine ⟨C, hC, ?_⟩
  intro b q a β hq ha
  have he : 0 ≤ C * Real.sqrt ((b : ℝ) + 1) * Real.log (2 * (q : ℝ) * ((b : ℝ) + 2)) ^ 2 := by
    positivity
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hap : ∀ m : ℕ, 1 ≤ m → m ≤ b → ∀ r < q, Nat.Coprime r q →
      |thetaAP q r m - (m : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt ((b : ℝ) + 1) * Real.log (2 * (q : ℝ) * ((b : ℝ) + 2)) ^ 2 := by
    intro m hm1 hmb r hr hrq
    refine le_trans (hT q r m hq hr hrq hm1) ?_
    have hm : (m : ℝ) ≤ b := by exact_mod_cast hmb
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hs : Real.sqrt (m : ℝ) ≤ Real.sqrt ((b : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have hl0 : 0 ≤ Real.log (2 * (q : ℝ) * (m : ℝ)) := Real.log_nonneg (by nlinarith)
    have hl : Real.log (2 * (q : ℝ) * (m : ℝ)) ≤ Real.log (2 * (q : ℝ) * ((b : ℝ) + 2)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hl2 := pow_le_pow_left₀ hl0 hl 2
    have hsq0 : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
    calc C * Real.sqrt (m : ℝ) * Real.log (2 * (q : ℝ) * (m : ℝ)) ^ 2
        ≤ C * Real.sqrt ((b : ℝ) + 1) * Real.log (2 * (q : ℝ) * (m : ℝ)) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hs hC.le
      _ ≤ C * Real.sqrt ((b : ℝ) + 1) * Real.log (2 * (q : ℝ) * ((b : ℝ) + 2)) ^ 2 := by
          apply mul_le_mul_of_nonneg_left hl2 (by positivity)
  exact Conjectures.Goldbach.MajorArcAbelApproximation b q a β _ hq ha he hap

theorem lam_minor : ∃ h0 : ℝ, 0 < h0 ∧ ∀ (h : ℝ) (b : ℕ) (α : ℝ), h0 ≤ h → b ≤ Nat.floor h →
    (∀ q ∈ Finset.Icc 1 (Qcut h), ∀ a : ℤ, (Qcut h : ℝ) / h < |α - (a : ℝ) / (q : ℝ)|) →
    ‖Spre b α‖ ≤ h / (8 * Real.log h ^ 2) := by
  obtain ⟨N, hN⟩ := Conjectures.Goldbach.VinogradovPolylogMinorSaving (4 : ℝ) (by norm_num)
  have hc4 : ⌈(4 : ℝ)⌉₊ = 4 := by norm_num
  refine ⟨Real.exp (100000 + 5040 * (N : ℝ)), Real.exp_pos _, ?_⟩
  intro h b α hh hb hfar
  have hpos : 0 < h := lt_of_lt_of_le (Real.exp_pos _) hh
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hL : 100000 + 5040 * (N : ℝ) ≤ Real.log h := by
    rw [← Real.log_exp (100000 + 5040 * (N : ℝ))]
    exact Real.log_le_log (Real.exp_pos _) hh
  set L := Real.log h with hLdef
  have hhL : h = Real.exp L := (Real.exp_log hpos).symm
  have hL1 : 100000 ≤ L := by linarith
  have hLN : (N : ℝ) ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hL2 : (10000000000 : ℝ) ≤ L ^ 2 := by nlinarith
  have hL3 : (1000000000000000 : ℝ) ≤ L ^ 3 := by nlinarith
  have hL4 : (645120 : ℝ) ≤ L ^ 4 := by nlinarith
  -- exp growth: L^3 ≤ exp (L/2)
  have hE : L ^ 3 ≤ Real.exp (L / 2) := by
    have h7 := Real.pow_div_factorial_le_exp (L / 2) (by linarith) 7
    have hf : ((Nat.factorial 7 : ℕ) : ℝ) = 5040 := by norm_num [Nat.factorial]
    rw [hf] at h7
    have e : (L / 2) ^ 7 / 5040 = L ^ 3 * (L ^ 4 / 645120) := by ring
    rw [e] at h7
    have h1 : 1 ≤ L ^ 4 / 645120 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have h30 : 0 ≤ L ^ 3 := by positivity
    nlinarith
  have hhsplit : h = Real.exp (L / 2) * Real.exp (L / 2) := by
    rw [← Real.exp_add, hhL]
    ring_nf
  have hbh : (b : ℝ) ≤ h := le_trans (Nat.cast_le.mpr hb) (Nat.floor_le hpos.le)
  have hL3pos : 0 < L ^ 3 := by positivity
  by_cases hsmall : (b : ℝ) < h / L ^ 3
  · refine le_trans (lambda_Spre_triv b α) ?_
    have hl4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    have hl40 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have s1 : Real.log 4 * (b : ℝ) ≤ 3 * (h / L ^ 3) := by
      have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      nlinarith
    have s2 : 3 * (h / L ^ 3) = (24 / L) * (h / (8 * L ^ 2)) := by
      field_simp
      ring
    have s3 : 24 / L ≤ 1 := by rw [div_le_one hLpos]; linarith
    have s4 : 0 ≤ h / (8 * L ^ 2) := by positivity
    rw [s2] at s1
    nlinarith
  · replace hsmall := not_lt.mp hsmall
    -- b ≥ h / L^3 ≥ exp (L/2) ≥ L^3
    have hbE : Real.exp (L / 2) ≤ (b : ℝ) := by
      refine le_trans ?_ hsmall
      rw [le_div_iff₀ hL3pos, hhsplit]
      have := Real.exp_pos (L / 2)
      nlinarith
    have hbN : N ≤ b := by
      have : (N : ℝ) ≤ b := by nlinarith
      exact_mod_cast this
    have hbpos : (0 : ℝ) < b := lt_of_lt_of_le (Real.exp_pos _) hbE
    have hb1 : 1 ≤ b := by
      have : (1 : ℝ) ≤ b := by nlinarith
      exact_mod_cast this
    have hlogb : L / 2 ≤ Real.log (b : ℝ) := by
      rw [← Real.log_exp (L / 2)]
      exact Real.log_le_log (Real.exp_pos _) hbE
    -- the arcs
    have hP : ((Nat.log 2 (b + 2) : ℕ) : ℝ) ≤ 4 * L := by
      have h1 := lambda_natlog_le (b + 2) (by omega)
      have h2 : Real.log (((b + 2 : ℕ) : ℝ)) ≤ L + Real.log 2 := by
        rw [hLdef, ← Real.log_mul hpos.ne' (by norm_num)]
        apply Real.log_le_log (by positivity)
        push_cast
        have : (2 : ℝ) ≤ h := by nlinarith
        linarith
      have hl2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      linarith
    have hQ : (L ^ 30 - 1 : ℝ) ≤ (Qcut h : ℝ) := by
      have := Nat.lt_floor_add_one (Real.log h ^ (30 : ℕ))
      unfold Qcut
      linarith
    have hPQ : (4 * L) ^ 24 * L ^ 3 ≤ (Qcut h : ℝ) := by
      have e : (4 * L) ^ 24 * L ^ 3 = 4 ^ 24 * L ^ 27 := by ring
      have e2 : L ^ 30 = L ^ 27 * L ^ 3 := by ring
      have h27 : 1 ≤ L ^ 27 := one_le_pow₀ (by linarith)
      have : (4 : ℝ) ^ 24 + 1 ≤ L ^ 3 := by norm_num; linarith
      nlinarith
    have hnot : Int.fract α ∉
        (fun B n => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ (fun B n => Nat.log 2 (n + 2) ^ B) B n ∧
          a ≤ q ∧ a.Coprime q ∧
          |t - (a : ℝ) / (q : ℝ)| ≤ (((fun B n => Nat.log 2 (n + 2) ^ B) B n : ℕ) : ℝ) /
            ((q : ℝ) * (n : ℝ))}) (2 * ⌈(4 : ℝ)⌉₊ + 16) b := by
      intro hmem
      obtain ⟨q, a, hq1, hqP, _ha, _hco, hdist⟩ := hmem
      rw [hc4] at hqP hdist
      norm_num at hqP hdist
      have hPr : ((Nat.log 2 (b + 2) ^ 24 : ℕ) : ℝ) ≤ (4 * L) ^ 24 := by
        push_cast
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hP 24
      have hPQ' : ((Nat.log 2 (b + 2) ^ 24 : ℕ) : ℝ) * L ^ 3 ≤ (Qcut h : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right hPr hL3pos.le) hPQ
      have hqr1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      have hqQ : q ≤ Qcut h := by
        have h1 : (q : ℝ) ≤ ((Nat.log 2 (b + 2) ^ 24 : ℕ) : ℝ) := by exact_mod_cast hqP
        have h2 : ((Nat.log 2 (b + 2) ^ 24 : ℕ) : ℝ) ≤ ((Nat.log 2 (b + 2) ^ 24 : ℕ) : ℝ) * L ^ 3 := by
          have : (1 : ℝ) ≤ L ^ 3 := by linarith
          have h0 : (0 : ℝ) ≤ ((Nat.log 2 (b + 2) ^ 24 : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith
        have : (q : ℝ) ≤ (Qcut h : ℝ) := by linarith
        exact_mod_cast this
      have hfa := hfar q (Finset.mem_Icc.mpr ⟨hq1, hqQ⟩) ((a : ℤ) + (q : ℤ) * ⌊α⌋)
      have hqpos : (0 : ℝ) < q := by linarith
      have e : α - (((a : ℤ) + (q : ℤ) * ⌊α⌋ : ℤ) : ℝ) / (q : ℝ) = Int.fract α - (a : ℝ) / (q : ℝ) := by
        rw [Int.fract]
        push_cast
        field_simp
        ring
      rw [e] at hfa
      -- |...| ≤ P / (q b) ≤ Qcut / h
      have hle : (((Nat.log 2 (b + 2) ^ 24 : ℕ) : ℝ)) / ((q : ℝ) * (b : ℝ)) ≤ (Qcut h : ℝ) / h := by
        rw [div_le_div_iff₀ (by positivity) hpos]
        have hhb : h ≤ L ^ 3 * b := by rwa [div_le_iff₀ hL3pos, mul_comm] at hsmall
        have h0 : (0 : ℝ) ≤ ((Nat.log 2 (b + 2) ^ 24 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hqb : (b : ℝ) ≤ q * b := by nlinarith
        calc ((Nat.log 2 (b + 2) ^ 24 : ℕ) : ℝ) * h
            ≤ ((Nat.log 2 (b + 2) ^ 24 : ℕ) : ℝ) * (L ^ 3 * b) := mul_le_mul_of_nonneg_left hhb h0
          _ = (((Nat.log 2 (b + 2) ^ 24 : ℕ) : ℝ) * L ^ 3) * b := by ring
          _ ≤ (Qcut h : ℝ) * b := mul_le_mul_of_nonneg_right hPQ' hbpos.le
          _ ≤ (Qcut h : ℝ) * (q * b) := mul_le_mul_of_nonneg_left hqb (Nat.cast_nonneg _)
      push_cast at hle
      linarith
    have hV := (hN b hbN (Int.fract α) ⟨Int.fract_nonneg α, (Int.fract_lt_one α).le⟩ hnot).2
    have hS : ‖Spre b α‖ ≤ (b : ℝ) * Real.log (b : ℝ) ^ (-(4 : ℝ)) := by
      rw [lambda_Spre_fract]
      exact hV
    refine le_trans hS ?_
    have hlb0 : 0 < Real.log (b : ℝ) := by linarith
    have hr : Real.log (b : ℝ) ^ (-(4 : ℝ)) = 1 / Real.log (b : ℝ) ^ 4 := by
      rw [Real.rpow_neg hlb0.le, one_div]
      norm_cast
    rw [hr]
    have h4 : (L / 2) ^ 4 ≤ Real.log (b : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) hlogb 4
    have hL24 : 0 < (L / 2) ^ 4 := by positivity
    have s1 : 1 / Real.log (b : ℝ) ^ 4 ≤ 1 / (L / 2) ^ 4 := one_div_le_one_div_of_le hL24 h4
    have s2 : (b : ℝ) * (1 / Real.log (b : ℝ) ^ 4) ≤ h * (1 / (L / 2) ^ 4) := by
      apply mul_le_mul hbh s1 (by positivity) hpos.le
    refine le_trans s2 ?_
    rw [show h * (1 / (L / 2) ^ 4) = (128 / L ^ 2) * (h / (8 * L ^ 2)) by field_simp; ring]
    have s3 : 128 / L ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have s4 : 0 ≤ h / (8 * L ^ 2) := by positivity
    exact le_trans (mul_le_mul_of_nonneg_right s3 s4) (le_of_eq (one_mul _))

-- @@ model

theorem model_eK_add (x y : ℝ) : eK (x + y) = eK x * eK y := by
  unfold eK
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem model_eK_norm (x : ℝ) : ‖eK x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem model_eK_int (x : ℝ) (n : ℤ) : eK (x + n) = eK x := by
  rw [model_eK_add]
  have h1 : eK (n : ℝ) = 1 := by
    unfold eK
    rw [show (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) =
      (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I n
  rw [h1, mul_one]

theorem model_eK_sub_one_le (x : ℝ) : ‖eK x - 1‖ ≤ 2 * Real.pi * |x| := by
  have h := @Real.norm_exp_I_mul_ofReal_sub_one_le (2 * Real.pi * x)
  unfold eK
  rw [mul_comm]
  refine le_trans h (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
  norm_num

theorem model_eK_lip (x y : ℝ) : ‖eK x - eK y‖ ≤ 2 * Real.pi * |x - y| := by
  have e : eK x = eK y * eK (x - y) := by
    rw [← model_eK_add]
    congr 1
    ring
  rw [e, show eK y * eK (x - y) - eK y = eK y * (eK (x - y) - 1) by ring, norm_mul,
    model_eK_norm, one_mul]
  exact model_eK_sub_one_le _

theorem model_eK_sub_one_sq (x : ℝ) : ‖eK x - 1‖ ^ 2 = 4 * Real.sin (Real.pi * x) ^ 2 := by
  have e : eK x - 1 = ((Real.cos (2 * Real.pi * x) - 1 : ℝ) : ℂ) +
      ((Real.sin (2 * Real.pi * x) : ℝ) : ℂ) * Complex.I := by
    unfold eK
    rw [Complex.exp_mul_I]
    push_cast
    ring
  rw [e, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * x)
  have h2 : Real.cos (2 * Real.pi * x) = 2 * Real.cos (Real.pi * x) ^ 2 - 1 := by
    rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul]
  have h3 := Real.sin_sq_add_cos_sq (Real.pi * x)
  linear_combination h1 - 2 * h2 - 4 * h3

theorem model_eK_sub_one_ge (x δ : ℝ) (hδ : 0 < δ) (hx : ∀ k : ℤ, δ ≤ |x - (k : ℝ)|) :
    2 * δ ≤ ‖eK x - 1‖ := by
  set y := x - (round x : ℝ) with hy
  have hy1 : |y| ≤ 1 / 2 := abs_sub_round x
  have hy2 : δ ≤ |y| := hx (round x)
  have hsin : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * y)| := by
    have : Real.pi * x = Real.pi * y + ((round x : ℤ) : ℝ) * Real.pi := by
      rw [hy]; ring
    rw [this, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hlow : 2 * |y| ≤ |Real.sin (Real.pi * y)| := by
    rcases le_or_gt 0 y with h | h
    · have h0 : 0 ≤ Real.pi * y := mul_nonneg Real.pi_pos.le h
      have h1 : Real.pi * y ≤ Real.pi / 2 := by
        rw [abs_of_nonneg h] at hy1
        nlinarith [Real.pi_pos]
      have := Real.mul_le_sin h0 h1
      rw [abs_of_nonneg h]
      have e : 2 / Real.pi * (Real.pi * y) = 2 * y := by field_simp
      rw [e] at this
      exact le_trans this (le_abs_self _)
    · have h0 : 0 ≤ Real.pi * (-y) := mul_nonneg Real.pi_pos.le (by linarith)
      have h1 : Real.pi * (-y) ≤ Real.pi / 2 := by
        rw [abs_of_neg h] at hy1
        nlinarith [Real.pi_pos]
      have := Real.mul_le_sin h0 h1
      rw [abs_of_neg h]
      have e : 2 / Real.pi * (Real.pi * (-y)) = 2 * (-y) := by field_simp
      rw [e, show Real.pi * (-y) = -(Real.pi * y) by ring, Real.sin_neg] at this
      exact le_trans this (neg_le_abs _)
  have hsq := model_eK_sub_one_sq x
  have hs : 2 * δ ≤ |Real.sin (Real.pi * x)| := by rw [hsin]; linarith
  have hs2 : (2 * δ) ^ 2 ≤ Real.sin (Real.pi * x) ^ 2 := by
    rw [← sq_abs (Real.sin _)]
    exact pow_le_pow_left₀ (by linarith) hs 2
  have hn := norm_nonneg (eK x - 1)
  nlinarith

theorem model_norm_sum_le (s : Finset ℕ) (f : ℕ → ℝ) :
    ‖∑ t ∈ s, eK (f t)‖ ≤ (s.card : ℝ) := by
  refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
  simp [model_eK_norm]

theorem model_Vpos (z : ℝ) : 0 < Vz z := by
  unfold Vz
  apply Finset.prod_pos
  intro p hp
  exact (Finset.mem_filter.mp hp).2.pos

theorem model_abel (g f : ℕ → ℂ) (n : ℕ) (B D : ℝ)
    (hB : ∀ m, m ≤ n → ‖∑ i ∈ Finset.range (m + 1), g i‖ ≤ B)
    (hf : ∀ i, ‖f i‖ ≤ 1) (hD : ∀ i, ‖f (i + 1) - f i‖ ≤ D) :
    ‖∑ i ∈ Finset.range (n + 1), g i * f i‖ ≤ B + (n : ℝ) * B * D := by
  set G : ℕ → ℂ := fun k => ∑ i ∈ Finset.range (k + 1), g i with hG
  have hid : ∀ k, ∑ i ∈ Finset.range (k + 1), g i * f i =
      G k * f k - ∑ i ∈ Finset.range k, G i * (f (i + 1) - f i) := by
    intro k
    induction k with
    | zero => simp [hG]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun i => G i * (f (i + 1) - f i))]
      have : G (k + 1) = G k + g (k + 1) := by
        simp only [hG]
        rw [Finset.sum_range_succ]
      rw [this]
      ring
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 (Nat.zero_le _))
  rw [hid]
  refine le_trans (norm_sub_le _ _) ?_
  have t1 : ‖G n * f n‖ ≤ B := by
    rw [norm_mul]
    have := hB n le_rfl
    have := hf n
    calc ‖G n‖ * ‖f n‖ ≤ B * 1 := mul_le_mul (hB n le_rfl) (hf n) (norm_nonneg _) hB0
      _ = B := mul_one B
  have t2 : ‖∑ i ∈ Finset.range n, G i * (f (i + 1) - f i)‖ ≤ (n : ℝ) * B * D := by
    refine le_trans (norm_sum_le _ _) ?_
    have : ∀ i ∈ Finset.range n, ‖G i * (f (i + 1) - f i)‖ ≤ B * D := by
      intro i hi
      rw [norm_mul]
      exact mul_le_mul (hB i (Finset.mem_range.mp hi).le) (hD i) (norm_nonneg _) hB0
    refine le_trans (Finset.sum_le_sum this) (le_of_eq ?_)
    simp
    ring
  linarith

/-- class-count discrepancy on an initial segment -/
noncomputable def model_u (V r t : ℕ) : ℝ := (if (Nat.mod t V) = r then 1 else 0) - 1 / (V : ℝ)

theorem model_u_sum (V r y : ℕ) (hV : 0 < V) (hr : r < V) :
    ∑ t ∈ Finset.range y, model_u V r t =
      (if r < (Nat.mod y V) then 1 else 0) - (((Nat.mod y V) : ℕ) : ℝ) / (V : ℝ) := by
  have hper : ∀ k s, ∑ t ∈ Finset.range (V * k + s), model_u V r t =
      ∑ t ∈ Finset.range s, model_u V r t := by
    intro k
    induction k with
    | zero => intro s; simp
    | succ k ih =>
      intro s
      rw [show V * (k + 1) + s = V * k + (s + V) by ring, ih, Finset.sum_range_add]
      have h0 : ∑ x ∈ Finset.range V, model_u V r (s + x) = 0 := by
        unfold model_u
        rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hc : ∑ x ∈ Finset.range V, (if (Nat.mod (s + x) V) = r then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_one]
          have : (Finset.range V).filter (fun x => (Nat.mod (s + x) V) = r) =
              {(Nat.mod (r + V - (Nat.mod s V)) V)} := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
            constructor
            · rintro ⟨hx, hxr⟩
              have h1 : (Nat.mod (s + x) V) = (Nat.mod ((Nat.mod s V) + x) V) := by
                exact (Nat.mod_add_mod s V x).symm
              rw [h1] at hxr
              have hsv : Nat.mod s V < V := Nat.mod_lt s hV
              rcases Nat.lt_or_ge ((Nat.mod s V) + x) V with hh | hh
              · rw [natmod_eq_of_lt hh] at hxr
                rw [show r + V - (Nat.mod s V) = x + V by omega, natmod_add_right, natmod_eq_of_lt hx]
              · have e2 : (Nat.mod ((Nat.mod s V) + x) V) = (Nat.mod s V) + x - V := by
                  rw [natmod_eq_sub_mod hh, natmod_eq_of_lt (by omega)]
                rw [e2] at hxr
                rw [show r + V - (Nat.mod s V) = x by omega, natmod_eq_of_lt hx]
            · intro hx
              have hlt : x < V := by rw [hx]; exact Nat.mod_lt _ hV
              refine ⟨hlt, ?_⟩
              have hsv : Nat.mod s V < V := Nat.mod_lt s hV
              have h1 : (Nat.mod (s + x) V) = (Nat.mod ((Nat.mod s V) + x) V) := by
                exact (Nat.mod_add_mod s V x).symm
              rw [h1, hx]
              rcases Nat.lt_or_ge (r + V - (Nat.mod s V)) V with hh | hh
              · rw [natmod_eq_of_lt hh, show (Nat.mod s V) + (r + V - (Nat.mod s V)) = r + V by omega,
                  natmod_add_right, natmod_eq_of_lt hr]
              · have e2 : (Nat.mod (r + V - (Nat.mod s V)) V) = r - (Nat.mod s V) := by
                  rw [natmod_eq_sub_mod hh, natmod_eq_of_lt (by omega)]
                  omega
                rw [e2, show (Nat.mod s V) + (r - (Nat.mod s V)) = r by omega, natmod_eq_of_lt hr]
          rw [this, Finset.card_singleton, Nat.cast_one]
        rw [hc]
        field_simp
        ring
      rw [h0, add_zero]
  have hs : ∀ s, s ≤ V → ∑ t ∈ Finset.range s, model_u V r t =
      (if r < s then 1 else 0) - (s : ℝ) / (V : ℝ) := by
    intro s hs
    unfold model_u
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : ∑ t ∈ Finset.range s, (if (Nat.mod t V) = r then (1 : ℝ) else 0) =
        ∑ t ∈ Finset.range s, (if r = t then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro t ht
      have : (Nat.mod t V) = t := Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp ht) hs)
      rw [this]
      by_cases h : t = r
      · simp [h]
      · simp [h, Ne.symm h]
    rw [this, Finset.sum_ite_eq]
    simp only [Finset.mem_range]
    ring
  have hy : y = V * (y / V) + (Nat.mod y V) := (Nat.div_add_mod y V).symm
  calc
    (∑ t ∈ Finset.range y, model_u V r t) =
        ∑ t ∈ Finset.range (V * (y / V) + Nat.mod y V), model_u V r t :=
      congrArg (fun s : ℕ => ∑ t ∈ Finset.range s, model_u V r t) hy
    _ = ∑ t ∈ Finset.range (Nat.mod y V), model_u V r t := hper _ _
    _ = _ := hs _ (Nat.mod_lt y hV).le

theorem model_u_bound (V r y1 y2 : ℕ) (hV : 0 < V) (hr : r < V) :
    |(∑ t ∈ Finset.range y1, model_u V r t) - ∑ t ∈ Finset.range y2, model_u V r t| ≤ 1 := by
  rw [model_u_sum V r y1 hV hr, model_u_sum V r y2 hV hr]
  have hVr : (0 : ℝ) < V := by exact_mod_cast hV
  have key : ∀ y : ℕ, -((r : ℝ) / V) ≤ (if r < (Nat.mod y V) then (1 : ℝ) else 0) - (((Nat.mod y V) : ℕ) : ℝ) / V ∧
      (if r < (Nat.mod y V) then (1 : ℝ) else 0) - (((Nat.mod y V) : ℕ) : ℝ) / V ≤ 1 - ((r : ℝ) + 1) / V := by
    intro y
    have hl := Nat.mod_lt y hV
    by_cases h : r < (Nat.mod y V)
    · simp only [h, ite_true]
      have a1 : (((Nat.mod y V) : ℕ) : ℝ) + 1 ≤ V := by exact_mod_cast hl
      have a2 : (r : ℝ) + 1 ≤ (((Nat.mod y V) : ℕ) : ℝ) := by exact_mod_cast h
      have d1 : (((Nat.mod y V) : ℕ) : ℝ) / V ≤ 1 := by rw [div_le_one hVr]; linarith
      have d2 : (0 : ℝ) ≤ (r : ℝ) / V := by positivity
      constructor
      · linarith
      · rw [sub_le_sub_iff_left]
        exact div_le_div_of_nonneg_right a2 hVr.le
    · simp only [h, ite_false]
      have a2 : (((Nat.mod y V) : ℕ) : ℝ) ≤ r := by exact_mod_cast (not_lt.mp h)
      have a3 : (r : ℝ) + 1 ≤ V := by exact_mod_cast hr
      constructor
      · rw [zero_sub, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right a2 hVr.le
      · have : 0 ≤ (((Nat.mod y V) : ℕ) : ℝ) / V := by positivity
        have : ((r : ℝ) + 1) / V ≤ 1 := by rw [div_le_one hVr]; exact a3
        linarith
  obtain ⟨k1, k2⟩ := key y1
  obtain ⟨k3, k4⟩ := key y2
  have : (0 : ℝ) ≤ 1 / V := by positivity
  rw [abs_le]
  constructor
  · have e : -(1 : ℝ) ≤ -((r : ℝ) / V) - (1 - ((r : ℝ) + 1) / V) := by
      rw [show -((r : ℝ) / V) - (1 - ((r : ℝ) + 1) / V) = -1 + 1 / V by field_simp; ring]
      linarith
    linarith
  · have e : (1 - ((r : ℝ) + 1) / V) - (-((r : ℝ) / V)) ≤ 1 := by
      rw [show (1 - ((r : ℝ) + 1) / V) - (-((r : ℝ) / V)) = 1 - 1 / V by field_simp; ring]
      linarith
    linarith

theorem model_units_sum (n : ℕ) [NeZero n] (f : ℕ → ℂ) :
    ∑ r ∈ (Finset.range n).filter (fun r => Nat.Coprime r n), f r =
      ∑ u : (ZMod n)ˣ, f ((u : ZMod n).val) := by
  symm
  apply Finset.sum_bij (fun (u : (ZMod n)ˣ) _ => ZMod.val (u : ZMod n))
  · intro u _
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩
  · intro u1 _ u2 _ h
    exact Units.ext (ZMod.val_injective n h)
  · intro r hr
    obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp hr
    refine ⟨ZMod.unitOfCoprime r hr2, Finset.mem_univ _, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hr1)]
  · intro u _
    rfl

theorem model_K_per (q n k : ℕ) (hq : 0 < q) :
    eK (((n + q * k : ℕ) : ℝ) / (q : ℝ)) = eK ((n : ℝ) / (q : ℝ)) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have : ((n + q * k : ℕ) : ℝ) / (q : ℝ) = (n : ℝ) / (q : ℝ) + ((k : ℤ) : ℝ) := by
    push_cast
    field_simp
  rw [this, model_eK_int]

theorem model_K_mod (q n : ℕ) (hq : 0 < q) :
    eK ((n : ℝ) / (q : ℝ)) = eK ((((Nat.mod n q) : ℕ) : ℝ) / (q : ℝ)) := by
  conv_lhs => rw [← Nat.mod_add_div n q]
  exact model_K_per q _ _ hq

theorem model_ram (V q a : ℕ) (hV : 0 < V) (hq : 1 ≤ q) (hqV : q ∣ V) (ha : Nat.Coprime a q) :
    (Nat.totient q : ℂ) * ∑ r ∈ (Finset.range V).filter (fun r => Nat.Coprime r V),
      eK ((r : ℝ) * ((a : ℝ) / (q : ℝ))) =
      (ArithmeticFunction.moebius q : ℂ) * (Nat.totient V : ℂ) := by
  classical
  have : NeZero V := ⟨hV.ne'⟩
  have : NeZero q := ⟨by omega⟩
  have hq0 : 0 < q := hq
  set K : ℕ → ℂ := fun n => eK ((n : ℝ) / (q : ℝ)) with hK
  have hKmod : ∀ n, K n = K ((Nat.mod n q)) := fun n => model_K_mod q n hq0
  set ψ := ZMod.unitsMap hqV with hψ
  have hψval : ∀ (u : (ZMod V)ˣ) (x : ℕ),
      K ((u : ZMod V).val * x) = K ((((ψ u : (ZMod q)ˣ) : ZMod q) * (x : ZMod q)).val) := by
    intro u x
    rw [ZMod.val_mul, hψ, ZMod.unitsMap_val, ZMod.cast_eq_val, ZMod.val_natCast, ZMod.val_natCast,
      ← Nat.mul_mod]
    exact hKmod _
  set W : ZMod q → ℂ := fun x => ∑ u : (ZMod V)ˣ, K ((((ψ u : (ZMod q)ˣ) : ZMod q) * x).val)
    with hW
  have hWinv : ∀ v : (ZMod q)ˣ, W (v : ZMod q) = W 1 := by
    intro v
    obtain ⟨w, hw⟩ := ZMod.unitsMap_surjective hqV v
    simp only [hW, mul_one]
    apply Fintype.sum_equiv (Equiv.mulRight w)
    intro u
    simp only [Equiv.coe_mulRight]
    rw [← hw, ← hψ, map_mul, Units.val_mul]
  have hT : ∑ r ∈ (Finset.range V).filter (fun r => Nat.Coprime r V),
      eK ((r : ℝ) * ((a : ℝ) / (q : ℝ))) = W 1 := by
    rw [model_units_sum V (fun r => eK ((r : ℝ) * ((a : ℝ) / (q : ℝ))))]
    rw [← hWinv (ZMod.unitOfCoprime a ha), ZMod.coe_unitOfCoprime]
    simp only [hW]
    apply Finset.sum_congr rfl
    intro u _
    rw [← hψval]
    simp only [hK]
    congr 1
    push_cast
    ring
  have hram := Conjectures.Goldbach.RamanujanCoprimeMoebius
  simp only at hram
  have hsum : ∑ v : (ZMod q)ˣ, W (v : ZMod q) = (ArithmeticFunction.moebius q : ℂ) * (Nat.totient V : ℂ) := by
    simp only [hW]
    rw [Finset.sum_comm]
    have : ∀ u : (ZMod V)ˣ, ∑ v : (ZMod q)ˣ, K ((((ψ u : (ZMod q)ˣ) : ZMod q) * (v : ZMod q)).val) =
        (ArithmeticFunction.moebius q : ℂ) := by
      intro u
      have hc : Nat.Coprime (u : ZMod V).val q :=
        Nat.Coprime.coprime_dvd_right hqV (ZMod.val_coe_unit_coprime u)
      rw [← hram q (u : ZMod V).val hq hc, model_units_sum q]
      apply Finset.sum_congr rfl
      intro v _
      have hv := hψval u ((v : ZMod q).val)
      rw [ZMod.natCast_zmod_val] at hv
      rw [← hv]
      simp only [hK]
      unfold eK
      congr 3
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun u _ => this u), Finset.sum_const, Finset.card_univ,
      ZMod.card_units_eq_totient, nsmul_eq_mul, mul_comm]
  rw [hT]
  have : ∑ v : (ZMod q)ˣ, W (v : ZMod q) = (Nat.totient q : ℂ) * W 1 := by
    rw [Finset.sum_congr rfl (fun v _ => hWinv v), Finset.sum_const, Finset.card_univ,
      ZMod.card_units_eq_totient, nsmul_eq_mul]
  rw [← this, hsum]

theorem model_div : ∀ (z : ℝ) (q a a0 b0 : ℕ) (β : ℝ), 2 ≤ z → 1 ≤ q → q ∣ Vz z →
    Nat.Coprime a q →
    ‖(kap z : ℂ) * model (Vz z) a0 b0 ((a : ℝ) / (q : ℝ) + β) -
        ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * Kexp a0 b0 β‖ ≤
      (Vz z : ℝ) * (2 + 2 * Real.pi * (b0 : ℝ) * |β|) := by
  intro z q a a0 b0 β _hz hq hqV ha
  classical
  have hV := model_Vpos z
  have hφ : 0 < Nat.totient (Vz z) := Nat.totient_pos.mpr hV
  have hq0 : 0 < q := hq
  have hφq : (Nat.totient q : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq0).ne'
  have hφV : (Nat.totient (Vz z) : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
  have hVc : (Vz z : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
  have hVr : (0 : ℝ) < Vz z := by exact_mod_cast hV
  have hφr : (0 : ℝ) < Nat.totient (Vz z) := by exact_mod_cast hφ
  set V := Vz z with hVdef
  set R := (Finset.range V).filter (fun r => Nat.Coprime r V) with hR
  set c : ℕ → ℂ := fun r => eK ((r : ℝ) * ((a : ℝ) / (q : ℝ))) with hc
  have hram := model_ram V q a hV hq hqV ha
  have hsumc : ∑ r ∈ R, c r =
      (ArithmeticFunction.moebius q : ℂ) * (Nat.totient V : ℂ) / (Nat.totient q : ℂ) := by
    rw [eq_div_iff hφq, mul_comm, ← hram]
  set mu : ℂ := (ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ) with hmu
  have hkap : ((kap z : ℝ) : ℂ) = (V : ℂ) / (Nat.totient V : ℂ) := by
    unfold kap
    push_cast
    rfl
  have hcper : ∀ t, c t = c ((Nat.mod t V)) := by
    intro t
    obtain ⟨m, hm⟩ := hqV
    have e : (t : ℝ) * ((a : ℝ) / (q : ℝ)) =
        (((Nat.mod t V) : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)) + (((m * (t / V) * a : ℕ) : ℤ) : ℝ) := by
      have ht : (t : ℝ) = (((Nat.mod t V) : ℕ) : ℝ) + (V : ℝ) * ((t / V : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mod_add_div t V).symm
      have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
      rw [ht]
      have hVm : (V : ℝ) = (q : ℝ) * (m : ℝ) := by exact_mod_cast hm
      rw [hVm, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul]
      field_simp
    simp only [hc]
    rw [e, model_eK_int]
  have hmem : ∀ t, (Nat.mod t V) ∈ R ↔ Nat.Coprime t V := by
    intro t
    rw [hR, Finset.mem_filter, Finset.mem_range]
    have hg : Nat.gcd ((Nat.mod t V)) V = Nat.gcd t V := by
      calc
        Nat.gcd (Nat.mod t V) V = Nat.gcd V t := (Nat.gcd_rec V t).symm
        _ = Nat.gcd t V := Nat.gcd_comm V t
    constructor
    · rintro ⟨_, h2⟩
      unfold Nat.Coprime at h2 ⊢
      rw [← hg]; exact h2
    · intro h
      refine ⟨Nat.mod_lt t hV, ?_⟩
      unfold Nat.Coprime at h ⊢
      rw [hg]; exact h
  set g : ℕ → ℂ := fun t => ((kap z : ℝ) : ℂ) * (if Nat.Coprime t V then c t else 0) - mu with hgdef
  have hg : ∀ t, g t = ∑ r ∈ R, (((kap z : ℝ) : ℂ) * c r) * ((model_u V r t : ℝ) : ℂ) := by
    intro t
    have e1 : ∀ r ∈ R, (((kap z : ℝ) : ℂ) * c r) * ((model_u V r t : ℝ) : ℂ) =
        (if (Nat.mod t V) = r then ((kap z : ℝ) : ℂ) * c r else 0) - ((kap z : ℝ) : ℂ) * c r / (V : ℂ) := by
      intro r _
      unfold model_u
      split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib, Finset.sum_ite_eq, ← Finset.sum_div,
      ← Finset.mul_sum, hsumc, hgdef]
    simp only
    by_cases hcop : Nat.Coprime t V
    · rw [if_pos ((hmem t).mpr hcop), if_pos hcop, ← hcper, hkap, hmu]
      field_simp
    · rw [if_neg (fun h => hcop ((hmem t).mp h)), if_neg hcop, hkap, hmu]
      field_simp
      ring
  have hLHS : ((kap z : ℝ) : ℂ) * model V a0 b0 ((a : ℝ) / (q : ℝ) + β) - mu * Kexp a0 b0 β =
      ∑ t ∈ Finset.Icc a0 b0, g t * eK ((t : ℝ) * β) := by
    unfold model Kexp
    rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    simp only [hgdef]
    split_ifs
    · rw [mul_add, model_eK_add]
      ring
    · ring
  rw [hLHS]
  rcases lt_or_ge b0 a0 with hb | hb
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    have : 0 ≤ 2 * Real.pi * (b0 : ℝ) * |β| := by positivity
    positivity
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show b0 + 1 - a0 = (b0 - a0) + 1 by omega]
  have hB : ∀ m, m ≤ b0 - a0 → ‖∑ i ∈ Finset.range (m + 1), g (a0 + i)‖ ≤ (V : ℝ) := by
    intro m _
    have e : ∑ i ∈ Finset.range (m + 1), g (a0 + i) =
        ∑ r ∈ R, (((kap z : ℝ) : ℂ) * c r) *
          (((∑ t ∈ Finset.range (a0 + (m + 1)), model_u V r t) -
            ∑ t ∈ Finset.range a0, model_u V r t : ℝ) : ℂ) := by
      simp only [hg]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [← Finset.mul_sum]
      have hsa := Finset.sum_range_add (fun t => model_u V r t) a0 (m + 1)
      rw [hsa]
      push_cast
      ring
    rw [e]
    refine le_trans (norm_sum_le _ _) ?_
    have hk : ∀ r ∈ R, ‖(((kap z : ℝ) : ℂ) * c r) *
          (((∑ t ∈ Finset.range (a0 + (m + 1)), model_u V r t) -
            ∑ t ∈ Finset.range a0, model_u V r t : ℝ) : ℂ)‖ ≤ kap z := by
      intro r hr
      have hrV : r < V := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hkap0 : 0 ≤ kap z := by
        rw [show kap z = (V : ℝ) / (Nat.totient V : ℝ) from rfl]; positivity
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hkap0]
      simp only [hc]
      rw [model_eK_norm, mul_one]
      have := model_u_bound V r (a0 + (m + 1)) a0 hV hrV
      calc kap z * |(∑ t ∈ Finset.range (a0 + (m + 1)), model_u V r t) -
            ∑ t ∈ Finset.range a0, model_u V r t| ≤ kap z * 1 :=
            mul_le_mul_of_nonneg_left this hkap0
        _ = kap z := mul_one _
    refine le_trans (Finset.sum_le_sum hk) (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : R.card = Nat.totient V := by
      rw [Nat.totient_eq_card_coprime, hR]
      congr 1
      apply Finset.filter_congr
      intro x _
      exact Nat.coprime_comm
    rw [hcard, show kap z = (V : ℝ) / (Nat.totient V : ℝ) from rfl]
    field_simp
  have hf : ∀ i, ‖eK (((a0 + i : ℕ) : ℝ) * β)‖ ≤ 1 := fun i => le_of_eq (model_eK_norm _)
  have hD : ∀ i, ‖eK (((a0 + (i + 1) : ℕ) : ℝ) * β) - eK (((a0 + i : ℕ) : ℝ) * β)‖ ≤
      2 * Real.pi * |β| := by
    intro i
    refine le_trans (model_eK_lip _ _) (le_of_eq ?_)
    congr 2
    push_cast
    ring
  have hab := model_abel (fun i => g (a0 + i)) (fun i => eK (((a0 + i : ℕ) : ℝ) * β)) (b0 - a0)
    (V : ℝ) (2 * Real.pi * |β|) hB hf hD
  refine le_trans hab ?_
  have hba : ((b0 - a0 : ℕ) : ℝ) ≤ (b0 : ℝ) := by exact_mod_cast Nat.sub_le b0 a0
  have hp : 0 ≤ (V : ℝ) * (2 * Real.pi * |β|) := by positivity
  have := mul_le_mul_of_nonneg_right hba hp
  nlinarith

theorem model_far : ∀ (z : ℝ) (a0 b0 : ℕ) (α δ : ℝ), 2 ≤ z → 0 < δ →
    (∀ k : ℤ, δ ≤ |(Vz z : ℝ) * α - (k : ℝ)|) →
    ‖(kap z : ℂ) * model (Vz z) a0 b0 α‖ ≤ (Vz z : ℝ) / δ := by
  intro z a0 b0 α δ _hz hδ hfar
  classical
  have hV := model_Vpos z
  have hφ : 0 < Nat.totient (Vz z) := Nat.totient_pos.mpr hV
  have hφr : (0 : ℝ) < Nat.totient (Vz z) := by exact_mod_cast hφ
  set V := Vz z with hVdef
  set S := (Finset.Icc a0 b0).filter (fun t => Nat.Coprime t V) with hS
  set S' := (Finset.Icc (a0 + V) (b0 + V)).filter (fun t => Nat.Coprime t V) with hS'
  have hm : model V a0 b0 α = ∑ t ∈ S, eK ((t : ℝ) * α) := rfl
  have hshift : eK ((V : ℝ) * α) * model V a0 b0 α = ∑ t ∈ S', eK ((t : ℝ) * α) := by
    rw [hm, Finset.mul_sum]
    apply Finset.sum_nbij' (fun t => t + V) (fun t => t - V)
    · intro t ht
      simp only [hS, hS', Finset.coe_filter, Finset.mem_filter, Finset.mem_Icc,
        Set.mem_ofPred_eq] at ht ⊢
      exact ⟨⟨by omega, by omega⟩, Nat.coprime_add_self_left.mpr ht.2⟩
    · intro t ht
      simp only [hS, hS', Finset.coe_filter, Finset.mem_filter, Finset.mem_Icc,
        Set.mem_ofPred_eq] at ht ⊢
      have e : t - V + V = t := by omega
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have h2 := ht.2
      rw [← e] at h2
      exact Nat.coprime_add_self_left.mp h2
    · intro t _
      show t + V - V = t
      omega
    · intro t ht
      simp only [hS, hS', Finset.coe_filter, Finset.mem_filter, Finset.mem_Icc,
        Set.mem_ofPred_eq] at ht
      omega
    · intro t _
      rw [← model_eK_add]
      congr 1
      push_cast
      ring
  have hdiff : (eK ((V : ℝ) * α) - 1) * model V a0 b0 α =
      ∑ t ∈ S' \ S, eK ((t : ℝ) * α) - ∑ t ∈ S \ S', eK ((t : ℝ) * α) := by
    rw [sub_mul, one_mul, hshift, hm, Finset.sum_sdiff_sub_sum_sdiff]
  have c1 : (S' \ S).card ≤ Nat.totient V := by
    rw [← Nat.filter_coprime_Ico_eq_totient V (b0 + 1)]
    apply Finset.card_le_card
    intro t ht
    simp only [hS, hS', Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at ht ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ht
    have : ¬ (t ≤ b0) := fun h => h4 ⟨⟨by omega, h⟩, h3⟩
    exact ⟨⟨by omega, by omega⟩, Nat.Coprime.symm h3⟩
  have c2 : (S \ S').card ≤ Nat.totient V := by
    rw [← Nat.filter_coprime_Ico_eq_totient V a0]
    apply Finset.card_le_card
    intro t ht
    simp only [hS, hS', Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at ht ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ht
    have : ¬ (a0 + V ≤ t) := fun h => h4 ⟨⟨h, by omega⟩, h3⟩
    exact ⟨⟨by omega, by omega⟩, Nat.Coprime.symm h3⟩
  have hn : ‖(eK ((V : ℝ) * α) - 1) * model V a0 b0 α‖ ≤ 2 * (Nat.totient V : ℝ) := by
    rw [hdiff]
    refine le_trans (norm_sub_le _ _) ?_
    have d1 := model_norm_sum_le (S' \ S) (fun t => (t : ℝ) * α)
    have d2 := model_norm_sum_le (S \ S') (fun t => (t : ℝ) * α)
    have e1 : ((S' \ S).card : ℝ) ≤ Nat.totient V := by exact_mod_cast c1
    have e2 : ((S \ S').card : ℝ) ≤ Nat.totient V := by exact_mod_cast c2
    linarith
  have hlow := model_eK_sub_one_ge ((V : ℝ) * α) δ hδ hfar
  rw [norm_mul] at hn
  have hM : ‖model V a0 b0 α‖ ≤ (Nat.totient V : ℝ) / δ := by
    rw [le_div_iff₀ hδ]
    have := mul_le_mul_of_nonneg_right hlow (norm_nonneg (model V a0 b0 α))
    nlinarith
  have hkap0 : 0 ≤ kap z := by
    rw [show kap z = (V : ℝ) / (Nat.totient V : ℝ) from rfl]; positivity
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hkap0]
  calc kap z * ‖model V a0 b0 α‖ ≤ kap z * ((Nat.totient V : ℝ) / δ) :=
        mul_le_mul_of_nonneg_left hM hkap0
    _ = (V : ℝ) / δ := by
        rw [show kap z = (V : ℝ) / (Nat.totient V : ℝ) from rfl]
        field_simp

end KcNearPointOrdinary
