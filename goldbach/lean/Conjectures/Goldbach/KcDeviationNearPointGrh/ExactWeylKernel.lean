import Conjectures.Goldbach.KcDeviationNearPointGrh.WeightedPowerMoment
import Conjectures.Goldbach.KcDeviationNearPointGrh.WeylDecay
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
open ZMod Finset MeasureTheory
namespace KcNearCompleteGcd
theorem zmod_sum_range {A : Type*} [AddCommMonoid A] (q : ℕ) [NeZero q] (F : ZMod q → A) :
    (∑ x : ZMod q, F x) = ∑ x ∈ Finset.range q, F (x : ZMod q) := by
  classical
  apply Finset.sum_bij (fun x _ => x.val)
  · exact fun x _ => Finset.mem_range.mpr x.val_lt
  · exact fun _ _ _ _ hh => ZMod.val_injective q hh
  · exact fun r hr => ⟨(r : ZMod q),Finset.mem_univ _,ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)⟩
  · exact fun x _ => congrArg F (ZMod.natCast_zmod_val x).symm

theorem sum_full_periods {A : Type*} [AddCommMonoid A] (q t : ℕ) (F : ℕ → A)
    (hF : ∀ n, F (n+q) = F n) :
    (∑ n ∈ Finset.range (t*q), F n) = t • (∑ n ∈ Finset.range q, F n) := by
  have rep (u r : ℕ) : F (u*q+r) = F r := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Nat.succ_mul]
      calc
        _ = F ((u*q+r)+q) := congrArg F (by omega)
        _ = _ := (hF _).trans ih
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,succ_nsmul]
    congr 1
    exact Finset.sum_congr rfl fun r _ => rep t r


theorem character_scaled (q q' g : ℕ) [NeZero q] [NeZero q'] (hg : 0 < g)
    (hq : q = g*q') (j j' : ℤ) (hj : j = (g : ℤ)*j') :
    ZMod.stdAddChar (j : ZMod q) = ZMod.stdAddChar (j' : ZMod q') := by
  rw [ZMod.stdAddChar_coe,ZMod.stdAddChar_coe,hj,hq]
  push_cast
  congr 1
  have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hqc : (q' : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q'
  field_simp [hgc,hqc] <;> ring

theorem complete_modulus_reduction (q q' g b d : ℕ) [NeZero q] [NeZero q']
    (hg : 0 < g) (hq : q = g*q') (a a' : ℤ) (ha : a * (b : ℤ)^d = (g : ℤ) * a') :
    (∑ x : ZMod q, ZMod.stdAddChar ((a : ZMod q)*(((b : ZMod q)*x)^d))) =
    g • ∑ x : ZMod q', ZMod.stdAddChar ((a' : ZMod q')*x^d) := by
  rw [zmod_sum_range q,zmod_sum_range q']
  let W : ℕ → ℂ := fun n => ZMod.stdAddChar ((a' : ZMod q') * (n : ZMod q')^d)
  calc
    _ = ∑ n ∈ Finset.range q, W n := by
      apply Finset.sum_congr rfl
      intro n _
      have e : a * ((b : ℤ)*(n : ℤ))^d = (g : ℤ)*(a'*(n : ℤ)^d) := by
        rw [mul_pow,← mul_assoc,ha,mul_assoc]
      simpa only [W,Int.cast_mul,Int.cast_pow,Int.cast_natCast] using
        character_scaled q q' g hg hq _ _ e
    _ = _ := by
      change (∑ n ∈ Finset.range q, W n) = g • ∑ n ∈ Finset.range q', W n
      rw [hq]
      exact sum_full_periods q' g W (fun n => by simp [W])


theorem reduced_parameters (q b d : ℕ) (hq : 0 < q) (hb : 0 < b)
    (a : ℤ) (ha : Int.gcd a q = 1) :
    ∃ (g q' : ℕ) (a' : ℤ), 0 < g ∧ g ≤ b^d ∧ 0 < q' ∧ q = g*q' ∧
      a*(b : ℤ)^d = (g : ℤ)*a' ∧ Int.gcd a' q' = 1 := by
  let g := q.gcd (b^d)
  let v := b^d / g
  let q' := q / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left (b^d) hq
  have hqeq : q = g*q' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q (b^d))).symm
  have hveq : b^d = g*v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q (b^d))).symm
  have hqp : 0 < q' := by
    apply Nat.pos_of_ne_zero
    intro hh
    rw [hh,mul_zero] at hqeq
    exact hq.ne' hqeq
  have hqv : q'.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  have hcop : a.natAbs.Coprime q := by simpa [Nat.Coprime,Int.gcd] using ha
  have hq'd : q' ∣ q := ⟨g,hqeq.trans (Nat.mul_comm g q')⟩
  have hac : a.natAbs.Coprime q' := hcop.coprime_dvd_right hq'd
  refine ⟨g,q',a*(v : ℤ),hg,Nat.le_of_dvd (pow_pos hb _) (Nat.gcd_dvd_right q (b^d)),hqp,hqeq,?_,?_⟩
  · have he : (b : ℤ)^d = (g : ℤ)*(v : ℤ) := by exact_mod_cast hveq
    rw [he]; ring
  · simpa [Int.gcd,Nat.Coprime,Int.natAbs_mul] using hac.mul_left hqv.symm


theorem sum_Icc_zmod {A : Type*} [AddCancelCommMonoid A] (q : ℕ) [NeZero q]
    (F : ZMod q → A) :
    (∑ n ∈ Finset.Icc 1 q, F (n : ZMod q)) = ∑ x : ZMod q, F x := by
  have he : Finset.Icc 1 q = Finset.Ico 1 (q+1) := by
    ext n
    simp only [Finset.mem_Icc,Finset.mem_Ico]
    omega
  rw [he,Finset.sum_Ico_eq_sum_range,zmod_sum_range]
  have hd : q+1-1 = q := by omega
  rw [hd]
  let G := fun n : ℕ => F (n : ZMod q)
  have e := (Finset.sum_range_succ' G q).symm.trans (Finset.sum_range_succ G q)
  have hz : G q = G 0 := by simp [G]
  rw [hz] at e
  simpa only [G,Nat.add_comm 1] using add_right_cancel e


theorem complete_exp_eq (q d : ℕ) [NeZero q] (a : ℤ) :
    (∑ x : ZMod q, ZMod.stdAddChar ((a : ZMod q)*x^d)) =
    ∑ n ∈ Finset.Icc 1 q,
      Complex.exp (((2*Real.pi*((n : ℝ)^d*((a : ℝ)/(q : ℝ))) : ℝ) : ℂ) * Complex.I) := by
  rw [← sum_Icc_zmod q]
  apply Finset.sum_congr rfl
  intro n _
  have he := ZMod.stdAddChar_coe (N := q) (a * (n : ℤ)^d)
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast] at he
  rw [he]
  congr 1
  push_cast
  ring

theorem complete_gcd_cost (q q' g b d : ℕ) (hg : 0 < g) (hb : 0 < b)
    (hgB : g ≤ b^d) (hq : q = g*q') (κ : ℝ) (hκ : 0 ≤ κ) (hdκ : (d : ℝ)*κ ≤ 1) :
    (q' : ℝ)^(-κ) ≤ (q : ℝ)^(-κ) * (b : ℝ) := by
  have hp : (0 : ℝ) < g := by exact_mod_cast hg
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hG : (g : ℝ)^κ ≤ b := by
    calc
      _ ≤ ((b : ℝ)^d)^κ := Real.rpow_le_rpow hp.le (by exact_mod_cast hgB) hκ
      _ = (b : ℝ)^((d : ℝ)*κ) := by rw [Real.rpow_mul hb0,Real.rpow_natCast]
      _ ≤ (b : ℝ) := by simpa using Real.rpow_le_rpow_of_exponent_le hb1 hdκ
  have e : (q' : ℝ)^(-κ) = (q : ℝ)^(-κ) * (g : ℝ)^κ := by
    rw [hq,Nat.cast_mul,Real.mul_rpow hp.le (Nat.cast_nonneg _),Real.rpow_neg hp.le]
    have hn := (Real.rpow_pos_of_pos hp κ).ne'
    field_simp [hn] <;> ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hG (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end KcNearCompleteGcd


namespace KcNearExactWeylKernel

open KcNearCompleteGcd

theorem full_kernel_doubled (d : ℕ) (hd : 2 ≤ d) :
    let κ : ℝ := (3/4 : ℝ) / ((2^(d-1) : ℕ) : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (a : ℤ), Int.gcd a q = 1 →
      ∀ b ∈ q.divisors,
      ‖∑ x : ZMod q, ZMod.stdAddChar (((2*a : ℤ) : ZMod q)*(((b : ZMod q)*x)^d))‖ ≤
        (C*(q : ℝ)*(q : ℝ)^(-κ)) * b := by
  let κ : ℝ := (3/4 : ℝ) / ((2^(d-1) : ℕ) : ℝ)
  obtain ⟨C,hC,H⟩ := KcNearPointWeylDecay.complete_power_saving d hd
  obtain ⟨hdκ,_⟩ := KcNearPointWeylDecay.complete_decay_exponent_budget d hd
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  refine ⟨2*C,by positivity,?_⟩
  intro q hqz a ha b hbq
  have hq : 0 < q := NeZero.pos q
  have hb := Nat.pos_of_mem_divisors hbq
  have ht : 0 < 2*b^d := Nat.mul_pos (by decide) (pow_pos hb _)
  obtain ⟨g,q',a',hg,hgt,hqp,hqe,hae,ha'⟩ := reduced_parameters q (2*b^d) 1 hq ht a ha
  rw [pow_one] at hgt hae
  have hnum : (2*a)*(b : ℤ)^d = (g : ℤ)*a' := by
    rw [← hae]; push_cast; ring
  have h2 : 2 ≤ 2^d := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ d by omega)
  have hgB : g ≤ (2*b)^d := by
    rw [mul_pow]
    exact hgt.trans (Nat.mul_le_mul_right _ h2)
  have cost := complete_gcd_cost q q' g (2*b) d hg (Nat.mul_pos (by decide) hb) hgB hqe κ hκ hdκ
  haveI : NeZero q' := ⟨hqp.ne'⟩
  have he : (∑ x : ZMod q', ZMod.stdAddChar ((a' : ZMod q')*x^d)) =
      KcNearWeylReplay.hua_S d q' [] ((a' : ℝ)/(q' : ℝ)) := by
    rw [complete_exp_eq,KcNearPointWeyl.power_sum_eq] <;> rfl
  have hW : ‖KcNearWeylReplay.hua_S d q' [] ((a' : ℝ)/(q' : ℝ))‖ ≤ C * (q' : ℝ)^(-κ) * q' :=
    (div_le_iff₀ (by exact_mod_cast hqp : 0 < (q' : ℝ))).mp (H q' hqp a' ha')
  rw [complete_modulus_reduction q q' g b d hg hqe _ _ hnum,nsmul_eq_mul,norm_mul,Complex.norm_natCast,he]
  calc
    _ ≤ (g : ℝ) * (C * (q' : ℝ)^(-κ) * q') :=
      mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _)
    _ ≤ (g : ℝ) * (C * ((q : ℝ)^(-κ)*(2*b : ℕ)) * q') := by
      gcongr
    _ = _ := by
      change (g : ℝ) * (C * ((q : ℝ)^(-κ) * ((2*b : ℕ) : ℝ)) * q') =
        (2*C*(q : ℝ)*(q : ℝ)^(-κ)) * b
      simp only [Nat.cast_mul,Nat.cast_ofNat]
      rw [show (q : ℝ) = (g : ℝ)*(q' : ℝ) by exact_mod_cast hqe]
      ring

end KcNearExactWeylKernel


namespace KcNearLayerNorm

open KcNearCompleteGcd KcNearGcdMass

theorem totient_divisor_count (q b : ℕ) (hbq : b ∈ q.divisors) :
    b ≤ q.divisors.card * b.totient := by
  have hb := Nat.pos_of_mem_divisors hbq
  have hq := (Nat.mem_divisors.mp hbq).2
  have hf := Nat.totient_pos.mpr hb
  calc
    b = ∑ x ∈ b.divisors, x.totient := (Nat.sum_totient b).symm
    _ ≤ ∑ _x ∈ b.divisors, b.totient := Finset.sum_le_sum fun x hx =>
      Nat.le_of_dvd hf (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hx).1)
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (Finset.card_le_card
        (Nat.divisors_subset_of_dvd hq (Nat.mem_divisors.mp hbq).1))

theorem scalar_majorant {ι : Type*} (T : Finset ι) (L : ι → ℕ) (w : ι → ℝ)
    (q d : ℕ) [NeZero q] (F : ZMod q → ℂ) (G A : ℝ) (hG : 0 < G) (hA : 0 ≤ A)
    (hM : ∀ b ∈ q.divisors, |mMass T L w b| ≤ (b.divisors.card : ℝ)^3 / (G * b.totient))
    (hK : ∀ b ∈ q.divisors, ‖∑ x : ZMod q, F (((b : ZMod q)*x)^d)‖ ≤ A * b) :
    ‖∑ i ∈ T, ((w i / (L i : ℝ) : ℝ) : ℂ) *
      ∑ x : ZMod q, F ((((L i : ℕ) : ZMod q)*x)^d)‖ ≤
      (A/G) * (q.divisors.card : ℝ)^6 := by
  classical
  rw [weighted_complete_layer T q d L (fun i => ((w i / (L i : ℝ) : ℝ) : ℂ)) F]
  let R : ℝ := (q.divisors.card : ℝ)
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have per (b : ℕ) (hbq : b ∈ q.divisors) :
      ‖(∑ i ∈ T, if q.gcd (L i) = b then ((w i / (L i : ℝ) : ℝ) : ℂ) else 0) *
        ∑ x : ZMod q, F (((b : ZMod q)*x)^d)‖ ≤ (A/G) * R^5 := by
    have hb := Nat.pos_of_mem_divisors hbq
    obtain ⟨u,huq⟩ := (Nat.mem_divisors.mp hbq).1
    have hu : 0 < u := by
      apply Nat.pos_of_ne_zero
      intro hh; rw [hh,mul_zero] at huq; exact NeZero.ne q huq
    have hx := exact_mass_bound T L w q b u hb hu huq G hG hM
    have hφ : (0 : ℝ) < b.totient := by exact_mod_cast Nat.totient_pos.mpr hb
    have ht : (b : ℝ) ≤ R * b.totient := by dsimp only [R]; exact_mod_cast totient_divisor_count q b hbq
    have e : (∑ i ∈ T, if q.gcd (L i) = b then ((w i / (L i : ℝ) : ℝ) : ℂ) else 0) =
        (((∑ i ∈ T, if q.gcd (L i) = b then w i / (L i : ℝ) else 0 : ℝ)) : ℂ) := by
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : q.gcd (L i) = b <;> simp [h]
    rw [norm_mul,e,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul hx (hK b hbq) (norm_nonneg _) (by positivity)).trans ?_
    calc
      _ ≤ (R^4 / (G * b.totient)) * (A * (R * b.totient)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hA) (by positivity)
      _ = _ := by field_simp [hG.ne',hφ.ne'] <;> ring
  calc
    _ ≤ ∑ b ∈ q.divisors, ‖(∑ i ∈ T, if q.gcd (L i) = b then ((w i / (L i : ℝ) : ℝ) : ℂ) else 0) *
        ∑ x : ZMod q, F (((b : ZMod q)*x)^d)‖ := norm_sum_le _ _
    _ ≤ ∑ _b ∈ q.divisors, (A/G) * R^5 := Finset.sum_le_sum per
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; change R * ((A/G) * R^5) = (A/G) * R^6; ring

end KcNearLayerNorm
