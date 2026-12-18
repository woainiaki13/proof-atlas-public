import Conjectures.Goldbach.KcDeviationNearPointGrh.MinorArcBound

namespace KcNearMajorBudget

open KcNearMinor

theorem divisor_six_decay {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q →
      (q.divisors.card:ℝ)^6*(q:ℝ)^(-δ) ≤ C*(q:ℝ)^(-δ/2) := by
  have hη : 0 < δ/12 := by linarith
  obtain ⟨C,hC,ht⟩ := KcNearPointWeylDecay.card_divisors_le_rpow (δ/12) hη
  refine ⟨C^6,by positivity,?_⟩
  intro q hq
  have hq0 : 0 < (q:ℝ) := by
    have h : 0 < q := by omega
    exact_mod_cast h
  have ht6 := pow_le_pow_left₀ (Nat.cast_nonneg q.divisors.card) (ht q hq) 6
  calc
    _ ≤ (C*(q:ℝ)^(δ/12))^6*(q:ℝ)^(-δ) :=
      mul_le_mul_of_nonneg_right ht6 (by positivity)
    _ = C^6*(((q:ℝ)^(δ/12))^6*(q:ℝ)^(-δ)) := by rw [mul_pow, mul_assoc]
    _ = _ := by
      rw [← Real.rpow_natCast ((q:ℝ)^(δ/12)) 6, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0]
      congr 2
      push_cast
      ring

theorem kappa_bounds {d : ℕ} (hd : 2 ≤ d) : 0 ≤ kappa d ∧ kappa d ≤ 1/8 := by
  unfold kappa
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨by positivity,?_⟩
  apply (div_le_iff₀ (by positivity : (0:ℝ)<100*(d:ℝ))).mpr
  linarith

theorem rho_bound {d : ℕ} (hd : 2 ≤ d) : 2*rho d ≤ kappa d := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (1:ℝ) ≤ 2^(d+8) := one_le_pow₀ (by norm_num)
  have hden : 2 ≤ (2:ℝ)^(d+8)*(d:ℝ) := by
    calc
      _ ≤ (1:ℝ)*(d:ℝ) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg d)
  have hk := (kappa_bounds hd).1
  unfold rho
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by linarith : (0:ℝ)<2^(d+8)*(d:ℝ))).mpr
  simpa only [mul_comm (kappa d) 2] using mul_le_mul_of_nonneg_left hden hk

private theorem quarter_log_bound {Y : ℝ} (hY : 1 ≤ Y) :
    Real.log (2*Y) ≤ 8*Y^(1/4:ℝ) := by
  have hY0 : 0 < Y := by linarith
  have h2 : 0 < 2*Y := by positivity
  have hp : (2:ℝ)^(1/4:ℝ) ≤ 2 := by
    calc
      _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  have hh := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2 (1/4:ℝ))
  rw [Real.log_rpow h2, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hY0.le] at hh
  linarith [mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hY0.le (1/4:ℝ))]

theorem arc_scalar_half (d : ℕ) (hd : 2 ≤ d) {Y β : ℝ} {B q : ℕ}
    (hY : 1 ≤ Y) (hB : (B:ℝ) ≤ Y^(rho d)) (hq : (q:ℝ) ≤ Y^(kappa d))
    (hb : |(q:ℝ)*β| ≤ 2*Y^(kappa d/2-d)) :
    Real.log (2*Y)*(B:ℝ)^2*(q:ℝ)*(1+|β| *Y^d) ≤ 24*Y^(1/2:ℝ) := by
  have hY0 : 0 < Y := by linarith
  have hYd : 0 ≤ Y^d := by positivity
  obtain ⟨hk,hk8⟩ := kappa_bounds hd
  have hr := rho_bound hd
  have hBB : (B:ℝ)^2 ≤ Y^(kappa d) := by
    calc
      _ ≤ (Y^(rho d))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hB 2
      _ = Y^(2*rho d) := by rw [pow_two, ← Real.rpow_add hY0]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY hr
  have hb2 : |(q:ℝ)*β| * Y^d ≤ 2*Y^(kappa d/2) := by
    calc
      _ ≤ (2*Y^(kappa d/2-d))*Y^d := mul_le_mul_of_nonneg_right hb hYd
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_natCast Y d, ← Real.rpow_add hY0]
        congr 2 <;> ring
  have he : (q:ℝ)*(1+|β| *Y^d) = (q:ℝ)+|(q:ℝ)*β| *Y^d := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ (q:ℝ))]
    ring
  have hq2 : (q:ℝ)*(1+|β| *Y^d) ≤ 3*Y^(kappa d) := by
    rw [he]
    have hmon : Y^(kappa d/2) ≤ Y^(kappa d) := Real.rpow_le_rpow_of_exponent_le hY (by linarith)
    linarith
  calc
    _ = (Real.log (2*Y)*(B:ℝ)^2)*((q:ℝ)*(1+|β| *Y^d)) := by ring
    _ ≤ (8*Y^(1/4:ℝ)*Y^(kappa d))*(3*Y^(kappa d)) := by
      apply mul_le_mul _ hq2 (by positivity) (by positivity)
      exact mul_le_mul (quarter_log_bound hY) hBB (by positivity) (by positivity)
    _ = 24*(Y^(1/4:ℝ)*Y^(kappa d)*Y^(kappa d)) := by ring
    _ = 24*Y^(1/4+kappa d+kappa d) := by rw [← Real.rpow_add hY0, ← Real.rpow_add hY0]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (by linarith)) (by norm_num)

theorem arc_scalar_for_saving (d : ℕ) (hd : 2 ≤ d) {Y β : ℝ} {B q : ℕ}
    (hY : 1 ≤ Y) (hB : (B:ℝ) ≤ Y^(rho d)) (hq : (q:ℝ) ≤ Y^(kappa d))
    (hb : |(q:ℝ)*β| ≤ 2*Y^(kappa d/2-d)) :
    Real.log (2*Y)*(B:ℝ)^2*(q:ℝ)*(1+|β| *Y^d) ≤ 24*Y^(1-saving d/2) := by
  apply (arc_scalar_half d hd hY hB hq hb).trans
  apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY _) (by norm_num)
  linarith [(saving_bounds d hd).2]

theorem box_arc_scalar (d : ℕ) (hd : 2 ≤ d) {Y α : ℝ} {B : ℕ}
    (hY : 1 ≤ Y) (hB : (B:ℝ) ≤ Y^(rho d))
    (t : ℚ) (hq : (t.den:ℝ) ≤ Y^(kappa d)) (ht : |(t.den:ℝ)*α-t.num| ≤ 2*Y^(kappa d/2-d)) :
    Real.log (2*Y)*(B:ℝ)^2*(t.den:ℝ)*(1+|α-t| *Y^d) ≤ 24*Y^(1-saving d/2) := by
  apply arc_scalar_for_saving d hd hY hB hq
  rw [show (t.den:ℝ)*(α-(t:ℝ)) = (t.den:ℝ)*α-t.num by
    have hp : 0 < (t.den:ℝ) := Nat.cast_pos.mpr t.pos
    rw [Rat.cast_def]
    field_simp <;> ring]
  exact ht

theorem arc_scalar_scaled (d : ℕ) (hd : 2 ≤ d) {Y β A : ℝ} {B q : ℕ}
    (hY : 1 ≤ Y) (hA : 0 ≤ A)
    (hB : (B:ℝ) ≤ Y^(rho d)) (hq : (q:ℝ) ≤ Y^(kappa d))
    (hb : |(q:ℝ)*β| ≤ 2*Y^(kappa d/2-d)) :
    Real.log (2*Y)*(B:ℝ)^2*(q:ℝ)*(1+A*|β| *Y^d) ≤
      (24*(1+A))*Y^(1-saving d/2) := by
  have hlog : 0 ≤ Real.log (2*Y) := Real.log_nonneg (by linarith)
  have hB0 : 0 ≤ (B:ℝ) := Nat.cast_nonneg _
  have hq0 : 0 ≤ (q:ℝ) := Nat.cast_nonneg _
  have hY0 : 0 ≤ Y := by linarith
  have hx : 1+A*|β| *Y^d ≤ (1+A)*(1+|β| *Y^d) := by
    have hnon : 0 ≤ |β| *Y^d := by positivity
    nlinarith
  calc
    _ ≤ (Real.log (2*Y)*(B:ℝ)^2*(q:ℝ))*((1+A)*(1+|β| *Y^d)) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = (1+A)*(Real.log (2*Y)*(B:ℝ)^2*(q:ℝ)*(1+|β| *Y^d)) := by ring
    _ ≤ (1+A)*(24*Y^(1-saving d/2)) :=
      mul_le_mul_of_nonneg_left (arc_scalar_for_saving d hd hY hB hq hb) (by positivity)
    _ = _ := by ring

end KcNearMajorBudget
