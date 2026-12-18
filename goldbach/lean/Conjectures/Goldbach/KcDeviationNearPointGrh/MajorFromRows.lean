import Conjectures.Goldbach.KcDeviationNearPointGrh.SelbergWeightedMajorant
import Conjectures.Goldbach.KcDeviationNearPointGrh.ExactWeylKernel
import Conjectures.Goldbach.KcDeviationNearPointGrh.MajorArcBudget
import Conjectures.Goldbach.KcDeviationNearPointGrh.SelbergNormalizer
import Mathlib.Analysis.Real.Pi.Bounds
open Finset

namespace KcNearConcreteSelberg

theorem major_lcm_coefficient (d : ℕ) (hd : 2 ≤ d) :
    let κ : ℝ := (3/4 : ℝ) / ((2^(d-1) : ℕ) : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∀ (B q : ℕ) [NeZero q] (a : ℤ), 1 ≤ B → Int.gcd a q = 1 →
      ‖∑ i ∈ (D B ×ˢ D B), ((coeffPair B i / (lcmPair i : ℝ) : ℝ) : ℂ) *
        ∑ x : ZMod q, ZMod.stdAddChar (((2*a : ℤ) : ZMod q)*(((lcmPair i : ZMod q)*x)^d))‖ /
      (q : ℝ) ≤ C * (q : ℝ)^(-κ) * (q.divisors.card : ℝ)^6 / G B := by
  let κ : ℝ := (3/4 : ℝ) / ((2^(d-1) : ℕ) : ℝ)
  obtain ⟨C,hC,H⟩ := KcNearExactWeylKernel.full_kernel_doubled d hd
  refine ⟨C,hC,?_⟩
  intro B q hqz a hB ha
  have hg : 0 < G B := normalizer_eq B ▸ OAI.Problem337.SelbergOptimal.normalizer_pos (sieve B) hB
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  let F : ZMod q → ℂ := fun x => ZMod.stdAddChar (((2*a : ℤ) : ZMod q) * x)
  have v := KcNearLayerNorm.scalar_majorant (D B ×ˢ D B) lcmPair (coeffPair B) q d F (G B)
    (C*(q : ℝ)*(q : ℝ)^(-κ)) hg (by positivity)
    (fun b hb => multiple_mass B b hB (Nat.pos_of_mem_divisors hb)) (H q a ha)
  apply (div_le_iff₀ hq).mpr
  refine v.trans_eq ?_
  change ((C*(q : ℝ)*(q : ℝ)^(-κ))/G B) * (q.divisors.card : ℝ)^6 = ((C*(q : ℝ)^(-κ)) * (q.divisors.card : ℝ)^6/G B) * q
  ring

end KcNearConcreteSelberg

namespace KcNearConcreteSelberg

theorem signal_lcm_expansion (Y : ℝ) (B d : ℕ) (x : AddCircle (1 : ℝ)) :
    signal Y B d x = (Real.log (2*Y) : ℂ) *
      ∑ i ∈ D B ×ˢ D B, (coeffPair B i : ℂ) *
        ∑ n ∈ (shell Y).filter (fun n => lcmPair i ∣ n), fourier (2*(n : ℤ)^d) x := by
  classical
  let e : ℕ → ℂ := fun n => fourier (2*(n : ℤ)^d) x
  have hj (n : ℕ) :
      (((∑ j ∈ (Icc 1 B).filter (fun j => j ∣ n), lam B j)^2 : ℝ) : ℂ) =
        ∑ i ∈ D B ×ˢ D B, if lcmPair i ∣ n then (coeffPair B i : ℂ) else 0 := by
    rw [← lambda_sum_filter B n,square_expand,Finset.sum_product]
    push_cast
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases h : Nat.lcm j k ∣ n <;> simp [lcmPair,coeffPair,h]
  calc
    _ = (Real.log (2*Y) : ℂ) * ∑ n ∈ shell Y, ∑ i ∈ D B ×ˢ D B,
        (if lcmPair i ∣ n then (coeffPair B i : ℂ) else 0) * e n := by
      unfold signal
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [← Finset.sum_mul,Complex.ofReal_mul,hj,mul_assoc,e]
    _ = _ := by
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum,Finset.sum_filter]
      exact Finset.sum_congr rfl fun n _ => by by_cases h : lcmPair i ∣ n <;> simp [e,h]

end KcNearConcreteSelberg
namespace KcNearConcreteSelberg

theorem finite_row_residual {ι : Type*} (T : Finset ι) (w f k : ι → ℂ) (J : ℂ) (E : ℝ)
    (hw : ∀ i ∈ T, ‖w i‖ ≤ 1)
    (hrow : ∀ i ∈ T, ‖f i - J*k i‖ ≤ E) :
    ‖(∑ i ∈ T, w i*f i) - J*(∑ i ∈ T, w i*k i)‖ ≤ (T.card : ℝ)*E := by
  calc
    _ = ‖∑ i ∈ T, w i * (f i - J*k i)‖ := by
      congr 1
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i ∈ T, ‖w i*(f i - J*k i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ T, E := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw i hi)).trans (hrow i hi)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]

theorem D_card_le (B : ℕ) : (D B).card ≤ B := by
  calc
    _ ≤ (Icc 1 B).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = B := by simp

theorem coeffPair_norm_le (B : ℕ) (hB : 1 ≤ B) (i : ℕ × ℕ) :
    ‖(coeffPair B i : ℂ)‖ ≤ 1 := by
  simp only [Complex.norm_real,Real.norm_eq_abs,coeffPair,abs_mul]
  exact mul_le_one₀ (lambda_abs B i.1 hB) (abs_nonneg _) (lambda_abs B i.2 hB)

def RowsApprox (Y : ℝ) (B d q : ℕ) [NeZero q] (a : ℤ) (x : AddCircle (1 : ℝ))
    (J : ℂ) (E : ℝ) : Prop :=
  ∀ i ∈ D B ×ˢ D B,
        ‖(∑ n ∈ (shell Y).filter (fun n => lcmPair i ∣ n), fourier (2*(n : ℤ)^d) x) -
          (((∑ y : ZMod q, ZMod.stdAddChar (((2*a : ℤ) : ZMod q)*
            (((lcmPair i : ZMod q)*y)^d))) / (q : ℂ)) / (lcmPair i : ℂ)) * J‖ ≤ E

theorem signal_major_from_rows (d : ℕ) (hd : 2 ≤ d) :
    let κ : ℝ := (3/4 : ℝ) / ((2^(d-1) : ℕ) : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℝ) (B q : ℕ) [NeZero q] (a : ℤ) (x : AddCircle (1 : ℝ))
      (J : ℂ) (E : ℝ), 1 ≤ Y → 1 ≤ B → Int.gcd a q = 1 → 0 ≤ E →
      RowsApprox Y B d q a x J E →
      ‖signal Y B d x‖ ≤ Real.log (2*Y) *
        (‖J‖*(C*(q : ℝ)^(-κ)*(q.divisors.card : ℝ)^6/G B)+(B : ℝ)^2*E) := by
  classical
  let κ : ℝ := (3/4 : ℝ) / ((2^(d-1) : ℕ) : ℝ)
  obtain ⟨C,hC,H⟩ := major_lcm_coefficient d hd
  refine ⟨C,hC,?_⟩
  intro Y B q hqz a x J E hY hB ha hE hrow
  let T := D B ×ˢ D B
  let K := fun i : ℕ × ℕ => ∑ y : ZMod q,
    ZMod.stdAddChar (((2*a : ℤ) : ZMod q)*(((lcmPair i : ZMod q)*y)^d))
  let k := fun i : ℕ × ℕ => (K i/(q : ℂ))/(lcmPair i : ℂ)
  let w := fun i : ℕ × ℕ => (coeffPair B i : ℂ)
  let f := fun i : ℕ × ℕ => ∑ n ∈ (shell Y).filter (fun n => lcmPair i ∣ n),
    fourier (2*(n : ℤ)^d) x
  have herr := finite_row_residual T w f k J E (fun i _ => coeffPair_norm_le B hB i) (fun i hi => by rw [mul_comm J (k i)]; exact hrow i hi)
  have heq : (∑ i ∈ T, w i*k i) =
      (∑ i ∈ T, ((coeffPair B i/(lcmPair i : ℝ) : ℝ) : ℂ)*K i) / q := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp only [w,k]
    push_cast
    ring
  have hK : ‖∑ i ∈ T, w i*k i‖ ≤ C*(q : ℝ)^(-κ)*(q.divisors.card : ℝ)^6/G B := by
    rw [heq,norm_div,Complex.norm_natCast]
    exact H B q a hB ha
  have hcard : (T.card : ℝ) ≤ (B : ℝ)^2 := by
    dsimp only [T]
    rw [Finset.card_product,Nat.cast_mul,pow_two]
    have hc : ((D B).card : ℝ) ≤ B := by exact_mod_cast D_card_le B
    exact mul_le_mul hc hc (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [signal_lcm_expansion,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg (by linarith))]
  apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by linarith))
  calc
    ‖∑ i ∈ T, w i*f i‖ ≤ ‖(∑ i ∈ T, w i*f i) - J*(∑ i ∈ T, w i*k i)‖ +
        ‖J*(∑ i ∈ T, w i*k i)‖ := by simpa only [sub_add_cancel] using norm_add_le ((∑ i ∈ T, w i*f i) - J*(∑ i ∈ T, w i*k i)) (J*(∑ i ∈ T, w i*k i))
    _ ≤ (T.card : ℝ)*E + ‖J‖*(C*(q : ℝ)^(-κ)*(q.divisors.card : ℝ)^6/G B) := by
      rw [norm_mul]; exact add_le_add herr (mul_le_mul_of_nonneg_left hK (norm_nonneg _))
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hcard hE]

end KcNearConcreteSelberg
namespace KcNearConcreteSelberg

open KcNearMinor KcNearMajorBudget

theorem weaken_fourpi {Y β : ℝ} {d : ℕ} {J : ℂ} (hY : 0 ≤ Y)
    (h : ‖J‖ ≤ 3*Y/(1+|4*Real.pi*β| *Y^d)) : ‖J‖ ≤ 3*Y/(1+Y^d*|β|) := by
  apply h.trans
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hc : 1 ≤ 4*Real.pi := by linarith [Real.pi_gt_three]
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*Real.pi)]
  linarith [mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (abs_nonneg β) hc) (pow_nonneg hY d)]
theorem normalized_box_from_rows (d : ℕ) (hd : 2 ≤ d) (Cmesh : ℝ) (hmesh : 0 ≤ Cmesh) :
    let δ : ℝ := (3/4 : ℝ) / ((2^(d-1) : ℕ) : ℝ)
    ∃ A : ℝ, 0 < A ∧ ∀ (Y β : ℝ) (q : ℕ) [NeZero q] (a : ℤ)
      (x : AddCircle (1 : ℝ)) (J : ℂ), 2 ≤ Y → 4 ≤ Y^(rho d) →
      Int.gcd a q = 1 → (q : ℝ) ≤ Y^(kappa d) →
      |(q : ℝ)*β| ≤ 2*Y^(kappa d/2-d) →
      ‖J‖ ≤ 3*Y/(1+Y^d*|β|) →
      RowsApprox Y ⌊Y^(rho d)⌋₊ d q a x J (Cmesh*(q : ℝ)*(1+|β| *Y^d)) →
      ‖signal Y ⌊Y^(rho d)⌋₊ d x‖ ≤ A*Y*(q : ℝ)^(-δ/2)/(1+Y^d*|β|) +
          (24*Cmesh)*Y^(1-saving d/2) := by
  let δ : ℝ := (3/4 : ℝ) / ((2^(d-1) : ℕ) : ℝ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hρ : 0 < rho d := by unfold rho kappa; positivity
  obtain ⟨C,hC,HC⟩ := signal_major_from_rows d hd
  obtain ⟨V,hV,HV⟩ := divisor_six_decay hδ
  refine ⟨(36/rho d)*C*V,by positivity,?_⟩
  intro Y β q hqz a x J hY hs ha hq hβ hJ hr
  let B := ⌊Y^(rho d)⌋₊
  let U : ℝ := 1+Y^d*|β|
  have hY1 : 1 ≤ Y := by linarith
  have hY0 : 0 ≤ Y := by linarith
  have hB : 1 ≤ B := Nat.le_floor (by linarith : (1 : ℝ) ≤ Y^(rho d))
  have hBmax : (B : ℝ) ≤ Y^(rho d) := Nat.floor_le (Real.rpow_nonneg hY0 _)
  have hG : 0 < G B := normalizer_eq B ▸ OAI.Problem337.SelbergOptimal.normalizer_pos (sieve B) hB
  have hlog : 0 ≤ Real.log (2*Y) := Real.log_nonneg (by linarith)
  have hweight : Real.log (2*Y)/G B ≤ 12/rho d := (div_le_iff₀ hG).mpr
    (KcNearPointSelbergNormalizer.log_weight_over_normalizer hY hρ hs)
  have hτ : (q : ℝ)^(-δ)*(q.divisors.card : ℝ)^6 ≤ V*(q : ℝ)^(-δ/2) := by
    simpa only [mul_comm] using HV q (NeZero.pos q)
  have hmajor : Real.log (2*Y)*(‖J‖*(C*(q : ℝ)^(-δ)*(q.divisors.card : ℝ)^6/G B)) ≤
      ((36/rho d)*C*V)*Y*(q : ℝ)^(-δ/2)/U := by
    calc
      _ = (Real.log (2*Y)/G B) * (‖J‖*C) * ((q : ℝ)^(-δ)*(q.divisors.card : ℝ)^6) := by ring
      _ ≤ (12/rho d) * ((3*Y/U)*C) * (V*(q : ℝ)^(-δ/2)) := by
        apply mul_le_mul _ hτ (by positivity) (by dsimp [U]; positivity)
        exact mul_le_mul hweight (mul_le_mul_of_nonneg_right hJ hC.le)
          (mul_nonneg (norm_nonneg _) hC.le) (by positivity)
      _ = _ := by ring
  have herr : Real.log (2*Y)*(B : ℝ)^2*(Cmesh*(q : ℝ)*(1+|β| *Y^d)) ≤
      (24*Cmesh)*Y^(1-saving d/2) := by
    calc
      _ = Cmesh*(Real.log (2*Y)*(B : ℝ)^2*(q : ℝ)*(1+|β| *Y^d)) := by ring
      _ ≤ Cmesh*(24*Y^(1-saving d/2)) :=
        mul_le_mul_of_nonneg_left (arc_scalar_for_saving d hd hY1 hBmax hq hβ) hmesh
      _ = _ := by ring
  have hrowpos : 0 ≤ Cmesh*(q : ℝ)*(1+|β| *Y^d) := by positivity
  have raw := HC Y B q a x J _ hY1 hB ha hrowpos hr
  calc
    _ ≤ _ := raw
    _ = Real.log (2*Y)*(‖J‖*(C*(q : ℝ)^(-δ)*(q.divisors.card : ℝ)^6/G B)) +
      Real.log (2*Y)*(B : ℝ)^2*(Cmesh*(q : ℝ)*(1+|β| *Y^d)) := by rw [mul_add]; ring
    _ ≤ _ := add_le_add hmajor herr

end KcNearConcreteSelberg