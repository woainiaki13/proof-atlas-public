import SeparatedGMM.Screen
import SeparatedGMM.Pilot

/-! Uniform scalar moments for the interpolation score in Appendix A. All expectations
are taken under the actual Gaussian input. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Nat
namespace SeparatedGMM.ScoreMoments
variable {d : ℕ}

def radial (x : Fin d → ℝ) := (Screen.sqDistance 0 x - d)/Real.sqrt d

private theorem logBound {x : ℝ} (hx : x ≤ 1/2) : -Real.log (1-x) ≤ x+2*x^2 := by
  have hp : 0 < 1-x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  apply h.trans
  rw [sub_le_iff_le_add,inv_eq_one_div,div_le_iff₀ hp]
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]

theorem radialMGF {lam : ℝ} (hd : 0 < d) (hl : |lam| ≤ 1/4) :
    Integrable (fun x : Fin d → ℝ => Real.exp (lam * radial x)) (Screen.gaussianPanel d) ∧
    (∫ x : Fin d → ℝ, Real.exp (lam * radial x) ∂Screen.gaussianPanel d) ≤ Real.exp (4*lam^2) := by
  let s := Real.sqrt (d:ℝ)
  have sp : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have s1 : 1 ≤ s := by apply (Real.le_sqrt zero_le_one (by positivity)).mpr; simpa using (show (1:ℝ) ≤ d by exact_mod_cast hd)
  have hsq : s^2 = (d:ℝ) := Real.sq_sqrt (by positivity)
  let t := lam/s
  have ht : 2*t ≤ 1/2 := by
    dsimp [t]; rw [mul_div_assoc',div_le_iff₀ sp]; linarith [(abs_le.mp hl).2]
  have ht' : 0 < 1-2*t := by linarith
  have lap := Screen.panelLaplace (0 : Fin d → ℝ) t ht'
  simp only [Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,mul_zero,zero_sub] at lap
  have hi := Integrable.of_integral_ne_zero (lap.trans_ne (Real.exp_pos _).ne')
  have split (x : Fin d → ℝ) : Real.exp (lam * radial x) =
      Real.exp (-t*d) * Real.exp (t*Screen.sqDistance 0 x) := by
    rw [← Real.exp_add]
    unfold radial
    apply congrArg Real.exp
    change lam*((Screen.sqDistance 0 x - d)/s) = _
    dsimp [t]; ring
  simp_rw [split]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,lap,←Real.exp_add,Real.exp_le_exp]
  have log := mul_le_mul_of_nonneg_left (logBound ht) (show 0 ≤ (d:ℝ)/2 by positivity)
  have ident : (d:ℝ)*t^2 = lam^2 := by dsimp [t]; rw [div_pow,←hsq]; field_simp
  linarith only [log,ident]

/-- Two signed transforms give a dimension-free bound for every fixed absolute moment,
in particular the sixteenth moment used in the population EM proof. -/
theorem absoluteMoments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → ℝ) (mf : Measurable f) (C : ℝ) (n : ℕ)
    (pos : Integrable (fun x => Real.exp ((1/4)*f x)) μ ∧ (∫ x, Real.exp ((1/4)*f x) ∂μ) ≤ C)
    (neg : Integrable (fun x => Real.exp (-(1/4)*f x)) μ ∧ (∫ x, Real.exp (-(1/4)*f x) ∂μ) ≤ C) :
    let K := (4:ℝ)^n * n.factorial
    Integrable (fun x => |f x|^n) μ ∧
      (∫ x, |f x|^n ∂μ) ≤
        K * (2*C) := by
  intro K
  let F (x : Ω) : ℝ := Real.exp ((1/4)*f x) + Real.exp (-(1/4)*f x)
  have hF : Integrable F μ := pos.1.add neg.1
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have bound (x) : |f x|^n ≤ K*F x := by
    have h := Real.pow_div_factorial_le_exp _ (show 0 ≤ |f x|/4 by positivity) n
    rw [div_pow,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)] at h
    have hexp : Real.exp (|f x|/4) ≤ F x := by
      dsimp [F]; cases le_total 0 (f x) with
      | inl hx => rw [abs_of_nonneg hx,div_eq_inv_mul]; simpa using (Real.exp_pos (-(1/4)*f x)).le
      | inr hx => rw [abs_of_nonpos hx]; rw [show -f x/4 = -(1/4)*f x by ring]; linarith [Real.exp_pos ((1/4)*f x)]
    exact (h.trans_eq (by dsimp [K]; ring : _ = K*Real.exp (|f x|/4))).trans (mul_le_mul_of_nonneg_left hexp hk)
  have hm : Measurable fun x => |f x|^n := by fun_prop
  have int := (hF.const_mul K).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]; exact bound x)
  refine ⟨int,(integral_mono int (hF.const_mul K) bound).trans ?_⟩
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hk
  unfold F
  rw [integral_add pos.1 neg.1]
  linarith only [pos.2,neg.2]

theorem gaussianRadialMoments (hd : 0 < d) (n : ℕ) :
    let K := (4:ℝ)^n * n.factorial
    Integrable (fun x : Fin d → ℝ => |radial x|^n) (Screen.gaussianPanel d) ∧
      (∫ x : Fin d → ℝ, |radial x|^n ∂Screen.gaussianPanel d) ≤ K*(2*Real.exp (1/4)) := by
  apply absoluteMoments
  · unfold radial Screen.sqDistance; fun_prop
  · convert radialMGF (lam:=1/4) hd (by norm_num) using 2; norm_num
  · convert radialMGF (lam:=-(1/4)) hd (by norm_num) using 2; norm_num

theorem gaussianDirectionalMoments (w : Fin d → ℝ) (hw : Pilot.lengthSq w ≤ 8) (n : ℕ) :
    let L := Pilot.linearNoise 0 w
    let K := (4:ℝ)^n * n.factorial
    Integrable (fun x => |L x|^n) (Screen.gaussianPanel d) ∧
      (∫ x, |L x|^n ∂Screen.gaussianPanel d) ≤ K*(2*Real.exp (1/4)) := by
  intro L K
  apply absoluteMoments
  · unfold L Pilot.linearNoise; fun_prop
  all_goals
    have hs (v : ℝ) (h : v^2 = 1/16) :
        Integrable (fun x => Real.exp (v*L x)) (Screen.gaussianPanel d) ∧
        (∫ x, Real.exp (v*L x) ∂Screen.gaussianPanel d) ≤ Real.exp (1/4) := by
      have m := Pilot.directionMGF 0 w 1 v
      change (∫ x, Real.exp (v*L x) ∂Screen.gaussianPanel d) = _ at m
      rw [h] at m
      exact ⟨Integrable.of_integral_ne_zero (m.trans_ne (Real.exp_pos _).ne'),
        m.trans_le (Real.exp_le_exp.mpr (by push_cast; linarith))⟩
    exact hs _ (by norm_num)

/-- Uniform sixteenth moment for the normalized derivative score, allowing simultaneous
weight, center and variance perturbations. The radial and linear terms need not be independent. -/
theorem quadraticScore (hd : 0 < d) (w : Fin d → ℝ) (hw : Pilot.lengthSq w ≤ 8)
    {a b : ℝ} (ha : |a| ≤ 2) (hb : |b| ≤ 2) (D : ℝ) :
    let μ := Screen.gaussianPanel d
    let S (x : Fin d → ℝ) := D*(a + Pilot.linearNoise 0 w x + b*radial x)
    let C := (6:ℝ)^16 * (1 + 2*(4:ℝ)^16 * (16).factorial * (2*Real.exp (1/4)))
    Integrable (fun x => |S x|^16) μ ∧ (∫ x, |S x|^16 ∂μ) ≤ |D|^16*C := by
  intro μ S C
  let L := Pilot.linearNoise 0 w
  let K := (4:ℝ)^16 * (16).factorial * (2*Real.exp (1/4))
  have lin := gaussianDirectionalMoments w hw 16
  have rad := gaussianRadialMoments (d:=d) hd 16
  let env (x : Fin d → ℝ) := |D|^16*6^16*(1+|L x|^16+|radial x|^16)
  have bounds (x : Fin d → ℝ) : |S x|^16 ≤ env x := by
    let m := max 1 (max |L x| |radial x|)
    have h1 : 1 ≤ m := le_max_left _ _
    have hl : |L x| ≤ m := (le_max_left _ _).trans (le_max_right _ _)
    have hr : |radial x| ≤ m := (le_max_right _ _).trans (le_max_right _ _)
    have point : |a+L x+b*radial x| ≤ 6*m := by
      have habs := (abs_add_le (a+L x) (b*radial x)).trans (add_le_add_right (abs_add_le a (L x)) _)
      rw [abs_mul] at habs
      linarith only [habs,ha,hl,h1,hr,mul_le_mul_of_nonneg_right hb (abs_nonneg (radial x))]
    have mpow : m^16 ≤ 1+|L x|^16+|radial x|^16 := by
      dsimp [m]; rcases le_total |L x| |radial x| with h | h
      · rw [max_eq_right h]
        rcases le_total 1 |radial x| with g | g
        · rw [max_eq_right g]; linarith [pow_nonneg (abs_nonneg (L x)) 16]
        · rw [max_eq_left g,one_pow]; linarith [pow_nonneg (abs_nonneg (L x)) 16, pow_nonneg (abs_nonneg (radial x)) 16]
      · rw [max_eq_left h]
        rcases le_total 1 |L x| with g | g
        · rw [max_eq_right g]; linarith [pow_nonneg (abs_nonneg (radial x)) 16]
        · rw [max_eq_left g,one_pow]; linarith [pow_nonneg (abs_nonneg (L x)) 16, pow_nonneg (abs_nonneg (radial x)) 16]
    change |D*(a+L x+b*radial x)|^16 ≤ _
    rw [abs_mul,mul_pow]
    have le := pow_le_pow_left₀ (abs_nonneg _) point 16
    rw [mul_pow] at le
    dsimp [env]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le.trans (mul_le_mul_of_nonneg_left mpow (by positivity))) (by positivity)
  have hi : Integrable env μ := (((integrable_const 1).add lin.1).add rad.1).const_mul _
  have ms : Measurable (fun x => |S x|^16) := by unfold S Pilot.linearNoise radial Screen.sqDistance; fun_prop
  have hS := hi.mono' ms.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]; exact bounds x)
  refine ⟨hS,(integral_mono hS hi bounds).trans ?_⟩
  unfold env
  have li : Integrable (fun x => |L x|^16) μ := lin.1
  have ri : Integrable (fun x => |radial x|^16) μ := rad.1
  have ci : Integrable (fun _ : Fin d → ℝ => (1:ℝ)) μ := integrable_const _
  have ai : Integrable (fun x => 1+|L x|^16) μ := ci.add li
  rw [integral_const_mul,integral_add ai ri,integral_add ci li,integral_const]
  simp only [measureReal_univ_eq_one, one_smul]
  have bl : (∫ x, |L x|^16 ∂μ) ≤ K := lin.2
  have br : (∫ x, |radial x|^16 ∂μ) ≤ K := rad.2
  calc
    _ ≤ |D|^16*6^16*(1+K+K) := mul_le_mul_of_nonneg_left (by linarith only [bl,br]) (by positivity)
    _ = _ := by dsimp [C,K]; ring

end SeparatedGMM.ScoreMoments
