import SeparatedGMM.PhysicalPopulation
import SeparatedGMM.EMPath

/-! Component moments for the local population interpolation in physical units. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SeparatedGMM.PhysicalPopulation

variable {k d : ℕ}

def momentConstant : ℝ :=
  (6:ℝ)^16 * (1 + 2*(4:ℝ)^16 * (16).factorial * (2*Real.exp (1/4)))

theorem momentConstant_pos : 0 < momentConstant := by unfold momentConstant; positivity

def affineSample (q : Parameters k d) (i : Fin k) (g : Point d) (j : Fin d) :=
  q.center i j + (q.scale i : ℝ)*g j

private theorem gaussian_polynomial (q : Parameters k d) (i : Fin k) (hd : 1 ≤ d)
    (F : Point d → ℝ) (mf : Measurable F) (w : Point d) (hw : Pilot.lengthSq w ≤ 8)
    {a b D : ℝ} (ha : |a|≤2) (hb : |b|≤2)
    (eq : ∀ g, F (affineSample q i g) = D*(a + Pilot.linearNoise 0 w g + b*ScoreMoments.radial g)) :
    Integrable (fun x => |F x|^16) (component q i) ∧
    (∫ x, |F x|^16 ∂component q i) ≤ |D|^16*momentConstant := by
  have pres : MeasurePreserving (affineSample q i) (Screen.gaussianPanel d) (component q i) :=
    Screen.affinePreserving (q.center i) (q.scale i)
  have m : Measurable (fun x => |F x|^16) := mf.abs.pow_const _
  have h := ScoreMoments.quadraticScore hd w hw ha hb D
  constructor
  · apply (pres.integrable_comp m.aestronglyMeasurable).mp
    change Integrable (fun g => |F (affineSample q i g)|^16) _
    simpa only [eq] using h.1
  · rw [← pres.map_eq,integral_map pres.measurable.aemeasurable
      (by rw [pres.map_eq]; exact m.aestronglyMeasurable)]
    simpa only [eq] using h.2

theorem basin_variance (p q : Parameters k d) {D : ℝ} (hd : 1 ≤ d) (hD : D ≤ 1/2)
    (h : InBasin p q D) (i : Fin k) :
    (p.scale i : ℝ)^2/2 ≤ (q.scale i : ℝ)^2 ∧
      (q.scale i : ℝ)^2 ≤ (3/2)*(p.scale i : ℝ)^2 := by
  have r1 : 1 ≤ Real.sqrt d := (Real.le_sqrt (by norm_num) (by positivity)).2
    (by exact_mod_cast (by simpa using hd : 1^2 ≤ d))
  have v := (h i).2.2
  have le := mul_le_mul_of_nonneg_right r1 (abs_nonneg ((q.scale i : ℝ)^2-(p.scale i : ℝ)^2))
  have ub := mul_le_mul_of_nonneg_left hD (sq_nonneg (p.scale i : ℝ))
  constructor <;> linarith [le_abs_self ((q.scale i : ℝ)^2-(p.scale i : ℝ)^2),
    neg_abs_le ((q.scale i : ℝ)^2-(p.scale i : ℝ)^2)]

theorem basin_center_sq (p q : Parameters k d) {D : ℝ} (h : InBasin p q D) (i : Fin k) :
    (∑ j, (q.center i j - p.center i j)^2) ≤ (p.scale i : ℝ)^2*D^2 := by
  have b := (h i).2.1
  unfold Parameters.dist₂ at b
  have sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) b 2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _), mul_pow] at sq
  simpa only [sub_sq_comm (q.center i _) (p.center i _)] using sq

/-- The unnormalized log-likelihood derivative. The parameters in q are the
snapshot, and r−p gives the derivative of the line in weights, means and variances. -/
def score (p r q : Parameters k d) (i : Fin k) (x : Point d) :=
  ((r.weight i : ℝ)-p.weight i)/q.weight i +
  (∑ j, (r.center i j-p.center i j)*(x j-q.center i j))/(q.scale i : ℝ)^2 +
  ((r.scale i : ℝ)^2-(p.scale i : ℝ)^2)/(2*(q.scale i : ℝ)^2) *
    ((∑ j, (x j-q.center i j)^2)/(q.scale i : ℝ)^2 - d)

@[fun_prop] theorem measurable_score (p r q : Parameters k d) (i : Fin k) :
    Measurable (score p r q i) := by unfold score; fun_prop

theorem score_moment (p r q : Parameters k d) {D : ℝ} (hd : 1 ≤ d)
    (hD0 : 0 < D) (hD : D ≤ 1/2) (hr : InBasin p r D) (hq : InBasin p q D)
    (i : Fin k) (hpi : 0 < p.weight i) :
    Integrable (fun x => |score p r q i x|^16) (component q i) ∧
    (∫ x, |score p r q i x|^16 ∂component q i) ≤ D^16*momentConstant := by
  let σ := (q.scale i : ℝ)
  let π := (p.weight i : ℝ)
  let A := (q.weight i : ℝ)
  let da := (r.weight i : ℝ)-π
  let dv := (r.scale i : ℝ)^2-(p.scale i : ℝ)^2
  let m (j : Fin d) := r.center i j-p.center i j
  let w (j : Fin d) := m j/(σ*D)
  let a := da/(A*D)
  let b := Real.sqrt d * dv/(2*σ^2*D)
  have sp : 0 < σ := q.positive i
  have pp : 0 < π := hpi
  have lo : π/2 ≤ A := by
    linarith [(abs_le.mp (hq i).1).1, mul_le_mul_of_nonneg_left hD pp.le]
  have ap : 0 < A := by linarith
  have qlo : (p.scale i : ℝ)^2/2 ≤ σ^2 := (basin_variance p q hd hD hq i).1
  have hw : Pilot.lengthSq w ≤ 8 := by
    simp only [Pilot.lengthSq,w,div_pow, ← Finset.sum_div]
    apply (div_le_iff₀ (sq_pos_of_pos (mul_pos sp hD0))).2
    rw [mul_pow]
    have em : ∑ j, m j^2 ≤ (p.scale i : ℝ)^2*D^2 := basin_center_sq p r hr i
    nlinarith [mul_le_mul_of_nonneg_right qlo (sq_nonneg D), mul_nonneg (sq_nonneg σ) (sq_nonneg D)]
  have ha : |a| ≤ 2 := by
    dsimp [a]; rw [abs_div,abs_of_pos (mul_pos ap hD0),div_le_iff₀ (mul_pos ap hD0)]
    have bnd : |da| ≤ π*D := (hr i).1
    nlinarith [mul_le_mul_of_nonneg_right lo hD0.le]
  have hb : |b| ≤ 2 := by
    dsimp [b]; rw [abs_div,abs_of_pos (by positivity : 0<2*σ^2*D),abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _),div_le_iff₀ (by positivity : 0<2*σ^2*D)]
    have v : Real.sqrt d * |dv| ≤ (p.scale i : ℝ)^2*D := (hr i).2.2
    nlinarith [mul_le_mul_of_nonneg_right qlo hD0.le, mul_nonneg (sq_nonneg σ) hD0.le]
  have eq (g : Point d) : score p r q i (affineSample q i g) =
      D*(a+Pilot.linearNoise 0 w g+b*ScoreMoments.radial g) := by
    have lin : (∑ j, m j*(affineSample q i g j-q.center i j)) =
        σ*(∑ j, m j*g j) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      dsimp [affineSample,σ]; ring
    have rad : (∑ j, (affineSample q i g j-q.center i j)^2) =
        σ^2*(∑ j, g j^2) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      dsimp [affineSample,σ]; ring
    have wlin : Pilot.linearNoise 0 w g = (∑ j, m j*g j)/(σ*D) := by
      unfold Pilot.linearNoise w; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro j _
      simp; ring
    have u : ScoreMoments.radial g = ((∑ j, g j^2)-d)/Real.sqrt d := by
      simp [ScoreMoments.radial,Screen.sqDistance]
    change da/A+(∑ j, m j*(affineSample q i g j-q.center i j))/σ^2 +
      dv/(2*σ^2)*((∑ j, (affineSample q i g j-q.center i j)^2)/σ^2-d) = _
    rw [lin,rad,wlin,u]
    dsimp [a,b]
    have dp : 0 < Real.sqrt (d:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    field_simp [sp.ne',ap.ne',hD0.ne',dp.ne']
  simpa only [abs_of_pos hD0] using
    gaussian_polynomial q i hd (score p r q i) (measurable_score ..) w hw ha hb eq

inductive Test (d : ℕ)
| mass
| direction (u : Point d) (unit : Pilot.lengthSq u ≤ 1)
| radial

def Test.value (T : Test d) (p : Parameters k d) (i : Fin k) (x : Point d) : ℝ :=
  match T with
  | .mass => 1
  | .direction u _ => (∑ j, u j*(x j-p.center i j))/(p.scale i : ℝ)
  | .radial => ((∑ j, (x j-p.center i j)^2)/(p.scale i : ℝ)^2-d)/Real.sqrt d

@[fun_prop] theorem Test.measurable (T : Test d) (p : Parameters k d) (i : Fin k) :
    Measurable (T.value p i) := by cases T <;> unfold Test.value <;> fun_prop

theorem test_moment (p q : Parameters k d) {D : ℝ} (hd : 1 ≤ d)
    (hD0 : 0 ≤ D) (hD : D ≤ 1/2) (h : InBasin p q D) (i : Fin k) (T : Test d) :
    Integrable (fun x => |T.value p i x|^16) (component q i) ∧
    (∫ x, |T.value p i x|^16 ∂component q i) ≤ momentConstant := by
  let σ := (p.scale i : ℝ)
  let s := (q.scale i : ℝ)/σ
  let m (j : Fin d) := (q.center i j-p.center i j)/σ
  let B := ∑ j, m j^2
  let r := Real.sqrt (d:ℝ)
  have sp : 0 < σ := p.positive i
  have tp : 0 < s := div_pos (show (0:ℝ)<q.scale i from q.positive i) sp
  have r1 : 1 ≤ r := (Real.le_sqrt (by norm_num) (by positivity)).2
    (by exact_mod_cast (by simpa using hd : 1^2 ≤ d))
  have rp : 0 < r := by linarith
  have s2 : s^2 ≤ 3/2 := by
    dsimp [s]; rw [div_pow,div_le_iff₀ (sq_pos_of_pos sp)]; exact (basin_variance p q hd hD h i).2
  have B0 : 0 ≤ B := Finset.sum_nonneg fun j _ => sq_nonneg _
  have B1 : B ≤ 1/4 := by
    dsimp [B,m]; simp_rw [div_pow]; rw [← Finset.sum_div,div_le_iff₀ (sq_pos_of_pos sp)]
    have bnd := basin_center_sq p q h i
    have le := pow_le_pow_left₀ hD0 hD 2
    nlinarith [mul_le_mul_of_nonneg_left le (sq_nonneg σ)]
  have ev : |(s^2-1)*r| ≤ 1/2 := by
    have eq : s^2-1 = ((q.scale i : ℝ)^2-σ^2)/σ^2 := by dsimp [s]; field_simp [sp.ne']
    rw [eq,abs_mul,abs_div,abs_of_pos (sq_pos_of_pos sp),abs_of_pos rp,div_mul_eq_mul_div,
      div_le_iff₀ (sq_pos_of_pos sp)]
    have v : r*|(q.scale i : ℝ)^2-σ^2| ≤ σ^2*D := (h i).2.2
    linarith [mul_le_mul_of_nonneg_left hD (sq_nonneg σ)]
  have aff (g : Point d) (j : Fin d) : (affineSample q i g j-p.center i j)/σ = m j+s*g j := by
    dsimp [affineSample,m,s]; ring
  have applyMom (w : Point d) (hw : Pilot.lengthSq w ≤ 8) (a b : ℝ) (ha : |a|≤2) (hb : |b|≤2)
      (eq : ∀ g, T.value p i (affineSample q i g) = a+Pilot.linearNoise 0 w g+b*ScoreMoments.radial g) :
      Integrable (fun x => |T.value p i x|^16) (component q i) ∧
        (∫ x, |T.value p i x|^16 ∂component q i) ≤ momentConstant := by
    simpa using gaussian_polynomial q i hd (T.value p i) (T.measurable ..) w hw ha hb
      (D:=1) (fun g => (eq g).trans (one_mul _).symm)
  cases T with
  | mass =>
    apply applyMom 0 (by simp [Pilot.lengthSq]) 1 0 (by norm_num) (by norm_num)
    simp [Test.value,Pilot.linearNoise]
  | direction u hu =>
    let L := ∑ j, u j*m j
    have L2 : L^2 ≤ Pilot.lengthSq u * B := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have la : |L| ≤ 2 := by
      have le := mul_le_mul_of_nonneg_right hu B0
      nlinarith [sq_abs L]
    let w (j : Fin d) := s*u j
    have wh : Pilot.lengthSq w ≤ 8 := by
      simp only [Pilot.lengthSq,w,mul_pow, ← Finset.mul_sum]
      change s^2*Pilot.lengthSq u ≤ 8
      nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg s)]
    apply applyMom w wh L 0 la (by norm_num)
    intro g
    simp only [Test.value, Pilot.linearNoise, Pi.zero_apply,sub_zero,zero_mul,add_zero]
    unfold L; rw [← Finset.sum_add_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl; intro j _
    rw [mul_div_assoc,aff]; dsimp [w]; ring
  | radial =>
    let a := (s^2-1)*r+B/r
    let w (j : Fin d) := (2*s/r)*m j
    have ha : |a| ≤ 2 := by
      have br : B/r ≤ 1/4 := (div_le_iff₀ rp).2 (by linarith)
      have abs := abs_add_le ((s^2-1)*r) (B/r)
      rw [abs_of_nonneg (div_nonneg B0 rp.le)] at abs
      dsimp [a]; linarith
    have wh : Pilot.lengthSq w ≤ 8 := by
      simp only [Pilot.lengthSq,w,mul_pow, ← Finset.mul_sum]
      change (2*s/r)^2*B ≤ 8
      rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos rp)]
      have bv := mul_le_mul s2 B1 B0 (by norm_num)
      nlinarith [bv, pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) r1 2]
    apply applyMom w wh a (s^2) ha (by rw [abs_of_nonneg (sq_nonneg _)]; linarith)
    intro g
    have squares : (∑ j, (affineSample q i g j-p.center i j)^2)/σ^2 =
        B + 2*s*(∑ j, m j*g j) + s^2*(∑ j, g j^2) := by
      rw [Finset.sum_div]; simp only [← div_pow, aff, add_sq, mul_pow]
      simp only [B, ← Finset.mul_sum, Finset.sum_add_distrib]
      congr 1; congr 1; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    have linear : Pilot.linearNoise 0 w g = (2*s/r)*(∑ j, m j*g j) := by
      simp only [Pilot.linearNoise, Pi.zero_apply,sub_zero, w, Finset.mul_sum, mul_assoc]
    change (((∑ j, (affineSample q i g j-p.center i j)^2)/σ^2)-d)/r = _
    rw [squares,linear]
    simp only [ScoreMoments.radial, Screen.sqDistance,Pi.zero_apply,sub_zero]
    change _ = a + _ + s^2*((_-(d:ℝ))/r)
    have r2 : r^2 = d := Real.sq_sqrt (by positivity)
    dsimp [a]; field_simp [rp.ne']; nlinarith only [r2,congrArg (fun x : ℝ => s^2*x) r2]

end SeparatedGMM.PhysicalPopulation
