import SeparatedGMM.Population
import SeparatedGMM.GaussianOverlap
import SeparatedGMM.Statement
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen

/-! Physical component and posterior measures for the population update. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace SeparatedGMM.PhysicalPopulation

variable {d k : ℕ}

def component (p : Parameters k d) (i : Fin k) : Measure (Point d) :=
  Measure.pi (fun j => gaussianReal (p.center i j) (p.scale i ^ 2))

def density (p : Parameters k d) (i : Fin k) :=
  GaussianOverlap.productPDF (p.center i) (p.scale i ^ 2)

def joint (p : Parameters k d) (i : Fin k) (x : Point d) :=
  (p.weight i : ℝ) * density p i x

def pdf (p : Parameters k d) (x : Point d) := ∑ i, joint p i x

def posterior (p : Parameters k d) (i : Fin k) (x : Point d) := joint p i x / pdf p x

theorem density_pos (p : Parameters k d) (i : Fin k) (x : Point d) : 0 < density p i x := by
  unfold density GaussianOverlap.productPDF
  exact Finset.prod_pos fun j _ => gaussianPDFReal_pos _ _ _ (pow_ne_zero _ (p.positive i).ne')

@[fun_prop] theorem measurable_density (p : Parameters k d) (i : Fin k) :
    Measurable (density p i) := by
  unfold density GaussianOverlap.productPDF
  exact Finset.measurable_prod _ fun j _ =>
    (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply j)

theorem joint_nn (p : Parameters k d) (i : Fin k) (x : Point d) : 0 ≤ joint p i x :=
  mul_nonneg (p.weight i).coe_nonneg (density_pos p i x).le

@[fun_prop] theorem measurable_joint (p : Parameters k d) (i : Fin k) :
    Measurable (joint p i) := by unfold joint; fun_prop

@[fun_prop] theorem measurable_pdf (p : Parameters k d) : Measurable (pdf p) := by
  unfold pdf; fun_prop

theorem pdf_pos (p : Parameters k d) (x : Point d) : 0 < pdf p x := by
  obtain ⟨i, _, hi⟩ := Finset.sum_pos_iff_of_nonneg
    (s := (Finset.univ : Finset (Fin k))) (f := p.weight) (fun i _ => zero_le _) |>.mp
      (show 0 < ∑ i, p.weight i by rw [p.total]; norm_num)
  apply Finset.sum_pos' (fun i _ => joint_nn p i x) ⟨i, Finset.mem_univ _, ?_⟩
  exact mul_pos (show 0 < (p.weight i : ℝ) from hi) (density_pos ..)

@[fun_prop] theorem measurable_posterior (p : Parameters k d) (i : Fin k) :
    Measurable (posterior p i) := (measurable_joint ..).div (measurable_pdf ..)

theorem sum_posterior (p : Parameters k d) (x : Point d) : ∑ i, posterior p i x = 1 := by
  simp only [posterior, ← Finset.sum_div]
  exact div_self (pdf_pos p x).ne'

theorem posterior_mem (p : Parameters k d) (i : Fin k) (x : Point d) :
    posterior p i x ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨div_nonneg (joint_nn ..) (pdf_pos p x).le, (div_le_one (pdf_pos p x)).mpr
    (Finset.single_le_sum (f := fun j => joint p j x) (fun j _ => joint_nn ..)
      (Finset.mem_univ i))⟩

theorem component_density (p : Parameters k d) (i : Fin k) :
    component p i = volume.withDensity (fun x => ENNReal.ofReal (density p i x)) := by
  unfold component
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← ofReal_integral_eq_lintegral_ofReal]
  · simp_rw [gaussianReal_apply_eq_integral _ (pow_ne_zero 2 (p.positive i).ne')]
    unfold density GaussianOverlap.productPDF
    change ENNReal.ofReal (∫ x, ∏ j, gaussianPDFReal _ _ (x j)
      ∂(Measure.pi (fun _ : Fin d => (volume : Measure ℝ))).restrict (Set.univ.pi s)) = _
    rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod,
      ENNReal.ofReal_prod_of_nonneg (fun j _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  · exact (Integrable.fintype_prod (fun j => integrable_gaussianPDFReal (p.center i j)
      (p.scale i^2))).restrict
  · exact ae_of_all _ fun x => (density_pos p i x).le

theorem law_density (p : Parameters k d) :
    p.law = volume.withDensity (fun x => ENNReal.ofReal (pdf p x)) := by
  ext s hs
  rw [withDensity_apply _ hs]
  simp_rw [pdf, ENNReal.ofReal_sum_of_nonneg (fun i _ => joint_nn p i _)]
  rw [lintegral_finset_sum _ (fun i _ => (measurable_joint p i).ennreal_ofReal)]
  unfold Parameters.law
  rw [Measure.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change ((p.weight i : ℝ≥0∞) • component p i) s = _
  rw [Measure.smul_apply, component_density, withDensity_apply _ hs]
  simp only [joint, ENNReal.ofReal_mul (p.weight i).coe_nonneg, ENNReal.ofReal_coe_nnreal,
    lintegral_const_mul'' _ (measurable_density p i).ennreal_ofReal.aemeasurable, smul_eq_mul]

theorem posterior_integral (p : Parameters k d) (i : Fin k) (f : Point d → ℝ) :
    (∫ x, posterior p i x * f x ∂p.law) = (p.weight i : ℝ) * ∫ x, f x ∂component p i := by
  rw [law_density, component_density,
    integral_withDensity_eq_integral_toReal_smul (measurable_pdf p).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _,
    integral_withDensity_eq_integral_toReal_smul (measurable_density p i).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (pdf_pos p x).le, ENNReal.toReal_ofReal (density_pos p i x).le]
  simp only [posterior, joint, smul_eq_mul]
  field_simp [(pdf_pos p x).ne']

/-- A componentwise bound in the population EM metric, in physical coordinates. -/
def InBasin (p q : Parameters k d) (D : ℝ) : Prop :=
  ∀ i, |(q.weight i : ℝ) - p.weight i| ≤ (p.weight i : ℝ)*D ∧
    Parameters.dist₂ (p.center i) (q.center i) ≤ (p.scale i : ℝ)*D ∧
    Real.sqrt d * |(q.scale i : ℝ)^2-(p.scale i : ℝ)^2| ≤ (p.scale i : ℝ)^2 * D

theorem ratio_moment (p q : Parameters k d) (i : Fin k) {D : ℝ}
    (hd : 1 ≤ d) (hD : D ≤ 1/2) (h : InBasin p q D) :
    let f (x : Point d) := (density p i x / density q i x)^(4/3:ℝ)
    0 < (∫ x, f x ∂component q i) ∧ (∫ x, f x ∂component q i) ≤ Real.exp (5/6) := by
  intro f
  let a := (p.scale i : ℝ)^2
  let b := (q.scale i : ℝ)^2
  let e := (b-a)/a
  let z := 1+(4/3)*e
  let B := ∑ j, (p.center i j-q.center i j)^2
  have hp : (0:ℝ) < p.scale i := p.positive i
  have hq : (0:ℝ) < q.scale i := q.positive i
  have ha : 0 < a := sq_pos_of_pos hp
  have hb : 0 < b := sq_pos_of_pos hq
  have r1 : 1 ≤ Real.sqrt d := (Real.le_sqrt (by norm_num) (by positivity)).2 (by exact_mod_cast (by simpa using hd : 1^2 ≤ d))
  have rs := Real.sq_sqrt (show (0:ℝ) ≤ d by positivity)
  have hvar : Real.sqrt d * |b-a| ≤ a*D := (h i).2.2
  have bound : Real.sqrt d * |e| ≤ D := by
    dsimp [e]; rw [abs_div, abs_of_pos ha, ← mul_div_assoc,div_le_iff₀ ha]; linarith
  have he : |e| ≤ 1/2 := by nlinarith [mul_le_mul_of_nonneg_right r1 (abs_nonneg e)]
  have hde : (d:ℝ)*e^2 ≤ 1/4 := by
    have hsq := sq_le_sq' (show -(1/2:ℝ) ≤ Real.sqrt d * |e| by linarith [mul_nonneg (Real.sqrt_nonneg (d:ℝ)) (abs_nonneg e)]) (bound.trans hD)
    rw [mul_pow, rs, sq_abs] at hsq; linarith
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hB : B / a ≤ 1/4 := by
    apply (div_le_iff₀ ha).mpr
    have hm : Real.sqrt B ≤ (p.scale i : ℝ)*D := (h i).2.1
    have hsq := sq_le_sq' (show -((p.scale i : ℝ)*(1/2)) ≤ Real.sqrt B by
      linarith [Real.sqrt_nonneg B]) (hm.trans (mul_le_mul_of_nonneg_left hD hp.le))
    rw [Real.sq_sqrt hB0] at hsq; dsimp [a]; linarith
  have he1 : 0 < 1+e := by linarith [(abs_le.mp he).1]
  have hz : 0 < z := by dsimp [z]; linarith [(abs_le.mp he).1]
  have be : b = a*(1+e) := by dsimp [e]; field_simp; ring
  have L : (4/3:ℝ)*b+(1-4/3)*a = a*z := by rw [be]; dsimp [z]; ring
  have hL : 0 < (4/3:ℝ)*b+(1-4/3)*a := L ▸ mul_pos ha hz
  have I := GaussianOverlap.product_power_integral (p.center i) (q.center i) (4/3:ℝ)
    (pow_pos (p.positive i) 2) (pow_pos (q.positive i) 2) (by simpa [a,b] using hL)
  change (∫ x, f x ∂component q i) = Real.exp ((Fintype.card (Fin d):ℝ) *
    (((1-4/3)*Real.log a+(4/3)*Real.log b-Real.log ((4/3)*b+(1-4/3)*a))/2) -
    ((4/3)*(1-4/3)/(2*((4/3)*b+(1-4/3)*a))) * B) at I
  rw [I]
  refine ⟨Real.exp_pos _, Real.exp_le_exp.mpr ?_⟩
  rw [Fintype.card_fin,L, show Real.log b = Real.log a + Real.log (1+e) by
    rw [be, Real.log_mul ha.ne' he1.ne'], Real.log_mul ha.ne' hz.ne']
  convert Population.renyi_log_moment (by positivity : (0:ℝ) ≤ d) he hde hB using 1
  change _ = (d:ℝ)/2 * ((4/3)*Real.log (1+e)-Real.log z) + _ / z
  field_simp [ha.ne',hz.ne']
  ring

/-- Pointwise scalar Jensen inequality for the ratio of the two actual mixture densities. -/
theorem ratio_jensen (p q : Parameters k d) (hq : ∀ i, 0 < q.weight i) (x : Point d) :
    (pdf p x / pdf q x)^(4/3:ℝ) ≤
      ∑ i, posterior q i x * (joint p i x / joint q i x)^(4/3:ℝ) := by
  have hj (i : Fin k) : 0 < joint q i x :=
    mul_pos (show (0:ℝ) < q.weight i from hq i) (density_pos q i x)
  have je := (convexOn_rpow (by norm_num : (1:ℝ) ≤ 4/3)).map_sum_le
    (fun i _ => (posterior_mem q i x).1) (sum_posterior q x)
    (p := fun i => joint p i x / joint q i x)
    (fun i _ => show 0 ≤ joint p i x / joint q i x from div_nonneg (joint_nn p i x) (hj i).le)
  simp only [smul_eq_mul] at je
  have cancel (i : Fin k) :
      posterior q i x * (joint p i x / joint q i x) = joint p i x / pdf q x := by
    unfold posterior; field_simp [(hj i).ne', (pdf_pos q x).ne']
  simpa only [cancel, ← Finset.sum_div, pdf] using je

/-- Uniform 4/3 moment under the physical candidate mixture. -/
theorem mixture_ratio_moment (p q : Parameters k d) {D : ℝ} (hd : 1 ≤ d)
    (hD : D ≤ 1/2) (h : InBasin p q D) (hp : ∀ i, 0 < p.weight i) :
    let f (x : Point d) := (pdf p x / pdf q x)^(4/3:ℝ)
    Integrable f q.law ∧
      (∫ x, f x ∂q.law) ≤ (2:ℝ)^(4/3:ℝ) * Real.exp (5/6) := by
  intro f
  let u : ℝ := 4/3
  let H (i : Fin k) (x : Point d) := posterior q i x * (joint p i x / joint q i x)^u
  let K := (2:ℝ)^u * Real.exp (5/6)
  have ph (i) : (0:ℝ) < p.weight i := hp i
  have low (i) : (p.weight i : ℝ) / 2 ≤ q.weight i := by
    linarith [(abs_le.mp (h i).1).1, mul_le_mul_of_nonneg_left hD (ph i).le]
  have qh (i) : (0:ℝ) < q.weight i := by linarith [low i, ph i]
  have ratio (i) : (p.weight i : ℝ)/(q.weight i : ℝ) ≤ 2 :=
    (div_le_iff₀ (qh i)).2 (by linarith [low i])
  have ih (i) : Integrable (H i) q.law ∧ (∫ x, H i x ∂q.law) ≤ (q.weight i : ℝ)*K := by
    have factor (x) : (joint p i x / joint q i x)^u =
        ((p.weight i : ℝ)/(q.weight i : ℝ))^u * (density p i x / density q i x)^u := by
      unfold joint
      rw [mul_div_mul_comm, Real.mul_rpow (div_pos (ph i) (qh i)).le
        (div_pos (density_pos ..) (density_pos ..)).le]
    have id : (∫ x, H i x ∂q.law) = (q.weight i : ℝ) *
        (((p.weight i : ℝ)/(q.weight i : ℝ))^u *
        ∫ x, (density p i x / density q i x)^u ∂component q i) := by
      unfold H
      rw [posterior_integral]; simp_rw [factor]; rw [integral_const_mul]
    have mom := ratio_moment p q i hd hD h
    rw [id]
    constructor
    · apply Integrable.of_integral_ne_zero
      rw [id]
      exact (mul_pos (qh i) (mul_pos (Real.rpow_pos_of_pos (div_pos (ph i) (qh i)) _) mom.1)).ne'
    · apply mul_le_mul_of_nonneg_left _ (qh i).le
      exact mul_le_mul (Real.rpow_le_rpow (div_pos (ph i) (qh i)).le (ratio i) (by norm_num [u]))
        mom.2 mom.1.le (by positivity)
  let G (x : Point d) := ∑ i, H i x
  have ig : Integrable G q.law := integrable_finset_sum _ (fun i _ => (ih i).1)
  have leG (x) : f x ≤ G x := ratio_jensen p q (fun i => qh i) x
  have nn (x) : 0 ≤ f x := (Real.rpow_pos_of_pos (div_pos (pdf_pos ..) (pdf_pos ..)) _).le
  have mf : Measurable f := by dsimp [f]; fun_prop
  have intf := ig.mono' mf.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (nn x)]; exact leG x)
  refine ⟨intf,(integral_mono intf ig leG).trans ?_⟩
  dsimp [G]
  rw [integral_finset_sum _ (fun i _ => (ih i).1)]
  calc
    _ ≤ ∑ i, (q.weight i : ℝ)*K := Finset.sum_le_sum fun i _ => (ih i).2
    _ = _ := by rw [← Finset.sum_mul, ← NNReal.coe_sum, q.total]; simp [K,u]

/-- Hellinger affinity of two posterior probabilities averaged under their mixture. -/
theorem posterior_affinity (p : Parameters k d) (i j : Fin k) :
    (∫ x, Real.sqrt (posterior p i x * posterior p j x) ∂p.law) =
    Real.sqrt ((p.weight i : ℝ)*p.weight j) *
      ((2*(p.scale i : ℝ)*p.scale j)/((p.scale i : ℝ)^2+(p.scale j : ℝ)^2))^((d:ℝ)/2) *
        Real.exp (-(∑ l, (p.center i l-p.center j l)^2) /
        (4*((p.scale i : ℝ)^2+(p.scale j : ℝ)^2))) := by
  rw [law_density, integral_withDensity_eq_integral_toReal_smul
    (measurable_pdf p).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have point (x : Point d) :
      (ENNReal.ofReal (pdf p x)).toReal • Real.sqrt (posterior p i x * posterior p j x) =
        Real.sqrt ((p.weight i : ℝ)*p.weight j) * Real.sqrt (density p i x * density p j x) := by
    rw [ENNReal.toReal_ofReal (pdf_pos p x).le, smul_eq_mul]
    unfold posterior
    rw [div_mul_div_comm, ← sq, Real.sqrt_div (mul_nonneg (joint_nn p i x) (joint_nn p j x)),
      Real.sqrt_sq (pdf_pos p x).le, ← mul_div_assoc, mul_div_cancel_left₀ _ (pdf_pos p x).ne']
    unfold joint
    rw [mul_mul_mul_comm, Real.sqrt_mul (by positivity)]
  simp_rw [point, integral_const_mul]
  have I := GaussianOverlap.hellinger_affinity (p.center i) (p.center j)
    (pow_pos (p.positive i) 2) (pow_pos (p.positive j) 2)
  change (∫ x, Real.sqrt (density p i x * density p j x)) = _ at I
  rw [I, Fintype.card_fin]
  simp only [NNReal.coe_pow,Real.sqrt_sq (p.scale i).coe_nonneg, Real.sqrt_sq (p.scale j).coe_nonneg,
    mul_assoc]

private theorem dist₂_eq (x y : Point d) : Parameters.dist₂ x y =
    dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y) := by
  rw [dist_eq_norm,←Real.sqrt_sq (norm_nonneg _),EuclideanSpace.norm_sq_eq]
  simp [Parameters.dist₂,Real.norm_eq_abs,sq_abs]

/-- Separation is preserved quantitatively along the local basin. This bound is under
the physical candidate mixture, and includes the posterior normalizing denominator. -/
theorem separated_affinity (p q : Parameters k d) {D : ℝ} {s R sep : ℕ}
    (hd : 1 ≤ d) (hs : 3 ≤ s) (hR : 1 ≤ R) (hc : 4 ≤ sep)
    (hp : p.Promised s R sep) (hD : D ≤ 1/2) (h : InBasin p q D)
    (i j : Fin k) (hne : i ≠ j) :
    (∫ x, Real.sqrt (posterior q i x * posterior q j x) ∂q.law) ≤
      ((s:ℝ)*R)^(-((sep:ℝ)^2)/48) := by
  let σ := max (p.scale i : ℝ) (p.scale j : ℝ)
  let Δ := Parameters.dist₂ (p.center i) (p.center j)
  let δ := Parameters.dist₂ (q.center i) (q.center j)
  let A := (q.scale i : ℝ)^2+(q.scale j : ℝ)^2
  let M := (s:ℝ)*R
  have m3 : 3 ≤ M := by dsimp [M]; exact_mod_cast (show 3 ≤ s*R by nlinarith)
  have mp : 0 < M := by linarith
  have r1 : 1 ≤ Real.sqrt d := (Real.le_sqrt (by norm_num) (by positivity)).2
    (by exact_mod_cast (by simpa using hd : 1^2 ≤ d))
  have si : (p.scale i : ℝ) ≤ σ := le_max_left _ _
  have sj : (p.scale j : ℝ) ≤ σ := le_max_right _ _
  have sp : 0 < σ := lt_of_lt_of_le (show (0:ℝ)<p.scale i from p.positive i) si
  have loglow : 1/2 ≤ Real.sqrt (Real.log M) := by
    have hi : M⁻¹ ≤ 1/2 := by rw [inv_eq_one_div, div_le_iff₀ mp]; linarith
    apply (Real.le_sqrt (by norm_num) (Real.log_nonneg (by linarith))).2
    linarith [Real.one_sub_inv_le_log_of_pos mp]
  have hsep : (sep:ℝ)*σ*Real.sqrt (Real.log M) ≤ Δ := hp.2.2 i j hne
  have cc : (4:ℝ) ≤ sep := by exact_mod_cast hc
  have sep2 : 2*σ ≤ Δ := by
    have e := mul_le_mul cc loglow (by norm_num) (by positivity : (0:ℝ)≤sep)
    nlinarith [mul_le_mul_of_nonneg_right e sp.le]
  have tri : Δ ≤ Parameters.dist₂ (p.center i) (q.center i) + δ +
      Parameters.dist₂ (p.center j) (q.center j) := by
    dsimp [Δ,δ]; simp only [dist₂_eq]
    rw [dist_comm (WithLp.toLp 2 (p.center j))]
    exact (dist_triangle _ _ _).trans (add_le_add_right (dist_triangle _ _ _) _)
  have clos (l : Fin k) : Parameters.dist₂ (p.center l) (q.center l) ≤ (p.scale l : ℝ)/2 := by
    exact ((h l).2.1.trans (mul_le_mul_of_nonneg_left hD (p.scale l).coe_nonneg)).trans_eq (by ring)
  have delta : (sep:ℝ)*σ*Real.sqrt (Real.log M) ≤ 2*δ := by
    linarith [clos i, clos j,si,sj]
  have sq (l : Fin k) : (q.scale l : ℝ)^2 ≤ (3/2)*(p.scale l : ℝ)^2 := by
    let z := (q.scale l : ℝ)^2-(p.scale l : ℝ)^2
    have v : Real.sqrt d * |z| ≤ (p.scale l : ℝ)^2*D := (h l).2.2
    have le := mul_le_mul_of_nonneg_right r1 (abs_nonneg z)
    have ub := mul_le_mul_of_nonneg_left hD (sq_nonneg (p.scale l : ℝ))
    dsimp [z] at *; linarith [le_abs_self ((q.scale l : ℝ)^2-(p.scale l : ℝ)^2)]
  have ub : A ≤ 3*σ^2 := by
    dsimp [A]; nlinarith [sq i,sq j, pow_le_pow_left₀ (p.scale i).coe_nonneg si 2,
      pow_le_pow_left₀ (p.scale j).coe_nonneg sj 2]
  have ai : (0:ℝ) < q.scale i := q.positive i
  have aj : (0:ℝ) < q.scale j := q.positive j
  have ap : 0 < A := by unfold A; positivity
  have one (l : Fin k) : (q.weight l : ℝ) ≤ 1 := by
    exact_mod_cast (q.total ▸ Finset.single_le_sum (f:=q.weight) (fun i _ => zero_le _)
      (Finset.mem_univ l) : q.weight l ≤ 1)
  have sqrtle : Real.sqrt ((q.weight i : ℝ)*q.weight j) ≤ 1 := by
    apply (Real.sqrt_le_iff).2; refine ⟨zero_le_one,?_⟩
    simpa using mul_le_mul (one i) (one j) (q.weight j).coe_nonneg zero_le_one
  have unle : ((2*(q.scale i : ℝ)*q.scale j)/A)^((d:ℝ)/2) ≤ 1 := by
    apply Real.rpow_le_one (by positivity) _ (by positivity)
    apply (div_le_one ap).2
    dsimp [A]; nlinarith [sq_nonneg ((q.scale i : ℝ)-q.scale j)]
  have pre : Real.sqrt ((q.weight i : ℝ)*q.weight j) *
      ((2*(q.scale i : ℝ)*q.scale j)/A)^((d:ℝ)/2) ≤ 1 := by
    simpa using mul_le_mul sqrtle unle (by positivity) zero_le_one
  rw [posterior_affinity]
  have d2 : ∑ l, (q.center i l-q.center j l)^2 = δ^2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun l _ => sq_nonneg _)).symm
  rw [d2]
  apply (mul_le_mul_of_nonneg_right pre (Real.exp_pos _).le).trans
  rw [one_mul, Real.rpow_def_of_pos mp, Real.exp_le_exp]
  change -δ^2 / (4*A) ≤ Real.log M * (-((sep:ℝ)^2)/48)
  rw [div_le_iff₀ (show 0 < 4*A by positivity)]
  have dsq := pow_le_pow_left₀ (show 0 ≤ (sep:ℝ)*σ*Real.sqrt (Real.log M) by positivity) delta 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (Real.log_nonneg (by linarith : 1 ≤ M))] at dsq
  nlinarith only [dsq, mul_le_mul_of_nonneg_left ub
    (mul_nonneg (sq_nonneg (sep:ℝ)) (Real.log_nonneg (by linarith : 1 ≤ M)))]

theorem posterior_lintegral (p : Parameters k d) (i : Fin k) {f : Point d → ℝ≥0∞}
    (mf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal (posterior p i x) * f x ∂p.law) =
      (p.weight i : ℝ≥0∞) * ∫⁻ x, f x ∂component p i := by
  rw [law_density, component_density, lintegral_withDensity_eq_lintegral_mul _
    (measurable_pdf p).ennreal_ofReal ((measurable_posterior p i).ennreal_ofReal.mul mf),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_density p i).ennreal_ofReal mf]
  simp only [Pi.mul_apply]
  rw [← lintegral_const_mul'' _ ((measurable_density p i).ennreal_ofReal.mul mf).aemeasurable]
  apply lintegral_congr
  intro x
  rw [← mul_assoc, ← ENNReal.ofReal_mul (pdf_pos p x).le]
  have eq : pdf p x * posterior p i x = (p.weight i : ℝ) * density p i x := by
    unfold posterior joint; field_simp [(pdf_pos p x).ne']
  rw [eq, ENNReal.ofReal_mul (p.weight i).coe_nonneg, ENNReal.ofReal_coe_nnreal,mul_assoc]

theorem change_lintegral (p q : Parameters k d) {f : Point d → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal (pdf p x / pdf q x) * f x ∂q.law) = ∫⁻ x, f x ∂p.law := by
  rw [law_density, law_density, lintegral_withDensity_eq_lintegral_mul _
    (measurable_pdf q).ennreal_ofReal (((measurable_pdf p).div (measurable_pdf q)).ennreal_ofReal.mul mf),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_pdf p).ennreal_ofReal mf]
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (pdf_pos q x).le]
  congr 2
  field_simp [(pdf_pos q x).ne']

/-- Local sixteenth moments and exponential pair separation bound a term of the
population posterior derivative under the true law. Both moments are under the
corresponding physical Gaussian components. -/
theorem pair_estimate (p q : Parameters k d) {D : ℝ} {s R sep : ℕ}
    (hd : 1 ≤ d) (hs : 3 ≤ s) (hR : 1 ≤ R) (hc : 4 ≤ sep)
    (hp : p.Promised s R sep) (hD : D ≤ 1/2) (h : InBasin p q D)
    (i j l : Fin k) (hne : i ≠ j) (hl : l = i ∨ l = j)
    {F S : Point d → ℝ} (mf : Measurable F) (ms : Measurable S)
    {U V : ℝ} (hF : Integrable (fun x => |F x|^16) (component q i))
    (bF : (∫ x, |F x|^16 ∂component q i) ≤ U)
    (hS : Integrable (fun x => |S x|^16) (component q l))
    (bS : (∫ x, |S x|^16 ∂component q l) ≤ V) :
    let G (x : Point d) := posterior q i x * posterior q j x * |F x| * |S x|
    let K := ((2:ℝ)^(4/3:ℝ) * Real.exp (5/6))^(3/4:ℝ)
    Integrable G p.law ∧ (∫ x, G x ∂p.law) ≤
      K * U^(1/16:ℝ) * V^(1/16:ℝ) * ((s:ℝ)*R)^(-((sep:ℝ)^2)/384) := by
  intro G K
  let W (a : Fin k) (x : Point d) := ENNReal.ofReal (posterior q a x)
  have wm (a) : Measurable (W a) := (measurable_posterior q a).ennreal_ofReal
  have w1 (a x) : W a x ≤ 1 := by simpa [W] using ENNReal.ofReal_le_ofReal (posterior_mem q a x).2
  have sp : (0:ℝ) < s := by exact_mod_cast (by omega : 0<s)
  have ratio := mixture_ratio_moment p q hd hD h (fun a =>
    (show (0:ℝ)<p.weight a from lt_of_lt_of_le (one_div_pos.mpr sp) (hp.1 a)))
  let r (x : Point d) := ENNReal.ofReal (pdf p x / pdf q x)
  have rm : Measurable r := ((measurable_pdf p).div (measurable_pdf q)).ennreal_ofReal
  have mabs {f : Point d → ℝ} (hf : Measurable f) : Measurable fun x => ENNReal.ofReal |f x| := hf.abs.ennreal_ofReal
  have est := Population.overlap_holder (Q:=q.law) rm.aemeasurable
    (mabs mf).aemeasurable (mabs ms).aemeasurable (wm i).aemeasurable (wm j).aemeasurable
    (wm l).aemeasurable (w1 i) (w1 j) (fun x => by
      rcases hl with hi|hj
      · simpa [hi] using mul_le_mul_left' (w1 j x) (W i x)
      · simpa [hj] using mul_le_mul_right' (w1 i x) (W j x))
  have re : (∫⁻ x, r x^(4/3:ℝ) ∂q.law) ≤ ENNReal.ofReal ((2:ℝ)^(4/3:ℝ)*Real.exp (5/6)) := by
    unfold r; simp_rw [ENNReal.ofReal_rpow_of_pos (div_pos (pdf_pos p _) (pdf_pos q _))]
    rw [← ofReal_integral_eq_lintegral_ofReal ratio.1 (ae_of_all _ fun _ => (Real.rpow_pos_of_pos
      (div_pos (pdf_pos p _) (pdf_pos q _)) _).le)]
    exact ENNReal.ofReal_le_ofReal ratio.2
  have localBound (a : Fin k) (f : Point d → ℝ) (m : Measurable f) {B : ℝ}
      (int : Integrable (fun x => |f x|^16) (component q a)) (ub : (∫ x, |f x|^16 ∂component q a) ≤ B) :
      (∫⁻ x, W a x * (ENNReal.ofReal |f x|)^(16:ℝ) ∂q.law) ≤ ENNReal.ofReal B := by
    unfold W
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0:ℝ)≤16),
      Real.rpow_ofNat]
    rw [posterior_lintegral q a ((m.abs.pow_const 16).ennreal_ofReal),
      ← ofReal_integral_eq_lintegral_ofReal int (ae_of_all _ fun _ => by positivity)]
    have one : (q.weight a : ℝ≥0∞) ≤ 1 := by exact_mod_cast
      (q.total ▸ Finset.single_le_sum (f:=q.weight) (fun i _ => zero_le _) (Finset.mem_univ a) : q.weight a ≤ 1)
    simpa using mul_le_mul' one (ENNReal.ofReal_le_ofReal ub)
  have ov : (∫⁻ x, (W i x * W j x)^(1/2:ℝ) ∂q.law) ≤
      ENNReal.ofReal (((s:ℝ)*R)^(-((sep:ℝ)^2)/48)) := by
    have eq (x : Point d) : (W i x * W j x)^(1/2:ℝ) = ENNReal.ofReal
        (Real.sqrt (posterior q i x * posterior q j x)) := by
      rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (posterior_mem q i x).1
        (posterior_mem q j x).1) (by norm_num : (0:ℝ)≤1/2), ENNReal.ofReal_mul (posterior_mem q i x).1]
    simp_rw [eq]
    have int : Integrable (fun x => Real.sqrt (posterior q i x * posterior q j x)) q.law := by
      apply (integrable_const (1:ℝ)).mono' (by fun_prop)
      apply ae_of_all; intro x
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
      apply (Real.sqrt_le_iff).mpr
      refine ⟨zero_le_one,?_⟩
      simpa using mul_le_mul (posterior_mem q i x).2 (posterior_mem q j x).2 (posterior_mem q j x).1 zero_le_one
    rw [← ofReal_integral_eq_lintegral_ofReal int (ae_of_all _ fun _ => Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (separated_affinity p q hd hs hR hc hp hD h i j hne)
  have bound := est.trans (mul_le_mul' (mul_le_mul' (mul_le_mul'
    (ENNReal.rpow_le_rpow re (by norm_num : (0:ℝ)≤3/4))
    (ENNReal.rpow_le_rpow (localBound i F mf hF bF) (by norm_num : (0:ℝ)≤1/16)))
    (ENNReal.rpow_le_rpow (localBound l S ms hS bS) (by norm_num : (0:ℝ)≤1/16)))
    (ENNReal.rpow_le_rpow ov (by norm_num : (0:ℝ)≤1/8)))
  have gn x : 0 ≤ G x := mul_nonneg (mul_nonneg (mul_nonneg (posterior_mem q i x).1
    (posterior_mem q j x).1) (abs_nonneg _)) (abs_nonneg _)
  have gm : Measurable G := by dsimp [G]; fun_prop
  have un : 0 ≤ U := (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) 16).trans bF
  have vn : 0 ≤ V := (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) 16).trans bS
  have kpos : 0 ≤ K := by dsimp [K]; positivity
  have mn : 0 < (s:ℝ)*R := mul_pos sp (by exact_mod_cast (by omega : 0<R))
  have K1 := Real.rpow_nonneg un (1/16)
  have K2 := Real.rpow_nonneg vn (1/16)
  have rewrite_bound : (∫⁻ x, ENNReal.ofReal (G x) ∂p.law) ≤
      ENNReal.ofReal (K * U^(1/16:ℝ) * V^(1/16:ℝ) * ((s:ℝ)*R)^(-((sep:ℝ)^2)/384)) := by
    rw [← change_lintegral p q gm.ennreal_ofReal]
    convert bound using 1
    · apply lintegral_congr; intro x
      simp only [G, W, r, mul_assoc, ENNReal.ofReal_mul (posterior_mem q i x).1,
        ENNReal.ofReal_mul (posterior_mem q j x).1, ENNReal.ofReal_mul (abs_nonneg _)]
    · dsimp [K] at kpos
      unfold K; rw [show -((sep:ℝ)^2)/384 = (-((sep:ℝ)^2)/48)*(1/8) by ring,
        Real.rpow_mul mn.le]
      simp only [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg kpos K1) K2),
        ENNReal.ofReal_mul (mul_nonneg kpos K1), ENNReal.ofReal_mul kpos,
        ENNReal.ofReal_rpow_of_nonneg un (by norm_num : (0:ℝ)≤1/16),
        ENNReal.ofReal_rpow_of_nonneg vn (by norm_num : (0:ℝ)≤1/16),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos mn _),
        ENNReal.ofReal_rpow_of_pos (show (0:ℝ) < 2^(4/3:ℝ)*Real.exp (5/6) by positivity)]
  have int : Integrable G p.law := ⟨gm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ gn)).2 (rewrite_bound.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal int (ae_of_all _ gn)] at rewrite_bound
  exact ⟨int,(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp rewrite_bound⟩

end SeparatedGMM.PhysicalPopulation
