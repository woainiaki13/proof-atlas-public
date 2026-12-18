import SeparatedGMM.PhysicalEMPath

/-! Endpoint moment estimates for the physical population EM update. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace SeparatedGMM.PhysicalPopulation

variable {k d : ℕ}

private theorem parameter_eq (p q : Parameters k d)
    (hw : ∀ i, (p.weight i : ℝ)=q.weight i) (hm : ∀ i j, p.center i j=q.center i j)
    (hv : ∀ i, (p.scale i : ℝ)^2=(q.scale i : ℝ)^2) : p=q := by
  have a : p.weight=q.weight := funext fun i => NNReal.eq (hw i)
  have b : p.center=q.center := funext fun i => funext (hm i)
  have c : p.scale=q.scale := funext fun i => NNReal.eq ((sq_eq_sq₀ (p.scale i).coe_nonneg
    (q.scale i).coe_nonneg).mp (hv i))
  cases p; cases q; congr

private theorem snapshot_zero (p q : Parameters k d) (ht) : snapshot p q 0 ht = p := by
  apply parameter_eq <;> simp [EMPath.line,snapshot]

private theorem snapshot_one (p q : Parameters k d) (ht) : snapshot p q 1 ht = q := by
  apply parameter_eq <;> simp [EMPath.line,snapshot]

theorem basin_zero (p q : Parameters k d) (hd : 1 ≤ d) (h : InBasin p q 0) : q=p := by
  apply parameter_eq
  · intro i; apply sub_eq_zero.mp; simpa only [mul_zero,abs_nonpos_iff] using (h i).1
  · intro i j
    have hh := basin_center_sq p q h i
    have bound := Finset.single_le_sum (f:=fun j => (q.center i j-p.center i j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ j)
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at hh
    nlinarith [sq_nonneg (q.center i j-p.center i j)]
  · intro i
    have z := (h i).2.2
    have dp := Real.sqrt_pos.mpr (by exact_mod_cast hd : (0:ℝ)<d)
    rw [mul_zero] at z
    apply sub_eq_zero.mp; apply abs_nonpos_iff.mp
    by_contra! pos
    linarith [mul_pos dp pos]

instance componentProbability (p : Parameters k d) (i : Fin k) :
    IsProbabilityMeasure (component p i) := by unfold component; infer_instance

private theorem component_coordinate (p : Parameters k d) (l : Fin k) (j : Fin d) :
    MemLp (fun x : Point d => x j) 2 (component p l) :=
  (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving (measurePreserving_eval _ j)

theorem weighted_integrable (p q : Parameters k d) (i : Fin k) {f : Point d → ℝ}
    (hf : Integrable f p.law) : Integrable (fun x => posterior q i x*f x) p.law :=
  hf.bdd_mul (measurable_posterior q i).aestronglyMeasurable ⟨1,fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (posterior_mem q i x).1]; exact (posterior_mem q i x).2⟩

theorem component_shift (p : Parameters k d) (i : Fin k) (j : Fin d) (b : ℝ) :
    MemLp (fun x : Point d => x j-b) 2 (component p i) :=
  (component_coordinate p i j).sub (memLp_const _)

theorem coordinate_integrable (p : Parameters k d) (j : Fin d) (a b : ℝ) :
    Integrable (fun x : Point d => (x j-b)/a) p.law := by
  apply integrable_finset_sum_measure.mpr
  intro l _
  exact (((component_shift p l j b).integrable (by norm_num)).div_const a).smul_measure (by simp)

theorem Test.integrable (T : Test d) (p : Parameters k d) (i : Fin k) :
    Integrable (T.value p i) p.law := by
  apply integrable_finset_sum_measure.mpr
  intro l _
  apply Integrable.smul_measure _ (by simp)
  change Integrable _ (component p l)
  cases T with
  | mass => exact integrable_const _
  | direction u hu =>
    apply Integrable.div_const
    exact integrable_finset_sum _ fun j _ =>
      ((component_shift p l j (p.center i j)).integrable (by norm_num)).const_mul _
  | radial =>
    apply Integrable.div_const
    apply Integrable.sub _ (integrable_const _)
    apply Integrable.div_const
    exact integrable_finset_sum _ fun j _ => (component_shift p l j (p.center i j)).integrable_sq

def Test.truth : Test d → ℝ
  | .mass => 1
  | .direction .. => 0
  | .radial => 0

theorem Test.fixed (T : Test d) (p : Parameters k d) (i : Fin k) :
    (∫ x, posterior p i x*T.value p i x ∂p.law) = (p.weight i : ℝ)*T.truth := by
  rw [posterior_integral]
  congr 1
  have linear (j : Fin d) : (∫ x : Point d, x j - p.center i j ∂component p i) = 0 := by
    unfold component; rw [integral_comp_eval (μ:=fun l => gaussianReal (p.center i l) (p.scale i^2)) (i:=j) (f:=fun y : ℝ => y-p.center i j) (by fun_prop),
      integral_sub (f:=fun x:ℝ => x) (g:=fun _ => p.center i j) ((memLp_id_gaussianReal' 2 (by norm_num)).integrable (by norm_num)) (integrable_const _)]
    simp
  have quadratic (j : Fin d) : (∫ x : Point d, (x j - p.center i j)^2 ∂component p i) = (p.scale i : ℝ)^2 := by
    unfold component
    rw [integral_comp_eval (μ:=fun l => gaussianReal (p.center i l) (p.scale i^2)) (i:=j) (f:=fun y : ℝ => (y-p.center i j)^2) (by fun_prop)]
    have V := variance_fun_id_gaussianReal (μ:=p.center i j) (v:=p.scale i^2)
    simpa only [variance_eq_integral (by fun_prop : AEMeasurable (fun x : ℝ => x)
      (gaussianReal (p.center i j) (p.scale i^2))),integral_id_gaussianReal,NNReal.coe_pow] using V
  cases T with
  | mass => simp [Test.value,Test.truth]
  | direction u hu =>
    simp only [Test.value,Test.truth,integral_div]
    rw [integral_finset_sum _ (fun j _ => ((component_shift p i j (p.center i j)).integrable
      (by norm_num)).const_mul (u j))]
    simp_rw [integral_const_mul,linear]; simp
  | radial =>
    simp only [Test.value,Test.truth,integral_div]
    have int := integrable_finset_sum Finset.univ fun j _ => (component_shift p i j (p.center i j)).integrable_sq
    rw [integral_sub (int.div_const _) (integrable_const _),integral_div,integral_finset_sum _
      (fun j _ => (component_shift p i j (p.center i j)).integrable_sq)]
    simp_rw [quadratic]
    simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, (p.positive i).ne']

theorem endpoint_bound (p q : Parameters k d) {D : ℝ} {s R sep : ℕ} (hd : 1 ≤ d)
    (hk : k ≤ s) (hs : 3 ≤ s) (hR : 1 ≤ R) (hc : separationConstant ≤ sep)
    (hp : p.Promised s R sep) (hD0 : 0 ≤ D) (hD : D ≤ 1/2) (h : InBasin p q D)
    (i : Fin k) (T : Test d) :
    |(∫ x, posterior q i x * T.value p i x ∂p.law) - (p.weight i : ℝ)*T.truth| ≤ (p.weight i : ℝ)*D/16 := by
  rcases eq_or_lt_of_le hD0 with dz|dp
  · subst D; rw [basin_zero p q hd h,T.fixed]; simp
  have sp : (0:ℝ)<s := by exact_mod_cast (by omega : 0<s)
  have pw (i) : 0 < p.weight i := show (0:ℝ) < p.weight i from (one_div_pos.mpr sp).trans_le (hp.1 i)
  have qw (j) : 0 < q.weight j := by
    change (0:ℝ)<q.weight j
    have π : (0:ℝ)<p.weight j := pw j
    linarith [(abs_le.mp (h j).1).1,mul_le_mul_of_nonneg_left hD π.le]
  let f (t : ℝ) (x : Point d) := T.value p i x * pathPosterior p q i t x
  let g (t : ℝ) (x : Point d) := T.value p i x * ∑ j, pathPosterior p q i t x * pathPosterior p q j t x *
    (pathScore p q i t x-pathScore p q j t x)
  have ml (j : Fin k) : Measurable (fun tx : ℝ × Point d => logMass p q j tx.2 tx.1) := by
    unfold logMass EMPath.logScore EMPath.sqResidual EMPath.line; fun_prop
  have mw (j : Fin k) : Measurable (fun tx : ℝ × Point d => pathPosterior p q j tx.1 tx.2) :=
    (ml j).exp.div (Finset.measurable_sum _ fun a _ => (ml a).exp)
  have ms (j : Fin k) : Measurable (fun tx : ℝ × Point d => pathScore p q j tx.1 tx.2) := by
    unfold pathScore EMPath.scoreDerivative EMPath.sqResidual EMPath.linearTerm EMPath.line; fun_prop
  have mg : Measurable (Function.uncurry g) :=
    ((T.measurable p i).comp measurable_snd).mul (Finset.measurable_sum _ fun j _ =>
      ((mw i).mul (mw j)).mul ((ms i).sub (ms j)))
  have eq0 (x) : f 0 x = posterior p i x * T.value p i x := by
    dsimp [f]; rw [pathPosterior_eq p q pw qw i (t:=0) (by constructor <;> norm_num),snapshot_zero,mul_comm]
  have eq1 (x) : f 1 x = posterior q i x * T.value p i x := by
    dsimp [f]; rw [pathPosterior_eq p q pw qw i (t:=1) (by constructor <;> norm_num),snapshot_one,mul_comm]
  have B := EMPath.integratePath p.law f g ((p.weight i : ℝ)*D/16) mg
    (fun x t ht => (path_derivative p q pw qw i x ht).const_mul (T.value p i x))
    (fun t ht => derivative_bound p q hd hk hs hR hc hp dp hD h i T ht)
  simp_rw [eq0,eq1] at B
  rwa [integral_sub (weighted_integrable p q i (T.integrable p i)) (weighted_integrable p p i (T.integrable p i)),
    T.fixed] at B

def mass (p q : Parameters k d) (i : Fin k) := ∫ x, posterior q i x ∂p.law

def first (p q : Parameters k d) (i : Fin k) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => ∫ x, posterior q i x*((x j-p.center i j)/(p.scale i:ℝ)) ∂p.law)

def radial (p q : Parameters k d) (i : Fin k) :=
  ∫ x, posterior q i x*((∑ j, (x j-p.center i j)^2)/(p.scale i:ℝ)^2-d)/Real.sqrt d ∂p.law

/-- The actual three endpoint moment errors. The first moment is controlled in Euclidean
norm with one dimension-free constant, and radial centering uses the true variance. -/
theorem true_moment_bounds (p q : Parameters k d) {D : ℝ} {s R sep : ℕ} (hd : 1 ≤ d)
    (hk : k ≤ s) (hs : 3 ≤ s) (hR : 1 ≤ R) (hc : separationConstant ≤ sep)
    (hp : p.Promised s R sep) (hD0 : 0 ≤ D) (hD : D ≤ 1/2) (h : InBasin p q D) (i : Fin k) :
    |mass p q i - p.weight i| ≤ (p.weight i : ℝ)*D/16 ∧
    ‖first p q i‖ ≤ (p.weight i : ℝ)*D/16 ∧
    |radial p q i| ≤ (p.weight i : ℝ)*D/16 := by
  have test := endpoint_bound p q hd hk hs hR hc hp hD0 hD h i
  refine ⟨by simpa [mass,Test.value,Test.truth] using test .mass, ?_, ?_⟩
  · let b := first p q i
    have r2 : (∑ j, (b j)^2) = ‖b‖^2 := by simp [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
    by_cases z : ‖b‖=0
    · change ‖b‖ ≤ _; rw [z]; positivity
    have bp : 0 < ‖b‖ := (norm_nonneg _).lt_of_ne' z
    let u (j : Fin d) := b j/‖b‖
    have unit : Pilot.lengthSq u ≤ 1 := by
      simp only [Pilot.lengthSq,u,div_pow,← Finset.sum_div,r2,div_self (pow_ne_zero 2 z),le_refl]
    have eq : (∫ x, posterior q i x*(Test.direction u unit).value p i x ∂p.law) = ‖b‖ := by
      let g (j : Fin d) (x : Point d) := posterior q i x*((x j-p.center i j)/(p.scale i:ℝ))
      have ig (j) : Integrable (g j) p.law :=
        weighted_integrable p q i (coordinate_integrable p j _ _)
      have point (x : Point d) : posterior q i x*(Test.direction u unit).value p i x = ∑ j, u j*g j x := by
        simp only [Test.value,Finset.sum_div,Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; dsimp [g]; ring
      simp_rw [point]
      rw [integral_finset_sum _ fun j _ => (ig j).const_mul (u j)]
      simp_rw [integral_const_mul]
      change ∑ j, (b j/‖b‖)*b j = ‖b‖
      simp_rw [div_mul_eq_mul_div,← sq, ← Finset.sum_div,r2]; field_simp
    simpa only [eq,Test.truth,mul_zero,sub_zero,abs_of_nonneg bp.le] using test (.direction u unit)
  · simpa only [Test.truth,mul_zero,sub_zero,Test.value,radial,mul_div_assoc] using test .radial

/-- Contraction of all three one-step population errors in true-centered normalized
coordinates. The variance subtracts the squared updated mean displacement. -/
theorem normalized_contraction (p q : Parameters k d) {D : ℝ} {s R sep : ℕ} (hd : 1 ≤ d)
    (hk : k ≤ s) (hs : 3 ≤ s) (hR : 1 ≤ R) (hc : separationConstant ≤ sep)
    (hp : p.Promised s R sep) (hD0 : 0 ≤ D) (hD : D ≤ 1/2) (h : InBasin p q D) (i : Fin k) :
    let a := mass p q i
    let b := first p q i
    let c := radial p q i
    0 < a ∧ |a-p.weight i|/(p.weight i : ℝ) ≤ D/4 ∧ ‖a⁻¹ • b‖ ≤ D/4 ∧
      |c/a-‖a⁻¹ • b‖^2/Real.sqrt d| ≤ D/4 := by
  have bounds := true_moment_bounds p q hd hk hs hR hc hp hD0 hD h i
  have sp : (0:ℝ)<s := by exact_mod_cast (by omega : 0<s)
  have r1 : 1 ≤ Real.sqrt d := (Real.le_sqrt (by norm_num) (by positivity)).2
    (by exact_mod_cast (by simpa using hd : 1^2 ≤ d))
  exact Population.moment_to_contraction ((one_div_pos.mpr sp).trans_le (hp.1 i)) hD0 hD r1
    bounds.1 bounds.2.1 bounds.2.2

end SeparatedGMM.PhysicalPopulation
