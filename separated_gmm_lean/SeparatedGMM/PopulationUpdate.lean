import SeparatedGMM.PopulationContraction

/-! The population update using the ordinary posterior-weighted mean and scatter. -/
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace SeparatedGMM.PhysicalPopulation

variable {k d : ℕ}

def updatedMean (p q : Parameters k d) (i : Fin k) (j : Fin d) :=
  (∫ x, posterior q i x*x j ∂p.law) / mass p q i

def updatedVariance (p q : Parameters k d) (i : Fin k) :=
  (∫ x, posterior q i x * ∑ j, (x j - updatedMean p q i j)^2 ∂p.law) /
    ((d:ℝ) * mass p q i)

theorem mass_sum (p q : Parameters k d) : ∑ i, mass p q i = 1 := by
  unfold mass
  have hi (i : Fin k) : Integrable (posterior q i) p.law := by
    simpa using weighted_integrable p q i (integrable_const (1:ℝ))
  rw [← integral_finset_sum _ (fun i _ => hi i)]; simp_rw [sum_posterior]; simp

theorem coordinate_square_integrable (p : Parameters k d) (j : Fin d) (c : ℝ) :
    Integrable (fun x : Point d => (x j - c)^2) p.law := by
  apply integrable_finset_sum_measure.mpr
  intro l _
  exact ((component_shift p l j c).integrable_sq).smul_measure (by simp)

theorem mean_formula (p q : Parameters k d) (i : Fin k) (ha : mass p q i ≠ 0) (j : Fin d) :
    updatedMean p q i j = p.center i j + (p.scale i : ℝ)*((first p q i) j / mass p q i) := by
  let w := posterior q i
  let μ := p.center i j
  let σ := (p.scale i : ℝ)
  have sp : σ ≠ 0 := (show 0<σ from p.positive i).ne'
  let z (x : Point d) := (x j-μ)/σ
  have wz : Integrable (fun x => w x*z x) p.law :=
    weighted_integrable p q i (coordinate_integrable p j σ μ)
  have wi : Integrable w p.law := by
    simpa [w] using weighted_integrable p q i (integrable_const (1:ℝ))
  have eq (x : Point d) : w x*x j = μ*w x + σ*(w x*z x) := by dsimp [z]; field_simp [sp]; ring
  change (∫ x, w x*x j ∂p.law)/_ = μ+σ*((∫ x, w x*z x ∂p.law)/_)
  simp_rw [eq]
  rw [integral_add (wi.const_mul _) (wz.const_mul _),integral_const_mul,integral_const_mul]
  change (μ*mass p q i+_)/_ = _
  field_simp [ha]

theorem variance_formula (p q : Parameters k d) (i : Fin k) (hd : 1 ≤ d) (ha : mass p q i ≠ 0) :
    Real.sqrt (d:ℝ)*(updatedVariance p q i/(p.scale i : ℝ)^2-1) =
      radial p q i/mass p q i - ‖(mass p q i)⁻¹ • first p q i‖^2 / Real.sqrt d := by
  let a := mass p q i
  let σ := (p.scale i : ℝ)
  let r := Real.sqrt (d:ℝ)
  let w := posterior q i
  let z (x : Point d) (j : Fin d) := (x j-p.center i j)/σ
  let u (j : Fin d) := (first p q i) j/a
  let Z (x : Point d) := ∑ j, (z x j)^2
  let N := ∑ j, (u j)^2
  have sp : σ ≠ 0 := (show 0<σ from p.positive i).ne'
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have rp : r ≠ 0 := (Real.sqrt_pos.mpr dp).ne'
  have r2 : r^2 = d := Real.sq_sqrt dp.le
  have ap : a ≠ 0 := ha
  have wi : Integrable w p.law := by
    simpa [w] using weighted_integrable p q i (integrable_const (1:ℝ))
  have iz : Integrable (fun x => w x * Z x) p.law := by
    apply weighted_integrable; exact integrable_finset_sum _ fun j _ => by
      simp only [z,div_pow]; exact (coordinate_square_integrable p j _).div_const _
  have iz1 (j : Fin d) : Integrable (fun x => w x*z x j) p.law :=
    weighted_integrable p q i (coordinate_integrable p j _ _)
  have radialEq : radial p q i = ((∫ x, w x*Z x ∂p.law) - (d:ℝ)*a)/r := by
    have eq (x : Point d) : w x*((∑ j, (x j-p.center i j)^2)/σ^2-d)/r =
        (w x*Z x-(d:ℝ)*w x)/r := by
      simp only [Z,z,div_pow,←Finset.sum_div]; ring
    change (∫ x, w x*((∑ j, (x j-p.center i j)^2)/σ^2-d)/r ∂p.law) = _
    simp_rw [eq]; rw [integral_div, integral_sub iz (wi.const_mul _), integral_const_mul]; rfl
  have normEq : ‖(mass p q i)⁻¹ • first p q i‖^2=N := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [N,u,a,PiLp.smul_apply, smul_eq_mul,Real.norm_eq_abs,sq_abs,div_eq_inv_mul]
  have mean_displ (x : Point d) (j : Fin d) :
      x j - updatedMean p q i j = σ*(z x j-u j) := by
    rw [mean_formula p q i ha j]
    dsimp [σ,z,u,a]; field_simp [show (p.scale i : ℝ) ≠ 0 from sp]; ring
  let lin (x : Point d) := ∑ j, (2*u j)*(w x*z x j)
  have il : Integrable lin p.law := integrable_finset_sum _ (fun j _ => (iz1 j).const_mul _)
  have sumlin : (∫ x, lin x ∂p.law) = 2*a*N := by
    unfold lin
    rw [integral_finset_sum _ fun j _ => (iz1 j).const_mul _]
    simp_rw [integral_const_mul]
    unfold N; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
    change 2*u j*(first p q i j) = 2*a*(u j)^2
    dsimp [u]; field_simp [ap]
  have scatter (x : Point d) : w x*(∑ j, (x j-updatedMean p q i j)^2) =
      σ^2*((w x*Z x-lin x)+N*w x) := by
    simp only [mean_displ, Z, lin, N, Finset.mul_sum,Finset.sum_mul, ←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  have VI : updatedVariance p q i = σ^2*((∫ x, w x*Z x ∂p.law)-a*N)/((d:ℝ)*a) := by
    change (∫ x, w x*(∑ j, (x j-updatedMean p q i j)^2) ∂p.law)/_ = _
    simp_rw [scatter]; rw [integral_const_mul,integral_add (f:=fun x => w x*Z x-lin x) (g:=fun x => N*w x) (iz.sub il) (wi.const_mul _),
      integral_sub iz il, sumlin, integral_const_mul]
    change σ^2*((_-(2*a*N))+N*a)/_ = _; ring
  rw [VI,radialEq,normEq]
  change r*(σ^2*((∫ x,w x*Z x ∂p.law)-a*N)/((d:ℝ)*a)/σ^2-1) =
    (((∫ x,w x*Z x ∂p.law)-(d:ℝ)*a)/r)/a-N/r
  field_simp [dp.ne',rp,sp,ap]; rw [←r2]; ring

/-- All three physically computed population EM parameters obey the local contraction.
The updated variances and weights are strictly positive and the weights sum to one. -/
theorem population_update (p q : Parameters k d) {D : ℝ} {s R sep : ℕ} (hd : 1 ≤ d)
    (hk : k ≤ s) (hs : 3 ≤ s) (hR : 1 ≤ R) (hc : separationConstant ≤ sep)
    (hp : p.Promised s R sep) (hD0 : 0 ≤ D) (hD : D ≤ 1/2) (h : InBasin p q D) :
    (∑ i, mass p q i) = 1 ∧ ∀ i, 0 < mass p q i ∧ 0 < updatedVariance p q i ∧
      |mass p q i - p.weight i| ≤ (p.weight i : ℝ)*(D/4) ∧
      Parameters.dist₂ (p.center i) (updatedMean p q i) ≤ (p.scale i : ℝ)*(D/4) ∧
      Real.sqrt d * |updatedVariance p q i-(p.scale i : ℝ)^2| ≤ (p.scale i : ℝ)^2*(D/4) := by
  refine ⟨mass_sum ..,fun i => ?_⟩
  have H := normalized_contraction p q hd hk hs hR hc hp hD0 hD h i
  obtain ⟨ap,w,m,v⟩ := H
  have si : (0:ℝ)<s := by exact_mod_cast (by omega : 0<s)
  have wp := (one_div_pos.mpr si).trans_le (hp.1 i)
  have sp : (0:ℝ)<p.scale i := p.positive i
  have s2 := sq_pos_of_pos sp
  have r1 : 1 ≤ Real.sqrt d := (Real.le_sqrt (by norm_num) (by positivity)).2
    (by exact_mod_cast (by simpa using hd : 1^2 ≤ d))
  have ve : Real.sqrt d * |updatedVariance p q i-(p.scale i : ℝ)^2| ≤ (p.scale i : ℝ)^2*(D/4) := by
    rw [← variance_formula p q i hd ap.ne', abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
      show updatedVariance p q i/(p.scale i : ℝ)^2-1 =
        (updatedVariance p q i-(p.scale i : ℝ)^2)/(p.scale i : ℝ)^2 by field_simp [s2.ne'],
      abs_div,abs_of_pos s2,←mul_div_assoc,div_le_iff₀ s2] at v
    linarith
  have vp : 0 < updatedVariance p q i := by
    have sm := mul_le_mul_of_nonneg_left (show D/4 ≤ 1/2 by linarith) s2.le
    have le := mul_le_mul_of_nonneg_right r1 (abs_nonneg (updatedVariance p q i-(p.scale i : ℝ)^2))
    linarith [neg_abs_le (updatedVariance p q i-(p.scale i : ℝ)^2)]
  refine ⟨ap,vp,((div_le_iff₀ wp).mp w).trans_eq (mul_comm _ _),?_,ve⟩
  have eq : Parameters.dist₂ (p.center i) (updatedMean p q i) =
      (p.scale i : ℝ)*‖(mass p q i)⁻¹ • first p q i‖ := by
    rw [←Real.sqrt_sq (norm_nonneg ((mass p q i)⁻¹ • first p q i)), EuclideanSpace.norm_sq_eq,
      ←Real.sqrt_sq sp.le, ←Real.sqrt_mul (sq_nonneg _)]
    unfold Parameters.dist₂
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    simp [mean_formula p q i ap.ne' j,Real.norm_eq_abs,sq_abs,div_eq_inv_mul,mul_pow]
  rw [eq]; exact mul_le_mul_of_nonneg_left m sp.le

/-- The exact positive physical population EM output is a valid parameter record and
lies in the contracted basin for one universal natural separation constant. -/
theorem population_step (p q : Parameters k d) {D : ℝ} {s R sep : ℕ} (hd : 1 ≤ d)
    (hk : k ≤ s) (hs : 3 ≤ s) (hR : 1 ≤ R) (hc : separationConstant ≤ sep)
    (hp : p.Promised s R sep) (hD0 : 0 ≤ D) (hD : D ≤ 1/2) (h : InBasin p q D) :
    ∃ out : Parameters k d, InBasin p out (D/4) ∧ ∀ i,
      (out.weight i : ℝ) = mass p q i ∧ out.center i = updatedMean p q i ∧
      (out.scale i : ℝ)^2 = updatedVariance p q i ∧ 0 < out.weight i := by
  obtain ⟨ht,hi⟩ := population_update p q hd hk hs hR hc hp hD0 hD h
  let out : Parameters k d := {
    weight := fun i => ⟨mass p q i,(hi i).1.le⟩
    center := updatedMean p q
    scale := fun i => ⟨Real.sqrt (updatedVariance p q i),Real.sqrt_nonneg _⟩
    total := by apply NNReal.eq; simpa using ht
    positive := fun i => Real.sqrt_pos.mpr (hi i).2.1 }
  have var (i) : (out.scale i : ℝ)^2 = updatedVariance p q i := Real.sq_sqrt (hi i).2.1.le
  refine ⟨out,fun i => ⟨(hi i).2.2.1,(hi i).2.2.2.1,?_⟩,fun i => ⟨rfl,rfl,var i,(hi i).1⟩⟩
  rw [var]; exact (hi i).2.2.2.2

end SeparatedGMM.PhysicalPopulation
