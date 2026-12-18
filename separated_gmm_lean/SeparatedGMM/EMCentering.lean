import SeparatedGMM.EMSampling

/-! Centering identities for the observed finite sums, and the conversion of
true-centered empirical moments to the physical parameter metric. -/
noncomputable section
open MeasureTheory
namespace SeparatedGMM.EMCentering
open ObservedEM PhysicalPopulation EMSampling
variable {k d n : ℕ}

theorem avg_const_mul (a : ℝ) (f : Fin n → ℝ) :
    avg (fun j => a*f j)=a*avg f := by simp [avg,←Finset.mul_sum]; ring

theorem avg_sub (f g : Fin n → ℝ) :
    avg (fun j => f j-g j)=avg f-avg g := by simp [avg,Finset.sum_sub_distrib,sub_div]

theorem avg_add (f g : Fin n → ℝ) :
    avg (fun j => f j+g j)=avg f+avg g := by simp [avg,Finset.sum_add_distrib,add_div]

theorem avg_sum {d : ℕ} (f : Fin d → Fin n → ℝ) :
    avg (fun j => ∑ u,f u j)=∑ u,avg (f u) := by
  unfold avg; rw [Finset.sum_comm,Finset.sum_div]

section
variable (w : Fin k → Point d → ℝ) (t : Fin n → Point d) (i : Fin k)

def A := avg fun j => w i (t j)
def B (l : Fin d) := avg fun j => w i (t j)*t j l
def C (l : Fin d) := avg fun j => w i (t j)*(t j l)^2

theorem first_centered (q : Parameters k d) (l : Fin d) :
    (moments w q t).first i l =
      ((B w t i l) - q.center i l*A w t i) / (q.scale i:ℝ) := by
  change avg _ = _
  unfold A B
  rw [div_eq_inv_mul,←avg_const_mul,←avg_sub,←avg_const_mul]
  apply congrArg avg; funext j; unfold z; ring

theorem second_centered (q : Parameters k d) :
    (moments w q t).second i =
    ∑ l, (C w t i l - 2*q.center i l*B w t i l + (q.center i l)^2*A w t i) /
      (q.scale i:ℝ)^2 := by
  change avg _ = _
  have eq (j : Fin n) : w i (t j) * radiusSq q i (t j) =
    ∑ l, w i (t j)*(z q i (t j) l)^2 := by simp [radiusSq,Finset.mul_sum]
  simp_rw [eq]
  rw [avg_sum]
  apply Finset.sum_congr rfl; intro l _
  unfold A B C
  rw [div_eq_inv_mul,←avg_const_mul,←avg_const_mul,←avg_sub,←avg_add,←avg_const_mul]
  apply congrArg avg; funext j; unfold z; ring

theorem location_raw (q : Parameters k d) (hA : A w t i≠0) (l : Fin d) :
    location q (moments w q t) i l = B w t i l / A w t i := by
  unfold location
  rw [first_centered]
  change _+_*((_/_)/A w t i)=_
  field_simp [hA,(show (0:ℝ)<q.scale i from q.positive i).ne']
  ring

theorem variance_raw (q : Parameters k d) (hA : A w t i≠0) :
    variance q (moments w q t) i =
      (∑ l,(C w t i l/A w t i-(B w t i l/A w t i)^2))/d := by
  unfold variance
  rw [second_centered,Finset.sum_div,←Finset.sum_sub_distrib]
  rw [show ∀ f : Fin d → ℝ, (q.scale i:ℝ)^2/(d:ℝ)*(∑ j,f j) =
    (∑ j,(q.scale i:ℝ)^2 * f j)/(d:ℝ) by intro f; rw [←Finset.mul_sum]; ring]
  congr 1
  apply Finset.sum_congr rfl; intro l _
  rw [first_centered]
  change _*(_/A w t i-(_/A w t i)^2)=_
  field_simp [hA,(show (0:ℝ)<q.scale i from q.positive i).ne']
  ring

end

def vec (x : Point d) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x

theorem vec_sq (x : Point d) : ‖vec x‖^2 = ∑ j,(x j)^2 := by
  simp [EuclideanSpace.norm_sq_eq,vec,Real.norm_eq_abs]

theorem dist_eq (x y : Point d) : Parameters.dist₂ x y = ‖vec (fun j => y j-x j)‖ := by
  rw [←Real.sqrt_sq (norm_nonneg _),vec_sq,Parameters.dist₂]
  congr 1; apply Finset.sum_congr rfl; intro j _; ring

theorem dist_location (p : Parameters k d) (m : Moments k d) (i : Fin k) :
    Parameters.dist₂ (p.center i) (location p m i) =
      (p.scale i:ℝ)*‖(m.mass i)⁻¹ • vec (m.first i)‖ := by
  rw [dist_eq,show (p.scale i:ℝ)*‖(m.mass i)⁻¹ • vec (m.first i)‖ =
    ‖(p.scale i:ℝ) • ((m.mass i)⁻¹ • vec (m.first i))‖ by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (p.scale i).coe_nonneg]]
  apply congrArg norm
  ext j; change p.center i j + _ * (_ / _) - p.center i j = (p.scale i:ℝ) * ((m.mass i)⁻¹ * m.first i j); ring

def radial (m : Moments k d) (i : Fin k) := (m.second i - d*m.mass i)/Real.sqrt d

theorem variance_identity (p : Parameters k d) (m : Moments k d) (i : Fin k)
    (hd : 1≤d) (hm : m.mass i≠0) :
    Real.sqrt d * (variance p m i - (p.scale i:ℝ)^2) =
    (p.scale i:ℝ)^2 * (radial m i / m.mass i -
      ‖(m.mass i)⁻¹ • vec (m.first i)‖^2/Real.sqrt d) := by
  have dp : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have ds := Real.sq_sqrt dp.le
  have sq : ‖(m.mass i)⁻¹ • vec (m.first i)‖^2 =
      ∑ j,(m.first i j / m.mass i)^2 := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,vec_sq,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [sq]; unfold radial variance
  field_simp [hm,dp.ne',(Real.sqrt_pos.mpr dp).ne']
  rw [ds]; ring

/-- Actual observed moments can be assessed about the true centers, while the learner
computes its update about the input centers. Both expressions are identical finite sums. -/
theorem basin_of_moments (p q : Parameters k d) (hk : 0<k) (hd : 1≤d) (hn : 0<n)
    (H : ℕ) {hmin : ℝ} (hh : 0<hmin) (t : Fin n → Point d) {E : ℝ}
    (hE : 0≤E) (hsmall : E≤1/2) (pw : ∀ i, 0 < p.weight i)
    (h : ∀ i, let m := moments (resp H q hmin) p t
      |m.mass i-(p.weight i:ℝ)| ≤ (p.weight i:ℝ)*E/16 ∧
      ‖vec (m.first i)‖ ≤ (p.weight i:ℝ)*E/16 ∧
      |radial m i| ≤ (p.weight i:ℝ)*E/16) :
    InBasin p (update hk hn H q hmin hh t) (E/4) := by
  let w := resp H q hmin
  let m := moments w p t
  let m' := moments w q t
  have sr : 1≤Real.sqrt d := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by exact_mod_cast (by simpa using hd : 1^2≤d))
  have data (i : Fin k) := Population.moment_to_contraction (b:=vec (m.first i))
    (c:=radial m i) (a:=m.mass i) (π:=(p.weight i:ℝ)) (r:=Real.sqrt d)
    (show (0:ℝ)<p.weight i from pw i) hE hsmall sr (h i).1 (h i).2.1 (h i).2.2
  have sameLoc (i : Fin k) : location q m' i = location p m i := by
    funext j
    exact (location_raw w t i q (data i).1.ne' j).trans (location_raw w t i p (data i).1.ne' j).symm
  have sameVar (i : Fin k) : variance q m' i = variance p m i :=
    (variance_raw w t i q (data i).1.ne').trans (variance_raw w t i p (data i).1.ne').symm
  have varErr (i : Fin k) : Real.sqrt d * |variance q m' i - (p.scale i:ℝ)^2| ≤
      (p.scale i:ℝ)^2*(E/4) := by
    rw [sameVar,←abs_of_nonneg (Real.sqrt_nonneg (d:ℝ)),←abs_mul,
      variance_identity p m i hd (data i).1.ne',abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (data i).2.2.2 (sq_nonneg _)
  have accept : Accepted q m' := by
    refine ⟨fun i => (data i).1,fun i => ?_⟩
    have err := (le_mul_of_one_le_left (abs_nonneg _) sr).trans (varErr i)
    have small := mul_le_mul_of_nonneg_left (show E/4 ≤ 1/2 by linarith) (sq_nonneg (p.scale i:ℝ))
    nlinarith [(abs_le.mp err).1,sq_pos_of_pos (show (0:ℝ)<p.scale i from p.positive i)]
  intro i
  obtain ⟨weight,center,v⟩ := accepted_fields hk hn H q hh t accept i
  rw [weight,center,v]
  change |m.mass i-(p.weight i:ℝ)| ≤ _ ∧ Parameters.dist₂ _ (location q m' i) ≤ _ ∧ _
  rw [sameLoc,dist_location]
  exact ⟨((div_le_iff₀ (show (0:ℝ)<p.weight i from pw i)).mp (data i).2.1).trans_eq (mul_comm _ _),
    mul_le_mul_of_nonneg_left (data i).2.2.1 (p.scale i).coe_nonneg,varErr i⟩

end SeparatedGMM.EMCentering
