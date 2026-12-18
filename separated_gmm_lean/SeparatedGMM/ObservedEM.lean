import SeparatedGMM.MachineOutput
import SeparatedGMM.Refinement
import SeparatedGMM.GaussianOverlap
import SeparatedGMM.Empirical

/-! The observed centered EM update, with a positive rational kernel and a guarded
spherical output. Its inputs are the old estimate and a batch of unlabeled points. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace SeparatedGMM.ObservedEM
variable {k d n : ℕ}

def z (q : Parameters k d) (i : Fin k) (x : Point d) (j : Fin d) : ℝ :=
  (x j - q.center i j) / (q.scale i : ℝ)

def radiusSq (q : Parameters k d) (i : Fin k) (x : Point d) : ℝ :=
  ∑ j, (z q i x j)^2

def kernel (H : ℕ) (u : ℝ) : ℝ := ((1 + u / ((2^H:ℕ):ℝ))⁻¹)^(2^H)

def prefactor (q : Parameters k d) (hmin : ℝ) (i : Fin k) : ℝ :=
  (q.weight i : ℝ) * (hmin/(q.scale i:ℝ))^d

def score (H : ℕ) (q : Parameters k d) (hmin : ℝ) (i : Fin k) (x : Point d) : ℝ :=
  prefactor q hmin i * kernel H (radiusSq q i x/2)

def exactScore (q : Parameters k d) (hmin : ℝ) (i : Fin k) (x : Point d) : ℝ :=
  prefactor q hmin i * Real.exp (-(radiusSq q i x/2))

def resp (H : ℕ) (q : Parameters k d) (hmin : ℝ) (i : Fin k) (x : Point d) : ℝ :=
  score H q hmin i x / ∑ j, score H q hmin j x

theorem radius_nonneg (q : Parameters k d) (i : Fin k) (x : Point d) :
    0 ≤ radiusSq q i x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem kernel_pos (H : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 < kernel H u := by
  unfold kernel; positivity

theorem exp_le_kernel (H : ℕ) {u : ℝ} (hu : 0 ≤ u) : Real.exp (-u) ≤ kernel H u := by
  let M := 2^H
  have mpos : 0 < (M : ℝ) := by dsimp [M]; positivity
  have pos : 0 < 1+u/(M:ℝ) := by positivity
  have h := inv_anti₀ pos (by linarith [Real.add_one_le_exp (u/(M:ℝ))] :
    1+u/(M:ℝ) ≤ Real.exp (u/(M:ℝ)))
  rw [← Real.exp_neg] at h
  have pow := pow_le_pow_left₀ (Real.exp_pos _).le h M
  rw [←Real.exp_nat_mul, show (M:ℝ) * -(u/(M:ℝ)) = -u by field_simp] at pow
  exact pow

theorem denominator_pos (H : ℕ) (q : Parameters k d) {hmin : ℝ} (hm : 0<hmin)
    (x : Point d) : 0 < ∑ j, score H q hmin j x := by
  have ex : ∃ j ∈ (Finset.univ : Finset (Fin k)), 0 < q.weight j :=
    (Finset.sum_pos_iff_of_nonneg (fun _ _ => zero_le _)).mp (by rw [q.total]; norm_num)
  obtain ⟨j,hj,w⟩ := ex
  have h (i : Fin k) : 0 < (hmin/(q.scale i:ℝ))^d :=
    pow_pos (div_pos hm (q.positive i)) _
  have kn (i : Fin k) := kernel_pos H (div_nonneg (radius_nonneg q i x) (show (0:ℝ)≤2 by norm_num))
  exact Finset.sum_pos' (fun i _ => mul_nonneg (mul_nonneg (q.weight i).coe_nonneg
    (h i).le) (kn i).le) ⟨j,hj,mul_pos (mul_pos (show 0<(q.weight j:ℝ) from w) (h j)) (kn j)⟩

theorem sum_resp (H : ℕ) (q : Parameters k d) {hmin : ℝ} (hm : 0<hmin)
    (x : Point d) : ∑ j, resp H q hmin j x = 1 := by
  simp only [resp, ←Finset.sum_div]
  exact div_self (denominator_pos H q hm x).ne'

theorem resp_nonneg (H : ℕ) (q : Parameters k d) {hmin : ℝ} (hm : 0<hmin)
    (i : Fin k) (x : Point d) : 0 ≤ resp H q hmin i x := by
  exact div_nonneg (mul_nonneg (mul_nonneg (q.weight i).coe_nonneg
    (pow_nonneg (div_nonneg hm.le (q.scale i).coe_nonneg) _))
    (kernel_pos H (div_nonneg (radius_nonneg q i x) (by norm_num))).le) (denominator_pos H q hm x).le

/-- Every coordinate of the centered sufficient statistics is evaluated on the same row. -/
def avg (f : Fin n → ℝ) : ℝ := (∑ j, f j) / n

structure Moments (k d : ℕ) where
  mass : Fin k → ℝ
  first : Fin k → Point d
  second : Fin k → ℝ

def moments (w : Fin k → Point d → ℝ) (q : Parameters k d) (t : Fin n → Point d) :
    Moments k d where
  mass i := avg fun j => w i (t j)
  first i a := avg fun j => w i (t j) * z q i (t j) a
  second i := avg fun j => w i (t j) * radiusSq q i (t j)

def location (q : Parameters k d) (m : Moments k d) (i : Fin k) (j : Fin d) : ℝ :=
  q.center i j + (q.scale i : ℝ) * (m.first i j / m.mass i)

def variance (q : Parameters k d) (m : Moments k d) (i : Fin k) : ℝ :=
  (q.scale i : ℝ)^2 / d *
    (m.second i / m.mass i - ∑ j, (m.first i j / m.mass i)^2)

theorem mass_total (H : ℕ) (q : Parameters k d) {hmin : ℝ} (hm : 0<hmin)
    (t : Fin n → Point d) (hn : 0<n) :
    ∑ i, (moments (resp H q hmin) q t).mass i = 1 := by
  simp only [moments,avg,←Finset.sum_div,Finset.sum_comm (s:=Finset.univ (α:=Fin k))
    (t:=Finset.univ (α:=Fin n)), sum_resp H q hm, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.mpr hn.ne')

def Accepted (q : Parameters k d) (m : Moments k d) : Prop :=
  (∀ i, 0 < m.mass i) ∧ ∀ i, 0 < variance q m i

/-- The guards are finite tests on the observations. On failure the update returns
the designated valid output. The sum of its weights is an exact arithmetic identity. -/
def update (hk : 0<k) (hn : 0<n) (H : ℕ) (q : Parameters k d) (hmin : ℝ)
    (hm : 0<hmin) (t : Fin n → Point d) : Parameters k d := by
  classical
  let m := moments (resp H q hmin) q t
  exact if h : Accepted q m then
    { weight := fun i => ⟨m.mass i,(h.1 i).le⟩
      center := location q m
      scale := fun i => ⟨Real.sqrt (variance q m i),Real.sqrt_nonneg _⟩
      total := by apply NNReal.eq; simpa only [NNReal.coe_sum,NNReal.coe_mk, NNReal.coe_one]
                    using mass_total H q hm t hn
      positive := fun i => Real.sqrt_pos.mpr (h.2 i) }
    else MachineOutput.fallbackParams k d hk

theorem accepted_fields (hk : 0<k) (hn : 0<n) (H : ℕ) (q : Parameters k d)
    {hmin : ℝ} (hm : 0<hmin) (t : Fin n → Point d)
    (h : Accepted q (moments (resp H q hmin) q t)) (i : Fin k) :
    let m := moments (resp H q hmin) q t
    let out := update hk hn H q hmin hm t
    (out.weight i:ℝ)=m.mass i ∧ out.center i=location q m i ∧
      (out.scale i:ℝ)^2=variance q m i := by
  simp [update,h, Real.sq_sqrt (h.2 i).le]

theorem fallback_fields (hk : 0<k) (hn : 0<n) (H : ℕ) (q : Parameters k d)
    {hmin : ℝ} (hm : 0<hmin) (t : Fin n → Point d)
    (h : ¬Accepted q (moments (resp H q hmin) q t)) :
    update hk hn H q hmin hm t = MachineOutput.fallbackParams k d hk := by
  simp [update, h]

theorem weighted_resp_precision (H : ℕ) (hh : 2≤H) (q : Parameters k d)
    {hmin ell eta : ℝ} (hm : 0<hmin) (hsmall : ∀ i, hmin ≤ q.scale i)
    (x : Point d) (i : Fin k) (hl : 0<ell) (he : 0≤eta)
    (hden : ell ≤ ∑ j,exactScore q hmin j x)
    (hH : 16*(k:ℝ)*(100/((2^H:ℕ):ℝ)) ≤ eta*ell^2) :
    (1+radiusSq q i x) * |resp H q hmin i x -
      exactScore q hmin i x / ∑ j,exactScore q hmin j x| ≤ eta := by
  let del := 100/((2^H:ℕ):ℝ)
  have dnn : 0 ≤ del := by dsimp [del]; positivity
  have wone (j : Fin k) : (q.weight j:ℝ) ≤ 1 := by
    exact_mod_cast (Finset.single_le_sum (f:=q.weight) (fun _ _ => zero_le _) (Finset.mem_univ j)).trans_eq q.total
  have pf (j : Fin k) : prefactor q hmin j ∈ Set.Icc (0:ℝ) (q.weight j:ℝ) := by
    have hp : (hmin/(q.scale j:ℝ))^d ≤ 1 := pow_le_one₀ (div_nonneg hm.le (q.scale j).coe_nonneg)
      ((div_le_one (show (0:ℝ)<q.scale j from q.positive j)).mpr (hsmall j))
    exact ⟨mul_nonneg (q.weight j).coe_nonneg (pow_nonneg (div_nonneg hm.le (q.scale j).coe_nonneg) d),
      (mul_le_mul_of_nonneg_left hp (q.weight j).coe_nonneg).trans_eq (mul_one _)⟩
  have err (j : Fin k) : (1+radiusSq q j x)*|score H q hmin j x-exactScore q hmin j x| ≤ del := by
    have h := Refinement.dyadic_kernel_bound H hh (radiusSq q j x/2)
      (div_nonneg (radius_nonneg ..) (by norm_num))
    rw [show 2*(radiusSq q j x/2)=radiusSq q j x by ring] at h
    rw [score,exactScore,←mul_sub,abs_mul,abs_of_nonneg (pf j).1,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left h (pf j).1).trans
      ((mul_le_mul_of_nonneg_right ((pf j).2.trans (wone j)) dnn).trans_eq (one_mul _))
  have leqs (j : Fin k) : exactScore q hmin j x ≤ score H q hmin j x :=
    mul_le_mul_of_nonneg_left (exp_le_kernel H (div_nonneg (radius_nonneg ..) (by norm_num))) (pf j).1
  have oneZ : (∑ j,exactScore q hmin j x) ≤ 1 := by
    have one : (∑ j, (q.weight j:ℝ))=1 := by exact_mod_cast q.total
    rw [←one]
    apply Finset.sum_le_sum; intro j _
    have h := (Real.exp_le_one_iff.mpr (by linarith [radius_nonneg q j x] : -(radiusSq q j x/2) ≤ 0))
    exact ((mul_le_mul_of_nonneg_left h (pf j).1).trans_eq (mul_one _)).trans (pf j).2
  have normsum : |(∑ j,exactScore q hmin j x) - ∑ j,score H q hmin j x| ≤ (k:ℝ)*del := by
    rw [←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Fin k, del := by
        apply Finset.sum_le_sum; intro j _
        rw [abs_sub_comm]
        exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith [radius_nonneg q j x] :
          1 ≤ 1+radiusSq q j x)).trans (err j)
      _ = _ := by simp
  have weighted : (1+radiusSq q i x)*|exactScore q hmin i x| ≤ 2 := by
    rw [exactScore,abs_of_nonneg (mul_nonneg (pf i).1 (Real.exp_pos _).le),mul_left_comm,Real.exp_neg,
      ←div_eq_mul_inv]
    have u := Real.add_one_le_exp (radiusSq q i x/2)
    have h : (1+radiusSq q i x) / Real.exp (radiusSq q i x/2) ≤ 2 :=
      (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left h (pf i).1).trans (by linarith [(pf i).2,wone i])
  exact Refinement.responsibility_precision hl hden
    ((by linarith : ell/2 ≤ ell).trans (hden.trans (Finset.sum_le_sum (fun j _ => leqs j))))
    oneZ (by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)) dnn he
    (by linarith [radius_nonneg q i x]) (err i) weighted normsum hH

/-- The scaled exact scores equal the physical Gaussian product density times a
factor shared by every component. -/
theorem exactScore_density (q : Parameters k d) (hmin : ℝ) (i : Fin k) (x : Point d) :
    exactScore q hmin i x = (hmin * Real.sqrt (2*Real.pi))^d *
      ((q.weight i:ℝ) * GaussianOverlap.productPDF (q.center i) (q.scale i^2) x) := by
  let s : ℝ := q.scale i
  have sp : 0<s := q.positive i
  have P : 0 < Real.sqrt (2*Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have den : Real.sqrt (2*Real.pi*s^2) = Real.sqrt (2*Real.pi) * s := by
    rw [Real.sqrt_mul (by positivity),Real.sqrt_sq sp.le]
  have eq (j : Fin d) : gaussianPDFReal (q.center i j) (q.scale i^2) (x j) =
      (Real.sqrt (2*Real.pi)*s)⁻¹ * Real.exp (-(z q i x j)^2/2) := by
    unfold gaussianPDFReal
    simp only [NNReal.coe_pow]
    change (Real.sqrt (2*Real.pi*s^2))⁻¹ * _ = _
    rw [den]
    congr 2
    unfold z
    change -(x j-q.center i j)^2/(2*s^2) = -((x j-q.center i j)/s)^2/2
    field_simp
  unfold GaussianOverlap.productPDF
  simp_rw [eq]
  rw [Finset.prod_mul_distrib,←Real.exp_sum,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have es : (∑ j, -(z q i x j)^2/2) = -(radiusSq q i x/2) := by
    simp [radiusSq,←Finset.sum_div,Finset.sum_neg_distrib,neg_div]
  rw [es,exactScore,prefactor]
  change (q.weight i:ℝ)*(hmin/s)^d*_ = _
  rw [mul_pow,inv_pow,mul_pow,div_pow]
  field_simp

end SeparatedGMM.ObservedEM
