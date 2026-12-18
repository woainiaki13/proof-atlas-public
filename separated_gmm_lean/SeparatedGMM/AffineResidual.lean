import SeparatedGMM.AffineSketch

/-! Residuals for every original component of the returned Gram-Schmidt frame.
The lower frequency bound is used individually, so rare groups are included. -/
noncomputable section
open Matrix InnerProductSpace Submodule Set
open scoped Matrix
namespace SeparatedGMM.AffineFit

variable {ι : Type*} [Fintype ι]

def liftVec (x : ι → ℝ) : E ι := WithLp.toLp 2 x
def fittedSpace {p : ℕ} (A : Matrix ι (Fin p) ℝ) : Submodule ℝ (E ι) :=
  Submodule.span ℝ (range (fun i => liftVec (fittedRows A i)))

theorem inner_dot (x y : E ι) : inner ℝ x y = (WithLp.ofLp x) ⬝ᵥ (WithLp.ofLp y) := by
  simp [PiLp.inner_apply,dotProduct,mul_comm]

theorem coord_energy (v : E ι) : PowerSketch.energy (WithLp.ofLp v)=‖v‖^2 := by
  rw [energy_dot,←inner_dot,real_inner_self_eq_norm_sq]

theorem kernel_of_perp {p : ℕ} (A : Matrix ι (Fin p) ℝ) (x : E ι) (hx : x ∈ (fittedSpace A)ᗮ) :
    WithLp.ofLp x ᵥ* A = 0 := by
  have h : x ∈ (Submodule.span ℝ (range (sketchColumns A)))ᗮ := by
    rwa [← fittedSpan]
  funext i
  have hz := Submodule.inner_left_of_mem_orthogonal (K:=Submodule.span ℝ (range (sketchColumns A)))
    (Submodule.subset_span (Set.mem_range_self i)) h
  exact (inner_dot x (sketchColumns A i)).symm.trans hz

/-- Matrix multiplication by the rows and their transpose is the orthogonal
projection onto the actual Gram-Schmidt span. -/
theorem projectionFormula {p : ℕ} (A : Matrix ι (Fin p) ℝ) (h : LinearIndependent ℝ A.col)
    (x : ι → ℝ) :
    (fittedSpace A).starProjection (liftVec x) = liftVec ((fittedRows A)ᵀ *ᵥ (fittedRows A *ᵥ x)) := by
  classical
  let U := fittedRows A
  let y := Uᵀ *ᵥ (U *ᵥ x)
  have orth := fittedOrthogonal A h
  have Uy : U *ᵥ y = U *ᵥ x := by
    dsimp [y]; rw [Matrix.mulVec_mulVec,show U*Uᵀ=1 from orth,Matrix.one_mulVec]
  have comb : liftVec y = ∑ i, (U *ᵥ x) i • liftVec (U i) := by
    apply (WithLp.linearEquiv 2 ℝ (ι → ℝ)).injective
    simp only [map_sum,map_smul]
    ext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change ∑ a, U a j * (U *ᵥ x) a = ∑ a, (U *ᵥ x) a * U a j
    simp_rw [mul_comm]
  apply (fittedSpace A).eq_starProjection_of_mem_of_inner_eq_zero
  · change liftVec y ∈ fittedSpace A
    rw [comb]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i)))
  · let L := innerSL ℝ (liftVec x-liftVec y)
    have kernel : fittedSpace A ≤ LinearMap.ker L.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change inner ℝ (liftVec x-liftVec y) (liftVec (U i)) = 0
      rw [inner_sub_left,inner_dot,inner_dot]
      have e := congrFun Uy i
      change U i ⬝ᵥ y = U i ⬝ᵥ x at e
      change x ⬝ᵥ U i - y ⬝ᵥ U i = 0
      rw [dotProduct_comm x,dotProduct_comm y,e,sub_self]
    exact fun w hw => kernel hw

theorem tensor_unit_extend {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    {k : ℕ} (K : Submodule ℝ E') (w : Fin k → ℝ) (v : Fin k → E') (B : ℝ)
    (unit : ∀ z ∈ K, ‖z‖=1 → (∑ i, w i * (inner ℝ z (v i))^2) ≤ B) :
    ∀ z ∈ K, (∑ i, w i * (inner ℝ z (v i))^2) ≤ B*‖z‖^2 := by
  intro z hz
  by_cases h : z=0
  · simp [h]
  have hn := norm_pos_iff.mpr h
  let y := ‖z‖⁻¹ • z
  have hy : ‖y‖=1 := by simp [y,norm_smul,hn.ne']
  have hU := unit y (K.smul_mem _ hz) hy
  have restore : ‖z‖ • y = z := by simp [y,smul_smul,hn.ne']
  calc
    _ = ∑ i, w i*(inner ℝ (‖z‖ • y) (v i))^2 := by rw [restore]
    _ = (∑ i, w i*(inner ℝ y (v i))^2)*‖z‖^2 := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
      rw [real_inner_smul_left]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hU (sq_nonneg _)

theorem residualAdd {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    (K : Submodule ℝ E') [K.HasOrthogonalProjection] (x v : E') :
    ‖x-K.starProjection x‖ ≤ ‖x-v‖+‖v-K.starProjection v‖ := by
  rw [←K.starProjection_orthogonal_val,←K.starProjection_orthogonal_val]
  have h := norm_add_le (Kᗮ.starProjection (x-v)) (Kᗮ.starProjection v)
  rw [←map_add,sub_add_cancel] at h
  exact h.trans (add_le_add_right (Kᗮ.norm_starProjection_apply_le _) _)

/-- For any successful observed sketch, its computed affine direction space
approximates *all* means, with the constants from the paper. -/
theorem meanResidual {p : ℕ} (M : Matrix ι ι ℝ) (A : Matrix ι (Fin p) ℝ)
    (w : Fin p → ℝ) (u μ : Fin p → ι → ℝ) (o : ι → ℝ)
    {c R σ s b : ℝ} (hs : 1 ≤ s) (hb : b=1/(1000000*s)) (hR : 1 ≤ R)
    (hσ : 0 < σ) (hc : c ≤ R^2*σ^2)
    (hw : ∀ i, 1/(2*s) ≤ w i) (hu : ∀ i, ‖liftVec (μ i-u i)‖ ≤ Real.sqrt b/10*σ)
    (sc : ∀ x, |quad M x - (∑ i, w i*(x ⬝ᵥ (u i-o))^2) - c*PowerSketch.energy x| ≤
      (b*σ^2)*PowerSketch.energy x)
    (ray : ∀ x, PowerSketch.energy x=1 → x ᵥ* A=0 → quad M x ≤ (1+b/(R+1)^2)*(c+b*σ^2)) :
    ∀ i, ‖liftVec (μ i-o) - (fittedSpace A).starProjection (liftVec (μ i-o))‖ ≤ σ/100 := by
  classical
  have bs : 0 < b := by rw [hb]; positivity
  have b1 : b ≤ 1 := by rw [hb]; apply (div_le_iff₀ (by positivity)).2; linarith
  have gains := tensor_unit_extend (fittedSpace A)ᗮ w (fun i => liftVec (u i-o)) (5*b*σ^2) (by
    intro z hz hnorm
    have norm : PowerSketch.energy (WithLp.ofLp z)=1 := by rw [coord_energy,hnorm]; norm_num
    have rr := ray _ norm (kernel_of_perp A z hz)
    have low := (abs_le.mp (sc (WithLp.ofLp z))).1
    rw [norm] at low
    let W := quad M (WithLp.ofLp z) - ∑ i,w i*(WithLp.ofLp z ⬝ᵥ (u i-o))^2
    have sub := Affine.betweenResidual hR bs.le b1 (sq_nonneg σ) hc
      (lam:=c+b*σ^2) (by nlinarith only [mul_nonneg bs.le (sq_nonneg σ)]) rr
      (W:=W) (by dsimp [W]; linarith)
    simp only [inner_dot]
    change (∑ i,w i*(WithLp.ofLp z ⬝ᵥ (u i-o))^2) ≤ _
    dsimp [W] at sub
    linarith)
  intro i
  have wp : 0 < 1/(2*s) := by positivity
  have fit := Affine.groupResidual (fittedSpace A) w (fun i => liftVec (u i-o)) i _ 
    (fun j => (wp.trans_le (hw j)).le) (wp.trans_le (hw i)) gains
  have base : 5*b*σ^2/w i ≤ (σ/200)^2 := by
    apply (div_le_iff₀ (wp.trans_le (hw i))).2
    apply le_trans _ (mul_le_mul_of_nonneg_left (hw i) (sq_nonneg _))
    rw [hb]; field_simp; nlinarith [sq_nonneg σ]
  have fit' := fit.trans ((Real.sqrt_le_sqrt base).trans_eq (Real.sqrt_sq (by positivity)))
  have bsmall : b ≤ (1/1000:ℝ)^2 := by
    rw [hb]; apply (div_le_iff₀ (by positivity)).2; linarith
  have noise := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    ((Real.sqrt_le_sqrt bsmall).trans_eq (Real.sqrt_sq (by norm_num))) (by norm_num : (0:ℝ)≤10)) hσ.le
  have total := residualAdd (fittedSpace A) (liftVec (μ i-o)) (liftVec (u i-o))
  have eq : liftVec (μ i-o) - liftVec (u i-o) = liftVec (μ i-u i) := by
    ext j
    change (μ i j - o j)-(u i j-o j)= μ i j-u i j
    ring
  rw [eq] at total
  linarith [hu i]

end SeparatedGMM.AffineFit
