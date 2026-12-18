import SeparatedGMM.Sampling
import SeparatedGMM.Adaptive
import SeparatedGMM.Empirical
import SeparatedGMM.PhaseRecovery

/-! First and second tensor moments in a selected fixed group of iid Gaussian vectors. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace SeparatedGMM.AffineSampling

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Sym (d : ℕ) := EuclideanSpace ℝ (Fin d × Fin d)

def vec {d : ℕ} (x : Point d) : Vec d := WithLp.toLp 2 x
def tensor {d : ℕ} (x : Point d) : Sym d := WithLp.toLp 2 (fun j => x j.1*x j.2)
def eye (d : ℕ) : Sym d := WithLp.toLp 2 (fun j => if j.1=j.2 then 1 else 0)

theorem normTensor {d : ℕ} (x : Point d) : ‖tensor x‖^2 = (∑ j, x j^2)^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,pow_two (∑ j, x j^2),Finset.sum_mul_sum]
  simp [tensor,Real.norm_eq_abs,mul_pow]

theorem mvec (d : ℕ) : Measurable (vec (d:=d)) := (PiLp.continuous_toLp 2 _).measurable
theorem mtensor (d : ℕ) : Measurable (tensor (d:=d)) := (PiLp.continuous_toLp 2 _).measurable.comp
  (measurable_pi_lambda _ fun j => (measurable_pi_apply j.1).mul (measurable_pi_apply j.2))

private theorem scalarMoments {d : ℕ} (i : Fin d) :
    (∫ x : Point d, x i ∂Screen.gaussianPanel d) = 0 ∧
    (∫ x : Point d, x i^2 ∂Screen.gaussianPanel d) = 1 ∧
    Integrable (fun x : Point d => x i^2) (Screen.gaussianPanel d) := by
  let N := gaussianReal 0 1
  have hp := measurePreserving_eval (fun _ : Fin d => N) i
  have I : Integrable (fun x : ℝ => x^2) N := by
    simpa [N,Real.norm_eq_abs] using (memLp_id_gaussianReal' (μ:=0) (v:=1) 2 (by norm_num)).integrable_norm_pow (by decide : 2≠0)
  have V := variance_fun_id_gaussianReal (μ:=0) (v:=1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at V
  have mom : ∫ x : ℝ, x^2 ∂N = 1 := by simpa [N] using V
  have first : ∫ x : ℝ, x ∂N = 0 := by simp [N]
  have one : (∫ x : Point d, x i ∂Screen.gaussianPanel d) = ∫ x : ℝ, x ∂N := by
    rw [←hp.map_eq,integral_map hp.aemeasurable (by fun_prop)]
  have two : (∫ x : Point d, x i^2 ∂Screen.gaussianPanel d) = ∫ x : ℝ, x^2 ∂N := by
    rw [←hp.map_eq,integral_map hp.aemeasurable (by fun_prop)]
  exact ⟨one.trans first,two.trans mom,hp.integrable_comp_of_integrable I⟩

theorem vecMoments (d : ℕ) : MemLp vec 2 (Screen.gaussianPanel d) ∧
    (∫ x, vec x ∂Screen.gaussianPanel d) = 0 ∧
    (∫ x, ‖vec x‖^2 ∂Screen.gaussianPanel d) = d := by
  have point (x : Point d) : ‖vec x‖^2 = ∑ i, x i^2 := by
    simp [EuclideanSpace.norm_sq_eq,vec,Real.norm_eq_abs]
  have integr : Integrable (fun x : Point d => ‖vec x‖^2) (Screen.gaussianPanel d) := by
    simp_rw [point]; exact integrable_finset_sum _ fun i _ => (scalarMoments i).2.2
  have lp := (memLp_two_iff_integrable_sq_norm (mvec d).aestronglyMeasurable).mpr integr
  refine ⟨lp,?_,?_⟩
  · ext i
    let L := PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin d => ℝ) i
    change L (∫ x, vec x ∂Screen.gaussianPanel d) = 0
    rw [←L.integral_comp_comm (lp.integrable one_le_two)]
    exact (scalarMoments i).1
  · simp_rw [point]
    rw [integral_finset_sum _ (fun i _ => (scalarMoments i).2.2)]
    simp [(scalarMoments _).2.1]

theorem tensorMoments (d : ℕ) (hd : 0 < d) : MemLp tensor 2 (Screen.gaussianPanel d) ∧
    (∫ x, tensor x ∂Screen.gaussianPanel d) = eye d ∧
    (∫ x, ‖tensor x‖^2 ∂Screen.gaussianPanel d) = d*(d+2:ℝ) := by
  have mom : (∫ x, ‖tensor x‖^2 ∂Screen.gaussianPanel d) = d*(d+2:ℝ) := by
    simp_rw [normTensor]; exact Empirical.gaussian_radial_fourth_moment d hd
  have pos : 0 < (d:ℝ) := by exact_mod_cast hd
  have intg := Integrable.of_integral_ne_zero (mom.trans_ne (mul_pos pos (by positivity)).ne')
  have lp := (memLp_two_iff_integrable_sq_norm (mtensor d).aestronglyMeasurable).mpr intg
  refine ⟨lp,?_,mom⟩
  have ind : iIndepFun (fun (i : Fin d) (x : Point d) => x i) (Screen.gaussianPanel d) :=
    iIndepFun_pi (μ:=fun _ : Fin d => gaussianReal 0 1) (X:=fun _ => id) (fun _ => measurable_id.aemeasurable)
  ext j
  let L := PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin d × Fin d => ℝ) j
  change L (∫ x, tensor x ∂Screen.gaussianPanel d) = if j.1=j.2 then 1 else 0
  rw [←L.integral_comp_comm (lp.integrable one_le_two)]
  change (∫ x : Point d, x j.1*x j.2 ∂Screen.gaussianPanel d) = _
  rcases j with ⟨u,v⟩
  by_cases h : u=v
  · subst v; simpa [sq] using (scalarMoments u).2.1
  · have hcross := (ind.indepFun h).integral_fun_mul_eq_mul_integral (measurable_pi_apply u).aestronglyMeasurable
      (measurable_pi_apply v).aestronglyMeasurable
    simpa [h,(scalarMoments u).1,(scalarMoments v).1] using hcross

/-- Read the prescribed subset in a fixed order as an ordinary iid tape. -/
def groupTape {N d : ℕ} (U : Finset (Fin N)) (g : Fin N → Point d) (j : Fin (Fintype.card U)) : Point d :=
  g ((Fintype.equivFin U).symm j).val

theorem groupTapeLaw {N d : ℕ} (U : Finset (Fin N)) :
    MeasurePreserving (groupTape (d:=d) U) (Sampling.tape (Screen.gaussianPanel d) N)
      (Sampling.tape (Screen.gaussianPanel d) (Fintype.card U)) := by
  classical
  let G := Screen.gaussianPanel d
  let e := Fintype.equivFin U
  have pick : MeasurePreserving (fun (x : Fin N → Point d) (j : U) => x j.val)
      (Sampling.tape G N) (Measure.pi (fun _ : U => G)) := by
    convert (measurePreserving_fst ..).comp (measurePreserving_piEquivPiSubtypeProd
      (fun _ : Fin N => G) (fun j => j∈U)) using 1
    congr 1; exact Subsingleton.elim _ _
  have order : MeasurePreserving (fun (x : U → Point d) (j : Fin (Fintype.card U)) => x (e.symm j))
      (Measure.pi (fun _ : U => G)) (Sampling.tape G (Fintype.card U)) := by
    convert measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card U) => G) e using 1
    ext x j i
    obtain ⟨k,rfl⟩ := e.surjective j
    simp [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
  exact order.comp pick

/-- Finset average of a feature, with the same convention as groupMean. -/
def group {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Finset (Fin N)) (Y : Point d → E) (g : Fin N → Point d) :=
  (U.card:ℝ)⁻¹ • ∑ j ∈ U, Y (g j)

theorem groupEq {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Finset (Fin N)) (Y : Point d → E) (g : Fin N → Point d) :
    group U Y g = Empirical.batchMean Y (groupTape U g) := by
  classical
  unfold group Empirical.batchMean
  apply congrArg₂ (· • ·)
  · simp only [Fintype.card_coe]
  rw [←Finset.sum_attach U (fun j => Y (g j))]
  exact ((Fintype.equivFin U).symm.sum_comp (fun j : U => Y (g j.val))).symm

theorem groupTail {N d : ℕ} {ι : Type*} [Fintype ι] (U : Finset (Fin N)) (hU : 0<U.card)
    (Y : Point d → EuclideanSpace ℝ ι) (mY : Measurable Y) (lp : MemLp Y 2 (Screen.gaussianPanel d))
    {V t : ℝ} (hm : (∫ x, ‖Y x‖^2 ∂Screen.gaussianPanel d) ≤ V) (ht : 0<t) :
    (Sampling.tape (Screen.gaussianPanel d) N).real
      {g | t ≤ ‖group U Y g - ∫ x, Y x ∂Screen.gaussianPanel d‖} ≤ V/(U.card*t^2) := by
  let S := {z : Fin (Fintype.card U) → Point d | t ≤ ‖Empirical.batchMean Y z - ∫ x, Y x ∂Screen.gaussianPanel d‖}
  have mS : MeasurableSet S := measurableSet_le measurable_const (by unfold Empirical.batchMean; fun_prop)
  have tr := congrArg ENNReal.toReal ((groupTapeLaw (d:=d) U).measure_preimage mS.nullMeasurableSet)
  simp_rw [groupEq]
  refine tr.trans_le ?_
  simpa [S] using Empirical.euclidean_batchMean_tail (n:=Fintype.card U) lp (by simpa using hU) hm ht

end SeparatedGMM.AffineSampling
