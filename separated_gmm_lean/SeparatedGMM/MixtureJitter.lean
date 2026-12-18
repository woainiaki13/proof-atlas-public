import SeparatedGMM.ScalarSimulator
import SeparatedGMM.ScalePilot

/-! Conditioning the actual one-dimensional scaled difference mixture produces
the finite truncated Gaussian density used by the §7 smoothing theorem. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace SeparatedGMM.MixtureJitter
variable {ι : Type*} [Fintype ι]

def mixture (weight : ι → ℝ≥0) (center : ι → ℝ) (var : ι → ℝ≥0) : Measure ℝ :=
  ∑ i, (weight i : ℝ≥0∞) • gaussianReal (center i) (var i)

def rawPDF (weight : ι → ℝ≥0) (center : ι → ℝ) (var : ι → ℝ≥0) (x : ℝ) : ℝ≥0∞ :=
  ∑ i, (weight i : ℝ≥0∞) * gaussianPDF (center i) (var i) x

theorem law (weight : ι → ℝ≥0) (center : ι → ℝ) (var : ι → ℝ≥0) (hv : ∀ i, 0 < var i) :
    mixture weight center var = volume.withDensity (rawPDF weight center var) := by
  ext S ms
  rw [withDensity_apply _ ms]
  simp only [mixture,rawPDF,Measure.finset_sum_apply, Measure.smul_apply,smul_eq_mul]
  rw [lintegral_finset_sum _ (fun i _ => measurable_const.mul (measurable_gaussianPDF ..))]
  apply Finset.sum_congr rfl; intro i _
  rw [lintegral_const_mul _ (measurable_gaussianPDF ..),gaussianReal_apply _ (hv i).ne']

def peak (weight : ι → ℝ≥0) (var : ι → ℝ≥0) (p : ℝ) (i : ι) :=
  (weight i : ℝ) / (p*Real.sqrt (2*Real.pi*var i))

def precision (var : ι → ℝ≥0) (i : ι) : ℝ := (2*(var i : ℝ))⁻¹

theorem conditionalDensity (weight : ι → ℝ≥0) (c : ι → ℝ) (var : ι → ℝ≥0)
    (hv : ∀ i, 0 < var i) (w : ℝ) :
    let raw := mixture weight c var
    let A := Icc (-w) w
    let p := raw.real A
    0 < p → raw A ≠ ⊤ →
    ScalarSimulator.ideal raw A id =
      volume.withDensity (fun y => ENNReal.ofReal
        (GaussianSmoothing.jitter (peak weight var p) (precision var) c w y)) := by
  intro raw A p hp hfin
  have hA : MeasurableSet A := measurableSet_Icc
  have mF : Measurable (rawPDF weight c var) := by unfold rawPDF; fun_prop
  have hr : raw.restrict A = volume.withDensity (A.indicator (rawPDF weight c var)) := by
    change (mixture weight c var).restrict A = _
    rw [law weight c var hv,restrict_withDensity hA,withDensity_indicator hA]
  rw [ScalarSimulator.ideal,Measure.map_id,hr,←withDensity_smul _ (mF.indicator hA)]
  congr 1; funext y
  have hmass : ENNReal.ofReal p = raw A := ofReal_measureReal hfin
  by_cases h : y ∈ A
  · change y ∈ Icc (-w) w at h
    simp only [A,Pi.smul_apply,smul_eq_mul,Set.indicator_of_mem h,GaussianSmoothing.jitter,rawPDF,Finset.mul_sum]
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (by dsimp [peak]; positivity) (Real.exp_pos _).le)]
    apply Finset.sum_congr rfl; intro i _
    have hq : 0 ≤ (weight i:ℝ) := (weight i).coe_nonneg
    have hm : ENNReal.ofReal (weight i : ℝ) = (weight i : ℝ≥0∞) := by simp
    have ex : -(precision var i)*(y-c i)^2 = -(y-c i)^2/(2*(var i:ℝ)) := by unfold precision; ring
    rw [gaussianPDF,gaussianPDFReal,ex,←hm,←hmass,← ENNReal.ofReal_inv_of_pos hp]
    rw [←ENNReal.ofReal_mul hq,←ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]
    congr 1; unfold peak; ring
  · change y ∉ Icc (-w) w at h
    simp [A,h,GaussianSmoothing.jitter]

/-- Direct identification of the jitter source from two fresh unlabeled
d-dimensional mixture observations, including the public pilot scaling. -/
theorem observedDifference {k d : ℕ} (p : Parameters k d) (j : Fin d) (fac : ℝ) :
    (p.law.prod p.law).map (fun z => fac * (z.1 j - z.2 j)) =
      mixture (fun ij : Fin k × Fin k => p.weight ij.1*p.weight ij.2)
        (fun ij => fac*(p.center ij.1 j-p.center ij.2 j))
        (fun ij => (Real.toNNReal (fac^2))*(p.scale ij.1^2+p.scale ij.2^2)) := by
  let M := fun i => Screen.spherical (p.center i) (p.scale i)
  let W := fun (i : Fin k) => (p.weight i : ℝ≥0∞) • M i
  have pl : p.law = Measure.sum W := (Measure.sum_fintype W).symm
  have expand : p.law.prod p.law = ∑ i, ∑ j, (W i).prod (W j) := by
    rw [pl,Measure.prod_sum_left,Measure.sum_fintype]
    simp_rw [Measure.prod_sum_right,Measure.sum_fintype]
  let f := fun z : Point d × Point d => fac*(z.1 j-z.2 j)
  have mf : Measurable f := by dsimp [f]; fun_prop
  have term (a b : Fin k) : ((M a).prod (M b)).map f =
      gaussianReal (fac*(p.center a j-p.center b j))
        ((Real.toNNReal (fac^2))*(p.scale a^2+p.scale b^2)) := by
    have law₂ := Screen.pairDifference (p.center a) (p.center b) (p.scale a) (p.scale b)
    have v := (measurePreserving_eval _ j).comp law₂
    change ((M a).prod (M b)).map ((fac*·) ∘ ((Function.eval j) ∘ (fun z : Point d×Point d => z.1-z.2))) = _
    rw [←Measure.map_map (by fun_prop) v.measurable,v.map_eq,gaussianReal_map_const_mul]
    congr 2
    apply NNReal.eq
    simp [sq_nonneg]
  apply Measure.ext
  intro S ms
  change (((p.law.prod p.law).map f) S) = _
  rw [Measure.map_apply mf ms,expand]
  simp only [mixture,Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  unfold W
  rw [Measure.prod_smul_left,Measure.prod_smul_right,Measure.smul_apply,Measure.smul_apply,
    ←Measure.map_apply mf ms,term]
  simp [mul_assoc]

/-- On a pilot for which T covers four maximum standard deviations, new
scaled differences lie in the jitter window with probability ≥ 1/(17k). -/
theorem acceptMass {k d : ℕ} (p : Parameters k d) (j : Fin d) (hk : 0 < k)
    {hi T η : ℝ} (hm : ∀ i, (p.scale i : ℝ) ≤ hi) (hT : 0 < T) (he : 0 < η)
    (cover : 4*hi ≤ T) :
    let raw := (p.law.prod p.law).map (fun z => (η/T) * (z.1 j-z.2 j))
    1/(17*(k:ℝ)) ≤ raw.real (Icc (-η) η) := by
  let q := ScalePilot.marginal p j
  let f := fun (z : Point d × Point d) => (ScalePilot.select j z.1,ScalePilot.select j z.2)
  have mp : MeasurePreserving f (p.law.prod p.law) (q.law.prod q.law) :=
    (ScalePilot.marginalLaw p j).prod (ScalePilot.marginalLaw p j)
  let B := {z : Point 1 × Point 1 | ScalePilot.distance z ≤ 4*hi}
  have mB : MeasurableSet B := measurableSet_le ScalePilot.distance_measurable measurable_const
  have mass := ScalePilot.upperPair q (by decide) hk hm
  have actual := congrArg ENNReal.toReal (mp.measure_preimage mB.nullMeasurableSet)
  change (p.law.prod p.law).real (f ⁻¹' B) = (q.law.prod q.law).real B at actual
  have h : 1/(17*(k:ℝ)) ≤ (p.law.prod p.law).real (f ⁻¹' B) := by
    rw [actual]; simpa [B] using mass
  apply h.trans
  dsimp only
  simp only [measureReal_def]
  rw [Measure.map_apply (by fun_prop) measurableSet_Icc]
  apply measureReal_mono
  intro z hz
  have dist : |z.1 j-z.2 j| ≤ 4*hi := by
    simpa [B,f,ScalePilot.distance,ScalePilot.select,Screen.radius,Screen.sqDistance,
      Real.sqrt_sq_eq_abs] using hz
  apply abs_le.mp
  rw [abs_mul,abs_of_pos (div_pos he hT)]
  calc _ ≤ (η/T)*T := mul_le_mul_of_nonneg_left (dist.trans cover) (by positivity)
       _ = _ := div_mul_cancel₀ _ hT.ne'
  all_goals finiteness

theorem peakBound (wt : ι → ℝ≥0) (v : ι → ℝ≥0) (tot : ∑ i, wt i = 1)
    {p s : ℝ} (hp : 0 < p) (hs : 0 < s) (radius : ∀ i, s^2 ≤ (v i : ℝ)) :
    ∑ i, peak wt v p i ≤ 1/(p*s) := by
  have hsum : ∑ i, (wt i : ℝ) = 1 := by exact_mod_cast tot
  calc
    _ ≤ ∑ i, (wt i : ℝ)/(p*s) := by
      apply Finset.sum_le_sum
      intro i _
      have sd : s ≤ Real.sqrt (2*Real.pi*(v i:ℝ)) := by
        apply (Real.le_sqrt hs.le (by positivity)).2
        exact (radius i).trans (le_mul_of_one_le_left (v i).coe_nonneg (by linarith [Real.two_le_pi]))
      exact div_le_div_of_nonneg_left (wt i).coe_nonneg (mul_pos hp hs)
        (mul_le_mul_of_nonneg_left sd hp.le)
    _ = _ := by rw [←Finset.sum_div,hsum]

/-- Public truncation radius and moment amplitudes derived from the actual
one-shot scale pilot interval proved in ScalePilot.simulatorPilot. -/
theorem fixedPilot {k d : ℕ} (p : Parameters k d) (j : Fin d) (hk : 0 < k)
    {lo hi R ell η : ℝ} (hlo : 0 < lo) (hm : ∀ i, lo ≤ p.scale i)
    (hM : ∀ i, (p.scale i:ℝ) ≤ hi) (hR : 1 ≤ R) (ratio : hi ≤ R*lo)
    (low : lo/(200000000*k) ≤ ell) (high : ell ≤ 4*hi) (he : 0 < η) :
    let T := 800000000*(k:ℝ)*R*ell
    let fac := η/T
    let raw := (p.law.prod p.law).map (fun z => fac * (z.1 j-z.2 j))
    let prob := raw.real (Icc (-η) η)
    let wt := fun ij : Fin k × Fin k => p.weight ij.1*p.weight ij.2
    let v := fun ij : Fin k × Fin k => (Real.toNNReal (fac^2))*(p.scale ij.1^2+p.scale ij.2^2)
    0 < T ∧ 1/(17*(k:ℝ)) ≤ prob ∧
        ∑ i, peak wt v prob i ≤ (54400000000*(k:ℝ)^2*R^2)/η := by
  intro T fac raw prob wt v
  have hkr : 0 < (k:ℝ) := by exact_mod_cast hk
  have rp : 0 < R := by linarith
  have left := (div_le_iff₀ (by positivity : 0 < 200000000*(k:ℝ))).mp low
  have ep : 0 < ell := (div_pos hlo (by positivity)).trans_le low
  have tp : 0 < T := by dsimp [T]; positivity
  have up : 4*hi ≤ T := by
    dsimp [T]; nlinarith only [mul_le_mul_of_nonneg_left left rp.le,ratio]
  have tm : T ≤ 3200000000*(k:ℝ)*R^2*lo := by
    dsimp [T]; nlinarith only [mul_le_mul_of_nonneg_left high (show 0 ≤ (k:ℝ)*R by positivity),
      mul_le_mul_of_nonneg_left ratio (show 0 ≤ (k:ℝ)*R by positivity)]
  have acc := acceptMass p j hk hM tp he up
  change 1/(17*(k:ℝ)) ≤ prob at acc
  have pp : 0 < prob := (by positivity : 0 < 1/(17*(k:ℝ))).trans_le acc
  have sf : 0 < fac := div_pos he tp
  have wt1 : ∑ i, wt i = 1 := by
    simp [wt,Fintype.sum_prod_type,←Finset.mul_sum,p.total]
  have vs (ij : Fin k × Fin k) : (fac*lo)^2 ≤ (v ij : ℝ) := by
    dsimp [v]
    simp only [max_eq_left (sq_nonneg fac),mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg fac)
    nlinarith [sq_le_sq₀ hlo.le (p.scale ij.1).coe_nonneg |>.mpr (hm ij.1), sq_nonneg (p.scale ij.2:ℝ)]
  refine ⟨tp,acc,(peakBound wt v wt1 pp (mul_pos sf hlo) vs).trans ?_⟩
  have num : 1/(prob*(fac*lo)) ≤ 1/((1/(17*(k:ℝ)))*(fac*lo)) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right acc (mul_pos sf hlo).le)
  apply num.trans
  dsimp [fac]; field_simp
  nlinarith only [tm]

/-- Complete scalar comparison on the one-shot pilot bracket, starting from
the law of the actual two unlabeled samples and the law of the actual fair bits.
The sole approximation hypothesis concerns the CDF of the fair sign sum. -/
theorem scalarOnPilot {k d : ℕ} (p : Parameters k d) (j : Fin d) (hk : 0 < k)
    (hwt : ∀ i, 0 < p.weight i) {lo hi R ell η C : ℝ} (hlo : 0 < lo)
    (hm : ∀ i, lo ≤ p.scale i) (hM : ∀ i, (p.scale i:ℝ) ≤ hi)
    (hR : 1 ≤ R) (ratio : hi ≤ R*lo)
    (low : lo/(200000000*k) ≤ ell) (high : ell ≤ 4*hi) (he : 0 < η) (he' : η ≤ 1/10)
    (n L : ℕ) (hn : 0 < n) (hl : 17*(k:ℝ) ≤ (L:ℝ)*η)
    (grid : (C*(54400000000*(k:ℝ)^2*R^2)/η^3)^2 ≤ (n:ℝ))
    (berry : ∀ x, |(ScalarSimulator.signsLaw n).real (Iic x) - (gaussianReal 0 1).real (Iic x)| ≤ C/Real.sqrt n) :
    let fac := η/(800000000*(k:ℝ)*R*ell)
    let raw := (p.law.prod p.law).map (fun z => fac*(z.1 j-z.2 j))
    SimulatorTransfer.EventBound
      (SmoothingTransfer.addNoise (ScalarSimulator.signsLaw n) (ScalarSimulator.capped raw (Icc (-η) η) id L))
      (gaussianReal 0 1) (ENNReal.ofReal (8*η)) := by
  intro fac raw
  let wt := fun ij : Fin k × Fin k => p.weight ij.1*p.weight ij.2
  let c := fun ij : Fin k × Fin k => fac*(p.center ij.1 j-p.center ij.2 j)
  let v := fun ij : Fin k × Fin k => (Real.toNNReal (fac^2))*(p.scale ij.1^2+p.scale ij.2^2)
  let A := Icc (-η) η
  let prob := raw.real A
  haveI : IsProbabilityMeasure raw := Measure.isProbabilityMeasure_map (by dsimp [fac]; fun_prop)
  obtain ⟨tp,acc,pe⟩ := fixedPilot p j hk hlo hm hM hR ratio low high he
  have rk : 0 < (k:ℝ) := by exact_mod_cast hk
  have pp : 0 < prob := (show 0 < 1/(17*(k:ℝ)) by positivity).trans_le acc
  have sf : 0 < fac := div_pos he tp
  have vv (i : Fin k × Fin k) : 0 < v i := by
    have hh := Real.toNNReal_pos.mpr (sq_pos_of_pos sf)
    dsimp only [v]; exact mul_pos hh (add_pos (sq_pos_of_pos (p.positive _)) (sq_pos_of_pos (p.positive _)))
  have dj : raw = mixture wt c v := observedDifference p j fac
  have jl : ScalarSimulator.ideal raw A id = volume.withDensity
      (fun y => ENNReal.ofReal (GaussianSmoothing.jitter (peak wt v prob) (precision v) c η y)) := by
    dsimp only [prob]; rw [dj]
    apply conditionalDensity wt c v vv
    · exact dj ▸ pp
    · rw [←dj]; finiteness
  apply ScalarSimulator.implemented raw A measurableSet_Icc pp id measurable_id n L hn
    (peak wt v prob) (precision v) c
  · intro i; unfold peak wt; exact div_pos (by exact_mod_cast mul_pos (hwt _) (hwt _))
      (mul_pos pp (Real.sqrt_pos.mpr (mul_pos (by positivity) (show 0 < (v i:ℝ) from vv i))))
  · intro i; exact inv_pos.mpr (mul_pos (by norm_num) (show 0 < (v i:ℝ) from vv i))
  · exact he
  · exact he'
  · exact (by positivity : 0 < 54400000000*(k:ℝ)^2*R^2)
  · have a₁ : 1 ≤ (L:ℝ)*η*(1/(17*(k:ℝ))) := by
      rw [mul_one_div,le_div_iff₀ (by positivity),one_mul]; exact hl
    have a₂ := mul_le_mul_of_nonneg_left acc (show 0 ≤ (L:ℝ)*η by positivity)
    change 1 ≤ (L:ℝ)*prob*η
    change (L:ℝ)*η*(1/(17*(k:ℝ))) ≤ (L:ℝ)*η*prob at a₂
    linarith only [a₁.trans a₂,show (L:ℝ)*η*prob=(L:ℝ)*prob*η by ring]
  · exact grid
  · exact pe
  · exact jl
  · exact berry

end SeparatedGMM.MixtureJitter
