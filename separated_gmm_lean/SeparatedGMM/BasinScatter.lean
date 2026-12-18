import SeparatedGMM.AffineSampling
import SeparatedGMM.Adaptive

/-! # Original-coordinate sample variance around the unknown empirical group mean -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace SeparatedGMM.BasinScatter
open AffineSampling

variable {d N k : ℕ}

def energy (x : Point d) := ‖vec x‖^2
def centerEnergy (U : Finset (Fin N)) (X : Fin N → Point d) :=
  ∑ j ∈ U, ‖vec (X j)-group U vec X‖^2
def variance (U : Finset (Fin N)) (X : Fin N → Point d) : ℝ :=
  centerEnergy U X/((d:ℝ)*((U.card:ℝ)-1))
def normalized (U : Finset (Fin N)) (g : Fin N → Point d) : Point d :=
  fun i => (∑ j ∈ U, g j i)/Real.sqrt (U.card:ℝ)

theorem moments (hd : 0<d) :
    MemLp (energy (d:=d)) 2 (Screen.gaussianPanel d) ∧
    (∫ z, energy z ∂Screen.gaussianPanel d)=d ∧ ProbabilityTheory.variance energy (Screen.gaussianPanel d)=2*d := by
  have mean := (vecMoments d).2.2
  have four : (∫ z, energy z^2 ∂Screen.gaussianPanel d) = d*((d:ℝ)+2) := by
    convert (tensorMoments d hd).2.2 using 2
    funext z
    rw [normTensor]
    simp [energy,vec,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs]
  have pos : (0:ℝ)<d := by exact_mod_cast hd
  have lp : MemLp (energy (d:=d)) 2 (Screen.gaussianPanel d) :=
    (memLp_two_iff_integrable_sq (by unfold energy; exact ((mvec d).norm.pow_const 2).aestronglyMeasurable)).2
      (Integrable.of_integral_ne_zero (four.trans_ne (mul_pos pos (by positivity)).ne'))
  refine ⟨lp,mean,?_⟩
  rw [variance_eq_sub lp]
  simp only [Pi.pow_apply]
  rw [four,show (∫ z, energy z ∂Screen.gaussianPanel d) = _ from mean]
  ring

theorem centerIdentity (U : Finset (Fin N)) (h : 0<U.card) (g : Fin N → Point d) :
    centerEnergy U g = (∑ j ∈ U, energy (g j)) - energy (normalized U g) := by
  let avg := group U vec g
  let a := (U.card:ℝ)
  have positive : 0<a := by dsimp [a]; exact_mod_cast h
  have sum : (∑ j ∈ U, vec (g j)) = a • avg := by
    change _ = a • (a⁻¹ • ∑ j ∈ U, vec (g j)); rw [smul_smul,mul_inv_cancel₀ positive.ne',one_smul]
  have normed : vec (normalized U g) = Real.sqrt a • avg := by
    ext i
    change (∑ j ∈ U, g j i)/Real.sqrt a = Real.sqrt a * (a⁻¹ * (∑ j ∈ U, vec (g j)) i)
    rw [show (∑ j ∈ U, vec (g j)) i = ∑ j ∈ U, g j i from
      map_sum (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin d => ℝ) i) _ _]
    field_simp [(Real.sqrt_pos.mpr positive).ne']
    nlinarith only [congrArg (fun u : ℝ => u*∑ j ∈ U, g j i) (Real.sq_sqrt positive.le)]
  have normE : energy (normalized U g) = a * ‖avg‖^2 := by
    rw [energy,normed,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt positive.le]
  have ip : (∑ j ∈ U, inner ℝ (vec (g j)) avg) = a*‖avg‖^2 := by
    rw [←sum_inner,sum,real_inner_smul_left,real_inner_self_eq_norm_sq]
  unfold centerEnergy
  change (∑ j ∈ U, ‖vec (g j)-avg‖^2) = _
  simp_rw [norm_sub_sq_real]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,ip,Finset.sum_const,nsmul_eq_mul,normE]
  dsimp only [energy,a]; ring

private theorem fixedMeanTail {n : ℕ} (hd : 0<d) (hn : 0<n) (t : ℝ) (ht : 0<t) :
    (Sampling.tape (Screen.gaussianPanel d) n).real {g | t≤|Empirical.batchMean energy g-(d:ℝ)|} ≤
      (2*d)/(n*t^2) := by
  obtain ⟨lp,μ,v⟩ := moments hd
  have c := meas_ge_le_variance_div_sq (Empirical.batchMean_memLp (n:=n) lp) ht
  rw [Empirical.scalar_batchMean_expectation lp hn,μ,Empirical.scalar_batchMean_variance lp hn,v] at c
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top c).trans
    (by rw [ENNReal.toReal_ofReal (by positivity)]; apply le_of_eq; ring)

private theorem normTail (U : Finset (Fin N)) (hd : 0<d) (hu : 0<U.card) (t : ℝ) (ht : 0<t) :
    (Sampling.tape (Screen.gaussianPanel d) N).real {g | t ≤ |energy (normalized U g)-(d:ℝ)|} ≤
      2*d/t^2 := by
  obtain ⟨lp,mean,variance⟩ := moments hd
  have c := meas_ge_le_variance_div_sq lp ht
  rw [mean,variance] at c
  have mS : MeasurableSet {z : Point d | t ≤ |energy z-(d:ℝ)|} :=
    measurableSet_le measurable_const ((((mvec d).norm.pow_const 2).sub_const _).abs)
  have law : MeasurePreserving (normalized (d:=d) U) (Sampling.tape (Screen.gaussianPanel d) N) (Screen.gaussianPanel d) :=
    Adaptive.subsetSumPreserves d N U hu
  exact (law.measureReal_preimage mS.nullMeasurableSet).le.trans
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top c).trans (by rw [ENNReal.toReal_ofReal (by positivity)]))

/-- Finite-dimensional variance bound at the 1/(4√d) scale for any fixed
set of planted indices, with the original sample mean subtracted inside the scatter. -/
theorem standardTail (U : Finset (Fin N)) (hd : 0<d) (hU : 2≤U.card) :
    (Sampling.tape (Screen.gaussianPanel d) N).real
      {g | 1/4 < Real.sqrt d * |variance U g - 1|} ≤ 4096/(U.card:ℝ) := by
  let n := (U.card:ℝ)
  have hn : 2≤n := by dsimp [n]; exact_mod_cast hU
  have pd : (0:ℝ)<d := by exact_mod_cast hd
  have hpos : 0<n := by linarith
  have natpos : 0<U.card := by omega
  let t := Real.sqrt d/32
  have pt : 0<t := by dsimp [t]; positivity
  let Z := fun g : Fin N → Point d => Empirical.batchMean energy (groupTape U g)
  let A := {g | t≤|Z g-(d:ℝ)|}
  let B := {g : Fin N → Point d | n*t≤|energy (normalized U g)-(d:ℝ)|}
  have m : Measurable (fun g : Fin (Fintype.card U) → Point d => Empirical.batchMean energy g) := by
    unfold Empirical.batchMean energy
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => ((mvec d).norm.pow_const 2).comp (measurable_pi_apply i))
  have raw := (groupTapeLaw (d:=d) U).measureReal_preimage
    ((measurableSet_le (measurable_const (a:=t)) ((m.sub_const (d:ℝ)).abs)).nullMeasurableSet)
  have prv := fixedMeanTail hd (show 0<Fintype.card U by simpa using natpos) t pt
  have pA : (Sampling.tape (Screen.gaussianPanel d) N).real A ≤ (2*d)/(n*t^2) :=
    raw.le.trans (by simpa only [Fintype.card_coe,n] using prv)
  have pB := normTail U hd natpos (n*t) (mul_pos hpos pt)
  have main (g : Fin N → Point d) (hA : g∉A) (hB : g∉B) :
      Real.sqrt d * |variance U g-1| ≤ 1/4 := by
    have ea : |Z g-(d:ℝ)| ≤ t := le_of_lt (lt_of_not_ge hA)
    have eb : |energy (normalized U g)-(d:ℝ)| ≤ n*t := le_of_lt (lt_of_not_ge hB)
    have sum : (∑ j ∈ U, energy (g j)) = n*Z g := by
      have eq := groupEq U energy g
      change n⁻¹*(∑ j ∈ U, energy (g j))=Z g at eq
      rw [←eq]; field_simp
    have e : |centerEnergy U g-(n-1)*d| ≤ 2*n*t := by
      rw [centerIdentity U natpos,sum,show n*Z g-energy (normalized U g)-(n-1)*d =
        n*(Z g-d)-(energy (normalized U g)-d) by ring]
      apply (abs_sub ..).trans
      rw [abs_mul,abs_of_nonneg hpos.le]
      linarith only [mul_le_mul_of_nonneg_left ea hpos.le,eb]
    have mul : 0<(d:ℝ)*(n-1) := mul_pos pd (by linarith)
    have diff : variance U g-1 = (centerEnergy U g-(n-1)*d)/(d*(n-1)) := by
      change centerEnergy U g/(d*(n-1))-1=_; field_simp [(by linarith : n-1≠0)]
    rw [diff,abs_div,abs_of_pos mul,←mul_div_assoc,div_le_iff₀ mul]
    have rt := mul_le_mul_of_nonneg_left e (Real.sqrt_nonneg (d:ℝ))
    apply rt.trans
    dsimp [t]
    rw [show Real.sqrt d*(2*n*(Real.sqrt d/32))=n*(Real.sqrt d)^2/16 by ring,Real.sq_sqrt pd.le]
    nlinarith only [mul_le_mul_of_nonneg_right hn pd.le]
  have inc : {g : Fin N → Point d | 1/4<Real.sqrt d*|variance U g-1|} ⊆ A∪B :=
    fun g e => by by_contra neg; exact (not_lt_of_ge (main g (fun h => neg (Or.inl h)) (fun h => neg (Or.inr h)))) e
  apply (measureReal_mono inc).trans ((measureReal_union_le _ _).trans ((add_le_add pA pB).trans ?_))
  change 2*(d:ℝ)/(n*t^2)+2*d/(n*t)^2 ≤ 4096/n
  dsimp [t]
  rw [mul_pow,div_pow,Real.sq_sqrt pd.le]
  field_simp
  nlinarith only [hn]


/-- Translation cancels around the group sample mean, and the sample
variance scales with the square of the true standard deviation. -/
theorem varianceObs (labels : Fin N → Fin k) (p : Parameters k d) (i : Fin k)
    (hu : 0<(fiber labels i).card) (g : Fin N → Point d) :
    variance (fiber labels i) (obs labels p.center p.scale g) =
      (p.scale i:ℝ)^2*variance (fiber labels i) g := by
  let U := fiber labels i
  have c := centerObs labels p.center p.scale g i hu
  change group U vec (obs labels p.center p.scale g) = vec (p.center i)+(p.scale i:ℝ) • group U vec g at c
  have eq (j : Fin N) (hj : j∈U) : vec (obs labels p.center p.scale g j) - group U vec (obs labels p.center p.scale g) =
      (p.scale i:ℝ) • (vec (g j)-group U vec g) := by
    rw [c]
    change vec (p.center (labels j)+(p.scale (labels j):ℝ) • g j) - _ = _
    rw [(Finset.mem_filter.mp hj).2]
    change vec (p.center i)+(p.scale i:ℝ) • vec (g j) - _ = _
    rw [add_sub_add_left_eq_sub,smul_sub]
  change (∑ j ∈ U, ‖_ - group U vec (obs labels p.center p.scale g)‖^2)/_ = _*((∑ j ∈ U, ‖vec (g j) - group U vec g‖^2)/_)
  rw [Finset.sum_congr rfl (fun j hj => congrArg (fun z : Vec d => ‖z‖^2) (eq j hj))]
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,←Finset.mul_sum]
  ring

theorem physicalTail (labels : Fin N → Fin k) (p : Parameters k d) (i : Fin k)
    (hd : 0<d) (hu : 2≤(fiber labels i).card) :
    (Sampling.tape (Screen.gaussianPanel d) N).real {g | (p.scale i:ℝ)^2/4 <
      Real.sqrt d*|variance (fiber labels i) (obs labels p.center p.scale g)-(p.scale i:ℝ)^2|} ≤
      4096/((fiber labels i).card:ℝ) := by
  apply (measureReal_mono _).trans (standardTail _ hd hu)
  intro g bad
  change _ < Real.sqrt d*|variance _ _-_| at bad
  rw [varianceObs labels p i (by omega) g, ←mul_sub_one,abs_mul,abs_of_nonneg (sq_nonneg _)] at bad
  change 1/4 < Real.sqrt d*|variance (fiber labels i) g-1|
  by_contra! good
  exact (not_lt_of_ge (show Real.sqrt d*((p.scale i:ℝ)^2*|variance (fiber labels i) g-1|) ≤ (p.scale i:ℝ)^2/4 by
    nlinarith only [mul_le_mul_of_nonneg_left good (sq_nonneg (p.scale i:ℝ))])) bad

end SeparatedGMM.BasinScatter
