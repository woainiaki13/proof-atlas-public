import SeparatedGMM.AffineMoments
import SeparatedGMM.PowerSketch
import SeparatedGMM.Affine
/-! Concentration of the actual centered within-label scatter of an iid spherical mixture,
using moment bounds on each fixed labeled sub-batch. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Matrix
open scoped Matrix BigOperators
namespace SeparatedGMM.AffineSampling
variable {d k N : ℕ}

def fiber (l : Fin N → Fin k) (i : Fin k) := Finset.univ.filter (fun j => l j=i)
def weight (l : Fin N → Fin k) (i : Fin k) : ℝ := ((fiber l i).card:ℝ)/N
def meanU (U : Finset (Fin N)) (X : Fin N → Point d) : Point d := WithLp.ofLp (group U vec X)
def center (l : Fin N → Fin k) (X : Fin N → Point d) (i : Fin k) : Point d := meanU (fiber l i) X
def within (l : Fin N → Fin k) (X : Fin N → Point d) (z : Point d) : ℝ :=
  (N:ℝ)⁻¹ * ∑ i, ∑ j ∈ fiber l i, (z ⬝ᵥ (X j-center l X i))^2
def level (l : Fin N → Fin k) (σ : Fin k → NNReal) : ℝ := ∑ i, weight l i*(σ i:ℝ)^2
def obs (l : Fin N → Fin k) (μ : Fin k → Point d) (σ : Fin k → NNReal)
    (g : Fin N → Point d) (j : Fin N) : Point d := μ (l j)+(σ (l j):ℝ) • g j

theorem weightsSum (l : Fin N → Fin k) (hN : 0 < N) : ∑ i, weight l i = 1 := by
  have count : ∑ i, (fiber l i).card = N := by
    simpa [fiber] using (Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=Finset.univ)
      (f:=l) (by simp)).symm
  simp only [weight,← Finset.sum_div]
  rw [← Nat.cast_sum,count,div_self (by exact_mod_cast hN.ne')]
theorem weightNonneg (l : Fin N → Fin k) (i : Fin k) : 0 ≤ weight l i := by unfold weight; positivity

private theorem ip (z x : Point d) : inner ℝ (vec z) (vec x) = z ⬝ᵥ x := by
  simp [PiLp.inner_apply,vec,dotProduct,mul_comm]
private theorem normVec (z : Point d) : ‖vec z‖^2 = PowerSketch.energy z := by
  simp [EuclideanSpace.norm_sq_eq,vec,PowerSketch.energy,Real.norm_eq_abs]
private theorem tensorEnergy (z : Point d) : ‖tensor z‖ = PowerSketch.energy z := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg (z i))).mp
  exact normTensor z
private theorem tensorIP (z x : Point d) : inner ℝ (tensor z) (tensor x) = (z ⬝ᵥ x)^2 := by
  rw [sq, dotProduct, Finset.sum_mul_sum, PiLp.inner_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  change x i*x j*(z i*z j)=z i*x i*(z j*x j)
  ring
private theorem tensorId (z : Point d) : inner ℝ (tensor z) (eye d) = PowerSketch.energy z := by
  simp [PiLp.inner_apply,tensor,eye,PowerSketch.energy,Fintype.sum_prod_type,ite_mul,sq]
private theorem meanDot (U : Finset (Fin N)) (g : Fin N → Point d) (z : Point d) :
    z ⬝ᵥ meanU U g = (U.card:ℝ)⁻¹ *∑ j ∈ U, z ⬝ᵥ g j := by
  rw [←ip]; change inner ℝ (vec z) (group U vec g) = _
  simp only [group,real_inner_smul_right,inner_sum,ip]

private def centeredForm (U : Finset (Fin N)) (x : Fin N → Point d) (z : Point d) : ℝ :=
  (U.card:ℝ)⁻¹ *∑ j ∈ U, (z ⬝ᵥ (x j-meanU U x))^2

private theorem centeredIdentity (U : Finset (Fin N)) (hU : 0<U.card) (g : Fin N → Point d) (z : Point d) :
    centeredForm U g z =
    inner ℝ (tensor z) (group U tensor g) - (z ⬝ᵥ meanU U g)^2 := by
  have hp : (U.card:ℝ) ≠ 0 := by exact_mod_cast hU.ne'
  let v := z ⬝ᵥ meanU U g
  have mean : ∑ j ∈ U, z ⬝ᵥ g j = U.card*v := by
    dsimp [v]; rw [meanDot]; field_simp
  unfold centeredForm
  simp only [dotProduct_sub,group,real_inner_smul_right,inner_sum,tensorIP]
  change (U.card:ℝ)⁻¹*∑ j ∈ U, (z ⬝ᵥ g j - v)^2 = _ - v^2
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const,nsmul_eq_mul,mean]
  field_simp
  ring

private theorem centeredBound (U : Finset (Fin N)) (hU : 0<U.card) (g : Fin N → Point d)
    {q t : ℝ} (hm : ‖group U vec g‖ ≤ t) (hs : ‖group U tensor g - eye d‖ ≤ q) (z : Point d) :
    |centeredForm U g z-PowerSketch.energy z| ≤ (q+t^2)*PowerSketch.energy z := by
  have h1 : |inner ℝ (tensor z) (group U tensor g) - PowerSketch.energy z| ≤ PowerSketch.energy z*q := by
    conv_lhs => rw [←tensorId z,←inner_sub_right]
    rw [←tensorEnergy]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
  have h2 : (z ⬝ᵥ meanU U g)^2 ≤ PowerSketch.energy z*t^2 := by
    rw [←ip, ←normVec,mul_comm (‖vec z‖^2),←mul_pow]
    have hh := (abs_real_inner_le_norm (vec z) (group U vec g)).trans
      (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
    simpa only [sq_abs,mul_comm t] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have en : 0 ≤ PowerSketch.energy z := Finset.sum_nonneg (fun i _ => sq_nonneg (z i))
  rw [centeredIdentity U hU]
  exact abs_le.mpr ⟨by nlinarith only [(abs_le.mp h1).1,h2],
    by nlinarith only [(abs_le.mp h1).2,sq_nonneg (z ⬝ᵥ meanU U g),mul_nonneg (sq_nonneg t) en]⟩

theorem centerObs (l : Fin N → Fin k) (μ : Fin k → Point d) (σ : Fin k → NNReal) (g : Fin N → Point d)
    (i : Fin k) (h : 0 < (fiber l i).card) :
    vec (center l (obs l μ σ g) i) = vec (μ i) + (σ i:ℝ) • group (fiber l i) vec g := by
  let U := fiber l i
  have hn : (U.card:ℝ) ≠ 0 := by exact_mod_cast h.ne'
  change ((U.card:ℝ)⁻¹ • ∑ j ∈ U, vec (obs l μ σ g j)) = vec (μ i) + _ • ((U.card:ℝ)⁻¹ • ∑ j ∈ U, vec (g j))
  have f (j : Fin N) (hj : j ∈ U) : vec (obs l μ σ g j) = vec (μ i)+(σ i:ℝ) • vec (g j) := by
    have hh := (Finset.mem_filter.mp hj).2
    simp only [obs,hh]; rfl
  rw [Finset.sum_congr rfl f,Finset.sum_add_distrib,Finset.sum_const,
    ← Finset.smul_sum,← Nat.cast_smul_eq_nsmul ℝ,smul_add, smul_smul,inv_mul_cancel₀ hn,one_smul,smul_comm]

private theorem groupScale (l : Fin N → Fin k) (μ : Fin k → Point d) (σ : Fin k → NNReal)
    (g : Fin N → Point d) (i : Fin k) (h : 0 < (fiber l i).card) (z : Point d) :
    centeredForm (fiber l i) (obs l μ σ g) z = (σ i:ℝ)^2*centeredForm (fiber l i) g z := by
  have cv := congrArg WithLp.ofLp (centerObs l μ σ g i h)
  change center l (obs l μ σ g) i = μ i + (σ i:ℝ) • meanU (fiber l i) g at cv
  unfold centeredForm
  have eq (j : Fin N) (hj : j ∈ fiber l i) : z ⬝ᵥ (obs l μ σ g j - meanU (fiber l i) (obs l μ σ g)) =
      (σ i:ℝ) * (z ⬝ᵥ (g j-meanU (fiber l i) g)) := by
    change z ⬝ᵥ (obs l μ σ g j - center l (obs l μ σ g) i) = _
    rw [cv, obs,(Finset.mem_filter.mp hj).2, add_sub_add_left_eq_sub, ← smul_sub, dotProduct_smul]
    rfl
  rw [Finset.sum_congr rfl (fun j hj => congrArg (·^2) (eq j hj))]
  simp only [mul_pow,← Finset.mul_sum]; ring

private theorem withinGroup (l : Fin N → Fin k) (X : Fin N → Point d)
    (hc : ∀ i, 0 < (fiber l i).card) (z : Point d) :
    within l X z = ∑ i, weight l i*centeredForm (fiber l i) X z := by
  rw [within,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  unfold weight centeredForm center
  field_simp [show ((fiber l i).card:ℝ) ≠ 0 by exact_mod_cast (hc i).ne']

/-- The comparison scalar uses the actual label frequencies and is independent of the means. -/
theorem levelRange (l : Fin N → Fin k) (σ : Fin k → NNReal) (hN : 0<N) {lo hi : ℝ}
    (hlo : 0 ≤ lo) (lower : ∀ i, lo ≤ σ i) (upper : ∀ i, (σ i:ℝ) ≤ hi) :
    lo^2 ≤ level l σ ∧ level l σ ≤ hi^2 := by
  unfold level
  have loe : lo^2 = ∑ i, weight l i * lo^2 := by rw [← Finset.sum_mul,weightsSum l hN,one_mul]
  have hie : hi^2 = ∑ i, weight l i * hi^2 := by rw [← Finset.sum_mul,weightsSum l hN,one_mul]
  constructor
  · rw [loe]; exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo (lower i) 2) (weightNonneg l i)
  · rw [hie]; exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (σ i).coe_nonneg (upper i) 2) (weightNonneg l i)

/-- The deterministic certificate on the observable cloud together with its
latent group statistics. Both spectral inequalities hold on all directions. -/
structure Good (l : Fin N → Fin k) (X : Fin N → Point d) (p : Parameters k d) (lo b w : ℝ) : Prop where
  weights : ∀ i, w ≤ weight l i
  means : ∀ i, ‖vec (center l X i)-vec (p.center i)‖ ≤ b*lo
  lower : lo^2 ≤ level l p.scale
  bounded : ∀ z, |within l X z-level l p.scale*PowerSketch.energy z| ≤ b*lo^2*PowerSketch.energy z

private theorem goodOfBounds (l : Fin N → Fin k) (p : Parameters k d) (g : Fin N → Point d)
    {lo R b t w : ℝ} (hN : 0<N) (hlo : 0 < lo) (lower : ∀ i, lo ≤ p.scale i)
    (upper : ∀ i, (p.scale i:ℝ) ≤ R*lo)
    (hgroup : ∀ i, 0<(fiber l i).card) (hw : ∀ i,w ≤ weight l i)
    (ht : 0 ≤ t) (hmean : R*t ≤ b) (hcov : R^2*(t+t^2) ≤ b)
    (meanB : ∀ i, ‖group (fiber l i) vec g‖ ≤ t)
    (momentB : ∀ i, ‖group (fiber l i) tensor g-eye d‖ ≤ t) :
    Good l (obs l p.center p.scale g) p lo b w := by
  have levels := levelRange l p.scale hN hlo.le lower upper
  refine ⟨hw,?_,levels.1,?_⟩
  · intro i
    rw [centerObs l _ _ g i (hgroup i),add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (p.scale i).coe_nonneg]
    exact (mul_le_mul (upper i) (meanB i) (norm_nonneg _) ((p.scale i).coe_nonneg.trans (upper i))).trans
      (by nlinarith only [mul_le_mul_of_nonneg_right hmean hlo.le])
  · intro z
    let E := PowerSketch.energy z
    have Epos : 0 ≤ E := Finset.sum_nonneg fun i _ => sq_nonneg (z i)
    have err (i : Fin k) := centeredBound (fiber l i) (hgroup i) g (meanB i) (momentB i) z
    have Tpos : 0 ≤ t+t^2 := by positivity
    have diff : within l (obs l p.center p.scale g) z-level l p.scale*E =
        ∑ i, weight l i*(p.scale i:ℝ)^2*(centeredForm (fiber l i) g z-E) := by
      rw [withinGroup l _ hgroup,level,Finset.sum_mul,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [groupScale l _ _ g i (hgroup i)]; ring
    change |_ - _*E| ≤ _*E
    rw [diff]
    calc
      _ ≤ ∑ i, |weight l i*(p.scale i:ℝ)^2*(centeredForm (fiber l i) g z-E)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, weight l i*(p.scale i:ℝ)^2*((t+t^2)*E) := by
        apply Finset.sum_le_sum; intro i _
        rw [abs_mul,abs_of_nonneg (mul_nonneg (weightNonneg l i) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left (err i) (mul_nonneg (weightNonneg l i) (sq_nonneg _))
      _ = level l p.scale*((t+t^2)*E) := by rw [level,Finset.sum_mul]
      _ ≤ (R*lo)^2*((t+t^2)*E) := mul_le_mul_of_nonneg_right levels.2 (mul_nonneg Tpos Epos)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcov (sq_nonneg lo)) Epos]

/-- A fixed allocation of labels with at least H points per group. Neither the
rotated direction nor the location of the components appears in this bound. -/
theorem conditionalFailure (l : Fin N → Fin k) (p : Parameters k d) {H : ℕ} (hH : 0<H)
    (hd : 0<d) (hN : 0<N) (many : ∀ i, H ≤ (fiber l i).card)
    {lo R b t w : ℝ} (hlo : 0 < lo) (lower : ∀ i, lo ≤ p.scale i)
    (upper : ∀ i, (p.scale i:ℝ) ≤ R*lo) (hw : ∀ i,w ≤ weight l i)
    (ht : 0 < t) (hmean : R*t ≤ b) (hcov : R^2*(t+t^2) ≤ b) :
    (Sampling.tape (Screen.gaussianPanel d) N).real
      {g | ¬Good l (obs l p.center p.scale g) p lo b w} ≤ (k:ℝ)*(d*(d+3:ℝ))/(H*t^2) := by
  let P := Sampling.tape (Screen.gaussianPanel d) N
  let A (i : Fin k) := {g : Fin N → Point d | t ≤ ‖group (fiber l i) vec g‖}
  let B (i : Fin k) := {g : Fin N → Point d | t ≤ ‖group (fiber l i) tensor g-eye d‖}
  have somePos (i) := hH.trans_le (many i)
  have inc : {g | ¬Good l (obs l p.center p.scale g) p lo b w} ⊆ ⋃ i, A i ∪ B i := by
    intro g hg
    by_contra hx
    have nor (i : Fin k) : g ∉ A i ∪ B i := fun q => hx (mem_iUnion.mpr ⟨i,q⟩)
    exact hg (goodOfBounds l p g hN hlo lower upper somePos hw ht.le hmean hcov
      (fun i => le_of_lt (lt_of_not_ge (fun h => nor i (Or.inl h))))
      (fun i => le_of_lt (lt_of_not_ge (fun h => nor i (Or.inr h)))))
  obtain ⟨mv,meanV,varV⟩ := vecMoments d
  obtain ⟨mq,meanQ,varQ⟩ := tensorMoments d hd
  have each (i : Fin k) : P.real (A i ∪ B i) ≤ (d:ℝ)*(d+3)/(H*t^2) := by
    let U := fiber l i
    have den : (0:ℝ) < H*t^2 := by positivity
    have denstep : (H:ℝ)*t^2 ≤ U.card*t^2 := by gcongr; exact_mod_cast many i
    have av := groupTail U (somePos i) vec (mvec d) mv varV.le ht
    have aq := groupTail U (somePos i) tensor (mtensor d) mq varQ.le ht
    rw [meanV] at av
    simp only [sub_zero] at av
    rw [meanQ] at aq
    have v : P.real (A i) ≤ (d:ℝ)/(H*t^2) := av.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) den denstep)
    have q : P.real (B i) ≤ (d:ℝ)*(d+2)/(H*t^2) := aq.trans (div_le_div_of_nonneg_left (by positivity) den denstep)
    exact (measureReal_union_le _ _).trans ((add_le_add v q).trans_eq (by ring))
  refine (measureReal_mono (μ:=P) inc).trans ((measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
    fun i _ => each i).trans_eq ?_))
  simp; ring

/-- Direct second-moment lower-tail estimate for empirical mixture weights. -/
theorem weightFailure (p : Parameters k d) {w : ℝ} (hw : 0<w) (hp : ∀ i, 2*w ≤ p.weight i)
    (hN : 0<N) :
    (Sampling.tape (PhaseRecovery.labelLaw p) N).real {l | ∃ i, weight l i < w} ≤ k/(N*w^2) := by
  classical
  let ν := PhaseRecovery.labelLaw p
  let P := Sampling.tape ν N
  let ev (i : Fin k) := {l : Fin N → Fin k | weight l i < w}
  have per (i : Fin k) : P.real (ev i) ≤ 1/((N:ℝ)*w^2) := by
    let Y := ({i}:Set (Fin k)).indicator (fun _ => (1:ℝ))
    have bounded (u : Fin k) : ‖Y u‖ ≤ 1 := by by_cases h : u=i <;> simp [Y,h]
    have lp : MemLp Y 2 ν := MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1 (ae_of_all _ bounded)
    have μ : ∫ z, Y z ∂ν = (p.weight i:ℝ) := by
      rw [show Y = ({i} : Set (Fin k)).indicator 1 from rfl,integral_indicator_one (measurableSet_singleton _)]
      simp [ν,measureReal_def,PhaseRecovery.labelMass]
    have mom : variance Y ν ≤ 1 := by
      apply (variance_le_expectation_sq lp.aestronglyMeasurable).trans
      have bo : ∀ i, Y i^2 ≤ 1 := fun j => by simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) (bounded j) 2
      exact (integral_mono lp.integrable_sq (integrable_const (1:ℝ)) bo).trans_eq (by simp)
    have eq (l : Fin N → Fin k) : Empirical.batchMean Y l = weight l i := by
      simp [Empirical.batchMean,Y,Set.indicator_apply,weight,fiber,div_eq_inv_mul]
    have ineq := meas_ge_le_variance_div_sq (Empirical.batchMean_memLp (n:=N) lp) hw
    rw [Empirical.scalar_batchMean_expectation lp hN,μ,Empirical.scalar_batchMean_variance lp hN] at ineq
    let E := {l : Fin N → Fin k | w ≤ |Empirical.batchMean Y l - p.weight i|}
    have sub : ev i ⊆ E := by intro l hl; change w ≤ |_|; rw [eq]; change weight l i < w at hl; linarith [neg_le_abs (weight l i - p.weight i),hp i]
    have tr := ENNReal.toReal_mono ENNReal.ofReal_ne_top ineq
    rw [ENNReal.toReal_ofReal (div_nonneg (div_nonneg (variance_nonneg Y ν) (Nat.cast_nonneg N)) (sq_nonneg w))] at tr
    exact (measureReal_mono (μ:=P) sub).trans ((show P.real E ≤ variance Y ν / N / w^2 from tr).trans
      ((div_le_div_of_nonneg_right (div_le_div_of_nonneg_right mom (Nat.cast_nonneg N)) (sq_nonneg w)).trans_eq (by ring)))
  rw [show {l : Fin N → Fin k | ∃ i, weight l i < w} = ⋃ i, ev i by ext; simp [ev]]
  exact (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ => per i).trans_eq (by simp [div_eq_mul_inv]))

/-- Uniformly integrate a conditional bound over a finite collection of labels.
The bound also applies to possibly nonmeasurable sections using finite unions. -/
private theorem mix {I X : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace X] (π : Measure I) [IsProbabilityMeasure π] (μ : Measure X) [IsProbabilityMeasure μ]
    (F : I → Set X) {b : ℝ} (hf : ∀ i, μ.real (F i) ≤ b) :
    (π.prod μ).real {v : I × X | v.2 ∈ F v.1} ≤ b := by
  classical
  have sub : {v : I × X | v.2 ∈ F v.1} ⊆ ⋃ i : I, ({i} : Set I) ×ˢ F i :=
    fun v hv => mem_iUnion.mpr ⟨v.1,rfl,hv⟩
  calc
    _ ≤ _ := (measureReal_mono (μ:=π.prod μ) sub).trans (measureReal_iUnion_fintype_le _)
    _ ≤ ∑ i,π.real {i}*b := Finset.sum_le_sum fun i _ => (measureReal_prod_prod _ _).trans_le (mul_le_mul_of_nonneg_left (hf i) measureReal_nonneg)
    _ = _ := by rw [←Finset.sum_mul,sum_measureReal_singleton]; simp

/-- For fixed labels the certificate is a closed condition, including the
simultaneous quadratic inequalities over the continuum of directions. -/
theorem closedGood (l : Fin N → Fin k) (p : Parameters k d) (lo b w : ℝ) :
    IsClosed {X : Fin N → Point d | Good l X p lo b w} := by
  classical
  have cv (i : Fin k) : Continuous (fun X : Fin N → Point d => vec (center l X i)) := by
    change Continuous (fun X : Fin N → Point d => ((fiber l i).card:ℝ)⁻¹ • ∑ j ∈ fiber l i, vec (X j))
    unfold vec
    fun_prop
  have cc (i : Fin k) : Continuous (fun X : Fin N → Point d => center l X i) := (PiLp.continuous_ofLp 2 _).comp (cv i)
  have cw (z : Point d) : Continuous (fun X => within l X z) := by
    unfold within dotProduct
    fun_prop
  have M (i : Fin k) : IsClosed {X : Fin N → Point d | ‖vec (center l X i)-vec (p.center i)‖ ≤ b*lo} :=
    isClosed_le ((cv i).sub continuous_const).norm continuous_const
  have S (z : Point d) : IsClosed {X : Fin N → Point d |
      |within l X z-level l p.scale*PowerSketch.energy z| ≤ b*lo^2*PowerSketch.energy z} :=
    isClosed_le ((cw z).sub continuous_const).abs continuous_const
  by_cases base : (∀ i, w ≤ weight l i) ∧ lo^2 ≤ level l p.scale
  · convert (isClosed_iInter M).inter (isClosed_iInter S) using 1
    ext X
    simp only [mem_setOf_eq,mem_inter_iff,mem_iInter]
    exact ⟨fun h => ⟨h.means,h.bounded⟩,fun h => ⟨base.1,h.1,base.2,h.2⟩⟩
  · convert (isClosed_empty : IsClosed (∅ : Set (Fin N → Point d))) using 1
    ext X
    change Good l X p lo b w ↔ False
    exact ⟨fun h => base ⟨h.weights,h.lower⟩,False.elim⟩

theorem measurableTaggedGood (p : Parameters k d) (lo b w : ℝ) :
    MeasurableSet {x : Fin N → Fin k × Point d | Good (fun j => (x j).1) (fun j => (x j).2) p lo b w} := by
  let labels (x : Fin N → Fin k × Point d) := fun j => (x j).1
  let points (x : Fin N → Fin k × Point d) := fun j => (x j).2
  have ml : Measurable labels := measurable_pi_lambda _ (fun j => measurable_fst.comp (measurable_pi_apply j))
  have mx : Measurable points := measurable_pi_lambda _ (fun j => measurable_snd.comp (measurable_pi_apply j))
  have eq : {x | Good (labels x) (points x) p lo b w} =
      ⋃ l, (labels ⁻¹' {l}) ∩ (points ⁻¹' {X | Good l X p lo b w}) := by ext x; simp
  rw [show {x : Fin N → Fin k × Point d | Good (fun j => (x j).1) (fun j => (x j).2) p lo b w}
     = {x | Good (labels x) (points x) p lo b w} by rfl,eq]
  exact MeasurableSet.iUnion fun l => (ml (measurableSet_singleton l)).inter (mx (closedGood l p lo b w).measurableSet)

/-- The calibration sample has the planted joint law, and its projection to the
raw points is exactly the learner's iid tape. -/
theorem taggedFailure (p : Parameters k d) {H : ℕ} (hH : 0<H) (hd : 0<d) (hN : 0<N)
    {lo R b t w : ℝ} (hlo : 0<lo) (lower : ∀ i, lo ≤ p.scale i) (upper : ∀ i, (p.scale i:ℝ) ≤ R*lo)
    (hw : 0<w) (hp : ∀ i, 2*w ≤ p.weight i) (hmin : H ≤ w*N) (ht : 0<t)
    (hmean : R*t ≤ b) (hcov : R^2*(t+t^2) ≤ b) :
    (Sampling.tape (Latent.oneDraw p) N).real {x | ¬Good (fun j => (x j).1) (fun j => (x j).2) p lo b w}
      ≤ k/(N*w^2) + (k:ℝ)*(d*(d+3:ℝ))/(H*t^2) := by
  classical
  let π := Sampling.tape (PhaseRecovery.labelLaw p) N
  let γ := Sampling.tape (Screen.gaussianPanel d) N
  let B : Set (Fin N → Fin k) := {l | ∃ i, weight l i < w}
  let F (l : Fin N → Fin k) : Set (Fin N → Point d) := if ∀ i, w ≤ weight l i then
      {g | ¬Good l (obs l p.center p.scale g) p lo b w} else ∅
  have per (l : Fin N → Fin k) : γ.real (F l) ≤ (k:ℝ)*(d*(d+3:ℝ))/(H*t^2) := by
    by_cases ok : ∀ i, w ≤ weight l i
    · have ns (i) : H ≤ (fiber l i).card := by
        exact_mod_cast hmin.trans ((le_div_iff₀ (by exact_mod_cast hN : (0:ℝ)<N)).mp (ok i))
      simpa [F,ok,γ] using conditionalFailure l p hH hd hN ns hlo lower upper ok ht hmean hcov
    · simp [F,ok]; positivity
  let E := {x : Fin N → Fin k × Point d | ¬Good (fun j => (x j).1) (fun j => (x j).2) p lo b w}
  have me : MeasurableSet E := (measurableTaggedGood p lo b w).compl
  let generate := fun a : (Fin N → Fin k) × (Fin N → Point d) => fun j => PhaseRecovery.makeLabeled p (a.1 j,a.2 j)
  have prop : generate ⁻¹' E ⊆ (B ×ˢ univ) ∪ {v | v.2 ∈ F v.1} := by
    intro v hv
    by_cases h : ∀ i,w ≤ weight v.1 i
    · right; simpa [F,h] using (show ¬Good v.1 (obs v.1 p.center p.scale v.2) p lo b w from hv)
    · left; exact ⟨by simpa [B] using h,trivial⟩
  have law := (PhaseRecovery.coupledPanelLaw p N).measure_preimage me.nullMeasurableSet
  change (Sampling.tape (Latent.oneDraw p) N).real E ≤ _
  rw [show (Sampling.tape (Latent.oneDraw p) N).real E = (π.prod γ).real (generate ⁻¹' E)
      from congrArg ENNReal.toReal law.symm]
  refine (measureReal_mono (μ:=π.prod γ) prop).trans ((measureReal_union_le _ _).trans (add_le_add ?_ (mix π γ F per)))
  rw [measureReal_prod_prod,measureReal_univ_eq_one,mul_one]
  exact weightFailure p hw hp hN

/-- A public polynomial sample schedule. The standardized Gaussian moment
tolerance is the reciprocal of toleranceDen. -/
def toleranceDen (s R : ℕ) := 2000000*s*R^2
def groupSize (k d s R : ℕ) := 1000*(1+k+k*d*(d+3))*(toleranceDen s R)^2
def sampleSize (k d s R : ℕ) := 2*s*groupSize k d s R

/-- A single degree-ten majorant in the sum of the public inputs. -/
theorem sampleSizeBound (k d s R : ℕ) :
    sampleSize k d s R ≤ 48000000000000000*(k+d+s+R+1)^10 := by
  let S := k+d+s+R+1
  have hk : k≤S := by dsimp [S]; omega
  have hd : d≤S := by dsimp [S]; omega
  have hs : s≤S := by dsimp [S]; omega
  have hr : R≤S := by dsimp [S]; omega
  have ho : 1≤S := by dsimp [S]; omega
  have hh : d+3≤4*S := by omega
  have sp : S ≤ S^3 := le_self_pow ho (by decide)
  have a : k*d*(d+3) ≤ 4*S^3 := by
    calc
      _ ≤ S*S*(4*S) := Nat.mul_le_mul (Nat.mul_le_mul hk hd) hh
      _ = _ := by ring
  have b : 1+k+k*d*(d+3) ≤ 6*S^3 := by omega
  change 2*s*(1000*(1+k+k*d*(d+3))*(2000000*s*R^2)^2) ≤ _*S^10
  calc
    _ ≤ 2*S*(1000*(6*S^3)*(2000000*S*S^2)^2) := by gcongr
    _ = _ := by ring

/-- The concrete iid calibration tape has failure probability at most 1/500.
The schedule depends only on the public bounds and the two dimensions. -/
theorem publicFailure (p : Parameters k d) {s R : ℕ} (hs : 1≤s) (hR : 1≤R) (hd : 0<d)
    {lo : ℝ} (hlo : 0<lo) (lower : ∀ i, lo ≤ p.scale i) (upper : ∀ i, (p.scale i:ℝ) ≤ R*lo)
    (hp : ∀ i, 1/(s:ℝ) ≤ p.weight i) :
    (Sampling.tape (Latent.oneDraw p) (sampleSize k d s R)).real
      {x | ¬Good (fun j => (x j).1) (fun j => (x j).2) p lo (1/(1000000*s)) (1/(2*s))} ≤ 1/500 := by
  let D := toleranceDen s R
  let H := groupSize k d s R
  let N := sampleSize k d s R
  let w := 1/(2*s:ℝ)
  let b := 1/(1000000*s:ℝ)
  let t := 1/(D:ℝ)
  have sp : (0:ℝ)<s := by exact_mod_cast (show 0<s by omega)
  have rp : (1:ℝ)≤R := by exact_mod_cast hR
  have rpow : (1:ℝ)≤(R:ℝ)^2 := by nlinarith only [rp,sq_nonneg ((R:ℝ)-1)]
  have dval : (D:ℝ)=2000000*(s:ℝ)*(R:ℝ)^2 := by dsimp [D,toleranceDen]; push_cast; ring
  have dp : (0:ℝ)<D := by rw [dval]; positivity
  have hval : (H:ℝ)=1000*(1+(k:ℝ)+(k:ℝ)*d*(d+3))*(D:ℝ)^2 := by dsimp [H,D,groupSize]; push_cast; ring
  have hpos : (0:ℝ)<H := by rw [hval]; positivity
  have nval : (N:ℝ)=2*(s:ℝ)*(H:ℝ) := by dsimp [N,H,sampleSize]; push_cast; ring
  have npos : (0:ℝ)<N := by rw [nval]; positivity
  have ht : 0<t := by exact one_div_pos.mpr dp
  have rpos : (0:ℝ)<R := lt_of_lt_of_le zero_lt_one rp
  have hh : (R:ℝ)^2*t = b/2 := by
    dsimp [t,b]; rw [dval]; field_simp; ring
  have dpNat : 0 < D := by exact_mod_cast dp
  have d1 : (1:ℝ) ≤ D := by exact_mod_cast dpNat
  have ts : t≤1 := by
    dsimp [t]; apply (div_le_iff₀ dp).mpr
    simpa using d1
  have hm : (R:ℝ)*t ≤ b := by
    have step : (R:ℝ) ≤ (R:ℝ)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr rp) rpos.le]
    have bpos : 0≤b := by dsimp [b]; positivity
    linarith only [mul_le_mul_of_nonneg_right step ht.le,hh,bpos]
  have hc : (R:ℝ)^2*(t+t^2) ≤ b := by
    have sq : t^2 ≤ t := by nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ts)]
    linarith only [mul_le_mul_of_nonneg_left sq (sq_nonneg (R:ℝ)),hh, mul_add ((R:ℝ)^2) t (t^2)]
  have wt : ∀ i, 2*w ≤ p.weight i := by
    intro i
    convert hp i using 1
    dsimp [w]; field_simp
  have hn : (H:ℝ) ≤ w*N := by dsimp [w]; rw [nval]; apply le_of_eq; field_simp
  have lw : 0<w := by dsimp [w]; positivity
  have result := taggedFailure (N:=N) p (H:=H) (by exact_mod_cast hpos) hd (by exact_mod_cast npos) hlo lower upper lw wt hn ht hm hc
  have ks : 0 ≤ (k:ℝ)*d*(d+3) := by positivity
  have ds : 2*(s:ℝ) ≤ (D:ℝ)^2 := by
    have sd : 2*(s:ℝ) ≤ (D:ℝ) := by rw [dval]; nlinarith only [mul_le_mul_of_nonneg_left rpow sp.le,sp.le]
    exact sd.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr d1) dp.le])
  have ca : (k:ℝ)/(N*w^2) ≤ 1/1000 := by
    rw [div_le_div_iff₀ (mul_pos npos (sq_pos_of_pos lw)) (by norm_num)]
    dsimp [w]; rw [nval]
    field_simp
    rw [hval]
    nlinarith only [mul_le_mul_of_nonneg_left ds (Nat.cast_nonneg k),sq_nonneg (D:ℝ),
      mul_nonneg ks (sq_nonneg (D:ℝ)),sp, mul_nonneg (Nat.cast_nonneg k) sp.le]
  have cb : (k:ℝ)*(d*(d+3:ℝ))/(H*t^2) ≤ 1/1000 := by
    rw [div_le_div_iff₀ (mul_pos hpos (sq_pos_of_pos ht)) (by norm_num)]
    dsimp [t]; rw [hval]; field_simp
    nlinarith only [sq_nonneg (D:ℝ), mul_nonneg (Nat.cast_nonneg k) (sq_nonneg (D:ℝ))]
  exact result.trans ((add_le_add ca cb).trans_eq (by norm_num))

end SeparatedGMM.AffineSampling
