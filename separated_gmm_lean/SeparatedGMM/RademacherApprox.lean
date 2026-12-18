import SeparatedGMM.MixtureJitter
import SeparatedGMM.Adaptive
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Quantitative approximation of the normalized fair signs on their actual finite tape. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology NNReal
namespace SeparatedGMM.RademacherApprox
open ScalarSimulator
private abbrev G := gaussianReal 0 1
private abbrev P := fair.map sign
private theorem msign : Measurable sign := Measurable.of_discrete
private instance : IsProbabilityMeasure P := Measure.isProbabilityMeasure_map msign.aemeasurable

private theorem boundedIntegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (mf : Measurable f) {M : ℝ} (hf : ∀ x, |f x| ≤ M) :
    Integrable f μ :=
  (MemLp.of_bound mf.aestronglyMeasurable M (ae_of_all _ hf) : MemLp f 1 μ).integrable le_rfl

private theorem splitTest {n : ℕ} (ν : Fin (n+1) → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (j : Fin (n+1)) (f : ℝ → ℝ) (mf : Measurable f) (hf : ∀ x, |f x| ≤ 1) :
    (∫ x, f (∑ i, x i) ∂Measure.pi ν) =
      ∫ y : Fin n → ℝ, ∫ z, f ((∑ i, y i)+z) ∂ν j ∂Measure.pi (ν ∘ j.succAbove) := by
  haveI (i : Fin n) : IsProbabilityMeasure ((ν ∘ j.succAbove) i) := inferInstanceAs (IsProbabilityMeasure (ν _))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j
  let F (p : ℝ × (Fin n → ℝ)) := f ((∑ i, p.2 i)+p.1)
  have eq (x : Fin (n+1) → ℝ) : f (∑ i, x i) = F (e x) := by
    rw [Fin.sum_univ_succAbove x j]
    change f (x j + _) = f (_ + x j)
    rw [add_comm]
    rfl
  have mF : Measurable F := by unfold F; fun_prop
  have iF : Integrable F ((ν j).prod (Measure.pi (ν ∘ j.succAbove))) :=
    boundedIntegral mF (fun p => hf _)
  simp_rw [eq]
  rw [(measurePreserving_piFinSuccAbove ν j).integral_comp' F]
  exact integral_prod_symm _ iF

private theorem compareTape {n : ℕ} (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : ℝ → ℝ) (mf : Measurable f) (hf : ∀ x, |f x| ≤ 1) {ε : ℝ}
    (one : ∀ a, |(∫ x, f (a+x) ∂μ) - ∫ x, f (a+x) ∂ν| ≤ ε) :
    |(∫ x : Fin n → ℝ, f (∑ i, x i) ∂Empirical.batchLaw μ n) -
      ∫ x : Fin n → ℝ, f (∑ i, x i) ∂Empirical.batchLaw ν n| ≤ n*ε := by
  classical
  cases n with
  | zero => simp [Empirical.batchLaw,integral_const]
  | succ n =>
    let law (m : ℕ) (i : Fin (n+1)) : Measure ℝ := if i.val < m then μ else ν
    haveI (m) (i) : IsProbabilityMeasure (law m i) := by dsimp [law]; split <;> infer_instance
    let H (m : ℕ) := ∫ x : Fin (n+1) → ℝ, f (∑ i, x i) ∂Measure.pi (law m)
    have step (m : ℕ) (hm : m < n+1) : |H (m+1)-H m| ≤ ε := by
      let j : Fin (n+1) := ⟨m,hm⟩
      have tail : law (m+1) ∘ j.succAbove = law m ∘ j.succAbove := by
        funext i
        have ne : (j.succAbove i).val ≠ m := fun h => Fin.succAbove_ne j i (Fin.ext h)
        dsimp [law,Function.comp_def]
        by_cases h : (j.succAbove i).val < m
        · simp [h,Nat.lt_succ_of_lt h]
        · simp [h,show ¬(j.succAbove i).val<m+1 by omega]
      haveI (i : Fin n) : IsProbabilityMeasure ((law m ∘ j.succAbove) i) := inferInstanceAs (IsProbabilityMeasure (law m _))
      unfold H
      rw [splitTest (law (m+1)) j f mf hf,splitTest (law m) j f mf hf,tail]
      have im (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : Integrable
          (fun y : Fin n → ℝ => ∫ z, f ((∑ i, y i)+z) ∂ρ) (Measure.pi (law m ∘ j.succAbove)) := by
        apply Integrable.integral_prod_left (f:=fun p : (Fin n → ℝ) × ℝ => f ((∑ i, p.1 i)+p.2))
        apply boundedIntegral (M:=1)
        · fun_prop
        · exact fun p => hf _
      have e₁ : law (m+1) j = μ := by simp [law,j]
      have e₂ : law m j = ν := by simp [law,j]
      rw [e₁,e₂,←integral_sub (im μ) (im ν)]
      simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
        (μ:=Measure.pi (law m ∘ j.succAbove)) (C:=ε)
        (f:=fun y : Fin n → ℝ => (∫ x, f ((∑ i, y i)+x) ∂μ) - ∫ x, f ((∑ i, y i)+x) ∂ν)
        (ae_of_all _ (fun y : Fin n → ℝ => one (∑ i, y i)))
    have tel (m) (hm : m ≤ n+1) : |H m - H 0| ≤ m*ε := by
      induction m with
      | zero => simp
      | succ m ih =>
        calc
          _ ≤ |H (m+1)-H m| + |H m-H 0| := abs_sub_le .. 
          _ ≤ ε + m*ε := add_le_add (step m hm) (ih (by omega))
          _ = _ := by push_cast; ring
    simpa [H,law,Fin.isLt,Empirical.batchLaw] using tel (n+1) le_rfl

private theorem fairEval (f : ℝ → ℝ) (mf : Measurable f) :
    (∫ x, f x ∂P) = (f 1 + f (-1))/2 := by
  rw [integral_map msign.aemeasurable mf.aestronglyMeasurable]
  have integr (b : Bool) : Integrable (fun b => f (sign b)) ((2:ℝ≥0∞)⁻¹ • Measure.dirac b) :=
    (integrable_dirac (by finiteness)).smul_measure (by finiteness)
  rw [fair,integral_add_measure (integr true) (integr false)]
  simp [integral_smul_measure,sign]
  ring

/-- Matching the first two moments cancels the quadratic Taylor polynomial
for the actual fair sign and standard Gaussian. -/
private theorem replaceOne (f : ℝ → ℝ) (mf : Measurable f) (hf : ∀ x, |f x| ≤ 1)
    (a b c : ℝ) {D : ℝ} (hD : 0 ≤ D)
    (res : ∀ x, |f x - (a + b*x + c*x^2)| ≤ D*|x|^3) :
    |(∫ x, f x ∂P) - ∫ x, f x ∂G| ≤ 5*D := by
  let poly (x : ℝ) := a+b*x+c*x^2
  have r1 := abs_le.mp (res 1)
  have r2 := abs_le.mp (res (-1))
  norm_num at r1 r2
  have p : |(∫ x, f x ∂P) - (a+c)| ≤ D := by
    rw [fairEval f mf,abs_le]; constructor <;> linarith [r1.1,r1.2,r2.1,r2.2]
  have i1 : Integrable (fun x : ℝ => x) G := (memLp_id_gaussianReal' (μ:=0) (v:=1) 1 (by norm_num)).integrable le_rfl
  have ik (k : ℕ) (hk : k ≠ 0) : Integrable (fun x : ℝ => ‖x‖^k) G :=
    (memLp_id_gaussianReal' (μ:=0) (v:=1) k (by simp)).integrable_norm_pow hk
  have i2 : Integrable (fun x : ℝ => x^2) G := by simpa [Real.norm_eq_abs] using ik 2 (by decide)
  have i4 : Integrable (fun x : ℝ => x^4) G := by
    simpa only [Real.norm_eq_abs,show (4:ℕ)=2*2 by decide,pow_mul,sq_abs] using ik 4 (by decide)
  have iP : Integrable poly G := ((integrable_const a).add (i1.const_mul b)).add (i2.const_mul c)
  have h2 : (∫ x : ℝ, x^2 ∂G) = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hv
    simpa using hv
  have ep : (∫ x, poly x ∂G) = a+c := by
    unfold poly
    have iAB : Integrable (fun x : ℝ => a+b*x) G := (integrable_const a).add (i1.const_mul b)
    rw [integral_add iAB (i2.const_mul c),
      integral_add (integrable_const a) (i1.const_mul b),integral_const_mul,integral_const_mul,h2]
    simp
  have g : |(∫ x, f x ∂G) - (a+c)| ≤ 4*D := by
    rw [← ep,←integral_sub (boundedIntegral mf hf) iP]
    have pt (x : ℝ) : |f x-poly x| ≤ D*(1+x^4) := by
      apply (res x).trans
      gcongr
      have w := abs_nonneg x
      have h4 : |x|^4 = x^4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]
      rw [← h4]
      by_cases h : |x| ≤ 1
      · exact le_add_of_le_of_nonneg (pow_le_one₀ w h) (by positivity)
      · nlinarith [mul_nonneg (pow_nonneg w 3) (sub_nonneg.mpr (le_of_not_ge h))]
    calc
      _ ≤ ∫ x, |f x-poly x| ∂G := abs_integral_le_integral_abs
      _ ≤ ∫ x, D*(1+x^4) ∂G := integral_mono ((boundedIntegral mf hf).sub iP).abs
        (((integrable_const (1:ℝ)).add i4).const_mul D) pt
      _ = 4*D := by rw [integral_const_mul,integral_add (integrable_const _) i4,Empirical.gaussian_fourth_moment]; simp;ring
  calc
    _ ≤ |(∫ x, f x ∂P) - (a+c)| + |(a+c)-∫ x, f x ∂G| := abs_sub_le ..
    _ ≤ D+4*D := add_le_add p (by rwa [abs_sub_comm])
    _ = _ := by ring


private def normSum (n : ℕ) (x : Fin n → ℝ) := (∑ i, x i) / Real.sqrt n

private theorem normalTape (n : ℕ) (hn : 0 < n) :
    MeasurePreserving (normSum n) (Empirical.batchLaw G n) G := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he := measurePreserving_funUnique G (Fin 1)
  have lift := measurePreserving_pi (fun _ : Fin n => G)
    (fun _ : Fin n => GaussianOperator.γ (Fin 1)) (fun _ => he.symm e)
  have law := (he.comp (Adaptive.normalizedSumPreserves 1 n hn)).comp lift
  exact law

private theorem signTape (n : ℕ) (hn : 0 < n) :
    (Empirical.batchLaw P n).map (normSum n) = signsLaw n := by
  have hs := measurePreserving_pi (fun _ : Fin n => fair) (fun _ : Fin n => P)
    (fun _ => (⟨msign,rfl⟩ : MeasurePreserving sign fair P))
  have mN : Measurable (normSum n) := by unfold normSum; fun_prop
  change (Measure.pi (fun _ : Fin n => P)).map (normSum n) = (Empirical.batchLaw fair n).map (signs n)
  rw [← hs.map_eq,Measure.map_map mN hs.measurable]
  congr 1
  funext x
  exact (signs_eq n hn x).symm


private theorem thirdBound : ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, |iteratedDeriv 3 Real.smoothTransition x| ≤ K := by
  let F := iteratedDeriv 3 Real.smoothTransition
  have co : Continuous F := ContDiff.continuous_iteratedDeriv' 3 Real.smoothTransition.contDiff
  obtain ⟨a, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (s := Icc (0 : ℝ) 1)
    ⟨0, by norm_num⟩ co.abs.continuousOn
  refine ⟨|F a| + 1, by positivity, fun x => ?_⟩
  change |F x| ≤ _
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hmax hx).trans (by linarith)
  have : F x = 0 := by
    by_cases h : x < 0
    · have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => 0) :=
        (eventually_lt_nhds h).mono fun y hy => Real.smoothTransition.zero_of_nonpos hy.le
      simpa [F, iteratedDeriv_succ, iteratedDeriv_one] using he.iteratedDeriv_eq 3
    · have hh : 1 < x := by simpa [mem_Icc, le_of_not_gt h] using hx
      have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => 1) :=
        (eventually_gt_nhds hh).mono fun y hy => Real.smoothTransition.one_of_one_le hy.le
      simpa [F, iteratedDeriv_succ, iteratedDeriv_one] using he.iteratedDeriv_eq 3
  rw [this, abs_zero]; positivity

/-- A universal bound for the quadratic Taylor error of the smooth CDF cutoff. -/
theorem cutoffTaylor : ∃ K : ℝ, 0 < K ∧ ∀ a h : ℝ, ∃ B D : ℝ, ∀ x : ℝ,
    |Real.smoothTransition (a+h*x) - (Real.smoothTransition a+B*x+D*x^2)| ≤ K*|h|^3*|x|^3 := by
  obtain ⟨K,hK,H⟩ := thirdBound
  refine ⟨K,hK,fun a h => ⟨h*iteratedDeriv 1 Real.smoothTransition a,
    h^2*iteratedDeriv 2 Real.smoothTransition a/2,fun x => ?_⟩⟩
  let v := h*x
  let f (y : ℝ) := Real.smoothTransition (a+y)
  let g (y : ℝ) := f (v*y)
  have cf (n : ℕ) : ContDiff ℝ n f := Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)
  have cg (n : ℕ) : ContDiff ℝ n g := (cf n).comp (contDiff_const.mul contDiff_id)
  have dg (n : ℕ) (y : ℝ) : iteratedDeriv n g y = v^n * iteratedDeriv n Real.smoothTransition (a+v*y) := by
    unfold g; rw [iteratedDeriv_comp_const_mul (cf n)]
    simp only [f,iteratedDeriv_comp_const_add]
  have hw (n : ℕ) : iteratedDerivWithin n g (Icc 0 1) 0 = iteratedDeriv n g 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num)) (cg n).contDiffAt (by norm_num)
  obtain ⟨z, _, hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=2)
    (show (0:ℝ)<1 by norm_num) (cg 3).contDiffOn
  have pt : taylorWithinEval g 2 (Icc 0 1) 0 1 = Real.smoothTransition a +
      h*iteratedDeriv 1 Real.smoothTransition a*x +
      (h^2*iteratedDeriv 2 Real.smoothTransition a/2)*x^2 := by
    rw [taylorWithinEval_succ g 1, taylorWithinEval_succ g 0, taylor_within_zero_eval]
    simp only [hw,dg]; dsimp [g,f,v]; norm_num; ring
  rw [pt,dg] at hz
  change Real.smoothTransition (a+v*1) - _ = _ at hz
  rw [mul_one] at hz
  change |Real.smoothTransition (a+v) - _| ≤ _
  rw [hz]
  norm_num [Nat.factorial]
  simp only [abs_div, abs_mul, abs_pow, v, mul_pow]; rw [abs_of_pos (by norm_num : (0:ℝ)<6)]
  nlinarith only [mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg h) 3) (pow_nonneg (abs_nonneg x) 3))
    (sub_nonneg.mpr (H (a+h*x*z))), mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg h) 3)
    (pow_nonneg (abs_nonneg x) 3)) hK.le]



private theorem cutoffSandwich (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    μ.real (Iic (s-δ)) ≤ ∫ x, Real.smoothTransition ((s-x)/δ) ∂μ ∧
    (∫ x, Real.smoothTransition ((s-x)/δ) ∂μ) ≤ μ.real (Iic s) := by
  let f (x : ℝ) := Real.smoothTransition ((s-x)/δ)
  have cf : Continuous f := Real.smoothTransition.continuous.comp ((continuous_const.sub continuous_id).div_const δ)
  have hf : Integrable f μ := (integrable_const (1:ℝ)).mono' cf.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (Real.smoothTransition.nonneg _)).trans_le
      (Real.smoothTransition.le_one _))
  rw [← integral_indicator_one (μ:=μ) measurableSet_Iic, ← integral_indicator_one (μ:=μ) measurableSet_Iic]
  constructor
  · apply integral_mono ((integrable_const (1:ℝ)).indicator measurableSet_Iic) hf
    intro x
    by_cases hx : x ∈ Iic (s-δ)
    · rw [indicator_of_mem hx]
      have h : 1 ≤ (s-x)/δ := (le_div_iff₀ hδ).2 (by simpa using (show δ ≤ s-x by
        change x ≤ s-δ at hx; linarith))
      simp [f, Real.smoothTransition.one_of_one_le h]
    · rw [indicator_of_notMem hx]; exact Real.smoothTransition.nonneg _
  · apply integral_mono hf ((integrable_const (1:ℝ)).indicator measurableSet_Iic)
    intro x
    by_cases hx : x ∈ Iic s
    · rw [indicator_of_mem hx]; exact Real.smoothTransition.le_one _
    · rw [indicator_of_notMem hx]; change ¬ x ≤ s at hx
      exact (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (le_of_not_ge hx)) hδ.le)).le

private theorem normalCdfLipschitz (a b : ℝ) (hab : a ≤ b) :
    (gaussianReal 0 1).real (Iic b) ≤ (gaussianReal 0 1).real (Iic a) + (b-a) := by
  let ν := gaussianReal 0 1
  have gap : ν.real (Ioc a b) ≤ b-a := by
    have bound (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
      unfold gaussianPDFReal
      have e : Real.exp (-(x-0)^2/(2*(1:ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      have s : 1 ≤ Real.sqrt (2*Real.pi*(1:ℝ)) :=
        (Real.le_sqrt (by norm_num) (by positivity)).2 (by simp; linarith [Real.two_le_pi])
      exact (mul_le_of_le_one_right (by positivity) e).trans (inv_le_one_of_one_le₀ s)
    rw [measureReal_def,gaussianReal_apply_eq_integral 0 (by norm_num : (1:ℝ≥0) ≠ 0),
      ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
    calc
      _ ≤ ∫ _ : ℝ in Ioc a b, (1:ℝ) := integral_mono
        (integrable_gaussianPDFReal _ _).restrict (integrableOn_const (hs := by simp)) bound
      _ = _ := by simp [Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hab)]
  change ν.real (Iic b) ≤ _
  rw [← Iic_union_Ioc_eq_Iic hab]
  exact (measureReal_union_le _ _).trans (add_le_add_left gap _)

/-- Converting a uniform smooth-test estimate into a pointwise CDF estimate
uses only that the density of the standard Gaussian is bounded by one. -/
theorem cdfOfSmooth (μ : Measure ℝ) [IsProbabilityMeasure μ] {δ ε : ℝ} (hδ : 0 < δ)
    (test : ∀ s : ℝ, |(∫ x, Real.smoothTransition ((s-x)/δ) ∂μ) -
      (∫ x, Real.smoothTransition ((s-x)/δ) ∂gaussianReal 0 1)| ≤ ε) (t : ℝ) :
    |μ.real (Iic t) - (gaussianReal 0 1).real (Iic t)| ≤ ε+δ := by
  have lo := cutoffSandwich μ t hδ
  have hi := cutoffSandwich μ (t+δ) hδ
  have nl := cutoffSandwich (gaussianReal 0 1) t hδ
  have nh := cutoffSandwich (gaussianReal 0 1) (t+δ) hδ
  rw [add_sub_cancel_right] at hi
  have a := normalCdfLipschitz (t-δ) t (by linarith)
  have b := normalCdfLipschitz t (t+δ) (by linarith)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (test t)).1,lo.2,nl.1],
    by linarith [(abs_le.mp (test (t+δ))).2,hi.1,nh.2]⟩


/-- A direct quantitative CLT for the normalized sum of the implemented fair
signs. A cubic test-function remainder gives the uniform CDF rate
δ + K/(√n δ³), sufficient for a polynomial fair-bit budget. -/
theorem rademacherCDF : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 0 < n → ∀ δ : ℝ, 0 < δ → ∀ t : ℝ,
    |(signsLaw n).real (Iic t) - (gaussianReal 0 1).real (Iic t)| ≤
      K / (Real.sqrt n * δ^3) + δ := by
  obtain ⟨K,hK,taylor⟩ := cutoffTaylor
  refine ⟨5*K, by positivity,fun n hn δ hd t => cdfOfSmooth (signsLaw n) hd (fun s => ?_) t⟩
  let f (x : ℝ) := Real.smoothTransition ((s-x)/δ)
  let h : ℝ := -1/(Real.sqrt n*δ)
  let F (x : ℝ) := f (x/Real.sqrt n)
  have mf : Measurable f := Real.smoothTransition.continuous.measurable.comp (by fun_prop)
  have mF : Measurable F := by unfold F; fun_prop
  have bF (x : ℝ) : |F x| ≤ 1 := (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le
    (Real.smoothTransition.le_one _)
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have sp := Real.sqrt_pos.mpr hp
  have one (a : ℝ) : |(∫ x, F (a+x) ∂P) - ∫ x, F (a+x) ∂G| ≤ 5*(K*|h|^3) := by
    let u := (s-a/Real.sqrt n)/δ
    obtain ⟨b,c,ht⟩ := taylor u h
    apply replaceOne (fun x => F (a+x)) (by fun_prop) (fun x => bF _) (Real.smoothTransition u) b c (by positivity : 0 ≤ K*|h|^3)
    intro x
    convert ht x using 2
    change Real.smoothTransition _ - _ = Real.smoothTransition _ - _
    congr 2
    dsimp [u,h]
    field_simp
    ring
  have exchange := compareTape (n:=n) P G F mF bF one
  have mN : Measurable (normSum n) := by unfold normSum; fun_prop
  change |(∫ x, f x ∂signsLaw n) - ∫ x, f x ∂G| ≤ _
  rw [←signTape n hn, integral_map mN.aemeasurable mf.aestronglyMeasurable]
  conv_lhs => rhs; rw [←(normalTape n hn).map_eq,integral_map mN.aemeasurable mf.aestronglyMeasurable]
  apply exchange.trans_eq
  have eh : |h| = 1/(Real.sqrt n*δ) := by simp [h,abs_div,abs_of_pos (mul_pos sp hd)]
  rw [eh]
  field_simp
  nlinarith only [Real.sq_sqrt hp.le]


/-- A single integer constant works for every requested CDF accuracy. -/
theorem polynomialCDF : ∃ A : ℕ, 1 ≤ A ∧ ∀ (n : ℕ), 0 < n → ∀ ε : ℝ, 0 < ε →
    ((A:ℝ)/ε^4)^2 ≤ (n:ℝ) → ∀ x : ℝ,
    |(signsLaw n).real (Iic x) - (gaussianReal 0 1).real (Iic x)| ≤ ε := by
  obtain ⟨K,hK,test⟩ := rademacherCDF
  obtain ⟨A,hA⟩ := exists_nat_ge (16*K)
  have a : 0 < (A:ℝ) := (by positivity : 0 < 16*K).trans_le hA
  refine ⟨A,by exact_mod_cast (show 0 < (A:ℝ) from a),fun n hn ε he grid x => ?_⟩
  have sp : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have bound : (A:ℝ)/ε^4 ≤ Real.sqrt (n:ℝ) := (le_abs_self _).trans (Real.abs_le_sqrt grid)
  have hh := (div_le_iff₀ (pow_pos he 4)).mp bound
  have e : K / (Real.sqrt (n:ℝ)*(ε/2)^3) ≤ ε/2 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [hA.trans hh]
  exact (test n hn (ε/2) (by positivity) x).trans (by linarith)

/-- Conditional on a pilot in the proved scale bracket, the actual capped
scalar generator is within 8η of a standard Gaussian. The fair-bit and rejection
budgets are polynomial in the public parameters, with a universal integer A. -/
theorem scalarOnPilot :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ {k d : ℕ} (p : Parameters k d) (j : Fin d), 0 < k →
    (∀ i, 0 < p.weight i) → ∀ lo hi R ell η : ℝ, 0 < lo →
    (∀ i, lo ≤ p.scale i) → (∀ i, (p.scale i:ℝ) ≤ hi) → 1 ≤ R → hi ≤ R*lo →
    lo/(200000000*k) ≤ ell → ell ≤ 4*hi → 0 < η → η ≤ 1/10 →
    ∀ n L : ℕ, 0 < n → 17*(k:ℝ) ≤ (L:ℝ)*η →
    let ε := η^3/(54400000000*(k:ℝ)^2*R^2)
    ((A:ℝ)/ε^4)^2 ≤ (n:ℝ) →
    let fac := η/(800000000*(k:ℝ)*R*ell)
    let raw := (p.law.prod p.law).map (fun z => fac*(z.1 j-z.2 j))
    SimulatorTransfer.EventBound (SmoothingTransfer.addNoise (signsLaw n)
      (capped raw (Icc (-η) η) id L)) (gaussianReal 0 1) (ENNReal.ofReal (8*η)) := by
  obtain ⟨A,ha,hA⟩ := polynomialCDF
  refine ⟨A,ha,?_⟩
  intro k d p j hk hwt lo hi R ell η hlo hm hM hR ratio low high he he' n L hn hl ε grid
  let V := 54400000000*(k:ℝ)^2*R^2
  have pk : 0 < (k:ℝ) := by exact_mod_cast hk
  have pr : 0 < R := by linarith
  have vpos : 0 < V := by dsimp [V]; positivity
  have qe : 0 < ε := div_pos (pow_pos he 3) vpos
  have sp : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  apply MixtureJitter.scalarOnPilot p j hk hwt hlo hm hM hR ratio low high he he' n L hn hl (C:=ε*Real.sqrt n)
  · change (ε*Real.sqrt (n:ℝ)*V/η^3)^2 ≤ _
    have cancel : ε*Real.sqrt (n:ℝ)*V/η^3 = Real.sqrt (n:ℝ) := by
      change (η^3/V)*Real.sqrt (n:ℝ)*V/η^3 = _
      field_simp
    rw [cancel,Real.sq_sqrt (Nat.cast_nonneg _)]
  · simpa [sp.ne'] using hA n hn ε qe grid

end SeparatedGMM.RademacherApprox
