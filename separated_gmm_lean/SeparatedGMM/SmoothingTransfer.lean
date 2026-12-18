import SeparatedGMM.GaussianSmoothing
import SeparatedGMM.ShiftedNormal
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Transfer from an actual sign-sum distribution smoothed by continuous jitter
to a total-variation estimate on the actual summed draws. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SeparatedGMM.SmoothingTransfer

def addNoise (μ J : Measure ℝ) : Measure ℝ := (μ.prod J).map (fun t => t.1 + t.2)

theorem density (μ : Measure ℝ) [SFinite μ] (g : ℝ → ℝ≥0∞) (mg : Measurable g) :
    addNoise μ (volume.withDensity g) =
      volume.withDensity (fun x => ∫⁻ u, g (x-u) ∂μ) := by
  ext S ms
  have ma : Measurable (fun t : ℝ×ℝ => t.1+t.2) := by fun_prop
  rw [addNoise,Measure.map_apply ma ms,Measure.prod_apply (ma ms),withDensity_apply _ ms]
  have fiber (u : ℝ) :
      (volume.withDensity g) (Prod.mk u ⁻¹' ((fun p : ℝ×ℝ => p.1+p.2) ⁻¹' S)) =
      ∫⁻ x, S.indicator (fun y => g (y-u)) x := by
    rw [withDensity_apply _ (measurable_prodMk_left (ma ms)),←lintegral_indicator (measurable_prodMk_left (ma ms))]
    rw [←lintegral_add_left_eq_self (μ:=volume) (fun x => S.indicator (fun y => g (y-u)) x) u]
    apply lintegral_congr; intro x
    by_cases h : u+x ∈ S
    · simp [h,add_sub_cancel_left]
    · simp [h]
  simp_rw [fiber]
  rw [←lintegral_indicator ms]
  have mfun : Measurable (fun p : ℝ×ℝ => S.indicator (fun y => g (y-p.1)) p.2) := by
    have m0 : Measurable (fun p : ℝ×ℝ => g (p.2-p.1)) := mg.comp (by fun_prop)
    exact m0.indicator (measurable_snd ms)
  rw [lintegral_lintegral_swap mfun.aemeasurable]
  apply lintegral_congr; intro x; by_cases hx : x ∈ S <;> simp [hx]

/-- Uniform density error on a bounded interval plus the single outside tail
suffices for a one-sided comparison of all events. -/
theorem denseCore (f g : ℝ → ℝ≥0∞) (_mg : Measurable g) {H ε δ : ℝ}
    (hε : 0 ≤ ε)
    (close : ∀ x ∈ Icc (-H) H, f x ≤ g x + ENNReal.ofReal ε)
    (tail : (volume.withDensity f) (Icc (-H) H)ᶜ ≤ ENNReal.ofReal δ) :
    SimulatorTransfer.EventBound (volume.withDensity f) (volume.withDensity g)
      (ENNReal.ofReal (2*H*ε) + ENNReal.ofReal δ) := by
  intro S ms
  let T := Icc (-H) H
  have mt : MeasurableSet T := measurableSet_Icc
  have inc : S ⊆ (S ∩ T) ∪ Tᶜ := by intro x hx; by_cases h : x∈T; exact Or.inl ⟨hx,h⟩; exact Or.inr h
  have core : (volume.withDensity f) (S∩T) ≤ (volume.withDensity g) S + ENNReal.ofReal (2*H*ε) := by
    rw [withDensity_apply _ (ms.inter mt)]
    have ej : ∫⁻ x in S∩T, f x ≤ ∫⁻ x in S∩T, g x + ENNReal.ofReal ε :=
      setLIntegral_mono' (ms.inter mt) (fun x hx => close x hx.2)
    apply ej.trans
    rw [lintegral_add_right _ measurable_const,←withDensity_apply _ (ms.inter mt),setLIntegral_const]
    apply add_le_add (measure_mono inter_subset_left)
    have cap : volume T = ENNReal.ofReal (2*H) := by dsimp [T]; rw [Real.volume_Icc]; ring_nf
    calc
      _ ≤ ENNReal.ofReal ε * volume T := mul_le_mul_left' (measure_mono inter_subset_right) _
      _ = _ := by rw [cap,←ENNReal.ofReal_mul hε]; congr 1; ring
  exact ((measure_mono inc).trans (measure_union_le _ _)).trans
    ((add_le_add core tail).trans_eq (add_assoc _ _ _))

theorem comm (μ J : Measure ℝ) [SFinite μ] [SFinite J] : addNoise μ J = addNoise J μ := by
  unfold addNoise
  rw [←Measure.prod_swap (μ := μ) (ν := J),Measure.map_map (by fun_prop) measurable_swap]
  congr 1; funext x; exact add_comm _ _

theorem secondMomentTail (μ J : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure J]
    {H w : ℝ} (hH : 0 < H) (hw : w ≤ H/2) (support : J (Icc (-w) w)ᶜ = 0)
    (integ : Integrable (fun x : ℝ => x^2) μ) (mom : (∫ x, x^2 ∂μ) ≤ 1) :
    addNoise μ J (Icc (-H) H)ᶜ ≤ ENNReal.ofReal (4/H^2) := by
  let B : Set ℝ := {x | (H/2)^2 ≤ x^2}
  let K := Icc (-w) w
  have inc : (fun p : ℝ×ℝ => p.1+p.2) ⁻¹' (Icc (-H) H)ᶜ ⊆
      (B ×ˢ Set.univ) ∪ (Set.univ ×ˢ Kᶜ) := by
    intro p hp
    by_cases hy : p.2 ∈ K
    · left
      refine ⟨?_,Set.mem_univ _⟩
      obtain ⟨low,high⟩ := hy
      change ¬ (-H ≤ p.1+p.2 ∧ p.1+p.2 ≤ H) at hp
      change (H/2)^2 ≤ p.1^2
      by_cases hx : p.1 < -H/2
      · nlinarith [sq_nonneg (p.1+H/2),mul_nonneg (show 0≤-p.1-H/2 by linarith) (show 0≤H by linarith)]
      · have right : H/2 < p.1 := by by_contra! hn; exact hp ⟨by linarith,by linarith⟩
        nlinarith [sq_nonneg (p.1-H/2),mul_nonneg (show 0≤p.1-H/2 by linarith) hH.le]
    · right; exact ⟨Set.mem_univ _,hy⟩
  have m : μ B ≤ ENNReal.ofReal (4/H^2) := by
    have q := (mul_meas_ge_le_integral_of_nonneg (μ:=μ) (f:=fun x : ℝ => x^2)
      (ae_of_all _ (fun x => sq_nonneg x)) integ ((H/2)^2)).trans mom
    have q' : μ.real B ≤ 4/H^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hH)).mpr
      change (H/2)^2*μ.real B ≤ 1 at q
      nlinarith only [q]
    exact (ofReal_measureReal (μ:=μ) (s:=B) |>.symm).le.trans (ENNReal.ofReal_le_ofReal q')
  unfold addNoise
  rw [Measure.map_apply (by fun_prop) measurableSet_Icc.compl]
  exact ((measure_mono inc).trans (measure_union_le _ _)).trans (by simpa [K,support] using m)

private theorem jitterFacts {ι : Type*} [Fintype ι] (peak a c : ι → ℝ) (w : ℝ)
    (hP : ∀ i, 0 < peak i) (ha : ∀ i, 0 < a i) :
    Measurable (GaussianSmoothing.jitter peak a c w) ∧
    ∀ x, 0 ≤ GaussianSmoothing.jitter peak a c w x ∧ GaussianSmoothing.jitter peak a c w x ≤ ∑ i, peak i := by
  refine ⟨?_,?_⟩
  · unfold GaussianSmoothing.jitter; apply Measurable.indicator _ measurableSet_Icc; fun_prop
  · intro x; by_cases hx : x ∈ Icc (-w) w
    · simp only [GaussianSmoothing.jitter,Set.indicator_of_mem hx]
      exact ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hP i).le (Real.exp_pos _).le),
        Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (hP i).le
          (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg (ha i).le (sq_nonneg (x-c i))])) )⟩
    · simp [GaussianSmoothing.jitter,hx,Finset.sum_nonneg (fun i _ => (hP i).le)]

/-- The scalar simulator on a fixed good scale pilot. Here μ is the normalized
sign-sum law, J is the ideal accepted and rescaled jitter, and Jcap is the
implemented cutoff law. The CDF hypothesis isolates the Berry–Esseen input. -/
theorem scalar {ι : Type*} [Fintype ι] (μ J Jcap : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure J] [IsProbabilityMeasure Jcap]
    (peak a c : ι → ℝ) (hP : ∀ i, 0 < peak i) (ha : ∀ i, 0 < a i)
    {H w ε κ : ℝ} (hH : 0 < H) (hw : 0 ≤ w) (hw' : w ≤ 1/2) (small : w ≤ H/2)
    (hε : 0 ≤ ε) (hκ : 0 ≤ κ)
    (Jlaw : J = volume.withDensity (fun y => ENNReal.ofReal (GaussianSmoothing.jitter peak a c w y)))
    (cap : SimulatorTransfer.EventBound Jcap J (ENNReal.ofReal κ))
    (m2 : Integrable (fun x : ℝ => x^2) μ) (bound : (∫ x, x^2 ∂μ) ≤ 1)
    (cdf : ∀ t, |μ.real (Iic t) - (ProbabilityTheory.gaussianReal 0 1).real (Iic t)| ≤ ε) :
    SimulatorTransfer.EventBound (addNoise μ Jcap) (ProbabilityTheory.gaussianReal 0 1)
      (ENNReal.ofReal (κ + 4*H*ε*(∑ i, peak i) + 4/H^2 + 2*w)) := by
  let γ := ProbabilityTheory.gaussianReal 0 1
  let g := GaussianSmoothing.jitter peak a c w
  let G := fun y => ENNReal.ofReal (g y)
  let q := fun (m : Measure ℝ) (x : ℝ) => (∫⁻ u, G (x-u) ∂m)
  obtain ⟨mg,gb⟩ := jitterFacts peak a c w hP ha
  have supP : 0 ≤ ∑ i, peak i := Finset.sum_nonneg (fun i _ => (hP i).le)
  have mq (m : Measure ℝ) [IsProbabilityMeasure m] : Measurable (q m) :=
    Measurable.lintegral_prod_right (mg.ennreal_ofReal.comp (measurable_fst.sub measurable_snd))
  have law (m : Measure ℝ) [IsProbabilityMeasure m] : addNoise m J = volume.withDensity (q m) := by
    rw [Jlaw]; exact density m G mg.ennreal_ofReal
  have supp : J (Icc (-w) w)ᶜ = 0 := by
    rw [Jlaw,withDensity_apply _ measurableSet_Icc.compl]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc.compl] with y hy
    change y ∉ Icc (-w) w at hy
    simp [GaussianSmoothing.jitter,hy]
  have support : ∀ᵐ j ∂J, |j| ≤ w := by
    have hs : ∀ᵐ j ∂J, j ∈ Icc (-w) w := by rwa [ae_iff]
    filter_upwards [hs] with y hy using abs_le.mpr hy
  have qt (m : Measure ℝ) [IsProbabilityMeasure m] (x : ℝ) :
      q m x = ENNReal.ofReal (∫ u, g (x-u) ∂m) := by
    apply Eq.symm; apply ofReal_integral_eq_lintegral_ofReal
    · apply (integrable_const (∑ i, peak i)).mono' (mg.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      filter_upwards with u
      change |GaussianSmoothing.jitter peak a c w (x-u)| ≤ _
      rw [abs_of_nonneg (gb (x-u)).1]; exact (gb _).2
    · exact ae_of_all _ (fun u => (gb (x-u)).1)
  have close (x : ℝ) : q μ x ≤ q γ x + ENNReal.ofReal (2*ε*∑ i, peak i) := by
    rw [qt,qt,←ENNReal.ofReal_add (integral_nonneg (fun u => (gb _).1)) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h := (abs_le.mp (GaussianSmoothing.convolutionDensity μ γ peak a c w x hP ha hε cdf)).2
    dsimp [g]; linarith
  have tm := secondMomentTail μ J hH small supp m2 bound
  rw [law] at tm
  have sm := denseCore (q μ) (q γ) (mq γ) (show 0 ≤ 2*ε*∑ i, peak i by positivity)
    (fun x _ => close x) tm
  rw [←law μ,←law γ] at sm
  have added : SimulatorTransfer.EventBound (addNoise μ Jcap) (addNoise μ J) (ENNReal.ofReal κ) :=
    SimulatorTransfer.mapBound (SimulatorTransfer.fixedLeft μ Jcap J cap)
      (fun p : ℝ×ℝ => p.1+p.2) (by fun_prop)
  have last := ShiftedNormal.boundedJitter J hw hw' support
  change SimulatorTransfer.EventBound (addNoise J γ) γ _ at last
  rw [comm J γ] at last
  intro S ms
  calc
    _ ≤ ((γ S + ENNReal.ofReal (2*w)) + (ENNReal.ofReal (2*H*(2*ε*∑ i, peak i))
        + ENNReal.ofReal (4/H^2))) + ENNReal.ofReal κ :=
      (added S ms).trans (add_le_add_right ((sm S ms).trans (add_le_add_right (last S ms) _)) _)
    _ = _ := by
      have eq : κ + 4*H*ε*(∑ i, peak i) + 4/H^2 + 2*w =
          2*w + (2*H*(2*ε*∑ i, peak i)+4/H^2) + κ := by ring
      rw [eq,ENNReal.ofReal_add (by positivity) hκ,ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
      ac_rfl

end SeparatedGMM.SmoothingTransfer
