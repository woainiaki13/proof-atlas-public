import SeparatedGMM.LowReadout
import SeparatedGMM.LowBranch
import SeparatedGMM.AffineSchedule

/-! End-to-end low-dimensional initialization on one actual finite input tape:
fit the affine frame, project a fresh raw batch, scan the observed dendrogram,
sort and lift its selected means, and output k original-space centers. -/
noncomputable section
open MeasureTheory Set
open scoped Matrix ENNReal
namespace SeparatedGMM.LowReadout
open AffineFit LowInitializer

def separationConstant (D : ℝ) := ⌈6*Real.sqrt (4*(D+logCoefficient))⌉₊+1

theorem projectedRisk {k d s R : ℕ} (p : Parameters k d) (hk : 0<k) (hd : 0<d) (hs : 2≤s) (hR : 1≤R)
    (width : d≤k) (weights : k≤s) {D : ℝ} (hD : 0≤D) (dim : (d:ℝ)≤D*Real.log ((s:ℝ)*R))
    (hp : p.Promised s R (separationConstant D)) :
    (Sampling.tape p.law (sampleCount k d s)).real {X | ¬matched p (1/16) (centers k s X)} ≤ 1/500 := by
  have K := radiusAtLogScale hs hR width weights hD dim
  have t : 0 < Real.sqrt (Real.log ((s:ℝ)*R)) := by
    apply Real.sqrt_pos_of_pos; apply Real.log_pos; exact_mod_cast (show 1<s*R by nlinarith)
  have c : 6*Real.sqrt (4*(D+logCoefficient)) < (separationConstant D:ℝ) := by
    have h := Nat.le_ceil (6*Real.sqrt (4*(D+logCoefficient)))
    unfold separationConstant; push_cast; linarith
  have gap (i j : Fin k) (ij : i≠j) :
      6*max (radiusFactor k d s*(p.scale i:ℝ)) (radiusFactor k d s*(p.scale j:ℝ)) <
        dist (AffineSampling.vec (p.center i)) (AffineSampling.vec (p.center j)) := by
    let S := max (p.scale i:ℝ) (p.scale j:ℝ)
    let L := Real.sqrt (Real.log ((s:ℝ)*R))
    have sp : 0<S := (show 0<(p.scale i:ℝ) from p.positive i).trans_le (le_max_left _ _)
    have one (a : ℝ) (na : 0≤a) (as : a≤S) :
        radiusFactor k d s*a ≤ Real.sqrt (4*(D+logCoefficient))*L*S := by
      exact mul_le_mul K as na (mul_nonneg (Real.sqrt_nonneg _) t.le)
    have two := max_le (one _ (p.scale i).coe_nonneg (le_max_left _ _))
      (one _ (p.scale j).coe_nonneg (le_max_right _ _))
    have cut := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right c t) sp
    have endpt := hp.2.2 i j ij
    rw [dist_eq] at endpt
    change (separationConstant D:ℝ)*S*L ≤ ‖AffineSampling.vec (p.center i)-AffineSampling.vec (p.center j)‖ at endpt
    rw [dist_eq_norm_sub]
    nlinarith only [two,cut,endpt]
  apply (measureReal_mono (μ:=Sampling.tape p.law _) ?_).trans (lowBranchSuccess p s (by omega) hk hd hp.1 gap)
  intro X bad good
  exact bad (ofSuccess p s _ X good)

abbrev length (A k d s R : ℕ) := historySize A k d s R + sampleCount k (min d k) s

/-- Single degree-114 envelope for the entire physical input to the low reader. -/
theorem lengthBound (A k d s R : ℕ) :
    length A k d s R ≤
      (48000000000000000+(2*(34000+27200)+A^2*(54400000000*1600^3)^8)*2^57+sampleConstant)*(k+d+s+R+1)^114 := by
  let T := k+d+s+R+1
  have tp : 0<T := by dsimp [T]; omega
  have first := referenceInputBound A k d s R
  have second := sampleCountBound k (min d k) s
  have small : k+min d k+s+1 ≤ T := by dsimp [T]; omega
  have size := (Nat.pow_le_pow_left small 32).trans (Nat.pow_le_pow_right tp (by decide : 32≤114))
  exact (Nat.add_le_add first (second.trans (Nat.mul_le_mul_left sampleConstant size))).trans_eq
    (add_mul _ _ _).symm

def lifted {k d q N M : ℕ} (f : History d N → Plane d q) (s : ℕ)
    (t : History d N × Draws q M) : Fin k → Point d :=
  fun i => liftCenter (f t.1) (centers k s t.2 i)

theorem measurableLifted {k d q N M : ℕ} (f : History d N → Plane d q) (mf : Measurable f) (s : ℕ) :
    Measurable (lifted (k:=k) (M:=M) f s) := by
  have P : Measurable (fun t : History d N × Draws q M => f t.1) := mf.comp measurable_fst
  have c : Measurable (fun t : History d N × Draws q M => centers k s t.2) := (centersMeasurable k s M q).comp measurable_snd
  apply measurable_pi_lambda; intro i
  apply measurable_pi_lambda; intro j
  change Measurable (fun t : History d N × Draws q M => (f t.1).1 j+
    ∑ a,(f t.1).2 a j*centers k s t.2 i a)
  exact ((measurable_pi_apply j).comp (measurable_fst.comp P)).add (Finset.measurable_sum _
    fun a _ => ((measurable_pi_apply j).comp ((measurable_pi_apply a).comp (measurable_snd.comp P))).mul
      ((measurable_pi_apply a).comp ((measurable_pi_apply i).comp c)))

theorem measurableQuality {k d q : ℕ} (θ : Parameters k d) (σ : ℝ) :
    MeasurableSet {P : Plane d q | quality P θ σ} := by
  unfold quality
  rw [setOf_forall]
  apply MeasurableSet.iInter; intro i
  apply measurableSet_le _ measurable_const
  apply Measurable.norm
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply measurable_pi_lambda; intro j
  change Measurable (fun P : Plane d q => (θ.center i j-P.1 j)-
    ∑ a,P.2 a j*(∑ b,P.2 a b*(θ.center i b-P.1 b)))
  fun_prop

def read (A k d s R : ℕ) (hk : 0<k) (hd : 0<d) (v : History d (length A k d s R)) :
    Fin k → Point d :=
  let f := reference A k d s R hk hd
  let t := pastAndFresh d (historySize A k d s R) (sampleCount k (min d k) s) v
  lifted f s (prepare f t)

theorem measurableRead {k d : ℕ} (A s R : ℕ) (θ : Parameters k d) (hk : 0<k) (hd : 0<d) :
    Measurable (read A k d s R hk hd) := by
  have f := referenceMeasurable A s R θ hk hd
  exact (measurableLifted _ f s).comp ((measurablePrepare _ f).comp (pastAndFreshLaw θ _ _).measurable)

/-- One public simulator constant fits all input parameters, group locations,
and dimensions. In the low branch, the physical reader's total failure is
at most 0.0161, including the genuine affine-fitting tape. -/
theorem lowCenters :
    ∃ A : ℕ, 1≤A ∧ ∀ {k d s R : ℕ} (θ : Parameters k d) (hk : 0<k) (hd : 0<d),
      2≤s → k≤s → 1≤R → ∀ D : ℝ, 0≤D → ((min d k:ℕ):ℝ)≤D*Real.log ((s:ℝ)*R) →
      θ.Promised s R (separationConstant D+1) →
      (historyLaw θ (length A k d s R)).real {v | ¬matched θ (1/10) (read A k d s R hk hd v)} ≤ 161/10000 := by
  obtain ⟨A,hA,ref⟩ := referenceSuccess
  refine ⟨A,hA,?_⟩
  intro k d s R θ hk hd hs ks hR D hD dim hp
  let q := min d k
  let N := historySize A k d s R
  let M := sampleCount k q s
  let f := reference A k d s R hk hd
  let σ : ℝ := θ.scale (leastIndex θ hk)
  let good := {h | quality (f h) θ σ}
  let F := {t : History d N × Draws q M | ¬matched θ (1/10) (lifted f s t)}
  have mf := referenceMeasurable A s R θ hk hd
  have mg : MeasurableSet good := mf (measurableQuality θ σ)
  have mF : MeasurableSet F := ((measurableLifted f mf s) (matchedMeasurable θ _)).compl
  have outside : historyLaw θ N goodᶜ ≤ ENNReal.ofReal (141/10000) := by
    rw [←ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (ref θ hk hd (by omega) hR hp)
  have cond (h : History d N) (gh : h∈good) :
      Sampling.tape (projectedParameters (f h).2 (f h).1 θ).law M (Prod.mk h ⁻¹' F) ≤ ENNReal.ofReal (1/500) := by
    have ort := orthogonalReference A s R hk hd h
    have pp := projectedPromise (f h) θ hk hs hR gh ort hp
    have bound := projectedRisk (d:=q) _ hk (show 0<q by dsimp [q]; omega) hs hR (Nat.min_le_right ..) ks hD dim pp
    rw [←ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal ((measureReal_mono ?_).trans bound)
    intro X bad hit
    exact bad (liftMatched (f h) θ hk ort gh (centers k s X) hit)
  have tr := projectedStage θ f mf (orthogonalReference A s R hk hd) good mg F mF outside cond
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp
  rw [ofReal_measureReal]
  exact tr.trans_eq (by rw [←ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)

end SeparatedGMM.LowReadout
