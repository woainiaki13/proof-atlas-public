import SeparatedGMM.AffineReference
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Projection and lift for the fresh initialization batch, with its actual
source history and the explicit one-unit loss in the separation constant. -/
noncomputable section
open Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix ENNReal
namespace SeparatedGMM.AffineFit

def liftCenter {d p : ℕ} (P : Plane d p) (c : Point p) : Point d := P.1 + (Matrix.of P.2)ᵀ *ᵥ c

theorem liftDistance {d p : ℕ} (P : Plane d p) (orth : (Matrix.of P.2)*(Matrix.of P.2)ᵀ=1) (x : Point d) (c : Point p) :
    Parameters.dist₂ x (liftCenter P c) ≤
      error P.2 P.1 x + Parameters.dist₂ (project P.2 P.1 x) c := by
  let U := Matrix.of P.2
  let v := x-P.1
  have eq : liftVec (x-liftCenter P c) =
      liftVec (v-Uᵀ *ᵥ (U *ᵥ v)) + liftVec (Uᵀ *ᵥ ((U *ᵥ v)-c)) := by
    rw [Matrix.mulVec_sub Uᵀ (U *ᵥ v) c]
    ext i
    change x i-(P.1 i + (Uᵀ *ᵥ c) i) =
      ((x i-P.1 i)-(Uᵀ *ᵥ (U *ᵥ v)) i)+((Uᵀ *ᵥ (U *ᵥ v)) i-(Uᵀ *ᵥ c) i)
    ring
  rw [dist_eq,dist_eq,eq]
  exact (norm_add_le _ _).trans_eq (by rw [transposeIsometry U orth]; rfl)

theorem projectedPromise {d p k s R C : ℕ} (P : Plane d p) (θ : Parameters k d) (hk : 0<k)
    (hs : 2≤s) (hR : 1≤R) (ok : quality P θ (θ.scale (leastIndex θ hk)))
    (orth : (Matrix.of P.2)*(Matrix.of P.2)ᵀ=1) (prom : θ.Promised s R (C+1)) :
    (projectedParameters P.2 P.1 θ).Promised s R C := by
  refine ⟨prom.1,prom.2.1,?_⟩
  intro i j hij
  let σ : ℝ := θ.scale (leastIndex θ hk)
  let S : ℝ := max (θ.scale i:ℝ) (θ.scale j:ℝ)
  let l := Real.sqrt (Real.log ((s:ℝ)*R))
  have hprod : (2:ℝ) ≤ (s:ℝ)*R := by
    exact_mod_cast (show 2≤s*R from hs.trans (Nat.le_mul_of_pos_right s (by omega)))
  have lg : 1/2 ≤ Real.log ((s:ℝ)*R) :=
    (by linarith only [Real.log_two_gt_d9] : (1/2:ℝ)≤Real.log 2).trans
      (Real.log_le_log (by norm_num) hprod)
  have hl : 1/2 ≤ l := Real.le_sqrt_of_sq_le (by linarith)
  have smin : σ≤S := le_trans (show (θ.scale (leastIndex θ hk):ℝ)≤θ.scale i from leastIndex_spec θ hk i)
    (le_max_left _ _)
  have sgap := separation _ orth P.1 (θ.center i) (θ.center j) σ (ok i) (ok j)
  have large := prom.2.2 i j hij
  change ((C+1:ℕ):ℝ)*S*l ≤ _ at large
  change (C:ℝ)*S*l ≤ Parameters.dist₂ (project (Matrix.of P.2) P.1 (θ.center i)) (project (Matrix.of P.2) P.1 (θ.center j))
  push_cast at large
  have nonneg : 0 ≤ S := (θ.scale i).coe_nonneg.trans (le_max_left _ _)
  nlinarith only [sgap,large,mul_le_mul_of_nonneg_left hl nonneg,smin,nonneg]

def pastAndFresh (d N M : ℕ) (h : History d (N+M)) : History d N × Draws d M :=
  (((TapeLayout.split N M h.1).1,FreshBatches.pastTape (Nat.le_add_right N M) h.2),(TapeLayout.split N M h.1).2)

theorem pastAndFreshLaw {d k : ℕ} (θ : Parameters k d) (N M : ℕ) :
    MeasurePreserving (pastAndFresh d N M) (historyLaw θ (N+M)) ((historyLaw θ N).prod (Sampling.tape θ.law M)) := by
  let P := Sampling.tape θ.law N
  let Q := Sampling.tape θ.law M
  let B := Sampling.tape fair N
  have inp := (TapeLayout.splitLaw θ.law N M).prod (FreshBatches.prefixLaw fair (Nat.le_add_right N M))
  have swap := (MeasurePreserving.id P).prod (Measure.measurePreserving_swap (μ:=Q) (ν:=B))
  exact (measurePreserving_prodAssoc P B Q).symm.comp (swap.comp ((measurePreserving_prodAssoc P Q B).comp inp))

def prepare {d p N M : ℕ} (f : History d N → Plane d p) (t : History d N × Draws d M) :
    History d N × Draws p M := (t.1,fun j => project (f t.1).2 (f t.1).1 (t.2 j))

theorem measurablePrepare {d p N M : ℕ} (f : History d N → Plane d p) (mf : Measurable f) :
    Measurable (prepare (M:=M) f) := by
  apply measurable_fst.prodMk
  apply measurable_pi_lambda; intro j
  apply measurable_pi_lambda; intro i
  change Measurable (fun t : History d N × Draws d M => ∑ a,(f t.1).2 i a*(t.2 j a-(f t.1).1 a))
  exact Finset.measurable_sum _ (fun a _ => (((measurable_pi_apply a).comp ((measurable_pi_apply i).comp
    (measurable_snd.comp (mf.comp measurable_fst))))).mul ((((measurable_pi_apply a).comp ((measurable_pi_apply j).comp measurable_snd))).sub
    ((measurable_pi_apply a).comp (measurable_fst.comp (mf.comp measurable_fst)))))

/-- Any Borel failure event established for an independent batch drawn from the
projected mixture transfers to the actual observations after a random reference fit. -/
theorem projectedStage {d p k N M : ℕ} (θ : Parameters k d) (f : History d N → Plane d p)
    (mf : Measurable f) (orth : ∀ h, (Matrix.of (f h).2)*(Matrix.of (f h).2)ᵀ=1)
    (good : Set (History d N)) (mg : MeasurableSet good) (F : Set (History d N × Draws p M)) (mF : MeasurableSet F)
    {δ ε : ℝ≥0∞} (outside : historyLaw θ N goodᶜ ≤ δ)
    (cond : ∀ h ∈ good, Sampling.tape (projectedParameters (f h).2 (f h).1 θ).law M (Prod.mk h ⁻¹' F) ≤ ε) :
    historyLaw θ (N+M) ((prepare f ∘ pastAndFresh d N M) ⁻¹' F) ≤ δ+ε := by
  let P := historyLaw θ N
  let Q := Sampling.tape θ.law M
  let E := (prepare f) ⁻¹' F
  have me : MeasurableSet E := measurablePrepare f mf mF
  have tr := (pastAndFreshLaw θ N M).measure_preimage me.nullMeasurableSet
  have ok : (P.prod Q) ((good ×ˢ univ) ∩ E) ≤ ε := by
    rw [Measure.prod_apply ((mg.prod MeasurableSet.univ).inter me)]
    calc
      _ ≤ ∫⁻ _ : History d N, ε ∂P := by
        apply lintegral_mono
        intro h
        by_cases hg : h ∈ good
        · have next := mixtureProjection _ (orth h) (f h).1 θ
          have law := measurePreserving_pi (fun _ : Fin M => θ.law)
            (fun _ => (projectedParameters (f h).2 (f h).1 θ).law) (fun _ => next)
          exact (measure_mono (fun _ hx => hx.2)).trans ((law.measure_preimage (measurable_prodMk_left mF).nullMeasurableSet).trans_le
            (cond h hg))
        · have empty : Prod.mk h ⁻¹' ((good ×ˢ univ) ∩ E) = ∅ := by ext; simp [hg]
          change Q (Prod.mk h ⁻¹' _) ≤ ε
          rw [empty,measure_empty]; exact zero_le _
      _ = _ := by simp [P]
  apply tr.trans_le
  have inc : E ⊆ (goodᶜ ×ˢ univ) ∪ ((good ×ˢ univ) ∩ E) := by
    intro t ht
    by_cases h : t.1 ∈ good
    · exact Or.inr ⟨⟨h,trivial⟩,ht⟩
    · exact Or.inl ⟨h,trivial⟩
  apply (measure_mono inc).trans ((measure_union_le _ _).trans ?_)
  rw [Measure.prod_prod,measure_univ,mul_one]
  exact add_le_add outside ok

end SeparatedGMM.AffineFit
