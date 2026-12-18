import SeparatedGMM.AffineFrame

/-! The affine initialization on an unmarked product sample with a fresh Gaussian
sketch: all means are within .01 of the least scale, with a uniform public schedule. -/
noncomputable section
open Matrix MeasureTheory Set
open scoped Matrix ENNReal
namespace SeparatedGMM.AffineFit

theorem conditionalFailure {n d N s R : ℕ} (h : n+1 ≤ d) (hN : 0 < N)
    (hs : 1 ≤ s) (hR : 1≤R) (p : Parameters (n+1) d) (l : Fin N → Fin (n+1)) (X : Draws d N)
    {σ : ℝ} (hσ : 0 < σ) (upper : ∀ i, (p.scale i:ℝ) ≤ R*σ)
    (ok : AffineSampling.Good l X p σ (tolerance s) (1/(2*s:ℝ))) :
    Eigenbasis.sketchLaw (Fin d) (Fin (n+1)) (Prod.mk X ⁻¹' failure h s R p σ) ≤
      ENNReal.ofReal (21/10000) := by
  classical
  let u := AffineSampling.center l X
  let w := AffineSampling.weight l
  let c := AffineSampling.level l p.scale
  let b := tolerance s
  let M := covariance X
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hr' : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have bp : 0 < b := by dsimp [b,tolerance]; positivity
  have tiny : b ≤ 1/1000000 := by
    dsimp [b,tolerance]; apply (div_le_iff₀ (by positivity)).2; linarith
  have hδ : b*σ^2 < c := (show b*σ^2 < 1*σ^2 from mul_lt_mul_of_pos_right
    (by linarith) (sq_pos_of_pos hσ)) |>.trans_le (by simpa using ok.lower)
  have sc' (z : Point d) := covarianceDecomp l X z
  have goodForm (z : Point d) : |quad M z - (∑ i,w i*(z ⬝ᵥ (u i-origin X))^2) - c*PowerSketch.energy z| ≤
      (b*σ^2)*PowerSketch.energy z := by
    change |quad (covariance X) z - (∑ i,w i*(z ⬝ᵥ (u i-origin X))^2) - c*PowerSketch.energy z| ≤ _
    rw [sc' z]
    simpa only [w,u,add_sub_cancel_right] using ok.bounded z
  let m := d-(n+1)
  have hd : n+1+m=d := by dsimp [m]; omega
  let e : Slot (n+1) m ≃ Fin d := finSumFinEquiv.trans (finCongr hd)
  have bad := physicalPower (R:=(R:ℝ)) e hd M (covarianceSym X) w (fun i => u i-origin X)
    (AffineSampling.weightNonneg l) (mul_nonneg bp.le (sq_nonneg σ)) hδ (by positivity) bp goodForm
  have hc : c ≤ (R:ℝ)^2*σ^2 := by
    have a := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (p.scale i).coe_nonneg (upper i) 2)
        (AffineSampling.weightNonneg l i))
    simpa only [←Finset.sum_mul,AffineSampling.weightsSum l hN,one_mul,mul_pow] using a
  apply (measure_mono ?_).trans bad
  intro G hg hrankray
  let A := M^(steps d R b)*Matrix.of G
  obtain ⟨rank,ray⟩ := hrankray
  have mean (i : Fin (n+1)) : ‖liftVec (p.center i-u i)‖ ≤ Real.sqrt b/10*σ := by
    have sq : (10*b)^2 ≤ b := by nlinarith only [mul_le_mul_of_nonneg_right tiny bp.le]
    have little : b ≤ Real.sqrt b/10 := by linarith [Real.le_sqrt_of_sq_le sq]
    have id : liftVec (p.center i-u i) = AffineSampling.vec (p.center i) - AffineSampling.vec (u i) := rfl
    rw [id,norm_sub_rev]
    exact (ok.means i).trans (mul_le_mul_of_nonneg_right little hσ.le)
  obtain ⟨i,hi⟩ := hg
  have res := meanResidual M A w u p.center (origin X) hs' (by rfl) hr' hσ hc ok.weights mean goodForm ray i
  have orth := fittedOrthogonal A rank
  rw [projectionFormula A rank] at res
  change σ/100 < error (checkedRows h (fittedRows A)) (origin X) (p.center i) at hi
  rw [checkedRows,if_pos orth] at hi
  exact (not_lt_of_ge res) hi

theorem iidFailure {n d s R : ℕ} (h : n+1 ≤ d) (hs : 1≤s) (hR : 1≤R)
    (p : Parameters (n+1) d) {σ : ℝ} (hσ : 0<σ)
    (lower : ∀ i, σ ≤ p.scale i) (upper : ∀ i, (p.scale i:ℝ) ≤ R*σ)
    (hp : ∀ i, 1/(s:ℝ) ≤ p.weight i) :
    let N := AffineSampling.sampleSize (n+1) d s R
    ((Sampling.tape p.law N).prod (Eigenbasis.sketchLaw (Fin d) (Fin (n+1)))).real
      (failure h s R p σ) ≤ 41/10000 := by
  classical
  let k := n+1
  let N := AffineSampling.sampleSize k d s R
  let tr := Sampling.tape (Latent.oneDraw p) N
  let gr := Eigenbasis.sketchLaw (Fin d) (Fin k)
  let obs (z : Fin N → Fin k × Point d) : Draws d N := fun j => (z j).2
  let labels (z : Fin N → Fin k × Point d) := fun j => (z j).1
  let good := {z | AffineSampling.Good (labels z) (obs z) p σ (tolerance s) (1/(2*s:ℝ))}
  let bad := failure (N:=N) h s R p σ
  have mbad := failureMeasurable (N:=N) h s R p σ
  have mg : MeasurableSet good := AffineSampling.measurableTaggedGood p _ _ _
  have projectLaw : MeasurePreserving obs tr (Sampling.tape p.law N) :=
    measurePreserving_pi _ _ (fun _ => Latent.forgetOne p)
  have forget := projectLaw.prod (MeasurePreserving.id gr)
  let ev := (Prod.map obs id) ⁻¹' bad
  have mEv : MeasurableSet ev := forget.measurable mbad
  have cap := AffineSampling.publicFailure p hs hR (by omega) hσ lower upper hp
  have cap' : tr goodᶜ ≤ ENNReal.ofReal (1/500) := by
    rw [←ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal cap
  have posN : 0<N := by
    dsimp [N,AffineSampling.sampleSize,AffineSampling.groupSize,AffineSampling.toleranceDen]
    positivity
  have a : (tr.prod gr) (good ×ˢ univ ∩ ev) ≤ ENNReal.ofReal (21/10000) := by
    rw [Measure.prod_apply ((mg.prod MeasurableSet.univ).inter mEv)]
    calc
      _ ≤ ∫⁻ _ : Fin N → Fin k × Point d, ENNReal.ofReal (21/10000) ∂tr := by
        apply lintegral_mono
        intro z
        by_cases ok : z ∈ good
        · exact (measure_mono (fun _ hx => hx.2)).trans
            (conditionalFailure h posN hs hR p (labels z) (obs z) hσ upper ok)
        · have empty : Prod.mk z ⁻¹' (good ×ˢ univ ∩ ev) = ∅ := by ext; simp [ok]
          simp [empty]
      _ = _ := by rw [lintegral_const,measure_univ,mul_one]
  have both : tr.prod gr ev ≤ ENNReal.ofReal (41/10000) := by
    have inc : ev ⊆ (goodᶜ ×ˢ univ) ∪ (good ×ˢ univ ∩ ev) := by
      intro t ht
      by_cases ok : t.1 ∈ good
      · exact Or.inr ⟨⟨ok,trivial⟩,ht⟩
      · exact Or.inl ⟨ok,trivial⟩
    apply (measure_mono inc).trans ((measure_union_le _ _).trans ?_)
    rw [Measure.prod_prod,measure_univ,mul_one]
    exact (add_le_add cap' a).trans_eq (by rw [←ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp
  rw [ofReal_measureReal,←forget.measure_preimage mbad.nullMeasurableSet]
  exact both

end SeparatedGMM.AffineFit
