import SeparatedGMM.Pilot
import SeparatedGMM.AffineReference
import SeparatedGMM.SavedRecords

/-! # Lifting projected centers and classifying the independent original-space pilot -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators Matrix
namespace SeparatedGMM.BasinNearest
open AffineSampling
variable {k d p N : ℕ}

def back (U : Matrix (Fin p) (Fin d) ℝ) (o : Point d) (y : Point p) : Point d := o+Uᵀ*ᵥy

theorem euclDist (x y : Point d) :
    Parameters.dist₂ x y = dist (vec x) (vec y) := by
  rw [dist_eq_norm,←Real.sqrt_sq (norm_nonneg _),EuclideanSpace.norm_sq_eq]
  simp [Parameters.dist₂,vec,Real.norm_eq_abs,sq_abs]

theorem liftError (U : Matrix (Fin p) (Fin d) ℝ) (orth : U*Uᵀ=1) (o x : Point d) (y : Point p) :
    Parameters.dist₂ x (back U o y) ≤ AffineFit.error U o x + Parameters.dist₂ (AffineFit.project U o x) y := by
  let z := AffineFit.project U o x
  let r := x-o-Uᵀ*ᵥz
  have eq : AffineFit.liftVec (x-back U o y) = AffineFit.liftVec r + AffineFit.liftVec (Uᵀ *ᵥ (z-y)) := by
    rw [Matrix.mulVec_sub]
    ext j
    change x j-(o j+(Uᵀ*ᵥy) j) = (x j-o j-(Uᵀ*ᵥz) j) + ((Uᵀ*ᵥz) j - (Uᵀ*ᵥy) j)
    ring
  rw [AffineFit.dist_eq,eq]
  apply (norm_add_le ..).trans
  rw [AffineFit.transposeIsometry U orth,AffineFit.dist_eq]; rfl

def sqDist (x y : Point d) := ∑ j, (x j-y j)^2
def comparisons (c : Fin k → Point d) (x : Point d) := fun i j => decide (sqDist x (c i) ≤ sqDist x (c j))
def pick (hk : 0<k) (pattern : Fin k → Fin k → Bool) : Fin k :=
  let S := Finset.univ.filter (fun i => ∀ j, pattern i j = true)
  if h : S.Nonempty then S.min' h else ⟨0,hk⟩

def nearest (hk : 0<k) (c : Fin k → Point d) (x : Point d) := pick hk (comparisons c x)

theorem nearestSpec (hk : 0<k) (c : Fin k → Point d) (x : Point d) (i : Fin k) :
    sqDist x (c (nearest hk c x)) ≤ sqDist x (c i) := by
  let S := Finset.univ.filter (fun l => ∀ j, comparisons c x l j = true)
  have h : S.Nonempty := by
    obtain ⟨l,_,hl⟩ := Finset.exists_min_image Finset.univ (fun j => sqDist x (c j)) ⟨⟨0,hk⟩,Finset.mem_univ _⟩
    refine ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j => ?_⟩⟩
    exact decide_eq_true (hl j (Finset.mem_univ _))
  have q := (Finset.mem_filter.mp (Finset.min'_mem S h)).2 i
  have eq : nearest hk c x = S.min' h := dif_pos h
  rw [eq]
  exact of_decide_eq_true q

theorem measurableNearest {Ω : Type*} [MeasurableSpace Ω] (hk : 0<k) (c : Ω → Fin k → Point d)
    (x : Ω → Point d) (mc : ∀ i, Measurable (fun u => c u i)) (mx : Measurable x) :
    Measurable (fun u => nearest hk (c u) (x u)) := by
  have mD (i) : Measurable (fun u => sqDist (x u) (c u i)) :=
    Finset.measurable_sum _ (fun j _ => (((measurable_pi_apply j).comp mx).sub ((measurable_pi_apply j).comp (mc i))).pow_const 2)
  have cmp : Measurable (fun u => comparisons (c u) (x u)) := by
    apply measurable_pi_lambda; intro i; apply measurable_pi_lambda; intro j
    exact Measurable.ite (measurableSet_le (mD i) (mD j)) (measurable_const (a:=true)) (measurable_const (a:=false))
  exact (measurable_of_finite (pick hk)).comp cmp

/-- Rough centers are indexed in observable output order. The permutation
maps each true label to the corresponding output slot. -/
def Rough (P : Parameters k d) (c : Fin k → Point d) (τ : Equiv.Perm (Fin k)) :=
  ∀ i j, i≠j → dist (vec (P.center i)) (vec (c (τ i))) ≤ dist (vec (P.center i)) (vec (P.center j))/16

/-- Orthogonal lifting of any projected matching gives both the absolute
mean error bound and the one-sixteenth comparison margin in original space. -/
theorem roughOfProjected (P : Parameters k d) (U : Matrix (Fin p) (Fin d) ℝ) (orth : U*Uᵀ=1) (o : Point d)
    (c : Fin k → Point p) (τ : Equiv.Perm (Fin k)) {a : ℝ}
    (residual : ∀ i, AffineFit.error U o (P.center i) ≤ (P.scale i:ℝ)/100)
    (capture : ∀ i, Parameters.dist₂ (AffineFit.project U o (P.center i)) (c (τ i)) ≤ a*P.scale i)
    (margin : ∀ i j, i≠j → 16*(a+1/100)*(P.scale i:ℝ) ≤ Parameters.dist₂ (P.center i) (P.center j)) :
    (∀ i, Parameters.dist₂ (P.center i) (back U o (c (τ i))) ≤ (a+1/100)*P.scale i) ∧
    Rough P (fun i => back U o (c i)) τ := by
  have bound (i) := (liftError U orth o (P.center i) (c (τ i))).trans (add_le_add (residual i) (capture i))
  have all (i) : Parameters.dist₂ (P.center i) (back U o (c (τ i))) ≤ (a+1/100)*P.scale i := by
    linarith only [bound i]
  refine ⟨all,?_⟩
  intro i j ne
  rw [←euclDist,←euclDist]
  linarith only [all i,margin i j ne]

/-- On one true component the nearest observable center has an exponential
error, dimension-free and uniform in the unknown absolute location. -/
theorem oneRow (P : Parameters k d) (hk : 0<k) (c : Fin k → Point d) (τ : Equiv.Perm (Fin k))
    (rough : Rough P c τ) {gap : ℝ} (hg : 0<gap)
    (sep : ∀ i j, i≠j → gap*(P.scale i:ℝ) ≤ dist (vec (P.center i)) (vec (P.center j))) (i : Fin k) :
    (ScalePilot.component P i).real {x | nearest hk c x ≠ τ i} ≤ k*Real.exp (-(49*gap^2)/512) := by
  let B (j : Fin k) := {x | i≠j ∧ sqDist x (c (τ j))≤sqDist x (c (τ i))}
  have per (j) : (ScalePilot.component P i).real (B j) ≤ Real.exp (-(49*gap^2)/512) := by
    by_cases same : j=i
    · subst j; simp [B,(Real.exp_pos _).le]
    have ne := Ne.symm same
    have hσ : 0<(P.scale i:ℝ) := P.positive i
    have sep' := sep i j ne
    have pos := (mul_pos hg hσ).trans_le sep'
    have rough' := rough j i same
    rw [dist_comm (vec (P.center j)) (vec (P.center i))] at rough'
    have tail := Pilot.roughCenterTail (vec (P.center i)) (vec (P.center j)) (vec (c (τ i))) (vec (c (τ j)))
      (P.scale i^2) (by exact_mod_cast pow_pos hσ 2) pos (rough i j ne) rough'
    apply (measureReal_mono (μ:=ScalePilot.component P i) (s₁:=B j) (fun _ h => h.2)).trans (tail.trans ?_)
    apply Real.exp_le_exp.mpr
    rw [NNReal.coe_pow,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [pow_le_pow_left₀ (mul_pos hg hσ).le sep' 2]
  have inc : {x | nearest hk c x≠τ i} ⊆ ⋃ j, B j := by
    intro x hx
    let j := τ.symm (nearest hk c x)
    have eq : τ j=nearest hk c x := τ.apply_symm_apply _
    exact mem_iUnion.mpr ⟨j,fun h => hx (eq.symm.trans (congrArg τ h.symm)),eq ▸ nearestSpec hk c x (τ i)⟩
  exact (measureReal_mono inc).trans ((measureReal_iUnion_fintype_le B).trans
    ((Finset.sum_le_sum (fun j _ => per j)).trans_eq (by simp)))

/-- All comparisons over an independent original pilot with fixed true labels.
This event is intersected with the labeled moment estimates only afterward. -/
theorem allRows (P : Parameters k d) (hk : 0<k) (c : Fin k → Point d) (τ : Equiv.Perm (Fin k))
    (rough : Rough P c τ) {gap : ℝ} (hg : 0<gap)
    (sep : ∀ i j, i≠j → gap*(P.scale i:ℝ) ≤ dist (vec (P.center i)) (vec (P.center j))) (labels : Fin N → Fin k) :
    (Sampling.tape (Screen.gaussianPanel d) N).real {g | ∃ j, nearest hk c (obs labels P.center P.scale g j)≠τ (labels j)} ≤
      N*(k*Real.exp (-(49*gap^2)/512)) := by
  let B (j : Fin N) := {g | nearest hk c (obs labels P.center P.scale g j)≠τ (labels j)}
  have single (j : Fin N) : (Sampling.tape (Screen.gaussianPanel d) N).real (B j) ≤ k*Real.exp (-(49*gap^2)/512) := by
    have aff := (Screen.affinePreserving (P.center (labels j)) (P.scale (labels j))).comp
      (measurePreserving_eval (fun _ : Fin N => Screen.gaussianPanel d) j)
    have event := (measurableNearest hk (fun _ : Point d => c) id (fun _ => measurable_const) measurable_id)
      (measurableSet_singleton (τ (labels j)))
    exact (aff.measureReal_preimage event.compl.nullMeasurableSet).le.trans (oneRow P hk c τ rough hg sep (labels j))
  rw [show {g | ∃ j, nearest hk c (obs labels P.center P.scale g j)≠τ (labels j)} = ⋃ j,B j by ext; simp [B]]
  exact (measureReal_iUnion_fintype_le B).trans ((Finset.sum_le_sum fun j _ => single j).trans_eq (by simp))

end SeparatedGMM.BasinNearest
