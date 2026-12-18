import SeparatedGMM.AffineHistory

/-! The complete mathematical specification of the public reference-plane reader
for both dimension branches, including separation and the fresh-mixture law. -/
noncomputable section
open Matrix MeasureTheory Set
open scoped Matrix ENNReal
namespace SeparatedGMM.AffineFit

abbrev historySize (A k d s R : ℕ) := AffineSampling.sampleSize k d s R + seedSize A k d R
abbrev Plane (d p : ℕ) := Point d × (Fin p → Point d)

def reference (A k d s R : ℕ) (hk : 0<k) (hd : 0<d) (h : History d (historySize A k d s R)) :
    Plane d (min d k) :=
  if d≤k then (0,fallback (Nat.min_le_left d k)) else
  let t := input A k d s R hk hd h
  (origin t.1,fit (Nat.min_le_left d k) s R t.1 (fun j i => t.2 j (i.castLE (Nat.min_le_right d k))))

private theorem fallbackIdentity (d : ℕ) : fallback (le_refl d) = 1 := by
  ext i j; simp [fallback,Matrix.one_apply,eq_comm]

private theorem fullError {d m : ℕ} (hm : m≤d) (eq : m=d) (x : Point d) :
    error (fallback hm) 0 x = 0 := by
  subst m; simp [error,fallbackIdentity,liftVec]

private theorem thinError {d m k N : ℕ} (hm : m≤d) (h : k≤d) (sub : m≤k) (eq : m=k)
    (s R : ℕ) (X : Draws d N) (G : Seed d k) (x : Point d) :
    error (fit hm s R X (fun j i => G j (i.castLE sub))) (origin X) x =
      error (fit h s R X G) (origin X) x := by
  subst m; rfl

def quality {d p k : ℕ} (P : Plane d p) (θ : Parameters k d) (σ : ℝ) : Prop :=
  ∀ i, error P.2 P.1 (θ.center i) ≤ σ/100

theorem orthogonalReference {k d : ℕ} (A s R : ℕ) (hk : 0<k) (hd : 0<d) (h : History d (historySize A k d s R)) :
    let P := reference A k d s R hk hd h
    (Matrix.of P.2)*(Matrix.of P.2)ᵀ=1 := by
  by_cases full : d≤k
  · simp only [reference,if_pos full]
    exact fallbackOrthogonal _
  · simp only [reference,if_neg full]
    exact checkedOrthogonal _ _

theorem referenceMeasurable {k d : ℕ} (A s R : ℕ) (p : Parameters k d) (hk : 0<k) (hd : 0<d) :
    Measurable (reference A k d s R hk hd) := by
  change Measurable (fun h => reference A k d s R hk hd h)
  by_cases full : d≤k
  · simp only [reference,if_pos full]; exact measurable_const
  · simp only [reference,if_neg full]
    have m := inputMeasurable A s R p hk hd
    have o : Measurable (fun t : Draws d (AffineSampling.sampleSize k d s R) × Seed d k => origin t.1) := by
      apply measurable_pi_lambda; intro i
      simp only [origin,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]; fun_prop
    have pre : Measurable (fun t : Draws d (AffineSampling.sampleSize k d s R) × Seed d k =>
        (t.1,fun (j : Fin d) (i : Fin (min d k)) => t.2 j (i.castLE (Nat.min_le_right d k)))) := by fun_prop
    exact (o.prodMk ((measurableFit (Nat.min_le_left d k) s R).comp pre)).comp m

theorem referenceSuccess :
    ∃ A : ℕ, 1≤A ∧ ∀ {k d s R C : ℕ} (θ : Parameters k d) (hk : 0<k) (hd : 0<d),
      1≤s → 1≤R → θ.Promised s R C →
      (historyLaw θ (historySize A k d s R)).real
        {h | ¬ quality (reference A k d s R hk hd h) θ (θ.scale (leastIndex θ hk))} ≤ 141/10000 := by
  obtain ⟨A,hA,cap⟩ := promisedReference
  refine ⟨A,hA,?_⟩
  intro k d s R C θ hk hd hs hR hp
  by_cases full : d≤k
  · have empty : {h | ¬ quality (reference A k d s R hk hd h) θ (θ.scale (leastIndex θ hk))} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro h
      change ¬¬ ∀ i, _ 
      apply not_not.mpr; intro i
      simp only [reference,if_pos full,fullError _ (Nat.min_eq_left full)]
      positivity
    rw [empty,measureReal_empty]; norm_num
  · let thin : k≤d := by omega
    apply (measureReal_mono (μ:=historyLaw θ (historySize A k d s R)) ?_).trans
      (cap θ hk hd thin hs hR hp)
    intro h bad
    change ∃ i, _ 
    by_contra none
    apply bad
    intro i
    have bound : error (fit thin s R (input A k d s R hk hd h).1 (input A k d s R hk hd h).2)
        (origin (input A k d s R hk hd h).1) (θ.center i) ≤ (θ.scale (leastIndex θ hk):ℝ)/100 :=
      le_of_not_gt fun hi => none ⟨i,hi⟩
    simp only [reference,if_neg full]
    rw [thinError _ thin _ (Nat.min_eq_right thin)]
    exact bound

theorem transposeIsometry {d p : ℕ} (U : Matrix (Fin p) (Fin d) ℝ) (hU : U*Uᵀ=1) (y : Point p) :
    ‖liftVec (Uᵀ *ᵥ y)‖ = ‖liftVec y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [←coord_energy,energy_dot]
  change Uᵀ *ᵥ y ⬝ᵥ Uᵀ *ᵥ y = y ⬝ᵥ y
  rw [Matrix.mulVec_transpose,← Matrix.dotProduct_mulVec,Matrix.mulVec_vecMul,hU, Matrix.one_mulVec]

theorem dist_eq (x y : Point d) : Parameters.dist₂ x y = ‖liftVec (x-y)‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _),← coord_energy]
  rfl

theorem separation {d p : ℕ} (U : Matrix (Fin p) (Fin d) ℝ) (hU : U*Uᵀ=1) (o x y : Point d) (σ : ℝ)
    (hx : error U o x ≤ σ/100) (hy : error U o y ≤ σ/100) :
    Parameters.dist₂ x y - σ/50 ≤ Parameters.dist₂ (project U o x) (project U o y) := by
  let res (x : Point d) := liftVec ((x-o) - Uᵀ *ᵥ (project U o x))
  let v := project U o x - project U o y
  have id : liftVec (x-y) = (res x-res y) + liftVec (Uᵀ *ᵥ v) := by
    dsimp only [v,res]
    rw [Matrix.mulVec_sub]
    ext i
    change x i-y i = (((x i-o i)-_)-((y i-o i)-_))+(_-_)
    ring
  rw [dist_eq,dist_eq,id]
  change ‖res x‖ ≤ σ/100 at hx
  change ‖res y‖ ≤ σ/100 at hy
  have bound := norm_add_le (res x-res y) (liftVec (Uᵀ *ᵥ v))
  rw [transposeIsometry U hU] at bound
  change _ ≤ ‖liftVec v‖
  linarith [norm_sub_le (res x) (res y)]

/-- For every realized reference history, projection of the next independent draw
preserves the full mixture weights and scales exactly. -/
theorem freshMixture {k d : ℕ} (A s R : ℕ) (θ : Parameters k d) (hk : 0<k) (hd : 0<d)
    (h : History d (historySize A k d s R)) :
    let P := reference A k d s R hk hd h
    MeasurePreserving (project (Matrix.of P.2) P.1) θ.law
      (projectedParameters (Matrix.of P.2) P.1 θ).law :=
  mixtureProjection _ (orthogonalReference A s R hk hd h) _ θ

end SeparatedGMM.AffineFit
