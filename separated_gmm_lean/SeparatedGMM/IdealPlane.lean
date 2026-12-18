import SeparatedGMM.PhysicalLayout
import SeparatedGMM.LowPhysical

/-! Shared reference plane for the single-tape initializer: its sketch normals
come from their assigned coordinates of the same finite Gaussian stream. -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Set
namespace SeparatedGMM.IdealPlane
open PhysicalLayout AffineFit
variable {k d p : ℕ}

abbrev Input (k d s R : ℕ) := Draws d (AffineSampling.sampleSize k d s R) × Seed d (min d k)
def layout (k d s R : ℕ) : Layout d (Input k d s R) :=
  pair (draws d (AffineSampling.sampleSize k d s R)) (array d (normals d (min d k)))

def plane (k d s R : ℕ) (x : Input k d s R) : Plane d (min d k) :=
  if d≤k then (0,fallback (Nat.min_le_left d k)) else (origin x.1,fit (Nat.min_le_left d k) s R x.1 x.2)

theorem orth (k d s R : ℕ) (x : Input k d s R) :
    (Matrix.of (plane k d s R x).2)*(Matrix.of (plane k d s R x).2)ᵀ=1 := by
  unfold plane; split
  · exact fallbackOrthogonal _
  · exact checkedOrthogonal _ _

theorem measurablePlane (k d s R : ℕ) : Measurable (plane k d s R) := by
  unfold plane; by_cases h : d≤k
  · simp only [if_pos h]; exact measurable_const
  · simp only [if_neg h]
    have mo : Measurable (fun x : Input k d s R => origin x.1) := by
      apply measurable_pi_lambda; intro i
      simp only [origin,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]; fun_prop
    exact mo.prodMk (measurableFit _ s R)

private theorem full {d p : ℕ} (hp : p≤d) (eq : p=d) (x : Point d) :
    error (fallback hp) 0 x=0 := by
  subst p
  have id : fallback (le_refl d)=1 := by ext i j; simp [fallback,Matrix.one_apply,eq_comm]
  simp [error,id,liftVec]

private theorem thinRisk {k d q s R : ℕ} (thin : k+1≤d) (hq : q≤d) (eq : q=k+1)
    (P : Parameters (k+1) d) (σ : ℝ)
    (bound : ((Sampling.tape P.law (AffineSampling.sampleSize (k+1) d s R)).prod (Eigenbasis.sketchLaw (Fin d) (Fin (k+1)))).real
      (failure thin s R P σ)≤41/10000) :
    ((Sampling.tape P.law (AffineSampling.sampleSize (k+1) d s R)).prod (Sampling.tape (Sampling.tape (gaussianReal 0 1) q) d)).real
      {x | ¬∀ i, error (fit hq s R x.1 x.2) (origin x.1) (P.center i)≤σ/100} ≤41/10000 := by
  subst q; simpa only [AffineFit.failure,not_forall,not_le] using bound

theorem risk {s R C : ℕ} (P : Parameters k d) (hk : 0<k) (hs : 1≤s) (hR : 1≤R)
    (prom : P.Promised s R C) :
    ((layout k d s R).law P.law).real {x | ¬quality (plane k d s R x) P (P.scale (leastIndex P hk))} ≤41/10000 := by
  by_cases h : d≤k
  · have empty : {x | ¬quality (plane k d s R x) P (P.scale (leastIndex P hk))}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr; intro x bad
      apply bad; intro i
      rw [plane,if_pos h]
      rw [full _ (Nat.min_eq_left h)]
      positivity
    rw [empty,measureReal_empty]; norm_num
  · rcases k with _|k
    · omega
    have thin : k+1≤d := by omega
    have b := iidFailure thin hs hR P (P.positive (leastIndex P hk))
      (fun i => (show (P.scale (leastIndex P hk):ℝ)≤P.scale i from leastIndex_spec P hk i))
      (fun i => prom.2.1 i (leastIndex P hk)) prom.1
    simp only [plane,if_neg h,quality,layout,PhysicalLayout.pair,PhysicalLayout.draws,
      PhysicalLayout.array,PhysicalLayout.normals]
    exact thinRisk thin _ (Nat.min_eq_right thin) P _ b

end SeparatedGMM.IdealPlane
