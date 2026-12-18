import SeparatedGMM.ClippedGram
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp

/-! # Numerical thresholding and Jacobi pivots

The low-rank bound controls a subspace characterized by its Rayleigh
quotients. Here the retained space is explicitly the span of those
approximate diagonal entries above the implemented threshold.
-/

noncomputable section
open scoped ComplexConjugate
namespace SeparatedGMM.Jacobi

section Threshold

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype κ]

def diagForm (B : OrthonormalBasis κ ℂ E) (a : κ → ℝ) (w : E) : ℝ :=
  ∑ i, a i * ‖inner ℂ (B i) w‖ ^ 2

def retained (B : OrthonormalBasis κ ℂ E) (a : κ → ℝ) (θ : ℝ) : Submodule ℂ E :=
  Submodule.span ℂ (Set.range (fun i : {i // θ < a i} => B i.1))

/-- The retained dimension equals the number of entries passing the actual
threshold test. -/
theorem retainedCount (B : OrthonormalBasis κ ℂ E) (a : κ → ℝ) (θ : ℝ) :
    Module.finrank ℂ (retained B a θ) = (Finset.univ.filter (fun i => θ < a i)).card := by
  classical
  have hli := B.orthonormal.linearIndependent.comp
    ((↑) : {i // θ < a i} → κ) Subtype.val_injective
  simpa [retained, Fintype.card_subtype] using finrank_span_eq_card hli

/-- Operator-norm error gives exactly the homogeneous form error used
by the threshold test. -/
theorem formError (K D : E →L[ℂ] E) {ε : ℝ} (h : ‖K-D‖ ≤ ε) (w : E) :
    |(inner ℂ w (K w)).re - (inner ℂ w (D w)).re| ≤ ε * ‖w‖ ^ 2 := by
  rw [← Complex.sub_re, ← inner_sub_right]
  calc
    _ ≤ ‖inner ℂ w ((K-D) w)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖w‖ * ‖(K-D) w‖ := norm_inner_le_norm _ _
    _ ≤ ‖w‖ * (ε * ‖w‖) := mul_le_mul_of_nonneg_left
      (((K-D).le_opNorm w).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

private theorem coeffVanishing (B : OrthonormalBasis κ ℂ E) (a : κ → ℝ) (θ : ℝ)
    {w : E} (hw : w ∈ retained B a θ) {i : κ} (hi : ¬ θ < a i) : inner ℂ (B i) w = 0 := by
  have hl : retained B a θ ≤ LinearMap.ker (innerSL ℂ (B i)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change inner ℂ (B i) (B j.1) = 0
    exact B.orthonormal.2 (fun e => hi (e.symm ▸ j.2))
  exact hl hw

/-- Rayleigh bounds after thresholding, in both retained and discarded
directions. An operator approximation with error `ε` implies the
homogeneous quadratic-form error in the hypothesis. -/
theorem thresholdRayleigh (B : OrthonormalBasis κ ℂ E) (a : κ → ℝ) (K : E → ℝ) (θ ε : ℝ)
    (herr : ∀ w, |K w - diagForm B a w| ≤ ε * ‖w‖ ^ 2) :
    (∀ w ∈ retained B a θ, (θ - ε) * ‖w‖ ^ 2 ≤ K w) ∧
    (∀ w ∈ (retained B a θ)ᗮ, K w ≤ (θ + ε) * ‖w‖ ^ 2) := by
  constructor
  · intro w hw
    have hd : θ * ‖w‖ ^ 2 ≤ diagForm B a w := by
      rw [← B.sum_sq_norm_inner_right w, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : θ < a i
      · exact mul_le_mul_of_nonneg_right hi.le (sq_nonneg _)
      · simp [coeffVanishing B a θ hw hi]
    linarith [(abs_le.mp (herr w)).1]
  · intro w hw
    have hd : diagForm B a w ≤ θ * ‖w‖ ^ 2 := by
      rw [← B.sum_sq_norm_inner_right w, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : θ < a i
      · have hm : B i ∈ retained B a θ := Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
        simp [(Submodule.mem_orthogonal _ _).mp hw (B i) hm]
      · exact mul_le_mul_of_nonneg_right (le_of_not_gt hi) (sq_nonneg _)
    linarith [(abs_le.mp (herr w)).2]

end Threshold

/-- Truncation of the actual masked Gram. On the stated homogeneous error
event for the computed diagonal approximation, the rank cap succeeds and
every accepted conditional mean obeys its discarded-space bound. -/
theorem maskedGramThreshold {d M : ℕ} {κ ι : Type*} [Fintype κ] [Fintype ι]
    (F : κ → ι → GaussianOperator.GaussianL2 (Fin d)) (mass ρ b : κ → ℝ)
    (L : ℕ) (B : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (a : ι → ℝ) {θ H q : ℝ}
    (hθ : 0 < θ) (hq₀ : 0 ≤ q) (hq : q ≤ 1)
    (hu : ∀ i, ρ i ^ 2 + b i ^ 2 = 1) (hρ : ∀ i, 0 ≤ ρ i) (hρq : ∀ i, ρ i ≤ q)
    (hm : ∀ i, 0 ≤ mass i) (hsub : ∑ i, mass i ≤ 1)
    (hclip : ∀ i, ∀ᵐ x ∂GaussianOperator.γ (Fin d), ‖ClippedGram.feature (F i) x‖ ≤ H)
    (hrank : 2 * (Fintype.card κ * (d + L).choose L) ≤ M)
    (htrace : q ^ (L + 1) * H ^ 2 ≤ M * θ / 100)
    (herr : ∀ w, |(∑ i, mass i * ClippedGram.gram (F i) (ρ i) (b i) w) -
      diagForm B a w| ≤ θ / 2 * ‖w‖ ^ 2) :
    Module.finrank ℂ (retained B a θ) ≤ M ∧ ∀ i,
      mass i * ‖(retained B a θ)ᗮ.starProjection (ClippedGram.coeff (F i) 0)‖ ^ 2 ≤
        3 * θ / 2 := by
  let K (w) := ∑ i, mass i * ClippedGram.gram (F i) (ρ i) (b i) w
  have ht := thresholdRayleigh B a K θ (θ/2) herr
  have ht' : ∀ w ∈ retained B a θ, θ / 2 * ‖w‖ ^ 2 ≤ K w := by
    simpa only [show θ - θ/2 = θ/2 by ring] using ht.1
  constructor
  · have hR := ClippedGram.clippedMixtureRank F mass ρ b L (retained B a θ) (half_pos hθ).le
      hq₀ hq hu hρ hρq hm hsub hclip ht'
    have hr : 2 * ((Fintype.card κ * (d + L).choose L : ℕ) : ℝ) ≤ (M : ℝ) :=
      by exact_mod_cast hrank
    have hc := mul_le_mul_of_nonneg_right hr hθ.le
    have hdim : (Module.finrank ℂ (retained B a θ) : ℝ) * θ ≤ (M : ℝ) * θ := by
      linarith [mul_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M) hθ.le]
    exact_mod_cast (le_of_mul_le_mul_right hdim hθ)
  · intro i
    apply Band.discardedMean_sq _ _ K (by positivity)
    · intro w
      have hg := ClippedGram.maskedGramDominatesMean F mass ρ b hm hu hρ i w
      have hmean : ClippedGram.coeff (F i) 0 =
          WithLp.toLp 2 (fun j => ∫ x, F i j x ∂GaussianOperator.γ (Fin d)) := by
        ext j; exact ClippedGram.coeffZero (F i) j
      simpa only [hmean] using hg
    · simpa only [show θ+θ/2 = 3*θ/2 by ring] using ht.2

/-- Real-arithmetic phase choice for a nonzero complex pivot. -/
theorem phasePivot (z : ℂ) (hz : z ≠ 0) :
    let p := conj z / (‖z‖ : ℂ)
    ‖p‖ = 1 ∧ z * p = (‖z‖ : ℂ) := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hnc : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  constructor
  · simp [hn]
  · dsimp only
    rw [← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow,
      div_eq_iff hnc, pow_two]

/-- An explicit real two-coordinate rotation for a Hermitian pivot after
the phase step. The slope solves the pivot-annihilating quadratic. -/
theorem rotatePivot (a b z : ℝ) (hz : z ≠ 0) :
    let t := ((b - a) + Real.sqrt ((b - a)^2 + 4*z^2)) / (2*z)
    let c := 1 / Real.sqrt (1 + t^2)
    let s := t / Real.sqrt (1 + t^2)
    c^2 + s^2 = 1 ∧ z * (c^2 - s^2) + (b-a) * c*s = 0 := by
  let D := (b-a)^2 + 4*z^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let t := ((b-a) + Real.sqrt D) / (2*z)
  have ht : z * (1-t^2) + (b-a)*t = 0 := by
    dsimp [t]
    field_simp
    nlinarith [Real.sq_sqrt hD]
  let r := Real.sqrt (1+t^2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r^2 = 1+t^2 := Real.sq_sqrt (by positivity)
  change (1/r)^2 + (t/r)^2 = 1 ∧ z*((1/r)^2-(t/r)^2)+(b-a)*(1/r)*(t/r) = 0
  constructor
  · field_simp
    nlinarith only [hr2]
  · field_simp
    nlinarith only [ht]

/-- Squared magnitudes of the two entries from any other row to a pivot
pair are conserved by its real rotation. This also holds after the unit
complex phase step. -/
theorem rotateEnergy (c s : ℝ) (hu : c^2+s^2=1) (u v p : ℂ) (hp : ‖p‖ = 1) :
    ‖(c : ℂ)*u+(s : ℂ)*(p*v)‖^2 + ‖-(s : ℂ)*u+(c : ℂ)*(p*v)‖^2 = ‖u‖^2 + ‖v‖^2 := by
  set w := p*v
  have hw : ‖w‖ = ‖v‖ := by simp [w, hp]
  rw [← hw]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_im,
    Complex.ofReal_re]
  linear_combination (u.re^2 + u.im^2 + w.re^2 + w.im^2) * hu

def pivotBlock (a b : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a : ℂ), z; conj z, (b : ℂ)]

def jacobiMatrix (c s : ℝ) (p : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(c : ℂ), -(s : ℂ); p*s, p*c]

/-- The phase and rotation form a unitary change of basis. Matrix
conjugation by that change of basis annihilates the actual pivot entry. -/
theorem jacobiConjugation (a b c s : ℝ) (z p : ℂ) (hp : ‖p‖ = 1)
    (hz : z*p = (‖z‖ : ℂ)) (hu : c^2+s^2=1)
    (hoff : ‖z‖ * (c^2-s^2)+(b-a)*c*s=0) :
    let U := jacobiMatrix c s p
    U.conjTranspose * U = 1 ∧ (U.conjTranspose * pivotBlock a b z * U) 0 1 = 0 := by
  have hp' : conj p*p=1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hp]; simp
  have hz' : conj z * conj p = (‖z‖ : ℂ) := by
    simpa using congrArg (starRingEnd ℂ) hz
  have hu' : (c : ℂ)^2 + (s : ℂ)^2 = 1 := by exact_mod_cast hu
  have hoff' : (‖z‖ : ℂ) * ((c:ℂ)^2-(s:ℂ)^2)+((b:ℂ)-a)*c*s=0 := by exact_mod_cast hoff
  dsimp only
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [jacobiMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply]
    · linear_combination hu' + (s:ℂ)^2 * hp'
    · linear_combination (s:ℂ)*(c:ℂ)*hp'
    · linear_combination (s:ℂ)*(c:ℂ)*hp'
    · linear_combination hu' + (c:ℂ)^2 * hp'
  · simp [jacobiMatrix, pivotBlock, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    linear_combination hoff' + (c:ℂ)^2 * hz - (s:ℂ)^2 * hz' + (b:ℂ)*(c:ℂ)*(s:ℂ)*hp'

/-- Conjugating the full matrix by the extended two-coordinate matrix
rotates the cross-block columns and keeps the remaining principal block. -/
theorem blockConjugation {m : ℕ} (Q U : Matrix (Fin 2) (Fin 2) ℂ)
    (D : Matrix (Fin m) (Fin 2) ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    let T := Matrix.fromBlocks U 0 0 (1 : Matrix (Fin m) (Fin m) ℂ)
    T.conjTranspose * Matrix.fromBlocks Q D.conjTranspose D A * T =
      Matrix.fromBlocks (U.conjTranspose * Q * U) (D * U).conjTranspose (D * U) A := by
  simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]

def crossBlock {m : ℕ} (u v : Fin m → ℂ) : Matrix (Fin m) (Fin 2) ℂ :=
  fun i => ![u i, v i]

/-- These are the cross-block entries in the preceding matrix identity. -/
theorem crossBlockJacobi {m : ℕ} (u v : Fin m → ℂ) (c s : ℝ) (p : ℂ) :
    crossBlock u v * jacobiMatrix c s p =
      crossBlock (fun i => (c:ℂ)*u i+(s:ℂ)*(p*v i)) (fun i => -(s:ℂ)*u i+(c:ℂ)*(p*v i)) := by
  ext i j
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, crossBlock, jacobiMatrix] <;> ring

/-- The eliminated conjugate pivot is also zero, by Hermitian symmetry. -/
theorem conjugatePivot {a b : ℝ} {z : ℂ} (U : Matrix (Fin 2) (Fin 2) ℂ)
    (h : (U.conjTranspose * pivotBlock a b z * U) 0 1 = 0) :
    (U.conjTranspose * pivotBlock a b z * U) 1 0 = 0 := by
  have H : (pivotBlock a b z).conjTranspose = pivotBlock a b z := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pivotBlock, Matrix.conjTranspose_apply]
  have hH : (U.conjTranspose * pivotBlock a b z * U).conjTranspose =
      U.conjTranspose * pivotBlock a b z * U := by simp [H, Matrix.mul_assoc]
  have hh := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 0) hH
  simpa [Matrix.conjTranspose_apply, h] using hh.symm

/-- The squared off-diagonal Frobenius norm with the two selected pivot
coordinates written first. `z` is the pivot, `u,v` are the two
cross-block columns, and `A` is the remaining principal block. -/
def blockOffEnergy {m : ℕ} (z : ℂ) (u v : Fin m → ℂ) (A : Fin m → Fin m → ℂ) : ℝ :=
  2 * (‖z‖ ^ 2 + ∑ i, (‖u i‖ ^ 2 + ‖v i‖ ^ 2)) +
    ∑ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ^ 2

def offEnergy {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else ‖A i j‖ ^ 2

/-- A Frobenius residual certificate bounds the Euclidean norm error on
every input. This also applies to empirical matrix error. -/
theorem frobeniusResidual {κ : Type*} [Fintype κ] (A : Matrix κ κ ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hF : (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤ ε ^ 2) (w : EuclideanSpace ℂ κ) :
    ‖WithLp.toLp 2 (A.mulVec w)‖ ≤ ε * ‖w‖ := by
  let row (i : κ) : EuclideanSpace ℂ κ := WithLp.toLp 2 (fun j => conj (A i j))
  have hrow (i : κ) : inner ℂ (row i) w = A.mulVec w i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply', row, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl (fun j _ => by simp)
  have hsq (i : κ) : ‖A.mulVec w i‖ ^ 2 ≤ (∑ j, ‖A i j‖ ^ 2) * ‖w‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg (inner ℂ (row i) w))
      (norm_inner_le_norm (𝕜 := ℂ) (row i) w) 2
    simpa [hrow, mul_pow, EuclideanSpace.norm_sq_eq (row i), row] using h
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hsq i)
  rw [← Finset.sum_mul] at hsum
  have h := hsum.trans (mul_le_mul_of_nonneg_right hF (sq_nonneg ‖w‖))
  have h' : ‖WithLp.toLp 2 (A.mulVec w)‖ ^ 2 ≤ (ε * ‖w‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow]
    exact h
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))).mp h'

/-- Dropping off-diagonal entries after Jacobi rotations incurs at most
the square root of the remaining off-diagonal energy in operator norm. -/
theorem diagonalResidual {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (hF : offEnergy A ≤ ε ^ 2) (w : EuclideanSpace ℂ κ) :
    ‖WithLp.toLp 2 ((A - Matrix.diagonal A.diag).mulVec w)‖ ≤ ε * ‖w‖ := by
  apply frobeniusResidual _ hε _ w
  convert hF using 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j <;> simp [h, Matrix.diagonal, Matrix.diag]

private theorem offEnergyErase {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    offEnergy A = ∑ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  have he : Finset.univ.erase i = Finset.univ.filter (fun j => i ≠ j) := by ext j; simp [eq_comm]
  rw [he, Finset.sum_filter]
  exact Finset.sum_congr rfl (fun j _ => by by_cases h : i = j <;> simp [h])

private theorem offEnergyBlocks {m : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (D : Matrix (Fin m) (Fin 2) ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    offEnergy (Matrix.fromBlocks Q D.conjTranspose D A) =
      (‖Q 0 1‖^2 + ‖Q 1 0‖^2) + 2*(∑ i, (‖D i 0‖^2 + ‖D i 1‖^2)) + offEnergy A := by
  simp [offEnergy, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Finset.sum_add_distrib]
  ring

theorem offEnergyPivotBlocks {m : ℕ} (a b : ℝ) (z : ℂ) (u v : Fin m → ℂ)
    (A : Matrix (Fin m) (Fin m) ℂ) :
    offEnergy (Matrix.fromBlocks (pivotBlock a b z) (crossBlock u v).conjTranspose (crossBlock u v) A) =
      blockOffEnergy z u v A := by
  rw [offEnergyBlocks, offEnergyErase]
  simp [pivotBlock, crossBlock, blockOffEnergy]
  ring

theorem pivotEnergyDrop {m : ℕ} (z : ℂ) (u v : Fin m → ℂ) (A : Fin m → Fin m → ℂ)
    (c s : ℝ) (hu : c^2+s^2=1) (p : ℂ) (hp : ‖p‖ = 1) :
    blockOffEnergy 0 (fun i => (c:ℂ)*u i+(s:ℂ)*(p*v i))
      (fun i => -(s:ℂ)*u i+(c:ℂ)*(p*v i)) A = blockOffEnergy z u v A - 2*‖z‖^2 := by
  simp only [blockOffEnergy, rotateEnergy c s hu _ _ p hp, norm_zero]
  ring

private theorem maxPivotBudget {m : ℕ} (z : ℂ) (u v : Fin m → ℂ) (A : Fin m → Fin m → ℂ)
    (hu : ∀ i, ‖u i‖ ≤ ‖z‖) (hv : ∀ i, ‖v i‖ ≤ ‖z‖)
    (hA : ∀ i j, i ≠ j → ‖A i j‖ ≤ ‖z‖) :
    blockOffEnergy z u v A ≤ ((m : ℝ) + 2) * (m + 1) * ‖z‖ ^ 2 := by
  have hc : (∑ i, (‖u i‖ ^ 2 + ‖v i‖ ^ 2)) ≤ m * (‖z‖^2 + ‖z‖^2) := by
    simpa [mul_add] using Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hu i) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hv i) 2))
  have hr (i : Fin m) :
      (∑ j ∈ Finset.univ.erase i, ‖A i j‖ ^ 2) ≤ ((m - 1 : ℕ) : ℝ) * ‖z‖ ^ 2 := by
    have hrow := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j hj =>
      pow_le_pow_left₀ (norm_nonneg _) (hA i j (Finset.ne_of_mem_erase hj).symm) 2)
    simpa using hrow
  have hr' : (∑ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ^ 2) ≤
      m * (((m - 1 : ℕ) : ℝ) * ‖z‖ ^ 2) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hr i)
  have hid : (m : ℝ) * ((m - 1 : ℕ) : ℝ) = (m : ℝ)*((m : ℝ)-1) := by
    cases m <;> simp
  unfold blockOffEnergy
  rw [← mul_assoc, hid] at hr'
  linarith only [hc, hr']

/-- A largest off-diagonal pivot in a block of size `m+2` decreases
the off-diagonal energy by at least the fraction `2/((m+2)(m+1))`.
The unitary phase and the two-column rotation act on every cross entry. -/
theorem largestPivotContraction {m : ℕ} (z : ℂ) (u v : Fin m → ℂ) (A : Fin m → Fin m → ℂ)
    (hu : ∀ i, ‖u i‖ ≤ ‖z‖) (hv : ∀ i, ‖v i‖ ≤ ‖z‖)
    (hA : ∀ i j, i ≠ j → ‖A i j‖ ≤ ‖z‖)
    (c s : ℝ) (hcs : c^2+s^2=1) (p : ℂ) (hp : ‖p‖ = 1) :
    blockOffEnergy 0 (fun i => (c:ℂ)*u i+(s:ℂ)*(p*v i))
      (fun i => -(s:ℂ)*u i+(c:ℂ)*(p*v i)) A ≤
        (1 - 2 / (((m:ℝ)+2)*(m+1))) * blockOffEnergy z u v A := by
  let n := ((m:ℝ)+2)*(m+1)
  have hn : 0 < n := by dsimp [n]; positivity
  have h := maxPivotBudget z u v A hu hv hA
  have h' : blockOffEnergy z u v A / n ≤ ‖z‖^2 :=
    (div_le_iff₀ hn).2 (by simpa [n, mul_comm (‖z‖^2)] using h)
  rw [pivotEnergyDrop z u v A c s hcs p hp]
  change _ ≤ (1-2/n)*_
  simp only [div_eq_mul_inv] at h' ⊢
  linarith only [h']

/-- A square-root Jacobi step on the full matrix, with the pivot
coordinates ordered first. Its unitary two-coordinate update achieves the
stated worst-case Frobenius reduction for a largest nonzero pivot. -/
theorem matrixJacobiStep {m : ℕ} (a b : ℝ) (z : ℂ) (hz : z ≠ 0)
    (u v : Fin m → ℂ) (A : Matrix (Fin m) (Fin m) ℂ)
    (hu : ∀ i, ‖u i‖ ≤ ‖z‖) (hv : ∀ i, ‖v i‖ ≤ ‖z‖)
    (hA : ∀ i j, i ≠ j → ‖A i j‖ ≤ ‖z‖) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, U.conjTranspose * U = 1 ∧
      let T := Matrix.fromBlocks U 0 0 (1 : Matrix (Fin m) (Fin m) ℂ)
      let K := Matrix.fromBlocks (pivotBlock a b z) (crossBlock u v).conjTranspose (crossBlock u v) A
      offEnergy (T.conjTranspose * K * T) ≤
        (1 - 2 / (((m:ℝ)+2)*(m+1))) * offEnergy K := by
  let p := conj z / (‖z‖ : ℂ)
  let t := ((b-a)+Real.sqrt ((b-a)^2+4*‖z‖^2))/(2*‖z‖)
  let c := 1 / Real.sqrt (1+t^2)
  let s := t / Real.sqrt (1+t^2)
  have hphase := phasePivot z hz
  have hrot := rotatePivot a b ‖z‖ (norm_ne_zero_iff.mpr hz)
  have hU := jacobiConjugation a b c s z p hphase.1 hphase.2 hrot.1 hrot.2
  refine ⟨jacobiMatrix c s p, hU.1, ?_⟩
  dsimp only
  rw [blockConjugation, offEnergyBlocks, hU.2, conjugatePivot _ hU.2, crossBlockJacobi,
    offEnergyErase, offEnergyPivotBlocks]
  simpa [blockOffEnergy, crossBlock] using
    largestPivotContraction z u v A hu hv hA c s hrot.1 p hphase.1

/-- An a priori Jacobi rotation cap is valid for any initial matrix
obeying the supplied energy bound whenever its geometric budget is met. -/
theorem iterateContraction (E : ℕ → ℝ) (n : ℕ) {q initial target : ℝ}
    (hq : 0 ≤ q) (h0 : E 0 ≤ initial) (hstep : ∀ j < n, E (j+1) ≤ q*E j)
    (hcap : q^n*initial ≤ target) : E n ≤ target := by
  have hb (j : ℕ) (hj : j ≤ n) : E j ≤ q^j * initial := by
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      calc
        _ ≤ q * E j := hstep j hj
        _ ≤ q * (q^j*initial) :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj)) hq
        _ = _ := by rw [pow_succ', mul_assoc]
  exact (hb n le_rfl).trans hcap

/-- An explicit ceiling bound for the number of Jacobi rotations. Here
`D = h(h-1)`, and `initial` and `target` bound squared Frobenius
energies. If the start is already within tolerance the ceiling is zero. -/
theorem jacobiCap (D initial target : ℝ) (hD : 2 ≤ D) (hi : 0 < initial)
    (ht : 0 < target) :
    let n := ⌈D / 2 * Real.log (initial / target)⌉₊
    (1 - 2/D)^n * initial ≤ target := by
  let n := ⌈D / 2 * Real.log (initial / target)⌉₊
  have hD₀ : 0 < D := by linarith
  have hn : D / 2 * Real.log (initial / target) ≤ (n : ℝ) := Nat.le_ceil _
  have hq₀ : 0 ≤ 1 - 2/D := sub_nonneg.mpr ((div_le_one hD₀).mpr hD)
  have hq : 1 - 2/D ≤ Real.exp (-(2/D)) := by linarith only [Real.add_one_le_exp (-(2/D))]
  have hex : (n : ℝ) * -(2/D) ≤ -Real.log (initial / target) := by
    apply (mul_le_mul_iff_of_pos_right hD₀).mp
    field_simp
    linarith only [hn]
  calc
    (1 - 2/D)^n * initial ≤ (Real.exp (-(2/D)))^n * initial :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq₀ hq _) hi.le
    _ = Real.exp ((n:ℝ) * -(2/D)) * initial := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp (-Real.log (initial/target)) * initial :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hex) hi.le
    _ = target := by rw [Real.exp_neg, Real.exp_log (div_pos hi ht)]; field_simp

end SeparatedGMM.Jacobi
