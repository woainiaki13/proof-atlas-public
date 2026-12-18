import Conjectures.Erdos.SkolemConfluentSamples
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
open NumberField Finset Real
private theorem detBound : (
by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (t : ℕ) (U : ℝ), 1 ≤ U → ∀ A : Matrix (Fin t) (Fin t) K,
    (∀ i j, IsIntegral ℤ (A i j)) →
    (∀ (σ : K →ₐ[ℚ] ℂ) i j, ‖σ (A i j)‖ ≤ U) →
    Height.logHeight₁ A.det ≤ (Module.finrank ℚ K : ℝ) * Real.log ((t.factorial : ℝ) * U^t)
) := by
  classical
  intro K _ _ t U hu A ha hb
  let B := (t.factorial : ℝ) * U^t
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos t) (one_le_pow₀ hu)
  have hf (w : FinitePlace K) : log⁺ (w A.det) = 0 := by
    rw [posLog_eq_zero_iff, abs_of_nonneg (show 0 ≤ w A.det from w.val.nonneg _), ← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K w.maximalIdeal (⟨A.det, IsIntegral.det ha⟩ : 𝓞 K)
  have hi (w : InfinitePlace K) : log⁺ (w A.det) ≤ log B := by
    rw [posLog_eq_log_max_one (show 0 ≤ w A.det from w.val.nonneg _)]
    apply log_le_log (by positivity)
    refine max_le hB ?_
    let σ := w.embedding.toRatAlgHom
    rw [← InfinitePlace.norm_embedding_eq, Matrix.det_apply', map_sum]
    apply (norm_sum_le _ _).trans
    apply le_trans (b := ∑ _ : Equiv.Perm (Fin t), U^t)
    · apply sum_le_sum
      intro p _
      rw [map_mul, norm_mul, map_prod, norm_prod]
      have hs : ‖w.embedding ((p.sign : ℤ) : K)‖ = 1 := by
        rcases Int.units_eq_one_or p.sign with h | h <;> simp [h]
      rw [hs, one_mul]
      simpa using! Finset.prod_le_prod₀ (s := (univ : Finset (Fin t)))
        (f := fun i => ‖σ (A (p i) i)‖) (g := fun _ => U)
        (fun i _ => norm_nonneg _) (fun i _ => hb σ _ _)
    · simp [B, Fintype.card_perm]
  rw [NumberField.logHeight₁_eq]
  simp_rw [hf]
  rw [finsum_zero, add_zero, ← InfinitePlace.sum_mult_eq (K := K), Nat.cast_sum, sum_mul]
  exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hi w) (by positivity)
private theorem crBound : (
by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (t : ℕ) (U : ℝ), 1 ≤ U → ∀ A : Matrix (Fin t) (Fin t) K,
    (∀ i j, IsIntegral ℤ (A i j)) →
    (∀ (σ : K →ₐ[ℚ] ℂ) i j, ‖σ (A i j)‖ ≤ U) →
    A.det ≠ 0 → ∀ x : Fin t → K, (∀ i, IsIntegral ℤ (A.mulVec x i)) →
    (∀ (σ : K →ₐ[ℚ] ℂ) i, ‖σ (A.mulVec x i)‖ ≤ U) →
    ∀ i, Height.logHeight₁ (x i) ≤ 2 * (Module.finrank ℚ K : ℝ) * Real.log ((t.factorial : ℝ) * U^t)
) := by
  classical
  intro K _ _ t U hu A ha hb hn x hc hd i
  let B := A.updateCol i (A.mulVec x)
  have hB : ∀ j k, IsIntegral ℤ (B j k) := by
    intro j k
    by_cases h : k = i
    · subst k; simpa [B] using hc j
    · simpa [B, Matrix.updateCol_ne h] using ha j k
  have hC : ∀ (σ : K →ₐ[ℚ] ℂ) j k, ‖σ (B j k)‖ ≤ U := by
    intro σ j k
    by_cases h : k = i
    · subst k; simpa [B] using hd σ j
    · simpa [B, Matrix.updateCol_ne h] using hb σ j k
  have he : B.det = A.det * x i := by
    unfold B
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have hx : x i = B.det * A.det⁻¹ := by rw [he]; field_simp
  rw [hx]
  apply (Height.logHeight₁_mul_le _ _).trans
  rw [Height.logHeight₁_inv]
  linarith [detBound K t U hu A ha hb, detBound K t U hu B hB hC]

open Polynomial
private theorem sampleAux (uniq : ∀ (K : Type) [Field K] [CharZero K] (s k : ℕ), 1 ≤ s → 1 ≤ k →
  ∀ α : Fin s → K, Function.Injective α → (∀ i, α i ≠ 0) →
  ∀ P : Fin s → Polynomial K, (∀ i, (P i).natDegree < k) →
  (∀ n : ℕ, n < s*k → (∑ i : Fin s, (P i).eval (n : K) * (α i)^n) = 0) →
  ∀ i, P i = 0) : (
by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (s k : ℕ), 1 ≤ s → 1 ≤ k →
    ∀ a : Fin s → K, Function.Injective a → (∀ i, a i ≠ 0) →
    (∀ i, IsIntegral ℤ (a i)) →
    ∀ P : Fin s → Polynomial K, (∀ i, (P i).natDegree < k) →
    let t := s*k
    let u := fun n : ℕ => ∑ i, (P i).eval (n : K) * (a i)^n
    ∀ U : ℝ, 1 ≤ U →
    (∀ n < t, IsIntegral ℤ (u n)) →
    (∀ (σ : K →ₐ[ℚ] ℂ) n, n < t → ‖σ (u n)‖ ≤ U) →
    (∀ (σ : K →ₐ[ℚ] ℂ) (n j : ℕ), n < t → j < k →
      ∀ i, ‖(n : ℂ)^j * (σ (a i))^n‖ ≤ U) →
    ∀ i j, Height.logHeight₁ ((P i).coeff j) ≤ 2 * (Module.finrank ℚ K : ℝ) * Real.log ((t.factorial : ℝ) * U^t)
) := by
  classical
  intro K _ _ s k hs hk a ha h0 hint P hP t u U hU hu hb he i j
  let e : Fin s × Fin k ≃ Fin t := finProdFinEquiv
  let A : Matrix (Fin t) (Fin t) K := fun n l =>
    (n.val : K)^(e.symm l).2.val * (a (e.symm l).1)^n.val
  let Q (v : Fin t → K) (r : Fin s) : K[X] :=
    ∑ j : Fin k, C (v (e (r,j))) * X^j.val
  have ev (v : Fin t → K) (n : Fin t) :
      A.mulVec v n = ∑ r, (Q v r).eval (n.val : K) * (a r)^n.val := by
    change (∑ l, A n l * v l) = _
    rw [← e.sum_comp, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro r _
    unfold Q
    rw [eval_finsetSum, sum_mul]
    apply sum_congr rfl
    intro l _
    simp only [A, Equiv.symm_apply_apply, eval_mul, eval_C, eval_pow, eval_X]
    ring
  have hn : A.det ≠ 0 := by
    intro hh
    obtain ⟨v,hv,hz⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := A)).mpr hh
    have hd (r : Fin s) : (Q v r).natDegree < k := by
      apply lt_of_le_of_lt _ (show k-1 < k by omega)
      apply natDegree_sum_le_of_forall_le
      intro l _
      exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    have hh' := uniq K s k hs hk a ha h0 (Q v) hd (by
      intro n h
      exact (ev v ⟨n,h⟩).symm.trans (congrFun hz ⟨n,h⟩))
    apply hv
    funext l
    obtain ⟨⟨r,b⟩,rfl⟩ := e.surjective l
    have hc := congrArg (fun p : K[X] => p.coeff b.val) (hh' r)
    simpa [Q, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using hc
  let x : Fin t → K := fun l => (P (e.symm l).1).coeff (e.symm l).2.val
  have eq (n : Fin t) : A.mulVec x n = u n.val := by
    rw [ev]
    apply sum_congr rfl
    intro r _
    have hq : Q x r = P r := by
      unfold Q
      simp only [x, Equiv.symm_apply_apply]
      exact (Fin.sum_univ_eq_sum_range (fun j => C ((P r).coeff j) * X^j) k).trans
        ((P r).as_sum_range_C_mul_X_pow' (hP r)).symm
    rw [hq]
  have ans := crBound K t U hU A (fun n l =>
    ((isIntegral_natCast (R := ℤ) n.val).pow _).mul ((hint _).pow _))
    (by intro σ n l; simpa [A] using he σ n.val (e.symm l).2.val n.isLt (e.symm l).2.isLt (e.symm l).1)
    hn x (by intro n; rw [eq]; exact hu _ n.isLt)
    (by intro σ n; rw [eq]; exact hb σ _ n.isLt)
  by_cases hj : j < k
  · simpa [x] using ans (e (i,⟨j,hj⟩))
  rw [coeff_eq_zero_of_natDegree_lt ((hP i).trans_le (le_of_not_gt hj))]
  exact (by simpa using Height.zero_le_logHeight₁ (x (e (i,⟨0,hk⟩))) :
    Height.logHeight₁ (0:K) ≤ Height.logHeight₁ (x (e (i,⟨0,hk⟩)))).trans (ans _)

theorem Conjectures.Erdos.SkolemSampleHeight : (
by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (s k : ℕ), 1 ≤ s → 1 ≤ k →
    ∀ a : Fin s → K, Function.Injective a → (∀ i, a i ≠ 0) →
    (∀ i, IsIntegral ℤ (a i)) →
    ∀ P : Fin s → Polynomial K, (∀ i, (P i).natDegree < k) →
    let t := s*k
    let u := fun n : ℕ => ∑ i, (P i).eval (n : K) * (a i)^n
    ∀ U : ℝ, 1 ≤ U →
    (∀ n < t, IsIntegral ℤ (u n)) →
    (∀ (σ : K →ₐ[ℚ] ℂ) n, n < t → ‖σ (u n)‖ ≤ U) →
    (∀ (σ : K →ₐ[ℚ] ℂ) (n j : ℕ), n < t → j < k →
      ∀ i, ‖(n : ℂ)^j * (σ (a i))^n‖ ≤ U) →
    ∀ i j, Height.logHeight₁ ((P i).coeff j) ≤ 2 * (Module.finrank ℚ K : ℝ) * Real.log ((t.factorial : ℝ) * U^t)
) := by
  exact sampleAux Conjectures.Erdos.SkolemConfluentSamples

