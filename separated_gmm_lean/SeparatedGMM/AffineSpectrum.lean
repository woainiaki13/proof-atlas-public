import SeparatedGMM.Eigenbasis
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-! A rank-k between-group scatter cannot raise the (k+1)st empirical
eigenvalue. The empirical group centers may be arbitrarily far apart. -/
noncomputable section
open Matrix MeasureTheory
open scoped Matrix
namespace SeparatedGMM.AffineFit

abbrev Slot (k m : ℕ) := Fin k ⊕ Fin m

theorem tail_of_kernel {k m : ℕ} (ev : Slot k m → ℝ) (V : Fin k → Slot k m → ℝ)
    (T : ℝ) (horder : ∀ i j, ev (.inr j) ≤ ev (.inl i))
    (hupper : ∀ z, (∀ i, z ⬝ᵥ V i = 0) →
      (∑ a, z a^2 * ev a) ≤ T * PowerSketch.energy z) (j : Fin m) :
    ev (.inr j) ≤ T := by
  classical
  let A : (Fin k ⊕ Unit) → Fin k → ℝ :=
    Sum.elim (fun a i => V i (.inl a)) (fun _ i => V i (.inr j))
  have dep : ¬ LinearIndependent ℝ A := by
    intro h
    have := h.fintype_card_le_finrank
    simp at this
  rw [Fintype.linearIndependent_iff] at dep
  push_neg at dep
  obtain ⟨w, hw, t, ht⟩ := dep
  let z : Slot k m → ℝ := Sum.elim (fun a => w (.inl a)) (Pi.single j (w (.inr ())))
  have ker (i : Fin k) : z ⬝ᵥ V i = 0 := by
    have h := congrFun hw i
    simpa [dotProduct,z,Fintype.sum_sum_type,Pi.single_apply,A,ite_mul] using h
  have en : PowerSketch.energy z = (∑ i, w (.inl i)^2) + w (.inr ())^2 := by
    simp [PowerSketch.energy,z,Fintype.sum_sum_type,Pi.single_apply,ite_pow]
  have pos : 0 < PowerSketch.energy z := by
    rw [en]
    cases t with
    | inl i =>
      have := Finset.single_le_sum (f:= fun a : Fin k => w (.inl a)^2)
        (fun a _ => sq_nonneg _) (Finset.mem_univ i)
      nlinarith only [this,sq_pos_of_ne_zero ht,sq_nonneg (w (.inr ()))]
    | inr u =>
      cases u
      positivity
  have quad : (∑ a, z a ^ 2 * ev a) =
      (∑ a, w (.inl a)^2 * ev (.inl a)) + w (.inr ())^2 * ev (.inr j) := by
    simp [z,Fintype.sum_sum_type,Pi.single_apply,ite_pow,ite_mul]
  have low : ev (.inr j) * PowerSketch.energy z ≤ ∑ a, z a ^ 2 * ev a := by
    rw [en,quad, mul_add,Finset.mul_sum]
    conv_lhs => rhs; rw [mul_comm]
    exact add_le_add_right (Finset.sum_le_sum (fun a _ => by
      simpa only [mul_comm (ev (.inr j))] using mul_le_mul_of_nonneg_left (horder a j)
        (sq_nonneg (w (.inl a))))) _
  exact (mul_le_mul_iff_left₀ pos).mp (low.trans (hupper z ker))

variable {k m : ℕ}
abbrev SMat (k m : ℕ) := Matrix (Slot k m) (Slot k m) ℝ

/-- The eigenvectors are sorted only in the correctness argument. The implementation
never computes them. -/
theorem has_sorted_basis (M : SMat k m) (hM : M.IsHermitian) :
    ∃ (Q : SMat k m) (ev : Slot k m → ℝ), Q*Qᵀ = 1 ∧
      Q*M = Matrix.diagonal ev*Q ∧ ∀ i j, ev (.inr j) ≤ ev (.inl i) := by
  classical
  let hcard : k+m = Fintype.card (Slot k m) := by simp [Slot]
  let order : Slot k m ≃ Fin (Fintype.card (Slot k m)) := finSumFinEquiv.trans (finCongr hcard)
  let e := order.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Slot k m))))
  let U : SMat k m := hM.eigenvectorUnitary
  let Q : SMat k m := fun i a => U a (e i)
  let ev := fun i => hM.eigenvalues (e i)
  have Uorth : Uᵀ * U = 1 := unitary.coe_star_mul_self hM.eigenvectorUnitary
  have orth : Q * Qᵀ = 1 := by
    ext i j
    have h := congrFun (congrFun Uorth (e i)) (e j)
    simpa [Q,Matrix.mul_apply, Matrix.one_apply] using h
  refine ⟨Q,ev,orth,?_,?_⟩
  · ext i j
    have h := congrFun (hM.mulVec_eigenvectorBasis (e i)) j
    have sym (a b : Slot k m) : M a b = M b a := by
      have hh := congrFun (congrFun hM.eq b) a
      simpa [Matrix.conjTranspose_apply] using hh
    rw [Matrix.diagonal_mul]
    simpa [Q,U,ev,Matrix.mul_apply,Matrix.mulVec, dotProduct,sym j, mul_comm] using h
  · intro i j
    apply hM.eigenvalues₀_antitone
    change ((Fintype.equivOfCardEq _).symm (e (.inl i))) ≤
      ((Fintype.equivOfCardEq _).symm (e (.inr j)))
    simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply]
    change i.val ≤ k + j.val
    omega

end SeparatedGMM.AffineFit
