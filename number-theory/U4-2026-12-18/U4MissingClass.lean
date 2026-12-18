import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Finset
namespace U4MissingClass
variable {q : ℕ} [NeZero q]

noncomputable def test (R : ZMod q → ℂ) (χ : DirichletCharacter ℂ q) :=
  ∑ n : ZMod q, R n * χ n

/-- Arbitrary complex residue masses, evaluated with the original zero extension. -/
theorem orth (R : ZMod q → ℂ) {a : ZMod q} (ha : IsUnit a) :
    ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * test R χ = R a * (q.totient : ℂ) := by
  simp only [test, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ n : ZMod q, R n * (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ n) := by
      refine sum_congr rfl fun n _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun χ _ => mul_left_comm _ _ _
    _ = _ := by simp [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]

theorem missing (R : ZMod q → ℂ) {a : ZMod q} (ha : IsUnit a) (B : ℝ)
    (bound : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖test R χ‖ ≤ B) :
    ‖test R 1‖ ≤ ‖R a‖ * (q.totient : ℝ) + ((q.totient-1 : ℕ) : ℝ) * B := by
  classical
  let S := (univ : Finset (DirichletCharacter ℂ q)).erase 1
  let F := fun χ : DirichletCharacter ℂ q => χ a⁻¹ * test R χ
  have ho : (∑ χ ∈ S, F χ) + F 1 = R a * (q.totient : ℂ) :=
    (sum_erase_add univ F (mem_univ 1)).trans (orth R ha)
  have hone : (1 : DirichletCharacter ℂ q) a⁻¹ = 1 := by
    have h := congrArg (⇑(1 : DirichletCharacter ℂ q)) (ZMod.mul_inv_of_unit a ha)
    rw [map_mul, map_one, MulChar.one_apply ha, one_mul] at h
    exact h
  have he : F 1 = test R 1 := by simp only [F,hone,one_mul]
  rw [he] at ho
  have hb : ‖∑ χ ∈ S, F χ‖ ≤ ∑ _χ ∈ S, B := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun χ hχ => ?_)
    have hne : χ ≠ 1 := (mem_erase.mp hχ).1
    dsimp only [F]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (bound χ hne)
  have hc : S.card = q.totient - 1 := by
    rw [show S = univ.erase 1 from rfl, card_erase_of_mem (mem_univ _),
      card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  rw [sum_const, nsmul_eq_mul, hc] at hb
  have hl := norm_sub_le (R a * (q.totient : ℂ)) (∑ χ ∈ S, F χ)
  rw [← ho, add_sub_cancel_left, ho, norm_mul, Complex.norm_natCast] at hl
  exact hl.trans (add_le_add le_rfl hb)

#print axioms orth
#print axioms missing
end U4MissingClass
