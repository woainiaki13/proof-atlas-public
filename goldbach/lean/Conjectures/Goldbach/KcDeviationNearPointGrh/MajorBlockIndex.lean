import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace KcNearPointMajorBlockIndex

theorem division_length (A B q : ℕ) :
    B-A = q*((B-A)/q) + Nat.mod (B-A) q := by
  calc
    B-A = Nat.mod (B-A) q + q*((B-A)/q) := (Nat.mod_add_div (B-A) q).symm
    _ = _ := add_comm _ _

theorem tail_length_lt {A B q : ℕ} (hq : 0 < q) :
    Nat.mod (B-A) q < q := Nat.mod_lt _ hq

theorem full_index_mem {A B q j i : ℕ} (hj : j < (B-A)/q) (hi : i < q) :
    A+1+q*j+i ∈ Finset.Ioc A B := by
  have hlen := division_length A B q
  have hle := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hj)
  rw [Nat.mul_succ] at hle
  exact Finset.mem_Ioc.mpr (by omega)

theorem tail_index_mem {A B q i : ℕ} (hi : i < Nat.mod (B-A) q) :
    A+1+q*((B-A)/q)+i ∈ Finset.Ioc A B := by
  have hlen := division_length A B q
  exact Finset.mem_Ioc.mpr (by omega)

private theorem sum_Ioc_offsets {β : Type*} [AddCommMonoid β] (f : ℕ → β) (A B : ℕ) :
    (∑ n ∈ Finset.Ioc A B, f n) = ∑ i ∈ Finset.range (B-A), f (A+1+i) := by
  have hset : Finset.Ioc A B = (Finset.range (B-A)).image (fun i => A+1+i) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      exact ⟨n-(A+1), by omega, by omega⟩
    · rintro ⟨i,hi,rfl⟩
      omega
  rw [hset, Finset.sum_image]
  intro a ha b hb heq
  change A+1+a = A+1+b at heq
  omega

private theorem sum_range_mul_blocks {β : Type*} [AddCommMonoid β] (f : ℕ → β) (q m : ℕ) :
    (∑ i ∈ Finset.range (q*m), f i) =
      ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range q, f (q*j+i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, ih]

theorem sum_Ioc_blocks {β : Type*} [AddCommMonoid β] (f : ℕ → β) (A B q : ℕ) :
    (∑ n ∈ Finset.Ioc A B, f n) =
      (∑ j ∈ Finset.range ((B-A)/q), ∑ i ∈ Finset.range q, f (A+1+q*j+i)) +
      ∑ i ∈ Finset.range (Nat.mod (B-A) q), f (A+1+q*((B-A)/q)+i) := by
  let m := (B-A)/q
  let r := Nat.mod (B-A) q
  have hlen : B-A = q*m+r := division_length A B q
  calc
    _ = ∑ i ∈ Finset.range (B-A), f (A+1+i) := sum_Ioc_offsets f A B
    _ = ∑ i ∈ Finset.range (q*m+r), f (A+1+i) :=
      congrArg (fun k => ∑ i ∈ Finset.range k, f (A+1+i)) hlen
    _ = (∑ i ∈ Finset.range (q*m), f (A+1+i)) +
        ∑ i ∈ Finset.range r, f (A+1+(q*m+i)) :=
      Finset.sum_range_add (fun i => f (A+1+i)) _ _
    _ = _ := by
      rw [sum_range_mul_blocks]
      simp only [Nat.add_assoc, m, r]

theorem remainder_norm_le {A B q : ℕ} (hq : 0 < q)
    {C : ℝ} (hC : 0 ≤ C) (f : ℕ → ℂ)
    (hf : ∀ n ∈ Finset.Ioc A B, ‖f n‖ ≤ C) :
    ‖∑ i ∈ Finset.range (Nat.mod (B-A) q), f (A+1+q*((B-A)/q)+i)‖ ≤ (q : ℝ)*C := by
  calc
    _ ≤ ∑ i ∈ Finset.range (Nat.mod (B-A) q), ‖f (A+1+q*((B-A)/q)+i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (Nat.mod (B-A) q), C :=
      Finset.sum_le_sum (fun _ hi => hf _ (tail_index_mem (Finset.mem_range.mp hi)))
    _ = (Nat.mod (B-A) q : ℝ)*C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (tail_length_lt (A := A) (B := B) hq).le) hC

theorem shifted_residue_sum {β : Type*} [AddCommMonoid β] {q : ℕ} [NeZero q]
    (s : ℕ) (F : ZMod q → β) :
    (∑ i ∈ Finset.range q, F ((s+i : ℕ) : ZMod q)) = ∑ t : ZMod q, F t := by
  classical
  refine Finset.sum_bij (fun i _ => ((s+i : ℕ) : ZMod q))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj he
    rw [Nat.cast_add, Nat.cast_add] at he
    have he' : (i : ZMod q) = (j : ZMod q) := add_left_cancel he
    have h := congrArg ZMod.val he'
    simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)] using h
  · intro u _
    let v := u - (s : ZMod q)
    refine ⟨v.val,Finset.mem_range.mpr (ZMod.val_lt v),?_⟩
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    dsimp [v]
    rw [← add_sub_assoc]
    exact add_sub_cancel_left _ _

private noncomputable def rawPhase (a : ℤ) (q n : ℕ) : ℂ :=
  Complex.exp (((a : ℂ) * (n : ℂ) / (q : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I))

noncomputable def rationalPhase (a : ℤ) (q ℓ d n : ℕ) : ℂ :=
  rawPhase a q ((ℓ*n)^d)

noncomputable def completePhase (a : ℤ) {q : ℕ} (ℓ d : ℕ) (u : ZMod q) : ℂ :=
  rawPhase a q (((ℓ : ZMod q) * u)^d).val

private theorem rawPhase_mod (a : ℤ) {q : ℕ} (hq : 0 < q) (n : ℕ) :
    rawPhase a q n = rawPhase a q (Nat.mod n q) := by
  let t : ℤ := a * ((n/q : ℕ) : ℤ)
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hdiv : (n : ℂ) = (Nat.mod n q : ℂ) + (q : ℂ)*((n/q : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mod_add_div n q).symm
  have hexp : ((a : ℂ) * (n : ℂ) / (q : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) =
      ((a : ℂ) * (Nat.mod n q : ℂ) / (q : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) +
      (t : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hdiv]
    have ht : (t:ℂ) = (a:ℂ) * ((n/q:ℕ):ℂ) := by
      simp only [t, Int.cast_mul, Int.cast_natCast]
    rw [ht]
    field_simp [hqC] <;> ring
  unfold rawPhase
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem phase_eq_complete (a : ℤ) {q : ℕ} (hq : 0 < q) (ℓ d n : ℕ) :
    rationalPhase a q ℓ d n = completePhase a ℓ d (n : ZMod q) := by
  unfold rationalPhase completePhase
  have hcast : (((ℓ*n)^d : ℕ) : ZMod q) = ((ℓ:ZMod q)*(n:ZMod q))^d := by
    push_cast
    rfl
  rw [← hcast]
  have hm : ((((ℓ*n)^d : ℕ) : ZMod q)).val = Nat.mod ((ℓ*n)^d) q :=
    ZMod.val_natCast _ _
  rw [hm]
  exact rawPhase_mod a hq _

theorem phase_block_independent (a : ℤ) {q : ℕ} (hq : 0 < q) (ℓ d s j i : ℕ) :
    rationalPhase a q ℓ d (s+q*j+i) = rationalPhase a q ℓ d (s+i) := by
  simp only [phase_eq_complete a hq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

theorem complete_phase_sum (a : ℤ) {q : ℕ} [NeZero q] (ℓ d s : ℕ) :
    (∑ i ∈ Finset.range q, rationalPhase a q ℓ d (s+i)) =
      ∑ u : ZMod q, completePhase a ℓ d u := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  calc
    _ = ∑ i ∈ Finset.range q, completePhase a ℓ d ((s+i : ℕ) : ZMod q) :=
      Finset.sum_congr rfl (fun i _ => phase_eq_complete a hq ℓ d (s+i))
    _ = _ := shifted_residue_sum s (completePhase a ℓ d)

theorem rationalPhase_eq_real (a : ℤ) (q ℓ d n : ℕ) :
    rationalPhase a q ℓ d n =
      Complex.exp (((((a : ℝ) / (q : ℝ)) * (ℓ : ℝ)^d * (n : ℝ)^d * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
  unfold rationalPhase rawPhase
  push_cast
  rw [mul_pow]
  ring

theorem norm_rationalPhase (a : ℤ) (q ℓ d n : ℕ) :
    ‖rationalPhase a q ℓ d n‖ = 1 := by
  unfold rationalPhase rawPhase
  have h : ((a : ℂ) * (((ℓ*n)^d : ℕ) : ℂ) / (q : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) =
      ((((a : ℝ) * (((ℓ*n)^d : ℕ) : ℝ) / (q : ℝ)) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

end KcNearPointMajorBlockIndex