import Conjectures.Erdos.P840.Recovery

/-
Erdős 840. Lower bound via the digit construction of Will Howe,
Grant Huffman, Jensen Kohlmeyer and Liam Kruer.
Source and original formalization assisted by OpenAI Codex
https://github.com/Ghuffy1/Erdos840/blob/8814a1ad1731b0eff3a4da746f4aab1c533fe97b/Erdos840.lean
Mathematical precedent by Cinna Davis
https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-819-quasi-sidon
This adaptation retains the lower bound argument, splits the development
into modules for version 4.36, and uses a one-point distribution.
The upper bound, extremum and numerical search are not needed.
Original authors retain their rights. The Apache license printed in
Intervals applies to the Formal Conjectures material as in the source.
-/
open scoped Pointwise
namespace Erdos840

/-- A single site already suffices for the strict improvement. -/
theorem singleton_limit : IsQuasiSidonConstant (Real.sqrt 2) := by
  let w : Profile 1 1 Unit :=
    { f := fun _ => 0
      small := fun _ => Nat.zero_lt_one
      μ := fun _ => 1
      nonneg := fun _ => zero_le_one
      total := by simp
      peak := by intro t; simp; split <;> norm_num }
  have hh := profile_progression 1 1 Unit (by decide) zero_lt_one w
  norm_num at hh
  exact attain (by norm_num) (progression_approx (by norm_num) hh)

theorem sumset_eq (S : Finset ℕ) :
    (letI := Classical.propDecidable; S.biUnion (fun a => S.image (fun b => a + b))) = S + S := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_add]

end Erdos840

theorem Conjectures.Erdos.P840 : ((
letI := Classical.propDecidable;
let IsQuasiSidonConstant (c : ℝ) : Prop :=
  ∃ A : ℕ → Finset ℕ, (∀ N, A N ⊆ Finset.Icc 1 N) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun N : ℕ => ((A N).card : ℝ))
      (fun N : ℕ => c * Real.sqrt (N : ℝ)) ∧
    Asymptotics.IsEquivalent Filter.atTop
      (fun N : ℕ => (((A N).biUnion (fun a => (A N).image (fun b => a + b))).card : ℝ))
      (fun N : ℕ => (((A N).card).choose 2 : ℝ));
∃ c : ℝ, 2 / Real.sqrt 3 < c ∧ IsQuasiSidonConstant c
)) := by
  refine ⟨Real.sqrt 2, ?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity), ← Real.sqrt_mul (by norm_num)]
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · obtain ⟨A, hA, hcard, hpairs⟩ := Erdos840.singleton_limit
    refine ⟨A, hA, hcard, ?_⟩
    refine Eq.mpr (congrArg (fun f : ℕ → ℝ => Asymptotics.IsEquivalent Filter.atTop f
      (fun n : ℕ => ((A n).card.choose 2 : ℝ))) ?_) hpairs
    funext n
    exact congrArg (fun S : Finset ℕ => (S.card : ℝ)) (Erdos840.sumset_eq (A n))
