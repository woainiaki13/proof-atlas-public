import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
open Finset ArithmeticFunction
namespace Projection
lemma down (Y : ℕ) :
    let D := (Icc 1 Y).filter fun d => Odd d ∧ Squarefree d
    ∀ m n : ℕ, m ∣ n → n ∈ D → m ∈ D := by
  intro D m n h hn
  obtain ⟨h1,ho,hs⟩ := mem_filter.mp hn
  obtain ⟨hp,hy⟩ := mem_Icc.mp h1
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h hp, (Nat.le_of_dvd hp h).trans hy⟩,
    Odd.of_dvd_nat ho h, hs.squarefree_of_dvd h⟩

lemma point (i d : ℕ) (hi : 0 < i) (hd : 0 < d) (C : ℝ) (a V E R : ℂ)
    (ha : (↑(i*d : ℕ) : ℝ)*‖a‖ ≤ C)
    (hv : V = -(Nat.totient d : ℂ)*E + R) :
    ‖a * ((moebius i : ℂ) * V)‖ ≤ C * (i : ℝ)⁻¹ * (‖E‖ + ‖R‖ / d) := by
  have hm : ‖(moebius i : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (abs_moebius_le_one (n := i))
  have hb : ‖V‖ ≤ (d:ℝ) * ‖E‖ + ‖R‖ := by
    rw [hv]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_neg, Complex.norm_natCast]
    gcongr
    exact Nat.totient_le d
  rw [norm_mul, norm_mul]
  calc
    _ ≤ ‖a‖ * (1 * ((d:ℝ) * ‖E‖ + ‖R‖)) := by gcongr
    _ = ((↑(i*d : ℕ) : ℝ)*‖a‖) * (i : ℝ)⁻¹ * (‖E‖ + ‖R‖ / d) := by
      push_cast
      field_simp
    _ ≤ _ := by gcongr
end Projection
theorem Conjectures.TwinPrimes.ConductorLiftsMobiusProjection : (
by
  classical
  exact
    ∀ (Y : ℕ) (F : ℝ), 3 ≤ Y → 1 ≤ F → F ≤ Y →
    let D := (Finset.Icc 1 Y).filter fun d => Odd d ∧ Squarefree d
    let L := D.filter fun d : ℕ => (d : ℝ) ≤ F
    ∀ K : Finset ℕ, K ⊆ D → ∀ w U V E R : ℕ → ℂ,
    (∀ d ∈ D, V d = ∑ f ∈ d.divisors, U f) →
    (∀ d ∈ D, V d = -(Nat.totient d : ℂ)*E d + R d) →
    let A := fun f : ℕ => ∑ k ∈ K, if f ∣ k then w k else 0
    let C := sSup ((fun f : ℕ => (f:ℝ)*‖A f‖) '' (L : Set ℕ))
    (∑ k ∈ K, w k * V k) = (∑ f ∈ D, A f * U f) ∧
    (∑ f ∈ L, ‖A f * U f‖) ≤ C * (1 + Real.log F) * ∑ d ∈ L, (‖E d‖ + ‖R d‖/d)
) := by
  classical
  intro Y F hY hF hFY D L K hK w U V E R hV hR A C
  have hd : ∀ m n : ℕ, m ∣ n → n ∈ D → m ∈ D := Projection.down Y
  have hp (n : ℕ) (hn : n ∈ D) : 0 < n := (mem_Icc.mp (mem_filter.mp hn).1).1
  constructor
  · unfold A
    simp_rw [sum_mul]
    rw [sum_comm (s := D)]
    apply sum_congr rfl
    intro k hk
    have hk' := hK hk
    rw [hV k hk', mul_sum]
    simp_rw [ite_mul, zero_mul, ← sum_filter]
    have he : D.filter (fun f => f ∣ k) = k.divisors := by
      ext d
      rw [mem_filter, Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2, (hp k hk').ne'⟩, fun h => ⟨hd d k h.1 hk', h.1⟩⟩
    rw [he]
  have hinv := (sum_eq_iff_sum_mul_moebius_eq_on (f := U) (g := V) (D : Set ℕ) hd).mp
    (fun n _ hn => (hV n hn).symm)
  have hc (f : ℕ) (hf : f ∈ L) : (f:ℝ) * ‖A f‖ ≤ C :=
    le_csSup ((L.finite_toSet.image (fun f : ℕ => (f:ℝ) * ‖A f‖)).bddAbove)
      ⟨f,hf,rfl⟩
  have h1 : 1 ∈ L := by
    simp [L, D, hF, show 1 ≤ Y by omega]
  have hc0 : 0 ≤ C := le_trans (by positivity) (hc 1 h1)
  let I := Icc 1 ⌊F⌋₊
  let b := fun p : ℕ × ℕ => C * (p.1:ℝ)⁻¹ * (‖E p.2‖ + ‖R p.2‖ / p.2)
  have sub (f : ℕ) (hf : f ∈ L) (p : ℕ × ℕ) (h : p ∈ f.divisorsAntidiagonal) :
      p ∈ I ×ˢ L := by
    obtain ⟨hD,hF'⟩ := mem_filter.mp hf
    obtain ⟨he,_⟩ := Nat.mem_divisorsAntidiagonal.mp h
    have hi : p.1 ∣ f := ⟨_, he.symm⟩
    have hj : p.2 ∣ f := ⟨p.1, by rw [mul_comm, he]⟩
    have le (m : ℕ) (hm : m ∣ f) : (m:ℝ) ≤ F :=
      le_trans (Nat.cast_le.mpr (Nat.le_of_dvd (hp _ hD) hm)) hF'
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hp _ (hd _ _ hi hD), Nat.le_floor (le _ hi)⟩,
      mem_filter.mpr ⟨hd _ _ hj hD, le _ hj⟩⟩
  have hdis : Set.PairwiseDisjoint (L : Set ℕ) Nat.divisorsAntidiagonal := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro p hi hj
    exact hij ((Nat.mem_divisorsAntidiagonal.mp hi).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hj).1)
  calc
    _ ≤ ∑ p ∈ L.biUnion Nat.divisorsAntidiagonal, b p := by
      rw [sum_biUnion hdis]
      apply sum_le_sum
      intro f hf
      have hD := (mem_filter.mp hf).1
      rw [← hinv f (hp f hD) hD, mul_sum]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro p h
      obtain ⟨hi,hj⟩ := mem_product.mp (sub f hf p h)
      have hj' := (mem_filter.mp hj).1
      apply Projection.point p.1 p.2 (mem_Icc.mp hi).1 (hp _ hj') C _ _ _ _ _ (hR _ hj')
      rw [(Nat.mem_divisorsAntidiagonal.mp h).1]
      exact hc _ hf
    _ ≤ ∑ p ∈ I ×ˢ L, b p := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p h
        obtain ⟨f,hf,hh⟩ := mem_biUnion.mp h
        exact sub f hf p hh
      intro p _ _
      unfold b
      positivity
    _ = C * (∑ i ∈ I, (i:ℝ)⁻¹) * ∑ d ∈ L, (‖E d‖ + ‖R d‖/d) := by
      rw [sum_product, mul_sum I, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      <;> rfl
    _ ≤ _ := by
      have hh := harmonic_le_one_add_log ⌊F⌋₊
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
      have hpos : 0 < ⌊F⌋₊ := Nat.floor_pos.mpr hF
      have hl := Real.log_le_log (by positivity : (0:ℝ) < ⌊F⌋₊) (Nat.floor_le (by linarith : 0 ≤ F))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hh.trans (add_le_add_right hl _)) hc0) (sum_nonneg fun _ _ => by positivity)

