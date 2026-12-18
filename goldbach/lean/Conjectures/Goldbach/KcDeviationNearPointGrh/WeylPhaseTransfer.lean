import Conjectures.Goldbach.KcDeviationNearPointGrh.GeneralWeyl
import Conjectures.Goldbach.KcDeviationNearPointGrh.DenominatorTransfer
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Tauto

namespace KcNearPhaseTransfer

open KcNearWeylReplay KcNearSpacingReplay KcNearPointWeyl Finset
open scoped BigOperators

theorem multiples_ioc (l a b : ℕ) (hl : 0 < l) :
    (Ioc a b).filter (fun n => l ∣ n) =
      (Ioc (a/l) (b/l)).image (fun k => l*k) := by
  ext n
  constructor
  · intro hn
    obtain ⟨hbound,k,rfl⟩ := mem_filter.mp hn
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hbound
    apply mem_image.mpr
    refine ⟨k, mem_Ioc.mpr ⟨?_, ?_⟩, rfl⟩
    · exact (Nat.div_lt_iff_lt_mul hl).mpr (by simpa [Nat.mul_comm] using ha)
    · exact (Nat.le_div_iff_mul_le hl).mpr (by simpa [Nat.mul_comm] using hb)
  · intro hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hk
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨?_,?_⟩, dvd_mul_right _ _⟩
    · simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hl).mp ha
    · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hl).mp hb

theorem prefix_sub {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℂ) :
    (∑ i ∈ Ioc a b, f i) =
      (∑ i ∈ Icc 1 b, f i) - ∑ i ∈ Icc 1 a, f i := by
  have hu : Icc 1 b = Icc 1 a ∪ Ioc a b := by
    ext k
    simp only [mem_Icc,mem_union,mem_Ioc]
    omega
  have hD : Disjoint (Icc 1 a) (Ioc a b) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi h
    exact (not_lt_of_ge (mem_Icc.mp hi).2) (mem_Ioc.mp h).1
  rw [hu,sum_union hD]
  ring

theorem phase_mult_prefix {a b l d : ℕ} (hl : 0 < l) (hab : a ≤ b) (α : ℝ) :
    (∑ n ∈ (Ioc a b).filter (fun n => l ∣ n),
      e (2*(n:ℝ)^d*α)) =
      hua_S d (b/l) [] (2*(l:ℝ)^d*α) -
      hua_S d (a/l) [] (2*(l:ℝ)^d*α) := by
  classical
  rw [multiples_ioc _ _ _ hl, Finset.sum_image]
  · rw [power_sum_eq, power_sum_eq, ← prefix_sub (Nat.div_le_div_right hab)]
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    rw [Nat.cast_mul, mul_pow]
    ring
  · intro k hk j hj h
    exact Nat.eq_of_mul_eq_mul_left hl h

theorem fourier_as_phase (k : ℤ) (α : ℝ) :
    fourier k (α : AddCircle (1:ℝ)) = e ((k:ℝ)*α) := by
  rw [fourier_coe_apply, e]
  congr 1
  push_cast
  ring

theorem fourier_mult_prefix {a b l d : ℕ} (hl : 0 < l) (hab : a ≤ b) (α : ℝ) :
    (∑ n ∈ (Ioc a b).filter (fun n => l ∣ n),
      fourier (2*(n:ℤ)^d) (α : AddCircle (1:ℝ))) =
      hua_S d (b/l) [] (2*(l:ℝ)^d*α) -
      hua_S d (a/l) [] (2*(l:ℝ)^d*α) := by
  rw [← phase_mult_prefix hl hab α]
  apply Finset.sum_congr rfl
  intro n hn
  rw [fourier_as_phase]
  push_cast <;> rfl

theorem scaled_prefix_weyl (d N l : ℕ) (hd : 2 ≤ d) (hN : 1 ≤ N)
    (α D : ℝ) (hD0 : 0 ≤ D) (t : ℚ)
    (ht : |((2 * d.factorial * l^d : ℕ) : ℝ)*α - t| ≤ 1/(t.den : ℝ)^2)
    (hD : ∀ m ∈ Finset.Icc 1 (N^(d-1)),
      (((2*m.divisors.card)^(d-1) : ℕ) : ℝ) ≤ D) :
    let T := ((hua_H N).card : ℝ)
    let B := (N^(d-1) : ℕ)
    ‖hua_S d N [] (2*(l:ℝ)^d*α)‖ ^ (2^(d-1)) ≤
      T^(2^(d-1)-d) * (((d-1:ℕ):ℝ)*T^(d-2)*N +
        D * ((B:ℝ)/t.den+1) *
          (6*N+(t.den:ℝ)*(Real.log (t.den:ℝ)+2))) := by
  obtain ⟨hcop,happ⟩ := KcNearDenominator.weyl_inputs ht
  exact general_weyl_rational_spacing d N t.den t.den hd hN t.pos (le_refl _) t.num
    hcop _ D hD0 happ hD

theorem prefix_length_at_floor (Y : ℝ) (l : ℕ) (hl : 0 < l)
    (hbig : 2*(l:ℝ) ≤ Y) :
    Y/(2*(l:ℝ)) ≤ ((⌊Y⌋₊/l : ℕ):ℝ) := by
  have hlr : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hx : 2 ≤ Y/(l:ℝ) := (le_div_iff₀ hlr).mpr hbig
  rw [← Nat.floor_div_natCast]
  have hfloor := Nat.lt_floor_add_one (Y/(l:ℝ))
  have heq : Y/(2*(l:ℝ)) = (Y/(l:ℝ))/2 := by ring
  linarith

theorem exact_dyadic_indices (Y : ℝ) (l : ℕ) (hY : 0 ≤ Y) :
    (Finset.Icc 0 ⌊2*Y⌋₊).filter (fun n : ℕ => Y < (n:ℝ) ∧ (n:ℝ) ≤ 2*Y ∧ l∣n) =
      (Finset.Ioc ⌊Y⌋₊ ⌊2*Y⌋₊).filter (fun n => l∣n) := by
  ext n
  have h2 : 0 ≤ 2*Y := by positivity
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.zero_le, true_and,
    Nat.le_floor_iff h2,Nat.floor_lt hY]
  tauto

theorem exact_dyadic_prefix (Y α : ℝ) (l d : ℕ) (hY : 0 ≤ Y) (hl : 0 < l) :
    (∑ n ∈ (Finset.Icc 0 ⌊2*Y⌋₊).filter (fun n : ℕ => Y < (n:ℝ) ∧ (n:ℝ) ≤ 2*Y ∧ l∣n),
      fourier (2*(n:ℤ)^d) (α : AddCircle (1:ℝ))) =
      hua_S d (⌊2*Y⌋₊/l) [] (2*(l:ℝ)^d*α) -
      hua_S d (⌊Y⌋₊/l) [] (2*(l:ℝ)^d*α) := by
  rw [exact_dyadic_indices Y l hY]
  exact fourier_mult_prefix hl (Nat.floor_mono (by linarith)) α

end KcNearPhaseTransfer
