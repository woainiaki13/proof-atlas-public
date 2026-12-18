import Conjectures.Goldbach.KcDeviationNearPointGrh.SelbergWeightedMajorant
import Conjectures.Goldbach.KcDeviationNearPointGrh.MajorBlockIndex
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

open scoped BigOperators

namespace KcNearPointMajorRowReindex

theorem row_index_mem_iff {Y : ℝ} (hY : 0 ≤ Y) {l : ℕ} (hl : 0 < l) (m : ℕ) :
    l*m ∈ (KcNearConcreteSelberg.shell Y).filter (fun n => l ∣ n) ↔
      m ∈ Finset.Ioc ⌊Y/(l:ℝ)⌋₊ ⌊2*Y/(l:ℝ)⌋₊ := by
  have hlR : (0:ℝ) < l := by exact_mod_cast hl
  have hlower : 0 ≤ Y / (l:ℝ) := div_nonneg hY hlR.le
  have hupper : 0 ≤ (2*Y) / (l:ℝ) := div_nonneg (mul_nonneg (by norm_num) hY) hlR.le
  unfold KcNearConcreteSelberg.shell
  constructor
  · intro h
    obtain ⟨hlo,hhi⟩ :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
    have hlo' : Y < (m:ℝ)*(l:ℝ) := by
      simpa only [Nat.cast_mul, mul_comm (l:ℝ) (m:ℝ)] using hlo
    have hhi' : (m:ℝ)*(l:ℝ) ≤ 2*Y := by
      simpa only [Nat.cast_mul, mul_comm (l:ℝ) (m:ℝ)] using hhi
    exact Finset.mem_Ioc.mpr
      ⟨(Nat.floor_lt hlower).mpr ((div_lt_iff₀ hlR).mpr hlo'),
        (Nat.le_floor_iff hupper).mpr ((le_div_iff₀ hlR).mpr hhi')⟩
  · intro h
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp h
    have hlo' := (div_lt_iff₀ hlR).mp ((Nat.floor_lt hlower).mp hlo)
    have hhi' := (le_div_iff₀ hlR).mp ((Nat.le_floor_iff hupper).mp hhi)
    have hnlo : Y < ((l*m:ℕ):ℝ) := by
      simpa only [Nat.cast_mul, mul_comm (l:ℝ) (m:ℝ)] using hlo'
    have hnhi : ((l*m:ℕ):ℝ) ≤ 2*Y := by
      simpa only [Nat.cast_mul, mul_comm (l:ℝ) (m:ℝ)] using hhi'
    refine Finset.mem_filter.mpr ⟨?_, ⟨m,rfl⟩⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor hnhi⟩, hnlo, hnhi⟩

theorem sum_shell_dvd {β : Type*} [AddCommMonoid β] (Y : ℝ)
    {l : ℕ} (hl : 0 < l) (f : ℕ → β) :
    (∑ n ∈ (KcNearConcreteSelberg.shell Y).filter (fun n => l ∣ n), f n) =
      ∑ m ∈ Finset.Ioc ⌊Y/(l:ℝ)⌋₊ ⌊2*Y/(l:ℝ)⌋₊, f (l*m) := by
  classical
  by_cases hY : 0 ≤ Y
  · symm
    refine Finset.sum_bij (fun m _ => l*m) (fun m hm => (row_index_mem_iff hY hl m).mpr hm)
      (fun _ _ _ _ h => Nat.mul_left_cancel hl h) ?_ (fun _ _ => rfl)
    intro n hn
    obtain ⟨m,hm⟩ := (Finset.mem_filter.mp hn).2
    subst n
    exact ⟨m, (row_index_mem_iff hY hl m).mp hn, rfl⟩
  · have hneg : 2*Y < 0 := by linarith
    have hleft : (KcNearConcreteSelberg.shell Y).filter (fun n => l ∣ n) = ∅ := by
      unfold KcNearConcreteSelberg.shell
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2.2
      exact (not_lt_of_ge (Nat.cast_nonneg n)) (lt_of_le_of_lt h2 hneg)
    have hzero : ⌊2*Y/(l:ℝ)⌋₊ = 0 := by
      apply Nat.floor_of_nonpos
      exact div_nonpos_of_nonpos_of_nonneg hneg.le (Nat.cast_nonneg l)
    have hright : Finset.Ioc ⌊Y/(l:ℝ)⌋₊ ⌊2*Y/(l:ℝ)⌋₊ = ∅ := by
      rw [hzero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      have hh := Finset.mem_Ioc.mp hm
      omega
    simp only [hleft, hright, Finset.sum_empty]

theorem completePhase_doubled_eq_stdAddChar {q : ℕ} [NeZero q] (a : ℤ) (l d : ℕ)
    (u : ZMod q) :
    KcNearPointMajorBlockIndex.completePhase (2*a) l d u =
      ZMod.stdAddChar (((2*a:ℤ):ZMod q) * (((l:ZMod q)*u)^d)) := by
  let v : ZMod q := ((l : ZMod q)*u)^d
  change Complex.exp (((((2*a:ℤ):ℂ) * (v.val:ℂ)) / (q:ℂ)) * (2*(Real.pi:ℂ)*Complex.I)) =
    ZMod.stdAddChar (((2*a:ℤ):ZMod q) * v)
  have hv : (((v.val:ℕ):ℤ):ZMod q) = v := by
    simpa only [Int.cast_natCast] using ZMod.natCast_zmod_val v
  have h := ZMod.stdAddChar_coe (N := q) ((2*a) * (v.val:ℤ))
  rw [Int.cast_mul, hv] at h
  rw [h]
  congr 1
  simp only [Int.cast_mul, Int.cast_natCast]
  ring

theorem doubled_complete_sum_eq {q : ℕ} [NeZero q] (a : ℤ) (l d : ℕ) :
    (∑ u : ZMod q, KcNearPointMajorBlockIndex.completePhase (2*a) l d u) =
      ∑ u : ZMod q, ZMod.stdAddChar (((2*a:ℤ):ZMod q) * (((l:ZMod q)*u)^d)) :=
  Finset.sum_congr rfl (fun u _ => completePhase_doubled_eq_stdAddChar a l d u)

theorem doubled_normalized_complete_eq {q : ℕ} [NeZero q] (a : ℤ) (l d : ℕ) (J : ℂ) :
    (((∑ u : ZMod q, KcNearPointMajorBlockIndex.completePhase (2*a) l d u) / (q:ℂ)) / (l:ℂ)) * J =
      (((∑ u : ZMod q, ZMod.stdAddChar (((2*a:ℤ):ZMod q) * (((l:ZMod q)*u)^d))) / (q:ℂ)) / (l:ℂ)) * J := by
  rw [doubled_complete_sum_eq]

end KcNearPointMajorRowReindex