import Conjectures.Goldbach.KcDeviationNearPointGrh.DyadicRow
import Conjectures.Goldbach.KcDeviationNearPointGrh.Oscillatory
import Conjectures.Goldbach.KcDeviationNearPointGrh.MajorRowReindex
import Conjectures.Goldbach.KcDeviationNearPointGrh.MajorFromRows
import Conjectures.Goldbach.KcDeviationNearPointGrh.PrimeMomentClosure
import Mathlib.Analysis.Real.Pi.Bounds

namespace KcNearPointR75

open Finset
open KcNearPointDyadicRow KcNearPointMajorRowReindex
open KcNearMinor KcNearPrimeMoment KcNearConcreteSelberg

private theorem row_decay {d : ℕ} (hd : 2 ≤ d) {Y beta : ℝ} (hY : 0 < Y) :
    ‖J Y beta d‖ ≤ 3*Y/(1+Y^d*|beta|) := by
  exact weaken_fourpi hY.le (KcNearPointOscillatory.dyadic_power_integral hY (4*Real.pi*beta) d hd)

private theorem actual_rows (Y beta : ℝ) (B d q : ℕ) [NeZero q] (a : ℤ)
    (hBY : (B : ℝ)^2 ≤ Y) :
    RowsApprox Y B d q a
      (((a:ℝ)/(q:ℝ)+beta:ℝ) : AddCircle (1:ℝ))
      (J Y beta d) ((5+8*Real.pi*(d:ℝ)*3^(d-1))*(q:ℝ)*(1+|beta| * Y^d)) := by
  intro i hi
  have hi' : i.1 ∈ D B ∧ i.2 ∈ D B := Finset.mem_product.mp hi
  have hi₁ := Finset.mem_Icc.mp (Finset.mem_filter.mp hi'.1).1
  have hi₂ := Finset.mem_Icc.mp (Finset.mem_filter.mp hi'.2).1
  let l := lcmPair i
  have hl : 0 < l := Nat.lcm_pos hi₁.1 hi₂.1
  have hlB : l ≤ B*B := by
    change Nat.lcm i.1 i.2 ≤ B*B
    exact (Nat.lcm_le_mul hi₁.1 hi₂.1).trans (Nat.mul_le_mul hi₁.2 hi₂.2)
  have hlY : (l:ℝ) ≤ Y := by
    have h : (l:ℝ) ≤ (B:ℝ)*(B:ℝ) := by exact_mod_cast hlB
    simpa only [pow_two] using h.trans (by simpa only [pow_two] using hBY)
  rw [sum_shell_dvd Y hl, ← doubled_normalized_complete_eq (q := q) a l d (J Y beta d)]
  exact approx a q l d Y beta hl hlY

theorem rationalMajor (d : ℕ) (hd : 2 ≤ d) :
    ∃ (Ystart A E δ : ℝ), 0 ≤ A ∧ 0 ≤ E ∧ 0 < δ ∧
      RationalMajorBound d Ystart A E δ := by
  let Cmesh : ℝ := 5+8*Real.pi*(d:ℝ)*3^(d-1)
  have hCmesh : 0 ≤ Cmesh := by dsimp [Cmesh]; positivity
  let delta : ℝ := (3/4 : ℝ) / ((2^(d-1) : ℕ) : ℝ) / 2
  have hδ : 0 < delta := by dsimp [delta]; positivity
  obtain ⟨Ystart,hYstart,hcut⟩ := cutoff_growth d hd
  obtain ⟨A,hA,hmajor⟩ := normalized_box_from_rows d hd Cmesh hCmesh
  refine ⟨Ystart,A,24*Cmesh,delta,hA.le,by positivity,hδ,?_⟩
  intro Y α t hY _hα _ha _haq hden hbox
  let q := t.den
  letI : NeZero q := ⟨t.den_nz⟩
  let a := t.num
  let beta : ℝ := α - (t:ℝ)
  have hY2 : 2 ≤ Y := by linarith [hYstart.trans hY]
  have hY1 : 1 ≤ Y := by linarith
  have hgcd : Int.gcd a q = 1 := by simpa [a,q,Int.gcd,Nat.Coprime] using t.reduced
  have hc : (t:ℝ) = (a:ℝ)/(q:ℝ) := by rw [Rat.cast_def]
  have hqR : (q:ℝ) ≠ 0 := by exact_mod_cast t.den_nz
  have hα' : (a:ℝ)/(q:ℝ)+beta=α := by dsimp [beta]; rw [hc]; ring
  have hb : |(q:ℝ)*beta| ≤ 2*Y^(kappa d/2-d) := by
    have hb' : (q:ℝ)*beta=(q:ℝ)*α-a := by dsimp only [beta]; rw [hc]; field_simp [hqR] <;> ring
    rw [hb']
    exact hbox
  let B := ⌊Y^(rho d)⌋₊
  have hB : (B:ℝ) ≤ Y^(rho d) := Nat.floor_le (Real.rpow_nonneg (by linarith) _)
  have hrho : 2*rho d ≤ 1 :=
    (KcNearMajorBudget.rho_bound hd).trans ((KcNearMajorBudget.kappa_bounds hd).2.trans (by norm_num))
  have hBY : (B:ℝ)^2 ≤ Y := by
    calc
      _ ≤ (Y^(rho d))^2 := pow_le_pow_left₀ (by positivity) hB _
      _ = Y^((rho d)*(2:ℝ)) := by rw [Real.rpow_mul (by linarith : 0 ≤ Y)]; norm_num
      _ ≤ Y^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
      _ = Y := Real.rpow_one _
  have hrow := actual_rows Y beta B d q a hBY
  rw [hα'] at hrow
  have hbound := hmajor Y beta q a (α : AddCircle (1:ℝ)) (J Y beta d)
    hY2 (hcut Y hY) hgcd hden hb (row_decay hd (by linarith : 0 < Y)) hrow
  simpa only [delta, neg_div] using hbound

open MeasureTheory

theorem r75 (d : ℕ) (hd : 2 ≤ d) :
    ∃ (s : ℕ) (Y₀ C : ℝ), 2 ≤ s ∧ d ≤ s ∧ 4 ≤ Y₀ ∧ 0 < C ∧
      ∀ (Y : ℝ), Y₀ ≤ Y → ∀ ph : ℕ → ℂ,
        (∀ r ∈ (shell Y).filter Nat.Prime, ‖ph r‖ ≤ 1) →
        (∫ x : AddCircle (1:ℝ), ‖∑ r ∈ (shell Y).filter Nat.Prime,
          (ph r*(Real.log r:ℝ))*fourier (2*(r:ℤ)^d) x‖^(2*s)
          ∂AddCircle.haarAddCircle) ≤ C*Y^((2*s:ℕ)-d) := by
  obtain ⟨_,_,_,_,hA,hE,hδ,H⟩ := rationalMajor d hd
  exact r75_of_rational_major d hd hA hE hδ H

end KcNearPointR75
