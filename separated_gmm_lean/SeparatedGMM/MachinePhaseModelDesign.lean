import SeparatedGMM.MachinePhaseModel
import SeparatedGMM.ProjectedCoarse

/-! On every high-branch input the public design satisfies the arithmetic
conditions of the typed panel substitution, even when its pilot is zero. -/
noncomputable section
namespace SeparatedGMM.MachinePhaseModel
open PhaseRecovery PhysicalSplit MachinePhysicalOffsets
variable {k p s R : ℕ}

theorem firstNonneg (k d R : ℕ) (hk : 0 < k) (raw : GlobalBands.Raw k d) : 0 ≤ GlobalBands.first k d R hk raw := by
  unfold GlobalBands.first GlobalBands.start
  apply div_nonneg _ (by positivity)
  apply Finset.le_inf'
  intro i _
  exact Real.sqrt_nonneg _

theorem designValid (hk : 3 ≤ k) (ks : k ≤ s) (hr : 1 ≤ R) (high : ProjectedCoarse.high p s R) :
    Valid (ProjectedCoarse.design hk ks hr high) := by
  let z := ProjectedCoarse.z s R
  let n := PhaseBudget.depth z
  have hprod : 2 ≤ s*R := (show 2 ≤ s by omega).trans (Nat.le_mul_of_pos_right s hr)
  have hz : 0 < z := Nat.clog_pos (by decide) (by omega)
  have hn : 0 < n := Nat.mul_pos (by decide) hz
  have pp : 0 < p := (Nat.mul_pos (by decide : 0 < PhaseBudget.cutoff)
    (Nat.mul_pos (by decide : 0 < PhaseBudget.aspect) hn)).trans_le high
  have hde : (PhaseBudget.cutoff:ℝ)*(PhaseBudget.aspect*n) ≤ p := by
    have h : PhaseBudget.cutoff*(PhaseBudget.aspect*n) ≤ p := high
    exact_mod_cast h
  have slim : PhaseBudget.relative p z ≤ 1/65536 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    change (Real.sqrt ((PhaseBudget.aspect:ℝ)*n/p))^2 ≤ _
    rw [Real.sq_sqrt (by positivity),div_le_iff₀ (by exact_mod_cast pp)]
    norm_num [PhaseBudget.cutoff] at hde ⊢
    linarith only [hde]
  refine ⟨?_,hn,rfl,Real.sqrt_nonneg _,?_,fun x=>firstNonneg k p R (by omega) x.1,?_,rfl⟩
  · change 0 < p-(p/4+p/4);omega
  · change Screen.lowerSlack 16*PhaseBudget.relative p z ≤ 1/2
    norm_num [Screen.lowerSlack,Screen.activeSlack,Screen.radiusSlack];linarith
  · change 0 < (ScheduledBands.multiplier:ℝ)*Real.sqrt n
    exact mul_pos (by exact_mod_cast ScheduledBands.multiplierSpec.1) (Real.sqrt_pos.2 (by exact_mod_cast hn))

theorem reader (hk : 3 ≤ k) (ks : k ≤ s) (hr : 1 ≤ R) (high : ProjectedCoarse.high p s R)
    (raw : ℕ → Point p) (g : ℕ → ℝ) (j : Fin (ProjectedCoarse.design hk ks hr high).L)
    (F : List (Estimate (Vec p))) :
    let A := ProjectedCoarse.design hk ks hr high
    let t := tape A raw g
    EdgePanel.panel (model A (by omega) raw g j F).test
      (fun i : Fin A.T => WithLp.toLp 2 (raw (testPoint k A.n A.N A.T j i))) =
      SeededBands.reader (J:=A.J) A.C t.1 (fun l=>HighPhysical.inject (k:=k) (by omega) (t.2 l)) (A.first t.1) j F :=
  readerOfValid _ (designValid hk ks hr high) (by omega) raw g j F

end SeparatedGMM.MachinePhaseModel
