import SeparatedGMM.Screen
import SeparatedGMM.FreshBatches

/-! Probability of losing a prescribed mean difference in the signal coordinates.
This isolates the normalized-Gaussian directional law needed of the reference rotation. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SeparatedGMM.RotationTail

abbrev signalDim (d : ℕ) := 2*(d/4)

def part {d : ℕ} (x : Fin d → ℝ) : Fin (signalDim d) → ℝ :=
  FreshBatches.pastTape (by unfold signalDim; omega) x

def energy {d : ℕ} (x : Fin d → ℝ) := Screen.sqDistance 0 x

def weak (d : ℕ) := {x : Fin d → ℝ | Real.sqrt (energy (part x)) < Real.sqrt (energy x)/3}

theorem weak_measurable (d : ℕ) : MeasurableSet (weak d) := by
  unfold weak energy part FreshBatches.pastTape Screen.sqDistance
  apply measurableSet_lt <;> fun_prop

theorem gaussianTail (d : ℕ) (hd : 8 ≤ d) :
    (Screen.gaussianPanel d).real (weak d) ≤ 2*Real.exp (-(d:ℝ)/432) := by
  let m := signalDim d
  have hdim : d ≤ 3*m := by dsimp [m,signalDim]; omega
  have dm : (d:ℝ) ≤ 3*m := by exact_mod_cast hdim
  have map : MeasurePreserving (part (d:=d)) (Screen.gaussianPanel d) (Screen.gaussianPanel m) :=
    FreshBatches.prefixLaw _ _
  let lo := {x : Fin m → ℝ | energy x ≤ (m:ℝ)*(1-1/3)}
  let hi := {x : Fin d → ℝ | (d:ℝ)*(1+1) ≤ energy x}
  have two : weak d ⊆ part ⁻¹' lo ∪ hi := by
    intro x hx
    by_contra nx
    have l : (m:ℝ)*(1-1/3) < energy (part x) := lt_of_not_ge (fun h => nx (Or.inl h))
    have r : energy x < (d:ℝ)*(1+1) := lt_of_not_ge (fun h => nx (Or.inr h))
    have e₁ := Real.sq_sqrt (Screen.sqDistance_nonneg 0 (part x))
    have e₂ := Real.sq_sqrt (Screen.sqDistance_nonneg 0 x)
    change Real.sqrt (energy (part x)) < Real.sqrt (energy x)/3 at hx
    change Real.sqrt (energy (part x))^2 = energy (part x) at e₁
    change Real.sqrt (energy x)^2 = energy x at e₂
    nlinarith only [l,r,dm,e₁,e₂,
      sq_lt_sq' (by linarith [Real.sqrt_nonneg (energy (part x)),Real.sqrt_nonneg (energy x)] :
        -(Real.sqrt (energy x)) < 3*Real.sqrt (energy (part x))) (by linarith only [hx] :
        3*Real.sqrt (energy (part x)) < Real.sqrt (energy x))]
  have l := Screen.shiftedLowerTail (m:=m) (0 : Fin m → ℝ) (ε:=1/3) (by norm_num)
  have r := Screen.centralUpperTail d (ε:=1) (by norm_num) le_rfl
  have ml : MeasurableSet lo := measurableSet_le (by unfold energy Screen.sqDistance; fun_prop) measurable_const
  have eq := congrArg ENNReal.toReal (map.measure_preimage ml.nullMeasurableSet)
  have l' : (Screen.gaussianPanel d).real (part ⁻¹' lo) ≤ Real.exp (-(d:ℝ)/432) :=
    eq.trans_le (l.trans (Real.exp_le_exp.mpr (by linarith)))
  have r' : (Screen.gaussianPanel d).real hi ≤ Real.exp (-(d:ℝ)/432) :=
    r.trans (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) d]))
  exact ((measureReal_mono two).trans ((measureReal_union_le _ _).trans (add_le_add l' r'))).trans_eq (by ring)

def normalize {d : ℕ} (x : Fin d → ℝ) (i : Fin d) := x i / Real.sqrt (energy x)

private theorem scaleEnergy {d : ℕ} (x : Fin d → ℝ) (t : ℝ) :
    energy (fun i => x i/t) = energy x / t^2 := by
  simp [energy,Screen.sqDistance,div_pow,Finset.sum_div]

theorem angularTail (d : ℕ) (hd : 8 ≤ d) :
    ((Screen.gaussianPanel d).map normalize).real (weak d) ≤ 2*Real.exp (-(d:ℝ)/432) := by
  have m : Measurable (normalize (d:=d)) := by unfold normalize energy Screen.sqDistance; fun_prop
  rw [map_measureReal_apply m (weak_measurable d)]
  refine (measureReal_mono ?_).trans (gaussianTail d hd)
  intro x hx
  change Real.sqrt (energy (part (normalize x))) < Real.sqrt (energy (normalize x))/3 at hx
  have scaled : part (normalize x) = fun i => (part x) i /Real.sqrt (energy x) := rfl
  rw [scaled,scaleEnergy,show energy (normalize x)=energy x/(Real.sqrt (energy x))^2 from scaleEnergy _ _] at hx
  rw [Real.sqrt_div (show 0 ≤ energy (part x) from Screen.sqDistance_nonneg 0 _),
    Real.sqrt_div (show 0 ≤ energy x from Screen.sqDistance_nonneg 0 _)] at hx
  change Real.sqrt (energy (part x)) < Real.sqrt (energy x)/3
  by_contra! notWeak
  apply (not_le_of_gt hx)
  calc
    _ = (Real.sqrt (energy x)/3)/Real.sqrt ((Real.sqrt (energy x))^2) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right notWeak (Real.sqrt_nonneg _)

/-- The same random rotation may be used for every pair. Only the individual
directional pushforward law is assumed; no independence over pairs is needed. -/
theorem simultaneous {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (d : ℕ) (hd : 8 ≤ d) (v : ι → Ω → Fin d → ℝ)
    (law : ∀ i, MeasurePreserving (v i) μ ((Screen.gaussianPanel d).map normalize)) :
    μ.real {x | ∃ i, v i x ∈ weak d} ≤ Fintype.card ι*(2*Real.exp (-(d:ℝ)/432)) := by
  have inc : {x | ∃ i, v i x ∈ weak d} = ⋃ i, (v i) ⁻¹' weak d := by ext x; simp
  rw [inc]
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    _ ≤ ∑ _ : ι, (2*Real.exp (-(d:ℝ)/432)) := by
      apply Finset.sum_le_sum; intro i _
      exact (congrArg ENNReal.toReal ((law i).measure_preimage (weak_measurable d).nullMeasurableSet)).trans_le (angularTail d hd)
    _ = _ := by simp

end SeparatedGMM.RotationTail
