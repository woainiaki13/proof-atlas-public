import SeparatedGMM.LowEmpirical

/-! Simultaneous control of all the observed anchor pairs of a planted Gaussian
group, using two explicit coordinate deletions and the iid law of the remaining points. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SeparatedGMM.LowEmpirical

variable {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E] [BorelSpace E] [SecondCountableTopology E]

def pairInput {N : ℕ} (a : Fin (N+2)) (b : Fin (N+1)) (v : Fin (N+2) → E) :=
  (v a,v (a.succAbove b),fun j => v (a.succAbove (b.succAbove j)))

omit [BorelSpace E] in
theorem pairLaw (μ : Measure E) [IsProbabilityMeasure μ] {N : ℕ} (a : Fin (N+2)) (b : Fin (N+1)) :
    MeasurePreserving (pairInput (E:=E) a b) (Sampling.tape μ (N+2)) (μ.prod (μ.prod (Sampling.tape μ N))) :=
  ((MeasurePreserving.id μ).prod (measurePreserving_piFinSuccAbove (fun _ : Fin (N+1) => μ) b)).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (N+2) => μ) a)

omit [MeasurableSpace E] [PseudoMetricSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem deleteCount {N : ℕ} (S : Set E) (a : Fin (N+2)) (b : Fin (N+1))
    (v : Fin (N+2) → E) : count S v ≤ 2+count S (pairInput a b v).2.2 := by
  unfold count
  rw [Fin.sum_univ_succAbove _ a,Fin.sum_univ_succAbove _ b]
  have le1 (j) : S.indicator (fun _ => (1:ℝ)) (v j) ≤ 1 := by by_cases h : v j ∈ S <;> simp [h]
  dsimp only [pairInput]
  linarith only [le1 a,le1 (a.succAbove b)]

private theorem witnessMeasurable (s N : ℕ) :
    MeasurableSet {z : E × E × (Fin N → E) | witness s z.1 z.2.1 z.2.2} := by
  let r := fun z : E × E × (Fin N → E) => dist z.1 z.2.1
  let f := fun (j : Fin N) (z : E × E × (Fin N → E)) => dist (z.2.2 j) z.1
  have mr : Measurable r := by dsimp [r]; fun_prop
  have mf (j : Fin N) : Measurable (f j) := by dsimp [f]; fun_prop
  have ci (j : Fin N) : Measurable (fun z : E × E × (Fin N → E) =>
      (innerBall z.1 (r z)).indicator (fun _ => (1:ℝ)) (z.2.2 j)) := by
    exact Measurable.ite (measurableSet_le (mf j) mr) measurable_const measurable_const
  have co (j : Fin N) : Measurable (fun z : E × E × (Fin N → E) =>
      (exterior z.1 (r z)).indicator (fun _ => (1:ℝ)) (z.2.2 j)) := by
    exact Measurable.ite (measurableSet_lt (measurable_const.mul mr) (mf j)) measurable_const measurable_const
  have all : MeasurableSet {z : E × E × (Fin N → E) | ∀ j, z.2.2 j ∉ shell z.1 (r z)} := by
    rw [show {z : E × E × (Fin N → E) | ∀ j, z.2.2 j ∉ shell z.1 (r z)} =
      ⋂ j, {z | z.2.2 j ∈ shell z.1 (r z)}ᶜ by ext; simp]
    exact MeasurableSet.iInter fun j => ((measurableSet_lt mr (mf j)).inter
      (measurableSet_le (mf j) (measurable_const.mul mr))).compl
  exact (measurableSet_lt measurable_const mr).inter ((measurableSet_le measurable_const
    (measurable_const.mul (measurable_const.add (Finset.measurable_sum _ fun j _ => ci j)))).inter
    ((measurableSet_le measurable_const
    (measurable_const.mul (measurable_const.add (Finset.measurable_sum _ fun j _ => co j)))).inter all))

/-- Every pair, even when selected from the very same sample used for counts,
is covered. The population input is solely an a priori annulus-mass inequality. -/
theorem rejectedGroup {N s : ℕ} (μ : Measure E) [IsProbabilityMeasure μ]
    (hs : 1≤s) (hn : 48*s≤N) {ε : ℝ} (he : 0<ε) (emax : ε≤1/(24*s:ℝ))
    (mass : ∀ x : E, ∀ r>0, 1/(4*s:ℝ) ≤ μ.real (innerBall x r) →
      1/(4*s:ℝ) ≤ μ.real (exterior x r) → ε ≤ μ.real (shell x r)) :
    (Sampling.tape μ (N+2)).real {v | Annulus.rejected (fun a b => dist (v a) (v b)) s Finset.univ} ≤
      (N+2:ℕ)*(N+1:ℕ)*Real.exp (-2*N*ε^2) := by
  classical
  let P := Sampling.tape μ N
  let C := Real.exp (-2*N*ε^2)
  let W := {z : E × E × (Fin N → E) | witness s z.1 z.2.1 z.2.2}
  have mW : MeasurableSet W := witnessMeasurable s N
  have all : (μ.prod (μ.prod P)) W ≤ ENNReal.ofReal C := by
    rw [Measure.prod_apply mW]
    calc
      _ ≤ ∫⁻ _ : E, ENNReal.ofReal C ∂μ := by
        apply lintegral_mono
        intro x
        change (μ.prod P) (Prod.mk x ⁻¹' W) ≤ ENNReal.ofReal C
        rw [Measure.prod_apply (measurable_prodMk_left mW)]
        calc
          _ ≤ ∫⁻ _ : E, ENNReal.ofReal C ∂μ := by
            apply lintegral_mono
            intro y
            change P {v | witness s x y v} ≤ ENNReal.ofReal C
            rw [←ofReal_measureReal]
            exact ENNReal.ofReal_le_ofReal (fixedAnchors μ x y hs hn he emax mass)
          _ = _ := by simp
      _ = _ := by simp
  let B (a : Fin (N+2)) (b : Fin (N+1)) := pairInput a b ⁻¹' W
  have cap (a : Fin (N+2)) (b : Fin (N+1)) : (Sampling.tape μ (N+2)).real (B a b) ≤ C := by
    have hp := (pairLaw μ a b).measure_preimage mW.nullMeasurableSet
    rw [measureReal_def,hp]
    simpa only [ENNReal.toReal_ofReal (show 0≤C from (Real.exp_pos _).le)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top all
  have inc : {v : Fin (N+2) → E | Annulus.rejected (fun a b => dist (v a) (v b)) s Finset.univ} ⊆
      ⋃ a, ⋃ b, B a b := by
    rintro v ⟨a,_,c,_,hr,hi,ho,empty⟩
    have diff : c≠a := fun h => by subst c; simp at hr
    obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq diff
    refine mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨b,?_⟩⟩
    let r := dist (v a) (v (a.succAbove b))
    have trunc (S : Set E) (le : (N+2:ℕ) ≤ 3*s*(Finset.univ.filter (fun i => v i ∈ S)).card) :
        ((N+2:ℕ):ℝ) ≤ (3*s:ℝ)*(2+count S (pairInput a b v).2.2) := by
      have countBound : ((N+2:ℕ):ℝ) ≤ ((3*s:ℕ):ℝ)*(Finset.univ.filter (fun i => v i ∈ S)).card := by exact_mod_cast le
      rw [←count_eq_card S v] at countBound
      exact countBound.trans (by push_cast; exact mul_le_mul_of_nonneg_left (deleteCount S a b v) (by positivity))
    refine ⟨hr,trunc (innerBall (v a) r) ?_,trunc (exterior (v a) r) ?_,?_⟩
    · simpa only [Finset.card_univ,Fintype.card_fin,r,innerBall,mem_setOf_eq,dist_comm (v a)] using hi
    · simpa only [Finset.card_univ,Fintype.card_fin,r,exterior,mem_setOf_eq,dist_comm (v a)] using ho
    · intro j hj
      let i := a.succAbove (b.succAbove j)
      change r < dist (v i) (v a) ∧ dist (v i) (v a) ≤ 2*r at hj
      rcases empty i (Finset.mem_univ _) with one | two
      · exact (not_lt_of_ge (by simpa only [r,dist_comm (v a)] using one)) hj.1
      · exact (not_le_of_gt (by simpa only [r,dist_comm (v a)] using two)) hj.2
  apply (measureReal_mono (μ:=Sampling.tape μ _) inc).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  calc
    _ ≤ ∑ a : Fin (N+2), ∑ _ : Fin (N+1), C := Finset.sum_le_sum (fun a _ =>
      (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum (fun b _ => cap a b)))
    _ = _ := by simp [C]; ring

end SeparatedGMM.LowEmpirical
