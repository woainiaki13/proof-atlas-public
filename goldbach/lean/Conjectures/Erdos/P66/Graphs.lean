import Conjectures.Erdos.P66.Windows
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring

/- MathLab, Erdős 66. See Fields for copyright, source and MIT license. -/

/- GraphExponential -/
section
/-! Exponential bounds for the exceptional events in §§6–7. -/


open Finset Real
open scoped Classical

noncomputable section

namespace Erdos66

variable {V Ω I : Type*} {s : Finset Ω} {w : Ω → ℝ} {chosen : Ω → Finset V}
    {U : Finset V} {p : V → ℝ} {J : Finset I} {S : I → Finset V}

/-- Discarding the factorial is sufficient at the scales used here. -/
theorem power_factorial_le_exp {m R : ℝ} (hm : 0 ≤ m) (hr : m ≤ exp (-R)) (k : ℕ) :
    m ^ k / (k.factorial : ℝ) ≤ exp (-(k : ℝ) * R) := by
  have hfac : (1 : ℝ) ≤ (k.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos k)
  rw [neg_mul, ← mul_neg, exp_nat_mul]
  exact (div_le_self (pow_nonneg hm _) hfac).trans (pow_le_pow_left₀ hm hr k)

theorem graph_tail_le_exp {m Δ R : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ Δ)
    (hm' : m ≤ exp (-R)) (hd' : Δ ≤ exp (-R)) (t : ℕ) :
    (m ^ (t+1) + 2 * m * Δ ^ t) / ((t+1).factorial : ℝ) ≤
      3 * exp (-(↑(t+1 : ℕ) : ℝ) * R) := by
  have hfac : (1 : ℝ) ≤ ((t+1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos (t+1))
  rw [neg_mul, ← mul_neg, exp_nat_mul]
  refine (div_le_self (by positivity) hfac).trans ?_
  calc
    _ ≤ exp (-R) ^ (t+1) + 2 * exp (-R) * exp (-R) ^ t := add_le_add (pow_le_pow_left₀ hm hm' _)
        (mul_le_mul (mul_le_mul_of_nonneg_left hm' (by norm_num))
          (pow_le_pow_left₀ hd hd' _) (pow_nonneg hd _) (by positivity))
    _ = _ := by rw [pow_succ]; ring

theorem SelectionLaw.many_edges_exp (law : SelectionLaw s w chosen U p)
    {G : Finset (Finset V)} (h : TwoGraph G U) {R : ℝ}
    (hm : graphMean G p ≤ exp (-R)) (hd : ∀ v ∈ U, neighborMass G p v ≤ exp (-R)) (t : ℕ) :
    eventMass s w (fun ω ↦ 2 * (t+1)^2 ≤ (presentEdges G (chosen ω)).card) ≤
      3 * exp (-(↑(t+1 : ℕ) : ℝ) * R) :=
  (law.many_edges_le h hd t).trans
    (graph_tail_le_exp (law.graphMean_nonneg h) (exp_pos _).le hm le_rfl t)

theorem SelectionLaw.many_selected_exp (law : SelectionLaw s w chosen U p)
    {T : Finset V} (hT : T ⊆ U) {R : ℝ} (hm : (∑ v ∈ T, p v) ≤ exp (-R)) (t : ℕ) :
    eventMass s w (fun ω ↦ t ≤ (T ∩ chosen ω).card) ≤ exp (-(t : ℝ) * R) :=
  (law.many_selected hT t).trans
    (power_factorial_le_exp (sum_nonneg fun v hv ↦ law.prob_nonneg v (hT hv)) hm t)

/-- The only independence between columns is that their vertex sets are disjoint.
No independence is required between different targets or carries. -/
theorem column_truncation_tail (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1)
    (hs : ∀ i ∈ J, S i ⊆ U)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j))
    {G : I → Finset (Finset V)} (hg : ∀ i ∈ J, TwoGraph (G i) (S i))
    {b : I → Finset V → ℝ} {B R R' : ℝ}
    (hB : 0 ≤ B) (hb : ∀ i ∈ J, ∀ e ∈ G i, b i e ≤ B)
    (hμ : ∀ i ∈ J, graphMean (G i) p ≤ exp (-R))
    (hΔ : ∀ i ∈ J, ∀ v ∈ U, neighborMass (G i) p v ≤ exp (-R))
    (hm : (∑ i ∈ J, graphMean (G i) p * (graphMean (G i) p + 2 * exp (-R))) ≤ exp (-R'))
    (k t : ℕ) :
    eventMass U.powerset (bernoulliWeight U p)
      (fun C ↦ (k : ℝ) * (↑(2 * (t+1)^2 : ℕ) * B) <
        (∑ i ∈ J, graphWeight (G i) C (b i)) - ∑ i ∈ J, singleHit (G i) (b i) C) ≤
      exp (-(k : ℝ) * R') + (J.card : ℝ) * (3 * exp (-(↑(t+1 : ℕ) : ℝ) * R)) := by
  let E := fun C ↦ k ≤ (J.filter (fun i ↦ 2 ≤ (presentEdges (G i) C).card)).card
  let F := fun i C ↦ 2 * (t+1)^2 ≤ (presentEdges (G i) C).card
  have law := bernoulli_law U p hp
  have hm0 : 0 ≤ ∑ i ∈ J, graphMean (G i) p * (graphMean (G i) p + 2 * exp (-R)) := by
    refine sum_nonneg fun i hi ↦ ?_
    have h' := law.graphMean_nonneg ((hg i hi).enlarge (hs i hi))
    positivity
  calc
    _ ≤ eventMass U.powerset (bernoulliWeight U p) (fun C ↦ E C ∨ ∃ i ∈ J, F i C) := by
      refine eventMass_mono law.nonneg fun C _ h ↦ ?_
      by_contra! hno
      exact not_lt_of_ge (column_truncation_cost hB hb C (lt_of_not_ge hno.1).le
        (fun i hi ↦ (lt_of_not_ge (hno.2 i hi)).le)) h
    _ ≤ _ := eventMass_or law.nonneg E _
    _ ≤ _ := by
      apply add_le_add
      · exact (many_multiple_columns_le hp hs hd hg hΔ k).trans
          (power_factorial_le_exp hm0 hm k)
      · refine (eventMass_union_bound law.nonneg J F).trans ?_
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun i hi ↦ law.many_edges_exp
          ((hg i hi).enlarge (hs i hi)) (hμ i hi) (hΔ i hi) t

end Erdos66
end
end

/- RemoteGraph -/
section
/-! The directed multiplicity table and its simple graph have the same
weighted count. For the star estimate it suffices to dominate the two
one-vertex sums by the corresponding counts with multiplicities. -/


open Finset
open scoped Classical

noncomputable section

namespace Erdos66.BipartiteLabels

variable {α β V : Type*} (A : BipartiteLabels α β V) (m : α → β → ℕ) (p : V → ℝ)

theorem graphMean_le (hp : ∀ v ∈ A.vertices, 0 ≤ p v) :
    graphMean (A.edges m) p ≤
      ∑ a ∈ A.left, ∑ b ∈ A.right, p (A.l a) * p (A.r b) * m a b := by
  rw [← A.weightedMean m p]
  refine sum_le_sum fun e he ↦ ?_
  refine le_mul_of_one_le_right
    (prod_nonneg fun v hv ↦ hp v ((A.twoGraph m).contained e he hv)) ?_
  obtain ⟨a, ha, b, hb, hm, rfl⟩ := (A.mem_edges m).mp he
  rw [A.weight_pair m ha hb]
  exact_mod_cast (show 1 ≤ m a b from hm)

theorem neighborMass_left {a : α} (ha : a ∈ A.left) :
    neighborMass (A.edges m) p (A.l a) =
      ∑ b ∈ A.right with 0 < m a b, p (A.r b) := by
  rw [neighborMass, incidentEdges, sum_filter, A.sum_edges m, sum_eq_single_of_mem a ha]
  · rw [sum_filter]
    refine sum_congr rfl fun b hb ↦ ?_
    have hn : A.l a ∉ ({A.r b} : Finset V) := fun h ↦ A.sep a ha b hb (mem_singleton.mp h)
    simp [erase_insert hn]
  · intro x hx hne
    refine sum_eq_zero fun b hb ↦ ?_
    have h₁ : A.l a ≠ A.l x := fun h ↦ hne (A.l_inj hx ha h.symm)
    simp [h₁, A.sep a ha b hb]

theorem neighborMass_right {b : β} (hb : b ∈ A.right) :
    neighborMass (A.edges m) p (A.r b) =
      ∑ a ∈ A.left with 0 < m a b, p (A.l a) := by
  rw [neighborMass, incidentEdges, sum_filter, A.sum_edges m, sum_comm,
    sum_eq_single_of_mem b hb]
  · rw [sum_filter]
    refine sum_congr rfl fun a ha ↦ ?_
    have hn : A.r b ∉ ({A.l a} : Finset V) := fun h ↦ (A.sep a ha b hb).symm (mem_singleton.mp h)
    rw [pair_comm (A.l a) (A.r b)]
    simp [erase_insert hn]
  · intro y hy hne
    refine sum_eq_zero fun a ha ↦ ?_
    have h₁ : A.r b ≠ A.r y := fun h ↦ hne (A.r_inj hy hb h.symm)
    simp [h₁, (A.sep a ha b hb).symm]

theorem neighborMass_le (hp : ∀ v ∈ A.vertices, 0 ≤ p v) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hL : ∀ a ∈ A.left, (∑ b ∈ A.right, p (A.r b) * m a b) ≤ Δ)
    (hR : ∀ b ∈ A.right, (∑ a ∈ A.left, p (A.l a) * m a b) ≤ Δ) (v : V) :
    neighborMass (A.edges m) p v ≤ Δ := by
  by_cases hv : v ∈ A.vertices
  · rcases mem_union.mp hv with hl | hr
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hl
      rw [A.neighborMass_left m p ha, sum_filter]
      refine le_trans (sum_le_sum ?_) (hL a ha)
      intro b hb
      have hn := hp _ (A.r_mem hb)
      split_ifs with h
      · exact le_mul_of_one_le_right hn (by exact_mod_cast (show 1 ≤ m a b from h))
      · exact mul_nonneg hn (Nat.cast_nonneg _)
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp hr
      rw [A.neighborMass_right m p hb, sum_filter]
      refine le_trans (sum_le_sum ?_) (hR b hb)
      intro a ha
      have hn := hp _ (A.l_mem ha)
      split_ifs with h
      · exact le_mul_of_one_le_right hn (by exact_mod_cast (show 1 ≤ m a b from h))
      · exact mul_nonneg hn (Nat.cast_nonneg _)
  · have hz : incidentEdges (A.edges m) v = ∅ := by
      exact filter_eq_empty_iff.mpr fun e he hve ↦ hv ((A.twoGraph m).contained e he hve)
    rw [neighborMass, hz, sum_empty]
    exact hΔ

end Erdos66.BipartiteLabels
end
end

/- Exponential -/
section
/-! The exponential-moment argument for bounded independent sums.
    The weights and the supports of the statistics are explicit. -/


open Finset Real
open scoped Classical

noncomputable section
namespace Erdos66
variable {Ω I V : Type*}

theorem exp_chord (t : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    exp (t*x) ≤ 1 + (exp t - 1) * x := by
  have h : 1 ≤ (1-x) * exp (-(t*x)) + x * exp (t - t*x) := by
    calc
      (1 : ℝ) = (1-x) * (-(t*x)+1) + x * (t - t*x + 1) := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (add_one_le_exp _) (sub_nonneg.mpr hx.2))
        (mul_le_mul_of_nonneg_left (add_one_le_exp _) hx.1)
  rw [exp_neg, exp_sub, ← one_div, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
    le_div_iff₀ (exp_pos _)] at h
  linarith

theorem exponential_one_bound {s : Finset Ω} {w F : Ω → ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (hs : ∑ x ∈ s, w x = 1)
    {B : ℝ} (hb : 0 < B) (hf : ∀ x ∈ s, F x ∈ Set.Icc (0 : ℝ) B) (t : ℝ) :
    (∑ x ∈ s, w x * exp (t * (F x / B))) ≤
      exp ((exp t - 1) * ((∑ x ∈ s, w x * F x) / B)) := by
  calc
    _ ≤ ∑ x ∈ s, w x * (1 + (exp t - 1) * (F x / B)) := by
      exact sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (exp_chord t
        ⟨div_nonneg (hf x hx).1 hb.le, (div_le_one hb).mpr (hf x hx).2⟩) (hw x hx)
    _ = (exp t - 1) * ((∑ x ∈ s, w x * F x) / B) + 1 := by
      simp only [mul_add, mul_one, sum_add_distrib, hs]
      rw [add_comm, sum_div, mul_sum]
      congr 1
      exact sum_congr rfl fun x _ ↦ by ring
    _ ≤ _ := add_one_le_exp _

/-- Only the factorisation of the exponential moment is needed. -/
theorem bounded_sum_tail {s : Finset Ω} {w : Ω → ℝ} {J : Finset I} {F : I → Ω → ℝ}
    {B : ℝ} (hb : 0 < B)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hs : ∑ x ∈ s, w x = 1)
    (hf : ∀ i ∈ J, ∀ x ∈ s, F i x ∈ Set.Icc (0 : ℝ) B) (t a : ℝ)
    (hfactor : (∑ x ∈ s, w x * ∏ i ∈ J, exp (t * (F i x / B))) =
      ∏ i ∈ J, ∑ x ∈ s, w x * exp (t * (F i x / B))) :
    eventMass s w (fun x ↦ a ≤ t * ((∑ i ∈ J, F i x) / B)) ≤
      exp ((exp t - 1) * ((∑ i ∈ J, ∑ x ∈ s, w x * F i x) / B) - a) := by
  rw [exp_sub, le_div_iff₀ (exp_pos _)]
  calc
    _ ≤ ∑ x ∈ s, w x * ∏ i ∈ J, exp (t * (F i x / B)) := by
      rw [eventMass, sum_filter, sum_mul]
      refine sum_le_sum fun x hx ↦ ?_
      rw [← exp_sum, ← mul_sum, ← sum_div]
      split_ifs with he
      · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (hw x hx)
      · rw [zero_mul]
        exact mul_nonneg (hw x hx) (exp_pos _).le
    _ = _ := hfactor
    _ ≤ _ := by
      rw [sum_div, mul_sum, exp_sum]
      exact prod_le_prod₀ (fun i _ ↦ sum_nonneg fun x hx ↦
        mul_nonneg (hw x hx) (exp_pos _).le)
        fun i hi ↦ exponential_one_bound hw hs hb (hf i hi) t

theorem bernoulli_sum_tail {U : Finset V} {p : V → ℝ} (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1)
    {J : Finset I} {F : I → Finset V → ℝ} {S : I → Finset V}
    (hs : ∀ i ∈ J, S i ⊆ U)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j))
    (hl : ∀ i ∈ J, usesOnly (S i) (F i)) {B : ℝ} (hb : 0 < B)
    (hf : ∀ i ∈ J, ∀ x ∈ U.powerset, F i x ∈ Set.Icc (0 : ℝ) B) (t a : ℝ) :
    eventMass U.powerset (bernoulliWeight U p)
      (fun x ↦ a ≤ t * ((∑ i ∈ J, F i x) / B)) ≤
      exp ((exp t - 1) * ((∑ i ∈ J, bernoulliMean U p (F i)) / B) - a) := by
  refine bounded_sum_tail hb (bernoulli_law U p hp).nonneg
    (bernoulli_total U p) hf t a ?_
  apply bernoulli_product p J S (fun i x ↦ exp (t * (F i x / B))) hs hd
  intro i hi x y h
  dsimp only
  rw [hl i hi x y h]


/-- If the proposed threshold is at least exp(t) times the mean,
the exponent is at most (1-t) z/B. This also covers mean zero. -/
theorem bounded_upper_tail {s : Finset Ω} {w : Ω → ℝ} {J : Finset I} {F : I → Ω → ℝ}
    {B : ℝ} (hb : 0 < B)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hs : ∑ x ∈ s, w x = 1)
    (hf : ∀ i ∈ J, ∀ x ∈ s, F i x ∈ Set.Icc (0 : ℝ) B)
    {t z : ℝ} (ht : 0 ≤ t)
    (hz : exp t * (∑ i ∈ J, ∑ x ∈ s, w x * F i x) ≤ z)
    (hfactor : (∑ x ∈ s, w x * ∏ i ∈ J, exp (t * (F i x / B))) =
      ∏ i ∈ J, ∑ x ∈ s, w x * exp (t * (F i x / B))) :
    eventMass s w (fun x ↦ z ≤ ∑ i ∈ J, F i x) ≤ exp ((1 - t) * (z / B)) := by
  apply le_trans _ ((bounded_sum_tail hb hw hs hf t (t * (z / B)) hfactor).trans ?_)
  · exact eventMass_mono hw fun _ _ hx ↦
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx hb.le) ht
  · have h0 : 0 ≤ ∑ i ∈ J, ∑ x ∈ s, w x * F i x :=
      sum_nonneg fun i hi ↦ sum_nonneg fun x hx ↦ mul_nonneg (hw x hx) (hf i hi x hx).1
    rw [exp_le_exp, sub_mul (1 : ℝ), one_mul]
    refine sub_le_sub ?_ le_rfl
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hb.le

theorem bernoulli_upper_tail {U : Finset V} {p : V → ℝ} (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1)
    {J : Finset I} {F : I → Finset V → ℝ} {S : I → Finset V}
    (hs : ∀ i ∈ J, S i ⊆ U)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j))
    (hl : ∀ i ∈ J, usesOnly (S i) (F i)) {B : ℝ} (hb : 0 < B)
    (hf : ∀ i ∈ J, ∀ x ∈ U.powerset, F i x ∈ Set.Icc (0 : ℝ) B)
    {t z : ℝ} (ht : 0 ≤ t) (hz : exp t * (∑ i ∈ J, bernoulliMean U p (F i)) ≤ z) :
    eventMass U.powerset (bernoulliWeight U p)
      (fun x ↦ z ≤ ∑ i ∈ J, F i x) ≤ exp ((1 - t) * (z / B)) := by
  refine bounded_upper_tail hb (bernoulli_law U p hp).nonneg
    (bernoulli_total U p) hf ht hz ?_
  apply bernoulli_product p J S (fun i x ↦ exp (t * (F i x / B))) hs hd
  intro i hi x y h
  dsimp only
  rw [hl i hi x y h]

/-- A two-sided estimate for the weight-one part of the column sum. -/
theorem bernoulli_deviation {U : Finset V} {p : V → ℝ} (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1)
    {J : Finset I} {F : I → Finset V → ℝ} {S : I → Finset V}
    (hs : ∀ i ∈ J, S i ⊆ U)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j))
    (hl : ∀ i ∈ J, usesOnly (S i) (F i))
    (hf : ∀ i ∈ J, ∀ x ∈ U.powerset, F i x ∈ Set.Icc (0 : ℝ) 1)
    {t z μ : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hμ : μ = ∑ i ∈ J, bernoulliMean U p (F i)) :
    eventMass U.powerset (bernoulliWeight U p)
      (fun x ↦ z ≤ |(∑ i ∈ J, F i x) - μ|) ≤
      2 * exp (t^2 * μ - t*z) := by
  have hw := (bernoulli_law U p hp).nonneg
  have h0 : 0 ≤ μ := by
    rw [hμ]
    exact sum_nonneg fun i hi ↦ sum_nonneg fun x hx ↦ mul_nonneg (hw x hx) (hf i hi x hx).1
  let X (x : Finset V) := ∑ i ∈ J, F i x
  have hdir (u : ℝ) (hu : |u| ≤ 1) (hu' : u^2 = t^2) :
      eventMass U.powerset (bernoulliWeight U p)
        (fun x ↦ t*z ≤ u * (X x - μ)) ≤ exp (t^2 * μ - t*z) := by
    have h := bernoulli_sum_tail hp hs hd hl one_pos hf u (t*z + u*μ)
    simp only [div_one, ← hμ] at h
    refine (eventMass_mono hw ?_).trans (h.trans ?_)
    · intro x _ hx
      change t*z ≤ u * (X x - μ) at hx
      change t*z + u*μ ≤ u * X x
      linarith
    · apply exp_le_exp.mpr
      have hbound := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le hu)
      rw [hu'] at hbound
      linarith [mul_le_mul_of_nonneg_right hbound h0]
  have ht' : |t| ≤ 1 := (abs_of_nonneg ht.1).le.trans ht.2
  have hu := hdir t ht' rfl
  have hl' := hdir (-t) (by simpa using ht') (neg_sq t)
  rw [two_mul]
  refine (eventMass_mono hw ?_).trans ((eventMass_or hw _ _).trans (add_le_add hu hl'))
  intro x _ hx
  change z ≤ |X x - μ| at hx
  have hh := mul_le_mul_of_nonneg_left hx ht.1
  rcases le_total 0 (X x - μ) with h | h
  · left
    rwa [abs_of_nonneg h] at hh
  · right
    rwa [abs_of_nonpos h, mul_neg, ← neg_mul] at hh

end Erdos66
end
end

/- Columns -/
section
/-! One carry and one target. The supports are specified on the original
Bernoulli variables. A multiple hit is discarded in both parts simultaneously. -/


noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66

structure ColumnTest (I V : Type*) where
  indices : Finset I
  edges : I → Finset (Finset V)
  weight : I → Finset V → ℝ

namespace ColumnTest
variable {I V : Type*} (T : ColumnTest I V) {U : Finset V} {p : V → ℝ}

def raw (C : Finset V) := ∑ i ∈ T.indices, graphWeight (T.edges i) C (T.weight i)

def truncated (C : Finset V) := ∑ i ∈ T.indices, singleHit (T.edges i) (T.weight i) C

def productMean (p : V → ℝ) (b : I → Finset V → ℝ) :=
  ∑ i ∈ T.indices, ∑ e ∈ T.edges i, (∏ v ∈ e, p v) * b i e

def light (i : I) (e : Finset V) := if T.weight i e ≤ 1 then T.weight i e else 0

def heavy (i : I) (e : Finset V) := if T.weight i e ≤ 1 then 0 else T.weight i e

def part (b : I → Finset V → ℝ) (C : Finset V) :=
  ∑ i ∈ T.indices, singleHit (T.edges i) (b i) C

def partMean (U : Finset V) (p : V → ℝ) (b : I → Finset V → ℝ) :=
  ∑ i ∈ T.indices, bernoulliMean U p (singleHit (T.edges i) (b i))

theorem split_weight (i : I) (e : Finset V) : T.weight i e = T.light i e + T.heavy i e := by
  unfold light heavy
  split_ifs <;> simp

theorem split_single (i : I) (C : Finset V) :
    singleHit (T.edges i) (T.weight i) C = singleHit (T.edges i) (T.light i) C +
      singleHit (T.edges i) (T.heavy i) C := by
  unfold singleHit graphWeight
  split_ifs
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun e _ ↦ T.split_weight i e
  · simp

theorem split_truncated (C : Finset V) : T.truncated C = T.part T.light C + T.part T.heavy C := by
  simp only [truncated, part, T.split_single, sum_add_distrib]

theorem split_mean (U : Finset V) (p : V → ℝ) :
    T.partMean U p T.weight = T.partMean U p T.light + T.partMean U p T.heavy := by
  simp only [partMean, bernoulliMean, T.split_single, mul_add, sum_add_distrib]

structure Valid (U : Finset V) (p : V → ℝ) (S : I → Finset V) (B M H R D : ℝ) : Prop where
  subset : ∀ i ∈ T.indices, S i ⊆ U
  disjoint : ∀ i ∈ T.indices, ∀ j ∈ T.indices, i ≠ j → Disjoint (S i) (S j)
  graph : ∀ i ∈ T.indices, TwoGraph (T.edges i) (S i)
  bounds : ∀ i ∈ T.indices, ∀ e ∈ T.edges i, T.weight i e ∈ Set.Icc (0 : ℝ) B
  total : T.productMean p T.weight ≤ M
  repeated : T.productMean p T.heavy ≤ H
  small : ∀ i ∈ T.indices, graphMean (T.edges i) p ≤ exp (-R)
  degree : ∀ i ∈ T.indices, ∀ v ∈ U, neighborMass (T.edges i) p v ≤ exp (-R)
  second : (∑ i ∈ T.indices, graphMean (T.edges i) p *
    (graphMean (T.edges i) p + 2 * exp (-R))) ≤ exp (-D)

variable {T} {S : I → Finset V} {B M H R D : ℝ}

namespace Valid

theorem light_bounds (h : T.Valid U p S B M H R D) {i : I} (hi : i ∈ T.indices)
    {e : Finset V} (he : e ∈ T.edges i) : T.light i e ∈ Set.Icc (0 : ℝ) 1 := by
  unfold light
  split_ifs with h'
  · exact ⟨(h.bounds i hi e he).1,h'⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem heavy_bounds (h : T.Valid U p S B M H R D) (hB : 0 ≤ B)
    {i : I} (hi : i ∈ T.indices) {e : Finset V} (he : e ∈ T.edges i) :
    T.heavy i e ∈ Set.Icc (0 : ℝ) B := by
  unfold heavy
  split_ifs
  · exact ⟨le_rfl,hB⟩
  · exact h.bounds i hi e he

theorem heavy_nonneg (h : T.Valid U p S B M H R D) (hB : 0 ≤ B)
    (C : Finset V) : 0 ≤ T.part T.heavy C :=
  sum_nonneg fun _ hi ↦ (singleHit_mem hB (fun _ he ↦ h.heavy_bounds hB hi he) C).1

theorem heavy_mean_nonneg (h : T.Valid U p S B M H R D) (hB : 0 ≤ B)
    (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) : 0 ≤ T.partMean U p T.heavy :=
  sum_nonneg fun _ hi ↦ sum_nonneg fun C hC ↦
    mul_nonneg ((bernoulli_law U p hp).nonneg C hC)
      (singleHit_mem hB (fun _ he ↦ h.heavy_bounds hB hi he) C).1

theorem mean_upper (h : T.Valid U p S B M H R D)
    (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) {b : I → Finset V → ℝ}
    (hb : ∀ i ∈ T.indices, ∀ e ∈ T.edges i, 0 ≤ b i e) :
    T.partMean U p b ≤ T.productMean p b :=
  sum_le_sum fun i hi ↦ (bernoulli_law U p hp).expected_singleHit_le
    ((h.graph i hi).enlarge (h.subset i hi)) (hb i hi)

theorem mean_lower (h : T.Valid U p S B M H R D) (hB : 0 ≤ B)
    (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) :
    T.productMean p T.weight - T.partMean U p T.weight ≤ B * exp (-D) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left h.second hB)
  rw [productMean, partMean, ← sum_sub_distrib, mul_sum]
  exact sum_le_sum fun i hi ↦ (bernoulli_law U p hp).expected_singleHit_loss_le
    ((h.graph i hi).enlarge (h.subset i hi)) (h.degree i hi) hB
      (fun e he ↦ (h.bounds i hi e he).2)

theorem raw_loss (h : T.Valid U p S B M H R D) (hB : 0 ≤ B)
    (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) (k t : ℕ) :
    eventMass U.powerset (bernoulliWeight U p)
      (fun C ↦ (k : ℝ) * (↑(2 * (t+1)^2 : ℕ) * B) < T.raw C - T.truncated C) ≤
      exp (-(k : ℝ) * D) + (T.indices.card : ℝ) * (3 * exp (-(↑(t+1 : ℕ) : ℝ) * R)) :=
  column_truncation_tail hp h.subset h.disjoint h.graph hB
    (fun i hi e he ↦ (h.bounds i hi e he).2) h.small h.degree h.second k t

theorem light_tail (h : T.Valid U p S B M H R D) (hB : 0 ≤ B)
    (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : ℝ) :
    eventMass U.powerset (bernoulliWeight U p)
      (fun C ↦ z ≤ |T.part T.light C - T.partMean U p T.light|) ≤
      2 * exp (t^2*M-t*z) := by
  have h₁ := h.mean_upper hp (b := T.weight) (fun i hi e he ↦ (h.bounds i hi e he).1)
  rw [T.split_mean] at h₁
  have h₂ : T.partMean U p T.light ≤ M :=
    (le_add_of_nonneg_right (h.heavy_mean_nonneg hB hp)).trans (h₁.trans h.total)
  refine (bernoulli_deviation hp h.subset h.disjoint (F := fun i ↦ singleHit (T.edges i) (T.light i))
    (fun i hi ↦ (h.graph i hi).singleHit_local _) (fun i hi C _ ↦
      singleHit_mem zero_le_one (fun _ he ↦ h.light_bounds hi he) C) ht
        (z := z) (μ := T.partMean U p T.light) rfl).trans ?_
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (sub_le_sub (mul_le_mul_of_nonneg_left h₂ (sq_nonneg t)) le_rfl)) (by norm_num)

theorem heavy_tail (h : T.Valid U p S B M H R D) (hB : 0 < B)
    (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) {u z : ℝ} (hu : 0 ≤ u) (hz : exp u * H ≤ z) :
    eventMass U.powerset (bernoulliWeight U p) (fun C ↦ z ≤ T.part T.heavy C) ≤
      exp ((1-u)*(z/B)) := by
  have h₁ := h.mean_upper hp (b := T.heavy)
    (fun _ hi _ he ↦ (h.heavy_bounds hB.le hi he).1)
  refine bernoulli_upper_tail hp h.subset h.disjoint (F := fun i ↦ singleHit (T.edges i) (T.heavy i))
    (fun i hi ↦ (h.graph i hi).singleHit_local _) hB (fun _ hi C _ ↦
      singleHit_mem hB.le (fun _ he ↦ h.heavy_bounds hB.le hi he) C) hu ?_
  exact (mul_le_mul_of_nonneg_left (h₁.trans h.repeated) (exp_pos _).le).trans hz

theorem truncated_tail (h : T.Valid U p S B M H R D) (hB : 0 < B)
    (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) {t u z y : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hu : 0 ≤ u) (hy : exp u * H ≤ y) :
    eventMass U.powerset (bernoulliWeight U p) (fun C ↦
      z+y+B*exp (-D) ≤ |T.truncated C - T.productMean p T.weight|) ≤
      2 * exp (t^2*M-t*z) + exp ((1-u)*(y/B)) := by
  have hw := (bernoulli_law U p hp).nonneg
  have hhigh := h.mean_upper hp (b := T.heavy)
    (fun _ hi _ he ↦ (h.heavy_bounds hB.le hi he).1)
  have hh0 := h.heavy_mean_nonneg hB.le hp
  have hh : T.partMean U p T.heavy ≤ y := by
    refine (hhigh.trans h.repeated).trans (le_trans ?_ hy)
    exact le_mul_of_one_le_left (hh0.trans (hhigh.trans h.repeated)) (one_le_exp_iff.mpr hu)
  have hlower := h.mean_lower hB.le hp
  have hupper := h.mean_upper hp (b := T.weight) (fun i hi e he ↦ (h.bounds i hi e he).1)
  rw [T.split_mean] at hlower hupper
  let E := fun C ↦ z ≤ |T.part T.light C - T.partMean U p T.light|
  let F := fun C ↦ y ≤ T.part T.heavy C
  refine le_trans ?_ ((eventMass_or hw (E := E) (F := F)).trans
    (add_le_add (h.light_tail hB.le hp ht z) (h.heavy_tail hB hp hu hy)))
  apply eventMass_mono hw
  intro C _ hC
  by_contra! hno
  have hie := abs_lt.mp (lt_of_not_ge (show ¬ E C from hno.1))
  have hih : T.part T.heavy C < y := lt_of_not_ge hno.2
  rw [T.split_truncated] at hC
  apply (not_lt_of_ge hC)
  rw [abs_lt]
  constructor <;> linarith only [hlower,hupper,hh,hh0,hie.1,hie.2,hih,
    h.heavy_nonneg hB.le C,mul_pos hB (exp_pos (-D))]

theorem truncated_le_raw (h : T.Valid U p S B M H R D) (C : Finset V) :
    T.truncated C ≤ T.raw C := sum_le_sum fun i hi ↦
      singleHit_le_weight (fun e he ↦ (h.bounds i hi e he).1) C

end Valid
end ColumnTest
end Erdos66
end
end

/- DigitsColumnTest -/
section
/-! Deterministic inputs to the near-scale probability estimate. -/


open Real Finset
open scoped Classical
noncomputable section

namespace Erdos66.BipartiteLabels

variable {α β V I : Type*}

def tableMean (A : BipartiteLabels α β V) (p : V → ℝ) (m : α → β → ℕ) :=
  ∑ a ∈ A.left, ∑ b ∈ A.right, p (A.l a) * p (A.r b) * m a b

theorem heavyMean (A : BipartiteLabels α β V) (p : V → ℝ) (m : α → β → ℕ) :
    (∑ e ∈ A.edges m, (∏ v ∈ e, p v) * (if A.weight m e ≤ 1 then 0 else A.weight m e)) =
      A.tableMean p (fun a b ↦ Digit.repeated (m a b)) := by
  rw [A.sum_edges m]
  refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ ?_
  rw [A.weight_pair m ha hb, prod_pair (A.sep _ ha _ hb)]
  by_cases h : m a b ≤ 1
  · have h' : (m a b : ℝ) ≤ 1 := by exact_mod_cast h
    simp [Digit.repeated, h, h']
  · have h' : ¬(m a b : ℝ) ≤ 1 := by exact_mod_cast h
    have hpos : 0 < m a b := by omega
    simp [Digit.repeated, h, h', hpos]

def columnTest (J : Finset I) (A : I → BipartiteLabels α β V) (m : I → α → β → ℕ) :
    ColumnTest I V where
  indices := J
  edges i := (A i).edges (m i)
  weight i := (A i).weight (m i)

theorem columnTest_mean (J : Finset I) (A : I → BipartiteLabels α β V)
    (m : I → α → β → ℕ) (p : V → ℝ) :
    (columnTest J A m).productMean p (columnTest J A m).weight =
      ∑ i ∈ J, (A i).tableMean p (m i) :=
  sum_congr rfl fun i _ ↦ (A i).weightedMean (m i) p

theorem columnTest_heavy (J : Finset I) (A : I → BipartiteLabels α β V)
    (m : I → α → β → ℕ) (p : V → ℝ) :
    (columnTest J A m).productMean p (columnTest J A m).heavy =
      ∑ i ∈ J, (A i).tableMean p (fun a b ↦ Digit.repeated (m i a b)) :=
  sum_congr rfl fun i _ ↦ (A i).heavyMean p (m i)

theorem columnTest_raw (J : Finset I) (A : I → BipartiteLabels α β V)
    (m : I → α → β → ℕ) (C : Finset V) :
    (columnTest J A m).raw C =
      ∑ i ∈ J, ∑ a ∈ (A i).left, ∑ b ∈ (A i).right,
        if (A i).l a ∈ C ∧ (A i).r b ∈ C then (m i a b : ℝ) else 0 :=
  sum_congr rfl fun i _ ↦ (A i).graphWeight_eq (m i) C

theorem second_bound {J : Finset I} {f g : I → ℝ} {M R D : ℝ}
    (hf : ∀ i ∈ J, 0 ≤ f i) (hfg : ∀ i ∈ J, f i ≤ g i)
    (hm : (∑ i ∈ J, g i) ≤ M) (hsmall : ∀ i ∈ J, g i ≤ exp (-R))
    (hd : 3 * M * exp (-R) ≤ exp (-D)) :
    (∑ i ∈ J, f i * (f i + 2 * exp (-R))) ≤ exp (-D) := by
  calc
    _ ≤ ∑ i ∈ J, g i * (3 * exp (-R)) := by
      refine sum_le_sum fun i hi ↦ ?_
      have hs := (hfg i hi).trans (hsmall i hi)
      have hp := hf i hi
      exact mul_le_mul (hfg i hi) (by linarith) (by positivity) (hp.trans (hfg i hi))
    _ ≤ M * (3 * exp (-R)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ _ := by linarith

/-- This passes from directed multiplicities to the hypotheses on the
actual undirected graph. The second moment budget is derived here. -/
theorem columnTest_valid (J : Finset I) (A : I → BipartiteLabels α β V)
    (m : I → α → β → ℕ) {p : V → ℝ} {U : Finset V} {B M H R D : ℝ}
    (hp : ∀ v ∈ U, 0 ≤ p v)
    (hsub : ∀ i ∈ J, (A i).vertices ⊆ U)
    (hdis : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (A i).vertices (A j).vertices)
    (hb : ∀ i ∈ J, ∀ a ∈ (A i).left, ∀ b ∈ (A i).right, (m i a b : ℝ) ≤ B)
    (hm : (∑ i ∈ J, (A i).tableMean p (m i)) ≤ M)
    (hh : (∑ i ∈ J, (A i).tableMean p (fun a b ↦ Digit.repeated (m i a b))) ≤ H)
    (hsmall : ∀ i ∈ J, (A i).tableMean p (m i) ≤ exp (-R))
    (hl : ∀ i ∈ J, ∀ a ∈ (A i).left, (∑ b ∈ (A i).right,
      p ((A i).r b) * m i a b) ≤ exp (-R))
    (hr : ∀ i ∈ J, ∀ b ∈ (A i).right, (∑ a ∈ (A i).left,
      p ((A i).l a) * m i a b) ≤ exp (-R))
    (hd : 3 * M * exp (-R) ≤ exp (-D)) :
    (columnTest J A m).Valid U p (fun i ↦ (A i).vertices) B M H R D := by
  have h0 (i) (hi : i ∈ J) (v) (hv : v ∈ (A i).vertices) : 0 ≤ p v := hp v (hsub i hi hv)
  have hc (i) (hi : i ∈ J) : graphMean ((A i).edges (m i)) p ≤ (A i).tableMean p (m i) :=
    (A i).graphMean_le (m i) p (h0 i hi)
  refine ⟨hsub, hdis, fun i _ ↦ (A i).twoGraph (m i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi e he
    have H' := (A i).weight_bounds (m i) (hb i hi) e he
    exact ⟨zero_le_one.trans H'.1, H'.2⟩
  · rw [columnTest_mean]
    exact hm
  · rw [columnTest_heavy]
    exact hh
  · exact fun i hi ↦ (hc i hi).trans (hsmall i hi)
  · exact fun i hi v _ ↦ (A i).neighborMass_le (m i) p (h0 i hi) (exp_pos _).le
      (hl i hi) (hr i hi) v
  · refine second_bound ?_ hc hm hsmall hd
    intro i hi
    exact sum_nonneg fun e he ↦ prod_nonneg fun v hv ↦
      h0 i hi v (((A i).twoGraph (m i)).contained e he hv)

end Erdos66.BipartiteLabels
end
end

/- DigitsMaps -/
section
/-! Real variable identities, not just isomorphism classes of graphs.
The column projection permits a different top cut on the earlier side. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit
variable {α β V : Type*}

structure ColumnMaps (α β V : Type*) where
  left : ℕ → α → V
  right : ℕ → β → V
  col : V → ℕ
  left_inj : ∀ a, Function.Injective (left a)
  right_inj : ∀ b, Function.Injective (right b)
  left_col : ∀ a u, col (left a u) = a
  right_col : ∀ b v, col (right b v) = b

def indices (L R : Finset ℕ) (s : ℕ) (e : Bool) :=
  (L ×ˢ R).filter fun i ↦ i.1 < i.2 ∧ i.1 + i.2 + e.toNat = s

theorem mem_indices {L R : Finset ℕ} {s : ℕ} {e : Bool} {i : ℕ × ℕ} :
    i ∈ indices L R s e ↔ (i.1 ∈ L ∧ i.2 ∈ R) ∧ i.1 < i.2 ∧ i.1+i.2+e.toNat = s := by
  rw [indices, mem_filter, mem_product]

theorem indices_card (L R : Finset ℕ) (s : ℕ) (e : Bool) : #(indices L R s e) ≤ #L := by
  apply card_le_card_of_injOn Prod.fst
  · exact fun _ hi ↦ (mem_indices.mp hi).1.1
  · intro i hi j hj he
    have h₁ := (mem_indices.mp hi).2.2
    have h₂ := (mem_indices.mp hj).2.2
    exact Prod.ext he (by omega)

namespace ColumnMaps

theorem entry_mem (A : Labeled α β) {t : ℕ} (ht : t < A.q) :
    A.entry t ∈ A.graphs := mem_image_of_mem _ (mem_range.mpr ht)

variable [Fintype α] [Fintype β] (B : ColumnMaps α β V)

/-- Only the sorted column pairs are used, even in self tests. -/
def box (i : ℕ × ℕ) : BipartiteLabels α β V where
  left := if i.1 < i.2 then univ else ∅
  right := univ
  l := B.left i.1
  r := B.right i.2
  l_inj := (B.left_inj _).injOn
  r_inj := (B.right_inj _).injOn
  sep u hu v _ := by
    have h : i.1 < i.2 := by
      by_contra hn
      simp [hn] at hu
    intro he
    have he' := congrArg B.col he
    rw [B.left_col, B.right_col] at he'
    exact h.ne he'

theorem box_left {i : ℕ × ℕ} (hi : i.1 < i.2) : (B.box i).left = univ := by
  simp [box, hi]

theorem box_right (i : ℕ × ℕ) : (B.box i).right = univ := rfl

theorem box_col {i : ℕ × ℕ} {v : V} (hv : v ∈ (B.box i).vertices) :
    B.col v = i.1 ∨ B.col v = i.2 := by
  rcases mem_union.mp hv with hv | hv
  · obtain ⟨u, _, rfl⟩ := mem_image.mp hv
    exact Or.inl (B.left_col i.1 u)
  · obtain ⟨u, _, rfl⟩ := mem_image.mp hv
    exact Or.inr (B.right_col i.2 u)

theorem disjoint (L R : Finset ℕ) (s : ℕ) (e : Bool) :
    ∀ i ∈ indices L R s e, ∀ j ∈ indices L R s e, i ≠ j →
      Disjoint (B.box i).vertices (B.box j).vertices := by
  intro i hi j hj hne
  obtain ⟨_,h₁,h₂⟩ := mem_indices.mp hi
  obtain ⟨_,h₃,h₄⟩ := mem_indices.mp hj
  have hx : i.1 ≠ j.1 := fun hh ↦ hne (Prod.ext hh (by omega))
  obtain ⟨h₅,h₆,h₇⟩ := columns_disjoint h₂ h₄ h₁ h₃ hx
  rw [disjoint_left]
  intro v hv hw
  have ha := B.box_col hv
  have hb := B.box_col hw
  omega

theorem subset (L R : Finset ℕ) {U : Finset V}
    (hl : ∀ a ∈ L, ∀ u, B.left a u ∈ U) (hr : ∀ b ∈ R, ∀ v, B.right b v ∈ U)
    (s : ℕ) (e : Bool) : ∀ i ∈ indices L R s e, (B.box i).vertices ⊆ U := by
  intro i hi v hv
  obtain ⟨⟨ha,hb⟩, _⟩ := mem_indices.mp hi
  rcases mem_union.mp hv with hv | hv
  · obtain ⟨u, _, rfl⟩ := mem_image.mp hv
    exact hl i.1 ha u
  · obtain ⟨u, _, rfl⟩ := mem_image.mp hv
    exact hr i.2 hb u

def fromGraph (L R : Finset ℕ) (s : ℕ) (e : Bool) (G : Graph α β) :
    ColumnTest (ℕ × ℕ) V :=
  BipartiteLabels.columnTest (indices L R s e) B.box (fun _ ↦ G false e)

def test (A : Labeled α β) (L R : Finset ℕ) (e : Bool) (n : ℕ) :=
  B.fromGraph L R (n/A.q) e (A.entry (n % A.q))

theorem test_card (A : Labeled α β) (L R : Finset ℕ) (e : Bool) (n : ℕ) :
    #(B.test A L R e n).indices ≤ #L := indices_card _ _ _ _

/-- For any finite target set, the joint image is controlled by possible
top sums times possible low graphs. It need not equal the number of integers. -/
theorem test_image (A : Labeled α β) (L R : Finset ℕ) (e : Bool) (N : Finset ℕ)
    {K : ℕ} (hK : ∀ n ∈ N, n / A.q < K) :
    #(N.image (B.test A L R e)) ≤ K * #A.graphs := by
  have H : #(N.image (B.test A L R e)) ≤ #(range K ×ˢ A.graphs) := by
    refine card_le_card_of_surjOn (fun p ↦ B.fromGraph L R p.1 e p.2) ?_
    intro g hg
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hg
    exact ⟨(n / A.q, A.entry (n % A.q)),
      mk_mem_product (mem_range.mpr (hK _ hn))
        (entry_mem A (Nat.mod_lt _ A.pos)), rfl⟩
  rwa [card_product, card_range] at H

theorem test_mean (A : Labeled α β) (L R : Finset ℕ) (e : Bool) (n : ℕ) (p : V → ℝ) :
    (B.test A L R e n).productMean p (B.test A L R e n).weight =
      ∑ i ∈ indices L R (n/A.q) e, ∑ u, ∑ v,
        p (B.left i.1 u) * p (B.right i.2 v) * A.entry (n % A.q) false e u v := by
  rw [test, fromGraph, BipartiteLabels.columnTest_mean]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [BipartiteLabels.tableMean, B.box_left (mem_indices.mp hi).2.1, B.box_right]
  rfl

theorem test_raw (A : Labeled α β) (L R : Finset ℕ) (e : Bool) (n : ℕ) (C : Finset V) :
    (B.test A L R e n).raw C =
      ∑ i ∈ indices L R (n/A.q) e, ∑ u, ∑ v,
        if B.left i.1 u ∈ C ∧ B.right i.2 v ∈ C then
          (A.entry (n % A.q) false e u v : ℝ) else 0 := by
  rw [test, fromGraph, BipartiteLabels.columnTest_raw]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [B.box_left (mem_indices.mp hi).2.1, B.box_right]
  rfl

/-- Point weights use exactly the variables appearing in this test. -/
def Encodes (A : Labeled α β) (L R : Finset ℕ) (p : V → ℝ)
    (f g : ℕ → ℝ) : Prop :=
  (∀ a ∈ L, ∀ x ∈ A.left, p (B.left a (A.l x)) = f (x+A.q*a)) ∧
    (∀ b ∈ R, ∀ y ∈ A.right, p (B.right b (A.r y)) = g (y+A.q*b))

omit [Fintype α] [Fintype β] in
theorem encodes_rounding {A : Labeled α β} {L R : Finset ℕ} {p : V → ℝ}
    {f g : ℕ → ℝ} (H : B.Encodes A L R p f g) {a b x y : ℕ}
    (ha : a ∈ L) (hb : b ∈ R) (hx : x ∈ A.left) (hy : y ∈ A.right) :
    p (B.left a (A.l x)) * p (B.right b (A.r y)) = f (x+A.q*a) * g (y+A.q*b) := by
  rw [H.1 a ha x hx, H.2 b hb y hy]

variable {B}
theorem Encodes.component {A : Labeled α β} {L R : Finset ℕ} {p : V → ℝ}
    {f g : ℕ → ℝ} (H : B.Encodes A L R p f g) {a b : ℕ}
    (ha : a ∈ L) (hb : b ∈ R) (t : ℕ) (e : Bool) :
    (∑ u, ∑ v, p (B.left a u) * p (B.right b v) * A.entry t false e u v) =
      A.component t e a b f g := by
  rw [A.weighted_entries t false e (fun u v ↦ p (B.left a u) * p (B.right b v))]
  refine sum_congr rfl fun r hr ↦ ?_
  have hp := (Block.mem_pairs.mp hr).1
  exact B.encodes_rounding H ha hb hp.1 hp.2

def selected (C : Finset V) (v : V) : ℝ := if v ∈ C then 1 else 0

theorem raw_selected (B : ColumnMaps α β V) (A : Labeled α β) (L R : Finset ℕ)
    (C : Finset V) (n : ℕ) (e : Bool) :
    (B.test A L R e n).raw C = (B.test A L R e n).productMean
      (selected C) (B.test A L R e n).weight := by
  rw [test_raw, test_mean]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
  by_cases hu : B.left i.1 u ∈ C <;> by_cases hv : B.right i.2 v ∈ C <;> simp [selected, hu, hv]

end ColumnMaps
end Erdos66.Digit
end
end

/- DigitsOrientation -/
section
/-! Restoring order and separating the single equal-column test. -/


open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit

def selfIndices (L : Finset ℕ) (s : ℕ) :=
  ((univ : Finset Bool) ×ˢ L).filter (fun p ↦ p.2+p.2+p.1.toNat = s)

theorem mem_selfIndices {L : Finset ℕ} {s : ℕ} {p : Bool × ℕ} :
    p ∈ selfIndices L s ↔ p.2 ∈ L ∧ p.2+p.2+p.1.toNat = s := by
  simp [selfIndices]

theorem selfIndices_card (L : Finset ℕ) (s : ℕ) : #(selfIndices L s) ≤ 1 := by
  rw [card_le_one]
  intro p hp p' hp'
  have H := self_unique (mem_selfIndices.mp hp).2 (mem_selfIndices.mp hp').2
  exact Prod.ext H.2 H.1

namespace Block

def orderedPart (A : Block) (L R : Finset ℕ) (n : ℕ) (e : Bool) (f g : ℕ → ℝ) :=
  ∑ i ∈ indices L R (n/A.q) e, A.component (n % A.q) e i.1 i.2 f g

def equalPart (A : Block) (L : Finset ℕ) (n : ℕ) (f g : ℕ → ℝ) :=
  ∑ p ∈ selfIndices L (n/A.q), A.component (n % A.q) p.1 p.2 p.2 f g

def term (A : Block) (n : ℕ) (e : Bool) (a b : ℕ) (f g : ℕ → ℝ) :=
  if a+b+e.toNat = n/A.q then A.component (n % A.q) e a b f g else 0

theorem conv_terms (A : Block) (L R : Finset ℕ) (f g : ℕ → ℝ) (n : ℕ) :
    conv (masked A.q A.left L f) (masked A.q A.right R g) n =
      ∑ e, ∑ a ∈ L, ∑ b ∈ R, A.term n e a b f g := by
  have H := A.conv_carries L R f g (Nat.mod_lt n A.pos) (n/A.q)
  rw [Nat.mod_add_div] at H
  rw [H, sum_comm (s := (univ : Finset Bool))]
  simp_rw [sum_comm (s := (univ : Finset Bool)) (t := R)]
  rfl

theorem ordered_terms (A : Block) (L R : Finset ℕ) (n : ℕ) (e : Bool) (f g : ℕ → ℝ) :
    A.orderedPart L R n e f g =
      ∑ a ∈ L, ∑ b ∈ R, if a < b then A.term n e a b f g else 0 := by
  rw [orderedPart, indices, sum_filter, sum_product]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  by_cases h : a < b <;> simp [h, term]

theorem equal_terms (A : Block) (L : Finset ℕ) (n : ℕ) (f g : ℕ → ℝ) :
    A.equalPart L n f g = ∑ e, ∑ a ∈ L, ∑ b ∈ L,
      if a = b then A.term n e a b f g else 0 := by
  rw [equalPart, selfIndices, sum_filter, sum_product]
  refine sum_congr rfl fun e _ ↦ sum_congr rfl fun a ha ↦ ?_
  simp [ha, term]

theorem term_nonneg (A : Block) (n : ℕ) (e : Bool) (a b : ℕ) {f g : ℕ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) : 0 ≤ A.term n e a b f g := by
  unfold term
  split
  · exact sum_nonneg fun p _ ↦ mul_nonneg (hf _) (hg _)
  · exact le_rfl

theorem orderedPart_le (A : Block) (L R : Finset ℕ) (n : ℕ) (e : Bool) {f g : ℕ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    A.orderedPart L R n e f g ≤ conv (masked A.q A.left L f) (masked A.q A.right R g) n := by
  rw [conv_terms, ordered_terms]
  refine le_trans ?_ (single_le_sum (f := fun z ↦ ∑ a ∈ L, ∑ b ∈ R, A.term n z a b f g)
    (fun z _ ↦ sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ A.term_nonneg n z a b hf hg)
    (mem_univ e))
  exact sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ by
    split
    · exact le_rfl
    · exact A.term_nonneg n e a b hf hg

theorem conv_cross (A : Block) (L R : Finset ℕ) (f g : ℕ → ℝ) (n : ℕ)
    (h : ∀ a ∈ L, ∀ b ∈ R, a < b) :
    conv (masked A.q A.left L f) (masked A.q A.right R g) n =
      ∑ e, A.orderedPart L R n e f g := by
  rw [conv_terms]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [ordered_terms]
  exact sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ (ite_eq_left (h a ha b hb)).symm

theorem component_comm {A : Block} (hA : A.left = A.right) (t : ℕ) (e : Bool)
    (a b : ℕ) (f : ℕ → ℝ) :
    A.component t e a b f f = A.component t e b a f f := by
  have H (p : ℕ × ℕ) (hp : p ∈ A.pairs t false e) : p.swap ∈ A.pairs t false e := by
    rw [mem_pairs, hA] at hp ⊢
    exact ⟨⟨hp.1.2,hp.1.1⟩, by rw [Prod.fst_swap, Prod.snd_swap, Nat.add_comm p.2]; exact hp.2⟩
  refine sum_bij' (fun p _ ↦ p.swap) (fun p _ ↦ p.swap) H H (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
  exact fun _ _ ↦ mul_comm _ _

theorem term_comm {A : Block} (hA : A.left = A.right) (n : ℕ) (e : Bool)
    (a b : ℕ) (f : ℕ → ℝ) :
    A.term n e a b f f = A.term n e b a f f := by
  rw [term, term, Nat.add_comm a b, component_comm hA _ _ a b]

theorem conv_self {A : Block} (hA : A.left = A.right) (L : Finset ℕ) (f : ℕ → ℝ) (n : ℕ) :
    conv (masked A.q A.left L f) (masked A.q A.right L f) n =
      2 * (∑ e, A.orderedPart L L n e f f) + A.equalPart L n f f := by
  have H (e : Bool) :
      (∑ a ∈ L, ∑ b ∈ L, if b < a then A.term n e a b f f else 0) =
        A.orderedPart L L n e f f := by
    rw [sum_comm, ordered_terms]
    exact sum_congr rfl fun b _ ↦ sum_congr rfl fun a _ ↦ by rw [term_comm hA _ _ a b]
  rw [conv_terms, equal_terms, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [two_mul]
  conv_rhs =>
    lhs
    lhs
    rw [← H e]
  rw [ordered_terms, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  rcases lt_trichotomy b a with h | h | h
  · simp [h, not_lt.mpr h.le, h.ne']
  · simp [h]
  · simp [h, not_lt.mpr h.le, h.ne]

end Block

namespace ColumnMaps

variable {α β V : Type*} [Fintype α] [Fintype β]
variable {A : Labeled α β} {B : ColumnMaps α β V} {L R : Finset ℕ}
    {p : V → ℝ} {f g : ℕ → ℝ} {C : Finset V}

theorem Encodes.productMean (h : B.Encodes A L R p f g) (n : ℕ) (e : Bool) :
    (B.test A L R e n).productMean p (B.test A L R e n).weight =
      A.orderedPart L R n e f g := by
  rw [B.test_mean]
  refine sum_congr rfl fun i hi ↦ ?_
  exact h.component (mem_indices.mp hi).1.1 (mem_indices.mp hi).1.2 _ _

theorem Encodes.raw (h : B.Encodes A L R (selected C) f g) (n : ℕ) (e : Bool) :
    (B.test A L R e n).raw C = A.orderedPart L R n e f g := by
  rw [B.raw_selected, h.productMean]

theorem Encodes.cross (h : B.Encodes A L R p f g)
    (ho : ∀ a ∈ L, ∀ b ∈ R, a < b) (n : ℕ) :
    conv (masked A.q A.left L f) (masked A.q A.right R g) n =
      ∑ e, (B.test A L R e n).productMean p (B.test A L R e n).weight := by
  rw [A.conv_cross L R f g n ho]
  exact sum_congr rfl fun e _ ↦ (h.productMean n e).symm

theorem Encodes.self (h : B.Encodes A L L p f f)
    (hA : A.left = A.right) (n : ℕ) :
    conv (masked A.q A.left L f) (masked A.q A.right L f) n =
      2 * (∑ e, (B.test A L L e n).productMean p (B.test A L L e n).weight) +
        A.equalPart L n f f := by
  rw [Block.conv_self hA]
  simp_rw [h.productMean]

end ColumnMaps
end Erdos66.Digit
end
end

/- DigitsBounds -/
section
/-! Weighted mass estimates for a fixed carry. The comparison column has
the same top digits on both sides but accepts either output carry. This
bounds an arbitrary subset of the low representations, even when the
opposite carry would cross a stage endpoint. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

def mass {α β : Type*} [Fintype α] [Fintype β] (p : α → ℝ) (p' : β → ℝ)
    (m : α → β → ℕ) := ∑ x, ∑ y, p x * p' y * m x y

theorem mass_le {α β : Type*} [Fintype α] [Fintype β] {p : α → ℝ} {p' : β → ℝ}
    {m : α → β → ℕ} {w U H : ℝ} (hw : 0 < w) (hh : 0 ≤ H)
    (hm : ((∑ x, ∑ y, m x y : ℕ) : ℝ) ≤ U*w)
    (h : ∀ x y, 0 < m x y → w * (p x * p' y) ≤ H) :
    mass p p' m ≤ U * H := by
  apply (mul_le_mul_iff_right₀ hw).mp
  calc
    _ ≤ ((∑ x, ∑ y, m x y : ℕ) : ℝ) * H := by
      simp only [mass, Nat.cast_sum, sum_mul, mul_sum]
      refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ ?_
      by_cases hz : 0 < m x y
      · rw [← mul_assoc, mul_comm (m x y : ℝ)]
        exact mul_le_mul_of_nonneg_right (h x y hz) (Nat.cast_nonneg _)
      · simp [Nat.eq_zero_of_not_pos hz]
    _ ≤ U*w*H := mul_le_mul_of_nonneg_right hm hh
    _ = _ := by ring

namespace Block

def idealColumn (A : Block) (c : ℝ) (t a b : ℕ) :=
  ∑ z, (full A.q A.pos).component t z a b (weight c) (weight c)

theorem idealColumn_nonneg (A : Block) (c : ℝ) (t a b : ℕ) : 0 ≤ A.idealColumn c t a b :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _)

theorem rate_compare_ideal {A : Block} {c η : ℝ} {t a b k d d' x y : ℕ}
    (hc : 0 < c) (hk : 2 ≤ k) (hη : 0 ≤ η) (he : 2 ≤ η*k)
    (hka : k ≤ a) (hkb : k ≤ b) (ht : t < A.q)
    (hd : d ∣ A.q) (hd' : d' ∣ A.q) (hx : x < A.q) (hy : y < A.q) :
    (A.q : ℝ) * (rate c d (x+A.q*a) * rate c d' (y+A.q*b)) ≤
      (1+η)^2 * A.idealColumn c t a b := by
  let F := full A.q A.pos
  have hcyc : ((F.cyclic t false : ℕ) : ℝ) = A.q := by
    rw [cyclic_full A.pos ht]
  rw [← hcyc, cyclic, Nat.cast_sum, sum_mul, idealColumn, mul_sum]
  refine sum_le_sum fun z _ ↦ ?_
  rw [← nsmul_eq_mul, ← sum_const, component, mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨hx',hy'⟩ := (mem_pairs.mp hp).1
  have h₁ := weight_close hc hη A.pos hk he hka hka (Nat.le_succ _) (Nat.le_succ _)
    ((in_column hx a).round hd) (in_column (mem_range.mp hx') a)
  have h₂ := weight_close hc hη A.pos hk he hkb hkb (Nat.le_succ _) (Nat.le_succ _)
    ((in_column hy b).round hd') (in_column (mem_range.mp hy') b)
  refine (mul_le_mul h₁ h₂ (weight_nonneg _ _) (mul_nonneg (by linarith)
    (weight_nonneg _ _))).trans_eq ?_
  change _ = (1+η)^2 * (weight c (p.1 + A.q*a) * weight c (p.2 + A.q*b))
  ring

theorem shifted_indices {L R : Finset ℕ} {s : ℕ} (e z : Bool) :
    indices L R s e ⊆ indices L R (s-e.toNat+z.toNat) z := by
  intro i hi
  obtain ⟨hp, hl, hs⟩ := mem_indices.mp hi
  exact mem_indices.mpr ⟨hp, hl, by omega⟩

/-- The comparison with the two possible lower sums costs only two
ideal convolutions, at n and possibly n ± q. -/
theorem idealColumns_le (A : Block) (L R : Finset ℕ) {c : ℝ} (hc : 0 < c)
    (n : ℕ) (e : Bool) :
    (∑ i ∈ indices L R (n/A.q) e, A.idealColumn c (n % A.q) i.1 i.2) ≤
      2 * (c * log (((n+A.q : ℕ):ℝ)+2)) := by
  let F := full A.q A.pos
  let t := n % A.q
  let s := n / A.q
  have ht : t < A.q := Nat.mod_lt _ A.pos
  unfold idealColumn
  rw [sum_comm]
  have H (z : Bool) :
      (∑ i ∈ indices L R s e, F.component t z i.1 i.2 (weight c) (weight c)) ≤
        c * log (((n+A.q : ℕ):ℝ)+2) := by
    let s' := s-e.toNat+z.toNat
    let n' := t+A.q*s'
    have hq : n' ≤ n+A.q := by
      have hz := bit_bound z
      have hle : s' ≤ s+1 := Nat.add_le_add (Nat.sub_le _ _) hz
      have h₁ := Nat.mul_le_mul_left A.q hle
      rw [Nat.mul_succ] at h₁
      have h₂ : t+A.q*s = n := Nat.mod_add_div _ _
      unfold n'
      omega
    calc
      _ ≤ ∑ i ∈ indices L R s' z, F.component t z i.1 i.2 (weight c) (weight c) :=
        sum_le_sum_of_subset_of_nonneg (shifted_indices e z)
          (fun _ _ _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _))
      _ = F.orderedPart L R n' z (weight c) (weight c) := by
        change _ = ∑ i ∈ indices L R ((t+A.q*s')/A.q) z,
          F.component ((t+A.q*s') % A.q) z i.1 i.2 (weight c) (weight c)
        rw [pack_mod ht, pack_div ht]
      _ ≤ _ := by
        refine (F.orderedPart_le L R n' z (weight_nonneg c) (weight_nonneg c)).trans ?_
        refine (ideal_masked_upper hc A.q L R n').trans ?_
        exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
          (add_le_add_left (Nat.cast_le.mpr hq) 2)) hc.le
  rw [Fintype.sum_bool, two_mul]
  exact add_le_add (H true) (H false)

end Block

namespace ColumnMaps

variable {α β V : Type*} [Fintype α] [Fintype β]
variable {A : Labeled α β} {B : ColumnMaps α β V} {L R : Finset ℕ}
    {p : V → ℝ} {c ρ σ l u U η : ℝ} {k d d' n : ℕ} {e : Bool}

def Supported (A : Labeled α β) (n : ℕ) (e : Bool) (m : α → β → ℕ) (U : ℝ) : Prop :=
  (∀ x y, 0 < m x y → 0 < A.entry (n % A.q) false e x y) ∧
    ((∑ x, ∑ y, m x y : ℕ) : ℝ) ≤ U*A.mean

theorem Supported.nonneg {m : α → β → ℕ} (hm : Supported A n e m U)
    (hA : 0 < A.mean) : 0 ≤ U :=
  nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hm.2) hA

theorem Encodes.mass_bound
    (hp : B.Encodes A L R p (sample c d ρ) (sample c d' σ))
    (hA : A.toBlock.Flat ρ σ l u) {m : α → β → ℕ}
    (hm : Supported A n e m U) {i : ℕ × ℕ} (hi : i ∈ indices L R (n/A.q) e)
    {H : ℝ} (hH : 0 ≤ H)
    (hterm : ∀ x < A.q, ∀ y < A.q, x+y = n % A.q + A.q*e.toNat →
      (A.q : ℝ) * (rate c d (x+A.q*i.1) * rate c d' (y+A.q*i.2)) ≤ H) :
    (B.box i).tableMean p m ≤ U*H := by
  obtain ⟨⟨hL,hR⟩, hlt, _⟩ := mem_indices.mp hi
  rw [BipartiteLabels.tableMean, B.box_left hlt, B.box_right]
  have hmean : 0 < A.mean := by
    rw [hA.mean_eq]
    exact mul_pos (Nat.cast_pos.mpr A.pos) (mul_pos hA.left_pos hA.right_pos)
  refine mass_le (p := fun x ↦ p (B.left i.1 x)) (p' := fun y ↦ p (B.right i.2 y))
    hmean hH hm.2 ?_
  intro x y hxy
  obtain ⟨⟨a,b⟩, hpair, rfl, rfl⟩ := Labeled.entry_pos.mp (hm.1 x y hxy)
  obtain ⟨⟨ha,hb⟩, hs⟩ := Block.mem_pairs.mp hpair
  rw [B.encodes_rounding hp hL hR ha hb, hA.mean_eq]
  simp only [Bool.toNat_false, Nat.add_zero] at hs
  refine le_trans (le_of_eq ?_) (hterm _ (A.left_lt _ ha) _ (A.right_lt _ hb) hs)
  have hρ := hA.left_pos
  have hσ := hA.right_pos
  unfold sample
  field_simp

theorem Encodes.total_bound
    (hp : B.Encodes A L R p (sample c d ρ) (sample c d' σ))
    (hA : A.toBlock.Flat ρ σ l u) (hc : 0 < c) (hk : 2 ≤ k)
    (hη : 0 ≤ η) (he : 2 ≤ η*k) (hL : ∀ a ∈ L, k ≤ a) (hR : ∀ b ∈ R, k ≤ b)
    (hd : d ∣ A.q) (hd' : d' ∣ A.q) {m : α → β → ℕ}
    (hm : Supported A n e m U) :
    (∑ i ∈ indices L R (n/A.q) e, (B.box i).tableMean p m) ≤
      U * ((1+η)^2 * (2 * (c * log (((n+A.q : ℕ) : ℝ)+2)))) := by
  have hmean : 0 < A.mean := by
    rw [hA.mean_eq]
    exact mul_pos (Nat.cast_pos.mpr A.pos) (mul_pos hA.left_pos hA.right_pos)
  have hnonneg := hm.nonneg hmean
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (A.idealColumns_le L R hc n e) (sq_nonneg _)) hnonneg)
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  have hi' := (mem_indices.mp hi).1
  refine hp.mass_bound hA hm hi (mul_nonneg (sq_nonneg _) (A.idealColumn_nonneg _ _ _ _)) ?_
  intro _ hx _ hy _
  exact Block.rate_compare_ideal (A := A.toBlock) hc hk hη he (hL _ hi'.1)
    (hR _ hi'.2) (Nat.mod_lt _ A.pos) hd hd' hx hy

theorem Encodes.small_bound
    (hp : B.Encodes A L R p (sample c d ρ) (sample c d' σ))
    (hA : A.toBlock.Flat ρ σ l u) (hc : 0 < c) (hk : 0 < k)
    (hL : ∀ a ∈ L, k ≤ a) (hR : ∀ b ∈ R, k ≤ b) (hd : d ∣ A.q) (hd' : d' ∣ A.q)
    {m : α → β → ℕ} (hm : Supported A n e m U)
    {i : ℕ × ℕ} (hi : i ∈ indices L R (n/A.q) e) :
    (B.box i).tableMean p m ≤ cap c U k n := by
  have hlog := cap_nonneg hc.le (show (0:ℝ) ≤ 1 by norm_num) k n
  unfold cap at hlog ⊢
  rw [one_mul] at hlog
  refine hp.mass_bound hA hm hi hlog ?_
  intro x hx y hy hs
  obtain ⟨⟨ha,hb⟩, _, heq⟩ := mem_indices.mp hi
  have hsum : (x+A.q*i.1) + (y+A.q*i.2) = n := by
    calc
      _ = x+y + A.q*(i.1+i.2) := by ring
      _ = n % A.q + A.q*(i.1+i.2+e.toNat) := by rw [hs]; ring
      _ = n := by rw [heq, Nat.mod_add_div]
  have hx' := ((in_column hx i.1).round hd).lower (hL _ ha)
  have hy' := ((in_column hy i.2).round hd').lower (hR _ hb)
  rw [mul_comm, ← le_div_iff₀ (by exact_mod_cast A.pos : (0:ℝ) < A.q)]
  exact weight_pair_small hc A.pos hk hx' hy'
    ((Nat.mul_div_le _ _).trans (by omega)) ((Nat.mul_div_le _ _).trans (by omega))

end ColumnMaps
end Erdos66.Digit
end
end

/- DigitsValid -/
section
/-! Carry-resolved mean, heavy-edge and conditional degree estimates for
the bipartite test on unequal columns. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

variable {α β V : Type*} [Fintype α] [Fintype β]
variable {A : Labeled α β} {B : ColumnMaps α β V} {L R : Finset ℕ}
    {p : V → ℝ} {c ρ σ ε η U W D₁ D₂ P₁ P₂ : ℝ} {k d d' n z r : ℕ} {e : Bool}

namespace Labeled

structure Degree (A : Labeled α β) (D₁ D₂ : ℝ) : Prop where
  left : ∀ u, A.LocalBound (fun x _ ↦ x = u) D₁
  right : ∀ v, A.LocalBound (fun _ y ↦ y = v) D₂

theorem Degree.left_sum (h : A.Degree D₁ D₂) {t : ℕ} (ht : t < A.q)
    (b e : Bool) (u : α) :
    ((∑ v, A.entry t b e u v : ℕ) : ℝ) ≤ D₁ := by
  have H := (Nat.cast_le (α := ℝ) |>.mpr
    (A.rowTally_tally (fun x _ ↦ x = u) t b e)).trans (h.left u _ ht b)
  rw [rowTally, sum_comm] at H
  simpa using H

theorem Degree.right_sum (h : A.Degree D₁ D₂) {t : ℕ} (ht : t < A.q)
    (b e : Bool) (v : β) :
    ((∑ u, A.entry t b e u v : ℕ) : ℝ) ≤ D₂ := by
  have H := (Nat.cast_le (α := ℝ) |>.mpr
    (A.rowTally_tally (fun _ y ↦ y = v) t b e)).trans (h.right v _ ht b)
  simpa [rowTally] using H

theorem Profile.supported (h : A.Profile ε z r) (n : ℕ) (e : Bool) :
    ColumnMaps.Supported A n e (A.entry (n % A.q) false e) ((1+ε)^z) := by
  refine ⟨fun _ _ h ↦ h, ?_⟩
  rw [A.sum_entries]
  refine le_trans ?_ (h.flat _ (Nat.mod_lt n A.pos) false).2
  rw [Nat.cast_le, Block.cyclic, Fintype.sum_bool]
  cases e <;> omega

theorem Profile.heavySupported (h : A.Profile ε z r) (n : ℕ) (e : Bool) :
    ColumnMaps.Supported A n e (fun x y ↦ repeated (A.entry (n % A.q) false e x y))
      (z * ε * (1+ε)^z) := by
  constructor
  · intro x y hxy
    simp only [repeated] at hxy
    split at hxy <;> omega
  · rw [mul_assoc ((z:ℝ)*ε)]
    refine le_trans ?_ (h.repeats _ (Nat.mod_lt n A.pos) false)
    rw [Nat.cast_le, heavy, Fintype.sum_bool]
    change A.heavyRow _ _ _ ≤ _
    cases e <;> omega

end Labeled

theorem row_expectation {p : α → ℝ} {m : α → ℕ}
    (hP : 0 ≤ P₁) (hp : ∀ u, p u ≤ P₁) (hm : ((∑ u, m u : ℕ) : ℝ) ≤ D₁) :
    (∑ u, p u * m u) ≤ P₁*D₁ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hP)
  rw [Nat.cast_sum, mul_sum]
  exact sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right (hp u) (Nat.cast_nonneg _)

namespace ColumnMaps

structure Bounded (B : ColumnMaps α β V) (L R : Finset ℕ) (S : Finset V)
    (p : V → ℝ) (P₁ P₂ : ℝ) : Prop where
  nonneg : ∀ v ∈ S, 0 ≤ p v
  mem_left : ∀ a ∈ L, ∀ u, B.left a u ∈ S
  mem_right : ∀ b ∈ R, ∀ v, B.right b v ∈ S
  left_nonneg : 0 ≤ P₁
  right_nonneg : 0 ≤ P₂
  left : ∀ a ∈ L, ∀ u, p (B.left a u) ≤ P₁
  right : ∀ b ∈ R, ∀ v, p (B.right b v) ≤ P₂

theorem test_valid {S : Finset V} {G M H T D : ℝ}
    (hp : B.Encodes A L R p (sample c d ρ) (sample c d' σ))
    (hb : B.Bounded L R S p P₁ P₂) (ha : A.Profile ε z r) (hg : A.Degree D₁ D₂)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hmean : A.mean = A.q * (ρ*σ)) (hc : 0 < c) (hk : 2 ≤ k)
    (hη : 0 ≤ η) (he : 2 ≤ η*k) (hL : ∀ a ∈ L, k ≤ a) (hR : ∀ b ∈ R, k ≤ b)
    (hd : d ∣ A.q) (hd' : d' ∣ A.q)
    (hG : (((2^16)^z : ℕ) : ℝ) ≤ G)
    (hm : (1+ε)^z * ((1+η)^2 * (2 * (c * log (((n+A.q : ℕ) : ℝ)+2)))) ≤ M)
    (hh : (z * ε * (1+ε)^z) * ((1+η)^2 * (2 * (c * log (((n+A.q : ℕ) : ℝ)+2)))) ≤ H)
    (hs : cap c ((1+ε)^z) k n ≤ exp (-T))
    (hl : P₂*D₁ ≤ exp (-T)) (hr : P₁*D₂ ≤ exp (-T))
    (hD : 3 * M * exp (-T) ≤ exp (-D)) (e : Bool) :
    (B.test A L R e n).Valid S p (fun i ↦ (B.box i).vertices) G M H T D := by
  have hA := ha.flatBlock hε hε' hρ hσ hmean
  have ht := Nat.mod_lt n A.pos
  have hsupp := ha.supported n e
  refine BipartiteLabels.columnTest_valid _ B.box (fun _ ↦ A.entry (n % A.q) false e)
    hb.nonneg (B.subset L R hb.mem_left hb.mem_right _ _) (B.disjoint _ _ _ _) ?_
    ((hp.total_bound hA hc hk hη he hL hR hd hd' hsupp).trans hm)
    ((hp.total_bound hA hc hk hη he hL hR hd hd' (ha.heavySupported n e)).trans hh)
    (fun _ hi ↦ (hp.small_bound hA hc (by omega) hL hR hd hd' hsupp hi).trans hs) ?_ ?_ hD
  · intro i _ u _ v _
    exact (Nat.cast_le.mpr (ha.edge _ ht _ _ _ _)).trans hG
  · intro i hi u _
    rw [B.box_right]
    exact (row_expectation hb.right_nonneg (hb.right _ (mem_indices.mp hi).1.2)
      (hg.left_sum ht false e u)).trans hl
  · intro i hi v _
    rw [B.box_left (mem_indices.mp hi).2.1]
    exact (row_expectation hb.left_nonneg (hb.left _ (mem_indices.mp hi).1.1)
      (hg.right_sum ht false e v)).trans hr

end ColumnMaps
end Erdos66.Digit
end
end

/- DigitsRelabel -/
section
/-! Packing product labels preserves every multiplicity, record bound
and restricted tally. -/


open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit.Labeled

variable {α β γ δ : Type*}

def relabel (A : Labeled α β) (φ : α ≃ γ) (ψ : β ≃ δ) : Labeled γ δ where
  toBlock := A.toBlock
  l := φ ∘ A.l
  r := ψ ∘ A.r

theorem relabel_entry (A : Labeled α β) (φ : α ≃ γ) (ψ : β ≃ δ)
    (t : ℕ) (h e : Bool) (u : γ) (v : δ) :
    (A.relabel φ ψ).entry t h e u v = A.entry t h e (φ.symm u) (ψ.symm v) := by
  rw [entry_eq, entry_eq]
  simp only [relabel, Function.comp_apply, Prod.mk.injEq, Equiv.eq_symm_apply]

theorem relabel_graphs (A : Labeled α β) (φ : α ≃ γ) (ψ : β ≃ δ) :
    #(A.relabel φ ψ).graphs ≤ #A.graphs := by
  refine card_le_card_of_surjOn
    (fun g h e u v ↦ g h e (φ.symm u) (ψ.symm v)) ?_
  intro g hg
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hg
  refine ⟨A.entry t, mem_image_of_mem _ ht, ?_⟩
  funext h e u v
  exact (A.relabel_entry φ ψ t h e u v).symm

variable [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
variable {A : Labeled α β} {B : Labeled γ δ}
    {P : α → β → Prop} {Q : γ → δ → Prop}
    {D₁ D₂ D₃ D₄ ε : ℝ} {n r : ℕ}

theorem relabel_heavy (A : Labeled α β) (φ : α ≃ γ) (ψ : β ≃ δ) (t : ℕ) (h : Bool) :
    (A.relabel φ ψ).heavy t h = A.heavy t h := by
  refine sum_congr rfl fun e _ ↦ ?_
  unfold heavyRow
  rw [← φ.sum_comp]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← ψ.sum_comp]
  exact sum_congr rfl fun v _ ↦ by rw [relabel_entry, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem Profile.relabel (ha : A.Profile ε n r) (φ : α ≃ γ) (ψ : β ≃ δ) :
    (A.relabel φ ψ).Profile ε n r where
  det := by
    intro t ht h e e' u v h₁ h₂
    rw [relabel_entry] at h₁ h₂
    exact ha.det t ht h e e' _ _ h₁ h₂
  edge := by
    intro t ht h e u v
    rw [relabel_entry]
    exact ha.edge t ht h e _ _
  records := (A.relabel_graphs φ ψ).trans ha.records
  flat := ha.flat
  repeats t ht h := by
    rw [relabel_heavy]
    exact ha.repeats t ht h

theorem LocalBound.of_imp (ha : A.LocalBound P D₁) {P' : α → β → Prop}
    (h : ∀ u v, P' u v → P u v) : A.LocalBound P' D₁ := by
  intro t ht b
  refine le_trans ?_ (ha _ ht b)
  rw [Nat.cast_le]
  refine sum_le_sum fun e _ ↦ ?_
  rw [rowTally_card, rowTally_card]
  exact card_le_card fun _ hx ↦ mem_filter.mpr
    ⟨(mem_filter.mp hx).1, h _ _ (mem_filter.mp hx).2⟩

theorem LocalBound.relabel (ha : A.LocalBound P D₁) (φ : α ≃ γ) (ψ : β ≃ δ)
    (h : ∀ u v, Q (φ u) (ψ v) → P u v) : (A.relabel φ ψ).LocalBound Q D₁ := by
  intro t ht b
  refine le_trans ?_ (ha _ ht b)
  rw [Nat.cast_le]
  refine sum_le_sum fun e _ ↦ ?_
  rw [rowTally_card, rowTally_card]
  exact card_le_card fun _ hx ↦ mem_filter.mpr
    ⟨(mem_filter.mp hx).1, h _ _ (mem_filter.mp hx).2⟩

theorem Degree.relabel (ha : A.Degree D₁ D₂) (φ : α ≃ γ) (ψ : β ≃ δ) :
    (A.relabel φ ψ).Degree D₁ D₂ where
  left u := (ha.left (φ.symm u)).relabel φ ψ
    (fun _ _ h ↦ φ.eq_symm_apply.mpr h)
  right v := (ha.right (ψ.symm v)).relabel φ ψ
    (fun _ _ h ↦ ψ.eq_symm_apply.mpr h)

theorem Degree.join (ha : A.Degree D₁ D₂) (hb : B.Degree D₃ D₄) :
    (A.join B).Degree (D₁*D₃) (D₂*D₄) where
  left u := ((ha.left u.1).join (hb.left u.2)).of_imp (fun _ _ h ↦ Prod.ext_iff.mp h)
  right v := ((ha.right v.1).join (hb.right v.2)).of_imp (fun _ _ h ↦ Prod.ext_iff.mp h)

theorem LocalBound.join_eq {A : Labeled α α} {B : Labeled γ γ}
    (ha : A.LocalBound Eq D₁) (hb : B.LocalBound Eq D₂) :
    (A.join B).LocalBound Eq (D₁*D₂) :=
  (ha.join hb).of_imp fun _ _ h ↦ Prod.ext_iff.mp h

end Erdos66.Digit.Labeled
end
end

/- RecordTail -/
section
/-! Deviation simultaneously for all columns reconstructed from all records.
    The union is over distinct tests. No independence between tests is used. -/


noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66
variable {I V W : Type*}

theorem eventMass_image {Ω : Type*} {s : Finset Ω} {w : Ω → ℝ} (hw : ∀ x ∈ s, 0 ≤ w x)
    {A : Finset I} {T : I → W} {E : W → Ω → Prop} {P : ℝ}
    (h : ∀ i ∈ A, eventMass s w (E (T i)) ≤ P) :
    eventMass s w (fun x ↦ ∃ i ∈ A, E (T i) x) ≤ ((A.image T).card : ℝ) * P := by
  refine le_trans (eventMass_mono hw (fun _ _ hx ↦ ?_))
    ((eventMass_union_bound hw (A.image T) E).trans ?_)
  · obtain ⟨i,hi,hi'⟩ := hx
    exact ⟨T i,mem_image_of_mem T hi,hi'⟩
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro t ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  exact h i hi

namespace ColumnTest
variable {U : Finset V} {p : V → ℝ} {T : ColumnTest I V}
    {B M H R D : ℝ} {S : I → Finset V}

def allowance (B D z y : ℝ) (k t : ℕ) :=
  (k : ℝ) * (↑(2 * (t+1)^2 : ℕ) * B) + z + y + B * exp (-D)

def failure (B M R D N a u z y : ℝ) (k t : ℕ) :=
  exp (-(k : ℝ) * D) + N * (3 * exp (-(↑(t+1 : ℕ) : ℝ) * R)) +
    (2 * exp (a^2*M-a*z) + exp ((1-u)*(y/B)))

theorem Valid.deviation (h : T.Valid U p S B M H R D) (hB : 0 < B)
    (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) {a u z y N : ℝ}
    (hN : (T.indices.card : ℝ) ≤ N)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hu : 0 ≤ u) (hy : exp u * H ≤ y) (k t : ℕ) :
    eventMass U.powerset (bernoulliWeight U p) (fun C ↦
      allowance B D z y k t < |T.raw C - T.productMean p T.weight|) ≤
      failure B M R D N a u z y k t := by
  let E := fun C ↦ (k : ℝ) * (↑(2 * (t+1)^2 : ℕ) * B) < T.raw C - T.truncated C
  let F := fun C ↦ z+y+B*exp (-D) ≤ |T.truncated C - T.productMean p T.weight|
  have hw := (bernoulli_law U p hp).nonneg
  apply le_trans _ ((eventMass_or hw (E := E) (F := F)).trans ?_)
  · apply eventMass_mono hw
    intro C _ hC
    by_contra! hno
    have h₁ := le_of_not_gt (show ¬ E C from hno.1)
    have h₂ := abs_lt.mp (lt_of_not_ge (show ¬ F C from hno.2))
    apply (not_le_of_gt hC)
    rw [abs_le, allowance]
    constructor <;> linarith only [h₁,h₂.1,h₂.2,h.truncated_le_raw C,
      (show 0 ≤ (k : ℝ) * (↑(2 * (t+1)^2 : ℕ) * B) by positivity)]
  · exact add_le_add ((h.raw_loss hB.le hp k t).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hN (by positivity))))
        (h.truncated_tail hB hp ha hu hy)

theorem all_records {A : Finset W} {T : W → ColumnTest I V}
    (hB : 0 < B) (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) {a u z y N K : ℝ}
    (h : ∀ i ∈ A, ∃ S, (T i).Valid U p S B M H R D)
    (hN : ∀ i ∈ A, ((T i).indices.card : ℝ) ≤ N) (hN0 : 0 ≤ N)
    (hK : ((A.image T).card : ℝ) ≤ K)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hu : 0 ≤ u) (hy : exp u * H ≤ y) (k t : ℕ) :
    eventMass U.powerset (bernoulliWeight U p) (fun C ↦ ∃ i ∈ A,
      allowance B D z y k t < |(T i).raw C - (T i).productMean p (T i).weight|) ≤
      K * failure B M R D N a u z y k t := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hK (by unfold failure; positivity))
  apply eventMass_image (bernoulli_law U p hp).nonneg (A := A) (T := T)
    (E := fun T C ↦ allowance B D z y k t < |T.raw C - T.productMean p T.weight|)
  intro i hi
  obtain ⟨S,hS⟩ := h i hi
  exact hS.deviation hB hp (hN i hi) ha hu hy k t

end ColumnTest
end Erdos66
end
end

/- DigitsInput -/
section
/-! Interface of the two-stage concentration estimate. Endpoints are
measured in columns of common length q. The sampling periods d and e
may be different divisors of q. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

namespace Tile
variable {q : ℕ}

def scale (A : Tile q) := (#A.D : ℝ) / √(q : ℝ)
def density (A : Tile q) := (#A.D : ℝ) / q

structure Controlled (A B : Tile q) (ε P : ℝ) (z r : ℕ) : Prop where
  profile : (A.table B).Profile ε z r
  degree : (A.table B).Degree (P*B.scale) (P*A.scale)
  left : 1 ≤ A.scale
  right : 1 ≤ B.scale
  bound : 1 ≤ P

end Tile

structure NearData (V : Type*) (q : ℕ) where
  A : Tile q
  B : Tile q
  map : ColumnMaps (Fin q) (Fin q) V
  d : ℕ
  e : ℕ
  a : ℕ
  b : ℕ
  i : ℕ
  j : ℕ

namespace NearData

variable {V : Type*} {q : ℕ}
variable (N : NearData V q)

def left (C : Finset V) := cut (fun x ↦ if x % q ∈ N.A.D then
  ColumnMaps.selected C (N.map.left (x/q) (N.A.τ (x % q))) else 0) (q*N.a) (q*N.b)

def right (C : Finset V) := cut (fun x ↦ if x % q ∈ N.B.D then
  ColumnMaps.selected C (N.map.right (x/q) (N.B.τ (x % q))) else 0) (q*N.i) (q*N.j)

def error (c : ℝ) (C : Finset V) (n : ℕ) :=
  |conv (N.left C) (N.right C) n -
    conv (cut (weight c) (q*N.a) (q*N.b)) (cut (weight c) (q*N.i) (q*N.j)) n|

def Self (P : ℝ) : Prop :=
  N.A = N.B ∧ N.d = N.e ∧ N.a = N.i ∧ N.b = N.j ∧ N.map.left = N.map.right ∧
    (N.A.table N.B).LocalBound Eq P

structure Sampling (c : ℝ) (S : Finset V) (p : V → ℝ) : Prop where
  prob : ∀ v ∈ S, p v ∈ Set.Icc (0:ℝ) 1
  left_dvd : N.d ∣ q
  right_dvd : N.e ∣ q
  mem_left : ∀ a ∈ Ico N.a N.b, ∀ u, N.map.left a u ∈ S
  mem_right : ∀ b ∈ Ico N.i N.j, ∀ v, N.map.right b v ∈ S
  encodes : N.map.Encodes (N.A.table N.B) (Ico N.a N.b) (Ico N.i N.j) p
    (sample c N.d N.A.density) (sample c N.e N.B.density)
  upper_left : ∀ a ∈ Ico N.a N.b, ∀ u, ∃ x < q,
    p (N.map.left a u) ≤ sample c N.d N.A.density (x+q*a)
  upper_right : ∀ b ∈ Ico N.i N.j, ∀ v, ∃ y < q,
    p (N.map.right b v) ≤ sample c N.e N.B.density (y+q*b)

structure Sized (D : ℕ) (L P ε W : ℝ) (z r κ : ℕ) : Prop where
  data : N.A.Controlled N.B ε P z r
  shape : N.Self P ∨ N.b ≤ N.i
  positions : z ≤ 16*D
  tol_nonneg : 0 ≤ ε
  tol : ε ≤ exp (-((2:ℝ)^(512*D)))
  step_low : L ≤ 64 * D * W
  step_high : D * W ≤ 64 * L
  start : W ≤ log κ
  left : κ ≤ N.a
  right : κ ≤ N.i
  columns : log ((N.b:ℝ)+N.j+2) ≤ 64*W
  records : log r ≤ 64*W
  length : log (2*((q:ℝ)*N.b+q*N.j+q+2)) ≤ 64*L

end NearData
end Erdos66.Digit
end
end

/- DigitsTileBounds -/
section
/-! Conditional degrees are normalized by the opposite support size
divided by the square root of its radix. This normalization multiplies
on concatenation and cancels with the sampling density. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

namespace Labeled
variable {α β : Type*} [Fintype α] [Fintype β] {A : Labeled α β}
    {P : α → β → Prop} {D E F G : ℝ}

theorem LocalBound.mono (h : A.LocalBound P D) (hle : D ≤ E) : A.LocalBound P E :=
  fun t ht b ↦ (h t ht b).trans hle

theorem Degree.mono (h : A.Degree D E) (hl : D ≤ F) (hr : E ≤ G) : A.Degree F G :=
  ⟨fun u ↦ (h.left u).mono hl, fun v ↦ (h.right v).mono hr⟩

end Labeled

namespace Tile

variable {q t z z' r r' : ℕ} {ε δ P P' C : ℝ} {A B : Tile q} {U V : Tile t}

structure Good (A : Tile q) (δ C : ℝ) : Prop where
  lo : 1 ≤ (A.table A).mean
  hi : (A.table A).mean ≤ C
  det : (A.table A).Deterministic
  edge : ∀ x < q, ∀ e u v, (A.table A).entry x false e u v ≤ 2^16
  flat : ∀ x < q, |((A.table A).cyclic x false : ℝ) - (A.table A).mean| ≤ δ * (A.table A).mean
  repeats : ∀ x < q, ((A.table A).heavy x false : ℝ) ≤ δ * (A.table A).mean
  records : log #(A.table A).rows ≤ δ * log q

theorem scale_nonneg (A : Tile q) : 0 ≤ A.scale := by unfold scale; positivity

theorem density_scale (A : Tile q) : A.density * √(q:ℝ) = A.scale := by
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr A.pos
  have hs := sqrt_pos.mpr hq
  rw [density, scale]
  field_simp
  rw [sq_sqrt hq.le]

theorem density_pos (h : 1 ≤ A.scale) : 0 < A.density := by
  rw [← density_scale] at h
  exact pos_of_mul_pos_left (zero_lt_one.trans_le h) (sqrt_nonneg _)

theorem mean_eq (A B : Tile q) : (A.table B).mean = (q:ℝ) * (A.density*B.density) :=
  Labeled.densities _

theorem scale_sq (A : Tile q) : A.scale^2 = (A.table A).mean := by
  rw [scale, div_pow, sq_sqrt (Nat.cast_nonneg _), sq]
  rfl

theorem scale_free (hq : 0 < q) : (free q hq).scale = √(q:ℝ) := by
  have hqr : (0:ℝ) < q := Nat.cast_pos.mpr hq
  rw [← density_scale, density]
  change ((#(range q) : ℝ)/q) * _ = _
  rw [card_range, div_self hqr.ne', one_mul]

theorem scale_join (A : Tile q) (B : Tile t) : (A.join B).scale = A.scale * B.scale := by
  rw [scale, scale, scale, join_card, Nat.cast_mul, Nat.cast_mul, sqrt_mul (Nat.cast_nonneg _),
    div_mul_div_comm]

theorem density_join (A : Tile q) (B : Tile t) :
    (A.join B).density = A.density * B.density := by
  rw [density, density, density, join_card, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]

theorem table_join (A B : Tile q) (U V : Tile t) :
    (A.join U).table (B.join V) =
      ((A.table B).join (U.table V)).relabel (pair q t) (pair q t) := rfl

theorem Controlled.join (h : A.Controlled B ε P z r) (h' : U.Controlled V ε P' z' r')
    (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) :
    (A.join U).Controlled (B.join V) ε (P*P') (z+z') (r*r') where
  profile := by
    rw [table_join]
    exact (h.profile.join h'.profile h₀ h₁).relabel _ _
  degree := by
    rw [table_join, scale_join, scale_join, mul_mul_mul_comm P P' B.scale,
      mul_mul_mul_comm P P' A.scale]
    exact (h.degree.join h'.degree).relabel _ _
  left := by rw [scale_join]; exact one_le_mul_of_one_le_of_one_le h.left h'.left
  right := by rw [scale_join]; exact one_le_mul_of_one_le_of_one_le h.right h'.right
  bound := one_le_mul_of_one_le_of_one_le h.bound h'.bound

theorem loops_join (h : (A.table A).LocalBound Eq P) (h' : (U.table U).LocalBound Eq P') :
    ((A.join U).table (A.join U)).LocalBound Eq (P*P') := by
  rw [table_join]
  exact (h.join_eq h').relabel _ _ fun _ _ he ↦ (pair q t).injective he

theorem Controlled.mono (h : A.Controlled B ε P z r) (hp : P ≤ P') (hr : r ≤ r') :
    A.Controlled B ε P' z r' where
  profile := { h.profile with records := h.profile.records.trans hr }
  degree := h.degree.mono (mul_le_mul_of_nonneg_right hp B.scale_nonneg)
    (mul_le_mul_of_nonneg_right hp A.scale_nonneg)
  left := h.left
  right := h.right
  bound := h.bound.trans hp

theorem Good.scale_lo (h : A.Good δ C) : 1 ≤ A.scale := by
  have hl := h.lo
  rw [← scale_sq] at hl
  nlinarith [A.scale_nonneg]

theorem Good.scale_hi (h : A.Good δ C) : A.scale ≤ C := by
  have hu := h.hi
  rw [← scale_sq] at hu
  nlinarith [h.scale_lo]

theorem Good.cap (h : A.Good δ C) : 1 ≤ C := h.lo.trans h.hi

theorem Good.localBound (h : A.Good δ C) (hδ : δ ≤ 1) (R : Fin q → Fin q → Prop) :
    (A.table A).LocalBound R (2*C) := by
  apply Labeled.bound_of_cyclic
  intro x hx b
  rw [Block.cyclic_adjusted]
  have hl := (abs_le.mp (h.flat _ (adjusted_lt hx b))).2
  nlinarith [h.hi, (A.table A).mean_nonneg]

theorem Good.common (h : A.Good δ C) (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hε : ε ≤ 1) :
    A.Controlled A ε (2*C) 1 (#(A.table A).rows * (#(A.table A).rows * 2)) where
  profile := Labeled.profile_restricted hδ hδε h.det h.edge h.flat h.repeats
  degree := by
    have hle := le_mul_of_one_le_right (show 0 ≤ 2*C by linarith [h.cap]) h.scale_lo
    exact ⟨fun _ ↦ (h.localBound (hδε.trans hε) _).mono hle,
      fun _ ↦ (h.localBound (hδε.trans hε) _).mono hle⟩
  left := h.scale_lo
  right := h.scale_lo
  bound := by linarith [h.cap]

theorem card_le_cap (h : A.scale ≤ P) : (#A.D : ℝ) ≤ P * (free q A.pos).scale := by
  rw [scale_free]
  exact (div_le_iff₀ (sqrt_pos.mpr (Nat.cast_pos.mpr A.pos))).mp h

theorem one_le_free (hq : 0 < q) : 1 ≤ (free q hq).scale := by
  rw [scale_free]
  exact one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ q from hq))

theorem left_free (A : Tile q) (h : 1 ≤ A.scale) (hP : A.scale ≤ P) (ε : ℝ) :
    (free q A.pos).Controlled A ε P 0 q where
  profile := Labeled.profile_free ε (.inl rfl) (.inl (free_inj A.pos))
  degree := by
    constructor
    · intro u
      exact (Labeled.bound_left _ (free_inj A.pos) u).mono
        (one_le_mul_of_one_le_of_one_le (h.trans hP) h)
    · intro v
      apply Labeled.bound_of_cyclic
      intro x hx b
      rw [Block.cyclic_left_free _ rfl hx]
      exact card_le_cap hP
  left := one_le_free _
  right := h
  bound := h.trans hP

theorem right_free (A : Tile q) (h : 1 ≤ A.scale) (hP : A.scale ≤ P) (ε : ℝ) :
    A.Controlled (free q A.pos) ε P 0 q where
  profile := Labeled.profile_free ε (.inr rfl) (.inr (free_inj A.pos))
  degree := by
    constructor
    · intro u
      apply Labeled.bound_of_cyclic
      intro x hx b
      rw [Block.cyclic_right_free _ rfl hx]
      exact card_le_cap hP
    · intro v
      exact (Labeled.bound_right _ (free_inj A.pos) v).mono
        (one_le_mul_of_one_le_of_one_le (h.trans hP) h)
  left := h
  right := one_le_free _
  bound := h.trans hP

theorem both_free (hq : 0 < q) (ε : ℝ) :
    (free q hq).Controlled (free q hq) ε 2 0 q where
  profile := Labeled.profile_free ε (.inl rfl) (.inl (free_inj hq))
  degree := by
    have hp := one_le_mul_of_one_le_of_one_le (show (1:ℝ) ≤ 2 by norm_num) (one_le_free hq)
    exact ⟨fun u ↦ (Labeled.bound_left _ (free_inj hq) u).mono hp,
      fun v ↦ (Labeled.bound_right _ (free_inj hq) v).mono hp⟩
  left := one_le_free _
  right := one_le_free _
  bound := by norm_num

theorem loops_free (hq : 0 < q) : ((free q hq).table (free q hq)).LocalBound Eq 2 :=
  Labeled.bound_diagonal _ _ fun _ hx _ hy h ↦ free_inj hq hx hy h

end Tile
end Erdos66.Digit
end
end

/- DigitsPeriodic -/
section
/-! Representatives of digit labels can be chosen periodic without
changing any list or any tally on the support. -/


open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit.Tile

variable {q r : ℕ} {A : Tile q} {B : Tile r}

def Periodic (A : Tile q) : Prop := ∀ x, A.τ (x % q) = A.τ x

def modulo (A : Tile q) : Tile q := { A with τ := fun x ↦ A.τ (x % q) }

theorem periodic_modulo (A : Tile q) : A.modulo.Periodic := by
  intro x
  simp [modulo]

theorem periodic_free (hq : 0 < q) : (free q hq).Periodic := by
  intro x
  apply Fin.ext
  rw [free_val, free_val, Nat.mod_mod]

theorem Periodic.join (_ha : A.Periodic) (hb : B.Periodic) : (A.join B).Periodic := by
  intro x
  rw [join_eq, Nat.mod_mod_of_dvd x (dvd_mul_right q r), Nat.mod_mul_right_div_self]
  exact ⟨rfl,hb _⟩

theorem modulo_eq (A : Tile q) {x : ℕ} (hx : x ∈ A.D) : A.modulo.τ x = A.τ x := by
  simp [modulo, Nat.mod_eq_of_lt (A.lt _ hx)]

theorem modulo_entry (A B : Tile q) :
    (A.modulo.table B.modulo).entry = (A.table B).entry := by
  funext t h e u v
  rw [Labeled.entry_eq, Labeled.entry_eq]
  congr 1
  ext x
  simp only [mem_filter]
  apply and_congr_right
  intro hx
  obtain ⟨hx,hy⟩ := (Block.mem_pairs.mp hx).1
  change (A.modulo.τ x.1,B.modulo.τ x.2) = (u,v) ↔ (A.τ x.1,B.τ x.2) = (u,v)
  rw [A.modulo_eq hx, B.modulo_eq hy]

theorem Good.modulo {δ C : ℝ} (h : A.Good δ C) : A.modulo.Good δ C where
  lo := h.lo
  hi := h.hi
  det := by
    unfold Labeled.Deterministic
    rw [modulo_entry]
    exact h.det
  edge := by rw [modulo_entry]; exact h.edge
  flat := h.flat
  repeats := by
    unfold Labeled.heavy Labeled.heavyRow
    rw [modulo_entry]
    exact h.repeats
  records := by
    unfold Labeled.rows
    rw [modulo_entry]
    exact h.records

end Erdos66.Digit.Tile
end
end

/- Uniform -/
section
/-! Uniform independent row choices used for the shifts and the hash labels. -/


noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66
variable {I K : Type*} [Fintype I] [Fintype K]

theorem uniform_total (K : Type*) [Fintype K] [Nonempty K] :
    (∑ _x : K, (1 : ℝ) / Fintype.card K) = 1 := by
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  exact div_self (by positivity)

theorem uniform_product (f : I → K → ℝ) :
    (∑ x : I → K, (1 : ℝ) / Fintype.card (I → K) * ∏ i, f i (x i)) =
    ∏ i, ∑ y, (1 : ℝ) / Fintype.card K * f i y := by
  rw [Fintype.prod_sum (fun i k ↦ (1 : ℝ) / Fintype.card K * f i k)]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [prod_mul_distrib, prod_const, card_univ, div_pow, one_pow,
    Fintype.card_fun, Nat.cast_pow]

theorem uniform_sum_tail [Nonempty K] {F : I → K → ℝ} {B : ℝ} (hb : 0 < B)
    (hf : ∀ i k, F i k ∈ Set.Icc (0 : ℝ) B) {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    eventMass univ (fun _ : I → K ↦ (1 : ℝ) / Fintype.card (I → K))
      (fun x ↦ z ≤ ∑ i, F i (x i)) ≤
    exp (((exp t - 1) * (∑ i, (∑ k, F i k) / Fintype.card K) - t*z) / B) := by
  rw [sub_div, exp_sub, le_div_iff₀ (exp_pos _)]
  calc
    _ ≤ ∑ x : I → K, (1 : ℝ) / Fintype.card (I → K) * ∏ i, exp (t * (F i (x i) / B)) := by
      rw [eventMass, sum_filter, sum_mul]
      refine sum_le_sum fun x _ ↦ ?_
      rw [← exp_sum, ← mul_sum, ← sum_div, ← mul_div_assoc]
      split_ifs with he
      · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he ht) hb.le)) (by positivity)
      · rw [zero_mul]
        positivity
    _ = _ := uniform_product (fun i k ↦ exp (t * (F i k / B)))
    _ ≤ _ := by
      rw [mul_sum, sum_div, exp_sum]
      refine prod_le_prod₀ (fun i _ ↦ sum_nonneg fun k _ ↦ by positivity) fun i _ ↦ ?_
      have h := exponential_one_bound (fun k _ ↦ by positivity) (uniform_total K) hb
        (F := F i) (fun k _ ↦ hf i k) t
      simpa only [one_div, inv_mul_eq_div, mul_div_assoc, sum_div] using h

theorem uniform_upper_tail [Nonempty K] {F : I → K → ℝ} {B : ℝ} (hb : 0 < B)
    (hf : ∀ i k, F i k ∈ Set.Icc (0 : ℝ) B) {t z : ℝ} (ht : 0 ≤ t)
    (hz : exp t * (∑ i, (∑ k, F i k) / Fintype.card K) ≤ z) :
    eventMass univ (fun _ : I → K ↦ (1 : ℝ) / Fintype.card (I → K))
      (fun x ↦ z ≤ ∑ i, F i (x i)) ≤ exp ((1-t) * (z/B)) := by
  apply (uniform_sum_tail hb hf ht z).trans
  have h0 : 0 ≤ ∑ i, (∑ k, F i k) / Fintype.card K :=
    sum_nonneg fun i _ ↦ div_nonneg (sum_nonneg fun k _ ↦ (hf i k).1) (by positivity)
  rw [exp_le_exp, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) hb.le

end Erdos66
end
end

/- RemoteUniform -/
section
/-! Uniform finite experiments. The observation functions may depend
on every index of a finite family of tests. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

variable {Ω I K J : Type*}

def uniform (Ω : Type*) [Fintype Ω] (_ : Ω) := (1 : ℝ) / Fintype.card Ω

section
variable [Fintype Ω]

theorem uniform_nonneg (x : Ω) : 0 ≤ uniform Ω x := by
  unfold uniform
  positivity

theorem uniform_sum [Nonempty Ω] : ∑ x, uniform Ω x = 1 := uniform_total Ω

theorem uniform_exists [Nonempty Ω] {E : Ω → Prop}
    (h : eventMass univ (uniform Ω) E < 1) : ∃ ω, ¬ E ω := by
  by_contra! he
  have he' : univ.filter E = (univ : Finset Ω) := filter_true_of_mem fun x _ ↦ he x
  rw [eventMass, he', uniform_sum] at h
  exact lt_irrefl _ h

theorem uniform_avoid [Nonempty Ω] (S : Finset J) (E : J → Ω → Prop)
    {q : ℝ} (he : ∀ j ∈ S, eventMass univ (uniform Ω) (E j) ≤ q)
    (hq : (S.card : ℝ) * q < 1) : ∃ ω, ∀ j ∈ S, ¬ E j ω := by
  have h := eventMass_union_bound (s := univ) (w := uniform Ω)
    (fun x _ ↦ uniform_nonneg x) S E
  have h' : eventMass univ (uniform Ω) (fun ω ↦ ∃ j ∈ S, E j ω) < 1 := by
    apply lt_of_le_of_lt (h.trans (sum_le_sum he))
    rwa [sum_const, nsmul_eq_mul]
  obtain ⟨ω,hω⟩ := uniform_exists h'
  exact ⟨ω,fun j hj hj' ↦ hω ⟨j,hj,hj'⟩⟩

theorem uniform_markov {E : Ω → Prop} {f : Ω → ℝ} {x q : ℝ}
    (hf : ∀ ω, 0 ≤ f ω) (hx : 0 < x) (he : ∀ ω, E ω → x ≤ f ω)
    (hm : ∑ ω, uniform Ω ω * f ω ≤ q*x) :
    eventMass univ (uniform Ω) E ≤ q := by
  rw [← mul_le_mul_iff_left₀ hx, eventMass, sum_filter, sum_mul]
  refine le_trans (sum_le_sum ?_) hm
  intro ω _
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (he ω h) (uniform_nonneg ω)
  · rw [zero_mul]
    exact mul_nonneg (uniform_nonneg ω) (hf ω)

end

variable [Fintype I] [Fintype K] [Nonempty K]

theorem uniform_choices {S : Finset J} (F : J → I → K → ℝ) (z : J → ℝ)
    {B t q : ℝ} (hb : 0 < B) (ht : 0 ≤ t)
    (hf : ∀ j ∈ S, ∀ i k, F j i k ∈ Set.Icc (0 : ℝ) B)
    (hm : ∀ j ∈ S, exp t * (∑ i, (∑ k, F j i k) / Fintype.card K) ≤ z j)
    (hz : ∀ j ∈ S, exp ((1-t)*(z j/B)) ≤ q) (hq : (S.card : ℝ) * q < 1) :
    ∃ x : I → K, ∀ j ∈ S, (∑ i, F j i (x i)) < z j := by
  obtain ⟨x,hx⟩ := uniform_avoid S (fun j (x : I → K) ↦ z j ≤ ∑ i, F j i (x i))
    (fun j hj ↦ (uniform_upper_tail hb (hf j hj) ht (hm j hj)).trans (hz j hj)) hq
  exact ⟨x,fun j hj ↦ lt_of_not_ge (hx j hj)⟩

end Erdos66.Remote
end
end

/- RemoteHash -/
section
/-! The independent color refinement in §4.3. Each site in D has one
random color. A site determines the complementary summand uniquely. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

variable {q T : ℕ} {D P : Finset ℕ} {S : Finset (Finset ℕ)}

def hit (q : ℕ) (P : Finset ℕ) (v x : ℕ) : Prop :=
  ∃ y ∈ P, (y+x) % q = v

theorem cyclic_card_hit (hp : ∀ y ∈ P, y < q) (D : Finset ℕ) (v : ℕ) :
    (cyclicPairs q P D v).card = (D.filter (hit q P v)).card := by
  refine card_bij (fun z _ ↦ z.2) ?_ ?_ ?_
  · intro z hz
    obtain ⟨⟨hy,hx⟩,h⟩ := mem_cyclicPairs.mp hz
    exact mem_filter.mpr ⟨hx,z.1,hy,h⟩
  · rintro ⟨y,x⟩ hz ⟨y',x'⟩ hz' hxx
    change x = x' at hxx
    subst x'
    obtain ⟨⟨hy,_⟩,he⟩ := mem_cyclicPairs.mp hz
    obtain ⟨⟨hy',_⟩,he'⟩ := mem_cyclicPairs.mp hz'
    have h : y + x ≡ y' + x [MOD q] := he.trans he'.symm
    exact Prod.ext ((Nat.ModEq.add_right_cancel' x h).eq_of_lt_of_lt (hp y hy) (hp y' hy')) rfl
  · intro x hx
    obtain ⟨hx',y,hy,h⟩ := mem_filter.mp hx
    exact ⟨(y,x),mem_cyclicPairs.mpr ⟨⟨hy,hx'⟩,h⟩,rfl⟩

variable {K : Type*}

def coloredHit (q : ℕ) (D : Finset ℕ) (P : Finset ℕ) (v : ℕ) (c : K)
    (x : D) (k : K) : ℝ :=
  if k = c ∧ hit q P v x then 1 else 0

theorem coloredHit_bounds (q : ℕ) (D : Finset ℕ) (P : Finset ℕ) (v : ℕ) (c : K)
    (x : D) (k : K) : coloredHit q D P v c x k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold coloredHit
  split_ifs <;> simp

theorem coloredHit_sum (hp : ∀ y ∈ P, y < q) (D : Finset ℕ) (v : ℕ) (c : K) (f : ℕ → K) :
    (∑ x : D, coloredHit q D P v c x (f x)) =
      ((cyclicPairs q P (D.filter (fun x ↦ f x = c)) v).card : ℝ) := by
  rw [cyclic_card_hit hp, filter_filter, univ_eq_attach]
  exact (sum_attach D (fun x ↦ if f x = c ∧ hit q P v x then (1 : ℝ) else 0)).trans
    (sum_boole _ _)

theorem coloredHit_mean [Fintype K] (hp : ∀ y ∈ P, y < q)
    (D : Finset ℕ) (v : ℕ) (c : K) :
    (∑ x : D, (∑ k, coloredHit q D P v c x k) / Fintype.card K) =
      (cyclicPairs q P D v).card / (Fintype.card K : ℝ) := by
  rw [← sum_div, cyclic_card_hit hp, univ_eq_attach]
  congr 1
  refine Eq.trans ?_ ((sum_attach D (fun x ↦ if hit q P v x then (1 : ℝ) else 0)).trans
    (sum_boole _ _))
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases h : hit q P v x <;> simp [coloredHit,h]

theorem hash_mean {T B x r y : ℝ} (hT : 1 ≤ T) (hB : exp 1 * B ≤ √T)
    (hx : 0 ≤ x) (hy : 1 ≤ y) (hr : r ≤ B*(1+x)) :
    exp (1+log T/2) * (r/T^2) ≤ 20*y + 20*(x/T) := by
  have h0 := zero_lt_one.trans_le hT
  calc
    _ ≤ exp (1+log T/2) * ((B*(1+x))/T^2) := by gcongr
    _ = exp 1 * B * √T * (1+x) / T^2 := by rw [exp_add, exp_half, exp_log h0]; ring
    _ ≤ √T * √T * (1+x) / T^2 := by gcongr
    _ = 1/T + x/T := by rw [Real.mul_self_sqrt h0.le]; field_simp
    _ ≤ _ := by
      have h1 : 1/T ≤ 1 := (div_le_one h0).mpr hT
      linarith only [h1,hy,div_nonneg hx h0.le]

theorem hash_exponent {T Q x y : ℝ} (hT : 1 ≤ T) (hx : 0 ≤ x)
    (hy : log Q ≤ log T * y) :
    exp ((1-(1+log T/2))*((20*y + 20*(x/T))/1)) ≤ exp (-(10*log Q)) := by
  rw [exp_le_exp, div_one]
  have h := mul_nonneg (log_nonneg hT) (div_nonneg hx (zero_le_one.trans hT))
  linarith

theorem hash_union {Q Z T : ℝ} (hQ : 1 < Q) (hT : 0 ≤ T) (hT' : T ≤ Q)
    (hZ : Z ≤ (log Q)^5) :
    Z * (Q*T^2) * exp (-(10*log Q)) < 1 := by
  have h0 := zero_lt_one.trans hQ
  have hz := hZ.trans (pow_le_pow_left₀ (log_nonneg hQ.le) (log_le_self h0.le) 5)
  calc
    _ ≤ Q^5 * (Q*Q^2) * exp (-(10*log Q)) := by gcongr
    _ = exp (8*log Q) * exp (-(10*log Q)) := by
      rw [show (8:ℝ)*log Q = log (Q^8) by rw [log_pow]; norm_num, exp_log (by positivity)]
      ring
    _ < _ := by rw [← exp_add, exp_lt_one_iff]; linarith only [log_pos hQ]

def hashClass (D : Finset ℕ) (f : ℕ → K) (c : K) : Finset ℕ := D.filter fun x ↦ f x = c

/-- The number T² of colors is fixed in advance, as are all the old tests. -/
theorem hash_exists {B : ℝ} (hQ : 1 < (q : ℝ)) (hT : 0 < T) (hT' : T ≤ q)
    (hy : 1 ≤ (log (log q))^2) (hlog : log q ≤ log T * (log (log q))^2)
    (hB : exp 1 * B ≤ √(T : ℝ)) (hs : (S.card : ℝ) ≤ (log q)^5)
    (hp : ∀ P ∈ S, ∀ y ∈ P, y < q)
    (h : ∀ P ∈ S, CyclicBound q P D (B * (1 + P.card / √(q : ℝ)))) :
    ∃ f : ℕ → Fin (T^2), ∀ P ∈ S, ∀ c,
      CyclicBound q P (hashClass D f c)
        (20*(log (log q))^2 + 20*(P.card / √(q : ℝ) / T)) := by
  let : NeZero (T^2) := ⟨(pow_pos hT _).ne'⟩
  let J := Finset ℕ × ℕ × Fin (T^2)
  let W : Finset J := S ×ˢ range q ×ˢ univ
  let F := fun j : J ↦ coloredHit q D j.1 j.2.1 j.2.2
  let z := fun j : J ↦ 20*(log (log q))^2 + 20*(j.1.card / √(q : ℝ) / T)
  have h1 : (1 : ℝ) ≤ T := by exact_mod_cast Nat.one_le_of_lt hT
  have ht : 0 ≤ 1 + log T / 2 := by linarith only [log_nonneg h1]
  have hw : (W.card : ℝ) * exp (-(10*log q)) < 1 := by
    dsimp only [W,J]
    simp only [card_product,card_range,card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
    exact hash_union hQ (Nat.cast_nonneg _) (Nat.cast_le.mpr hT') hs
  obtain ⟨g,hg⟩ := uniform_choices F z zero_lt_one ht
    (fun j _ ↦ coloredHit_bounds q D j.1 j.2.1 j.2.2)
    (by
      intro j hj
      obtain ⟨hp',hv⟩ := mem_product.mp hj
      have hv' := mem_range.mp (mem_product.mp hv).1
      unfold F z
      rw [coloredHit_mean (hp j.1 hp'), Fintype.card_fin, Nat.cast_pow]
      exact hash_mean h1 hB (by positivity) hy (h _ hp' _ hv'))
    (fun _ _ ↦ hash_exponent h1 (by positivity) hlog) hw
  let f := fun x ↦ if hx : x ∈ D then g ⟨x,hx⟩ else 0
  refine ⟨f, ?_⟩
  intro P hP c v hv
  have hh := hg (P,v,c) (mk_mem_product hP (mk_mem_product (mem_range.mpr hv) (mem_univ c)))
  rw [hashClass, ← coloredHit_sum (hp P hP)]
  refine le_trans (le_of_eq ?_) hh.le
  refine sum_congr rfl fun x _ ↦ ?_
  simp [F,f,x.property]

end Erdos66.Remote
end
end

/- RemoteHashScale -/
section
/-! The exact hash size T_Q from §4 and its cost in the number of lists. -/


open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Erdos66.Remote

def hashSize (q : ℕ) : ℕ := ⌈exp (log q / (log (log q))^2)⌉₊

theorem hashSize_lower (q : ℕ) :
    exp (log q / (log (log q))^2) ≤ (hashSize q : ℝ) := Nat.le_ceil _

theorem hashSize_pos (q : ℕ) : 0 < hashSize q := by
  exact_mod_cast (exp_pos _).trans_le (hashSize_lower q)

theorem hashSize_log {q : ℕ} (h : 0 < log (log q)) :
    log q ≤ log (hashSize q) * (log (log q))^2 := by
  rw [← div_le_iff₀ (by positivity), ← exp_le_exp, exp_log (Nat.cast_pos.mpr (hashSize_pos q))]
  exact hashSize_lower q

theorem hashSize_upper {q : ℕ} (hQ : 1 ≤ (q : ℝ)) (h : 1 ≤ log (log q)) :
    hashSize q ≤ q := by
  rw [hashSize, Nat.ceil_le, ← Real.le_log_iff_exp_le (zero_lt_one.trans_le hQ)]
  exact div_le_self (log_nonneg hQ) (one_le_pow₀ h)

theorem hashSize_cost {q : ℕ} (hQ : 1 ≤ (q : ℝ)) :
    log (hashSize q) ≤ log 2 + log q / (log (log q))^2 := by
  let x := log q / (log (log q))^2
  have hx : 1 ≤ exp x := Real.one_le_exp (div_nonneg (log_nonneg hQ) (sq_nonneg _))
  rw [log_le_iff_le_exp (Nat.cast_pos.mpr (hashSize_pos q)), exp_add, exp_log (by norm_num)]
  exact (Nat.ceil_lt_add_one (exp_pos x).le).le.trans (by linarith only [hx])

theorem log_nat_atTop : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem loglog_nat_atTop : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
  Real.tendsto_log_atTop.comp log_nat_atTop

theorem eventually_hash_cost {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, log (hashSize q) ≤ ε * log q := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ),
      log_nat_atTop.eventually_ge_atTop (2*log 2 / ε),
      loglog_nat_atTop.eventually_ge_atTop 1,
      loglog_nat_atTop.eventually_ge_atTop (2 / ε)] with q hq hq' hl hl'
  have hx : 2*log 2 ≤ ε*log q := (div_le_iff₀' h).mp hq'
  have hy : 2 ≤ ε*(log (log q))^2 := (div_le_iff₀' h).mp
    (hl'.trans (le_self_pow₀ hl (by decide)))
  have h0 := zero_lt_one.trans_le hl
  have hdiv : log q / (log (log q))^2 ≤ ε*log q / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right hy (log_nonneg hq)]
  exact (hashSize_cost hq).trans (by linarith only [hx,hdiv])

theorem eventually_cube : ∀ᶠ x : ℝ in atTop, 8*(log x)^3 ≤ x := by
  have hl := (isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ) (s := 1) zero_lt_one).def
    (show (0 : ℝ) < 1/8 by norm_num)
  filter_upwards [hl, eventually_ge_atTop (1 : ℝ)] with x hx hx'
  rw [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg
    (pow_nonneg (log_nonneg hx') _), Real.norm_of_nonneg (zero_le_one.trans hx')] at hx
  linarith only [hx]

theorem eventually_hash_sqrt (B : ℝ) :
    ∀ᶠ q : ℕ in atTop, exp 1 * (B*(log q)^3) ≤ √(hashSize q : ℝ) := by
  filter_upwards [log_nat_atTop.eventually_ge_atTop (exp 1 * B),
    log_nat_atTop.eventually_ge_atTop 1, loglog_nat_atTop.eventually_ge_atTop 1,
    log_nat_atTop.eventually eventually_cube] with q hb h1 h2 hc
  have hx := zero_lt_one.trans_le h1
  have hy := zero_lt_one.trans_le h2
  calc
    _ = (exp 1 * B)*(log q)^3 := by rw [mul_assoc]
    _ ≤ log q * (log q)^3 := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = exp (4*log (log q)) := by
      rw [show (4 : ℝ)*log (log q) = log ((log q)^4) by rw [log_pow]; norm_num,
        exp_log (by positivity)]
      ring
    _ ≤ exp ((log q / (log (log q))^2)/2) := by
      rw [exp_le_exp, le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
      linarith only [hc]
    _ ≤ _ := by rw [exp_half]; exact Real.sqrt_le_sqrt (hashSize_lower q)

/-- The threshold is fixed before D and the tests are supplied. -/
theorem eventually_hash_exists (B : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∀ (D : Finset ℕ) (S : Finset (Finset ℕ)),
      (S.card : ℝ) ≤ (log q)^5 → (∀ P ∈ S, ∀ y ∈ P, y < q) →
      (∀ P ∈ S, CyclicBound q P D (B*(log q)^3 * (1 + P.card / √(q : ℝ)))) →
      ∃ f : ℕ → Fin ((hashSize q)^2), ∀ P ∈ S, ∀ c,
        CyclicBound q P (hashClass D f c)
          (20*(log (log q))^2 + 20*(P.card / √(q : ℝ) / hashSize q)) := by
  filter_upwards [eventually_hash_sqrt B, loglog_nat_atTop.eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (1 : ℝ)] with q hb hy hq
  intro D S hs hp h
  exact hash_exists hq (hashSize_pos q) (hashSize_upper hq.le hy) (one_le_pow₀ hy)
    (hashSize_log (zero_lt_one.trans_le hy)) hb hs hp h

end Erdos66.Remote
end
end

/- DigitsWordInput -/
section
/-! Quantifiers for the finite construction before instantiating the
initial segment translations or hash. The same atlas works for every supplied
family of earlier sets. -/


open Finset Filter Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit
open Plane Remote

def WordInput : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/2 →
    ∃ ε : ℝ, 0 < ε ∧ ∃ m : Fin 16 → ℕ, ∃ f B k a : ℕ,
      (∀ i, 0 < m i) ∧ 2 ≤ f ∧ 0 < B ∧ 0 < k ∧ a.Coprime k ∧
      ∀ K : ℕ, 0 < K → ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
        p ≡ a [MOD k] → ∃ A : Atlas m (ZMod p), (∀ i, (A i).Good ε) ∧
        ∀ Q : ℕ, B * ((∏ i, m i)*f^33*p^32) ≤ Q → Q ≤ K * ((∏ i, m i)*f^33*p^32) →
        ∀ E : Encoding m p, E.f = f → E.A = A → PrefixShift E.shifts →
        ∀ g : ℕ → Fin (hashSize Q^2),
        ∃ T : Tile Q, T.D = E.D Q ∧ T.Good δ C ∧
          ∀ x ∈ T.D, ∀ y ∈ T.D, T.τ x = T.τ y → g x = g y

end Erdos66.Digit
end
end

/- DigitsLabels -/
section
/-! The label alphabet can be compressed to Fin Q by choosing a
representative of every realized label. Equality on the digit range
preserves all recorded data exactly. -/


open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit
open Plane Remote

def representative {α : Type*} {Q : ℕ} (hq : 0 < Q) (f : ℕ → α) (a : α) : Fin Q :=
  if h : ∃ x < Q, f x = a then ⟨h.choose,h.choose_spec.1⟩ else ⟨0,hq⟩

theorem representative_spec {α : Type*} {Q : ℕ} (hq : 0 < Q) (f : ℕ → α)
    {x : ℕ} (hx : x < Q) : f (representative hq f (f x)).val = f x := by
  have h : ∃ y < Q, f y = f x := ⟨x,hx,rfl⟩
  rw [representative,dite_eq_left h]
  exact h.choose_spec.2

namespace Encoding

abbrev Aux (m : Fin 16 → ℕ) (f K H : ℕ) :=
  Fin (I m) × (Fin 33 → Fin f) × Fin K × Bool × Fin H

variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime] {E : Encoding m p}
    {Q K H : ℕ}

structure Labeling (E : Encoding m p) (Q K H : ℕ) where
  qpos : 0 < Q
  kpos : 0 < K
  cover : Q ≤ K * E.q
  g : ℕ → Fin H

def letters (E : Encoding m p) (x : ℕ) := wordCode E.A E.shifts (E.read (x % E.q))

namespace Labeling
variable (Z : E.Labeling Q K H)

def aux (x : ℕ) : Aux m E.f K H :=
  (idxCode m (E.idx x), E.coins (x % E.q), ⟨x/E.q % K,Nat.mod_lt _ Z.kpos⟩,
    decide (2*x < Q),Z.g x)

def key (x : ℕ) := (Z.aux x, E.letters x)

def encode (a : Aux m E.f K H) (u : Fin 16 → ℕ) : Fin Q :=
  representative Z.qpos Z.key (a,u)

def tile : Tile Q where
  pos := Z.qpos
  D := E.D Q
  lt _ hx := (E.mem_D.mp hx).1
  τ x := representative Z.qpos Z.key (Z.key (x % Q))

theorem tile_D : Z.tile.D = E.D Q := rfl

theorem periodic : Z.tile.Periodic := by
  intro x
  simp [tile]

theorem encode_eq {x : ℕ} (hx : x < Q) :
    Z.encode (Z.aux x) (E.letters x) = Z.tile.τ x := by
  simp only [tile, Nat.mod_eq_of_lt hx]
  rfl

theorem key_eq {x y : ℕ} (hx : x < Q) (hy : y < Q) (he : Z.tile.τ x = Z.tile.τ y) :
    Z.key x = Z.key y := by
  rw [← Z.encode_eq hx, ← Z.encode_eq hy] at he
  have H : representative Z.qpos Z.key (Z.key x) = representative Z.qpos Z.key (Z.key y) := he
  exact (representative_spec Z.qpos Z.key hx).symm.trans
    ((congrArg (fun i : Fin Q ↦ Z.key i.val) H).trans (representative_spec Z.qpos Z.key hy))

theorem aux_eq {x y : ℕ} (hx : x < Q) (hy : y < Q) (he : Z.tile.τ x = Z.tile.τ y) :
    Z.aux x = Z.aux y := by
  have h := Z.key_eq hx hy he
  unfold key at h
  exact (Prod.mk.inj h).1

theorem letters_eq {x y : ℕ} (hx : x < Q) (hy : y < Q) (he : Z.tile.τ x = Z.tile.τ y) :
    E.letters x = E.letters y := by
  have h := Z.key_eq hx hy he
  unfold key at h
  exact (Prod.mk.inj h).2

theorem coins_eq {x y : ℕ} (hx : x < Q) (hy : y < Q) (he : Z.tile.τ x = Z.tile.τ y) :
    E.coins (x % E.q) = E.coins (y % E.q) :=
  congrArg (fun a : Aux m E.f K H ↦ a.2.1) (Z.aux_eq hx hy he)

theorem hash_eq {x y : ℕ} (hx : x < Q) (hy : y < Q) (he : Z.tile.τ x = Z.tile.τ y) :
    Z.g x = Z.g y := congrArg (fun a : Aux m E.f K H ↦ a.2.2.2.2) (Z.aux_eq hx hy he)

theorem half_eq {x y : ℕ} (hx : x < Q) (hy : y < Q) (he : Z.tile.τ x = Z.tile.τ y) :
    2*x < Q ↔ 2*y < Q := by
  have H : decide (2*x<Q) = decide (2*y<Q) :=
    congrArg (fun a : Aux m E.f K H ↦ a.2.2.2.1) (Z.aux_eq hx hy he)
  simpa using H

include Z in
theorem copy_lt {x : ℕ} (hx : x < Q) : x/E.q < K :=
  (Nat.div_lt_iff_lt_mul E.q_pos).mpr (hx.trans_le Z.cover)

theorem copy_eq {x y : ℕ} (hx : x < Q) (hy : y < Q) (he : Z.tile.τ x = Z.tile.τ y) :
    x/E.q = y/E.q := by
  have H : x/E.q % K = y/E.q % K :=
    congrArg (fun a : Aux m E.f K H ↦ a.2.2.1.val) (Z.aux_eq hx hy he)
  rwa [Nat.mod_eq_of_lt (Z.copy_lt hx), Nat.mod_eq_of_lt (Z.copy_lt hy)] at H

theorem recover {x y : ℕ} (hx : x < Q) (hy : y < Q) (he : Z.tile.τ x = Z.tile.τ y)
    (hr : E.read (x % E.q) = E.read (y % E.q)) : x = y := by
  apply Raw.eq_of_mod_div _ (Z.copy_eq hx hy he)
  apply E.read_injective _ hr (Z.coins_eq hx hy he)
  rw [Nat.div_eq_of_lt (Nat.mod_lt x E.q_pos), Nat.div_eq_of_lt (Nat.mod_lt y E.q_pos)]

theorem deterministic : (Z.tile.table Z.tile).Deterministic := by
  apply Labeled.deterministic_of_halves
  · exact fun _ hx _ hy ↦ Z.half_eq (Z.tile.lt _ hx) (Z.tile.lt _ hy)
  · exact fun _ hx _ hy ↦ Z.half_eq (Z.tile.lt _ hx) (Z.tile.lt _ hy)

end Labeling
end Encoding
end Erdos66.Digit
end
end

/- DigitsMatching -/
section
/-! At a fixed ordinary integer sum, equal final labels force the same
path of carries and the same two word codes. The map to word pairs is
injective on each such class. -/


open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit.Encoding
open Plane Remote

variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime] {Q K H : ℕ}
    {x y : ℕ × ℕ} {E : Encoding m p}

def remPair (E : Encoding m p) (x : ℕ × ℕ) := (x.1 % E.q,x.2 % E.q)

def readPair (E : Encoding m p) (x : ℕ × ℕ) := E.reads (E.remPair x)

def bitPair (E : Encoding m p) (x : ℕ × ℕ) := E.path (E.remPair x)

def atDigit (E : Encoding m p) (Q : ℕ) (x : ℕ × ℕ) := x.1 ∈ E.D Q ∧ x.2 ∈ E.D Q

theorem atDigit.lo (h : E.atDigit Q x) : x.1 < Q := (E.mem_D.mp h.1).1
theorem atDigit.hi (h : E.atDigit Q x) : x.2 < Q := (E.mem_D.mp h.2).1

theorem remPair_sum (E : Encoding m p) (x : ℕ × ℕ) :
    ((E.remPair x).1+(E.remPair x).2) % E.q = (x.1+x.2) % E.q := by
  exact (Nat.add_mod x.1 x.2 E.q).symm

theorem atDigit.mem (h : E.atDigit Q x) :
    E.remPair x ∈ E.outer_pairs E.q ((x.1+x.2) % E.q) :=
  mem_outer_pairs.mpr ⟨⟨((E.mem_D_mod _ _).mp h.1).2,
    ((E.mem_D_mod _ _).mp h.2).2⟩,E.remPair_sum x⟩

theorem atDigit.branch (h : E.atDigit Q x) :
    E.readPair x ∈ E.branches ((x.1+x.2) % E.q) (E.bitPair x) := E.reads_mem h.mem

namespace Labeling
variable (Z : E.Labeling Q K H)

structure Same (x y : ℕ × ℕ) : Prop where
  src : E.atDigit Q x
  dst : E.atDigit Q y
  add : x.1+x.2 = y.1+y.2
  left : Z.tile.τ x.1 = Z.tile.τ y.1
  right : Z.tile.τ x.2 = Z.tile.τ y.2

variable {Z}

theorem Same.path (h : Z.Same x y) : E.bitPair x = E.bitPair y := by
  have h₁ := E.coinSum_bits (E.remPair_sum x)
  have h₂ := E.coinSum_bits (E.remPair_sum y)
  rw [h.add] at h₁
  exact E.unique_bits h₁ h₂ (Z.coins_eq h.src.lo h.dst.lo h.left)
    (Z.coins_eq h.src.hi h.dst.hi h.right)

theorem Same.code (h : Z.Same x y) :
    codes E.A E.shifts (E.readPair x) = codes E.A E.shifts (E.readPair y) :=
  Prod.ext (Z.letters_eq h.src.lo h.dst.lo h.left) (Z.letters_eq h.src.hi h.dst.hi h.right)

theorem Same.recover (h : Z.Same x y) (hr : E.readPair x = E.readPair y) : x = y :=
  Prod.ext (Z.recover h.src.lo h.dst.lo h.left (congrArg Prod.fst hr))
    (Z.recover h.src.hi h.dst.hi h.right (congrArg Prod.snd hr))

theorem Same.branch (h : Z.Same x y) :
    E.readPair x ∈ E.branches ((y.1+y.2) % E.q) (E.bitPair y) := by
  have hx := h.src.branch
  rwa [h.add,h.path] at hx

theorem Same.repeated (h : Z.Same y x) (hne : y ≠ x) :
    E.remPair x ∈ E.bad ((x.1+x.2) % E.q) := by
  refine mem_filter.mpr ⟨h.dst.mem,?_⟩
  exact mem_repeatedPairs.mpr ⟨h.dst.branch,E.readPair y,h.branch,mt h.recover hne,h.code⟩

variable (Z)

theorem weight_class {θ : ℝ} (hA : ∀ i, (E.A i).Good θ) (hf : PrefixShift E.shifts)
    (S : Finset (ℕ × ℕ)) (hs : ∀ x ∈ S, ∀ y ∈ S, Z.Same x y) : #S ≤ 2^16 := by
  rcases S.eq_empty_or_nonempty with he | ⟨y,hy⟩
  · simp [he]
  let t := (y.1+y.2) % E.q
  have H := wordPairs_weight hA hf (Nat.mod_lt t E.I_pos) (E.target t (E.bitPair y))
    (codes E.A E.shifts (E.readPair y))
  refine le_trans (card_le_card_of_injOn E.readPair ?_ ?_) H
  · intro x hx
    have h := hs x hx y hy
    exact mem_filter.mpr ⟨h.branch,h.code⟩
  · exact fun x hx y hy ↦ (hs x hx y hy).recover

theorem edge {θ : ℝ} (hA : ∀ i, (E.A i).Good θ) (hf : PrefixShift E.shifts)
    (t : ℕ) (e : Bool) (u v : Fin Q) :
    (Z.tile.table Z.tile).entry t false e u v ≤ 2^16 := by
  let A := Z.tile.table Z.tile
  have hmem {x : ℕ × ℕ} (hx : x ∈ (A.fiber u v).pairs t false e) :
      E.atDigit Q x ∧ x.1+x.2 = t+Q*e.toNat ∧ Z.tile.τ x.1 = u ∧ Z.tile.τ x.2 = v := by
    obtain ⟨⟨ha,hb⟩,hs⟩ := Block.mem_pairs.mp hx
    obtain ⟨ha,hu⟩ := (A.mem_fiber_left u v _).mp ha
    obtain ⟨hb,hv⟩ := (A.mem_fiber_right u v _).mp hb
    exact ⟨⟨ha,hb⟩,hs,hu,hv⟩
  refine Z.weight_class hA hf ((A.fiber u v).pairs t false e) ?_
  intro x hx y hy
  obtain ⟨hx,hx',hl,hr⟩ := hmem hx
  obtain ⟨hy,hy',hl',hr'⟩ := hmem hy
  exact ⟨hx,hy,hx'.trans hy'.symm,hl.trans hl'.symm,hr.trans hr'.symm⟩

end Labeling
end Erdos66.Digit.Encoding
end
end

/- AlgebraHeavy -/
section
/-!
Section 4.2. Compare the mass of repeated table entries with the set of
ordered pairs having another pair at exactly the same ordinary sum.
-/


namespace Erdos66.Digit.Tile

open Finset Remote

variable {Q n : ℕ}

def duplicate (T : Tile Q) (n : ℕ) : Finset (ℕ × ℕ) :=
  (cyclicPairs Q T.D T.D n).filter fun x ↦
    ∃ y ∈ cyclicPairs Q T.D T.D n, y ≠ x ∧ y.1 + y.2 = x.1 + x.2 ∧
      T.τ y.1 = T.τ x.1 ∧ T.τ y.2 = T.τ x.2

private def signature (T : Tile Q) (x : ℕ × ℕ) : Bool × Fin Q × Fin Q :=
  (decide (Q ≤ x.1 + x.2), T.τ x.1, T.τ x.2)

private theorem signature_eq {T : Tile Q} (hn : n < Q) {e : Bool} {u v : Fin Q}
    {x : ℕ × ℕ} (hx : x ∈ (T.table T).pairs n false e)
    (hl : (T.τ x.1, T.τ x.2) = (u, v)) :
    x ∈ cyclicPairs Q T.D T.D n ∧ signature T x = (e, u, v) ∧
      x.1 + x.2 = n + Q * e.toNat := by
  obtain ⟨hD, hs⟩ := Block.mem_pairs.mp hx
  change x.1 + x.2 + 0 = n + Q * e.toNat at hs
  rw [add_zero] at hs
  refine ⟨mem_cyclicPairs.mpr ⟨hD, ?_⟩, Prod.ext ?_ hl, hs⟩
  · rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn]
  · change decide (Q ≤ x.1 + x.2) = e
    rw [hs]
    cases e <;> simp [not_le.mpr hn]

private theorem repeat_le (T : Tile Q) (hn : n < Q) (e : Bool) (u v : Fin Q) :
    repeated ((T.table T).entry n false e u v) ≤
      ((T.duplicate n).filter fun x ↦ signature T x = (e, u, v)).card := by
  let S := ((T.table T).fiber u v).pairs n false e
  have hmem (x : ℕ × ℕ) (hx : x ∈ S) :
      x ∈ (T.table T).pairs n false e ∧ (T.τ x.1, T.τ x.2) = (u,v) := by
    obtain ⟨⟨ha,hb⟩,hs⟩ := Block.mem_pairs.mp hx
    obtain ⟨hx₁,he₁⟩ := ((T.table T).mem_fiber_left u v x.1).mp ha
    obtain ⟨hx₂,he₂⟩ := ((T.table T).mem_fiber_right u v x.2).mp hb
    exact ⟨Block.mem_pairs.mpr ⟨⟨hx₁,hx₂⟩,hs⟩, Prod.ext he₁ he₂⟩
  change repeated S.card ≤ _
  unfold repeated
  split
  · exact Nat.zero_le _
  · rename_i h
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (lt_of_not_ge h)
    apply card_le_card
    intro x hx
    obtain ⟨hx', hxL⟩ := hmem x hx
    obtain ⟨hcx, hsx, hex⟩ := signature_eq (T := T) hn hx' hxL
    obtain ⟨y, hy, hyx⟩ : ∃ y ∈ S, y ≠ x := by
      by_cases hax : a = x
      · exact ⟨b, hb, by rw [← hax]; exact Ne.symm hab⟩
      · exact ⟨a, ha, hax⟩
    obtain ⟨hy', hyL⟩ := hmem y hy
    obtain ⟨hcy, _, hey⟩ := signature_eq (T := T) hn hy' hyL
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hcx, y, hcy, hyx, hey.trans hex.symm,
      Prod.mk.inj (hyL.trans hxL.symm)⟩, hsx⟩

theorem heavy_le_duplicate (T : Tile Q) {n : ℕ} (hn : n < Q) :
    (T.table T).heavy n false ≤ (T.duplicate n).card := by
  have hs : Set.MapsTo (signature T) (T.duplicate n) (univ : Finset (Bool × Fin Q × Fin Q)) :=
    fun _ _ ↦ mem_univ _
  rw [card_eq_sum_card_fiberwise hs, Fintype.sum_prod_type]
  unfold Labeled.heavy Labeled.heavyRow
  apply sum_le_sum
  intro e _
  rw [Fintype.sum_prod_type]
  exact sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ repeat_le T hn e u v

end Erdos66.Digit.Tile
end

/- AlgebraWindow -/
section
/-!
Section 4.2. A fixed residue occurs either the floor or the ceiling number
of times in an arbitrary integer interval. This includes empty intervals.
-/


namespace Erdos66.Digit.Cut

open Finset

variable {q u : ℕ}

def window (q a l u : ℕ) : Finset ℕ :=
  (range l).filter fun j ↦ (a + j) % q = u

theorem mem_window {a l j : ℕ} :
    j ∈ window q a l u ↔ j < l ∧ (a + j) % q = u := by
  rw [window, mem_filter, mem_range]

theorem window_lower (hq : 0 < q) (hu : u < q) (a l : ℕ) :
    l / q ≤ (window q a l u).card := by
  let r := (u + q - a % q) % q
  have hr : r < q := Nat.mod_lt _ hq
  have ha : (a + r) % q = u := by
    have ham := Nat.mod_lt a hq
    unfold r
    rw [← Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_sub_cancel' (by omega),
      Nat.add_mod_right, Nat.mod_eq_of_lt hu]
  rw [← card_range (l / q)]
  apply card_le_card_of_injOn (fun i ↦ r + q * i)
  · intro i hi
    have h := (Nat.le_div_iff_mul_le hq).mp (show i + 1 ≤ l / q from mem_range.mp hi)
    rw [Nat.succ_mul, mul_comm i] at h
    change r + q * i ∈ window q a l u
    rw [mem_window, ← add_assoc, Nat.add_mul_mod_self_left]
    exact ⟨by omega, ha⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel he)

theorem window_upper (q a l u : ℕ) : (window q a l u).card ≤ l / q + 1 := by
  rw [← card_range (l / q + 1)]
  apply card_le_card_of_injOn (fun j ↦ j / q)
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_window.mp hi).1.le))
  · intro i hi j hj he
    have h : a + i ≡ a + j [MOD q] :=
      (mem_window.mp hi).2.trans (mem_window.mp hj).2.symm
    change i / q = j / q at he
    have hm : i % q = j % q := Nat.ModEq.add_left_cancel' a h
    calc
      _ = i % q + q * (i / q) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [hm, he, Nat.mod_add_div]

theorem quotient_bounds (hq : 0 < q) (l : ℕ) :
    (l : ℝ) / q - 1 ≤ (↑(l / q) : ℝ) ∧ (↑(l / q) : ℝ) ≤ (l : ℝ) / q := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hq', add_mul, one_mul, mul_comm]
    have hh := Nat.mod_add_div l q
    have hr := Nat.mod_lt l hq
    exact_mod_cast (show l ≤ q * (l / q) + q by omega)
  · rw [le_div_iff₀ hq']
    exact_mod_cast Nat.div_mul_le_self l q

theorem window_bounds (hq : 0 < q) (hu : u < q) (a l : ℕ) :
    (l : ℝ) / q - 1 ≤ ((window q a l u).card : ℝ) ∧
      ((window q a l u).card : ℝ) ≤ (l : ℝ) / q + 1 := by
  obtain ⟨h1, h2⟩ := quotient_bounds hq l
  exact ⟨h1.trans (Nat.cast_le.mpr (window_lower hq hu a l)),
    le_trans (Nat.cast_le.mpr (window_upper q a l u))
      (by rw [Nat.cast_add, Nat.cast_one]; exact add_le_add_left h2 _)⟩

theorem lower_fibers {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {g : α → β} {b : ℝ} (hm : Set.MapsTo g s t)
    (h : ∀ y ∈ t, b ≤ ((s.filter fun x ↦ g x = y).card : ℝ)) :
    b * t.card ≤ (s.card : ℝ) := by
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  exact le_trans (le_of_eq (by rw [sum_const, nsmul_eq_mul, mul_comm] :
    b * t.card = ∑ _ ∈ t, b)) (sum_le_sum h)

theorem upper_fibers {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {g : α → β} {b : ℝ} (hm : Set.MapsTo g s t)
    (h : ∀ y ∈ t, ((s.filter fun x ↦ g x = y).card : ℝ) ≤ b) :
    (s.card : ℝ) ≤ b * t.card := by
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  exact (sum_le_sum h).trans (by rw [sum_const, nsmul_eq_mul, mul_comm])

end Erdos66.Digit.Cut
end

/- AlgebraSegment -/
section
/-!
Section 4.2. At a fixed ordinary sum each inner pair lifts once for every
allowed first summand in its residue class. A subfamily of pairs can only
decrease that fiber size.
-/


namespace Erdos66.Digit

open Finset Remote

namespace Cut

def Segment (Q s a l : ℕ) : Prop :=
  ∀ x : ℕ, a ≤ x ∧ x < a + l ↔ x < Q ∧ x ≤ s ∧ s - x < Q

theorem left_segment {n Q : ℕ} (hn : n < Q) : Segment Q n 0 (n + 1) := by
  intro x
  omega

theorem right_segment {n Q : ℕ} (hn : n < Q) : Segment Q (n + Q) (n + 1) (Q - (n + 1)) := by
  intro x
  omega

theorem window_bound (q a l u : ℕ) (hq : 0 < q) :
    ((window q a l u).card : ℝ) ≤ (l : ℝ) / q + 1 := by
  refine le_trans (Nat.cast_le.mpr (window_upper q a l u)) ?_
  rw [Nat.cast_add, Nat.cast_one]
  exact add_le_add_left (quotient_bounds hq l).2 _

def reduce (q : ℕ) (w : ℕ × ℕ) : ℕ × ℕ := (w.1 % q, w.2 % q)

theorem mem_sum {S : Finset ℕ} {s : ℕ} {x : ℕ × ℕ} :
    x ∈ sumPairs S S s ↔ (x.1 ∈ S ∧ x.2 ∈ S) ∧ x.1 + x.2 = s := by
  rw [sumPairs, mem_filter, mem_product]

end Cut

namespace Encoding

open Cut

variable {m : Fin 16 → ℕ} {p Q n s a l : ℕ} [Fact p.Prime] (E : Encoding m p)

theorem outer_card (Q : ℕ) :
    ((Q : ℝ) / E.q - 1) * (E.D E.q).card ≤ ((E.D Q).card : ℝ) ∧
      ((E.D Q).card : ℝ) ≤ ((Q : ℝ) / E.q + 1) * (E.D E.q).card := by
  have hs : Set.MapsTo (fun x ↦ x % E.q) (E.D Q) (E.D E.q) :=
    fun x hx ↦ ((E.mem_D_mod _ _).mp hx).2
  have hwin (u : ℕ) (hu : u ∈ E.D E.q) :
      ((E.D Q).filter fun x ↦ x % E.q = u) = window E.q 0 Q u := by
    ext x
    rw [mem_filter, E.mem_D_mod, mem_window, zero_add]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.symm ▸ hu⟩, h.2⟩⟩
  constructor
  · apply lower_fibers hs
    intro u hu
    rw [hwin u hu]
    exact (window_bounds E.q_pos (E.mem_D.mp hu).1 0 Q).1
  · apply upper_fibers hs
    intro u hu
    rw [hwin u hu]
    exact window_bound _ _ _ _ E.q_pos

theorem reduce_sum :
    Set.MapsTo (reduce E.q) (sumPairs (E.D Q) (E.D Q) s) (E.outer_pairs E.q (s % E.q)) := by
  intro w hw
  obtain ⟨⟨hx, hy⟩, he⟩ := mem_sum.mp hw
  refine mem_outer_pairs.mpr ⟨⟨((E.mem_D_mod _ _).mp hx).2,
    ((E.mem_D_mod _ _).mp hy).2⟩, ?_⟩
  exact (Nat.add_mod _ _ _).symm.trans (congrArg (· % E.q) he)

theorem lift_sum (hs : Segment Q s a l) {b : ℕ × ℕ} (hb : b ∈ E.outer_pairs E.q (s % E.q))
    {j : ℕ} (hj : j ∈ window E.q a l b.1) :
    (a + j, s - (a + j)) ∈ sumPairs (E.D Q) (E.D Q) s ∧
      reduce E.q (a + j, s - (a + j)) = b := by
  obtain ⟨⟨h1, h2⟩, he⟩ := mem_outer_pairs.mp hb
  obtain ⟨hj, hx⟩ := mem_window.mp hj
  obtain ⟨hxQ, hxs, hyQ⟩ := (hs (a + j)).mp ⟨by omega, by omega⟩
  have hxy : a + j + (s - (a + j)) = s := Nat.add_sub_of_le hxs
  have hy : (s - (a + j)) % E.q = b.2 := by
    have h : b.1 + (s - (a + j)) ≡ b.1 + b.2 [MOD E.q] := by
      change (b.1 + (s - (a + j))) % E.q = (b.1 + b.2) % E.q
      rw [he, ← hx, Nat.mod_add_mod, hxy]
    have h' : (s - (a + j)) % E.q = b.2 % E.q := Nat.ModEq.add_left_cancel' _ h
    rwa [Nat.mod_eq_of_lt (E.mem_D.mp h2).1] at h'
  exact ⟨mem_sum.mpr ⟨⟨(E.mem_D_mod _ _).mpr ⟨hxQ, hx.symm ▸ h1⟩,
    (E.mem_D_mod _ _).mpr ⟨hyQ, hy.symm ▸ h2⟩⟩, hxy⟩, Prod.ext hx hy⟩

theorem segment_lower (hs : Segment Q s a l) {L : ℝ} (h0 : 0 ≤ L)
    (h : L ≤ ((E.outer_pairs E.q (s % E.q)).card : ℝ)) :
    ((l : ℝ) / E.q - 1) * L ≤ ((sumPairs (E.D Q) (E.D Q) s).card : ℝ) := by
  refine le_trans (mul_le_mul (quotient_bounds E.q_pos l).1 h h0 (Nat.cast_nonneg _))
    (lower_fibers E.reduce_sum ?_)
  intro b hb
  apply Nat.cast_le.mpr
  refine (window_lower E.q_pos (E.mem_D.mp (mem_outer_pairs.mp hb).1.1).1 a l).trans ?_
  apply card_le_card_of_injOn (fun j ↦ (a + j, s - (a + j)))
  · intro j hj
    exact mem_filter.mpr (E.lift_sum hs hb hj)
  · intro i _ j _ hij
    exact Nat.add_left_cancel (congrArg Prod.fst hij)

theorem segment_upper (hs : Segment Q s a l) (T Y : Finset (ℕ × ℕ))
    (hT : T ⊆ sumPairs (E.D Q) (E.D Q) s) (hm : Set.MapsTo (reduce E.q) T Y)
    {U : ℝ} (hu : (Y.card : ℝ) ≤ U) :
    (T.card : ℝ) ≤ ((l : ℝ) / E.q + 1) * U := by
  refine le_trans (upper_fibers hm ?_) (mul_le_mul_of_nonneg_left hu (by positivity))
  intro b _
  have hb (w : ℕ × ℕ) (hw : w ∈ T) : a ≤ w.1 ∧ w.1 < a + l ∧ w.1 + w.2 = s := by
    obtain ⟨⟨hx, hy⟩, he⟩ := mem_sum.mp (hT hw)
    have hxQ := (E.mem_D.mp hx).1
    have hyQ := (E.mem_D.mp hy).1
    have hh := (hs w.1).mpr ⟨hxQ, by omega, by omega⟩
    exact ⟨hh.1, hh.2, he⟩
  refine le_trans (Nat.cast_le.mpr ?_) (window_bound E.q a l b.1 E.q_pos)
  apply card_le_card_of_injOn (fun w ↦ w.1 - a)
  · intro w hw
    obtain ⟨hw, he⟩ := mem_filter.mp hw
    obtain ⟨h1, h2, _⟩ := hb w hw
    change w.1 - a ∈ window E.q a l b.1
    exact mem_window.mpr ⟨by omega, by rw [Nat.add_sub_of_le h1]; exact congrArg Prod.fst he⟩
  · intro v hv w hw he
    have hv' := hb v (mem_filter.mp hv).1
    have hw' := hb w (mem_filter.mp hw).1
    change v.1 - a = w.1 - a at he
    exact Prod.ext (by omega) (by omega)

end Encoding

end Erdos66.Digit
end

/- AlgebraTruncate -/
section
/-!
Section 4.2. At target n modulo Q, the first summand lies in [0,n] or
[n+1,Q) according as the ordinary sum is n or n+Q. Their lengths add to
Q. Each division by q loses or gains at most one copy.
-/


namespace Erdos66.Digit.Encoding

open Cut Remote Finset

variable {m : Fin 16 → ℕ} {p Q n : ℕ} [Fact p.Prime] (E : Encoding m p)

theorem outer_split (hn : n < Q) :
    E.outer_pairs Q n = sumPairs (E.D Q) (E.D Q) n ∪ sumPairs (E.D Q) (E.D Q) (n + Q) := by
  ext w
  rw [mem_outer_pairs, mem_union, mem_sum, mem_sum, ← and_or_left]
  apply and_congr_right
  intro h
  have hx := (E.mem_D.mp h.1).1
  have hy := (E.mem_D.mp h.2).1
  rw [mod_eq_two (by omega) hn, or_comm]

theorem outer_split_card (hn : n < Q) :
    (E.outer_pairs Q n).card =
      (sumPairs (E.D Q) (E.D Q) n).card + (sumPairs (E.D Q) (E.D Q) (n + Q)).card := by
  rw [E.outer_split hn, card_union_of_disjoint]
  rw [disjoint_left]
  intro w hx hy
  have hi := (mem_sum.mp hx).2
  have hj := (mem_sum.mp hy).2
  omega

theorem lengths (hn : n < Q) (q : ℕ) :
    ((n + 1 : ℕ) : ℝ) / q + ((Q - (n + 1) : ℕ) : ℝ) / q = (Q : ℝ) / q := by
  rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hn]

theorem outer_lower {L : ℝ} (hn : n < Q) (h0 : 0 ≤ L)
    (h : ∀ v < E.q, L ≤ ((E.outer_pairs E.q v).card : ℝ)) :
    ((Q : ℝ) / E.q - 2) * L ≤ ((E.outer_pairs Q n).card : ℝ) := by
  have h1 := E.segment_lower (left_segment hn) h0 (h _ (Nat.mod_lt _ E.q_pos))
  have h2 := E.segment_lower (right_segment hn) h0 (h _ (Nat.mod_lt _ E.q_pos))
  rw [E.outer_split_card hn, Nat.cast_add]
  refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
  rw [← add_mul, ← lengths hn E.q]
  ring

theorem outer_bad (hn : n < Q) (T : Finset (ℕ × ℕ)) (hT : T ⊆ E.outer_pairs Q n)
    (bad : ℕ → Finset (ℕ × ℕ))
    (hm : ∀ x ∈ T, (x.1 % E.q, x.2 % E.q) ∈ bad ((x.1 + x.2) % E.q))
    {U : ℝ} (_h0 : 0 ≤ U) (h : ∀ v < E.q, ((bad v).card : ℝ) ≤ U) :
    (T.card : ℝ) ≤ ((Q : ℝ) / E.q + 2) * U := by
  let X := fun s ↦ T ∩ sumPairs (E.D Q) (E.D Q) s
  have hx (s a l : ℕ) (hs : Segment Q s a l) :
      ((X s).card : ℝ) ≤ ((l : ℝ) / E.q + 1) * U := by
    apply E.segment_upper hs (X s) (bad (s % E.q)) inter_subset_right _ (h _ (Nat.mod_lt _ E.q_pos))
    intro w hw
    obtain ⟨hwT, hwS⟩ := mem_inter.mp hw
    rw [← (mem_sum.mp hwS).2]
    exact hm w hwT
  have he : T ⊆ X n ∪ X (n + Q) := by
    intro w hw
    have hh := hT hw
    rw [E.outer_split hn, mem_union] at hh
    exact mem_union.mpr (hh.imp (fun ha ↦ mem_inter.mpr ⟨hw, ha⟩)
      (fun hb ↦ mem_inter.mpr ⟨hw, hb⟩))
  refine le_trans (Nat.cast_le.mpr ((card_le_card he).trans (card_union_le _ _))) ?_
  rw [Nat.cast_add]
  refine (add_le_add (hx _ _ _ (left_segment hn)) (hx _ _ _ (right_segment hn))).trans (le_of_eq ?_)
  rw [← add_mul, ← lengths hn E.q]
  ring

theorem outer_upper {U : ℝ} (hn : n < Q) (h0 : 0 ≤ U)
    (h : ∀ v < E.q, ((E.outer_pairs E.q v).card : ℝ) ≤ U) :
    ((E.outer_pairs Q n).card : ℝ) ≤ ((Q : ℝ) / E.q + 2) * U := by
  apply E.outer_bad hn _ (Subset.refl _) (E.outer_pairs E.q) _ h0 h
  intro w hw
  have hmem := (mem_outer_pairs.mp hw).1
  exact E.reduce_sum (Q := Q) (s := w.1 + w.2) (mem_sum.mpr ⟨hmem, rfl⟩)

end Erdos66.Digit.Encoding
end

