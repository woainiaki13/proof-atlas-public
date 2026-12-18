import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Dist
import Mathlib.Topology.Order.Lattice
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Support
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.List
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- Erdős problem 1035. The combinatorial argument follows
https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1035-spanning-hypercube/proof.md
-/

/- Cap -/
section
/-!
Finite relative entropy estimates in §5 of the spanning hypercube argument.
https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1035-spanning-hypercube/proof.md
Real.log is defined at zero, so zero-probability terms vanish directly.
-/

namespace Cube1035.Cap

theorem rel_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using hb.le
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hb ha)) ha.le
  rw [Real.log_div hb.ne' ha.ne', mul_sub a (b / a), mul_one,
    show a * (b / a) = b by field_simp] at h
  rw [Real.log_div ha.ne' hb.ne']
  linarith

theorem loss_pointwise {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hM : 1 < M) :
    (a - min a (M * b)) * Real.log M ≤ a * Real.log (a / b) + b := by
  rcases le_total a (M*b) with h | h
  · rw [min_eq_left h, sub_self, zero_mul]
    linarith [rel_lower ha hb]
  · have hM' := zero_lt_one.trans hM
    rw [min_eq_right h]
    refine (mul_le_mul_of_nonneg_right (sub_le_self a (mul_nonneg hM'.le hb.le))
      (Real.log_pos hM).le).trans ?_
    exact (mul_le_mul_of_nonneg_left
      (Real.log_le_log hM' ((le_div_iff₀ hb).mpr h)) ha).trans (le_add_of_nonneg_right hb.le)

variable {Ω : Type} [Fintype Ω]

/-- Bounding the total mass discarded by a likelihood-ratio cap. -/
theorem loss_bound (p q : Ω → ℝ) {M : ℝ} (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) (hq : ∀ x, 0 < q x) (hq1 : ∑ x, q x = 1)
    (hM : 1 < M) :
    (1 - ∑ x, min (p x) (M * q x)) * Real.log M ≤
      (∑ x, p x * Real.log (p x / q x)) + 1 := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    loss_pointwise (hp x) (hq x) hM
  rwa [← Finset.sum_mul, Finset.sum_sub_distrib, hp1, Finset.sum_add_distrib, hq1] at h

theorem mass_bound (p q : Ω → ℝ) {M : ℝ} (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) (hq : ∀ x, 0 < q x) (hq1 : ∑ x, q x = 1)
    (hM : 1 < M)
    (hD : (∑ x, p x * Real.log (p x / q x)) + 1 ≤ (1/100 : ℝ) * Real.log M) :
    99/100 ≤ ∑ x, min (p x) (M * q x) := by
  have ht := (mul_le_mul_iff_left₀ (Real.log_pos hM)).mp
    ((loss_bound p q hp hp1 hq hq1 hM).trans hD)
  linarith

/-- The bound from §5 with an explicit sufficient dimension. -/
theorem mass_bound_exp (p q : Ω → ℝ) {d : ℕ} (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) (hq : ∀ x, 0 < q x) (hq1 : ∑ x, q x = 1)
    (hd : 1004017 ≤ d)
    (hD : (∑ x, p x * Real.log (p x / q x)) ≤ 4/1000000000 * (d : ℝ)) :
    99/100 ≤ ∑ x, min (p x) (Real.exp (0.0001 * (d : ℝ)) * q x) := by
  have hd' : (1004017 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  refine mass_bound p q hp hp1 hq hq1 (Real.one_lt_exp_iff.mpr ?_) ?_
  · linarith
  · rw [Real.log_exp]
    linarith


variable {n : ℕ} [DecidableEq Ω]

/-- Law of a uniformly chosen coordinate of a random list with law P. -/
noncomputable def avg (P : (Fin n → Ω) → ℝ) (b : Ω) : ℝ :=
  (∑ x, ∑ i, if x i = b then P x else 0) / n

theorem avg_test (P : (Fin n → Ω) → ℝ) (hn : 0 < n) (f : Ω → ℝ) :
    (n : ℝ) * ∑ b, avg P b * f b = ∑ x, P x * ∑ i, f (x i) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have heq (b : Ω) :
      (n : ℝ) * (avg P b * f b) = (∑ x, ∑ i, if x i = b then P x else 0) * f b := by
    rw [← mul_assoc, avg, mul_div_cancel₀ _ hn']
  rw [Finset.mul_sum]
  simp_rw [heq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  simp

theorem avg_one (P : (Fin n → Ω) → ℝ) (hn : 0 < n) (hP1 : ∑ x, P x = 1) :
    ∑ b, avg P b = 1 := by
  have h := avg_test P hn fun _ => 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.sum_mul, hP1, one_mul] at h
  exact mul_left_cancel₀ (by positivity : (n : ℝ) ≠ 0) (h.trans (mul_one _).symm)

theorem avg_nonneg (P : (Fin n → Ω) → ℝ) (hP : ∀ x, 0 ≤ P x) (b : Ω) :
    0 ≤ avg P b := by
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
    ite_nonneg (hP x) le_rfl

theorem avg_pos (P : (Fin n → Ω) → ℝ) (hP : ∀ x, 0 ≤ P x)
    (x : Fin n → Ω) (hx : 0 < P x) (i : Fin n) :
    0 < avg P (x i) := by
  have hn : 0 < n := i.pos
  apply div_pos _ (by positivity)
  have h (y : Fin n → Ω) (j : Fin n) : 0 ≤ if y j = x i then P y else 0 :=
    ite_nonneg (hP y) le_rfl
  apply lt_of_lt_of_le _
    (Finset.single_le_sum (fun y _ => Finset.sum_nonneg fun j _ => h y j) (Finset.mem_univ x))
  apply lt_of_lt_of_le _ (Finset.single_le_sum (fun j _ => h x j) (Finset.mem_univ i))
  simpa using hx

/-- The average marginal costs at most one n-th of the joint relative entropy.
Compare the list law with the product of copies of its average marginal. -/
theorem avg_kl_le (P : (Fin n → Ω) → ℝ) (q : Ω → ℝ) (hn : 0 < n)
    (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1) (hq : ∀ b, 0 < q b) :
    (n : ℝ) * (∑ b, avg P b * Real.log (avg P b / q b)) ≤
      ∑ x, P x * Real.log (P x / ∏ i, q (x i)) := by
  let R := fun x : Fin n → Ω => ∏ i, avg P (x i)
  have hR1 : ∑ x, R x = 1 := by
    unfold R
    rw [← Fintype.sum_pow, avg_one P hn hP1, one_pow]
  rw [avg_test P hn (fun b => Real.log (avg P b / q b))]
  have point (x : Fin n → Ω) :
      P x * (∑ i, Real.log (avg P (x i) / q (x i))) + (P x - R x) ≤
        P x * Real.log (P x / ∏ i, q (x i)) := by
    rcases (hP x).eq_or_lt with hx | hx
    · have hR : 0 ≤ R x := Finset.prod_nonneg fun i _ => avg_nonneg P hP (x i)
      rw [← hx]
      simpa using hR
    have hr (i : Fin n) := avg_pos P hP x hx i
    have hr' : 0 < R x := Finset.prod_pos fun i _ => hr i
    have hq' : 0 < ∏ i, q (x i) := Finset.prod_pos fun i _ => hq (x i)
    have h := rel_lower hx.le hr'
    rw [Real.log_div hx.ne' hr'.ne'] at h
    rw [← Real.log_prod (f := fun i => avg P (x i) / q (x i))
      (fun i _ => (div_pos (hr i) (hq (x i))).ne'), Finset.prod_div_distrib,
      Real.log_div hr'.ne' hq'.ne', Real.log_div hx.ne' hq'.ne']
    unfold R at *
    linarith
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ => point x
  rwa [Finset.sum_add_distrib, Finset.sum_sub_distrib, hP1, hR1, sub_self, add_zero] at h


/-- No coordinate absent from the support of P receives any mass. -/
theorem avg_support (P : (Fin n → Ω) → ℝ) {A : Ω → Prop}
    (h : ∀ x, P x ≠ 0 → ∀ i, A (x i)) (b : Ω) (hb : avg P b ≠ 0) :
    A b := by
  by_contra hn
  apply hb
  unfold avg
  suffices (∑ x, ∑ i, if x i = b then P x else (0 : ℝ)) = 0 by rw [this, zero_div]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun i _ => ?_
  split
  · next hxb =>
      by_contra hx
      exact hn (hxb ▸ h x hx i)
  · rfl

/-- Likelihood domination of a list law gives a dimension-free bound after
averaging its coordinate marginals. -/
theorem avg_kl_of_domination (P : (Fin n → Ω) → ℝ) (q : Ω → ℝ) (hn : 0 < n)
    (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1) (hq : ∀ b, 0 < q b)
    {r : ℝ} (hdom : ∀ x, P x ≤ Real.exp (n * r) * ∏ i, q (x i)) :
    (∑ b, avg P b * Real.log (avg P b / q b)) ≤ r := by
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (n : ℝ))).mp
  refine (avg_kl_le P q hn hP hP1 hq).trans ?_
  calc
    _ ≤ ∑ x, P x * (n * r) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rcases (hP x).eq_or_lt with hx | hx
      · simp [← hx]
      have hq' : 0 < ∏ i, q (x i) := Finset.prod_pos fun i _ => hq (x i)
      exact mul_le_mul_of_nonneg_left
        ((Real.log_le_log (div_pos hx hq') ((div_le_iff₀ hq').mpr (hdom x))).trans_eq
          (Real.log_exp _)) hx.le
    _ = _ := by rw [← Finset.sum_mul, hP1, one_mul]

/-- Section 5, (18)–(21). The joint law J of a list and a fixed observation
is unnormalised. Its mass m is the probability of that observation.
T is the uniform observation weight, which in the paper is N^(-d). -/
theorem observation_mass (J : (Fin n → Ω) → ℝ) (q : Ω → ℝ)
    {d : ℕ} {T m : ℝ} (hn : 0 < n) (hd : 1004017 ≤ d) (hT : 0 < T)
    (hJ : ∀ x, 0 ≤ J x) (hm : ∑ x, J x = m)
    (hq : ∀ b, 0 < q b) (hq1 : ∑ b, q b = 1)
    (hobs : T * Real.exp (-(1/1000000000) * d * n) ≤ m)
    (hdom : ∀ x, J x ≤ T * Real.exp ((2/1000000000) * d * n + (1/10^35) * n) *
      ∏ i, q (x i)) :
    99/100 ≤ ∑ b, min (avg (fun x => J x / m) b) (Real.exp (0.0001 * (d : ℝ)) * q b) := by
  have hm' : 0 < m := lt_of_lt_of_le (mul_pos hT (Real.exp_pos _)) hobs
  let P := fun x => J x / m
  have hP : ∀ x, 0 ≤ P x := fun x => div_nonneg (hJ x) hm'.le
  have hP1 : ∑ x, P x = 1 := by
    unfold P
    rw [← Finset.sum_div, hm, div_self hm'.ne']
  refine mass_bound_exp (avg P) q (avg_nonneg P hP) (avg_one P hn hP1) hq hq1 hd ?_
  refine avg_kl_of_domination P q hn hP hP1 hq fun x => ?_
  have hd' : (1004017 : ℝ) ≤ d := by exact_mod_cast hd
  have hlt : (2/1000000000 : ℝ) * d * n + (1/10^35) * n ≤
      -(1/1000000000) * d * n + n * (4/1000000000 * (d : ℝ)) := by
    have hn' : 0 < (n : ℝ) := by positivity
    linarith [mul_le_mul_of_nonneg_right hd' hn'.le]
  unfold P
  apply (div_le_iff₀ hm').mpr
  refine (hdom x).trans ?_
  have hQ : 0 ≤ ∏ i, q (x i) := Finset.prod_nonneg fun i _ => (hq _).le
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlt) hT.le) hQ
  rw [Real.exp_add (-(1 / 1000000000) * (d : ℝ) * n), ← mul_assoc] at h1
  exact h1.trans (by
    rw [mul_comm _ m, ← mul_assoc m]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hobs (Real.exp_pos _).le) hQ)


/-- The cost of conditioning, with zero observation mass allowed. The term T
is the reference mass of the observation. Summing it over the observations
costs only one. -/
theorem posterior_cost {X : Type} [Fintype X] (J q : X → ℝ) {T m : ℝ}
    (hT : 0 < T) (hJ : ∀ x, 0 ≤ J x) (hm : ∑ x, J x = m) (hq : ∀ x, 0 < q x) :
    m * (∑ x, (J x / m) * Real.log ((J x / m) / q x)) ≤
      (∑ x, J x * Real.log (J x / (T * q x))) + T := by
  have hm0 : 0 ≤ m := hm ▸ Finset.sum_nonneg fun x _ => hJ x
  rcases hm0.eq_or_lt with rfl | hm0
  · have hz (x : X) : J x = 0 := le_antisymm
      ((Finset.single_le_sum (fun y _ => hJ y) (Finset.mem_univ x)).trans_eq hm) (hJ x)
    simpa [hz] using hT.le
  have cost (x : X) :
      m * (J x / m * Real.log (J x / m / q x)) =
        J x * Real.log (J x / (T * q x)) - J x * Real.log (m / T) := by
    rcases (hJ x).eq_or_lt with hz | hz
    · simp [← hz]
    rw [← mul_assoc, mul_div_cancel₀ _ hm0.ne',
      Real.log_div (div_pos hz hm0).ne' (hq x).ne', Real.log_div hz.ne' hm0.ne',
      Real.log_div hz.ne' (mul_pos hT (hq x)).ne', Real.log_mul hT.ne' (hq x).ne',
      Real.log_div hm0.ne' hT.ne']
    linarith
  rw [Finset.mul_sum]
  simp_rw [cost]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hm]
  linarith [rel_lower hm0.le hT]

/-- Average-loss version of observation_mass. Unlike that theorem, it also
applies to rare observations and does not require a pointwise likelihood bound. -/
theorem observation_loss (J : (Fin n → Ω) → ℝ) (q : Ω → ℝ)
    {T m M : ℝ} (hn : 0 < n) (hT : 0 < T) (hM : 1 < M)
    (hJ : ∀ x, 0 ≤ J x) (hm : ∑ x, J x = m)
    (hq : ∀ b, 0 < q b) (hq1 : ∑ b, q b = 1) :
    m * (n * ((1 - ∑ b, min (avg (fun x => J x / m) b) (M * q b)) * Real.log M)) ≤
      (∑ x, J x * Real.log (J x / (T * ∏ i, q (x i)))) + T + m * n := by
  have hc := posterior_cost J (fun x => ∏ i, q (x i)) hT hJ hm
    (fun x => Finset.prod_pos fun i _ => hq (x i))
  have hm0 : 0 ≤ m := hm ▸ Finset.sum_nonneg fun x _ => hJ x
  rcases hm0.eq_or_lt with rfl | hm0
  · simp only [zero_mul, add_zero] at hc ⊢
    exact hc
  let P := fun x => J x / m
  have hP : ∀ x, 0 ≤ P x := fun x => div_nonneg (hJ x) hm0.le
  have hP1 : ∑ x, P x = 1 := by
    unfold P
    rw [← Finset.sum_div, hm, div_self hm0.ne']
  have h := loss_bound (avg P) q (avg_nonneg P hP) (avg_one P hn hP1) hq hq1 hM
  have hn' : 0 ≤ (n : ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hn') hm0.le).trans ?_
  rw [mul_add (n : ℝ), mul_one, mul_add m]
  exact add_le_add_left
    ((mul_le_mul_of_nonneg_left (avg_kl_le P q hn hP hP1 hq) hm0.le).trans hc) _


/-- Equation (17), including the event of zero mass. -/
noncomputable def capped (J : (Fin n → Ω) → ℝ) (m M : ℝ) (q : Ω → ℝ) (b : Ω) : ℝ :=
  min (avg (fun x => J x / m) b) (M * q b)

theorem observation_law (J : (Fin n → Ω) → ℝ) (q : Ω → ℝ)
    {m M : ℝ} (hn : 0 < n) (hM : 0 ≤ M)
    (hJ : ∀ x, 0 ≤ J x) (hm : ∑ x, J x = m)
    (hq : ∀ b, 0 ≤ q b) {A : Ω → Prop} (ha : ∀ x, J x ≠ 0 → ∀ i, A (x i)) :
    (∑ b, capped J m M q b) ≤ 1 ∧
      ∀ b, 0 ≤ capped J m M q b ∧ capped J m M q b ≤ M * q b ∧
        m * capped J m M q b ≤ avg J b ∧ (capped J m M q b ≠ 0 → A b) := by
  have hm0 : 0 ≤ m := hm ▸ Finset.sum_nonneg fun x _ => hJ x
  let P := fun x => J x / m
  have hP : ∀ x, 0 ≤ P x := fun x => div_nonneg (hJ x) hm0
  constructor
  · refine (Finset.sum_le_sum fun b _ => min_le_left (avg P b) (M * q b)).trans ?_
    rcases hm0.eq_or_lt with rfl | h
    · simp [P, avg]
    · refine (avg_one P hn ?_).le
      unfold P
      rw [← Finset.sum_div, hm, div_self h.ne']
  intro b
  have h0 : 0 ≤ capped J m M q b := le_min (avg_nonneg P hP b) (mul_nonneg hM (hq b))
  refine ⟨h0, min_le_right _ _, ?_, ?_⟩
  · rcases hm0.eq_or_lt with rfl | h
    · rw [zero_mul]
      exact avg_nonneg J hJ b
    refine (mul_le_mul_of_nonneg_left (min_le_left (avg P b) _) h.le).trans_eq ?_
    unfold avg
    rw [← mul_div_assoc]
    congr 1
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
    split
    · exact mul_div_cancel₀ _ h.ne'
    · exact mul_zero _
  · intro hb
    apply avg_support P _ b
    · exact (lt_of_lt_of_le (lt_of_le_of_ne h0 (Ne.symm hb))
        (min_le_left (avg P b) _)).ne'
    · intro x hx
      apply ha x
      exact fun hz => hx (by simp [P, hz])

/-- Summing posterior losses against their observation weights. In §5
the observations include the auxiliary tuples. -/
theorem integrated_loss {Y : Type} [Fintype Y]
    (J : Y → (Fin n → Ω) → ℝ) (m T : Y → ℝ) (q : Ω → ℝ)
    {M : ℝ} (hn : 0 < n) (hT : ∀ y, 0 < T y) (hT1 : ∑ y, T y = 1) (hM : 1 < M)
    (hJ : ∀ y x, 0 ≤ J y x) (hm : ∀ y, ∑ x, J y x = m y) (hm1 : ∑ y, m y ≤ 1)
    (hq : ∀ b, 0 < q b) (hq1 : ∑ b, q b = 1) :
    ((∑ y, m y) - ∑ y, m y * ∑ b, capped (J y) (m y) M q b) * (n * Real.log M) ≤
      (∑ y, ∑ x, J y x * Real.log (J y x / (T y * ∏ i, q (x i)))) + 1 + n := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
    observation_loss (J y) q hn (hT y) hM (hJ y) (hm y) hq hq1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hT1, ← Finset.sum_mul] at h
  refine le_trans ?_ (h.trans (add_le_add_right
    (mul_le_of_le_one_left (by positivity : 0 ≤ (n : ℝ)) hm1) _))
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine le_of_eq (Finset.sum_congr rfl fun y _ => ?_)
  unfold capped
  ring


/-- Numerical part of (23), allowing a change of observation law costing
at most 10^(-102). Here A is the mass under the changed law. -/
theorem mass_after_transfer {Y : Type} [Fintype Y]
    (J : Y → (Fin n → Ω) → ℝ) (m T : Y → ℝ) (q : Ω → ℝ)
    {d : ℕ} {A : ℝ} (hn : 0 < n) (hd : 10^108 ≤ d)
    (hT : ∀ y, 0 < T y) (hT1 : ∑ y, T y = 1)
    (hJ : ∀ y x, 0 ≤ J y x) (hm : ∀ y, ∑ x, J y x = m y)
    (hm1 : ∑ y, m y ≤ 1) (hm0 : 1 - 1/10^102 ≤ ∑ y, m y)
    (hq : ∀ b, 0 < q b) (hq1 : ∑ b, q b = 1)
    (hD : (∑ y, ∑ x, J y x * Real.log (J y x / (T y * ∏ i, q (x i)))) ≤
      (n : ℝ) * d / 10^120)
    (ha : (∑ y, m y * ∑ b, capped (J y) (m y) (Real.exp (0.0001 * d)) q b)
      ≤ A + 1/10^102) :
    1 - 1/10^100 ≤ A := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (10 : ℝ)^108 ≤ d := by exact_mod_cast hd
  have hlog : (0 : ℝ) < 0.0001 * d := by linarith
  have h := integrated_loss J m T q hn hT hT1 (Real.one_lt_exp_iff.mpr hlog)
    hJ hm hm1 hq hq1
  rw [Real.log_exp] at h
  have hnd := mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ (n : ℝ))
  have hD' : (∑ y, ∑ x, J y x * Real.log (J y x / (T y * ∏ i, q (x i)))) + 1 + n ≤
      1/10^102 * (n * (0.0001 * (d : ℝ))) := by
    linarith only [hn', hnd, hD]
  have loss := (mul_le_mul_iff_left₀ (mul_pos (by positivity : 0 < (n : ℝ)) hlog)).mp
    (h.trans hD')
  linarith only [loss, hm0, ha]


end Cube1035.Cap
end

/- Hall -/
section
/- Weighted Hall criterion for spanning hypercubes, following §1 of
https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1035-spanning-hypercube/proof.md -/

namespace Cube1035

open Finset

variable {V B : Type} [Fintype V] [Fintype B] [DecidableEq B]

private theorem marginal_le_mass_add_block (w : B → B → ℝ) (hn : ∀ b c, 0 ≤ w b c)
    (S : Finset B) :
    (∑ b ∈ S, ∑ c, (w b c + w c b)) ≤
      (∑ b, ∑ c, w b c) + ∑ b ∈ S, ∑ c ∈ S, w b c := by
  simp only [sum_add_distrib]
  rw [sum_comm (s := S) (t := univ) (f := fun b c => w c b)]
  have h1 : (∑ b ∈ Sᶜ, ∑ c ∈ S, w b c) ≤ ∑ b ∈ Sᶜ, ∑ c, w b c := by
    exact sum_le_sum fun b _ => sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun c _ _ => hn b c)
  have h2 := S.sum_add_sum_compl (fun b => ∑ c ∈ S, w b c)
  have h3 := S.sum_add_sum_compl (fun b => ∑ c, w b c)
  linarith

/-- A pair measure of mass close to one on each list gives a matching.
For a large union of lists, charge the marginal mass of its complement
to roles outside the chosen set. -/
theorem match_lists (L : V → Finset B) (hcard : Fintype.card V = Fintype.card B)
    (W : V → B → B → ℝ) (K : ℝ) (bad : Finset B) (hbad : (bad.card : ℝ) ≤ K)
    (hn : ∀ v b c, 0 ≤ W v b c) (hs : ∀ v b c, W v b c ≠ 0 → b ∈ L v ∧ c ∈ L v)
    (hm : ∀ v, 99/100 ≤ ∑ b, ∑ c, W v b c)
    (hm' : ∀ v, (∑ b, ∑ c, W v b c) ≤ 1)
    (hblock : ∀ S : Finset B, 2*S.card ≤ Fintype.card B →
      (∑ v, ∑ b ∈ S, ∑ c ∈ S, W v b c) ≤ 51/100 * (S.card : ℝ))
    (hmarg : ∀ b ∉ bad, 19/10 ≤ ∑ v, ∑ c, (W v b c + W v c b))
    (hdeg : ∀ b, 10*K ≤ ((Finset.univ.filter fun v => b ∈ L v).card : ℝ)) :
    ∃ f : V ↪ B, ∀ v, f v ∈ L v := by
  classical
  suffices hall : ∀ I : Finset V, I.card ≤ (I.biUnion L).card by
    obtain ⟨f,hf,hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
    exact ⟨⟨f,hf⟩,hmem⟩
  intro I
  let J := I.biUnion L
  have into : ∀ v ∈ I, L v ⊆ J := fun v hv _ hb => mem_biUnion.mpr ⟨v,hv,hb⟩
  have block (S : Finset B) (T : Finset V) (hS : 2*S.card ≤ Fintype.card B) :
      (∑ v ∈ T, ∑ b ∈ S, ∑ c ∈ S, W v b c) ≤ 51/100 * (S.card : ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ T) fun v _ _ =>
      sum_nonneg fun b _ => sum_nonneg fun c _ => hn v b c).trans (hblock S hS)
  change I.card ≤ J.card
  by_cases hj : 2*J.card ≤ Fintype.card B
  · have ht : (∑ _v ∈ I, (99/100 : ℝ)) ≤ 51/100 * (J.card : ℝ) := by
      refine le_trans (sum_le_sum ?_) (block J I hj)
      intro v hv
      refine le_trans (hm v) ?_
      apply le_of_eq
      symm
      calc
        _ = ∑ b ∈ J, ∑ c, W v b c := by
          refine sum_congr rfl fun b _ => sum_subset (subset_univ J) ?_
          exact fun c _ h => by_contra fun hne => h (into v hv (hs v b c hne).2)
        _ = ∑ b, ∑ c, W v b c := by
          refine sum_subset (subset_univ J) fun b _ h => sum_eq_zero fun c _ => ?_
          exact by_contra fun hne => h (into v hv (hs v b c hne).1)
    rw [sum_const, nsmul_eq_mul] at ht
    have h : (I.card : ℝ) ≤ J.card := by linarith [Nat.cast_nonneg (α := ℝ) J.card]
    exact_mod_cast h
  let S := Jᶜ
  have hJ : J.card + S.card = Fintype.card B := card_add_card_compl J
  have hI : I.card + Iᶜ.card = Fintype.card B := (card_add_card_compl I).trans hcard
  suffices h : S.card ≤ Iᶜ.card by omega
  have hout (b : B) (hb : b ∈ S) (v : V) (hv : v ∈ I) : b ∉ L v :=
    fun h => mem_compl.mp hb (into v hv h)
  by_cases hsize : (S.card : ℝ) < 10*K
  · rcases S.eq_empty_or_nonempty with he | ⟨b,hb⟩
    · simp [he]
    have hsub : (univ.filter fun v => b ∈ L v) ⊆ Iᶜ := by
      intro v hv
      exact mem_compl.mpr fun hi => hout b hb v hi (mem_filter.mp hv).2
    exact (Nat.cast_le.mp (hsize.le.trans (hdeg b))).trans (card_le_card hsub)
  have low : (∑ _b ∈ S \ bad, (19/10 : ℝ)) ≤
      ∑ v ∈ Iᶜ, ∑ b ∈ S, ∑ c, (W v b c + W v c b) := by
    rw [sum_comm (s := Iᶜ) (t := S)]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
      (sdiff_subset (t := bad) (s := S)) fun b _ _ =>
        sum_nonneg fun v _ => sum_nonneg fun c _ => add_nonneg (hn v b c) (hn v c b))
    intro b hb
    obtain ⟨hb,hb'⟩ := mem_sdiff.mp hb
    refine le_trans (hmarg b hb') (le_of_eq (Eq.symm ?_))
    refine sum_subset (subset_univ Iᶜ) fun v _ hv => sum_eq_zero fun c _ => ?_
    have hnmem := hout b hb v (not_not.mp fun hi => hv (mem_compl.mpr hi))
    have h1 : W v b c = 0 := by_contra fun h => hnmem (hs v b c h).1
    have h2 : W v c b = 0 := by_contra fun h => hnmem (hs v c b h).2
    rw [h1,h2,add_zero]
  have high : (∑ v ∈ Iᶜ, ∑ b ∈ S, ∑ c, (W v b c + W v c b)) ≤
      ∑ v ∈ Iᶜ, (1 + ∑ b ∈ S, ∑ c ∈ S, W v b c) := by
    exact sum_le_sum fun v _ => (marginal_le_mass_add_block (W v) (hn v) S).trans
      (add_le_add_left (hm' v) _)
  rw [sum_const,nsmul_eq_mul] at low
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at high
  have hrest : (S.card : ℝ) ≤ (S \ bad).card + (bad.card : ℝ) := by
    exact_mod_cast (card_le_card_sdiff_add_card (s := S) (t := bad))
  have hbound := block S Iᶜ (by omega)
  have h : (S.card : ℝ) ≤ Iᶜ.card := by linarith [Nat.cast_nonneg (α := ℝ) S.card]
  exact_mod_cast h

end Cube1035
end

/- Marginal -/
section
/-!
Deterministic estimates from §7 of the spanning hypercube argument.
https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1035-spanning-hypercube/proof.md
-/

namespace Cube1035

variable {B : Type} [Fintype B]

/-- All matrices are in the units of the sum over the even roles, without
the factor 1/N. In these units the error in (27) and (29) is μ(c)/1000.
E and Ehat are the two means before fixing the auxiliary data, f and fhat
are their conditional analogues, P uses the corrected independent rows,
and W uses the final permutation. -/
def PairComparison (μ : B → ℝ) (bad : Finset B) (W : B → B → ℝ) : Prop :=
  (∀ b, 0 ≤ μ b) ∧ (∑ b, μ b) = 1 ∧
  (∀ b, 99/100 ≤ (Fintype.card B : ℝ) * μ b) ∧
  ∃ E Ehat f fhat P : B → B → ℝ,
    (∀ b c, Ehat b c ≤ 1001/1000 * μ c) ∧
    (∀ b ∉ bad, 149/100 + (Fintype.card B : ℝ) * μ b / 2 ≤
      ∑ c, (E b c + E c b)) ∧
    (∀ b c, E b c - μ c / 1000 ≤ f b c) ∧
    (∀ b c, fhat b c ≤ Ehat b c + μ c / 1000) ∧
    (∀ b c, 999/1000 * f b c ≤ P b c) ∧
    (∀ b c, P b c ≤ 1001/1000 * fhat b c) ∧
    (∀ b c, |W b c - P b c| ≤ μ c / 1000)

/-- Transfer from the balanced expected marginal to one realization by
summing the two coordinate slices, including the diagonal twice. -/
theorem marginal_transfer (μ : B → ℝ) (bad : Finset B) (W : B → B → ℝ)
    (h : PairComparison μ bad W) :
    (∀ b c, W b c ≤ 101/100 * μ c) ∧
    ∀ b ∉ bad, 19/10 ≤ ∑ c, (W b c + W c b) := by
  obtain ⟨hμ,h1,hfloor,E,Ehat,f,fhat,P,h22,h26,hl,hu,h28l,h28u,h29⟩ := h
  constructor
  · intro b c
    linarith only [hμ c,h22 b c,hu b c,h28u b c,(abs_le.mp (h29 b c)).2]
  have point (b c : B) : 999/1000 * E b c - 2/1000 * μ c ≤ W b c := by
    linarith only [hμ c,hl b c,h28l b c,(abs_le.mp (h29 b c)).1]
  intro b hb
  have slice (c : B) :
      999/1000 * (E b c + E c b) - 2/1000 * (μ c + μ b) ≤ W b c + W c b := by
    linarith only [point b c,point c b]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun c _ => slice c)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib (f := μ), h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at total
  linarith only [total,h26 b hb,hfloor b]


end Cube1035
end

/- Bound -/
section
namespace Cube1035
open Finset

variable {B V : Type} [Fintype B] [Fintype V]

/-- The complement has at least half the labels, each carrying almost
the uniform weight. This avoids dividing by the size of an empty type. -/
theorem half_mass (μ : B → ℝ) (h1 : ∑ c, μ c = 1)
    (hfloor : ∀ c, 999/1000 ≤ (Fintype.card B : ℝ) * μ c)
    (S : Finset B) (hS : 2*S.card ≤ Fintype.card B) :
    ∑ c ∈ S, μ c ≤ 501/1000 := by
  classical
  have hN : 0 < (Fintype.card B : ℝ) := by
    by_contra! h
    have h0 : Fintype.card B = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast h)
    have := Fintype.card_eq_zero_iff.mp h0
    simp at h1
  have ht := sum_le_sum (s := Sᶜ) fun c _ => hfloor c
  rw [sum_const,nsmul_eq_mul,← mul_sum] at ht
  have hc : (Fintype.card B : ℝ) ≤ 2 * Sᶜ.card := by
    exact_mod_cast (show Fintype.card B ≤ 2 * Sᶜ.card by
      have := card_add_card_compl S
      omega)
  have hm : ∑ c ∈ Sᶜ, μ c = 1 - ∑ c ∈ S, μ c := by
    linarith [S.sum_add_sum_compl μ]
  rw [hm] at ht
  apply le_of_mul_le_mul_left _ hN
  linarith

theorem rect_bound (μ : B → ℝ) (W : V → B → B → ℝ)
    (h1 : ∑ c, μ c = 1)
    (hfloor : ∀ c, 999/1000 ≤ (Fintype.card B : ℝ) * μ c)
    (hup : ∀ b c, ∑ v, W v b c ≤ 101/100 * μ c)
    (S : Finset B) (hS : 2*S.card ≤ Fintype.card B) :
    (∑ v, ∑ b ∈ S, ∑ c ∈ S, W v b c) ≤ 51/100 * (S.card : ℝ) := by
  rw [sum_comm]
  calc
    _ ≤ ∑ _b ∈ S, (51/100 : ℝ) := by
      refine sum_le_sum fun b _ => ?_
      rw [sum_comm]
      apply le_trans (sum_le_sum (s := S) fun c _ => hup b c)
      rw [← mul_sum]
      linarith [half_mass μ h1 hfloor S hS]
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

theorem small_sets {n : ℕ} (hn : 200000 ≤ n) (N : ℝ) (hN : 0 ≤ N) :
    10 * (N / (Real.exp (n / 10000) - 1)) ≤ N * Real.exp (-(n : ℝ) / 250000) := by
  have hd : (200000:ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 < Real.exp (n / 10000) - 1 := by
    linarith [Real.add_one_le_exp ((n:ℝ)/10000)]
  have he : 10 ≤ Real.exp (-(n:ℝ)/250000) * (Real.exp (n/10000) - 1) := by
    rw [mul_sub,← Real.exp_add, mul_one]
    have h := Real.exp_le_one_iff.mpr (by linarith : -(n : ℝ) / 250000 ≤ 0)
    linarith [Real.add_one_le_exp (-(n:ℝ)/250000+n/10000)]
  rw [← mul_div_assoc, div_le_iff₀ hm, mul_comm (10:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left he hN

end Cube1035
end

/- Cube -/
section
open Finset
namespace Cube1035
abbrev Word (n : ℕ) := Fin n → Bool
variable {n : ℕ}

def Ones (x : Word n) := univ.filter fun i => x i = true
def oddWord (x : Word n) : Prop := (Ones x).card % 2 = 1
instance (x : Word n) : Decidable (oddWord x) := by unfold oddWord; infer_instance
abbrev Left (n : ℕ) := {x : Word n // oddWord x}
abbrev Right (n : ℕ) := {x : Word n // ¬ oddWord x}
def edge (x y : Word n) : Prop := (univ.filter fun i => x i ≠ y i).card = 1

theorem edge.symm {x y : Word n} (h : edge x y) : edge y x := by
  simpa only [edge, ne_comm] using h

private lemma add_one {x y : Word n} (i : Fin n) (hi : x i = false) (hj : y i = true)
    (same : ∀ j, j ≠ i → x j = y j) : (Ones y).card = (Ones x).card + 1 := by
  have he : Ones y = insert i (Ones x) := by
    ext j
    by_cases h : j = i
    · simp [h,Ones,hj]
    · simp [Ones,h,same j h]
  rw [he, card_insert_of_notMem (by simp [Ones, hi])]

theorem flip_edge {x y : Word n} (h : edge x y) : oddWord x ↔ ¬ oddWord y := by
  obtain ⟨i,hi⟩ := card_eq_one.mp h
  have hd := (mem_filter.mp (hi.symm ▸ mem_singleton_self i :
      i ∈ univ.filter fun j => x j ≠ y j)).2
  have hs : ∀ j, j ≠ i → x j = y j := by
    intro j hj
    by_contra hne
    have hm : j ∈ univ.filter (fun j => x j ≠ y j) := mem_filter.mpr ⟨mem_univ _,hne⟩
    exact hj (mem_singleton.mp (hi ▸ hm))
  unfold oddWord
  cases hx : x i <;> cases hy : y i
  · simp [hx,hy] at hd
  · have := add_one i hx hy hs
    omega
  · have := add_one i hy hx fun j hj => (hs j hj).symm
    omega
  · simp [hx,hy] at hd

def toggle (i : Fin n) (x : Word n) : Word n := fun j => if j = i then !(x j) else x j
theorem toggle_twice (i : Fin n) (x : Word n) : toggle i (toggle i x) = x := by
  funext j
  by_cases h : j = i <;> simp [toggle,h]

theorem toggle_edge (i : Fin n) (x : Word n) : edge x (toggle i x) := by
  refine card_eq_one.mpr ⟨i, ?_⟩
  ext j
  by_cases h : j = i <;> simp [toggle,h]

def swapSides (i : Fin n) : Left n ≃ Right n where
  toFun x := ⟨toggle i x.val, (flip_edge (toggle_edge i x.val)).mp x.property⟩
  invFun y := ⟨toggle i y.val, (flip_edge (toggle_edge i y.val).symm).mpr y.property⟩
  left_inv x := Subtype.ext (toggle_twice i x.val)
  right_inv x := Subtype.ext (toggle_twice i x.val)

theorem card_word (n : ℕ) : Fintype.card (Word n) = 2^n := by
  simp [Word]

theorem balanced (hn : 0 < n) : Fintype.card (Left n) = Fintype.card (Right n) :=
  Fintype.card_congr (swapSides ⟨0,hn⟩)

theorem twice_right (hn : 0 < n) : 2 * Fintype.card (Right n) = 2^n := by
  have h := Fintype.card_congr (Equiv.sumCompl (oddWord (n := n)))
  rw [Fintype.card_sum,card_word] at h
  change Fintype.card (Left n) + Fintype.card (Right n) = _ at h
  rw [two_mul,← h,balanced hn]

def join (f : Left n ↪ Left n) (g : Right n ↪ Right n) : Word n ↪ Word n where
  toFun x := if h : oddWord x then (f ⟨x,h⟩).val else (g ⟨x,h⟩).val
  inj' := by
    intro x y he
    by_cases hx : oddWord x <;> by_cases hy : oddWord y <;> simp only [hx,hy,dite_eq_left,dite_eq_right,not_false_eq_true] at he
    · exact congrArg Subtype.val (f.injective (Subtype.ext he))
    · exact False.elim ((g ⟨y,hy⟩).property (he ▸ (f ⟨x,hx⟩).property))
    · exact False.elim ((g ⟨x,hx⟩).property (he.symm ▸ (f ⟨y,hy⟩).property))
    · exact congrArg Subtype.val (g.injective (Subtype.ext he))

theorem join_apply (f : Left n ↪ Left n) (g : Right n ↪ Right n) (x : Word n) :
    join f g x = if h : oddWord x then (f ⟨x,h⟩).val else (g ⟨x,h⟩).val := rfl

theorem assembled {V : Type} (G : SimpleGraph V) (e : Word n ≃ V)
    (f : Left n ↪ Left n) (g : Right n ↪ Right n)
    (hfg : ∀ u v, edge u.val v.val → G.Adj (e (f u).val) (e (g v).val)) :
    ∃ F : Word n ↪ V, ∀ x y, edge x y → G.Adj (F x) (F y) := by
  refine ⟨(join f g).trans e.toEmbedding, ?_⟩
  intro x y h
  change G.Adj (e (join f g x)) (e (join f g y))
  by_cases hx : oddWord x
  · have hy := (flip_edge h).mp hx
    simpa [join_apply,hx,hy] using hfg ⟨x,hx⟩ ⟨y,hy⟩ h
  · have hy := (flip_edge h.symm).mpr hx
    simpa [join_apply,hx,hy] using (hfg ⟨y,hy⟩ ⟨x,hx⟩ h.symm).symm

noncomputable def missed {A B : Type} [Fintype B] (R : A → B → Prop) (a : A) : ℕ := by
  classical
  exact (univ.filter fun b => ¬ R a b).card

lemma missed_bound {A B : Type} [Fintype A] [Fintype B] (G : SimpleGraph A)
    [DecidableRel G.Adj] (j : B → A) (hj : Function.Injective j) (a : A) :
    missed (fun x y => G.Adj x (j y)) a + G.degree a ≤ Fintype.card A := by
  classical
  let S := univ.filter fun y => ¬ G.Adj a (j y)
  let T := univ \ G.neighborFinset a
  have hst : S.card ≤ T.card := card_le_card_of_injOn j
    (fun y hy => mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_filter.mp hy).2
      ((G.mem_neighborFinset a _).mp h)⟩) hj.injOn
  have ht : T.card + G.degree a = Fintype.card A := by
    simpa [T] using card_sdiff_add_card_eq_card (subset_univ (G.neighborFinset a))
  have he : missed (fun x y => G.Adj x (j y)) a = S.card := by
    unfold missed
    apply congrArg Finset.card
    ext y
    simp [S]
  rw [he]
  omega

def Bip (n : ℕ) (ε : ℝ) : Prop :=
  ∀ R : Left n → Right n → Prop,
    (∀ a, (missed R a : ℝ) ≤ ε * Fintype.card (Right n)) →
    (∀ b, (missed (flip R) b : ℝ) ≤ ε * Fintype.card (Right n)) →
    ∃ (f : Left n ↪ Left n) (g : Right n ↪ Right n),
      ∀ u v, edge u.val v.val → R (f u) (g v)

def Goal : Prop := (
open scoped Classical in
letI := Classical.propDecidable;
∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ G : SimpleGraph (Fin (2 ^ n)), ∀ [DecidableRel G.Adj],
  (∀ v, (1 - c) * 2 ^ n < (G.degree v : ℝ)) →
  ∃ f : (Fin n → Bool) ↪ Fin (2 ^ n), ∀ u v,
    (Finset.univ.filter (fun i => u i ≠ v i)).card = 1 → G.Adj (f u) (f v)
)

/-- A fixed balanced split suffices. All missing neighbors, including the vertex
itself, can be charged to the original degree deficit. -/
theorem of_bip {ε : ℝ} (hε : 0 < ε) (d : ℕ) (hb : ∀ n, d ≤ n → Bip n ε) :
    Goal := by
  classical
  let c := min (ε / 2) ((2:ℝ)^(d+1))⁻¹
  refine ⟨c, by unfold c; positivity, ?_⟩
  intro n G inst hG
  have hG' (a : Fin (2^n)) : (1 - c) * 2^n < (G.degree a : ℝ) := by
    convert hG a using 1
    congr 2
    exact Subsingleton.elim _ _
  have hnd : d + 1 < n := by
    by_contra! hn
    let v : Fin (2^n) := ⟨0, by positivity⟩
    have hdeg := SimpleGraph.degree_lt_card_verts (G := G) v
    rw [Fintype.card_fin] at hdeg
    have hd : (G.degree v : ℝ) + 1 ≤ 2^n := by exact_mod_cast Nat.succ_le_of_lt hdeg
    have ht : c * 2^n ≤ 1 := calc
      _ ≤ ((2:ℝ)^(d+1))⁻¹ * 2^n :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ ((2:ℝ)^(d+1))⁻¹ * 2^(d+1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hn) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
    linarith! only [hd, ht, hG' v]
  let e : Word n ≃ Fin (2^n) :=
    Fintype.equivOfCardEq ((card_word n).trans (Fintype.card_fin _).symm)
  have hN : 2 * (Fintype.card (Right n) : ℝ) = 2^n := by
    exact_mod_cast twice_right (n := n) (by omega)
  have hsplit {B : Type} [Fintype B] (j : B → Fin (2^n)) (hj : Function.Injective j)
      (a : Fin (2^n)) :
      (missed (fun x y => G.Adj x (j y)) a : ℝ) ≤ ε * Fintype.card (Right n) := by
    have h := missed_bound G j hj a
    rw [Fintype.card_fin] at h
    have hm : (missed (fun x y => G.Adj x (j y)) a : ℝ) + G.degree a ≤ 2^n := by
      exact_mod_cast h
    have hc : c * 2^n ≤ ε / 2 * 2^n :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    have he : ε/2 * 2^n = ε * Fintype.card (Right n) := by rw [←hN, ←mul_assoc, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    linarith only [hm, hG' a, hc, he]
  let R : Left n → Right n → Prop := fun a b => G.Adj (e a.val) (e b.val)
  have hL (a) : (missed R a : ℝ) ≤ ε * Fintype.card (Right n) :=
    hsplit (fun b : Right n => e b.val) (e.injective.comp Subtype.val_injective) (e a.val)
  have hR (b) : (missed (flip R) b : ℝ) ≤ ε * Fintype.card (Right n) := by
    have heq : flip R = fun (y : Right n) (x : Left n) => G.Adj (e y.val) (e x.val) := by
      funext y x
      exact propext (G.adj_comm _ _)
    rw [heq]
    exact hsplit (fun a : Left n => e a.val) (e.injective.comp Subtype.val_injective) (e b.val)
  obtain ⟨f,g,hfg⟩ := hb n (by omega) R hL hR
  obtain ⟨F,hF⟩ := assembled G e f g hfg
  refine ⟨F, fun x y h => hF x y ?_⟩
  unfold edge
  refine Eq.trans (congrArg Finset.card ?_) h
  ext i
  simp

end Cube1035
end

/- Final -/
section
/-!
Reduction of Erdős 1035 to the simultaneous estimates of Sections 2–7 of
https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1035-spanning-hypercube/proof.md
-/

namespace Cube1035
open Finset
variable {n : ℕ}

noncomputable def lists (R : Left n → Right n → Prop) (f : Left n ↪ Left n)
    (v : Right n) : Finset (Right n) := by
  classical
  exact univ.filter fun b => ∀ u : Left n, edge u.val v.val → R (f u) b

@[simp] theorem mem_lists (R : Left n → Right n → Prop) (f : Left n ↪ Left n)
    (v b : Right n) : b ∈ lists R f v ↔ ∀ u : Left n, edge u.val v.val → R (f u) b := by
  classical
  simp [lists]

def estimates (n : ℕ) (R : Left n → Right n → Prop) : Prop :=
  ∃ (f : Left n ↪ Left n) (μ : Right n → ℝ) (W : Right n → Right n → Right n → ℝ)
    (bad : Finset (Right n)),
    (∑ c, μ c = 1) ∧
    (∀ c, 999/1000 ≤ (Fintype.card (Right n) : ℝ) * μ c) ∧
    (∀ v b c, 0 ≤ W v b c) ∧
    (∀ v b c, W v b c ≠ 0 → b ∈ lists R f v ∧ c ∈ lists R f v) ∧
    (∀ v, 99/100 ≤ ∑ b, ∑ c, W v b c) ∧
    (∀ v, (∑ b, ∑ c, W v b c) ≤ 1) ∧
    ((bad.card : ℝ) ≤ Fintype.card (Right n) / (Real.exp (n / 10000) - 1)) ∧
    (∀ b c, (∑ v, W v b c) ≤ 101/100 * μ c) ∧
    (∀ b ∉ bad, 19/10 ≤ ∑ v, ∑ c, (W v b c + W v c b)) ∧
    (∀ b, Fintype.card (Right n) * Real.exp (-(n:ℝ) / 250000) ≤
      ((univ.filter fun v => b ∈ lists R f v).card : ℝ))

theorem embed_of_estimates (hn : 200000 ≤ n) (R : Left n → Right n → Prop)
    (h : estimates n R) :
    ∃ (f : Left n ↪ Left n) (g : Right n ↪ Right n),
      ∀ u v, edge u.val v.val → R (f u) (g v) := by
  obtain ⟨f,μ,W,bad,h1,hfloor,hnn,hs,hm,hm',hbad,hup,hlo,hdeg⟩ := h
  obtain ⟨g,hg⟩ := match_lists (lists R f) rfl W _ bad hbad hnn hs hm hm'
    (rect_bound μ W h1 hfloor hup) hlo
    (fun b => (small_sets hn _ (Nat.cast_nonneg _)).trans (hdeg b))
  exact ⟨f,g, fun u v hv => (mem_lists R f v (g v)).mp (hg v) u hv⟩

/-- This is the remaining existence statement. -/
def Construction (ε : ℝ) : Prop :=
  ∃ d : ℕ, ∀ n, d ≤ n → ∀ R : Left n → Right n → Prop,
    (∀ a, (missed R a : ℝ) ≤ ε * Fintype.card (Right n)) →
    (∀ b, (missed (flip R) b : ℝ) ≤ ε * Fintype.card (Right n)) →
    estimates n R

theorem of_construction {ε : ℝ} (hε : 0 < ε) (h : Construction ε) : Goal := by
  obtain ⟨d,h⟩ := h
  refine of_bip hε (max 200000 d) ?_
  intro n hn R hL hR
  exact embed_of_estimates (le_trans (le_max_left _ _) hn) R
    (h n (le_trans (le_max_right _ _) hn) R hL hR)

end Cube1035
end

/- Height -/
section
/-! Deterministic part of the height construction in §2 of
https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1035-spanning-hypercube/proof.md
-/

namespace Cube1035.Height

abbrev Word (n : ℕ) := Fin n → Bool

variable {n : ℕ}

def ham (x y : Word n) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ y i).card

@[simp] theorem ham_self (x : Word n) : ham x x = 0 := by
  simp [ham]

theorem ham_comm (x y : Word n) : ham x y = ham y x := by
  simp only [ham, ne_comm]

theorem ham_le (x : Word n) (y : Word n) : ham x y ≤ n := by
  simpa [ham] using Finset.card_le_univ (Finset.univ.filter fun i => x i ≠ y i)

theorem ham_triangle (x y z : Word n) : ham x z ≤ ham x y + ham y z := by
  unfold ham
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro i hi
  obtain ⟨hu,hne⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_union.mpr ?_
  by_cases he : x i = y i
  · exact .inr (Finset.mem_filter.mpr ⟨hu, fun h => hne (he.trans h)⟩)
  · exact .inl (Finset.mem_filter.mpr ⟨hu, he⟩)

variable (J : ℕ) (bad : Word n → ℕ → Prop)

noncomputable def failures : Finset (Word n × ℕ) := by
  classical
  exact (Finset.univ ×ˢ Finset.range (J+1)).filter fun p => bad p.1 p.2

@[simp] theorem mem_failures {y : Word n} {j : ℕ} :
    (y,j) ∈ failures J bad ↔ j ≤ J ∧ bad y j := by
  simp [failures]

noncomputable def height (x : Word n) : ℕ :=
  (failures J bad).sup fun p => 1 + p.2 - ham x p.1

theorem height_le_iff (x : Word n) (a : ℕ) :
    height J bad x ≤ a ↔ ∀ y j, j ≤ J → bad y j → 1 + j ≤ a + ham x y := by
  unfold height
  rw [Finset.sup_le_iff]
  constructor
  · intro h y j hj hbad
    have h' := h (y,j) ((mem_failures J bad).mpr ⟨hj,hbad⟩)
    dsimp at h'
    omega
  · rintro h ⟨y,j⟩ hp
    obtain ⟨hj,hbad⟩ := (mem_failures J bad).mp hp
    have h' := h y j hj hbad
    dsimp
    omega

theorem height_ge_iff (x : Word n) {i : ℕ} (hi : 0 < i) :
    i ≤ height J bad x ↔ ∃ y j, j ≤ J ∧ bad y j ∧ i + ham x y ≤ 1 + j := by
  rw [show i ≤ height J bad x ↔ i - 1 < height J bad x by omega]
  unfold height
  rw [Finset.lt_sup_iff]
  constructor
  · rintro ⟨⟨y,j⟩,hp,h⟩
    obtain ⟨hj,hbad⟩ := (mem_failures J bad).mp hp
    dsimp at h
    exact ⟨y,j,hj,hbad,by omega⟩
  · rintro ⟨y,j,hj,hbad,h⟩
    exact ⟨(y,j),(mem_failures J bad).mpr ⟨hj,hbad⟩,by dsimp; omega⟩

theorem height_bound (x : Word n) : height J bad x ≤ J + 1 := by
  apply (height_le_iff J bad x _).mpr
  intro y j hj _
  omega

theorem height_dominates (x : Word n) {j : ℕ} (hj : j ≤ J) (hbad : bad x j) :
    1 + j ≤ height J bad x := by
  have h := (height_le_iff J bad x _).mp le_rfl x j hj hbad
  simpa using h

theorem good_at_height (x : Word n) (h : height J bad x ≤ J) :
    ¬ bad x (height J bad x) := by
  intro hf
  have := height_dominates J bad x h hf
  omega

theorem heights_bounded_iff :
    (∀ x, height J bad x ≤ J) ↔ ∀ x, ¬ bad x J := by
  constructor
  · intro h x hf
    have := height_dominates J bad x le_rfl hf
    exact (show ¬ (1 + J ≤ J) by omega) (this.trans (h x))
  · intro h x
    apply (height_le_iff J bad x J).mpr
    intro y j hj hf
    have hne : j ≠ J := fun he => h y (he ▸ hf)
    omega

theorem height_le_add (x y : Word n) :
    height J bad x ≤ height J bad y + ham x y := by
  apply (height_le_iff J bad x _).mpr
  intro z j hj hf
  have h := (height_le_iff J bad y _).mp le_rfl z j hj hf
  have htri := ham_triangle y x z
  rw [ham_comm y x] at htri
  omega

theorem height_lipschitz (x y : Word n) :
    Nat.dist (height J bad x) (height J bad y) ≤ ham x y := by
  have h := height_le_add J bad x y
  have h' := height_le_add J bad y x
  rw [ham_comm y x] at h'
  unfold Nat.dist
  omega

theorem height_adjacent {x y : Word n} (h : ham x y = 1) :
    Nat.dist (height J bad x) (height J bad y) ≤ 1 :=
  (height_lipschitz J bad x y).trans h.le

theorem height_shell_iff (x : Word n) {i : ℕ} (hi : 0 < i) :
    i ≤ height J bad x ↔
    ∃ s ≤ n, ∃ y, ham x y = s ∧ ∃ j ≤ J, i + s - 1 ≤ j ∧ bad y j := by
  rw [height_ge_iff J bad x hi]
  constructor
  · rintro ⟨y,j,hj,hf,hs⟩
    exact ⟨ham x y, ham_le x y, y, rfl, j, hj, by omega, hf⟩
  · rintro ⟨s,_,y,he,j,hj,hs,hf⟩
    exact ⟨y,j,hj,hf,by omega⟩

section Lists

variable {K A B : Type} (key : Word n → K) (near : K → K → Prop)
  (active : Word n → K → ℕ → Prop) (r : ℕ)

def candidate (v z : Word n) (j : ℕ) : Prop :=
  active z (key v) j ∧ ham v z ≤ r

def consulted (u z : Word n) (j : ℕ) (g : K) (k : ℕ) : Prop :=
  active z g k ∧ Nat.dist j k ≤ 1 ∧ near (key u) g ∧ ham u z ≤ r+1

theorem candidate_consulted
    (hkey : ∀ u v, ham u v = 1 → near (key u) (key v))
    {u v z : Word n} (h : ham u v = 1)
    (hc : candidate key active r v z (height J bad v)) :
    consulted key near active r u z (height J bad u) (key v) (height J bad v) := by
  obtain ⟨ha,hr⟩ := hc
  refine ⟨ha, height_adjacent J bad h, hkey u v h, ?_⟩
  have := ham_triangle u v z
  omega

def compatible (R : A → B → Prop) (pair : Word n → K → ℕ → B × B)
    (u : Word n) (j : ℕ) (a : A) : Prop :=
  ∀ (z : Word n) g k, consulted key near active r u z j g k →
    R a (pair z g k).1 ∧ R a (pair z g k).2

theorem candidate_available
    (hkey : ∀ u v, ham u v = 1 → near (key u) (key v))
    {R : A → B → Prop} {pair : Word n → K → ℕ → B × B}
    {v z : Word n} (hc : candidate key active r v z (height J bad v))
    {U : Type} (pos : U → Word n) (assign : U → A)
    (hchoice : ∀ i, compatible key near active r R pair (pos i)
      (height J bad (pos i)) (assign i)) :
    ∀ i, ham (pos i) v = 1 →
      R (assign i) (pair z (key v) (height J bad v)).1 ∧
      R (assign i) (pair z (key v) (height J bad v)).2 := by
  intro i hadj
  exact hchoice i z (key v) (height J bad v)
    (candidate_consulted J bad key near active r hkey hadj hc)

end Lists

end Cube1035.Height
end

/- Observation -/
section
namespace Cube1035
open Finset
variable {n : ℕ}

noncomputable def base {B : Type} [Fintype B] (μ : B → ℝ) (w : B × B) : ℝ :=
  μ w.2 / Fintype.card B

theorem base_sum {B : Type} [Fintype B] [Nonempty B] (μ : B → ℝ) (h1 : ∑ b, μ b = 1) :
    ∑ w, base μ w = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [base, ←sum_div, h1, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_one, div_self (by positivity : (Fintype.card B : ℝ) ≠ 0)]

structure Observation (B : Type) where
  len : ℕ
  J : (Fin len → B × B) → ℝ
  T : ℝ
  m : ℝ

namespace Observation
variable {B : Type} [Fintype B] [DecidableEq B]

noncomputable def weight (o : Observation B) (n : ℕ) (μ : B → ℝ) (b c : B) : ℝ :=
  Cap.capped o.J o.m (Real.exp (0.0001 * n)) (base μ) (b,c)

/-- Likelihood bounds (18), (19) at a realized observation. -/
structure Valid (o : Observation B) (n : ℕ) (μ : B → ℝ) (L : Finset B) : Prop where
  length_pos : 0 < o.len
  ref_pos : 0 < o.T
  nonneg : ∀ x, 0 ≤ o.J x
  total : ∑ x, o.J x = o.m
  obs : o.T * Real.exp (-(1/1000000000) * n * o.len) ≤ o.m
  dom : ∀ x, o.J x ≤ o.T * Real.exp ((2/1000000000) * n * o.len + (1/10^35) * o.len) *
    ∏ i, base μ (x i)
  supp : ∀ x, o.J x ≠ 0 → ∀ i, (x i).1 ∈ L ∧ (x i).2 ∈ L

theorem weight_bounds [Nonempty B] (o : Observation B) (hd : 1004017 ≤ n)
    (μ : B → ℝ) (h1 : ∑ b, μ b = 1) (hμ : ∀ b, 0 < μ b) (L : Finset B)
    (h : Valid o n μ L) :
    (∀ b c, 0 ≤ weight o n μ b c) ∧
    (∀ b c, weight o n μ b c ≠ 0 → b ∈ L ∧ c ∈ L) ∧
    99/100 ≤ ∑ b, ∑ c, weight o n μ b c ∧
    (∑ b, ∑ c, weight o n μ b c) ≤ 1 := by
  have hq (w : B × B) : 0 < base μ w := div_pos (hμ _) (by positivity)
  have hl := Cap.observation_mass o.J (base μ) h.length_pos hd h.ref_pos h.nonneg
    h.total hq (base_sum μ h1) h.obs h.dom
  obtain ⟨hu,hb⟩ := Cap.observation_law o.J (base μ) h.length_pos
    (Real.exp_pos (0.0001 * n)).le h.nonneg h.total (fun w => (hq w).le)
    (A := fun w => w.1 ∈ L ∧ w.2 ∈ L) h.supp
  rw [Fintype.sum_prod_type] at hl hu
  exact ⟨fun b c => (hb (b,c)).1, fun b c => (hb (b,c)).2.2.2, hl, hu⟩

end Observation

theorem candidate_mem_lists {K : Type} (R : Left n → Right n → Prop)
    (f : Left n ↪ Left n) (J : ℕ) (bad : Word n → ℕ → Prop)
    (key : Word n → K) (near : K → K → Prop) (active : Word n → K → ℕ → Prop)
    (r : ℕ) (pair : Word n → K → ℕ → Right n × Right n)
    (hk : ∀ u v, Height.ham u v = 1 → near (key u) (key v))
    (hchoice : ∀ u : Left n, Height.compatible key near active r R pair u.val
      (Height.height J bad u.val) (f u)) (v : Right n) (z : Word n)
    (hz : Height.candidate key active r v.val z (Height.height J bad v.val)) :
    let w := pair z (key v.val) (Height.height J bad v.val)
    w.1 ∈ lists R f v ∧ w.2 ∈ lists R f v := by
  have h := Height.candidate_available J bad key near active r hk hz
    (fun u : Left n => u.val) f hchoice
  simp only [mem_lists]
  exact ⟨fun u hu => (h u hu).1, fun u hu => (h u hu).2⟩

end Cube1035
end

/- Balance -/
section
/-! The finite balancing map of §6 of the spanning hypercube argument.
https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1035-spanning-hypercube/proof.md
-/

namespace Cube1035.Balance

open Finset

noncomputable section

def uniform (B : Type) [Fintype B] : ℝ := 1 / (Fintype.card B : ℝ)

variable {B : Type} [Fintype B] [Nonempty B] {δ M η : ℝ} {μ H : B → ℝ}

theorem uniform_pos (B : Type) [Fintype B] [Nonempty B] : 0 < uniform B := by
  unfold uniform
  positivity

theorem sum_uniform (B : Type) [Fintype B] [Nonempty B] :
    (∑ _ : B, uniform B) = 1 := by
  have h : (Fintype.card B : ℝ) ≠ 0 := by positivity
  rw [sum_const, card_univ, nsmul_eq_mul, uniform, ← mul_div_assoc, mul_one, div_self h]

def Admissible (δ M : ℝ) (μ : B → ℝ) : Prop :=
  (∑ b, μ b) = 1 ∧ ∀ b, (1-δ) * uniform B ≤ μ b ∧ μ b ≤ M * uniform B

def loss (μ H : B → ℝ) (b : B) : ℝ :=
  max (uniform B + μ b - H b) 0

def refund (M : ℝ) (μ H : B → ℝ) (b : B) : ℝ :=
  min (2 * loss μ H b) ((M-1) / (Fintype.card B : ℝ))

def total (M : ℝ) (μ H : B → ℝ) : ℝ :=
  ∑ b, refund M μ H b

def balance (M : ℝ) (μ H : B → ℝ) (b : B) : ℝ :=
  (1 - total M μ H) * uniform B + refund M μ H b

theorem uniform_admissible (B : Type) [Fintype B] [Nonempty B] (hδ : 0 ≤ δ) (hM : 1 < M) :
    Admissible δ M (fun _ : B => uniform B) := by
  refine ⟨sum_uniform B, fun _ => ⟨?_, ?_⟩⟩
  · exact mul_le_of_le_one_left (uniform_pos B).le (by linarith)
  · exact le_mul_of_one_le_left (uniform_pos B).le hM.le

theorem sum_loss_le (hμ : Admissible δ M μ) (hδ : δ ≤ 1/1000)
    (hη : 4*η ≤ δ/4) (hl : 2*(1-η) ≤ ∑ b, H b)
    (hu : ∀ b, H b ≤ (1+η) * (uniform B + μ b)) :
    (∑ b, loss μ H b) ≤ δ/4 := by
  have htot : (∑ b, (1+η) * (uniform B + μ b)) = (1+η) * (1+1) := by
    rw [← mul_sum, sum_add_distrib, sum_uniform, hμ.1]
  have hη0 : 0 ≤ η := by
    have := hl.trans ((sum_le_sum fun b _ => hu b).trans_eq htot)
    linarith
  have hsum : (∑ b, loss μ H b) ≤ ∑ b, ((1+η) * (uniform B + μ b) - H b) := by
    refine sum_le_sum fun b _ => max_le ?_ (sub_nonneg.mpr (hu b))
    have hμ0 : 0 ≤ μ b :=
      (mul_nonneg (by linarith : 0 ≤ 1-δ) (uniform_pos B).le).trans (hμ.2 b).1
    exact sub_le_sub_right (le_mul_of_one_le_left
      (add_nonneg (uniform_pos B).le hμ0) (by linarith)) _
  rw [sum_sub_distrib, htot] at hsum
  linarith

theorem refund_nonneg (hM : 1 < M) (μ H : B → ℝ) (b : B) : 0 ≤ refund M μ H b := by
  exact le_min (mul_nonneg (by norm_num) (le_max_right _ _))
    (div_nonneg (sub_nonneg.mpr hM.le) (by positivity))

theorem total_nonneg (hM : 1 < M) (μ H : B → ℝ) : 0 ≤ total M μ H :=
  sum_nonneg fun b _ => refund_nonneg hM μ H b

omit [Nonempty B] in
theorem total_le (M : ℝ) (hloss : (∑ b, loss μ H b) ≤ δ/4) :
    total M μ H ≤ δ/2 := by
  have hsum : total M μ H ≤ ∑ b, 2 * loss μ H b :=
    sum_le_sum fun b _ => min_le_left _ _
  rw [← mul_sum] at hsum
  linarith

theorem balance_admissible (hM : 1 < M) (hδ : 0 ≤ δ)
    (hloss : (∑ b, loss μ H b) ≤ δ/4) :
    Admissible δ M (balance M μ H) := by
  constructor
  · unfold balance
    rw [sum_add_distrib, ← mul_sum, sum_uniform, mul_one]
    change 1 - total M μ H + total M μ H = 1
    exact sub_add_cancel _ _
  · intro b
    have h0 := uniform_pos B
    have hl : (1-δ) * uniform B ≤ (1 - total M μ H) * uniform B :=
      mul_le_mul_of_nonneg_right (by linarith [total_le M hloss]) h0.le
    refine ⟨hl.trans (le_add_of_nonneg_right (refund_nonneg hM μ H b)),?_⟩
    have hu : refund M μ H b ≤ (M-1) * uniform B := by
      rw [uniform, ← mul_div_assoc, mul_one]
      exact min_le_right _ _
    have ht := mul_le_of_le_one_left h0.le (sub_le_self 1 (total_nonneg hM μ H))
    unfold balance
    linarith

theorem balance_mapsTo (H : (B → ℝ) → B → ℝ) (hM : 1 < M)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/1000) (hη : 4*η ≤ δ/4)
    (hl : ∀ μ, Admissible δ M μ → 2*(1-η) ≤ ∑ b, H μ b)
    (hu : ∀ μ, Admissible δ M μ → ∀ b, H μ b ≤ (1+η) * (uniform B + μ b)) :
    Set.MapsTo (fun μ => balance M μ (H μ)) {μ | Admissible δ M μ} {μ | Admissible δ M μ} :=
  fun μ hμ => balance_admissible hM hδ
    (sum_loss_le hμ hδ' hη (hl μ hμ) (hu μ hμ))

theorem fixed_marginal (hM : 1 < M) (hδ' : δ ≤ 1/1000)
    (hloss : (∑ b, loss μ H b) ≤ δ/4)
    (hfix : balance M μ H = μ) :
    ∃ bad : Finset B, (bad.card : ℝ) ≤ Fintype.card B / (M-1) ∧
      ∀ b ∉ bad, (1.5-δ/4)*uniform B + 0.5*μ b ≤ H b := by
  classical
  let cap := (M-1) / (Fintype.card B : ℝ)
  let bad := univ.filter fun b => cap ≤ 2 * loss μ H b
  have htotal := total_le M hloss
  refine ⟨bad, ?_, ?_⟩
  · have hsum : (bad.card : ℝ) * cap ≤ 1 := by
      calc
        _ = ∑ _ ∈ bad, cap := by rw [sum_const, nsmul_eq_mul]
        _ = ∑ b ∈ bad, refund M μ H b :=
          sum_congr rfl fun b hb => (min_eq_right (mem_filter.mp hb).2).symm
        _ ≤ total M μ H :=
          sum_le_sum_of_subset_of_nonneg (subset_univ bad) fun b _ _ => refund_nonneg hM μ H b
        _ ≤ 1 := by linarith
    have hp : 0 < (Fintype.card B : ℝ) := by positivity
    unfold cap at hsum
    rw [← mul_div_assoc, div_le_iff₀ hp, one_mul] at hsum
    exact (le_div_iff₀ (sub_pos.mpr hM)).mpr hsum
  · intro b hb
    have hlow : 2 * loss μ H b < cap :=
      lt_of_not_ge fun h => hb (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hfixb : (1 - total M μ H) * uniform B + refund M μ H b = μ b :=
      congrFun hfix b
    have href : refund M μ H b = 2 * loss μ H b := min_eq_left hlow.le
    rw [href] at hfixb
    have hl : uniform B + μ b - H b ≤ loss μ H b := le_max_left _ _
    have htu := mul_le_mul_of_nonneg_right htotal (uniform_pos B).le
    linarith

omit [Nonempty B] in
theorem continuousOn_balance (M : ℝ) {S : Set (B → ℝ)} {F : (B → ℝ) → B → ℝ}
    (hF : ContinuousOn F S) : ContinuousOn (fun μ => balance M μ (F μ)) S := by
  have hr (b : B) : ContinuousOn (fun μ => refund M μ (F μ) b) S := by
    have he : ContinuousOn (fun μ : B → ℝ => μ b) S := (continuous_apply b).continuousOn
    have hh : ContinuousOn (fun μ => F μ b) S := continuousOn_pi.mp hF b
    have hl : ContinuousOn (fun μ => loss μ (F μ) b) S :=
      ((continuousOn_const.add he).sub hh).sup continuousOn_const
    exact (continuousOn_const.mul hl).inf continuousOn_const
  have ht : ContinuousOn (fun μ => total M μ (F μ)) S :=
    continuousOn_finsetSum univ fun b _ => hr b
  exact continuousOn_pi.mpr fun b =>
    ((continuousOn_const.sub ht).mul continuousOn_const).add (hr b)

omit [Nonempty B] in
theorem compact_admissible (B : Type) [Fintype B] (δ M : ℝ) :
    IsCompact {μ : B → ℝ | Admissible δ M μ} := by
  have he : {μ : B → ℝ | Admissible δ M μ} =
      Set.Icc (fun _ : B => (1-δ) * uniform B) (fun _ => M * uniform B) ∩
        {μ : B → ℝ | (∑ b, μ b) = 1} := by
    ext μ
    exact ⟨fun h => ⟨⟨fun b => (h.2 b).1, fun b => (h.2 b).2⟩, h.1⟩,
           fun h => ⟨h.2, fun b => ⟨h.1.1 b, h.1.2 b⟩⟩⟩
  have hs : Continuous (fun μ : B → ℝ => ∑ b, μ b) :=
    continuous_finsetSum univ fun b _ => continuous_apply b
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_eq hs continuous_const)

omit [Nonempty B] in
theorem convex_admissible (B : Type) [Fintype B] (δ M : ℝ) :
    Convex ℝ {μ : B → ℝ | Admissible δ M μ} := by
  intro x hx y hy a c ha hc hac
  constructor
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hx.1, hy.1, mul_one, hac]
  · intro b
    change _ ≤ a * x b + c * y b ∧ a * x b + c * y b ≤ _
    constructor
    · have h := add_le_add (mul_le_mul_of_nonneg_left (hx.2 b).1 ha)
        (mul_le_mul_of_nonneg_left (hy.2 b).1 hc)
      rwa [← add_mul, hac, one_mul] at h
    · have h := add_le_add (mul_le_mul_of_nonneg_left (hx.2 b).2 ha)
        (mul_le_mul_of_nonneg_left (hy.2 b).2 hc)
      rwa [← add_mul, hac, one_mul] at h


end
end Cube1035.Balance
end

/- Aux -/
section
namespace Cube1035.Aux
open Finset Balance
noncomputable section
variable {A B I Ω : Type} [Fintype B] [Fintype I] [Fintype Ω]

def fail (P : Prop) : ℝ := by
  classical
  exact if P then 0 else 1

lemma fail_nonneg (P : Prop) : 0 ≤ fail P := by
  unfold fail
  split <;> simp

lemma fail_le (P : Prop) : fail P ≤ 1 := by
  unfold fail
  split <;> simp

lemma union (P : I → Prop) : fail (∀ i, P i) ≤ ∑ i, fail (P i) := by
  by_cases h : ∀ i, P i
  · simp [fail,h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    refine (fail_le _).trans ?_
    have hs := single_le_sum (f := fun j => fail (P j)) (fun j _ => fail_nonneg (P j))
      (mem_univ i)
    simpa only [fail,hi,ite_false] using hs

def loss (R : A → B → Prop) (f : I → A) (μ : B → ℝ) :=
  ∑ b, μ b * fail (∀ i, R (f i) b)

def ξ (R : A → B → Prop) (f : I → A) (μ : B → ℝ) :=
  (1-loss R f (fun _ => uniform B)) * (1-loss R f μ)

omit [Fintype I] in
lemma loss_nonneg (R : A → B → Prop) (f : I → A) {μ : B → ℝ} (hμ : ∀ b, 0 ≤ μ b) :
    0 ≤ loss R f μ := sum_nonneg fun b _ => mul_nonneg (hμ b) (fail_nonneg _)

omit [Fintype I] in
lemma loss_le (R : A → B → Prop) (f : I → A) {μ : B → ℝ} (hμ : ∀ b, 0 ≤ μ b)
    (h1 : ∑ b, μ b = 1) : loss R f μ ≤ 1 := by
  refine le_trans (sum_le_sum (s := univ) (fun b _ =>
    mul_le_of_le_one_right (hμ b) (fail_le (∀ i, R (f i) b)))) h1.le

variable [Nonempty B]

lemma single_miss (R : A → B → Prop) (a : A) {ε : ℝ}
    (ha : (missed R a : ℝ) ≤ ε * Fintype.card B) :
    (∑ b, uniform B * fail (R a b)) ≤ ε := by
  classical
  rw [←mul_sum, uniform, one_div,inv_mul_le_iff₀ (by positivity : (0:ℝ)<Fintype.card B)]
  simp only [fail, ← ite_not (R a _), ←sum_filter, sum_const,nsmul_eq_mul,mul_one]
  rw [mul_comm]
  exact ha

lemma uniform_loss (R : A → B → Prop) (f : I → A) {ε : ℝ}
    (ha : ∀ a, (missed R a : ℝ) ≤ ε * Fintype.card B) :
    loss R f (fun _ => uniform B) ≤ Fintype.card I * ε := by
  calc
    _ ≤ ∑ b, uniform B * ∑ i, fail (R (f i) b) :=
      sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (union _) (uniform_pos B).le
    _ = ∑ i, ∑ b, uniform B * fail (R (f i) b) := by simp_rw [mul_sum]; rw [sum_comm]
    _ ≤ ∑ _ : I, ε := sum_le_sum fun i _ => single_miss R (f i) (ha _)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

omit [Fintype I] in
lemma loss_le_uniform_add (R : A → B → Prop) (f : I → A) {δ M : ℝ} {μ : B → ℝ}
    (hδ : 0 ≤ δ) (hμ : Admissible δ M μ) :
    loss R f μ ≤ loss R f (fun _ => uniform B) + δ := by
  have hs := sum_le_sum (s := univ) (fun b _ =>
    mul_le_of_le_one_right (sub_nonneg.mpr (hμ.2 b).1) (fail_le (∀ i, R (f i) b)))
  simp only [sub_mul, mul_assoc, sum_sub_distrib, ←mul_sum,hμ.1,sum_uniform] at hs
  have h0 := loss_nonneg R f (fun _ => (uniform_pos B).le)
  unfold loss at h0 ⊢
  simp only [←mul_sum] at h0 ⊢
  linarith only [hs,mul_nonneg hδ h0]

omit [Nonempty B] in
/-- Uniform one-coordinate marginals are sufficient for this expectation.
Independence among the entries is not needed. -/
lemma ave_loss [Fintype A] [Nonempty A] (R : A → B → Prop)
    (f : Ω → I → A) (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o)
    (hunif : ∀ i (g : A → ℝ), ∑ o, w o * g (f o i) = ∑ a, uniform A * g a)
    {ε : ℝ} (hm : ∀ b, (missed (flip R) b : ℝ) ≤ ε * Fintype.card A)
    {μ : B → ℝ} (hμ : ∀ b, 0 ≤ μ b) (h1 : ∑ b, μ b = 1) :
    ∑ o, w o * loss R (f o) μ ≤ Fintype.card I * ε := by
  have hb (b : B) : ∑ o, w o * fail (∀ i, R (f o i) b) ≤ Fintype.card I * ε := calc
    _ ≤ ∑ o, w o * ∑ i, fail (R (f o i) b) :=
      sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (union _) (hw o)
    _ = ∑ i, ∑ o, w o * fail (R (f o i) b) := by simp_rw [mul_sum]; rw [sum_comm]
    _ ≤ ∑ _ : I, ε := by
      refine sum_le_sum fun i _ => ?_
      rw [hunif i (fun a => fail (R a b))]
      exact single_miss (flip R) b (hm b)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]
  unfold loss
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ b, μ b * (Fintype.card I * ε) := by
      refine sum_le_sum fun b _ => ?_
      simp_rw [mul_left_comm (w _) (μ b), ←mul_sum]
      exact mul_le_mul_of_nonneg_left (hb b) (hμ b)
    _ = _ := by rw [← sum_mul,h1,one_mul]

lemma inv_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y ≤ 1/2) :
    0 < (1-x)*(1-y) ∧ ((1-x)*(1-y))⁻¹ - 1 ≤ 2*(x+y) := by
  have ha : 1/2 ≤ (1-x)*(1-y) := by nlinarith
  have hb : 0 < (1-x)*(1-y) := by linarith
  refine ⟨hb, ?_⟩
  rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hb]
  nlinarith only [mul_nonneg hx hy,
    mul_le_mul_of_nonneg_right ha (add_nonneg hx hy)]

/-- Pointwise and mean normalization estimates (4) with the parameters
used for the 801 neighboring keys and the ordered tuples. -/
theorem normalizer [Fintype A] [Nonempty A] (R : A → B → Prop)
    (f : Ω → I → A) (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o)
    (hunif : ∀ i (g : A → ℝ), ∑ o, w o * g (f o i) = ∑ a, uniform A * g a)
    (hi : (Fintype.card I : ℝ) ≤ 801 * 10^14)
    (ha : ∀ a, (missed R a : ℝ) ≤ 1 / 10^200 * Fintype.card B)
    (hb : ∀ b, (missed (flip R) b : ℝ) ≤ 1 / 10^200 * Fintype.card A)
    {M : ℝ} {μ : B → ℝ} (hμ : Admissible (1/10^40) M μ) :
    (∀ o, 0 < ξ R (f o) μ ∧ (ξ R (f o) μ)⁻¹ ≤ Real.exp (1/10^35)) ∧
    (∑ o, w o * ((ξ R (f o) μ)⁻¹ - 1)) ≤ 1 / 10^180 := by
  have hn (b : B) : 0 ≤ μ b :=
    le_trans (mul_nonneg (by norm_num) (uniform_pos B).le) (hμ.2 b).1
  let a := fun o => loss R (f o) (fun _ => uniform B)
  let b := fun o => loss R (f o) μ
  have hsmall (o) : a o + b o ≤ 1/10^36 := by
    unfold a b
    linarith only [hi,uniform_loss R (f o) ha,loss_le_uniform_add R (f o) (by norm_num) hμ]
  have hbound (o) : 0 < ξ R (f o) μ ∧
      (ξ R (f o) μ)⁻¹ - 1 ≤ 2*(a o+b o) :=
    inv_le (loss_nonneg R (f o) fun _ => (uniform_pos B).le)
      (loss_nonneg R (f o) hn) ((hsmall o).trans (by norm_num))
  constructor
  · intro o
    refine ⟨(hbound o).1,?_⟩
    linarith only [(hbound o).2,hsmall o,Real.add_one_le_exp (1/10^35)]
  · apply le_trans (sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hbound o).2 (hw o))
    have h1 := ave_loss R f w hw hunif hb (fun _ => (uniform_pos B).le) (sum_uniform B)
    have h2 := ave_loss R f w hw hunif hb hn hμ.1
    simp_rw [mul_left_comm (w _) 2,←mul_sum, mul_add (w _),sum_add_distrib]
    unfold a b
    linarith only [h1,h2,hi]

end
end Cube1035.Aux
end

/- Mix -/
section
/-!
Mixing estimate in §4 of the spanning hypercube argument.
https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1035-spanning-hypercube/proof.md
The contraction follows from the elementary inequality 2xy ≤ x² + y²
applied to the nonnegative remainder of the Gram matrix.
-/

namespace Cube1035.Mix

open Finset

variable {B : Type} [Fintype B]

noncomputable def step (R : B → B → ℝ) (f : B → ℝ) (i : B) : ℝ :=
  ∑ j, R i j * f j

noncomputable def gram (R : B → B → ℝ) (j k : B) : ℝ := ∑ i, R i j * R i k

theorem sum_step (R : B → B → ℝ) (hcol : ∀ j, ∑ i, R i j = 1)
    (f : B → ℝ) : ∑ i, step R f i = ∑ j, f j := by
  unfold step
  rw [sum_comm]
  simp_rw [← sum_mul, hcol, one_mul]

theorem gram_row (R : B → B → ℝ)
    (hrow : ∀ i, ∑ j, R i j = 1) (hcol : ∀ j, ∑ i, R i j = 1) (j : B) :
    ∑ k, gram R j k = 1 := by
  unfold gram
  rw [sum_comm]
  simp_rw [← mul_sum, hrow, mul_one, hcol]

theorem energy (R : B → B → ℝ) (f : B → ℝ) :
    (∑ i, step R f i ^ 2) = ∑ j, ∑ k, gram R j k * (f j * f k) := by
  unfold step gram
  simp_rw [sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring

variable [Nonempty B]

/-- On vectors of sum zero, the constant part of the Gram matrix
contributes zero to the energy. -/
theorem contraction (R : B → B → ℝ)
    (hrow : ∀ i, ∑ j, R i j = 1) (hcol : ∀ j, ∑ i, R i j = 1)
    {τ : ℝ} (hg : ∀ j k, τ / (Fintype.card B : ℝ) ≤ ∑ i, R i j * R i k)
    (f : B → ℝ) (hf : ∑ i, f i = 0) :
    (∑ i, step R f i ^ 2) ≤ (1-τ) * ∑ i, f i ^ 2 := by
  let a := τ / (Fintype.card B : ℝ)
  let T := fun j k => gram R j k - a
  have hN : (Fintype.card B : ℝ) ≠ 0 := by positivity
  have ht (j k) : 0 ≤ T j k := sub_nonneg.mpr (hg j k)
  have hsym (j k) : T j k = T k j := by
    unfold T gram
    exact congrArg (· - a) (sum_congr rfl fun i _ => mul_comm _ _)
  have hrows (j) : ∑ k, T j k = 1 - τ := by
    unfold T a
    rw [sum_sub_distrib, gram_row R hrow hcol, sum_const, card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hN]
  have eq : (∑ i, step R f i ^ 2) = ∑ j, ∑ k, T j k * (f j * f k) := by
    rw [energy]
    refine sum_congr rfl fun j _ => ?_
    unfold T
    simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, hf, mul_zero, sub_zero]
  have bound (j k : B) : T j k * (f j * f k) ≤
      T j k * (f j ^ 2) / 2 + T k j * (f k ^ 2) / 2 := by
    rw [hsym k j]
    linarith only [mul_nonneg (ht j k) (sq_nonneg (f j - f k))]
  have half : (∑ j, ∑ k, T j k * f j ^ 2 / 2) = (1-τ) * (∑ i, f i ^ 2) / 2 := by
    simp_rw [div_eq_mul_inv, ← sum_mul, hrows, ← mul_sum]
  rw [eq]
  refine (sum_le_sum fun j _ => sum_le_sum fun k _ => bound j k).trans ?_
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun j k => T k j * f k ^ 2 / 2), half]
  exact le_of_eq (by ring)


omit [Nonempty B] in
theorem step_shift (R : B → B → ℝ) (hrow : ∀ i, ∑ j, R i j = 1)
    (f : B → ℝ) (a : ℝ) (i : B) :
    step R (fun j => f j - a) i = step R f i - a := by
  unfold step
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hrow, one_mul]

variable [DecidableEq B]

noncomputable def walk (R : B → B → ℝ) : ℕ → B → B → ℝ
  | 0, i, j => if i = j then 1 else 0
  | l + 1, i, j => ∑ k, R i k * walk R l k j

section
omit [Nonempty B]

theorem walk_nonneg (R : B → B → ℝ) (hn : ∀ i j, 0 ≤ R i j)
    (l : ℕ) (i j : B) : 0 ≤ walk R l i j := by
  induction l generalizing i with
  | zero => rw [walk]; split <;> simp
  | succ l ih =>
    rw [walk]
    exact sum_nonneg fun k _ => mul_nonneg (hn i k) (ih k)

theorem walk_row (R : B → B → ℝ) (hrow : ∀ i, ∑ j, R i j = 1)
    (l : ℕ) (i : B) : ∑ j, walk R l i j = 1 := by
  induction l generalizing i with
  | zero => simp [walk]
  | succ l ih =>
    simp only [walk]
    rw [sum_comm]
    simp_rw [← mul_sum, ih, mul_one, hrow]

theorem walk_col (R : B → B → ℝ) (hcol : ∀ j, ∑ i, R i j = 1)
    (l : ℕ) (j : B) : ∑ i, walk R l i j = 1 := by
  induction l with
  | zero => simp [walk]
  | succ l ih => exact (sum_step R hcol (fun i => walk R l i j)).trans ih

/-- Every positive power has the same pointwise upper bound as the kernel. -/
theorem walk_le (R : B → B → ℝ) (hn : ∀ i j, 0 ≤ R i j)
    (hcol : ∀ j, ∑ i, R i j = 1) {p : ℝ} (hcap : ∀ i j, R i j ≤ p)
    {l : ℕ} (hl : 0 < l) (i j : B) : walk R l i j ≤ p := by
  cases l with
  | zero => omega
  | succ l =>
    rw [walk]
    exact (sum_le_sum (s := univ) fun k _ =>
      mul_le_mul_of_nonneg_right (hcap i k) (walk_nonneg R hn l k j)).trans_eq
        (by rw [← mul_sum, walk_col R hcol, mul_one])

/-- Split a walk at any prescribed time. -/
theorem walk_add (R : B → B → ℝ) (l m : ℕ) (i j : B) :
    walk R (l+m) i j = ∑ k, walk R l i k * walk R m k j := by
  induction l generalizing i with
  | zero => simp [walk]
  | succ l ih =>
    rw [Nat.succ_add, walk]
    simp only [ih, walk, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]

end

theorem walk_energy (R : B → B → ℝ)
    (hrow : ∀ i, ∑ j, R i j = 1) (hcol : ∀ j, ∑ i, R i j = 1)
    {τ : ℝ} (ht : τ ≤ 1) (hg : ∀ j k, τ / (Fintype.card B : ℝ) ≤ ∑ i, R i j * R i k)
    (l : ℕ) (j : B) :
    (∑ i, (walk R l i j - 1 / (Fintype.card B : ℝ)) ^ 2) ≤ (1-τ)^l := by
  let a := 1 / (Fintype.card B : ℝ)
  let f := fun n i => walk R n i j - a
  have hz (n : ℕ) : ∑ i, f n i = 0 := by
    have hN : (Fintype.card B : ℝ) ≠ 0 := by positivity
    unfold f a
    rw [sum_sub_distrib, walk_col R hcol, sum_const, card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hN, sub_self]
  change (∑ i, f l i ^ 2) ≤ _
  induction l with
  | zero =>
    calc
      _ = ∑ i, (f 0 i * walk R 0 i j - f 0 i * a) := by
        exact sum_congr rfl fun i _ => by rw [sq, ← mul_sub]
      _ = f 0 j := by
        rw [sum_sub_distrib, ← sum_mul, hz, zero_mul, sub_zero]
        simp [walk]
      _ ≤ _ := by
        have ha : 0 ≤ a := by unfold a; positivity
        simp [f, walk, ha]
  | succ l ih =>
    have heq (i : B) : f (l+1) i = step R (f l) i := by
      exact (step_shift R hrow (fun k => walk R l k j) a i).symm
    simp_rw [heq, pow_succ' (1-τ)]
    exact (contraction R hrow hcol hg (f l) (hz l)).trans
      (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr ht))

theorem walk_mixing (R : B → B → ℝ)
    (hrow : ∀ i, ∑ j, R i j = 1) (hcol : ∀ j, ∑ i, R i j = 1)
    {τ : ℝ} (ht : τ ≤ 1) (hg : ∀ j k, τ / (Fintype.card B : ℝ) ≤ ∑ i, R i j * R i k)
    (l : ℕ) (i j : B) :
    (walk R l i j - 1 / (Fintype.card B : ℝ)) ^ 2 ≤ (1-τ)^l :=
  (single_le_sum (f := fun i => (walk R l i j - 1 / (Fintype.card B : ℝ)) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans (walk_energy R hrow hcol ht hg l j)


/-- At lengths d^7 and d^7 - 1 the error is at most exp(-d²).
The weaker hypothesis on the length also suffices. -/
theorem walk_exp (R : B → B → ℝ)
    (hrow : ∀ i, ∑ j, R i j = 1) (hcol : ∀ j, ∑ i, R i j = 1)
    {d : ℕ} (hd : 3 ≤ d)
    (hg : ∀ j k, (1 / (d : ℝ)^4) / (Fintype.card B : ℝ) ≤ ∑ i, R i j * R i k)
    {l : ℕ} (hl : d^7 ≤ l + 1) (i j : B) :
    |walk R l i j - 1 / (Fintype.card B : ℝ)| ≤ Real.exp (-(d : ℝ)^2) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := by linarith
  have hd1 : 1 ≤ (d : ℝ) := by linarith
  have ht : 1/(d : ℝ)^4 ≤ 1 := (div_le_iff₀ (by positivity)).mpr
    (by rw [one_mul]; exact one_le_pow₀ hd1)
  have hl' : (d : ℝ)^7 ≤ (l : ℝ) + 1 := by exact_mod_cast hl
  have htime : 2*(d : ℝ)^2 ≤ (l : ℝ) * (1/(d : ℝ)^4) := by
    rw [← mul_div_assoc, mul_one]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hl',one_le_pow₀ (n := 6) hd1,
      mul_le_mul_of_nonneg_right hd' (pow_nonneg hd0.le 6)]
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [sq_abs]
  refine (walk_mixing R hrow hcol ht hg l i j).trans ?_
  have he : 1-1/(d : ℝ)^4 ≤ Real.exp (-(1/(d : ℝ)^4)) := by
    linarith only [Real.add_one_le_exp (-(1/(d : ℝ)^4))]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr ht) he l).trans ?_
  rw [← Real.exp_nat_mul, sq, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)


end Cube1035.Mix
end

/- Path -/
section
namespace Cube1035.Cycle
open Finset Mix
variable {B : Type}

noncomputable def path (R : B → B → ℝ) (x z : B) : List B → ℝ
  | [] => R x z
  | y::ys => R x y * path R y z ys

variable [Fintype B] [DecidableEq B]

/-- The forbidden set includes the endpoints when the path closes a cycle. -/
def routes (S : Finset B) : ℕ → Finset (List B)
  | 0 => {[]}
  | k+1 => Sᶜ.biUnion fun y => (routes (insert y S) k).image (List.cons y)

theorem mem_routes {S : Finset B} {k : ℕ} {l : List B} :
    l ∈ routes S k ↔ l.length = k ∧ l.Nodup ∧ ∀ y ∈ l, y ∉ S := by
  induction k generalizing l S with
  | zero => simp [routes]; grind
  | succ k ih =>
    cases l with
    | nil => simp [routes]
    | cons a l =>
      simp [routes,ih]
      grind

omit [Fintype B] [DecidableEq B] in
theorem path_nonneg (R : B → B → ℝ) (hr : ∀ x y, 0 ≤ R x y)
    (x z : B) (l : List B) : 0 ≤ path R x z l := by
  induction l generalizing x with
  | nil => exact hr _ _
  | cons y l ih => exact mul_nonneg (hr _ _) (ih _)

noncomputable def good (R : B → B → ℝ) (S : Finset B) (k : ℕ) (x z : B) : ℝ :=
  ∑ l ∈ routes S k, path R x z l

theorem good_succ (R : B → B → ℝ) (S : Finset B) (k : ℕ) (x z : B) :
    good R S (k+1) x z =
    ∑ y ∈ Sᶜ, R x y * good R (insert y S) k y z := by
  unfold good
  rw [routes, sum_biUnion]
  · refine sum_congr rfl fun y _ => ?_
    rw [sum_image, mul_sum]
    · simp [path]
    exact (fun _ _ _ _ he => (List.cons.inj he).2)
  · intro a _ b _ hab
    apply disjoint_left.mpr
    simp
    grind

theorem walk_one (R : B → B → ℝ) (x z : B) : walk R 1 x z = R x z := by
  simp [walk]

theorem good_le (R : B → B → ℝ) (hr : ∀ x y, 0 ≤ R x y) (S : Finset B)
    (k : ℕ) (x z : B) : good R S k x z ≤ walk R (k+1) x z := by
  induction k generalizing S x with
  | zero => simp [walk_one, good,routes,path]
  | succ k ih =>
    rw [good_succ,walk]
    refine le_trans (sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (ih (insert y S) y) (hr x y)) ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ =>
      mul_nonneg (hr _ _) (walk_nonneg R hr _ _ _)

/-- At each step the missed paths allocate at most p² to each forbidden
vertex, since there is still at least one step left to reach the endpoint. -/
theorem walk_le_good (R : B → B → ℝ) (hr : ∀ x y, 0 ≤ R x y)
    (hrow : ∀ i, ∑ j, R i j = 1) (hcol : ∀ j, ∑ i, R i j = 1)
    {p M : ℝ} (hcap : ∀ i j, R i j ≤ p) (S : Finset B) (k : ℕ)
    (hM : S.card + (k:ℝ) ≤ M) (x z : B) :
    walk R (k+1) x z ≤ good R S k x z + k*M*p^2 := by
  induction k generalizing S x with
  | zero => simp [walk_one,good,routes,path]
  | succ k ih =>
    push_cast at hM ⊢
    have hms : (S.card:ℝ) ≤ M := by linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hmp : 0 ≤ M := (Nat.cast_nonneg _).trans hms
    have hone : ∑ y ∈ Sᶜ, R x y ≤ 1 := by
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hr x y)).trans_eq
        (hrow x)
    have hbad : (∑ y ∈ S, R x y * walk R (k+1) y z) ≤ M * p^2 := calc
      _ ≤ ∑ _y ∈ S, p^2 := by
        refine sum_le_sum fun y _ => ?_
        rw [sq]
        exact mul_le_mul (hcap x y) (walk_le R hr hcol hcap (by omega) y z)
          (walk_nonneg R hr _ _ _) ((hr x y).trans (hcap x y))
      _ ≤ M * p^2 := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hms (sq_nonneg _)
    have hgood : (∑ y ∈ Sᶜ, R x y * walk R (k+1) y z) ≤
        good R S (k+1) x z + k*M*p^2 := calc
      _ ≤ ∑ y ∈ Sᶜ, R x y * (good R (insert y S) k y z + k*M*p^2) := by
        refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (ih _ ?_ _) (hr x y)
        rw [card_insert_of_notMem (mem_compl.mp hy)]
        push_cast
        linarith
      _ ≤ _ := by
        simp only [mul_add, sum_add_distrib, ←sum_mul, good_succ]
        exact add_le_add_right (mul_le_of_le_one_left (by positivity) hone) _
    rw [walk,← sum_add_sum_compl S]
    linarith only [hbad,hgood]

end Cube1035.Cycle
end

/- Reverse -/
section
/-!
The weighted permutation argument from §4 of
https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1035-spanning-hypercube/proof.md
-/
namespace Cube1035.Reverse

open Finset Equiv

variable {B : Type} [Fintype B] [DecidableEq B]

noncomputable def wt (P : B → B → ℝ) (π : Perm B) : ℝ := ∏ x, P x (π x)

noncomputable def cycleWt (P : B → B → ℝ) (π γ : Perm B) : ℝ :=
  ∏ x ∈ γ.support, P x (π (γ x))

def rev (x : Perm B × Perm B) : Perm B × Perm B := (x.2.trans x.1, x.2.symm)

omit [Fintype B] [DecidableEq B] in
theorem invol : Function.Involutive (rev (B := B)) := by
  rintro ⟨π,γ⟩
  exact Prod.ext (Equiv.ext fun _ => by simp [rev]) rfl

omit [DecidableEq B] in
theorem wt_nonneg (P : B → B → ℝ) (hp : ∀ i j, 0 ≤ P i j) (π : Perm B) :
    0 ≤ wt P π := prod_nonneg fun x _ => hp x (π x)

/-- Reversing a cycle exchanges the selected factors of the two weights
and leaves every factor off its support unchanged. -/
theorem rev_weight (P : B → B → ℝ) (π γ : Perm B) :
    wt P π * cycleWt P π γ = wt P (γ.trans π) * cycleWt P (γ.trans π) γ.symm := by
  have hsupport : Perm.support γ.symm = γ.support := Perm.support_inv γ
  have hout : ∏ x ∈ γ.supportᶜ, P x (π (γ x)) = ∏ x ∈ γ.supportᶜ, P x (π x) := by
    refine prod_congr rfl fun x hx => ?_
    have hγ : γ x = x := not_not.mp (fun h => mem_compl.mp hx (Perm.mem_support.mpr h))
    rw [hγ]
  unfold wt cycleWt
  rw [hsupport, ← prod_mul_prod_compl γ.support (fun x => P x (π x)),
    ← prod_mul_prod_compl γ.support (fun x => P x ((γ.trans π) x))]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, hout]
  ring

noncomputable def fib (S : Finset B) (A : B → B) : Finset (Perm B) :=
  univ.filter fun π => ∀ i ∈ S, π i = A i

@[simp] theorem mem_fib {S : Finset B} {A : B → B} {π : Perm B} :
    π ∈ fib S A ↔ ∀ i ∈ S, π i = A i := by simp [fib]

/-- All previously prescribed rows stay prescribed. -/
theorem preserve {S : Finset B} {A : B → B} {π γ : Perm B}
    (hπ : π ∈ fib S A) (hγ : ∀ i ∈ S, γ i = i) : γ.trans π ∈ fib S A := by
  exact mem_fib.mpr fun i hi => by rw [trans_apply,hγ i hi,mem_fib.mp hπ i hi]

/-- The extra prescription becomes the restriction on the first step
of the reversed walk. No assumption that A is injective is needed. -/
theorem reverse_sum (P : B → B → ℝ) (S : Finset B) (A : B → B) (i : B)
    (C : Finset (Perm B)) (hsym : ∀ γ ∈ C, γ.symm ∈ C)
    (hfix : ∀ γ ∈ C, ∀ x ∈ S, γ x = x) :
    (∑ π ∈ fib (insert i S) A, wt P π * ∑ γ ∈ C, cycleWt P π γ) =
    ∑ π ∈ fib S A, wt P π * ∑ γ ∈ C with π (γ i) = A i, cycleWt P π γ := by
  let E := (fib (insert i S) A) ×ˢ C
  let F := ((fib S A) ×ˢ C).filter fun z => z.1 (z.2 i) = A i
  let w := fun z : Perm B × Perm B => wt P z.1 * cycleWt P z.1 z.2
  have eq : ∑ z ∈ E, w z = ∑ z ∈ F, w z := by
    refine sum_bij' (fun z _ => rev z) (fun z _ => rev z) ?_ ?_
      (fun z _ => invol z) (fun z _ => invol z) (fun z _ => rev_weight P z.1 z.2)
    · rintro ⟨π,γ⟩ hz
      obtain ⟨hπ,hγ⟩ := mem_product.mp hz
      have hsmall : π ∈ fib S A :=
        mem_fib.mpr fun x hx => mem_fib.mp hπ x (mem_insert_of_mem hx)
      refine mem_filter.mpr ⟨mem_product.mpr ⟨preserve hsmall (hfix γ hγ),hsym γ hγ⟩,?_⟩
      simpa [rev] using mem_fib.mp hπ i (mem_insert_self _ _)
    · rintro ⟨π,γ⟩ hz
      obtain ⟨h,hstep⟩ := mem_filter.mp hz
      obtain ⟨hπ,hγ⟩ := mem_product.mp h
      refine mem_product.mpr ⟨mem_fib.mpr ?_,hsym γ hγ⟩
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hstep
      · exact mem_fib.mp (preserve hπ (hfix γ hγ)) x hx
  unfold E F w at eq
  rw [sum_product,sum_filter,sum_product] at eq
  simpa only [sum_filter,mul_sum,mul_ite,mul_zero] using eq


/-- The return bound L and the restricted return bound U are uniform in
the permutation but only needed where the corresponding rows are fixed. -/
def Returns (P : B → B → ℝ) (A : B → B) (S : Finset B) (i : B) (L U : ℝ) : Prop :=
  ∃ C : Finset (Perm B),
    (∀ γ ∈ C, γ.symm ∈ C) ∧
    (∀ γ ∈ C, ∀ x ∈ S, γ x = x) ∧
    (∀ π ∈ fib (insert i S) A, L ≤ ∑ γ ∈ C, cycleWt P π γ) ∧
    (∀ π ∈ fib S A,
      (∑ γ ∈ C with π (γ i) = A i, cycleWt P π γ) ≤ P i (A i) * U)

/-- One prescribed row. The division-free event inequality also covers
prescriptions whose initial event has zero probability. -/
theorem one_row (P : B → B → ℝ) (hp : ∀ i j, 0 ≤ P i j)
    (A : B → B) (S : Finset B) (i : B) {L U : ℝ} (hL : 0 < L)
    (h : Returns P A S i L U) :
    (∑ π ∈ fib (insert i S) A, wt P π) ≤
      U / L * P i (A i) * ∑ π ∈ fib S A, wt P π := by
  obtain ⟨C,hsym,hfix,hl,hu⟩ := h
  have h₁ := sum_le_sum fun π hπ =>
    mul_le_mul_of_nonneg_left (hl π hπ) (wt_nonneg P hp π)
  have h₂ := sum_le_sum fun π hπ =>
    mul_le_mul_of_nonneg_left (hu π hπ) (wt_nonneg P hp π)
  rw [← sum_mul, reverse_sum P S A i C hsym hfix] at h₁
  rw [← sum_mul] at h₂
  apply (mul_le_mul_iff_left₀ hL).mp
  refine (h₁.trans h₂).trans_eq ?_
  calc
    _ = (U / L * L) * P i (A i) * (∑ π ∈ fib S A, wt P π) := by
      rw [div_mul_cancel₀ _ hL.ne']
      ring
    _ = _ := by ring

/-- Multiply the one-row estimates. Any order of exposing the prescriptions
works, including when some feasible weights vanish. -/
theorem many_rows (P : B → B → ℝ) (hp : ∀ i j, 0 ≤ P i j)
    (A : B → B) (S : Finset B) {L U : ℝ} (hL : 0 < L) (hU : 0 ≤ U)
    (h : ∀ T ⊆ S, ∀ i ∈ S, i ∉ T → Returns P A T i L U) :
    (∑ π ∈ fib S A, wt P π) ≤
      (U/L)^S.card * (∏ i ∈ S, P i (A i)) * ∑ π, wt P π := by
  induction S using Finset.induction_on with
  | empty =>
    have he : fib ∅ A = univ := by ext; simp
    simp [he]
  | @insert i S hi ih =>
    have step := one_row P hp A S i hL
      (h S (subset_insert i S) i (mem_insert_self _ _) hi)
    have base := ih (fun T hT j hj hj' =>
      h T (Subset.trans hT (subset_insert i S)) j (mem_insert_of_mem hj) hj')
    refine (step.trans (mul_le_mul_of_nonneg_left base
      (mul_nonneg (div_nonneg hU hL.le) (hp i _)))).trans_eq ?_
    rw [card_insert_of_notMem hi, prod_insert hi, pow_succ]
    ring

/-- Hall's theorem gives a positive normalizing constant for the
permutation distribution of any doubly stochastic matrix. -/
theorem normalizer_pos (P : B → B → ℝ) (hp : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j = 1) (hcol : ∀ j, ∑ i, P i j = 1) :
    0 < ∑ π, wt P π := by
  classical
  let L := fun i => univ.filter fun j => 0 < P i j
  have hall (I : Finset B) : I.card ≤ (I.biUnion L).card := by
    let J := I.biUnion L
    have r (i) (hi : i ∈ I) : (∑ j ∈ J, P i j) = 1 := by
      refine (sum_subset (subset_univ J) ?_).trans (hrow i)
      intro j hj hnj
      exact le_antisymm (le_of_not_gt fun h => hnj
        (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hj,h⟩⟩)) (hp i j)
    have c (j) : (∑ i ∈ I, P i j) ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ I) fun i _ _ => hp i j).trans_eq (hcol j)
    have h : (I.card : ℝ) ≤ J.card := by
      calc
        _ = ∑ _i ∈ I, (1 : ℝ) := by simp
        _ = ∑ i ∈ I, ∑ j ∈ J, P i j := sum_congr rfl fun i hi => (r i hi).symm
        _ = ∑ j ∈ J, ∑ i ∈ I, P i j := sum_comm
        _ ≤ ∑ _j ∈ J, (1 : ℝ) := sum_le_sum fun j _ => c j
        _ = _ := by simp
    exact_mod_cast h
  obtain ⟨f,hf,hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  let π : Perm B := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have hpos : 0 < wt P π := prod_pos fun i _ => (mem_filter.mp (hmem i)).2
  exact hpos.trans_le (single_le_sum (fun σ _ => wt_nonneg P hp σ) (mem_univ π))


/-- Equation (16) with any permissible multiplicative error ρ. -/
theorem probability_le (P : B → B → ℝ) (hp : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j = 1) (hcol : ∀ j, ∑ i, P i j = 1)
    (A : B → B) (S : Finset B) {L U ρ : ℝ} (hL : 0 < L) (hU : 0 ≤ U)
    (hρ : U / L ≤ ρ)
    (h : ∀ T ⊆ S, ∀ i ∈ S, i ∉ T → Returns P A T i L U) :
    (∑ π ∈ fib S A, wt P π / ∑ σ, wt P σ) ≤ ρ^S.card * ∏ i ∈ S, P i (A i) := by
  have hz := normalizer_pos P hp hrow hcol
  rw [← Finset.sum_div]
  apply (div_le_iff₀ hz).mpr
  refine (many_rows P hp A S hL hU h).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg hU hL.le) hρ _) (prod_nonneg fun i _ => hp i _)) hz.le


end Cube1035.Reverse
end

/- Cycle -/
section
/-! Simple cycles with a specified initial row, §4 of the spanning
hypercube argument. The first row is kept outside the list of
intermediate rows, so rotations do not introduce multiplicities. -/

namespace Cube1035.Cycle

open Finset Equiv

variable {B : Type} [DecidableEq B] {i x y : B} {l m ys : List B}

def cycle (i : B) (l : List B) : Perm B := (i :: l).formPerm

theorem cycle_cons (h : (i :: y :: ys).Nodup) : cycle i (y :: ys) i = y :=
  List.formPerm_apply_head _ _ _ h

theorem cycle_fix (hxi : x ≠ i) (hx : x ∉ l) : cycle i l x = x :=
  List.formPerm_apply_of_notMem (by simp [hxi,hx])

theorem cycle_reverse (h : (i :: l).Nodup) : cycle i l.reverse = (cycle i l).symm := by
  have hr : (i :: l.reverse).Nodup := by simpa using h
  have rot : (i :: l.reverse).rotate 1 = (i :: l).reverse := by simp
  unfold cycle
  rw [← List.formPerm_rotate_one _ hr, rot, List.formPerm_reverse]
  rfl

theorem cycle_inj (h : (i :: l).Nodup) (h' : (i :: m).Nodup)
    (he : cycle i l = cycle i m) : l = m := by
  induction l generalizing i m with
  | nil =>
    cases m with
    | nil => rfl
    | cons y ys =>
      have hiy : i = y := (congrArg (fun p : Perm B => p i) he).trans (cycle_cons h')
      exact False.elim (h'.notMem (List.mem_cons.mpr (.inl hiy)))
  | cons y ys ih =>
    cases m with
    | nil =>
      have hiy : i = y := (congrArg (fun p : Perm B => p i) he.symm).trans (cycle_cons h)
      exact False.elim (h.notMem (List.mem_cons.mpr (.inl hiy)))
    | cons z zs =>
      have hyz : y = z := (cycle_cons h).symm.trans
        ((congrArg (fun p : Perm B => p i) he).trans (cycle_cons h'))
      subst z
      unfold cycle at he
      rw [List.formPerm_cons_cons, List.formPerm_cons_cons] at he
      exact congrArg (List.cons y) (ih h.of_cons h'.of_cons (mul_left_cancel he))

/-- A permutation agreeing with the prescribed path on the current suffix
has the correct product on that suffix. The endpoint need not be the
initial vertex of this suffix. -/
private theorem prod_path (R : B → B → ℝ) (x z : B) (l : List B) (γ : Perm B)
    (h : (x :: l).Nodup)
    (hs : ∀ k : ℕ, ∀ hk : k + 1 < (x :: l).length,
      γ ((x :: l)[k]) = (x :: l)[k+1])
    (he : γ ((x :: l).getLast (List.cons_ne_nil _ _)) = z) :
    ∏ u ∈ (x :: l).toFinset, R u (γ u) = path R x z l := by
  induction l generalizing x with
  | nil =>
    have hx : γ x = z := by simpa using he
    simp [path,hx]
  | cons y ys ih =>
    have hx : γ x = y := hs 0 (by simp)
    have hnot : x ∉ (y :: ys).toFinset := by simpa using h.notMem
    rw [List.toFinset_cons, prod_insert hnot, hx, path]
    congr 1
    refine ih y h.of_cons ?_ ?_
    · intro k hk
      exact hs (k+1) (Nat.succ_lt_succ hk)
    · simpa using he

variable [Fintype B]

theorem cycle_weight (P : B → B → ℝ) (π : Perm B) (h : (i :: l).Nodup) (hne : l ≠ []) :
    Reverse.cycleWt P π (cycle i l) = path (fun x y => P x (π y)) i i l := by
  have h1 : ∀ z : B, i :: l ≠ [z] := by simp [hne]
  unfold Reverse.cycleWt cycle
  rw [List.support_formPerm_of_nodup _ h h1]
  exact prod_path (fun x y => P x (π y)) i i l _ h
    (List.formPerm_apply_lt_getElem _ h) (List.formPerm_apply_getLast i l)


end Cube1035.Cycle
end

/- Returns -/
section
namespace Cube1035.Cycle
open Finset Mix Equiv Reverse
variable {B : Type} [Fintype B] [DecidableEq B]
variable {S : Finset B} {i : B} {k : ℕ}

lemma clean {l : List B} (hl : l ∈ routes (insert i S) k) : (i::l).Nodup := by
  obtain ⟨_,h,ha⟩ := mem_routes.mp hl
  exact List.nodup_cons.mpr ⟨fun hi => ha i hi (mem_insert_self ..), h⟩

def cycles (i : B) (S : Finset B) (k : ℕ) :=
  (routes (insert i S) (k+1)).image (cycle i)

lemma cycles_symm {γ : Perm B} (h : γ ∈ cycles i S k) : γ.symm ∈ cycles i S k := by
  obtain ⟨l,hl,rfl⟩ := mem_image.mp h
  refine mem_image.mpr ⟨l.reverse,?_,cycle_reverse (clean hl)⟩
  simpa only [mem_routes,List.length_reverse,List.nodup_reverse,List.mem_reverse] using hl

lemma cycles_fix (hi : i ∉ S) {γ : Perm B} (h : γ ∈ cycles i S k) (x : B) (hx : x ∈ S) :
    γ x = x := by
  obtain ⟨l,hl,rfl⟩ := mem_image.mp h
  exact cycle_fix (fun he => hi (he ▸ hx))
    (fun he => (mem_routes.mp hl).2.2 x he (mem_insert_of_mem hx))

theorem cycles_total (P : B → B → ℝ) (π : Perm B) (i : B) (S : Finset B) (k : ℕ) :
    (∑ γ ∈ cycles i S k, cycleWt P π γ) =
      good (fun x y => P x (π y)) (insert i S) (k+1) i i := by
  unfold cycles good
  rw [sum_image (fun _ h _ h' he => cycle_inj (clean h) (clean h') he)]
  refine sum_congr rfl fun l hl => cycle_weight P π (clean hl) ?_
  have ht := (mem_routes.mp hl).1
  intro h
  simp [h] at ht

theorem cycles_first (P : B → B → ℝ) (hp : ∀ x y, 0 ≤ P x y) (π : Perm B)
    (i a : B) (S : Finset B) (k : ℕ) :
    (∑ γ ∈ cycles i S k with π (γ i) = a, cycleWt P π γ) ≤
    P i a * walk (fun x y => P x (π y)) (k+1) (π.symm a) i := by
  let R := fun x y => P x (π y)
  have hr : ∀ x y, 0 ≤ R x y := fun x y => hp x (π y)
  let T := insert i S
  let u := π.symm a
  unfold cycles
  rw [sum_filter, sum_image (fun _ h _ h' he => cycle_inj (clean h) (clean h') he)]
  rw [routes, sum_biUnion]
  · by_cases hu : u ∈ Tᶜ
    · rw [sum_eq_single_of_mem u hu]
      · rw [sum_image (fun _ _ _ _ he => (List.cons.inj he).2)]
        apply le_trans _ (mul_le_mul_of_nonneg_left
          (good_le R hr (insert u T) k u i) (hp i a))
        unfold good
        rw [mul_sum]
        refine sum_le_sum fun l hl => le_of_eq ?_
        have hc : (i::u::l).Nodup := clean (S := S) (k := k+1)
          (by rw [routes]; exact mem_biUnion.mpr ⟨u,hu,mem_image_of_mem _ hl⟩)
        rw [cycle_cons hc,show π u = a from π.apply_symm_apply a,ite_eq_left rfl,
          cycle_weight P π hc (by simp),path]
        simp [R,u]
      · intro y hy hyu
        refine sum_eq_zero fun l hl => ?_
        obtain ⟨l,hz,rfl⟩ := mem_image.mp hl
        have hc : (i::y::l).Nodup := clean (S := S) (k := k+1)
          (by rw [routes]; exact mem_biUnion.mpr ⟨y,hy,mem_image_of_mem _ hz⟩)
        rw [cycle_cons hc,ite_eq_right (fun h => hyu (π.eq_symm_apply.mpr h))]
    · apply le_trans (b := (0:ℝ)) _ (mul_nonneg (hp i a) (walk_nonneg R hr _ _ _))
      apply le_of_eq
      refine sum_eq_zero fun y hy => sum_eq_zero fun l hl => ?_
      obtain ⟨l,hz,rfl⟩ := mem_image.mp hl
      have hc : (i::y::l).Nodup := clean (S := S) (k := k+1)
        (by rw [routes]; exact mem_biUnion.mpr ⟨y,hy,mem_image_of_mem _ hz⟩)
      have hne : π y ≠ a := fun h => hu (show π.symm a ∈ Tᶜ by rw [← π.eq_symm_apply.mpr h]; exact hy)
      rw [cycle_cons hc, ite_eq_right hne]
  · intro a _ b _ hab
    apply disjoint_left.mpr
    simp
    grind

end Cube1035.Cycle
end

/- Ratio -/
section
/-!
The return-walk comparison at the end of §4.
https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1035-spanning-hypercube/proof.md
-/

namespace Cube1035
namespace Ratio

open Real

theorem cube_scale {d : ℕ} (hd : 40000 ≤ d) :
    exp (0.4 * (d : ℝ)) ≤ (2 : ℝ)^(d-1) ∧ (2 : ℝ)^(d-1) ≤ exp d := by
  have hd' : (40000 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 1 ≤ d := by omega
  have hhalf : exp (0.5 : ℝ) ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-0.5))
      (exp_pos (0.5 : ℝ)).le
    rw [← exp_add, neg_add_cancel, exp_zero] at h
    linarith
  constructor
  · calc
      _ ≤ exp (((d - 1 : ℕ) : ℝ) * 0.5) := by
        rw [Nat.cast_sub hd1, Nat.cast_one, exp_le_exp]
        linarith
      _ ≤ _ := by rw [exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos _).le hhalf _
  · calc
      _ ≤ (exp 1)^(d-1) := pow_le_pow_left₀ (by norm_num)
        (by linarith [add_one_le_exp 1]) _
      _ ≤ _ := by
        rw [← exp_nat_mul, mul_one, exp_le_exp]
        exact_mod_cast Nat.sub_le d 1

theorem length_bound {d : ℝ} (hd : 40000 ≤ d) : d^7 ≤ exp (0.07 * d) := by
  have hd0 : 0 < d := by linarith
  have h : d ≤ exp (0.01 * d) := by
    calc
      _ ≤ (0.005*d)^2 := by linarith [mul_le_mul_of_nonneg_right hd hd0.le]
      _ ≤ exp (0.005*d)^2 :=
        pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (0.005*d)]) 2
      _ = _ := by rw [sq, ← exp_add]; congr 1; ring
  exact (pow_le_pow_left₀ hd0.le h 7).trans_eq (by
    rw [← exp_nat_mul]; congr 1; norm_num; ring)

/-- The collision and forbidden-row deductions are both covered by the
same slack. The constants leave room for a prescribed row too. -/
theorem collision {d N : ℝ} (hd : 40000 ≤ d) (hN : exp (0.4*d) ≤ N) :
    d^7 * (exp (0.02*d) + 1 + d^7) * (exp (0.001*d)/N)^2 * N ≤
      3 * exp (-0.2*d) := by
  have hd0 : 0 < d := by linarith
  have hn := (exp_pos _).trans_le hN
  have hk := length_bound hd
  have hs : exp (0.02*d) + 1 + d^7 ≤ 3 * exp (0.07*d) := by
    have hm : exp (0.02*d) ≤ exp (0.07*d) := exp_le_exp.mpr (by linarith)
    linarith [add_one_le_exp (0.07*d)]
  have he : d^7 * (exp (0.02*d) + 1 + d^7) ≤ exp (0.07*d) * (3 * exp (0.07*d)) :=
    mul_le_mul hk hs (by positivity) (exp_pos _).le
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (sq_nonneg _)) hn.le).trans ?_
  calc
    _ = 3 * exp (0.142*d) / N := by
      rw [show (0.142 : ℝ)*d = 0.07*d + 0.07*d + (0.001*d + 0.001*d) by ring]
      simp only [exp_add]
      field_simp
    _ ≤ _ := by
      apply (div_le_iff₀ hn).mpr
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hN (by positivity))
      rw [mul_assoc, ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)

theorem compare {a r c z : ℝ} (ha : 0 < a) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hr : 8 * r ≤ z*a) (hc : 8 * c ≤ z*a) :
    0 < a-r-c ∧ (a+r) / (a-r-c) ≤ 1+z := by
  have hz'' : z * a ≤ a := mul_le_of_le_one_left ha.le hz'
  have hl : a / 2 ≤ a - r - c := by linarith
  have hpos : 0 < a - r - c := by linarith
  refine ⟨hpos, (div_le_iff₀ hpos).mpr ?_⟩
  rw [add_mul, one_mul]
  have h := mul_le_mul_of_nonneg_left hl hz
  rw [← mul_div_assoc] at h
  linarith only [hr, hc, h, mul_nonneg hz ha.le]

end Ratio

open Real in
theorem ratio {d : ℕ} {N : ℝ} (hd : 40000 ≤ d) (hN : N = (2 : ℝ)^(d-1)) :
    let p := exp (0.001 * (d : ℝ)) / N
    let m := exp (0.02 * (d : ℝ))
    let r := exp (-(d : ℝ)^2)
    let k := (d : ℝ)^7
    let L := 1/N - r - k * (m+1+k) * p^2
    let U := 1/N + r
    0 < L ∧ U / L ≤ 1 + exp (-(0.1 : ℝ) * d) := by
  have hd' : (40000 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := by positivity
  obtain ⟨hl,hu⟩ := Ratio.cube_scale hd
  rw [← hN] at hl hu
  have hn := (exp_pos _).trans_le hl
  have hsmall : 24 * exp (-0.2 * (d : ℝ)) ≤ exp (-0.1 * (d : ℝ)) := by
    calc
      _ ≤ exp (0.1 * d) * exp (-0.2 * (d : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (0.1 * d)]) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  have hr : exp (-(d : ℝ)^2) * N ≤ exp (-0.2 * (d : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hd' hd0.le]
  have hc := Ratio.collision hd' hl
  dsimp only
  refine Ratio.compare (by positivity) (exp_pos _).le
    (exp_le_one_iff.mpr (by linarith)) ?_ ?_
  · rw [← mul_div_assoc, mul_one, le_div_iff₀ hn]
    linarith only [hr, hsmall, exp_pos (-0.2*(d : ℝ))]
  · rw [← mul_div_assoc, mul_one, le_div_iff₀ hn]
    linarith only [hc, hsmall]

end Cube1035
end

/- Sampling -/
section
/-! Weighted sampling without replacement, §4, equation (16). -/
namespace Cube1035
open Finset Mix Equiv Reverse Cube1035.Cycle
variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

theorem weighted_sampling (P : B → B → ℝ)
    (hp : ∀ x y, 0 ≤ P x y)
    (hrow : ∀ x, ∑ y, P x y = 1) (hcol : ∀ y, ∑ x, P x y = 1)
    {d : ℕ} (hd : 40000 ≤ d) (hN : (Fintype.card B : ℝ) = (2:ℝ)^(d-1))
    (hcap : ∀ a b, P a b ≤ Real.exp (0.001 * (d:ℝ)) / Fintype.card B)
    (hg : ∀ j k, 1 / (d : ℝ)^4 / Fintype.card B ≤ ∑ i, P i j * P i k)
    (A : B → B) (S : Finset B) (hs : (S.card : ℝ) ≤ Real.exp (0.02 * (d:ℝ))) :
    (∑ π ∈ fib S A, wt P π / ∑ σ, wt P σ) ≤
      (1 + Real.exp (-(0.1:ℝ)*d))^S.card * ∏ i ∈ S, P i (A i) := by
  let N : ℝ := Fintype.card B
  let p := Real.exp (0.001 * (d:ℝ)) / N
  let m := Real.exp (0.02 * (d:ℝ))
  let r := Real.exp (-(d:ℝ)^2)
  let K := (d:ℝ)^7
  let M := m+1+K
  let L := 1/N-r-K*M*p^2
  let U := 1/N+r
  let k := d^7 - 1
  have he : k+1 = d^7 := Nat.sub_add_cancel (by
    have : 0 < d := by omega
    exact Nat.one_le_of_lt (by positivity))
  have hK : ((k+1:ℕ) : ℝ) = K := by rw [he]; simp [K]
  have hratio : 0 < L ∧ U / L ≤ 1 + Real.exp (-(0.1:ℝ)*d) := ratio hd hN
  have hu : 0 ≤ U := by unfold U N r; positivity
  apply probability_le P hp hrow hcol A S hratio.1 hu hratio.2
  intro T hT i _ hi
  let R := fun (π : Perm B) (x y : B) => P x (π y)
  have hrows (π : Perm B) (x : B) : ∑ y, R π x y = 1 :=
    (Equiv.sum_comp π (P x)).trans (hrow x)
  have hcols (π : Perm B) (y : B) : ∑ x, R π x y = 1 := hcol (π y)
  have hmix (π : Perm B) (l : ℕ) (hl : d^7 ≤ l+1) (x y : B) :
      |walk (R π) l x y - 1/N| ≤ r :=
    walk_exp (R π) (hrows π) (hcols π) (d := d) (by omega)
      (fun j j' => hg (π j) (π j')) hl x y
  refine ⟨cycles i T k, fun _ h => cycles_symm h, fun _ h => cycles_fix hi h, ?_, ?_⟩
  · intro π _
    rw [cycles_total]
    have hM : (insert i T).card + ((k+1:ℕ):ℝ) ≤ M := by
      have ht : (T.card : ℝ) ≤ m :=
        le_trans (Nat.cast_le.mpr (card_le_card hT)) hs
      rw [card_insert_of_notMem hi, hK, Nat.cast_add, Nat.cast_one]
      unfold M
      linarith only [ht]
    have h := walk_le_good (R π) (fun x y => hp x (π y)) (hrows π) (hcols π)
      (p := p) (fun x y => hcap x (π y)) (insert i T) (k+1) hM i i
    rw [hK] at h
    have hlow := (abs_le.mp (hmix π (k+1+1) (by omega) i i)).1
    change 1/N - r - K*M*p^2 ≤ good (R π) (insert i T) (k+1) i i
    linarith only [h,hlow]
  · intro π _
    refine (cycles_first P hp π i (A i) T k).trans (mul_le_mul_of_nonneg_left ?_ (hp _ _))
    have hhigh := (abs_le.mp (hmix π (k+1) (by omega) (π.symm (A i)) i)).2
    change walk (R π) (k+1) (π.symm (A i)) i ≤ 1/N+r
    linarith only [hhigh]

end Cube1035
end

/- Transport -/
section
/-!
Correction to exact column totals, §3 of the spanning hypercube argument.
https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1035-spanning-hypercube/proof.md
-/

namespace Cube1035.Transport
open Finset

variable {A : Type} [Fintype A]

/-- Rank-one coupling of two nonnegative vectors with equal mass. -/
theorem plan (x y : A → ℝ) (hx : ∀ a, 0 ≤ x a) (hy : ∀ b, 0 ≤ y b)
    (h : ∑ a, x a = ∑ b, y b) :
    ∃ θ : A → A → ℝ, (∀ a b, 0 ≤ θ a b) ∧
      (∀ a, ∑ b, θ a b = x a) ∧ (∀ b, ∑ a, θ a b = y b) := by
  by_cases hz : ∑ a, x a = 0
  · have hx0 (a : A) : x a = 0 :=
      le_antisymm ((single_le_sum (fun i _ => hx i) (mem_univ a)).trans_eq hz) (hx a)
    have hy0 (b : A) : y b = 0 :=
      le_antisymm ((single_le_sum (fun i _ => hy i) (mem_univ b)).trans_eq
        (h.symm.trans hz)) (hy b)
    exact ⟨fun _ _ => 0, fun _ _ => le_rfl, fun a => by simp [hx0], fun b => by simp [hy0]⟩
  refine ⟨fun a b => x a * y b / ∑ i, x i, fun a b =>
    div_nonneg (mul_nonneg (hx a) (hy b)) (sum_nonneg fun i _ => hx i), ?_, ?_⟩
  · intro a
    rw [← sum_div, ← mul_sum, ← h, mul_div_cancel_right₀ _ hz]
  · intro b
    rw [← sum_div, ← sum_mul, mul_comm, mul_div_cancel_right₀ _ hz]

/-- A transfer allocated to a row is bounded by the total transfer times t,
and is zero if that row is not on the eligible support. -/
theorem row_bound (z k : A → ℝ) {w s t : ℝ} (hz : ∀ i, 0 ≤ z i)
    (hk : ∀ i, 0 ≤ k i ∧ k i ≤ t ∧ (0 < k i → s ≤ w)) :
    0 ≤ ∑ i, z i * k i ∧ (∑ i, z i * k i) ≤ (∑ i, z i) * t ∧
      (w < s → ∑ i, z i * k i = 0) := by
  refine ⟨sum_nonneg (fun i _ => mul_nonneg (hz i) (hk i).1), ?_, ?_⟩
  · rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hk i).2.1 (hz i)
  · intro hw
    apply sum_eq_zero
    intro i _
    have h : k i = 0 := le_antisymm
      (not_lt.mp fun hpos => hw.not_ge ((hk i).2.2 hpos)) (hk i).1
    rw [h, mul_zero]

/-- Each column sends its excess and receives its deficit. For every pair
of columns the same kernel is used on both sides, preserving every row. -/
theorem correct (p : A → A → ℝ) (Δ : A → ℝ) (K : A → A → A → ℝ)
    {s t η e : ℝ} (hp : ∀ u a, 0 ≤ p u a) (hrow : ∀ u, ∑ a, p u a = 1)
    (hΔ : ∀ a, 0 ≤ Δ a)
    (hcol : ∀ a, 1 - Δ a ≤ ∑ u, p u a ∧ (∑ u, p u a) ≤ 1 + η)
    (hs : 0 < s) (ht : 0 < t) (he : 0 ≤ e) (he' : e < 1)
    (hη : η * t ≤ e * s)
    (hK1 : ∀ a b, ∑ u, K a b u = 1)
    (hK : ∀ a b u, 0 ≤ K a b u ∧ K a b u ≤ t ∧
      (0 < K a b u → s ≤ p u a ∧ s ≤ p u b)) :
    ∃ P : A → A → ℝ, (∀ u a, 0 ≤ P u a) ∧ (∀ u, ∑ a, P u a = 1) ∧
      (∀ a, ∑ u, P u a = 1) ∧
      ∀ u a, (1 - e) * p u a ≤ P u a ∧
        P u a ≤ p u a + (if 0 < p u a then t * Δ a else 0) := by
  let c := fun a => ∑ u, p u a
  let x := fun a => max (c a - 1) 0
  let y := fun a => max (1 - c a) 0
  have hx (a : A) : 0 ≤ x a := le_max_right _ _
  have hy (a : A) : 0 ≤ y a := le_max_right _ _
  have diff (a : A) : x a - y a = c a - 1 := by
    unfold x y
    rcases le_total (c a) 1 with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      linarith
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]
  have heq : ∑ a, x a = ∑ a, y a := by
    rw [← sub_eq_zero, ← sum_sub_distrib]
    simp_rw [diff]
    unfold c
    rw [sum_sub_distrib, sum_comm (f := fun a u => p u a)]
    simp_rw [hrow, sub_self]
  have hx' (a : A) : x a * t ≤ e * s := by
    unfold x
    rcases le_total (c a - 1) 0 with h|h
    · rw [max_eq_right h, zero_mul]
      exact mul_nonneg he hs.le
    rw [max_eq_left h]
    have hu : c a ≤ 1 + η := (hcol a).2
    exact (mul_le_mul_of_nonneg_right (by linarith : c a - 1 ≤ η) ht.le).trans hη
  have hy' (a : A) : y a ≤ Δ a := by
    have hl : 1 - Δ a ≤ c a := (hcol a).1
    exact max_le (by linarith) (hΔ a)
  obtain ⟨θ, hθ, hθr, hθc⟩ := plan x y hx hy heq
  let send := fun u a => ∑ b, θ a b * K a b u
  let recv := fun u a => ∑ b, θ b a * K b a u
  have hsnd (u a : A) : 0 ≤ send u a ∧ send u a ≤ e * p u a := by
    have h := row_bound (fun b => θ a b) (fun b => K a b u)
      (w := p u a) (s := s) (t := t) (hθ a)
      (fun b => ⟨(hK a b u).1, (hK a b u).2.1, fun h => ((hK a b u).2.2 h).1⟩)
    refine ⟨h.1, ?_⟩
    rcases lt_or_ge (p u a) s with hlt | hle
    · exact (h.2.2 hlt).trans_le (mul_nonneg he (hp u a))
    · refine h.2.1.trans ?_
      rw [hθr]
      exact (hx' a).trans (mul_le_mul_of_nonneg_left hle he)
  have hrec (u a : A) : 0 ≤ recv u a ∧
      recv u a ≤ if 0 < p u a then t * Δ a else 0 := by
    have h := row_bound (fun b => θ b a) (fun b => K b a u)
      (w := p u a) (s := s) (t := t) (fun b => hθ b a)
      (fun b => ⟨(hK b a u).1, (hK b a u).2.1, fun h => ((hK b a u).2.2 h).2⟩)
    refine ⟨h.1, ?_⟩
    split
    · refine h.2.1.trans ?_
      rw [hθc, mul_comm t]
      exact mul_le_mul_of_nonneg_right (hy' a) ht.le
    · next h0 => exact (h.2.2 ((not_lt.mp h0).trans_lt hs)).le
  let P := fun u a => p u a - send u a + recv u a
  have lower (u a : A) : (1-e) * p u a ≤ P u a := by
    unfold P
    linarith only [(hsnd u a).2, (hrec u a).1]
  refine ⟨P, fun u a => (mul_nonneg (sub_nonneg.mpr he'.le) (hp u a)).trans
    (lower u a), ?_, ?_, fun u a => ⟨lower u a, ?_⟩⟩
  · intro u
    have h : ∑ a, send u a = ∑ a, recv u a := sum_comm
    unfold P
    rw [sum_add_distrib, sum_sub_distrib, hrow, h, sub_add_cancel]
  · intro a
    have hsend : ∑ u, send u a = x a := by
      unfold send
      rw [sum_comm]
      simp_rw [← mul_sum, hK1, mul_one, hθr]
    have hrecv : ∑ u, recv u a = y a := by
      unfold recv
      rw [sum_comm]
      simp_rw [← mul_sum, hK1, mul_one, hθc]
    unfold P
    rw [sum_add_distrib, sum_sub_distrib, hsend, hrecv]
    change c a - x a + y a = 1
    linarith only [diff a]
  · unfold P
    exact add_le_add (sub_le_self _ (hsnd u a).1) (hrec u a).2


/-- Uniform distribution on the rows common to the two columns. -/
theorem uniform_kernel (p : A → A → ℝ) {s t : ℝ} (ht : 0 < t)
    (hover : ∀ a b, ∃ T : Finset A, 1 ≤ t * (T.card : ℝ) ∧
      ∀ u ∈ T, s ≤ p u a ∧ s ≤ p u b) :
    ∃ K : A → A → A → ℝ, (∀ a b, ∑ u, K a b u = 1) ∧
      ∀ a b u, 0 ≤ K a b u ∧ K a b u ≤ t ∧
        (0 < K a b u → s ≤ p u a ∧ s ≤ p u b) := by
  classical
  choose T hsize hgood using hover
  have hpos (a b : A) : 0 < ((T a b).card : ℝ) := by
    apply lt_of_not_ge
    intro h
    exact zero_lt_one.not_ge ((hsize a b).trans (mul_nonpos_of_nonneg_of_nonpos ht.le h))
  refine ⟨fun a b u => if u ∈ T a b then 1 / ((T a b).card : ℝ) else 0, ?_, ?_⟩
  · intro a b
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ (hpos a b).ne']
  · intro a b u
    dsimp only
    split
    · next hu =>
      exact ⟨div_nonneg zero_le_one (hpos a b).le,
        (div_le_iff₀ (hpos a b)).mpr (hsize a b), fun _ => hgood a b u hu⟩
    · exact ⟨le_rfl, ht.le, fun h => False.elim (lt_irrefl _ h)⟩

/-- The lower overlap in (15) follows by weighting each row inequality
by the same kernel that distributes the transfers. -/
theorem gram_lower (p P : A → A → ℝ) (K : A → ℝ) (a b : A) {s t e : ℝ}
    (hs : 0 < s) (ht : 0 < t) (he' : e < 1)
    (hP : ∀ u i, 0 ≤ P u i) (hl : ∀ u i, (1-e) * p u i ≤ P u i)
    (hK1 : ∑ u, K u = 1)
    (hK : ∀ u, 0 ≤ K u ∧ K u ≤ t ∧ (0 < K u → s ≤ p u a ∧ s ≤ p u b)) :
    ((1-e) * s)^2 / t ≤ ∑ u, P u a * P u b := by
  have pt (u : A) : ((1-e)*s)^2 * K u ≤ (P u a * P u b) * t := by
    rcases (hK u).1.eq_or_lt with hz | hz
    · rw [← hz, mul_zero]
      exact mul_nonneg (mul_nonneg (hP u a) (hP u b)) ht.le
    have h0 := (sub_pos.mpr he').le
    obtain ⟨ha,hb⟩ := (hK u).2.2 hz
    rw [pow_two]
    exact mul_le_mul (mul_le_mul
      ((mul_le_mul_of_nonneg_left ha h0).trans (hl u a))
      ((mul_le_mul_of_nonneg_left hb h0).trans (hl u b))
      (mul_nonneg h0 hs.le) (hP u a)) (hK u).2.1 hz.le (mul_nonneg (hP u a) (hP u b))
  apply (div_le_iff₀ ht).mpr
  have h := sum_le_sum (s := univ) fun u _ => pt u
  rwa [← mul_sum, hK1, mul_one, ← sum_mul] at h

noncomputable def boosted (p : A → A → ℝ) (Δ : A → ℝ) (t : ℝ) (u a : A) : ℝ :=
  p u a + (if 0 < p u a then t * Δ a else 0)

noncomputable def comparison (p : A → A → ℝ) (Δ : A → ℝ) (t : ℝ) (u a : A) : ℝ :=
  boosted p Δ t u a / ∑ i, boosted p Δ t u i

/-- The normalized local law (8) provides an upper envelope for the corrected row. -/
theorem comparison_row (p : A → A → ℝ) (Δ : A → ℝ) {t e : ℝ}
    (ht : 0 < t) (hΔ : ∀ a, 0 ≤ Δ a) (htΔ : t * (∑ a, Δ a) ≤ e)
    (u : A) (hp : ∀ a, 0 ≤ p u a) (hrow : ∑ a, p u a = 1) :
    (∑ a, comparison p Δ t u a) = 1 ∧
      ∀ a, boosted p Δ t u a ≤ (1+e) * comparison p Δ t u a := by
  let z := ∑ i, boosted p Δ t u i
  have hlow (a : A) : p u a ≤ boosted p Δ t u a := by
    unfold boosted
    apply le_add_of_nonneg_right
    split
    · exact mul_nonneg ht.le (hΔ a)
    · exact le_rfl
  have hz : 0 < z := zero_lt_one.trans_le
    (hrow.symm.trans_le (sum_le_sum fun a _ => hlow a))
  have hupper : z ≤ 1+e := by
    calc
      z ≤ ∑ a, (p u a + t * Δ a) := by
        refine sum_le_sum fun a _ => add_le_add_right ?_ _
        split
        · exact le_rfl
        · exact mul_nonneg ht.le (hΔ a)
      _ ≤ _ := by rw [sum_add_distrib, hrow, ← mul_sum]; exact add_le_add_right htΔ _
  constructor
  · unfold comparison
    rw [← sum_div, div_self hz.ne']
  · intro a
    have h : 0 ≤ comparison p Δ t u a := div_nonneg ((hp a).trans (hlow a)) hz.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hupper h)
    unfold comparison z
    rw [mul_div_cancel₀ _ hz.ne']

/-- The matrix in (14), its exact supports and the overlap estimate for (15). -/
theorem correct_normalized (p : A → A → ℝ) (Δ : A → ℝ)
    {s t η e : ℝ} (hp : ∀ u a, 0 ≤ p u a) (hrow : ∀ u, ∑ a, p u a = 1)
    (hΔ : ∀ a, 0 ≤ Δ a)
    (hcol : ∀ a, 1 - Δ a ≤ ∑ u, p u a ∧ (∑ u, p u a) ≤ 1 + η)
    (hs : 0 < s) (ht : 0 < t) (he : 0 ≤ e) (he' : e < 1)
    (hη : η * t ≤ e * s) (htΔ : t * (∑ a, Δ a) ≤ e)
    (hover : ∀ a b, ∃ T : Finset A, 1 ≤ t * (T.card : ℝ) ∧
      ∀ u ∈ T, s ≤ p u a ∧ s ≤ p u b) :
    ∃ P : A → A → ℝ, (∀ u a, 0 ≤ P u a) ∧ (∀ u, ∑ a, P u a = 1) ∧
      (∀ a, ∑ u, P u a = 1) ∧
      (∀ u a, (1 - e) * p u a ≤ P u a ∧ P u a ≤ (1+e) * comparison p Δ t u a) ∧
      (∀ u a, 0 < P u a ↔ 0 < p u a) ∧
      ∀ a b, ((1-e)*s)^2 / t ≤ ∑ u, P u a * P u b := by
  obtain ⟨K, hk1, hk⟩ := uniform_kernel p ht hover
  obtain ⟨P, hP, hR, hC, hBounds⟩ := correct p Δ K hp hrow hΔ hcol hs ht he he' hη hk1 hk
  refine ⟨P, hP, hR, hC, ?_, ?_, ?_⟩
  · intro u a
    exact ⟨(hBounds u a).1, (hBounds u a).2.trans
      ((comparison_row p Δ ht hΔ htΔ u (hp u) (hrow u)).2 a)⟩
  · intro u a
    constructor
    · intro h
      by_contra hn
      have hu := (hBounds u a).2
      rw [ite_eq_right hn, add_zero] at hu
      exact hn (h.trans_le hu)
    · intro h
      exact (mul_pos (sub_pos.mpr he') h).trans_le (hBounds u a).1
  · intro a b
    exact gram_lower p P (K a b) a b hs ht he' hP
      (fun u i => (hBounds u i).1) (hk1 a b) (hk a b)


/-- Only the crude bound t ≤ d/N is needed for the transfer estimates. -/
theorem parameters {d N t : ℝ} (hd : 4 ≤ d) (hN : 0 < N)
    (ht : 0 < t) (ht' : t ≤ d / N) :
    1 / d^30 < 1 ∧
    2 / d^40 * t ≤ 1 / d^30 * (1 / (d*N)) ∧
    t * (2 * N / d^40) ≤ 1 / d^30 ∧
    1 / d^4 / N ≤ ((1 - 1 / d^30) * (1 / (d*N)))^2 / t := by
  have hd' : 1 ≤ d := by linarith
  have hd0 : 0 < d := by linarith
  have hp (k : ℕ) (hk : 1 ≤ k) : 4 ≤ d^k := by
    exact hd.trans (by simpa using pow_le_pow_right₀ hd' hk)
  have he : 1 / d^30 ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [hp 30 (by decide)]
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 2/d^40)).trans ?_
    field_simp
    linarith [hp 8 (by decide)]
  · refine (mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ 2*N/d^40)).trans ?_
    field_simp
    linarith [hp 9 (by decide)]
  · apply (le_div_iff₀ ht).mpr
    refine (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 1/d^4/N)).trans ?_
    calc
      _ ≤ ((1/2 : ℝ) * (1/(d*N)))^2 := by field_simp; linarith
      _ ≤ _ := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) _


/-- Equations (14) and (15) with the constants used in §4. In the application
N is the number of labels and t is d^(1/10000)/N. -/
theorem of_overlaps (p : A → A → ℝ) (Δ : A → ℝ) {d N t : ℝ}
    (hd : 2000 ≤ d) (hN : 0 < N) (ht : 0 < t) (ht' : t ≤ d / N)
    (hp : ∀ u a, 0 ≤ p u a) (hrow : ∀ u, ∑ a, p u a = 1)
    (hΔ : ∀ a, 0 ≤ Δ a) (hΔ' : (∑ a, Δ a) ≤ 2 * N / d^40)
    (hcol : ∀ a, 1 - Δ a ≤ ∑ u, p u a ∧ (∑ u, p u a) ≤ 1 + 2 / d^40)
    (hover : ∀ a b, ∃ T : Finset A, 1 ≤ t * (T.card : ℝ) ∧
      ∀ u ∈ T, 1 / (d*N) ≤ p u a ∧ 1 / (d*N) ≤ p u b)
    (hh : ∀ u a, comparison p Δ t u a ≤ Real.exp (0.000002 * d) / N) :
    ∃ P : A → A → ℝ, (∀ u a, 0 ≤ P u a) ∧ (∀ u, ∑ a, P u a = 1) ∧
      (∀ a, ∑ u, P u a = 1) ∧
      (∀ u a, (1 - 1/d^30) * p u a ≤ P u a ∧
        P u a ≤ (1+1/d^30) * comparison p Δ t u a) ∧
      (∀ u a, 0 < P u a ↔ 0 < p u a) ∧
      (∀ u a, P u a ≤ Real.exp (0.001 * d) / N) ∧
      ∀ a b, 1 / d^4 / N ≤ ∑ u, P u a * P u b := by
  have hd0 : 0 < d := by linarith
  obtain ⟨he, hη, hcost, hg⟩ := parameters (by linarith : 4 ≤ d) hN ht ht'
  obtain ⟨P, hP, hR, hC, hbound, hsup, hgram⟩ :=
    correct_normalized p Δ hp hrow hΔ hcol (by positivity : 0 < 1/(d*N)) ht
      (by positivity : 0 ≤ 1/d^30) he hη
      ((mul_le_mul_of_nonneg_left hΔ' ht.le).trans hcost) hover
  refine ⟨P, hP, hR, hC, hbound, hsup, ?_, fun a b => hg.trans (hgram a b)⟩
  intro u a
  refine (hbound u a).2.trans
    ((mul_le_mul_of_nonneg_left (hh u a) (by positivity : 0 ≤ 1+1/d^30)).trans ?_)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hN.le
  have hgap : 1 + 1/d^30 ≤ Real.exp (0.001*d - 0.000002*d) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  exact (mul_le_mul_of_nonneg_right hgap (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add, sub_add_cancel])

end Cube1035.Transport
end

