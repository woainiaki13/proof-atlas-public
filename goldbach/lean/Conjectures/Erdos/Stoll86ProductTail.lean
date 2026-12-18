import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
open IsUltrametricDist
open scoped NNReal
namespace Tail86
variable {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
lemma nearSquare (h2 : ‖(2:K)‖ = 1/2) (a : K) (ha : ‖a-1‖ < 1/4) :
    IsSquare a := by
  have hn : (2:K) ≠ 0 := norm_pos_iff.mp (by rw [h2]; norm_num)
  let r := 2*‖a-1‖
  have hr : 0 ≤ r := by unfold r; positivity
  have hl : r < 1/2 := by unfold r; linarith
  let s := Metric.closedBall (0:K) r
  let f := fun x : K => (a-1-x*x)/2
  have mem (x : K) : x ∈ s ↔ ‖x‖ ≤ r := by simp [s]
  have maps : Set.MapsTo f s s := by
    intro x hx
    have bx := (mem x).mp hx
    apply (mem _).mpr
    unfold f
    rw [norm_div,h2]
    have u : ‖a-1-x*x‖ ≤ r/2 := by
      rw [sub_eq_add_neg (a-1)]
      apply (norm_add_le_max _ _).trans
      rw [norm_neg,norm_mul]
      exact max_le (by unfold r; linarith) (by nlinarith [norm_nonneg x])
    linarith
  let c : ℝ≥0 := ⟨2*r,by positivity⟩
  have contr : ContractingWith c (maps.restrict f s s) := by
    constructor
    · change 2*r < (1:ℝ)
      linarith
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (f x.val) (f y.val) ≤ 2*r*dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm,show f x.val - f y.val =
      -((x.val-y.val)*(x.val+y.val))/2 by unfold f; ring,
      norm_div,norm_neg,norm_mul,h2]
    have b := (norm_add_le_max x.val y.val).trans
      (max_le ((mem _).mp x.property) ((mem _).mp y.property))
    linarith [mul_le_mul_of_nonneg_left b (norm_nonneg (x.val-y.val))]
  obtain ⟨x,_,e,_⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete maps contr ((mem 0).mpr (by simpa using hr))
    (edist_ne_top _ _)
  change (a-1-x*x)/2 = x at e
  have eq := (div_eq_iff hn).mp e
  exact ⟨1+x,by linear_combination eq⟩
open Finset Filter Topology
omit [CompleteSpace K] in
lemma estimate (f : ℕ → K) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hf : ∀ i, ‖f i‖ ≤ r) (s : Finset ℕ) :
    ‖(∏ i ∈ s, (1+f i))-1‖ ≤ r ∧
    ‖(∏ i ∈ s, (1+f i))-1-∑ i ∈ s, f i‖ ≤ r*r := by
  induction s using Finset.induction_on with
  | empty => simp [hr,mul_nonneg hr hr]
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    let P := ∏ i ∈ s, (1+f i)
    have h : ‖P-1‖ ≤ r := ih.1
    have p : ‖P‖ ≤ 1 := by
      simpa using (norm_add_le_max (P-1) 1).trans (max_le (h.trans hr') (le_of_eq norm_one))
    constructor
    · rw [show (1+f a)*P-1 = P-1+f a*P by ring]
      apply (norm_add_le_max _ _).trans
      rw [norm_mul]
      exact max_le h ((mul_le_mul (hf a) p (norm_nonneg _) hr).trans (by simp))
    · rw [show (1+f a)*P-1-(f a+∑ i ∈ s, f i) =
          (P-1-∑ i ∈ s, f i)+f a*(P-1) by ring]
      apply (norm_add_le_max _ _).trans
      rw [norm_mul]
      exact max_le ih.2 (mul_le_mul (hf a) h (norm_nonneg _) hr)
omit [CompleteSpace K] [IsUltrametricDist K] in
lemma trunc (w : K) (l : ℕ) (hw : w^l = 2) (g : ℕ) :
    (∑ i ∈ range (2*g), if Odd (padicValNat 2 (i+1)) then w^(l+(i+1)) else (0:K)) =
    2 * ∑ j ∈ range g, if Even (padicValNat 2 (j+1)) then w^(2*(j+1)) else (0:K) := by
  induction g with
  | zero => simp
  | succ g ih =>
    have a : padicValNat 2 (2*g+1) = 0 := by
      simp only [Nat.padicValNat_def]
      exact Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr (by omega)))
    have b : padicValNat 2 (2*g+1+1) = padicValNat 2 (g+1)+1 := by
      rw [show 2*g+1+1 = (g+1)*2 by omega]
      simp only [Nat.padicValNat_def]
      rw [Nat.multiplicity_mul (by omega) (by decide),Nat.multiplicity_self (by decide)]
    rw [show 2*(g+1) = 2*g+1+1 by omega, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    simp only [a,b,Nat.odd_add_one,Nat.not_odd_iff_even,pow_add w l,hw]
    rw [show 2*g+1+1 = 2*(g+1) by omega]
    simp [mul_add,mul_ite]
omit [CompleteSpace K] in
lemma sumBound (f : ℕ → K) (b : ℝ) (hb : 0 ≤ b) (s : Finset ℕ)
    (h : ∀ i ∈ s, ‖f i‖ ≤ b) : ‖∑ i ∈ s, f i‖ ≤ b := by
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (norm_add_le_max _ _).trans (max_le (h a (by simp))
      (ih fun i hi => h i (mem_insert_of_mem hi)))
end Tail86
open Finset Filter Topology Tail86
theorem Conjectures.Erdos.Stoll86ProductTail : (
by
  classical
  exact
    ∀ g : ℕ, 1 ≤ g →
    let l := 2*g+1
    ∀ (K : Type) [NormedField K] [CompleteSpace K] [IsUltrametricDist K],
    ∀ (ι : Padic 2 →+* K), Isometry ι →
    ∀ w : K, w^l = 2 →
    let z := 1 + 2 * ∑ j ∈ Finset.range g,
      if Even (padicValNat 2 (j+1)) then w^(2*(j+1)) else (0 : K)
    let factors := fun n : ℕ =>
      if Odd (padicValNat 2 (n+1)) then 1 + w^(l+(n+1)) else (1 : K)
    ∃ P, HasProd factors P ∧ P ≠ 0 ∧ z ≠ 0 ∧ IsSquare (z / P)
) := by
  intro g hg l K _ _ _ ι hi w hw z factors
  have h2 : ‖(2:K)‖ = 1/2 := by
    have h := hi.norm_map_of_map_zero (map_zero ι) ((2:ℕ) : Padic 2)
    rw [Padic.norm_p, map_natCast] at h
    norm_num at h ⊢
    exact h
  have pw : ‖w‖^l = 1/2 := by rw [← norm_pow,hw,h2]
  have u : ‖w‖ < 1 := by
    by_contra! he
    have := one_le_pow₀ he (n := l)
    linarith
  let f := fun i : ℕ => if Odd (padicValNat 2 (i+1)) then w^(l+(i+1)) else (0:K)
  have bf (i : ℕ) : ‖f i‖ ≤ ‖w‖^(l+(i+1)) := by
    unfold f
    split
    · rw [norm_pow]
    · rw [norm_zero]; positivity
  have dec {i j : ℕ} (e : i ≤ j) : ‖w‖^j ≤ ‖w‖^i :=
    pow_le_pow_of_le_one (norm_nonneg _) u.le e
  have sm : Summable fun i => ‖f i‖ :=
    (summable_geometric_of_lt_one (norm_nonneg w) u).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun i => (bf i).trans (dec (by omega)))
  obtain ⟨P,hP⟩ := multipliable_one_add_of_summable sm
  have fac : factors = fun i => 1+f i := by
    funext i
    simp [factors,f,add_ite]
  rw [fac]
  have est := estimate f (‖w‖/2) (by positivity) (by linarith)
    (fun i => (bf i).trans ((dec (show l+1 ≤ l+(i+1) by omega)).trans (by rw [pow_succ,pw]; linarith)))
  have bP : ‖P-1‖ ≤ ‖w‖/2 := by
    apply le_of_tendsto (hP.sub_const 1).norm
    exact Eventually.of_forall fun s => (est s).1
  have un : ‖P‖ = 1 := by
    have a := norm_add_le_max (P-1) 1
    have b := norm_add_le_max (1-P) P
    rw [sub_add_cancel,norm_one] at a
    rw [sub_add_cancel,norm_one,norm_sub_rev] at b
    exact le_antisymm (a.trans (max_le (by linarith) le_rfl))
      ((le_max_iff.mp b).resolve_left (by linarith))
  have close : ‖P-z‖ ≤ ‖w‖/4 := by
    apply le_of_tendsto (hP.sub_const z).norm
    filter_upwards [eventually_ge_atTop (range (2*g))] with s hs
    have ht : ‖∑ i ∈ s \ range (2*g), f i‖ ≤ ‖w‖/4 := by
      apply sumBound _ _ (by positivity)
      intro i hi'
      have h := (mem_sdiff.mp hi').2
      simp only [mem_range,not_lt] at h
      by_cases e : i = 2*g
      · subst i
        have a : padicValNat 2 (2*g+1) = 0 := by
          rw [Nat.padicValNat_def]
          exact Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr (by omega)))
        simp [f,a]
        positivity
      · apply (bf i).trans
        apply (dec (show l+l+1 ≤ l+(i+1) by unfold l; omega)).trans
        rw [pow_succ,pow_add,pw]
        linarith
    have tz : z = 1+∑ i ∈ range (2*g), f i := by
      unfold f
      rw [trunc w l hw g]
    have hs' := sum_sdiff hs (f := f)
    change ‖(∏ i ∈ s, (1+f i))-z‖ ≤ _
    rw [show (∏ i ∈ s, (1+f i))-z =
      ((∏ i ∈ s, (1+f i))-1-∑ i ∈ s, f i)+(∑ i ∈ s \ range (2*g), f i) by
        rw [tz,← hs']; abel]
    exact (norm_add_le_max _ _).trans (max_le ((est s).2.trans (by nlinarith [norm_nonneg w])) ht)
  have nz : P ≠ 0 := norm_ne_zero_iff.mp (by rw [un]; norm_num)
  refine ⟨P,hP,nz,?_,nearSquare h2 _ ?_⟩
  · intro e
    rw [e,sub_zero,un] at close
    linarith
  · rw [div_sub_one nz,norm_div,un,div_one,norm_sub_rev]
    linarith
