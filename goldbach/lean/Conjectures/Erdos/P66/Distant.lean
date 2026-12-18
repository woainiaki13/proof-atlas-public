import Conjectures.Erdos.P66.Limit
import Mathlib.Tactic.GCongr

/- MathLab, Erdős 66. See Fields for copyright, source and MIT license. -/

/- RemoteBands -/
section
/-! Turn the four counts in a dyadic rectangle into weighted estimates.
The diagonal of a graph is absent because the stages are distinct. -/


open Finset Real
open scoped Classical

noncomputable section

namespace Erdos66.Remote

variable {α β V I J : Type*}

/-- A variable belongs to one dyadic interval because its top is recorded in full. -/
structure Bands (all : Finset α) (K : Finset I) (A : I → Finset α) : Prop where
  cover : all = K.biUnion A
  disjoint : Set.PairwiseDisjoint (K : Set I) A

theorem Bands.sub {all : Finset α} {K : Finset I} {A : I → Finset α}
    (h : Bands all K A) {i : I} (hi : i ∈ K) : A i ⊆ all := by
  rw [h.cover]
  exact fun _ ha ↦ mem_biUnion.mpr ⟨i, hi, ha⟩

theorem Bands.locate {all : Finset α} {K : Finset I} {A : I → Finset α}
    (h : Bands all K A) {a : α} (ha : a ∈ all) : ∃ i ∈ K, a ∈ A i := by
  rw [h.cover] at ha
  exact mem_biUnion.mp ha

theorem Bands.sum_eq {all : Finset α} {K : Finset I} {A : I → Finset α}
    (h : Bands all K A) (f : α → ℝ) :
    (∑ a ∈ all, f a) = ∑ i ∈ K, ∑ a ∈ A i, f a := by
  rw [h.cover, sum_biUnion h.disjoint]

/-- Multiplicity table on one pair of dyadic intervals. R = W₀/W. -/
structure Rectangle (A : Finset α) (D : Finset β) (m : α → β → ℕ)
    (U V R T B P : ℝ) : Prop where
  total : (∑ a ∈ A, ∑ b ∈ D, (m a b : ℝ)) ≤ B * √(U*V*R)
  row : ∀ a ∈ A, (∑ b ∈ D, (m a b : ℝ)) ≤ B * √(V*R)
  col : ∀ b ∈ D, (∑ a ∈ A, (m a b : ℝ)) ≤ P * (1 + √U/T)
  entry : ∀ a ∈ A, ∀ b ∈ D, (m a b : ℝ) ≤ P

namespace Rectangle

variable {A : Finset α} {D : Finset β} {m : α → β → ℕ}
    {U Z R T B P s : ℝ} {p : α → ℝ} {q : β → ℝ}

theorem weighted_total (h : Rectangle A D m U Z R T B P)
    (hu : 0 < U) (hz : 0 < Z) (hs : 0 ≤ s)
    (hp : ∀ a ∈ A, p a ∈ Set.Icc 0 (s / √U))
    (hq : ∀ b ∈ D, q b ∈ Set.Icc 0 (s / √Z)) :
    (∑ a ∈ A, ∑ b ∈ D, p a * q b * m a b) ≤ B*s^2*√R := by
  calc
    _ ≤ ∑ a ∈ A, ∑ b ∈ D, s/√U * (s/√Z) * m a b := by
      refine sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦ ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hp a ha).2 (hq b hb).2
        (hq b hb).1 (by positivity)) (Nat.cast_nonneg _)
    _ = s/√U * (s/√Z) * (∑ a ∈ A, ∑ b ∈ D, (m a b : ℝ)) := by simp only [mul_sum]
    _ ≤ s/√U * (s/√Z) * (B * √(U*Z*R)) := mul_le_mul_of_nonneg_left h.total (by positivity)
    _ = _ := by
      rw [Real.sqrt_mul (mul_nonneg hu.le hz.le), Real.sqrt_mul hu.le]
      have hu' := Real.sqrt_pos.mpr hu
      have hz' := Real.sqrt_pos.mpr hz
      field_simp

theorem weighted_row (h : Rectangle A D m U Z R T B P)
    (hz : 0 < Z) (hs : 0 ≤ s) (hq : ∀ b ∈ D, q b ≤ s / √Z) {a : α} (ha : a ∈ A) :
    (∑ b ∈ D, q b * m a b) ≤ B*s*√R := by
  calc
    _ ≤ ∑ b ∈ D, s/√Z * m a b := sum_le_sum fun b hb ↦
      mul_le_mul_of_nonneg_right (hq b hb) (Nat.cast_nonneg _)
    _ = s/√Z * (∑ b ∈ D, (m a b : ℝ)) := (mul_sum _ _ _).symm
    _ ≤ s/√Z * (B * √(Z*R)) := mul_le_mul_of_nonneg_left (h.row a ha) (by positivity)
    _ = _ := by
      rw [Real.sqrt_mul hz.le]
      have hz' := Real.sqrt_pos.mpr hz
      field_simp

theorem weighted_col (h : Rectangle A D m U Z R T B P)
    (hu : 0 < U) (hs : 0 ≤ s) (hp : ∀ a ∈ A, p a ≤ s / √U) {b : β} (hb : b ∈ D) :
    (∑ a ∈ A, p a * m a b) ≤ P*s*(1/√U + 1/T) := by
  calc
    _ ≤ ∑ a ∈ A, s/√U * m a b := sum_le_sum fun a ha ↦
      mul_le_mul_of_nonneg_right (hp a ha) (Nat.cast_nonneg _)
    _ = s/√U * (∑ a ∈ A, (m a b : ℝ)) := (mul_sum _ _ _).symm
    _ ≤ s/√U * (P * (1 + √U/T)) := mul_le_mul_of_nonneg_left (h.col b hb) (by positivity)
    _ = _ := by
      have hu' := Real.sqrt_pos.mpr hu
      simp only [div_eq_mul_inv]
      calc
        _ = P*s*(1*(√U)⁻¹ + (√U*(√U)⁻¹)*T⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hu'.ne']

end Rectangle

/-- A table can be built directly from the pair counts between label fibers. -/
def multiplicity (X : α → Finset ℕ) (Y : β → Finset ℕ) (n : ℕ) (a : α) (b : β) : ℕ :=
  (sumPairs (X a) (Y b) n).card

theorem sumPairs_card_biUnion_right (X : Finset ℕ) {D : Finset β} {Y : β → Finset ℕ}
    (hd : Set.PairwiseDisjoint (D : Set β) Y) (n : ℕ) :
    (∑ b ∈ D, (sumPairs X (Y b) n).card) = (sumPairs X (D.biUnion Y) n).card := by
  have h : Set.PairwiseDisjoint (D : Set β) (fun b ↦ sumPairs X (Y b) n) := by
    intro b hb c hc hne
    refine disjoint_left.mpr fun z hz hz' ↦ ?_
    exact disjoint_left.mp (hd hb hc hne) (mem_product.mp (mem_filter.mp hz).1).2
      (mem_product.mp (mem_filter.mp hz').1).2
  rw [← card_biUnion h]
  congr 1
  ext a
  simp only [mem_biUnion, sumPairs, mem_filter, mem_product]
  constructor
  · rintro ⟨b, hb, ⟨hx, hy⟩, he⟩
    exact ⟨⟨hx, b, hb, hy⟩, he⟩
  · rintro ⟨⟨hx, b, hb, hy⟩, he⟩
    exact ⟨b, hb, ⟨hx, hy⟩, he⟩

theorem sumPairs_card_biUnion_left (Y : Finset ℕ) {A : Finset α} {X : α → Finset ℕ}
    (hd : Set.PairwiseDisjoint (A : Set α) X) (n : ℕ) :
    (∑ a ∈ A, (sumPairs (X a) Y n).card) = (sumPairs (A.biUnion X) Y n).card := by
  have h : Set.PairwiseDisjoint (A : Set α) (fun a ↦ sumPairs (X a) Y n) := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun z hz hz' ↦ ?_
    exact disjoint_left.mp (hd ha hb hne) (mem_product.mp (mem_filter.mp hz).1).1
      (mem_product.mp (mem_filter.mp hz').1).1
  rw [← card_biUnion h]
  congr 1
  ext a
  simp only [mem_biUnion, sumPairs, mem_filter, mem_product]
  constructor
  · rintro ⟨b, hb, ⟨hx, hy⟩, he⟩
    exact ⟨⟨⟨b, hb, hx⟩, hy⟩, he⟩
  · rintro ⟨⟨⟨b, hb, hx⟩, hy⟩, he⟩
    exact ⟨b, hb, ⟨hx, hy⟩, he⟩

theorem rectangle_of_counts {A : Finset α} {D : Finset β}
    {X : α → Finset ℕ} {Y : β → Finset ℕ} (n : ℕ)
    (hx : Set.PairwiseDisjoint (A : Set α) X)
    (hy : Set.PairwiseDisjoint (D : Set β) Y)
    {U Z R T B P : ℝ}
    (ht : ((sumPairs (A.biUnion X) (D.biUnion Y) n).card : ℝ) ≤ B * √(U*Z*R))
    (hr : ∀ a ∈ A, ((sumPairs (X a) (D.biUnion Y) n).card : ℝ) ≤ B * √(Z*R))
    (hc : ∀ b ∈ D, ((sumPairs (A.biUnion X) (Y b) n).card : ℝ) ≤ P * (1 + √U/T))
    (he : ∀ a ∈ A, ∀ b ∈ D, ((sumPairs (X a) (Y b) n).card : ℝ) ≤ P) :
    Rectangle A D (multiplicity X Y n) U Z R T B P := by
  constructor
  · simp only [multiplicity, ← Nat.cast_sum, sumPairs_card_biUnion_right _ hy,
      sumPairs_card_biUnion_left _ hx]
    exact ht
  · intro a ha
    simp only [multiplicity, ← Nat.cast_sum, sumPairs_card_biUnion_right _ hy]
    exact hr a ha
  · intro b hb
    simp only [multiplicity, ← Nat.cast_sum, sumPairs_card_biUnion_left _ hx]
    exact hc b hb
  · exact he

end Erdos66.Remote
end
end

/- RemoteAggregate -/
section
/-! Assemble all older dyadic intervals against the whole later stage.
The upper bounds are uniform but the older free-string count may vary
from one band to another. -/


open Finset Real
open scoped Classical

noncomputable section

namespace Erdos66.Remote

variable {α β V I J Ω : Type*}

/-- s bounds the numerator of the sampling probability, typically a
constant depending on c times sqrt(log X). -/
structure DyadicBlocks (A : BipartiteLabels α β V) (p : V → ℝ) (s : ℝ) (I J : Type*) where
  older : Finset I
  later : Finset J
  left : I → Finset α
  right : J → Finset β
  left_bands : Bands A.left older left
  right_bands : Bands A.right later right
  u : I → ℝ
  v : J → ℝ
  gap : I → J → ℝ
  s_nonneg : 0 ≤ s
  u_pos : ∀ i ∈ older, 0 < u i
  v_pos : ∀ j ∈ later, 0 < v j
  p_left : ∀ i ∈ older, ∀ a ∈ left i, p (A.l a) ∈ Set.Icc 0 (s / √(u i))
  p_right : ∀ j ∈ later, ∀ b ∈ right j, p (A.r b) ∈ Set.Icc 0 (s / √(v j))

namespace DyadicBlocks

variable {A : BipartiteLabels α β V} {p : V → ℝ} {s : ℝ}
  (D : DyadicBlocks A p s I J) {m : α → β → ℕ} {B P T : ℝ}

def tables (m : α → β → ℕ) (T B P : ℝ) : Prop :=
  ∀ i ∈ D.older, ∀ j ∈ D.later,
    Rectangle (D.left i) (D.right j) m (D.u i) (D.v j) (D.gap i j) T B P

include D in
theorem p_nonneg (v : V) (hv : v ∈ A.vertices) : 0 ≤ p v := by
  rcases mem_union.mp hv with hl | hr
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp hl
    obtain ⟨i, hi, hai⟩ := D.left_bands.locate ha
    exact (D.p_left i hi a hai).1
  · obtain ⟨b, hb, rfl⟩ := mem_image.mp hr
    obtain ⟨j, hj, hbj⟩ := D.right_bands.locate hb
    exact (D.p_right j hj b hbj).1

theorem mean_le (h : D.tables m T B P) :
    graphMean (A.edges m) p ≤ ∑ i ∈ D.older, ∑ j ∈ D.later, B*s^2*√(D.gap i j) := by
  refine (A.graphMean_le m p D.p_nonneg).trans ?_
  rw [D.left_bands.sum_eq]
  refine sum_le_sum fun i hi ↦ ?_
  simp_rw [D.right_bands.sum_eq]
  rw [sum_comm]
  exact sum_le_sum fun j hj ↦ (h i hi j hj).weighted_total (D.u_pos i hi) (D.v_pos j hj)
    D.s_nonneg (D.p_left i hi) (D.p_right j hj)

theorem neighbor_le (h : D.tables m T B P) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hr : ∀ i ∈ D.older, (∑ j ∈ D.later, B*s*√(D.gap i j)) ≤ Δ)
    (hc : (∑ i ∈ D.older, P*s*(1/√(D.u i) + 1/T)) ≤ Δ)
    (v : V) : neighborMass (A.edges m) p v ≤ Δ := by
  refine A.neighborMass_le m p D.p_nonneg hΔ ?_ ?_ v
  · intro a ha
    obtain ⟨i, hi, hai⟩ := D.left_bands.locate ha
    rw [D.right_bands.sum_eq]
    exact le_trans (sum_le_sum fun j hj ↦
      (h i hi j hj).weighted_row (D.v_pos j hj) D.s_nonneg
        (fun b hb ↦ (D.p_right j hj b hb).2) hai) (hr i hi)
  · intro b hb
    obtain ⟨j, hj, hbj⟩ := D.right_bands.locate hb
    rw [D.left_bands.sum_eq]
    exact le_trans (sum_le_sum fun i hi ↦
      (h i hi j hj).weighted_col (D.u_pos i hi) D.s_nonneg
        (fun a ha ↦ (D.p_left i hi a ha).2) hbj) hc

theorem weight_le (h : D.tables m T B P) (e : Finset V) (he : e ∈ A.edges m) :
    A.weight m e ≤ P := by
  refine (A.weight_bounds m ?_ e he).2
  intro a ha b hb
  obtain ⟨i, hi, hai⟩ := D.left_bands.locate ha
  obtain ⟨j, hj, hbj⟩ := D.right_bands.locate hb
  exact (h i hi j hj).entry a hai b hbj

theorem tail_le {samples : Finset Ω} {w : Ω → ℝ} {chosen : Ω → Finset V} {U : Finset V}
    (law : SelectionLaw samples w chosen U p) (hs : A.vertices ⊆ U)
    (h : D.tables m T B P) (hP : 0 ≤ P) {R : ℝ}
    (hm : (∑ i ∈ D.older, ∑ j ∈ D.later, B*s^2*√(D.gap i j)) ≤ exp (-R))
    (hr : ∀ i ∈ D.older, (∑ j ∈ D.later, B*s*√(D.gap i j)) ≤ exp (-R))
    (hc : (∑ i ∈ D.older, P*s*(1/√(D.u i) + 1/T)) ≤ exp (-R))
    (t : ℕ) :
    eventMass samples w (fun ω ↦ (↑(2 * (t+1)^2 : ℕ) : ℝ) * P <
      graphWeight (A.edges m) (chosen ω) (A.weight m)) ≤
      3 * exp (-(↑(t+1 : ℕ) : ℝ) * R) := by
  have hg := (A.twoGraph m).enlarge hs
  have hΔ := D.neighbor_le h (exp_pos _).le hr hc
  exact (law.large_weight_le hg (fun v _ ↦ hΔ v) hP (D.weight_le h) t).trans
    (graph_tail_le_exp (law.graphMean_nonneg hg) (exp_pos _).le ((D.mean_le h).trans hm)
      le_rfl t)

theorem sum_by_card {K : Type*} {J' : Finset K} {g : K → ℝ} {a N : ℝ} (ha : 0 ≤ a)
    (hJ : (J'.card : ℝ) ≤ N) (hg : ∀ j ∈ J', g j ≤ a) : (∑ j ∈ J', g j) ≤ N*a := by
  refine (sum_le_sum hg).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hJ ha

/-- The three scalar tests after all varying older parameters have been bounded.
N may be a common upper bound on the number of dyadic intervals on each side. -/
theorem scalar_tests {N r h R : ℝ} (hn : 0 ≤ N) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (hr0 : 0 ≤ r) (hh0 : 0 ≤ h)
    (hn₁ : (D.older.card : ℝ) ≤ N) (hn₂ : (D.later.card : ℝ) ≤ N)
    (hr : ∀ i ∈ D.older, ∀ j ∈ D.later, √(D.gap i j) ≤ r)
    (hh : ∀ i ∈ D.older, 1/√(D.u i) + 1/T ≤ h)
    (hm : N * (N * (B*s^2*r)) ≤ exp (-R)) (ho : N * (B*s*r) ≤ exp (-R))
    (hl : N * (P*s*h) ≤ exp (-R)) :
    (∑ i ∈ D.older, ∑ j ∈ D.later, B*s^2*√(D.gap i j)) ≤ exp (-R) ∧
    (∀ i ∈ D.older, (∑ j ∈ D.later, B*s*√(D.gap i j)) ≤ exp (-R)) ∧
    (∑ i ∈ D.older, P*s*(1/√(D.u i) + 1/T)) ≤ exp (-R) := by
  have hs := D.s_nonneg
  refine ⟨le_trans ?_ hm, fun i hi ↦ le_trans ?_ ho, le_trans ?_ hl⟩
  · exact sum_by_card (by positivity) hn₁ fun i hi ↦ sum_by_card (by positivity) hn₂ fun j hj ↦
      mul_le_mul_of_nonneg_left (hr i hi j hj) (by positivity)
  · exact sum_by_card (by positivity) hn₂ fun j hj ↦
      mul_le_mul_of_nonneg_left (hr i hi j hj) (by positivity)
  · exact sum_by_card (by positivity) hn₁ fun i hi ↦
      mul_le_mul_of_nonneg_left (hh i hi) (by positivity)

end DyadicBlocks
end Erdos66.Remote
end
end

/- RemoteTiny -/
section
/-! The very small earlier summands of §7. No selection probability at the
earlier end is used. A fixed later variable identifies a single low value
or one class satisfying the extra interval test. -/


open Finset Real
open scoped Classical

noncomputable section

namespace Erdos66.Remote

variable {α β V Ω : Type*}

theorem mem_sumPairs {X Y : Finset ℕ} {n : ℕ} {p : ℕ × ℕ} :
    p ∈ sumPairs X Y n ↔ (p.1 ∈ X ∧ p.2 ∈ Y) ∧ p.1+p.2 = n := by
  rw [sumPairs, mem_filter, mem_product]

theorem sumPairs_card_le (X Y : Finset ℕ) (n : ℕ) : (sumPairs X Y n).card ≤ X.card := by
  refine card_le_card_of_injOn Prod.fst (fun _ h ↦ (mem_sumPairs.mp h).1.1) ?_
  rintro ⟨x,y⟩ h₁ ⟨x',y'⟩ h₂ he
  have h₁' : x + y = n := (mem_sumPairs.mp h₁).2
  have h₂' : x' + y' = n := (mem_sumPairs.mp h₂).2
  change x = x' at he
  exact Prod.ext he (show y = y' by omega)

theorem sumPairs_mono {X Y X' Y' : Finset ℕ} (hx : X ⊆ X') (hy : Y ⊆ Y') (n : ℕ) :
    sumPairs X Y n ⊆ sumPairs X' Y' n :=
  filter_subset_filter _ (product_subset_product hx hy)

/-- Reduction of the later word modulo q does not multiply the number
of actual representations: its full value is n minus the old argument. -/
theorem lowest_digit_bound {q : ℕ} (hq : 0 < q) {X Y D : Finset ℕ}
    (hy : ∀ y ∈ Y, y % q ∈ D) {P : ℝ} (h : CyclicBound q X D P) (n : ℕ) :
    ((sumPairs X Y n).card : ℝ) ≤ P := by
  let low := fun p : ℕ × ℕ ↦ (p.1, p.2 % q)
  refine (Nat.cast_le.mpr (card_le_card_of_injOn low ?_ ?_)).trans (h _ (Nat.mod_lt n hq))
  · intro p hp
    obtain ⟨⟨hx, hy'⟩, he⟩ := mem_sumPairs.mp hp
    refine mem_cyclicPairs.mpr ⟨⟨hx, hy _ hy'⟩, ?_⟩
    change (p.1 + p.2 % q) % q = n % q
    rw [Nat.add_mod_mod, he]
  · rintro ⟨x,y⟩ h₁ ⟨x',y'⟩ h₂ he
    have h₁' : x + y = n := (mem_sumPairs.mp h₁).2
    have h₂' : x' + y' = n := (mem_sumPairs.mp h₂).2
    have hx : x = x' := congrArg Prod.fst he
    exact Prod.ext hx (show y = y' by omega)

theorem lowest_free {q Z : ℕ} (hq : 0 < q) (hz : Z ≤ q)
    {Y : Finset ℕ} {a : ℕ} (hy : ∀ y ∈ Y, y % q = a) (n : ℕ) :
    ((sumPairs (range Z) Y n).card : ℝ) ≤ 1 := by
  refine lowest_digit_bound hq (D := {a}) (fun y h ↦ mem_singleton.mpr (hy y h)) ?_ n
  exact (cyclicBound_right {a} (fun x hx ↦ (mem_range.mp hx).trans_le hz)).weaken (by simp)

theorem lowest_restricted {q Z M : ℕ} (hq : 0 < q) (hz : Z ≤ M)
    {Y D : Finset ℕ} (hy : ∀ y ∈ Y, y % q ∈ D)
    {H T : ℝ} (hT : 1 ≤ T) (hm : (M : ℝ) ≤ √(q : ℝ))
    (h : CyclicBound q (range M) D (H + 20 * ((M : ℝ) / √(q : ℝ) / T))) (n : ℕ) :
    ((sumPairs (range Z) Y n).card : ℝ) ≤ H + 20 := by
  apply lowest_digit_bound hq hy _ n
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have h1 := (div_le_one (Real.sqrt_pos.mpr hq')).mpr hm
  have h2 := (div_le_one (zero_lt_one.trans_le hT)).mpr (h1.trans hT)
  exact (h.subsets (range_mono hz) (Subset.refl _)).weaken
    (add_le_add le_rfl (mul_le_of_le_one_right (by norm_num) h2))

def tinyLabels (D : Finset β) (Y : β → Finset ℕ) (Z n : ℕ) : Finset β :=
  D.filter fun b ↦ (sumPairs (range Z) (Y b) n).Nonempty

def tinyVertices (A : BipartiteLabels α β V) (Y : β → Finset ℕ) (Z n : ℕ) : Finset V :=
  (tinyLabels A.right Y Z n).image A.r

theorem tinyLabels_card {D : Finset β} {Y : β → Finset ℕ}
    (hy : Set.PairwiseDisjoint (D : Set β) Y) (Z n : ℕ) :
    (tinyLabels D Y Z n).card ≤ Z := by
  calc
    _ = ∑ _b ∈ tinyLabels D Y Z n, 1 := card_eq_sum_ones _
    _ ≤ ∑ b ∈ tinyLabels D Y Z n, (sumPairs (range Z) (Y b) n).card :=
      sum_le_sum fun _ hb ↦ card_pos.mpr (mem_filter.mp hb).2
    _ ≤ ∑ b ∈ D, (sumPairs (range Z) (Y b) n).card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ Nat.zero_le _)
    _ ≤ Z := by
      rw [sumPairs_card_biUnion_right _ hy]
      exact (sumPairs_card_le _ _ _).trans_eq (card_range _)

theorem tinyVertices_sub (A : BipartiteLabels α β V) (Y : β → Finset ℕ) (Z n : ℕ) :
    tinyVertices A Y Z n ⊆ A.vertices := by
  intro v hv
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
  exact A.r_mem (mem_filter.mp hb).1

theorem tinyVertices_card (A : BipartiteLabels α β V) {Y : β → Finset ℕ}
    (hy : Set.PairwiseDisjoint (A.right : Set β) Y) (Z n : ℕ) :
    (tinyVertices A Y Z n).card ≤ Z :=
  card_image_le.trans (tinyLabels_card hy Z n)

/-- All selected later arguments in the stage are read from their actual labels. -/
def ReadRight (A : BipartiteLabels α β V) (Y : β → Finset ℕ) (C : Finset V)
    (M : Set ℕ) (u v : ℕ) : Prop :=
  ∀ y ∈ M, u ≤ y → y < v → ∃ b ∈ A.right, y ∈ Y b ∧ A.r b ∈ C

def cutPairs (M : Set ℕ) (t Z u v n : ℕ) :=
  (antidiagonal n).filter (fun a ↦
    a.1 ∈ M ∩ Set.Ico t Z ∧ a.2 ∈ M ∩ Set.Ico u v)

theorem conv_cut_eq_card (M : Set ℕ) (t Z u v n : ℕ) :
    conv (cut (memWeight M) t Z) (cut (memWeight M) u v) n =
      ((cutPairs M t Z u v n).card : ℝ) := by
  rw [cut_memWeight, cut_memWeight, conv_memWeight]
  unfold cutPairs
  congr 2
  ext
  simp only [mem_filter]

theorem tiny_conv_le {A : BipartiteLabels α β V} {Y : β → Finset ℕ}
    {M : Set ℕ} {C : Finset V} {u v Z n : ℕ} (hr : ReadRight A Y C M u v)
    {P : ℝ} (hp : 0 ≤ P) (hc : ∀ b ∈ A.right, ((sumPairs (range Z) (Y b) n).card : ℝ) ≤ P) :
    conv (cut (memWeight M) 0 Z) (cut (memWeight M) u v) n ≤
      ((tinyVertices A Y Z n ∩ C).card : ℝ) * P := by
  let S := (tinyLabels A.right Y Z n).filter (fun b ↦ A.r b ∈ C)
  have hS : S ⊆ A.right := (filter_subset _ _).trans (filter_subset _ _)
  have hs : S.card ≤ (tinyVertices A Y Z n ∩ C).card := by
    refine card_le_card_of_injOn A.r ?_ (A.r_inj.mono (coe_subset.mpr hS))
    intro b hb
    obtain ⟨hb', hc'⟩ := mem_filter.mp hb
    exact mem_inter.mpr ⟨mem_image_of_mem _ hb', hc'⟩
  rw [conv_cut_eq_card]
  let Q := fun b ↦ sumPairs (range Z) (Y b) n
  have hsub : cutPairs M 0 Z u v n ⊆ S.biUnion Q := by
    intro a ha
    obtain ⟨he, ⟨_, _, hx⟩, hy, hu, hv⟩ := mem_filter.mp ha
    obtain ⟨b, hb, hby, hbc⟩ := hr _ hy hu hv
    have hmem : a ∈ Q b := mem_sumPairs.mpr
      ⟨⟨mem_range.mpr hx, hby⟩, mem_antidiagonal.mp he⟩
    exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_filter.mpr ⟨hb, a, hmem⟩, hbc⟩, hmem⟩
  calc
    _ ≤ (↑(∑ b ∈ S, (Q b).card) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ (S.card : ℝ) * P := by
      rw [Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun b hb ↦ hc b (hS hb)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hp

end Erdos66.Remote
end
end

/- RemoteTail -/
section
/-! A single upper-tail bound for the actual ordered convolution in §7.
The old side is unrestricted on [0,Z) for the estimate of its tiny part. -/


open Finset Real
open scoped Classical

noncomputable section

namespace Erdos66.Remote

variable {α β V I J Ω : Type*}

def ReadLeft (A : BipartiteLabels α β V) (X : α → Finset ℕ) (C : Finset V)
    (M : Set ℕ) (Z t : ℕ) : Prop :=
  ∀ x ∈ M, Z ≤ x → x < t → ∃ a ∈ A.left, x ∈ X a ∧ A.l a ∈ C

theorem large_conv_le {A : BipartiteLabels α β V} {X : α → Finset ℕ} {Y : β → Finset ℕ}
    {M : Set ℕ} {C : Finset V} {Z t u v : ℕ}
    (hl : ReadLeft A X C M Z t) (hr : ReadRight A Y C M u v) (n : ℕ) :
    conv (cut (memWeight M) Z t) (cut (memWeight M) u v) n ≤
      graphWeight (A.edges (multiplicity X Y n)) C (A.weight (multiplicity X Y n)) := by
  rw [conv_cut_eq_card, A.graphWeight_eq]
  let S := fun a b ↦ if A.l a ∈ C ∧ A.r b ∈ C then sumPairs (X a) (Y b) n else ∅
  have hh : cutPairs M Z t u v n ⊆ A.left.biUnion (fun a ↦ A.right.biUnion (S a)) := by
    intro z hz
    obtain ⟨he, ⟨hx, hz, ht⟩, hy, hu, hv⟩ := mem_filter.mp hz
    obtain ⟨a, ha, hax, hac⟩ := hl _ hx hz ht
    obtain ⟨b, hb, hby, hbc⟩ := hr _ hy hu hv
    refine mem_biUnion.mpr ⟨a, ha, mem_biUnion.mpr ⟨b, hb, ?_⟩⟩
    simp only [S, hac, hbc, and_self, ↓reduceIte]
    exact mem_sumPairs.mpr ⟨⟨hax, hby⟩, mem_antidiagonal.mp he⟩
  have hcard : (cutPairs M Z t u v n).card ≤ ∑ a ∈ A.left, ∑ b ∈ A.right, (S a b).card :=
    (card_le_card hh).trans (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_biUnion_le))
  refine (Nat.cast_le.mpr hcard).trans_eq ?_
  simp only [Nat.cast_sum]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  unfold S multiplicity
  split_ifs <;> simp

theorem far_vanish (M : Set ℕ) {t u v n : ℕ} (ht : t ≤ v) (hn : 2*v ≤ n) :
    conv (cut (memWeight M) 0 t) (cut (memWeight M) u v) n = 0 := by
  refine sum_eq_zero fun z hz ↦ ?_
  have he := mem_antidiagonal.mp hz
  unfold cut
  split_ifs <;> first | omega | simp

namespace DyadicBlocks

variable {A : BipartiteLabels α β V} {p : V → ℝ} {s : ℝ}
  (D : DyadicBlocks A p s I J) {X : α → Finset ℕ} {Y : β → Finset ℕ}
  {M : Ω → Set ℕ} {C : Ω → Finset V} {samples : Finset Ω} {w : Ω → ℝ}
  {U : Finset V} {Z t u v : ℕ} {T B P P₀ R R₀ q : ℝ}

theorem tiny_mass_le (hY : Set.PairwiseDisjoint (A.right : Set β) Y)
    (hq : 0 ≤ q) (hp : ∀ b ∈ A.right, p (A.r b) ≤ q)
    (hz : (Z : ℝ) * q ≤ exp (-R₀)) (n : ℕ) :
    (∑ x ∈ tinyVertices A Y Z n, p x) ≤ exp (-R₀) := by
  refine le_trans (sum_by_card hq (Nat.cast_le.mpr (tinyVertices_card A hY Z n)) ?_) hz
  intro x hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
  exact hp b (mem_filter.mp hb).1

/-- Uniform in the integer target n. The large dyadic rectangles appear
in one graph, with a separate estimate only for the tiny initial interval. -/
theorem stage_tail
    (law : SelectionLaw samples w C U p) (hU : A.vertices ⊆ U)
    (hz : Z ≤ t) (ht : t ≤ v)
    (hl : ∀ ω ∈ samples, ReadLeft A X (C ω) (M ω) Z t)
    (hr : ∀ ω ∈ samples, ReadRight A Y (C ω) (M ω) u v)
    (hY : Set.PairwiseDisjoint (A.right : Set β) Y)
    (hP : 0 ≤ P) (hP₀ : 0 ≤ P₀)
    (hrect : ∀ n < 2*v, D.tables (multiplicity X Y n) T B P)
    (hc : ∀ n < 2*v, ∀ b ∈ A.right, ((sumPairs (range Z) (Y b) n).card : ℝ) ≤ P₀)
    (hm : (∑ i ∈ D.older, ∑ j ∈ D.later, B*s^2*√(D.gap i j)) ≤ exp (-R))
    (hrow : ∀ i ∈ D.older, (∑ j ∈ D.later, B*s*√(D.gap i j)) ≤ exp (-R))
    (hcol : (∑ i ∈ D.older, P*s*(1/√(D.u i) + 1/T)) ≤ exp (-R))
    (hq : 0 ≤ q) (hp : ∀ b ∈ A.right, p (A.r b) ≤ q)
    (hsmall : (Z : ℝ)*q ≤ exp (-R₀)) (k r : ℕ) :
    eventMass samples w (fun ω ↦ ∃ n : ℕ,
      (k : ℝ)*P₀ + (↑(2 * (r+1)^2 : ℕ) : ℝ)*P <
        conv (cut (memWeight (M ω)) 0 t) (cut (memWeight (M ω)) u v) n) ≤
      (↑(2*v : ℕ) : ℝ) * (exp (-(k : ℝ)*R₀) + 3*exp (-(↑(r+1 : ℕ) : ℝ)*R)) := by
  let E := fun n ω ↦ k ≤ (tinyVertices A Y Z n ∩ C ω).card
  let F := fun n ω ↦ (↑(2 * (r+1)^2 : ℕ) : ℝ)*P <
    graphWeight (A.edges (multiplicity X Y n)) (C ω) (A.weight (multiplicity X Y n))
  calc
    _ ≤ eventMass samples w (fun ω ↦ ∃ n ∈ range (2*v), E n ω ∨ F n ω) := by
      apply eventMass_mono law.nonneg
      rintro ω hω ⟨n, hn⟩
      have hnv : n < 2*v := by
        by_contra! hv
        rw [far_vanish _ ht hv] at hn
        exact not_lt_of_ge (by positivity) hn
      refine ⟨n, mem_range.mpr hnv, ?_⟩
      by_contra! he
      have h₁ := tiny_conv_le (hr ω hω) hP₀ (hc n hnv)
      have h₂ := large_conv_le (hl ω hω) (hr ω hω) n
      have h₃ := h₁.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (lt_of_not_ge he.1).le) hP₀)
      have h₄ := h₂.trans (le_of_not_gt he.2)
      rw [cut_split (memWeight (M ω)) (Nat.zero_le Z) hz, conv_add_left] at hn
      exact not_lt_of_ge (add_le_add h₃ h₄) hn
    _ ≤ _ := eventMass_union_bound law.nonneg (range (2*v)) (fun n ω ↦ E n ω ∨ F n ω)
    _ ≤ _ := by
      conv_rhs => rw [← card_range (2*v), ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun n hn ↦ (eventMass_or law.nonneg (E n) (F n)).trans ?_
      refine add_le_add ?_ (D.tail_le law hU (hrect n (mem_range.mp hn)) hP hm hrow hcol r)
      exact law.many_selected_exp ((tinyVertices_sub A Y Z n).trans hU)
        (tiny_mass_le hY hq hp hsmall n) k

end DyadicBlocks
end Erdos66.Remote
end
end

/- RemoteExponents -/
section
/-! Uniform exponents of §7. We write L = h^100 so that all comparisons
of powers use natural exponents. The two thresholds are of orders
L^(1/5) and L^(2/5), respectively. -/


open Finset Real Filter
open scoped Classical Topology

noncomputable section

namespace Erdos66.Remote

variable {h : ℝ}

theorem gain (hh : 10 ≤ h) {a b : ℕ} (hab : a < b) : 10*h^a ≤ h^b := by
  have h1 : 1 ≤ h := by linarith
  calc
    _ ≤ h*h^a := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = h^(a+1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ h1 hab

theorem inverse_losses (hh : 10 ≤ h) {U T : ℝ}
    (hu : exp (h^78) ≤ U) (ht : exp (h^96) ≤ T) :
    1/√U + 1/T ≤ exp (-(h^76)) := by
  have h1 : 1 ≤ h := by linarith
  have hn : 0 ≤ h := by linarith
  have h₁ : 1/√U ≤ exp (-(h^77)) := by
    refine (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (exp_pos _)) (Real.sqrt_le_sqrt hu)).trans ?_
    rw [← exp_half, one_div, ← exp_neg, exp_le_exp]
    linarith only [gain hh (show 77 < 78 by decide), pow_nonneg hn 77]
  have h₂ : 1/T ≤ exp (-(h^77)) := by
    refine (one_div_le_one_div_of_le (exp_pos _) ht).trans ?_
    rw [one_div, ← exp_neg, exp_le_exp]
    exact neg_le_neg (pow_le_pow_right₀ h1 (by decide))
  have h₃ : 2 ≤ exp (h^76) := by
    linarith only [one_le_pow₀ h1 (n := 76), add_one_le_exp (h^76)]
  calc
    _ ≤ 2 * exp (-(h^77)) := by linarith only [h₁, h₂]
    _ ≤ exp (h^76) * exp (-(h^77)) := mul_le_mul_of_nonneg_right h₃ (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add, exp_le_exp]
      linarith only [gain hh (show 76 < 77 by decide), pow_nonneg hn 76]

theorem scalar_gaps (hh : 10 ≤ h) {N B P s : ℝ}
    (hN : N ∈ Set.Icc 0 (exp (h^10))) (hB : B ∈ Set.Icc 0 (exp (h^10)))
    (hP : P ∈ Set.Icc 0 (h^5)) (hs : s ∈ Set.Icc 0 (exp (h^10))) :
    N * (N * (B*s^2*exp (-(h^90)))) ≤ exp (-(h^75)) ∧
    N * (B*s*exp (-(h^90))) ≤ exp (-(h^75)) ∧
    N * (P*s*exp (-(h^76))) ≤ exp (-(h^75)) := by
  have h1 : 1 ≤ h := by linarith
  have h0 : 0 ≤ h := by linarith
  have hp : P ≤ exp (h^10) := by
    refine hP.2.trans ?_
    exact (pow_le_pow_right₀ h1 (show 5 ≤ 10 by decide)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  obtain ⟨hn, hnu⟩ := hN
  obtain ⟨hb, hbu⟩ := hB
  obtain ⟨hs0, hsu⟩ := hs
  have h10 : h^10 ≤ h^75 := pow_le_pow_right₀ h1 (by decide)
  have h90 := gain hh (show 75 < 90 by decide)
  have h76 := gain hh (show 75 < 76 by decide)
  have h75 := pow_nonneg h0 75
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ exp (h^10) * (exp (h^10) * (exp (h^10)*exp (h^10)^2*exp (-(h^90)))) := by
        gcongr
      _ ≤ _ := by
        rw [sq, ← exp_add, ← exp_add, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
        linarith only [h10, h90, h75]
  · calc
      _ ≤ exp (h^10) * (exp (h^10)*exp (h^10)*exp (-(h^90))) := by gcongr
      _ ≤ _ := by
        rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
        linarith only [h10, h90, h75]
  · have hp0 := hP.1
    calc
      _ ≤ exp (h^10) * (exp (h^10)*exp (h^10)*exp (-(h^76))) := by gcongr
      _ ≤ _ := by
        rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
        linarith only [h10, h76, h75]

theorem small_exponent (hh : 10 ≤ h) {z q : ℝ} (hz : z ≤ exp (h^80))
    (hq : q ∈ Set.Icc 0 (exp (-(h^90)))) : z*q ≤ exp (-(h^85)) := by
  have h1 : 1 ≤ h := by linarith
  refine (mul_le_mul hz hq.2 hq.1 (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith only [gain hh (show 85 < 90 by decide),
    pow_le_pow_right₀ h1 (show 80 ≤ 85 by decide), one_le_pow₀ h1 (n := 85)]

/-- A positive integer threshold, even at a perfect power. -/
def threshold (h : ℝ) (a : ℕ) := ⌊h^a⌋₊ + 1

theorem threshold_lo (h : ℝ) (a : ℕ) : h^a ≤ (threshold h a : ℝ) := by
  rw [threshold, Nat.cast_add, Nat.cast_one]
  exact (Nat.lt_floor_add_one _).le

theorem threshold_hi (hh : 10 ≤ h) (a : ℕ) : (threshold h a : ℝ) ≤ 2*h^a := by
  have h1 : 1 ≤ h := by linarith
  rw [threshold, Nat.cast_add, Nat.cast_one]
  linarith only [Nat.floor_le (by positivity : 0 ≤ h^a), one_le_pow₀ h1 (n := a)]

theorem cost_le (hh : 10 ≤ h) {P₀ P : ℝ} (hp₀ : P₀ ≤ h^5) (hp : P ≤ h^5) :
    (threshold h 20 : ℝ)*P₀ + (↑(2 * (threshold h 40)^2 : ℕ) : ℝ)*P ≤ 10*h^85 := by
  have h1 : 1 ≤ h := by linarith
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  have hm {a b c d : ℝ} (hac : a ≤ c) (hbd : b ≤ d) (ha : 0 ≤ a) (hd : 0 ≤ d) : a*b ≤ c*d :=
    (mul_le_mul_of_nonneg_left hbd ha).trans (mul_le_mul_of_nonneg_right hac hd)
  calc
    _ ≤ (2*h^20)*h^5 + (2*(2*h^40)^2)*h^5 := add_le_add
        (hm (threshold_hi hh 20) hp₀ (Nat.cast_nonneg _) (by positivity))
        (hm (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (threshold_hi hh 40) 2) (by norm_num))
          hp (by positivity) (by positivity))
    _ = 2*h^25 + 8*h^85 := by ring
    _ ≤ _ := by linarith only [pow_le_pow_right₀ h1 (show 25 ≤ 85 by decide)]

theorem probability_le (hh : 10 ≤ h) {v : ℝ} (hv : v ≤ exp (2*h^100)) :
    v * (exp (-(threshold h 20 : ℝ)*h^85) + 3*exp (-(threshold h 40 : ℝ)*h^75)) ≤
      exp (-(2*h^100)) := by
  have h1 : 1 ≤ h := by linarith
  have h0 : 0 ≤ h := by linarith
  have ha : exp (-(threshold h 20 : ℝ)*h^85) ≤ exp (-(h^105)) := by
    rw [exp_le_exp, neg_mul, neg_le_neg_iff]
    exact le_trans (pow_add h 20 85).le (mul_le_mul_of_nonneg_right
      (threshold_lo h 20) (pow_nonneg h0 _))
  have hb : exp (-(threshold h 40 : ℝ)*h^75) ≤ exp (-(h^105)) := by
    rw [exp_le_exp, neg_mul, neg_le_neg_iff]
    exact le_trans (pow_le_pow_right₀ h1 (show 105 ≤ 40+75 by decide))
      ((pow_add h 40 75).le.trans (mul_le_mul_of_nonneg_right
        (threshold_lo h 40) (pow_nonneg h0 _)))
  have h4 : 4 ≤ exp (h^100) := by
    linarith only [hh, pow_le_pow_right₀ h1 (show 1 ≤ 100 by decide), add_one_le_exp (h^100)]
  calc
    _ ≤ exp (2*h^100) * (4 * exp (-(h^105))) :=
      mul_le_mul hv (by linarith only [ha, hb]) (by positivity) (exp_pos _).le
    _ ≤ exp (2*h^100) * (exp (h^100) * exp (-(h^105))) := by gcongr
    _ ≤ _ := by
      rw [← exp_add, ← exp_add, exp_le_exp]
      linarith only [gain hh (show 100 < 105 by decide), pow_nonneg h0 100]

end Erdos66.Remote
end
end

/- RemoteStage -/
section
/-! A quantitative version of (21). The failure probability is bounded
after taking the union over every target in the stage. -/


open Finset Real Filter
open scoped Classical Topology

noncomputable section

namespace Erdos66.Remote

variable {α β V I J Ω : Type*}

namespace DyadicBlocks

variable {A : BipartiteLabels α β V} {p : V → ℝ} {s : ℝ}
    (D : DyadicBlocks A p s I J) {X : α → Finset ℕ} {Y : β → Finset ℕ}
    {M : Ω → Set ℕ} {C : Ω → Finset V} {samples : Finset Ω} {w : Ω → ℝ}
    {U : Finset V} {Z t u v : ℕ} {T B P h : ℝ}

set_option maxRecDepth 4096 in
/-- A single estimate with all dyadic bands, both kinds of losses, the tiny
initial interval, and the integer targets accounted for. Here h^100 = log u. -/
theorem stage_exponential
    (law : SelectionLaw samples w C U p) (hU : A.vertices ⊆ U)
    (hz : Z ≤ t) (ht : t ≤ v)
    (hl : ∀ ω ∈ samples, ReadLeft A X (C ω) (M ω) Z t)
    (hr : ∀ ω ∈ samples, ReadRight A Y (C ω) (M ω) u v)
    (hY : Set.PairwiseDisjoint (A.right : Set β) Y)
    (hh : 10 ≤ h)
    (hn₁ : (D.older.card : ℝ) ≤ exp (h^10)) (hn₂ : (D.later.card : ℝ) ≤ exp (h^10))
    (hs : s ≤ exp (h^10)) (hB : B ∈ Set.Icc 0 (exp (h^10))) (hP : P ∈ Set.Icc 0 (h^5))
    (hu : ∀ i ∈ D.older, exp (h^78) ≤ D.u i)
    (hgap : ∀ i ∈ D.older, ∀ j ∈ D.later, √(D.gap i j) ≤ exp (-(h^90)))
    (hT : exp (h^96) ≤ T)
    (hrect : ∀ n < 2*v, D.tables (multiplicity X Y n) T B P)
    (hc : ∀ n < 2*v, ∀ b ∈ A.right, ((sumPairs (range Z) (Y b) n).card : ℝ) ≤ h^5)
    (hp : ∀ b ∈ A.right, p (A.r b) ≤ exp (-(h^90)))
    (hZ : (Z : ℝ) ≤ exp (h^80)) (hv : (↑(2*v : ℕ) : ℝ) ≤ exp (2*h^100)) :
    eventMass samples w (fun ω ↦ ∃ n : ℕ, 10*h^85 <
      conv (cut (memWeight (M ω)) 0 t) (cut (memWeight (M ω)) u v) n) ≤
      exp (-(2*h^100)) := by
  have h0 : 0 ≤ h := by linarith
  obtain ⟨hm, ho, hi⟩ := scalar_gaps hh ⟨(exp_pos (h^10)).le, le_rfl⟩ hB hP
    ⟨D.s_nonneg, hs⟩
  obtain ⟨h₁, h₂, h₃⟩ := D.scalar_tests (exp_pos _).le hB.1 hP.1
    (exp_pos _).le (exp_pos _).le hn₁ hn₂ hgap
    (fun i hi ↦ inverse_losses hh (hu i hi) hT) hm ho hi
  have hsmall := small_exponent hh hZ ⟨(exp_pos (-(h^90))).le, le_rfl⟩
  have hb := D.stage_tail law hU hz ht hl hr hY hP.1 (pow_nonneg h0 5)
    hrect hc h₁ h₂ h₃ (exp_pos _).le hp hsmall (threshold h 20) ⌊h^40⌋₊
  apply le_trans _ (hb.trans (probability_le hh hv))
  apply eventMass_mono law.nonneg
  rintro ω _ ⟨n, hn⟩
  exact ⟨n, lt_of_le_of_lt (cost_le hh le_rfl hP.2) hn⟩

end DyadicBlocks

set_option maxRecDepth 4096 in
/-- This is the third inequality of StageGood, simultaneously for every n. -/
theorem far_stage_good {s : Finset Ω} {w : Ω → ℝ} (hw : ∀ ω ∈ s, 0 ≤ w ω)
    {M : Ω → Set ℕ} {t u v : ℕ} {ε h : ℝ}
    (hu : 0 < (u : ℝ)) (hl : h^100 = log (u : ℝ)) (he : 10*h^85 ≤ ε*h^100)
    (hb : eventMass s w (fun ω ↦ ∃ n : ℕ, 10*h^85 <
      conv (cut (memWeight (M ω)) 0 t) (cut (memWeight (M ω)) u v) n) ≤
      exp (-(2*h^100))) :
    eventMass s w (fun ω ↦ ¬∀ n : ℕ,
      conv (cut (memWeight (M ω)) 0 t) (cut (memWeight (M ω)) u v) n ≤ ε * log (u : ℝ))
      ≤ 1 / (u : ℝ)^2 := by
  have hprob : exp (-(2*h^100)) = 1 / (u : ℝ)^2 := by
    rw [hl, exp_neg, ← one_div, two_mul, exp_add, exp_log hu, sq]
  refine le_trans ?_ (hb.trans_eq hprob)
  apply eventMass_mono hw
  intro ω _ h
  obtain ⟨n, hn⟩ := not_forall.mp h
  exact ⟨n, lt_of_le_of_lt (he.trans_eq (by rw [hl])) (lt_of_not_ge hn)⟩

end Erdos66.Remote
end
end

/- RemoteScale -/
section
/-! Uniform elimination of the losses in §7. The large coefficient C is
fixed first. The subsequent threshold works for every d ≤ log(log L). -/


open Finset Real Filter
open scoped Classical Topology

noncomputable section

namespace Erdos66.Remote

/-- Only C and ε determine the common threshold. The stage index and the
ages of all earlier bands are absent. -/
structure LargeScale (L h : ℝ) (C : ℕ) (ε : ℝ) : Prop where
  eq : h^100 = L
  large : 10 ≤ h
  coeff : (C : ℝ) ≤ h
  log_lo : 1 ≤ log L
  log_hi : log L ≤ h
  loglog : (C : ℝ) * (log (log L))^2 ≤ log L / 20
  error : 10*h^85 ≤ ε*L

theorem slow_square (C : ℕ) :
    ∀ᶠ x : ℝ in atTop, (C : ℝ) * (log x)^2 ≤ x / 20 := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (s := 1) zero_lt_one).def
    (show (0 : ℝ) < 1 / (20*((C : ℝ)+1)) by positivity)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  rw [Real.rpow_two, Real.rpow_one, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg hx0] at hx
  calc
    _ ≤ ((C : ℝ)+1) * (log x)^2 := by gcongr; linarith
    _ ≤ ((C : ℝ)+1) * (1 / (20*((C : ℝ)+1)) * x) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := by field_simp

theorem eventually_large (C : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∃ h : ℝ, LargeScale L h C ε := by
  let a : ℝ := ((100 : ℕ) : ℝ)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hlog := (isLittleO_log_rpow_atTop ha).def (show (0 : ℝ) < 1 by norm_num)
  have ht := tendsto_rpow_atTop ha
  filter_upwards [eventually_ge_atTop (1 : ℝ), ht.eventually_ge_atTop 10,
    ht.eventually_ge_atTop C, ht.eventually_ge_atTop (10/ε),
    tendsto_log_atTop.eventually_ge_atTop 1, hlog,
    tendsto_log_atTop.eventually (slow_square C)] with L hL hl hc he' hl' hlog' hll
  have h0 := zero_le_one.trans hL
  let h := L ^ a
  have hpos : 0 < h := by unfold h; positivity
  have h100 : h^100 = L := Real.rpow_inv_natCast_pow h0 (by decide)
  refine ⟨h, h100, hl, hc, hl', ?_, hll, ?_⟩
  · simpa only [one_mul, Real.norm_of_nonneg (zero_le_one.trans hl'),
      Real.norm_of_nonneg (show 0 ≤ L ^ a from hpos.le)] using hlog'
  · have h1 : 1 ≤ h := (by norm_num : (1 : ℝ) ≤ 10).trans hl
    have ht' : 10 ≤ ε*h := (div_le_iff₀' he).mp he'
    calc
      _ ≤ (ε*h)*h^85 := mul_le_mul_of_nonneg_right ht' (by positivity)
      _ = ε*h^86 := by rw [mul_assoc, ← pow_succ']
      _ ≤ ε*h^100 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by decide)) he.le
      _ = _ := by rw [h100]

namespace LargeScale

variable {L h ε : ℝ} {C d : ℕ} (H : LargeScale L h C ε)

include H

theorem h_one : 1 ≤ h := (by norm_num : (1 : ℝ) ≤ 10).trans H.large

theorem L_pos : 0 < L := lt_of_lt_of_eq (pow_pos (zero_lt_one.trans_le H.h_one) 100) H.eq

theorem d_le (hd : (d : ℝ) ≤ log (log L)) : (d : ℝ) ≤ h :=
  hd.trans ((log_le_self (zero_le_one.trans H.log_lo)).trans H.log_hi)

/-- Any L^(C d) loss is smaller than exp(L^0.1). -/
theorem coarse_loss (hd : (d : ℝ) ≤ log (log L)) :
    L^(C*d) ≤ exp (h^10) := by
  have h0 := H.L_pos
  rw [← log_le_iff_le_exp (by positivity), log_pow, Nat.cast_mul]
  have hl : 0 ≤ log L := zero_le_one.trans H.log_lo
  calc
    _ ≤ h*h*h := mul_le_mul
      (mul_le_mul H.coeff (H.d_le hd) (Nat.cast_nonneg _) (zero_le_one.trans H.h_one))
      H.log_hi hl (mul_self_nonneg _)
    _ = h^3 := by ring
    _ ≤ _ := pow_le_pow_right₀ H.h_one (by decide)

/-- Every (log L)^(C d) loss costs at most L^0.05. -/
theorem fine_loss (hd : (d : ℝ) ≤ log (log L)) :
    (log L)^(C*d) ≤ h^5 := by
  have hl : 0 < log L := zero_lt_one.trans_le H.log_lo
  have hh := zero_lt_one.trans_le H.h_one
  have hll : 0 ≤ log (log L) := log_nonneg H.log_lo
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow, Nat.cast_mul]
  calc
    _ ≤ (C : ℝ) * log (log L) * log (log L) := by gcongr
    _ = (C : ℝ) * log (log L)^2 := by ring
    _ ≤ log L / 20 := H.loglog
    _ = _ := by rw [← H.eq, log_pow]; norm_num; ring

theorem quadratic_loss : L^2 ≤ exp (h^10) := by
  rw [← log_le_iff_le_exp (pow_pos H.L_pos _), log_pow, Nat.cast_ofNat]
  have h' := gain H.large (show 1 < 10 by decide)
  rw [pow_one] at h'
  linarith only [h', H.log_hi, H.large]

/-- The gap exponent dominates both the polynomial losses and the tiny range. -/
theorem separation (hd : (d : ℝ) ≤ log (log L)) (hd0 : 0 < d) :
    4*h^90 ≤ L / (4*d) := by
  have hh := zero_lt_one.trans_le H.h_one
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ 4*h^90 * (4*h) := by gcongr; exact H.d_le hd
    _ = 16*h^91 := by ring
    _ ≤ h^100 := by
      linarith only [gain H.large (show 91 < 92 by decide),
        gain H.large (show 92 < 100 by decide), pow_nonneg hh.le 91]
    _ = L := H.eq

theorem gap (hd : (d : ℝ) ≤ log (log L)) (hd0 : 0 < d)
    {R : ℝ} (hR : R ≤ exp (-(L/(4*d)))) : √R ≤ exp (-(h^90)) := by
  refine (Real.sqrt_le_sqrt hR).trans ?_
  rw [← exp_half, exp_le_exp]
  linarith only [H.separation hd hd0, pow_nonneg (zero_le_one.trans H.h_one) 90]

theorem sampling (hd : (d : ℝ) ≤ log (log L)) (hd0 : 0 < d)
    {q : ℝ} (hq : q ≤ exp (h^10) * √(exp (-(L/(4*d))))) :
    q ≤ exp (-(h^90)) := by
  apply hq.trans
  rw [← exp_half, ← exp_add, exp_le_exp]
  linarith only [H.separation hd hd0, pow_le_pow_right₀ H.h_one (show 10 ≤ 90 by decide)]

/-- This is uniform over every older index whose dyadic endpoint reaches
exp(L^0.8), including an index many epochs before the later one. -/
theorem old_free (hd : (d : ℝ) ≤ log (log L)) (hd0 : 0 < d)
    {u : ℝ} (hu : exp (4*h^80/(9*d)) ≤ u) : exp (h^78) ≤ u := by
  refine le_trans (exp_le_exp.mpr ?_) hu
  have hh := zero_lt_one.trans_le H.h_one
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ h^78 * (9*h) := by gcongr; exact H.d_le hd
    _ = 9*h^79 := by ring
    _ ≤ _ := by linarith only [gain H.large (show 79 < 80 by decide), pow_nonneg hh.le 79]

theorem hash_size (hd : (d : ℝ) ≤ log (log L)) (hd0 : 0 < d)
    {Q T : ℝ} (hq : L/(4*d) ≤ log Q) (hq' : log Q ≤ L) (hlog : 0 < log (log Q))
    (ht : exp (log Q / (log (log Q))^2) ≤ T) : exp (h^96) ≤ T := by
  refine le_trans (exp_le_exp.mpr ?_) ht
  have hh := zero_lt_one.trans_le H.h_one
  have hq0 : 0 < log Q := lt_of_lt_of_le (div_pos H.L_pos (by positivity)) hq
  have hlog' := (log_le_log hq0 hq').trans H.log_hi
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ hq
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ h^96 * h^2 * (4*h) := by gcongr; exact H.d_le hd
    _ = 4*h^99 := by ring
    _ ≤ h^100 := by linarith only [gain H.large (show 99 < 100 by decide), pow_nonneg hh.le 99]
    _ = _ := H.eq

end LargeScale
end Erdos66.Remote
end
end

/- RemoteAssembly -/
section
/-! Transfer the four counts over enlarged digit boxes to the actual
dyadic intervals. A position is charged only once even if its radix
occurs several times. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

theorem sumPairs_card_mono {X Y X' Y' : Finset ℕ} (hx : X ⊆ X') (hy : Y ⊆ Y') (n : ℕ) :
    ((sumPairs X Y n).card : ℝ) ≤ (sumPairs X' Y' n).card :=
  Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (product_subset_product hx hy)))

/-- An enlargement down to zero for a given pair of labels. Old and
new refer to the two entire interval supports. Old' and new' denote
the supports of the specified labels. R denotes W₀/W. -/
structure Aligned (old new old' new' : Finset ℕ) (U V R T b p K : ℝ) (d : ℕ) where
  n : ℕ
  pos : ℕ → Position
  u : ℕ → ℝ
  f : ℕ → ℝ
  k : ℕ → ℝ
  length : n ≤ 5*d
  free : ∀ i < n, 1 ≤ u i
  fresh : ∀ i < n, 0 ≤ f i
  weight : ∀ i < n, 0 ≤ k i
  old_total : (∏ i ∈ range n, u i) = U
  new_total : (∏ i ∈ range n, f i) = V * R
  loss : (∏ i ∈ range n, k i) ≤ K
  local_bounds : ∀ i < n, (pos i).Bounds b p (k i) (u i) (f i) T
  box : ∀ a c : Bool,
    let D := concatenate (fun i ↦ (pos i).block a c) n
    (if a then old' else old) ⊆ D.left ∧ (if c then new' else new) ⊆ D.right

variable {α β : Type*} {A : Finset α} {D : Finset β}
    {X : α → Finset ℕ} {Y : β → Finset ℕ} {U V R T b p K B P : ℝ} {d : ℕ}

theorem Aligned.counts {old new old' new' : Finset ℕ}
    (E : Aligned old new old' new' U V R T b p K d) (v : ℕ)
    (hb : 1 ≤ b) (hp : 1 ≤ p) (ht : 1 ≤ T)
    (hB : b^(5*d)*K ≤ B) (hP : (2*p)^(5*d)*K ≤ P) :
    ((sumPairs old new v).card : ℝ) ≤ B * √(U*V*R) ∧
    ((sumPairs old' new v).card : ℝ) ≤ B * √(V*R) ∧
    ((sumPairs old new' v).card : ℝ) ≤ P * (1 + √U/T) ∧
    ((sumPairs old' new' v).card : ℝ) ≤ P := by
  have hk : 0 ≤ ∏ i ∈ range E.n, E.k i :=
    prod_nonneg fun i hi ↦ E.weight i (mem_range.mp hi)
  have hp' : p ≤ 2*p := by linarith
  have hb' := (mul_le_mul (pow_le_pow_right₀ hb E.length) E.loss hk
    (pow_nonneg (zero_le_one.trans hb) _)).trans hB
  have hq := (mul_le_mul (pow_le_pow_right₀ (hp.trans hp') E.length) E.loss hk
    (pow_nonneg (zero_le_one.trans (hp.trans hp')) _)).trans hP
  have h := position_table E.pos E.n v (V := V) (W₀ := R) (W := 1)
    E.weight E.free E.fresh (zero_le_one.trans hp) ht E.old_total
    (by rw [div_one]; exact E.new_total) E.local_bounds
  simp only [div_one] at h
  have H (a c : Bool) := sumPairs_card_mono (E.box a c).1 (E.box a c).2 v
  have ht0 := zero_le_one.trans ht
  exact ⟨((H false false).trans h.1).trans
      (mul_le_mul_of_nonneg_right hb' (Real.sqrt_nonneg _)),
    ((H true false).trans h.2.1).trans (mul_le_mul_of_nonneg_right hb' (Real.sqrt_nonneg _)),
    ((H false true).trans h.2.2.1).trans (mul_le_mul_of_nonneg_right hq (by positivity)),
    ((H true true).trans h.2.2.2).trans
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hp) hp' _) hk).trans hq)⟩

/-- Only nonempty pairs of label families need enlargement witnesses. -/
def Positioned (A : Finset α) (D : Finset β) (X : α → Finset ℕ) (Y : β → Finset ℕ)
    (U V R T b p K : ℝ) (d : ℕ) : Prop :=
  ∀ a ∈ A, ∀ c ∈ D, Nonempty
    (Aligned (A.biUnion X) (D.biUnion Y) (X a) (Y c) U V R T b p K d)

theorem Positioned.rectangle (H : Positioned A D X Y U V R T b p K d) (v : ℕ)
    (hx : Set.PairwiseDisjoint (A : Set α) X) (hy : Set.PairwiseDisjoint (D : Set β) Y)
    (hb : 1 ≤ b) (hp : 1 ≤ p) (ht : 1 ≤ T)
    (hB : b^(5*d)*K ≤ B) (hP : (2*p)^(5*d)*K ≤ P) (hB0 : 0 ≤ B) (hP0 : 0 ≤ P) :
    Rectangle A D (multiplicity X Y v) U V R T B P := by
  have ht0 := zero_le_one.trans ht
  rcases A.eq_empty_or_nonempty with hA | ⟨a,ha⟩
  · subst A
    constructor
    · rw [sum_empty]
      positivity
    · simp
    · intro c _
      rw [sum_empty]
      positivity
    · simp
  rcases D.eq_empty_or_nonempty with hD | ⟨c,hc⟩
  · subst D
    constructor
    · simp only [sum_empty, sum_const_zero]
      positivity
    · intro x _
      rw [sum_empty]
      positivity
    · simp
    · simp
  have h (x : α) (hx' : x ∈ A) (y : β) (hy' : y ∈ D) :=
    (H x hx' y hy').some.counts v hb hp ht hB hP
  exact rectangle_of_counts v hx hy (h a ha c hc).1
    (fun x hx' ↦ (h x hx' c hc).2.1) (fun y hy' ↦ (h a ha y hy').2.2.1)
    (fun x hx' y hy' ↦ (h x hx' y hy').2.2.2)

end Erdos66.Remote
end
end

/- RemoteLayout -/
section
/-! The far part of the full tail. An input layout specifies the
dyadic scale separations, the actual digit positions in each rectangle,
and the test on the lowest digit. Its data do not depend on a target n. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

inductive Lowest (Y : Finset ℕ) (Z : ℕ) (P : ℝ) : Prop where
  | free {q a : ℕ} (hq : 0 < q) (hz : Z ≤ q) (hy : ∀ y ∈ Y, y % q = a) : Lowest Y Z P
  | tested {q M : ℕ} {D : Finset ℕ} {H T : ℝ}
      (hq : 0 < q) (hz : Z ≤ M) (hm : (M : ℝ) ≤ √(q : ℝ))
      (hy : ∀ y ∈ Y, y % q ∈ D) (ht : 1 ≤ T) (hp : H + 20 ≤ P)
      (hh : CyclicBound q (range M) D (H + 20 * ((M : ℝ) / √(q : ℝ) / T))) :
      Lowest Y Z P

theorem Lowest.count {Y : Finset ℕ} {Z : ℕ} {P : ℝ}
    (h : Lowest Y Z P) (hp : 1 ≤ P) (n : ℕ) :
    ((sumPairs (range Z) Y n).card : ℝ) ≤ P := by
  cases h with
  | free hq hz hy => exact (lowest_free hq hz hy n).trans hp
  | tested hq hz hm hy ht hp' hh => exact (lowest_restricted hq hz hy ht hm hh n).trans hp'

theorem charge_power {R b K : ℝ} {a d : ℕ}
    (hr : 0 ≤ R) (hb : 0 ≤ b) (hb' : b ≤ R^a) (hK : K ≤ R^(2*d)) :
    b^(5*d)*K ≤ R^((5*a+2)*d) := by
  calc
    _ ≤ b^(5*d)*R^(2*d) := mul_le_mul_of_nonneg_left hK (by positivity)
    _ ≤ (R^a)^(5*d)*R^(2*d) := by gcongr
    _ = _ := by rw [← pow_mul, ← pow_add, show a*(5*d)+2*d = (5*a+2)*d by ring]

variable {α β V I J Ω : Type*} {A : BipartiteLabels α β V} {p : V → ℝ}
    {s : ℝ} {X : α → Finset ℕ} {Y : β → Finset ℕ} {Z : ℕ} {L h ε : ℝ} {a d : ℕ}

/-- The costs b and r are the coarse and fine bounds for one position.
There are at most 5 d positions, including the entire top. -/
structure Layout (D : DyadicBlocks A p s I J) (X : α → Finset ℕ) (Y : β → Finset ℕ)
    (Z : ℕ) (L h : ℝ) (a d : ℕ) where
  b : ℝ
  r : ℝ
  T : ℝ
  steps : 0 < d
  slow : (d : ℝ) ≤ log (log L)
  many_old : (D.older.card : ℝ) ≤ L^2
  many_new : (D.later.card : ℝ) ≤ L^2
  sampling : s ≤ L^2
  old_free : ∀ i ∈ D.older, exp (4*h^80/(9*d)) ≤ D.u i
  new_free : ∀ j ∈ D.later, exp (L/(4*d)) ≤ D.v j
  gap : ∀ i ∈ D.older, ∀ j ∈ D.later, D.gap i j ≤ exp (-(L/(4*d)))
  coarse : b ∈ Set.Icc 1 (L^a)
  fine : 1 ≤ r
  fine_hi : 2*r ≤ (log L)^a
  hash : exp (h^96) ≤ T
  dx : Set.PairwiseDisjoint (A.left : Set α) X
  dy : Set.PairwiseDisjoint (A.right : Set β) Y
  align : ∀ i ∈ D.older, ∀ j ∈ D.later,
    Positioned (D.left i) (D.right j) X Y (D.u i) (D.v j) (D.gap i j)
      T b r ((log L)^(2*d)) d
  tiny : (Z : ℝ) ≤ exp (h^80)
  low : ∀ c ∈ A.right, Lowest (Y c) Z r

namespace Layout

variable {D : DyadicBlocks A p s I J} (E : Layout D X Y Z L h a d)
    (H : LargeScale L h (5*a+2) ε)

include E H

theorem sample_bound {c : β} (hc : c ∈ A.right) : p (A.r c) ≤ exp (-(h^90)) := by
  obtain ⟨j,hj,hc'⟩ := D.right_bands.locate hc
  refine H.sampling E.slow E.steps ((D.p_right j hj c hc').2.trans ?_)
  rw [div_eq_mul_inv, ← Real.sqrt_inv, exp_neg]
  exact mul_le_mul (E.sampling.trans H.quadratic_loss)
    (Real.sqrt_le_sqrt (inv_anti₀ (exp_pos _) (E.new_free j hj))) (Real.sqrt_nonneg _)
    (exp_pos _).le

theorem tables (n : ℕ) : D.tables (multiplicity X Y n) E.T (exp (h^10)) (h^5) := by
  have hL := H.L_pos
  have h1 := H.log_lo
  have hh := H.h_one
  have ht : 1 ≤ E.T := (Real.one_le_exp (by positivity)).trans E.hash
  intro i hi j hj
  refine (E.align i hi j hj).rectangle n
    (fun _ hx _ hy hne ↦ E.dx (D.left_bands.sub hi hx) (D.left_bands.sub hi hy) hne)
    (fun _ hx _ hy hne ↦ E.dy (D.right_bands.sub hj hx) (D.right_bands.sub hj hy) hne)
    E.coarse.1 E.fine ht
    ?_ ?_ (exp_pos _).le (by positivity)
  · exact (charge_power hL.le (zero_le_one.trans E.coarse.1) E.coarse.2
      (pow_le_pow_left₀ (zero_le_one.trans h1) (log_le_self hL.le) _)).trans
        (H.coarse_loss E.slow)
  · exact (charge_power (zero_le_one.trans h1) (by linarith only [E.fine])
      E.fine_hi le_rfl).trans (H.fine_loss E.slow)

theorem tiny_bound {c : β} (hc : c ∈ A.right) (n : ℕ) :
    ((sumPairs (range Z) (Y c) n).card : ℝ) ≤ h^5 := by
  refine ((E.low c hc).count E.fine n).trans ?_
  have ha : a ≤ (5*a+2)*d := by
    calc
      _ ≤ 5*a+2 := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ E.steps
  exact ((show E.r ≤ 2*E.r by linarith only [E.fine]).trans E.fine_hi).trans
    ((pow_le_pow_right₀ H.log_lo ha).trans (H.fine_loss E.slow))

/-- For the whole experiment the upper bound counts all targets including
the two endpoints and all earlier bands, with no threshold chosen per n. -/
theorem far {M : Ω → Set ℕ} {C : Ω → Finset V} {samples : Finset Ω} {w : Ω → ℝ}
    {U : Finset V} {t u v : ℕ} (law : SelectionLaw samples w C U p)
    (hU : A.vertices ⊆ U) (hz : Z ≤ t) (ht : t ≤ v)
    (hu : 0 < (u : ℝ)) (hlg : L = log (u : ℝ)) (hv : (↑(2*v : ℕ) : ℝ) ≤ exp (2*L))
    (hl : ∀ ω ∈ samples, ReadLeft A X (C ω) (M ω) Z t)
    (hr : ∀ ω ∈ samples, ReadRight A Y (C ω) (M ω) u v) :
    eventMass samples w (fun ω ↦ ¬∀ n : ℕ,
      conv (cut (memWeight (M ω)) 0 t) (cut (memWeight (M ω)) u v) n ≤ ε * log (u : ℝ))
      ≤ 1 / (u : ℝ)^2 := by
  have he := H.error
  rw [← H.eq] at hv he
  refine far_stage_good law.nonneg hu (H.eq.trans hlg) he ?_
  have hh := H.h_one
  exact D.stage_exponential law hU hz ht hl hr E.dy H.large
    (E.many_old.trans H.quadratic_loss) (E.many_new.trans H.quadratic_loss)
    (E.sampling.trans H.quadratic_loss) ⟨(exp_pos _).le, le_rfl⟩ ⟨by positivity, le_rfl⟩
    (fun i hi ↦ H.old_free E.slow E.steps (E.old_free i hi))
    (fun i hi j hj ↦ H.gap E.slow E.steps (E.gap i hi j hj)) E.hash
    (fun n _ ↦ E.tables H n) (fun n _ _ hc ↦ E.tiny_bound H hc n) (fun _ hc ↦ E.sample_bound H hc)
    E.tiny hv

end Layout
end Erdos66.Remote
end
end

/- RemoteParts -/
section
/-! Concatenating positions whose old and new words have the same
radix. The word code at the two ends fixes exactly the two fibers. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Digit

def pairing (O N : Word) (a b : ℕ) (hq : N.q = O.q) : Position where
  q := O.q
  pos := O.pos
  old := O.D
  fresh := N.D
  oldFixed := O.fiber a
  freshFixed := N.fiber b
  old_lt := O.lt
  fresh_lt x hx := (N.lt x hx).trans_eq hq
  old_sub := O.fiber_sub a
  fresh_sub := N.fiber_sub b

structure Part where
  pos : Position
  u : ℝ
  f : ℝ
  k : ℝ

structure Part.Checked (b p T : ℝ) (a : Part) : Prop where
  free : 1 ≤ a.u
  fresh : 0 ≤ a.f
  weight : 0 ≤ a.k
  bounds : a.pos.Bounds b p a.k a.u a.f T

def packed (r : ℕ → Part) (n : ℕ) (c d : Bool) :=
  concatenate (fun i ↦ (r i).pos.block c d) n

structure Run (O N : Word) (a z : ℕ) (b p T : ℝ) where
  n : ℕ
  r : ℕ → Part
  eq : N.q = O.q
  valid : ∀ i < n, (r i).Checked b p T
  q : ∀ c d, (packed r n c d).q = O.q
  left : ∀ c d, (packed r n c d).left = if c then O.fiber a else O.D
  right : ∀ c d, (packed r n c d).right = if d then N.fiber z else N.D

theorem packed_congr {n : ℕ} {r t : ℕ → Part} (hr : ∀ i < n, t i = r i) (c d : Bool) :
    packed t n c d = packed r n c d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he := ih (fun i hi ↦ hr i (Nat.lt_succ_of_lt hi))
    unfold packed at he ⊢
    rw [concatenate,concatenate,he,hr n (Nat.lt_succ_self n)]

theorem packed_append (r : ℕ → Part) (n : ℕ) (x : Part) (c d : Bool) :
    packed (Function.update r n x) (n+1) c d = (packed r n c d).join (x.pos.block c d) := by
  have he := packed_congr (r := r) (t := Function.update r n x) (n := n)
    (fun _ hi ↦ Function.update_of_ne (ne_of_lt hi) _ _) c d
  unfold packed at he ⊢
  rw [concatenate,he,Function.update_self]

namespace Run

variable {O N M R : Word} {a z : ℕ} {b p T u f k : ℝ}

def product (E : Run O N a z b p T) (g : Part → ℝ) := ∏ i ∈ range E.n, g (E.r i)

def empty (a z : ℕ) (b p T : ℝ) : Run (Word.free 0) (Word.free 0) a z b p T where
  n := 0
  r := fun _ ↦ ⟨pairing (Word.free 0) (Word.free 0) 0 0 rfl,1,1,1⟩
  eq := rfl
  valid := by simp
  q := by intro c d; rfl
  left := by
    intro c _
    change ({0} : Finset ℕ) = _
    cases c <;> ext <;> simp [Word.mem_fiber,Word.free_D,Word.free_code,Nat.mod_one]
  right := by
    intro _ d
    change ({0} : Finset ℕ) = _
    cases d <;> ext <;> simp [Word.mem_fiber,Word.free_D,Word.free_code,Nat.mod_one]

theorem product_empty (a z : ℕ) (b p T : ℝ) (g : Part → ℝ) :
    (empty a z b p T).product g = 1 := by simp [product,empty]

def append (E : Run O N (a % O.q) (z % N.q) b p T) (he : R.q = M.q)
    (hc : Part.Checked b p T ⟨pairing M R (a/O.q) (z/N.q) he,u,f,k⟩) :
    Run (O.join M) (N.join R) a z b p T where
  n := E.n+1
  r := Function.update E.r E.n ⟨pairing M R (a/O.q) (z/N.q) he,u,f,k⟩
  eq := by rw [Word.join_q,Word.join_q,E.eq,he]
  valid := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · rw [Function.update_of_ne h.ne]
      exact E.valid i h
    · rw [Function.update_self]
      exact hc
  q := by
    intro c d
    rw [packed_append,Block.join,Word.join_q]
    dsimp only
    rw [E.q]
    rfl
  left := by
    intro c d
    rw [packed_append,Block.join]
    dsimp only
    rw [E.q,E.left]
    cases c <;> simp [Position.block,pairing,Word.join_D,Word.fiber_join]
  right := by
    intro c d
    rw [packed_append,Block.join]
    dsimp only
    rw [E.q,E.right,← E.eq]
    cases d <;> simp [Position.block,pairing,Word.join_D,Word.fiber_join]

theorem product_append (E : Run O N (a % O.q) (z % N.q) b p T) (he : R.q = M.q)
    (hc : Part.Checked b p T ⟨pairing M R (a/O.q) (z/N.q) he,u,f,k⟩) (g : Part → ℝ) :
    (E.append he hc).product g =
      E.product g * g ⟨pairing M R (a/O.q) (z/N.q) he,u,f,k⟩ := by
  simp only [product,append,prod_range_succ,Function.update_self]
  congr 1
  refine prod_congr rfl fun i hi ↦ ?_
  rw [Function.update_of_ne (mem_range.mp hi).ne]

def align (E : Run O N a z b p T) {X Y X' Y' : Finset ℕ}
    {K U V H : ℝ} {d : ℕ} (hx : X ⊆ O.D) (hy : Y ⊆ N.D)
    (hx' : X' ⊆ O.fiber a) (hy' : Y' ⊆ N.fiber z)
    (hn : E.n ≤ 5*d) (hk : E.product Part.k ≤ K)
    (hu : E.product Part.u = U) (hf : E.product Part.f = V*H) :
    Aligned X Y X' Y' U V H T b p K d where
  n := E.n
  pos := fun i ↦ (E.r i).pos
  u := fun i ↦ (E.r i).u
  f := fun i ↦ (E.r i).f
  k := fun i ↦ (E.r i).k
  length := hn
  free i hi := (E.valid i hi).free
  fresh i hi := (E.valid i hi).fresh
  weight i hi := (E.valid i hi).weight
  old_total := hu
  new_total := hf
  loss := hk
  local_bounds i hi := (E.valid i hi).bounds
  box := by
    intro c d'
    change _ ⊆ (packed E.r E.n c d').left ∧ _ ⊆ (packed E.r E.n c d').right
    rw [E.left,E.right]
    exact ⟨by cases c; exact hx; exact hx',by cases d'; exact hy; exact hy'⟩

end Run
end Erdos66.Remote
end
end

/- RemoteGridSlot -/
section
/-! One actual lower digit of the later grid. At a reused restriction
flatness suffices. Every other restriction was supplied both the old
projection and the projection with its free bits set to zero. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Digit Grid

theorem flat_cyclic {W : Word} {d : ℕ} (hg : W.tile.Good (precision d) W.cost) :
    CyclicBound W.q W.D W.D (2*W.cost) := by
  intro v hv
  have h := (le_abs_self _).trans (hg.flat v hv)
  have h' := mul_le_mul_of_nonneg_right
    ((precision_lt d).le.trans (by norm_num : (1 : ℝ)/2 ≤ 1)) (zero_le_one.trans hg.lo)
  have he := cyclicPairs_eq_block (W.tile.table W.tile).toBlock (v := v) hv
  change (cyclicPairs W.q W.D W.D v).card = _ at he
  rw [he]
  linarith only [h,h',hg.hi]

variable {O N : Word} {a z d : ℕ} {P : Finset ℕ} {C b p T u k : ℝ}

theorem tested_pairing (hq : N.q = O.q) (h : N.Tested P) (a z : ℕ) :
    (pairing O N a z hq).Tested P N.coarse N.fine (hashSize N.q) := by
  constructor
  · change CyclicBound O.q P N.D (N.coarse * (1 + P.card / √(O.q : ℝ)))
    rw [← hq]
    exact h.full
  · change CyclicBound O.q P (N.fiber z)
      (N.fine + 20*(P.card / √(O.q : ℝ) / hashSize N.q))
    rw [← hq]
    exact h.label z

structure Limits (W : Word) (b p T : ℝ) : Prop where
  sameB : 2*W.cost ≤ b
  sameP : 2*W.cost ≤ p
  coarse : 2*W.coarse ≤ b
  fine : W.fine + 20 ≤ p
  hash : T ≤ hashSize W.q

theorem checked_fixed (hq : N.q = O.q)
    (ho : Earlier O.q O.D P (O.fiber a) d u k) (z : ℕ)
    {δ : ℕ} (hg : N.tile.Good (precision δ) N.cost) (hl : Limits N b p T)
    (ht : 1 ≤ T)
    (h : O = N ∨ N.Tested O.D ∧ N.Tested P) :
    Part.Checked b p T ⟨pairing O N a z hq,u,1,k⟩ := by
  have hu := ho.facts.free_one
  have hk := ho.facts.loss_one
  have hc := zero_le_one.trans (hg.lo.trans hg.hi)
  refine ⟨hu,zero_le_one,zero_le_one.trans hk,?_⟩
  rcases h with rfl | ⟨h1,h2⟩
  · exact Position.unchanged (flat_cyclic hg) (Subset.refl _) (Subset.refl _)
      (by positivity) hl.sameB hl.sameP hk hu le_rfl ht
  · have hn : 0 ≤ N.coarse :=
      mul_nonneg hc (pow_nonneg
        (log_nonneg (by exact_mod_cast Nat.one_le_of_lt N.pos)) _)
    exact Earlier.new_restriction (A := pairing O N a z hq) ho
      (tested_pairing hq h1 a z) (tested_pairing hq h2 a z) hn hl.coarse
      (by unfold Word.fine; positivity) hl.fine ht hl.hash

theorem checked_free (hq : N.q = O.q)
    (ho : Earlier O.q O.D P (O.fiber a) d u k) (hz : (N.fiber z).card ≤ 1)
    (hb : 1 ≤ b) (hp : 1 ≤ p) (ht : 1 ≤ T) :
    Part.Checked b p T ⟨pairing O N a z hq,u,O.q,k⟩ :=
  ⟨ho.facts.free_one,Nat.cast_nonneg _,zero_le_one.trans ho.facts.loss_one,
    Earlier.free_position (A := pairing O N a z hq) ho hb hp ht hz⟩

structure Frame (B : ℕ → ℕ) (A : Library) (i j y : ℕ) (C b p T : ℝ) : Prop where
  prepared : Prepared B A
  order : i ≤ j
  low : (schedule B i).m ≤ y
  cost : (schedule B i).CostLimit A C
  c_one : 1 ≤ C
  b_one : 1 ≤ b
  p_one : 1 ≤ p
  t_one : 1 ≤ T
  size : ∀ x w, (schedule B j).Slot x w → i < w^2 ∧ y < w^2
  limits : ∀ x w, (schedule B j).Slot x w → Limits (A x w) b p T

namespace Frame

variable {B : ℕ → ℕ} {A : Library} {i j y x w : ℕ} (H : Frame B A i j y C b p T)

include H

theorem slot (h : (schedule B j).Slot x w)
    (ha : a ∈ ((schedule B i).slice A y x w).D)
    (hz : z ∈ ((schedule B j).full A x w).D) :
    let g := schedule B i
    let r := schedule B j
    let O := g.slice A y x w
    let N := r.full A x w
    ∃ (e : ℕ) (k : ℝ) (he : N.q = O.q),
      e*g.l ≤ min g.m (x+w) - min g.m x ∧ k ≤ C^e ∧
      Part.Checked b p T ⟨pairing O N a z he,g.freeCount y x w,r.freeCount r.m x w,k⟩ := by
  obtain ⟨hx,hx'⟩ := earlier_edges H.order h
  have hi := valid B i
  have hj := valid B j
  have hq := slice_radix hi H.prepared.radix y hx hx'
  have hq' := full_radix hj H.prepared.radix h.start_edge h.end_edge
  obtain ⟨d,e,k,he,hk,ho⟩ := projected hi H.prepared.radix H.low H.c_one H.cost hx hx' a ha
  dsimp only
  rcases h.cases with hr | ⟨hx₀,hw⟩
  · rw [hr.freeCount_eq le_rfl,Nat.cast_one,hr.full A hj]
    rw [hr.full A hj] at hq'
    refine ⟨e,k,hq'.trans hq.symm,he,hk,?_⟩
    refine checked_fixed _ ho z (H.prepared.stage_core h) (H.limits x w h) H.t_one ?_
    by_cases hr' : (schedule B i).Restricted x w
    · exact Or.inl (hr'.word A hi y)
    · have hb := (valid_delay B j).2.trans (h.range hj).1
      obtain ⟨hi',hy⟩ := H.size x w h
      exact Or.inr ⟨H.prepared.test_earlier hb hi' hy hx hx' hr',
        H.prepared.test_earlier hb hi' (Nat.zero_lt_of_lt hy) hx hx' hr'⟩
  · have hr : (schedule B j).Released x w :=
      Or.inr ⟨hx₀.ge, by rw [hx₀,hw]; exact le_rfl⟩
    have hm := h.end_le
    have hfree : (schedule B j).freeCount (schedule B j).m x w = 2^w := by
      rw [hr.freeCount_eq le_rfl,min_eq_left (by omega)]
    have hz' := hr.full_fiber A hj hz
    rw [hfree.trans hq.symm]
    refine ⟨e,k,hq'.trans hq.symm,he,hk,?_⟩
    exact checked_free (hq'.trans hq.symm) ho (by rw [hz',card_singleton]) H.b_one H.p_one H.t_one

end Frame
end Erdos66.Remote
end
end

/- RemoteGridLower -/
section
/-! From low to high, append the slots of the actual later grid. Two
integer counters bound the number of appended positions and the charges
for earlier restrictions, independently of the age of the old stage. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Grid

def LowerRuns (g r : Grid) (A : Library) (y : ℕ) (C b p T : ℝ) (x : ℕ) : Prop :=
  ∀ a ∈ (g.slice A y 0 x).D, ∀ z ∈ (r.full A 0 x).D,
  ∃ E : Run (g.slice A y 0 x) (r.full A 0 x) a z b p T,
    E.n * r.l ≤ x ∧
    E.product Part.u = g.freeCount y 0 x ∧
    E.product Part.f = r.freeCount r.m 0 x ∧
    ∃ e : ℕ, e*g.l ≤ min g.m x ∧ E.product Part.k ≤ C^e

variable {B : ℕ → ℕ} {A : Library} {i j x w y : ℕ} {C b p T : ℝ}

theorem lower_empty (g r : Grid) (A : Library) (y : ℕ) (C b p T : ℝ) :
    LowerRuns g r A y C b p T 0 := by
  intro a _ z _
  rw [slice_zero,full_zero]
  refine ⟨Run.empty a z b p T,?_,?_,?_,0,?_,?_⟩
  · exact Nat.zero_mul r.l |>.le
  · simp [Run.product_empty,freeCount]
  · simp [Run.product_empty,freeCount]
  · simp
  · simp [Run.product_empty]

namespace Frame

variable (H : Frame B A i j y C b p T)
include H

theorem extend (h : (schedule B j).Slot x w)
    (h0 : LowerRuns (schedule B i) (schedule B j) A y C b p T x) :
    LowerRuns (schedule B i) (schedule B j) A y C b p T (x+w) := by
  unfold LowerRuns
  rw [slice_add,full_add,freeCount_add,freeCount_add,zero_add,Nat.cast_mul,Nat.cast_mul]
  intro a ha z hz
  rw [Word.join_mem] at ha hz
  obtain ⟨D,hn,hu,hf,e,he,hk⟩ := h0 _ ha.1 _ hz.1
  obtain ⟨e',k,hq,he',hk',hc⟩ := H.slot h ha.2 hz.2
  refine ⟨D.append hq hc,?_,?_,?_,e+e',?_,?_⟩
  · change (D.n+1)*(schedule B j).l ≤ x+w
    rw [Nat.succ_mul]
    exact Nat.add_le_add hn (h.range (valid B j)).1
  · rw [Run.product_append,hu]
  · rw [Run.product_append,hf]
  · rw [add_mul]
    omega
  · rw [Run.product_append,pow_add]
    exact mul_le_mul hk hk' hc.weight (pow_nonneg (zero_le_one.trans H.c_one) _)

theorem finish {x : ℕ} (hx : (schedule B j).Edge x) (hx' : x ≤ (schedule B j).m)
    (h0 : LowerRuns (schedule B i) (schedule B j) A y C b p T x) :
    LowerRuns (schedule B i) (schedule B j) A y C b p T (schedule B j).m := by
  rcases hx'.eq_or_lt with h | h
  · exact h ▸ h0
  obtain ⟨w,hw⟩ := hx.begins (valid B j) h
  exact finish hw.end_edge hw.end_le (H.extend hw h0)
termination_by (schedule B j).m - x
decreasing_by
  have := (valid B j).l_pos.trans_le (hw.range (valid B j)).1
  omega

theorem lower : LowerRuns (schedule B i) (schedule B j) A y C b p T (schedule B j).m :=
  H.finish (edge_zero _) (Nat.zero_le _) (lower_empty _ _ _ _ _ _ _ _)

end Frame

theorem cost_count {g : Grid} (v : g.Valid) {e : ℕ} (he : e*g.l ≤ g.m) : e ≤ 4*g.d := by
  have h1 : g.m ≤ 2*g.d*g.h := (Nat.le_add_right _ _).trans g.m_hi
  have h2 := he.trans (h1.trans (Nat.mul_le_mul_left _ v.h_le))
  rw [show 2*g.d*(2*g.l)=4*g.d*g.l by ring] at h2
  exact Nat.le_of_mul_le_mul_right h2 v.l_pos

theorem cost_product {g r : Grid} (v : g.Valid) (hd : g.d ≤ r.d) {e : ℕ}
    (he : e*g.l ≤ g.m) {L : ℝ} (hl : 1 ≤ log L) :
    (√(log L))^e ≤ (log L)^(2*r.d) := by
  calc
    _ ≤ (√(log L))^(4*r.d) := pow_le_pow_right₀ (one_le_sqrt.mpr hl)
      ((cost_count v he).trans (Nat.mul_le_mul_left 4 hd))
    _ = _ := by
      rw [show 4*r.d=2*(2*r.d) by omega,pow_mul,sq_sqrt (zero_le_one.trans hl)]

end Erdos66.Remote
end
end

/- RemoteGridTop -/
section
/-! The last position is the entire later top. Its charged radius is
2^(y−m), even when the earlier interval ends below the top. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Grid

def freeStrings (g : Grid) (y : ℕ) := (2:ℝ)^(g.freeBits y)

def topRatio (r : Grid) (y z : ℕ) := (2:ℝ)^(y-r.m) / (2:ℝ)^(z-r.m)

theorem freeStrings_pos (g : Grid) (y : ℕ) : 0 < freeStrings g y := by
  unfold freeStrings
  positivity

variable {g r : Grid} {B : ℕ → ℕ} {A : Library} {i j y z t a u : ℕ}
    {b p T L : ℝ}

theorem top_free (hr : g.m ≤ r.m) (hy : g.m ≤ y) (ht : y ≤ r.m+t) :
    g.freeCount y r.m t = 2^(y-r.m) := by
  rw [Released.freeCount_eq (g := g) (Or.inl hr) hy,min_eq_right (by omega)]

theorem old_free_total (hr : g.m ≤ r.m) (hy : g.m ≤ y) (ht : y ≤ r.m+t) :
    (g.freeCount y 0 r.m : ℝ) * (↑(2^(y-r.m) : ℕ) : ℝ) = freeStrings g y := by
  have h := g.freeCount_add y 0 r.m t
  rw [zero_add] at h
  rw [← top_free hr hy ht,← Nat.cast_mul,← h]
  simp [freeCount,freeStrings,min_eq_left ht,freeBits]

theorem later_free_total (r : Grid) (y t : ℕ) :
    (r.freeCount r.m 0 r.m : ℝ) * (↑(2^(y-r.m) : ℕ) : ℝ) =
      freeStrings r (r.m+t) * topRatio r y (r.m+t) := by
  have h0 : r.freeBits 0 = 0 := by simp [freeBits]
  rw [freeStrings,topRatio,freeCount,zero_add,min_self,Nat.min_zero,h0,Nat.sub_zero,freeBits_m,
    freeBits_top r (Nat.le_add_right _ _),Nat.add_sub_cancel_left,pow_add,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem checked_top (A : Library) (vg : g.Valid) (vr : r.Valid)
    (hr : g.m ≤ r.m) (hy : g.m ≤ y) (ht : y ≤ r.m+t)
    (hb : 1 ≤ b) (hp : 1 ≤ p) (hT : 1 ≤ T)
    (ha : a ∈ (g.slice A y r.m t).D) (hu : u ∈ (r.full A r.m t).D) :
    let O := g.slice A y r.m t
    let N := r.full A r.m t
    ∃ he : N.q = O.q, Part.Checked b p T
      ⟨pairing O N a u he,↑(2^(y-r.m) : ℕ),↑(2^(y-r.m) : ℕ),1⟩ := by
  have hg : g.Released r.m t := Or.inl hr
  have hn : r.Released r.m t := Or.inl le_rfl
  have hq := (hn.radix A vr (r.m+t)).trans (hg.radix A vg y).symm
  have he : (r.full A r.m t).q = (g.slice A y r.m t).q := hq
  have hpos : 0 < 2^(y-r.m) := by positivity
  have ho : (g.slice A y r.m t).D ⊆ range (2^(y-r.m)) := by
    rw [hg.slice_D A vg hy,top_free hr hy ht]
  have h1 : (1:ℝ) ≤ (↑(2^(y-r.m) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_of_lt hpos
  refine ⟨he,h1,Nat.cast_nonneg _,zero_le_one,?_⟩
  exact top_position (A := pairing _ _ a u he) hpos ho
    (by change ((g.slice A y r.m t).fiber a).card ≤ 1; rw [hg.slice_fiber A vg ha,card_singleton])
    (by change ((r.full A r.m t).fiber u).card ≤ 1; rw [hn.full_fiber A vr hu,card_singleton])
    hb hp hT

def CompleteRun (g r : Grid) (A : Library) (y z : ℕ) (L b p T : ℝ) : Prop :=
  ∀ a ∈ (g.slice A y 0 z).D, ∀ u ∈ (r.full A 0 z).D,
  ∃ E : Run (g.slice A y 0 z) (r.full A 0 z) a u b p T,
    E.n ≤ 5*r.d ∧ E.product Part.k ≤ (log L)^(2*r.d) ∧
    E.product Part.u = freeStrings g y ∧
    E.product Part.f = freeStrings r z * topRatio r y z

theorem Frame.complete (H : Frame B A i j y (√(log L)) b p T) (hl : 1 ≤ log L)
    (hy : y ≤ z) (hz : (schedule B j).m ≤ z) :
    CompleteRun (schedule B i) (schedule B j) A y z L b p T := by
  have hr : (schedule B i).m ≤ (schedule B j).m := (strict_m B).monotone H.order
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hz
  unfold CompleteRun
  rw [slice_add,full_add,zero_add]
  intro a ha u hu
  rw [Word.join_mem] at ha hu
  obtain ⟨E,hn,ho,hn',e,he,hk⟩ := H.lower _ ha.1 _ hu.1
  obtain ⟨heq,hc⟩ := checked_top A (valid B i) (valid B j) hr H.low hy H.b_one H.p_one
    H.t_one ha.2 hu.2
  refine ⟨E.append heq hc,?_,?_,?_,?_⟩
  · change E.n+1 ≤ 5*(schedule B j).d
    have hd := (schedule B j).d_pos
    have := cost_count (valid B j) hn
    omega
  · rw [Run.product_append]
    change E.product Part.k * 1 ≤ _
    rw [mul_one]
    exact hk.trans (cost_product (valid B i) (mono_d B H.order)
      (he.trans (min_le_left _ _)) hl)
  · rw [Run.product_append,ho]
    exact old_free_total hr H.low hy
  · rw [Run.product_append,hn']
    exact later_free_total _ _ _

end Erdos66.Remote
end
end

/- RemoteDyadic -/
section
/-! The dyadic band has upper endpoint 2^y. Encoding changes only
the lower digits. Consequently the variable and every point in its
fiber belong to one band, even at the first column. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Grid Experiment

def dyad (y : ℕ) : Finset ℕ := Ico (2^(y-1)) (2^y)

def Spans (B : ℕ → ℕ) (i y : ℕ) : Prop := bits B i < y ∧ y ≤ bits B (i+1)

def labels (B : ℕ → ℕ) (A : Library) (d : ℕ × ℕ) : Finset V :=
  let W := word B A d.1
  ((dyad d.2).filter fun x ↦ x % W.q ∈ W.D).image fun x ↦ (d.1,W.encode x)

def classSet (B : ℕ → ℕ) (A : Library) (v : V) : Finset ℕ :=
  let W := word B A v.1
  (Ico (X B v.1) (X B (v.1+1))).filter fun x ↦ x % W.q ∈ W.D ∧ W.encode x = v.2

variable {B : ℕ → ℕ} {A : Library} {i j y z n : ℕ} {v : V}

theorem dyad_unique (hy : n ∈ dyad y) (hz : n ∈ dyad z) : y = z := by
  obtain ⟨hy1,hy2⟩ := mem_Ico.mp hy
  obtain ⟨hz1,hz2⟩ := mem_Ico.mp hz
  have h1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hy1.trans_lt hz2)
  have h2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hz1.trans_lt hy2)
  omega

theorem power_div {W : Word} {m : ℕ} (hq : W.q = 2^m) (hm : m ≤ y) (n : ℕ) :
    n / W.q < 2^(y-m) ↔ n < 2^y := by
  rw [Nat.div_lt_iff_lt_mul W.pos,hq,← pow_add,Nat.sub_add_cancel hm]

theorem encode_lt {W : Word} {m : ℕ} (hq : W.q = 2^m) (hm : m ≤ y) (n : ℕ) :
    W.encode n < 2^y ↔ n < 2^y := by
  rw [← power_div hq hm,Word.encode_div,power_div hq hm]

theorem encode_dyad {W : Word} {m : ℕ} (hq : W.q = 2^m) (hm : m < y) (n : ℕ) :
    W.encode n ∈ dyad y ↔ n ∈ dyad y := by
  have hl := not_congr (encode_lt hq (show m ≤ y-1 by omega) n)
  rw [not_lt,not_lt] at hl
  rw [dyad,mem_Ico,mem_Ico,hl,encode_lt hq hm.le]

theorem Spans.lower (h : Spans B i y) : (schedule B i).m < y :=
  lt_of_le_of_lt ((Nat.le_add_right _ _).trans (m_bounds B i).1) h.1

theorem Spans.stage (h : Spans B i y) (hn : n ∈ dyad y) :
    X B i ≤ n ∧ n < X B (i+1) := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn
  exact ⟨(Nat.pow_le_pow_right (by decide) (Nat.le_sub_one_of_lt h.1)).trans h₁,
    h₂.trans_le (Nat.pow_le_pow_right (by decide) h.2)⟩

theorem mem_labels :
    v ∈ labels B A (i,y) ↔ v.1 = i ∧
      ∃ n ∈ dyad y, n % (word B A i).q ∈ (word B A i).D ∧ (word B A i).encode n = v.2 := by
  constructor
  · intro hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact ⟨rfl,x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,rfl⟩
  · rintro ⟨he,x,hx,hm,hc⟩
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hm⟩,Prod.ext he.symm hc⟩

theorem mem_class :
    n ∈ classSet B A v ↔ (X B v.1 ≤ n ∧ n < X B (v.1+1)) ∧
      n % (word B A v.1).q ∈ (word B A v.1).D ∧ (word B A v.1).encode n = v.2 := by
  simp only [classSet,mem_filter,mem_Ico]

theorem class_disjoint (B : ℕ → ℕ) (A : Library) (T : Finset V) :
    Set.PairwiseDisjoint (T : Set V) (classSet B A) := by
  intro v _ u _ hne
  refine disjoint_left.mpr fun n hv hu ↦ hne ?_
  obtain ⟨⟨hv,hv'⟩,_,hc⟩ := mem_class.mp hv
  obtain ⟨⟨hu,hu'⟩,_,hc'⟩ := mem_class.mp hu
  have h₁ := (strict_X B).lt_iff_lt.mp (hv.trans_lt hu')
  have h₂ := (strict_X B).lt_iff_lt.mp (hu.trans_lt hv')
  have he : v.1 = u.1 := by omega
  rw [he] at hc
  exact Prod.ext he (hc.symm.trans hc')

theorem label_dyad (hA : Prepared B A) (hs : Spans B i y) (hv : v ∈ labels B A (i,y)) :
    v.1 = i ∧ v.2 ∈ dyad y := by
  obtain ⟨he,n,hn,_,hc⟩ := mem_labels.mp hv
  exact ⟨he,hc ▸ (encode_dyad (radix hA i) hs.lower n).mpr hn⟩

theorem class_in_dyad (hA : Prepared B A) (hs : Spans B i y) (hv : v ∈ labels B A (i,y))
    (hn : n ∈ classSet B A v) : n ∈ dyad y := by
  obtain ⟨he,hd⟩ := label_dyad hA hs hv
  have hc := (mem_class.mp hn).2.2
  rw [he] at hc
  exact (encode_dyad (radix hA i) hs.lower n).mp (hc.symm ▸ hd)

theorem labels_bands (hA : Prepared B A) {T : Finset (ℕ × ℕ)}
    (hs : ∀ d ∈ T, Spans B d.1 d.2) : Bands (T.biUnion (labels B A)) T (labels B A) := by
  refine ⟨?_,?_⟩
  · ext v
    simp only [mem_biUnion]
  intro d hd e he hne
  refine disjoint_left.mpr fun v hv hv' ↦ hne ?_
  obtain ⟨h₁,h₂⟩ := label_dyad hA (hs d hd) hv
  obtain ⟨h₃,h₄⟩ := label_dyad hA (hs e he) hv'
  exact Prod.ext (h₁.symm.trans h₃) (dyad_unique h₂ h₄)

theorem band_member (hs : Spans B i y) (hn : n ∈ dyad y)
    (hm : n % (word B A i).q ∈ (word B A i).D) :
    (i,(word B A i).encode n) ∈ labels B A (i,y) ∧
    n ∈ classSet B A (i,(word B A i).encode n) :=
  ⟨mem_labels.mpr ⟨rfl,n,hn,hm,rfl⟩,mem_class.mpr ⟨hs.stage hn,hm,rfl⟩⟩

end Erdos66.Remote
end
end

/- RemoteEnlarge -/
section
/-! Enlarge each actual dyadic band to a whole word, padding the old
top with zero bits. Its encoded fiber is preserved by this operation. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Grid Experiment

variable {B : ℕ → ℕ} {A : Library} {i j y z n : ℕ} {g : Grid} {b p T l : ℝ}

theorem slice_formula (A : Library) (h : g.Valid) (hy : g.m ≤ y) (hz : y ≤ z) :
    g.slice A y 0 z =
      (g.lower A).join ((Word.free (y-g.m)).join (Word.frozen (z-y))) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (hy.trans hz)
  have hr : g.Released g.m t := Or.inl le_rfl
  have he : g.slice A y 0 g.m = g.lower A := (full_eq g A (by omega)).symm
  rw [slice_add,zero_add,he,hr.clip A h y,min_eq_right (by omega),
    show t-(y-g.m)=g.m+t-y by omega]

theorem slice_reads (h : g.Valid) (ha : Radices A) (hy : g.m ≤ y) (hz : y ≤ z)
    (hn : n < 2^y) (hm : n % (g.lower A).q ∈ (g.lower A).D) :
    n ∈ (g.slice A y 0 z).D ∧ (g.slice A y 0 z).code n = (g.lower A).encode n := by
  have hq := lower_radix h ha
  have hd := (power_div hq hy n).mpr hn
  have hz' : n / (g.lower A).q < 2^(y-g.m+(z-y)) := hd.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  rw [slice_formula A h hy hz, Word.join_mem,Word.free_frozen_D,mem_range, Word.join_code,
    Word.free_frozen_code,Nat.mod_eq_of_lt hz']
  exact ⟨⟨hm,hd⟩,rfl⟩

structure Enclosed (B : ℕ → ℕ) (A : Library) (i y : ℕ) (D : Word) : Prop where
  all : (labels B A (i,y)).biUnion (classSet B A) ⊆ D.D
  point : ∀ v ∈ labels B A (i,y), ∃ a ∈ D.D, classSet B A v ⊆ D.fiber a

theorem enclosed (hA : Prepared B A) (hs : Spans B i y) (hz : y ≤ z) :
    Enclosed B A i y ((schedule B i).slice A y 0 z) := by
  let D := (schedule B i).slice A y 0 z
  have hread (v : V) (hv : v ∈ labels B A (i,y)) (x : ℕ) (hx : x ∈ classSet B A v) :
      x ∈ D.D ∧ D.code x = v.2 := by
    have hdy := class_in_dyad hA hs hv hx
    obtain ⟨_,hm,hc⟩ := mem_class.mp hx
    rw [(mem_labels.mp hv).1] at hm hc
    obtain ⟨h1,h2⟩ := slice_reads (valid B i) hA.radix hs.lower.le hz (mem_Ico.mp hdy).2 hm
    exact ⟨h1,h2.trans hc⟩
  constructor
  · intro x hx
    obtain ⟨v,hv,hx⟩ := mem_biUnion.mp hx
    exact (hread v hv x hx).1
  · intro v hv
    obtain ⟨he,x,hx,hm,hc⟩ := mem_labels.mp hv
    have hmem : x ∈ classSet B A v := by
      rw [mem_class,he]
      exact ⟨hs.stage hx,hm,hc⟩
    obtain ⟨h1,h2⟩ := hread v hv x hmem
    refine ⟨x,h1,?_⟩
    intro n hn
    obtain ⟨h3,h4⟩ := hread v hv n hn
    exact (D.mem_fiber x n).mpr ⟨h3,h4.trans h2.symm⟩

theorem Frame.positioned (H : Frame B A i j y (√(log l)) b p T)
    (hl : 1 ≤ log l) (h₁ : Spans B i y) (h₂ : Spans B j z) (hy : y ≤ z) :
    Positioned (labels B A (i,y)) (labels B A (j,z)) (classSet B A) (classSet B A)
      (freeStrings (schedule B i) y) (freeStrings (schedule B j) z)
      (topRatio (schedule B j) y z) T b p ((log l)^(2*(schedule B j).d)) (schedule B j).d := by
  have hx := enclosed H.prepared h₁ hy
  have hz : Enclosed B A j z ((schedule B j).full A 0 z) := by
    rw [full,zero_add]
    exact enclosed H.prepared h₂ le_rfl
  intro a ha u hu
  obtain ⟨m,hm,hm'⟩ := hx.point a ha
  obtain ⟨n,hn,hn'⟩ := hz.point u hu
  obtain ⟨E,hnE,hk,ht,hf⟩ := H.complete hl hy h₂.lower.le m hm n hn
  exact ⟨E.align hx.all hz.all hm' hn' hnE hk ht hf⟩

end Erdos66.Remote
end
end

/- RemoteNetwork -/
section
/-! Splitting the actual finite experiment into a bipartite graph.
The left side contains every earlier stage before the omitted neighbor.
Only the segment below the prescribed binary cutoff is handled separately. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Grid Experiment

def oldBands (B : ℕ → ℕ) (j k : ℕ) : Finset (ℕ × ℕ) :=
  ((range j) ×ˢ (range (bits B j + 1))).filter
    fun d ↦ d.1 + 2 ≤ j ∧ Spans B d.1 d.2 ∧ k < d.2

def newBands (B : ℕ → ℕ) (j : ℕ) : Finset (ℕ × ℕ) :=
  (Ioc (bits B j) (bits B (j+1))).image fun z ↦ (j,z)

variable {B : ℕ → ℕ} {A : Library} {i j k y n N : ℕ} {v : V}

theorem mem_old :
    (i,y) ∈ oldBands B j k ↔ i + 2 ≤ j ∧ Spans B i y ∧ k < y := by
  refine ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨?_,h⟩⟩
  have hi := h.1
  exact mk_mem_product (mem_range.mpr (by omega)) (mem_range.mpr (Nat.lt_succ_of_le
    (h.2.1.2.trans ((strict_bits B).monotone (by omega)))))

theorem mem_new :
    (i,y) ∈ newBands B j ↔ i = j ∧ Spans B i y := by
  constructor
  · intro h
    obtain ⟨z,hz,hz'⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz'
    exact ⟨rfl,mem_Ioc.mp hz⟩
  · rintro ⟨rfl,h⟩
    exact mem_image.mpr ⟨y,mem_Ioc.mpr h,rfl⟩

def network (B : ℕ → ℕ) (A : Library) (j k : ℕ) : BipartiteLabels V V V where
  left := (oldBands B j k).biUnion (labels B A)
  right := (newBands B j).biUnion (labels B A)
  l := id
  r := id
  l_inj := Set.injOn_id _
  r_inj := Set.injOn_id _
  sep := by
    intro v hv u hu he
    change v = u at he
    subst u
    obtain ⟨⟨i,y⟩,hd,hv⟩ := mem_biUnion.mp hv
    obtain ⟨⟨i',y'⟩,hd',hu⟩ := mem_biUnion.mp hu
    have h₁ := (mem_old.mp hd).1
    have h₂ := (mem_new.mp hd').1
    have h₃ := (mem_labels.mp hv).1.symm.trans (mem_labels.mp hu).1
    omega

theorem vertices_subset {α β γ : Type*} (D : BipartiteLabels α β γ) {S : Finset γ}
    (hl : ∀ x ∈ D.left, D.l x ∈ S) (hr : ∀ y ∈ D.right, D.r y ∈ S) : D.vertices ⊆ S := by
  intro v hv
  rcases mem_union.mp hv with h | h
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact hl u hu
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact hr u hu

theorem network_vertices (hA : Prepared B A) (hj : j < N+2) (k : ℕ) :
    (network B A j k).vertices ⊆ S B N := by
  have hh : ∀ i y, i ≤ j → Spans B i y → ∀ v ∈ labels B A (i,y), v ∈ S B N := by
    intro i y hi hs v hv
    obtain ⟨he,hd⟩ := label_dyad hA hs hv
    change (v.1,v.2) ∈ S B N
    rw [he]
    exact (mem_S B).mpr ⟨hi.trans_lt hj,hs.stage hd⟩
  apply vertices_subset
  · intro u hu
    obtain ⟨⟨i,y⟩,hd,hu⟩ := mem_biUnion.mp hu
    obtain ⟨hi,hs,_⟩ := mem_old.mp hd
    exact hh i y (by omega) hs u hu
  · intro u hu
    obtain ⟨⟨i,y⟩,hd,hu'⟩ := mem_biUnion.mp hu
    obtain ⟨he,hs⟩ := mem_new.mp hd
    exact hh i y he.le hs u hu'

theorem find_band (hl : X B i ≤ n) (hu : n < X B (i+1)) :
    ∃ y, Spans B i y ∧ n ∈ dyad y := by
  have hh : ∃ y : ℕ, n < 2^y := ⟨n,Nat.lt_two_pow_self⟩
  let y := Nat.find hh
  have hy : n < 2^y := Nat.find_spec hh
  have hx := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (show 2^(bits B i) < 2^y from hl.trans_lt hy)
  refine ⟨y,⟨hx,Nat.find_min' hh hu⟩,mem_Ico.mpr ⟨?_,hy⟩⟩
  exact le_of_not_gt (Nat.find_min hh (show y-1 < y by omega))

theorem network_left (B : ℕ → ℕ) (A : Library) (j k : ℕ) (C : Finset V) :
    ReadLeft (network B A (j+1) k) (classSet B A) C (selected B A C) (2^k) (X B j) := by
  rintro n ⟨i,hl,hu,hm,hc⟩ hn hn'
  obtain ⟨y,hs,hd⟩ := find_band hl hu
  have hi := (strict_X B).lt_iff_lt.mp (hl.trans_lt hn')
  have hk := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hn.trans_lt (mem_Ico.mp hd).2)
  obtain ⟨hv,hx⟩ := band_member hs hd hm
  exact ⟨_,mem_biUnion.mpr ⟨(i,y),mem_old.mpr ⟨by omega,hs,hk⟩,hv⟩,hx,hc⟩

theorem network_right (B : ℕ → ℕ) (A : Library) (j k : ℕ) (C : Finset V) :
    ReadRight (network B A j k) (classSet B A) C (selected B A C) (X B j) (X B (j+1)) := by
  intro n hn hl hu
  obtain ⟨hm,hc⟩ := (selected_iff B A hl hu).mp hn
  obtain ⟨y,hs,hd⟩ := find_band hl hu
  obtain ⟨hv,hx⟩ := band_member hs hd hm
  exact ⟨_,mem_biUnion.mpr ⟨(j,y),mem_new.mpr ⟨rfl,hs⟩,hv⟩,hx,hc⟩

end Erdos66.Remote
end
end

/- RemoteSize -/
section
/-! The binary band cutoff and both counts share the same logarithm.
All estimates include the last possible dyadic endpoint. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Grid

variable {B : ℕ → ℕ} {i j k y z : ℕ} {h ε : ℝ}

theorem step_ge (B : ℕ → ℕ) (j : ℕ) :
    8 ≤ (schedule B (j+2)).h ∧ 8*(schedule B (j+2)).h ≤ bits B j :=
  ⟨(valid B _).big.trans (valid B _).d_le,
    (Nat.mul_le_mul_right _ (valid B (j+2)).big).trans (schedule B (j+2)).m_lo⟩

theorem step_le (B : ℕ → ℕ) (j : ℕ) : bits B (j+1) + 1 ≤ 2*bits B j := by
  obtain ⟨ha,hb⟩ := step_ge B j
  rw [bits_step]
  omega

theorem steps_le (B : ℕ → ℕ) (j : ℕ) : 8*j ≤ bits B j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [bits_step]
    have := (step_ge B j).1
    omega

theorem double_log (B : ℕ → ℕ) (j : ℕ) : (bits B j : ℝ) ≤ 2*L B j := by
  rw [L,log_X]
  linarith only [mul_le_mul_of_nonneg_left log_two_lower (Nat.cast_nonneg (α := ℝ) (bits B j))]

theorem many_old (B : ℕ → ℕ) (j k : ℕ) : ((oldBands B j k).card : ℝ) ≤ (L B j)^2 := by
  obtain ⟨ha,hb⟩ := step_ge B j
  have hb' : bits B j+1 ≤ 2*bits B j := by omega
  have hn : (oldBands B j k).card ≤ j*(bits B j+1) :=
    (card_filter_le _ _).trans_eq (by rw [card_product,card_range,card_range])
  have hh : (j:ℝ) ≤ L B j/4 := by
    have ht : 8*(j:ℝ) ≤ bits B j := by exact_mod_cast steps_le B j
    linarith only [ht,double_log B j]
  have hy : (bits B j:ℝ)+1 ≤ 4*L B j := by
    have ht : (bits B j:ℝ)+1 ≤ 2*(bits B j:ℝ) := by exact_mod_cast hb'
    linarith only [ht,double_log B j]
  refine (Nat.cast_le.mpr hn).trans ?_
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact (mul_le_mul hh hy (by positivity) ((Nat.cast_nonneg _).trans hh)).trans_eq (by ring)

theorem many_new (B : ℕ → ℕ) (j : ℕ) : ((newBands B j).card : ℝ) ≤ (L B j)^2 := by
  obtain ⟨ha,hb⟩ := step_ge B j
  have hn : (newBands B j).card ≤ (schedule B (j+2)).h := by
    refine card_image_le.trans_eq ?_
    rw [Nat.card_Ioc,bits_step,Nat.add_sub_cancel_left]
  have ht : 8*((schedule B (j+2)).h:ℝ) ≤ bits B j := by exact_mod_cast hb
  have hu : 8 ≤ ((schedule B (j+2)).h:ℝ) := by exact_mod_cast ha
  have hL : 1 ≤ L B j := by linarith only [ht,hu,double_log B j]
  exact (Nat.cast_le.mpr hn).trans ((show ((schedule B (j+2)).h:ℝ) ≤ L B j by
    linarith only [ht, hu, double_log B j]).trans (le_self_pow₀ hL (by decide)))

theorem target_count (B : ℕ → ℕ) (j : ℕ) :
    (↑(2*X B (j+1) : ℕ) : ℝ) ≤ exp (2*L B j) := by
  have hp := X_pos B (j+1)
  rw [← log_le_iff_le_exp (by positivity),mul_comm (2:ℕ),X,← pow_succ,
    log_power_two,L,log_X,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast step_le B j) log_two_pos.le

def cutoff (h : ℝ) : ℕ := ⌊h^80/log 2⌋₊

theorem cutoff_lo (h : ℝ) : (↑(2^cutoff h:ℕ):ℝ) ≤ exp (h^80) := by
  rw [← log_le_iff_le_exp (by positivity),log_power_two,← le_div_iff₀ log_two_pos]
  exact Nat.floor_le (div_nonneg (by positivity) log_two_pos.le)

theorem cutoff_hi (hy : cutoff h < y) : h^80 ≤ (y:ℝ) * log 2 := by
  rw [← div_le_iff₀ log_two_pos]
  exact (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hy)

theorem cutoff_before (H : LargeScale (L B (j+1)) h 27 ε) : 2^cutoff h ≤ X B j := by
  have hr : L B (j+1) ≤ 2*L B j := by
    rw [L,L,log_X,log_X,← mul_assoc]
    have he := (Nat.le_succ _).trans (step_le B j)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) log_two_pos.le
  have hg := gain H.large (by decide : 80 < 100)
  rw [H.eq] at hg
  have hs : h^80 ≤ L B j := by linarith only [hr,hg,pow_nonneg (zero_le_one.trans H.h_one) 80]
  exact (Nat.cast_le (α := ℝ)).mp ((cutoff_lo h).trans
    ((le_log_iff_exp_le (Nat.cast_pos.mpr (X_pos B j))).mp hs))

end Erdos66.Remote
end
end

/- RemoteSeparation -/
section
/-! Separation holds uniformly over the initial dyadic endpoint and
the age of the earlier stage. The step count appears only at the final
stage, via monotonicity. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Grid

variable {B : ℕ → ℕ} {i j y z : ℕ} {h : ℝ}

theorem old_before (hij : i+2 ≤ j) (hs : Spans B i y) :
    y ≤ (schedule B j).m + (schedule B j).h := by
  rw [← step]
  exact hs.2.trans ((strict_m B).monotone (show i+1+2 ≤ j+1 by omega))

theorem earlier_exponent (hij : i+2 ≤ j) (hs : Spans B i y) (hz : Spans B j z) :
    y ≤ z :=
  hs.2.trans (((strict_bits B).monotone (by omega : i+1 ≤ j)).trans hz.1.le)

theorem free_at_least (hs : Spans B i y) :
    3*(schedule B i).h ≤ (schedule B i).freeBits y := by
  rw [freeBits_top _ hs.lower.le]
  have h₁ := (m_bounds B i).1
  have h₂ := hs.1
  omega

theorem earlier_free (hij : i+2 ≤ j) (hs : Spans B i y) (hy : cutoff h < y) :
    exp (4*h^80/(9*(schedule B j).d)) ≤ freeStrings (schedule B i) y := by
  have hd := (schedule B j).d_pos
  have hm : 4*y ≤ (9*(schedule B j).d)*(schedule B i).freeBits y := by
    calc
      _ ≤ 4*(3*(schedule B i).d*(schedule B i).h) :=
        Nat.mul_le_mul_left _ (hs.2.trans (bits_bounds B i).2)
      _ = (4*(schedule B i).d)*(3*(schedule B i).h) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by decide) (mono_d B (by omega))) (free_at_least hs)
  rw [← le_log_iff_exp_le (freeStrings_pos _ _),freeStrings,log_pow,div_le_iff₀' (by positivity)]
  refine (mul_le_mul_of_nonneg_left (cutoff_hi hy) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [← mul_assoc,← mul_assoc (9*_ : ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) log_two_pos.le

theorem step_log (B : ℕ → ℕ) (j : ℕ) :
    L B j/(4*(schedule B j).d) ≤ ((schedule B j).h:ℝ)*log 2 := by
  have hd := (schedule B j).d_pos
  have hm : bits B j ≤ 4*(schedule B j).d*(schedule B j).h :=
    ((strict_bits B).monotone (Nat.le_succ j)).trans ((bits_bounds B j).2.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))
  rw [L,log_X,div_le_iff₀' (by positivity),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) log_two_pos.le

theorem later_free (hz : Spans B j z) :
    exp (L B j/(4*(schedule B j).d)) ≤ freeStrings (schedule B j) z := by
  rw [← le_log_iff_exp_le (freeStrings_pos _ _),freeStrings,log_pow]
  exact (step_log B j).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans (free_at_least hz))) log_two_pos.le)

theorem top_gap (hij : i+2 ≤ j) (hs : Spans B i y) (hz : Spans B j z) :
    topRatio (schedule B j) y z ≤ exp (-(L B j/(4*(schedule B j).d))) := by
  let g := schedule B j
  have he : y-g.m + g.h ≤ z-g.m := by
    have h₁ := old_before hij hs
    have h₂ := (m_bounds B j).1
    have h₃ := hz.1
    unfold g
    omega
  have hlog : ((g.h:ℝ)*log 2) ≤ (↑(z-g.m):ℝ)*log 2 - (↑(y-g.m):ℝ)*log 2 := by
    rw [le_sub_iff_add_le',← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) log_two_pos.le
  rw [topRatio,← log_le_iff_le_exp (by positivity), log_div (by positivity) (by positivity),
    log_pow,log_pow]
  simpa only [neg_sub] using neg_le_neg ((step_log B j).trans hlog)

end Erdos66.Remote
end
end

/- AlgebraFarScale -/
section
/-!
Section 7. Convert a common large-scale threshold into simultaneous
bounds for every actual grid slot. The earlier stage and its endpoint
may vary below the selected later stage.
-/


namespace Erdos66.Remote

open Grid Real

variable {B : ℕ → ℕ} {A : Library} {c ε h : ℝ} {i j y x w : ℕ}

theorem slot_comparison (hs : (schedule B j).Slot x w) :
    w ≤ bits B j ∧ bits B j ≤ 6 * (schedule B j).d * w := by
  have v := valid B j
  obtain ⟨hw, hw'⟩ := hs.range v
  constructor
  · exact hw'.trans ((Nat.le_mul_of_pos_left _ (schedule B j).d_pos).trans (bits_bounds B j).1)
  · have hg := v.h_le.trans (Nat.mul_le_mul_left 2 hw)
    calc
      _ ≤ bits B (j + 1) := (strict_bits B).monotone (Nat.le_succ j)
      _ ≤ 3 * (schedule B j).d * (schedule B j).h := (bits_bounds B j).2
      _ ≤ 3 * (schedule B j).d * (2 * w) := Nat.mul_le_mul_left _ hg
      _ = _ := by ring

theorem slot_log (ht : Timing c B) (H : LargeScale (L B j) h 27 ε)
    (hs : (schedule B j).Slot x w) :
    h ^ 98 ≤ (w : ℝ) * log 2 ∧ (w : ℝ) * log 2 ≤ L B j := by
  have hd := H.d_le (d := (schedule B j).d) (ready ht le_rfl).slow
  have hh := zero_lt_one.trans_le H.h_one
  obtain ⟨hw, hb⟩ := slot_comparison hs
  have htwo := log_two_pos
  constructor
  · have hc : (bits B j : ℝ) ≤ 6 * ((schedule B j).d : ℝ) * (w : ℝ) := by exact_mod_cast hb
    have hl : h ^ 99 ≤ 6 * ((w : ℝ) * log 2) := by
      apply (mul_le_mul_iff_right₀ hh).mp
      calc
        _ = L B j := (pow_succ' h 99).symm.trans H.eq
        _ = (bits B j : ℝ) * log 2 := log_X B j
        _ ≤ 6 * h * w * log 2 := mul_le_mul_of_nonneg_right
          (hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num))
            (Nat.cast_nonneg _))) htwo.le
        _ = _ := by ring
    linarith only [gain H.large (by decide : 98 < 99), hl, pow_nonneg hh.le 98]
  · rw [L, log_X]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) htwo.le

theorem slot_size (ht : Timing c B) (H : LargeScale (L B j) h 27 ε)
    (hs : (schedule B j).Slot x w) : bits B j < w ^ 2 := by
  have hd := H.d_le (d := (schedule B j).d) (ready ht le_rfl).slow
  have hu : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hh := (slot_log ht H hs).1.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hu)
  have hg := gain H.large (by decide : 1 < 98)
  rw [pow_one] at hg
  have hdw : 6 * (schedule B j).d < w := by
    exact_mod_cast (show 6 * ((schedule B j).d : ℝ) < w by linarith only [hd, hg, hh, H.large])
  have hw := (valid B j).l_pos.trans_le (hs.range (valid B j)).1
  rw [sq]
  exact (slot_comparison hs).2.trans_lt (Nat.mul_lt_mul_of_pos_right hdw hw)

theorem slot_tiny (ht : Timing c B) (H : LargeScale (L B j) h 27 ε)
    (hs : (schedule B j).Slot x w) : exp (h ^ 80) ≤ (tiny w : ℝ) := by
  have hw : (w : ℝ) ≤ 2 * ((w / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show w ≤ 2 * (w / 2) + 1 by omega)
  have htiny : 0 < (tiny w : ℝ) := by unfold tiny; positivity
  rw [← Real.le_log_iff_exp_le htiny, tiny, log_power_two]
  have hu : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [gain H.large (by decide : 80 < 98), (slot_log ht H hs).1,
    mul_le_mul_of_nonneg_right hw log_two_pos.le, hu, one_le_pow₀ H.h_one (n := 80)]

theorem slot_hash {W : Word} (H : LargeScale (L B j) h 27 ε)
    (h0 : 1 ≤ W.cost) (hc : W.cost ≤ log (L B j)) (hw : h ^ 98 ≤ log W.q) :
    exp (h ^ 96) ≤ (hashSize W.q : ℝ) := by
  have hh := zero_lt_one.trans_le H.h_one
  have hc0 := zero_lt_one.trans_le h0
  refine le_trans (exp_le_exp.mpr ?_) (hashSize_lower W.q)
  change h ^ 96 ≤ log W.q / W.cost ^ 2
  rw [le_div_iff₀ (pow_pos hc0 _)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hc0.le (hc.trans H.log_hi) 2) (pow_nonneg hh.le _)) ?_
  rw [← pow_add]
  exact hw

theorem slot_limits (ht : Timing c B) (hA : Prepared B A)
    (H : LargeScale (L B j) h 27 ε) (hs : (schedule B j).Slot x w) :
    Limits (A x w) ((L B j) ^ 5) (40 * (log (L B j)) ^ 2) (exp (h ^ 96)) := by
  let W := A x w
  have hw : h ^ 98 ≤ log W.q ∧ log W.q ≤ L B j := by
    unfold W
    rw [hA.radix, log_power_two]
    exact slot_log ht H hs
  have hc0 : 1 ≤ W.cost := (hA.stage_core hs).lo.trans (hA.stage_core hs).hi
  have hc : W.cost ≤ log (L B j) := limit_cost hA le_rfl hs
  have hl : 1 ≤ L B j := by rw [← H.eq]; exact one_le_pow₀ H.h_one
  have h2 : 2 * W.cost ≤ L B j := by
    have hg := gain H.large (by decide : 1 < 100)
    rw [pow_one, H.eq] at hg
    linarith only [hc,H.log_hi,H.large,hg]
  have hf : 20 * W.cost ^ 2 + 20 ≤ 40 * (log (L B j)) ^ 2 := by
    have hs' := pow_le_pow_left₀ (zero_le_one.trans hc0) hc 2
    linarith only [hs', one_le_pow₀ H.log_lo (n := 2)]
  refine ⟨h2.trans (le_self_pow₀ hl (by decide)), ?_, ?_, hf, slot_hash H hc0 hc hw.1⟩
  · change 2 * W.cost ≤ _
    nlinarith only [hc0,hf]
  · change 2 * (W.cost * log W.q ^ 3) ≤ _
    rw [← mul_assoc]
    have hlog := (pow_nonneg (zero_le_one.trans H.h_one) 98).trans hw.1
    calc
      _ ≤ L B j * (L B j) ^ 3 :=
        mul_le_mul h2 (pow_le_pow_left₀ hlog hw.2 3) (pow_nonneg hlog _) H.L_pos.le
      _ = (L B j) ^ 4 := (pow_succ' _ 3).symm
      _ ≤ _ := pow_le_pow_right₀ hl (by decide)

theorem frame_scale (ht : Timing c B) (hA : Prepared B A)
    (H : LargeScale (L B j) h 27 ε) (hL : 80 ≤ log (L B j))
    (hij : i + 2 ≤ j) (hy : bits B i < y) (hy' : y ≤ bits B (i + 1)) :
    Frame B A i j y (√(log (L B j))) ((L B j) ^ 5) (40 * (log (L B j)) ^ 2)
      (exp (h ^ 96)) := by
  have hle : i ≤ j := by omega
  have hlow : (schedule B i).m ≤ y :=
    (Nat.le_add_right _ _).trans ((m_bounds B i).1.trans hy.le)
  have hl : 1 ≤ L B j := by rw [← H.eq]; exact one_le_pow₀ H.h_one
  have hp : 1 ≤ 40 * (log (L B j)) ^ 2 := by nlinarith only [hL]
  refine ⟨hA, hle, hlow, ?_, Real.one_le_sqrt.mpr H.log_lo, one_le_pow₀ hl, hp,
    Real.one_le_exp (pow_nonneg (zero_le_one.trans H.h_one) _), ?_,
    fun _ _ hs ↦ slot_limits ht hA H hs⟩
  · intro x w hx
    have hcost : (A x w).cost ≤ log (L B j) := limit_cost hA hle hx.1
    have hq := (hA.cost_limit (fun _ _ hs ↦ limit_cost hA hle hs) _ _ hx).1
    have hsq := ((A x w).tile.scale_sq).le.trans ((hA.stage_core hx.1).hi.trans hcost)
    exact ⟨hq, (Real.sqrt_sq (A x w).tile.scale_nonneg).symm.le.trans (Real.sqrt_le_sqrt hsq)⟩
  · intro x w hs
    have hb := slot_size ht H hs
    exact ⟨((strict_bits B).id_le _).trans_lt
      (((strict_bits B).monotone hle).trans_lt hb),
      hy'.trans_lt (((strict_bits B).monotone (by omega : i + 1 ≤ j)).trans_lt hb)⟩

end Erdos66.Remote
end

/- RemoteLowest -/
section
/-! For an actual selected later label, all points in its class
project to one fiber of the first lower digit. The tiny test therefore
uses no further conditioning on earlier Bernoulli variables. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Grid Experiment

variable {B : ℕ → ℕ} {A : Library} {i j w y : ℕ} {v : V} {c h ε : ℝ}

theorem first_fiber {W U : Word} {n a : ℕ} (hm : n % (W.join U).q ∈ (W.join U).D)
    (he : (W.join U).encode n = (W.join U).encode a) :
    n % W.q ∈ W.fiber a := by
  have hm' := ((W.join_mem U _).mp hm).1
  rw [Word.join_q, Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)] at hm'
  have hc := ((W.code_pair U _ _).mp (((W.join U).encode_eq _ _).mp he).1).1
  exact (W.mem_fiber a _).mpr ⟨hm',hc.trans (W.code_mod a)⟩

theorem first_word (A : Library) (hs : (schedule B j).Slot 0 w) :
    ∃ U, word B A j = ((schedule B j).full A 0 w).join U := by
  let g := schedule B j
  have hm : w ≤ g.m := by simpa using hs.end_le
  refine ⟨g.full A (0+w) (g.m-w),?_⟩
  change g.full A 0 g.m = (g.full A 0 w).join (g.full A (0+w) (g.m-w))
  rw [← full_add,Nat.add_sub_of_le hm]

theorem lowest_projection (hs : (schedule B j).Slot 0 w) (hv : v ∈ labels B A (j,y)) :
    let W := (schedule B j).full A 0 w
    ∃ a, ∀ n ∈ classSet B A v, n % W.q ∈ W.fiber a := by
  obtain ⟨he,a,_,_,ha⟩ := mem_labels.mp hv
  obtain ⟨U,hu⟩ := first_word A hs
  refine ⟨a,?_⟩
  intro n hn
  obtain ⟨_,hm,hc⟩ := mem_class.mp hn
  rw [he] at hm hc
  have he' := hc.trans ha.symm
  rw [hu] at hm he'
  exact first_fiber hm he'

theorem tiny_sqrt (w : ℕ) : (tiny w:ℝ) ≤ √(↑(2^w:ℕ):ℝ) := by
  apply le_sqrt_of_sq_le
  have he : (tiny w)^2 ≤ 2^w := by
    rw [tiny,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast he

theorem lowest_label (ht : Timing c B) (hA : Prepared B A) (H : LargeScale (L B j) h 27 ε)
    (hv : v ∈ labels B A (j,y)) :
    Lowest (classSet B A v) (2^cutoff h) (40*(log (L B j))^2) := by
  have hj := valid B j
  have hm : 0 < (schedule B j).m :=
    (Nat.mul_pos (schedule B j).d_pos hj.h_pos).trans_le (schedule B j).m_lo
  obtain ⟨w,hs⟩ := (edge_zero _).begins hj hm
  have hz : 2^cutoff h ≤ tiny w :=
    (Nat.cast_le (α := ℝ)).mp ((cutoff_lo h).trans (slot_tiny ht H hs))
  obtain ⟨a,ha⟩ := lowest_projection hs hv
  rcases hs.cases with hr | ⟨hx,hw⟩
  · rw [hr.full A hj] at ha
    have hb := (valid_delay B j).2.trans (hs.range hj).1
    have hg := (hA.test_tiny (x := 0) hb).label a
    rw [card_range] at hg
    exact Lowest.tested (A 0 w).pos hz (by rw [hA.radix]; exact tiny_sqrt w) ha
      (by exact_mod_cast Nat.one_le_of_lt (hashSize_pos _)) (slot_limits ht hA H hs).fine hg
  · have hr : (schedule B j).Released 0 w := Or.inr ⟨hx.ge,by rw [hx,hw]; exact le_rfl⟩
    rw [hr.full A hj] at ha
    refine Lowest.free (q := 2^w) (a := a % (2^w)) (by positivity)
      (hz.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self w 2))) ?_
    intro n hn
    have he := (((Word.free w).mem_fiber a _).mp (ha n hn)).2
    rw [Word.code_mod] at he
    exact he

theorem lowest_right (ht : Timing c B) (hA : Prepared B A) (H : LargeScale (L B j) h 27 ε)
    (hv : v ∈ (network B A j (cutoff h)).right) :
    Lowest (classSet B A v) (2^cutoff h) (40*(log (L B j))^2) := by
  obtain ⟨⟨i,y⟩,hd,hu⟩ := mem_biUnion.mp hv
  have he := (mem_new.mp hd).1
  subst i
  exact lowest_label ht hA H hu

end Erdos66.Remote
end
end

/- AlgebraSampling -/
section
/-!
Section 7. The released positions contribute their full square-root
scale to a word. In a dyadic band the unreduced top of a label
therefore gives a probability bound in terms of the free positions.
-/


namespace Erdos66.Remote

open Grid Experiment Real

variable {B : ℕ → ℕ} {A : Library} {i j y : ℕ} {v : V} {c : ℝ}

theorem released_scale (hA : Prepared B A) (i : ℕ) :
    √(K B i : ℝ) ≤ (word B A i).tile.scale := by
  let g := schedule B i
  have hg := valid B i
  have hfree (w : ℕ) : (Word.free w).tile.scale = √(↑(2 ^ w : ℕ) : ℝ) :=
    Digit.Tile.scale_free (q := 2 ^ w) (by positivity)
  have h : √(g.freeCount g.m 0 g.m : ℝ) ≤ (g.full A 0 g.m).tile.scale := by
    refine lower_induction hg (P := fun x w ↦
      √(g.freeCount g.m x w : ℝ) ≤ (g.full A x w).tile.scale) ?_ ?_ ?_
    · intro x _
      rw [full_zero, hfree]
      simp [freeCount]
    · intro x w hs
      rcases hs.cases with hr | ⟨hx, hw⟩
      · rw [hr.freeCount_eq le_rfl, hr.full A hg, Nat.cast_one, sqrt_one]
        exact (hA.stage_core hs).scale_lo
      · have hr : g.Released x w := Or.inr ⟨hx.ge, by rw [hx, hw]; exact le_rfl⟩
        have hle : x + w ≤ g.m := hs.end_le
        rw [hr.freeCount_eq le_rfl, hr.full A hg, min_eq_left (by omega), hfree]
    · intro x w n h₁ h₂
      rw [freeCount_add, full_add, Nat.cast_mul, sqrt_mul (Nat.cast_nonneg _)]
      change _ ≤ ((g.full A x w).tile.join (g.full A (x + w) n).tile).scale
      rw [Digit.Tile.scale_join]
      exact mul_le_mul h₁ h₂ (sqrt_nonneg _) (Digit.Tile.scale_nonneg _)
  have h0 : g.freeBits 0 = 0 := by simp [freeBits]
  rw [freeCount, zero_add, min_self, Nat.min_zero, h0, Nat.sub_zero, freeBits_m] at h
  exact h

theorem band_free (hs : Spans B i y) :
    freeStrings (schedule B i) y =
      2 * (↑(2 ^ (y - 1 - (schedule B i).m) : ℕ) : ℝ) * K B i := by
  have hm := hs.lower
  rw [freeStrings, freeBits_top _ hm.le, K, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    pow_add, show y - (schedule B i).m = y - 1 - (schedule B i).m + 1 by omega, pow_succ]
  ring

theorem label_sample (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A)
    (hij : i ≤ j) (hs : Spans B i y) (hv : v ∈ labels B A (i,y)) :
    p c B A v ∈ Set.Icc 0 (√(128 * c * L B j) / √(freeStrings (schedule B i) y)) := by
  obtain ⟨he, hd⟩ := label_dyad hA hs hv
  let κ : ℕ := 2 ^ (y - 1 - (schedule B i).m)
  have hk : 0 < κ := by unfold κ; positivity
  have hq : κ ≤ v.2 / (word B A i).q := by
    exact le_of_not_gt fun h ↦ (Finset.mem_Ico.mp hd).1.not_gt
      ((power_div (radix hA i) (Nat.le_sub_one_of_lt hs.lower) _).mp h)
  have hL : L B i ≤ L B j := log_le_log (Nat.cast_pos.mpr (X_pos B i))
    (Nat.cast_le.mpr ((strict_X B).monotone hij))
  have hE := (energy hc B i).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hL (by norm_num : (0 : ℝ) ≤ 64)) hc.le)
  have hu := scale_lo ht hA i
  have hs' := Digit.sample_le hc hu hk hq (Nat.mod_lt v.2 (word B A i).pos) (dvd_refl _)
    ((Nat.mod_add_div _ _).trans_le (hs.stage hd).2.le) hE
  rw [Nat.mod_add_div] at hs'
  rw [p, he]
  refine ⟨Digit.sample_nonneg _ _ (Digit.Tile.density_pos hu).le _, hs'.trans ?_⟩
  have hK : (0 : ℝ) < K B i := Nat.cast_pos.mpr (K_pos B i)
  have hκ : (0 : ℝ) < κ := Nat.cast_pos.mpr hk
  refine (div_le_div_of_nonneg_left (sqrt_nonneg _) (sqrt_pos.mpr hK)
    (released_scale hA i)).trans_eq ?_
  rw [← sqrt_div' _ hK.le, ← sqrt_div' _ (freeStrings_pos _ _).le, band_free hs]
  change √(c * (64 * L B j) / (κ : ℝ) / (K B i : ℝ)) =
    √(128 * c * L B j / (2 * (κ : ℝ) * K B i))
  congr 1
  field_simp
  ring

end Erdos66.Remote
end

/- RemoteExperiment -/
section
/-! The concrete graph, probability bounds and digit counts in §7.
No bound in the layout depends on the target or the sample horizon. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Grid Experiment

variable {B : ℕ → ℕ} {A : Library} {j : ℕ} {c h ε : ℝ}

def blocks (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A) (j k : ℕ) :
    DyadicBlocks (network B A j k) (p c B A) (√(128*c*L B j)) (ℕ × ℕ) (ℕ × ℕ) where
  older := oldBands B j k
  later := newBands B j
  left := labels B A
  right := labels B A
  left_bands := labels_bands hA (fun _ hd ↦ (mem_old.mp hd).2.1)
  right_bands := labels_bands hA (fun _ hd ↦ (mem_new.mp hd).2)
  u d := freeStrings (schedule B d.1) d.2
  v d := freeStrings (schedule B d.1) d.2
  gap d e := topRatio (schedule B j) d.2 e.2
  s_nonneg := Real.sqrt_nonneg _
  u_pos _ _ := freeStrings_pos _ _
  v_pos _ _ := freeStrings_pos _ _
  p_left := by
    rintro ⟨i,y⟩ hd v hv
    obtain ⟨hi,hs,_⟩ := mem_old.mp hd
    exact label_sample hc ht hA (by omega : i ≤ j) hs hv
  p_right := by
    rintro ⟨i,y⟩ hd v hv
    obtain ⟨he,hs⟩ := mem_new.mp hd
    exact label_sample hc ht hA he.le hs hv

theorem fine_cost {x : ℝ} (hx : 80 ≤ x) : 2*(40*x^2) ≤ x^5 := by
  have he := hx.trans (le_self_pow₀ (by linarith : 1 ≤ x) (by decide : 3 ≠ 0))
  calc
    _ = 80*x^2 := by ring
    _ ≤ x^3*x^2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ = _ := by ring

theorem sample_cost {l : ℝ} (hl : 1 ≤ l) (hc : 128*c ≤ l) : √(128*c*l) ≤ l^2 := by
  have hl' := zero_le_one.trans hl
  exact (sqrt_le_iff.mpr ⟨hl', (mul_le_mul_of_nonneg_right hc hl').trans_eq (sq _).symm⟩).trans
    (le_self_pow₀ hl (by decide))

def stageLayout (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A)
    (H : LargeScale (L B j) h 27 ε) (hL : 80 ≤ log (L B j)) (hc' : 128*c ≤ L B j) :
    Layout (blocks hc ht hA j (cutoff h)) (classSet B A) (classSet B A)
      (2^cutoff h) (L B j) h 5 (schedule B j).d where
  b := (L B j)^5
  r := 40*(log (L B j))^2
  T := exp (h^96)
  steps := (schedule B j).d_pos
  slow := (ready ht (le_refl j)).slow
  many_old := many_old B _ _
  many_new := many_new B _
  sampling := sample_cost (by rw [← H.eq]; exact one_le_pow₀ H.h_one) hc'
  old_free := by
    rintro ⟨i,y⟩ hd
    obtain ⟨hi,hs,hy⟩ := mem_old.mp hd
    exact earlier_free hi hs hy
  new_free := by
    rintro ⟨i,z⟩ hd
    obtain ⟨he,hs⟩ := mem_new.mp hd
    subst i
    exact later_free hs
  gap := by
    rintro ⟨i,y⟩ hd ⟨l,z⟩ he
    obtain ⟨hi,hs,_⟩ := mem_old.mp hd
    obtain ⟨hl,hz⟩ := mem_new.mp he
    subst l
    exact top_gap hi hs hz
  coarse := ⟨one_le_pow₀ (by rw [← H.eq]; exact one_le_pow₀ H.h_one),le_rfl⟩
  fine := by nlinarith only [hL]
  fine_hi := fine_cost hL
  hash := le_rfl
  dx := class_disjoint _ _ _
  dy := class_disjoint _ _ _
  align := by
    rintro ⟨i,y⟩ hd ⟨l,z⟩ he
    obtain ⟨hi,hs,_⟩ := mem_old.mp hd
    obtain ⟨hl,hz⟩ := mem_new.mp he
    subst l
    exact (frame_scale ht hA H hL hi hs.1 hs.2).positioned H.log_lo hs hz
      (earlier_exponent hi hs hz)
  tiny := cutoff_lo _
  low := fun _ hv ↦ lowest_right ht hA H hv

end Erdos66.Remote
end
end

/- RemoteFar -/
section
/-! The far estimate for the very same sample used by the adjacent
stages. The test holds simultaneously at all integer targets. -/


open Finset Filter Real
open scoped Classical
noncomputable section

namespace Erdos66.Experiment

open Grid Remote

variable {B : ℕ → ℕ} {A : Library} {j N : ℕ} {c h ε : ℝ}

theorem far_at (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A)
    (H : LargeScale (L B (j+1)) h 27 ε)
    (hL : 80 ≤ log (L B (j+1))) (hc' : 128*c ≤ L B (j+1)) (hj : j < N) :
    eventMass (S B N).powerset (bernoulliWeight (S B N) (p c B A)) (farEvent ε B A j) ≤
      1/(X B (j+1):ℝ)^2 := by
  have law := bernoulli_law _ _ (prob hc ht hA N)
  exact (stageLayout hc ht hA H hL hc').far (M := selected B A) H law
    (network_vertices hA (by omega : j+1 < N+2) (cutoff h))
    (cutoff_before H) ((strict_X B).monotone (by omega : j ≤ j+2))
    (Nat.cast_pos.mpr (X_pos B (j+1))) rfl (target_count B (j+1))
    (fun C _ ↦ network_left B A j (cutoff h) C)
    (fun C _ ↦ network_right B A (j+1) (cutoff h) C)

theorem far (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A) : Far c B A := by
  intro ε hε
  have hx : Tendsto (fun j ↦ X B (j+1)) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ (Nat.le_succ j).trans ((strict_X B).id_le _)) tendsto_id
  have hl : Tendsto (fun j ↦ L B (j+1)) atTop atTop := log_nat_atTop.comp hx
  filter_upwards [hl.eventually (eventually_large 27 hε),
    (tendsto_log_atTop.comp hl).eventually_ge_atTop 80, hl.eventually_ge_atTop (128*c)]
    with j h hL hc'
  obtain ⟨r,hr⟩ := h
  exact fun _ hj ↦ far_at hc ht hA hr hL hc' hj

end Erdos66.Experiment
end
end

/- Erdos66 -/
section
/-! # Erdős problem 66

The same set works on the whole tail. All the statements below expose
the count, denominator, source filter and target filter explicitly. -/


open Finset Filter
open scoped Classical Topology

namespace Erdos66

/-- Any prescribed positive limit for the ordered representation function. -/
theorem prescribed_ordered (c : ℝ) (hc : 0 < c) :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c) := by
  obtain ⟨B,A,ht,hA⟩ := grids c
  exact Experiment.limit hc ht hA (Experiment.far hc ht hA)

/-- The same count as a cardinality in the full product, with infinitude explicit. -/
theorem prescribed_ncard (c : ℝ) (hc : 0 < c) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦
        ({p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n}.ncard : ℝ) / Real.log n)
        atTop (𝓝 c) := by
  obtain ⟨A,hpos,h⟩ := prescribed_ordered c hc
  refine ⟨A,infinite_of_ordered hc h,hpos,?_⟩
  simpa only [ordered_eq_ncard] using h

/-- Unordered pairs, retaining the diagonal. -/
theorem prescribed_unordered (c : ℝ) (hc : 0 < c) :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2)).card : ℝ) / Real.log n) atTop (𝓝 c) :=
  prescribed_unordered_of_prescribed_ordered prescribed_ordered c hc

/-- Unordered pairs of distinct summands. -/
theorem prescribed_strict (c : ℝ) (hc : 0 < c) :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2)).card : ℝ) / Real.log n) atTop (𝓝 c) := by
  obtain ⟨A,ha,h⟩ := prescribed_ordered (2*c) (mul_pos two_pos hc)
  exact ⟨A,ha,by simpa using strict_of_ordered h⟩

/-- Existence in the positive-integer, positive-limit convention. -/
theorem erdos_66_positive :
    ∃ A : Set ℕ, ∃ c : ℝ, 0 < c ∧ (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c) :=
  positive_limit_of_prescribed prescribed_ordered

/-- The nonzero-limit question with the ordered convolution expanded. -/
theorem erdos_66_expanded :
    ∃ (A : Set ℕ) (c : ℝ), c ≠ 0 ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c) :=
  original_of_prescribed prescribed_ordered

end Erdos66
end

