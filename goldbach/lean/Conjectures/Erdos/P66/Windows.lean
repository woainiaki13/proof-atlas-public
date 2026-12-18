import Conjectures.Erdos.P66.Digits
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/- MathLab, Erdős 66. See Fields for copyright, source and MIT license. -/

/- DigitsWeights -/
section
/-! Deterministic output carries, bounds on a single edge and the total
mass of all repeated ordered label pairs. -/


open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit

/-- The entire mass of a repeated entry, not just the duplicate copies. -/
def repeated (n : ℕ) := if n ≤ 1 then 0 else n

theorem repeated_mul (a b : ℕ) :
    repeated (a*b) ≤ repeated a * b + a * repeated b := by
  by_cases ha : a ≤ 1
  · by_cases hb : b ≤ 1
    · have hab : a*b ≤ 1 := (Nat.mul_le_mul ha hb).trans (by decide)
      simp [repeated, hab]
    · have he : repeated b = b := by simp [repeated, hb]
      rw [he]
      unfold repeated
      split <;> omega
  · have he : repeated a = a := by simp [repeated, ha]
    rw [he]
    unfold repeated
    split <;> omega

variable {α β γ δ : Type*}

namespace Labeled

def Deterministic (A : Labeled α β) : Prop :=
  ∀ t < A.q, ∀ h e e' u v, 0 < A.entry t h e u v → 0 < A.entry t h e' u v → e = e'

def EdgeBound (A : Labeled α β) (m : ℕ) : Prop :=
  ∀ t < A.q, ∀ h e u v, A.entry t h e u v ≤ m

theorem deterministic_of_halves (A : Labeled α β)
    (hl : ∀ x ∈ A.left, ∀ z ∈ A.left, A.l x = A.l z → (2*x < A.q ↔ 2*z < A.q))
    (hr : ∀ y ∈ A.right, ∀ w ∈ A.right, A.r y = A.r w → (2*y < A.q ↔ 2*w < A.q)) :
    A.Deterministic := by
  intro t _ h e e' u v h₁ h₂
  obtain ⟨⟨x,y⟩, hp, hx, hy⟩ := entry_pos.mp h₁
  obtain ⟨⟨z,w⟩, hp', hz, hw⟩ := entry_pos.mp h₂
  obtain ⟨⟨hxl, hyr⟩, hs⟩ := Block.mem_pairs.mp hp
  obtain ⟨⟨hzl, hwr⟩, hs'⟩ := Block.mem_pairs.mp hp'
  exact carry_of_halves (A.left_lt _ hxl) (A.right_lt _ hyr)
    (A.left_lt _ hzl) (A.right_lt _ hwr)
    (hl _ hxl _ hzl (hx.trans hz.symm)) (hr _ hyr _ hwr (hy.trans hw.symm)) hs hs'

/-- At least one side records its entire digit, possibly encoded. -/
def FixedSide (A : Labeled α β) : Prop :=
  Set.InjOn A.l A.left ∨ Set.InjOn A.r A.right

theorem fixed_unique {A : Labeled α β} (ha : A.FixedSide) {t : ℕ}
    {h e e' : Bool} {x y z w : ℕ}
    (hp : (x,y) ∈ A.pairs t h e) (hp' : (z,w) ∈ A.pairs t h e')
    (hl : A.l x = A.l z) (hr : A.r y = A.r w) :
    x = z ∧ y = w ∧ e = e' := by
  obtain ⟨⟨hxl, hyr⟩, hs⟩ := Block.mem_pairs.mp hp
  obtain ⟨⟨hzl, hwr⟩, hs'⟩ := Block.mem_pairs.mp hp'
  change x + y + h.toNat = t + A.q*e.toNat at hs
  change z + w + h.toNat = t + A.q*e'.toNat at hs'
  rcases ha with ha | ha
  · have eq : x = z := ha hxl hzl hl
    subst z
    exact ⟨rfl, free_unique (A.right_lt _ hyr) (A.right_lt _ hwr) hs hs'⟩
  · have eq : y = w := ha hyr hwr hr
    subst w
    rw [Nat.add_comm x y] at hs
    rw [Nat.add_comm z y] at hs'
    have H := free_unique (A.left_lt _ hxl) (A.left_lt _ hzl) hs hs'
    exact ⟨H.1, rfl, H.2⟩

theorem FixedSide.deterministic {A : Labeled α β} (ha : A.FixedSide) :
    A.Deterministic := by
  intro t _ h e e' u v h₁ h₂
  obtain ⟨⟨x,y⟩, hp, hx, hy⟩ := entry_pos.mp h₁
  obtain ⟨⟨z,w⟩, hp', hz, hw⟩ := entry_pos.mp h₂
  exact (fixed_unique ha hp hp' (hx.trans hz.symm) (hy.trans hw.symm)).2.2

theorem FixedSide.edgeBound {A : Labeled α β} (ha : A.FixedSide) :
    A.EdgeBound 1 := by
  intro t _ h e u v
  rw [entry_eq, card_le_one]
  rintro ⟨x,y⟩ hp ⟨z,w⟩ hp'
  obtain ⟨hp, he⟩ := mem_filter.mp hp
  obtain ⟨hp', he'⟩ := mem_filter.mp hp'
  obtain ⟨hl, hr⟩ := Prod.mk.inj (he.trans he'.symm)
  have H := fixed_unique ha hp hp' hl hr
  exact Prod.ext H.1 H.2.1

/-- Detect which intermediate state can contribute to this label pair. -/
theorem Deterministic.zero {A : Labeled α β} (ha : A.Deterministic)
    {t : ℕ} (ht : t < A.q) (h : Bool) (u : α) (v : β) :
    A.entry t h false u v = 0 ∨ A.entry t h true u v = 0 := by
  by_contra! H
  have : false = true := ha t ht h false true u v (Nat.pos_of_ne_zero H.1) (Nat.pos_of_ne_zero H.2)
  cases this

/-- For fixed low labels the same intermediate state works simultaneously
for both values of the final carry and every choice of high labels. -/
theorem Deterministic.select {A : Labeled α β} (ha : A.Deterministic)
    (B : Labeled γ δ) {t : ℕ} (ht : t < A.q) (s : ℕ) (h : Bool) (u : α) (v : β) :
    ∃ z : Bool, ∀ (e : Bool) (w : γ) (r : δ),
      (A.join B).entry (t + A.q*s) h e (u,w) (v,r) =
        A.entry t h z u v * B.entry s z e w r := by
  rw [entry_join A B ht]
  rcases ha.zero ht h u v with h₀ | h₁
  · exact ⟨true, by simp [compose, h₀]⟩
  · exact ⟨false, by simp [compose, h₁]⟩

theorem Deterministic.join {A : Labeled α β} {B : Labeled γ δ}
    (ha : A.Deterministic) (hb : B.Deterministic) : (A.join B).Deterministic := by
  rintro n hn h e e' ⟨u,w⟩ ⟨v,r⟩ he he'
  have hs : n / A.q < B.q := (Nat.div_lt_iff_lt_mul A.pos).mpr (by
    rw [Nat.mul_comm]
    exact hn)
  obtain ⟨z,H⟩ := ha.select B (Nat.mod_lt n A.pos) (n/A.q) h u v
  rw [Nat.mod_add_div] at H
  rw [H] at he he'
  exact hb _ hs z e e' w r (Nat.pos_of_mul_pos_left he) (Nat.pos_of_mul_pos_left he')

theorem EdgeBound.join {A : Labeled α β} {B : Labeled γ δ} {m n : ℕ}
    (hma : A.EdgeBound m) (hmb : B.EdgeBound n) (ha : A.Deterministic) :
    (A.join B).EdgeBound (m*n) := by
  rintro k hk h e ⟨u,w⟩ ⟨v,r⟩
  have hs : k / A.q < B.q := (Nat.div_lt_iff_lt_mul A.pos).mpr (by
    rw [Nat.mul_comm]
    exact hk)
  have ht := Nat.mod_lt k A.pos
  obtain ⟨z,H⟩ := ha.select B ht (k/A.q) h u v
  rw [Nat.mod_add_div] at H
  rw [H]
  exact Nat.mul_le_mul (hma _ ht h z u v) (hmb _ hs z e w r)

theorem repeated_join_entry {A : Labeled α β} (ha : A.Deterministic)
    (B : Labeled γ δ) {t : ℕ} (ht : t < A.q) (s : ℕ) (h e : Bool)
    (u : α × γ) (v : β × δ) :
    repeated ((A.join B).entry (t + A.q*s) h e u v) ≤
      ∑ z : Bool, (repeated (A.entry t h z u.1 v.1) * B.entry s z e u.2 v.2 +
        A.entry t h z u.1 v.1 * repeated (B.entry s z e u.2 v.2)) := by
  obtain ⟨z, H⟩ := ha.select B ht s h u.1 v.1
  rw [H e u.2 v.2]
  refine (repeated_mul _ _).trans ?_
  rw [Fintype.sum_bool]
  cases z <;> omega

section Total

variable [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

def heavyRow (A : Labeled α β) (t : ℕ) (h e : Bool) :=
  ∑ u, ∑ v, repeated (A.entry t h e u v)

def heavy (A : Labeled α β) (t : ℕ) (h : Bool) := ∑ e, A.heavyRow t h e

theorem FixedSide.heavy_eq_zero {A : Labeled α β} (ha : A.FixedSide)
    {t : ℕ} (ht : t < A.q) (h : Bool) : A.heavy t h = 0 := by
  simp [heavy, heavyRow, repeated, ha.edgeBound t ht]

theorem sum_pairs_product (g : α → β → ℕ) (g' : γ → δ → ℕ) :
    (∑ p : α × γ, ∑ r : β × δ, g p.1 r.1 * g' p.2 r.2) =
     (∑ u, ∑ v, g u v) * ∑ w, ∑ z, g' w z := by
  simp only [Fintype.sum_prod_type, ← mul_sum, ← sum_mul]

theorem heavyRow_join {A : Labeled α β} (ha : A.Deterministic)
    (B : Labeled γ δ) {t : ℕ} (ht : t < A.q) (s : ℕ) (h e : Bool) :
    (A.join B).heavyRow (t + A.q*s) h e ≤
      ∑ z : Bool, (A.heavyRow t h z * #(B.pairs s z e) +
        #(A.pairs t h z) * B.heavyRow s z e) := by
  unfold heavyRow
  refine (sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦
    repeated_join_entry ha B ht s h e u v).trans_eq ?_
  simp_rw [sum_comm (s := (univ : Finset (β × δ))) (t := (univ : Finset Bool))]
  rw [sum_comm]
  refine sum_congr rfl fun z _ ↦ ?_
  simp_rw [sum_add_distrib]
  rw [sum_pairs_product (fun u v ↦ repeated (A.entry t h z u v)) (B.entry s z e),
    sum_pairs_product (A.entry t h z) (fun w r ↦ repeated (B.entry s z e w r)),
    sum_entries, sum_entries]

/-- Charge each repeated pair to a repeated entry in at least one block.
No independence of the two positions is required. -/
theorem heavy_join {A : Labeled α β} (ha : A.Deterministic)
    (B : Labeled γ δ) {t : ℕ} (ht : t < A.q) (s : ℕ) (h : Bool) :
    (A.join B).heavy (t + A.q*s) h ≤
      ∑ z : Bool, (A.heavyRow t h z * B.cyclic s z +
        #(A.pairs t h z) * B.heavy s z) := by
  refine (sum_le_sum fun e _ ↦ heavyRow_join ha B ht s h e).trans_eq ?_
  rw [sum_comm]
  simp only [sum_add_distrib, ← mul_sum, Block.cyclic, heavy]

end Total
end Labeled
end Erdos66.Digit
end
end

/- DigitsProfile -/
section
/-! Quantitative deterministic bounds for a column below the common cut.
The error and repeat estimates count only common restricted digits. -/


open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit

namespace Block

def mean (A : Block) : ℝ := (#A.left : ℝ) * #A.right / A.q

theorem mean_nonneg (A : Block) : 0 ≤ A.mean := by
  unfold mean
  positivity

theorem mean_join (A B : Block) : (A.join B).mean = A.mean * B.mean := by
  unfold mean
  rw [join_left, join_right, show (A.join B).q = A.q * B.q from rfl]
  push_cast
  rw [div_mul_div_comm]
  ring

theorem free_flat (A : Block) (hf : A.left = range A.q ∨ A.right = range A.q)
    {t : ℕ} (ht : t < A.q) (h : Bool) : (A.cyclic t h : ℝ) = A.mean := by
  have hq : (A.q : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast A.pos)
  unfold mean
  rcases hf with hf | hf
  · rw [cyclic_left_free A hf ht, hf, card_range]
    field_simp
  · rw [cyclic_right_free A hf ht, hf, card_range]
    field_simp

theorem cyclic_join_between (A B : Block) {t : ℕ} (ht : t < A.q) (s : ℕ) (h : Bool)
    {a b : ℝ} (hB : ∀ z, a ≤ (B.cyclic s z : ℝ) ∧ (B.cyclic s z : ℝ) ≤ b) :
    (A.cyclic t h : ℝ) * a ≤ ((A.join B).cyclic (t + A.q*s) h : ℝ) ∧
      ((A.join B).cyclic (t + A.q*s) h : ℝ) ≤ (A.cyclic t h : ℝ) * b := by
  rw [cyclic_join A B ht]
  simp only [cyclic, Nat.cast_sum] at hB
  simp only [cyclic, Nat.cast_sum, Nat.cast_mul, sum_mul]
  constructor
  · exact sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hB z).1 (Nat.cast_nonneg _)
  · exact sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hB z).2 (Nat.cast_nonneg _)

end Block

namespace Labeled

variable {α β γ δ : Type*}

theorem Deterministic.cyclic_entry {A : Labeled α β} (ha : A.Deterministic)
    {t : ℕ} (ht : t < A.q) (h : Bool) (u : α) (v : β) (g : ℕ → ℕ) (hg : g 0 = 0) :
    g ((A.fiber u v).cyclic t h) = ∑ e, g (A.entry t h e u v) := by
  change g (∑ e, A.entry t h e u v) = _
  rw [Fintype.sum_bool, Fintype.sum_bool]
  rcases ha.zero ht h u v with h₀ | h₁
  · simp [h₀, hg]
  · simp [h₁, hg]

theorem Deterministic.edgeBound {A : Labeled α β} (ha : A.Deterministic)
    {m : ℕ} (hm : ∀ t < A.q, ∀ e u v, A.entry t false e u v ≤ m) : A.EdgeBound m := by
  intro t ht h e u v
  have hu := adjusted_lt ht h
  calc
    A.entry t h e u v ≤ (A.fiber u v).cyclic t h := by
      change A.entry t h e u v ≤ ∑ b, A.entry t h b u v
      rw [Fintype.sum_bool]
      cases e <;> omega
    _ = (A.fiber u v).cyclic (adjusted A.q t h) false := Block.cyclic_adjusted _ _ _
    _ ≤ m := by
      change (∑ b, A.entry (adjusted A.q t h) false b u v) ≤ m
      rw [Fintype.sum_bool]
      have h₀ := hm _ hu false u v
      have h₁ := hm _ hu true u v
      have h₂ := ha.zero hu false u v
      omega

variable [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

theorem Deterministic.heavy_eq {A : Labeled α β} (ha : A.Deterministic)
    {t : ℕ} (ht : t < A.q) (h : Bool) :
    A.heavy t h = ∑ u, ∑ v, repeated ((A.fiber u v).cyclic t h) := by
  simp_rw [ha.cyclic_entry ht h _ _ repeated (by decide)]
  unfold heavy heavyRow
  simp_rw [sum_comm (s := (univ : Finset β)) (t := (univ : Finset Bool))]
  rw [sum_comm]

theorem Deterministic.heavy_adjusted {A : Labeled α β} (ha : A.Deterministic)
    {t : ℕ} (ht : t < A.q) (h : Bool) :
    A.heavy t h = A.heavy (adjusted A.q t h) false := by
  rw [ha.heavy_eq ht, ha.heavy_eq (adjusted_lt ht h)]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
  exact congrArg repeated (Block.cyclic_adjusted (A.fiber u v) t h)

theorem heavy_join_le {A : Labeled α β} (ha : A.Deterministic)
    (B : Labeled γ δ) {t : ℕ} (ht : t < A.q) (s : ℕ) (h : Bool)
    {b d : ℝ} (hb : ∀ z, (B.cyclic s z : ℝ) ≤ b) (hd : ∀ z, (B.heavy s z : ℝ) ≤ d) :
    ((A.join B).heavy (t + A.q*s) h : ℝ) ≤
      (A.heavy t h : ℝ) * b + (A.cyclic t h : ℝ) * d := by
  have H := Nat.cast_le (α := ℝ) |>.mpr (heavy_join ha B ht s h)
  refine H.trans ?_
  simp only [Block.cyclic, Nat.cast_sum] at hb
  simp only [heavy, Nat.cast_sum] at hd
  simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, heavy, Block.cyclic, sum_mul,
    ← sum_add_distrib]
  exact sum_le_sum fun z _ ↦ add_le_add (mul_le_mul_of_nonneg_left (hb z) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (hd z) (Nat.cast_nonneg _))

/-- Simultaneous bounds with n common restricted positions and at most
r distinct graphs below the common cut. -/
structure Profile (A : Labeled α β) (ε : ℝ) (n r : ℕ) : Prop where
  det : A.Deterministic
  edge : A.EdgeBound ((2^16)^n)
  records : #A.graphs ≤ r
  flat : ∀ t < A.q, ∀ h,
    (1-ε)^n * A.mean ≤ (A.cyclic t h : ℝ) ∧
      (A.cyclic t h : ℝ) ≤ (1+ε)^n * A.mean
  repeats : ∀ t < A.q, ∀ h,
    (A.heavy t h : ℝ) ≤ n * ε * ((1+ε)^n * A.mean)

theorem profile_free {A : Labeled α β} (ε : ℝ)
    (hf : A.left = range A.q ∨ A.right = range A.q) (ha : A.FixedSide) :
    A.Profile ε 0 A.q where
  det := ha.deterministic
  edge := by simpa using ha.edgeBound
  records := A.card_graphs_le_radix
  flat t ht h := by simp [A.free_flat hf ht h]
  repeats t ht h := by simp [ha.heavy_eq_zero ht h]

/-- The ordinary (input-zero) finite-digit hypotheses extend to
both input states, including target zero. -/
theorem profile_restricted {A : Labeled α β} {ε₀ ε : ℝ} (h₀ : 0 ≤ ε₀) (hle : ε₀ ≤ ε)
    (ha : A.Deterministic)
    (he : ∀ t < A.q, ∀ e u v, A.entry t false e u v ≤ 2^16)
    (hf : ∀ t < A.q, |(A.cyclic t false : ℝ) - A.mean| ≤ ε₀ * A.mean)
    (hr : ∀ t < A.q, (A.heavy t false : ℝ) ≤ ε₀ * A.mean) :
    A.Profile ε 1 (#A.rows * (#A.rows * 2)) where
  det := ha
  edge := by simpa only [pow_one] using ha.edgeBound he
  records := A.card_graphs_le_rows
  flat t ht h := by
    rw [Block.cyclic_adjusted]
    have H := abs_le.mp (hf _ (adjusted_lt ht h))
    have hm := mul_le_mul_of_nonneg_right hle A.mean_nonneg
    simp only [pow_one]
    constructor <;> linarith
  repeats t ht h := by
    rw [ha.heavy_adjusted ht, Nat.cast_one, one_mul, pow_one]
    have hε := h₀.trans hle
    refine (hr _ (adjusted_lt ht h)).trans ?_
    exact mul_le_mul hle (le_mul_of_one_le_left A.mean_nonneg (by linarith))
      A.mean_nonneg hε

theorem Profile.join {A : Labeled α β} {B : Labeled γ δ}
    {ε : ℝ} {n m r s : ℕ} (ha : A.Profile ε n r) (hb : B.Profile ε m s)
    (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) : (A.join B).Profile ε (n+m) (r*s) where
  det := ha.det.join hb.det
  edge := by rw [pow_add]; exact ha.edge.join hb.edge ha.det
  records := (A.card_graphs_join B).trans (Nat.mul_le_mul ha.records hb.records)
  flat k hk h := by
    have ht := Nat.mod_lt k A.pos
    have hs : k / A.q < B.q := (Nat.div_lt_iff_lt_mul A.pos).mpr (by
      rw [Nat.mul_comm]
      exact hk)
    have H := A.toBlock.cyclic_join_between B.toBlock ht (k/A.q) h (hb.flat _ hs)
    rw [Nat.mod_add_div] at H
    have Hl := (mul_le_mul_of_nonneg_right (ha.flat _ ht h).1
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr h₁) m) B.mean_nonneg)).trans H.1
    have Hu := H.2.trans (mul_le_mul_of_nonneg_right (ha.flat _ ht h).2
      (mul_nonneg (pow_nonneg (by linarith : 0 ≤ 1+ε) m) B.mean_nonneg))
    change (1-ε)^(n+m) * (A.toBlock.join B.toBlock).mean ≤ _ ∧
      _ ≤ (1+ε)^(n+m) * (A.toBlock.join B.toBlock).mean
    rw [Block.mean_join, pow_add, pow_add, mul_mul_mul_comm _ _ A.mean,
      mul_mul_mul_comm _ _ A.mean]
    exact ⟨Hl, Hu⟩
  repeats k hk h := by
    have ht := Nat.mod_lt k A.pos
    have hs : k / A.q < B.q := (Nat.div_lt_iff_lt_mul A.pos).mpr (by
      rw [Nat.mul_comm]
      exact hk)
    have H := heavy_join_le ha.det B ht (k/A.q) h
      (fun z ↦ (hb.flat _ hs z).2) (hb.repeats _ hs)
    rw [Nat.mod_add_div] at H
    have hB := mul_nonneg (pow_nonneg (by linarith : 0 ≤ 1+ε) m) B.mean_nonneg
    refine H.trans ((add_le_add
      (mul_le_mul_of_nonneg_right (ha.repeats _ ht h) hB)
      (mul_le_mul_of_nonneg_right (ha.flat _ ht h).2
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) h₀) hB))).trans_eq ?_)
    change _ = ((n+m : ℕ) : ℝ) * ε * ((1+ε)^(n+m) * (A.toBlock.join B.toBlock).mean)
    rw [Block.mean_join, pow_add, Nat.cast_add]
    ring

end Labeled
end Erdos66.Digit
end
end

/- DigitsTally -/
section
/-! The same product rule controls conditional degrees and loops, with
arbitrary separate predicates on the two labels in each position. -/


open Finset
open scoped Classical

noncomputable section
namespace Erdos66.Digit.Labeled

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- Weighted enumeration by actual ordered digit pairs equals weighted
enumeration by the table of label multiplicities. -/
theorem weighted_entries {R : Type*} [CommSemiring R]
    (A : Labeled α β) (t : ℕ) (h e : Bool) (w : α → β → R) :
    (∑ u, ∑ v, w u v * (A.entry t h e u v : R)) =
      ∑ p ∈ A.pairs t h e, w (A.l p.1) (A.r p.2) := by
  have H : (∑ z : α × β, ∑ p ∈ A.pairs t h e with (A.l p.1, A.r p.2) = z, w z.1 z.2) =
      ∑ p ∈ A.pairs t h e, w (A.l p.1) (A.r p.2) := by
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun p _ ↦ by simp
  rw [Fintype.sum_prod_type] at H
  rw [← H]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
  rw [entry_eq, sum_const, nsmul_eq_mul, mul_comm]

def rowTally (A : Labeled α β) (P : α → β → Prop) (t : ℕ) (h e : Bool) :=
  ∑ u, ∑ v, if P u v then A.entry t h e u v else 0

def tally (A : Labeled α β) (P : α → β → Prop) (t : ℕ) (h : Bool) :=
  ∑ e, A.rowTally P t h e

theorem rowTally_card (A : Labeled α β) (P : α → β → Prop) (t : ℕ) (h e : Bool) :
    A.rowTally P t h e = #((A.pairs t h e).filter (fun p ↦ P (A.l p.1) (A.r p.2))) := by
  have H := A.weighted_entries t h e (fun u v ↦ if P u v then (1 : ℕ) else 0)
  simpa only [rowTally, ite_mul, one_mul, zero_mul, Nat.cast_id, sum_boole] using H

theorem rowTally_le (A : Labeled α β) (P : α → β → Prop) (t : ℕ) (h e : Bool) :
    A.rowTally P t h e ≤ #(A.pairs t h e) := by
  rw [rowTally_card]
  exact card_filter_le _ _

theorem tally_le (A : Labeled α β) (P : α → β → Prop) (t : ℕ) (h : Bool) :
    A.tally P t h ≤ A.cyclic t h :=
  sum_le_sum fun e _ ↦ rowTally_le A P t h e

theorem rowTally_tally (A : Labeled α β) (P : α → β → Prop) (t : ℕ) (h e : Bool) :
    A.rowTally P t h e ≤ A.tally P t h := by
  unfold tally
  rw [Fintype.sum_bool]
  cases e <;> omega

theorem rowTally_join (A : Labeled α β) (B : Labeled γ δ) (P : α → β → Prop)
    (Q : γ → δ → Prop) {t : ℕ} (ht : t < A.q) (s : ℕ) (h e : Bool) :
    (A.join B).rowTally (fun u v ↦ P u.1 v.1 ∧ Q u.2 v.2) (t+A.q*s) h e =
      ∑ z, A.rowTally P t h z * B.rowTally Q s z e := by
  have H (p : α × γ) (r : β × δ) :
      (@ite ℕ (P p.1 r.1 ∧ Q p.2 r.2) (Classical.propDecidable _)
        ((A.join B).entry (t + A.q*s) h e p r) 0) =
        ∑ z, ((if P p.1 r.1 then A.entry t h z p.1 r.1 else 0) *
          (if Q p.2 r.2 then B.entry s z e p.2 r.2 else 0)) := by
    rw [A.entry_join B ht]
    by_cases hp : P p.1 r.1 <;> by_cases hr : Q p.2 r.2 <;> simp [hp, hr, compose]
  unfold rowTally
  simp_rw [H, sum_comm (s := (univ : Finset (β × δ))) (t := (univ : Finset Bool))]
  rw [sum_comm]
  exact sum_congr rfl fun z _ ↦
    sum_pairs_product (fun u v ↦ if P u v then A.entry t h z u v else 0)
      (fun w r ↦ if Q w r then B.entry s z e w r else 0)

theorem tally_join (A : Labeled α β) (B : Labeled γ δ) (P : α → β → Prop)
    (Q : γ → δ → Prop) {t : ℕ} (ht : t < A.q) (s : ℕ) (h : Bool) :
    (A.join B).tally (fun u v ↦ P u.1 v.1 ∧ Q u.2 v.2) (t+A.q*s) h =
      ∑ z, A.rowTally P t h z * B.tally Q s z := by
  unfold tally
  simp_rw [A.rowTally_join B P Q ht, mul_sum]
  rw [sum_comm]

def LocalBound (A : Labeled α β) (P : α → β → Prop) (M : ℝ) : Prop :=
  ∀ t < A.q, ∀ h, (A.tally P t h : ℝ) ≤ M

theorem LocalBound.join {A : Labeled α β} {B : Labeled γ δ} {P : α → β → Prop}
    {Q : γ → δ → Prop} {M N : ℝ}
    (ha : A.LocalBound P M) (hb : B.LocalBound Q N) :
    (A.join B).LocalBound (fun u v ↦ P u.1 v.1 ∧ Q u.2 v.2) (M*N) := by
  intro k hk h
  have ht := Nat.mod_lt k A.pos
  have hs : k / A.q < B.q := (Nat.div_lt_iff_lt_mul A.pos).mpr (by
    rw [Nat.mul_comm]
    exact hk)
  have hN := (Nat.cast_nonneg (α := ℝ) _).trans (hb _ hs false)
  have H := A.tally_join B P Q ht (k/A.q) h
  rw [Nat.mod_add_div] at H
  rw [H, Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha _ ht h) hN)
  rw [tally, Nat.cast_sum, sum_mul]
  refine sum_le_sum fun z _ ↦ ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (hb _ hs z) (Nat.cast_nonneg _)

/-- Per output state, the equal-value condition leaves at most one
ordered pair. There may be a different one for the other output bit. -/
theorem bound_diagonal (A : Labeled α β) (P : α → β → Prop)
    (he : ∀ x ∈ A.left, ∀ y ∈ A.right, P (A.l x) (A.r y) → x = y) :
    A.LocalBound P 2 := by
  intro t _ h
  have H (e : Bool) : A.rowTally P t h e ≤ 1 := by
    rw [rowTally_card, card_le_one]
    rintro ⟨x,y⟩ hp ⟨z,w⟩ hp'
    obtain ⟨hp, hxy⟩ := mem_filter.mp hp
    obtain ⟨hp', hzw⟩ := mem_filter.mp hp'
    obtain ⟨⟨hx, hy⟩, hs⟩ := Block.mem_pairs.mp hp
    obtain ⟨⟨hz, hw⟩, hs'⟩ := Block.mem_pairs.mp hp'
    have h₁ := he _ hx _ hy hxy
    have h₂ := he _ hz _ hw hzw
    exact Prod.ext (by omega) (by omega)
  rw [tally, Fintype.sum_bool]
  exact_mod_cast (show A.rowTally P t h true + A.rowTally P t h false ≤ 2 from
    Nat.add_le_add (H true) (H false))

theorem bound_unique (A : Labeled α β) (P : α → β → Prop)
    (hu : ∀ x ∈ A.left, ∀ y ∈ A.right, ∀ z ∈ A.left, ∀ w ∈ A.right,
      P (A.l x) (A.r y) → P (A.l z) (A.r w) → x = z ∨ y = w) :
    A.LocalBound P 1 := by
  intro t _ h
  let S := fun e ↦ (A.pairs t h e).filter (fun p ↦ P (A.l p.1) (A.r p.2))
  have H {e e' : Bool} {p p' : ℕ × ℕ} (hp : p ∈ S e) (hp' : p' ∈ S e') :
      p = p' ∧ e = e' := by
    obtain ⟨hp, hxy⟩ := mem_filter.mp hp
    obtain ⟨hp', hzw⟩ := mem_filter.mp hp'
    obtain ⟨⟨hx, hy⟩, hs⟩ := Block.mem_pairs.mp hp
    obtain ⟨⟨hz, hw⟩, hs'⟩ := Block.mem_pairs.mp hp'
    rcases hu _ hx _ hy _ hz _ hw hxy hzw with h₁ | h₂
    · rw [h₁] at hs
      have H := free_unique (A.right_lt _ hy) (A.right_lt _ hw) hs hs'
      exact ⟨Prod.ext h₁ H.1, H.2⟩
    · rw [Nat.add_comm p.1, h₂] at hs
      rw [Nat.add_comm p'.1] at hs'
      have H := free_unique (A.left_lt _ hx) (A.left_lt _ hz) hs hs'
      exact ⟨Prod.ext H.1 h₂, H.2⟩
  have hd : Disjoint (S true) (S false) := by
    rw [disjoint_left]
    intro p hp hp'
    cases (H hp hp').2
  have hc : #(S true ∪ S false) ≤ 1 := by
    rw [card_le_one]
    intro p hp p' hp'
    rcases mem_union.mp hp with hp | hp <;> rcases mem_union.mp hp' with hp' | hp' <;>
      exact (H hp hp').1
  rw [card_union_of_disjoint hd] at hc
  rw [tally, Fintype.sum_bool, rowTally_card, rowTally_card]
  exact_mod_cast hc

theorem bound_left (A : Labeled α β) (hi : Set.InjOn A.l A.left) (u : α) :
    A.LocalBound (fun x _ ↦ x = u) 1 :=
  A.bound_unique _ fun _ hx _ _ _ hz _ _ h₁ h₂ ↦ Or.inl (hi hx hz (h₁.trans h₂.symm))

theorem bound_right (A : Labeled α β) (hi : Set.InjOn A.r A.right) (v : β) :
    A.LocalBound (fun _ y ↦ y = v) 1 :=
  A.bound_unique _ fun _ _ _ hy _ _ _ hw h₁ h₂ ↦ Or.inr (hi hy hw (h₁.trans h₂.symm))

theorem bound_of_cyclic (A : Labeled α β) (P : α → β → Prop) {M : ℝ}
    (hb : ∀ t < A.q, ∀ h, (A.cyclic t h : ℝ) ≤ M) : A.LocalBound P M := by
  intro t ht h
  exact (Nat.cast_le.mpr (A.tally_le P t h)).trans (hb t ht h)

end Erdos66.Digit.Labeled
end
end

/- Arcsine -/
section
/-! Discrete arcsine weights for an endpoint-safe proof of the last
convolution limit.  The kernel b(n) is the central binomial coefficient
divided by 4^n. Only the recurrence and Wallis inequalities are used. -/


open Finset Real
open scoped Classical

noncomputable section
namespace Erdos66.Arcsine

def b : ℕ → ℝ
  | 0 => 1
  | n+1 => ((2*(n : ℝ) + 1) / (2*n + 2)) * b n

@[simp] theorem b_zero : b 0 = 1 := rfl

theorem step (n : ℕ) : ((n : ℝ) + 1) * b (n+1) = ((n : ℝ) + 1/2) * b n := by
  rw [b]
  field_simp

theorem pos (n : ℕ) : 0 < b n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => rw [b]; exact mul_pos (by positivity) ih

theorem anti : Antitone b := by
  apply antitone_nat_of_succ_le
  intro n
  rw [b]
  exact mul_le_of_le_one_left (pos n).le
    ((div_le_one (by positivity)).mpr (by linarith))

theorem partial_sum (n : ℕ) : ∑ x ∈ range n, b x = 2 * n * b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    linarith [step n]

theorem weighted_left (n : ℕ) :
    ∑ p ∈ antidiagonal (n+1), (p.1 : ℝ) * b p.1 * b p.2 =
      ∑ p ∈ antidiagonal n, ((p.1 : ℝ) + 1/2) * b p.1 * b p.2 := by
  rw [Finset.Nat.sum_antidiagonal_succ]
  simp [step]

theorem weighted_right (n : ℕ) :
    ∑ p ∈ antidiagonal (n+1), (p.2 : ℝ) * b p.2 * b p.1 =
      ∑ p ∈ antidiagonal n, ((p.2 : ℝ) + 1/2) * b p.2 * b p.1 := by
  rw [Finset.Nat.sum_antidiagonal_succ']
  simp [step]

/-- An exact unit mass on every antidiagonal, including zero. -/
theorem convolution (n : ℕ) : ∑ p ∈ antidiagonal n, b p.1 * b p.2 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := congrArg₂ (· + ·) (weighted_left n) (weighted_right n)
    rw [← sum_add_distrib, ← sum_add_distrib] at h
    apply mul_left_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0)
    calc
      _ = ∑ p ∈ antidiagonal (n+1), ((p.1 : ℝ) * b p.1 * b p.2 +
            (p.2 : ℝ) * b p.2 * b p.1) := by
        rw [mul_sum]
        refine sum_congr rfl fun p hp ↦ ?_
        have h₁ : (p.1 : ℝ) + p.2 = (n : ℝ) + 1 := by
          exact_mod_cast mem_antidiagonal.mp hp
        rw [← h₁]
        ring
      _ = _ := h
      _ = ((n : ℝ) + 1) * ∑ p ∈ antidiagonal n, b p.1 * b p.2 := by
        rw [mul_sum]
        refine sum_congr rfl fun p hp ↦ ?_
        have h₁ : (p.1 : ℝ) + p.2 = n := by exact_mod_cast mem_antidiagonal.mp hp
        rw [← h₁]
        ring
      _ = _ := by rw [ih]

theorem wallis_identity (n : ℕ) : Wallis.W n * (2*(n : ℝ)+1) * b n ^ 2 = 1 := by
  induction n with
  | zero => simp [Wallis.W]
  | succ n ih =>
    rw [Wallis.W_succ, Nat.cast_succ, b]
    refine Eq.trans ?_ ih
    field_simp
    ring

theorem lower (n : ℕ) : 1 ≤ π * ((n : ℝ) + 1) * b n ^ 2 := by
  calc
    (1 : ℝ) = _ := (wallis_identity n).symm
    _ ≤ π * ((n : ℝ) + 1) * b n ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have h := mul_le_mul_of_nonneg_right (Wallis.W_le n)
        (by positivity : (0 : ℝ) ≤ 2*n + 1)
      linarith [pi_pos]

theorem upper (n : ℕ) : π * n * b n ^ 2 ≤ 1 := by
  refine le_trans ?_ (wallis_identity n).le
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Wallis.le_W n)
    (by positivity : (0 : ℝ) ≤ 2*n + 1))
  field_simp
  nlinarith

theorem coarse (n : ℕ) : (n : ℝ) * b n ^ 2 ≤ 1 := by
  have h : (1 : ℝ) ≤ π := by linarith [two_le_pi]
  exact le_trans (by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) h) (upper n)

/-- A cutoff m with m K² ≤ n-m costs at most 2/K on either side. -/
theorem tail_scale {m r K : ℕ} (h : K^2 * m ≤ r) :
    (K : ℝ) * (m * b m * b r) ≤ 1 := by
  have h₁ : (K : ℝ)^2 * m ≤ r := by exact_mod_cast h
  have h₂ : ((K : ℝ)^2 * m) * b r ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans (coarse r)
  have h₃ := mul_le_mul (coarse m) h₂ (by positivity) (by norm_num)
  nlinarith [show ((K : ℝ) * (m * b m * b r)) ^ 2 ≤ 1 from by
    convert h₃ using 1 <;> ring]


theorem left_tail {m n K : ℕ} (hk : 0 < K) (h : (K^2 + 1)*m ≤ n) :
    ∑ p ∈ antidiagonal n, (if p.1 < m then b p.1 * b p.2 else 0) ≤ 2 / (K : ℝ) := by
  have hkr : (0 : ℝ) < K := by exact_mod_cast hk
  have h' : K^2 * m ≤ n - m := by rw [add_mul, one_mul] at h; omega
  rw [← sum_filter]
  calc
    _ ≤ ∑ x ∈ range m, b x * b (n-m) := by
      refine sum_le_sum_of_injOn Prod.fst ?_ ?_ ?_ ?_
      · rintro ⟨a,b⟩ hab ⟨u,v⟩ huv he
        simp only [mem_coe, mem_filter, mem_antidiagonal] at hab huv
        simp only [Prod.mk.injEq]
        dsimp at he
        omega
      · exact image_subset_iff.mpr fun p hp ↦ mem_range.mpr (mem_filter.mp hp).2
      · intro p hp
        simp only [mem_filter, mem_antidiagonal] at hp
        exact mul_le_mul_of_nonneg_left (anti (by omega)) (pos _).le
      · exact fun x _ _ ↦ mul_nonneg (pos x).le (pos _).le
    _ ≤ _ := by
      rw [← sum_mul, partial_sum, le_div_iff₀ hkr]
      linarith [tail_scale h']

theorem right_tail {m n K : ℕ} (hk : 0 < K) (h : (K^2 + 1)*m ≤ n) :
    ∑ p ∈ antidiagonal n, (if p.2 < m then b p.1 * b p.2 else 0) ≤ 2 / (K : ℝ) := by
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simpa [mul_comm] using left_tail hk h

theorem central_mass {m n K : ℕ} (hk : 0 < K) (h : (K^2 + 1)*m ≤ n) :
    1 - 4 / (K : ℝ) ≤
      ∑ p ∈ antidiagonal n, if m ≤ p.1 ∧ m ≤ p.2 then b p.1 * b p.2 else 0 := by
  have he := add_le_add (left_tail hk h) (right_tail hk h)
  rw [← sum_add_distrib] at he
  rw [← convolution n]
  have h4 : 4 / (K : ℝ) = 2 / (K : ℝ) + 2 / (K : ℝ) := by ring
  rw [h4]
  refine (sub_le_sub_left he _).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun p _ ↦ ?_
  have hp := mul_nonneg (pos p.1).le (pos p.2).le
  split_ifs <;> first | omega | linarith

end Erdos66.Arcsine
end
end

/- Counting -/
section
/-! Ordered counts, the diagonal correction, and the original quantifiers. -/


open Finset Filter
open scoped Topology Classical

namespace Erdos66

theorem ordered_eq_ncard (A : Set ℕ) (n : ℕ) :
    ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card =
      {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n}.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [mem_coe, mem_filter, mem_antidiagonal, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨h.2.1, h.2.2, h.1⟩, fun h ↦ ⟨h.2.2, h.1, h.2.1⟩⟩

theorem ordered_eq_convolution (A : Set ℕ) (n : ℕ) :
    ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card =
    ∑ p ∈ antidiagonal n, A.indicator (fun _ ↦ (1 : ℕ)) p.1 *
      A.indicator (fun _ ↦ (1 : ℕ)) p.2 := by
  rw [card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun p _ ↦ ?_
  by_cases ha : p.1 ∈ A <;> by_cases hb : p.2 ∈ A <;> simp [ha, hb]

theorem unordered_correction (A : Set ℕ) (n : ℕ) :
    2 * ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2)).card =
      ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card +
        ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 = p.2)).card := by
  let S := (antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)
  let U := (antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2)
  let V := (antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 ≤ p.1)
  let D := (antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 = p.2)
  have he : U.card = V.card := by
    apply card_equiv (Equiv.prodComm ℕ ℕ)
    rintro ⟨a, b⟩
    simp [U, V, add_comm, and_left_comm]
  have hu : U ∪ V = S := by
    ext p
    simp only [U, V, S, mem_union, mem_filter]
    grind
  have hi : U ∩ V = D := by
    ext p
    simp only [U, V, D, mem_inter, mem_filter]
    grind
  change 2 * U.card = S.card + D.card
  rw [two_mul, ← hu, ← hi, card_union_add_card_inter, he]

theorem diagonal_le_one (A : Set ℕ) (n : ℕ) :
    ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 = p.2)).card ≤ 1 := by
  rw [card_le_one]
  rintro ⟨x,y⟩ h ⟨u,v⟩ k
  simp only [mem_filter, mem_antidiagonal] at h k
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem tendsto_log_nat : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem unordered_of_ordered {A : Set ℕ} {c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
      (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
      (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2)).card : ℝ) / Real.log n)
      atTop (𝓝 (c / 2)) := by
  let D (n : ℕ) := ((antidiagonal n).filter
    (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 = p.2)).card
  have hd : Tendsto (fun n : ℕ ↦ (D n : ℝ) / Real.log n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_log_nat) ?_ ?_
    · filter_upwards [tendsto_log_nat.eventually (eventually_ge_atTop 0)] with n hn
      exact div_nonneg (Nat.cast_nonneg _) hn
    · filter_upwards [tendsto_log_nat.eventually (eventually_ge_atTop 0)] with n hn
      exact div_le_div_of_nonneg_right (by exact_mod_cast diagonal_le_one A n) hn
  have hsum := (h.add hd).div_const 2
  rw [add_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp [D]
  rw [← add_div, ← Nat.cast_add, ← unordered_correction, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem prescribed_unordered_of_prescribed_ordered
    (h : ∀ c : ℝ, 0 < c → ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c))
    (c : ℝ) (hc : 0 < c) :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2)).card : ℝ) / Real.log n) atTop (𝓝 c) := by
  obtain ⟨A, ha, hA⟩ := h (2*c) (mul_pos two_pos hc)
  exact ⟨A, ha, by simpa using unordered_of_ordered hA⟩

theorem positive_limit_of_prescribed
    (h : ∀ c : ℝ, 0 < c → ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c)) :
    ∃ A : Set ℕ, ∃ c : ℝ, 0 < c ∧ (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c) := by
  obtain ⟨A, ha, hA⟩ := h 1 one_pos
  exact ⟨A, 1, one_pos, ha, hA⟩

theorem original_of_prescribed
    (h : ∀ c : ℝ, 0 < c → ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c)) :
    ∃ (A : Set ℕ) (c : ℝ), c ≠ 0 ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c) := by
  obtain ⟨A, c, hc, _, hA⟩ := positive_limit_of_prescribed h
  exact ⟨A, c, hc.ne', hA⟩

end Erdos66
end

/- Ideal -/
section
/-! The ideal weights of §§1, 6 and 8, including control of the omitted
ends of the antidiagonal. At zero the total division convention gives zero. -/


open Finset Real Filter
open scoped Topology Classical

noncomputable section
namespace Erdos66
open Arcsine

def weight (c : ℝ) (x : ℕ) : ℝ := √(c * log ((x : ℝ) + 2) / (π * x))

def ideal (c : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal n, weight c p.1 * weight c p.2

@[simp] theorem weight_zero (c : ℝ) : weight c 0 = 0 := by simp [weight]
theorem weight_nonneg (c : ℝ) (x : ℕ) : 0 ≤ weight c x := sqrt_nonneg _

theorem weight_sq {c : ℝ} (hc : 0 < c) (x : ℕ) :
    weight c x ^ 2 = c * log ((x : ℝ) + 2) / (π * x) := by
  have hl : 0 ≤ log ((x : ℝ) + 2) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) x])
  exact sq_sqrt (by positivity)

theorem weight_lower {c : ℝ} (hc : 0 < c) {m x : ℕ} (hm : 0 < m) (hx : m ≤ x) :
    √(c * log ((m : ℝ) + 2)) * b x ≤ weight c x := by
  have hx0 : 0 < x := hm.trans_le hx
  have hl : 0 ≤ log ((m : ℝ) + 2) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have he := log_le_log (by positivity : 0 < (m : ℝ) + 2)
    (add_le_add_left (Nat.cast_le.mpr hx) 2)
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
  calc
    _ = c * log ((m : ℝ) + 2) * (π * x * b x ^ 2) := by ring
    _ ≤ c * log ((m : ℝ) + 2) := mul_le_of_le_one_right (by positivity) (upper x)
    _ ≤ _ := mul_le_mul_of_nonneg_left he hc.le

theorem weight_upper {c : ℝ} (hc : 0 < c) {x n : ℕ} (hx : x+1 ≤ n) :
    weight c (x+1) ≤ √(c * log ((n : ℝ) + 2)) * b x := by
  have hl : 0 ≤ log ((n : ℝ) + 2) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have he := log_le_log (by positivity : 0 < ((x+1 : ℕ) : ℝ) + 2)
    (add_le_add_left (Nat.cast_le.mpr hx) 2)
  apply (sqrt_le_left (mul_nonneg (sqrt_nonneg _) (pos x).le)).mpr
  rw [mul_pow, sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
  calc
    _ ≤ c * log ((n : ℝ) + 2) := mul_le_mul_of_nonneg_left he hc.le
    _ ≤ c * log ((n : ℝ) + 2) * (π * ((x : ℝ)+1) * b x ^ 2) :=
      le_mul_of_one_le_right (by positivity) (lower x)
    _ = _ := by rw [Nat.cast_succ]; ring

theorem ideal_shift (c : ℝ) (n : ℕ) :
    ideal c (n + 2) = ∑ p ∈ antidiagonal n, weight c (p.1+1) * weight c (p.2+1) := by
  rw [ideal, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  simp

theorem shifted_product_le {c : ℝ} (hc : 0 < c) {p : ℕ × ℕ} {n : ℕ}
    (hp : p ∈ antidiagonal n) :
    weight c (p.1+1) * weight c (p.2+1) ≤
    (c * log (((n+2 : ℕ) : ℝ) + 2)) * (b p.1 * b p.2) := by
  have he := mem_antidiagonal.mp hp
  have h1 := weight_upper hc (by omega : p.1+1 ≤ n+2)
  have h2 := weight_upper hc (by omega : p.2+1 ≤ n+2)
  refine (mul_le_mul h1 h2 (weight_nonneg _ _) (mul_nonneg (sqrt_nonneg _) (pos _).le)).trans ?_
  rw [mul_mul_mul_comm, Real.mul_self_sqrt]
  exact mul_nonneg hc.le (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (n+2)]))

theorem ideal_upper {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n) :
    ideal c n ≤ c * log ((n : ℝ) + 2) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [ideal_shift]
  refine (sum_le_sum fun _ hp ↦ shifted_product_le hc hp).trans ?_
  rw [← mul_sum, convolution, mul_one]

theorem ideal_lower {c : ℝ} (hc : 0 < c) {n m K : ℕ} (hk : 0 < K) (hm : 0 < m)
    (h : (K ^ 2 + 1) * m ≤ n) :
    c * log ((m : ℝ) + 2) * (1 - 4 / (K : ℝ)) ≤ ideal c n := by
  have hl : 0 ≤ log ((m : ℝ) + 2) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have h0 := mul_nonneg hc.le hl
  refine (mul_le_mul_of_nonneg_left (central_mass hk h) h0).trans ?_
  rw [mul_sum, ideal]
  refine sum_le_sum fun p _ ↦ ?_
  split_ifs with hp
  · have hh := mul_le_mul (weight_lower hc hm hp.1) (weight_lower hc hm hp.2)
      (mul_nonneg (sqrt_nonneg _) (pos _).le) (weight_nonneg _ _)
    rwa [mul_mul_mul_comm, Real.mul_self_sqrt h0] at hh
  · rw [mul_zero]
    exact mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _)


theorem ideal_fixed_lower {c : ℝ} (hc : 0 < c) {n K : ℕ}
    (hk : 4 ≤ K) (hn : K^2 + 1 ≤ n) :
    c * (log n - log ((K^2+1 : ℕ) : ℝ)) * (1 - 4 / (K : ℝ)) ≤ ideal c n := by
  let d := K^2+1
  have hd : 0 < d := Nat.succ_pos _
  have hm : 0 < n / d := Nat.div_pos hn hd
  have hu : n ≤ d * (n/d + 2) := by
    rw [mul_add]
    have h := Nat.mod_add_div n d
    have h' := Nat.mod_lt n hd
    omega
  have hu' : (n : ℝ) ≤ (d : ℝ) * (((n/d : ℕ) : ℝ) + 2) := by exact_mod_cast hu
  have hl := log_le_log (show 0 < (n : ℝ) from by exact_mod_cast hd.trans_le hn) hu'
  rw [log_mul (by positivity) (by positivity)] at hl
  have hk' : (4 : ℝ) ≤ K := by exact_mod_cast hk
  have hk'' : 0 < (K : ℝ) := by linarith
  refine le_trans ?_ (ideal_lower hc (by omega : 0 < K) hm (Nat.mul_div_le n d))
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr ((div_le_one hk'').mpr hk'))
  apply mul_le_mul_of_nonneg_left _ hc.le
  change log n - log (d : ℝ) ≤ _
  linarith

theorem log_add_two_ratio :
    Tendsto (fun n : ℕ ↦ log ((n : ℝ) + 2) / log n) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ ↦ log ((n : ℝ) + 2) - log n) atTop (𝓝 0) :=
    (tendsto_log_comp_add_sub_log 2).comp tendsto_natCast_atTop_atTop
  have hh := (h.div_atTop tendsto_log_nat).add_const 1
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [tendsto_log_nat.eventually (eventually_gt_atTop 0)] with n hn
  rw [sub_div, div_self hn.ne', sub_add_cancel]

theorem tendsto_ideal {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ ideal c n / log n) atTop (𝓝 c) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hk : Tendsto (fun K : ℕ ↦ c * (1 - 4 / (K : ℝ))) atTop (𝓝 c) := by
      have h := (((tendsto_const_nhds (x := (4 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_sub 1).const_mul c
      simpa using h
    obtain ⟨K, hk4, hak⟩ :=
      ((eventually_ge_atTop (4 : ℕ)).and (hk.eventually (lt_mem_nhds ha))).exists
    let d : ℕ := K^2+1
    have hh : Tendsto (fun n : ℕ ↦ c * (1 - log d / log n) * (1 - 4 / (K : ℝ)))
        atTop (𝓝 (c * (1 - 4 / (K : ℝ)))) := by
      have h := ((((tendsto_const_nhds (x := log d)).div_atTop
        tendsto_log_nat).const_sub 1).const_mul c).mul_const (1 - 4 / (K : ℝ))
      simpa using h
    filter_upwards [hh.eventually (lt_mem_nhds hak), eventually_ge_atTop d,
      tendsto_log_nat.eventually (eventually_gt_atTop 0)] with n han hn hlog
    refine lt_of_lt_of_le han ?_
    refine le_trans ?_ (div_le_div_of_nonneg_right (ideal_fixed_lower hc hk4 hn) hlog.le)
    change c * (1 - log d / log n) * (1 - 4 / (K : ℝ)) ≤
      c * (log n - log d) * (1 - 4 / (K : ℝ)) / log n
    rw [show 1 - log d / log n = (log n - log d) / log n by
      rw [sub_div, div_self hlog.ne']]
    exact le_of_eq (by ring)
  · intro a ha
    have hh := log_add_two_ratio.const_mul c
    rw [mul_one] at hh
    filter_upwards [hh.eventually (gt_mem_nhds ha), eventually_ge_atTop (2 : ℕ),
      tendsto_log_nat.eventually (eventually_gt_atTop 0)] with n han hn hlog
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right (ideal_upper hc hn) hlog.le) ?_
    rwa [mul_div_assoc]

end Erdos66
end
end

/- Blocks -/
section
/-! The two stages that can contain the larger summand. All intervals
are half-open. Neither the left endpoint nor the change of epoch is excluded. -/


open Finset Filter Real
open scoped Topology Classical
noncomputable section
namespace Erdos66

def conv (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal n, f p.1 * g p.2

def cut (f : ℕ → ℝ) (a b x : ℕ) : ℝ := if a ≤ x ∧ x < b then f x else 0

def memWeight (A : Set ℕ) (x : ℕ) : ℝ := if x ∈ A then 1 else 0

theorem conv_memWeight (A B : Set ℕ) (n : ℕ) :
    conv (memWeight A) (memWeight B) n =
      (((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ B)).card : ℝ) := by
  rw [conv, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_congr rfl fun p _ ↦ ?_
  by_cases ha : p.1 ∈ A <;> by_cases hb : p.2 ∈ B <;> simp [memWeight, ha, hb]

theorem cut_memWeight (A : Set ℕ) (a b : ℕ) :
    cut (memWeight A) a b = memWeight (A ∩ Set.Ico a b) := by
  funext x
  by_cases h : a ≤ x ∧ x < b <;> simp [cut, memWeight, h]

theorem conv_comm (f g : ℕ → ℝ) (n : ℕ) : conv f g n = conv g f n := by
  unfold conv
  rw [← Finset.Nat.sum_antidiagonal_swap]
  exact sum_congr rfl fun p _ ↦ mul_comm _ _

theorem conv_nonneg {f g : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (n : ℕ) :
    0 ≤ conv f g n := sum_nonneg fun p _ ↦ mul_nonneg (hf p.1) (hg p.2)

theorem cut_nonneg {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (a b x : ℕ) : 0 ≤ cut f a b x := by
  unfold cut
  split_ifs
  · exact hf x
  · exact le_rfl

theorem conv_cut_nonneg {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (a b u v n : ℕ) :
    0 ≤ conv (cut f a b) (cut f u v) n :=
  conv_nonneg (cut_nonneg hf a b) (cut_nonneg hf u v) n

theorem cut_split (f : ℕ → ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    cut f a c = cut f a b + cut f b c := by
  funext x
  simp only [cut, Pi.add_apply]
  split_ifs <;> first | omega | simp

theorem conv_add_left (f g h : ℕ → ℝ) (n : ℕ) :
    conv (f + g) h n = conv f h n + conv g h n := by
  simp [conv, add_mul, sum_add_distrib]

theorem conv_add_right (f g h : ℕ → ℝ) (n : ℕ) :
    conv f (g+h) n = conv f g n + conv f h n := by
  simp [conv, mul_add, sum_add_distrib]

theorem conv_cut_total (f : ℕ → ℝ) {n w : ℕ} (hn : n < w) :
    conv f f n = conv (cut f 0 w) (cut f 0 w) n := by
  refine sum_congr rfl fun p hp ↦ ?_
  have h := mem_antidiagonal.mp hp
  simp [cut, show p.1 < w by omega, show p.2 < w by omega]

theorem conv_cut_vanish (f : ℕ → ℝ) {n u : ℕ} (hu : 2*u ≤ n) :
    conv (cut f 0 u) (cut f 0 u) n = 0 := by
  refine sum_eq_zero fun p hp ↦ ?_
  have h := mem_antidiagonal.mp hp
  unfold cut
  split_ifs <;> first | omega | simp

theorem conv_initial_split (f : ℕ → ℝ) {u v : ℕ} (huv : u ≤ v) (n : ℕ) :
    conv (cut f 0 v) (cut f 0 v) n =
    conv (cut f u v) (cut f u v) n + 2 * conv (cut f 0 u) (cut f u v) n +
    conv (cut f 0 u) (cut f 0 u) n := by
  rw [cut_split f (Nat.zero_le u) huv, conv_add_left, conv_add_right, conv_add_right,
    conv_comm (cut f u v) (cut f 0 u)]
  ring

/-- Full ordered decomposition. The two last terms collect all earlier stages. -/
theorem full_tail_identity (f : ℕ → ℝ) {t u v w n : ℕ} (ht : t ≤ u) (hu : u ≤ v)
    (hv : v ≤ n) (hw : n < w) (hhalf : 2*u ≤ n) :
    conv f f n =
      conv (cut f v w) (cut f v w) n +
      2 * conv (cut f u v) (cut f v w) n +
      conv (cut f u v) (cut f u v) n +
      2 * conv (cut f t u) (cut f u v) n +
      2 * conv (cut f 0 u) (cut f v w) n +
      2 * conv (cut f 0 t) (cut f u v) n := by
  rw [conv_cut_total f hw, conv_initial_split f (hv.trans hw.le),
    conv_initial_split f hu, conv_cut_vanish f hhalf]
  have h₁ : conv (cut f 0 v) (cut f v w) n =
      conv (cut f 0 u) (cut f v w) n + conv (cut f u v) (cut f v w) n := by
    rw [cut_split f (Nat.zero_le u) hu, conv_add_left]
  have h₂ : conv (cut f 0 u) (cut f u v) n =
      conv (cut f 0 t) (cut f u v) n + conv (cut f t u) (cut f u v) n := by
    rw [cut_split f (Nat.zero_le t) ht, conv_add_left]
  rw [h₁, h₂]
  ring

end Erdos66
end
end

/- DigitsColumns -/
section
/-! Exact decomposition of an ordered integer convolution into whole
columns, with both orientations of a self convolution retained. -/


open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit

def masked (q : ℕ) (D L : Finset ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  if x % q ∈ D ∧ x / q ∈ L then f x else 0

theorem masked_Ico {q : ℕ} (hq : 0 < q) (D : Finset ℕ) (a b : ℕ) (f : ℕ → ℝ) :
    masked q D (Ico a b) f = cut (fun x ↦ if x % q ∈ D then f x else 0) (q*a) (q*b) := by
  funext x
  have H : x / q ∈ Ico a b ↔ q*a ≤ x ∧ x < q*b := by
    rw [mem_Ico, Nat.le_div_iff_mul_le hq, Nat.div_lt_iff_lt_mul hq,
      Nat.mul_comm a, Nat.mul_comm b]
  by_cases he : x % q ∈ D <;> simp [masked, cut, H, he]

theorem masked_full {q : ℕ} (hq : 0 < q) (a b : ℕ) (f : ℕ → ℝ) :
    masked q (range q) (Ico a b) f = cut f (q*a) (q*b) := by
  rw [masked_Ico hq]
  simp [Nat.mod_lt _ hq]

/-- Right column for a given input from the low positions. -/
def partner (s a : ℕ) (e : Bool) := s - a - e.toNat

theorem partner_eq {s a b : ℕ} {e : Bool} (hb : 0 < b) :
    a + b + e.toNat = s ↔ partner s a e = b := by
  unfold partner
  omega

theorem partner_inc (s a : ℕ) (he : 0 < partner s a true) :
    partner s a false = partner s a true + 1 := by
  simp [partner] at he ⊢
  omega

/-- No loss from targets at the edges of either stage: at most two
left columns have exactly one admissible right partner. -/
theorem one_partner_card (s B D : ℕ) (hB : 0 < B) (L : Finset ℕ) :
    #(L.filter fun a ↦ ¬ (partner s a false ∈ Ico B D ↔ partner s a true ∈ Ico B D)) ≤ 2 := by
  have hsub : (L.filter fun a ↦ ¬ (partner s a false ∈ Ico B D ↔
      partner s a true ∈ Ico B D)) ⊆ {s-B,s-D} := by
    intro a ha
    simp only [mem_filter, mem_Ico, partner, Bool.toNat_false, Bool.toNat_true] at ha
    simp only [mem_insert, mem_singleton]
    omega
  exact (card_le_card hsub).trans card_le_two

theorem self_unique {s a b : ℕ} {e e' : Bool}
    (ha : a + a + e.toNat = s) (hb : b + b + e'.toNat = s) : a = b ∧ e = e' := by
  cases e <;> cases e' <;> simp at ha hb ⊢ <;> omega

theorem columns_disjoint {s a b c d : ℕ} {e : Bool}
    (hab : a+b+e.toNat = s) (hcd : c+d+e.toNat = s)
    (hlt : a < b) (hlt' : c < d) (hne : a ≠ c) :
    a ≠ d ∧ b ≠ c ∧ b ≠ d := by omega

namespace Block

def full (q : ℕ) (hq : 0 < q) : Block where
  q := q
  pos := hq
  left := range q
  right := range q
  left_lt _ h := mem_range.mp h
  right_lt _ h := mem_range.mp h

theorem cyclic_full {q t : ℕ} (hq : 0 < q) (ht : t < q) (h : Bool) :
    (full q hq).cyclic t h = q := by
  rw [cyclic_left_free _ rfl ht]
  exact card_range _

def topPairs (A : Block) (n a b : ℕ) := (A.left ×ˢ A.right).filter
  (fun p ↦ (p.1+A.q*a) + (p.2+A.q*b) = n)

def pairValue (q a b : ℕ) (f g : ℕ → ℝ) (p : ℕ × ℕ) :=
  f (p.1 + q*a) * g (p.2 + q*b)

theorem conv_columns (A : Block) (L R : Finset ℕ) (f g : ℕ → ℝ) (n : ℕ) :
    conv (masked A.q A.left L f) (masked A.q A.right R g) n =
      ∑ a ∈ L, ∑ b ∈ R, ∑ p ∈ A.topPairs n a b, pairValue A.q a b f g p := by
  let S := (antidiagonal n).filter fun p ↦ p.1 % A.q ∈ A.left ∧ p.2 % A.q ∈ A.right
  let W := fun p : ℕ × ℕ ↦ f p.1 * g p.2
  have H : conv (masked A.q A.left L f) (masked A.q A.right R g) n =
      ∑ p ∈ S with Block.highPair A.q p ∈ L ×ˢ R, W p := by
    unfold conv S
    simp only [sum_filter, W, mem_product, highPair, masked]
    refine sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> first | rfl | tauto | simp
  rw [H, ← sum_fiberwise_eq_sum_filter S (L ×ˢ R) (highPair A.q) W, sum_product]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  refine sum_bij' (fun p _ ↦ lowPair A.q p)
    (fun p _ ↦ packPair A.q (p,(a,b))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp, htop⟩ := mem_filter.mp hp
    obtain ⟨hdiag, hlow⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_product.mpr hlow, ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj htop
    simpa only [lowPair, Nat.mod_add_div] using mem_antidiagonal.mp hdiag
  · intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    have h₁ := A.left_lt _ hx
    have h₂ := A.right_lt _ hy
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_antidiagonal.mpr he, ?_⟩, ?_⟩
    · simp only [packPair, pack_mod h₁, pack_mod h₂]
      exact ⟨hx, hy⟩
    · exact (split_packPair h₁ h₂).2
  · intro p hp
    rw [← (mem_filter.mp hp).2]
    exact pack_splitPair _ _
  · intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hp).1
    exact (split_packPair (A.left_lt _ hx) (A.right_lt _ hy)).1
  · intro p hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_filter.mp hp).2
    simp only [pairValue, lowPair, Nat.mod_add_div, W]

def lowCarry (q : ℕ) (p : ℕ × ℕ) := decide (q ≤ p.1 + p.2)

theorem topPairs_filter (A : Block) {t : ℕ} (ht : t < A.q) (s a b : ℕ) (e : Bool) :
    ((A.topPairs (t+A.q*s) a b).filter fun p ↦ lowCarry A.q p = e) =
      if a+b+e.toNat = s then A.pairs t false e else ∅ := by
  ext p
  have H : (p.1 + A.q*a) + (p.2 + A.q*b) = p.1 + p.2 + A.q*(a+b) := by ring
  rw [mem_filter, topPairs, mem_filter, H]
  by_cases hs : p ∈ A.left ×ˢ A.right
  · obtain ⟨hx,hy⟩ := mem_product.mp hs
    have hxy := Nat.add_lt_add (A.left_lt _ hx) (A.right_lt _ hy)
    have he := split_sum (a := a+b) (b := s) (show p.1 + p.2 < 2*A.q by omega) ht e
    unfold lowCarry
    rw [and_assoc, he]
    split <;> simp [pairs, *]
  · split <;> simp [pairs, hs]

def component (A : Block) (t : ℕ) (e : Bool) (a b : ℕ) (f g : ℕ → ℝ) :=
  ∑ p ∈ A.pairs t false e, pairValue A.q a b f g p

theorem conv_carries (A : Block) (L R : Finset ℕ) (f g : ℕ → ℝ) {t : ℕ}
    (ht : t < A.q) (s : ℕ) :
    conv (masked A.q A.left L f) (masked A.q A.right R g) (t+A.q*s) =
      ∑ a ∈ L, ∑ b ∈ R, ∑ e : Bool,
        if a+b+e.toNat = s then A.component t e a b f g else 0 := by
  rw [conv_columns]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [← sum_fiberwise _ (lowCarry A.q)]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [topPairs_filter A ht]
  split <;> simp [component]

def row (A : Block) (R : Finset ℕ) (s t a : ℕ) (f g : ℕ → ℝ) :=
  ∑ e : Bool, if partner s a e ∈ R then A.component t e a (partner s a e) f g else 0

theorem conv_rows (A : Block) (L R : Finset ℕ) (hR : ∀ b ∈ R, 0 < b)
    (f g : ℕ → ℝ) {t : ℕ} (ht : t < A.q) (s : ℕ) :
    conv (masked A.q A.left L f) (masked A.q A.right R g) (t+A.q*s) =
      ∑ a ∈ L, A.row R s t a f g := by
  rw [conv_carries A L R f g ht]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases hb : partner s a e ∈ R
  · rw [sum_eq_single_of_mem _ hb]
    · simp [hb, (partner_eq (hR _ hb)).mpr rfl]
    · intro b hb' hbne
      simp [partner_eq (e := e) (hR _ hb'), Ne.symm hbne]
  · rw [sum_eq_zero, ite_eq_right hb]
    intro b hb'
    have hne : partner s a e ≠ b := fun H ↦ hb (H.symm ▸ hb')
    simp [partner_eq (e := e) (hR _ hb'), hne]

end Block
end Erdos66.Digit
end
end

/- DigitsVariation -/
section
/-! Variation of the ideal weights on adjacent whole columns. -/


open Real
noncomputable section

namespace Erdos66.Digit

def rounded (d x : ℕ) := d * (x / d)

def InColumn (q a x : ℕ) : Prop := q*a ≤ x ∧ x < q*(a+1)

theorem in_column {q x : ℕ} (hx : x < q) (a : ℕ) :
    InColumn q a (x + q*a) := by
  unfold InColumn
  rw [Nat.mul_succ]
  omega

theorem InColumn.round {q a x d : ℕ} (h : InColumn q a x) (hd : d ∣ q) :
    InColumn q a (rounded d x) := by
  have hl : d ∣ q*a := dvd_mul_of_dvd_left hd a
  refine ⟨?_, lt_of_le_of_lt (Nat.mul_div_le _ _) h.2⟩
  unfold rounded
  calc
    q*a = d * (q*a / d) := (Nat.mul_div_cancel' hl).symm
    _ ≤ d * (x / d) := Nat.mul_le_mul_left _ (Nat.div_le_div_right h.1)

theorem InColumn.lower {q a x k : ℕ} (h : InColumn q a x) (hk : k ≤ a) : q*k ≤ x :=
  (Nat.mul_le_mul_left q hk).trans h.1

theorem InColumn.close {q a b x y : ℕ} (hx : InColumn q a x) (hy : InColumn q b y)
    (hab : a ≤ b+1) : x ≤ y + 2*q := by
  have hh := hx.2.trans_le (Nat.mul_le_mul_left q (Nat.succ_le_succ hab))
  rw [Nat.mul_succ, Nat.mul_succ] at hh
  have h := hy.1
  omega

theorem ratio_of_columns {q a b x y k : ℕ} {η : ℝ}
    (hη : 0 ≤ η) (hk : 2 ≤ η*k) (hkb : k ≤ b)
    (hx : InColumn q a x) (hy : InColumn q b y) (hab : a ≤ b+1) :
    (x : ℝ) ≤ (1+η) * y := by
  have hu : (x : ℝ) ≤ y + 2*(q : ℝ) := by exact_mod_cast hx.close hy hab
  have hl : (q : ℝ) * k ≤ (y : ℝ) := by exact_mod_cast hy.lower hkb
  have hc : 2*(q : ℝ) ≤ η*y := calc
    _ ≤ (η*(k : ℝ))*q := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg q)
    _ = η*(q*k : ℝ) := by ring
    _ ≤ η*y := mul_le_mul_of_nonneg_left hl hη
  linarith

theorem log_relative {x y η : ℝ} (hx : 0 ≤ x) (hy : 2 ≤ y)
    (hη : 0 ≤ η) (hxy : x ≤ (1+η) * y) :
    log (x+2) ≤ (1+η) * log (y+2) := by
  have h₂ : 1 ≤ log (y+2) := by
    calc
      1 ≤ log (2*2) := by
        rw [log_mul (by norm_num) (by norm_num)]
        linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
      _ ≤ _ := log_le_log (by norm_num) (by linarith)
  calc
    log (x+2) ≤ log ((1+η)*(y+2)) :=
      log_le_log (by linarith) (by linarith)
    _ = log (1+η) + log (y+2) := log_mul (by linarith) (by linarith)
    _ ≤ _ := by
      linarith [log_le_sub_one_of_pos (by linarith : 0 < 1+η),
        mul_le_mul_of_nonneg_left h₂ hη]

theorem weight_relative {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η)
    {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hxy : (x : ℝ) ≤ (1+η) * y)
    (hyx : (y : ℝ) ≤ (1+η) * x) :
    weight c x ≤ (1+η) * weight c y := by
  have hx' : (2:ℝ) ≤ x := by exact_mod_cast hx
  have hy' : (2:ℝ) ≤ y := by exact_mod_cast hy
  have hlog := log_relative (by linarith) hy' hη hxy
  have hl : 0 ≤ log ((y : ℝ)+2) := log_nonneg (by linarith)
  apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (weight_nonneg _ _))
  rw [weight_sq hc, mul_pow, weight_sq hc, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ c * ((1+η) * log ((y : ℝ)+2)) * (π * ((1+η)*x)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlog hc.le)
        (mul_le_mul_of_nonneg_left hyx pi_pos.le) (by positivity) (by positivity)
    _ = _ := by ring

theorem weight_close {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η)
    {q a b x y k : ℕ} (hq : 0 < q) (hk : 2 ≤ k) (he : 2 ≤ η*k)
    (hka : k ≤ a) (hkb : k ≤ b) (ha : a ≤ b+1) (hb : b ≤ a+1)
    (hx : InColumn q a x) (hy : InColumn q b y) :
    weight c x ≤ (1+η) * weight c y := by
  have hl : 2 ≤ q*k := hk.trans (Nat.le_mul_of_pos_left _ hq)
  exact weight_relative hc hη (hl.trans (hx.lower hka)) (hl.trans (hy.lower hkb))
    (ratio_of_columns hη he hkb hx hy ha) (ratio_of_columns hη he hka hy hx hb)

theorem weight_sq_small {c : ℝ} (hc : 0 < c) {x n d : ℕ}
    (hd : 0 < d) (hlo : d ≤ x) (hhi : x ≤ n) :
    weight c x ^ 2 ≤ c * log ((n : ℝ)+2) / d := by
  have hx := hd.trans_le hlo
  have hlo' : (d : ℝ) ≤ x := by exact_mod_cast hlo
  have hhi' : (x : ℝ) ≤ n := by exact_mod_cast hhi
  have hlog := log_le_log (by positivity : (0:ℝ) < x+2) (show (x:ℝ)+2 ≤ n+2 by linarith)
  have hl : 0 ≤ log ((n : ℝ)+2) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hπ : (1:ℝ) ≤ π := by linarith [two_le_pi]
  rw [weight_sq hc, div_le_div_iff₀ (by positivity) (by positivity)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hlog hc.le)
    (hlo'.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hπ)) (by positivity) (by positivity)

theorem weight_pair_small {c : ℝ} (hc : 0 < c) {x y n q k : ℕ}
    (hq : 0 < q) (hk : 0 < k) (hx : q*k ≤ x) (hy : q*k ≤ y)
    (hxn : x ≤ n) (hyn : y ≤ n) :
    weight c x * weight c y ≤ (c * log ((n : ℝ)+2) / k) / q := by
  have h₁ := weight_sq_small hc (Nat.mul_pos hq hk) hx hxn
  have h₂ := weight_sq_small hc (Nat.mul_pos hq hk) hy hyn
  rw [div_div]
  rw [Nat.cast_mul] at h₁ h₂
  rw [mul_comm (k : ℝ) (q : ℝ)]
  nlinarith [sq_nonneg (weight c x - weight c y)]

end Erdos66.Digit
end
end

/- DigitsStrip -/
section
/-! A row consists of one whole left column and all its admissible right
partners. Compare any two low-support pairs in that row, including pairs
with different outgoing carries. -/


open Finset Real
open scoped Classical
noncomputable section
namespace Erdos66.Digit

abbrev StripPoint := Σ _ : Bool, ℕ × ℕ

def StripPoint.x (q a : ℕ) (p : StripPoint) := p.2.1 + q*a

def StripPoint.y (q s a : ℕ) (p : StripPoint) := p.2.2 + q*partner s a p.1

def rate (c : ℝ) (d x : ℕ) := weight c (rounded d x)

theorem rate_one (c : ℝ) : rate c 1 = weight c := by
  funext x
  simp [rate, rounded]

theorem rate_nonneg (c : ℝ) (d x : ℕ) : 0 ≤ rate c d x := weight_nonneg _ _

namespace Block

def strip (A : Block) (R : Finset ℕ) (s t a : ℕ) : Finset StripPoint :=
  (univ : Finset Bool).sigma fun e ↦
    if partner s a e ∈ R then A.pairs t false e else ∅

variable {A : Block} {R : Finset ℕ} {s t a : ℕ} {p : StripPoint}

theorem mem_strip :
    p ∈ A.strip R s t a ↔ partner s a p.1 ∈ R ∧ p.2 ∈ A.pairs t false p.1 := by
  rw [strip, mem_sigma]
  split <;> simp [*]

theorem strip_x (hp : p ∈ A.strip R s t a) :
    InColumn A.q a (p.x A.q a) :=
  in_column (A.left_lt _ (mem_pairs.mp (mem_strip.mp hp).2).1.1) _

theorem strip_y (hp : p ∈ A.strip R s t a) :
    InColumn A.q (partner s a p.1) (p.y A.q s a) :=
  in_column (A.right_lt _ (mem_pairs.mp (mem_strip.mp hp).2).1.2) _

theorem strip_sum (hR : ∀ b ∈ R, 0 < b) (hp : p ∈ A.strip R s t a) :
    p.x A.q a + p.y A.q s a = t + A.q * s := by
  obtain ⟨h₁, h₂⟩ := mem_strip.mp hp
  have h₃ := (mem_pairs.mp h₂).2
  simp only [Bool.toNat_false, Nat.add_zero] at h₃
  have h₄ := (partner_eq (e := p.1) (hR _ h₁)).mpr (show partner s a p.1 = _ by rfl)
  calc
    _ = p.2.1 + p.2.2 + A.q * (a + partner s a p.1) := by
      unfold StripPoint.x StripPoint.y
      ring
    _ = t + A.q * (a + partner s a p.1 + p.1.toNat) := by rw [h₃]; ring
    _ = _ := by rw [h₄]

theorem row_eq_sum (A : Block) (R : Finset ℕ) (s t a : ℕ) (f g : ℕ → ℝ) :
    A.row R s t a f g =
      ∑ p ∈ A.strip R s t a, f (p.x A.q a) * g (p.y A.q s a) := by
  rw [strip, sum_sigma]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases h : partner s a e ∈ R
  · simp only [h, ↓reduceIte]
    rfl
  · simp [h]

theorem row_nonneg (A : Block) (R : Finset ℕ) (s t a : ℕ) {f g : ℕ → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    0 ≤ A.row R s t a f g := by
  rw [row_eq_sum]
  exact sum_nonneg fun _ _ ↦ mul_nonneg (hf _) (hg _)

theorem row_div (A : Block) (R : Finset ℕ) (s t a : ℕ) (f g : ℕ → ℝ) (ρ σ : ℝ) :
    A.row R s t a (fun x ↦ f x / ρ) (fun y ↦ g y / σ) =
      A.row R s t a f g / (ρ*σ) := by
  rw [row_eq_sum, row_eq_sum, sum_div]
  exact sum_congr rfl fun _ _ ↦ div_mul_div_comm _ _ _ _

theorem card_strip_le (A : Block) (R : Finset ℕ) (s t a : ℕ) :
    #(A.strip R s t a) ≤ A.cyclic t false := by
  rw [strip, card_sigma]
  refine sum_le_sum fun e _ ↦ ?_
  split <;> simp

theorem card_strip (A : Block) (t : ℕ) (hp : ∀ e, partner s a e ∈ R) :
    #(A.strip R s t a) = A.cyclic t false := by
  rw [strip, card_sigma]
  simp only [hp, ↓reduceIte, cyclic]

theorem row_empty (A : Block) (t : ℕ) (f g : ℕ → ℝ)
    (hp : ∀ e, partner s a e ∉ R) :
    A.row R s t a f g = 0 := by
  simp [row, hp]

theorem row_small {k d d' : ℕ} {c : ℝ}
    (hc : 0 < c) (hk : 0 < k) (hka : k ≤ a) (hR : ∀ b ∈ R, k ≤ b)
    (hd : d ∣ A.q) (hd' : d' ∣ A.q) (s t : ℕ) :
    A.row R s t a (rate c d) (rate c d') ≤
      (A.cyclic t false : ℝ) * ((c * log (((t + A.q * s : ℕ) : ℝ)+2) / k) / A.q) := by
  have hl : 0 ≤ log (((t + A.q * s : ℕ) : ℝ)+2) :=
    log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (t + A.q*s)])
  rw [row_eq_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (A.card_strip_le R s t a))
    (by positivity))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp ↦ ?_
  have hkn := hR _ (mem_strip.mp hp).1
  have hsum := strip_sum (fun b hb ↦ hk.trans_le (hR b hb)) hp
  have hx := (strip_x hp).round hd
  have hy := (strip_y hp).round hd'
  exact weight_pair_small hc A.pos hk (hx.lower hka) (hy.lower hkn)
    ((Nat.mul_div_le _ _).trans (by omega)) ((Nat.mul_div_le _ _).trans (by omega))

theorem row_compare {B : Block} (hAB : A.q = B.q) {k d d' r r' : ℕ} {c η : ℝ}
    (hc : 0 < c) (hk : 2 ≤ k) (hη : 0 ≤ η) (he : 2 ≤ η*k)
    (hka : k ≤ a) (hR : ∀ b ∈ R, k ≤ b)
    (hd : d ∣ A.q) (hd' : d' ∣ A.q) (hr : r ∣ B.q) (hr' : r' ∣ B.q) (s t : ℕ) :
    (#(B.strip R s t a) : ℝ) * A.row R s t a (rate c d) (rate c d') ≤
      (#(A.strip R s t a) : ℝ) * ((1+η)^2 * B.row R s t a (rate c r) (rate c r')) := by
  rw [row_eq_sum, row_eq_sum, mul_sum, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp ↦ ?_
  rw [← nsmul_eq_mul, ← sum_const, mul_sum]
  refine sum_le_sum fun z hz ↦ ?_
  have hxa := (strip_x hp).round hd
  have hya := (strip_y hp).round hd'
  have hxb := (strip_x hz).round hr
  have hyb := (strip_y hz).round hr'
  rw [hAB] at hxa hya ⊢
  have h₁ := weight_close hc hη B.pos hk he hka hka (Nat.le_succ _) (Nat.le_succ _) hxa hxb
  have h₂ := weight_close hc hη B.pos hk he (hR _ (mem_strip.mp hp).1)
    (hR _ (mem_strip.mp hz).1)
    (by unfold partner; have hp' := bit_bound p.1; have hz' := bit_bound z.1; omega)
    (by unfold partner; have hp' := bit_bound p.1; have hz' := bit_bound z.1; omega) hya hyb
  exact (mul_le_mul h₁ h₂ (weight_nonneg _ _)
    (mul_nonneg (by linarith) (weight_nonneg _ _))).trans_eq
    (by unfold rate; ring)

end Block
end Erdos66.Digit
end
end

/- DigitsMean -/
section
/-! Whole-row comparison at a change of scale. No flatness is needed for
a single output carry. The error is a relative error on complete rows
plus at most two endpoint rows. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

def sample (c : ℝ) (d : ℕ) (ρ : ℝ) (x : ℕ) := rate c d x / ρ

theorem sample_nonneg (c : ℝ) (d : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ℕ) :
    0 ≤ sample c d ρ x := div_nonneg (rate_nonneg _ _ _) hρ

def relError (l u η : ℝ) := u * (1+η)^2 - l

theorem relError_nonneg {l u η : ℝ} (hl : l ≤ 1) (hu : 1 ≤ u) (hη : 0 ≤ η) :
    0 ≤ relError l u η :=
  sub_nonneg.mpr (hl.trans (one_le_mul_of_one_le_of_one_le hu (one_le_pow₀ (by linarith))))

def cap (c u : ℝ) (k n : ℕ) := u * (c * log ((n:ℝ)+2) / k)

theorem cap_nonneg {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (k n : ℕ) :
    0 ≤ cap c u k n := by
  have hl : 0 ≤ log ((n:ℝ)+2) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  unfold cap
  positivity

theorem row_algebra {l u η I S q D C : ℝ}
    (hl : l ≤ 1) (hu : 1 ≤ u) (hη : 0 ≤ η)
    (hI : 0 ≤ I) (hq : 0 < q) (hD : 0 < D)
    (hC : l * (q*D) ≤ C ∧ C ≤ u * (q*D))
    (h₁ : q*S ≤ C*((1+η)^2 * I)) (h₂ : C*I ≤ q*((1+η)^2 * S)) :
    |S/D - I| ≤ relError l u η * I := by
  let R := (1+η)^2
  have hR : 1 ≤ R := one_le_pow₀ (by linarith)
  have h' : 0 ≤ R := by linarith
  have hU : R ≤ u*R := le_mul_of_one_le_left h' hu
  have h₃ : S/D ≤ u*R*I := by
    apply (div_le_iff₀ hD).mpr
    apply (mul_le_mul_iff_right₀ hq).mp
    exact (h₁.trans (mul_le_mul_of_nonneg_right hC.2 (mul_nonneg h' hI))).trans_eq (by
      unfold R
      ring)
  have h₄ : l*I ≤ R*(S/D) := by
    rw [← mul_div_assoc, le_div_iff₀ hD]
    apply (mul_le_mul_iff_right₀ hq).mp
    exact le_trans (le_of_eq (show q*(l*I*D) = l*(q*D)*I by ring))
      ((mul_le_mul_of_nonneg_right hC.1 hI).trans h₂)
  change |S/D - I| ≤ (u*R-l)*I
  apply abs_le.mpr
  constructor
  · have hD' := mul_nonneg (sub_nonneg.mpr (hl.trans (hR.trans hU))) hI
    by_cases h : I ≤ S/D
    · linarith
    · have h₅ := mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr (le_of_not_ge h))
      have h₆ := mul_le_mul_of_nonneg_right hU hI
      linarith
  · linarith [mul_le_mul_of_nonneg_right hl hI]

namespace Block

/-- Lower and upper relative bounds for every cyclic total, with the
two stage densities factored out. -/
structure Flat (A : Block) (ρ σ l u : ℝ) : Prop where
  left_pos : 0 < ρ
  right_pos : 0 < σ
  mean_eq : A.mean = A.q * (ρ*σ)
  lower : l ≤ 1
  upper : 1 ≤ u
  estimate : ∀ t < A.q, l*A.mean ≤ (A.cyclic t false : ℝ) ∧ (A.cyclic t false : ℝ) ≤ u*A.mean

variable {A : Block} {R : Finset ℕ} {a s t k d d' : ℕ} {c ρ σ l u η : ℝ}

theorem full_flat (q : ℕ) (hq : 0 < q) : (full q hq).Flat 1 1 1 1 where
  left_pos := one_pos
  right_pos := one_pos
  lower := le_rfl
  upper := le_rfl
  mean_eq := by
    have H := (full q hq).free_flat (Or.inl rfl) (show 0 < (full q hq).q from hq) false
    rw [← H, cyclic_full hq hq]
    simp [full]
  estimate t ht := by
    have H := (full q hq).free_flat (Or.inl rfl) ht false
    rw [H, one_mul]
    exact ⟨le_rfl, le_rfl⟩

theorem Flat.row_upper (hA : A.Flat ρ σ l u) (hc : 0 < c)
    (hk : 0 < k) (hka : k ≤ a) (hR : ∀ b ∈ R, k ≤ b)
    (hd : d ∣ A.q) (hd' : d' ∣ A.q) (s : ℕ) (ht : t < A.q) :
    A.row R s t a (sample c d ρ) (sample c d' σ) ≤ cap c u k (t+A.q*s) := by
  have hD := mul_pos hA.left_pos hA.right_pos
  have hq : (0:ℝ) < A.q := by exact_mod_cast A.pos
  have hlog : 0 ≤ log (((t+A.q*s : ℕ):ℝ)+2) :=
    log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (t+A.q*s)])
  unfold sample
  rw [row_div]
  apply (div_le_iff₀ hD).mpr
  refine (row_small hc hk hka hR hd hd' s t).trans ?_
  refine (mul_le_mul_of_nonneg_right (hA.estimate t ht).2 (by positivity)).trans_eq ?_
  rw [hA.mean_eq]
  unfold cap
  field_simp

theorem Flat.two_partners (hA : A.Flat ρ σ l u) (hc : 0 < c)
    (hk : 2 ≤ k) (hη : 0 ≤ η) (he : 2 ≤ η*k) (hka : k ≤ a)
    (hR : ∀ b ∈ R, k ≤ b) (hd : d ∣ A.q) (hd' : d' ∣ A.q)
    (ht : t < A.q) (hp : ∀ e, partner s a e ∈ R) :
    |A.row R s t a (sample c d ρ) (sample c d' σ) -
        (full A.q A.pos).row R s t a (weight c) (weight c)| ≤
      relError l u η * (full A.q A.pos).row R s t a (weight c) (weight c) := by
  let F := full A.q A.pos
  have hl : (1:ℕ) ∣ F.q := one_dvd _
  have H₁ := row_compare (A := A) (B := F) rfl hc hk hη he hka hR hd hd' hl hl s t
  have H₂ := row_compare (A := F) (B := A) rfl hc hk hη he hka hR hl hl hd hd' s t
  have hF : #(F.strip R s t a) = A.q := (F.card_strip t hp).trans (cyclic_full _ ht false)
  rw [hF, A.card_strip t hp, rate_one] at H₁ H₂
  have hC := hA.estimate t ht
  rw [hA.mean_eq] at hC
  unfold sample
  rw [row_div]
  exact row_algebra hA.lower hA.upper hη
    (F.row_nonneg R s t a (weight_nonneg c) (weight_nonneg c))
    (by exact_mod_cast A.pos) (mul_pos hA.left_pos hA.right_pos) hC H₁ H₂

theorem Flat.row_error (hA : A.Flat ρ σ l u) (hc : 0 < c)
    (hk : 2 ≤ k) (hη : 0 ≤ η) (he : 2 ≤ η*k) (hka : k ≤ a)
    (hR : ∀ b ∈ R, k ≤ b) (hd : d ∣ A.q) (hd' : d' ∣ A.q)
    (s : ℕ) (ht : t < A.q) :
    |A.row R s t a (sample c d ρ) (sample c d' σ) -
        (full A.q A.pos).row R s t a (weight c) (weight c)| ≤
      relError l u η * (full A.q A.pos).row R s t a (weight c) (weight c) +
      if ¬(partner s a false ∈ R ↔ partner s a true ∈ R) then cap c u k (t+A.q*s) else 0 := by
  let F := full A.q A.pos
  have hpos := F.row_nonneg R s t a (weight_nonneg c) (weight_nonneg c)
  have hu : 0 ≤ relError l u η := relError_nonneg hA.lower hA.upper hη
  by_cases hh : partner s a false ∈ R ↔ partner s a true ∈ R
  · rw [ite_eq_right (not_not.mpr hh), add_zero]
    by_cases hf : partner s a false ∈ R
    · exact hA.two_partners hc hk hη he hka hR hd hd' ht (by
        rintro (_ | _)
        · exact hf
        · exact hh.mp hf)
    · have hnone : ∀ e, partner s a e ∉ R := by
        rintro (_ | _)
        · exact hf
        · exact fun h ↦ hf (hh.mpr h)
      simp only [row_empty _ _ _ _ hnone, sub_self, abs_zero, mul_zero, le_refl]
  · rw [ite_eq_left hh]
    apply le_add_of_nonneg_of_le (mul_nonneg hu hpos)
    have hpos' := A.row_nonneg R s t a (sample_nonneg c d hA.left_pos.le)
      (sample_nonneg c d' hA.right_pos.le)
    have hk' : 0 < k := by omega
    have h₁ := hA.row_upper hc hk' hka hR hd hd' s ht
    have h₂ := (full_flat A.q A.pos).row_upper hc hk' hka hR (one_dvd _) (one_dvd _) s ht
    have hs : sample c 1 1 = weight c := by
      funext x
      simp [sample, rate, rounded]
    rw [hs] at h₂
    have hcmp : cap c 1 k (t+A.q*s) ≤ cap c u k (t+A.q*s) := by
      have hbase := cap_nonneg hc.le (show (0:ℝ) ≤ 1 by norm_num) k (t+A.q*s)
      unfold cap at hbase ⊢
      rw [one_mul] at hbase
      exact mul_le_mul_of_nonneg_right hA.upper hbase
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hpos).trans h₁,
      (sub_le_self _ hpos').trans (h₂.trans hcmp)⟩

end Block
end Erdos66.Digit
end
end

/- DigitsConvolution -/
section
/-! Uniform finite mean estimate for all target integers. Neither a
discontinuity in the support nor an exceptionally unbalanced carry split
requires deleting any target. -/


open Real Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit

theorem ideal_upper_all {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ideal c n ≤ c * log ((n : ℝ)+2) := by
  by_cases hn : 2 ≤ n
  · exact ideal_upper hc hn
  · have h : ideal c n = 0 := by
      refine sum_eq_zero fun p hp ↦ ?_
      have hs := mem_antidiagonal.mp hp
      have hz : p.1 = 0 ∨ p.2 = 0 := by omega
      rcases hz with h | h <;> simp [h]
    rw [h]
    exact mul_nonneg hc.le (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))

theorem ideal_masked_upper {c : ℝ} (hc : 0 < c) (q : ℕ) (L R : Finset ℕ) (n : ℕ) :
    conv (masked q (range q) L (weight c)) (masked q (range q) R (weight c)) n ≤
      c * log ((n : ℝ)+2) := by
  refine le_trans ?_ (ideal_upper_all hc n)
  refine sum_le_sum fun p _ ↦ ?_
  unfold masked
  split_ifs <;> simp [mul_nonneg (weight_nonneg c p.1) (weight_nonneg c p.2)]

namespace Block

variable {A : Block} {k d d' a b i j : ℕ} {c ρ σ l u η : ℝ}

theorem Flat.conv_error (hA : A.Flat ρ σ l u) (hc : 0 < c) (hk : 2 ≤ k)
    (hη : 0 ≤ η) (he : 2 ≤ η*k) (hka : k ≤ a) (hki : k ≤ i)
    (hd : d ∣ A.q) (hd' : d' ∣ A.q) (n : ℕ) :
    |conv (masked A.q A.left (Ico a b) (sample c d ρ))
        (masked A.q A.right (Ico i j) (sample c d' σ)) n -
      conv (masked A.q (range A.q) (Ico a b) (weight c))
        (masked A.q (range A.q) (Ico i j) (weight c)) n| ≤
      (relError l u η + 2*u/k) * (c * log ((n:ℝ)+2)) := by
  let L := Ico a b
  let R := Ico i j
  let F := full A.q A.pos
  let s := n/A.q
  let t := n % A.q
  let P := fun x ↦ ¬(partner s x false ∈ R ↔ partner s x true ∈ R)
  let S := fun x ↦ A.row R s t x (sample c d ρ) (sample c d' σ)
  let I := fun x ↦ F.row R s t x (weight c) (weight c)
  have hR : ∀ y ∈ R, k ≤ y := fun _ hy ↦ hki.trans (mem_Ico.mp hy).1
  have hR' : ∀ y ∈ R, 0 < y := fun y hy ↦ (by omega : 0 < k).trans_le (hR y hy)
  have hn : t+A.q*s = n := Nat.mod_add_div _ _
  have ht : t < A.q := Nat.mod_lt _ A.pos
  have hS := A.conv_rows L R hR' (sample c d ρ) (sample c d' σ) ht s
  have hI := F.conv_rows L R hR' (weight c) (weight c) ht s
  change conv (masked A.q (range A.q) L (weight c)) (masked A.q (range A.q) R (weight c))
    (t+A.q*s) = ∑ x ∈ L, I x at hI
  rw [hn] at hS hI
  have hsum : (∑ x ∈ L, I x) ≤ c * log ((n:ℝ)+2) := hI.ge.trans (ideal_masked_upper hc _ _ _ _)
  have heps := relError_nonneg hA.lower hA.upper hη
  have hP : #(L.filter P) ≤ 2 := one_partner_card s i j (by omega) L
  have hpos : 0 ≤ cap c u k n := cap_nonneg hc.le (by linarith [hA.upper]) k n
  have hrow (x : ℕ) (hx : x ∈ L) :
      |S x - I x| ≤ relError l u η * I x + (if P x then cap c u k n else 0) := by
    have H := hA.row_error hc hk hη he (hka.trans (mem_Ico.mp hx).1) hR hd hd' s ht
    rw [hn] at H
    exact H
  rw [hS, hI, ← sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ L, |S x - I x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ L, (relError l u η * I x + (if P x then cap c u k n else 0)) :=
      sum_le_sum hrow
    _ = relError l u η * (∑ x ∈ L, I x) + (#(L.filter P) : ℝ) * cap c u k n := by
      rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ relError l u η * (c * log ((n:ℝ)+2)) + 2 * cap c u k n := add_le_add (mul_le_mul_of_nonneg_left hsum heps)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hP) hpos)
    _ = _ := by unfold cap; ring

/-- As in the manuscript d and d' are the two stage
rounding periods, both dividing the common cut A.q. -/
theorem Flat.cut_error (hA : A.Flat ρ σ l u) (hc : 0 < c) (hk : 2 ≤ k)
    (hη : 0 ≤ η) (he : 2 ≤ η*k) (hka : k ≤ a) (hki : k ≤ i)
    (hd : d ∣ A.q) (hd' : d' ∣ A.q) (n : ℕ) :
    |conv (cut (fun x ↦ if x % A.q ∈ A.left then sample c d ρ x else 0) (A.q*a) (A.q*b))
        (cut (fun y ↦ if y % A.q ∈ A.right then sample c d' σ y else 0) (A.q*i) (A.q*j)) n -
      conv (cut (weight c) (A.q*a) (A.q*b)) (cut (weight c) (A.q*i) (A.q*j)) n| ≤
      (relError l u η + 2*u/k) * (c * log ((n:ℝ)+2)) := by
  have H := hA.conv_error (b := b) (j := j) hc hk hη he hka hki hd hd' n
  rw [masked_full A.pos, masked_full A.pos, masked_Ico A.pos, masked_Ico A.pos] at H
  exact H

end Block

namespace Labeled

variable {α β : Type*} [Fintype α] [Fintype β]

theorem Profile.flatBlock {A : Labeled α β} {ε ρ σ : ℝ} {m r : ℕ} (ha : A.Profile ε m r)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hmean : A.mean = A.q * (ρ*σ)) :
    A.toBlock.Flat ρ σ ((1-ε)^m) ((1+ε)^m) where
  left_pos := hρ
  right_pos := hσ
  mean_eq := hmean
  lower := pow_le_one₀ (sub_nonneg.mpr hε') (by linarith)
  upper := one_le_pow₀ (by linarith)
  estimate t ht := ha.flat t ht false

omit [Fintype α] [Fintype β] in
theorem densities (A : Labeled α β) :
    A.mean = A.q * (((#A.left : ℝ) / A.q) * ((#A.right : ℝ) / A.q)) := by
  have hq : (A.q : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast A.pos)
  unfold Block.mean
  field_simp

end Labeled
end Erdos66.Digit
end
end

/- GraphBasic -/
section
/-! Finite probability spaces and the weighted subset estimate used in §§6–7. -/


open Finset
open scoped Classical

noncomputable section

namespace Erdos66

variable {α V Ω : Type*}

/-- Sum over incidences in the two orders. -/
theorem incidence_sum {S : Finset V} {G : Finset (Finset V)}
    (hG : ∀ e ∈ G, e ⊆ S) (f : Finset V → ℝ) :
    (∑ v ∈ S, ∑ e ∈ G with v ∈ e, f e) =
      ∑ e ∈ G, (e.card : ℝ) * f e := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e he ↦ ?_
  rw [← sum_filter]
  have h : S.filter (· ∈ e) = e := by
    ext x
    exact mem_filter.trans ⟨And.right, fun hx ↦ ⟨hG e he hx, hx⟩⟩
  rw [h, sum_const, nsmul_eq_mul]

/-- The elementary symmetric sum of order k is at most the kth power sum
of all ordered words divided by the number of permutations. -/
theorem sum_prod_powersetCard_le (S : Finset α) (p : α → ℝ)
    (hp : ∀ v ∈ S, 0 ≤ p v) (k : ℕ) :
    (∑ e ∈ S.powersetCard k, ∏ v ∈ e, p v) ≤
      (∑ v ∈ S, p v) ^ k / (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((k : ℝ) + 1) * (∑ e ∈ S.powersetCard (k+1), ∏ v ∈ e, p v) ≤
        (∑ v ∈ S, p v) * ∑ e ∈ S.powersetCard k, ∏ v ∈ e, p v := by
      calc
        _ = ∑ e ∈ S.powersetCard (k+1), (e.card : ℝ) * ∏ v ∈ e, p v := by
          rw [mul_sum]
          exact sum_congr rfl fun e he ↦ by rw [(mem_powersetCard.mp he).2, Nat.cast_add,
            Nat.cast_one]
        _ = ∑ v ∈ S, ∑ e ∈ S.powersetCard (k+1) with v ∈ e, ∏ u ∈ e, p u :=
          (incidence_sum (fun _ he ↦ (mem_powersetCard.mp he).1) _).symm
        _ ≤ _ := by
          rw [sum_mul]
          refine sum_le_sum fun v hv ↦ ?_
          rw [mul_sum]
          refine sum_le_sum_of_injOn (fun e : Finset α ↦ e.erase v) ?_ ?_ ?_ ?_
          · intro e he e' he' heq
            have hve := (mem_filter.mp he).2
            have hve' := (mem_filter.mp he').2
            change e.erase v = e'.erase v at heq
            rw [← insert_erase hve, ← insert_erase hve', heq]
          · refine image_subset_iff.mpr fun e he ↦ ?_
            obtain ⟨heS, hv'⟩ := mem_filter.mp he
            obtain ⟨hs, hc⟩ := mem_powersetCard.mp heS
            exact mem_powersetCard.mpr ⟨(erase_subset _ _).trans hs, by
              rw [card_erase_of_mem hv', hc, Nat.add_sub_cancel]⟩
          · intro e he
            exact (mul_prod_erase e p (mem_filter.mp he).2).symm.le
          · intro e he _
            exact mul_nonneg (hp _ hv) (prod_nonneg fun u hu ↦ hp _ ((mem_powersetCard.mp he).1 hu))
    have hb := hstep.trans (mul_le_mul_of_nonneg_left ih (sum_nonneg hp))
    rw [← mul_div_assoc, ← pow_succ'] at hb
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_mul_eq_div_div_swap]
    exact (le_div_iff₀' (by positivity : (0 : ℝ) < ↑k + 1)).mpr hb

/-- The total weight of outcomes in an event. -/
def eventMass (s : Finset Ω) (w : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  ∑ ω ∈ s with E ω, w ω

theorem eventMass_mono {s : Finset Ω} {w : Ω → ℝ} (hw : ∀ ω ∈ s, 0 ≤ w ω)
    {E F : Ω → Prop} (h : ∀ ω ∈ s, E ω → F ω) :
    eventMass s w E ≤ eventMass s w F := by
  unfold eventMass
  exact sum_le_sum_of_subset_of_nonneg
    (monotone_filter_right _ h) fun ω hω _ ↦ hw ω (mem_filter.mp hω).1

theorem eventMass_union_bound {s : Finset Ω} {w : Ω → ℝ} (hw : ∀ ω ∈ s, 0 ≤ w ω)
    (T : Finset α) (E : α → Ω → Prop) :
    eventMass s w (fun ω ↦ ∃ i ∈ T, E i ω) ≤ ∑ i ∈ T, eventMass s w (E i) := by
  unfold eventMass
  simp only [sum_filter]
  rw [sum_comm (s := T)]
  refine sum_le_sum fun ω hω ↦ ?_
  have h0 : ∀ i ∈ T, 0 ≤ if E i ω then w ω else 0 := by
    intro i _
    split_ifs
    · exact hw ω hω
    · exact le_rfl
  split_ifs with h
  · obtain ⟨i, hi, hi'⟩ := h
    simpa only [hi', ↓reduceIte] using single_le_sum h0 hi
  · exact sum_nonneg h0

theorem eventMass_or {s : Finset Ω} {w : Ω → ℝ} (hw : ∀ ω ∈ s, 0 ≤ w ω)
    (E F : Ω → Prop) :
    eventMass s w (fun ω ↦ E ω ∨ F ω) ≤ eventMass s w E + eventMass s w F := by
  unfold eventMass
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun ω hω ↦ ?_
  have h := hw ω hω
  by_cases hE : E ω <;> by_cases hF : F ω <;> simp [hE, hF, h]

/-- Independence is only needed for simultaneous inclusions on the finite carrier U. -/
structure SelectionLaw (s : Finset Ω) (w : Ω → ℝ) (chosen : Ω → Finset V)
    (U : Finset V) (p : V → ℝ) : Prop where
  nonneg : ∀ ω ∈ s, 0 ≤ w ω
  prob_nonneg : ∀ v ∈ U, 0 ≤ p v
  joint : ∀ T ⊆ U, (∑ ω ∈ s with T ⊆ chosen ω, w ω) = ∏ v ∈ T, p v

end Erdos66
end
end

/- GraphMatching -/
section
/-! The matching and star obstructions in the edge tests of §6. -/


open Finset
open scoped Classical

noncomputable section

namespace Erdos66

variable {V Ω : Type*}

/-- Distinct edges are distinct two-element subsets. -/
structure TwoGraph (G : Finset (Finset V)) (U : Finset V) : Prop where
  contained : ∀ e ∈ G, e ⊆ U
  pair : ∀ e ∈ G, e.card = 2

def presentEdges (G : Finset (Finset V)) (C : Finset V) : Finset (Finset V) :=
  G.filter (· ⊆ C)

def incidentEdges (G : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  G.filter (v ∈ ·)

def graphMean (G : Finset (Finset V)) (p : V → ℝ) : ℝ :=
  ∑ e ∈ G, ∏ v ∈ e, p v

def neighborMass (G : Finset (Finset V)) (p : V → ℝ) (v : V) : ℝ :=
  ∑ e ∈ incidentEdges G v, ∏ u ∈ e.erase v, p u

def HasMatching (G : Finset (Finset V)) (t : ℕ) : Prop :=
  ∃ M ∈ G.powersetCard t, Set.PairwiseDisjoint (M : Set (Finset V)) id

def HasStar (G : Finset (Finset V)) (U : Finset V) (t : ℕ) : Prop :=
  ∃ v ∈ U, t ≤ (incidentEdges G v).card

variable {s : Finset Ω} {w : Ω → ℝ} {chosen : Ω → Finset V}
    {U : Finset V} {p : V → ℝ} {G : Finset (Finset V)}

theorem SelectionLaw.mass_subset (law : SelectionLaw s w chosen U p) {T : Finset V}
    (ht : T ⊆ U) :
    eventMass s w (fun ω ↦ T ⊆ chosen ω) = ∏ v ∈ T, p v := by
  unfold eventMass
  rw [← law.joint _ ht]
  exact sum_congr (filter_congr_decidable s (fun ω ↦ T ⊆ chosen ω) _) (fun _ _ ↦ rfl)

theorem TwoGraph.subgraph (h : TwoGraph G U) {G' : Finset (Finset V)} (h' : G' ⊆ G) :
    TwoGraph G' U :=
  ⟨fun e he ↦ h.contained e (h' he), fun e he ↦ h.pair e (h' he)⟩

theorem TwoGraph.present (h : TwoGraph G U) (C : Finset V) : TwoGraph (presentEdges G C) U :=
  h.subgraph (filter_subset _ _)

theorem TwoGraph.incident_disjoint (h : TwoGraph G U) {v : V} {e f : Finset V}
    (he : e ∈ incidentEdges G v) (hf : f ∈ incidentEdges G v) (hne : e ≠ f) :
    Disjoint (e.erase v) (f.erase v) := by
  obtain ⟨heG, hve⟩ := mem_filter.mp he
  obtain ⟨hfG, hvf⟩ := mem_filter.mp hf
  obtain ⟨x, hx⟩ := card_eq_one.mp
    (show (e.erase v).card = 1 by rw [card_erase_of_mem hve, h.pair e heG])
  obtain ⟨y, hy⟩ := card_eq_one.mp
    (show (f.erase v).card = 1 by rw [card_erase_of_mem hvf, h.pair f hfG])
  have hxy : x ≠ y := by
    intro eq
    apply hne
    rw [← insert_erase hve, ← insert_erase hvf, hx, hy, eq]
  rw [hx, hy]
  simpa using hxy

theorem TwoGraph.incidence_identity (h : TwoGraph G U) (p : V → ℝ) :
    (∑ v ∈ U, p v * neighborMass G p v) = 2 * graphMean G p := by
  calc
    _ = ∑ v ∈ U, ∑ e ∈ G with v ∈ e, ∏ x ∈ e, p x := by
      refine sum_congr rfl fun v _ ↦ ?_
      unfold neighborMass incidentEdges
      rw [mul_sum]
      exact sum_congr rfl fun e he ↦ mul_prod_erase e p (mem_filter.mp he).2
    _ = _ := by
      rw [incidence_sum h.contained, graphMean, mul_sum]
      refine sum_congr rfl fun e he ↦ ?_
      rw [h.pair e he, Nat.cast_ofNat]

/-- Endpoints of a maximum matching meet every edge. -/
theorem TwoGraph.matching_cover (h : TwoGraph G U) :
    ∃ M ⊆ G, Set.PairwiseDisjoint (M : Set (Finset V)) id ∧
      G ⊆ (M.biUnion id).biUnion (incidentEdges G) := by
  let A := G.powerset.filter (fun M : Finset (Finset V) ↦ Set.PairwiseDisjoint (M : Set (Finset V)) id)
  have h0 : ∅ ∈ A := by simp [A]
  obtain ⟨M, hM, hmax⟩ := exists_max_image A card ⟨∅, h0⟩
  obtain ⟨hsub, hdis⟩ := mem_filter.mp hM
  have hMG := mem_powerset.mp hsub
  refine ⟨M, hMG, hdis, ?_⟩
  intro e he
  have hc : ¬Disjoint e (M.biUnion id) := by
    intro hd
    have hem : e ∉ M := by
      intro hem'
      have hpos : 0 < e.card := by rw [h.pair e he]; decide
      obtain ⟨v, hv⟩ := card_pos.mp hpos
      exact disjoint_left.mp hd hv (mem_biUnion.mpr ⟨e, hem', hv⟩)
    have hin : insert e M ∈ A := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he hMG), ?_⟩
      rw [coe_insert]
      exact hdis.insert fun j hj _ => (disjoint_biUnion_right _ _ _).mp hd j hj
    have hle := hmax (insert e M) hin
    rw [card_insert_of_notMem hem] at hle
    exact Nat.not_succ_le_self _ hle
  obtain ⟨v, hv, hvM⟩ := not_disjoint_iff.mp hc
  exact mem_biUnion.mpr ⟨v, hvM, mem_filter.mpr ⟨he, hv⟩⟩

theorem TwoGraph.few_edges (h : TwoGraph G U) {t : ℕ} (ht : 0 < t)
    (hm : ¬HasMatching G t) (hs : ¬HasStar G U t) :
    G.card < 2 * t ^ 2 := by
  obtain ⟨M, hMG, hdis, hcov⟩ := h.matching_cover
  have hmt : M.card < t := by
    by_contra! hle
    obtain ⟨N, hN⟩ := powersetCard_nonempty.mpr hle
    obtain ⟨hn, hc⟩ := mem_powersetCard.mp hN
    exact hm ⟨N, mem_powersetCard.mpr ⟨hn.trans hMG, hc⟩,
      fun _ he _ hf ↦ hdis (hn he) (hn hf)⟩
  have hc : (M.biUnion id).card = 2 * M.card := by
    rw [card_biUnion hdis]
    simp only [id_eq]
    rw [sum_const_nat (m := 2) (fun e he ↦ h.pair e (hMG he)), Nat.mul_comm]
  have hU : M.biUnion id ⊆ U := biUnion_subset.mpr fun e he ↦ h.contained e (hMG he)
  calc
    G.card ≤ _ := card_le_card hcov
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _v ∈ M.biUnion id, t := sum_le_sum fun v hv ↦
      (lt_of_not_ge (fun hge ↦ hs ⟨v, hU hv, hge⟩)).le
    _ = 2 * M.card * t := by rw [sum_const, smul_eq_mul, hc]
    _ < 2 * t ^ 2 := by
      rw [sq, ← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hmt (by decide)) ht

/-- Bound the probability of any t disjoint selected edges, including the factorial. -/
theorem SelectionLaw.matching_le (law : SelectionLaw s w chosen U p)
    (h : TwoGraph G U) (t : ℕ) :
    eventMass s w (fun ω ↦ HasMatching (presentEdges G (chosen ω)) t) ≤
      graphMean G p ^ t / (t.factorial : ℝ) := by
  let A := (G.powersetCard t).filter (fun M : Finset (Finset V) ↦ Set.PairwiseDisjoint (M : Set (Finset V)) id)
  let B := fun (M : Finset (Finset V)) (ω : Ω) ↦ M.biUnion id ⊆ chosen ω
  have h0 : ∀ e ∈ G, 0 ≤ ∏ v ∈ e, p v := fun e he ↦
    prod_nonneg fun v hv ↦ law.prob_nonneg v (h.contained e he hv)
  calc
    _ ≤ eventMass s w (fun ω ↦ ∃ M ∈ A, B M ω) := by
      apply eventMass_mono law.nonneg
      rintro ω _ ⟨M, hM, hd⟩
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hM
      refine ⟨M, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs.trans (filter_subset _ _), hc⟩, hd⟩,
        biUnion_subset.mpr (fun e he ↦ (mem_filter.mp (hs he)).2)⟩
    _ ≤ _ := eventMass_union_bound law.nonneg A B
    _ = ∑ M ∈ A, ∏ e ∈ M, ∏ v ∈ e, p v := by
      refine sum_congr rfl fun M hM ↦ ?_
      obtain ⟨hc, hd⟩ := mem_filter.mp hM
      have hs := (mem_powersetCard.mp hc).1
      have hu : M.biUnion id ⊆ U := biUnion_subset.mpr fun e he ↦ h.contained e (hs he)
      exact (law.mass_subset hu).trans (prod_biUnion hd)
    _ ≤ ∑ M ∈ G.powersetCard t, ∏ e ∈ M, ∏ v ∈ e, p v :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun M hM _ ↦
        prod_nonneg fun e he ↦ h0 e ((mem_powersetCard.mp hM).1 he)
    _ ≤ _ := sum_prod_powersetCard_le G (fun e ↦ ∏ v ∈ e, p v) h0 t

end Erdos66
end
end

/- GraphStar -/
section
/-! Sharp star and matching bounds, and the resulting tail for a weighted graph. -/


open Finset
open scoped Classical

noncomputable section

namespace Erdos66

variable {V Ω : Type*} {s : Finset Ω} {w : Ω → ℝ} {chosen : Ω → Finset V}
    {U : Finset V} {p : V → ℝ} {G : Finset (Finset V)}

theorem SelectionLaw.graphMean_nonneg (law : SelectionLaw s w chosen U p) (h : TwoGraph G U) :
    0 ≤ graphMean G p :=
  sum_nonneg fun e he ↦ prod_nonneg fun v hv ↦ law.prob_nonneg v (h.contained e he hv)

theorem SelectionLaw.neighborMass_nonneg (law : SelectionLaw s w chosen U p) (h : TwoGraph G U)
    (v : V) : 0 ≤ neighborMass G p v :=
  sum_nonneg fun e he ↦ prod_nonneg fun u hu ↦
    law.prob_nonneg u (h.contained e (mem_filter.mp he).1 (mem_erase.mp hu).2)

/-- The tail at one specified center. Only the leaves need be disjoint. -/
theorem SelectionLaw.center_le (law : SelectionLaw s w chosen U p)
    (h : TwoGraph G U) {v : V} (hv : v ∈ U) {t : ℕ} (ht : 0 < t) :
    eventMass s w (fun ω ↦ t ≤ (incidentEdges (presentEdges G (chosen ω)) v).card) ≤
      p v * (neighborMass G p v ^ t / (t.factorial : ℝ)) := by
  let A := (incidentEdges G v).powersetCard t
  let strip := fun e : Finset V ↦ e.erase v
  let B := fun (M : Finset (Finset V)) (ω : Ω) ↦ insert v (M.biUnion strip) ⊆ chosen ω
  have h0 : ∀ e ∈ incidentEdges G v, 0 ≤ ∏ x ∈ strip e, p x :=
    fun e he ↦ prod_nonneg fun x hx ↦
      law.prob_nonneg x (h.contained e (mem_filter.mp he).1 (mem_erase.mp hx).2)
  calc
    _ ≤ eventMass s w (fun ω ↦ ∃ M ∈ A, B M ω) := by
      refine eventMass_mono law.nonneg fun ω _ hge ↦ ?_
      obtain ⟨M, hM⟩ := powersetCard_nonempty.mpr hge
      obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hM
      have hM' : M ⊆ incidentEdges G v := by
        intro e he
        obtain ⟨he', hve⟩ := mem_filter.mp (hsub he)
        exact mem_filter.mpr ⟨(mem_filter.mp he').1, hve⟩
      obtain ⟨e, he⟩ := card_pos.mp (hc.symm ▸ ht : 0 < M.card)
      obtain ⟨he', hve⟩ := mem_filter.mp (hsub he)
      refine ⟨M, mem_powersetCard.mpr ⟨hM', hc⟩, insert_subset ((mem_filter.mp he').2 hve) ?_⟩
      exact biUnion_subset.mpr fun f hf ↦
        (erase_subset _ _).trans (mem_filter.mp (mem_filter.mp (hsub hf)).1).2
    _ ≤ _ := eventMass_union_bound law.nonneg A B
    _ = ∑ M ∈ A, p v * ∏ e ∈ M, ∏ x ∈ strip e, p x := by
      refine sum_congr rfl fun M hM ↦ ?_
      have hsub := (mem_powersetCard.mp hM).1
      have hd : Set.PairwiseDisjoint (M : Set (Finset V)) strip :=
        fun _ he _ hf ↦ h.incident_disjoint (hsub he) (hsub hf)
      have hnu : v ∉ M.biUnion strip := by simp [strip]
      have hu : insert v (M.biUnion strip) ⊆ U := insert_subset hv (biUnion_subset.mpr
        fun e he ↦ (erase_subset _ _).trans (h.contained e (mem_filter.mp (hsub he)).1))
      exact (law.mass_subset hu).trans (by rw [prod_insert hnu, prod_biUnion hd])
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_prod_powersetCard_le (incidentEdges G v) (fun e ↦ ∏ x ∈ strip e, p x) h0 t)
        (law.prob_nonneg v hv)

/-- The unconditioned mass of a selected star of size t+1. -/
theorem SelectionLaw.star_le (law : SelectionLaw s w chosen U p) (h : TwoGraph G U)
    {Δ : ℝ} (hd : ∀ v ∈ U, neighborMass G p v ≤ Δ) (t : ℕ) :
    eventMass s w (fun ω ↦ HasStar (presentEdges G (chosen ω)) U (t+1)) ≤
      2 * graphMean G p * Δ ^ t / ((t+1).factorial : ℝ) := by
  let E := fun v ω ↦ t + 1 ≤ (incidentEdges (presentEdges G (chosen ω)) v).card
  calc
    _ ≤ ∑ v ∈ U, eventMass s w (E v) := eventMass_union_bound law.nonneg U E
    _ ≤ ∑ v ∈ U, (p v * neighborMass G p v) * Δ ^ t / ((t+1).factorial : ℝ) := by
      refine sum_le_sum fun v hv ↦ (law.center_le h hv (Nat.succ_pos t)).trans ?_
      rw [pow_succ', ← mul_div_assoc, ← mul_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (law.neighborMass_nonneg h v) (hd v hv) _)
          (mul_nonneg (law.prob_nonneg v hv) (law.neighborMass_nonneg h v)))
        (Nat.cast_nonneg _)
    _ = _ := by
      simp only [div_eq_mul_inv]
      rw [← sum_mul, ← sum_mul, h.incidence_identity]

theorem SelectionLaw.many_edges_le (law : SelectionLaw s w chosen U p) (h : TwoGraph G U)
    {Δ : ℝ} (hd : ∀ v ∈ U, neighborMass G p v ≤ Δ) (t : ℕ) :
    eventMass s w (fun ω ↦ 2 * (t+1)^2 ≤ (presentEdges G (chosen ω)).card) ≤
      (graphMean G p ^ (t+1) + 2 * graphMean G p * Δ ^ t) / ((t+1).factorial : ℝ) := by
  let E := fun ω ↦ HasMatching (presentEdges G (chosen ω)) (t+1)
  let F := fun ω ↦ HasStar (presentEdges G (chosen ω)) U (t+1)
  calc
    _ ≤ eventMass s w (fun ω ↦ E ω ∨ F ω) := by
      refine eventMass_mono law.nonneg fun ω _ hge ↦ ?_
      by_contra! hno
      exact not_lt_of_ge hge ((h.present (chosen ω)).few_edges (Nat.succ_pos t) hno.1 hno.2)
    _ ≤ _ := eventMass_or law.nonneg E F
    _ ≤ _ := by
      rw [add_div]
      exact add_le_add (law.matching_le h (t+1)) (law.star_le h hd t)

/-- Each distinct edge may represent several ordered solutions. -/
def graphWeight (G : Finset (Finset V)) (C : Finset V) (b : Finset V → ℝ) : ℝ :=
  ∑ e ∈ presentEdges G C, b e

theorem graphWeight_le_card {b : Finset V → ℝ} {B : ℝ}
    (hb : ∀ e ∈ G, b e ≤ B) (C : Finset V) :
    graphWeight G C b ≤ ((presentEdges G C).card : ℝ) * B := by
  unfold graphWeight
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun e he ↦ hb e (mem_filter.mp he).1

theorem SelectionLaw.large_weight_le (law : SelectionLaw s w chosen U p) (h : TwoGraph G U)
    {Δ B : ℝ} (hd : ∀ v ∈ U, neighborMass G p v ≤ Δ) (hB : 0 ≤ B)
    {b : Finset V → ℝ} (hb : ∀ e ∈ G, b e ≤ B) (t : ℕ) :
    eventMass s w (fun ω ↦ (↑(2 * (t+1)^2 : ℕ) : ℝ) * B < graphWeight G (chosen ω) b) ≤
      (graphMean G p ^ (t+1) + 2 * graphMean G p * Δ ^ t) / ((t+1).factorial : ℝ) := by
  apply le_trans _ (law.many_edges_le h hd t)
  refine eventMass_mono law.nonneg fun ω _ hlt ↦ ?_
  by_contra! hs
  exact not_lt_of_ge ((graphWeight_le_card hb _).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs.le) hB)) hlt

end Erdos66
end
end

/- GraphMoments -/
section
/-! The second factorial moment for arbitrary independent Bernoulli parameters.
The diagonal is removed before applying the inclusion law. -/


open Finset
open scoped Classical

noncomputable section

namespace Erdos66

variable {V Ω : Type*} {s : Finset Ω} {w : Ω → ℝ} {chosen : Ω → Finset V}
    {U : Finset V} {p : V → ℝ} {G : Finset (Finset V)}

theorem SelectionLaw.mean_graphWeight (law : SelectionLaw s w chosen U p)
    (h : TwoGraph G U) (b : Finset V → ℝ) :
    (∑ ω ∈ s, w ω * graphWeight G (chosen ω) b) =
      ∑ e ∈ G, (∏ v ∈ e, p v) * b e := by
  simp only [graphWeight, presentEdges, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun e he ↦ ?_
  rw [← law.joint _ (h.contained e he), sum_mul, sum_filter]

/-- Ordered distinct pairs in a fixed realization. -/
theorem present_second_factorial (G : Finset (Finset V)) (C : Finset V) :
    ((presentEdges G C).card : ℝ) * ((presentEdges G C).card - 1 : ℝ) =
      ∑ e ∈ G, ∑ f ∈ G.erase e, if e ∪ f ⊆ C then (1 : ℝ) else 0 := by
  let M := presentEdges G C
  have eq : ((presentEdges G C).card : ℝ) * ((presentEdges G C).card - 1 : ℝ) =
      ∑ e ∈ G, if e ⊆ C then ((M.card : ℝ) - 1) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  rw [eq]
  refine sum_congr rfl fun e he ↦ ?_
  by_cases h : e ⊆ C
  · have hm : e ∈ M := mem_filter.mpr ⟨he, h⟩
    simp only [union_subset_iff, h, true_and, ↓reduceIte, sum_boole]
    rw [filter_erase]
    change (M.card : ℝ) - 1 = ↑(M.erase e).card
    rw [← card_erase_add_one hm, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  · simp [union_subset_iff, h]

theorem SelectionLaw.second_factorial_identity (law : SelectionLaw s w chosen U p)
    (h : TwoGraph G U) :
    (∑ ω ∈ s, w ω * (((presentEdges G (chosen ω)).card : ℝ) *
      ((presentEdges G (chosen ω)).card - 1 : ℝ))) =
    ∑ e ∈ G, ∑ f ∈ G.erase e, ∏ v ∈ e ∪ f, p v := by
  simp only [present_second_factorial, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun e he ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun f hf ↦ ?_
  rw [← sum_filter]
  exact law.joint _ (union_subset (h.contained e he) (h.contained f (mem_erase.mp hf).2))

theorem TwoGraph.joint_pair_le (h : TwoGraph G U) (hp : ∀ v ∈ U, 0 ≤ p v)
    {e f : Finset V} (he : e ∈ G) (hf : f ∈ G) (hne : e ≠ f) :
    (∏ x ∈ e ∪ f, p x) ≤ (∏ x ∈ e, p x) *
      ((∏ x ∈ f, p x) + ∑ v ∈ e, if v ∈ f then ∏ x ∈ f.erase v, p x else 0) := by
  have h0 : 0 ≤ ∏ x ∈ e, p x := prod_nonneg fun x hx ↦ hp x (h.contained e he hx)
  have hf0 : 0 ≤ ∏ x ∈ f, p x := prod_nonneg fun x hx ↦ hp x (h.contained f hf hx)
  have hs : ∀ v ∈ e, 0 ≤ if v ∈ f then ∏ x ∈ f.erase v, p x else 0 := by
    intro v _
    split_ifs
    · exact prod_nonneg fun x hx ↦ hp x (h.contained f hf (mem_erase.mp hx).2)
    · exact le_rfl
  by_cases hd : Disjoint e f
  · rw [prod_union hd]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sum_nonneg hs)) h0
  obtain ⟨v, hve, hvf⟩ := not_disjoint_iff.mp hd
  have hd' := h.incident_disjoint (v := v) (mem_filter.mpr ⟨he, hve⟩)
    (mem_filter.mpr ⟨hf, hvf⟩) hne
  have hsep : Disjoint e (f.erase v) := by
    refine disjoint_left.mpr fun x hxe hxf ↦ ?_
    exact disjoint_left.mp hd' (mem_erase.mpr ⟨(mem_erase.mp hxf).1, hxe⟩) hxf
  rw [← union_erase_of_mem hve f, prod_union hsep]
  apply mul_le_mul_of_nonneg_left _ h0
  refine le_trans ?_ (le_add_of_nonneg_left hf0)
  simpa only [hvf, ↓reduceIte] using single_le_sum hs hve

theorem TwoGraph.sum_joint_pair_le (h : TwoGraph G U) (hp : ∀ v ∈ U, 0 ≤ p v)
    {Δ : ℝ} (hd : ∀ v ∈ U, neighborMass G p v ≤ Δ)
    {e : Finset V} (he : e ∈ G) :
    (∑ f ∈ G.erase e, ∏ v ∈ e ∪ f, p v) ≤
      (∏ v ∈ e, p v) * (graphMean G p + 2 * Δ) := by
  let q := fun f : Finset V ↦ (∏ x ∈ f, p x) +
    ∑ v ∈ e, if v ∈ f then ∏ x ∈ f.erase v, p x else 0
  have h0 : 0 ≤ ∏ x ∈ e, p x := prod_nonneg fun x hx ↦ hp x (h.contained e he hx)
  calc
    _ ≤ ∑ f ∈ G.erase e, (∏ v ∈ e, p v) * q f := by
      refine sum_le_sum fun f hf ↦ ?_
      exact h.joint_pair_le hp he (mem_erase.mp hf).2 (mem_erase.mp hf).1.symm
    _ = (∏ v ∈ e, p v) * ∑ f ∈ G.erase e, q f := (mul_sum _ _ _).symm
    _ ≤ (∏ v ∈ e, p v) * ∑ f ∈ G, q f := by
      refine mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (erase_subset e G) ?_) h0
      intro f hf _
      refine add_nonneg (prod_nonneg fun x hx ↦ hp x (h.contained f hf hx)) ?_
      refine sum_nonneg fun v _ ↦ ?_
      split_ifs
      · exact prod_nonneg fun x hx ↦ hp x (h.contained f hf (mem_erase.mp hx).2)
      · exact le_rfl
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ h0
      unfold q
      rw [sum_add_distrib, sum_comm (s := G) (t := e)]
      refine add_le_add le_rfl ?_
      calc
        _ ≤ ∑ _v ∈ e, Δ := by
          refine sum_le_sum fun v hv ↦ ?_
          rw [← sum_filter]
          exact hd v (h.contained e he hv)
        _ = _ := by rw [sum_const, nsmul_eq_mul, h.pair e he, Nat.cast_ofNat]

/-- Expected number of ordered pairs of different present edges. -/
theorem SelectionLaw.second_factorial_le (law : SelectionLaw s w chosen U p)
    (h : TwoGraph G U) {Δ : ℝ} (hd : ∀ v ∈ U, neighborMass G p v ≤ Δ) :
    (∑ ω ∈ s, w ω * (((presentEdges G (chosen ω)).card : ℝ) *
      ((presentEdges G (chosen ω)).card - 1 : ℝ))) ≤
      graphMean G p * (graphMean G p + 2 * Δ) := by
  rw [law.second_factorial_identity h]
  calc
    _ ≤ ∑ e ∈ G, (∏ v ∈ e, p v) * (graphMean G p + 2 * Δ) :=
      sum_le_sum fun e he ↦ h.sum_joint_pair_le law.prob_nonneg hd he
    _ = _ := (sum_mul _ _ _).symm

end Erdos66
end
end

/- Bernoulli -/
section
/-! Independent Bernoulli choices, with arbitrary real success probabilities.
    All sums are on the original sample space, including the truncated tests. -/


open Finset
open scoped Classical

noncomputable section
namespace Erdos66
variable {V I : Type*}

/-- Probability of selecting exactly X among the coordinates in U. -/
def bernoulliWeight (U : Finset V) (p : V → ℝ) (X : Finset V) : ℝ :=
  (∏ v ∈ X, p v) * ∏ v ∈ U \ X, (1 - p v)

theorem bernoulli_total (U : Finset V) (p : V → ℝ) :
    ∑ X ∈ U.powerset, bernoulliWeight U p X = 1 := by
  unfold bernoulliWeight
  rw [← prod_add p (fun v ↦ 1 - p v)]
  simp

theorem bernoulli_joint {U T : Finset V} (p : V → ℝ) (ht : T ⊆ U) :
    ∑ X ∈ U.powerset with T ⊆ X, bernoulliWeight U p X = ∏ v ∈ T, p v := by
  let q (v : V) := if v ∈ T then (0 : ℝ) else 1 - p v
  have he : (∏ v ∈ U, (p v + q v)) = ∏ v ∈ T, p v := by
    calc
      _ = ∏ v ∈ U, if v ∈ T then p v else 1 := by
        refine prod_congr rfl fun v _ ↦ ?_
        by_cases hv : v ∈ T <;> simp [q, hv]
      _ = _ := by rw [prod_ite_mem, inter_eq_right.mpr ht]
  rw [← he, prod_add, sum_filter]
  refine sum_congr rfl fun X _ ↦ ?_
  by_cases h : T ⊆ X
  · simp only [h, ↓reduceIte, bernoulliWeight]
    congr 1
    refine prod_congr rfl fun v hv ↦ ?_
    have hvt : v ∉ T := fun hv' ↦ (mem_sdiff.mp hv).2 (h hv')
    simp [q, hvt]
  · obtain ⟨v, hv, hv'⟩ := not_subset.mp h
    have hz : (∏ i ∈ U \ X, q i) = 0 :=
      prod_eq_zero (mem_sdiff.mpr ⟨ht hv, hv'⟩) (by simp [q, hv])
    simp [h, hz]

theorem bernoulli_law (U : Finset V) (p : V → ℝ) (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) :
    SelectionLaw U.powerset (bernoulliWeight U p) id U p where
  nonneg _ hX := mul_nonneg
    (prod_nonneg fun v hv ↦ (hp v (mem_powerset.mp hX hv)).1)
    (prod_nonneg fun v hv ↦ sub_nonneg.mpr (hp v (mem_sdiff.mp hv).1).2)
  prob_nonneg v hv := (hp v hv).1
  joint _ ht := bernoulli_joint p ht

/-- A statistic sees only the choices indexed by S. -/
def usesOnly (S : Finset V) (F : Finset V → ℝ) : Prop :=
  ∀ X Y : Finset V, (∀ v ∈ S, v ∈ X ↔ v ∈ Y) → F X = F Y

def bernoulliMean (U : Finset V) (p : V → ℝ) (F : Finset V → ℝ) : ℝ :=
  ∑ X ∈ U.powerset, bernoulliWeight U p X * F X

theorem bernoulli_const (U : Finset V) (p : V → ℝ) (x : ℝ) :
    bernoulliMean U p (fun _ ↦ x) = x := by
  rw [bernoulliMean, ← sum_mul, bernoulli_total, one_mul]

theorem bernoulli_split {S T : Finset V} (p : V → ℝ) (h : Disjoint S T)
    (F : Finset V → ℝ) :
    bernoulliMean (S ∪ T) p F =
      bernoulliMean S p (fun Y ↦ bernoulliMean T p (fun Z ↦ F (Y ∪ Z))) := by
  unfold bernoulliMean
  simp only [mul_sum]
  rw [← sum_product']
  have hd := disjoint_left.mp h
  refine sum_bij' (fun X _ ↦ (X ∩ S, X ∩ T)) (fun P _ ↦ P.1 ∪ P.2) ?_ ?_ ?_ ?_ ?_
  · intro X _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨Y, Z⟩ hP
    simp only [mem_product, mem_powerset] at hP
    exact mem_powerset.mpr (union_subset_union hP.1 hP.2)
  · intro X hX
    have hsub := mem_powerset.mp hX
    change X ∩ S ∪ X ∩ T = X
    rw [← inter_union_distrib_left, inter_eq_left.mpr hsub]
  · rintro ⟨Y,Z⟩ hP
    simp only [mem_product, mem_powerset] at hP
    apply Prod.ext <;> ext v <;> simp only [mem_union, mem_inter] <;> grind
  · intro X hX
    have hsub := mem_powerset.mp hX
    have hu : X ∩ S ∪ X ∩ T = X := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr hsub]
    have hx : Disjoint (X ∩ S) (X ∩ T) := h.mono inter_subset_right inter_subset_right
    have hu' : (S ∪ T) \ X = (S \ (X ∩ S)) ∪ (T \ (X ∩ T)) := by
      ext v
      simp only [mem_union, mem_sdiff, mem_inter]
      tauto
    have hx' : Disjoint (S \ (X ∩ S)) (T \ (X ∩ T)) := h.mono sdiff_subset sdiff_subset
    have hprod : (∏ v ∈ X, p v) = (∏ v ∈ X ∩ S, p v) * ∏ v ∈ X ∩ T, p v := by
      rw [← prod_union hx, hu]
    simp only [bernoulliWeight, hu, hu', hprod, prod_union hx']
    ring

theorem bernoulli_restrict {U S : Finset V} (p : V → ℝ) {F : Finset V → ℝ}
    (hs : S ⊆ U) (hf : usesOnly S F) : bernoulliMean U p F = bernoulliMean S p F := by
  conv_lhs => rw [← union_sdiff_of_subset hs]
  rw [bernoulli_split p disjoint_sdiff]
  congr 1
  funext Y
  refine Eq.trans ?_ (bernoulli_const (U \ S) p (F Y))
  unfold bernoulliMean
  refine sum_congr rfl fun Z hZ ↦ congrArg _ (hf _ _ ?_)
  intro v hv
  have hn : v ∉ Z := fun h ↦ (mem_sdiff.mp (mem_powerset.mp hZ h)).2 hv
  simp [hn]


theorem bernoulli_independent {U S T : Finset V} (p : V → ℝ) {F G : Finset V → ℝ}
    (hs : S ⊆ U) (ht : T ⊆ U) (h : Disjoint S T) (hf : usesOnly S F) (hg : usesOnly T G) :
    bernoulliMean U p (fun X ↦ F X * G X) =
      bernoulliMean U p F * bernoulliMean U p G := by
  have hfg : usesOnly (S ∪ T) (fun X ↦ F X * G X) :=
    fun X Y he ↦ congrArg₂ (· * ·) (hf X Y fun v hv ↦ he v (mem_union_left _ hv))
      (hg X Y fun v hv ↦ he v (mem_union_right _ hv))
  rw [bernoulli_restrict p (union_subset hs ht) hfg, bernoulli_restrict p hs hf,
      bernoulli_restrict p ht hg, bernoulli_split p h]
  unfold bernoulliMean
  rw [sum_mul]
  refine sum_congr rfl fun Y hY ↦ ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun Z hZ ↦ ?_
  have hf' : F (Y ∪ Z) = F Y := by
    apply hf
    intro v hv
    have hn : v ∉ Z := fun hv' ↦ disjoint_left.mp h hv (mem_powerset.mp hZ hv')
    simp [hn]
  have hg' : G (Y ∪ Z) = G Z := by
    apply hg
    intro v hv
    have hn : v ∉ Y := fun hv' ↦ disjoint_left.mp h (mem_powerset.mp hY hv') hv
    simp [hn]
  dsimp only
  rw [hf', hg']
  ring

theorem bernoulli_product {U : Finset V} (p : V → ℝ) (s : Finset I)
    (S : I → Finset V) (F : I → Finset V → ℝ)
    (hs : ∀ i ∈ s, S i ⊆ U)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j))
    (hf : ∀ i ∈ s, usesOnly (S i) (F i)) :
    bernoulliMean U p (fun X ↦ ∏ i ∈ s, F i X) =
      ∏ i ∈ s, bernoulliMean U p (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [bernoulli_const]
  | @insert a s ha ih =>
    have h1 := mem_insert_self a s
    have h2 : ∀ i ∈ s, i ∈ insert a s := fun _ hi ↦ mem_insert_of_mem hi
    have hsub : s.biUnion S ⊆ U := by
      intro v hv
      obtain ⟨i, hi, hv'⟩ := mem_biUnion.mp hv
      exact hs i (h2 i hi) hv'
    have hd' : Disjoint (S a) (s.biUnion S) := by
      refine disjoint_left.mpr fun v hv hv' ↦ ?_
      obtain ⟨i, hi, hv''⟩ := mem_biUnion.mp hv'
      exact disjoint_left.mp (hd a h1 i (h2 i hi) (by grind)) hv hv''
    have hf' : usesOnly (s.biUnion S) (fun X ↦ ∏ i ∈ s, F i X) := by
      intro X Y h
      exact prod_congr rfl fun i hi ↦ hf i (h2 i hi) X Y fun v hv ↦
        h v (mem_biUnion.mpr ⟨i, hi, hv⟩)
    simp only [prod_insert ha]
    rw [bernoulli_independent p (hs a h1) hsub hd' (hf a h1) hf']
    rw [ih (fun i hi ↦ hs i (h2 i hi))
      (fun i hi j hj ↦ hd i (h2 i hi) j (h2 j hj)) (fun i hi ↦ hf i (h2 i hi))]

end Erdos66
end
end

/- GraphTruncate -/
section
/-! Single-hit truncation on the original finite sample space, §6.3. -/


open Finset
open scoped Classical

noncomputable section

namespace Erdos66

variable {V Ω : Type*} {s : Finset Ω} {w : Ω → ℝ} {chosen : Ω → Finset V}
    {U : Finset V} {p : V → ℝ} {G : Finset (Finset V)} {B : ℝ} {b : Finset V → ℝ}

/-- A column pair contributes its edge weight exactly when there is a unique hit. -/
def singleHit (G : Finset (Finset V)) (b : Finset V → ℝ) (C : Finset V) : ℝ :=
  if (presentEdges G C).card = 1 then graphWeight G C b else 0

def multipleHit (G : Finset (Finset V)) (C : Finset V) : ℝ :=
  if 2 ≤ (presentEdges G C).card then 1 else 0

theorem TwoGraph.present_congr (h : TwoGraph G U) {C D : Finset V}
    (he : ∀ v ∈ U, v ∈ C ↔ v ∈ D) : presentEdges G C = presentEdges G D := by
  refine filter_congr fun e he' ↦ ?_
  exact ⟨fun h' v hv ↦ (he v (h.contained e he' hv)).mp (h' hv),
    fun h' v hv ↦ (he v (h.contained e he' hv)).mpr (h' hv)⟩

theorem TwoGraph.singleHit_local (h : TwoGraph G U) (b : Finset V → ℝ) :
    usesOnly U (singleHit G b) := by
  intro C D he
  unfold singleHit graphWeight
  rw [h.present_congr he]

theorem TwoGraph.multipleHit_local (h : TwoGraph G U) :
    usesOnly U (multipleHit G) := by
  intro C D he
  unfold multipleHit
  rw [h.present_congr he]

theorem graphWeight_nonneg (h0 : ∀ e ∈ G, 0 ≤ b e) (C : Finset V) :
    0 ≤ graphWeight G C b :=
  sum_nonneg fun e he ↦ h0 e (mem_filter.mp he).1

theorem singleHit_le_weight (h0 : ∀ e ∈ G, 0 ≤ b e) (C : Finset V) :
    singleHit G b C ≤ graphWeight G C b := by
  unfold singleHit
  split_ifs
  · exact le_rfl
  · exact graphWeight_nonneg h0 C

theorem singleHit_mem (hB : 0 ≤ B) (hb : ∀ e ∈ G, b e ∈ Set.Icc (0 : ℝ) B)
    (C : Finset V) : singleHit G b C ∈ Set.Icc (0 : ℝ) B := by
  unfold singleHit
  split_ifs with he
  · refine ⟨graphWeight_nonneg (fun e he ↦ (hb e he).1) C, ?_⟩
    simpa only [he, Nat.cast_one, one_mul] using
      graphWeight_le_card (fun e he ↦ (hb e he).2) C
  · exact ⟨le_rfl, hB⟩

theorem weight_sub_singleHit (G : Finset (Finset V)) (b : Finset V → ℝ) (C : Finset V) :
    graphWeight G C b - singleHit G b C = multipleHit G C * graphWeight G C b := by
  unfold singleHit multipleHit
  by_cases h : (presentEdges G C).card = 0
  · have h0 := card_eq_zero.mp h
    simp [graphWeight, h0]
  by_cases h1 : (presentEdges G C).card = 1
  · simp [h1]
  have h2 : 2 ≤ (presentEdges G C).card := by omega
  simp [h1, h2]

theorem multipleHit_le_factorial (G : Finset (Finset V)) (C : Finset V) :
    multipleHit G C ≤ ((presentEdges G C).card : ℝ) * ((presentEdges G C).card - 1 : ℝ) := by
  unfold multipleHit
  split_ifs with h
  · have h' : (2 : ℝ) ≤ (presentEdges G C).card := by exact_mod_cast h
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  · by_cases h0 : (presentEdges G C).card = 0
    · simp [h0]
    have h1 : (presentEdges G C).card = 1 := by omega
    simp [h1]

theorem weight_loss_le_factorial (hB : 0 ≤ B) (hb : ∀ e ∈ G, b e ≤ B) (C : Finset V) :
    graphWeight G C b - singleHit G b C ≤
      B * (((presentEdges G C).card : ℝ) * ((presentEdges G C).card - 1 : ℝ)) := by
  rw [weight_sub_singleHit]
  by_cases h : 2 ≤ (presentEdges G C).card
  · simp only [multipleHit, h, ↓reduceIte, one_mul]
    have h' : (2 : ℝ) ≤ (presentEdges G C).card := by exact_mod_cast h
    refine (graphWeight_le_card hb C).trans ?_
    rw [mul_comm _ B]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)) hB
  · have h0 : multipleHit G C = 0 := by simp [multipleHit, h]
    rw [h0, zero_mul]
    exact mul_nonneg hB (h0 ▸ multipleHit_le_factorial G C)

theorem SelectionLaw.expected_multipleHit_le (law : SelectionLaw s w chosen U p)
    (h : TwoGraph G U) {Δ : ℝ} (hd : ∀ v ∈ U, neighborMass G p v ≤ Δ) :
    (∑ ω ∈ s, w ω * multipleHit G (chosen ω)) ≤
      graphMean G p * (graphMean G p + 2 * Δ) :=
  le_trans (sum_le_sum fun ω hω ↦
    mul_le_mul_of_nonneg_left (multipleHit_le_factorial G (chosen ω)) (law.nonneg ω hω))
      (law.second_factorial_le h hd)

theorem SelectionLaw.expected_singleHit_loss_le (law : SelectionLaw s w chosen U p)
    (h : TwoGraph G U) {Δ : ℝ} (hd : ∀ v ∈ U, neighborMass G p v ≤ Δ)
    (hB : 0 ≤ B) (hb : ∀ e ∈ G, b e ≤ B) :
    (∑ e ∈ G, (∏ v ∈ e, p v) * b e) -
      (∑ ω ∈ s, w ω * singleHit G b (chosen ω)) ≤
      B * (graphMean G p * (graphMean G p + 2 * Δ)) := by
  rw [← law.mean_graphWeight h b, ← sum_sub_distrib]
  apply le_trans _ (mul_le_mul_of_nonneg_left (law.second_factorial_le h hd) hB)
  rw [mul_sum]
  refine sum_le_sum fun ω hω ↦ ?_
  rw [← mul_sub, mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (weight_loss_le_factorial hB hb _) (law.nonneg ω hω)

theorem SelectionLaw.expected_singleHit_le (law : SelectionLaw s w chosen U p)
    (h : TwoGraph G U) (h0 : ∀ e ∈ G, 0 ≤ b e) :
    (∑ ω ∈ s, w ω * singleHit G b (chosen ω)) ≤
      ∑ e ∈ G, (∏ v ∈ e, p v) * b e := by
  rw [← law.mean_graphWeight h b]
  exact sum_le_sum fun ω hω ↦
    mul_le_mul_of_nonneg_left (singleHit_le_weight h0 _) (law.nonneg ω hω)

end Erdos66
end
end

/- DigitsGraph -/
section
/-! Turning a table of ordered multiplicities into a weighted graph.
The maps refer to the original random variables and need be injective
and disjoint only on the two finite sets of labels. -/


open Finset
open scoped Classical
noncomputable section

namespace Erdos66

structure BipartiteLabels (α β V : Type*) where
  left : Finset α
  right : Finset β
  l : α → V
  r : β → V
  l_inj : Set.InjOn l left
  r_inj : Set.InjOn r right
  sep : ∀ a ∈ left, ∀ b ∈ right, l a ≠ r b

namespace BipartiteLabels

variable {α β V : Type*} (A : BipartiteLabels α β V) (m : α → β → ℕ)

def vertices := A.left.image A.l ∪ A.right.image A.r

def pair (p : α × β) : Finset V := {A.l p.1, A.r p.2}

def active := (A.left ×ˢ A.right).filter (fun p ↦ 0 < m p.1 p.2)

def edges := (A.active m).image A.pair

def weight (e : Finset V) : ℝ :=
  ∑ p ∈ A.left ×ˢ A.right with A.pair p = e, (m p.1 p.2 : ℝ)

theorem l_mem {a : α} (ha : a ∈ A.left) : A.l a ∈ A.vertices :=
  mem_union_left _ (mem_image_of_mem _ ha)

theorem r_mem {b : β} (hb : b ∈ A.right) : A.r b ∈ A.vertices :=
  mem_union_right _ (mem_image_of_mem _ hb)

theorem pair_inj : Set.InjOn A.pair (A.left ×ˢ A.right : Finset (α × β)) := by
  intro x hx y hy h
  obtain ⟨hx₁,hx₂⟩ := mem_product.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_product.mp hy
  have hl : A.l x.1 ∈ A.pair y := h ▸ (show A.l x.1 ∈ A.pair x by simp [pair])
  have hr : A.r x.2 ∈ A.pair y := h ▸ (show A.r x.2 ∈ A.pair x by simp [pair])
  simp only [pair, mem_insert, mem_singleton] at hl hr
  exact Prod.ext (A.l_inj hx₁ hy₁ (hl.resolve_right (A.sep _ hx₁ _ hy₂)))
    (A.r_inj hx₂ hy₂ (hr.resolve_left (A.sep _ hy₁ _ hx₂).symm))

theorem mem_edges {e : Finset V} :
    e ∈ A.edges m ↔ ∃ a ∈ A.left, ∃ b ∈ A.right, 0 < m a b ∧ {A.l a, A.r b} = e := by
  constructor
  · intro he
    obtain ⟨⟨a,b⟩, hp, h⟩ := mem_image.mp he
    obtain ⟨hp, hm⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact ⟨a,ha,b,hb,hm,h⟩
  · rintro ⟨a,ha,b,hb,hm,h⟩
    exact mem_image.mpr ⟨(a,b), mem_filter.mpr ⟨mk_mem_product ha hb, hm⟩, h⟩

theorem twoGraph : TwoGraph (A.edges m) A.vertices where
  contained e he := by
    obtain ⟨a, ha, b, hb, _, rfl⟩ := (A.mem_edges m).mp he
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact A.l_mem ha
    · exact A.r_mem hb
  pair e he := by
    obtain ⟨a, ha, b, hb, _, rfl⟩ := (A.mem_edges m).mp he
    exact card_pair (A.sep _ ha _ hb)

theorem weight_pair {a : α} {b : β} (ha : a ∈ A.left) (hb : b ∈ A.right) :
    A.weight m {A.l a, A.r b} = m a b := by
  have H : (A.left ×ˢ A.right).filter (fun p ↦ A.pair p = {A.l a, A.r b}) = {(a,b)} := by
    ext p
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hp,he⟩
      exact A.pair_inj hp (mk_mem_product ha hb) he
    · rintro rfl
      exact ⟨mk_mem_product ha hb, rfl⟩
  rw [weight, H, sum_singleton]

theorem weight_bounds {M : ℝ} (hm : ∀ a ∈ A.left, ∀ b ∈ A.right, (m a b : ℝ) ≤ M) :
    ∀ e ∈ A.edges m, A.weight m e ∈ Set.Icc (1 : ℝ) M := by
  intro e he
  obtain ⟨a, ha, b, hb, h, rfl⟩ := (A.mem_edges m).mp he
  rw [A.weight_pair m ha hb]
  exact ⟨by exact_mod_cast (show 1 ≤ m a b from h), hm a ha b hb⟩

theorem sum_edges (f : Finset V → ℝ) :
    (∑ e ∈ A.edges m, f e) =
      ∑ a ∈ A.left, ∑ b ∈ A.right, if 0 < m a b then f {A.l a, A.r b} else 0 := by
  unfold edges active
  rw [sum_image (A.pair_inj.mono (filter_subset _ _)), sum_filter, sum_product]
  rfl

theorem weighted_sum (f : Finset V → ℝ) :
    (∑ e ∈ A.edges m, f e * A.weight m e) =
      ∑ a ∈ A.left, ∑ b ∈ A.right, f {A.l a, A.r b} * m a b := by
  rw [A.sum_edges m]
  refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ ?_
  rw [A.weight_pair m ha hb]
  by_cases h : 0 < m a b
  · simp [h]
  · simp [Nat.eq_zero_of_not_pos h]

theorem weightedMean (p : V → ℝ) :
    (∑ e ∈ A.edges m, (∏ v ∈ e, p v) * A.weight m e) =
      ∑ a ∈ A.left, ∑ b ∈ A.right, (p (A.l a) * p (A.r b)) * m a b := by
  rw [A.weighted_sum m]
  exact sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ by rw [prod_pair (A.sep a ha b hb)]

theorem graphWeight_eq (C : Finset V) :
    graphWeight (A.edges m) C (A.weight m) =
      ∑ a ∈ A.left, ∑ b ∈ A.right,
        if A.l a ∈ C ∧ A.r b ∈ C then (m a b : ℝ) else 0 := by
  unfold graphWeight presentEdges
  rw [sum_filter, A.sum_edges m]
  refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ ?_
  rw [A.weight_pair m ha hb]
  by_cases h : 0 < m a b
  · simp [h, insert_subset_iff]
  · simp [Nat.eq_zero_of_not_pos h]

end BipartiteLabels
end Erdos66
end
end

/- GraphBlocks -/
section
/-! Independence of disjoint columns survives truncation. We count the
multi-hit columns on the full probability space, without conditioning. -/


open Finset
open scoped Classical

noncomputable section

namespace Erdos66

variable {V Ω I : Type*} {s : Finset Ω} {w : Ω → ℝ} {chosen : Ω → Finset V}
    {U : Finset V} {p : V → ℝ} {J : Finset I} {S : I → Finset V}

/-- Used also for the smallest earlier summands in §7. -/
theorem SelectionLaw.many_selected (law : SelectionLaw s w chosen U p)
    {T : Finset V} (hT : T ⊆ U) (t : ℕ) :
    eventMass s w (fun ω ↦ t ≤ (T ∩ chosen ω).card) ≤
      (∑ i ∈ T, p i) ^ t / (t.factorial : ℝ) := by
  let E := fun (A : Finset V) ω ↦ A ⊆ chosen ω
  calc
    _ ≤ eventMass s w (fun ω ↦ ∃ A ∈ T.powersetCard t, E A ω) := by
      refine eventMass_mono law.nonneg fun ω _ h ↦ ?_
      obtain ⟨A, hA⟩ := powersetCard_nonempty.mpr h
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hA
      exact ⟨A, mem_powersetCard.mpr ⟨hs.trans inter_subset_left, hc⟩, hs.trans inter_subset_right⟩
    _ ≤ _ := eventMass_union_bound law.nonneg _ E
    _ = ∑ A ∈ T.powersetCard t, ∏ i ∈ A, p i :=
      sum_congr rfl fun _ hA ↦ law.mass_subset ((mem_powersetCard.mp hA).1.trans hT)
    _ ≤ _ := sum_prod_powersetCard_le _ _ (fun i hi ↦ law.prob_nonneg i (hT hi)) t

/-- A family of binary local functions on disjoint coordinates is again an
independent selection, with one Bernoulli parameter for each function. -/
theorem bernoulli_binary_law (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1)
    (hs : ∀ i ∈ J, S i ⊆ U)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j))
    {F : I → Finset V → ℝ} (hl : ∀ i ∈ J, usesOnly (S i) (F i))
    (hb : ∀ i ∈ J, ∀ X ∈ U.powerset, F i X = 0 ∨ F i X = 1) :
    SelectionLaw U.powerset (bernoulliWeight U p) (fun X ↦ J.filter (fun i ↦ F i X = 1))
      J (fun i ↦ bernoulliMean U p (F i)) where
  nonneg := (bernoulli_law U p hp).nonneg
  prob_nonneg i hi := by
    refine sum_nonneg fun X hX ↦ mul_nonneg ((bernoulli_law U p hp).nonneg X hX) ?_
    rcases hb i hi X hX with h | h <;> simp [h]
  joint T ht := by
    rw [← bernoulli_product p T S F (fun i hi ↦ hs i (ht hi))
      (fun i hi j hj ↦ hd i (ht hi) j (ht hj)) (fun i hi ↦ hl i (ht hi))]
    rw [sum_filter, bernoulliMean]
    refine sum_congr rfl fun X hX ↦ ?_
    split_ifs with h
    · have he : (∏ i ∈ T, F i X) = 1 :=
        prod_eq_one fun i hi ↦ (mem_filter.mp (h hi)).2
      rw [he, mul_one]
    · obtain ⟨i, hi, hn⟩ := not_subset.mp h
      have hn' : F i X ≠ 1 := fun h1 ↦ hn (mem_filter.mpr ⟨ht hi, h1⟩)
      rw [prod_eq_zero hi ((hb i (ht hi) X hX).resolve_right hn'), mul_zero]

theorem TwoGraph.enlarge {G : Finset (Finset V)} (h : TwoGraph G U)
    {T : Finset V} (ht : U ⊆ T) : TwoGraph G T :=
  ⟨fun e he ↦ (h.contained e he).trans ht, h.pair⟩

/-- Column pairs are indexed by J, and S i is the set of variables read by i. -/
theorem many_multiple_columns_le (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1)
    (hs : ∀ i ∈ J, S i ⊆ U)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j))
    {G : I → Finset (Finset V)} (hg : ∀ i ∈ J, TwoGraph (G i) (S i))
    {Δ : I → ℝ} (hΔ : ∀ i ∈ J, ∀ v ∈ U, neighborMass (G i) p v ≤ Δ i)
    (t : ℕ) :
    eventMass U.powerset (bernoulliWeight U p)
      (fun X ↦ t ≤ (J.filter (fun i ↦ 2 ≤ (presentEdges (G i) X).card)).card) ≤
      (∑ i ∈ J, graphMean (G i) p * (graphMean (G i) p + 2 * Δ i)) ^ t /
        (t.factorial : ℝ) := by
  have law := bernoulli_law U p hp
  let F := fun i ↦ multipleHit (G i)
  have hl : ∀ i ∈ J, usesOnly (S i) (F i) := fun i hi ↦ (hg i hi).multipleHit_local
  have hb : ∀ i ∈ J, ∀ X ∈ U.powerset, F i X = 0 ∨ F i X = 1 := by
    intro i _ X _
    unfold F multipleHit
    split_ifs <;> simp
  have law' := bernoulli_binary_law hp hs hd hl hb
  calc
    _ ≤ eventMass U.powerset (bernoulliWeight U p)
        (fun X ↦ t ≤ (J ∩ J.filter (fun i ↦ F i X = 1)).card) := by
      refine eventMass_mono law.nonneg fun X _ h ↦ h.trans (card_le_card ?_)
      intro i hi
      obtain ⟨hij, h2⟩ := mem_filter.mp hi
      exact mem_inter.mpr ⟨hij, mem_filter.mpr ⟨hij, by simp [F, multipleHit, h2]⟩⟩
    _ ≤ _ := law'.many_selected (Subset.refl J) t
    _ ≤ _ := by
      refine div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (sum_nonneg law'.prob_nonneg) (sum_le_sum ?_) _) (Nat.cast_nonneg _)
      exact fun i hi ↦ law.expected_multipleHit_le ((hg i hi).enlarge (hs i hi)) (hΔ i hi)

/-- Deterministic error when no column has too many hits and few have multiple hits. -/
theorem column_truncation_cost {G : I → Finset (Finset V)} {b : I → Finset V → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i ∈ J, ∀ e ∈ G i, b i e ≤ B)
    (C : Finset V) {k t : ℕ}
    (hk : (J.filter (fun i ↦ 2 ≤ (presentEdges (G i) C).card)).card ≤ k)
    (ht : ∀ i ∈ J, (presentEdges (G i) C).card ≤ t) :
    (∑ i ∈ J, graphWeight (G i) C (b i)) - (∑ i ∈ J, singleHit (G i) (b i) C)
      ≤ (k : ℝ) * (t * B) := by
  rw [← sum_sub_distrib]
  let M := J.filter (fun i ↦ 2 ≤ (presentEdges (G i) C).card)
  calc
    _ = ∑ i ∈ M, graphWeight (G i) C (b i) := by
      simp only [weight_sub_singleHit, multipleHit, M, sum_filter, ite_mul, one_mul, zero_mul]
    _ ≤ ∑ _i ∈ M, (t : ℝ) * B := by
      refine sum_le_sum fun i hi ↦ ?_
      have h' := (mem_filter.mp hi).1
      exact (graphWeight_le_card (hb i h') C).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ht i h')) hB)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (mul_nonneg (Nat.cast_nonneg t) hB)

end Erdos66
end
end

