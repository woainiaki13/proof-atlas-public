import Conjectures.Erdos.P1035.Arrays

/- Likelihood -/
section
/-!
Section 5, likelihood and exceptional mass for one level at one even role.
https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1035-spanning-hypercube/proof.md

Here Ω is the alphabet of pairs, A is the odd-label space, and X indexes the
remaining hidden data. The event selecting the level is included in w.
The formulas use unnormalised weights, so the hidden states need not have
positive probability.
-/

namespace Cube1035.Likelihood
open Real Finset

variable {A Ω X : Type} {d q : ℕ}

/-- Uniform probability of one observation word. -/
noncomputable def ref (A : Type) [Fintype A] (d : ℕ) : ℝ :=
  ((Fintype.card A : ℝ)^d)⁻¹

/-- Likelihood of an observed word y and list x, integrating out the hidden state. -/
noncomputable def joint [Fintype X] (w : (Fin q → Ω) → X → ℝ)
    (r : (Fin q → Ω) → X → Fin d → A → ℝ) (y : Fin d → A) (x : Fin q → Ω) : ℝ :=
  ∑ z, w x z * ∏ i, r x z i (y i)

theorem list_probability (ν : Ω → ℝ) (D : Fin q → Ω → ℝ)
    (hD : ∀ i a, 0 ≤ D i a ∧ D i a ≤ exp (1/10^35) * ν a) (x : Fin q → Ω) :
    (∏ i, D i (x i)) ≤ exp ((1/10^35) * q) * ∏ i, ν (x i) := by
  have h := prod_le_prod₀ (s := univ) (fun i _ => (hD i (x i)).1)
    (fun i _ => (hD i (x i)).2)
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← exp_nat_mul, mul_comm (q : ℝ)] at h
  exact h

variable [Fintype X]
    (w : (Fin q → Ω) → X → ℝ)
    (r : (Fin q → Ω) → X → Fin d → A → ℝ)

theorem joint_nonneg (hw : ∀ x z, 0 ≤ w x z)
    (hr : ∀ x z i a, 0 ≤ r x z i a) (y : Fin d → A) (x : Fin q → Ω) :
    0 ≤ joint w r y x :=
  sum_nonneg fun z _ => mul_nonneg (hw x z) (prod_nonneg fun i _ => hr x z i (y i))

/-- Support can be checked before marginalising the hidden variables. -/
theorem joint_support (y : Fin d → A) (x : Fin q → Ω) {P : Ω → Prop}
    (hs : ∀ z, w x z ≠ 0 → (∀ i, r x z i (y i) ≠ 0) → ∀ j, P (x j))
    (h : joint w r y x ≠ 0) :
    ∀ j, P (x j) := by
  obtain ⟨z, _, hz⟩ := exists_ne_zero_of_sum_ne_zero h
  refine hs z (left_ne_zero_of_mul hz) ?_
  intro i hi
  exact right_ne_zero_of_mul hz (prod_eq_zero (mem_univ i) hi)

variable [Fintype A]

/-- Equation (18). The row bounds are used only on the selected event.
No independence of that event and the list draws is required. -/
theorem joint_dom (ν : Ω → ℝ) (hw : ∀ x z, 0 ≤ w x z)
    (hr : ∀ x z i a, 0 ≤ r x z i a)
    (hl : ∀ x, ∑ z, w x z ≤ exp ((1/10^35) * q) * ∏ j, ν (x j))
    (hrow : ∀ x z, 0 < w x z → ∀ i a,
      r x z i a ≤ exp ((2/1000000000) * q) / Fintype.card A)
    (y : Fin d → A) (x : Fin q → Ω) :
    joint w r y x ≤ ref A d * exp ((2/1000000000) * d * q + (1/10^35) * q) *
      ∏ i, ν (x i) := by
  let C := exp ((2/1000000000) * q) / Fintype.card A
  have hC : 0 ≤ C := by unfold C; positivity
  have h (z : X) : w x z * (∏ i, r x z i (y i)) ≤ w x z * C^d := by
    rcases (hw x z).eq_or_lt with hz | hz
    · rw [← hz, zero_mul, zero_mul]
    have hp := prod_le_prod₀ (s := univ) (fun i _ => hr x z i (y i))
      (fun i _ => hrow x z hz i (y i))
    rw [prod_const, card_univ, Fintype.card_fin] at hp
    exact mul_le_mul_of_nonneg_left hp hz.le
  have hsum := sum_le_sum (s := univ) fun z _ => h z
  rw [← sum_mul] at hsum
  refine hsum.trans ((mul_le_mul_of_nonneg_right (hl x) (pow_nonneg hC d)).trans_eq ?_)
  unfold C ref
  rw [div_pow, ← exp_nat_mul, exp_add,
    show (d : ℝ) * ((2 / 1000000000) * q) = 2 / 1000000000 * d * q by ring,
    div_eq_mul_inv]
  ring

/-- Counting the words that fail (19) gives (21) at a fixed level. -/
theorem exceptional_mass [Nonempty A] (q : ℕ) (m : (Fin d → A) → ℝ) :
    (∑ y ∈ univ.filter (fun y => m y < ref A d * exp (-(1/1000000000) * d * q)), m y) ≤
      exp (-(1/1000000000) * d * q) := by
  let R := exp (-(1/1000000000) * d * q)
  let S := univ.filter fun y => m y < ref A d * R
  have ht : 0 ≤ ref A d * R := by unfold ref R; positivity
  calc
    _ ≤ ∑ _y ∈ S, ref A d * R := sum_le_sum fun y hy => (mem_filter.mp hy).2.le
    _ ≤ ∑ _y : Fin d → A, ref A d * R :=
      sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => ht)
    _ = R := by
      unfold ref
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]


/-- Summing over observations recovers the law of the provisional list.
Only states with nonzero weight need normalized observation rows. -/
theorem sum_joint (hr : ∀ x z, w x z ≠ 0 → ∀ i, ∑ a, r x z i a = 1)
    (x : Fin q → Ω) : ∑ y, joint w r y x = ∑ z, w x z := by
  unfold joint
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : w x z = 0
  · simp [hz]
  rw [← mul_sum, ← Fintype.prod_sum (κ := fun _ : Fin d => A) (r x z)]
  simp [hr x z hz]

variable [Fintype Ω] [DecidableEq Ω]

/-- A product list has its base distribution in each coordinate. -/
theorem product_coordinate (ν : Ω → ℝ) (hν : ∑ a, ν a = 1) (i : Fin q) (b : Ω) :
    (∑ x : Fin q → Ω, if x i = b then ∏ j, ν (x j) else 0) = ν b := by
  let g := fun (j : Fin q) (a : Ω) => if j = i then (if a = b then ν a else 0) else ν a
  have heq (x : Fin q → Ω) : (if x i = b then ∏ j, ν (x j) else 0) = ∏ j, g j (x j) := by
    by_cases hx : x i = b
    · rw [ite_eq_left hx]
      apply prod_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        simp [g, hx]
      · simp [g, hj]
    · rw [ite_eq_right hx]
      exact (prod_eq_zero (mem_univ i) (by simp [g, hx])).symm
  simp_rw [heq]
  rw [← Fintype.prod_sum (κ := fun _ : Fin q => Ω) g, prod_eq_single i]
  · simp [g]
  · intro j _ hj
    simp [g, hj, hν]
  · simp

theorem avg_product (ν : Ω → ℝ) (hν : ∑ a, ν a = 1)
    (hq : 0 < q) (C : ℝ) (b : Ω) :
    Cap.avg (fun x : Fin q → Ω => C * ∏ j, ν (x j)) b = C * ν b := by
  have h (i : Fin q) :
      (∑ x : Fin q → Ω, if x i = b then C * ∏ j, ν (x j) else 0) = C * ν b := by
    conv_rhs => rw [← product_coordinate ν hν i b, mul_sum]
    apply sum_congr rfl
    intro x _
    split <;> simp
  unfold Cap.avg
  rw [sum_comm]
  simp_rw [h]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by positivity : (q : ℝ) ≠ 0)]

/-- Capping cannot increase the expected point mass. The list law may
be a subprobability, and the observation spaces can be arbitrary. -/
theorem posterior_average {Y : Type} [Fintype Y]
    (J : Y → (Fin q → Ω) → ℝ) (m : Y → ℝ) (ν : Ω → ℝ) {C M : ℝ}
    (hq : 0 < q) (hM : 0 ≤ M) (hJ : ∀ y x, 0 ≤ J y x)
    (hm : ∀ y, ∑ x, J y x = m y) (hν : ∀ a, 0 ≤ ν a) (hν1 : ∑ a, ν a = 1)
    (hdom : ∀ x, ∑ y, J y x ≤ C * ∏ j, ν (x j)) (b : Ω) :
    ∑ y, m y * Cap.capped (J y) (m y) M ν b ≤ C * ν b := by
  have hp (y : Y) : m y * Cap.capped (J y) (m y) M ν b ≤ Cap.avg (J y) b :=
    ((Cap.observation_law (J y) ν hq hM (hJ y) (hm y) hν
      (A := fun _ => True) (fun _ _ _ => trivial)).2 b).2.2.1
  refine (sum_le_sum (s := univ) fun y _ => hp y).trans ?_
  refine le_trans ?_ (avg_product ν hν1 hq C b).le
  unfold Cap.avg
  rw [← sum_div, sum_comm (s := univ) (t := univ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  by_cases hx : x i = b
  · simpa only [hx, ite_true] using hdom x
  · simp [hx]


/-- Upper bound with the likelihood constant of the list law. At fixed
tuples it is valid before averaging over any choice of the parity labels. -/
theorem joint_average (ν : Ω → ℝ) {C M : ℝ}
    (hq : 0 < q) (hM : 0 ≤ M) (hν : ∀ a, 0 ≤ ν a) (hν1 : ∑ a, ν a = 1)
    (hw : ∀ x z, 0 ≤ w x z) (hr : ∀ x z i a, 0 ≤ r x z i a)
    (hr1 : ∀ x z, w x z ≠ 0 → ∀ i, ∑ a, r x z i a = 1)
    (hl : ∀ x, ∑ z, w x z ≤ C * ∏ j, ν (x j)) (b : Ω) :
    let m := fun y => ∑ x, joint w r y x
    ∑ y, m y * Cap.capped (joint w r y) (m y) M ν b ≤ C * ν b := by
  intro m
  exact posterior_average (joint w r) m ν hq hM (joint_nonneg w r hw hr)
    (fun _ => rfl) hν hν1 (fun x => (sum_joint w r hr1 x).trans_le (hl x)) b

/-- The mass test for the actual posterior can fail only on observations
of total weight bounded by the term of (21) corresponding to this level. -/
theorem low_cap_probability [Nonempty A] (ν : Ω → ℝ)
    (hq : 0 < q) (hd : 1004017 ≤ d) (hν : ∀ a, 0 < ν a) (hν1 : ∑ a, ν a = 1)
    (hw : ∀ x z, 0 ≤ w x z) (hr : ∀ x z i a, 0 ≤ r x z i a)
    (hl : ∀ x, ∑ z, w x z ≤ exp ((1/10^35) * q) * ∏ j, ν (x j))
    (hrow : ∀ x z, 0 < w x z → ∀ i a,
      r x z i a ≤ exp ((2/1000000000) * q) / Fintype.card A) :
    let m := fun y => ∑ x, joint w r y x
    let M := exp (0.0001 * d)
    (∑ y ∈ univ.filter (fun y =>
      (∑ b, Cap.capped (joint w r y) (m y) M ν b) < 99/100), m y) ≤
      exp (-(1/1000000000) * d * q) := by
  intro m M
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (exceptional_mass q m)
  · intro y hy
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    apply lt_of_not_ge
    intro hobs
    exact (mem_filter.mp hy).2.not_ge (Cap.observation_mass (joint w r y) ν hq hd
      (by unfold ref; positivity : 0 < ref A d)
      (joint_nonneg w r hw hr y) rfl hν hν1 hobs (joint_dom w r ν hw hr hl hrow y))
  · exact fun y _ _ => sum_nonneg fun x _ => joint_nonneg w r hw hr y x


end Cube1035.Likelihood
end

/- Picks -/
section
namespace Cube1035.Model
open Finset Draw Levels Rows
noncomputable section

def slots {I : Type} (S : Finset I) (d : ℕ) (h : d ≤ S.card) : Fin d ↪ I :=
  ((Fin.castLEEmb (show d ≤ Fintype.card (↥S) by simpa using h)).trans
    (Fintype.equivFin (↥S)).symm.toEmbedding).trans (Function.Embedding.subtype _)

lemma slots_mem {I : Type} (S : Finset I) (d : ℕ) (h : d ≤ S.card) (i : Fin d) :
    slots S d h i ∈ S :=
  ((Fintype.equivFin (↥S)).symm
    (Fin.castLEEmb (show d ≤ Fintype.card (↥S) by simpa using h) i)).property

variable {n k l : ℕ}

abbrev ListAt (j : Level n) := Fin (q n j.val) → Right n × Right n
abbrev Tu (n l : ℕ) := Tuples (Index n) (Left n) l
abbrev Outcomes (n : ℕ) := Triple n → Option (Right n × Right n)
abbrev Reading (n : ℕ) := Fin n → Left n

def order (v : Right n) : Fin n ≃ ↥(neigh v) :=
  Fintype.equivOfCardEq (by simp [card_neigh])

def readAt (v : Right n) (x : Left n → Left n) : Reading n :=
  fun i => x (order v i).val

/-- The order of selection depends on the set of active locations alone. -/
def takePairs (v : Right n) (j : Level n) (S : Finset (Triple n))
    (b : Triple n → Right n × Right n) : ListAt j :=
  if h : q n j.val ≤ S.card then fun i => b (slots S _ h i)
  else fun _ => (v,v)

def picks (v : Right n) (j : Level n) (z : Ω n l) : ListAt j :=
  takePairs v j (candidates v j z) (fun i => (z.2 i).getD (v,v))

lemma chosen {v : Right n} {j : Level n} {z : Ω n l}
    (h : q n j.val ≤ (candidates v j z).card) (i : Fin (q n j.val)) :
    ∃ a ∈ candidates v j z, z.2 a = some (picks v j z i) := by
  let a := slots (candidates v j z) _ h i
  have ha : a ∈ candidates v j z := slots_mem _ _ _ _
  have he : (z.2 a).isSome := (mem_filter.mp ha).2
  refine ⟨a,ha,?_⟩
  change z.2 a = some (takePairs _ _ _ _ i)
  rw [takePairs,dite_eq_left h]
  change z.2 a = some ((z.2 a).getD (v,v))
  cases e : z.2 a with
  | none => simp [e] at he
  | some w => rfl

namespace Input
variable (H : Input n) (hl : k+1 ≤ 10^14) {c : ℝ}

theorem picks_allowed (hc : 0 < c) {μ : Right n → ℝ} (hμ : μ ∈ ArrayLaw.domain n)
    {z : Ω n (k+1)} {v : Right n} {j : Level n} (he : H.event z v j)
    (x : Left n → Left n)
    (hr : ∀ i, H.r hl c z μ (order v i).val (readAt v x i) ≠ 0)
    (d : Fin (q n j.val)) :
    (picks v j z d).1 ∈ allowed H.R v x ∧ (picks v j z d).2 ∈ allowed H.R v x := by
  classical
  obtain ⟨b,hb,hz⟩ := chosen (H.good_right z he.1) d
  have hp (u : Left n) (hu : u ∈ neigh v) :
      H.R (x u) (picks v j z d).1 ∧ H.R (x u) (picks v j z d).2 := by
    have hn : H.r hl c z μ u (x u) ≠ 0 := by
      simpa only [readAt,Equiv.apply_symm_apply] using hr ((order v).symm ⟨u,hu⟩)
    have hpos := (H.r_pos hl hc z hμ u (x u)).mp
      (lt_of_le_of_ne ((H.r_law hl hc z hμ u).1 _) hn.symm)
    have hh := H.available hl z hμ he hu hpos hb
    rw [hz] at hh
    exact hh
  exact ⟨mem_filter.mpr ⟨mem_univ _, fun u hu => (hp u hu).1⟩,
    mem_filter.mpr ⟨mem_univ _, fun u hu => (hp u hu).2⟩⟩

end Input
end
end Cube1035.Model
end

/- Hidden -/
section
namespace Cube1035.Model.Input
open Finset Draw Levels Rows Likelihood
noncomputable section

variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14) {c : ℝ}
variable (α : Tu n (k+1)) (v : Right n) (j : Level n)
variable {μ : Right n → ℝ}

def restricted (μ : Right n → ℝ) (x : ListAt j) (b : Outcomes n) : ℝ := by
  classical
  exact if H.event (α,b) v j ∧ picks v j (α,b) = x
    then product ((H.scheme hl).draw μ α) b else 0

def readingLaw (c : ℝ) (μ : Right n → ℝ) (_x : ListAt j) (b : Outcomes n) (i : Fin n) :=
  H.r hl c (α,b) μ (order v i).val

def infer (c : ℝ) (y : Reading n) : Kernel n where
  len := q n j.val
  J μ := joint (H.restricted hl α v j μ) (H.readingLaw hl α v j c μ) y
  T := ref (Left n) n

theorem restricted_nonneg (hμ : μ ∈ ArrayLaw.domain n) (x : ListAt j) (b : Outcomes n) :
    0 ≤ H.restricted hl α v j μ x b := by
  obtain ⟨hA,hB⟩ := H.both
  unfold restricted
  split
  · exact product_nonneg ((H.scheme hl).draw_nonneg hμ α) b
  · exact le_rfl

theorem restricted_event {x : ListAt j} {b : Outcomes n}
    (h : H.restricted hl α v j μ x b ≠ 0) : H.event (α,b) v j ∧ picks v j (α,b) = x := by
  unfold restricted at h
  split at h
  · assumption
  · contradiction

theorem restricted_support (hμ : μ ∈ ArrayLaw.domain n) {ρ : Right n → ℝ}
    (hρ : ρ ∈ ArrayLaw.domain n) (x : ListAt j) (b : Outcomes n) :
    0 < H.restricted hl α v j μ x b ↔ 0 < H.restricted hl α v j ρ x b := by
  obtain ⟨hA,hB⟩ := H.both
  have h := (H.scheme hl).w_support hμ hρ (α,b)
  simp only [Scheme.w,mul_pos_iff_of_pos_left (Balance.uniform_pos _)] at h
  unfold restricted
  split
  · exact h
  · exact Iff.rfl

theorem continuous_restricted (x : ListAt j) (b : Outcomes n) :
    ContinuousOn (fun μ => H.restricted hl α v j μ x b) (ArrayLaw.domain n) := by
  obtain ⟨hA,hB⟩ := H.both
  by_cases h : H.event (α,b) v j ∧ picks v j (α,b) = x
  · simp only [restricted,ite_eq_left h]
    exact continuousOn_finsetProd univ fun i _ =>
      (H.scheme hl).continuous_draw (fun _ hμ => hμ) i α (b i)
  · simp only [restricted,ite_eq_right h]
    exact continuousOn_const

variable (hc : 0 < c)
include hc in
theorem infer_nonneg (hμ : μ ∈ ArrayLaw.domain n) (y : Reading n) (x : ListAt j) :
    0 ≤ (H.infer hl α v j c y).J μ x :=
  joint_nonneg _ _ (H.restricted_nonneg hl α v j hμ)
    (fun _ b i => (H.r_law hl hc (α,b) hμ (order v i).val).1) y x

include hc in
theorem infer_allowed (hμ : μ ∈ ArrayLaw.domain n) (f : Left n → Left n)
    (x : ListAt j) (hx : (H.infer hl α v j c (readAt v f)).J μ x ≠ 0) :
    ∀ i, (x i).1 ∈ allowed H.R v f ∧ (x i).2 ∈ allowed H.R v f := by
  refine joint_support (H.restricted hl α v j μ) (H.readingLaw hl α v j c μ) (readAt v f) x
    (P := fun b => b.1 ∈ allowed H.R v f ∧ b.2 ∈ allowed H.R v f) ?_ hx
  intro b hw hr i
  obtain ⟨he,rfl⟩ := H.restricted_event hl α v j hw
  exact H.picks_allowed hl hc hμ he f hr i

include hc in
theorem continuous_joint (y : Reading n) (x : ListAt j) :
    ContinuousOn (fun μ => (H.infer hl α v j c y).J μ x) (ArrayLaw.domain n) :=
  continuousOn_finsetSum univ fun b _ =>
    (H.continuous_restricted hl α v j x b).mul
      (continuousOn_finsetProd univ fun i _ => H.continuous_r hl hc (α,b) (order v i).val (y i))

end
end Cube1035.Model.Input
end

/- BoostNum -/
section
/-! Numeric bounds for the level-zero rows and the boost in §3. -/
namespace Cube1035.Model

noncomputable def t (n : ℕ) : ℝ :=
  (n : ℝ) ^ (0.0001 : ℝ) / Fintype.card (Left n)

namespace Input

open Finset Real Levels

variable {n : ℕ} (H : Input n)

private theorem q_zero_log (hlog : 10^5 ≤ log (n : ℝ)) :
    (q n 0 : ℝ) ≤ 2 * 10^6 * log (n : ℝ) := by
  have hl : 0 ≤ log (n : ℝ) := by linarith only [hlog]
  rw [q_zero]
  exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith only [hlog])

include H

private theorem dim_lower : (1000000 : ℝ) ≤ n := by exact_mod_cast H.hn

private theorem dim_pos : 0 < (n : ℝ) := by linarith only [H.dim_lower]

theorem t_pos : 0 < t n := by
  obtain ⟨hA,_⟩ := H.both
  exact div_pos (rpow_pos_of_pos H.dim_pos _) (by positivity)

theorem t_le : t n ≤ (n : ℝ) / Fintype.card (Left n) := by
  unfold t
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [rpow_def_of_pos H.dim_pos]
  exact (le_log_iff_exp_le H.dim_pos).mp (by
    linarith only [log_nonneg (show 1 ≤ (n : ℝ) by linarith only [H.dim_lower])])

theorem change_bound (Δ : Left n → ℝ)
    (hΔ : ∑ a, Δ a ≤ 2 * (Fintype.card (Left n) : ℝ) / (n : ℝ)^40) :
    n * (t n * ∑ a, Δ a) ≤ 1 / 10^90 := by
  obtain ⟨hA,_⟩ := H.both
  have hn := H.dim_pos
  have hN : 0 < (Fintype.card (Left n) : ℝ) := by positivity
  calc
    _ ≤ (n : ℝ) * (t n * (2 * (Fintype.card (Left n) : ℝ) / (n : ℝ)^40)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΔ H.t_pos.le) hn.le
    _ ≤ (n : ℝ) * ((n : ℝ) / Fintype.card (Left n) *
        (2 * (Fintype.card (Left n) : ℝ) / (n : ℝ)^40)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right H.t_le (by positivity)) hn.le
    _ = 2 / (n : ℝ)^38 := by field_simp
    _ ≤ 1 / 10^90 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact le_trans (by norm_num : (2 : ℝ) * 10^90 ≤ 1000000^38)
        (pow_le_pow_left₀ (by norm_num) H.dim_lower _)

/-- The extra term in (8) can be absorbed into the exponent of (9). -/
theorem boost_bound (hlog : 10^5 ≤ log (n : ℝ)) (j : ℕ) :
    exp ((2/10^12) * (q n j : ℝ)) / Fintype.card (Left n) + t n * 2 ≤
      exp ((1/10^9) * (q n j : ℝ)) / Fintype.card (Left n) := by
  have hq : 10^6 * log (n : ℝ) ≤ (q n j : ℝ) :=
    (q_lower n).trans (by exact_mod_cast q_mono n (Nat.zero_le j))
  have h3 : 3 ≤ exp 2 := by linarith only [add_one_le_exp 2]
  have h (x : ℝ) (hx : 2 + x ≤ (1/10^9) * (q n j : ℝ)) :
      3 * exp x ≤ exp ((1/10^9) * (q n j : ℝ)) := by
    refine (mul_le_mul_of_nonneg_right h3 (exp_pos x).le).trans ?_
    rw [← exp_add]
    exact exp_le_exp.mpr hx
  conv_lhs =>
    rhs
    rw [t, div_mul_eq_mul_div, rpow_def_of_pos H.dim_pos]
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  linarith only [h ((2/10^12) * (q n j : ℝ)) (by linarith only [hlog,hq]),
    h (log (n : ℝ) * 0.0001) (by linarith only [hlog,hq])]

theorem boost_max {j : ℕ} (hj : j ≤ J n) :
    exp ((1/10^9) * (q n j : ℝ)) / Fintype.card (Left n) ≤
      exp (0.000002 * (n : ℝ)) / Fintype.card (Left n) := by
  have hq : (q n j : ℝ) ≤ 2000 * (n : ℝ) := by
    exact_mod_cast (q_mono n hj).trans (q_J_upper H.hn).le
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith only [hq])) (Nat.cast_nonneg _)

theorem base_lower (hlog : 10^5 ≤ log (n : ℝ)) :
    1 / ((n : ℝ) * Fintype.card (Left n)) ≤
      exp (-((1/10^35) * 10^8 * (q n 0 : ℝ))) / Fintype.card (Left n) := by
  rw [← div_div, exp_neg, ← one_div]
  refine div_le_div_of_nonneg_right (one_div_le_one_div_of_le (exp_pos _) ?_) (Nat.cast_nonneg _)
  exact (le_log_iff_exp_le H.dim_pos).mp (by linarith only [q_zero_log hlog, hlog])

theorem base_upper (hlog : 10^5 ≤ log (n : ℝ)) :
    exp ((2/10^12) * (q n 0 : ℝ)) / Fintype.card (Left n) ≤ t n := by
  rw [t, rpow_def_of_pos H.dim_pos]
  exact div_le_div_of_nonneg_right
    (exp_le_exp.mpr (by linarith only [q_zero_log hlog, hlog])) (Nat.cast_nonneg _)


end Input
end Cube1035.Model
end

/- Infer -/
section
namespace Cube1035.Model
open Finset Draw Levels Rows Likelihood
noncomputable section
variable {n k : ℕ}

private lemma sum_not_zero {I : Type} [Fintype I] {f g : I → ℝ}
    (h : ∀ i, 0 ≤ g i) (hf : ∀ i, f i ≠ 0 → g i ≠ 0) (hs : ∑ i, f i ≠ 0) :
    ∑ i, g i ≠ 0 := by
  obtain ⟨i,hi,he⟩ := exists_ne_zero_of_sum_ne_zero hs
  exact (lt_of_lt_of_le (lt_of_le_of_ne (h i) (hf i he).symm)
    (single_le_sum (f := g) (fun j _ => h j) hi)).ne'

namespace Input
variable (H : Input n) (hl : k+1 ≤ 10^14)
variable (α : Tu n (k+1)) (v : Right n) (j : Level n) (y : Reading n)
variable {μ ρ : Right n → ℝ}

theorem joint_support_const (hμ : μ ∈ ArrayLaw.domain n) (hρ : ρ ∈ ArrayLaw.domain n)
    (x : ListAt j) (hx : (H.infer hl α v j (t n) y).J μ x ≠ 0) :
    (H.infer hl α v j (t n) y).J ρ x ≠ 0 := by
  unfold infer at hx ⊢
  simp only [joint] at hx ⊢
  refine sum_not_zero (fun b => mul_nonneg (H.restricted_nonneg hl α v j hρ x b)
    (prod_nonneg fun i _ => (H.r_law hl H.t_pos (α,b) hρ (order v i).val).1 (y i)))
    (fun b hb => ?_) hx
  have hw := lt_of_le_of_ne (H.restricted_nonneg hl α v j hμ x b) (left_ne_zero_of_mul hb).symm
  refine mul_ne_zero ((H.restricted_support hl α v j hμ hρ x b).mp hw).ne' ?_
  apply prod_ne_zero_iff.mpr
  intro i hi
  have ha := (prod_ne_zero_iff.mp (right_ne_zero_of_mul hb)) i hi
  exact ((H.r_support hl H.t_pos (α,b) hμ hρ (order v i).val (y i)).mp
    (lt_of_le_of_ne ((H.r_law hl H.t_pos (α,b) hμ (order v i).val).1 _) ha.symm)).ne'

theorem regular_infer : (H.infer hl α v j (t n) y).Regular (ArrayLaw.domain n) := by
  refine ⟨fun _ hμ => H.infer_nonneg hl α v j H.t_pos hμ y,
    H.continuous_joint hl α v j H.t_pos y,?_⟩
  by_cases h : ∃ μ ∈ ArrayLaw.domain n, (H.infer hl α v j (t n) y).mass μ ≠ 0
  · obtain ⟨μ,hμ,he⟩ := h
    right
    exact fun ρ hρ => sum_not_zero (H.infer_nonneg hl α v j H.t_pos hρ y)
      (H.joint_support_const hl α v j y hμ hρ) he
  · exact Or.inl fun μ hμ => by_contra fun he => h ⟨μ,hμ,he⟩

def emptyKernel (n : ℕ) : Kernel n := ⟨0,fun _ _ => 0,1⟩

def decoder (z : Ω n (k+1)) (v : Right n) (y : Reading n) : Kernel n := by
  classical
  exact if he : ∃ j, H.event z v j then H.infer hl z.1 v he.choose (t n) y else emptyKernel n

variable (z : Ω n (k+1))

theorem decoder_eq (he : H.event z v j) :
    H.decoder hl z v y = H.infer hl z.1 v j (t n) y := by
  have h : ∃ i, H.event z v i := ⟨j,he⟩
  rw [decoder,dite_eq_left h,H.unique_event z h.choose_spec he]

theorem regular_decoder : (H.decoder hl z v y).Regular (ArrayLaw.domain n) := by
  unfold decoder
  split
  · exact H.regular_infer hl _ _ _ _
  · exact ⟨fun _ _ _ => le_rfl, fun _ => continuousOn_const,
      .inl fun μ _ => by simp [Kernel.mass,emptyKernel]⟩

/-- The complete finite law of the auxiliary experiment and inference rule. -/
def L : ArrayLaw n (Ω n (k+1)) where
  w := (H.scheme hl).w
  p := H.p hl
  Δ := H.Δ hl
  t := t n
  k z v x := H.decoder hl z v (readAt v x)

theorem localData (μ : Right n → ℝ) : OnNeighbors ((H.L hl).data μ z) := by
  intro w f g h
  have he : readAt w f = readAt w g :=
    funext fun i => h _ (order w i).property
  change (H.decoder hl z w (readAt w f)).obs μ = (H.decoder hl z w (readAt w g)).obs μ
  rw [he]

end Input
end
end Cube1035.Model
end

/- Mask -/
section
/-!
Independent activation bits and latent values for the optional draws in §2.
The latent values at inactive indices are integrated out.
-/

namespace Cube1035.Draw
open Finset Rows
noncomputable section

variable {I B : Type}

def mask (a : I → Bool) (b : I → B) (i : I) : Option B :=
  if a i then some (b i) else none

def coin (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

theorem coin_nonneg {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (b : Bool) : 0 ≤ coin p b := by
  cases b
  · exact sub_nonneg.mpr hp.2
  · exact hp.1

theorem sum_coin (p : ℝ) : ∑ b, coin p b = 1 := by
  rw [Fintype.sum_bool]
  simp [coin]

@[simp] theorem mask_isSome (a : I → Bool) (b : I → B) (i : I) :
    (mask a b i).isSome = a i := by
  unfold mask
  cases a i <;> rfl

variable [Fintype I] [DecidableEq I] [Fintype B]

open scoped Classical in
theorem mask_mass (p : I → ℝ) (P : I → B → ℝ) (hP : ∀ i, ∑ b, P i b = 1)
    (y : I → Option B) :
    (∑ a, product (fun i => coin (p i)) a *
      ∑ b, if mask a b = y then product P b else 0) =
      product (fun i => optional (p i) (P i)) y := by
  let R := fun i (c : Bool) b =>
    if (if c then some b else none) = y i then P i b else 0
  have inner (a : I → Bool) :
      (∑ b, if mask a b = y then product P b else 0) =
        ∏ i, ∑ b, R i (a i) b := by
    rw [Fintype.prod_sum (κ := fun _ : I => B) (fun i b => R i (a i) b)]
    refine sum_congr rfl fun b _ => ?_
    split
    · next he =>
      exact prod_congr rfl fun i _ => (ite_eq_left (congrFun he i)).symm
    · next he =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp he
      exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
  have outer (i : I) :
      (∑ c, coin (p i) c * ∑ b, R i c b) = optional (p i) (P i) (y i) := by
    rw [Fintype.sum_bool]
    cases he : y i <;> simp [coin,R,he,hP,optional]
  simp_rw [inner, product, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : I => Bool) (fun i c => coin (p i) c * ∑ b, R i c b)]
  exact prod_congr rfl fun i _ => outer i

/-- The joint optional law is the pushforward of two independent products. -/
theorem sum_mask (p : I → ℝ) (P : I → B → ℝ) (hP : ∀ i, ∑ b, P i b = 1)
    (F : (I → Option B) → ℝ) :
    (∑ y, product (fun i => optional (p i) (P i)) y * F y) =
      ∑ a, product (fun i => coin (p i)) a * ∑ b, product P b * F (mask a b) := by
  classical
  simp_rw [← mask_mass p P hP, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum]
  congr 1
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp [ite_mul]

end
end Cube1035.Draw
end

/- Injection -/
section
/-! Project a finite product law to a list of distinct coordinates. -/

namespace Cube1035.Draw
open Finset Rows

variable {I B J : Type} [Fintype I] [Fintype J] [Fintype B]
  [DecidableEq I] [DecidableEq J] [DecidableEq B]

omit [DecidableEq J] in
theorem injection_mass (P : I → B → ℝ) (hP : ∀ i, ∑ b, P i b = 1)
    (f : J ↪ I) (x : J → B) :
    (∑ b : I → B, if (fun j => b (f j)) = x then product P b else 0) =
      ∏ j, P (f j) (x j) := by
  let S := univ.map f
  let g : J → ↥S := fun j => ⟨f j,mem_map.mpr ⟨j,mem_univ _,rfl⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · exact fun _ _ h => f.injective (congrArg Subtype.val h)
    · intro i
      obtain ⟨j,_,hj⟩ := mem_map.mp i.property
      exact ⟨j,Subtype.ext hj⟩
  let e := Equiv.ofBijective g hg
  have he (j : J) : (e j).val = f j := rfl
  let y := fun i : ↥S => x (e.symm i)
  have iff_eq (b : I → B) : (fun j => b (f j)) = x ↔ (fun i : ↥S => b i.val) = y := by
    constructor
    · intro h
      funext i
      simpa only [y, ← he, e.apply_symm_apply] using congrFun h (e.symm i)
    · intro h
      funext j
      simpa only [y, he, e.symm_apply_apply] using congrFun h (e j)
  have h := projection hP S y
  rw [sum_filter, ← Equiv.prod_comp e] at h
  simpa only [iff_eq, y, he, e.symm_apply_apply] using h

theorem injection_sum (P : I → B → ℝ) (hP : ∀ i, ∑ b, P i b = 1)
    (f : J ↪ I) (F : (J → B) → ℝ) :
    (∑ b : I → B, product P b * F (fun j => b (f j))) =
      ∑ x, (∏ j, P (f j) (x j)) * F x := by
  let part := fun b : I → B => fun j => b (f j)
  rw [← sum_fiberwise_of_maps_to (g := part) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun x _ => ?_
  rw [← injection_mass P hP f x, ← sum_filter, sum_mul]
  exact sum_congr rfl fun b hb =>
    congrArg (fun z => product P b * F z) (mem_filter.mp hb).2

end Cube1035.Draw
end

/- Marginalize -/
section
namespace Cube1035.Model.Input
open Finset Draw Levels Rows Likelihood Balance
noncomputable section
open scoped Classical

variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14)
variable (μ : Right n → ℝ) (v : Right n) (j : Level n)

def term (z : Ω n (k+1)) (y : Reading n) :=
  ∏ i, H.r hl (t n) z μ (order v i).val (y i)

def jointMass (α : Tu n (k+1)) (y : Reading n) :=
  (H.infer hl α v j (t n) y).mass μ

theorem marginal (α : Tu n (k+1)) (y : Reading n) :
    H.jointMass hl μ v j α y =
    ∑ b : Outcomes n, if H.event (α,b) v j then
      product ((H.scheme hl).draw μ α) b * H.term hl μ v (α,b) y else 0 := by
  change (∑ x : ListAt j, joint (H.restricted hl α v j μ)
    (H.readingLaw hl α v j (t n) μ) y x) = _
  simp only [joint,readingLaw]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  by_cases he : H.event (α,b) v j
  · simp only [restricted,he,true_and,ite_true,ite_mul,zero_mul]
    rw [sum_ite_eq,ite_eq_left (mem_univ _)]
    rfl
  · simp [restricted,he]

theorem read_sum (hμ : μ ∈ ArrayLaw.domain n) (z : Ω n (k+1)) (F : Reading n → ℝ) :
    (∑ x, product (H.r hl (t n) z μ) x * F (readAt v x)) =
    ∑ y, H.term hl μ v z y * F y := by
  let f := (order v).toEmbedding.trans (Function.Embedding.subtype _)
  exact injection_sum _ (fun u => (H.r_law hl H.t_pos z hμ u).2.1) f F

/-- Integrate a statistic on E_j against the unnormalized observation law.
The statistic can only see the tuples and the d observed labels. -/
theorem integrate (hμ : μ ∈ ArrayLaw.domain n)
    (F : Tu n (k+1) → Reading n → ℝ) :
    (∑ z : Ω n (k+1), (H.scheme hl).w μ z *
        ∑ x, product (H.r hl (t n) z μ) x *
          (if H.event z v j then F z.1 (readAt v x) else 0)) =
    ∑ α, uniform (Tu n (k+1)) * ∑ y, H.jointMass hl μ v j α y * F α y := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun α _ => ?_
  simp only [Scheme.w, mul_assoc]
  rw [←mul_sum]
  refine congrArg (fun r => uniform (Tu n (k+1)) * r) ?_
  have h (b : Outcomes n) := H.read_sum hl μ v hμ (α,b)
    (fun y => if H.event (α,b) v j then F α y else 0)
  simp_rw [h,H.marginal hl μ v j α,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun b _ => ?_
  by_cases he : H.event (α,b) v j <;> simp [he,mul_assoc]

theorem jointMass_nonneg (hμ : μ ∈ ArrayLaw.domain n) (α : Tu n (k+1)) (y : Reading n) :
    0 ≤ H.jointMass hl μ v j α y :=
  sum_nonneg fun x _ => H.infer_nonneg hl α v j H.t_pos hμ y x

def atLevel (b c : Right n) (α : Tu n (k+1)) : ℝ :=
  ∑ y, H.jointMass hl μ v j α y * ((H.infer hl α v j (t n) y).obs μ).weight n μ b c

theorem integrated_weight (hμ : μ ∈ ArrayLaw.domain n) (b c : Right n) :
    (∑ z : Ω n (k+1), (H.L hl).w μ z *
      ∑ x, product ((H.L hl).adjusted μ z) x *
        (if H.event z v j then ((H.L hl).data μ z v x).weight n μ b c else 0)) =
    ∑ α, uniform (Tu n (k+1)) * H.atLevel hl μ v j b c α := by
  refine Eq.trans ?_ (H.integrate hl μ v j hμ
    (fun α y => ((H.infer hl α v j (t n) y).obs μ).weight n μ b c))
  refine sum_congr rfl fun z _ => congrArg (fun w => (H.L hl).w μ z * w)
    (sum_congr rfl fun x _ => ?_)
  by_cases h : H.event z v j
  · simp only [ite_eq_left h]
    change _ * ((H.decoder hl z v (readAt v x)).obs μ).weight n μ b c = _
    rw [H.decoder_eq hl v j _ z h]
    rfl
  · simp [h]

end
end Cube1035.Model.Input
end

/- ListLaw -/
section
/-!
At a fixed auxiliary tuple the event selecting a level can only decrease
the probability of a specified list. The list locations depend on which
triples are active, so we first condition on every activation bit.
-/

namespace Cube1035.Model
open Finset Draw Levels Rows Likelihood
noncomputable section
variable {n k l : ℕ}

theorem candidates_mask (α : Tu n l) (v : Right n) (j : Level n)
    (a : Triple n → Bool) (b : Triple n → Right n × Right n) :
    candidates v j (α,mask a b) = (pool v j).filter fun i => a i := by
  simp only [candidates, mask_isSome]

theorem picks_mask (α : Tu n l) (v : Right n) (j : Level n)
    (a : Triple n → Bool) (b : Triple n → Right n × Right n)
    (h : q n j.val ≤ ((pool v j).filter fun i => a i).card) :
    picks v j (α,mask a b) = fun i => b (slots _ _ h i) := by
  rw [picks, candidates_mask, takePairs, dite_eq_left h]
  funext i
  have ha := (mem_filter.mp (slots_mem _ _ h i)).2
  simp [mask,ha]

namespace Input
variable (H : Input n) (hl : k+1 ≤ 10^14) (α : Tu n (k+1)) (v : Right n) (j : Level n)
variable {μ : Right n → ℝ}

/-- Within one pool the conditional pair distribution does not depend on location. -/
theorem pair_pool (μ : Right n → ℝ) (i : Triple n) (hi : i ∈ pool v j) :
    pair H.R ((H.scheme hl).entries i α) μ =
      pair H.R ((H.scheme hl).entries (v.val,key v.val,j) α) μ := by
  obtain ⟨w,g,t⟩ := i
  have hg : g = key v.val := (mem_filter.mp hi).2.1
  subst g
  rfl

open scoped Classical in
private theorem fixed_activation (x : ListAt j) (a : Triple n → Bool)
    (P : Triple n → Right n × Right n → ℝ) (Q : Right n × Right n → ℝ)
    (hp : ∀ i b, 0 ≤ P i b) (hp1 : ∀ i, ∑ b, P i b = 1)
    (hq : ∀ b, 0 ≤ Q b) (hpool : ∀ i ∈ pool v j, P i = Q) :
    (∑ b, product P b *
      (if H.event (α,mask a b) v j ∧ picks v j (α,mask a b) = x then 1 else 0)) ≤
      ∏ i, Q (x i) := by
  let S := (pool v j).filter fun i => a i
  by_cases hs : q n j.val ≤ S.card
  · let f := slots S _ hs
    have hf (i) : P (f i) = Q := hpool _ (mem_filter.mp (slots_mem _ _ hs i)).1
    have ht : (∑ b, if (fun i => b (f i)) = x then product P b else 0) = ∏ i, Q (x i) :=
      (injection_mass P hp1 f x).trans (prod_congr rfl fun i _ => congrFun (hf i) (x i))
    refine le_trans (sum_le_sum ?_) ht.le
    intro b _
    split
    · next he =>
      have he' : (fun i => b (f i)) = x := (picks_mask α v j a b hs).symm.trans he.2
      rw [mul_one, ite_eq_left he']
    · rw [mul_zero]
      exact ite_nonneg (product_nonneg hp b) le_rfl
  · have hn (b) : ¬(H.event (α,mask a b) v j ∧ picks v j (α,mask a b) = x) := by
      intro he
      have h := H.good_right (α,mask a b) he.1.1
      rw [candidates_mask] at h
      exact hs h
    simp only [ite_eq_right (hn _), mul_zero, sum_const_zero]
    exact prod_nonneg fun i _ => hq (x i)

theorem list_law (hμ : μ ∈ ArrayLaw.domain n) (x : ListAt j) :
    (∑ b, H.restricted hl α v j μ x b) ≤
      ∏ i, pair H.R ((H.scheme hl).entries (v.val,key v.val,j) α) μ (x i) := by
  classical
  obtain ⟨hA,hB⟩ := H.both
  let s := H.scheme hl
  let P := fun i => pair H.R (s.entries i α) μ
  let F := fun b : Outcomes n => if H.event (α,b) v j ∧ picks v j (α,b) = x then (1:ℝ) else 0
  have hp (i) (b) : 0 ≤ P i b := pair_nonneg _ _ _ (fun z => (Scheme.mu_pos hμ z).le)
    ((s.eq4 i hμ).1 α).1 b
  have hp1 (i) : ∑ b, P i b = 1 := sum_pair _ _ _ hμ.1 ((s.eq4 i hμ).1 α).1
  have he (b : Outcomes n) : H.restricted hl α v j μ x b =
      product (fun i => optional (s.rate i) (P i)) b * F b := by
    unfold restricted F
    rw [mul_ite, mul_one, mul_zero]
    rfl
  simp_rw [he]
  rw [sum_mask s.rate P hp1 F]
  let Q := P (v.val,key v.val,j)
  calc
    _ ≤ ∑ a, product (fun i => coin (s.rate i)) a * ∏ i, Q (x i) := by
      refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_
        (product_nonneg (fun i => coin_nonneg (s.prob i)) a)
      exact H.fixed_activation α v j x a P Q hp hp1 (hp _) (H.pair_pool hl α v j μ)
    _ = _ := by
      rw [← sum_mul, product_sum (fun i => sum_coin (s.rate i)), one_mul]

theorem list_dom (hμ : μ ∈ ArrayLaw.domain n) (x : ListAt j) :
    (∑ b, H.restricted hl α v j μ x b) ≤
      Real.exp ((1/10^35)*(q n j.val : ℝ)) * ∏ i, base μ (x i) := by
  obtain ⟨hA,hB⟩ := H.both
  have hξ := ((H.scheme hl).eq4 (v.val,key v.val,j) hμ).1 α
  have hm (b) := (Scheme.mu_pos hμ b).le
  refine (H.list_law hl α v j hμ x).trans
    (list_probability (base μ)
      (fun _ => pair H.R ((H.scheme hl).entries (v.val,key v.val,j) α) μ) ?_ x)
  intro i b
  refine ⟨pair_nonneg _ _ _ hm hξ.1 b, ?_⟩
  rw [mul_comm]
  exact pair_le _ _ _ hm hξ.1 hξ.2 b

end Input
end
end Cube1035.Model
end

/- RowBound -/
section
/-! Pointwise row bounds for the construction in §3, including overflow. -/
namespace Cube1035.Model.Input

open Draw Levels Rows Real

variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14) {μ : Right n → ℝ}

theorem good_row_le (hμ : μ ∈ ArrayLaw.domain n)
    {z : Ω n (k+1)} {u : Left n} {j : Level n} (hg : H.good u j z) (a : Left n) :
    (H.inspect hl u j).row μ z a ≤ exp ((2/10^12) * (q n j.val : ℝ)) /
      Fintype.card (Left n) := by
  have hb := H.good_row hl hμ hg
  by_cases hp : 0 < (H.inspect hl u j).row μ z a
  · exact (hb.2.2 a ((hb.2.1 a).mp hp)).2
  · exact (not_lt.mp hp).trans (by positivity)

variable (hlog : 10^5 ≤ log (n : ℝ)) (hμ : μ ∈ ArrayLaw.domain n)
include hlog hμ

/-- Equation (9) at the role's own height. -/
theorem r_level_bound {z : Ω n (k+1)} {u : Left n} {j : Level n}
    (hj : H.ht z u.val = j.val) (a : Left n) :
    H.r hl (t n) z μ u a ≤ exp ((1/10^9) * (q n j.val : ℝ)) /
      Fintype.card (Left n) := by
  refine (H.r_le hl H.t_pos z hμ u a).trans ?_
  rw [H.p_eq hl z hj]
  exact (add_le_add (H.good_row_le hl hμ (H.good_left z hj) a) le_rfl).trans
    (H.boost_bound hlog j.val)

/-- The global entry cap includes overflow, whose original row is uniform. -/
theorem hh (z : Ω n (k+1)) (u a : Left n) :
    H.r hl (t n) z μ u a ≤ exp (0.000002 * (n : ℝ)) / Fintype.card (Left n) := by
  by_cases h : H.ht z u.val ≤ J n
  · let j : Level n := ⟨_, Nat.lt_succ_of_le h⟩
    have he : H.ht z u.val = j.val := rfl
    exact (H.r_level_bound hl hlog hμ he a).trans (H.boost_max h)
  · refine (H.r_le hl H.t_pos z hμ u a).trans ?_
    rw [p, dite_eq_right h, Balance.uniform]
    refine le_trans ?_ ((H.boost_bound hlog 0).trans (H.boost_max (Nat.zero_le _)))
    exact add_le_add (div_le_div_of_nonneg_right (one_le_exp (by positivity))
      (Nat.cast_nonneg _)) le_rfl

/-- Around an event at level j, one extra level doubles q at most. -/
theorem event_row_bound {z : Ω n (k+1)} {v : Right n} {j : Level n}
    (he : H.event z v j) {u : Left n} (hu : u ∈ neigh v) (a : Left n) :
    H.r hl (t n) z μ u a ≤ exp ((2/1000000000) * (q n j.val : ℝ)) /
      Fintype.card (Left n) := by
  let l : Level n := ⟨_, Nat.lt_succ_of_le (he.2 u hu)⟩
  have hu' : H.ht z u.val = l.val := rfl
  have hd : H.ht z u.val ≤ H.ht z v.val + Height.ham u.val v.val :=
    Height.height_le_add _ _ _ _
  have hedge : Height.ham u.val v.val = 1 := mem_neigh.mp hu
  rw [hu', he.1, hedge] at hd
  have hq : (q n l.val : ℝ) ≤ 2 * (q n j.val : ℝ) := by
    exact_mod_cast (q_mono n hd).trans_eq (q_succ n j.val)
  refine (H.r_level_bound hl hlog hμ hu' a).trans ?_
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith only [hq])) (Nat.cast_nonneg _)

theorem T_le (z : Ω n (k+1)) (u a : Left n) : H.T hl μ u z a ≤ t n := by
  unfold T
  split
  · next hg => exact (H.good_row_le hl hμ hg a).trans (H.base_upper hlog)
  · exact H.t_pos.le

theorem p_zero_lower {z : Ω n (k+1)} {u a : Left n} (hz : H.ht z u.val = 0)
    (ha : a ∈ Panel.compatible H.R (observed u 0 z)) :
    1 / ((n : ℝ) * Fintype.card (Left n)) ≤ H.p hl z μ u a := by
  have he : H.ht z u.val = (0 : Level n).val := hz
  rw [H.p_eq hl z he]
  exact (H.base_lower hlog).trans ((H.good_row hl hμ (H.good_left z he)).2.2 a ha).1


end Cube1035.Model.Input
end

/- Certified -/
section
namespace Cube1035.Model.Input
open Finset Draw Levels Rows Likelihood Balance
noncomputable section
open scoped Classical

variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14)
variable {μ : Right n → ℝ} (v : Right n) (j : Level n)

theorem eq18 (hlog : 10^5 ≤ Real.log (n:ℝ)) (hμ : μ ∈ ArrayLaw.domain n)
    (α : Tu n (k+1)) (y : Reading n) (x : ListAt j) :
    (H.infer hl α v j (t n) y).J μ x ≤
      ref (Left n) n * Real.exp ((2/1000000000)*n*(q n j.val:ℝ) +
        (1/10^35)*(q n j.val:ℝ)) * ∏ i, base μ (x i) := by
  apply joint_dom (H.restricted hl α v j μ) (H.readingLaw hl α v j (t n) μ) _
    (H.restricted_nonneg hl α v j hμ)
    (fun _ b i => (H.r_law hl H.t_pos (α,b) hμ (order v i).val).1)
    (H.list_dom hl α v j hμ)
  exact fun _ _ hw i => H.event_row_bound hl hlog hμ
    (H.restricted_event hl α v j hw.ne').1 (order v i).property

def threshold (j : Level n) : ℝ :=
  ref (Left n) n * Real.exp (-(1/1000000000) * n * (q n j.val:ℝ))

def rare (μ : Right n → ℝ) (z : Ω n (k+1)) (x : Left n → Left n) : Prop :=
  H.event z v j ∧ H.jointMass hl μ v j z.1 (readAt v x) < threshold j

theorem certify (hlog : 10^5 ≤ Real.log (n:ℝ)) (hμ : μ ∈ ArrayLaw.domain n)
    {z : Ω n (k+1)} (he : H.event z v j) (x : Left n → Left n)
    (h : ¬H.rare hl v j μ z x) :
    ((H.L hl).data μ z v x).Valid n μ (allowed H.R v x) := by
  have hA := H.both.1
  change ((H.decoder hl z v (readAt v x)).obs μ).Valid _ _ _
  rw [H.decoder_eq hl v j _ z he]
  refine ⟨q_pos (by have := H.hn; omega) j.val,?_,
    H.infer_nonneg hl z.1 v j H.t_pos hμ (readAt v x),rfl,
    le_of_not_gt (fun hlt => h ⟨he,hlt⟩),H.eq18 hl v j hlog hμ z.1 (readAt v x),
    H.infer_allowed hl z.1 v j H.t_pos hμ x⟩
  change 0 < ref (Left n) n
  unfold ref
  positivity

theorem eq21 (hμ : μ ∈ ArrayLaw.domain n) :
    (∑ z : Ω n (k+1), (H.scheme hl).w μ z *
      Height.mass (product (H.r hl (t n) z μ)) (H.rare hl v j μ z)) ≤
    Real.exp (-(1/1000000000) * n * (q n j.val:ℝ)) := by
  have hA := H.both.1
  let F := fun (α : Tu n (k+1)) (y : Reading n) =>
    if H.jointMass hl μ v j α y < threshold j then (1:ℝ) else 0
  refine le_trans (le_of_eq (Eq.trans ?_ (H.integrate hl μ v j hμ F))) ?_
  · refine sum_congr rfl fun z _ => congrArg (fun r => (H.scheme hl).w μ z * r)
      (sum_congr rfl fun x _ => ?_)
    by_cases he : H.event z v j <;> simp [rare,F,he,mul_ite]
  · have h (α : Tu n (k+1)) :
        ∑ y, H.jointMass hl μ v j α y * F α y ≤
          Real.exp (-(1/1000000000) * n * (q n j.val:ℝ)) := by
      apply le_trans _ (exceptional_mass (A := Left n) (d := n) (q n j.val)
        (H.jointMass hl μ v j α))
      rw [sum_filter]
      refine sum_le_sum fun y _ => ?_
      unfold F threshold
      split <;> simp
    calc
      _ ≤ ∑ _ : Tu n (k+1), uniform (Tu n (k+1)) *
          Real.exp (-(1/1000000000) * n * (q n j.val:ℝ)) :=
        sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (h α) (uniform_pos _).le
      _ = _ := by rw [←sum_mul,sum_uniform,one_mul]

end
end Cube1035.Model.Input
end

/- RareNum -/
section
namespace Cube1035.Model
open Finset Levels Real
variable {n : ℕ}

theorem rare_small (hlog : 10^5 ≤ log (n:ℝ)) (j : Level n) :
    exp (-(1/1000000000) * n * (q n j.val:ℝ)) ≤ exp (-19*(n:ℝ)) := by
  have hq : (10^11:ℝ) ≤ q n j.val := by
    apply le_trans _ (Nat.cast_le.mpr (q_mono n (Nat.zero_le j.val)))
    linarith only [q_lower n,hlog]
  rw [exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    Nat.cast_nonneg n (α := ℝ)]

theorem rare_total (hn : 1000000 ≤ n) :
    (Fintype.card (Right n):ℝ) *
    (exp (-19*(n:ℝ)) + ∑ _ : Level n, exp (-19*(n:ℝ))) ≤ 1/400 := by
  have hd : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hcard : (Fintype.card (Right n):ℝ) ≤ exp (n:ℝ) := by
    have hb : (Fintype.card (Right n):ℝ) ≤ (2:ℝ)^n := by
      exact_mod_cast (show Fintype.card (Right n) ≤ 2^n by
        have := twice_right (show 0 < n by omega)
        omega)
    have h2 : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
    have hpow := pow_le_pow_left₀ (by norm_num) h2 n
    rw [←exp_nat_mul,mul_one] at hpow
    exact hb.trans hpow
  have hl : 1 + (Fintype.card (Level n):ℝ) ≤ 6*(n:ℝ) := by
    rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    linarith only [J_le_four hn,log_le_sub_one_of_pos hp,hd]
  rw [sum_const,card_univ,nsmul_eq_mul,←one_add_mul]
  apply le_trans (mul_le_mul hcard (mul_le_mul_of_nonneg_right hl (exp_pos _).le)
    (by positivity) (exp_pos _).le)
  rw [mul_left_comm,←exp_add,show (n:ℝ) + -19 * n = -(18*n) by ring,exp_neg,←div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  have hs : (1+9*(n:ℝ))^2 ≤ exp (18*(n:ℝ)) := by
    have h : 1+9*(n:ℝ) ≤ exp (9*n) := by linarith only [add_one_le_exp (9*n)]
    refine (pow_le_pow_left₀ (by positivity) h 2).trans_eq ?_
    rw [←exp_nat_mul]
    congr 1
    push_cast
    ring
  apply le_trans _ hs
  nlinarith only [hd,mul_le_mul_of_nonneg_left hd hp.le]

end Cube1035.Model
end

/- Small -/
section
/-! Small common neighborhoods in the second bad event of §2, equation (5).
https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1035-spanning-hypercube/proof.md

Fix the other auxiliary tuples and the activations. The observations in Z are
the pair values in the test and, if prescribed separately, one further pair.
-/

namespace Cube1035.Small

open Finset Real

variable {A Z : Type} [Fintype A] {k : ℕ}

/-- Multiplying the individual comparisons from (4), including one
additional factor for a possible prescribed pair outside the collection. -/
theorem prod_likelihood {I : Type} (s : Finset I) (p ν : I → ℝ) (q : ℝ)
    (hsize : (s.card : ℝ) ≤ 10^8*q + 1)
    (hp : ∀ j ∈ s, 0 ≤ p j) (hn : ∀ j ∈ s, 0 ≤ ν j)
    (hr : ∀ j ∈ s, p j ≤ exp (1/10^35) * ν j) :
    (∏ j ∈ s, p j) ≤ exp ((10^8*q+1)/10^35) * ∏ j ∈ s, ν j := by
  apply (prod_le_prod₀ hp hr).trans
  rw [prod_mul_distrib, prod_const, ← exp_nat_mul]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg hn)
  apply exp_le_exp.mpr
  linarith

/-- The number of ordered tuples whose entries all lie in S. -/
theorem count_tuples (S : Finset A) (k : ℕ) :
    (by classical exact (univ.filter (fun x : Fin k → A => ∀ i, x i ∈ S)).card) =
      S.card ^ k := by
  classical
  let T := univ.filter (fun x : Fin k → A => ∀ i, x i ∈ S)
  change T.card = _
  have he : (univ : Finset (Fin k → ↥S)).card = T.card := by
    refine card_bij (fun y _ i => (y i).val) ?_ ?_ ?_
    · intro y _
      exact mem_filter.mpr ⟨mem_univ _, fun i => (y i).property⟩
    · intro u _ v _ huv
      exact funext fun i => Subtype.ext (congrFun huv i)
    · intro x hx
      exact ⟨fun i => ⟨x i,(mem_filter.mp hx).2 i⟩, mem_univ _, rfl⟩
  rw [← he]
  simp

/-- Comparison of the unnormalised marginal at one fixed observation. -/
theorem pointwise (S : Finset A) (P : (Fin k → A) → ℝ) (m L : ℝ)
    (hr : ∀ x, P x ≤ exp L * m)
    (hs : ∀ x, P x ≠ 0 → ∀ i, x i ∈ S) :
    (∑ x, P x) ≤ (S.card : ℝ)^k * (exp L * m) := by
  classical
  let T := univ.filter (fun x : Fin k → A => ∀ i, x i ∈ S)
  have he : (∑ x ∈ T, P x) = ∑ x, P x := by
    refine sum_subset (subset_univ T) ?_
    intro x hx hxt
    exact by_contra fun hn => hxt (mem_filter.mpr ⟨hx, hs x hn⟩)
  rw [← he]
  calc
    _ ≤ ∑ _ ∈ T, exp L * m := sum_le_sum fun x _ => hr x
    _ = _ := by
      have hcard : T.card = S.card^k := count_tuples S k
      rw [sum_const, nsmul_eq_mul, hcard, Nat.cast_pow]

variable [Nonempty A]

theorem small_pointwise (S : Finset A) (P : (Fin k → A) → ℝ) (m L t : ℝ)
    (hm : 0 ≤ m) (hr : ∀ x, P x ≤ exp L * m)
    (hs : ∀ x, P x ≠ 0 → ∀ i, x i ∈ S)
    (hsmall : (S.card : ℝ) ≤ exp (-t) * (Fintype.card A : ℝ)) :
    (∑ x, P x) / (Fintype.card A : ℝ)^k ≤ exp (L - k*t) * m := by
  have hN : 0 < (Fintype.card A : ℝ)^k := by positivity
  apply (div_le_iff₀ hN).mpr
  apply (pointwise S P m L hr hs).trans
  have hp := pow_le_pow_left₀ (show 0 ≤ (S.card : ℝ) by positivity) hsmall k
  apply (mul_le_mul_of_nonneg_right hp (mul_nonneg (exp_pos L).le hm)).trans
  rw [mul_pow, ← exp_nat_mul, show L - (k:ℝ)*t = L + k*(-t) by ring, exp_add]
  exact le_of_eq (by ring)

/-- Average over all ordered tuples and compare on any set of observations
whose common neighborhood is small. -/
theorem small_on (S : Z → Finset A) (P : (Fin k → A) → Z → ℝ) (ν : Z → ℝ)
    (T : Finset Z) (L t : ℝ) (hn : ∀ z, 0 ≤ ν z)
    (hr : ∀ x z, P x z ≤ exp L * ν z)
    (hs : ∀ x z, P x z ≠ 0 → ∀ i, x i ∈ S z)
    (hsmall : ∀ z ∈ T, ((S z).card : ℝ) ≤ exp (-t) * (Fintype.card A : ℝ)) :
    (∑ x, ∑ z ∈ T, P x z) / (Fintype.card A : ℝ)^k ≤
      exp (L - k*t) * (∑ z ∈ T, ν z) := by
  rw [sum_comm, sum_div, mul_sum]
  exact sum_le_sum fun z hz => small_pointwise (S z) (fun x => P x z) (ν z) L t (hn z)
    (fun x => hr x z) (fun x => hs x z) (hsmall z hz)

/-- T may fix a prescribed observation. Its comparison mass is carried
through as a factor and need not equal one. -/
theorem small_cut (S : Z → Finset A) (P : (Fin k → A) → Z → ℝ) (ν : Z → ℝ)
    (T : Finset Z) (L t e ρ : ℝ) (hn : ∀ z, 0 ≤ ν z)
    (hr : ∀ x z, P x z ≤ exp L * ν z)
    (hs : ∀ x z, P x z ≠ 0 → ∀ i, x i ∈ S z)
    (hρ : (∑ z ∈ T, ν z) ≤ ρ)
    (he : L - k*t ≤ e) :
    (∑ x, ∑ z ∈ T.filter (fun z => ((S z).card : ℝ) ≤ exp (-t) * (Fintype.card A : ℝ)),
      P x z) / (Fintype.card A : ℝ)^k ≤ exp e * ρ := by
  apply (small_on S P ν _ L t hn hr hs (fun _ hz => (mem_filter.mp hz).2)).trans
  apply mul_le_mul (exp_le_exp.mpr he) _ (sum_nonneg fun z _ => hn z) (exp_pos e).le
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z _ _ => hn z)).trans hρ

theorem small_mass (S : Z → Finset A) (P : (Fin k → A) → Z → ℝ) (ν : Z → ℝ)
    (T : Finset Z) (q ρ : ℝ) (hq : 1 ≤ q) (hk : 10^14 ≤ k)
    (hn : ∀ z, 0 ≤ ν z)
    (hr : ∀ x z, P x z ≤ exp ((10^8*q + 1) / 10^35) * ν z)
    (hs : ∀ x z, P x z ≠ 0 → ∀ i, x i ∈ S z)
    (hρ : (∑ z ∈ T, ν z) ≤ ρ) :
    (∑ x, ∑ z ∈ T.filter (fun z =>
      ((S z).card : ℝ) ≤ exp (-(q/10^12)) * (Fintype.card A : ℝ)),
      P x z) / (Fintype.card A : ℝ)^k ≤ exp (-0.1*q) * ρ := by
  apply small_cut S P ν T _ (q/10^12) _ ρ hn hr hs hρ
  have hk' : (10:ℝ)^14 ≤ k := by exact_mod_cast hk
  have h := mul_le_mul_of_nonneg_right hk' (show 0 ≤ q/10^12 by linarith)
  linarith

theorem small_total [Fintype Z] (S : Z → Finset A) (P : (Fin k → A) → Z → ℝ)
    (ν : Z → ℝ) (q : ℝ) (hq : 1 ≤ q) (hk : 10^14 ≤ k)
    (hn : ∀ z, 0 ≤ ν z) (ht : (∑ z, ν z) = 1)
    (hr : ∀ x z, P x z ≤ exp ((10^8*q+1) / 10^35) * ν z)
    (hs : ∀ x z, P x z ≠ 0 → ∀ i, x i ∈ S z) :
    (∑ x, ∑ z, if ((S z).card : ℝ) ≤ exp (-(q/10^12)) * (Fintype.card A : ℝ)
      then P x z else 0) / (Fintype.card A : ℝ)^k ≤ exp (-0.1*q) := by
  simpa only [sum_filter, mul_one] using small_mass S P ν univ q 1 hq hk hn hr hs ht.le


end Cube1035.Small
end

/- PanelSmall -/
section
/-! Probability of a small common neighborhood at an odd role in §2.
We allow a restriction of the observation set and keep its reference mass,
as needed when one of the pair values is prescribed. -/

namespace Cube1035.Draw.Panel
open Finset Balance Rows Real
noncomputable section

variable {K I A B T : Type} {k : ℕ} [Fintype A] [Fintype B] [Fintype T]
    {s : Scheme K I A B (k+1)} {g : K} (P : Panel s g T)

def smallSet (R : A → B → Prop) (q : ℝ) (U : Finset (Obs T B)) : Finset (Obs T B) :=
  (U.filter fun y => ((active y).card : ℝ) ≤ 10^8*q).filter fun y =>
    ((compatible R y).card : ℝ) ≤ exp (-(q/10^12)) * (Fintype.card A : ℝ)

omit [Fintype B] in
theorem mem_smallSet (R : A → B → Prop) (q : ℝ) (U : Finset (Obs T B)) (y : Obs T B) :
    y ∈ smallSet R q U ↔ y ∈ U ∧ ((active y).card : ℝ) ≤ 10^8*q ∧
      ((compatible R y).card : ℝ) ≤ exp (-((1/10^12)*q)) * (Fintype.card A : ℝ) := by
  simp only [smallSet,mem_filter,and_assoc,show q/10^12 = 1/10^12*q by ring]

def reference (μ : B → ℝ) (y : Obs T B) : ℝ :=
  product (fun j => optional (s.rate (P.loc j)) (base μ)) y

variable [Nonempty B] {μ : B → ℝ} {M : ℝ}

theorem reference_nonneg (hμ : Admissible (1/10^40) M μ) (y : Obs T B) :
    0 ≤ P.reference μ y :=
  product_nonneg (fun j => optional_nonneg (s.prob (P.loc j)) (w := base μ)
    (fun b => div_nonneg (Scheme.mu_pos hμ b.2).le (by positivity))) y

theorem reference_sum [DecidableEq T] (hμ : Admissible (1/10^40) M μ) :
    ∑ y, P.reference μ y = 1 :=
  product_sum (fun j => sum_optional (s.rate (P.loc j)) (base_sum μ hμ.1))

variable [DecidableEq K] (α : Tuples K A (k+1))

omit [DecidableEq K] in
theorem scale_bounds (hμ : Admissible (1/10^40) M μ) (y : Obs T B) :
    0 ≤ P.scale α μ y ∧ P.scale α μ y ≤ P.reference μ y := by
  have h (j : T) : 0 ≤ P.fixed α μ j (y j) ∧
      P.fixed α μ j (y j) ≤ optional (s.rate (P.loc j)) (base μ) (y j) := by
    cases y j with
    | none => exact ⟨sub_nonneg.mpr (s.prob _).2,le_rfl⟩
    | some z =>
      have h0 := mul_nonneg (s.prob (P.loc j)).1
        (show 0 ≤ base μ z from div_nonneg (Scheme.mu_pos hμ z.2).le (by positivity))
      simp only [fixed,optional]
      split
      · exact ⟨h0,le_rfl⟩
      · exact ⟨le_rfl,h0⟩
  exact ⟨prod_nonneg fun j _ => (h j).1,
    prod_le_prod₀ (fun j _ => (h j).1) (fun j _ => (h j).2)⟩

omit [Nonempty B] in
theorem law_support {x : Fin (k+1) → A} {y : Obs T B} (h : P.law α μ x y ≠ 0) :
    ∀ i, x i ∈ compatible s.R y := by
  by_contra hn
  exact h (by rw [P.factorization,P.outside α y x hn,mul_zero])

variable [Fintype K] [Nonempty A]

theorem law_bound (hμ : Admissible (1/10^40) M μ) {q : ℝ}
    (x : Fin (k+1) → A) (y : Obs T B) (hc : ((active y).card : ℝ) ≤ 10^8*q) :
    P.law α μ x y ≤ exp ((10^8*q+1)/10^35) * P.reference μ y := by
  rcases (P.law_nonneg α hμ x y).eq_or_lt with hz | hz
  · rw [←hz]
    exact mul_nonneg (exp_pos _).le (P.reference_nonneg hμ y)
  have h := ((P.weights α hμ y).inside x (P.law_support α hz.ne')).2
  have hb := P.scale_bounds α hμ y
  rw [P.factorization, mul_comm]
  exact mul_le_mul (h.trans (exp_le_exp.mpr (by linarith only [hc]))) hb.2
    hb.1 (exp_pos _).le

/-- The reference law is retained on the right for extra restrictions on y.
The likelihood comparison only needs to hold for small activation counts. -/
theorem small_mass (hμ : Admissible (1/10^40) M μ) {q : ℝ}
    (hq : 1 ≤ q) (hk : 10^14 ≤ k+1) (U : Finset (Obs T B)) :
    (∑ y ∈ smallSet s.R q U, ∑ x, uniform (Fin (k+1) → A) * P.law α μ x y) ≤
      exp (-0.1*q) * ∑ y ∈ U, P.reference μ y := by
  let W := U.filter fun y => ((active y).card : ℝ) ≤ 10^8*q
  let L := fun x y => if ((active y).card : ℝ) ≤ 10^8*q then P.law α μ x y else 0
  have hL (x y) : L x y ≤ exp ((10^8*q+1)/10^35) * P.reference μ y := by
    unfold L
    split
    next hc => exact P.law_bound α hμ x y hc
    next => exact mul_nonneg (exp_pos _).le (P.reference_nonneg hμ y)
  have hs (x y) (h : L x y ≠ 0) : ∀ i, x i ∈ compatible s.R y := by
    apply P.law_support α (μ := μ)
    exact fun hz => h (by simp [L,hz])
  have hW : (∑ y ∈ W, P.reference μ y) ≤ ∑ y ∈ U, P.reference μ y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun y _ _ => P.reference_nonneg hμ y)
  refine le_trans (le_of_eq ?_) (Small.small_mass (compatible s.R) L (P.reference μ)
    W q _ hq hk (P.reference_nonneg hμ) hL hs hW)
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun y hy => ?_
  have hc := ((mem_smallSet s.R q U y).mp hy).2.1
  simp only [L,ite_eq_left hc,uniform,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  ring

theorem small_tail [DecidableEq T] (hμ : Admissible (1/10^40) M μ) {q : ℝ}
    (hq : 1 ≤ q) (hk : 10^14 ≤ k+1) :
    (∑ y ∈ smallSet s.R q univ, ∑ x, uniform (Fin (k+1) → A) * P.law α μ x y) ≤
      exp (-0.1*q) := by
  simpa only [P.reference_sum hμ, mul_one] using P.small_mass α hμ hq hk univ

end
end Cube1035.Draw.Panel
end

/- Consult -/
section
/-! Odd-side activation counts, §2 (5) in the spanning hypercube argument. -/

namespace Cube1035.Model
open Finset Draw Levels Rows
noncomputable section
variable {n : ℕ}

private def closeLevels (j : Level n) : Finset (Level n) :=
  univ.filter fun k => Nat.dist j.val k.val ≤ 1

private theorem close_sum (j : Level n) :
    (∑ k ∈ closeLevels j, 2 * (q n k.val : ℝ)) ≤ 7 * (q n j.val : ℝ) := by
  let S := (closeLevels j).image Fin.val
  have hs (i : ℕ) (hi : i ∈ S) : Nat.dist j.val i ≤ 1 := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hk).2
  have e : (∑ k ∈ closeLevels j, 2 * (q n k.val : ℝ)) = ∑ i ∈ S, 2 * (q n i : ℝ) :=
    (sum_image (f := fun i => 2 * (q n i : ℝ)) Fin.val_injective.injOn).symm
  rw [e]
  cases h : j.val with
  | zero =>
    have hsub : S ⊆ {0,1} := by
      intro i hi
      have hd := hs i hi
      rw [h,Nat.dist,Nat.zero_sub] at hd
      simp only [mem_insert, mem_singleton]
      omega
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    rw [Finset.sum_pair (by decide), q_succ n 0, Nat.cast_mul, Nat.cast_two]
    linarith [Nat.cast_nonneg (α := ℝ) (q n 0)]
  | succ i =>
    have hsub : S ⊆ {i,i+1,i+2} := by
      intro k hk
      have hd := hs k hk
      rw [h,Nat.dist] at hd
      simp only [mem_insert, mem_singleton]
      omega
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    rw [sum_insert (by simp), Finset.sum_pair (by omega), q_succ n (i+1), q_succ n i]
    push_cast
    linarith

/-- Sum the activation rates over the exact triples read at the odd role.
The three levels cost 1, 2, 4 times the current list length. -/
theorem consult_rate (hn : 1000000 ≤ n) (u : Left n) (j : Level n) :
    (∑ i ∈ consult u j, rate i) ≤ 801*2000*7*(q n j.val : ℝ) := by
  let S := Height.ball u.val (n/1000+1)
  let T := nearby (key u.val)
  let V : ℝ := (Height.ball u.val (n/1000)).card
  have hV : 0 < V := by
    have h := Height.card_ball_lower u.val (by omega)
    unfold V
    exact_mod_cast (show 0 < (Height.ball u.val (n/1000)).card by omega)
  have hs : (S.card : ℝ) ≤ 2000 * V := by
    unfold S V
    exact_mod_cast Height.card_ball_twothousand u.val
  have ht : (T.card : ℝ) ≤ 801 := by exact_mod_cast nearby_size (key u.val)
  have hsub : consult u j ⊆ S ×ˢ (T ×ˢ closeLevels j) := by
    intro i hi
    obtain ⟨hl,hk,hd⟩ := (mem_filter.mp hi).2
    refine mem_product.mpr ⟨Height.mem_ball.mpr hd,mem_product.mpr ⟨?_,?_⟩⟩
    · exact mem_nearby.mpr ((Keys.dist_comm _ _).trans_le (mem_nearby.mp hk))
    · exact mem_filter.mpr ⟨mem_univ _, hl⟩
  have hr (x : Word n) (g : Index n) (k : Level n) :
      rate (x,g,k) = 2 * (q n k.val : ℝ) / V := by
    simp only [rate,V,Height.card_ball_eq x u.val]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => (probability hn i).1)).trans ?_
  rw [sum_product]
  simp only [sum_product, hr, sum_const, nsmul_eq_mul]
  rw [← sum_div]
  have ht' := mul_le_mul ht (div_le_div_of_nonneg_right (close_sum j) hV.le)
    (div_nonneg (sum_nonneg fun _ _ => by positivity) hV.le) (by norm_num)
  calc
    _ ≤ (2000 * V) * (801 * (7 * (q n j.val : ℝ) / V)) := by
      exact mul_le_mul hs ht'
        (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sum_nonneg fun _ _ => by positivity) hV.le))
        (by positivity)
    _ = _ := by field_simp

end
end Cube1035.Model

namespace Cube1035.Draw
open Finset Rows
noncomputable section
variable {I B : Type} [Fintype I] [DecidableEq I] [Fintype B]

def activation (i : I) (z : Panel.Obs I B) : ℝ := if (z i).isSome then 1 else 0

omit [Fintype I] [DecidableEq I] [Fintype B] in
theorem activation_binary (i : I) (z : Panel.Obs I B) :
    activation i z = 0 ∨ activation i z = 1 := by
  unfold activation
  split <;> simp

omit [Fintype I] [DecidableEq I] [Fintype B] in
theorem sum_activation (S : Finset I) (z : Panel.Obs I B) :
    (∑ i : ↥S, activation i.val z) =
      ((Panel.active (fun i : ↥S => z i.val)).card : ℝ) := by
  simp [activation, Panel.active]

variable {P : I → Option (B × B) → ℝ} (hr : ∀ i, ∑ b, P i b = 1)

include hr in
theorem activation_mean (i : I) :
    (∑ z, product P z * activation i z) = 1 - P i none := by
  let f := fun j b => P j b * if j = i then (if b.isSome then 1 else 0) else 1
  have e (z : Panel.Obs I B) : product P z * activation i z = ∏ j, f j (z j) := by
    simp only [f,prod_mul_distrib, product, activation]
    rw [prod_eq_single i (f := fun j =>
      if j = i then (if (z j).isSome then (1:ℝ) else 0) else 1)]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  simp_rw [e]
  rw [← Fintype.prod_sum (κ := fun _ : I => Option (B × B)) f, prod_eq_single i]
  · have h := hr i
    rw [Fintype.sum_option] at h ⊢
    simp [f]
    linarith
  · intro j _ hj
    simp [f,hj,hr]
  · simp

include hr in
theorem activation_independent (S : Finset I) :
    Hoeffding.Independent (product P) (fun i : ↥S => activation i.val) := by
  intro g
  apply independent hr univ (fun i : ↥S => {i.val}) (fun i z => g i (activation i.val z))
  · intro i _ x y h
    simp only [activation,h i.val (mem_singleton_self _)]
  · intro i _ j _ hij
    exact disjoint_singleton.mpr (fun he => hij (Subtype.ext he))

include hr in
theorem activation_total (S : Finset I) :
    (∑ i : ↥S, ∑ z, product P z * activation i.val z) = ∑ i ∈ S, (1 - P i none) := by
  simp_rw [activation_mean hr]
  exact sum_attach S (fun i => 1 - P i none)

include hr in
theorem activation_many (S : Finset I) (hp : ∀ i b, 0 ≤ P i b)
    {q : ℝ} (hq : 0 ≤ q) (hm : (∑ i ∈ S, (1 - P i none)) ≤ 11214000*q) :
    (∑ z ∈ univ.filter (fun z : Panel.Obs I B =>
      ((Panel.active (fun i : ↥S => z i.val)).card : ℝ) > 10^8*q), product P z)
      ≤ Real.exp (-0.1*q) := by
  have h := Counts.many (product P) (fun i : ↥S => activation i.val) (product_nonneg hp)
    (product_sum hr) (fun _ => activation_binary _) (activation_independent hr S) hq
    ((activation_total hr S).trans_le hm)
  simpa only [sum_activation] using h

end
end Cube1035.Draw

namespace Cube1035.Model.Input
open Finset Draw Levels Rows
noncomputable section
variable {n l : ℕ} (H : Input n) (hl : l ≤ 10^14)
    {μ : Right n → ℝ}

/-- Odd activation count tail conditional on all hidden tuples. -/
theorem consult_tail (hμ : μ ∈ ArrayLaw.domain n)
    (α : Tuples (Index n) (Left n) l) (u : Left n) (j : Level n) :
    (∑ z ∈ univ.filter (fun z : Panel.Obs (Triple n) (Right n) =>
      ((Panel.active (observed u j (α,z))).card : ℝ) > 10^8*(q n j.val : ℝ)),
        product ((H.scheme hl).draw μ α) z) ≤ Real.exp (-0.1*(q n j.val : ℝ)) := by
  obtain ⟨hA,hB⟩ := H.both
  apply activation_many ((H.scheme hl).sum_draw hμ α) (consult u j)
    ((H.scheme hl).draw_nonneg hμ α) (by positivity)
  have h (i : Triple n) : 1 - (H.scheme hl).draw μ α i none = rate i := by
    change 1 - (1 - rate i) = _
    ring
  simp_rw [h]
  simpa only [show (801:ℝ)*2000*7 = 11214000 by norm_num] using consult_rate H.hn u j

/-- Averaging the conditional upper tail gives the full experiment bound. -/
theorem consult_many (hμ : μ ∈ ArrayLaw.domain n) (u : Left n) (j : Level n) :
    (∑ z : Ω n l with ((Panel.active (observed u j z)).card : ℝ) > 10^8*(q n j.val : ℝ),
      (H.scheme hl).w μ z) ≤ Real.exp (-0.1*(q n j.val : ℝ)) := by
  obtain ⟨hA,hB⟩ := H.both
  let X := Tuples (Index n) (Left n) l
  rw [sum_filter,Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _α : X, Balance.uniform X * Real.exp (-0.1*(q n j.val : ℝ)) := by
      refine sum_le_sum fun α _ => ?_
      have h := H.consult_tail hl hμ α u j
      rw [sum_filter] at h
      simp only [Scheme.w, ← mul_ite_zero, ← mul_sum]
      exact mul_le_mul_of_nonneg_left h (Balance.uniform_pos X).le
    _ = _ := by rw [← sum_mul, Balance.sum_uniform, one_mul]

end
end Cube1035.Model.Input
end

/- BadLeft -/
section
/-! The two causes of a bad odd role in §2, with hidden tuples integrated
out by resampling the tuple at the observed role's key. -/

namespace Cube1035.Draw.Panel
open Finset Balance Rows Real
noncomputable section

variable {K I A B : Type} {k : ℕ} [Fintype A] [Fintype B] [Fintype K] [Fintype I]
    [DecidableEq K] [DecidableEq I] [DecidableEq B] [Nonempty A] [Nonempty B]
    {s : Scheme K I A B (k+1)} {g : K} {S : Finset I} (P : Panel s g (↥S))
    {μ : B → ℝ} {M : ℝ}

theorem event_mass (hμ : Admissible (1/10^40) M μ) (hl : ∀ i, P.loc i = i.val)
    (U : Finset (Obs (↥S) B)) :
    (∑ z : Sample K I A B (k+1) with (fun i : ↥S => z.2 i.val) ∈ U, s.w μ z) =
      ∑ α, uniform (Tuples K A (k+1)) *
        ∑ y ∈ U, ∑ x, uniform (Fin (k+1) → A) * P.law α μ x y := by
  let F := fun β : Tuples K A (k+1) =>
    ∑ v, if (fun i : ↥S => v i.val) ∈ U then product (s.draw μ β) v else 0
  have hF (β : Tuples K A (k+1)) (x : Fin (k+1) → A) :
      F (Function.update β g x) = ∑ y ∈ U, P.law β μ x y := by
    have h := projected_sum (s.sum_draw hμ (Function.update β g x)) S
      (fun y => if y ∈ U then 1 else 0)
    simpa only [F,law,product,hl,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,
      univ_inter] using h
  rw [sum_filter,Fintype.sum_prod_type]
  conv_lhs =>
    simp only [Scheme.w,← mul_ite_zero,← mul_sum]
    rw [mul_sum]
  change ∑ β, uniform (Tuples K A (k+1)) * F β = _
  rw [resample g F]
  refine sum_congr rfl fun β _ => ?_
  simp_rw [hF, mul_sum]
  rw [sum_comm]

theorem small_event (hμ : Admissible (1/10^40) M μ) (hl : ∀ i, P.loc i = i.val)
    {q : ℝ} (hq : 1 ≤ q) (hk : 10^14 ≤ k+1) (U : Finset (Obs (↥S) B)) :
    (∑ z : Sample K I A B (k+1) with (fun i : ↥S => z.2 i.val) ∈ smallSet s.R q U, s.w μ z) ≤
      exp (-0.1*q) * ∑ y ∈ U, P.reference μ y := by
  rw [P.event_mass hμ hl]
  refine (sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (P.small_mass α hμ hq hk U)
    (uniform_pos _).le).trans_eq ?_
  rw [← sum_mul,sum_uniform,one_mul]

theorem small_event_total (hμ : Admissible (1/10^40) M μ) (hl : ∀ i, P.loc i = i.val)
    {q : ℝ} (hq : 1 ≤ q) (hk : 10^14 ≤ k+1) :
    (∑ z : Sample K I A B (k+1) with (fun i : ↥S => z.2 i.val) ∈ smallSet s.R q univ,
        s.w μ z) ≤ exp (-0.1*q) := by
  simpa only [P.reference_sum hμ,mul_one] using P.small_event hμ hl hq hk univ

theorem small_joint (hμ : Admissible (1/10^40) M μ) (hl : ∀ i, P.loc i = i.val)
    {q : ℝ} (hq : 1 ≤ q) (hk : 10^14 ≤ k+1) :
    (∑ z : Sample K I A B (k+1) with
      ((active (fun i : ↥S => z.2 i.val)).card : ℝ) ≤ 10^8*q ∧
      ((compatible s.R (fun i : ↥S => z.2 i.val)).card : ℝ) ≤
        exp (-((1/10^12)*q)) * (Fintype.card A : ℝ), s.w μ z) ≤ exp (-0.1*q) := by
  simpa only [sum_filter,mem_smallSet,mem_univ,true_and] using P.small_event_total hμ hl hq hk

end
end Cube1035.Draw.Panel

namespace Cube1035.Model.Input
open Finset Draw Levels Real Rows
noncomputable section
variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14)
    {μ : Right n → ℝ}

include H in
theorem level_size (j : Level n) : 10^6 * log (n:ℝ) ≤ (q n j.val : ℝ) ∧
    20 ≤ (q n j.val : ℝ) := by
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n from le_trans (by decide) H.hn)
  have hlog := (one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)).trans
    (log_le_log (by norm_num) hn)
  have h := (q_lower n).trans (Nat.cast_le.mpr (q_mono n (Nat.zero_le j.val)))
  exact ⟨h, by linarith⟩

theorem consult_small (hk : 10^14 ≤ k+1) (hμ : μ ∈ ArrayLaw.domain n)
    (u : Left n) (j : Level n) :
    (∑ z : Ω n (k+1) with
      ((Panel.active (observed u j z)).card : ℝ) ≤ 10^8*(q n j.val : ℝ) ∧
      ((Panel.compatible H.R (observed u j z)).card : ℝ) ≤
        exp (-((1/10^12)*(q n j.val : ℝ))) * (Fintype.card (Left n) : ℝ),
      (H.scheme hl).w μ z) ≤ exp (-0.1*(q n j.val : ℝ)) := by
  obtain ⟨hA,hB⟩ := H.both
  have hq : 1 ≤ (q n j.val : ℝ) := le_trans (by norm_num) (H.level_size j).2
  exact (H.inspect hl u j).small_joint hμ (fun _ => rfl) hq hk

open scoped Classical in
theorem bad_left_tail (hk : 10^14 ≤ k+1) (hμ : μ ∈ ArrayLaw.domain n)
    (u : Left n) (j : Level n) :
    (∑ z : Ω n (k+1) with ¬ H.good u j z, (H.scheme hl).w μ z) ≤
      exp (-0.05*(q n j.val : ℝ)) := by
  obtain ⟨hA,hB⟩ := H.both
  have h1 := H.consult_many hl hμ u j
  have h2 := H.consult_small hl hk hμ u j
  refine le_trans ?_ ((add_le_add h1 h2).trans ?_)
  · rw [sum_filter,sum_filter,sum_filter,←sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    have hz := (H.scheme hl).w_nonneg hμ z
    by_cases hc : ((Panel.active (observed u j z)).card : ℝ) ≤ 10^8*(q n j.val : ℝ)
    · by_cases hg : H.good u j z
      · rw [ite_eq_right (not_not.mpr hg)]
        exact add_nonneg (ite_nonneg hz le_rfl) (ite_nonneg hz le_rfl)
      have hlt := lt_of_not_ge (fun h => hg ⟨hc,h⟩)
      rw [ite_eq_left hg,ite_eq_right (not_lt.mpr hc),ite_eq_left
        (And.intro hc hlt.le),zero_add]
    · have hg : ¬ H.good u j z := fun h => hc h.1
      rw [ite_eq_left hg,ite_eq_left (lt_of_not_ge hc)]
      exact le_add_of_nonneg_right (ite_nonneg hz le_rfl)
  · rw [←two_mul]
    have hq := (H.level_size j).2
    have he : 2 ≤ exp (0.05 * (q n j.val : ℝ)) := by
      linarith [add_one_le_exp (0.05 * (q n j.val : ℝ))]
    refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring

theorem bad_left_zero (hk : 10^14 ≤ k+1) (hμ : μ ∈ ArrayLaw.domain n) (u : Left n) :
    Height.mass ((H.scheme hl).w μ) (fun z => ¬ H.good u 0 z) ≤ 1 / (n : ℝ)^40 := by
  have h := H.bad_left_tail hl hk hμ u 0
  rw [sum_filter] at h
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · refine sum_congr rfl fun z _ => ?_
    by_cases hz : H.good u 0 z <;> simp [hz]
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (by decide) H.hn : 1 ≤ n)
  calc
    _ ≤ exp (-((40 : ℕ) * log (n : ℝ))) := by
      apply exp_le_exp.mpr
      norm_num
      linarith only [log_nonneg hn,q_lower n]
    _ = _ := by rw [exp_neg,exp_nat_mul, exp_log (zero_lt_one.trans_le hn),one_div]

end
end Cube1035.Model.Input
end

/- EvenTail -/
section
/-!
For the joint law of all tuples and optional pairs, the activation indicators
are independent Bernoulli variables. This gives the even-side estimate of §2.
-/

namespace Cube1035.Draw.Scheme
open Finset Balance Rows
noncomputable section

variable {K I A B : Type} {l : ℕ} [Fintype A] [Fintype B]
    [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [Nonempty A] [Nonempty B]

def bit {Z : Type} (y : Option Z) : ℝ := if y.isSome then 1 else 0

variable (s : Scheme K I A B l) {M : ℝ} {μ : B → ℝ}

omit [Fintype I] [DecidableEq I] in
lemma draw_bit (hμ : Admissible (1/10^40) M μ) (α : Tuples K A l)
    (i : I) (g : ℝ → ℝ) :
    (∑ y, s.draw μ α i y * g (bit y)) = (1-s.rate i)*g 0 + s.rate i*g 1 := by
  rw [Fintype.sum_option]
  simp only [draw, optional, bit, Option.isSome_none, Bool.false_eq_true, ite_false,
    Option.isSome_some, ite_true, ← sum_mul, ← mul_sum,
    sum_pair s.R (s.entries i α) μ hμ.1 ((s.eq4 i hμ).1 α).1, mul_one]

theorem activation_product (hμ : Admissible (1/10^40) M μ) (S : Finset I)
    (g : ↥S → ℝ → ℝ) :
    (∑ z : Sample K I A B l, s.w μ z * ∏ i : ↥S, g i (bit (z.2 i.val))) =
      ∏ i : ↥S, ((1-s.rate i.val)*g i 0 + s.rate i.val*g i 1) := by
  classical
  let G := fun y : ↥S → Option (B × B) => ∏ i, g i (bit (y i))
  have ha (α : Tuples K A l) :
      (∑ y, product (s.draw μ α) y * ∏ i : ↥S, g i (bit (y i.val))) =
        ∏ i : ↥S, ((1-s.rate i.val)*g i 0 + s.rate i.val*g i 1) := by
    refine (projected_sum (s.sum_draw hμ α) S G).trans ?_
    unfold G
    simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : ↥S => Option (B × B))
      (fun i y => s.draw μ α i.val y * g i (bit y))]
    exact prod_congr rfl fun i _ => s.draw_bit hμ α i.val (g i)
  rw [Fintype.sum_prod_type]
  simp only [w, mul_assoc, ← mul_sum, ha]
  rw [mul_sum, ← sum_mul, sum_uniform, one_mul]

theorem activation_single (hμ : Admissible (1/10^40) M μ) (S : Finset I)
    (i : ↥S) (g : ℝ → ℝ) :
    (∑ z : Sample K I A B l, s.w μ z * g (bit (z.2 i.val))) =
      (1-s.rate i.val)*g 0 + s.rate i.val*g 1 := by
  have h := s.activation_product hμ S (fun j x => if j = i then g x else 1)
  rw [prod_eq_single i] at h
  · simpa using h
  · intro j _ hji
    simp [hji]
  · simp

theorem activation_independent (hμ : Admissible (1/10^40) M μ) (S : Finset I) :
    Hoeffding.Independent (s.w μ)
      (fun (i : ↥S) (z : Sample K I A B l) => bit (z.2 i.val)) := by
  intro g
  exact (s.activation_product hμ S g).trans
    (prod_congr rfl fun i _ => (s.activation_single hμ S i (g i)).symm)

theorem activation_mean (hμ : Admissible (1/10^40) M μ) (S : Finset I) :
    (∑ i : ↥S, ∑ z : Sample K I A B l, s.w μ z * bit (z.2 i.val)) =
      ∑ i ∈ S, s.rate i := by
  rw [← sum_attach S s.rate]
  refine sum_congr rfl fun i _ => ?_
  simpa using s.activation_single hμ S i id

omit [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype A] [Fintype B]
  [Nonempty A] [Nonempty B] in
theorem activation_count (S : Finset I) (z : Sample K I A B l) :
    (∑ i : ↥S, bit (z.2 i.val)) = ((S.filter fun i => (z.2 i).isSome).card : ℝ) := by
  rw [← sum_boole]
  exact sum_attach S (fun i => if (z.2 i).isSome then (1 : ℝ) else 0)

end
end Cube1035.Draw.Scheme

namespace Cube1035.Model
open Finset Draw Levels Rows
noncomputable section
variable {n l : ℕ}

theorem pool_card (v : Right n) (j : Level n) :
    (pool v j).card = (Height.ball v.val (n/1000)).card := by
  refine card_bij (fun i _ => i.1) ?_ ?_ ?_
  · intro i hi
    exact Height.mem_ball.mpr (mem_filter.mp hi).2.2.2
  · intro i hi m hm h
    obtain ⟨hi₁,hi₂,_⟩ := (mem_filter.mp hi).2
    obtain ⟨hm₁,hm₂,_⟩ := (mem_filter.mp hm).2
    exact Prod.ext h (Prod.ext (hi₁.trans hm₁.symm) (hi₂.trans hm₂.symm))
  · intro x hx
    exact ⟨(x,key v.val,j),mem_filter.mpr ⟨mem_univ _, rfl, rfl, Height.mem_ball.mp hx⟩,rfl⟩

theorem pool_rate (v : Right n) (j : Level n) :
    (∑ i ∈ pool v j, rate i) = 2 * (q n j.val : ℝ) := by
  have hb : 0 < ((Height.ball v.val (n/1000)).card : ℝ) := by
    exact_mod_cast card_pos.mpr (show (Height.ball v.val (n/1000)).Nonempty from
      ⟨v.val, Height.mem_ball.mpr (by simp)⟩)
  calc
    _ = ∑ _i ∈ pool v j, 2 * (q n j.val : ℝ) / (Height.ball v.val (n/1000)).card := by
      refine sum_congr rfl fun i hi => ?_
      rw [rate, (mem_filter.mp hi).2.2.1, Height.card_ball_eq i.1 v.val]
    _ = _ := by rw [sum_const, nsmul_eq_mul, pool_card, mul_div_cancel₀ _ hb.ne']

namespace Input

theorem candidates_few (H : Input n) (hl : l ≤ 10^14) {μ : Right n → ℝ}
    (hμ : μ ∈ ArrayLaw.domain n) (v : Right n) (j : Level n) :
    (∑ z : Ω n l with (candidates v j z).card < q n j.val, (H.scheme hl).w μ z) ≤
      Real.exp (-0.1 * (q n j.val : ℝ)) := by
  obtain ⟨hA,hB⟩ := H.both
  let s := H.scheme hl
  let X := fun (i : ↥(pool v j)) (z : Ω n l) => Scheme.bit (z.2 i.val)
  have hx (i) (z) : X i z = 0 ∨ X i z = 1 := by
    unfold X Scheme.bit
    split <;> simp
  have hm : 2 * (q n j.val : ℝ) ≤ ∑ i, ∑ z, s.w μ z * X i z :=
    ((s.activation_mean hμ (pool v j)).trans (pool_rate v j)).ge
  have h := Counts.few (s.w μ) X (s.w_nonneg hμ) (s.sum_w hμ) hx
    (s.activation_independent hμ (pool v j)) (Nat.cast_nonneg _) hm
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => s.w_nonneg hμ z)) h
  intro z hz
  have hz' := (mem_filter.mp hz).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  unfold X
  rw [Scheme.activation_count, Nat.cast_lt]
  exact hz'

end Input
end
end Cube1035.Model
end

/- TailLaw -/
section
namespace Cube1035.Model.Input
open Finset Draw Levels Rows Height Real
noncomputable section

variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14) (hk : 10^14 ≤ k+1)
variable {μ : Right n → ℝ}
include hk

theorem failure_tail (hμ : μ ∈ ArrayLaw.domain n) (x : Cube1035.Word n)
    (j : ℕ) (hj : j ≤ J n) :
    mass ((H.scheme hl).w μ) (fun z => H.bad z x j) ≤ exp (-0.05*(q n j:ℝ)) := by
  classical
  let d : Level n := ⟨j,Nat.lt_succ_of_le hj⟩
  by_cases ho : oddWord x
  · have h := H.bad_left_tail hl hk hμ ⟨x,ho⟩ d
    rw [sum_filter] at h
    refine le_trans (le_of_eq ?_) h
    refine sum_congr rfl fun z _ => ?_
    have he : H.bad z x j ↔ ¬H.good ⟨x,ho⟩ d z := H.bad_left z ⟨x,ho⟩ d
    simp only [he]
  · have h := H.candidates_few hl hμ ⟨x,ho⟩ d
    rw [sum_filter] at h
    refine le_trans (le_of_eq ?_) (h.trans ?_)
    · refine sum_congr rfl fun z _ => ?_
      have he : H.bad z x j ↔ (candidates ⟨x,ho⟩ d z).card < q n j := H.bad_right z ⟨x,ho⟩ d
      change (if H.bad z x j then _ else _) = (if (candidates ⟨x,ho⟩ d z).card < q n j then _ else _)
      simp only [he]
    · change exp (-0.1 * (q n j:ℝ)) ≤ _
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

theorem tail (hμ : μ ∈ ArrayLaw.domain n) (x : Cube1035.Word n) (i : ℕ) (hi : 1 ≤ i) :
    mass ((H.scheme hl).w μ) (fun z => i ≤ H.ht z x) ≤ exp (-0.02*(q n (i-1):ℝ)) := by
  have hn : 2 ≤ n := le_trans (by decide) H.hn
  simpa only [ht,one_mul] using height_tail hn (J n) H.bad ((H.scheme hl).w μ)
    (((H.probability_law hl).1 μ hμ).1) 1 zero_le_one (fun j => (q n j:ℝ))
    (q_lower n) (q_double n) (fun x j hj => by
      rw [one_mul]; exact H.failure_tail hl hk hμ x j hj) x i hi

theorem overflow (hμ : μ ∈ ArrayLaw.domain n) :
    mass ((H.scheme hl).w μ) (fun z => ∃ x, J n < H.ht z x) ≤ exp (-19*(n:ℝ)) := by
  have hn : 2 ≤ n := le_trans (by decide) H.hn
  simpa only [ht,one_mul] using overflow_tail hn (J n) H.bad ((H.scheme hl).w μ)
    (((H.probability_law hl).1 μ hμ).1) 1 zero_le_one (fun j => (q n j:ℝ))
    (q_lower n) (q_double n) (fun x j hj => by
      rw [one_mul]; exact H.failure_tail hl hk hμ x j hj) (by exact_mod_cast q_J_lower hn)

end
end Cube1035.Model.Input
end

/- Risk -/
section
namespace Cube1035.Model.Input
open Finset Draw Levels Rows Height Real
noncomputable section
open scoped Classical
variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14) {μ : Right n → ℝ}

theorem fail_at (hlog : 10^5 ≤ log (n:ℝ)) (hμ : μ ∈ ArrayLaw.domain n)
    (v : Right n) (z : Ω n (k+1)) :
    mass (product (H.r hl (t n) z μ)) (validFailure H.R μ ((H.L hl).data μ z) v) ≤
    (if ∃ x, J n < H.ht z x then (1:ℝ) else 0) +
    ∑ j, mass (product (H.r hl (t n) z μ)) (H.rare hl v j μ z) := by
  have hp := product_nonneg (fun u => (H.r_law hl H.t_pos z hμ u).1)
  have hs := product_sum (fun u => (H.r_law hl H.t_pos z hμ u).2.1)
  split
  next ho =>
    apply le_add_of_le_of_nonneg _ (sum_nonneg (fun j _ => mass_nonneg _ hp _))
    exact le_trans (mass_mono _ hp (q := fun _ => True) (fun _ _ => trivial))
      (by simpa only [mass,ite_true] using hs.le)
  next h =>
    rw [zero_add]
    have hb (x) : H.ht z x ≤ J n := le_of_not_gt (fun he => h ⟨x,he⟩)
    let j : Level n := ⟨_,Nat.lt_succ_of_le (hb v.val)⟩
    have he : H.event z v j := ⟨rfl,fun u _ => hb u.val⟩
    refine mass_cover _ hp univ _ (fun a => H.rare hl v a μ z) (fun x hx => ⟨j,mem_univ _,?_⟩)
    exact by_contra fun hn => hx (H.certify hl v j hlog hμ he x hn)

theorem expected_failure (hk : 10^14 ≤ k+1) (hlog : 10^5 ≤ log (n:ℝ))
    (hμ : μ ∈ ArrayLaw.domain n) (v : Right n) :
    (∑ z, (H.scheme hl).w μ z * mass (product (H.r hl (t n) z μ))
        (validFailure H.R μ ((H.L hl).data μ z) v)) ≤
    exp (-19*(n:ℝ)) + ∑ _ : Level n, exp (-19*(n:ℝ)) := by
  refine le_trans (sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (H.fail_at hl hlog hμ v z)
    (((H.probability_law hl).1 μ hμ).1 z))) ?_
  simp only [mul_add,sum_add_distrib]
  apply add_le_add
  · refine le_trans (le_of_eq ?_) (H.overflow hl hk hμ)
    refine sum_congr rfl fun z _ => ?_
    split <;> simp
  · simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_le_sum fun j _ => (H.eq21 hl v j hμ).trans (rare_small hlog j)

theorem exceptions (hk : 10^14 ≤ k+1) (hlog : 10^5 ≤ log (n:ℝ))
    (hμ : μ ∈ ArrayLaw.domain n) :
    (∑ z, (H.L hl).w μ z * (H.L hl).risk H.R μ z) ≤ 1/400 := by
  unfold ArrayLaw.risk
  simp_rw [mul_sum]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun v _ => H.expected_failure hl hk hlog hμ v) ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact rare_total H.hn

end
end Cube1035.Model.Input
end

/- Endgame -/
section
namespace Cube1035.Model.Input
open Finset Draw Levels Rows Height Filter Real
noncomputable section
variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14)

/-- The four outstanding estimates for the specific law, with no unspecified
probability spaces, posterior distributions or observation kernels. -/
structure Remaining (μ : Right n → ℝ) : Prop where
  upper : ∀ v b c, (H.L hl).cell μ ((H.L hl).adjusted μ) v b c ≤
    (1+1/10^140) * base μ (b,c)
  lower : ∀ v, 1-1/10^100 ≤ ∑ b, ∑ c, (H.L hl).cell μ ((H.L hl).original μ) v b c
  rows : mass ((H.scheme hl).w μ) (fun z => ¬ (H.L hl).arrayGood H.R μ z) ≤ 1/4
  close : mass ((H.scheme hl).w μ) (fun z => ¬ (H.L hl).nearMean μ z) ≤ 1/4

theorem works (hk : 10^14 ≤ k+1) (hlog : 10^5 ≤ log (n:ℝ))
    (hr : ∀ μ ∈ ArrayLaw.domain n, H.Remaining hl μ) : (H.L hl).Works H.R := by
  refine ⟨(H.probability_law hl).2.1, H.continuous_p hl,
    fun z v x => H.regular_decoder hl v (readAt v x) z, ?_⟩
  intro μ hμ
  have h := hr μ hμ
  have hp := (H.probability_law hl).1 μ hμ
  have hsum := H.sum_delta_le hl μ hμ (H.bad_left_zero hl hk hμ)
  exact ⟨hp.1, hp.2, H.t_pos, H.delta_nonneg hl μ hμ, H.change_bound _ hsum,
    fun z => H.p_nonneg hl z hμ, fun z => H.p_sum hl z hμ, fun z => H.localData hl z μ,
    h.upper, h.lower, h.rows, h.close, H.exceptions hl hk hlog hμ⟩

theorem of_remaining
    (h : ∀ᶠ n : ℕ in atTop, ∀ (H : Input n) (k : ℕ) (hl : k+1 ≤ 10^14),
      10^14 ≤ k+1 → ∀ μ ∈ ArrayLaw.domain n, H.Remaining hl μ) : Goal := by
  have hg : ∀ᶠ n : ℕ in atTop, 10^5 ≤ log (n:ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  obtain ⟨d,hd⟩ := eventually_atTop.1
    ((eventually_ge_atTop (1000000:ℕ)).and (hg.and h))
  refine of_arrays (ε := 1 / 10^200) (by positivity) d (fun n hn R ha hb => ?_)
  obtain ⟨hd',hlog,he⟩ := hd n hn
  let G : Input n := ⟨hd',R,ha,hb⟩
  let l := 10^14 - 1
  have hlen : l+1 = 10^14 := Nat.sub_add_cancel (by norm_num)
  exact ⟨Ω n (l+1),inferInstance,G.L hlen.le,
    G.works hlen.le hlen.ge hlog (he G l hlen.le hlen.ge)⟩

end
end Cube1035.Model.Input
end

/- BaseLevel -/
section
/-!
One-level point mass estimates in §5 (22). The cap is measured against the
unconditional base law. The list bound uses the conditional pair law.
-/

namespace Cube1035.Likelihood
open Finset

theorem posterior_average_two_laws {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] {d : ℕ} (J : Y → (Fin d → X) → ℝ) (κ ν : X → ℝ)
    {M : ℝ} (hd : 0 < d) (hM : 0 ≤ M) (hJ : ∀ y x, 0 ≤ J y x)
    (hκ : ∀ b, 0 ≤ κ b) (hν1 : ∑ b, ν b = 1)
    (hdom : ∀ x, ∑ y, J y x ≤ ∏ i, ν (x i)) (b : X) :
    (∑ y, (∑ x, J y x) * Cap.capped (J y) (∑ x, J y x) M κ b) ≤ ν b := by
  have hp (y : Y) : (∑ x, J y x) * Cap.capped (J y) (∑ x, J y x) M κ b ≤ Cap.avg (J y) b :=
    ((Cap.observation_law (J y) κ hd hM (hJ y) rfl hκ
      (A := fun _ => True) (fun _ _ _ => trivial)).2 b).2.2.1
  have havg : Cap.avg (fun x : Fin d → X => ∏ i, ν (x i)) b = ν b := by
    simpa only [one_mul] using avg_product ν hν1 hd 1 b
  refine (sum_le_sum fun y _ => hp y).trans (le_trans ?_ havg.le)
  unfold Cap.avg
  rw [← sum_div, sum_comm (s := univ) (t := univ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  by_cases hx : x i = b
  · simpa only [hx, ite_true] using hdom x
  · simp [hx]

end Cube1035.Likelihood

namespace Cube1035.Model.Input
open Finset Draw Levels Rows Likelihood Balance Real

variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14)
variable (μ : Right n → ℝ) (v : Right n) (j : Level n)

theorem level_pair (hμ : μ ∈ ArrayLaw.domain n) (b c : Right n) (α : Tu n (k+1)) :
    H.atLevel hl μ v j b c α ≤
      pair H.R ((H.scheme hl).entries (v.val,key v.val,j) α) μ (b,c) := by
  obtain ⟨hA,hB⟩ := H.both
  let i := (v.val,key v.val,j)
  have hξ := ((H.scheme hl).eq4 i hμ).1 α
  have hq := q_pos (show 2 ≤ n by have := H.hn; omega) j.val
  have hb (x) : 0 ≤ base μ x := div_nonneg (Scheme.mu_pos hμ _).le (by positivity)
  refine posterior_average_two_laws
    (joint (H.restricted hl α v j μ) (H.readingLaw hl α v j (t n) μ))
    (base μ) (pair H.R ((H.scheme hl).entries i α) μ) hq
    (exp_pos (0.0001 * (n:ℝ))).le (H.infer_nonneg hl α v j H.t_pos hμ)
    hb (sum_pair _ _ _ hμ.1 hξ.1) ?_ (b,c)
  intro x
  exact (sum_joint (H.restricted hl α v j μ) (H.readingLaw hl α v j (t n) μ)
    (fun _ z _ d => (H.r_law hl H.t_pos (α,z) hμ (order v d).val).2.1) x).trans_le
      (H.list_law hl α v j hμ x)

theorem level_normalizer (hμ : μ ∈ ArrayLaw.domain n) (b c : Right n) (α : Tu n (k+1)) :
    H.atLevel hl μ v j b c α ≤
      (Aux.ξ H.R ((H.scheme hl).entries (v.val,key v.val,j) α) μ)⁻¹ * base μ (b,c) := by
  obtain ⟨hA,hB⟩ := H.both
  have hξ := ((H.scheme hl).eq4 (v.val,key v.val,j) hμ).1 α
  refine (H.level_pair hl μ v j hμ b c α).trans ?_
  rw [pair, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hξ.1.le)
  unfold raw
  split
  · exact le_rfl
  · exact div_nonneg (Scheme.mu_pos hμ _).le (by positivity)

private theorem tiny_exp : exp (1/10^35) ≤ 2 := by
  have h : exp (1/10^35) * (1/2) ≤ exp (1/10^35) * exp (-(1/10^35)) :=
    mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-(1/10^35))]) (exp_pos _).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h
  linarith

theorem level_conditional (hμ : μ ∈ ArrayLaw.domain n) (b c : Right n) (α : Tu n (k+1)) :
    H.atLevel hl μ v j b c α ≤ 2 * base μ (b,c) := by
  obtain ⟨hA,hB⟩ := H.both
  have hξ := ((H.scheme hl).eq4 (v.val,key v.val,j) hμ).1 α
  exact (H.level_normalizer hl μ v j hμ b c α).trans
    (mul_le_mul_of_nonneg_right (hξ.2.trans tiny_exp)
      (div_nonneg (Scheme.mu_pos hμ _).le (by positivity)))

theorem level_average (hμ : μ ∈ ArrayLaw.domain n) (b c : Right n) :
    (∑ α, uniform (Tu n (k+1)) * H.atLevel hl μ v j b c α) ≤
      (1 + 1/10^180) * base μ (b,c) := by
  obtain ⟨hA,hB⟩ := H.both
  have h := ((H.scheme hl).eq4 (v.val,key v.val,j) hμ).2
  simp only [mul_sub, mul_one, sum_sub_distrib, sum_uniform] at h
  refine (sum_le_sum fun α _ => mul_le_mul_of_nonneg_left
    (H.level_normalizer hl μ v j hμ b c α) (uniform_pos _).le).trans ?_
  simp_rw [← mul_assoc, ← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Scheme.mu_pos hμ _).le (by positivity))
  rw [add_comm (1:ℝ) (1/10^180)]
  exact (sub_le_iff_le_add).mp h

end Cube1035.Model.Input
end

/- LevelSum -/
section
namespace Cube1035.Model.Input
open Draw Levels Rows Likelihood Balance Finset Real
noncomputable section
open scoped Classical

variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14)
variable (μ : Right n → ℝ) (v : Right n)

theorem empty_weight (hμ : μ ∈ ArrayLaw.domain n) (b c : Right n) :
    ((emptyKernel n).obs μ).weight n μ b c = 0 := by
  have hn : 0 ≤ base μ (b,c) :=
    div_nonneg (ArrayLaw.positive μ hμ c).le (by positivity)
  simp only [Kernel.obs,emptyKernel,Observation.weight,Cap.capped,Cap.avg,zero_div,
    ite_self,sum_const_zero]
  exact min_eq_left (mul_nonneg (exp_pos _).le hn)

theorem split_weight (hμ : μ ∈ ArrayLaw.domain n) (b c : Right n)
    (z : Ω n (k+1)) (x : Left n → Left n) :
    ((H.L hl).data μ z v x).weight n μ b c =
    ∑ j : Level n, if H.event z v j then ((H.L hl).data μ z v x).weight n μ b c else 0 := by
  by_cases he : ∃ j, H.event z v j
  · obtain ⟨j,hj⟩ := he
    rw [sum_eq_single j,ite_eq_left hj]
    · exact fun i _ hi => ite_eq_right (fun he => hi (H.unique_event z he hj))
    · simp
  · have h (j : Level n) : ¬H.event z v j := fun hj => he ⟨j,hj⟩
    simp only [ite_eq_right (h _),sum_const_zero]
    change ((H.decoder hl z v (readAt v x)).obs μ).weight n μ b c = 0
    rw [decoder,dite_eq_right he,empty_weight μ hμ]

theorem cell_sum (hμ : μ ∈ ArrayLaw.domain n) (b c : Right n) :
    (H.L hl).cell μ ((H.L hl).adjusted μ) v b c =
    ∑ j, ∑ α, uniform (Tu n (k+1)) * H.atLevel hl μ v j b c α := by
  simp_rw [← H.integrated_weight hl μ v _ hμ b c]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [←mul_sum,sum_comm]
  refine congrArg (fun y => (H.L hl).w μ z * y) (sum_congr rfl fun x _ => ?_)
  rw [←mul_sum]
  exact congrArg _ (H.split_weight hl μ v hμ b c z x)

lemma higher_cost (hn : 1000000 ≤ n) :
    (Fintype.card (Level n):ℝ) * (2 * exp (-0.02*(q n 0:ℝ))) ≤ 1/10^150 := by
  have hp : 1000000 ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 : 1 ≤ (n:ℝ) := by linarith
  have h0 : 0 < (n:ℝ) := by linarith
  have hL : (Fintype.card (Level n):ℝ) ≤ 5*n := by
    rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    linarith only [J_le_four hn,log_le_sub_one_of_pos h0,hp]
  have he : exp (-0.02*(q n 0:ℝ)) ≤ 1/(n:ℝ)^30 := by
    calc
      _ ≤ exp (-((30:ℕ)*log (n:ℝ))) := by
        apply exp_le_exp.mpr
        push_cast
        linarith only [q_lower n,log_nonneg h1]
      _ = _ := by rw [exp_neg,exp_nat_mul,exp_log h0,one_div]
  apply (mul_le_mul hL (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity)
    (by positivity)).trans
  have hm : (10:ℝ)^151 ≤ (n:ℝ)^29 :=
    le_trans (by norm_num : (10:ℝ)^151 ≤ 1000000^29)
      (pow_le_pow_left₀ (by norm_num) hp 29)
  field_simp
  linarith only [hm]

theorem total_upper (hμ : μ ∈ ArrayLaw.domain n) (b c : Right n)
    (hpos : ∀ j : Level n, 1 ≤ j.val →
      (∑ α, uniform (Tu n (k+1)) * H.atLevel hl μ v j b c α) ≤
      2 * exp (-0.02*(q n (j.val-1):ℝ)) * base μ (b,c)) :
    (H.L hl).cell μ ((H.L hl).adjusted μ) v b c ≤ (1+1/10^140) * base μ (b,c) := by
  have hb : 0 ≤ base μ (b,c) :=
    div_nonneg (ArrayLaw.positive μ hμ c).le (by positivity)
  rw [H.cell_sum hl μ v hμ,←add_sum_erase _ _ (mem_univ (0 : Level n))]
  let D := 2 * exp (-0.02*(q n 0:ℝ)) * base μ (b,c)
  have hD : 0 ≤ D := by unfold D; positivity
  have hrest : (∑ j ∈ univ.erase (0 : Level n),
      ∑ α, uniform (Tu n (k+1)) * H.atLevel hl μ v j b c α) ≤
      1/10^150 * base μ (b,c) := by
    calc
      _ ≤ ∑ _j ∈ univ.erase (0 : Level n), D := by
        refine sum_le_sum fun j hj => ?_
        have hn : 0 < j.val := Nat.pos_of_ne_zero fun h => (mem_erase.mp hj).1 (Fin.ext h)
        apply (hpos j hn).trans
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
          (by norm_num)) hb
        exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (q_mono n (Nat.zero_le _))) (by norm_num)
      _ ≤ ∑ _j : Level n, D :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hD)
      _ ≤ _ := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        unfold D
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right (higher_cost H.hn) hb
  refine (add_le_add (H.level_average hl μ v 0 hμ b c) hrest).trans ?_
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) hb

end
end Cube1035.Model.Input
end

/- Prescribed -/
section
/-! Prescribing one active triple.  Condition on the tuples, replace that
coordinate by a point mass, and retain its original weight as a factor.
No division by a possibly zero probability is needed. -/
namespace Cube1035.Draw
open Finset Rows Balance Real
noncomputable section

variable {I B : Type} [DecidableEq I] [DecidableEq B]

def pin (D : I → Option (B × B) → ℝ) (i : I) (w : B × B) (j : I) (v : Option (B × B)) :=
  if j = i then (if v = some w then (1:ℝ) else 0) else D j v

variable {D : I → Option (B × B) → ℝ} (i : I) (w : B × B)

theorem pin_nonneg (hd : ∀ j v, 0 ≤ D j v) (j : I) (v) : 0 ≤ pin D i w j v :=
  ite_nonneg (ite_nonneg zero_le_one le_rfl) (hd j v)

variable [Fintype I] [Fintype B]

omit [Fintype I] in
theorem pin_sum (hr : ∀ j, ∑ v, D j v = 1) (j : I) : ∑ v, pin D i w j v = 1 := by
  by_cases h : j = i <;> simp [pin,h,hr]

omit [Fintype B] in
theorem pin_eq (z : Panel.Obs I B) : (if z i = some w then product D z else 0) =
    D i (some w) * product (pin D i w) z := by
  by_cases he : z i = some w
  · have h : (∏ j ∈ univ.erase i, pin D i w j (z j)) =
        ∏ j ∈ univ.erase i, D j (z j) :=
      prod_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1
    unfold product
    rw [ite_eq_left he,← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase _ (fun j => pin D i w j (z j)) (mem_univ i),h,he]
    simp [pin]
  · have h : product (pin D i w) z = 0 :=
      prod_eq_zero (mem_univ i) (by simp [pin,he])
    rw [ite_eq_right he,h,mul_zero]

theorem pin_marginal (hr : ∀ j, ∑ v, D j v = 1) :
    (∑ z : Panel.Obs I B with z i = some w, product D z) = D i (some w) := by
  rw [sum_filter]
  simp_rw [pin_eq i w,← mul_sum,product_sum (pin_sum i w hr),mul_one]

theorem pin_outside (hr : ∀ j, ∑ v, D j v = 1) {S : Finset I} (hi : i ∉ S)
    (U : Finset (Panel.Obs (↥S) B)) :
    (∑ z : Panel.Obs I B with (fun j : ↥S => z j.val) ∈ U, product (pin D i w) z) =
    (∑ z : Panel.Obs I B with (fun j : ↥S => z j.val) ∈ U, product D z) := by
  let f := fun y => if y ∈ U then (1 : ℝ) else 0
  have h (j : ↥S) (v) : pin D i w j.val v = D j.val v :=
    ite_eq_right (fun e : j.val = i => hi (e ▸ j.property))
  have a := projected_sum (pin_sum i w hr) S f
  simp_rw [h] at a
  simpa only [f,mul_ite,mul_one,mul_zero,sum_filter] using a.trans (projected_sum hr S f).symm

theorem pin_many (S : Finset I) (hd : ∀ j v, 0 ≤ D j v) (hr : ∀ j, ∑ v, D j v = 1)
    {q : ℝ} (hq : 1 ≤ q) (hm : (∑ j ∈ S, (1 - D j none)) ≤ 11214000*q) :
    (∑ z ∈ univ.filter (fun z : Panel.Obs I B =>
      ((Panel.active (fun j : ↥S => z j.val)).card : ℝ) > 10^8*q), product (pin D i w) z)
      ≤ exp (-0.1*q) := by
  have hmean : (∑ j ∈ S, (1 - pin D i w j none)) ≤ 11214000*q + 1 := by
    calc
      _ ≤ ∑ j ∈ S, ((1 - D j none) + if j = i then 1 else 0) := by
        refine sum_le_sum fun j _ => ?_
        by_cases he : j = i
        · have hu : D j none ≤ 1 :=
            (single_le_sum (fun b _ => hd j b) (mem_univ none)).trans_eq (hr j)
          simp [pin,he]
          linarith [show D i none ≤ 1 from he ▸ hu]
        · simp [pin,he]
      _ ≤ _ := by
        rw [sum_add_distrib]
        exact add_le_add hm (by simp [sum_ite_eq']; split <;> norm_num)
  have hp := pin_sum i w hr
  have h := Counts.many_prescribed (product (pin D i w)) (fun j : ↥S => activation j.val)
    (product_nonneg (pin_nonneg i w hd)) (product_sum hp) (fun _ => activation_binary _)
    (activation_independent hp S) hq ((activation_total hp S).trans_le hmean)
  simpa only [sum_activation] using h

theorem pin_few (S : Finset I) (hd : ∀ j v, 0 ≤ D j v) (hr : ∀ j, ∑ v, D j v = 1)
    {q : ℕ} (hm : 2*(q : ℝ) ≤ ∑ j ∈ S, (1 - D j none)) :
    (∑ z : Panel.Obs I B with (S.filter fun j => (z j).isSome).card < q,
      product (pin D i w) z) ≤ exp (-0.1*(q : ℝ)) := by
  have hmean : 2*(q : ℝ) ≤ ∑ j ∈ S, (1 - pin D i w j none) := by
    refine hm.trans (sum_le_sum fun j _ => sub_le_sub_left ?_ _)
    by_cases he : j = i
    · simpa [pin,he] using hd i none
    · simp [pin,he]
  have hp := pin_sum i w hr
  have h := Counts.few (product (pin D i w)) (fun j : ↥S => activation j.val)
    (product_nonneg (pin_nonneg i w hd)) (product_sum hp) (fun _ => activation_binary _)
    (activation_independent hp S) (Nat.cast_nonneg _) (hmean.trans_eq (activation_total hp S).symm)
  have he (z : Panel.Obs I B) : (∑ j : ↥S, activation j.val z) =
      ((S.filter fun j => (z j).isSome).card : ℝ) := by
    rw [← sum_boole]
    exact sum_attach S (fun j => if (z j).isSome then (1 : ℝ) else 0)
  simpa only [he,Nat.cast_lt] using h


namespace Scheme
variable {K A : Type} {l : ℕ} [Fintype A] [Fintype K] [DecidableEq K] [Nonempty A]
    [Nonempty B] (s : Scheme K I A B l) {μ : B → ℝ} {M : ℝ}

omit [Fintype I] [DecidableEq I] [DecidableEq B] in
theorem draw_some_le (hμ : Admissible (1/10^40) M μ) (α : Tuples K A l) :
    s.draw μ α i (some w) ≤ 2 * (s.rate i * base μ w) := by
  obtain ⟨hξ,hb⟩ := (s.eq4 i hμ).1 α
  have h := pair_le _ _ _ (fun b => (mu_pos hμ b).le) hξ hb w
  have he : exp (1/10^35) ≤ 2 := by
    rw [← le_log_iff_exp_le (by norm_num)]
    exact le_trans (by norm_num) (one_sub_inv_le_log_of_pos (by norm_num))
  have hn : 0 ≤ base μ w := div_nonneg (mu_pos hμ w.2).le (by positivity)
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left he hn))
    (s.prob i).1).trans_eq ?_
  ring

theorem pin_mass (hμ : Admissible (1/10^40) M μ)
    (G : Panel.Obs I B → Prop) [DecidablePred G] {c : ℝ}
    (hc : (∑ α, uniform (Tuples K A l) *
      ∑ z with G z, product (pin (s.draw μ α) i w) z) ≤ c) :
    (∑ z : Sample K I A B l with G z.2,
      if z.2 i = some w then s.w μ z else 0) ≤ 2 * (s.rate i * base μ w) * c := by
  have hn : 0 ≤ 2 * (s.rate i * base μ w) :=
    mul_nonneg (by norm_num) (mul_nonneg (s.prob i).1
      (div_nonneg (mu_pos hμ w.2).le (by positivity)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc hn)
  rw [sum_filter,Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun α _ => ?_
  rw [sum_filter,mul_sum,mul_sum]
  refine sum_le_sum fun z _ => ?_
  by_cases hg : G z
  · simp only [hg,ite_true,Scheme.w,← mul_ite_zero,pin_eq i w]
    rw [mul_left_comm (uniform _)]
    exact mul_le_mul_of_nonneg_right (s.draw_some_le i w hμ α)
      (mul_nonneg (uniform_pos _).le (product_nonneg (pin_nonneg i w (s.draw_nonneg hμ α)) z))
  · simp [hg]

theorem pin_conditional (hμ : Admissible (1/10^40) M μ)
    (G : Panel.Obs I B → Prop) [DecidablePred G] {c : ℝ}
    (hc : ∀ α, (∑ z with G z, product (pin (s.draw μ α) i w) z) ≤ c) :
    (∑ z : Sample K I A B l with G z.2,
      if z.2 i = some w then s.w μ z else 0) ≤ 2 * (s.rate i * base μ w) * c := by
  apply s.pin_mass i w hμ G
  refine (sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (hc α) (uniform_pos _).le).trans_eq ?_
  rw [← sum_mul,sum_uniform,one_mul]

end Scheme

namespace Panel
variable {K A : Type} {k : ℕ} [Fintype A] [Fintype K] [DecidableEq K] [Nonempty A]
    [Nonempty B] {s : Scheme K I A B (k+1)} {μ : B → ℝ} {M : ℝ}
    {g : K} {S : Finset I} (P : Panel s g (↥S))

/-- If the prescribed site belongs to the panel, restrict the reference
mass before comparing likelihoods. Otherwise its value can be integrated
out without affecting the observed coordinates. -/
theorem pin_small (hμ : Admissible (1/10^40) M μ) (hl : ∀ j, P.loc j = j.val)
    {q : ℝ} (hq : 1 ≤ q) (hk : 10^14 ≤ k+1) :
    (∑ z : Sample K I A B (k+1) with (fun j : ↥S => z.2 j.val) ∈ smallSet s.R q univ,
      if z.2 i = some w then s.w μ z else 0) ≤ 2 * (s.rate i * base μ w) * exp (-0.1*q) := by
  by_cases hi : i ∈ S
  · let U : Finset (Obs (↥S) B) := univ.filter fun y => y ⟨i,hi⟩ = some w
    have hm : (∑ y ∈ U, P.reference μ y) = s.rate i * base μ w := by
      have h := pin_marginal (⟨i,hi⟩ : ↥S) w (D := fun j => optional (s.rate (P.loc j)) (base μ))
        (fun _ => sum_optional _ (base_sum μ hμ.1))
      rw [hl] at h
      exact h
    have hb := P.small_event hμ hl hq hk U
    rw [hm] at hb
    refine le_trans (le_of_eq ?_) (hb.trans ?_)
    · simp only [sum_filter,U,mem_smallSet,mem_filter,mem_univ,true_and]
      refine sum_congr rfl fun z _ => ?_
      by_cases h : z.2 i = some w <;> simp [h]
    · have hn : 0 ≤ s.rate i * base μ w :=
        mul_nonneg (s.prob i).1 (div_nonneg (Scheme.mu_pos hμ w.2).le (by positivity))
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith only [hn]) (exp_pos _).le
  · apply s.pin_mass i w hμ (fun z => (fun j : ↥S => z j.val) ∈ smallSet s.R q univ)
    simp_rw [pin_outside i w (s.sum_draw hμ _) hi]
    have h := P.small_event_total hμ hl hq hk
    rw [sum_filter,Fintype.sum_prod_type] at h
    simp only [Scheme.w,← mul_ite_zero,← mul_sum] at h
    simpa only [sum_filter,←mul_sum] using h

theorem pin_small_joint (hμ : Admissible (1/10^40) M μ) (hl : ∀ j, P.loc j = j.val)
    {q : ℝ} (hq : 1 ≤ q) (hk : 10^14 ≤ k+1) :
    (∑ z : Sample K I A B (k+1) with
      ((active (fun j : ↥S => z.2 j.val)).card : ℝ) ≤ 10^8*q ∧
      ((compatible s.R (fun j : ↥S => z.2 j.val)).card : ℝ) ≤
        exp (-((1/10^12)*q)) * (Fintype.card A : ℝ),
      if z.2 i = some w then s.w μ z else 0) ≤ 2 * (s.rate i * base μ w) * exp (-0.1*q) := by
  simpa only [sum_filter,mem_smallSet,mem_univ,true_and] using P.pin_small i w hμ hl hq hk

end Panel
end
end Cube1035.Draw
end

/- BadPrescribed -/
section
/-! Equation (5) with one prescribed active triple and value. The factor
rate i * base μ w remains visible in the unnormalized event mass. -/

namespace Cube1035.Model.Input
open Finset Draw Levels Rows Real
noncomputable section

variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14)
    {μ : Right n → ℝ} (i : Triple n) (w : Right n × Right n)

private theorem pin_consult (hμ : μ ∈ ArrayLaw.domain n) (u : Left n) (j : Level n) :
    (∑ z : Ω n (k+1) with
      ((Panel.active (observed u j z)).card : ℝ) > 10^8*(q n j.val : ℝ),
      if z.2 i = some w then (H.scheme hl).w μ z else 0) ≤
      2 * (rate i * base μ w) * exp (-0.1*(q n j.val : ℝ)) := by
  obtain ⟨hA,hB⟩ := H.both
  let G := fun z : Panel.Obs (Triple n) (Right n) =>
    ((Panel.active (fun a : ↥(consult u j) => z a.val)).card : ℝ) > 10^8*(q n j.val : ℝ)
  apply (H.scheme hl).pin_conditional i w hμ G
  intro α
  have hq : 1 ≤ (q n j.val : ℝ) := le_trans (by norm_num) (H.level_size j).2
  apply pin_many i w (consult u j) ((H.scheme hl).draw_nonneg hμ α)
    ((H.scheme hl).sum_draw hμ α) hq
  have hr (a : Triple n) : 1 - (H.scheme hl).draw μ α a none = rate a := by
    change 1 - (1 - rate a) = _
    ring
  simp_rw [hr]
  simpa only [show (801:ℝ)*2000*7 = 11214000 by norm_num] using consult_rate H.hn u j

private theorem pin_pool (hμ : μ ∈ ArrayLaw.domain n) (v : Right n) (j : Level n) :
    (∑ z : Ω n (k+1) with (candidates v j z).card < q n j.val,
      if z.2 i = some w then (H.scheme hl).w μ z else 0) ≤
      2 * (rate i * base μ w) * exp (-0.1*(q n j.val : ℝ)) := by
  obtain ⟨hA,hB⟩ := H.both
  let G := fun z : Panel.Obs (Triple n) (Right n) =>
    ((pool v j).filter fun a => (z a).isSome).card < q n j.val
  apply (H.scheme hl).pin_conditional i w hμ G
  intro α
  apply pin_few i w (pool v j) ((H.scheme hl).draw_nonneg hμ α)
    ((H.scheme hl).sum_draw hμ α)
  have hr (a : Triple n) : 1 - (H.scheme hl).draw μ α a none = rate a := by
    change 1 - (1 - rate a) = _
    ring
  simp_rw [hr]
  exact (pool_rate v j).ge

private theorem pin_support (hk : 10^14 ≤ k+1) (hμ : μ ∈ ArrayLaw.domain n)
    (u : Left n) (j : Level n) :
    (∑ z : Ω n (k+1) with
      ((Panel.active (observed u j z)).card : ℝ) ≤ 10^8*(q n j.val : ℝ) ∧
      ((Panel.compatible H.R (observed u j z)).card : ℝ) ≤
        exp (-((1/10^12)*(q n j.val : ℝ))) * (Fintype.card (Left n) : ℝ),
      if z.2 i = some w then (H.scheme hl).w μ z else 0) ≤
      2 * (rate i * base μ w) * exp (-0.1*(q n j.val : ℝ)) := by
  obtain ⟨hA,hB⟩ := H.both
  have hq : 1 ≤ (q n j.val : ℝ) := le_trans (by norm_num) (H.level_size j).2
  exact (H.inspect hl u j).pin_small_joint i w hμ (fun _ => rfl) hq hk

private theorem pin_left (hk : 10^14 ≤ k+1) (hμ : μ ∈ ArrayLaw.domain n)
    (u : Left n) (j : Level n) :
    Height.mass (fun z : Ω n (k+1) => if z.2 i = some w then (H.scheme hl).w μ z else 0)
      (fun z => H.bad z u.val j.val) ≤
      4 * (rate i * base μ w) * exp (-0.1*(q n j.val : ℝ)) := by
  obtain ⟨hA,hB⟩ := H.both
  have h1 := H.pin_consult hl i w hμ u j
  have h2 := H.pin_support hl i w hk hμ u j
  refine le_trans ?_ ((add_le_add h1 h2).trans_eq (by ring))
  rw [sum_filter,sum_filter,←sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  have hz : 0 ≤ if z.2 i = some w then (H.scheme hl).w μ z else 0 :=
    ite_nonneg ((H.scheme hl).w_nonneg hμ z) le_rfl
  by_cases hb : H.bad z u.val j.val
  · rw [ite_eq_left hb]
    have hg := (H.bad_left z u j).mp hb
    by_cases hc : ((Panel.active (observed u j z)).card : ℝ) ≤ 10^8*(q n j.val : ℝ)
    · have hlt := lt_of_not_ge (fun h => hg ⟨hc,h⟩)
      rw [ite_eq_right (not_lt.mpr hc),ite_eq_left (And.intro hc hlt.le),zero_add]
    · rw [ite_eq_left (lt_of_not_ge hc)]
      exact le_add_of_nonneg_right (ite_nonneg hz le_rfl)
  · rw [ite_eq_right hb]
    exact add_nonneg (ite_nonneg hz le_rfl) (ite_nonneg hz le_rfl)

private theorem pin_right (hμ : μ ∈ ArrayLaw.domain n) (v : Right n) (j : Level n) :
    Height.mass (fun z : Ω n (k+1) => if z.2 i = some w then (H.scheme hl).w μ z else 0)
      (fun z => H.bad z v.val j.val) ≤
      2 * (rate i * base μ w) * exp (-0.1*(q n j.val : ℝ)) := by
  have h := H.pin_pool hl i w hμ v j
  rw [sum_filter] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun z _ => ?_
  simp only [H.bad_right]

theorem bad_spec (hk : 10^14 ≤ k+1) (hμ : μ ∈ ArrayLaw.domain n)
    (i : Triple n) (w : Right n × Right n) (x : Word n) (j : Level n) :
    Height.mass (fun z : Ω n (k+1) => if z.2 i = some w then (H.scheme hl).w μ z else 0)
      (fun z => H.bad z x j.val) ≤ rate i * base μ w * exp (-0.05*(q n j.val : ℝ)) := by
  obtain ⟨hA,hB⟩ := H.both
  have hn : 0 ≤ rate i * base μ w :=
    mul_nonneg (probability H.hn i).1 (div_nonneg (Scheme.mu_pos hμ w.2).le (by positivity))
  have hd : (2 : ℝ) ≤ n := by exact_mod_cast (le_trans (by decide) H.hn : 2 ≤ n)
  have hlog := (one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)).trans
    (log_le_log (by norm_num) hd)
  have he : 4 ≤ exp (0.05 * (q n j.val : ℝ)) := by
    linarith only [hlog,(H.level_size j).1,add_one_le_exp (0.05 * (q n j.val : ℝ))]
  refine le_trans (b := 4 * (rate i * base μ w) * exp (-0.1*(q n j.val : ℝ))) ?_ ?_
  · by_cases hx : oddWord x
    · exact H.pin_left hl i w hk hμ ⟨x,hx⟩ j
    · exact (H.pin_right hl i w hμ ⟨x,hx⟩ j).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hn) (exp_pos _).le)
  · rw [mul_comm 4, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq ?_) hn
    rw [← exp_add]
    congr 1
    ring

end
end Cube1035.Model.Input
end

/- PositiveLevel -/
section
/-!
The positive-level contribution to (22). Count each selected occurrence at
its own slot in the pool, and apply the height tail with one pair prescribed.
-/

namespace Cube1035.Model
open Finset Draw Levels Rows Likelihood Balance Real
open scoped Classical
noncomputable section

variable {n k l : ℕ}

def occurrences {X : Type} [DecidableEq X] {d : ℕ} (x : Fin d → X) (w : X) : ℝ :=
  ∑ i, if x i = w then 1 else 0

theorem avg_occurrences {X : Type} [DecidableEq X] [Fintype X] {d : ℕ}
    (P : (Fin d → X) → ℝ) (hd : 0 < d) (w : X) :
    d * Cap.avg P w = ∑ x, P x * occurrences x w := by
  simpa [occurrences] using Cap.avg_test P hd (fun u => if u = w then (1:ℝ) else 0)

theorem occurrences_pool (v : Right n) (j : Level n) (z : Ω n l)
    (hs : q n j.val ≤ (candidates v j z).card) (w : Right n × Right n) :
    occurrences (picks v j z) w ≤ ∑ a ∈ pool v j, if z.2 a = some w then (1:ℝ) else 0 := by
  let f := slots (candidates v j z) _ hs
  have hm (i) : f i ∈ candidates v j z := slots_mem _ _ _ _
  have hf (i) : z.2 (f i) = some (picks v j z i) := by
    have he : (z.2 (f i)).isSome := (mem_filter.mp (hm i)).2
    rw [picks, takePairs, dite_eq_left hs]
    change z.2 (f i) = some ((z.2 (f i)).getD (v,v))
    cases h : z.2 (f i) with
    | none => simp [h] at he
    | some p => rfl
  have hsub : univ.map f ⊆ pool v j := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_map.mp ha
    exact (mem_filter.mp (hm i)).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => ite_nonneg zero_le_one le_rfl))
  rw [sum_map]
  simp only [hf, Option.some.injEq, occurrences]
  exact le_rfl

namespace Input
variable (H : Input n) (hl : k+1 ≤ 10^14) (μ : Right n → ℝ) (v : Right n) (j : Level n)

/-- Drop the cap and integrate out the observed labels, leaving a weighted
frequency in the actual list on the event selecting j. -/
theorem level_count (hμ : μ ∈ ArrayLaw.domain n) (b c : Right n) (α : Tu n (k+1)) :
    (q n j.val : ℝ) * H.atLevel hl μ v j b c α ≤
      ∑ z : Outcomes n, if H.event (α,z) v j then
        product ((H.scheme hl).draw μ α) z * occurrences (picks v j (α,z)) (b,c) else 0 := by
  obtain ⟨hA,hB⟩ := H.both
  have hq := q_pos (show 2 ≤ n by have := H.hn; omega) j.val
  have hb (w) : 0 ≤ base μ w := div_nonneg (Scheme.mu_pos hμ _).le (by positivity)
  let W := H.restricted hl α v j μ
  let R := H.readingLaw hl α v j (t n) μ
  have hsum (x) : ∑ y, joint W R y x = ∑ z, W x z :=
    sum_joint W R (fun _ z _ d => (H.r_law hl H.t_pos (α,z) hμ (order v d).val).2.1) x
  have hp (y : Reading n) :
      H.jointMass hl μ v j α y * ((H.infer hl α v j (t n) y).obs μ).weight n μ b c ≤
        Cap.avg (joint W R y) (b,c) :=
    ((Cap.observation_law (joint W R y) (base μ) hq (exp_pos (0.0001 * (n:ℝ))).le
      (H.infer_nonneg hl α v j H.t_pos hμ y) rfl hb
      (A := fun _ => True) (fun _ _ _ => trivial)).2 (b,c)).2.2.1
  unfold atLevel
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => hp y)
    (Nat.cast_nonneg (α := ℝ) _)).trans_eq ?_
  rw [mul_sum]
  simp_rw [avg_occurrences _ hq]
  rw [sum_comm]
  simp_rw [← sum_mul, hsum]
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases he : H.event (α,z) v j
  · simp only [W, restricted, he, true_and, ite_true, ite_mul, zero_mul]
    rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  · simp [W, restricted, he]

theorem level_prescribed (hμ : μ ∈ ArrayLaw.domain n) (b c : Right n) :
    (q n j.val : ℝ) * (∑ α, uniform (Tu n (k+1)) * H.atLevel hl μ v j b c α) ≤
      ∑ i ∈ pool v j, Height.mass
        (fun z : Ω n (k+1) => if z.2 i = some (b,c) then (H.scheme hl).w μ z else 0)
        (fun z => j.val ≤ H.ht z v.val) := by
  obtain ⟨hA,hB⟩ := H.both
  unfold Height.mass
  rw [sum_comm (s := pool v j), Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun α _ => ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (H.level_count hl μ v j hμ b c α)
    (uniform_pos _).le).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  have hw := (H.scheme hl).w_nonneg hμ (α,z)
  by_cases he : H.event (α,z) v j
  · rw [ite_eq_left he, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_left
      (occurrences_pool v j (α,z) (H.good_right (α,z) he.1) (b,c)) hw).trans_eq ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hh : j.val ≤ H.ht (α,z) v.val := he.1.ge
    simp only [ite_eq_left hh, mul_ite, mul_one, mul_zero]
  · rw [ite_eq_right he, mul_zero]
    refine sum_nonneg fun _ _ => ?_
    split
    · exact ite_nonneg hw le_rfl
    · exact le_rfl

theorem level_positive (hμ : μ ∈ ArrayLaw.domain n)
    (hpres : ∀ (i : Triple n) (w : Right n × Right n) (x : Word n) (d : ℕ), 1 ≤ d →
      Height.mass (fun z : Ω n (k+1) => if z.2 i = some w then (H.scheme hl).w μ z else 0)
        (fun z => d ≤ H.ht z x) ≤ rate i * base μ w * exp (-0.02*(q n (d-1):ℝ)))
    (hj : 1 ≤ j.val) (b c : Right n) :
    (∑ α, uniform (Tu n (k+1)) * H.atLevel hl μ v j b c α) ≤
      2 * exp (-0.02 * (q n (j.val-1):ℝ)) * base μ (b,c) := by
  have hq := q_pos (show 2 ≤ n by have := H.hn; omega) j.val
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (q n j.val:ℝ))).mp
  refine (H.level_prescribed hl μ v j hμ b c).trans ?_
  refine (sum_le_sum fun i _ => hpres i (b,c) v.val j.val hj).trans_eq ?_
  rw [← sum_mul, ← sum_mul, pool_rate]
  ring

end Input
end
end Cube1035.Model
end

/- Upper -/
section
namespace Cube1035.Model.Input
open Finset Draw Levels Rows Height Real
noncomputable section

variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14) (hk : 10^14 ≤ k+1)
variable {μ : Right n → ℝ}
include hk

theorem tail_spec (hμ : μ ∈ ArrayLaw.domain n) (i : Triple n) (w : Right n × Right n)
    (x : Cube1035.Word n) (d : ℕ) (hd : 1 ≤ d) :
    mass (fun z : Ω n (k+1) => if z.2 i = some w then (H.scheme hl).w μ z else 0)
      (fun z => d ≤ H.ht z x) ≤ rate i * base μ w * exp (-0.02*(q n (d-1):ℝ)) := by
  have hR : 0 ≤ rate i := (probability H.hn i).1
  have hB : 0 ≤ base μ w := div_nonneg (ArrayLaw.positive μ hμ _).le (by positivity)
  have hn : 2 ≤ n := le_trans (by decide) H.hn
  let W := fun z : Ω n (k+1) => if z.2 i = some w then (H.scheme hl).w μ z else 0
  have hW (z) : 0 ≤ W z := ite_nonneg (((H.probability_law hl).1 μ hμ).1 z) le_rfl
  refine height_tail hn (J n) H.bad W hW _ (mul_nonneg hR hB)
    (fun j => (q n j:ℝ)) (q_lower n) (q_double n) ?_ x d hd
  intro y j hj
  exact H.bad_spec hl hk hμ i w y ⟨j,Nat.lt_succ_of_le hj⟩

/-- Unconditional estimate (22), summing the zero-level normalization
bound and the positive-level prescribed-activation tails. -/
theorem eq22 (hμ : μ ∈ ArrayLaw.domain n) (v b c : Right n) :
    (H.L hl).cell μ ((H.L hl).adjusted μ) v b c ≤ (1+1/10^140) * base μ (b,c) := by
  exact H.total_upper hl μ v hμ b c fun j hj =>
    H.level_positive hl μ v j hμ (H.tail_spec hl hk hμ) hj b c

end
end Cube1035.Model.Input
end

