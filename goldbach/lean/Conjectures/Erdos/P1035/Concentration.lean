import Conjectures.Erdos.P1035.Transport

/- Event -/
section
namespace Cube1035
open Finset Equiv Reverse
variable {B : Type} [Fintype B] [DecidableEq B]

noncomputable def law (P : B → B → ℝ) (π : Perm B) : ℝ := wt P π / ∑ σ, wt P σ

theorem sum_law (P : B → B → ℝ) (hp : ∀ x y, 0 ≤ P x y)
    (hrow : ∀ x, ∑ y, P x y = 1) (hcol : ∀ y, ∑ x, P x y = 1) : ∑ π, law P π = 1 := by
  unfold law
  rw [← sum_div,div_self (normalizer_pos P hp hrow hcol).ne']

/-- The probability of any event observable on S can be compared with
independent draws from the rows of P. Nonnegative test functions also work. -/
theorem event_transfer (P : B → B → ℝ) (S : Finset B) (ρ : ℝ)
    (hb : ∀ A : B → B, (∑ π ∈ fib S A, law P π) ≤ ρ^S.card * ∏ i ∈ S, P i (A i))
    (F : (↥S → B) → ℝ) (hf : ∀ y, 0 ≤ F y) :
    (∑ π : Perm B, law P π * F (fun i => π i.val)) ≤
      ρ^S.card * ∑ y : ↥S → B, (∏ i : ↥S, P i.val (y i)) * F y := by
  classical
  let part := fun π : Perm B => fun i : ↥S => π i.val
  rw [← sum_fiberwise_of_maps_to (g := part) (t := univ) (fun π _ => mem_univ _),mul_sum]
  refine sum_le_sum fun y _ => ?_
  let A : B → B := fun x => if h : x ∈ S then y ⟨x,h⟩ else x
  have he : (univ.filter fun π => part π = y) = fib S A := by
    ext π
    simp only [mem_filter, mem_univ, true_and, mem_fib]
    constructor
    · intro h i hi
      simpa [A,hi,part] using congrFun h (⟨i,hi⟩ : ↥S)
    · intro h
      funext i
      simpa [part,A,i.property] using h i.val i.property
  have hprod : (∏ i ∈ S, P i (A i)) = ∏ i : ↥S, P i.val (y i) := by
    rw [← prod_attach]
    simp [A]
  rw [he]
  calc
    _ = (∑ π ∈ fib S A, law P π) * F y := by
      rw [sum_mul]
      refine sum_congr rfl fun π hπ => ?_
      have hy := (mem_filter.mp (he.symm ▸ hπ : π ∈ univ.filter fun σ => part σ = y)).2
      exact congrArg (fun t => law P π * F t) hy
    _ ≤ _ := by
      rw [←hprod,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb A) (hf y)

variable [Nonempty B]

open Transport in
theorem sample_of_overlaps (p : B → B → ℝ) (Δ : B → ℝ) {d : ℕ} {t : ℝ}
    (hd : 40000 ≤ d) (hN : (Fintype.card B : ℝ) = (2:ℝ)^(d-1))
    (ht : 0 < t) (ht' : t ≤ (d:ℝ) / Fintype.card B)
    (hp : ∀ u a, 0 ≤ p u a) (hrow : ∀ u, ∑ a, p u a = 1)
    (hΔ : ∀ a, 0 ≤ Δ a) (hΔ' : (∑ a, Δ a) ≤ 2 * Fintype.card B / (d:ℝ)^40)
    (hcol : ∀ a, 1 - Δ a ≤ ∑ u, p u a ∧ (∑ u, p u a) ≤ 1 + 2 / (d:ℝ)^40)
    (hover : ∀ a b, ∃ T : Finset B, 1 ≤ t * (T.card : ℝ) ∧
      ∀ u ∈ T, 1 / ((d:ℝ)*Fintype.card B) ≤ p u a ∧ 1 / ((d:ℝ)*Fintype.card B) ≤ p u b)
    (hh : ∀ u a, comparison p Δ t u a ≤ Real.exp (0.000002 * (d:ℝ)) / Fintype.card B) :
    ∃ P : B → B → ℝ, (∀ u a, 0 ≤ P u a) ∧ (∀ u, ∑ a, P u a = 1) ∧
      (∀ a, ∑ u, P u a = 1) ∧
      (∀ u a, (1 - 1/(d:ℝ)^30) * p u a ≤ P u a ∧
        P u a ≤ (1+1/(d:ℝ)^30) * comparison p Δ t u a) ∧
      (∀ π, 0 ≤ law P π) ∧ (∑ π, law P π = 1) ∧
      (∀ π, 0 < law P π → ∀ u, 0 < p u (π u)) ∧
      ∀ S : Finset B, (S.card : ℝ) ≤ Real.exp (0.02 * (d:ℝ)) →
        ∀ F : (↥S → B) → ℝ, (∀ y, 0 ≤ F y) →
          (∑ π : Perm B, law P π * F (fun i => π i.val)) ≤
            (1 + Real.exp (-(0.1:ℝ)*d))^S.card *
              ∑ y : ↥S → B, (∏ i : ↥S, P i.val (y i)) * F y := by
  have hd' : (2000:ℝ) ≤ d := by exact_mod_cast (show 2000 ≤ d by omega)
  obtain ⟨P,hp',hr,hc,hboth,hsupp,hcap,hg⟩ :=
    of_overlaps p Δ hd' (by positivity) ht ht' hp hrow hΔ hΔ' hcol hover hh
  have hZ := normalizer_pos P hp' hr hc
  refine ⟨P,hp',hr,hc,hboth,fun π => div_nonneg (wt_nonneg P hp' π) hZ.le,
    sum_law P hp' hr hc,?_,?_⟩
  · intro π hπ u
    apply (hsupp u (π u)).mp
    refine (hp' _ _).lt_of_ne fun he => ?_
    have hz : wt P π = 0 := prod_eq_zero (mem_univ u) he.symm
    simp [law,hz] at hπ
  · intro S hs
    exact event_transfer P S _ (fun A => weighted_sampling P hp' hr hc hd hN hcap hg A S hs)

end Cube1035
end

/- Product -/
section
namespace Cube1035.Rows
open Finset Equiv
variable {B A I : Type} [Fintype B] [Fintype A] [DecidableEq B]

noncomputable def product (P : B → A → ℝ) (x : B → A) := ∏ b, P b (x b)

omit [Fintype A] [DecidableEq B] in
lemma product_nonneg {P : B → A → ℝ} (hp : ∀ i a, 0 ≤ P i a) (x) :
    0 ≤ product P x := prod_nonneg fun b _ => hp b (x b)

theorem product_sum {P : B → A → ℝ} (hr : ∀ b, ∑ a, P b a = 1) :
    ∑ x, product P x = 1 := by
  unfold product
  rw [← Fintype.prod_sum (κ := fun _ : B => A) P]
  simp [hr]

def Reads (S : Finset B) (f : (B → A) → ℝ) :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

def exchange (S : Finset B) (z : (B → A) × (B → A)) : (B → A) × (B → A) :=
  (fun b => if b ∈ S then z.1 b else z.2 b, fun b => if b ∈ S then z.2 b else z.1 b)

omit [Fintype A] [Fintype B] in
theorem exchange_twice (S : Finset B) : Function.Involutive (exchange (A := A) S) := by
  intro z
  ext b <;> by_cases h : b ∈ S <;> simp [exchange,h]

omit [Fintype A] in
theorem exchange_prod (P : B → A → ℝ) (S : Finset B) (z : (B → A) × (B → A)) :
    product P (exchange S z).1 * product P (exchange S z).2 = product P z.1 * product P z.2 := by
  unfold product
  rw [←prod_mul_distrib,←prod_mul_distrib]
  refine prod_congr rfl fun b _ => ?_
  by_cases h : b ∈ S <;> simp [exchange,h,mul_comm]

/-- Exchange all coordinates outside the first support between two independent copies. -/
theorem split_expectation {P : B → A → ℝ} (hr : ∀ b, ∑ a, P b a = 1)
    {f g : (B → A) → ℝ} {S T : Finset B} (hs : Reads S f) (ht : Reads T g)
    (hd : Disjoint S T) :
    (∑ x, product P x * (f x * g x)) =
    (∑ x, product P x * f x) * (∑ x, product P x * g x) := by
  let F := fun z : (B → A) × (B → A) => product P z.1 * (f z.1 * g z.1) * product P z.2
  let G := fun z : (B → A) × (B → A) => product P z.1 * f z.1 * (product P z.2 * g z.2)
  have h : ∑ z, G z = ∑ z, F z := by
    apply Fintype.sum_equiv (exchange_twice S).toPerm
    intro z
    have hf : f (exchange S z).1 = f z.1 :=
      hs _ _ fun i hi => by simp [exchange,hi]
    have hg : g (exchange S z).1 = g z.2 :=
      ht _ _ fun i hi => by simp [exchange,disjoint_left.mp hd.symm hi]
    change G z = F (exchange S z)
    unfold G F
    rw [hf,hg,mul_right_comm (product P (exchange S z).1),exchange_prod]
    ring
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  dsimp only [G,F] at h
  simp_rw [← mul_sum,product_sum hr,mul_one,← sum_mul] at h
  exact h.symm

theorem independent {P : B → A → ℝ} (hr : ∀ b, ∑ a, P b a = 1)
    (s : Finset I) (S : I → Finset B) (f : I → (B → A) → ℝ)
    (hs : ∀ i ∈ s, Reads (S i) (f i)) (hd : (s : Set I).PairwiseDisjoint S) :
    (∑ x, product P x * ∏ i ∈ s, f i x) = ∏ i ∈ s, ∑ x, product P x * f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [product_sum hr]
  | @insert i s hi ih =>
    have hsub : (s : Set I) ⊆ ↑(insert i s) := fun _ hx => mem_insert_of_mem hx
    have ht : Reads (s.biUnion S) (fun x => ∏ j ∈ s, f j x) := by
      intro x y he
      exact prod_congr rfl fun j hj => hs j (mem_insert_of_mem hj) _ _
        (fun b hb => he b (mem_biUnion.mpr ⟨j,hj,hb⟩))
    have hdis : Disjoint (S i) (s.biUnion S) := by
      refine disjoint_left.mpr fun b hb hb' => ?_
      obtain ⟨j,hj,hjb⟩ := mem_biUnion.mp hb'
      exact disjoint_left.mp (hd (mem_insert_self ..) (mem_insert_of_mem hj)
        (by rintro rfl; contradiction)) hb hjb
    simp_rw [prod_insert hi]
    rw [split_expectation hr (hs i (mem_insert_self ..)) ht hdis,
      ih (fun j hj => hs j (mem_insert_of_mem hj)) (fun _ hj _ hk hne => hd (hsub hj) (hsub hk) hne)]


theorem projection [DecidableEq A] {P : B → A → ℝ} (hr : ∀ b, ∑ a, P b a = 1)
    (S : Finset B) (y : ↥S → A) :
    (∑ x : B → A with (fun i : ↥S => x i.val) = y, product P x) =
      ∏ i : ↥S, P i.val (y i) := by
  let p := fun (b : B) (a : A) =>
    if h : b ∈ S then (if a = y ⟨b,h⟩ then P b a else 0) else P b a
  have he (x : B → A) :
      (if (fun i : ↥S => x i.val) = y then product P x else 0) = ∏ b, p b (x b) := by
    split
    next h =>
      exact prod_congr rfl fun b _ => by
        by_cases hb : b ∈ S
        · have hx : x b = y ⟨b,hb⟩ := congrFun h ⟨b,hb⟩
          simp [p,hb,hx]
        · simp [p,hb]
    next h =>
      obtain ⟨b,hb⟩ := Function.ne_iff.mp h
      exact (prod_eq_zero (mem_univ b.val) (by simp [p,hb])).symm
  rw [sum_filter]
  simp_rw [he]
  rw [← Fintype.prod_sum (κ := fun _ : B => A) p, ← prod_mul_prod_compl S]
  have h1 : (∏ b ∈ Sᶜ, ∑ a, p b a) = 1 := prod_eq_one fun b hb => by
    simp [p,mem_compl.mp hb,hr]
  rw [h1,mul_one,←prod_attach]
  simp [p]

theorem projected_sum [DecidableEq A] {P : B → A → ℝ} (hr : ∀ b, ∑ a, P b a = 1)
    (S : Finset B) (F : (↥S → A) → ℝ) :
    (∑ x : B → A, product P x * F (fun i => x i.val)) =
      ∑ y : ↥S → A, (∏ i : ↥S, P i.val (y i)) * F y := by
  let part := fun x : B → A => fun i : ↥S => x i.val
  rw [←sum_fiberwise_of_maps_to (g := part) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun y _ => ?_
  rw [← projection hr S y, sum_mul]
  exact sum_congr rfl fun x hx =>
    congrArg (fun t => product P x * F t) (mem_filter.mp hx).2

theorem transfer {P : B → B → ℝ} (hr : ∀ b, ∑ a, P b a = 1) (S : Finset B) (ρ : ℝ)
    (hb : ∀ A : B → B, (∑ π ∈ Reverse.fib S A, law P π) ≤ ρ^S.card * ∏ i ∈ S, P i (A i))
    (F : (B → B) → ℝ) (hF : Reads S F) (hf : ∀ x, 0 ≤ F x) :
    (∑ π : Perm B, law P π * F π) ≤ ρ^S.card * ∑ x, product P x * F x := by
  let G := fun y : ↥S → B => F (fun b => if h : b ∈ S then y ⟨b,h⟩ else b)
  have he (x : B → B) : G (fun i => x i.val) = F x :=
    hF _ _ fun b hb => by simp [hb]
  have h := event_transfer P S ρ hb G (fun _ => hf _)
  rw [← projected_sum hr S G] at h
  simpa only [he] using h

end Cube1035.Rows
end

/- PairLaw -/
section
namespace Cube1035.Draw
open Finset Balance Rows
noncomputable section

variable {A B I : Type} [Fintype B]

theorem coordinate [Fintype A] [Fintype I] [DecidableEq I] [Nonempty A] (i : I) (f : A → ℝ) :
    ∑ x : I → A, uniform (I → A) * f (x i) = ∑ a, uniform A * f a := by
  let p (j : I) (a : A) := uniform A * if j = i then f a else 1
  have he (x : I → A) : uniform (I → A) * f (x i) = ∏ j, p j (x j) := by
    simp only [p,prod_mul_distrib,prod_const,card_univ]
    rw [prod_eq_single i]
    · simp [uniform]
    · intro b _ hb
      simp [hb]
    · simp
  simp_rw [he]
  rw [← Fintype.prod_sum (κ := fun _ : I => A) p, prod_eq_single i]
  · simp [p]
  · intro b _ hb
    simpa only [p, ite_eq_right hb, mul_one] using sum_uniform A
  · simp

variable [Fintype I] (R : A → B → Prop) (f : I → A) (μ : B → ℝ)

def fits (z : B × B) : Prop := ∀ i, R (f i) z.1 ∧ R (f i) z.2

open scoped Classical in
def raw (z : B × B) := if fits R f z then base μ z else 0

def pair (z : B × B) := raw R f μ z / Aux.ξ R f μ

open scoped Classical in
lemma kept (hμ : ∑ b, μ b = 1) :
    (∑ b, if ∀ i, R (f i) b then μ b else 0) = 1 - Aux.loss R f μ := by
  conv_rhs => rw [← hμ, Aux.loss, ← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  by_cases h : ∀ i, R (f i) b <;> simp [h, Aux.fail]

variable [Nonempty B]
open scoped Classical in
lemma sum_raw (hμ : ∑ b, μ b = 1) : (∑ z, raw R f μ z) = Aux.ξ R f μ := by
  rw [Fintype.sum_prod_type,Aux.ξ,← kept R f _ hμ,← kept R f _ (sum_uniform B),sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  by_cases hb : ∀ i, R (f i) b <;> by_cases hc : ∀ i, R (f i) c <;>
    simp [raw,fits,forall_and,hb,hc,base,uniform,div_eq_mul_inv,mul_comm]

lemma sum_pair (hμ : ∑ b, μ b = 1) (hξ : 0 < Aux.ξ R f μ) :
    ∑ z, pair R f μ z = 1 := by
  unfold pair
  rw [← sum_div, sum_raw R f μ hμ,div_self hξ.ne']

omit [Nonempty B] [Fintype I] in
lemma pair_nonneg (hμ : ∀ b, 0 ≤ μ b) (hξ : 0 < Aux.ξ R f μ) (z) :
    0 ≤ pair R f μ z := by
  apply div_nonneg _ hξ.le
  unfold raw
  split
  · exact div_nonneg (hμ _) (by positivity)
  · exact le_rfl

omit [Fintype I] in
lemma pair_pos (hμ : ∀ b, 0 < μ b) (hξ : 0 < Aux.ξ R f μ) (z) :
    0 < pair R f μ z ↔ fits R f z := by
  rw [pair,div_pos_iff_of_pos_right hξ]
  have hb : 0 < base μ z := div_pos (hμ _) (by positivity)
  unfold raw
  split
  next h => exact iff_of_true hb h
  next h => exact iff_of_false (lt_irrefl _) h

omit [Nonempty B] [Fintype I] in
lemma pair_le (hμ : ∀ b, 0 ≤ μ b) (hξ : 0 < Aux.ξ R f μ)
    (hc : (Aux.ξ R f μ)⁻¹ ≤ Real.exp (1/10^35)) (z) :
    pair R f μ z ≤ base μ z * Real.exp (1/10^35) := by
  have hb : 0 ≤ base μ z := div_nonneg (hμ _) (by positivity)
  rw [pair, div_eq_mul_inv]
  apply mul_le_mul _ hc (inv_nonneg.mpr hξ.le) hb
  unfold raw
  split
  · exact le_rfl
  · exact hb

def optional {Z : Type} (p : ℝ) (w : Z → ℝ) : Option Z → ℝ
  | none => 1-p
  | some z => p*w z

lemma sum_optional {Z : Type} [Fintype Z] (p : ℝ) {w : Z → ℝ}
    (hw : ∑ z, w z = 1) : ∑ z, optional p w z = 1 := by
  rw [Fintype.sum_option]
  simp only [optional,← mul_sum,hw,mul_one,sub_add_cancel]

lemma optional_nonneg {Z : Type} {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
    {w : Z → ℝ} (hw : ∀ z, 0 ≤ w z) (z) : 0 ≤ optional p w z := by
  cases z with
  | none => exact sub_nonneg.mpr hp.2
  | some z => exact mul_nonneg hp.1 (hw z)

end
end Cube1035.Draw
end

/- Experiment -/
section
namespace Cube1035.Draw
open Finset Balance Rows
noncomputable section

abbrev Tuples (K A : Type) (l : ℕ) := K → Fin l → A
abbrev Sample (K I A B : Type) (l : ℕ) := Tuples K A l × (I → Option (B × B))

/-- A triple has one activation rate and consults all the entries of a small
set of keys. Nothing in the conditional pair law depends on the triple's
position except through this set. -/
structure Scheme (K I A B : Type) [Fintype A] [Fintype B] (l : ℕ) where
  R : A → B → Prop
  left : ∀ a, (missed R a : ℝ) ≤ 1 / 10^200 * Fintype.card B
  right : ∀ b, (missed (flip R) b : ℝ) ≤ 1 / 10^200 * Fintype.card A
  keys : I → Finset K
  size : ∀ i, (keys i).card ≤ 801
  length : l ≤ 10^14
  rate : I → ℝ
  prob : ∀ i, 0 ≤ rate i ∧ rate i ≤ 1

namespace Scheme
variable {K I A B : Type} {l : ℕ} [Fintype A] [Fintype B]
variable (s : Scheme K I A B l)

def entries (i : I) (α : Tuples K A l) (j : ↥(s.keys i) × Fin l) :=
  α j.1.val j.2

def draw (μ : B → ℝ) (α : Tuples K A l) (i : I) :=
  optional (s.rate i) (pair s.R (s.entries i α) μ)

variable [Fintype K] [DecidableEq K] [Fintype I]

def w (μ : B → ℝ) (z : Sample K I A B l) :=
  uniform (Tuples K A l) * product (s.draw μ z.1) z.2

variable [Nonempty A] [Nonempty B] {M : ℝ} {μ : B → ℝ}

omit [Fintype I] in
theorem eq4 (i : I) (hμ : Admissible (1/10^40) M μ) :
    (∀ α, 0 < Aux.ξ s.R (s.entries i α) μ ∧
      (Aux.ξ s.R (s.entries i α) μ)⁻¹ ≤ Real.exp (1/10^35)) ∧
    (∑ α, uniform (Tuples K A l) * ((Aux.ξ s.R (s.entries i α) μ)⁻¹ - 1)) ≤ 1/10^180 := by
  apply Aux.normalizer s.R (s.entries i) _ (fun _ => (uniform_pos _).le) _ _ s.left s.right hμ
  · intro j f
    change ∑ α : Tuples K A l, uniform (Tuples K A l) * f (α j.1.val j.2) = _
    rw [coordinate j.1.val (fun x : Fin l → A => f (x j.2))]
    simp_rw [← mul_sum]
    simpa only [← mul_sum] using coordinate j.2 f
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
    exact_mod_cast Nat.mul_le_mul (s.size i) s.length

omit [Fintype I] in
lemma sum_draw (hμ : Admissible (1/10^40) M μ) (α : Tuples K A l) (i : I) :
    ∑ z, s.draw μ α i z = 1 :=
  sum_optional _ (sum_pair _ _ _ hμ.1 ((s.eq4 i hμ).1 α).1)

theorem sum_w [DecidableEq I] (hμ : Admissible (1/10^40) M μ) :
    ∑ z, s.w μ z = 1 := by
  rw [Fintype.sum_prod_type]
  unfold w
  simp only [←mul_sum,product_sum (s.sum_draw hμ _),mul_one]
  exact sum_uniform _

lemma mu_pos (hμ : Admissible (1/10^40) M μ) (b : B) : 0 < μ b :=
  lt_of_lt_of_le (mul_pos (by norm_num) (uniform_pos B)) (hμ.2 b).1

omit [Fintype I] in
theorem draw_nonneg (hμ : Admissible (1/10^40) M μ) (α : Tuples K A l) (i : I) (z) :
    0 ≤ s.draw μ α i z :=
  optional_nonneg (s.prob i) (pair_nonneg _ _ _ (fun b => (mu_pos hμ b).le)
    ((s.eq4 i hμ).1 α).1) z

theorem w_nonneg (hμ : Admissible (1/10^40) M μ) (z) : 0 ≤ s.w μ z :=
  mul_nonneg (uniform_pos _).le (product_nonneg (s.draw_nonneg hμ z.1) z.2)

omit [Fintype I] in
theorem draw_support (hμ : Admissible (1/10^40) M μ) {ρ : B → ℝ}
    (hρ : Admissible (1/10^40) M ρ) (α : Tuples K A l) (i : I) (z) :
    0 < s.draw μ α i z ↔ 0 < s.draw ρ α i z := by
  cases z with
  | none => exact Iff.rfl
  | some z =>
    simp only [draw,optional]
    by_cases hp : 0 < s.rate i
    · rw [mul_pos_iff_of_pos_left hp,mul_pos_iff_of_pos_left hp,
        pair_pos _ _ _ (mu_pos hμ) ((s.eq4 i hμ).1 α).1,
        pair_pos _ _ _ (mu_pos hρ) ((s.eq4 i hρ).1 α).1]
    · simp [le_antisymm (le_of_not_gt hp) (s.prob i).1]

theorem w_support (hμ : Admissible (1/10^40) M μ) {ρ : B → ℝ}
    (hρ : Admissible (1/10^40) M ρ) (z) :
    0 < s.w μ z ↔ 0 < s.w ρ z := by
  have eq (ν : B → ℝ) (hν : Admissible (1/10^40) M ν) :
      0 < s.w ν z ↔ ∀ i, 0 < s.draw ν z.1 i (z.2 i) := by
    rw [w,mul_pos_iff_of_pos_left (uniform_pos _),product]
    constructor
    · intro h i
      exact (s.draw_nonneg hν _ i _).lt_of_ne fun he =>
        h.ne' (prod_eq_zero (mem_univ i) he.symm)
    · exact fun h => prod_pos fun i _ => h i
  rw [eq μ hμ, eq ρ hρ]
  exact forall_congr' fun i => s.draw_support hμ hρ z.1 i (z.2 i)

end Scheme
end
end Cube1035.Draw
end

/- Distribution -/
section
namespace Cube1035.Draw.Scheme
open Finset Balance Rows
noncomputable section

variable {K I A B : Type} {l : ℕ} [Fintype A] [Fintype B]
variable (s : Scheme K I A B l)
variable {S : Set (B → ℝ)} {M : ℝ}

lemma continuous_ξ (i : I) (α : Tuples K A l) :
    Continuous (fun μ => Aux.ξ s.R (s.entries i α) μ) := by
  exact continuous_const.mul (continuous_const.sub
    (continuous_finsetSum univ fun b _ => (continuous_apply b).mul continuous_const))

variable [Fintype K] [DecidableEq K] [Nonempty A] [Nonempty B]
lemma continuous_pair (hs : ∀ μ ∈ S, Admissible (1/10^40) M μ)
    (i : I) (α : Tuples K A l) (z) :
    ContinuousOn (fun μ => pair s.R (s.entries i α) μ z) S := by
  apply ContinuousOn.div _ (s.continuous_ξ i α).continuousOn
    (fun μ hμ => ((s.eq4 i (hs μ hμ)).1 α).1.ne')
  by_cases h : fits s.R (s.entries i α) z
  · simp only [raw,ite_eq_left h,base]
    exact (continuous_apply z.2).continuousOn.div_const _
  · simp only [raw,ite_eq_right h]
    exact continuousOn_const

lemma continuous_draw (hs : ∀ μ ∈ S, Admissible (1/10^40) M μ)
    (i : I) (α : Tuples K A l) (z) :
    ContinuousOn (fun μ => s.draw μ α i z) S := by
  cases z with
  | none => exact continuousOn_const
  | some z => exact continuousOn_const.mul (s.continuous_pair hs i α z)

variable [Fintype I]
theorem continuous_w (hs : ∀ μ ∈ S, Admissible (1/10^40) M μ)
    (z : Sample K I A B l) : ContinuousOn (fun μ => s.w μ z) S := by
  exact continuousOn_const.mul
    (continuousOn_finsetProd univ fun i _ => s.continuous_draw hs i z.1 (z.2 i))

omit [Nonempty A] [Nonempty B] in
theorem active_fits {μ : B → ℝ}
    {z : Sample K I A B l} (hz : 0 < s.w μ z)
    (i : I) {b : B × B} (hb : z.2 i = some b) :
    fits s.R (s.entries i z.1) b := by
  by_contra h
  have h0 : s.draw μ z.1 i (z.2 i) = 0 := by
    simp [draw, hb,optional,pair,raw,h]
  have he : product (s.draw μ z.1) z.2 = 0 := prod_eq_zero (mem_univ i) h0
  exact hz.ne' (by rw [w,he,mul_zero])

end
end Cube1035.Draw.Scheme
end

/- HeightBall -/
section
namespace Cube1035.Height

variable {n : ℕ}

def shell (x : Word n) (s : ℕ) : Finset (Word n) :=
  Finset.univ.filter fun y => ham x y = s

def ball (x : Word n) (r : ℕ) : Finset (Word n) :=
  Finset.univ.filter fun y => ham x y ≤ r

@[simp] theorem mem_shell {x y : Word n} {s : ℕ} :
    y ∈ shell x s ↔ ham x y = s := by
  simp [shell]

@[simp] theorem mem_ball {x y : Word n} {r : ℕ} :
    y ∈ ball x r ↔ ham x y ≤ r := by
  simp [ball]

theorem card_shell (x : Word n) (s : ℕ) : (shell x s).card = n.choose s := by
  let diff (y : Word n) := Finset.univ.filter fun i => x i ≠ y i
  calc
    _ = ((Finset.univ : Finset (Fin n)).powersetCard s).card := by
      refine Finset.card_bij (fun y _ => diff y) ?_ ?_ ?_
      · intro y hy
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,mem_shell.mp hy⟩
      · intro y _ z _ he
        funext i
        have h : i ∈ diff y ↔ i ∈ diff z := by rw [he]
        simp [diff] at h
        cases h0 : x i <;> cases h1 : y i <;> cases h2 : z i <;>
          simp_all
      · intro t ht
        let y : Word n := fun i => if i ∈ t then !(x i) else x i
        have he : diff y = t := by
          ext i
          by_cases h : i ∈ t <;> simp [diff,y,h]
        refine ⟨y,mem_shell.mpr ?_,he⟩
        change (diff y).card = s
        exact (congrArg Finset.card he).trans (Finset.mem_powersetCard.mp ht).2
    _ = _ := by simp [Finset.card_powersetCard]

private theorem choose_le (m s : ℕ) : m.choose s ≤ m ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ]
    calc
      _ ≤ m.choose (s+1) * (s+1) := Nat.le_mul_of_pos_right _ (by omega)
      _ = m.choose s * (m - s) := Nat.choose_succ_right_eq m s
      _ ≤ _ := Nat.mul_le_mul ih (Nat.sub_le _ _)

theorem card_shell_le (x : Word n) (s : ℕ) : (shell x s).card ≤ n ^ s := by
  rw [card_shell]
  exact choose_le _ _

theorem card_ball_succ (x : Word n) (r : ℕ) :
    (ball x (r+1)).card = (ball x r).card + n.choose (r+1) := by
  have he : ball x (r+1) = ball x r ∪ shell x (r+1) := by
    ext y
    simp only [mem_ball, Finset.mem_union, mem_shell]
    omega
  have hd : Disjoint (ball x r) (shell x (r+1)) := by
    rw [Finset.disjoint_left]
    intro y hy hz
    have := mem_ball.mp hy
    have := mem_shell.mp hz
    omega
  rw [he, Finset.card_union_of_disjoint hd, card_shell]

theorem card_ball_zero (x : Word n) : (ball x 0).card = 1 := by
  have he : ball x 0 = shell x 0 := by
    ext y
    simp
  rw [he, card_shell, Nat.choose_zero_right]

theorem card_ball_eq (x y : Word n) (r : ℕ) :
    (ball x r).card = (ball y r).card := by
  induction r with
  | zero => rw [card_ball_zero, card_ball_zero]
  | succ r ih => rw [card_ball_succ, card_ball_succ, ih]

theorem card_ball_growth (x : Word n) (r C : ℕ) (hr : n-r ≤ C*(r+1)) :
    (ball x (r+1)).card ≤ (C+1)*(ball x r).card := by
  have hb : n.choose r ≤ (ball x r).card := by
    rw [← card_shell x]
    exact Finset.card_le_card fun _ hy => mem_ball.mpr (mem_shell.mp hy).le
  have hu : n.choose (r+1) ≤ C * (ball x r).card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < r+1 by omega)
    rw [Nat.choose_succ_right_eq, Nat.mul_comm C (ball x r).card, Nat.mul_assoc]
    exact Nat.mul_le_mul hb hr
  rw [card_ball_succ, Nat.add_mul, Nat.one_mul]
  omega

theorem card_ball_thousand (x : Word n) :
    (ball x (n/1000+1)).card ≤ 1001 * (ball x (n/1000)).card :=
  card_ball_growth x (n/1000) 1000 (by omega)

theorem card_ball_twothousand (x : Word n) :
    (ball x (n/1000+1)).card ≤ 2000 * (ball x (n/1000)).card :=
  (card_ball_thousand x).trans (Nat.mul_le_mul_right _ (by decide))

end Cube1035.Height
end

/- Binom -/
section
/-! Elementary bounds on the size of a single Hamming-weight fiber. -/

namespace Cube1035.Keys

theorem count_weight (m j : ℕ) :
    (Finset.univ.filter fun w : Fin m → Bool =>
      (Finset.univ.filter fun i => w i = true).card = j).card = m.choose j := by
  have he : (Finset.univ.filter fun w : Fin m → Bool =>
      (Finset.univ.filter fun i => w i = true).card = j) =
      Height.shell (fun _ : Fin m => false) j := by
    ext w
    simp [Height.ham]
  rw [he, Height.card_shell]

private theorem odd_step (r : ℕ) :
    (2*r+1).choose r * (r+1) = (2*r).choose r * (2*r+1) := by
  rw [Nat.choose_mul_succ_eq, show 2*r+1-r = r+1 by omega]

private theorem even_step (r : ℕ) :
    (2*(r+1)).choose (r+1) * (r+1) = 2 * ((2*r).choose r * (2*r+1)) := by
  rw [show 2*(r+1) = 2*r+1+1 by omega, ← Nat.add_one_mul_choose_eq, ← odd_step]
  ring

private theorem center_even (r : ℕ) :
    ((2*r).choose r)^2 * (2*r+1) ≤ 4^(2*r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (r+1)^2 by positivity)
    calc
      _ = ((2*(r+1)).choose (r+1) * (r+1))^2 * (2*r+3) := by ring
      _ = (((2*r).choose r)^2 * (2*r+1)) * (4 * ((2*r+1)*(2*r+3))) := by
        rw [even_step]
        ring
      _ ≤ 4^(2*r) * (4^2 * (r+1)^2) := by
        exact Nat.mul_le_mul ih (by nlinarith)
      _ = _ := by
        rw [show 2*r.succ = 2*r+2 by omega, pow_add]
        ring

private theorem center_odd (r : ℕ) :
    ((2*r+1).choose r)^2 * (2*r+1+1) ≤ 4^(2*r+1) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (r+1)^2 by positivity)
  calc
    _ = ((2*r+1).choose r * (r+1))^2 * (2*r+2) := by ring
    _ = (((2*r).choose r)^2 * (2*r+1)) * ((2*r+1)*(2*r+2)) := by
      rw [odd_step]
      ring
    _ ≤ 4^(2*r) * (4 * (r+1)^2) :=
      Nat.mul_le_mul (center_even r) (by nlinarith)
    _ = _ := by rw [pow_succ]; ring

theorem choose_sq (m j : ℕ) : (m.choose j)^2 * (m+1) ≤ 4^m := by
  refine le_trans (Nat.mul_le_mul_right (m+1)
    (Nat.pow_le_pow_left (Nat.choose_le_middle j m) 2)) ?_
  let r := m / 2
  change (m.choose r)^2 * (m+1) ≤ 4^m
  rcases (show m = 2*r ∨ m = 2*r+1 by unfold r; omega) with h | h
  · rw [h]
    exact center_even r
  · rw [h]
    exact center_odd r


end Cube1035.Keys
end

/- Chunk -/
section
namespace Cube1035.Keys
open Finset
variable {n m r : ℕ}

abbrev Blocks (n m r : ℕ) := (Fin 400 × Fin m) ⊕ Fin r ≃ Fin n

noncomputable def partition (n : ℕ) : Blocks n (n/400) (n % 400) :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_prod,Fintype.card_fin]
    omega)

def chunk (e : Blocks n m r) (x : Word n) (b : Fin 400) : Word m :=
  fun i => x (e (.inl (b,i)))

def split (e : Blocks n m r) (x : Word n) : (Fin 400 → Word m) × Word r :=
  (chunk e x, fun i => x (e (.inr i)))

theorem split_inj (e : Blocks n m r) : Function.Injective (split e) := by
  intro x y h
  funext i
  obtain ⟨a,rfl⟩ := e.surjective i
  rcases a with ⟨b,j⟩|j
  · exact congrFun (congrFun (congrArg Prod.fst h) b) j
  · exact congrFun (congrArg Prod.snd h) j

def weightKey (e : Blocks n m r) (x : Word n) : Fin 400 → ℕ :=
  fun b => (Ones (chunk e x b)).card

lemma ones_dist (x y : Word n) :
    Nat.dist (Ones x).card (Ones y).card ≤ Height.ham x y := by
  have h1 (x y : Word n) : (Ones x).card ≤ (Ones y).card + Height.ham x y := by
    have hs : Ones x ⊆ Ones y ∪ (univ.filter fun j => x j ≠ y j) := by
      intro j hj
      by_cases he : x j = y j
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, he.symm.trans (mem_filter.mp hj).2⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he⟩)
    exact (card_le_card hs).trans (card_union_le _ _)
  have hxy := h1 x y
  have hyx := h1 y x
  rw [Height.ham_comm] at hyx
  unfold Nat.dist
  omega

set_option maxRecDepth 4096 in
theorem key_lipschitz (e : Blocks n m r) (x y : Word n) :
    (∑ b, Nat.dist (weightKey e x b) (weightKey e y b)) ≤ Height.ham x y := by
  let diff := fun b => univ.filter fun i => chunk e x b i ≠ chunk e y b i
  let pos := fun b i => e (Sum.inl (b,i))
  let region := fun b => (diff b).image (pos b)
  have hd : (↑(Finset.univ : Finset (Fin 400)) : Set (Fin 400)).PairwiseDisjoint region := by
    intro b _ c _ hbc
    refine disjoint_left.mpr fun j hb hc => ?_
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    obtain ⟨k,_,he⟩ := mem_image.mp hc
    exact hbc (congrArg Prod.fst (Sum.inl.inj (e.injective he.symm)))
  have hs : univ.biUnion region ⊆ univ.filter (fun i => x i ≠ y i) := by
    intro j hj
    obtain ⟨b,_,h⟩ := mem_biUnion.mp hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  apply le_trans _ (card_le_card hs)
  rw [card_biUnion hd]
  refine sum_le_sum fun b _ => ?_
  unfold region
  rw [card_image_of_injective _ (show Function.Injective (pos b) from
    fun i j h => congrArg Prod.snd (Sum.inl.inj (e.injective h)))]
  exact ones_dist _ _


def fiber (e : Blocks n m r) (a : Fin 400 → ℕ) :=
  univ.filter fun x => weightKey e x = a

theorem fiber_count (e : Blocks n m r) (a : Fin 400 → ℕ) :
    (fiber e a).card ≤ (∏ i, m.choose (a i)) * 2^r := by
  let T := fun i => univ.filter (fun y : Word m => (Ones y).card = a i)
  let Z := Fintype.piFinset (δ := fun _ => Word m) T ×ˢ (univ : Finset (Word r))
  have h : (fiber e a).card ≤ Z.card := by
    refine card_le_card_of_injOn (split e) ?_ (split_inj e).injOn
    intro x hx
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_),mem_univ _⟩
    exact mem_filter.mpr ⟨mem_univ _,congrFun (mem_filter.mp hx).2 i⟩
  refine h.trans_eq ?_
  rw [card_product,card_univ,card_word,Fintype.card_piFinset]
  exact congrArg (fun z => z * 2^r) (prod_congr rfl fun i _ => count_weight m (a i))

theorem fiber_bound (e : Blocks n m r) (a : Fin 400 → ℕ) :
    (fiber e a).card * (m+1)^200 ≤ 2^n := by
  have hn : 400*m+r=n := by
    simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using Fintype.card_congr e
  have hprod : (∏ i, m.choose (a i))^2 * (m+1)^400 ≤ (4^m)^400 := by
    have h := prod_le_prod (s := univ) (fun i _ => choose_sq m (a i))
    rw [prod_mul_distrib,prod_pow,prod_const,prod_const,card_univ,Fintype.card_fin] at h
    exact h
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
  have h := Nat.pow_le_pow_left (Nat.mul_le_mul_right ((m+1)^200) (fiber_count e a)) 2
  apply h.trans
  rw [mul_right_comm, mul_pow,mul_pow,← pow_mul,show 200*2=400 by rfl]
  apply (Nat.mul_le_mul_right ((2^r)^2) hprod).trans
  rw [←pow_mul,mul_comm m,pow_right_comm 2 r 2,pow_right_comm 2 n 2,
    show (2:ℕ)^2=4 by rfl,←pow_add,hn]


theorem many_fibers (e : Blocks n m r) (S : Finset (Fin 400 → ℕ)) :
    (S.biUnion (fiber e)).card * (m+1)^200 ≤ S.card * 2^n := by
  calc
    _ ≤ (∑ a ∈ S, (fiber e a).card) * (m+1)^200 :=
      Nat.mul_le_mul_right _ card_biUnion_le
    _ ≤ ∑ _a ∈ S, 2^n := by
      rw [sum_mul]
      exact sum_le_sum fun a _ => fiber_bound e a
    _ = _ := by simp

theorem collection {V : Type} (e : Blocks n m r) (pos : V → Word n)
    (hp : Function.Injective pos) (s : Finset V) :
    s.card * (m+1)^200 ≤ (s.image (weightKey e ∘ pos)).card * 2^n := by
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card_of_injOn pos ?_ hp.injOn))
    (many_fibers e (s.image (weightKey e ∘ pos)))
  intro v hv
  exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hv,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

end Cube1035.Keys
end

/- KeySpace -/
section
/-! Geometry of the 400 integer coordinates used as keys in §2. -/
namespace Cube1035.Keys
open Finset

abbrev Key := Fin 400 → ℕ

def dist (a b : Key) : ℕ := ∑ i, Nat.dist (a i) (b i)

@[simp] theorem dist_self (a : Key) : dist a a = 0 := by
  simp [dist]

theorem dist_comm (a b : Key) : dist a b = dist b a := by
  exact sum_congr rfl fun i _ => Nat.dist_comm (a i) (b i)

theorem dist_triangle (a b c : Key) : dist a c ≤ dist a b + dist b c := by
  unfold dist
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => Nat.dist.triangle_inequality _ _ _

theorem coord_le (a b : Key) (i : Fin 400) : Nat.dist (a i) (b i) ≤ dist a b :=
  single_le_sum (f := fun j => Nat.dist (a j) (b j)) (fun _ _ => Nat.zero_le _) (mem_univ i)

private def step (x : Key) (t : Fin 400 × Bool) : Key :=
  fun j => if j = t.1 then (if t.2 then x j + 1 else x j - 1) else x j

private theorem one_step {x y : Key} (h : dist x y ≤ 1) (hne : x ≠ y) :
    ∃ t, step x t = y := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! he
    exact hne (funext he)
  have hi' := (coord_le x y i).trans h
  refine ⟨(i,decide (x i < y i)),?_⟩
  funext j
  by_cases hj : j = i
  · subst j
    simp only [step, ite_true, decide_eq_true_eq]
    unfold Nat.dist at hi'
    split <;> omega
  · simp only [step, hj, ite_false]
    have hpair : Nat.dist (x j) (y j) + Nat.dist (x i) (y i) ≤ 1 := by
      have hs : (∑ k ∈ ({j,i} : Finset (Fin 400)), Nat.dist (x k) (y k)) ≤ dist x y :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      simpa only [sum_pair hj] using hs.trans h
    have hpos := Nat.dist_pos_of_ne hi
    exact Nat.eq_of_dist_eq_zero (by omega)

set_option maxRecDepth 4096 in
/-- A key has at most 800 distinct neighbors other than itself. -/
theorem card_one (x : Key) (S : Finset Key) (h : ∀ y ∈ S, dist x y ≤ 1) :
    S.card ≤ 801 := by
  let next : Option (Fin 400 × Bool) → Key := fun t => Option.elim t x (step x)
  have hs : S ⊆ univ.image next := by
    intro y hy
    refine mem_image.mpr ?_
    rcases Classical.em (x = y) with he | he
    · exact ⟨none,mem_univ _,he⟩
    obtain ⟨t,ht⟩ := one_step (h y hy) he
    exact ⟨some t,mem_univ _,ht⟩
  exact ((card_le_card hs).trans card_image_le).trans_eq (by simp)

/-- Every coordinate lies in an interval of length at most 2r+1.
Truncation at zero can only reduce the number of keys. -/
theorem card_ball (x : Key) (S : Finset Key) (r : ℕ) (h : ∀ y ∈ S, dist x y ≤ r) :
    S.card ≤ (2*r+1)^400 := by
  let decode := fun z : Fin 400 → Fin (2*r+1) => fun i => x i - r + (z i).val
  have hs : S ⊆ univ.image decode := by
    intro y hy
    have hc (i : Fin 400) := (coord_le x y i).trans (h y hy)
    unfold Nat.dist at hc
    let z : Fin 400 → Fin (2*r+1) := fun i =>
      ⟨y i - (x i - r), by have := hc i; omega⟩
    refine mem_image.mpr ⟨z,mem_univ _,?_⟩
    funext i
    change x i - r + (y i - (x i - r)) = y i
    have := hc i
    omega
  exact ((card_le_card hs).trans card_image_le).trans_eq (by simp)

end Cube1035.Keys
end

/- BallExp -/
section
/-!
Hamming ball estimates for the number of potentially dependent variables in
§3 (11) of the spanning hypercube argument.
https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1035-spanning-hypercube/proof.md
-/

namespace Cube1035.Height
open Finset Real

variable {n r : ℕ}

theorem card_ball_sum (x : Word n) (r : ℕ) :
    (ball x r).card = ∑ i ∈ range (r+1), n.choose i := by
  induction r with
  | zero => simp [card_ball_zero]
  | succ r ih => rw [card_ball_succ, sum_range_succ, ih]

/-- Weight the i-th shell by z^i. On the ball every weight is at least z^r. -/
theorem card_ball_weighted (x : Word n) (hr : r ≤ n) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (ball x r).card * z^r ≤ (1+z)^n := by
  rw [card_ball_sum, Nat.cast_sum, sum_mul, add_comm 1 z, add_pow]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.succ_le_succ hr)) (fun i _ _ => by positivity))
  intro i hi
  rw [one_pow, mul_one, mul_comm (n.choose i : ℝ)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hz hz'
    (Nat.le_of_lt_succ (mem_range.mp hi))) (Nat.cast_nonneg _)

theorem card_ball_binomial (x : Word n) (hr : r ≤ n) :
    ((ball x r).card : ℝ) ≤ 100^r * (1+1/100)^n := by
  have h := card_ball_weighted x hr (by norm_num : (0:ℝ) ≤ 1/100) (by norm_num)
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one,
    div_le_iff₀ (by positivity), mul_comm ((1+1/100:ℝ)^n)] at h
  exact h

private theorem hundred : 100 ≤ exp 5 := by
  calc
    _ ≤ (1/10 + 1 : ℝ)^50 := by norm_num
    _ ≤ exp (1/10) ^ 50 := pow_le_pow_left₀ (by norm_num) (add_one_le_exp _) _
    _ = exp 5 := by rw [← exp_nat_mul]; norm_num

theorem card_ball_exp (x : Word n) (hr : r ≤ n/200) :
    ((ball x r).card : ℝ) ≤ exp (0.04 * (n:ℝ)) := by
  have hr' : (r:ℝ)*200 ≤ n := by exact_mod_cast (show r * 200 ≤ n by omega)
  refine (card_ball_binomial x (r := r) (by omega)).trans ?_
  calc
    _ ≤ exp 5 ^ r * exp (1/100) ^ n := by
      refine mul_le_mul (pow_le_pow_left₀ (by norm_num) hundred _)
        (pow_le_pow_left₀ (by norm_num) ?_ _) (by positivity) (by positivity)
      rw [add_comm]
      exact add_one_le_exp _
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_le_exp]
      linarith [Nat.cast_nonneg (α := ℝ) n]

/-- The shell at distance two already contains enough labels. -/
theorem card_ball_lower (x : Word n) (hn : 8001 ≤ n) :
    4000*n ≤ (ball x (n/1000)).card := by
  calc
    _ ≤ n.choose 2 := by
      have hc := Nat.choose_succ_right_eq n 1
      rw [Nat.choose_one_right] at hc
      change n.choose 2 * 2 = n * (n-1) at hc
      have h := Nat.mul_le_mul_left n (show 8000 ≤ n-1 by omega)
      omega
    _ ≤ _ := by
      rw [← card_shell x]
      exact card_le_card fun y hy => mem_ball.mpr ((mem_shell.mp hy).le.trans (by omega))

end Cube1035.Height
end

/- Touch -/
section
namespace Cube1035.Keys
open Finset
variable {n m r : ℕ} {V : Type} [Fintype V]
variable (e : Blocks n m r) (pos : V → Word n)

theorem adjacent (x y : Word n) (h : Height.ham x y = 1) :
    dist (weightKey e x) (weightKey e y) ≤ 1 := (key_lipschitz e x y).trans h.le

omit [Fintype V] in
theorem close_fibers (hp : Function.Injective pos)
    (x : Word n) (a : ℕ) (s : Finset V)
    (hs : ∀ v ∈ s, dist (weightKey e x) (weightKey e (pos v)) ≤ a) :
    s.card * (m+1)^200 ≤ (2*a+1)^400 * 2^n := by
  apply (collection e pos hp s).trans
  apply Nat.mul_le_mul_right
  refine card_ball (weightKey e x) _ a fun b hb => ?_
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  exact hs v hv

omit [Fintype V] in
theorem spatial_count (hp : Function.Injective pos)
    (x : Word n) (d : ℕ) (hd : d ≤ n/200) (s : Finset V)
    (hs : ∀ v ∈ s, Height.ham x (pos v) ≤ d) :
    (s.card : ℝ) ≤ Real.exp (0.04*n) := by
  have h : s.card ≤ (Height.ball x d).card :=
    card_le_card_of_injOn pos (fun i hi => Height.mem_ball.mpr (hs i hi)) hp.injOn
  exact (Nat.cast_le.mpr h).trans (Height.card_ball_exp x hd)

def touch (a d : ℕ) (v w : V) : Prop :=
  dist (weightKey e (pos v)) (weightKey e (pos w)) ≤ a ∨ Height.ham (pos v) (pos w) ≤ d

instance (a d : ℕ) : DecidableRel (touch e pos a d) := by
  intro v w
  unfold touch
  infer_instance

theorem touch_bound (hp : Function.Injective pos) (a d : ℕ) (hd : d ≤ n/200)
    (v : V) :
    ((univ.filter (touch e pos a d v)).card : ℝ) ≤
      (2*(a:ℝ)+1)^400 * 2^n / ((m:ℝ)+1)^200 + Real.exp (0.04*n) := by
  classical
  let S := univ.filter fun w => dist (weightKey e (pos v)) (weightKey e (pos w)) ≤ a
  let T := univ.filter fun w => Height.ham (pos v) (pos w) ≤ d
  have hs : (S.card : ℝ) ≤ (2*(a:ℝ)+1)^400 * 2^n / ((m:ℝ)+1)^200 := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast close_fibers e pos hp (pos v) a S (fun i hi => (mem_filter.mp hi).2)
  have ht := spatial_count pos hp (pos v) d hd T (fun i hi => (mem_filter.mp hi).2)
  refine le_trans ?_ (add_le_add hs ht)
  have hu : univ.filter (touch e pos a d v) ⊆ S ∪ T := by
    intro w hw
    rcases (mem_filter.mp hw).2 with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact_mod_cast (card_le_card hu).trans (card_union_le S T)

end Cube1035.Keys
end

/- Levels -/
section
/-!
Length of the lists and the last level in §2 of the spanning hypercube argument.
https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1035-spanning-hypercube/proof.md
-/

namespace Cube1035.Levels
open Height Real

noncomputable def q (n j : ℕ) : ℕ := 2^j * ⌈10^6 * log (n:ℝ)⌉₊

variable {n j : ℕ}

theorem q_zero (n : ℕ) : q n 0 = ⌈10^6 * log (n:ℝ)⌉₊ := by simp [q]

theorem q_lower (n : ℕ) : 10^6 * log (n:ℝ) ≤ (q n 0 : ℝ) := by
  rw [q_zero]
  exact Nat.le_ceil _

theorem q_zero_pos (hn : 2 ≤ n) : 0 < q n 0 := by
  have hlog : 0 < log (n:ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [q_zero]
  exact Nat.ceil_pos.mpr (by positivity)

theorem q_succ (n j : ℕ) : q n (j+1) = 2 * q n j := by
  rw [q, q, pow_succ', Nat.mul_assoc]

theorem q_double (n j : ℕ) : 2 * (q n j : ℝ) ≤ q n (j+1) := by
  rw [q_succ, Nat.cast_mul, Nat.cast_two]

theorem q_mono (n : ℕ) : Monotone (q n) := by
  intro i j hij
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hij)

theorem q_pos (hn : 2 ≤ n) (j : ℕ) : 0 < q n j :=
  (q_zero_pos hn).trans_le (q_mono n (Nat.zero_le j))

theorem pow_le_q (hn : 2 ≤ n) (j : ℕ) : 2^j ≤ q n j := by
  have h := q_zero_pos hn
  rw [q_zero] at h
  exact Nat.le_mul_of_pos_right _ h

private theorem exists_level (n : ℕ) : ∃ j, n < 2 ∨ 1000*n ≤ q n j := by
  rcases lt_or_ge n 2 with hn | hn
  · exact ⟨0, Or.inl hn⟩
  exact ⟨1000*n, Or.inr (Nat.lt_two_pow_self.le.trans (pow_le_q hn _))⟩

/-- At n ≥ 2 this is the first level whose list has at least 1000 n entries. -/
noncomputable def J (n : ℕ) : ℕ := Nat.find (exists_level n)

theorem q_J_lower (hn : 2 ≤ n) : 1000*n ≤ q n (J n) :=
  (Nat.find_spec (exists_level n)).resolve_left (not_lt.mpr hn)

theorem q_before (hj : j < J n) : q n j < 1000*n :=
  lt_of_not_ge fun h => Nat.find_min (exists_level n) hj (Or.inr h)

private theorem log_upper (hn : 1000000 ≤ n) : log (n:ℝ) ≤ (n:ℝ)/1000 := by
  have hd : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hs := mul_le_mul_of_nonneg_right hd hn0.le
  have he : (n:ℝ)/1000 ≤ exp ((n:ℝ)/2000) := by
    calc
      _ ≤ ((n:ℝ)/4000)^2 := by linarith
      _ ≤ exp ((n:ℝ)/4000)^2 := pow_le_pow_left₀ (by positivity)
        (by linarith [add_one_le_exp ((n:ℝ)/4000)]) _
      _ = _ := by rw [sq, ← exp_add]; congr 1; linarith
  apply (log_le_iff_le_exp hn0).mpr
  calc
    _ ≤ ((n:ℝ)/1000)^2 := by linarith
    _ ≤ exp ((n:ℝ)/2000)^2 := pow_le_pow_left₀ (by positivity) he _
    _ = _ := by rw [sq, ← exp_add]; congr 1; linarith

theorem q_zero_upper (hn : 1000000 ≤ n) : q n 0 < 2000*n := by
  have hd : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ log (n:ℝ) := log_nonneg (by linarith)
  have h : (q n 0 : ℝ) < 10^6 * log (n:ℝ) + 1 := by
    rw [q_zero]
    exact Nat.ceil_lt_add_one (by positivity)
  exact_mod_cast (show (q n 0 : ℝ) < 2000 * (n:ℝ) by linarith [log_upper hn])

theorem q_J_upper (hn : 1000000 ≤ n) : q n (J n) < 2000*n := by
  cases h : J n with
  | zero => exact q_zero_upper hn
  | succ j =>
    have hb := q_before (n := n) (j := j) (by omega)
    rw [q_succ]
    omega

theorem J_le_four (hn : 1000000 ≤ n) : (J n : ℝ) ≤ 4 * log (n:ℝ) := by
  have hd : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hpow : (2:ℝ)^(J n) ≤ 2000 * (n:ℝ) := by
    exact_mod_cast (pow_le_q (by omega : 2 ≤ n) (J n)).trans (q_J_upper hn).le
  have h := log_le_log (by positivity) hpow
  rw [log_pow, log_mul (by norm_num) hn0.ne'] at h
  have ht : 1/2 ≤ log 2 := by
    have h' := log_le_sub_one_of_pos (show (0:ℝ) < 1/2 by norm_num)
    rw [one_div, log_inv] at h'
    linarith
  have hk : log 2000 ≤ log (n:ℝ) := log_le_log (by norm_num) (by linarith)
  linarith only [h,hk,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (J n))]

theorem J_le (hn : 1000000 ≤ n) : (J n : ℝ) ≤ 100 * log (n:ℝ) := by
  linarith only [J_le_four hn, Nat.cast_nonneg (α := ℝ) (J n)]

theorem fits (x : Word n) (hn : 1000000 ≤ n) (hj : j ≤ J n) :
    2 * q n j ≤ (ball x (n/1000)).card := by
  refine le_trans ?_ (card_ball_lower x (by omega))
  have h := (q_mono n hj).trans (q_J_upper hn).le
  omega

end Cube1035.Levels
end

/- Neighbors -/
section
/-! Odd neighborhoods of even cube vertices and the intersection bound
used to select disjoint samples in §7 of the spanning hypercube proof. -/

namespace Cube1035
open Finset
variable {n : ℕ}

noncomputable def neigh (v : Right n) : Finset (Left n) := by
  classical
  exact univ.filter fun u => edge u.val v.val

@[simp] theorem mem_neigh {u : Left n} {v : Right n} :
    u ∈ neigh v ↔ edge u.val v.val := by
  classical
  simp [neigh]

theorem edge_iff_toggle {x y : Word n} : edge x y ↔ ∃ i, toggle i x = y := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := card_eq_one.mp h
    refine ⟨i,?_⟩
    funext j
    have hm : x j ≠ y j ↔ j = i := by
      have h' := Finset.ext_iff.mp hi j
      simpa using h'
    by_cases hj : j = i
    · have hd := hm.mpr hj
      unfold toggle
      rw [ite_eq_left hj]
      cases h₁ : x j <;> cases h₂ : y j <;> simp [h₁,h₂] at hd ⊢
    · simpa [toggle,hj] using (not_not.mp (mt hm.mp hj))
  · rintro ⟨i,rfl⟩
    exact toggle_edge i x

theorem neigh_eq_image (v : Right n) :
    neigh v = univ.image (fun i : Fin n => (swapSides i).symm v) := by
  ext u
  rw [mem_neigh, mem_image]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := edge_iff_toggle.mp h.symm
    exact ⟨i,mem_univ _,Subtype.ext hi⟩
  · rintro ⟨i,_,rfl⟩
    exact (toggle_edge i v.val).symm

theorem neigh_injective (v : Right n) :
    Function.Injective (fun i : Fin n => (swapSides i).symm v) := by
  intro i j hij
  by_contra h
  have ht : toggle i v.val i = toggle j v.val i :=
    congrArg (fun x : Left n => x.val i) hij
  simp [toggle,h] at ht

@[simp] theorem card_neigh (v : Right n) : (neigh v).card = n := by
  rw [neigh_eq_image,card_image_of_injective _ (neigh_injective v),card_univ,Fintype.card_fin]

/-- Each intersecting neighborhood is reached by two ordered coordinate
changes. The diagonal pairs return to the starting vertex. -/
theorem neigh_overlap (v : Right n) :
    (univ.filter (fun w : Right n => ¬Disjoint (neigh v) (neigh w))).card ≤ n^2 := by
  let reach := fun p : Fin n × Fin n => swapSides p.2 ((swapSides p.1).symm v)
  have hsub : (univ.filter (fun w : Right n => ¬Disjoint (neigh v) (neigh w))) ⊆
      univ.image reach := by
    intro w hw
    obtain ⟨u,hu,huw⟩ := not_disjoint_iff.mp (mem_filter.mp hw).2
    rw [neigh_eq_image] at hu huw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,hj⟩ := mem_image.mp huw
    exact mem_image.mpr ⟨(i,j),mem_univ _,(swapSides j).eq_symm_apply.mp hj.symm⟩
  exact ((card_le_card hsub).trans card_image_le).trans_eq (by simp [sq])

theorem card_biUnion_neigh (s : Finset (Right n)) (hs : (s : Set (Right n)).PairwiseDisjoint neigh) :
    (s.biUnion neigh).card = s.card * n := by
  rw [Finset.card_biUnion hs]
  simp


end Cube1035
end

/- HeightTail -/
section
/-! Height tails in §2, equation (6), of the spanning hypercube argument.
Group the witnesses by their level j and use one Hamming ball for each level.
The pointwise bound needed here is weaker than the bound in the manuscript.
https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1035-spanning-hypercube/proof.md
-/

namespace Cube1035.Height

open Finset Real

variable {n : ℕ} {Ω : Type} [Fintype Ω]

theorem card_ball_le_pow (x : Word n) (r : ℕ) : (ball x r).card ≤ (n+1)^r := by
  induction r with
  | zero => simp [card_ball_zero]
  | succ r ih =>
    rw [pow_succ']
    apply (card_ball_growth x r n ?_).trans (Nat.mul_le_mul_left _ ih)
    exact (Nat.sub_le n r).trans (Nat.le_mul_of_pos_right _ (by omega))

noncomputable def mass (ω : Ω → ℝ) (P : Ω → Prop) : ℝ := by
  classical
  exact ∑ a, if P a then ω a else 0

theorem mass_cover {I : Type} (ω : Ω → ℝ) (hω : ∀ a, 0 ≤ ω a)
    (s : Finset I) (P : Ω → Prop) (Q : I → Ω → Prop)
    (hc : ∀ a, P a → ∃ i ∈ s, Q i a) :
    mass ω P ≤ ∑ i ∈ s, mass ω (Q i) := by
  classical
  unfold mass
  rw [sum_comm (s := s)]
  refine sum_le_sum fun a _ => ?_
  have hn (i : I) (_ : i ∈ s) : 0 ≤ if Q i a then ω a else 0 := by
    split
    · exact hω a
    · exact le_rfl
  by_cases h : P a
  · obtain ⟨i, hi, hq⟩ := hc a h
    simpa only [ite_eq_left h, ite_eq_left hq] using (single_le_sum hn hi)
  · rw [ite_eq_right h]
    exact sum_nonneg hn

private theorem sum_half {a : ℕ → ℝ} (hn : ∀ t, 0 ≤ a t)
    (hr : ∀ t, 2 * a (t+1) ≤ a t) (L : ℕ) :
    (∑ t ∈ range L, a t) ≤ 2 * a 0 := by
  have hu : (∑ t ∈ range L, a t) + 2 * a L ≤ 2 * a 0 := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [sum_range_succ]
      linarith [hr L]
  linarith [hn L]

theorem shifted_sum_exp (hn : 2 ≤ n) (q : ℕ → ℝ) (hq : 10^6 * log n ≤ q 0)
    (hd : ∀ j, 2 * q j ≤ q (j+1)) (k L : ℕ) :
    (∑ t ∈ range L, ((n : ℝ)+1)^t * exp (-0.05 * q (k+t))) ≤
      exp (-0.02 * q k) := by
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hl : 0 ≤ log n := log_nonneg (by linarith)
  have h2 : log 2 ≤ log n := log_le_log (by norm_num) hnr
  have hn1 : log ((n : ℝ)+1) ≤ 2 * log n := by
    have h := log_le_log (show 0 < (n : ℝ)+1 by linarith)
      (show (n : ℝ)+1 ≤ (n : ℝ)*n by nlinarith)
    rw [log_mul hnp.ne' hnp.ne'] at h
    linarith
  have hqj (j : ℕ) : 10^6 * log n ≤ q j := by
    induction j with
    | zero => exact hq
    | succ j ih => linarith [hd j]
  let a := fun t : ℕ => ((n : ℝ)+1)^t * exp (-0.05 * q (k+t))
  have hstep (t : ℕ) : 2 * a (t+1) ≤ a t := by
    have h := exp_le_exp.mpr
      (show log 2 + log ((n : ℝ)+1) + (-0.05 * q (k+t+1)) ≤ -0.05 * q (k+t) by
        linarith [hqj (k+t), hd (k+t)])
    rw [exp_add, exp_add, exp_log (by norm_num : (0 : ℝ) < 2),
        exp_log (by linarith : 0 < (n : ℝ)+1)] at h
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ ((n : ℝ)+1)^t by positivity)
    dsimp only [a]
    rw [pow_succ, ← Nat.add_assoc]
    linarith
  have hhead := exp_le_exp.mpr
    (show log 2 + (-0.05 * q k) ≤ -0.02 * q k by linarith [hqj k])
  rw [exp_add, exp_log (by norm_num : (0 : ℝ) < 2)] at hhead
  refine (sum_half (a := a) (fun t => by unfold a; positivity) hstep L).trans ?_
  simpa [a] using hhead

theorem height_tail (hn : 2 ≤ n) (J : ℕ) (bad : Ω → Word n → ℕ → Prop)
    (ω : Ω → ℝ) (hω : ∀ a, 0 ≤ ω a) (C : ℝ) (hC : 0 ≤ C)
    (q : ℕ → ℝ) (hq : 10^6 * log n ≤ q 0) (hd : ∀ j, 2*q j ≤ q (j+1))
    (hb : ∀ x j, j ≤ J → mass ω (fun a => bad a x j) ≤ C * exp (-0.05 * q j))
    (x : Word n) (i : ℕ) (hi : 1 ≤ i) :
    mass ω (fun a => i ≤ height J (bad a) x) ≤ C * exp (-0.02 * q (i-1)) := by
  let k := i-1
  let L := J+1-k
  let P := fun (t : ℕ) (a : Ω) => ∃ y ∈ ball x t, bad a y (k+t)
  have hcover : ∀ a, i ≤ height J (bad a) x → ∃ t ∈ range L, P t a := by
    intro a ha
    obtain ⟨y,j,hj,hf,hh⟩ := (height_ge_iff J (bad a) x hi).mp ha
    refine ⟨j-k, mem_range.mpr ?_, y, mem_ball.mpr ?_, ?_⟩
    · unfold L k
      omega
    · unfold k
      omega
    · rw [show k+(j-k) = j by unfold k; omega]
      exact hf
  apply (mass_cover ω hω (range L) _ P hcover).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (shifted_sum_exp hn q hq hd k L) hC)
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  have ht' : k+t ≤ J := by
    have := mem_range.mp ht
    unfold L at this
    omega
  apply (mass_cover ω hω (ball x t) (P t) (fun y a => bad a y (k+t)) (fun _ h => h)).trans
  calc
    _ ≤ ∑ _ ∈ ball x t, C * exp (-0.05 * q (k+t)) :=
      sum_le_sum fun y _ => hb y _ ht'
    _ = ((ball x t).card : ℝ) * (C * exp (-0.05 * q (k+t))) := by
      rw [sum_const,nsmul_eq_mul]
    _ ≤ ((n : ℝ)+1)^t * (C * exp (-0.05 * q (k+t))) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_ball_le_pow x t) (by positivity)
    _ = _ := by ring

theorem overflow_tail (hn : 2 ≤ n) (J : ℕ) (bad : Ω → Word n → ℕ → Prop)
    (ω : Ω → ℝ) (hω : ∀ a, 0 ≤ ω a) (C : ℝ) (hC : 0 ≤ C)
    (q : ℕ → ℝ) (hq : 10^6 * log n ≤ q 0) (hd : ∀ j, 2*q j ≤ q (j+1))
    (hb : ∀ x j, j ≤ J → mass ω (fun a => bad a x j) ≤ C * exp (-0.05 * q j))
    (hJ : 1000 * (n : ℝ) ≤ q J) :
    mass ω (fun a => ∃ x, J < height J (bad a) x) ≤ C * exp (-19 * (n : ℝ)) := by
  let P := fun (x : Word n) (a : Ω) => J+1 ≤ height J (bad a) x
  have hcover : ∀ a, (∃ x, J < height J (bad a) x) → ∃ x ∈ univ, P x a := by
    rintro a ⟨x,hx⟩
    exact ⟨x,mem_univ _,hx⟩
  apply (mass_cover ω hω univ _ P hcover).trans
  have hu : 2^n * exp (-0.02 * q J) ≤ exp (-19 * (n : ℝ)) := by
    have hlog : log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    have hs := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (n : ℝ) by positivity)
    have he := exp_le_exp.mpr
      (show n * log 2 + (-0.02 * q J) ≤ -19 * (n : ℝ) by linarith)
    rwa [exp_add, exp_nat_mul, exp_log (by norm_num : (0 : ℝ)<2)] at he
  calc
    _ ≤ ∑ _ : Word n, C * exp (-0.02 * q J) := by
      refine sum_le_sum fun x _ => ?_
      simpa [P] using height_tail hn J bad ω hω C hC q hq hd hb x (J+1) (by omega)
    _ = 2^n * (C * exp (-0.02 * q J)) := by
      simp [Word]
    _ = C * (2^n * exp (-0.02 * q J)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu hC


end Cube1035.Height
end

/- Avoid -/
section
namespace Cube1035.Rows
open Finset Equiv Height
variable {B I : Type} [Fintype B] [DecidableEq B] {n : ℕ}

def LocalEvent (S : Finset B) (H : (B → B) → Prop) :=
  ∀ x y, (∀ i ∈ S, x i = y i) → (H x ↔ H y)

theorem transfer_mass {P : B → B → ℝ} (hr : ∀ b, ∑ a, P b a = 1) (S : Finset B) (ρ : ℝ)
    (hb : ∀ A : B → B, (∑ π ∈ Reverse.fib S A, law P π) ≤ ρ^S.card * ∏ i ∈ S, P i (A i))
    (H : (B → B) → Prop) (hH : LocalEvent S H) :
    mass (law P) (fun π => H π) ≤ ρ^S.card * mass (product P) H := by
  classical
  let F := fun x => if H x then (1:ℝ) else 0
  have hF : Reads S F := fun x y h => by simp [F,hH x y h]
  simpa [F,mass] using transfer hr S ρ hb F hF (fun _ => by unfold F; split <;> norm_num)

theorem avoid_independent {P : B → B → ℝ} (hr : ∀ b, ∑ a, P b a = 1)
    (s : Finset I) (S : I → Finset B) (H : I → (B → B) → Prop)
    (hs : ∀ i ∈ s, LocalEvent (S i) (H i)) (hd : (s : Set I).PairwiseDisjoint S) :
    mass (product P) (fun x => ∀ i ∈ s, ¬ H i x) =
      ∏ i ∈ s, (1 - mass (product P) (H i)) := by
  classical
  let f := fun i x => if H i x then (0:ℝ) else 1
  have hf (i) (hi : i ∈ s) : Reads (S i) (f i) :=
    fun x y h => by simp [f,hs i hi x y h]
  have htest (i) : ∑ x, product P x * f i x = 1 - mass (product P) (H i) := by
    unfold mass
    rw [← product_sum hr, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : H i x <;> simp [f,h]
  rw [← show (∏ i ∈ s, ∑ x, product P x * f i x) = _ from
    prod_congr rfl (fun i _ => htest i), ← independent hr s S f hf hd]
  unfold mass
  refine sum_congr rfl fun x _ => ?_
  split
  next h =>
    rw [prod_eq_one (fun i hi => by simp [f,h i hi]),mul_one]
  next h =>
    push Not at h
    obtain ⟨i,hi,hh⟩ := h
    rw [prod_eq_zero hi (by simp [f,hh]),mul_zero]

theorem avoid_bound {P : B → B → ℝ} (hp : ∀ x y, 0 ≤ P x y)
    (hr : ∀ b, ∑ a, P b a = 1)
    (s : Finset I) (S : I → Finset B) (H : I → (B → B) → Prop)
    (hs : ∀ i ∈ s, LocalEvent (S i) (H i)) (hd : (s : Set I).PairwiseDisjoint S)
    {a : ℝ} (ha : ∀ i ∈ s, a ≤ mass (product P) (H i)) :
    mass (product P) (fun x => ∀ i ∈ s, ¬ H i x) ≤ Real.exp (-(s.card:ℝ)*a) := by
  classical
  rw [avoid_independent hr s S H hs hd]
  have hm (i : I) : mass (product P) (H i) ≤ 1 := by
    unfold mass
    exact (sum_le_sum (g := product P) fun x _ => by
      split
      · exact le_rfl
      · exact product_nonneg hp x).trans_eq (product_sum hr)
  calc
    _ ≤ ∏ _i ∈ s, Real.exp (-a) := by
      refine prod_le_prod₀ (fun i _ => sub_nonneg.mpr (hm i)) fun i hi => ?_
      linarith only [ha i hi, Real.add_one_le_exp (-a)]
    _ = _ := by rw [prod_const, ←Real.exp_nat_mul]; ring_nf

theorem avoid_permutation {P : B → B → ℝ} (hp : ∀ x y, 0 ≤ P x y)
    (hr : ∀ b, ∑ a, P b a = 1)
    (s : Finset I) (S : I → Finset B) (H : I → (B → B) → Prop)
    (hs : ∀ i ∈ s, LocalEvent (S i) (H i)) (hd : (s : Set I).PairwiseDisjoint S)
    {a : ℝ} (ha : ∀ i ∈ s, a ≤ mass (product P) (H i))
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hb : ∀ A : B → B, (∑ π ∈ Reverse.fib (s.biUnion S) A, law P π) ≤
      ρ^(s.biUnion S).card * ∏ i ∈ s.biUnion S, P i (A i)) :
    mass (law P) (fun π => ∀ i ∈ s, ¬ H i π) ≤
      ρ^(s.biUnion S).card * Real.exp (-(s.card:ℝ)*a) := by
  have he : LocalEvent (s.biUnion S) (fun x => ∀ i ∈ s, ¬ H i x) := by
    intro x y hall
    exact forall_congr' fun i => forall_congr' fun hi => not_congr
      (hs i hi x y (fun j hj => hall j (mem_biUnion.mpr ⟨i,hi,hj⟩)))
  exact (transfer_mass hr _ ρ hb _ he).trans
    (mul_le_mul_of_nonneg_left (avoid_bound hp hr s S H hs hd ha) (by positivity))

end Cube1035.Rows
end

/- Hoeffding -/
section
/-!
A finite weighted concentration estimate for independent blocks in §7 of
https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1035-spanning-hypercube/proof.md
The constant 1/8 suffices for the exponential sample sizes in the application.
-/

namespace Cube1035.Hoeffding
open Finset Real

/-- A one-sided quadratic estimate on the exponential. -/
theorem exp_upper {x : ℝ} (hx : x ≤ 1/2) : exp x ≤ 1 + x + 2*x^2 := by
  have h : 0 < 1 - x := by linarith
  apply (mul_le_mul_iff_left₀ h).mp
  calc
    _ ≤ exp x * exp (-x) := mul_le_mul_of_nonneg_left
      (by linarith [add_one_le_exp (-x)]) (exp_pos _).le
    _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    _ ≤ _ := by
      linarith only [mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ 1-2*x)]

variable {Ω I : Type} [Fintype Ω] [Fintype I] {M t s : ℝ}

theorem moment (w X : Ω → ℝ)
    (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1) (hc : ∑ o, w o * X o = 0)
    (hb : ∀ o, |X o| ≤ M) (hs : 0 ≤ s) (hsM : s*M ≤ 1/2) :
    ∑ o, w o * exp (s * X o) ≤ exp (2*(s*M)^2) := by
  have h (o : Ω) : w o * exp (s * X o) ≤ w o * (1 + 2*(s*M)^2) + s * (w o * X o) := by
    have ha : |s * X o| ≤ s * M := by
      rw [abs_mul, abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_left (hb o) hs
    have hsq : (s * X o)^2 ≤ (s * M)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
    have he := exp_upper ((le_abs_self _).trans (ha.trans hsM))
    calc
      _ ≤ w o * (1 + 2*(s*M)^2 + s * X o) :=
        mul_le_mul_of_nonneg_left (by linarith only [he, hsq]) (hw o)
      _ = _ := by ring
  have hu := sum_le_sum (s := univ) fun o _ => h o
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, hw1, hc, one_mul, mul_zero, add_zero] at hu
  exact hu.trans (by linarith only [add_one_le_exp (2*(s*M)^2)])

def Independent (w : Ω → ℝ) (X : I → Ω → ℝ) : Prop :=
  ∀ g : I → ℝ → ℝ, ∑ o, w o * ∏ i, g i (X i o) = ∏ i, ∑ o, w o * g i (X i o)

variable (w : Ω → ℝ) (X : I → Ω → ℝ)

theorem sum_moment (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1)
    (hc : ∀ i, ∑ o, w o * X i o = 0) (hb : ∀ i o, |X i o| ≤ M)
    (hi : Independent w X) (hs : 0 ≤ s) (hsM : s*M ≤ 1/2) :
    ∑ o, w o * exp (s * ∑ i, X i o) ≤ exp (Fintype.card I * (2*(s*M)^2)) := by
  simp_rw [mul_sum, exp_sum]
  have h := hi (fun _ x => exp (s*x))
  rw [h]
  have hp := prod_le_prod₀ (s := univ)
    (fun i _ => sum_nonneg (fun o _ => mul_nonneg (hw o) (exp_pos (s*X i o)).le))
    (fun i _ => moment w (X i) hw hw1 (hc i) (hb i) hs hsM)
  rwa [prod_const, card_univ, ← exp_nat_mul] at hp

/-- Exponential Markov inequality, valid without any independence assumption. -/
theorem markov (Y : Ω → ℝ) {u B : ℝ} (hw : ∀ o, 0 ≤ w o) (hs : 0 ≤ s)
    (h : ∑ o, w o * exp (s * Y o) ≤ exp B) :
    (∑ o ∈ univ.filter (fun o => u ≤ Y o), w o) ≤ exp (B - s*u) := by
  rw [exp_sub, le_div_iff₀ (exp_pos _), sum_mul]
  refine le_trans ?_ h
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun o => u ≤ Y o) univ) (fun o _ _ => mul_nonneg (hw o) (exp_pos _).le))
  intro o ho
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (mem_filter.mp ho).2 hs)) (hw o)

theorem one_side (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1)
    (hc : ∀ i, ∑ o, w o * X i o = 0) (hb : ∀ i o, |X i o| ≤ M)
    (hi : Independent w X) (ht : 0 < t) (htM : t ≤ M) :
    (∑ o ∈ univ.filter (fun o => (Fintype.card I : ℝ) * t ≤ ∑ i, X i o), w o)
      ≤ exp (-(Fintype.card I : ℝ)*t^2/(8*M^2)) := by
  have hM : 0 < M := ht.trans_le htM
  let s := t / (4*M^2)
  have hs : 0 ≤ s := by unfold s; positivity
  have hsM : s*M ≤ 1/2 := by unfold s; field_simp; linarith
  refine (markov w (fun o => ∑ i, X i o) hw hs
    (sum_moment w X hw hw1 hc hb hi hs hsM)).trans_eq ?_
  congr 1
  unfold s
  field_simp
  ring

theorem tail (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1)
    (hc : ∀ i, ∑ o, w o * X i o = 0) (hb : ∀ i o, |X i o| ≤ M)
    (hi : Independent w X) (ht : 0 < t) (htM : t ≤ M) :
    (∑ o ∈ univ.filter (fun o => (Fintype.card I : ℝ) * t ≤ |∑ i, X i o|), w o)
      ≤ 2*exp (-(Fintype.card I : ℝ)*t^2/(8*M^2)) := by
  let Y := fun i o => -X i o
  have hc' (i : I) : ∑ o, w o * Y i o = 0 := by simp [Y, sum_neg_distrib, hc i]
  have hb' (i : I) (o : Ω) : |Y i o| ≤ M := by simpa [Y] using hb i o
  have hi' : Independent w Y := fun g => hi (fun i x => g i (-x))
  rw [two_mul]
  refine le_trans ?_ (add_le_add (one_side w X hw hw1 hc hb hi ht htM)
    (one_side w Y hw hw1 hc' hb' hi' ht htM))
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun o _ => ?_
  simp only [Y, sum_neg_distrib]
  split
  · next h =>
    rcases le_abs.mp h with h | h
    · rw [ite_eq_left h]
      exact le_add_of_nonneg_right (by split; exact hw o; exact le_rfl)
    · rw [ite_eq_left (by linarith : (Fintype.card I : ℝ) * t ≤ -∑ i, X i o)]
      exact le_add_of_nonneg_left (by split; exact hw o; exact le_rfl)
  · exact add_nonneg (by split; exact hw o; exact le_rfl) (by split; exact hw o; exact le_rfl)

theorem average_tail [Nonempty I] (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1)
    (hc : ∀ i, ∑ o, w o * X i o = 0) (hb : ∀ i o, |X i o| ≤ M)
    (hi : Independent w X) (ht : 0 < t) (htM : t ≤ M) :
    (∑ o ∈ univ.filter (fun o => t ≤ |(∑ i, X i o) / Fintype.card I|), w o)
      ≤ 2*exp (-(Fintype.card I : ℝ)*t^2/(8*M^2)) := by
  have hI : 0 < (Fintype.card I : ℝ) := by positivity
  simp_rw [abs_div, abs_of_pos hI, le_div_iff₀ hI, mul_comm t (Fintype.card I : ℝ)]
  exact tail w X hw hw1 hc hb hi ht htM

/-- A version with individual means for blocks whose scores are in [0,M]. -/
theorem deviation (μ : I → ℝ) (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1)
    (hc : ∀ i, ∑ o, w o * X i o = μ i) (hb : ∀ i o, 0 ≤ X i o ∧ X i o ≤ M)
    (hi : Independent w X) (ht : 0 < t) (htM : t ≤ M) :
    (∑ o ∈ univ.filter (fun o => (Fintype.card I : ℝ)*t ≤ |(∑ i, X i o) - ∑ i, μ i|), w o)
      ≤ 2*exp (-(Fintype.card I : ℝ)*t^2/(8*M^2)) := by
  let Y := fun i o => X i o - μ i
  have hc' (i : I) : ∑ o, w o * Y i o = 0 := by
    simp only [Y, mul_sub, sum_sub_distrib, ← sum_mul, hw1, one_mul, hc, sub_self]
  have hb' (i : I) (o : Ω) : |Y i o| ≤ M := by
    have hm : 0 ≤ μ i := (hc i) ▸ sum_nonneg (fun o _ => mul_nonneg (hw o) (hb i o).1)
    have hm' : μ i ≤ M := by
      rw [← hc i]
      calc
        _ ≤ ∑ o, w o * M := sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left (hb i o).2 (hw o))
        _ = M := by rw [← sum_mul, hw1, one_mul]
    unfold Y
    exact abs_le.mpr ⟨by linarith [(hb i o).1], by linarith [(hb i o).2]⟩
  have hi' : Independent w Y := fun g => hi (fun i x => g i (x-μ i))
  simpa only [Y, sum_sub_distrib] using tail w Y hw hw1 hc' hb' hi' ht htM

end Cube1035.Hoeffding
end

/- Blocks -/
section
/-! Greedy packing of equal-sized blocks with no conflicting pair. -/

namespace Cube1035

open Finset

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
private theorem restrict_degree {bad : V → V → Prop} [DecidableRel bad]
    {s t : Finset V} {D : ℕ} (ht : t ⊆ s)
    (hdeg : ∀ x ∈ s, (s.filter (bad x)).card ≤ D) :
    ∀ x ∈ t, (t.filter (bad x)).card ≤ D := by
  intro x hx
  apply le_trans _ (hdeg x (ht hx))
  apply card_le_card
  intro y hy
  obtain ⟨h, h'⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨ht h, h'⟩

theorem one_block (s : Finset V) (bad : V → V → Prop) [DecidableRel bad]
    (D m : ℕ) (hsymm : ∀ x y, bad x y → bad y x)
    (hdeg : ∀ x ∈ s, (s.filter (bad x)).card ≤ D)
    (hsize : m*(D+1) ≤ s.card) :
    ∃ t : Finset V, t ⊆ s ∧ t.card = m ∧
      ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ¬ bad x y := by
  induction m generalizing s with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ m ih =>
    rw [Nat.succ_mul] at hsize
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
    let A := insert x (s.filter (bad x))
    have hAs : A ⊆ s := insert_subset hx (filter_subset _ _)
    have hA : A.card ≤ D+1 := (card_insert_le x _).trans (Nat.succ_le_succ (hdeg x hx))
    have hc := card_sdiff_add_card_eq_card hAs
    have hrs : s \ A ⊆ s := sdiff_subset
    obtain ⟨u,hu,hc',hsep⟩ := ih (s \ A) (restrict_degree hrs hdeg) (by omega)
    have hm (y) (hy : y ∈ u) : y ≠ x ∧ ¬ bad x y := by
      obtain ⟨hys,hya⟩ := mem_sdiff.mp (hu hy)
      exact ⟨fun he => hya (mem_insert.mpr (.inl he)),
        fun hf => hya (mem_insert.mpr (.inr (mem_filter.mpr ⟨hys,hf⟩)))⟩
    refine ⟨insert x u,insert_subset hx (hu.trans hrs),?_,?_⟩
    · rw [card_insert_of_notMem (fun h => (hm x h).1 rfl),hc']
    · intro y hy z hz ne
      rcases mem_insert.mp hy with rfl | hy'
      · rcases mem_insert.mp hz with rfl | hz'
        · exact (ne rfl).elim
        · exact (hm z hz').2
      · rcases mem_insert.mp hz with rfl | hz'
        · exact fun hf => (hm y hy').2 (hsymm _ _ hf)
        · exact hsep y hy' z hz' ne

theorem blocks (s : Finset V) (bad : V → V → Prop) [DecidableRel bad]
    (D m : ℕ) (hsymm : ∀ x y, bad x y → bad y x)
    (hdeg : ∀ x ∈ s, (s.filter (bad x)).card ≤ D) (hm : 1 ≤ m) :
    ∃ T : Finset (Finset V),
      (∀ t ∈ T, t ⊆ s ∧ t.card = m ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ¬ bad x y) ∧
      (∀ t ∈ T, ∀ u ∈ T, t ≠ u → Disjoint t u) ∧
      (s \ T.biUnion id).card ≤ m*(D+1) ∧
      T.card ≤ s.card ∧ s.card ≤ T.card*m + m*(D+1) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s.card ≤ m*(D+1)
    · exact ⟨∅, by simp [he]⟩
    obtain ⟨t,ht,htm,hsep⟩ := one_block s bad D m hsymm hdeg (le_of_not_ge he)
    have hc := card_sdiff_add_card_eq_card ht
    have hrs : s \ t ⊆ s := sdiff_subset
    have hr : s \ t ⊂ s := ⟨hrs,fun h => by have := card_le_card h; omega⟩
    obtain ⟨T,hT,hdis,hrm,hlo,hhi⟩ := ih (s \ t) hr (restrict_degree hrs hdeg)
    have htD (u) (hu : u ∈ T) : Disjoint t u :=
      disjoint_left.mpr fun _ hx hxu => (mem_sdiff.mp ((hT u hu).1 hxu)).2 hx
    have htT : t ∉ T := by
      intro h
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < t.card by omega)
      exact disjoint_left.mp (htD t h) hx hx
    refine ⟨insert t T,?_,?_,?_,?_,?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨ht,htm,hsep⟩
      · exact ⟨(hT u hu).1.trans hrs,(hT u hu).2⟩
    · intro u hu v hv ne
      rcases mem_insert.mp hu with rfl | hu'
      · rcases mem_insert.mp hv with rfl | hv'
        · exact (ne rfl).elim
        · exact htD v hv'
      · rcases mem_insert.mp hv with rfl | hv'
        · exact (htD u hu').symm
        · exact hdis u hu' v hv' ne
    · have hu : s \ (insert t T).biUnion id = (s \ t) \ T.biUnion id := by
        ext x
        simp [biUnion_insert, and_assoc]
      rwa [hu]
    · rw [card_insert_of_notMem htT]
      omega
    · rw [card_insert_of_notMem htT, Nat.succ_mul]
      omega

variable {s : Finset V} {T : Finset (Finset V)} {m D : ℕ} {a M : ℝ}

theorem block_hits (hT : ∀ t ∈ T, t ⊆ s)
    (hdis : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → Disjoint t u)
    (P : V → Prop) [DecidablePred P] (hb : ∀ t ∈ T, ∃ x ∈ t, P x) :
    T.card ≤ (s.filter P).card := by
  let f := fun t : Finset V => t.filter P
  have hd : (T : Set (Finset V)).PairwiseDisjoint f := by
    intro t ht u hu hne
    exact (hdis t ht u hu hne).mono (filter_subset _ _) (filter_subset _ _)
  calc
    _ = ∑ _ ∈ T, 1 := by simp
    _ ≤ ∑ t ∈ T, (f t).card := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨x,hx,hp⟩ := hb t ht
      exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hp⟩⟩
    _ = (T.biUnion f).card := (card_biUnion hd).symm
    _ ≤ _ := by
      refine card_le_card fun x hx => ?_
      obtain ⟨t,ht,hf⟩ := mem_biUnion.mp hx
      obtain ⟨hxt,hp⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨hT t ht hxt,hp⟩

theorem block_sum (hT : ∀ t ∈ T, t ⊆ s ∧ t.card = m)
    (hdis : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → Disjoint t u)
    (hrest : (s \ T.biUnion id).card ≤ m*(D+1))
    (F : V → ℝ) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hF : ∀ x ∈ s, |F x| ≤ M) (hb : ∀ t ∈ T, |∑ x ∈ t, F x| ≤ (m : ℝ)*a) :
    |∑ x ∈ s, F x| ≤ (s.card : ℝ)*a + (m : ℝ)*(D+1 : ℝ)*M := by
  have hd : (T : Set (Finset V)).PairwiseDisjoint id :=
    fun t ht u hu hne => hdis t ht u hu hne
  have hu : T.biUnion id ⊆ s := by
    intro x hx
    obtain ⟨t,ht,hxt⟩ := mem_biUnion.mp hx
    exact (hT t ht).1 hxt
  have hsize : T.card*m ≤ s.card := by
    calc
      _ = ∑ _ ∈ T, m := by simp
      _ = ∑ t ∈ T, t.card := sum_congr rfl fun t ht => (hT t ht).2.symm
      _ = (T.biUnion id).card := (card_biUnion hd).symm
      _ ≤ _ := card_le_card hu
  have hgood : |∑ x ∈ T.biUnion id, F x| ≤ (s.card : ℝ)*a := by
    rw [sum_biUnion hd]
    calc
      _ ≤ ∑ t ∈ T, |∑ x ∈ t, F x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ T, (m : ℝ)*a := sum_le_sum hb
      _ = ((T.card : ℝ) * m) * a := by rw [sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) ha
  have hrem : |∑ x ∈ s \ T.biUnion id, F x| ≤ (m : ℝ)*(D+1 : ℝ)*M := by
    calc
      _ ≤ ∑ x ∈ s \ T.biUnion id, |F x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ s \ T.biUnion id, M :=
        sum_le_sum fun x hx => hF x (mem_sdiff.mp hx).1
      _ = ((s \ T.biUnion id).card : ℝ)*M := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hrest) hM
  rw [← sum_sdiff hu, add_comm]
  exact (abs_add_le _ _).trans (add_le_add hgood hrem)

end Cube1035
end

/- Concentration -/
section
namespace Cube1035.Rows
open Finset Equiv Height
variable {B I : Type} [Fintype B] [DecidableEq B] {n : ℕ}

theorem block_tail {P : B → B → ℝ} (hp : ∀ x y, 0 ≤ P x y)
    (hr : ∀ b, ∑ a, P b a = 1)
    (s : Finset I) (S : I → Finset B) (F : I → (B → B) → ℝ)
    (hs : ∀ i ∈ s, Reads (S i) (F i)) (hd : (s : Set I).PairwiseDisjoint S)
    {t M : ℝ} (ht : 0 < t) (htM : t ≤ M)
    (hc : ∀ i ∈ s, ∑ x, product P x * F i x = 0)
    (hM : ∀ i ∈ s, ∀ x, |F i x| ≤ M)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hb : ∀ A : B → B, (∑ π ∈ Reverse.fib (s.biUnion S) A, law P π) ≤
      ρ^(s.biUnion S).card * ∏ i ∈ s.biUnion S, P i (A i)) :
    mass (law P) (fun π => (s.card:ℝ) * t ≤ |∑ i ∈ s, F i π|) ≤
      ρ^(s.biUnion S).card * (2*Real.exp (-(s.card:ℝ)*t^2/(8*M^2))) := by
  classical
  let H := fun x => (s.card:ℝ) * t ≤ |∑ i ∈ s, F i x|
  have he : LocalEvent (s.biUnion S) H := by
    intro x y hxy
    have hh : ∑ i ∈ s, F i x = ∑ i ∈ s, F i y := sum_congr rfl fun i hi =>
      hs i hi x y (fun j hj => hxy j (mem_biUnion.mpr ⟨i,hi,hj⟩))
    unfold H
    rw [hh]
  apply (transfer_mass hr _ ρ hb _ he).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hind : Hoeffding.Independent (product P) (fun i : ↥s => F i.val) := by
    intro g
    apply independent hr univ (fun i : ↥s => S i.val)
      (fun i x => g i (F i.val x))
    · exact fun i _ x y h => congrArg (g i) (hs i.val i.property x y h)
    · exact fun i _ j _ hij =>
        hd i.property j.property (fun h => hij (Subtype.ext h))
  have h := Hoeffding.tail (product P) (fun i : ↥s => F i.val)
    (product_nonneg hp) (product_sum hr) (fun i => hc _ i.property)
    (fun i => hM _ i.property) hind ht htM
  have ht' (x) : (∑ i : ↥s, F i.val x) = ∑ i ∈ s, F i x := by
    rw [←sum_attach s (fun i => F i x)]
    rfl
  rw [sum_filter] at h
  simpa only [Fintype.card_coe,ht',H,mass] using h

theorem pack_neigh (s : Finset (Right n)) (m : ℕ) (hm : 1 ≤ m) :
    ∃ T : Finset (Finset (Right n)),
      (∀ t ∈ T, t ⊆ s ∧ t.card = m ∧ (t : Set (Right n)).PairwiseDisjoint neigh) ∧
      (∀ t ∈ T, ∀ u ∈ T, t ≠ u → Disjoint t u) ∧
      (s \ T.biUnion id).card ≤ m*(n^2+1) ∧
      T.card ≤ s.card ∧ s.card ≤ T.card*m + m*(n^2+1) := by
  let bad := fun v w : Right n => ¬Disjoint (neigh v) (neigh w)
  have hd (v) (_ : v ∈ s) : (s.filter (bad v)).card ≤ n^2 :=
    (card_le_card (filter_subset_filter _ (subset_univ _))).trans (neigh_overlap v)
  obtain ⟨T,hT,hdis,hrest,hlo,hhi⟩ := blocks s bad (n^2) m
    (fun _ _ h hd => h hd.symm) hd hm
  refine ⟨T,?_,hdis,hrest,hlo,hhi⟩
  intro t ht
  obtain ⟨hs,hc,h⟩ := hT t ht
  exact ⟨hs,hc,fun x hx y hy hne => not_not.mp (h x hx y hy hne)⟩

end Cube1035.Rows
end

/- Empirical -/
section
namespace Cube1035.Rows
open Finset Equiv Height
variable {n : ℕ}

def Controls (P : Left n → Left n → ℝ) (m : ℕ) (ρ : ℝ) :=
  ∀ S : Finset (Left n), S.card = m*n → ∀ A : Left n → Left n,
    (∑ π ∈ Reverse.fib S A, law P π) ≤ ρ^S.card * ∏ i ∈ S, P i (A i)

lemma law_nonneg {B : Type} [Fintype B] [DecidableEq B] (P : B → B → ℝ)
    (hp : ∀ i a, 0 ≤ P i a) (π : Perm B) : 0 ≤ law P π :=
  div_nonneg (Reverse.wt_nonneg P hp π) (sum_nonneg fun σ _ => Reverse.wt_nonneg P hp σ)

variable {P : Left n → Left n → ℝ} {ρ : ℝ} {m : ℕ}

/-- Deterministic blocks replace the auxiliary sample of roles in (29).
Each complete block costs one tail probability. -/
theorem empirical (hp : ∀ x y, 0 ≤ P x y) (hr : ∀ b, ∑ a, P b a = 1)
    (hm : 1 ≤ m) (hρ : 0 ≤ ρ) (hb : Controls P m ρ)
    (F : Right n → (Left n → Left n) → ℝ)
    (hs : ∀ v, Reads (neigh v) (F v))
    {t M : ℝ} (ht : 0 < t) (htM : t ≤ M)
    (hc : ∀ v, ∑ x, product P x * F v x = 0)
    (hM : ∀ v x, |F v x| ≤ M) :
    mass (law P) (fun π => (Fintype.card (Right n):ℝ)*t + (m:ℝ)*((n:ℝ)^2+1)*M <
        |∑ v, F v π|) ≤
      Fintype.card (Right n) * (ρ^(m*n) * (2*Real.exp (-(m:ℝ)*t^2/(8*M^2)))) := by
  classical
  obtain ⟨T,hT,hdis,hrest,hlo,_⟩ := pack_neigh (univ : Finset (Right n)) m hm
  let bad := fun (s : Finset (Right n)) (π : Perm (Left n)) => (m:ℝ)*t ≤ |∑ i ∈ s, F i π|
  apply (mass_cover (law P) (law_nonneg P hp) T _ bad ?_).trans
  · calc
      _ ≤ ∑ _s ∈ T, ρ^(m*n) * (2*Real.exp (-(m:ℝ)*t^2/(8*M^2))) := by
        refine sum_le_sum fun s h => ?_
        obtain ⟨_,hcard,hpair⟩ := hT s h
        have he : (s.biUnion neigh).card = m*n := by
          rw [card_biUnion_neigh s hpair,hcard]
        have hb' := block_tail hp hr s neigh F (fun v _ => hs v) hpair ht htM
          (fun v _ => hc v) (fun v _ => hM v) hρ (hb _ he)
        rw [he,hcard] at hb'
        exact hb'
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        rw [card_univ] at hlo
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlo) (by positivity)
  · intro π h
    by_contra! hno
    have hsum := block_sum (fun s hs => ⟨(hT s hs).1,(hT s hs).2.1⟩) hdis hrest
      (fun v => F v π) ht.le (ht.le.trans htM) (fun v _ => hM v π)
      (fun s hs => le_of_not_ge (hno s hs))
    exact h.not_ge (by simpa using hsum)

/-- If each block sees a label, enough distinct lists see it. The only
random event to bound is a complete miss on one disjoint block. -/
theorem hit_count (hp : ∀ x y, 0 ≤ P x y) (hr : ∀ b, ∑ a, P b a = 1)
    (hm : 1 ≤ m) (hρ : 0 ≤ ρ) (hb : Controls P m ρ)
    (H : Right n → (Left n → Left n) → Prop) [∀ v, DecidablePred (H v)]
    (hs : ∀ v, LocalEvent (neigh v) (H v))
    (s : Finset (Right n)) {a L : ℝ} (ha : ∀ v ∈ s, a ≤ mass (product P) (H v))
    (hL : L*m + m*((n:ℝ)^2+1) ≤ s.card) :
    mass (law P) (fun π => ((univ.filter fun v => H v π).card:ℝ) < L) ≤
      Fintype.card (Right n) * (ρ^(m*n) * Real.exp (-(m:ℝ)*a)) := by
  classical
  obtain ⟨T,hT,hdis,_,hlo,hhi⟩ := pack_neigh s m hm
  let bad := fun (t : Finset (Right n)) (π : Perm (Left n)) => ∀ i ∈ t, ¬ H i π
  apply (mass_cover (law P) (law_nonneg P hp) T _ bad ?_).trans
  · calc
      _ ≤ ∑ _t ∈ T, ρ^(m*n) * Real.exp (-(m:ℝ)*a) := by
        refine sum_le_sum fun t ht => ?_
        obtain ⟨hsub,hcard,hpair⟩ := hT t ht
        have he : (t.biUnion neigh).card = m*n := by
          rw [card_biUnion_neigh t hpair,hcard]
        have hb' := avoid_permutation hp hr t neigh H (fun v _ => hs v) hpair
          (fun v hv => ha v (hsub hv)) hρ (hb _ he)
        rw [he,hcard] at hb'
        exact hb'
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (hlo.trans (card_le_univ s))) (by positivity)
  · intro π h
    by_contra! hno
    have hh := block_hits (s := univ) (fun _ _ => subset_univ _) hdis
      (fun v => H v π) (fun t ht => by
        have := hno t ht
        unfold bad at this
        push Not at this
        exact this)
    have ht : (T.card : ℝ) < L := lt_of_le_of_lt (Nat.cast_le.mpr hh) h
    have ht' := mul_lt_mul_of_pos_right ht (show 0 < (m:ℝ) by
      exact_mod_cast (show 0 < m from hm))
    have hc : (s.card:ℝ) ≤ T.card*(m:ℝ)+m*((n:ℝ)^2+1) := by exact_mod_cast hhi
    linarith only [ht',hc,hL]

end Cube1035.Rows
end

/- Brouwer -/
section
/-
Adapted from openai/math, lean/OAI/Geometry/Convex/GeneralMahler/Brouwer/
Scarf, Ghost, Color, Grid, Simplex and Fixed (Apache-2.0, license reproduced below).
Changes: merged modules and specialized imports for the frozen toolchain,
and adjusted the parity and continuity tactics.
-/


namespace OAI

/-!
Scarf incidence argument used to prove the fixed point principle needed
for the simultaneous normalization. In spirit cf. Ivanov “Beyond Sperner's
lemma”. Here we use labels as extra ghost vertices so facets can use
ordinary Finset inclusion.
-/

noncomputable section
open Finset
namespace GeneralMahler.Scarf
variable {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]

structure Orders (I T : Type*) where
  rank : I → T → ℕ
  inj : ∀ i, Function.Injective (rank i)
variable (r : Orders I T)

-- dominance formulated without choosing minima
def dom (s : Finset T) : Prop :=
  ∀ x : T, ∃ i:I, ∀ y∈s, r.rank i x ≤ r.rank i y

omit [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T] in
lemma dom_subset {s d : Finset T} (h : d ⊆ s) (hd : dom r s) :
    dom r d := fun x => by
      obtain ⟨i,he⟩ := hd x
      exact ⟨i,fun y hy => he y (h hy)⟩

omit [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T] in
lemma min_nodes {s : Finset T} (hs : s.Nonempty) :
    ∃ u : I → T, ∀ i, u i ∈ s ∧ ∀ x∈s, r.rank i (u i) ≤ r.rank i x := by
  have h (i : I) := Finset.exists_min_image s (r.rank i) hs
  choose u he hu using h
  exact ⟨u,fun i=>⟨he i,hu i⟩⟩

omit [DecidableEq I] [Fintype T] in
lemma min_cover {s : Finset T} (hs : dom r s) {u : I→T}
    (h : ∀ i, u i ∈ s ∧ ∀ x∈s, r.rank i (u i) ≤ r.rank i x) :
    univ.image u = s := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hx
    subst x; exact (h i).1
  · intro hx
    obtain ⟨i,hi⟩ := hs x
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,
      r.inj i (le_antisymm ((h i).2 _ hx) (hi _ (h i).1))⟩

variable {A B : Type*} [DecidableEq A] [DecidableEq B]
lemma image_erase_eq' {s:Finset A} {u : A→B} {a b : A}
    (hb:b∈s) (hne:a≠b) (he:u a=u b) :
    (s.erase a).image u = s.image u := by
  ext y
  simp only [Finset.mem_image,Finset.mem_erase]
  constructor
  · rintro ⟨i,⟨-,hi⟩,he⟩; exact ⟨i,hi,he⟩
  · rintro ⟨i,hi,hd⟩
    by_cases hu:i=a
    · subst i; exact ⟨b,⟨Ne.symm hne,hb⟩,he.symm.trans hd⟩
    · exact ⟨i,⟨hu,hi⟩,hd⟩

-- unique pair of repeated indices of a map onto one-less elements
lemma duplicate_pair {s:Finset A} (u : A→B)
    (h : s.card = (s.image u).card+1) :
    ∃ a ∈ s, ∃ b ∈ s, a≠b ∧ u a=u b ∧
      ∀ i ∈ s, ∀ j ∈ s, i≠j → u i=u j → (i=a ∧ j=b) ∨ (i=b ∧ j=a) := by
  obtain ⟨a,ha,b,hb,hab,he⟩ := exists_ne_map_eq_of_card_image_lt (f := u) (s := s) (by omega)
  have H (a b : A) (ha:a∈s) (hb:b∈s) (hab:a≠b) (he:u a=u b) :
      Set.InjOn u (↑(s.erase a)) := injOn_of_card_image_eq (by
        rw [image_erase_eq' hb hab he, card_erase_of_mem ha]; omega)
  refine ⟨a,ha,b,hb,hab,he,?_⟩
  intro i hi j hj hij heq
  have H₁ := H a b ha hb hab he
  have H₂ := H b a hb ha (Ne.symm hab) he.symm
  have heither (a:A) (H:Set.InjOn u (↑(s.erase a))) : i=a ∨ j=a := by
    by_contra! h
    exact hij (H (mem_erase.mpr ⟨h.1,hi⟩) (mem_erase.mpr ⟨h.2,hj⟩) heq)
  rcases heither a H₁ with h|h <;> rcases heither b H₂ with h'|h' <;> grind

section Door
variable (d : Finset T)
def room (s : Finset T) := s.card = Fintype.card I ∧ dom r s
def door := Fintype.card I = d.card+1 ∧ dom r d
variable {d}
-- candidate replacements for each repeated index
def cand (u : I → T) (i : I) := Finset.univ.filter fun x =>
    ∀ j:I, j ≠ i → r.rank j (u j)<r.rank j x

omit [DecidableEq T] in
lemma mem_cand' {u : I → T} {i : I} {x : T} :
    x∈cand r u i ↔ ∀ j:I, j≠i → r.rank j (u j)<r.rank j x := by simp [cand]

lemma extension_spec {d : Finset T} {u : I → T} {x : T}
    (hd : door r d) (hm : ∀ i, u i ∈ d ∧ ∀ x∈d, r.rank i (u i) ≤ r.rank i x) :
    (x∉d ∧ room r (insert x d)) ↔
      ∃ i:I, (∃ j, i≠j ∧ u i=u j) ∧ x ∈ cand r u i ∧
        ∀ y ∈ cand r u i, r.rank i y ≤ r.rank i x := by
  have hh := min_cover r hd.2 hm
  constructor
  · rintro ⟨hx,hc,H⟩
    obtain ⟨v,hmin⟩ := min_nodes r (Finset.insert_nonempty x d)
    have heq := min_cover r H hmin
    have hi : Set.InjOn v (↑(univ : Finset I)) := injOn_of_card_image_eq (by rw [heq,hc,card_univ])
    have hu : x ∈ (univ.image v) := by rw [heq]; exact mem_insert_self ..
    obtain ⟨i,-,he⟩ := Finset.mem_image.mp hu
    have hv (j) (hj:j≠i) : u j=v j ∧ r.rank j (u j)<r.rank j x := by
      have hne : v j ≠ x := fun h' => hj (hi (Finset.mem_univ _) (Finset.mem_univ _) (h'.trans he.symm))
      have hmj : v j∈d := (mem_insert.mp (hmin j).1).resolve_left hne
      have eq := r.inj j (le_antisymm ((hm j).2 _ hmj)
        ((hmin j).2 _ (mem_insert_of_mem (hm j).1)))
      rw [eq]
      exact ⟨rfl, lt_of_le_of_ne ((hmin j).2 _ (mem_insert_self ..)) (fun HH=>hne (r.inj j HH))⟩
    have hh' : u i ∈ univ.image v := heq.symm ▸ mem_insert_of_mem (hm i).1
    obtain ⟨j,-,hj⟩ := Finset.mem_image.mp hh'
    have hn : j ≠ i := by intro h; apply hx; rw [← he,← h,hj]; apply (hm i).1
    refine ⟨i,⟨j,Ne.symm hn,hj.symm.trans (hv j hn).1.symm⟩,
      (mem_cand' r).mpr (fun j h => (hv j h).2),fun y hy => ?_⟩
    obtain ⟨k,Hk⟩ := H y
    by_cases hk : k=i
    · subst k; exact Hk x (mem_insert_self ..)
    · exact False.elim ((not_lt_of_ge (Hk (u k) (mem_insert_of_mem (hm k).1))) ((mem_cand' r).mp hy k hk))
  · rintro ⟨i,⟨j,hne,hij⟩,hc,H⟩
    have hh₁ := (mem_cand' r).mp hc
    have hx : x∉d := by
      intro hx
      obtain ⟨l,hl⟩ := hd.2 x
      by_cases h:l=i
      · subst l
        have he := r.inj i (le_antisymm (hl _ (hm i).1) ((hm i).2 _ hx))
        have hp := hh₁ j (Ne.symm hne)
        rw [he,hij] at hp; exact lt_irrefl _ hp
      · exact not_lt_of_ge (hl _ (hm l).1) (hh₁ l h)
    have hk : r.rank i x ≤ r.rank i (u i) := by
      obtain ⟨l,hl⟩ := hd.2 x
      by_cases h:l=i
      · subst l; exact hl _ (hm i).1
      · exact False.elim (not_lt_of_ge (hl _ (hm l).1) (hh₁ l h))
    refine ⟨hx,by rw [card_insert_of_notMem hx, hd.1], fun y => ?_⟩
    by_cases hy : y ∈ cand r u i
    · refine ⟨i,?_⟩
      intro t ht
      rcases mem_insert.mp ht with h|h
      · subst t; exact H _ hy
      · exact (H _ hy).trans (hk.trans ((hm i).2 _ h))
    · rw [mem_cand'] at hy
      push Not at hy
      obtain ⟨l,hl,he⟩ := hy
      refine ⟨l,?_⟩
      intro t ht
      rcases mem_insert.mp ht with h|h
      · subst t; exact he.trans (hh₁ _ hl).le
      · exact he.trans ((hm l).2 _ h)
end Door
end GeneralMahler.Scarf

end

end OAI



namespace OAI
/-! Add labeled slack/ghost vertices. -/
noncomputable section
open Finset
namespace GeneralMahler.Scarf
variable {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T] [Nonempty T]
structure GOrders (I T : Type*) extends Orders I (I⊕T) where
  low : ∀ i x, rank i (.inl i) < rank i (.inr x)
  high : ∀ i j, i≠j → ∀ x, rank i (.inr x) < rank i (.inl j)

variable (q : GOrders I T)
def inside (s:Finset (I⊕T)) := ∃ x, Sum.inr x ∈ s

-- Either one or two extensions
omit [Nonempty T] in
lemma extensions_two {d: Finset (I⊕T)} (hd : door q.toOrders d) (hu : inside d) :
    ∃ s₁ s₂, s₁ ≠ s₂ ∧ ∀ s, room q.toOrders s ∧ d⊆s ↔ s=s₁ ∨ s=s₂ := by
  obtain ⟨x,hx⟩ := hu
  let r := q.toOrders
  obtain ⟨v,hv⟩ := min_nodes r (show d.Nonempty from ⟨_,hx⟩)
  have he := min_cover r hd.2 hv
  have hg (i j:I) (hi:i≠j) : v i ≠ Sum.inl j := by
    intro h
    have H := (hv i).2 (.inr x) hx
    rw [h] at H
    exact not_lt_of_ge H (q.high i j hi x)
  have hm : (univ:Finset I).card=(univ.image v).card+1 := by rw [card_univ,he]; exact hd.1
  obtain ⟨a,-,b,-,ha,hb,h⟩ := duplicate_pair v hm
  have hh (i j:I) (hi:i≠j) (hj:v i=v j) : (cand r v i).Nonempty := by
    refine ⟨Sum.inl i, (mem_cand' r).mpr ?_⟩
    intro l hl
    cases e:v l with
    | inl y =>
      have hy : l=y := by
        by_contra hn
        exact hg l y hn e
      subst l; exact (q.low y x).trans (q.high y _ hl _)
    | inr t => exact q.high _ _ hl _
  obtain ⟨s,hs,Hs⟩ := Finset.exists_max_image (cand r v a) (r.rank a) (hh _ _ ha hb)
  obtain ⟨t,ht,Ht⟩ := Finset.exists_max_image (cand r v b) (r.rank b) (hh _ _ (Ne.symm ha) hb.symm)
  have H₁ : s∉d ∧ room r (insert s d) :=
    (extension_spec r hd hv).mpr ⟨a,⟨b,ha,hb⟩,hs,Hs⟩
  have H₂ : t∉d ∧ room r (insert t d) :=
    (extension_spec r hd hv).mpr ⟨b,⟨a,Ne.symm ha,hb.symm⟩,ht,Ht⟩
  have hst : s ≠ t := by
    rintro rfl
    obtain ⟨i,hi⟩ := hd.2 s
    have he := hi (v i) (hv i).1
    by_cases h:i=a
    · subst i; exact not_lt_of_ge he ((mem_cand' r).mp ht a ha)
    · exact not_lt_of_ge he ((mem_cand' r).mp hs i h)
  refine ⟨insert s d, insert t d,fun ep => ?_,fun y => ?_⟩
  · have hh : s ∈ insert t d := ep ▸ mem_insert_self ..
    exact (mem_insert.mp hh).elim hst H₁.1
  constructor
  · rintro ⟨hr,hdy⟩
    obtain ⟨l,hl,rfl⟩ := Finset.exists_eq_insert_iff.mpr (show d⊆y ∧ d.card+1=y.card from
      ⟨hdy,hd.1.symm.trans hr.1.symm⟩)
    obtain ⟨i,⟨j,hij,heij⟩,hli,Hli⟩ := (extension_spec r hd hv).mp ⟨hl,hr⟩
    rcases h i (mem_univ _) j (mem_univ _) hij heij with ⟨hh,-⟩ | ⟨hh,-⟩
    · subst i
      exact Or.inl (congrArg (fun x => insert x d) (r.inj _ (le_antisymm (Hs _ hli) (Hli _ hs))))
    · subst i
      exact Or.inr (congrArg (fun x => insert x d) (r.inj _ (le_antisymm (Ht _ hli) (Hli _ ht))))
  · rintro (rfl|rfl)
    · exact ⟨H₁.2, subset_insert ..⟩
    · exact ⟨H₂.2, subset_insert ..⟩

def outer (i:I) : Finset (I⊕T) := (univ.erase i).image Sum.inl

omit [Fintype T] [Nonempty T] in
@[simp] lemma mem_outer (i j:I) :
    Sum.inl j ∈ outer (T := T) i ↔ j≠i := by simp [outer]
omit [Fintype T] [Nonempty T] in
@[simp] lemma not_mem_outer (i:I) (x:T) :
    Sum.inr x ∉ outer i := by simp [outer]

-- handles also I singleton
omit [Fintype T] in
lemma outer_door (i:I) : door q.toOrders (outer i) := by
  constructor
  · have h : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
    unfold outer; rw [card_image_of_injective _ Sum.inl_injective,card_erase_of_mem (mem_univ _),card_univ]
    omega
  · intro w
    cases w with
    | inr x =>
      refine ⟨i,fun y hy=>?_⟩
      cases y with
      | inl j =>
        exact (q.high i j (Ne.symm ((mem_outer i j).mp hy)) x).le
      | inr y => exact False.elim (not_mem_outer i y hy)
    | inl j =>
      refine ⟨j,fun y hy=>?_⟩
      cases y with
      | inl y =>
        by_cases he:y=j
        · subst j; exact le_refl _
        · obtain ⟨x⟩ := ‹Nonempty T›
          exact ((q.low j x).trans (q.high j y (Ne.symm he) x)).le
      | inr x => exact (q.low j x).le

lemma extension_outer (i:I) :
    ∃! s, room q.toOrders s ∧ outer i ⊆ s := by
  let r := q.toOrders
  obtain ⟨x,hx,Hx⟩ := Finset.exists_max_image (univ:Finset T) (fun x=>r.rank i (Sum.inr x))
    univ_nonempty
  have hc := (outer_door q i).1
  let s := insert (Sum.inr x) (outer i : Finset (I⊕T))
  refine ⟨s,⟨⟨?_,?_⟩, subset_insert ..⟩,?_⟩
  · change (insert (Sum.inr x) (outer i)).card=_
    rw [card_insert_of_notMem (not_mem_outer i x)]
    exact hc.symm
  · intro y
    cases y with
    | inl j =>
      obtain ⟨j',hj⟩ := (outer_door q i).2 (Sum.inl j)
      refine ⟨j,fun w hw => ?_⟩
      cases w with
      | inr t => exact (q.low j t).le
      | inl k =>
        by_cases he:j=k
        · rw [he]
        · exact ((q.low j x).trans (q.high j k he x)).le
    | inr z =>
      refine ⟨i,fun w hw => ?_⟩
      rcases mem_insert.mp hw with he|he
      · subst w; exact Hx z (mem_univ _)
      cases w with
      | inl j => exact (q.high i j (Ne.symm ((mem_outer i j).mp he)) z).le
      | inr j => exact False.elim (not_mem_outer i j he)
  · rintro z ⟨hz,hzr⟩
    obtain ⟨w,hw,rfl⟩ := Finset.exists_eq_insert_iff.mpr
      ⟨hzr,hc.symm.trans hz.1.symm⟩
    obtain ⟨j,hj⟩ := hz.2 (Sum.inr x)
    have he : j=i := by
      by_contra H
      have ha := hj (Sum.inl j) (mem_insert_of_mem ((mem_outer i j).mpr H))
      exact not_lt_of_ge ha (q.low j x)
    subst j
    cases w with
    | inr y =>
      have hxy : Sum.inr x = Sum.inr y :=
        q.inj i (le_antisymm (hj _ (mem_insert_self ..)) (Hx y (mem_univ _)))
      rw [← hxy]
    | inl j =>
      have hji : j=i := by
        by_contra he
        exact hw ((mem_outer i j).mpr he)
      subst j
      exact False.elim (not_lt_of_ge (hj _ (mem_insert_self ..)) (q.low i x))
end GeneralMahler.Scarf

end

end OAI



namespace OAI
/-! Incidence parity implies a full room for every coloring. -/
noncomputable section
open Finset
namespace GeneralMahler.Scarf
variable {I T X Y : Type*} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
  [Nonempty T]

omit [DecidableEq I] [Fintype T] [Nonempty T] in
lemma erase_door {r : Orders I T} {s} (hs:room r s) {x:T} (hx:x∈s) :
    door r (s.erase x) := by
  have hpos : 0<s.card := Finset.card_pos.mpr ⟨_,hx⟩
  refine ⟨?_,dom_subset r (erase_subset ..) hs.2⟩
  rw [card_erase_of_mem hx,← hs.1]; omega

omit [Fintype T] [Nonempty T] in
lemma two_if_not_colorful (r : Orders I T) (c:T→I) (i:I) {s:Finset T}
    (h : room r s) (hn : s.image c ≠ univ)
    (p : Finset T → Prop)
    (hp : ∀ d, p d ↔ door r d ∧ d⊆s ∧ d.image c=univ.erase i)
    (he : ∃ d,p d) :
    ∃ x y, x≠y ∧ ∀ d, p d ↔ d=x ∨ d=y := by
  obtain ⟨d₀,hd₀⟩ := he
  obtain ⟨ht,hds,heq⟩ := (hp d₀).mp hd₀
  have hh : s.image c=univ.erase i := Finset.Subset.antisymm (fun x hx=>by
    have hskip : x≠i := by
      intro a; subst x
      apply hn
      ext x
      simp only [mem_univ, iff_true]
      by_cases hv:x=i
      · subst x; exact hx
      · exact Finset.image_subset_image hds (by simp [heq,hv])
    simpa using hskip) (heq ▸ Finset.image_subset_image hds)
  have hI : Fintype.card I > 0 := Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨x,hx,y,hy,hxy,hf,he⟩ := duplicate_pair (s := s) c (by
    rw [h.1,hh, Finset.card_erase_of_mem (mem_univ i), card_univ]
    omega)
  refine ⟨s.erase x,s.erase y,?_,fun d=>?_⟩
  · intro h
    have hn : y ∈ s.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy,hy⟩
    rw [h] at hn
    simp at hn
  constructor
  · intro h₁
    obtain ⟨h₂,h₃,h₄⟩ := (hp d).mp h₁
    obtain ⟨z,hz,heq⟩ := Finset.exists_eq_insert_iff.mpr
      ⟨h₃,h₂.1.symm.trans h.1.symm⟩
    have hzs : z∈s := heq ▸ mem_insert_self ..
    have hm : d=s.erase z := by simp [← heq,hz]
    have hn : c z ∈ d.image c :=
      (hh.trans h₄.symm) ▸ Finset.mem_image_of_mem _ hzs
    obtain ⟨l,hl,hl'⟩ := Finset.mem_image.mp hn
    have hn : z≠l := by rintro hh; subst l; exact hz hl
    rcases he z hzs l (h₃ hl) hn hl'.symm with ⟨he,-⟩|⟨he,-⟩ <;> simp [hm,he]
  · rintro (rfl|rfl)
    · exact (hp _).mpr ⟨erase_door h hx, Finset.erase_subset .., (image_erase_eq' hy hxy hf).trans hh⟩
    · exact (hp _).mpr ⟨erase_door h hy, Finset.erase_subset ..,
        (image_erase_eq' hx (Ne.symm hxy) hf.symm).trans hh⟩

lemma count_unique [Fintype X] {p : X → Prop} [DecidablePred p]
    (h : ∃! x,p x) :
    ∑ x:X, (if p x then (1:ZMod 2) else 0) = 1 := by
  classical
  obtain ⟨x,hx,he⟩ := h
  rw [sum_eq_single x] <;> grind

lemma count_two [Fintype X] {p : X → Prop} [DecidablePred p]
    (h : ∃ x y, x≠y ∧ ∀ i, p i ↔ i=x ∨ i=y) :
    ∑ x:X, (if p x then (1:ZMod 2) else 0) = 0 := by
  classical
  obtain ⟨x,y,hx,he⟩ := h
  rw [← Finset.add_sum_erase univ _ (mem_univ x),
    Finset.sum_eq_single y]
  · simp [he]; decide
  · intro i hi h
    have hu : i≠x := (Finset.mem_erase.mp hi).1
    simp [he,hu,h]
  simp [Ne.symm hx]

theorem full_room [Nonempty I] (q : GOrders I T) (f : T → I) :
    ∃ s, room q.toOrders s ∧ s.image (Sum.elim id f) = univ := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  let c : I⊕T → I := Sum.elim id f
  let r := q.toOrders
  let P := fun (d s:Finset (I⊕T)) =>
    door r d ∧ room r s ∧ d ⊆ s ∧ d.image c = Finset.univ.erase i
  let H := fun d s => if P d s then (1:ZMod 2) else 0
  by_contra hh
  have hc (s) (hs: room r s) : s.image c ≠ univ := fun h => hh ⟨s,hs,h⟩
  have hr (s) : ∑ d,H d s = 0 := by
    by_cases h:∃ d,P d s
    · apply count_two
      obtain ⟨d,hd⟩ := h
      have hs := hd.2.1
      exact two_if_not_colorful r c i hs (hc _ hs) _ (by simp [P,hs]) ⟨d,hd⟩
    · simp only [not_exists] at h
      simp [H,h]
  let d₀ : Finset (I⊕T) := outer i
  have he : ∑ s,H d₀ s=1 := by
    have h : d₀.image c = univ.erase i := by simp [d₀,outer,image_image,c,Function.comp_def]
    have hh : door r d₀ := outer_door q _
    apply count_unique
    simpa [P,h,hh] using extension_outer q i
  have hm (d:Finset (I⊕T)) (hd:d≠d₀) : ∑ s,H d s=0 := by
    by_cases h:∃ s,P d s
    · obtain ⟨s,hs,Ht,hds,Hc⟩ := h
      have hh : inside d := by
        by_contra hno
        refine hd ?_
        ext x
        cases x with
        | inl j =>
          have hmem : j ∈ d.image c ↔ Sum.inl j ∈ d := by
            constructor
            · intro hv
              obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hv
              cases y with
              | inl y =>
                change y=j at he; subst j; exact hy
              | inr y => exact False.elim (hno ⟨_,hy⟩)
            · intro hy; exact Finset.mem_image.mpr ⟨_,hy,by simp [c]⟩
          rw [← hmem,Hc,mem_outer]; simp
        | inr y =>
          exact iff_of_false (fun hh => hno ⟨y,hh⟩) (not_mem_outer i y)
      apply count_two
      simpa [P,hs,Hc] using extensions_two q hs hh
    · simp only [not_exists] at h
      simp [H,h]
  have hs := Finset.sum_comm (s := univ) (t := univ) (f := H)
  simp_rw [hr,Finset.sum_const_zero] at hs
  rw [Finset.sum_eq_single d₀] at hs
  · rw [he] at hs
    revert hs
    decide
  · exact fun _ _ h=>hm _ h
  simp

end GeneralMahler.Scarf

end

end OAI



namespace OAI
/-! A colorful primitive room in grids on the standard simplex. -/
noncomputable section
open Finset
namespace GeneralMahler.Scarf
variable (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]
  (N:ℕ)

abbrev Grid :=
  { f : I → Fin (N+1) // ∑ i,(f i).val = N }

lemma grid_extend (g : I → ℕ) (hg : ∑ i,g i ≤ N) :
    ∃ x : Grid I N, ∀ i, g i ≤ (x.val i).val := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let f (j:I) := g j + if j=i then N - ∑ j,g j else 0
  have h : ∑ j,f j = N := by
    simp [f,sum_add_distrib,hg]
  have h1 (j:I) : f j<N+1 := by
    have he : f j ≤ ∑ j, f j := Finset.single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ _)
    omega
  exact ⟨⟨fun j => ⟨f j,h1 j⟩, h⟩, fun j => Nat.le_add_right _ _⟩

instance : Nonempty (Grid I N) :=
  have h := grid_extend I N (fun _=>0) (by simp); h.imp (fun _ _=>True.intro) |>
    fun he => by obtain ⟨x,hx⟩:=he; exact ⟨x⟩

private def place {X : Type*} [Fintype X] (x:X) : ℕ := (Fintype.equivFin X x).val
private lemma small {X : Type*} [Fintype X] (x:X) : place x < Fintype.card X :=
  (Fintype.equivFin X x).isLt
private lemma place_inj {X : Type*} [Fintype X] {x y:X} (h:place x=place y) : x=y :=
  (Fintype.equivFin X).injective (Fin.ext h)

def key (i : I) (x : Grid I N) : ℕ :=
    1+(x.val i).val*Fintype.card (Grid I N)+place x
omit [Nonempty I] in
lemma key_pos i x : 0<key I N i x := by unfold key; omega
omit [Nonempty I] in
lemma key_lt i x :
    key I N i x < (N+1)*Fintype.card (Grid I N)+1 := by
  have h := small x
  have he := Nat.mul_le_mul_right (Fintype.card (Grid I N)) (show (x.val i).val ≤ N from by
    have h := (x.val i).isLt; omega)
  unfold key; rw [add_mul]; omega
omit [Nonempty I] in
lemma key_order (i:I) (x y:Grid I N) (h:(x.val i).val < (y.val i).val) :
    key I N i x < key I N i y := by
  have he := Nat.mul_le_mul_right (Fintype.card (Grid I N)) h
  have hv := small x
  unfold key
  change ((x.val i).val+1)*_ ≤ _ at he
  rw [add_mul] at he; omega
omit [Nonempty I] in
lemma key_inj (i:I) : Function.Injective (key I N i) := by
  intro x y h
  rcases lt_trichotomy (x.val i).val (y.val i).val with h₁|h₁|h₁
  · exact False.elim (ne_of_lt (key_order I N i x y h₁) h)
  · apply place_inj
    unfold key at h
    rw [h₁] at h
    omega
  exact False.elim (ne_of_lt (key_order I N i y x h₁) h.symm)

def grank (i:I) : I⊕Grid I N → ℕ := Sum.elim
  (fun j => if i=j then 0 else (N+1)*Fintype.card (Grid I N)+1+place j)
  (key I N i)

omit [Nonempty I] in
lemma lkey i x : grank I N i (.inl i)<grank I N i (.inr x) := by
  simpa [grank] using key_pos I N i x
omit [Nonempty I] in
lemma hkey i j (h:i≠j) x : grank I N i (.inr x)<grank I N i (.inl j) := by
  simp only [grank,h,Sum.elim_inl,Sum.elim_inr,ite_false]
  exact lt_of_lt_of_le (key_lt I N _ _) (Nat.le_add_right ..)
omit [Nonempty I] in
lemma inex i j x : grank I N i (.inl j) ≠ grank I N i (.inr x) := by
  by_cases h:i=j
  · rw [← h]; exact ne_of_lt (lkey ..)
  exact Ne.symm (ne_of_lt (hkey _ _ i j h x))

def gridOrder : GOrders I (Grid I N) where
  rank := grank I N
  inj := by
    intro i a b
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        simp only [grank,Sum.elim_inl,Sum.inl.injEq]
        split_ifs with h ho <;> grind [place_inj]
      | inr b => exact fun h => False.elim (inex I N _ _ _ h)
    | inr a =>
      cases b with
      | inl b => exact fun h => False.elim (inex I N _ _ _ h.symm)
      | inr b => exact fun h => congrArg _ (key_inj I N _ h)
  low := lkey I N
  high := hkey I N

lemma full_approx (f : Grid I N → I) :
    ∃ b : I→ℕ, ∃ s:Finset (I⊕Grid I N),
    inside s ∧ (∀ x:Grid I N, Sum.inr x∈s → ∀ i,
      b i ≤ (x.val i).val ∧ (x.val i).val ≤ b i+Fintype.card I) ∧
      (∀ i, b i=0 ∨ ∃ x:Grid I N, Sum.inr x∈s ∧ f x=i) := by
  let r := gridOrder I N
  obtain ⟨s,h,he⟩ := full_room r f
  have hs : inside s := by
    by_contra hn
    obtain ⟨x⟩ : Nonempty (Grid I N) := inferInstance
    obtain ⟨i,hi⟩ := h.2 (.inr x)
    have hmem : Sum.inl i ∈ s := by
      have hi' := Finset.mem_image.mp (show i∈s.image (Sum.elim id f) from he.symm ▸ mem_univ _)
      obtain ⟨a,ha,hb⟩ := hi'
      cases a with
      | inl j =>
        change j=i at hb; subst j; exact ha
      | inr y => exact False.elim (hn ⟨_,ha⟩)
    exact not_lt_of_ge (hi _ hmem) (r.low _ _)
  obtain ⟨x,hx⟩ := hs
  obtain ⟨v,hv⟩ := min_nodes r.toOrders (show s.Nonempty from ⟨_,hx⟩)
  have H (i j:I) (he:v i=.inl j) : i=j := by
    by_contra he'
    have hh := (hv i).2 _ hx
    rw [he] at hh; exact not_lt_of_ge hh (r.high i j he' _)
  let b := fun i => Sum.elim (fun _=>0) (fun a:Grid I N=>(a.val i).val) (v i)
  refine ⟨b,s,⟨x,hx⟩,?_,?_⟩
  · intro y hy
    have hh (i:I) : b i ≤ (y.val i).val := by
      simp only [b]; cases e : v i with
      | inl j => simp
      | inr z =>
        have h := (hv i).2 _ hy
        rw [e] at h
        by_contra! he
        exact not_lt_of_ge h (key_order I N _ _ _ he)
    have hc : N ≤ (∑ i, b i) + Fintype.card I := by
      by_contra! hn
      have hp : ∑ i, (b i+1) ≤ N := by simpa [Finset.sum_add_distrib] using hn.le
      obtain ⟨l,hl⟩ := grid_extend I N _ hp
      obtain ⟨i,hi⟩ := h.2 (.inr l)
      have hi' := hi _ (hv i).1
      have hf := hl i
      cases e : v i with
      | inl j =>
        rw [e, ← H i j e] at hi'
        exact not_lt_of_ge hi' (r.low _ _)
      | inr w =>
        simp only [b,e, Sum.elim_inr] at hf
        rw [e] at hi'; exact not_lt_of_ge hi' (key_order I N _ _ _ hf)
    intro i
    refine ⟨hh i,?_⟩
    have hp : ∑ j, (b j+ ((y.val j).val-b j)) = ∑ j,(y.val j).val :=
      Finset.sum_congr rfl fun j _ => Nat.add_sub_of_le (hh j)
    have hhi : (y.val i).val-b i ≤ ∑ j : I, ((y.val j).val-b j) :=
      Finset.single_le_sum (f := fun j : I => ((y.val j).val-b j)) (fun _ _=>Nat.zero_le _) (mem_univ i)
    rw [Finset.sum_add_distrib,y.property] at hp
    omega
  intro i
  have hi := Finset.mem_image.mp (show i∈s.image (Sum.elim id f) from he.symm ▸ mem_univ _)
  obtain ⟨y,hy,hfy⟩ := hi
  cases y with
  | inl j =>
    change j=i at hfy; subst j
    left; unfold b
    cases e:v i with
    | inl j=>simp
    | inr t =>
      have hh := (hv i).2 _ hy
      rw [e] at hh; exact False.elim (not_lt_of_ge hh (r.low i t))
  | inr t => exact Or.inr ⟨t,hy,hfy⟩
end GeneralMahler.Scarf

end

end OAI



namespace OAI
/-! Brouwer fixed point for the standard simplex. -/
noncomputable section
open Set Filter Real Metric
open scoped Topology
namespace GeneralMahler
/-- Nonnegative weights of total mass one in the ambient function space. -/
abbrev simplexSet (I : Type*) [Fintype I] : Set (I → ℝ) :=
  {f | (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1}

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

lemma lattice_approx (f : (I→ℝ)→I→ℝ) (hf : MapsTo f (simplexSet I) (simplexSet I))
    (n:ℕ) :
    ∃ x ∈ simplexSet I, ∀ i:I, ∃ y ∈ simplexSet I,
      (∀ j:I, |x j-y j| ≤ Fintype.card I/((n+1:ℕ):ℝ)) ∧
        x i ≤ f y i + Fintype.card I/((n+1:ℕ):ℝ) := by
  let N := n+1
  have hp : (0:ℝ)<N := by dsimp [N]; positivity
  let F (x : Scarf.Grid I N) (i:I) : ℝ := (x.val i).val / (N:ℝ)
  have he (x) : F x ∈ simplexSet I := by
    refine ⟨fun i=>by dsimp only [F]; positivity,?_⟩
    dsimp only [F]
    rw [← Finset.sum_div,← Nat.cast_sum,x.property, div_self hp.ne']
  have hx (x) : ∃ i, F x i ≤ f (F x) i := by
    by_contra! hn
    have hu : ∑ i,f (F x) i < ∑ i, F x i :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _=>hn i
    rw [(he x).2,(hf (he x)).2] at hu; exact lt_irrefl _ hu
  choose c hc using hx
  obtain ⟨b,s,⟨x,hx⟩,hl,hc'⟩ := Scarf.full_approx I N c
  let a : ℝ := Fintype.card I / (N:ℝ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let B (i:I) : ℝ := b i / (N:ℝ)
  have hle (y : Scarf.Grid I N) (hy : Sum.inr y ∈ s) (i:I) :
      B i ≤ F y i ∧ F y i ≤ B i+a := by
    obtain ⟨h₁,h₂⟩ := hl y hy i
    dsimp only [B,F,a]
    rw [← add_div]
    constructor
    · gcongr
    · apply div_le_div_of_nonneg_right _ hp.le
      exact_mod_cast h₂
  refine ⟨F x,he x,fun i=>?_⟩
  obtain ⟨h₁,h₂⟩ := hle x hx i
  rcases hc' i with hi|⟨y,hy,hyi⟩
  · refine ⟨F x,he x,fun j=>by rw [sub_self,abs_zero]; exact ha,?_⟩
    have hu : B i=0 := by simp [B,hi]
    change _ ≤ _+a
    linarith [(hf (he x)).1 i]
  · refine ⟨F y,he y, fun j=>?_ ,?_⟩
    · change _ ≤ a; rw [abs_le]
      obtain ⟨h,h'⟩ := hle x hx j; obtain ⟨v,v'⟩ := hle y hy j
      constructor <;> linarith
    · change _ ≤ _+a
      have H := hc y; rw [hyi] at H
      exact h₂.trans (by linarith [(hle y hy i).1])

theorem BrouwerSimplex (f : (I→ℝ)→I→ℝ)
    (hf : MapsTo f (simplexSet I) (simplexSet I)) (hc : ContinuousOn f (simplexSet I)) :
    ∃ x ∈ simplexSet I, f x=x := by
  choose x hx y hy hd hle using lattice_approx f hf
  have hs : simplexSet I =
      Set.range (fun t : Convexity.StdSimplex ℝ I => (t.weights : I → ℝ)) := by
    rw [Convexity.StdSimplex.range_toFun_comp_weights]
    ext f
    simp only [simplexSet, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  have hk : IsCompact (simplexSet I) := by
    rw [hs]
    exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ I).continuous
  obtain ⟨z,hz,b,hm,hb⟩ := hk.tendsto_subseq hx
  have hu := tendsto_pi_nhds.mp hb
  have he : Tendsto (fun n => (Fintype.card I:ℝ)/((b n+1:ℕ):ℝ)) atTop (𝓝 0) := by
    have hv := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hm.tendsto_atTop
    have ha : Tendsto (fun n => ((b n+1:ℕ):ℝ)) atTop atTop := by
      simp; exact tendsto_atTop_add_const_right _ _ hv
    simpa using ((tendsto_const_nhds (x := (Fintype.card I:ℝ))).div_atTop ha)
  have hv (i:I) : Tendsto (fun n=>y (b n) i) atTop (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have h₁ : Tendsto (fun n=>y (b n) i j - x (b n) j) atTop (𝓝 0) := by
      apply squeeze_zero_norm _ he
      intro n
      rw [Real.norm_eq_abs,abs_sub_comm]
      exact hd _ _ _
    convert h₁.add (hu j) using 1 <;> simp
  have hh (i:I) : z i ≤ f z i := by
    have ha := hc z hz
    have h₁ : Tendsto (fun n=>y (b n) i) atTop (𝓝[simplexSet I] z) :=
      tendsto_nhdsWithin_iff.mpr ⟨hv i,Eventually.of_forall (fun n=>hy (b n) i)⟩
    have h₂ := tendsto_pi_nhds.mp (Tendsto.comp ha h₁) i
    have H := h₂.add he
    rw [add_zero] at H
    exact le_of_tendsto_of_tendsto (hu i) H (Eventually.of_forall fun n=>hle _ _)
  refine ⟨z,hz,funext fun i=>?_⟩
  by_contra hn
  have h : ∑ i,z i < ∑ i,f z i :=
    Finset.sum_lt_sum (fun j _=>hh j) ⟨i,Finset.mem_univ _,lt_of_le_of_ne (hh i) (Ne.symm hn)⟩
  rw [hz.2,(hf hz).2] at h
  exact lt_irrefl _ h
end GeneralMahler

end

end OAI



namespace OAI
/-! General fixed point for compact convex subsets of real normed spaces. -/
noncomputable section
open Set Filter Metric Real
open scoped Topology
namespace GeneralMahler
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma approx_fixedpoint (K : Set X) (hk : IsCompact K) (hc : Convex ℝ K)
    (he : K.Nonempty) (f:X→X) (hf : ContinuousOn f K) (hm : MapsTo f K K)
    {ε : ℝ} (hp : 0 < ε) :
    ∃ x∈K, ‖f x - x‖ ≤ ε := by
  classical
  obtain ⟨t,htk,ht,hcov⟩ := hk.finite_cover_balls hp
  let I := t
  let : Fintype I := ht.fintype
  have hec (x : X) (hx : x ∈ K) : ∃ i : I, dist x i.val < ε := by
    have h := hcov hx
    simp only [mem_iUnion] at h
    obtain ⟨z,hz,ha⟩ := h; exact ⟨⟨z,hz⟩,ha⟩
  let : Nonempty I := by
    obtain ⟨x,hx⟩ := he
    obtain ⟨i,_⟩ := hec x hx; exact ⟨i⟩
  let g (x:X) (i:I) := max 0 (ε-dist x i.val)
  let T (x:X) := ∑ i,g x i
  let r (x:X) (i:I) := g x i / T x
  have hg (x:X) (i:I) : 0 ≤ g x i := le_max_left ..
  have hT (x:X) (hx:x∈K) : 0<T x := by
    obtain ⟨i,hi⟩ := hec _ hx
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := g x)
      (fun j _=>hg x j) (Finset.mem_univ i))
    exact lt_of_lt_of_le (sub_pos.mpr hi) (le_max_right ..)
  have hmR (x) (hx:x∈K) : r x ∈ simplexSet I :=
    ⟨fun i=>div_nonneg (hg x i) (hT x hx).le,
      by dsimp only [r]; rw [← Finset.sum_div]; exact div_self (hT x hx).ne'⟩
  have hRc : ContinuousOn r K := by
    refine continuousOn_pi.mpr (fun i=>ContinuousOn.div ?_ ?_ ?_)
    · apply Continuous.continuousOn
      change Continuous (fun y : X => max 0 (ε - dist y i.val))
      fun_prop
    · apply Continuous.continuousOn
      change Continuous T
      unfold T g; fun_prop
    exact fun x hx=>(hT x hx).ne'
  let s (w:I→ℝ) := ∑ i:I,w i • i.val
  have hs : MapsTo s (simplexSet I) K :=
    fun x hx=>hc.sum_mem (fun i _ => hx.1 i) hx.2 (fun i _=>htk i.property)
  have hsc : Continuous s := by unfold s; fun_prop
  obtain ⟨w,hw,hew⟩ := BrouwerSimplex (r ∘ f ∘ s) (fun x hx=>hmR _ (hm (hs hx)))
    (hRc.comp (hf.comp hsc.continuousOn hs) (hm.comp hs))
  let x := s w
  have hx : x∈K := hs hw
  refine ⟨x,hx,?_⟩
  have he : ∑ i:I,w i • (f x - i.val) = f x - x := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw.2,one_smul]
    rfl
  calc
    _ = ‖∑ i:I,w i • (f x - i.val)‖ := by rw [he]
    _ ≤ ∑ i:I, ‖w i • (f x - i.val)‖ := norm_sum_le ..
    _ ≤ ∑ i:I,w i*ε := by
      apply Finset.sum_le_sum; intro i _
      rw [norm_smul,Real.norm_of_nonneg (hw.1 i)]
      by_cases h : dist (f x) i.val < ε
      · rw [← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left h.le (hw.1 i)
      · have he : w i=0 := by
          have he : r (f x) i = w i := congrFun hew _
          rw [← he]
          unfold r g
          rw [max_eq_left (by linarith)]
          simp
        rw [he,zero_mul,zero_mul]
    _ = ε := by rw [← Finset.sum_mul,hw.2,one_mul]

theorem compact_fixedpoint (K : Set X) (hk : IsCompact K) (hc : Convex ℝ K)
    (he : K.Nonempty) (f:X→X) (hf : ContinuousOn f K) (hm : MapsTo f K K) :
    ∃ x∈K,f x=x := by
  obtain ⟨z,hz,h⟩ := hk.exists_isMinOn he (hf.sub continuous_id.continuousOn).norm
  by_cases hi : f z=z
  · exact ⟨z,hz,hi⟩
  have hpos : 0 < ‖f z-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hi)
  obtain ⟨x,hx,hx'⟩ := approx_fixedpoint K hk hc he f hf hm
    (ε:=‖f z-z‖/2) (by positivity)
  have hb : ‖f z-z‖ ≤ ‖f x-x‖ := h hx
  exfalso
  linarith
end GeneralMahler

end

end OAI
end

/-
                                 APACHE LICENSE
                           VERSION 2.0, JANUARY 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. DEFINITIONS.

      “LICENSE” SHALL MEAN THE TERMS AND CONDITIONS FOR USE, REPRODUCTION,
      AND DISTRIBUTION AS DEFINED BY SECTIONS 1 THROUGH 9 OF THIS DOCUMENT.

      “LICENSOR” SHALL MEAN THE COPYRIGHT OWNER OR ENTITY AUTHORIZED BY
      THE COPYRIGHT OWNER THAT IS GRANTING THE LICENSE.

      “LEGAL ENTITY” SHALL MEAN THE UNION OF THE ACTING ENTITY AND ALL
      OTHER ENTITIES THAT CONTROL, ARE CONTROLLED BY, OR ARE UNDER COMMON
      CONTROL WITH THAT ENTITY. FOR THE PURPOSES OF THIS DEFINITION,
      “CONTROL” MEANS (I) THE POWER, DIRECT OR INDIRECT, TO CAUSE THE
      DIRECTION OR MANAGEMENT OF SUCH ENTITY, WHETHER BY CONTRACT OR
      OTHERWISE, OR (II) OWNERSHIP OF FIFTY PERCENT (50 %) OR MORE OF THE
      OUTSTANDING SHARES, OR (III) BENEFICIAL OWNERSHIP OF SUCH ENTITY.

      “YOU” (OR “YOUR”) SHALL MEAN AN INDIVIDUAL OR LEGAL ENTITY
      EXERCISING PERMISSIONS GRANTED BY THIS LICENSE.

      “SOURCE” FORM SHALL MEAN THE PREFERRED FORM FOR MAKING MODIFICATIONS,
      INCLUDING BUT NOT LIMITED TO SOFTWARE SOURCE CODE, DOCUMENTATION
      SOURCE, AND CONFIGURATION FILES.

      “OBJECT” FORM SHALL MEAN ANY FORM RESULTING FROM MECHANICAL
      TRANSFORMATION OR TRANSLATION OF A SOURCE FORM, INCLUDING BUT
      NOT LIMITED TO COMPILED OBJECT CODE, GENERATED DOCUMENTATION,
      AND CONVERSIONS TO OTHER MEDIA TYPES.

      “WORK” SHALL MEAN THE WORK OF AUTHORSHIP, WHETHER IN SOURCE OR
      OBJECT FORM, MADE AVAILABLE UNDER THE LICENSE, AS INDICATED BY A
      COPYRIGHT NOTICE THAT IS INCLUDED IN OR ATTACHED TO THE WORK
      (AN EXAMPLE IS PROVIDED IN THE APPENDIX BELOW).

      “DERIVATIVE WORKS” SHALL MEAN ANY WORK, WHETHER IN SOURCE OR OBJECT
      FORM, THAT IS BASED ON (OR DERIVED FROM) THE WORK AND FOR WHICH THE
      EDITORIAL REVISIONS, ANNOTATIONS, ELABORATIONS, OR OTHER MODIFICATIONS
      REPRESENT, AS A WHOLE, AN ORIGINAL WORK OF AUTHORSHIP. FOR THE PURPOSES
      OF THIS LICENSE, DERIVATIVE WORKS SHALL NOT INCLUDE WORKS THAT REMAIN
      SEPARABLE FROM, OR MERELY LINK (OR BIND BY NAME) TO THE INTERFACES OF,
      THE WORK AND DERIVATIVE WORKS THEREOF.

      “CONTRIBUTION” SHALL MEAN ANY WORK OF AUTHORSHIP, INCLUDING
      THE ORIGINAL VERSION OF THE WORK AND ANY MODIFICATIONS OR ADDITIONS
      TO THAT WORK OR DERIVATIVE WORKS THEREOF, THAT IS INTENTIONALLY
      SUBMITTED TO LICENSOR FOR INCLUSION IN THE WORK BY THE COPYRIGHT OWNER
      OR BY AN INDIVIDUAL OR LEGAL ENTITY AUTHORIZED TO SUBMIT ON BEHALF OF
      THE COPYRIGHT OWNER. FOR THE PURPOSES OF THIS DEFINITION, “SUBMITTED”
      MEANS ANY FORM OF ELECTRONIC, VERBAL, OR WRITTEN COMMUNICATION SENT
      TO THE LICENSOR OR ITS REPRESENTATIVES, INCLUDING BUT NOT LIMITED TO
      COMMUNICATION ON ELECTRONIC MAILING LISTS, SOURCE CODE CONTROL SYSTEMS,
      AND ISSUE TRACKING SYSTEMS THAT ARE MANAGED BY, OR ON BEHALF OF, THE
      LICENSOR FOR THE PURPOSE OF DISCUSSING AND IMPROVING THE WORK, BUT
      EXCLUDING COMMUNICATION THAT IS CONSPICUOUSLY MARKED OR OTHERWISE
      DESIGNATED IN WRITING BY THE COPYRIGHT OWNER AS “NOT A CONTRIBUTION.”

      “CONTRIBUTOR” SHALL MEAN LICENSOR AND ANY INDIVIDUAL OR LEGAL ENTITY
      ON BEHALF OF WHOM A CONTRIBUTION HAS BEEN RECEIVED BY LICENSOR AND
      SUBSEQUENTLY INCORPORATED WITHIN THE WORK.

   2. GRANT OF COPYRIGHT LICENSE. SUBJECT TO THE TERMS AND CONDITIONS OF
      THIS LICENSE, EACH CONTRIBUTOR HEREBY GRANTS TO YOU A PERPETUAL,
      WORLDWIDE, NON-EXCLUSIVE, NO-CHARGE, ROYALTY-FREE, IRREVOCABLE
      COPYRIGHT LICENSE TO REPRODUCE, PREPARE DERIVATIVE WORKS OF,
      PUBLICLY DISPLAY, PUBLICLY PERFORM, SUBLICENSE, AND DISTRIBUTE THE
      WORK AND SUCH DERIVATIVE WORKS IN SOURCE OR OBJECT FORM.

   3. GRANT OF PATENT LICENSE. SUBJECT TO THE TERMS AND CONDITIONS OF
      THIS LICENSE, EACH CONTRIBUTOR HEREBY GRANTS TO YOU A PERPETUAL,
      WORLDWIDE, NON-EXCLUSIVE, NO-CHARGE, ROYALTY-FREE, IRREVOCABLE
      (EXCEPT AS STATED IN THIS SECTION) PATENT LICENSE TO MAKE, HAVE MADE,
      USE, OFFER TO SELL, SELL, IMPORT, AND OTHERWISE TRANSFER THE WORK,
      WHERE SUCH LICENSE APPLIES ONLY TO THOSE PATENT CLAIMS LICENSABLE
      BY SUCH CONTRIBUTOR THAT ARE NECESSARILY INFRINGED BY THEIR
      CONTRIBUTION(S) ALONE OR BY COMBINATION OF THEIR CONTRIBUTION(S)
      WITH THE WORK TO WHICH SUCH CONTRIBUTION(S) WAS SUBMITTED. IF YOU
      INSTITUTE PATENT LITIGATION AGAINST ANY ENTITY (INCLUDING A
      CROSS-CLAIM OR COUNTERCLAIM IN A LAWSUIT) ALLEGING THAT THE WORK
      OR A CONTRIBUTION INCORPORATED WITHIN THE WORK CONSTITUTES DIRECT
      OR CONTRIBUTORY PATENT INFRINGEMENT, THEN ANY PATENT LICENSES
      GRANTED TO YOU UNDER THIS LICENSE FOR THAT WORK SHALL TERMINATE
      AS OF THE DATE SUCH LITIGATION IS FILED.

   4. REDISTRIBUTION. YOU MAY REPRODUCE AND DISTRIBUTE COPIES OF THE
      WORK OR DERIVATIVE WORKS THEREOF IN ANY MEDIUM, WITH OR WITHOUT
      MODIFICATIONS, AND IN SOURCE OR OBJECT FORM, PROVIDED THAT YOU
      MEET THE FOLLOWING CONDITIONS:

      (A) YOU MUST GIVE ANY OTHER RECIPIENTS OF THE WORK OR
          DERIVATIVE WORKS A COPY OF THIS LICENSE; AND

      (B) YOU MUST CAUSE ANY MODIFIED FILES TO CARRY PROMINENT NOTICES
          STATING THAT YOU CHANGED THE FILES; AND

      (C) YOU MUST RETAIN, IN THE SOURCE FORM OF ANY DERIVATIVE WORKS
          THAT YOU DISTRIBUTE, ALL COPYRIGHT, PATENT, TRADEMARK, AND
          ATTRIBUTION NOTICES FROM THE SOURCE FORM OF THE WORK,
          EXCLUDING THOSE NOTICES THAT DO NOT PERTAIN TO ANY PART OF
          THE DERIVATIVE WORKS; AND

      (D) IF THE WORK INCLUDES A “NOTICE” TEXT FILE AS PART OF ITS
          DISTRIBUTION, THEN ANY DERIVATIVE WORKS THAT YOU DISTRIBUTE MUST
          INCLUDE A READABLE COPY OF THE ATTRIBUTION NOTICES CONTAINED
          WITHIN SUCH NOTICE FILE, EXCLUDING THOSE NOTICES THAT DO NOT
          PERTAIN TO ANY PART OF THE DERIVATIVE WORKS, IN AT LEAST ONE
          OF THE FOLLOWING PLACES: WITHIN A NOTICE TEXT FILE DISTRIBUTED
          AS PART OF THE DERIVATIVE WORKS; WITHIN THE SOURCE FORM OR
          DOCUMENTATION, IF PROVIDED ALONG WITH THE DERIVATIVE WORKS; OR,
          WITHIN A DISPLAY GENERATED BY THE DERIVATIVE WORKS, IF AND
          WHEREVER SUCH THIRD-PARTY NOTICES NORMALLY APPEAR. THE CONTENTS
          OF THE NOTICE FILE ARE FOR INFORMATIONAL PURPOSES ONLY AND
          DO NOT MODIFY THE LICENSE. YOU MAY ADD YOUR OWN ATTRIBUTION
          NOTICES WITHIN DERIVATIVE WORKS THAT YOU DISTRIBUTE, ALONGSIDE
          OR AS AN ADDENDUM TO THE NOTICE TEXT FROM THE WORK, PROVIDED
          THAT SUCH ADDITIONAL ATTRIBUTION NOTICES CANNOT BE CONSTRUED
          AS MODIFYING THE LICENSE.

      YOU MAY ADD YOUR OWN COPYRIGHT STATEMENT TO YOUR MODIFICATIONS AND
      MAY PROVIDE ADDITIONAL OR DIFFERENT LICENSE TERMS AND CONDITIONS
      FOR USE, REPRODUCTION, OR DISTRIBUTION OF YOUR MODIFICATIONS, OR
      FOR ANY SUCH DERIVATIVE WORKS AS A WHOLE, PROVIDED YOUR USE,
      REPRODUCTION, AND DISTRIBUTION OF THE WORK OTHERWISE COMPLIES WITH
      THE CONDITIONS STATED IN THIS LICENSE.

   5. SUBMISSION OF CONTRIBUTIONS. UNLESS YOU EXPLICITLY STATE OTHERWISE,
      ANY CONTRIBUTION INTENTIONALLY SUBMITTED FOR INCLUSION IN THE WORK
      BY YOU TO THE LICENSOR SHALL BE UNDER THE TERMS AND CONDITIONS OF
      THIS LICENSE, WITHOUT ANY ADDITIONAL TERMS OR CONDITIONS.
      NOTWITHSTANDING THE ABOVE, NOTHING HEREIN SHALL SUPERSEDE OR MODIFY
      THE TERMS OF ANY SEPARATE LICENSE AGREEMENT YOU MAY HAVE EXECUTED
      WITH LICENSOR REGARDING SUCH CONTRIBUTIONS.

   6. TRADEMARKS. THIS LICENSE DOES NOT GRANT PERMISSION TO USE THE TRADE
      NAMES, TRADEMARKS, SERVICE MARKS, OR PRODUCT NAMES OF THE LICENSOR,
      EXCEPT AS REQUIRED FOR REASONABLE AND CUSTOMARY USE IN DESCRIBING THE
      ORIGIN OF THE WORK AND REPRODUCING THE CONTENT OF THE NOTICE FILE.

   7. DISCLAIMER OF WARRANTY. UNLESS REQUIRED BY APPLICABLE LAW OR
      AGREED TO IN WRITING, LICENSOR PROVIDES THE WORK (AND EACH
      CONTRIBUTOR PROVIDES ITS CONTRIBUTIONS) ON AN “AS IS” BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, EITHER EXPRESS OR
      IMPLIED, INCLUDING, WITHOUT LIMITATION, ANY WARRANTIES OR CONDITIONS
      OF TITLE, NON-INFRINGEMENT, MERCHANTABILITY, OR FITNESS FOR A
      PARTICULAR PURPOSE. YOU ARE SOLELY RESPONSIBLE FOR DETERMINING THE
      APPROPRIATENESS OF USING OR REDISTRIBUTING THE WORK AND ASSUME ANY
      RISKS ASSOCIATED WITH YOUR EXERCISE OF PERMISSIONS UNDER THIS LICENSE.

   8. LIMITATION OF LIABILITY. IN NO EVENT AND UNDER NO LEGAL THEORY,
      WHETHER IN TORT (INCLUDING NEGLIGENCE), CONTRACT, OR OTHERWISE,
      UNLESS REQUIRED BY APPLICABLE LAW (SUCH AS DELIBERATE AND GROSSLY
      NEGLIGENT ACTS) OR AGREED TO IN WRITING, SHALL ANY CONTRIBUTOR BE
      LIABLE TO YOU FOR DAMAGES, INCLUDING ANY DIRECT, INDIRECT, SPECIAL,
      INCIDENTAL, OR CONSEQUENTIAL DAMAGES OF ANY CHARACTER ARISING AS A
      RESULT OF THIS LICENSE OR OUT OF THE USE OR INABILITY TO USE THE
      WORK (INCLUDING BUT NOT LIMITED TO DAMAGES FOR LOSS OF GOODWILL,
      WORK STOPPAGE, COMPUTER FAILURE OR MALFUNCTION, OR ANY AND ALL
      OTHER COMMERCIAL DAMAGES OR LOSSES), EVEN IF SUCH CONTRIBUTOR
      HAS BEEN ADVISED OF THE POSSIBILITY OF SUCH DAMAGES.

   9. ACCEPTING WARRANTY OR ADDITIONAL LIABILITY. WHILE REDISTRIBUTING
      THE WORK OR DERIVATIVE WORKS THEREOF, YOU MAY CHOOSE TO OFFER,
      AND CHARGE A FEE FOR, ACCEPTANCE OF SUPPORT, WARRANTY, INDEMNITY,
      OR OTHER LIABILITY OBLIGATIONS AND/OR RIGHTS CONSISTENT WITH THIS
      LICENSE. HOWEVER, IN ACCEPTING SUCH OBLIGATIONS, YOU MAY ACT ONLY
      ON YOUR OWN BEHALF AND ON YOUR SOLE RESPONSIBILITY, NOT ON BEHALF
      OF ANY OTHER CONTRIBUTOR, AND ONLY IF YOU AGREE TO INDEMNIFY,
      DEFEND, AND HOLD EACH CONTRIBUTOR HARMLESS FOR ANY LIABILITY
      INCURRED BY, OR CLAIMS ASSERTED AGAINST, SUCH CONTRIBUTOR BY REASON
      OF YOUR ACCEPTING ANY SUCH WARRANTY OR ADDITIONAL LIABILITY.

   END OF TERMS AND CONDITIONS

   APPENDIX: HOW TO APPLY THE APACHE LICENSE TO YOUR WORK.

      TO APPLY THE APACHE LICENSE TO YOUR WORK, ATTACH THE FOLLOWING
      BOILERPLATE NOTICE, WITH THE FIELDS ENCLOSED BY BRACKETS “[]”
      REPLACED WITH YOUR OWN IDENTIFYING INFORMATION. (DON'T INCLUDE
      THE BRACKETS!)  THE TEXT SHOULD BE ENCLOSED IN THE APPROPRIATE
      COMMENT SYNTAX FOR THE FILE FORMAT. WE ALSO RECOMMEND THAT A
      FILE OR CLASS NAME AND DESCRIPTION OF PURPOSE BE INCLUDED ON THE
      SAME “PRINTED PAGE” AS THE COPYRIGHT NOTICE FOR EASIER
      IDENTIFICATION WITHIN THIRD-PARTY ARCHIVES.

   COPYRIGHT [YYYY] [NAME OF COPYRIGHT OWNER]

   LICENSED UNDER THE APACHE LICENSE, VERSION 2.0 (THE “LICENSE”);
   YOU MAY NOT USE THIS FILE EXCEPT IN COMPLIANCE WITH THE LICENSE.
   YOU MAY OBTAIN A COPY OF THE LICENSE AT

       http://www.apache.org/licenses/LICENSE-2.0

   UNLESS REQUIRED BY APPLICABLE LAW OR AGREED TO IN WRITING, SOFTWARE
   DISTRIBUTED UNDER THE LICENSE IS DISTRIBUTED ON AN “AS IS” BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, EITHER EXPRESS OR IMPLIED.
   SEE THE LICENSE FOR THE SPECIFIC LANGUAGE GOVERNING PERMISSIONS AND
   LIMITATIONS UNDER THE LICENSE.
-/

/- Fixed -/
section
namespace Cube1035.Balance

variable {B : Type} [Fintype B] [Nonempty B] {δ M η : ℝ}

theorem exists_balanced (H : (B → ℝ) → B → ℝ) (hM : 1 < M)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/1000) (hη : 4*η ≤ δ/4)
    (hc : ContinuousOn H {μ | Admissible δ M μ})
    (hl : ∀ μ, Admissible δ M μ → 2*(1-η) ≤ ∑ b, H μ b)
    (hu : ∀ μ, Admissible δ M μ → ∀ b, H μ b ≤ (1+η) * (uniform B + μ b)) :
    ∃ μ : B → ℝ, Admissible δ M μ ∧
      ∃ bad : Finset B, (bad.card : ℝ) ≤ Fintype.card B / (M-1) ∧
        ∀ b ∉ bad, (1.5-δ/4)*uniform B + 0.5*μ b ≤ H μ b := by
  obtain ⟨μ,hμ,hfix⟩ := OAI.GeneralMahler.compact_fixedpoint _
    (compact_admissible B δ M) (convex_admissible B δ M)
    ⟨_, uniform_admissible B hδ hM⟩ _ (continuousOn_balance M hc)
    (balance_mapsTo H hM hδ hδ' hη hl hu)
  exact ⟨μ,hμ, fixed_marginal hM hδ'
    (sum_loss_le hμ hδ' hη (hl μ hμ) (hu μ hμ)) hfix⟩

/-- Rescale the two-coordinate marginal by the number of even roles. -/
theorem choose_distribution (H : (B → ℝ) → B → ℝ) (hM : 1 < M)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/1000) (hη : 4*η ≤ δ/4)
    (hc : ContinuousOn H {μ | Admissible δ M μ})
    (hl : ∀ μ, Admissible δ M μ → 2*(1-η) ≤ ∑ b, H μ b)
    (hu : ∀ μ, Admissible δ M μ → ∀ b, H μ b ≤ (1+η) * (uniform B + μ b)) :
    ∃ μ : B → ℝ, Admissible δ M μ ∧
      (∀ c, 999/1000 ≤ (Fintype.card B : ℝ) * μ c) ∧
      ∃ bad : Finset B, (bad.card : ℝ) ≤ Fintype.card B / (M-1) ∧
        ∀ b ∉ bad, 149/100 + Fintype.card B * μ b / 2 ≤ Fintype.card B * H μ b := by
  obtain ⟨μ,hμ,bad,hbad,hb⟩ := exists_balanced H hM hδ hδ' hη hc hl hu
  have hN : 0 < (Fintype.card B : ℝ) := by positivity
  have he : (Fintype.card B : ℝ) * uniform B = 1 := by
    rw [uniform, ← mul_div_assoc, mul_one, div_self hN.ne']
  refine ⟨μ,hμ,?_,bad,hbad,?_⟩
  · intro c
    have hx := mul_le_mul_of_nonneg_left (hμ.2 c).1 hN.le
    rw [mul_left_comm,he] at hx
    linarith
  · intro b h
    have hx := mul_le_mul_of_nonneg_left (hb b h) hN.le
    rw [mul_add, mul_left_comm,he] at hx
    linarith

end Cube1035.Balance
end

/- Choice -/
section
namespace Cube1035
open Balance Finset

variable {B : Type} [Fintype B] [Nonempty B] {δ M η : ℝ}

/-- E stores the sum over all even roles, without division by their number. -/
noncomputable def marginal (E : B → B → ℝ) (b : B) : ℝ :=
  (∑ c, (E b c + E c b)) / Fintype.card B

theorem choose_of_pairs (E : (B → ℝ) → B → B → ℝ) (hM : 1 < M)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/1000) (hη : 4*η ≤ δ/4)
    (hc : ∀ b c, ContinuousOn (fun μ => E μ b c) {μ | Admissible δ M μ})
    (hl : ∀ μ, Admissible δ M μ → Fintype.card B * (1-η) ≤ ∑ b, ∑ c, E μ b c)
    (hu : ∀ μ, Admissible δ M μ → ∀ b c, E μ b c ≤ (1+η) * μ c) :
    ∃ μ : B → ℝ, Admissible δ M μ ∧
      (∀ c, 999/1000 ≤ (Fintype.card B : ℝ) * μ c) ∧
      ∃ bad : Finset B, (bad.card : ℝ) ≤ Fintype.card B / (M-1) ∧
        ∀ b ∉ bad, 149/100 + Fintype.card B * μ b / 2 ≤ ∑ c, (E μ b c + E μ c b) := by
  have hN : 0 < (Fintype.card B : ℝ) := by positivity
  let H := fun μ => marginal (E μ)
  have hc' : ContinuousOn H {μ | Admissible δ M μ} := by
    refine continuousOn_pi.mpr fun b => ?_
    exact (continuousOn_finsetSum univ (fun c _ => (hc b c).add (hc c b))).div_const _
  have hl' (μ : B → ℝ) (h : Admissible δ M μ) :
      2*(1-η) ≤ ∑ b, H μ b := by
    unfold H marginal
    rw [← sum_div,le_div_iff₀ hN]
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun b c => E μ c b)]
    linarith [hl μ h]
  have hu' (μ : B → ℝ) (h : Admissible δ M μ) (b) :
      H μ b ≤ (1+η) * (uniform B + μ b) := by
    unfold H marginal uniform
    rw [div_le_iff₀ hN, mul_assoc, add_mul _ (μ b), div_mul_cancel₀ _ hN.ne']
    have hbc := sum_le_sum (s := univ) fun c _ => add_le_add (hu μ h b c) (hu μ h c b)
    rw [sum_add_distrib (f := fun c => (1+η)*μ c), ←mul_sum,h.1,sum_const,card_univ,
      nsmul_eq_mul] at hbc
    linarith
  obtain ⟨μ,hμ,hfloor,bad,hbad,hb⟩ := choose_distribution H hM hδ hδ' hη hc' hl' hu'
  refine ⟨μ,hμ,hfloor,bad,hbad,fun b h => ?_⟩
  have h' := hb b h
  unfold H marginal at h'
  rwa [mul_div_cancel₀ _ hN.ne'] at h'

end Cube1035
end

