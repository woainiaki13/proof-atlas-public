import Conjectures.Erdos.P1035.Sampling

/- Information -/
section
/-!
The information comparison for (24), §5 of the spanning hypercube proof.
The likelihood ratio of the posterior to its prior gives a test function
for the relative entropy of each observation law.  This works unchanged
for observations of zero mass, where the posterior is defined to be zero.
-/

namespace Cube1035.Information
open Finset

variable {X A Y : Type} [Fintype X] [Fintype A] [DecidableEq A]

noncomputable def KL [Fintype Y] (p q : Y → ℝ) : ℝ := ∑ y, p y * Real.log (p y / q y)

noncomputable def uniform (A : Type) [Fintype A] (_ : A) : ℝ :=
  1 / (Fintype.card A : ℝ)

noncomputable def m (w : X → ℝ) (p : X → Y → ℝ) (y : Y) : ℝ :=
  ∑ x, w x * p x y

noncomputable def posterior (w : X → ℝ) (f : X → A) (p : X → Y → ℝ) (y : Y) (a : A) : ℝ :=
  (∑ x, if f x = a then w x * p x y else 0) / m w p y

theorem test_lower {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (ht : 0 ≤ t)
    (h : 0 < a → 0 < t) :
    a * Real.log t + a - b * t ≤ a * Real.log (a / b) := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using mul_nonneg hb.le ht
  have h' := Cap.rel_lower ha.le (mul_pos hb (h ha))
  rw [Real.log_div ha.ne' (mul_pos hb (h ha)).ne', Real.log_mul hb.ne' (h ha).ne'] at h'
  rw [Real.log_div ha.ne' hb.ne']
  linarith

theorem push_test (w : X → ℝ) (f : X → A) (g : A → ℝ) :
    (∑ a, (∑ x, if f x = a then w x else 0) * g a) = ∑ x, w x * g (f x) := by
  simp_rw [sum_mul]
  rw [sum_comm]
  simp

variable (w : X → ℝ) (f : X → A) (p : X → Y → ℝ)

theorem m_one [Fintype Y] (hw1 : ∑ x, w x = 1) (hp1 : ∀ x, ∑ y, p x y = 1) :
    ∑ y, m w p y = 1 := by
  unfold m
  rw [sum_comm]
  simp_rw [← mul_sum, hp1, mul_one, hw1]

theorem posterior_sum (y : Y) : ∑ a, posterior w f p y a = m w p y / m w p y := by
  unfold posterior
  rw [← sum_div, sum_comm]
  simp [m]

theorem posterior_le_one (y : Y) : (∑ a, posterior w f p y a) ≤ 1 := by
  rw [posterior_sum]
  by_cases h : m w p y = 0
  · simp [h]
  exact (div_self h).le

variable (hw : ∀ x, 0 ≤ w x) (hp : ∀ x y, 0 ≤ p x y)

include hw hp in
theorem m_pos {x : X} {y : Y} (hx : 0 < w x) (hy : 0 < p x y) :
    0 < m w p y :=
  (mul_pos hx hy).trans_le (single_le_sum (fun z _ => mul_nonneg (hw z) (hp z y))
    (mem_univ x))

include hw hp in
omit [Fintype A] in
theorem posterior_nonneg (y : Y) (a : A) : 0 ≤ posterior w f p y a :=
  div_nonneg (sum_nonneg fun x _ => ite_nonneg (mul_nonneg (hw x) (hp x y)) le_rfl)
    (sum_nonneg fun x _ => mul_nonneg (hw x) (hp x y))

include hw hp in
omit [Fintype A] in
theorem posterior_pos {x : X} {y : Y} (hx : 0 < w x) (hy : 0 < p x y) :
    0 < posterior w f p y (f x) := by
  refine div_pos ?_ (m_pos w p hw hp hx hy)
  apply lt_of_lt_of_le _ (single_le_sum (fun z _ =>
    ite_nonneg (mul_nonneg (hw z) (hp z y)) le_rfl) (mem_univ x))
  simpa using mul_pos hx hy

include hw hp in
theorem posterior_test (y : Y) (g : A → ℝ) :
    m w p y * (∑ a, posterior w f p y a * g a) =
      ∑ x, w x * p x y * g (f x) := by
  by_cases h : m w p y = 0
  · rw [h, zero_mul]
    symm
    refine sum_eq_zero fun x _ => ?_
    have hz : w x * p x y = 0 := le_antisymm
      ((single_le_sum (fun z _ => mul_nonneg (hw z) (hp z y)) (mem_univ x)).trans_eq h)
      (mul_nonneg (hw x) (hp x y))
    rw [hz, zero_mul]
  rw [← push_test (fun x => w x * p x y) f g, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, posterior, mul_div_cancel₀ _ h]

include hw hp in
theorem observation_bound (u : A → ℝ) (hu : ∀ a, 0 < u a)
    (hf : ∀ a, (∑ x, if f x = a then w x else 0) = u a)
    (y : Y) {b : ℝ} (hb : 0 < b) :
    m w p y * KL (posterior w f p y) u + m w p y - b ≤
      ∑ x, w x * (p x y * Real.log (p x y / b)) := by
  let t := fun a => posterior w f p y a / u a
  have ht (a : A) : 0 ≤ t a := div_nonneg (posterior_nonneg w f p hw hp y a) (hu a).le
  have test (x : X) : w x * p x y * Real.log (t (f x)) + w x * p x y -
      b * (w x * t (f x)) ≤ w x * (p x y * Real.log (p x y / b)) := by
    rcases (hw x).eq_or_lt with hx | hx
    · simp [← hx]
    have h := test_lower (hp x y) hb (ht (f x))
      (fun hy => div_pos (posterior_pos w f p hw hp hx hy) (hu (f x)))
    linarith only [mul_le_mul_of_nonneg_left h hx.le]
  have total : ∑ x, w x * t (f x) ≤ 1 := by
    rw [← push_test w f t]
    simp_rw [hf, t, mul_div_cancel₀ _ (hu _).ne']
    exact posterior_le_one w f p y
  have s := sum_le_sum (s := univ) fun x _ => test x
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum,
    ← posterior_test w f p hw hp y (fun a => Real.log (t a))] at s
  exact (sub_le_sub_left (show b * (∑ x, w x * t (f x)) ≤ b from
    mul_le_of_le_one_right hb.le total) _).trans s

variable [Fintype Y]

include hw hp in
theorem posterior_KL (u : A → ℝ) (q : Y → ℝ)
    (hw1 : ∑ x, w x = 1) (hp1 : ∀ x, ∑ y, p x y = 1)
    (hu : ∀ a, 0 < u a) (hq : ∀ y, 0 < q y) (hq1 : ∑ y, q y = 1)
    (hf : ∀ a, (∑ x, if f x = a then w x else 0) = u a) :
    (∑ y, m w p y * KL (posterior w f p y) u) ≤ ∑ x, w x * KL (p x) q := by
  have s := sum_le_sum (s := univ) fun y _ => observation_bound w f p hw hp u hu hf y (hq y)
  rw [sum_sub_distrib, sum_add_distrib, m_one w p hw1 hp1, hq1, add_sub_cancel_right,
    sum_comm (f := fun y x => w x * (p x y * Real.log (p x y / q y)))] at s
  simp_rw [← mul_sum] at s
  exact s

include hw hp in
theorem posterior_uniform_KL [Nonempty A] (q : Y → ℝ)
    (hw1 : ∑ x, w x = 1) (hp1 : ∀ x, ∑ y, p x y = 1)
    (hq : ∀ y, 0 < q y) (hq1 : ∑ y, q y = 1)
    (hf : ∀ a, (∑ x, if f x = a then w x else 0) = uniform A a) :
    (∑ y, m w p y * KL (posterior w f p y) (uniform A)) ≤ ∑ x, w x * KL (p x) q :=
  posterior_KL w f p hw hp (uniform A) q hw1 hp1 (fun _ => by unfold uniform; positivity)
    hq hq1 hf


/-- In (24), the cost at a fixed tuple x is the sum of log inverse
normalizing constants over all the active triples in the test. -/
theorem KL_of_domination (r q : Y → ℝ) (hr : ∀ y, 0 ≤ r y) (hr1 : ∑ y, r y = 1)
    (hq : ∀ y, 0 < q y) {C : ℝ} (h : ∀ y, r y ≤ Real.exp C * q y) :
    KL r q ≤ C := by
  calc
    _ ≤ ∑ y, r y * C := by
      refine sum_le_sum fun y _ => ?_
      rcases (hr y).eq_or_lt with hy | hy
      · simp [← hy]
      refine mul_le_mul_of_nonneg_left ?_ hy.le
      exact (Real.log_le_iff_le_exp (div_pos hy (hq y))).mpr ((div_le_iff₀ (hq y)).mpr (h y))
    _ = C := by rw [← sum_mul, hr1, one_mul]

include hw hp in
theorem posterior_cost [Nonempty A] (q : Y → ℝ)
    (hw1 : ∑ x, w x = 1) (hp1 : ∀ x, ∑ y, p x y = 1)
    (hq : ∀ y, 0 < q y) (hq1 : ∑ y, q y = 1)
    (hf : ∀ a, (∑ x, if f x = a then w x else 0) = uniform A a)
    (C : X → ℝ) (h : ∀ x y, p x y ≤ Real.exp (C x) * q y) :
    (∑ y, m w p y * KL (posterior w f p y) (uniform A)) ≤ ∑ x, w x * C x :=
  (posterior_uniform_KL w f p hw hp q hw1 hp1 hq hq1 hf).trans
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (KL_of_domination (p x) q (hp x) (hp1 x) hq (h x)) (hw x))

end Cube1035.Information
end

/- LogMix -/
section
namespace Cube1035.Information
open Finset Real
variable {I X Y : Type} [Fintype I]

/-- Weighted log-sum with an upper bound for the hidden mass. -/
theorem log_mix (w p : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i)
    {u t C : ℝ} (hu : 0 < u) (ht : 0 < t) (h : ∑ i, w i ≤ exp C * u) :
    let a := ∑ i, w i * p i
    a * log (a / (t*u)) ≤ a * C + ∑ i, w i * (p i * log (p i / t)) := by
  intro a
  have ha : 0 ≤ a := sum_nonneg fun i _ => mul_nonneg (hw i) (hp i)
  rcases ha.eq_or_lt with he|ha
  · rw [←he,zero_mul,zero_mul,zero_add]
    apply le_of_eq
    symm
    apply sum_eq_zero
    intro i hi
    have hm : w i * p i ≤ a := single_le_sum (f := fun j => w j*p j)
      (fun j _ => mul_nonneg (hw j) (hp j)) hi
    rw [←mul_assoc, le_antisymm (hm.trans he.ge) (mul_nonneg (hw i) (hp i)),zero_mul]
  let z := a/(t*u)/exp C
  have hz : 0 < z := by unfold z; positivity
  have he : log z = log (a/(t*u)) - C := by
    unfold z
    rw [log_div (by positivity) (exp_pos C).ne',log_exp]
  have hs := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (test_lower (hp i) ht hz.le (fun _ => hz)) (hw i)
  simp only [mul_sub,mul_add,←mul_assoc,sum_sub_distrib,sum_add_distrib,←sum_mul] at hs
  have h1 : (∑ i, w i)*t*z ≤ a := calc
    _ ≤ exp C*u*t*z := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h ht.le) hz.le
    _ = a := by unfold z; field_simp
  change a*log z+a-(∑ i, w i)*t*z ≤ ∑ i, w i*p i*log (p i/t) at hs
  rw [he,mul_sub] at hs
  simp only [←mul_assoc]
  linarith only [hs,h1]

variable [Fintype X] [Fintype Y]

/-- Compare observations against a fixed reference, paying separately
for the marginal law of the list and for each conditional observation. -/
theorem marginal_KL (w : X → I → ℝ) (p : I → Y → ℝ)
    (hw : ∀ x i, 0 ≤ w x i) (hp : ∀ i y, 0 ≤ p i y) (hp1 : ∀ i, ∑ y, p i y = 1)
    (u : X → ℝ) (t : Y → ℝ) (hu : ∀ x, 0 < u x) (ht : ∀ y, 0 < t y)
    {C : ℝ} (hc : 0 ≤ C) (hh : ∀ x, ∑ i, w x i ≤ exp C*u x)
    (hs : ∑ i, ∑ x, w x i ≤ 1) :
    (∑ y, ∑ x, m (w x) p y * log (m (w x) p y / (t y * u x))) ≤
      C + ∑ i, (∑ x, w x i) * KL (p i) t := by
  apply le_trans (sum_le_sum fun y _ => sum_le_sum fun x _ =>
    log_mix (w x) (fun i => p i y) (hw x) (fun i => hp i y) (hu x) (ht y) (hh x))
  simp only [sum_add_distrib]
  apply add_le_add
  · simp_rw [←sum_mul]
    rw [sum_comm]
    have hf (x) : ∑ y, ∑ i, w x i * p i y = ∑ i, w x i := by
      rw [sum_comm]
      simp only [←mul_sum,hp1,mul_one]
    simp_rw [hf]
    rw [sum_comm]
    exact mul_le_of_le_one_left hc hs
  · apply le_of_eq
    simp_rw [sum_comm (s := (univ : Finset X)) (t := (univ : Finset I))]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [←sum_mul,←mul_sum,KL]

end Cube1035.Information
end

/- ProductKL -/
section
/-! Relative entropy for product laws and an optional draw, §5 (24). -/

namespace Cube1035.Information
open Finset Rows Draw Real

variable {I B : Type} [Fintype I] [DecidableEq I] [Fintype B]

theorem product_test (P : I → B → ℝ) (hP : ∀ i, ∑ b, P i b = 1)
    (i : I) (f : B → ℝ) :
    (∑ x, product P x * f (x i)) = ∑ b, P i b * f b := by
  let R := fun (j : I) b => P j b * (if j = i then f b else 1)
  have h (x : I → B) : product P x * f (x i) = ∏ j, R j (x j) := by
    simp only [R, product, prod_mul_distrib]
    simp
  simp_rw [h]
  rw [← Fintype.prod_sum (κ := fun _ : I => B) R, prod_eq_single i]
  · simp [R]
  · intro j _ hji
    simp [R,hji,hP]
  · simp

/-- Additivity, allowing zeros in every marginal of P. -/
theorem KL_product (P Q : I → B → ℝ) (hP : ∀ i, ∑ b, P i b = 1)
    (hQ : ∀ i b, 0 < Q i b) :
    KL (product P) (product Q) = ∑ i, KL (P i) (Q i) := by
  have ht (x : I → B) :
      product P x * log (product P x / product Q x) =
        ∑ i, product P x * log (P i (x i) / Q i (x i)) := by
    rw [← mul_sum]
    by_cases hx : product P x = 0
    · rw [hx, zero_mul, zero_mul]
    have hn (i : I) (hi : i ∈ univ) : P i (x i) / Q i (x i) ≠ 0 :=
      div_ne_zero (prod_ne_zero_iff.mp hx i hi) (hQ i _).ne'
    rw [product, product, ← prod_div_distrib, log_prod hn]
  unfold KL
  simp_rw [ht]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => product_test P hP i (fun b => log (P i b / Q i b))

theorem KL_optional (P Q : B → ℝ) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    KL (optional p P) (optional p Q) = p * KL P Q := by
  rw [KL, Fintype.sum_option, KL, mul_sum]
  simp only [Draw.optional, div_self (sub_pos.mpr hp').ne', log_one, mul_zero, zero_add,
    mul_div_mul_left _ _ hp.ne', mul_assoc]

end Cube1035.Information
end

/- ObservedKL -/
section
namespace Cube1035.Model.Input
open Finset Draw Levels Rows Balance Real Likelihood
noncomputable section
open scoped Classical
variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14)
variable (μ : Right n → ℝ) (v : Right n) (j : Level n) (α : Tu n (k+1))

def cost := (Aux.ξ H.R ((H.scheme hl).entries (v.val,key v.val,j) α) μ)⁻¹ - 1

theorem cost_nonneg (hμ : μ ∈ ArrayLaw.domain n) : 0 ≤ H.cost hl μ v j α := by
  obtain ⟨hA,hB⟩ := H.both
  let f := (H.scheme hl).entries (v.val,key v.val,j) α
  have hm (b) := (ArrayLaw.positive μ hμ b).le
  have he : Aux.ξ H.R f μ ≤ 1 :=
    (mul_le_of_le_one_left (sub_nonneg.mpr (Aux.loss_le H.R f hm hμ.1))
      (sub_le_self 1 (Aux.loss_nonneg H.R f (fun _ => (uniform_pos _).le)))).trans
      (sub_le_self _ (Aux.loss_nonneg H.R f hm))
  exact sub_nonneg.mpr ((one_le_inv₀ (((H.scheme hl).eq4 _ hμ).1 α).1).mpr he)

theorem list_cost (hμ : μ ∈ ArrayLaw.domain n) (x : ListAt j) :
    (∑ b, H.restricted hl α v j μ x b) ≤
      exp ((q n j.val:ℝ) * H.cost hl μ v j α) * ∏ i, base μ (x i) := by
  obtain ⟨hA,hB⟩ := H.both
  let f := (H.scheme hl).entries (v.val,key v.val,j) α
  have hξ := (((H.scheme hl).eq4 (v.val,key v.val,j) hμ).1 α).1
  have h (a : Right n × Right n) :
      0 ≤ pair H.R f μ a ∧ pair H.R f μ a ≤ exp (H.cost hl μ v j α) * base μ a := by
    refine ⟨pair_nonneg _ _ _ (fun b => (ArrayLaw.positive μ hμ b).le) hξ a, ?_⟩
    have hb : 0 ≤ base μ a := div_nonneg (ArrayLaw.positive μ hμ _).le (by positivity)
    have hr : raw H.R f μ a ≤ base μ a := by
      unfold raw
      split
      · exact le_rfl
      · exact hb
    rw [pair,div_eq_inv_mul]
    apply le_trans (mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hξ.le))
    apply mul_le_mul_of_nonneg_right _ hb
    unfold cost
    have ht := add_one_le_exp ((Aux.ξ H.R f μ)⁻¹ - 1)
    rw [sub_add_cancel] at ht
    exact ht
  apply (H.list_law hl α v j hμ x).trans
  apply le_trans (prod_le_prod₀ (s := univ) (fun i _ => (h (x i)).1) (fun i _ => (h (x i)).2))
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,exp_nat_mul]

theorem sum_restricted (b : Outcomes n) :
    ∑ x, H.restricted hl α v j μ x b =
      if H.event (α,b) v j then product ((H.scheme hl).draw μ α) b else 0 := by
  by_cases he : H.event (α,b) v j
  · simp only [restricted,he,true_and,ite_true,sum_ite_eq,ite_eq_left (mem_univ _)]
  · simp [restricted,he]

theorem sum_restricted_le (hμ : μ ∈ ArrayLaw.domain n) :
    ∑ b, ∑ x, H.restricted hl α v j μ x b ≤ 1 := by
  obtain ⟨hA,hB⟩ := H.both
  refine le_trans (sum_le_sum fun b _ => ?_) (product_sum ((H.scheme hl).sum_draw hμ α)).le
  rw [H.sum_restricted hl μ v j α b]
  split
  · exact le_rfl
  · exact product_nonneg ((H.scheme hl).draw_nonneg hμ α) b

def info (u : Left n) (z : Ω n (k+1)) :=
  Information.KL (H.r hl (t n) z μ u) (Information.uniform (Left n))

theorem term_KL (hμ : μ ∈ ArrayLaw.domain n) (z : Ω n (k+1)) :
    Information.KL (H.term hl μ v z) (fun _ => ref (Left n) n) =
      ∑ i, H.info hl μ (order v i).val z := by
  have hA := H.both.1
  let Q : Fin n → Left n → ℝ := fun _ => Information.uniform (Left n)
  have hQ (y : Reading n) : product Q y = ref (Left n) n := by
    simp [Q,product,Information.uniform,ref]
  rw [← funext hQ]
  exact Information.KL_product (fun i => H.r hl (t n) z μ (order v i).val) Q
    (fun i => (H.r_law hl H.t_pos z hμ _).2.1)
    (fun _ _ => uniform_pos (Left n))

def entropy :=
  ∑ y, ∑ x : ListAt j, (H.infer hl α v j (t n) y).J μ x *
    log ((H.infer hl α v j (t n) y).J μ x / (ref (Left n) n * ∏ i, base μ (x i)))

theorem entropy_bound (hμ : μ ∈ ArrayLaw.domain n) :
    H.entropy hl μ v j α ≤ (q n j.val:ℝ) * H.cost hl μ v j α +
      ∑ b, product ((H.scheme hl).draw μ α) b *
        (if H.event (α,b) v j then ∑ i, H.info hl μ (order v i).val (α,b) else 0) := by
  obtain ⟨hA,hB⟩ := H.both
  let p := fun b => H.term hl μ v (α,b)
  have hp (b y) : 0 ≤ p b y := prod_nonneg fun i _ =>
    (H.r_law hl H.t_pos (α,b) hμ (order v i).val).1 (y i)
  have hp1 (b) : ∑ y, p b y = 1 := product_sum
    (P := fun i => H.r hl (t n) (α,b) μ (order v i).val)
    (fun i => (H.r_law hl H.t_pos (α,b) hμ _).2.1)
  refine le_trans (Information.marginal_KL (H.restricted hl α v j μ) p
    (H.restricted_nonneg hl α v j hμ) hp hp1 (fun x => ∏ i, base μ (x i))
    (fun _ => ref (Left n) n)
    (fun _ => prod_pos fun _ _ => div_pos (ArrayLaw.positive μ hμ _) (by positivity))
    (fun _ => by unfold ref; positivity)
    (mul_nonneg (Nat.cast_nonneg _) (H.cost_nonneg hl μ v j α hμ))
    (H.list_cost hl μ v j α hμ) (H.sum_restricted_le hl μ v j α hμ)) ?_
  refine add_le_add le_rfl (sum_le_sum fun b _ => ?_)
  unfold p
  rw [H.sum_restricted hl μ v j α b,H.term_KL hl μ v hμ (α,b)]
  split <;> simp

end
end Cube1035.Model.Input
end

/- Change -/
section
namespace Cube1035.Model.Input
open Finset Draw Levels Rows Balance Real
open scoped Classical
noncomputable section

variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14) {μ : Right n → ℝ}

theorem tiny_change (hk : 10^14 ≤ k+1) (hμ : μ ∈ ArrayLaw.domain n) :
    0 ≤ t n * (∑ a, H.Δ hl μ a) ∧ t n * (∑ a, H.Δ hl μ a) ≤ 1/(n:ℝ)^30 := by
  have hA := H.both.1
  have hd : 4 ≤ (n:ℝ) := by exact_mod_cast (show 4 ≤ n from le_trans (by decide) H.hn)
  have hs := H.sum_delta_le hl μ hμ (H.bad_left_zero hl hk hμ)
  exact ⟨mul_nonneg H.t_pos.le (sum_nonneg fun a _ => H.delta_nonneg hl μ hμ a),
    (mul_le_mul_of_nonneg_left hs H.t_pos.le).trans
      (Transport.parameters hd (by positivity) H.t_pos H.t_le).2.2.1⟩

include H in
theorem dimension_log : 0 ≤ log (Fintype.card (Left n):ℝ) ∧
    log (Fintype.card (Left n):ℝ) ≤ n := by
  have hA := H.both.1
  have hn : 0 < n := by have := H.hn; omega
  have hh : (Fintype.card (Left n):ℝ) ≤ (2:ℝ)^n := by
    rw [balanced hn]
    exact_mod_cast (show Fintype.card (Right n) ≤ 2^n by have := twice_right hn; omega)
  have hN : 1 ≤ (Fintype.card (Left n):ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨log_nonneg hN,(log_le_log (by positivity) hh).trans ?_⟩
  rw [log_pow]
  exact mul_le_of_le_one_right (by positivity)
    (by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])

include H in
theorem dim_small : (n:ℝ) * (1/(n:ℝ)^30) ≤ 1/10^150 := by
  have hd : 1000000 ≤ (n:ℝ) := by exact_mod_cast H.hn
  have hp : 0 < (n:ℝ) := by linarith
  have he : (10:ℝ)^150 ≤ (n:ℝ)^29 := le_trans
    (by norm_num : (10:ℝ)^150 ≤ 1000000^29) (pow_le_pow_left₀ (by norm_num) hd _)
  field_simp
  linarith only [he]

def rawInfo {μ : Right n → ℝ} (u : Left n) (j : Level n) (z : Ω n (k+1)) :=
  Information.KL ((H.inspect hl u j).row μ z) (Information.uniform (Left n))

theorem rawInfo_nonneg (hμ : μ ∈ ArrayLaw.domain n) (u : Left n) (j : Level n)
    (z : Ω n (k+1)) : 0 ≤ H.rawInfo hl (μ := μ) u j z := by
  obtain ⟨hA,hB⟩ := H.both
  have hw := (H.inspect hl u j).weights z.1 hμ (observed u j z)
  by_cases hs : (Panel.compatible H.R (observed u j z)).Nonempty
  · have hs' : ∑ a, (H.inspect hl u j).row μ z a = 1 := hw.sum_one hs
    apply le_trans _ (sum_le_sum (s := univ) fun a _ =>
      Cap.rel_lower ((H.inspect hl u j).row_nonneg hμ z a) (uniform_pos (Left n)))
    rw [sum_sub_distrib,hs',sum_uniform,sub_self]
  · have he (a) : (H.inspect hl u j).row μ z a = 0 :=
      hw.posterior_zero (fun h => hs ⟨a,h⟩)
    simp [rawInfo,Information.KL,he]

def levelOne (n : ℕ) : Level n := ⟨min 1 (J n),Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem pointwise_cost (hk : 10^14 ≤ k+1) (hμ : μ ∈ ArrayLaw.domain n)
    (v : Right n) (u : Left n) (hu : u ∈ neigh v) (z : Ω n (k+1)) :
    (if H.event z v 0 then H.info hl μ u z else 0) ≤
      H.rawInfo hl (μ := μ) u 0 z + H.rawInfo hl (μ := μ) u (levelOne n) z + 1/10^150 := by
  have h0 := H.rawInfo_nonneg hl hμ u 0 z
  have h1 := H.rawInfo_nonneg hl hμ u (levelOne n) z
  split
  next he =>
    have hA := H.both.1
    have hr := H.r_law hl H.t_pos z hμ u
    have ht := H.tiny_change hl hk hμ
    have hf : H.info hl μ u z ≤
        Information.KL (H.p hl z μ u) (Information.uniform (Left n)) +
          (t n * ∑ a, H.Δ hl μ a) * log (Fintype.card (Left n):ℝ) :=
      EntropyMix.kl_dom _ _ rfl (H.p_nonneg hl z hμ u) (H.p_sum hl z hμ u)
        hr.1 hr.2.1 ht.1 hr.2.2
    refine hf.trans (add_le_add ?_ ?_)
    · have hle : H.ht z u.val ≤ 1 := by
        have hh : H.ht z u.val ≤ H.ht z v.val + Height.ham u.val v.val :=
          Height.height_le_add _ _ _ _
        have hv : H.ht z v.val = 0 := he.1
        have ha : Height.ham u.val v.val = 1 := mem_neigh.mp hu
        omega
      by_cases hz : H.ht z u.val = 0
      · rw [H.p_eq hl z (j := 0) hz]
        exact le_add_of_nonneg_right h1
      · have hj : H.ht z u.val = (levelOne n).val := by
          have hj' := he.2 u hu
          change _ = min 1 (J n)
          omega
        rw [H.p_eq hl z hj]
        exact le_add_of_nonneg_left h0
    · rw [mul_comm]
      exact (mul_le_mul H.dimension_log.2 ht.2 ht.1 (by positivity)).trans H.dim_small
  next => positivity

end
end Cube1035.Model.Input
end

/- Lost -/
section
namespace Cube1035.Model.Input
open Finset Draw Levels Rows Balance Real Likelihood
noncomputable section
open scoped Classical
variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14)
variable (μ : Right n → ℝ) (v : Right n) (j : Level n) (α : Tu n (k+1))

theorem mass_sum (hμ : μ ∈ ArrayLaw.domain n) :
    ∑ y, H.jointMass hl μ v j α y ≤ 1 := by
  change (∑ y, ∑ x : ListAt j, joint (H.restricted hl α v j μ) (H.readingLaw hl α v j (t n) μ) y x) ≤ 1
  rw [sum_comm]
  have he (x : ListAt j) : ∑ y, joint (H.restricted hl α v j μ) (H.readingLaw hl α v j (t n) μ) y x =
      ∑ b, H.restricted hl α v j μ x b := by
    exact sum_joint _ (H.readingLaw hl α v j (t n) μ) (fun _ b _ i =>
      (H.r_law hl H.t_pos (α,b) hμ (order v i).val).2.1) x
  simp_rw [he]
  rw [sum_comm]
  exact H.sum_restricted_le hl μ v j α hμ

def totalWeight (μ : Right n → ℝ) (o : Observation (Right n)) : ℝ :=
  ∑ w : Right n × Right n, o.weight n μ w.1 w.2

def kept :=
  ∑ y, H.jointMass hl μ v j α y *
    totalWeight μ ((H.infer hl α v j (t n) y).obs μ)

def full :=
  ∑ y, H.jointMass hl μ v j α y

theorem integrated (hμ : μ ∈ ArrayLaw.domain n) :
    (H.full hl μ v j α - H.kept hl μ v j α) * ((q n j.val:ℝ) * (0.0001*n)) ≤
      H.entropy hl μ v j α + 1 + (q n j.val:ℝ) := by
  obtain ⟨hA,hB⟩ := H.both
  have hd : 0 < n := by have := H.hn; omega
  have hM : 1 < exp (0.0001*(n:ℝ)) := one_lt_exp_iff.mpr (by positivity)
  have hT (y : Reading n) : 0 < ref (Left n) n := by unfold ref; positivity
  have hT1 : ∑ _y : Reading n, ref (Left n) n = 1 := by
    rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,ref,
      mul_inv_cancel₀ (by positivity)]
  have h := Cap.integrated_loss
    (fun (y : Reading n) (x : ListAt j) => joint (H.restricted hl α v j μ) (H.readingLaw hl α v j (t n) μ) y x)
    (H.jointMass hl μ v j α) (fun _ => ref (Left n) n) (base μ)
    (q_pos (by have := H.hn; omega) j.val) hT hT1 hM
    (H.infer_nonneg hl α v j H.t_pos hμ) (fun _ => rfl) (H.mass_sum hl μ v j α hμ)
    (fun _ => div_pos (ArrayLaw.positive μ hμ _) (by positivity)) (base_sum μ hμ.1)
  rw [log_exp] at h
  exact h

theorem kept_bounds (hμ : μ ∈ ArrayLaw.domain n) (y : Reading n) :
    0 ≤ totalWeight μ ((H.infer hl α v j (t n) y).obs μ) ∧
    totalWeight μ ((H.infer hl α v j (t n) y).obs μ) ≤ 1 := by
  have h := Cap.observation_law
    (fun x : ListAt j => joint (H.restricted hl α v j μ) (H.readingLaw hl α v j (t n) μ) y x) (base μ)
    (m := H.jointMass hl μ v j α y) (M := exp (0.0001*n))
    (q_pos (by have := H.hn; omega) j.val) (exp_pos _).le
    (H.infer_nonneg hl α v j H.t_pos hμ y) rfl
    (fun b => div_nonneg (ArrayLaw.positive μ hμ _).le (by positivity))
    (A := fun _ => True) (fun _ _ _ => trivial)
  exact ⟨sum_nonneg fun b _ => (h.2 b).1, h.1⟩

theorem value_bounds (hμ : μ ∈ ArrayLaw.domain n) (z : Ω n (k+1)) (x : Left n → Left n) :
    0 ≤ totalWeight μ ((H.L hl).data μ z v x) ∧
    totalWeight μ ((H.L hl).data μ z v x) ≤ 1 := by
  change 0 ≤ totalWeight μ ((H.decoder hl z v (readAt v x)).obs μ) ∧
    totalWeight μ ((H.decoder hl z v (readAt v x)).obs μ) ≤ 1
  unfold decoder
  split
  · exact H.kept_bounds hl μ v _ _ hμ _
  · simp [totalWeight,empty_weight μ hμ]

end
end Cube1035.Model.Input
end

/- Full -/
section
namespace Cube1035.Model.Input
open Finset Draw Levels Rows Balance Real Likelihood Height
noncomputable section
open scoped Classical
variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14)
variable (μ : Right n → ℝ) (v : Right n)

theorem full_event (hμ : μ ∈ ArrayLaw.domain n) :
    (∑ α, uniform (Tu n (k+1)) * H.full hl μ v 0 α) =
      mass ((H.scheme hl).w μ) (fun z => H.event z v 0) := by
  have he := H.integrate hl μ v 0 hμ (fun _ _ => 1)
  simp only [mul_one] at he
  refine he.symm.trans (sum_congr rfl fun z _ => ?_)
  have hs := product_sum fun u => (H.r_law hl H.t_pos z hμ u).2.1
  by_cases h : H.event z v 0 <;> simp only [h,ite_true,ite_false,mul_one,mul_zero,
    sum_const_zero,hs]

theorem full_lower (hk : 10^14 ≤ k+1) (hμ : μ ∈ ArrayLaw.domain n) :
    1-1/10^102 ≤ ∑ α, uniform (Tu n (k+1)) * H.full hl μ v 0 α := by
  let support : Option (Fin n) → Cube1035.Word n :=
    fun a => a.elim v.val (fun i => (order v i).val.val)
  let bad' := fun i (z : Ω n (k+1)) => 1 ≤ H.ht z (support i)
  have hc (z : Ω n (k+1)) (he : ¬H.event z v 0) :
      ∃ i ∈ univ, bad' i z := by
    by_contra! h
    apply he
    constructor
    · have hh : ¬1 ≤ H.ht z v.val := h none (mem_univ _)
      exact (Nat.eq_zero_of_not_pos hh)
    · intro u hu
      have hh := h (some ((order v).symm ⟨u,hu⟩)) (mem_univ _)
      simp only [bad',support,Option.elim_some,Equiv.apply_symm_apply] at hh
      omega
  have hp := (H.probability_law hl).1 μ hμ
  have hn : 1000000 ≤ (n:ℝ) := by exact_mod_cast H.hn
  have h1 : 1 ≤ (n:ℝ) := by linarith
  have hn' : 0 < (n:ℝ) := by linarith
  have hbad : mass ((H.scheme hl).w μ) (fun z => ¬H.event z v 0) ≤ 1/10^102 := by
    apply le_trans (mass_cover _ hp.1 _ _ bad' hc)
    apply le_trans (sum_le_sum fun i _ => H.tail hl hk hμ (support i) 1 (by decide))
    rw [sum_const,card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one]
    have he : exp (-0.02*(q n (1-1):ℝ)) ≤ 1/(n:ℝ)^30 := by
      calc
        _ ≤ exp (-((30:ℕ)*log (n:ℝ))) := by
          apply exp_le_exp.mpr
          norm_num
          linarith only [q_lower n,log_nonneg h1]
        _ = _ := by rw [exp_neg,exp_nat_mul,exp_log hn',one_div]
    apply le_trans (mul_le_mul (show (n:ℝ)+1 ≤ 2*n by linarith) he (exp_pos _).le
      (by positivity))
    rw [mul_assoc]
    linarith only [H.dim_small]
  have hsum : mass ((H.scheme hl).w μ) (fun z => H.event z v 0) +
      mass ((H.scheme hl).w μ) (fun z => ¬H.event z v 0) = 1 := by
    unfold mass
    rw [←sum_add_distrib]
    refine Eq.trans (sum_congr rfl fun z _ => ?_) hp.2
    by_cases h : H.event z v 0 <;> simp [h]
  rw [H.full_event hl μ v hμ]
  linarith only [hsum,hbad]

end
end Cube1035.Model.Input
end

/- Value -/
section
namespace Cube1035.Model.Input
open Finset Draw Levels Rows Balance Real Likelihood
noncomputable section
open scoped Classical
variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14)
variable (μ : Right n → ℝ) (v : Right n)

def payoff (z : Ω n (k+1)) (x : Left n → Left n) :=
  totalWeight μ ((H.L hl).data μ z v x)

private lemma commute {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (w : A → ℝ) (p : A → B → ℝ) (f : A → B → C → ℝ) :
    (∑ a, w a * ∑ b, p a b * ∑ c, f a b c) =
    ∑ c, ∑ a, w a * ∑ b, p a b * f a b c := by
  rw [sum_comm (s := (univ : Finset C))]
  refine sum_congr rfl fun a _ => ?_
  rw [←mul_sum,sum_comm (s := (univ : Finset C))]
  simp only [mul_sum]

theorem sum_payoff (p : Ω n (k+1) → Mat n) :
    (∑ z, (H.scheme hl).w μ z * ∑ x, product (p z) x * H.payoff hl μ v z x) =
      ∑ b, ∑ c, (H.L hl).cell μ p v b c := by
  let F := fun w : Right n × Right n => (H.L hl).cell μ p v w.1 w.2
  refine Eq.trans ?_ (Fintype.sum_prod_type F)
  exact commute ((H.scheme hl).w μ) (fun z => product (p z))
    (fun z x (w : Right n × Right n) => ((H.L hl).data μ z v x).weight n μ w.1 w.2)

theorem pay_change (hk : 10^14 ≤ k+1) (hμ : μ ∈ ArrayLaw.domain n) (z : Ω n (k+1)) :
    (∑ x, product (H.r hl (t n) z μ) x * H.payoff hl μ v z x) ≤
      (∑ x, product (H.p hl z μ) x * H.payoff hl μ v z x) + 1/10^150 := by
  have ht := H.tiny_change hl hk hμ
  have hr (u) := H.r_law hl H.t_pos z hμ u
  have hs : Reads (neigh v) (H.payoff hl μ v z) := by
    intro x y he
    unfold payoff
    rw [H.localData hl z μ v x y he]
  have hb := EntropyMix.expectation_local (H.p hl z μ) (H.r hl (t n) z μ)
    (H.payoff hl μ v z) (H.p_nonneg hl z hμ) (H.p_sum hl z hμ) (fun u => (hr u).2.1)
    ht.1 (fun u => (hr u).2.2) (H.value_bounds hl μ v hμ z) (neigh v) hs
  rw [add_comm,←sub_le_iff_le_add]
  rw [card_neigh] at hb
  exact (le_abs_self _).trans (hb.trans ((mul_le_mul_of_nonneg_left ht.2
    (Nat.cast_nonneg n)).trans H.dim_small))

theorem kept_to_pay (hμ : μ ∈ ArrayLaw.domain n) :
    (∑ α, uniform (Tu n (k+1)) * H.kept hl μ v 0 α) ≤
    ∑ z, (H.scheme hl).w μ z * ∑ x, product (H.r hl (t n) z μ) x * H.payoff hl μ v z x := by
  let F := fun α y => totalWeight μ ((H.infer hl α v 0 (t n) y).obs μ)
  refine le_trans (H.integrate hl μ v 0 hμ F).symm.le ?_
  refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left ?_ (product_nonneg
      (fun u => (H.r_law hl H.t_pos z hμ u).1) x)) (((H.probability_law hl).1 μ hμ).1 z)
  split
  next he =>
    change _ ≤ totalWeight μ ((H.decoder hl z v (readAt v x)).obs μ)
    rw [H.decoder_eq hl v 0 _ z he]
  next => exact (H.value_bounds hl μ v hμ z x).1

theorem transfer_23 (hk : 10^14 ≤ k+1) (hμ : μ ∈ ArrayLaw.domain n) :
    (∑ α, uniform (Tu n (k+1)) * H.kept hl μ v 0 α) ≤
    (∑ b, ∑ c, (H.L hl).cell μ ((H.L hl).original μ) v b c) + 1/10^150 := by
  have hw := (H.probability_law hl).1 μ hμ
  refine (H.kept_to_pay hl μ v hμ).trans ?_
  apply le_trans (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (H.pay_change hl μ v hk hμ z) (hw.1 z))
  simp only [mul_add,sum_add_distrib]
  rw [←sum_mul,hw.2,one_mul,←H.sum_payoff hl μ v]
  exact le_rfl

end
end Cube1035.Model.Input
end

/- PanelKL -/
section
/-!
The posterior information bound (24), without any restriction on the active
count. The true observation law and the reference law share the same coins.
-/

namespace Cube1035
open Finset Balance Rows Real

namespace Bayes

variable {A Y : Type} [Fintype A] [Nonempty A] [DecidableEq A] [Fintype Y] {k : ℕ}

/-- The posterior of the first coordinate agrees with the posterior from the
tilt whenever the observation has nonzero mass. -/
theorem posterior_KL
    (L : (Fin (k+1) → A) → Y → ℝ) (c : Y → ℝ) (w : Y → (Fin (k+1) → A) → ℝ)
    (hn : ∀ x y, 0 ≤ L x y) (hr : ∀ x, ∑ y, L x y = 1)
    (hf : ∀ x y, L x y = c y * w y x)
    (Q : Y → ℝ) (hQ : ∀ y, 0 < Q y) (hQ1 : ∑ y, Q y = 1) :
    (∑ x, uniform (Fin (k+1) → A) * ∑ y, L x y *
      Information.KL (Posterior.posterior (w y)) (fun _ => uniform A)) ≤
      ∑ x, uniform (Fin (k+1) → A) * Information.KL (L x) Q := by
  let prior := fun _ : Fin (k+1) → A => uniform (Fin (k+1) → A)
  let f := fun x : Fin (k+1) → A => x 0
  have h := Information.posterior_uniform_KL prior f L
    (fun _ => (uniform_pos _).le) hn Q (sum_uniform _) hr hQ hQ1 (first_uniform k)
  refine le_trans (le_of_eq ?_) h
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_mul]
  change Information.m prior L y * _ = _
  by_cases hy : Information.m prior L y = 0
  · rw [hy, zero_mul, zero_mul]
  have he : Posterior.posterior (w y) = Information.posterior prior f L y := by
    funext a
    unfold Information.posterior
    rw [eq_div_iff hy, mul_comm]
    exact joint L c w hn hf y a
  rw [he]
  rfl

end Bayes

namespace Draw

variable {K I A B T : Type} {k : ℕ} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

omit [Fintype A] [Nonempty A] in
theorem pair_KL [Fintype I] (R : A → B → Prop) (f : I → A) (μ : B → ℝ)
    (hp : ∀ b, 0 < μ b) (hp1 : ∑ b, μ b = 1) (hξ : 0 < Aux.ξ R f μ) :
    Information.KL (pair R f μ) (base μ) ≤ (Aux.ξ R f μ)⁻¹ - 1 := by
  have hb (z) : 0 < base μ z := div_pos (hp _) (by positivity)
  refine le_trans (Information.KL_of_domination _ _
    (pair_nonneg R f μ (fun b => (hp b).le) hξ) (sum_pair R f μ hp1 hξ) hb ?_)
      (log_le_sub_one_of_pos (inv_pos.mpr hξ))
  intro z
  rw [exp_log (inv_pos.mpr hξ), pair, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hξ.le)
  unfold raw
  split
  · exact le_rfl
  · exact (hb z).le

namespace Panel
variable {s : Scheme K I A B (k+1)} {g : K} (P : Panel s g T)
variable [Fintype K] [DecidableEq K] [Fintype T] [DecidableEq T]
variable (α : Tuples K A (k+1)) {M : ℝ} {μ : B → ℝ}

noncomputable def refRow (μ : B → ℝ) (j : T) :=
  optional (s.rate (P.loc j)) (base μ)

omit [Fintype K] [DecidableEq K] [Fintype T] [DecidableEq T] [Nonempty A] in
lemma refRow_pos (hμ : Admissible (1/10^40) M μ) (hr : ∀ i, 0 < s.rate i ∧ s.rate i < 1)
    (j : T) (z : Option (B × B)) : 0 < P.refRow μ j z := by
  cases z with
  | none => exact sub_pos.mpr (hr _).2
  | some b => exact mul_pos (hr _).1 (div_pos (Scheme.mu_pos hμ _) (by positivity))

theorem law_KL (hμ : Admissible (1/10^40) M μ) (hr : ∀ i, 0 < s.rate i ∧ s.rate i < 1)
    (x : Fin (k+1) → A) :
    Information.KL (P.law α μ x) (product (P.refRow μ)) ≤
      ∑ j, s.rate (P.loc j) *
        ((Aux.ξ s.R (s.entries (P.loc j) (Function.update α g x)) μ)⁻¹ - 1) := by
  let β := Function.update α g x
  change Information.KL (product (fun j => s.draw μ β (P.loc j))) _ ≤ _
  rw [Information.KL_product _ _ (fun j => s.sum_draw hμ β (P.loc j)) (P.refRow_pos hμ hr)]
  refine sum_le_sum fun j _ => ?_
  unfold Scheme.draw refRow
  rw [Information.KL_optional _ _ (hr _).1 (hr _).2]
  exact mul_le_mul_of_nonneg_left
    (pair_KL _ _ _ (Scheme.mu_pos hμ) hμ.1 ((s.eq4 (P.loc j) hμ).1 β).1) (hr _).1.le

theorem posterior_KL [DecidableEq A] (hμ : Admissible (1/10^40) M μ)
    (hr : ∀ i, 0 < s.rate i ∧ s.rate i < 1) :
    (∑ x, uniform (Fin (k+1) → A) * ∑ y, P.law α μ x y *
      Information.KL (Posterior.posterior (P.tilt α μ y)) (fun _ => uniform A)) ≤
      ∑ x : Fin (k+1) → A, uniform (Fin (k+1) → A) *
        ∑ j, s.rate (P.loc j) *
          ((Aux.ξ s.R (s.entries (P.loc j) (Function.update α g x)) μ)⁻¹ - 1) := by
  have hq : ∀ y, 0 < product (P.refRow μ) y :=
    fun y => prod_pos fun j _ => P.refRow_pos hμ hr j (y j)
  have hq1 : ∑ y, product (P.refRow μ) y = 1 :=
    product_sum (fun j => sum_optional _ (base_sum μ hμ.1))
  refine (Bayes.posterior_KL _ _ _ (P.law_nonneg α hμ) (P.law_sum α hμ)
    (P.factorization α μ) _ hq hq1).trans ?_
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (P.law_KL α hμ hr x) (uniform_pos _).le

end Panel
end Draw
end Cube1035
end

/- Eq24 -/
section
/-! The full joint-law information estimate of §5 (24). -/

namespace Cube1035.Draw.Panel
open Finset Balance Rows Posterior

variable {K I A B : Type} {k : ℕ} [Fintype A] [Fintype B] [DecidableEq K]
variable {s : Scheme K I A B (k+1)} {g : K} {S : Finset I} (P : Panel s g (↥S))
variable [Fintype K] [Fintype I] [DecidableEq I] [DecidableEq A] [DecidableEq B]
variable [Nonempty A] [Nonempty B] {M : ℝ} {μ : B → ℝ}

omit [Fintype I] [DecidableEq I] [DecidableEq A] [DecidableEq B] in
theorem cost_average (s : Scheme K I A B (k+1)) (hμ : Admissible (1/10^40) M μ)
    (S : Finset I) :
    (∑ β, uniform (Tuples K A (k+1)) *
      ∑ i ∈ S, s.rate i * ((Aux.ξ s.R (s.entries i β) μ)⁻¹ - 1)) ≤
      (∑ i ∈ S, s.rate i) * (1/10^180) := by
  simp_rw [mul_sum]
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun i _ => ?_
  simp_rw [mul_left_comm (uniform _) (s.rate i)]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (s.eq4 i hμ).2 (s.prob i).1

theorem row_KL (hμ : Admissible (1/10^40) M μ) (hl : ∀ i, P.loc i = i.val)
    (hr : ∀ i, 0 < s.rate i ∧ s.rate i < 1) :
    (∑ z, s.w μ z * Information.KL (P.row μ z) (Information.uniform A)) ≤
      (∑ i ∈ S, s.rate i) * (1/10^180) := by
  let F (β : Tuples K A (k+1)) :=
    ∑ v, product (s.draw μ β) v *
      Information.KL (P.row μ (β,v)) (Information.uniform A)
  let C (β : Tuples K A (k+1)) :=
    ∑ i ∈ S, s.rate i * ((Aux.ξ s.R (s.entries i β) μ)⁻¹ - 1)
  have hF (β : Tuples K A (k+1)) (x) :
      F (Function.update β g x) =
      ∑ y, P.law β μ x y *
        Information.KL (posterior (P.tilt β μ y)) (Information.uniform A) := by
    unfold F row
    simp_rw [P.tilt_update]
    rw [projected_sum (s.sum_draw hμ _) S
      (fun y => Information.KL (posterior (P.tilt β μ y)) (Information.uniform A))]
    simp only [law, product, hl]
  have hC : (∑ β, uniform (Tuples K A (k+1)) * C β) ≤ (∑ i ∈ S, s.rate i) * (1/10^180) :=
    cost_average s hμ S
  rw [Fintype.sum_prod_type]
  simp only [Scheme.w, mul_assoc, ← mul_sum]
  rw [mul_sum]
  change (∑ β, uniform (Tuples K A (k+1)) * F β) ≤ _
  refine le_trans ?_ hC
  rw [resample g F, resample g C]
  refine sum_le_sum fun β _ => mul_le_mul_of_nonneg_left ?_ (uniform_pos _).le
  simp_rw [hF]
  refine (P.posterior_KL β hμ hr).trans_eq ?_
  refine sum_congr rfl fun x _ => congrArg (fun z => uniform (Fin (k+1) → A) * z) ?_
  let f := fun i => s.rate i * ((Aux.ξ s.R (s.entries i (Function.update β g x)) μ)⁻¹ - 1)
  change (∑ i, f (P.loc i)) = ∑ i ∈ S, f i
  exact (sum_congr rfl fun i _ => congrArg f (hl i)).trans (sum_attach S f)

end Cube1035.Draw.Panel

namespace Cube1035.Model
open Finset Draw Levels Rows

variable {n k : ℕ}

theorem strict_probability (hn : 1000000 ≤ n) (i : Triple n) :
    0 < rate i ∧ rate i < 1 := by
  have hq := q_pos (show 2 ≤ n by omega) i.2.2.val
  have hu := (q_mono n (Nat.le_of_lt_succ i.2.2.isLt)).trans_lt (q_J_upper hn)
  have hb := Height.card_ball_lower i.1 (by omega)
  have hv : 0 < (Height.ball i.1 (n/1000)).card := by omega
  unfold rate
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
  exact_mod_cast (show 2 * q n i.2.2.val < (Height.ball i.1 (n/1000)).card by omega)

namespace Input

theorem eq24 (H : Input n) (hl : k+1 ≤ 10^14) {μ : Right n → ℝ}
    (hμ : μ ∈ ArrayLaw.domain n) (u : Left n) (j : Level n) :
    (∑ z, (H.scheme hl).w μ z *
      Information.KL ((H.inspect hl u j).row μ z) (Information.uniform (Left n))) ≤
      (10^8 * (q n j.val : ℝ)) * (1/10^180) := by
  obtain ⟨hA,hB⟩ := H.both
  have h := (H.inspect hl u j).row_KL hμ (fun _ => rfl) (strict_probability H.hn)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact (consult_rate H.hn u j).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

end Input
end Cube1035.Model
end

/- MeanCost -/
section
namespace Cube1035.Model.Input
open Finset Draw Levels Rows Balance Real
noncomputable section
open scoped Classical

variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14) {μ : Right n → ℝ}

theorem eq25 (hk : 10^14 ≤ k+1) (hμ : μ ∈ ArrayLaw.domain n)
    (v : Right n) (u : Left n) (hu : u ∈ neigh v) :
    (∑ z, (H.scheme hl).w μ z * (if H.event z v 0 then H.info hl μ u z else 0)) ≤
      (q n 0:ℝ) / 10^140 := by
  have hw := (H.probability_law hl).1 μ hμ
  apply le_trans (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (H.pointwise_cost hl hk hμ v u hu z) (hw.1 z))
  simp only [mul_add,sum_add_distrib]
  rw [←sum_mul,hw.2,one_mul]
  have h1 : 1 ≤ (q n 0:ℝ) := by
    exact_mod_cast (show 1 ≤ q n 0 from q_zero_pos (by have := H.hn; omega))
  have h2 : (q n (levelOne n).val : ℝ) ≤ 2 * (q n 0:ℝ) := by
    have h3 := q_mono n (show (levelOne n).val ≤ 1 from min_le_left _ _)
    rw [q_succ n 0] at h3
    exact_mod_cast h3
  refine le_trans (add_le_add (add_le_add (H.eq24 hl hμ u 0)
    (H.eq24 hl hμ u (levelOne n))) le_rfl) ?_
  change 10^8 * (q n 0:ℝ) * _ + _ + _ ≤ _
  linarith only [h1,h2]

theorem mean_cost (hk : 10^14 ≤ k+1) (hμ : μ ∈ ArrayLaw.domain n) (v : Right n) :
    (∑ α, uniform (Tu n (k+1)) * H.entropy hl μ v 0 α) ≤
      (q n 0 : ℝ) * n / 10^120 := by
  obtain ⟨hA,hB⟩ := H.both
  let s := H.scheme hl
  let j : Level n := 0
  let g := (v.val,key v.val,j)
  have hcost : (∑ α, uniform (Tu n (k+1)) * ((q n 0 : ℝ) * H.cost hl μ v 0 α))
      ≤ (q n 0:ℝ) * (1/10^180) := by
    simp_rw [mul_left_comm (uniform _) (q n 0:ℝ)]
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left ((s.eq4 g hμ).2) (by positivity)
  have hs :
      (∑ α, uniform (Tu n (k+1)) * ∑ b, product (s.draw μ α) b *
        (if H.event (α,b) v 0 then ∑ i, H.info hl μ (order v i).val (α,b) else 0)) ≤
      (n:ℝ) * ((q n 0:ℝ) / 10^140) := by
    have h := sum_le_sum (s := univ) fun i _ =>
      H.eq25 hl hk hμ v _ (order v i).property
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm,Fintype.sum_prod_type] at h
    refine le_trans (le_of_eq ?_) h
    refine sum_congr rfl fun α _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [←mul_sum]
    by_cases he : H.event (α,b) v 0
    · simp only [ite_eq_left he,Scheme.w,mul_assoc]
      rfl
    · simp [he]
  refine le_trans (sum_le_sum fun α _ => mul_le_mul_of_nonneg_left
    (H.entropy_bound hl μ v 0 α hμ) (uniform_pos _).le) ?_
  simp only [mul_add,sum_add_distrib]
  refine le_trans (add_le_add hcost hs) ?_
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from le_trans (by decide) H.hn)
  have hq := Nat.cast_nonneg (q n 0) (α := ℝ)
  linarith only [hq,mul_le_mul_of_nonneg_left hn hq]

end
end Cube1035.Model.Input
end

/- Lower -/
section
namespace Cube1035.Model.Input
open Finset Draw Levels Rows Balance Real Likelihood
noncomputable section

variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14)
variable (μ : Right n → ℝ) (v : Right n)

private lemma mean_transfer {I : Type} [Fintype I] [Nonempty I]
    (f g h : I → ℝ) (u c a : ℝ) (hi : ∀ i, (f i - g i) * u ≤ h i + 1 + c)
    (hh : ∑ i, uniform I * h i ≤ a) :
    ((∑ i, uniform I * f i) - ∑ i, uniform I * g i) * u ≤ a + 1 + c := by
  have hb := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hi i) (uniform_pos I).le
  simp only [←mul_assoc,mul_add,mul_sub,mul_one,sum_add_distrib,←sum_mul,
    sum_sub_distrib,sum_uniform,one_mul] at hb
  exact hb.trans (add_le_add (add_le_add hh le_rfl) le_rfl)

theorem mean_loss (hk : 10^14 ≤ k+1) (hμ : μ ∈ ArrayLaw.domain n) :
    ((∑ α, uniform (Tu n (k+1)) * H.full hl μ v 0 α) -
      ∑ α, uniform (Tu n (k+1)) * H.kept hl μ v 0 α) *
      ((q n 0 : ℝ) * (0.0001*n)) ≤ (q n 0 : ℝ) * n / 10^120 + 1 + q n 0 := by
  have hA := H.both.1
  exact mean_transfer (H.full hl μ v 0) (H.kept hl μ v 0) (H.entropy hl μ v 0)
    _ _ _ (fun α => H.integrated hl μ v 0 α hμ) (H.mean_cost hl hk hμ v)

theorem eq23 (hk : 10^14 ≤ k+1) (hμ : μ ∈ ArrayLaw.domain n)
    (hd : 10^108 ≤ n) :
    1-1/10^100 ≤ ∑ b, ∑ c, (H.L hl).cell μ ((H.L hl).original μ) v b c := by
  have hq : (1:ℝ) ≤ q n 0 := by
    exact_mod_cast (show 1 ≤ q n 0 from q_zero_pos (by have := H.hn; omega))
  have hn : (10:ℝ)^108 ≤ n := by exact_mod_cast hd
  have hqn := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (q n 0) (α := ℝ))
  have hnum : (q n 0:ℝ) * n / 10^120 + 1 + q n 0 ≤
      1/10^102 * ((q n 0:ℝ) * (0.0001*n)) := by
    linarith only [hqn,hq]
  have hn0 : 0 < (n:ℝ) := by linarith only [hn]
  have hq0 : 0 < (q n 0:ℝ) := by linarith only [hq]
  have hm := (mul_le_mul_iff_left₀
    (show 0 < (q n 0:ℝ)*(0.0001*n) by positivity)).mp
      ((H.mean_loss hl μ v hk hμ).trans hnum)
  linarith only [hm,H.full_lower hl μ v hk hμ,H.transfer_23 hl μ v hk hμ]

end
end Cube1035.Model.Input
end

/- Overlap -/
section
/-! Simultaneous membership of two prescribed labels in a level-zero row's
common neighborhood.  All bounds hold before averaging the hidden tuples. -/
namespace Cube1035.Draw.Scheme
open Finset Balance Rows Panel Real
open scoped Classical
noncomputable section

variable {K I A B : Type} {l : ℕ} [Fintype A] [Fintype B] [Nonempty B]
    (s : Scheme K I A B l) {μ : B → ℝ} {M : ℝ}

omit [Fintype A] in
private theorem exp_lower (r : ℝ) (h : 0 ≤ r ∧ r ≤ 1) :
    exp (-(r/10^34)) ≤ 1 - r/10^35 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp (r/10^34))
    (by linarith only [h.2] : 0 ≤ 1-r/10^35))
  linarith only [h.1, mul_le_mul_of_nonneg_left h.2 h.1]

private theorem remaining_pairs (hμ : Admissible (1/10^40) M μ) (a b : A) :
    (∑ w : B × B, if allows s.R a (some w) ∧ allows s.R b (some w)
      then 0 else base μ w) ≤ 1/10^36 := by
  let f : Bool → A := fun i => if i then b else a
  have he (w : B × B) : (if allows s.R a (some w) ∧ allows s.R b (some w)
      then 0 else base μ w) = base μ w - raw s.R f μ w := by
    have h : fits s.R f w ↔ allows s.R a (some w) ∧ allows s.R b (some w) := by
      simp [fits,f,allows,Bool.forall_bool]
    by_cases hf : fits s.R f w
    · simp only [ite_eq_left (h.mp hf),raw,hf,ite_true,sub_self]
    · simp only [ite_eq_right (mt h.mpr hf),raw,ite_eq_right hf,sub_zero]
  simp_rw [he]
  rw [sum_sub_distrib, base_sum μ hμ.1, sum_raw s.R f μ hμ.1, Aux.ξ]
  have hu := Aux.uniform_loss s.R f s.left
  rw [Fintype.card_bool,Nat.cast_two] at hu
  have hm := Aux.loss_le_uniform_add s.R f (by norm_num) hμ
  have hn := mul_nonneg (Aux.loss_nonneg s.R f (fun _ => (uniform_pos B).le))
    (Aux.loss_nonneg s.R f (fun c => (mu_pos hμ c).le))
  linarith only [hu,hm,hn]

variable [Nonempty A] [Fintype K] [DecidableEq K]

theorem allow_two (hμ : Admissible (1/10^40) M μ) (α : Tuples K A l) (a b : A) (i : I) :
    exp (-(s.rate i / 10^34)) ≤
      ∑ v, if allows s.R a v ∧ allows s.R b v then s.draw μ α i v else 0 := by
  have hmiss : (∑ v, if allows s.R a v ∧ allows s.R b v then 0 else s.draw μ α i v)
      ≤ s.rate i / 10^35 := by
    rw [Fintype.sum_option, ite_eq_left (show allows s.R a none ∧ allows s.R b none from
      ⟨trivial,trivial⟩),zero_add]
    calc
      _ ≤ 2*s.rate i * (∑ w : B × B, if allows s.R a (some w) ∧ allows s.R b (some w)
          then 0 else base μ w) := by
        rw [mul_sum]
        refine sum_le_sum fun w _ => ?_
        split
        · simp
        · rw [mul_assoc]
          exact s.draw_some_le i w hμ α
      _ ≤ 2*s.rate i * (1/10^36) := mul_le_mul_of_nonneg_left (s.remaining_pairs hμ a b)
        (mul_nonneg (by norm_num) (s.prob i).1)
      _ ≤ _ := by linarith only [(s.prob i).1]
  refine (exp_lower _ (s.prob i)).trans ?_
  refine le_trans (sub_le_sub_left hmiss 1) (le_of_eq ?_)
  rw [← s.sum_draw hμ α i, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  split <;> simp

variable [Fintype I] [DecidableEq I] [DecidableEq B] [DecidableEq A]

theorem allowed_product (hμ : Admissible (1/10^40) M μ) (α : Tuples K A l)
    (S : Finset I) (a b : A) :
    exp (-((∑ i ∈ S, s.rate i)/10^34)) ≤
      ∑ z : Obs I B with a ∈ compatible s.R (fun i : ↥S => z i.val) ∧
        b ∈ compatible s.R (fun i : ↥S => z i.val), product (s.draw μ α) z := by
  let f := fun j : ↥S => fun v => if allows s.R a v ∧ allows s.R b v
    then s.draw μ α j.val v else 0
  let G := fun y : Obs (↥S) B => if a ∈ compatible s.R y ∧ b ∈ compatible s.R y
    then (1:ℝ) else 0
  have he (y : Obs (↥S) B) :
      (∏ j : ↥S, s.draw μ α j.val (y j)) * G y = ∏ j, f j (y j) := by
    by_cases h : a ∈ compatible s.R y ∧ b ∈ compatible s.R y
    · simp only [G,ite_eq_left h,mul_one]
      exact prod_congr rfl fun j _ => (ite_eq_left
        (And.intro (mem_compatible.mp h.1 j) (mem_compatible.mp h.2 j))).symm
    · simp only [G,ite_eq_right h,mul_zero]
      have hn : ¬∀ j, allows s.R a (y j) ∧ allows s.R b (y j) := by
        simpa only [forall_and,←mem_compatible] using h
      obtain ⟨j,hj⟩ := not_forall.mp hn
      exact (prod_eq_zero (mem_univ j) (ite_eq_right hj)).symm
  have hm := projected_sum (s.sum_draw hμ α) S G
  simp_rw [he] at hm
  rw [← Fintype.prod_sum (κ := fun _ : ↥S => Option (B × B)) f] at hm
  simp only [G,mul_ite,mul_one,mul_zero,←sum_filter] at hm
  rw [hm,←sum_attach S s.rate,sum_div,←sum_neg_distrib,exp_sum]
  exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) (fun i _ => s.allow_two hμ α a b i.val)

theorem allowed_mass (hμ : Admissible (1/10^40) M μ) (S : Finset I) (a b : A) :
    exp (-((∑ i ∈ S, s.rate i)/10^34)) ≤
      ∑ z : Sample K I A B l with a ∈ compatible s.R (fun i : ↥S => z.2 i.val) ∧
        b ∈ compatible s.R (fun i : ↥S => z.2 i.val), s.w μ z := by
  have h := sum_le_sum (s := univ) fun α _ => mul_le_mul_of_nonneg_left
    (s.allowed_product hμ α S a b) (uniform_pos (Tuples K A l)).le
  rw [←sum_mul, sum_uniform, one_mul] at h
  rw [sum_filter,Fintype.sum_prod_type]
  simpa only [sum_filter,w,←mul_ite_zero,←mul_sum] using h

end
end Cube1035.Draw.Scheme

namespace Cube1035.Model.Input
open Finset Draw Levels Real Rows
noncomputable section

variable {n l : ℕ} (H : Input n)

def common (z : Ω n l) (a b : Left n) : Finset (Left n) :=
  univ.filter fun u => a ∈ Panel.compatible H.R (observed u 0 z) ∧
    b ∈ Panel.compatible H.R (observed u 0 z)

theorem overlap_prob (hl : l ≤ 10^14) {μ : Right n → ℝ} (hμ : μ ∈ ArrayLaw.domain n)
    (hlog : 10^5 ≤ log (n : ℝ)) (u a b : Left n) :
    3*(n:ℝ)^(-0.0001:ℝ) ≤
      ∑ z : Ω n l with a ∈ Panel.compatible H.R (observed u 0 z) ∧
        b ∈ Panel.compatible H.R (observed u 0 z), (H.scheme hl).w μ z := by
  obtain ⟨hA,hB⟩ := H.both
  refine le_trans ?_ ((H.scheme hl).allowed_mass hμ (consult u 0) a b)
  change 3*(n:ℝ)^(-0.0001:ℝ) ≤ exp (-((∑ i ∈ consult u 0,rate i)/10^34))
  have hn : 0 < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide) H.hn
  have hq : (q n 0 : ℝ) ≤ 2 * 10^6 * log (n : ℝ) := by
    have hl' : 0 ≤ log (n : ℝ) := by linarith only [hlog]
    rw [q_zero]
    exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith only [hlog])
  have hs : (∑ i ∈ consult u 0,rate i) ≤ 801*2000*7*(q n 0 : ℝ) :=
    consult_rate H.hn u 0
  rw [rpow_def_of_pos hn]
  refine (mul_le_mul_of_nonneg_right (show 3 ≤ exp 2 by linarith [add_one_le_exp 2])
    (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [hlog,hq,hs]

end
end Cube1035.Model.Input
end

/- Dependency -/
section
/-!
Concentration for a coloring into internally independent classes, §3 (10) of
https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1035-spanning-hypercube/proof.md
No independence between distinct color classes is required.
-/

namespace Cube1035.Dependency
open Finset Real Hoeffding

variable {Ω I K : Type} [Fintype Ω] [Fintype I] [Fintype K] {M t s : ℝ}

/-- The tangent inequality for exp at the mean of the class exponents. -/
theorem exp_sum_bound (y : K → ℝ) (x : ℝ) (h : ∑ k, y k = Fintype.card K * x) :
    Fintype.card K * exp x ≤ ∑ k, exp (y k) := by
  have he (k : K) : (y k - x + 1) * exp x ≤ exp (y k) := by
    refine (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos x).le).trans_eq ?_
    rw [← exp_add, sub_add_cancel]
  refine le_trans ?_ (sum_le_sum fun k _ => he k)
  rw [← sum_mul, sum_add_distrib, sum_sub_distrib, h]
  simp

variable [Nonempty K] (w : Ω → ℝ)

/-- Average the normalized exponentials after applying the pointwise bound. -/
theorem normalized (Y : K → Ω → ℝ) (Z : Ω → ℝ) (hw : ∀ o, 0 ≤ w o)
    (hY : ∀ k, ∑ o, w o * exp (Y k o) ≤ 1)
    (hZ : ∀ o, ∑ k, Y k o = Fintype.card K * Z o) :
    ∑ o, w o * exp (Z o) ≤ 1 := by
  have hK : 0 < (Fintype.card K : ℝ) := by positivity
  apply (mul_le_mul_iff_right₀ hK).mp
  rw [mul_sum]
  calc
    _ ≤ ∑ o, w o * ∑ k, exp (Y k o) := by
      refine sum_le_sum fun o _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (exp_sum_bound (fun k => Y k o) _ (hZ o)) (hw o)
    _ = ∑ k, ∑ o, w o * exp (Y k o) := by simp_rw [mul_sum]; rw [sum_comm]
    _ ≤ ∑ _k : K, (1 : ℝ) := sum_le_sum fun k _ => hY k
    _ = _ := by simp

variable [DecidableEq K] (X : I → Ω → ℝ) (c : I → K)

theorem sum_moment (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1)
    (hc : ∀ i, ∑ o, w o * X i o = 0) (hb : ∀ i o, |X i o| ≤ M)
    (hi : ∀ k, Independent w (fun i : {i // c i = k} => X i.val))
    (hs : 0 ≤ s) (hsM : Fintype.card K * s * M ≤ 1/2) :
    ∑ o, w o * exp (s * ∑ i, X i o) ≤
      exp (Fintype.card I * (2*(Fintype.card K*s*M)^2) / Fintype.card K) := by
  let D : ℝ := Fintype.card K
  let b := 2 * (D*s*M)^2
  let Y := fun k o => D*s * (∑ i : {i // c i = k}, X i.val o) -
      Fintype.card {i // c i = k} * b
  let Z := fun o => s * (∑ i, X i o) - Fintype.card I * b / D
  have hD : 0 < D := by unfold D; positivity
  have hcK : ∑ k, (Fintype.card {i // c i = k} : ℝ) = Fintype.card I := by
    simpa using Fintype.sum_fiberwise c (fun _ => (1 : ℝ))
  have hY (k : K) : ∑ o, w o * exp (Y k o) ≤ 1 := by
    simp only [Y, exp_sub, ← mul_div_assoc, ← sum_div]
    rw [div_le_iff₀ (exp_pos _), one_mul]
    exact Hoeffding.sum_moment w _ hw hw1 (fun i => hc i.val) (fun i => hb i.val)
      (hi k) (mul_nonneg hD.le hs) hsM
  have hZ (o : Ω) : ∑ k, Y k o = Fintype.card K * Z o := by
    unfold Y Z
    rw [sum_sub_distrib, ← mul_sum, ← sum_mul, hcK, Fintype.sum_fiberwise c (fun i => X i o)]
    change D*s * (∑ i, X i o) - Fintype.card I * b =
      D * (s * (∑ i, X i o) - Fintype.card I * b / D)
    field_simp
  have h := normalized w Y Z hw hY hZ
  simp only [Z, exp_sub, ← mul_div_assoc, ← sum_div] at h
  rw [div_le_iff₀ (exp_pos _), one_mul] at h
  exact h

theorem one_side (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1)
    (hc : ∀ i, ∑ o, w o * X i o = 0) (hb : ∀ i o, |X i o| ≤ M)
    (hi : ∀ k, Independent w (fun i : {i // c i = k} => X i.val))
    (ht : 0 < t) (htM : t ≤ M) :
    (∑ o ∈ univ.filter (fun o => (Fintype.card I : ℝ) * t ≤ ∑ i, X i o), w o)
      ≤ exp (-(Fintype.card I : ℝ)*t^2/(8*(Fintype.card K:ℝ)*M^2)) := by
  have hM : 0 < M := ht.trans_le htM
  have hD : 0 < (Fintype.card K : ℝ) := by positivity
  let s := t / (4*(Fintype.card K:ℝ)*M^2)
  have hs : 0 ≤ s := by unfold s; positivity
  have hsM : Fintype.card K*s*M ≤ 1/2 := by unfold s; field_simp; linarith
  refine (markov w (fun o => ∑ i, X i o) hw hs
    (sum_moment w X c hw hw1 hc hb hi hs hsM)).trans_eq ?_
  congr 1
  unfold s
  field_simp
  ring

theorem tail (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1)
    (hc : ∀ i, ∑ o, w o * X i o = 0) (hb : ∀ i o, |X i o| ≤ M)
    (hi : ∀ k, Independent w (fun i : {i // c i = k} => X i.val))
    (ht : 0 < t) (htM : t ≤ M) :
    (∑ o ∈ univ.filter (fun o => (Fintype.card I : ℝ) * t ≤ |∑ i, X i o|), w o)
      ≤ 2*exp (-(Fintype.card I : ℝ)*t^2/(8*(Fintype.card K:ℝ)*M^2)) := by
  let Y := fun i o => -X i o
  have hc' (i : I) : ∑ o, w o * Y i o = 0 := by simp [Y, sum_neg_distrib, hc i]
  have hb' (i : I) (o : Ω) : |Y i o| ≤ M := by simpa [Y] using hb i o
  have hi' (k : K) : Independent w (fun i : {i // c i = k} => Y i.val) :=
    fun g => hi k (fun i x => g i (-x))
  rw [two_mul]
  refine le_trans ?_ (add_le_add (one_side w X c hw hw1 hc hb hi ht htM)
    (one_side w Y c hw hw1 hc' hb' hi' ht htM))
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
    (hi : ∀ k, Independent w (fun i : {i // c i = k} => X i.val))
    (ht : 0 < t) (htM : t ≤ M) :
    (∑ o ∈ univ.filter (fun o => t ≤ |(∑ i, X i o) / Fintype.card I|), w o)
      ≤ 2*exp (-(Fintype.card I : ℝ)*t^2/(8*(Fintype.card K:ℝ)*M^2)) := by
  have hI : 0 < (Fintype.card I : ℝ) := by positivity
  simp_rw [abs_div, abs_of_pos hI, le_div_iff₀ hI, mul_comm t (Fintype.card I : ℝ)]
  exact tail w X c hw hw1 hc hb hi ht htM

/-- A version with individual means for blocks whose scores are in [0,M]. -/
theorem deviation (μ : I → ℝ) (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1)
    (hc : ∀ i, ∑ o, w o * X i o = μ i) (hb : ∀ i o, 0 ≤ X i o ∧ X i o ≤ M)
    (hi : ∀ k, Independent w (fun i : {i // c i = k} => X i.val))
    (ht : 0 < t) (htM : t ≤ M) :
    (∑ o ∈ univ.filter (fun o => (Fintype.card I : ℝ)*t ≤ |(∑ i, X i o) - ∑ i, μ i|), w o)
      ≤ 2*exp (-(Fintype.card I : ℝ)*t^2/(8*(Fintype.card K:ℝ)*M^2)) := by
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
  have hi' (k : K) : Independent w (fun i : {i // c i = k} => Y i.val) :=
    fun g => hi k (fun i x => g i (x-μ i))
  simpa only [Y, sum_sub_distrib] using tail w Y c hw hw1 hc' hb' hi' ht htM

end Cube1035.Dependency
end

/- Color -/
section
namespace Cube1035.Rows
open Finset
variable {I B A : Type} [DecidableEq I]

/-- Color the dependency graph by avoiding previously used neighbor colors.
The count includes the vertex itself. -/
theorem colors_on (V : Finset I) (touch : I → I → Prop) [DecidableRel touch]
    (hs : ∀ i j, touch i j → touch j i) (hr : ∀ i, touch i i)
    {D : ℕ} (hD : 0 < D)
    (hd : ∀ i ∈ V, (V.filter (touch i)).card ≤ D) :
    ∃ c : I → Fin D, ∀ i ∈ V, ∀ j ∈ V, i ≠ j → touch i j → c i ≠ c j := by
  induction V using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,hD⟩,by simp⟩
  | @insert v V hv ih =>
    obtain ⟨c,hc⟩ := ih fun i hi => le_trans
      (card_le_card (filter_subset_filter _ (subset_insert v V))) (hd i (mem_insert_of_mem hi))
    have hl : ((V.filter (touch v)).image c).card < Fintype.card (Fin D) := by
      have h := hd v (mem_insert_self ..)
      rw [filter_insert,ite_eq_left (hr v),card_insert_of_notMem
        (fun h => hv (mem_filter.mp h).1)] at h
      rw [Fintype.card_fin]
      exact lt_of_le_of_lt card_image_le h
    obtain ⟨a,ha⟩ : ∃ a : Fin D, a ∉ (V.filter (touch v)).image c := by
      by_contra! he
      have H : univ ⊆ (V.filter (touch v)).image c := fun a _ => he a
      rw [← card_univ] at hl
      exact hl.not_ge (card_le_card H)
    refine ⟨Function.update c v a, fun i hi j hj hne ht => ?_⟩
    rcases mem_insert.mp hi with hvi|hi' <;> rcases mem_insert.mp hj with hvj|hj'
    · exact (hne (hvi.trans hvj.symm)).elim
    · subst i
      rw [Function.update_self,Function.update_of_ne hne.symm]
      exact fun he => ha (he.symm ▸ mem_image_of_mem c (mem_filter.mpr ⟨hj',ht⟩))
    · subst j
      rw [Function.update_self,Function.update_of_ne hne]
      exact fun he => ha (he ▸ mem_image_of_mem c (mem_filter.mpr ⟨hi',hs _ _ ht⟩))
    · have hiv : i ≠ v := fun h => hv (h ▸ hi')
      have hjv : j ≠ v := fun h => hv (h ▸ hj')
      rw [Function.update_of_ne hiv,Function.update_of_ne hjv]
      exact hc i hi' j hj' hne ht

variable [Fintype B] [DecidableEq B] [Fintype A] [Fintype I]

/-- Concentration with a bound on the number of overlapping supports,
under a finite product distribution. -/
theorem local_tail {P : B → A → ℝ} (hp : ∀ x y, 0 ≤ P x y) (hr : ∀ b, ∑ a, P b a = 1)
    (S : I → Finset B) (X : I → (B → A) → ℝ) (hl : ∀ i, Reads (S i) (X i))
    (touch : I → I → Prop) [DecidableRel touch] (hs : ∀ i j, touch i j → touch j i)
    (hrefl : ∀ i, touch i i) (hi : ∀ i j, ¬touch i j → Disjoint (S i) (S j))
    {D : ℕ} (hD : 0 < D) (hd : ∀ i, (univ.filter (touch i)).card ≤ D)
    (μ : I → ℝ) (hc : ∀ i, ∑ x, product P x * X i x = μ i)
    {M t : ℝ} (hb : ∀ i x, 0 ≤ X i x ∧ X i x ≤ M) (ht : 0 < t) (htM : t ≤ M) :
    (∑ x ∈ univ.filter (fun x =>
      (Fintype.card I : ℝ)*t ≤ |(∑ i, X i x) - ∑ i, μ i|), product P x) ≤
      2*Real.exp (-(Fintype.card I : ℝ)*t^2/(8*(D:ℝ)*M^2)) := by
  obtain ⟨c,hc'⟩ := colors_on univ touch hs hrefl hD (fun i _ => hd i)
  have ht' : Nonempty (Fin D) := ⟨⟨0,hD⟩⟩
  have hclass (k : Fin D) :
      Hoeffding.Independent (product P) (fun i : {i // c i = k} => X i.val) := by
    intro g
    apply independent hr univ (fun i : {i // c i = k} => S i.val)
      (fun i x => g i (X i.val x))
    · exact fun i _ x y h => congrArg (g i) (hl i.val x y h)
    · intro i _ j _ hij
      apply hi
      intro h
      exact hc' i.val (mem_univ _) j.val (mem_univ _) (fun he => hij (Subtype.ext he)) h
        (i.property.trans j.property.symm)
  simpa only [Fintype.card_fin] using Dependency.deviation (product P) X c μ
    (product_nonneg hp) (product_sum hr) hc hb hclass ht htM

end Cube1035.Rows
end

/- JointTail -/
section
/-!
Locality and concentration for the joint law on uniform tuples and their
conditionally independent optional pair draws.
-/
namespace Cube1035.Draw.Scheme

open Finset Balance Rows
noncomputable section

variable {K I A B C : Type} {l : ℕ} [Fintype A] [Fintype B]
variable (s : Scheme K I A B l)

def Local (U : Finset K) (V : Finset I) (X : Sample K I A B l → ℝ) : Prop :=
  (∀ i ∈ V, s.keys i ⊆ U) ∧
    ∀ z z', (∀ k ∈ U, z.1 k = z'.1 k) → (∀ i ∈ V, z.2 i = z'.2 i) → X z = X z'

variable [Fintype I] [DecidableEq I]

def conditional (μ : B → ℝ) (X : Sample K I A B l → ℝ) (α : Tuples K A l) : ℝ :=
  ∑ y, product (s.draw μ α) y * X (α,y)

variable [Fintype K] [DecidableEq K]

omit [Fintype I] [DecidableEq I] [Fintype B] in
theorem uniform_tuples (α : Tuples K A l) :
    product (fun _ : K => fun _ : Fin l → A => uniform (Fin l → A)) α =
      uniform (Tuples K A l) := by
  simp [product, uniform, Tuples]

theorem expectation (μ : B → ℝ) (X : Sample K I A B l → ℝ) :
    ∑ z, s.w μ z * X z =
      ∑ α, product (fun _ : K => fun _ : Fin l → A => uniform (Fin l → A)) α *
        s.conditional μ X α := by
  rw [Fintype.sum_prod_type]
  simp only [w, conditional, uniform_tuples, mul_assoc, mul_sum]

variable [Nonempty A] [Nonempty B] {μ : B → ℝ} {L : ℝ}

/-- Integrating out all optional pair draws leaves a function of the keys in U. -/
theorem conditional_local (hμ : Admissible (1/10^40) L μ)
    {U : Finset K} {V : Finset I} {X : Sample K I A B l → ℝ} (hl : s.Local U V X) :
    Reads U (s.conditional μ X) := by
  classical
  intro α β hα
  let G := fun y : ↥V → Option (B × B) =>
    X (α,fun i => if h : i ∈ V then y ⟨i,h⟩ else none)
  have ha (y : I → Option (B × B)) : X (α,y) = G (fun i => y i.val) :=
    hl.2 _ _ (fun _ _ => rfl) (fun i hi => by simp [hi])
  have hb (y : I → Option (B × B)) : X (β,y) = G (fun i => y i.val) :=
    hl.2 _ _ (fun k hk => (hα k hk).symm) (fun i hi => by simp [hi])
  have hd (i : ↥V) : s.draw μ α i.val = s.draw μ β i.val := by
    have he : s.entries i.val α = s.entries i.val β := by
      funext p
      exact congrFun (hα p.1.val (hl.1 i.val i.property p.1.property)) p.2
    rw [draw, draw, he]
  unfold conditional
  simp_rw [ha, hb]
  rw [projected_sum (s.sum_draw hμ α) V G, projected_sum (s.sum_draw hμ β) V G]
  simp_rw [hd]

variable [Fintype C]

/-- Disjoint key sets and disjoint pair supports imply joint independence. -/
theorem joint_independent (hμ : Admissible (1/10^40) L μ)
    (U : C → Finset K) (V : C → Finset I) (X : C → Sample K I A B l → ℝ)
    (hl : ∀ i, s.Local (U i) (V i) (X i))
    (hi : ∀ i j, i ≠ j → Disjoint (U i) (U j) ∧ Disjoint (V i) (V j)) :
    Hoeffding.Independent (s.w μ) X := by
  intro g
  let f (i : C) (z : Sample K I A B l) := g i (X i z)
  have hf (i : C) : s.Local (U i) (V i) (f i) :=
    ⟨(hl i).1,fun z z' hu hv => congrArg (g i) ((hl i).2 z z' hu hv)⟩
  have hprod (α : Tuples K A l) :
      s.conditional μ (fun z => ∏ i, f i z) α = ∏ i, s.conditional μ (f i) α := by
    apply Rows.independent (s.sum_draw hμ α) univ V (fun i y => f i (α,y))
    · exact fun i _ x y h => (hf i).2 _ _ (fun _ _ => rfl) h
    · exact fun i _ j _ hij => (hi i j hij).2
  change (∑ z, s.w μ z * ∏ i, f i z) = ∏ i, ∑ z, s.w μ z * f i z
  simp_rw [s.expectation μ, hprod]
  apply Rows.independent (P := fun _ : K => fun _ : Fin l → A => uniform (Fin l → A))
    (fun _ => sum_uniform _) univ U (fun i => s.conditional μ (f i))
  · exact fun i _ => s.conditional_local hμ (hf i)
  · exact fun i _ j _ hij => (hi i j hij).1

theorem local_tail [DecidableEq C] (hμ : Admissible (1/10^40) L μ)
    (U : C → Finset K) (V : C → Finset I) (X : C → Sample K I A B l → ℝ)
    (hl : ∀ i, s.Local (U i) (V i) (X i))
    (touch : C → C → Prop) [DecidableRel touch] (hs : ∀ i j, touch i j → touch j i)
    (hrefl : ∀ i, touch i i)
    (hi : ∀ i j, ¬touch i j → Disjoint (U i) (U j) ∧ Disjoint (V i) (V j))
    {D : ℕ} (hD : 0 < D) (hd : ∀ i, (univ.filter (touch i)).card ≤ D)
    (m : C → ℝ) (hc : ∀ i, ∑ z, s.w μ z * X i z = m i)
    {M t : ℝ} (hb : ∀ i z, 0 ≤ X i z ∧ X i z ≤ M) (ht : 0 < t) (htM : t ≤ M) :
    (∑ z ∈ univ.filter (fun z =>
      (Fintype.card C : ℝ)*t ≤ |(∑ i, X i z) - ∑ i, m i|), s.w μ z) ≤
      2*Real.exp (-(Fintype.card C : ℝ)*t^2/(8*(D:ℝ)*M^2)) := by
  obtain ⟨c,hc'⟩ := colors_on univ touch hs hrefl hD (fun i _ => hd i)
  have ht' : Nonempty (Fin D) := ⟨⟨0,hD⟩⟩
  have hclass (k : Fin D) :
      Hoeffding.Independent (s.w μ) (fun i : {i // c i = k} => X i.val) := by
    refine s.joint_independent hμ (fun i => U i.val) (fun i => V i.val) _
      (fun i => hl i.val) ?_
    intro i j hij
    apply hi
    intro h
    exact hc' i.val (mem_univ _) j.val (mem_univ _) (fun he => hij (Subtype.ext he)) h
      (i.property.trans j.property.symm)
  simpa only [Fintype.card_fin] using Dependency.deviation (s.w μ) X c m
    (s.w_nonneg hμ) (s.sum_w hμ) hc hb hclass ht htM


end
end Cube1035.Draw.Scheme
end

/- Drift -/
section
/-!
Column drift in §3.  For a role of height h > 0 we charge a positive
envelope at each crossed threshold 1 through h.  Its last summand suffices
for the pointwise error, and each summand has a direct tail estimate.
-/
namespace Cube1035.Model.Input

open Finset Draw Levels Rows Real

variable {n k : ℕ}

private noncomputable def cap (n j : ℕ) : ℝ :=
  exp ((2/10^12) * (q n j : ℝ)) / Fintype.card (Left n)

private theorem cap_nonneg (n j : ℕ) : 0 ≤ cap n j := by unfold cap; positivity

private theorem cap_mono (n : ℕ) : Monotone (cap n) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (q_mono n hij)) (by positivity)))
    (Nat.cast_nonneg _)

private theorem cap_tail (hn : 0 < n) (j : ℕ) :
    exp (-0.02 * (q n j : ℝ)) * cap n (j+1) ≤
      (1 / (n : ℝ)^102) / Fintype.card (Left n) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hl : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast hn)
  have hq : 10^6 * log (n : ℝ) ≤ (q n j : ℝ) :=
    (q_lower n).trans (by exact_mod_cast q_mono n (Nat.zero_le j))
  unfold cap
  rw [← mul_div_assoc, ← exp_add, q_succ, Nat.cast_mul, Nat.cast_two]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h : exp (-((102 : ℕ) * log (n : ℝ))) = 1 / (n : ℝ)^102 := by
    rw [exp_neg, exp_nat_mul, exp_log hn', one_div]
  rw [← h, exp_le_exp]
  norm_num
  linarith only [hl,hq]

variable (H : Input n) (hl : k+1 ≤ 10^14) {μ : Right n → ℝ}

noncomputable def drift (z : Ω n (k+1)) (u : Left n) : ℝ :=
  ∑ j ∈ range (J n + 1), if j+1 ≤ H.ht z u.val then cap n (j+1) else 0

theorem drift_nonneg (z : Ω n (k+1)) (u : Left n) : 0 ≤ H.drift z u :=
  sum_nonneg fun _ _ => ite_nonneg (cap_nonneg n _) le_rfl

private theorem cap_le_drift {z : Ω n (k+1)} {u : Left n} (hh : 0 < H.ht z u.val) :
    cap n (H.ht z u.val) ≤ H.drift z u := by
  have hb : H.ht z u.val ≤ J n + 1 := Height.height_bound _ _ _
  let j := H.ht z u.val - 1
  have he : j+1 = H.ht z u.val := Nat.sub_add_cancel hh
  have hj : j ∈ range (J n + 1) := mem_range.mpr (by omega)
  unfold drift
  refine le_trans ?_ (single_le_sum (fun i _ => ite_nonneg (cap_nonneg n _) le_rfl) hj)
  simp [he]

theorem drift_bound (hμ : μ ∈ ArrayLaw.domain n) (z : Ω n (k+1)) (u a : Left n) :
    |H.p hl z μ u a - H.T hl μ u z a| ≤ H.drift z u := by
  by_cases hz : H.ht z u.val = 0
  · have he : H.ht z u.val = (0 : Level n).val := hz
    rw [H.p_eq hl z he, T, ite_eq_left (H.good_left z he), sub_self, abs_zero]
    exact H.drift_nonneg z u
  have hb := H.cap_le_drift (z := z) (u := u) (Nat.pos_of_ne_zero hz)
  have hp : H.p hl z μ u a ≤ cap n (H.ht z u.val) := by
    by_cases hh : H.ht z u.val ≤ J n
    · let j : Level n := ⟨_, Nat.lt_succ_of_le hh⟩
      have he : H.ht z u.val = j.val := rfl
      rw [H.p_eq hl z he]
      exact H.good_row_le hl hμ (H.good_left z he) a
    · rw [p, dite_eq_right hh, Balance.uniform, cap]
      exact div_le_div_of_nonneg_right (one_le_exp (by positivity)) (Nat.cast_nonneg _)
  have ht : 0 ≤ H.T hl μ u z a ∧ H.T hl μ u z a ≤ cap n (H.ht z u.val) := by
    obtain ⟨hA,hB⟩ := H.both
    unfold T
    split
    · next hg =>
      exact ⟨Panel.row_nonneg _ hμ z a,
        (H.good_row_le hl hμ hg a).trans (cap_mono n (Nat.zero_le _))⟩
    · exact ⟨le_rfl,cap_nonneg n _⟩
  apply le_trans _ hb
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ ht.1).trans hp,
    (sub_le_self _ (H.p_nonneg hl z hμ u a)).trans ht.2⟩

theorem column_drift (hμ : μ ∈ ArrayLaw.domain n) (z : Ω n (k+1)) (a : Left n) :
    |(∑ u, H.p hl z μ u a) - (∑ u, H.T hl μ u z a)| ≤ ∑ u, H.drift z u := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => H.drift_bound hl hμ z u a)

include H in
private theorem count_levels : ((J n + 1 : ℕ) : ℝ) ≤ (n : ℝ)^2 := by
  have hn : (1000000 : ℝ) ≤ n := by exact_mod_cast H.hn
  have hn' : 0 < (n : ℝ) := by linarith only [hn]
  rw [Nat.cast_add, Nat.cast_one]
  linarith only [J_le_four H.hn, log_le_sub_one_of_pos hn', hn,
    mul_le_mul_of_nonneg_right hn hn'.le]

variable (htail : ∀ (x : Word n) (i : ℕ), 1 ≤ i →
  Height.mass ((H.scheme hl).w μ) (fun z => i ≤ H.ht z x) ≤
    exp (-0.02 * (q n (i-1) : ℝ)))
include htail

theorem drift_row_mean (u : Left n) :
    ∑ z, (H.scheme hl).w μ z * H.drift z u ≤
      (1 / (n : ℝ)^100) / Fintype.card (Left n) := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) H.hn
  unfold drift
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ range (J n + 1), (1 / (n : ℝ)^102) / Fintype.card (Left n) := by
      refine sum_le_sum fun j _ => ?_
      have h := htail u.val (j+1) (by omega)
      refine le_trans ?_ ((mul_le_mul_of_nonneg_right h
        (cap_nonneg n (j+1))).trans (cap_tail hn j))
      unfold Height.mass
      rw [sum_mul]
      refine sum_le_sum fun z _ => ?_
      by_cases hh : j+1 ≤ H.ht z u.val <;> simp [hh]
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      refine (mul_le_mul_of_nonneg_right H.count_levels (by positivity)).trans_eq ?_
      field_simp

/-- The total expected drift is already small before choosing a column. -/
theorem drift_mean :
    ∑ z, (H.scheme hl).w μ z * ∑ u, H.drift z u ≤ 1 / (n : ℝ)^100 := by
  obtain ⟨hA,_⟩ := H.both
  simp_rw [mul_sum]
  rw [sum_comm]
  refine (sum_le_sum fun u _ => H.drift_row_mean hl htail u).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]

variable (hμ : μ ∈ ArrayLaw.domain n)
include hμ

/-- Simultaneous control of all columns by one application of Markov. -/
theorem drift_bad :
    Height.mass ((H.scheme hl).w μ) (fun z => ¬ ∀ a,
      |(∑ u, H.p hl z μ u a) - (∑ u, H.T hl μ u z a)| ≤ 1 / (n : ℝ)^45) ≤ 1/100 := by
  have hn : (1000000 : ℝ) ≤ n := by exact_mod_cast H.hn
  have hn' : 0 < (n : ℝ) := by linarith only [hn]
  have hw := ((H.probability_law hl).1 μ hμ).1
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 1 / (n : ℝ)^45)
  refine le_trans ?_ ((H.drift_mean hl htail).trans ?_)
  · unfold Height.mass
    rw [sum_mul]
    refine sum_le_sum fun z _ => ?_
    split
    · next he =>
      obtain ⟨a,ha⟩ := not_forall.mp he
      exact mul_le_mul_of_nonneg_left
        ((lt_of_not_ge ha).le.trans (H.column_drift hl hμ z a)) (hw z)
    · rw [zero_mul]
      exact mul_nonneg (hw z) (sum_nonneg fun u _ => H.drift_nonneg z u)
  · have h55 : 100 ≤ (n : ℝ)^55 :=
      le_trans (by linarith only [hn]) (le_self_pow₀ (by linarith only [hn]) (by decide))
    calc
      _ = 1 / (n : ℝ)^55 * (1 / (n : ℝ)^45) := by
        rw [div_mul_div_comm, ← pow_add, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) h55)
        (by positivity)


end Cube1035.Model.Input
end

/- Degree -/
section
/-! Asymptotic degree bounds for the relation of close keys or close cube
positions.  The logarithmic radius may have any fixed positive constant. -/

namespace Cube1035.Keys
open Filter Real

private theorem radius_eventually (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, (a : ℝ) ≤ C * log n →
      (400 : ℝ)^200 * (4 * (2 * (a : ℝ) + 1)^400) ≤ (n : ℝ)^10 := by
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := (tendsto_exp_div_pow_atTop 400).comp hlog
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlog.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (400^200 * (4 * (2*C+1)^400))] with n hn hl hb
  intro a ha
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  change 1 ≤ log n at hl
  change 400^200 * (4 * (2*C+1)^400) ≤ exp (log n) / (log n)^400 at hb
  rw [exp_log (zero_lt_one.trans_le hn'), le_div_iff₀ (pow_pos (zero_lt_one.trans_le hl) _)] at hb
  have h : 2 * (a : ℝ) + 1 ≤ (2*C+1) * log n := by linarith only [ha, hl]
  calc
    _ ≤ 400^200 * (4 * ((2*C+1) * log n)^400) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h _) (by norm_num)) (by positivity)
    _ = 400^200 * (4 * (2*C+1)^400) * (log n)^400 := by rw [mul_pow]; simp only [mul_assoc]
    _ ≤ (n : ℝ) := hb
    _ ≤ (n : ℝ)^10 := le_self_pow₀ hn' (by decide)

private theorem fiber_small (n a : ℕ) (hn : 0 < n)
    (ha : (400 : ℝ)^200 * (4 * (2 * (a : ℝ) + 1)^400) ≤ (n : ℝ)^10) :
    (2 * (a : ℝ)+1)^400 * 2^n / (((n/400 : ℕ) : ℝ)+1)^200 ≤
      (2 : ℝ)^n / (4 * (n : ℝ)^190) := by
  have hf : (n : ℝ) ≤ 400 * (((n/400 : ℕ) : ℝ)+1) := by
    exact_mod_cast (show n ≤ 400 * (n/400 + 1) by omega)
  have h := (mul_le_mul_of_nonneg_right ha (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 190))
  rw [← pow_add, show 10+190 = (200 : ℕ) by rfl, mul_assoc] at h
  have h' := h.trans (pow_le_pow_left₀ (by positivity) hf 200)
  rw [mul_pow] at h'
  have hv := (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 400^200)).mp h'
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_comm _ ((2:ℝ)^n), mul_assoc, ← mul_assoc ((2*(a:ℝ)+1)^400), mul_comm _ (4:ℝ)]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

set_option maxRecDepth 4096 in
private theorem spatial_small :
    ∀ᶠ n : ℕ in atTop, exp (0.04 * (n : ℝ)) ≤ (2 : ℝ)^n / (4 * (n : ℝ)^190) := by
  have hr : exp 0.04 / 2 < 1 := by
    rw [div_lt_one (by norm_num), ← lt_log_iff_exp_lt (by norm_num)]
    exact lt_of_lt_of_le (by norm_num) (one_sub_inv_le_log_of_pos (by norm_num))
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 190 (by positivity) hr
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht.eventually (gt_mem_nhds
    (show (0 : ℝ) < 1/4 by norm_num))] with n hn h
  change (n : ℝ)^190 * (exp 0.04 / 2)^n < 1/4 at h
  rw [div_pow, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity), one_mul,
    ← exp_nat_mul, mul_comm (n : ℝ) 0.04] at h
  rw [le_div_iff₀ (by positivity)]
  rw [mul_comm (exp _), mul_comm (4 : ℝ), mul_assoc, mul_comm 4, ← mul_assoc]
  exact h.le

/-- The two terms in the bound on the number of dependent vertices
each use at most half of the degree allowance for large dimensions. -/
theorem degree_eventually (C : ℝ) (_hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, (a : ℝ) ≤ C * log n →
      (2*(a:ℝ)+1)^400 * 2^n / (((n/400:ℕ):ℝ)+1)^200 + exp (0.04*n) ≤
        (2:ℝ)^(n-1) / (n:ℝ)^190 := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), radius_eventually C, spatial_small]
    with n hn hr hs
  intro a ha
  refine (add_le_add (fiber_small n a hn (hr a ha)) hs).trans_eq ?_
  have he : (2 : ℝ)^n = 2^(n-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [he, ← add_div, div_mul_eq_div_div]
  congr 1
  ring

end Cube1035.Keys
end

/- ColumnLocal -/
section
/-! Geometry of local statistics and the level-zero row in §3. -/
namespace Cube1035.Model
open Finset Draw Rows Real Filter

variable {n k : ℕ}

noncomputable def colDegree (n : ℕ) : ℕ :=
  ⌊(Fintype.card (Left n) : ℝ) / (n : ℝ)^190⌋₊

def Sparse (n : ℕ) : Prop := ∀ a : ℕ, (a : ℝ) ≤ 1000 * log n →
    (2*(a:ℝ)+1)^400 * 2^n / (((n/400:ℕ):ℝ)+1)^200 + exp (0.04*n) ≤
      (2:ℝ)^(n-1) / (n:ℝ)^190

theorem sparse_eventually : ∀ᶠ n in atTop, Sparse n :=
  Keys.degree_eventually 1000 (by norm_num)

theorem colDegree_le (n : ℕ) :
    (colDegree n : ℝ) ≤ (Fintype.card (Left n) : ℝ) / (n : ℝ)^190 :=
  Nat.floor_le (by positivity)

noncomputable def zone (x : Word n) (r : ℕ) : Finset (Index n) :=
  univ.filter fun g => Keys.dist (key x).val g.val ≤ r

@[simp] lemma mem_zone {x : Word n} {g : Index n} {r : ℕ} :
    g ∈ zone x r ↔ Keys.dist (key x).val g.val ≤ r := by simp [zone]

theorem zone_disjoint {x y : Word n} {r : ℕ}
    (h : ¬ Keys.dist (key x).val (key y).val ≤ r+r) :
    Disjoint (zone x r) (zone y r) := by
  refine disjoint_left.mpr fun g hx hy => h ?_
  apply (Keys.dist_triangle _ g.val _).trans
  rw [Keys.dist_comm g.val]
  exact Nat.add_le_add (mem_zone.mp hx) (mem_zone.mp hy)

section
variable {C : Type} (pos : C → Word n)

abbrev close (a : ℕ) := Keys.touch (Keys.partition n) pos a (n/200)

theorem close_symm (a : ℕ) (i j : C) : close pos a i j → close pos a j i := by
  unfold close Keys.touch
  rw [Keys.dist_comm, Height.ham_comm]
  exact id

theorem close_refl (a : ℕ) (i : C) : close pos a i i :=
  Or.inl (by rw [Keys.dist_self]; exact Nat.zero_le _)

theorem close_degree [Fintype C] [Nonempty C] (hp : Function.Injective pos)
    (hn : 0 < n) (hs : Sparse n) {a : ℕ} (ha : (a:ℝ) ≤ 1000 * log n) :
    0 < colDegree n ∧ ∀ i, (univ.filter (close pos a i)).card ≤ colDegree n := by
  have hd (i : C) : (univ.filter (close pos a i)).card ≤ colDegree n := by
    apply Nat.le_floor
    rw [balanced hn, card_right hn]
    exact (Keys.touch_bound (Keys.partition n) pos hp a (n/200) le_rfl i).trans (hs a ha)
  obtain ⟨i⟩ := ‹Nonempty C›
  exact ⟨lt_of_lt_of_le (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,close_refl pos a i⟩⟩)
    (hd i),hd⟩
end

theorem consult_keys {u : Left n} {j : Level n} {i : Triple n} (hi : i ∈ consult u j) :
    nearby i.2.1 ⊆ zone u.val 2 := by
  intro g hg
  apply mem_zone.mpr
  apply (Keys.dist_triangle _ i.2.1.val _).trans
  rw [Keys.dist_comm _ i.2.1.val]
  exact Nat.add_le_add (mem_nearby.mp (mem_filter.mp hi).2.2.1) (mem_nearby.mp hg)

theorem consult_disjoint (u v : Left n) (j l : Level n)
    (h : ¬ close (fun x : Left n => x.val) 4 u v) :
    Disjoint (zone u.val 2) (zone v.val 2) ∧ Disjoint (consult u j) (consult v l) := by
  have hd : Disjoint (zone u.val 2) (zone v.val 2) := zone_disjoint fun h' => h (.inl h')
  refine ⟨hd, disjoint_left.mpr fun i hi hi' => ?_⟩
  have he : i.2.1 ∈ nearby i.2.1 := by simp
  exact disjoint_left.mp hd (consult_keys hi he) (consult_keys hi' he)

namespace Input
variable (H : Input n) (hl : k+1 ≤ 10^14) (μ : Right n → ℝ)

theorem row_local (u : Left n) (j : Level n) (a : Left n) :
    (H.scheme hl).Local (zone u.val 2) (consult u j)
      (fun z => (H.inspect hl u j).row μ z a) := by
  refine ⟨fun i hi => consult_keys hi, ?_⟩
  intro z z' hu hv
  unfold Panel.row
  apply congrArg (fun w => Posterior.posterior w a)
  funext x
  apply prod_congr rfl
  intro i _
  have he : (H.scheme hl).entries i.val (Function.update z.1 (key u.val) x) =
      (H.scheme hl).entries i.val (Function.update z'.1 (key u.val) x) := by
    funext p
    unfold Scheme.entries
    by_cases h : p.1.val = key u.val
    · simp [h]
    · rw [Function.update_of_ne h, Function.update_of_ne h,
        hu _ (consult_keys i.property p.1.property)]
  dsimp only
  rw [hv _ i.property]
  cases z'.2 i.val with
  | none => rfl
  | some p => simp only [Panel.factor, inspect, he]

theorem T_local (u a : Left n) :
    (H.scheme hl).Local (zone u.val 2) (consult u 0) (fun z => H.T hl μ u z a) := by
  refine ⟨fun i hi => consult_keys hi, ?_⟩
  intro z z' hu hv
  have ho : observed u 0 z = observed u 0 z' := funext fun i => hv i.val i.property
  have hr := (H.row_local hl μ u 0 a).2 z z' hu hv
  have hg : H.good u 0 z ↔ H.good u 0 z' := by simp only [good, ho]
  by_cases h : H.good u 0 z'
  · simp only [T, ite_eq_left h, ite_eq_left (hg.mpr h), hr]
  · simp only [T, ite_eq_right h, ite_eq_right (mt hg.mp h)]

end Input
end Cube1035.Model
end

/- ColumnNum -/
section
/-! Numerical estimates for the union bound over local statistics in §3. -/
namespace Cube1035.Model
open Real Rows
variable {n : ℕ} {N D : ℝ}

theorem column_window (hn : 1000000 ≤ n) (hN : 0 < N) :
    (1 / (n : ℝ)^41) / N ≤ (n : ℝ) / N := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact div_le_div_of_nonneg_right ((div_le_self zero_le_one (one_le_pow₀ h)).trans h) hN.le

set_option maxRecDepth 4096 in
theorem column_exp (hn : 1000000 ≤ n) (hN : 0 < N) (hd : 0 < D)
    (hD : D ≤ N / (n : ℝ)^190) :
    2*exp (-N*((1 / (n : ℝ)^41) / N)^2 / (8*D*((n : ℝ)/N)^2)) ≤ exp (-19*(n : ℝ)) := by
  have h : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith only [h]
  have he : 20*(n : ℝ) ≤ N*((1 / (n : ℝ)^41) / N)^2 / (8*D*((n : ℝ)/N)^2) := by
    calc
      _ ≤ (n : ℝ)^106 / 8 := by
        have hs : 160 ≤ (n : ℝ)^105 :=
          le_trans (by linarith only [h]) (le_self_pow₀ (by linarith only [h]) (by decide))
        rw [show 106 = 105+1 by rfl, pow_succ]
        linarith only [mul_le_mul_of_nonneg_right hs hp.le]
      _ = N*((1 / (n : ℝ)^41) / N)^2 / (8*(N / (n : ℝ)^190)*((n : ℝ)/N)^2) := by
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by norm_num)) (by positivity))
  have h2 : 2 ≤ exp (n : ℝ) := by linarith only [add_one_le_exp (n : ℝ),h]
  refine (mul_le_mul_of_nonneg_right h2 (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp, neg_mul, neg_div]
  linarith only [he]

theorem column_union (hn : 1000000 ≤ n) :
    (Fintype.card (Left n) : ℝ) * exp (-19*(n : ℝ)) ≤ 1/100 := by
  have hp : 0 < n := by omega
  have h : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : (Fintype.card (Left n) : ℝ) ≤ exp (n : ℝ) := by
    rw [balanced hp, card_right hp]
    have h2 : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
    apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.sub_le n 1)).trans
    simpa only [← exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num) h2 n
  apply (mul_le_mul_of_nonneg_right hN (exp_pos _).le).trans
  rw [← exp_add, show (n : ℝ) + -19*n = -(18*n) by ring, exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (by linarith only [h,add_one_le_exp (18*(n:ℝ))])

theorem column_budget (hn : 1000000 ≤ n) :
    1 / (n : ℝ)^41 + 1 / (n : ℝ)^45 ≤ 1 / (n : ℝ)^40 := by
  have h : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith only [h]
  have h1 : (1 : ℝ) ≤ n := by linarith only [h]
  have ha : 1 / (n : ℝ)^45 ≤ 1 / (n : ℝ)^41 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by decide))
  refine (add_le_add le_rfl ha).trans ?_
  rw [← add_div]
  field_simp
  linarith only [h]

end Cube1035.Model
end

/- OverlapTail -/
section
/-! Simultaneous lower bounds for the number of level-zero common
neighborhoods containing both labels of each prescribed pair. -/
namespace Cube1035.Model.Input
open Finset Draw Levels Rows Real Height
noncomputable section

variable {n l : ℕ} (H : Input n) (hl : l ≤ 10^14) {μ : Right n → ℝ}

private def score (a b u : Left n) (z : Ω n l) : ℝ :=
  (if a ∈ Panel.compatible H.R (observed u 0 z) ∧ b ∈ Panel.compatible H.R (observed u 0 z)
    then (1:ℝ) else 0) / Fintype.card (Left n)

private theorem score_local (a b u : Left n) :
    (H.scheme hl).Local (zone u.val 2) (consult u 0) (H.score a b u) := by
  refine ⟨fun i hi => consult_keys hi, ?_⟩
  intro z z' _ hv
  have ho : observed u 0 z = observed u 0 z' := funext fun i => hv i.val i.property
  simp only [score,ho]

private theorem score_mean (hμ : μ ∈ ArrayLaw.domain n) (hlog : 10^5 ≤ log (n:ℝ))
    (a b : Left n) :
    3*(n:ℝ)^(-0.0001:ℝ) ≤ ∑ u, ∑ z, (H.scheme hl).w μ z * H.score a b u z := by
  obtain ⟨hA,_⟩ := H.both
  have hN : 0 < (Fintype.card (Left n) : ℝ) := by positivity
  have h := sum_le_sum (s := univ) fun u _ => H.overlap_prob hl hμ hlog u a b
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  simp only [score,← mul_div_assoc,mul_ite,mul_one,mul_zero,←sum_div,←sum_filter]
  exact (le_div_iff₀' hN).mpr h

private theorem score_sum (a b : Left n) (z : Ω n l) :
    (∑ u, H.score a b u z) = ((H.common z a b).card : ℝ) / Fintype.card (Left n) := by
  simp only [score,common,←sum_div,sum_boole]

private theorem window_overlap (hn : 1 ≤ n) :
    1 / (n:ℝ)^41 ≤ (n:ℝ)^(-0.0001:ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hn'
  rw [rpow_def_of_pos hp, one_div, ← exp_log hp, log_exp, ← exp_nat_mul, ←exp_neg,
    exp_le_exp]
  norm_num
  linarith only [log_nonneg hn']

theorem overlap_pair_tail (hμ : μ ∈ ArrayLaw.domain n) (hlog : 10^5 ≤ log (n:ℝ))
    (hs : Sparse n) (a b : Left n) :
    mass ((H.scheme hl).w μ) (fun z => ((H.common z a b).card : ℝ) <
      2 * (Fintype.card (Left n) : ℝ) * (n:ℝ)^(-0.0001:ℝ)) ≤ exp (-19*(n:ℝ)) := by
  obtain ⟨hA,hB⟩ := H.both
  let pos : Left n → Word n := fun u => u.val
  have hn : 1 ≤ n := le_trans (by decide) H.hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : 0 < (Fintype.card (Left n) : ℝ) := by positivity
  have ha : ((4:ℕ) : ℝ) ≤ 1000 * log n := by push_cast; linarith only [hlog]
  obtain ⟨hd,hdegree⟩ := close_degree pos Subtype.val_injective hn hs ha
  have hb (u : Left n) (z : Ω n l) :
      0 ≤ H.score a b u z ∧ H.score a b u z ≤ (n : ℝ) / Fintype.card (Left n) := by
    unfold score
    exact ⟨div_nonneg (ite_nonneg zero_le_one le_rfl) hN.le,
      div_le_div_of_nonneg_right (by split <;> linarith only [hn']) hN.le⟩
  have h := (H.scheme hl).local_tail hμ (fun u => zone (pos u) 2) (fun u => consult u 0)
    (H.score a b) (H.score_local hl a b) (close pos 4) (close_symm pos 4) (close_refl pos 4)
    (fun u v => consult_disjoint u v 0 0) hd hdegree
    (fun u => ∑ z, (H.scheme hl).w μ z * H.score a b u z) (fun _ => rfl) hb
    (by positivity) (column_window H.hn hN)
  rw [mul_div_cancel₀ _ hN.ne',sum_filter] at h
  refine le_trans ?_ (h.trans (column_exp H.hn hN (by exact_mod_cast hd) (colDegree_le n)))
  refine sum_le_sum fun z _ => ?_
  split
  next hz =>
    have ht : (∑ u, H.score a b u z) ≤ 2 * (n:ℝ)^(-0.0001:ℝ) := by
      rw [H.score_sum, div_le_iff₀ hN]
      exact hz.le.trans_eq (by ring)
    refine le_of_eq (ite_eq_left ?_).symm
    refine le_trans ?_ (neg_le_abs _)
    linarith only [ht,H.score_mean hl hμ hlog a b,window_overlap hn]
  next =>
    exact ite_nonneg ((H.scheme hl).w_nonneg hμ z) le_rfl

private theorem pair_union (hn : 1000000 ≤ n) :
    (Fintype.card (Left n × Left n) : ℝ) * exp (-19*(n:ℝ)) ≤ 1/20 := by
  have hp : 0 < n := by omega
  have h : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hN : (Fintype.card (Left n) : ℝ) ≤ exp (n:ℝ) := by
    rw [balanced hp, card_right hp]
    have h2 : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
    apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.sub_le n 1)).trans
    simpa only [← exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num) h2 n
  rw [Fintype.card_prod, Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) hN)
    (exp_pos _).le).trans ?_
  rw [←exp_add,←exp_add,show (n:ℝ)+n + -19*n = -(17*n) by ring,exp_neg,←one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (by linarith only [h,add_one_le_exp (17*(n:ℝ))])

theorem overlap_tail (hμ : μ ∈ ArrayLaw.domain n) (hlog : 10^5 ≤ log (n:ℝ))
    (hs : Sparse n) :
    mass ((H.scheme hl).w μ) (fun z => ∃ a b, ((H.common z a b).card : ℝ) <
      2 * (Fintype.card (Left n) : ℝ) * (n:ℝ)^(-0.0001:ℝ)) ≤ 1/20 := by
  let E := fun p : Left n × Left n => fun z : Ω n l => ((H.common z p.1 p.2).card : ℝ) <
    2 * (Fintype.card (Left n) : ℝ) * (n:ℝ)^(-0.0001:ℝ)
  refine (mass_cover _ ((H.probability_law hl).1 μ hμ).1 univ _ E ?_).trans ?_
  · rintro z ⟨a,b,h⟩
    exact ⟨(a,b),mem_univ _,h⟩
  apply (sum_le_sum fun p _ => H.overlap_pair_tail hl hμ hlog hs p.1 p.2).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact pair_union H.hn

end
end Cube1035.Model.Input
end

/- Column -/
section
/-! Concentration of the original columns, §3, equation (12). -/
namespace Cube1035.Model.Input
open Finset Draw Levels Rows Real Height

variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14) {μ : Right n → ℝ}

def T_bad (μ : Right n → ℝ) (a : Left n) (z : Ω n (k+1)) : Prop :=
  1 / (n : ℝ)^41 ≤ |(∑ u, H.T hl μ u z a) -
    ∑ u, ∑ y, (H.scheme hl).w μ y * H.T hl μ u y a|

theorem T_tail (hμ : μ ∈ ArrayLaw.domain n) (hlog : 10^5 ≤ log (n:ℝ))
    (hs : Sparse n) (a : Left n) :
    mass ((H.scheme hl).w μ) (H.T_bad hl μ a) ≤ exp (-19*(n : ℝ)) := by
  obtain ⟨hA,hB⟩ := H.both
  let pos : Left n → Word n := fun u => u.val
  have hp : Function.Injective pos := Subtype.val_injective
  have hn : 0 < n := lt_of_lt_of_le (by decide) H.hn
  have hN : 0 < (Fintype.card (Left n) : ℝ) := by positivity
  have ha : ((4:ℕ) : ℝ) ≤ 1000 * log n := by push_cast; linarith only [hlog]
  obtain ⟨hd,hdegree⟩ := close_degree pos hp hn hs ha
  let X (u : Left n) (z : Ω n (k+1)) := H.T hl μ u z a
  have hb (u : Left n) (z : Ω n (k+1)) :
      0 ≤ X u z ∧ X u z ≤ (n : ℝ) / Fintype.card (Left n) := by
    refine ⟨?_, (H.T_le hl hlog hμ z u a).trans H.t_le⟩
    unfold X T
    split
    · exact Panel.row_nonneg _ hμ z a
    · exact le_rfl
  have h := (H.scheme hl).local_tail hμ (fun u => zone (pos u) 2) (fun u => consult u 0)
    X (fun u => H.T_local hl μ u a) (close pos 4) (close_symm pos 4) (close_refl pos 4)
    (fun u v => consult_disjoint u v 0 0) hd hdegree
    (fun u => ∑ y, (H.scheme hl).w μ y * X u y) (fun _ => rfl) hb
    (by positivity) (column_window H.hn hN)
  rw [mul_div_cancel₀ _ hN.ne',sum_filter] at h
  refine le_trans ?_ (column_exp H.hn hN (by exact_mod_cast hd) (colDegree_le n))
  exact le_trans (le_of_eq (sum_congr rfl fun z _ => by simp [T_bad, X])) h

theorem T_any (hμ : μ ∈ ArrayLaw.domain n) (hlog : 10^5 ≤ log (n:ℝ))
    (hs : Sparse n) :
    mass ((H.scheme hl).w μ) (fun z => ∃ a, H.T_bad hl μ a z) ≤ 1/100 := by
  refine (mass_cover _ ((H.probability_law hl).1 μ hμ).1 univ _ (H.T_bad hl μ)
    (fun z hz => ?_)).trans ?_
  · obtain ⟨a,ha⟩ := hz
    exact ⟨a,mem_univ _,ha⟩
  apply (sum_le_sum fun a _ => H.T_tail hl hμ hlog hs a).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact column_union H.hn

theorem column_of_close (hμ : μ ∈ ArrayLaw.domain n) {z : Ω n (k+1)} {a : Left n}
    (ht : ¬ H.T_bad hl μ a z)
    (hd : |(∑ u, H.p hl z μ u a) - (∑ u, H.T hl μ u z a)| ≤ 1 / (n : ℝ)^45) :
    1 - H.Δ hl μ a ≤ ∑ u, H.p hl z μ u a ∧
      (∑ u, H.p hl z μ u a) ≤ 1 + 2 / (n : ℝ)^40 := by
  have ht' := abs_le.mp (lt_of_not_ge ht).le
  have hd' := abs_le.mp hd
  have he := column_budget H.hn
  have hΔ := H.delta_nonneg hl μ hμ a
  unfold Δ at hΔ ⊢
  constructor
  · linarith only [ht'.1, hd'.1, he]
  · rw [show (2:ℝ) = 1+1 by norm_num,add_div]
    linarith only [ht'.2, hd'.2, he, hΔ]

theorem columns_bad (hμ : μ ∈ ArrayLaw.domain n)
    (htail : ∀ (x : Cube1035.Word n) (i : ℕ), 1 ≤ i →
      mass ((H.scheme hl).w μ) (fun z => i ≤ H.ht z x) ≤
        exp (-0.02 * (q n (i-1) : ℝ)))
    (hlog : 10^5 ≤ log (n:ℝ)) (hs : Sparse n) :
    mass ((H.scheme hl).w μ) (fun z => ¬ ∀ a,
      1 - H.Δ hl μ a ≤ ∑ u, H.p hl z μ u a ∧
      (∑ u, H.p hl z μ u a) ≤ 1 + 2 / (n : ℝ)^40) ≤ 1/20 := by
  refine le_trans ?_ ((add_le_add (H.T_any hl hμ hlog hs)
    (H.drift_bad hl htail hμ)).trans (by norm_num))
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  have hw := ((H.probability_law hl).1 μ hμ).1 z
  split
  · next h =>
    by_cases ht : ∃ a, H.T_bad hl μ a z
    · rw [ite_eq_left ht]
      exact le_add_of_nonneg_right (by split; exact hw; exact le_rfl)
    · have hd : ¬ ∀ a, |(∑ u, H.p hl z μ u a) - (∑ u, H.T hl μ u z a)| ≤
          1 / (n : ℝ)^45 :=
        fun hd => h fun a => H.column_of_close hl hμ (fun e => ht ⟨a,e⟩) (hd a)
      rw [ite_eq_right ht, ite_eq_left hd, zero_add]
  · exact add_nonneg (by split; exact hw; exact le_rfl) (by split; exact hw; exact le_rfl)

end Cube1035.Model.Input
end

