import Conjectures.Erdos.P1035.Locality

/- Near -/
section
/-! Conversion of normalized local deviations into the two inequalities of (27). -/
namespace Cube1035.Rows
open Finset Real Height
noncomputable section
variable {n : ℕ} {A : Type} [Fintype A]

theorem mean_bounds {p : Mat n} (hp : ∀ i a, 0 ≤ p i a) (hr : ∀ i, ∑ a, p i a = 1)
    {μ : Right n → ℝ} {o : Data n} (hb : Bounded o μ) (b c v : Right n) :
    0 ≤ mean p o μ b c v ∧ mean p o μ b c v ≤ exp (0.0001*(n:ℝ)) := by
  constructor
  · exact sum_nonneg fun x _ => mul_nonneg (product_nonneg hp x) (hb v x b c).1
  · unfold mean
    refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (hb v x b c).2 (product_nonneg hp x)).trans_eq ?_
    rw [←sum_mul, product_sum hr, one_mul]

namespace ArrayLaw
variable (L : ArrayLaw n A) (μ : Right n → ℝ) (r : A → Mat n) (b c : Right n)
def stat (v : Right n) (z : A) := mean (r z) (L.data μ z) μ b c v

def deviation (z : A) : Prop :=
  (Fintype.card (Right n):ℝ)/1000 ≤
    |(∑ v, L.stat μ r b c v z) - ∑ v, ∑ w, L.w μ w * L.stat μ r b c v w|

theorem within (hμ : μ ∈ domain n) (z : A) (hz : ¬ L.deviation μ r b c z) :
    |expected (r z) (L.data μ z) μ b c - L.average μ r b c| ≤ μ c / 1000 := by
  have ha : L.average μ r b c =
      (∑ v, ∑ w, L.w μ w * L.stat μ r b c v w) * base μ (b,c) := by
    unfold average
    rw [sum_comm (f := fun v w => L.w μ w * L.stat μ r b c v w), sum_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [←mul_sum,mul_assoc]
    rfl
  have hp := positive μ hμ c
  have : Nonempty (Right n) := ⟨c⟩
  have hN : 0 < (Fintype.card (Right n):ℝ) := by positivity
  have hbase : 0 < base μ (b,c) := div_pos hp hN
  rw [ha,expected,←sub_mul,abs_mul,abs_of_pos hbase]
  refine (mul_le_mul_of_nonneg_right (le_of_not_ge hz) hbase.le).trans_eq ?_
  change (Fintype.card (Right n):ℝ)/1000 * (μ c / Fintype.card (Right n)) = μ c / 1000
  field_simp

private theorem pair_budget (hn : 1000000 ≤ n) :
    (Fintype.card (Right n × Right n) : ℝ) * exp (-19*(n:ℝ)) ≤ 1/20 := by
  have hp : 0 < n := by omega
  have h : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hN : (Fintype.card (Right n) : ℝ) ≤ exp (n:ℝ) := by
    rw [card_right hp]
    have h2 : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
    apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.sub_le n 1)).trans
    simpa only [← exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num) h2 n
  rw [Fintype.card_prod, Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) hN)
    (exp_pos _).le).trans ?_
  rw [←exp_add,←exp_add,show (n:ℝ)+n + -19*n = -(17*n) by ring,exp_neg,←one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (by linarith only [h,add_one_le_exp (17*(n:ℝ))])

theorem near_union (hn : 1000000 ≤ n) (hμ : μ ∈ domain n) (hw : ∀ z, 0 ≤ L.w μ z)
    (ho : ∀ b c, mass (L.w μ) (L.deviation μ (L.original μ) b c) ≤ 2*exp (-19*(n:ℝ)))
    (ha : ∀ b c, mass (L.w μ) (L.deviation μ (L.adjusted μ) b c) ≤ 2*exp (-19*(n:ℝ))) :
    mass (L.w μ) (fun z => ¬ L.nearMean μ z) ≤ 1/4 := by
  let E (p : Bool × Right n × Right n) :=
    L.deviation μ (if p.1 then L.adjusted μ else L.original μ) p.2.1 p.2.2
  refine (mass_cover _ hw univ _ E ?_).trans ?_
  · intro z hz
    by_contra h
    apply hz
    constructor
    · intro b c
      have he := L.within μ (L.original μ) b c hμ z (fun he => h ⟨(false,b,c),mem_univ _,he⟩)
      linarith only [(abs_le.mp he).1]
    · intro b c
      have he := L.within μ (L.adjusted μ) b c hμ z (fun he => h ⟨(true,b,c),mem_univ _,he⟩)
      linarith only [(abs_le.mp he).2]
  have hf : ∀ p, mass (L.w μ) (E p) ≤ 2*exp (-19*(n:ℝ)) := by
    rintro ⟨i,b,c⟩
    cases i
    · exact ho b c
    · exact ha b c
  apply (sum_le_sum fun p _ => hf p).trans
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod, Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [pair_budget hn]

end ArrayLaw
end
end Cube1035.Rows
end

/- Conditional -/
section
namespace Cube1035.Model.Input
open Finset Draw Levels Rows Balance
open scoped Classical
noncomputable section

variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14) {μ : Right n → ℝ}

/-- Disintegrate one level while keeping the hidden tuples fixed. -/
theorem cond_level_weight (hμ : μ ∈ ArrayLaw.domain n) (v b c : Right n)
    (α : Tu n (k+1)) (j : Level n) :
    (∑ w : Outcomes n, product ((H.scheme hl).draw μ α) w *
        ∑ x, product ((H.L hl).adjusted μ (α,w)) x *
          (if H.event (α,w) v j then ((H.L hl).data μ (α,w) v x).weight n μ b c else 0)) =
      H.atLevel hl μ v j b c α := by
  let F := fun y => ((H.infer hl α v j (t n) y).obs μ).weight n μ b c
  have h (w : Outcomes n) :
      (∑ x, product ((H.L hl).adjusted μ (α,w)) x *
        (if H.event (α,w) v j then ((H.L hl).data μ (α,w) v x).weight n μ b c else 0)) =
      ∑ y, H.term hl μ v (α,w) y * (if H.event (α,w) v j then F y else 0) := by
    refine Eq.trans ?_ (H.read_sum hl μ v hμ (α,w)
      (fun y => if H.event (α,w) v j then F y else 0))
    refine sum_congr rfl fun x _ => ?_
    by_cases he : H.event (α,w) v j
    · simp only [ite_eq_left he]
      change _ * ((H.decoder hl (α,w) v (readAt v x)).obs μ).weight n μ b c = _
      rw [H.decoder_eq hl v j _ (α,w) he]
      rfl
    · simp only [ite_eq_right he,mul_zero]
  change _ = ∑ y, H.jointMass hl μ v j α y * F y
  simp_rw [h,H.marginal hl μ v j α,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun w _ => ?_
  by_cases he : H.event (α,w) v j <;> simp [he,mul_assoc]

theorem cond_cell_sum (hμ : μ ∈ ArrayLaw.domain n) (v b c : Right n)
    (α : Tu n (k+1)) :
    (H.scheme hl).conditional μ (fun z =>
      mean ((H.L hl).adjusted μ z) ((H.L hl).data μ z) μ b c v) α * base μ (b,c) =
    ∑ j, H.atLevel hl μ v j b c α := by
  have : Nonempty (Right n) := ⟨b⟩
  have hp : 0 < base μ (b,c) := div_pos (ArrayLaw.positive μ hμ c) (by positivity)
  simp only [Scheme.conditional,mean,entry,sum_mul,mul_assoc,div_mul_cancel₀ _ hp.ne']
  simp_rw [← H.cond_level_weight hl hμ v b c α]
  rw [sum_comm (f := fun j w => product ((H.scheme hl).draw μ α) w *
    ∑ x, product ((H.L hl).adjusted μ (α,w)) x * (if H.event (α,w) v j then
      ((H.L hl).data μ (α,w) v x).weight n μ b c else 0))]
  refine sum_congr rfl fun w _ => ?_
  rw [←mul_sum,sum_comm]
  refine congrArg (fun y => product ((H.scheme hl).draw μ α) w * y)
    (sum_congr rfl fun x _ => ?_)
  rw [←mul_sum]
  exact congrArg _ (H.split_weight hl μ v hμ b c (α,w) x)

theorem adjusted_cond (hμ : μ ∈ ArrayLaw.domain n) (v b c : Right n)
    (α : Tu n (k+1)) :
    (H.scheme hl).conditional μ (fun z =>
      mean ((H.L hl).adjusted μ z) ((H.L hl).data μ z) μ b c v) α ≤ 2*((J n:ℝ)+1) := by
  have : Nonempty (Right n) := ⟨b⟩
  have hp : 0 < base μ (b,c) := div_pos (ArrayLaw.positive μ hμ c) (by positivity)
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [H.cond_cell_sum hl hμ v b c α]
  apply (sum_le_sum fun j _ => H.level_conditional hl μ v j hμ b c α).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact le_of_eq (by ring)

theorem original_mean_le (hk : 10^14 ≤ k+1) (hμ : μ ∈ ArrayLaw.domain n)
    (v b c : Right n) (z : Ω n (k+1)) :
    mean ((H.L hl).original μ z) ((H.L hl).data μ z) μ b c v ≤
      2 * mean ((H.L hl).adjusted μ z) ((H.L hl).data μ z) μ b c v := by
  let F := fun x => entry μ ((H.L hl).data μ z v x) b c
  have hF : Reads (neigh v) F :=
    fun x y hy => congrArg (fun o => entry μ o b c) (H.localData hl z μ v x y hy)
  have hn (x) : 0 ≤ F x :=
    ((H.decoder hl z v (readAt v x)).entry_bounds μ (ArrayLaw.positive μ hμ)
      ((H.regular_decoder hl v (readAt v x) z).1 μ hμ) b c).1
  have hr := H.r_law hl H.t_pos z hμ
  have hp := H.p_nonneg hl z hμ
  have hs := H.p_sum hl z hμ
  have hc := (compare_rows (H.p hl z μ) (H.r hl (t n) z μ) (H.p hl z μ)
    hp hp hs (fun i => (hr i).2.1) hs (show (0:ℝ) ≤ 1 by norm_num)
    (β := 1 + t n * ∑ a, H.Δ hl μ a)
    (fun i a => ⟨by rw [one_mul],(hr i).2.2 a⟩) F hn _ hF).2
  rw [card_neigh] at hc
  have ht := H.tiny_change hl hk hμ
  have he : (n:ℝ) * (t n * ∑ a, H.Δ hl μ a) ≤ 1/10^90 :=
    (mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans (H.dim_small.trans (by norm_num))
  exact hc.trans (mul_le_mul_of_nonneg_right ((pow_error ht.1 he).trans (by norm_num))
    (sum_nonneg fun x _ => mul_nonneg (product_nonneg (fun i => (hr i).1) x) (hn x)))

theorem original_cond (hk : 10^14 ≤ k+1) (hμ : μ ∈ ArrayLaw.domain n)
    (v b c : Right n) (α : Tu n (k+1)) :
    (H.scheme hl).conditional μ (fun z =>
      mean ((H.L hl).original μ z) ((H.L hl).data μ z) μ b c v) α ≤ 4*((J n:ℝ)+1) := by
  obtain ⟨hA,hB⟩ := H.both
  rw [show (4:ℝ) = 2*2 by norm_num, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (H.adjusted_cond hl hμ v b c α)
    (by norm_num : (0:ℝ) ≤ 2))
  unfold Scheme.conditional
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (H.original_mean_le hl hk hμ v b c (α,w))
    (product_nonneg ((H.scheme hl).draw_nonneg hμ α) w)

end
end Cube1035.Model.Input
end

/- TwoStageNum -/
section
/-! Numerical and geometric bounds for the two concentration steps in §7. -/
namespace Cube1035.Model
open Real Finset Levels Rows
variable {n : ℕ}

private theorem large_dim (hd : 10^108 ≤ n) : (10^108 : ℝ) ≤ n := by exact_mod_cast hd

theorem region_radius (hn : 1000000 ≤ n) (hd : 10^108 ≤ n) :
    2 * (n/1000 + J n + 5) ≤ n/200 := by
  have h := large_dim hd
  have hp : 0 < (n : ℝ) := by linarith only [h]
  have hl : log (n : ℝ) ≤ (n : ℝ)/4000 := by
    apply (log_le_iff_le_exp hp).mpr
    calc
      _ ≤ ((n : ℝ)/8000)^2 := by linarith only [mul_le_mul_of_nonneg_right h hp.le,h]
      _ ≤ (exp ((n : ℝ)/8000))^2 := pow_le_pow_left₀ (by positivity)
        (by linarith only [add_one_le_exp ((n : ℝ)/8000)]) _
      _ = _ := by rw [sq, ← exp_add]; congr 1; ring
  have hJ : 1000 * J n ≤ n := by
    exact_mod_cast (show 1000 * (J n:ℝ) ≤ n by linarith only [J_le_four hn,hl])
  omega

theorem region_disjoint (hn : 1000000 ≤ n) (hd : 10^108 ≤ n)
    (v w : Right n) (he : ¬ Height.ham v.val w.val ≤ n/200) :
    Disjoint (region v) (region w) := by
  refine disjoint_left.mpr fun i hi hj => he ?_
  apply (Height.ham_triangle _ i.1 _).trans
  rw [Height.ham_comm i.1]
  exact (Nat.add_le_add (mem_region.mp hi).2 (mem_region.mp hj).2).trans
    (by simpa only [two_mul] using region_radius hn hd)

private theorem stage_decay (hn : 1000000 ≤ n) {N d : ℝ}
    (he : 20*(n:ℝ) ≤ N*(1/2000)^2/d) :
    2 * exp (-N*(1/2000)^2/d) ≤ exp (-19*(n:ℝ)) := by
  have h : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 2 ≤ exp (n : ℝ) := by linarith only [add_one_le_exp (n : ℝ),h]
  refine (mul_le_mul_of_nonneg_right h2 (exp_pos _).le).trans ?_
  rw [←exp_add, exp_le_exp, neg_mul, neg_div]
  linarith only [he]

set_option maxRecDepth 4096 in
theorem tuple_decay (hn : 1000000 ≤ n) (hd : 10^108 ≤ n) {N D : ℝ}
    (hN : 0 < N) (hp : 0 < D) (hD : D ≤ N / (n : ℝ)^190) :
    2 * exp (-N*(1/2000)^2/(8*D*(20*(n:ℝ))^2)) ≤ exp (-19*(n:ℝ)) := by
  have h := large_dim hd
  have hpos : 0 < (n:ℝ) := by linarith only [h]
  apply stage_decay hn
  calc
    _ ≤ (n:ℝ)^188 / 12800000000 := by
      have hs : 256000000000 ≤ (n:ℝ)^187 :=
        le_trans (by linarith only [h]) (le_self_pow₀ (by linarith only [h]) (by decide))
      rw [show 188 = 187 + 1 by rfl, pow_succ]
      linarith only [mul_le_mul_of_nonneg_right hs hpos.le]
    _ = N*(1/2000)^2/(8*(N / (n:ℝ)^190)*(20*(n:ℝ))^2) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by norm_num)) (by positivity))

theorem draws_decay (hn : 1000000 ≤ n) (hd : 10^108 ≤ n) {D : ℝ}
    (hp : 0 < D) (hD : D ≤ exp (0.04*n)) :
    2 * exp (-(Fintype.card (Right n):ℝ)*(1/2000)^2/(8*D*exp (0.0001*n)^2)) ≤
      exp (-19*(n:ℝ)) := by
  have h := large_dim hd
  have hpos : 0 < (n:ℝ) := by linarith only [h]
  have hN : exp (0.25*(n:ℝ)) ≤ Fintype.card (Right n) := by
    have hl : 1/2 ≤ log 2 := by
      linarith only [one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
    have hh := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (n-1))
    rw [card_right (by omega)]
    refine le_trans (b := exp (((n-1:ℕ):ℝ)*log 2)) (exp_le_exp.mpr ?_) ?_
    · rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hh ⊢
      linarith only [hh,h]
    · rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]
  have hx : 640000000 * (n : ℝ) ≤ exp (0.2*n) := by
    calc
      _ ≤ (0.1*(n:ℝ))^2 := by linarith only [mul_le_mul_of_nonneg_right h hpos.le,h]
      _ ≤ exp (0.1*(n:ℝ))^2 := pow_le_pow_left₀ (by positivity)
        (by linarith only [add_one_le_exp (0.1*(n:ℝ))]) _
      _ = _ := by rw [sq, ←exp_add]; congr 1; ring
  apply stage_decay hn
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ 20 * (n:ℝ) * (8 * exp (0.04*n) * exp (0.0001*n)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hD (by norm_num)) (by positivity)) (by positivity)
    _ = (640000000*(n:ℝ) * (exp (0.04*n) * exp (0.0001*n)^2)) * (1/2000)^2 := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine (mul_le_mul_of_nonneg_right hx (by positivity)).trans (le_trans ?_ hN)
      rw [sq, ← exp_add, ←exp_add, ←exp_add, exp_le_exp]
      linarith only [hpos]

end Cube1035.Model
end

/- TwoStage -/
section
/-! Two-stage concentration for local test functions in §7. -/
namespace Cube1035.Model

open Finset Real Rows Draw Balance Levels
variable {n l : ℕ}

private theorem mass_filter {A : Type} [Fintype A] (p : A → ℝ) (P : A → Prop)
    [DecidablePred P] :
    Height.mass p P = ∑ a ∈ univ.filter P, p a := by
  rw [sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : P a <;> simp [h]

/-- Center first at the conditional mean, then at the full expectation. -/
private theorem combine {A B : Type} [Fintype A] [Fintype B]
    (p : A → ℝ) (q : A → B → ℝ) (X : A × B → ℝ) (Y : A → ℝ) (m N δ : ℝ)
    (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (hq : ∀ a b, 0 ≤ q a b) (hq1 : ∀ a, ∑ b, q a b = 1) (hd : 0 ≤ δ)
    (hY : Height.mass p (fun a => N*(1/2000) ≤ |Y a - m|) ≤ δ)
    (hX : ∀ a, Height.mass (q a) (fun b => N*(1/2000) ≤ |X (a,b) - Y a|) ≤ δ) :
    Height.mass (fun z => p z.1 * q z.1 z.2) (fun z => N/1000 ≤ |X z - m|) ≤ 2*δ := by
  have ht : ∑ a, p a * δ = δ := by rw [← sum_mul, hp1, one_mul]
  rw [two_mul]
  refine le_trans ?_ (add_le_add hY ht.le)
  unfold Height.mass
  rw [Fintype.sum_prod_type,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  by_cases ha : N*(1/2000) ≤ |Y a - m|
  · rw [ite_eq_left ha]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (hp a) hd))
    calc
      _ ≤ ∑ b, p a * q a b := sum_le_sum fun b _ => by
        split
        · exact le_rfl
        · exact mul_nonneg (hp a) (hq a b)
      _ = _ := by rw [←mul_sum,hq1,mul_one]
  · rw [ite_eq_right ha,zero_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hX a) (hp a))
    unfold Height.mass
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    split
    · next he =>
      have h : N*(1/2000) ≤ |X (a,b) - Y a| := by
        change N/1000 ≤ |X (a,b) - m| at he
        linarith only [abs_sub_le (X (a,b)) (Y a) m, he, lt_of_not_ge ha]
      rw [ite_eq_left h]
    · exact mul_nonneg (hp a) (by split; exact hq a b; exact le_rfl)

namespace Input
variable (H : Input n) (hl : l ≤ 10^14) {μ : Right n → ℝ}

theorem tuple_tail (hμ : μ ∈ ArrayLaw.domain n) (hlog : 10^5 ≤ log (n:ℝ))
    (hs : Sparse n) (hd : 10^108 ≤ n) (X : Right n → Ω n l → ℝ)
    (hlocal : ∀ v, (H.scheme hl).Local (zone v.val (J n+6)) (region v) (X v))
    (hb : ∀ v z, 0 ≤ X v z)
    (hc : ∀ v α, (H.scheme hl).conditional μ (X v) α ≤ 4*((J n:ℝ)+1)) :
    Height.mass (fun _ : Tu n l => uniform (Tu n l)) (fun α =>
      (Fintype.card (Right n):ℝ)*(1/2000) ≤
        |(∑ v, (H.scheme hl).conditional μ (X v) α) -
          ∑ v, ∑ z, (H.scheme hl).w μ z * X v z|) ≤ exp (-19*(n:ℝ)) := by
  obtain ⟨hA,hB⟩ := H.both
  let pos : Right n → Word n := fun v => v.val
  let r := J n + 6
  have hn : 0 < n := lt_of_lt_of_le (by decide) H.hn
  have hn' : (1000000 : ℝ) ≤ n := by exact_mod_cast H.hn
  have hr : ((r+r:ℕ):ℝ) ≤ 1000 * log n := by
    unfold r
    push_cast
    linarith only [J_le_four H.hn,hlog]
  have hp : Function.Injective pos := Subtype.val_injective
  obtain ⟨hD,hdeg⟩ := close_degree pos hp hn hs hr
  let P := fun _ : Index n => fun _ : Fin l → Left n => uniform (Fin l → Left n)
  let Y := fun v => (H.scheme hl).conditional μ (X v)
  have hY (v) (α) : 0 ≤ Y v α ∧ Y v α ≤ 20 * (n : ℝ) := by
    refine ⟨sum_nonneg fun y _ => mul_nonneg
      (product_nonneg ((H.scheme hl).draw_nonneg hμ α) y) (hb v (α,y)),(hc v α).trans ?_⟩
    linarith only [J_le_four H.hn, log_le_sub_one_of_pos (show 0 < (n:ℝ) by positivity), hn']
  have ht : (1:ℝ)/2000 ≤ 20 * (n : ℝ) := by linarith only [hn']
  have h := Rows.local_tail (P := P) (fun _ _ => (uniform_pos _).le) (fun _ => sum_uniform _)
    (fun v => zone (pos v) r) Y (fun v => (H.scheme hl).conditional_local hμ (hlocal v))
    (close pos (r+r)) (close_symm pos (r+r)) (close_refl pos (r+r))
    (fun _ _ he => zone_disjoint fun h => he (.inl h)) hD hdeg
    (fun v => ∑ z, (H.scheme hl).w μ z * X v z)
    (fun v => ((H.scheme hl).expectation μ (X v)).symm) hY (by norm_num) ht
  have hu := colDegree_le n
  rw [balanced hn] at hu
  simp only [P, Scheme.uniform_tuples] at h
  rw [mass_filter]
  exact h.trans (tuple_decay H.hn hd (by positivity) (by exact_mod_cast hD) hu)

theorem draws_tail (hμ : μ ∈ ArrayLaw.domain n) (hd : 10^108 ≤ n)
    (X : Right n → Ω n l → ℝ)
    (hlocal : ∀ v, (H.scheme hl).Local (zone v.val (J n+6)) (region v) (X v))
    (hb : ∀ v z, 0 ≤ X v z ∧ X v z ≤ exp (0.0001*n)) (α : Tu n l) :
    Height.mass (product ((H.scheme hl).draw μ α)) (fun y =>
      (Fintype.card (Right n):ℝ)*(1/2000) ≤
        |(∑ v, X v (α,y)) - ∑ v, (H.scheme hl).conditional μ (X v) α|) ≤
      exp (-19*(n:ℝ)) := by
  obtain ⟨hA,hB⟩ := H.both
  let touch (v w : Right n) := Height.ham v.val w.val ≤ n/200
  let D := ⌊exp (0.04*n)⌋₊
  have hd' (v : Right n) : (univ.filter (touch v)).card ≤ D := by
    apply Nat.le_floor
    exact Keys.spatial_count (fun w : Right n => w.val) Subtype.val_injective
      v.val (n/200) le_rfl _ (fun _ h => (mem_filter.mp h).2)
  have hD : 0 < D := Nat.floor_pos.mpr (one_le_exp (by positivity))
  have hsy (v w) : touch v w → touch w v := by unfold touch; rw [Height.ham_comm]; exact id
  have href (v) : touch v v := by simp [touch]
  have ht : (1:ℝ)/2000 ≤ exp (0.0001*n) :=
    le_trans (by norm_num) (one_le_exp (by positivity))
  have h := Rows.local_tail ((H.scheme hl).draw_nonneg hμ α) ((H.scheme hl).sum_draw hμ α)
    region (fun v y => X v (α,y))
    (fun v y y' hy => (hlocal v).2 _ _ (fun _ _ => rfl) hy)
    touch hsy href (region_disjoint H.hn hd) hD hd'
    (fun v => (H.scheme hl).conditional μ (X v) α) (fun _ => rfl)
    (fun v y => hb v (α,y)) (by norm_num) ht
  rw [mass_filter]
  exact h.trans (draws_decay H.hn hd (by exact_mod_cast hD) (Nat.floor_le (by positivity)))

theorem two_stage (hμ : μ ∈ ArrayLaw.domain n) (hlog : 10^5 ≤ log (n:ℝ))
    (hs : Sparse n) (hd : 10^108 ≤ n) (X : Right n → Ω n l → ℝ)
    (hlocal : ∀ v, (H.scheme hl).Local (zone v.val (J n+6)) (region v) (X v))
    (hb : ∀ v z, 0 ≤ X v z ∧ X v z ≤ exp (0.0001*n))
    (hc : ∀ v α, (H.scheme hl).conditional μ (X v) α ≤ 4*((J n:ℝ)+1)) :
    Height.mass ((H.scheme hl).w μ) (fun z => (Fintype.card (Right n):ℝ)/1000 ≤
      |(∑ v, X v z) - ∑ v, ∑ w, (H.scheme hl).w μ w * X v w|) ≤
      2*exp (-19*(n:ℝ)) := by
  obtain ⟨hA,hB⟩ := H.both
  exact combine (fun _ : Tu n l => uniform (Tu n l))
    (fun α => product ((H.scheme hl).draw μ α))
    (fun z => ∑ v, X v z) (fun α => ∑ v, (H.scheme hl).conditional μ (X v) α)
    (∑ v, ∑ w, (H.scheme hl).w μ w * X v w) _ _
    (fun _ => (uniform_pos _).le) (sum_uniform _)
    (fun α => product_nonneg ((H.scheme hl).draw_nonneg hμ α))
    (fun α => product_sum ((H.scheme hl).sum_draw hμ α)) (exp_pos _).le
    (H.tuple_tail hl hμ hlog hs hd X hlocal (fun v z => (hb v z).1) hc)
    (H.draws_tail hl hμ hd X hlocal hb)

end Input
end Cube1035.Model
end

/- Close -/
section
namespace Cube1035.Model.Input
open Finset Draw Levels Rows Height Real Filter
noncomputable section
variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14) {μ : Right n → ℝ}

/-- Apply the two-stage tail to both laws and every ordered pair. -/
theorem eq27 (hk : 10^14 ≤ k+1) (hμ : μ ∈ ArrayLaw.domain n)
    (hlog : 10^5 ≤ log (n:ℝ)) (hs : Sparse n) (hd : 10^108 ≤ n) :
    mass ((H.scheme hl).w μ) (fun z => ¬ (H.L hl).nearMean μ z) ≤ 1/4 := by
  have hb (z) : Bounded ((H.L hl).data μ z) μ :=
    fun v x b c => ((H.L hl).k z v x).entry_bounds μ (ArrayLaw.positive μ hμ)
      ((H.regular_decoder hl v (readAt v x) z).1 μ hμ) b c
  refine (H.L hl).near_union μ H.hn hμ ((H.probability_law hl).1 μ hμ).1 ?_ ?_
  · intro b c
    exact H.two_stage hl hμ hlog hs hd ((H.L hl).stat μ ((H.L hl).original μ) b c)
      (fun v => H.original_local hl hμ v b c)
      (fun v z => mean_bounds (H.p_nonneg hl z hμ) (H.p_sum hl z hμ) (hb z) b c v)
      (fun v => H.original_cond hl hk hμ v b c)
  · intro b c
    refine H.two_stage hl hμ hlog hs hd ((H.L hl).stat μ ((H.L hl).adjusted μ) b c)
      (fun v => H.adjusted_local hl hμ v b c) ?_ ?_
    · exact fun v z => mean_bounds (p := (H.L hl).adjusted μ z)
        (fun i => (H.r_law hl H.t_pos z hμ i).1)
        (fun i => (H.r_law hl H.t_pos z hμ i).2.1) (hb z) b c v
    · intro v α
      exact (H.adjusted_cond hl hμ v b c α).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

theorem finish : Goal := by
  apply of_remaining
  have hg : ∀ᶠ n : ℕ in atTop, 10^5 ≤ log (n:ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  filter_upwards [sparse_eventually, eventually_ge_atTop (10^108:ℕ), hg] with n hs hd hlog
  intro H k hl hk μ hμ
  exact ⟨H.eq22 hl hk hμ, fun v => H.eq23 hl μ v hk hμ hd,
    H.rows_good hl hk hμ hlog hs, H.eq27 hl hk hμ hlog hs hd⟩

end
end Cube1035.Model.Input
end


theorem Conjectures.Erdos.P1035 : ((
open scoped Classical in
letI := Classical.propDecidable;
∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ G : SimpleGraph (Fin (2 ^ n)), ∀ [DecidableRel G.Adj],
  (∀ v, (1 - c) * 2 ^ n < (G.degree v : ℝ)) →
  ∃ f : (Fin n → Bool) ↪ Fin (2 ^ n), ∀ u v,
    (Finset.univ.filter (fun i => u i ≠ v i)).card = 1 → G.Adj (f u) (f v)
)) := by
  exact Cube1035.Model.Input.finish
