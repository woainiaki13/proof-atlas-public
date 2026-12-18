import Conjectures.Erdos.P1035.Information

/- RowHeight -/
section
/-! Counts of odd rows with positive height and of even vertices adjacent
to such rows.  No independence is needed for either count. -/
namespace Cube1035.Model.Input
open Finset Draw Levels Rows Real Height
open scoped Classical
noncomputable section

private theorem count_markov {X V : Type} [Fintype X] [Fintype V] [Nonempty V]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (S : X → Finset V) {d : ℝ} (hd : 0 < d)
    (hp : ∀ v, mass w (fun x => v ∈ S x) ≤ 1/20 / d) :
    mass w (fun x => (Fintype.card V : ℝ) / d < (S x).card) ≤ 1/20 := by
  have h :
      (∑ x, w x * ((S x).card:ℝ)) = ∑ v : V, mass w (fun x => v ∈ S x) := by
    unfold mass
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    conv_lhs => rw [← univ_inter (S x),← filter_mem_eq_inter, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ S x <;> simp [hv]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (Fintype.card V : ℝ) / d)
  refine le_trans ?_ ((h.trans_le (sum_le_sum fun v _ => hp v)).trans_eq ?_)
  · unfold mass
    rw [sum_mul]
    refine sum_le_sum fun x _ => ?_
    split
    · next h => exact mul_le_mul_of_nonneg_left h.le (hw x)
    · rw [zero_mul]
      exact mul_nonneg (hw x) (Nat.cast_nonneg _)
  · rw [sum_const, card_univ, nsmul_eq_mul]
    ring

variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14) (hk : 10^14 ≤ k+1)
    {μ : Right n → ℝ}

def raised (z : Ω n (k+1)) : Finset (Left n) :=
  univ.filter fun u => 1 ≤ H.ht z u.val

def touched (z : Ω n (k+1)) : Finset (Right n) :=
  univ.filter fun v => ∃ u ∈ neigh v, 1 ≤ H.ht z u.val

@[simp] theorem mem_raised {z : Ω n (k+1)} {u : Left n} :
    u ∈ H.raised z ↔ 1 ≤ H.ht z u.val := by simp [raised]

@[simp] theorem mem_touched {z : Ω n (k+1)} {v : Right n} :
    v ∈ H.touched z ↔ ∃ u ∈ neigh v, 1 ≤ H.ht z u.val := by simp [touched]

include hk

private theorem raised_one (hμ : μ ∈ ArrayLaw.domain n) (u : Left n) :
    mass ((H.scheme hl).w μ) (fun z => 1 ≤ H.ht z u.val) ≤ 1 / (n:ℝ)^3 := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) H.hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl' : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn)
  refine (H.tail hl hk hμ u.val 1 le_rfl).trans ?_
  have he : exp (-((3:ℕ) * log (n : ℝ))) = 1 / (n:ℝ)^3 := by
    rw [exp_neg, exp_nat_mul, exp_log hn', one_div]
  rw [←he, exp_le_exp]
  norm_num
  linarith only [q_lower n,hl']

theorem raised_tail (hμ : μ ∈ ArrayLaw.domain n) :
    mass ((H.scheme hl).w μ) (fun z => (Fintype.card (Left n) : ℝ) / (n:ℝ)^2 <
      (H.raised z).card) ≤ 1/20 := by
  obtain ⟨hA,hB⟩ := H.both
  have hn : (20:ℝ) ≤ n := by exact_mod_cast (le_trans (by decide) H.hn : 20 ≤ n)
  have hp : 0 < (n:ℝ) := by linarith
  refine count_markov _ ((H.scheme hl).w_nonneg hμ) H.raised (by positivity) fun u => ?_
  refine le_trans (le_of_eq ?_) ((H.raised_one hl hk hμ u).trans ?_)
  · refine sum_congr rfl fun z _ => ?_
    by_cases hu : 1 ≤ H.ht z u.val <;> simp [hu]
  · rw [show (n:ℝ)^3 = n*(n:ℝ)^2 by ring, ←div_div]
    exact div_le_div_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) hn) (by positivity)

theorem touched_tail (hμ : μ ∈ ArrayLaw.domain n) :
    mass ((H.scheme hl).w μ) (fun z => (Fintype.card (Right n) : ℝ) / 100 <
      (H.touched z).card) ≤ 1/20 := by
  obtain ⟨hA,hB⟩ := H.both
  have hn : (1000000:ℝ) ≤ n := by exact_mod_cast H.hn
  have hp : 0 < (n:ℝ) := by linarith
  refine count_markov _ ((H.scheme hl).w_nonneg hμ) H.touched (by norm_num) fun v => ?_
  refine (mass_cover _ ((H.scheme hl).w_nonneg hμ) (neigh v) _
    (fun u z => 1 ≤ H.ht z u.val) fun _ h => H.mem_touched.mp h).trans ?_
  refine (sum_le_sum fun u _ => H.raised_one hl hk hμ u).trans ?_
  rw [sum_const,card_neigh,nsmul_eq_mul,show (n:ℝ)^3 = n*(n:ℝ)^2 by ring,←div_div,
    ←mul_div_assoc,mul_div_cancel₀ _ hp.ne']
  have h2 := le_self_pow₀ (show (1:ℝ) ≤ n by linarith) (by decide : 2 ≠ 0)
  rw [div_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

end
end Cube1035.Model.Input
end

/- ReachBayes -/
section
/-! A test function version of the fixed-panel posterior identity, §3. -/
namespace Cube1035.Draw.Panel
open Finset Balance Rows Posterior

variable {K I A B : Type} {k : ℕ} [Fintype A] [Fintype B] [DecidableEq K]
variable {s : Scheme K I A B (k+1)} {g : K} {S : Finset I} (P : Panel s g (↥S))
variable [Fintype K] [Fintype I] [DecidableEq I] [DecidableEq A] [DecidableEq B]
variable [Nonempty A] [Nonempty B] {M : ℝ} {μ : B → ℝ}

private theorem row_formula (hμ : Admissible (1/10^40) M μ) (hl : ∀ i, P.loc i = i.val)
    (F : A → (A → ℝ) → ℝ) :
    ∑ z, s.w μ z * F (z.1 g 0) (P.row μ z) =
      ∑ β, uniform (Tuples K A (k+1)) *
        ∑ y, ∑ x, uniform (Fin (k+1) → A) * P.law β μ x y *
          F (x 0) (posterior (P.tilt β μ y)) := by
  let G (β : Tuples K A (k+1)) :=
    ∑ v, product (s.draw μ β) v * F (β g 0) (P.row μ (β,v))
  have hG (β : Tuples K A (k+1)) (x) :
      G (Function.update β g x) =
      ∑ y, P.law β μ x y * F (x 0) (posterior (P.tilt β μ y)) := by
    unfold G
    have he (v : I → Option (B × B)) :
        P.row μ (Function.update β g x,v) =
          posterior (P.tilt β μ (fun i => v i.val)) := by
      funext a
      exact congrArg (fun r => posterior r a) (P.tilt_update β μ x (fun i => v i.val))
    simp_rw [he, Function.update_self]
    rw [projected_sum (s.sum_draw hμ _) S (fun y => F (x 0) (posterior (P.tilt β μ y)))]
    simp only [law,product,hl]
  rw [Fintype.sum_prod_type]
  conv_lhs =>
    simp only [Scheme.w,mul_assoc,←mul_sum]
    rw [mul_sum]
  change ∑ β, uniform (Tuples K A (k+1)) * G β = _
  rw [resample g G]
  refine sum_congr rfl fun β _ => congrArg (fun y => uniform (Tuples K A (k+1)) * y) ?_
  simp_rw [hG, mul_sum, mul_assoc]
  rw [sum_comm]

/-- A test may depend on the full posterior row in addition to the hidden label. -/
theorem row_test (hμ : Admissible (1/10^40) M μ) (hl : ∀ i, P.loc i = i.val)
    (F : A → (A → ℝ) → ℝ) :
    ∑ z, s.w μ z * F (z.1 g 0) (P.row μ z) =
      ∑ z, s.w μ z * ∑ a, P.row μ z a * F a (P.row μ z) := by
  rw [P.row_formula hμ hl F, P.row_formula hμ hl (fun _ r => ∑ a, r a * F a r)]
  refine sum_congr rfl fun β _ => congrArg (fun y => uniform (Tuples K A (k+1)) * y) ?_
  refine sum_congr rfl fun y _ => ?_
  have hj (a : A) := Bayes.joint (P.law β μ) (P.scale β μ) (P.tilt β μ)
    (P.law_nonneg β hμ) (P.factorization β μ) y a
  rw [← sum_mul, mul_sum]
  unfold uniform
  simp_rw [← mul_assoc, hj, sum_mul]
  rw [sum_comm (f := fun a x =>
    (if x 0 = a then (1 / (Fintype.card (Fin (k+1) → A) : ℝ)) * P.law β μ x y else 0) *
      F a (posterior (P.tilt β μ y)))]
  simp [ite_mul]

end Cube1035.Draw.Panel
end

/- ReachRow -/
section
/-! For a fixed target b, the posterior cost of reaching its neighborhood. -/
namespace Cube1035.Model.Input

open Finset Draw Balance Rows Real
open scoped Classical
noncomputable section
variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14)

def row0 (z : Ω n (k+1)) (μ : Right n → ℝ) (u : Left n) :=
  (H.inspect hl u 0).row μ z

def access0 (z : Ω n (k+1)) (μ : Right n → ℝ) (v b : Right n) :=
  access (H.row0 hl z μ) H.R v b

def gate (b : Right n) (p : Left n → ℝ) : ℝ := ∑ a, if H.R a b then p a else 0

def reach (z : Ω n (k+1)) (μ : Right n → ℝ) (u : Left n) (b : Right n) :=
  H.gate b (H.row0 hl z μ u)

def keyHit (z : Ω n (k+1)) (g : Index n) (b : Right n) := H.R (z.1 g 0) b

def reachCost (z : Ω n (k+1)) (μ : Right n → ℝ) (u : Left n) (b : Right n) : ℝ :=
  if H.keyHit z (key u.val) b then -log (H.reach hl z μ u b) else 0

variable {μ : Right n → ℝ}

theorem row0_actual (hμ : μ ∈ ArrayLaw.domain n) {z : Ω n (k+1)}
    (hz : 0 < (H.scheme hl).w μ z) (u : Left n) :
    0 < H.row0 hl z μ u (z.1 (key u.val) 0) ∧ (∑ a, H.row0 hl z μ u a) = 1 := by
  obtain ⟨hA,hB⟩ := H.both
  have hw := (H.inspect hl u 0).weights z.1 hμ (observed u 0 z)
  have ha : z.1 (key u.val) 0 ∈ Panel.compatible H.R (observed u 0 z) := by
    apply Panel.mem_compatible.mpr
    intro i
    unfold observed
    cases he : z.2 i.val with
    | none => trivial
    | some p =>
      exact (H.scheme hl).active_fits hz i.val he
        (⟨key u.val, (mem_filter.mp i.property).2.2.1⟩,0)
  exact ⟨(hw.support _).mpr ha,hw.sum_one ⟨_,ha⟩⟩

theorem reach_nonneg (hμ : μ ∈ ArrayLaw.domain n) (z : Ω n (k+1)) (u : Left n) (b : Right n) :
    0 ≤ H.reach hl z μ u b := by
  obtain ⟨hA,hB⟩ := H.both
  refine sum_nonneg fun a _ => ?_
  split
  · exact (H.inspect hl u 0).row_nonneg hμ z a
  · exact le_rfl

theorem reach_pos (hμ : μ ∈ ArrayLaw.domain n) {z : Ω n (k+1)}
    (hz : 0 < (H.scheme hl).w μ z) (u : Left n) (b : Right n)
    (ha : H.keyHit z (key u.val) b) :
    0 < H.reach hl z μ u b ∧ H.reach hl z μ u b ≤ 1 := by
  obtain ⟨hA,hB⟩ := H.both
  have hn (a : Left n) : 0 ≤ H.row0 hl z μ u a := (H.inspect hl u 0).row_nonneg hμ z a
  obtain ⟨hp,hs⟩ := H.row0_actual hl hμ hz u
  unfold reach gate
  constructor
  · refine lt_of_lt_of_le ?_ (single_le_sum (fun a _ =>
      by split; exact hn a; exact le_rfl) (mem_univ (z.1 (key u.val) 0)))
    unfold keyHit at ha
    rwa [ite_eq_left ha]
  · exact le_trans (sum_le_sum fun a _ => by split; exact le_rfl; exact hn a) hs.le

theorem key_miss (hμ : μ ∈ ArrayLaw.domain n) (g : Index n) (b : Right n) :
    Height.mass ((H.scheme hl).w μ) (fun z => ¬ H.keyHit z g b) ≤ 1/10^200 := by
  obtain ⟨hA,hB⟩ := H.both
  let F := fun a => if H.R a b then (0:ℝ) else 1
  have hh : Height.mass ((H.scheme hl).w μ) (fun z => ¬ H.keyHit z g b) =
      ∑ z, (H.scheme hl).w μ z * F (z.1 g 0) := by
    refine sum_congr rfl fun z _ => ?_
    by_cases h : H.R (z.1 g 0) b <;> simp [keyHit,F,h]
  rw [hh,Fintype.sum_prod_type]
  simp only [Scheme.w, ← sum_mul, ← mul_sum, product_sum ((H.scheme hl).sum_draw hμ _),
    mul_one]
  rw [mul_sum, coordinate g (fun x : Fin (k+1) → Left n => F (x 0)),coordinate 0 F]
  have hm : (∑ a, uniform (Left n) * F a) =
      (missed (flip H.R) b : ℝ) * uniform (Left n) := by
    unfold missed
    rw [← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : H.R a b <;> simp [F,flip,h]
  rw [hm, uniform, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity),
    balanced (lt_of_lt_of_le (by decide) H.hn)]
  exact H.hb b

theorem reach_test (hμ : μ ∈ ArrayLaw.domain n) (u : Left n) (b : Right n) (f : ℝ → ℝ) :
    (∑ z, (H.scheme hl).w μ z *
        (if H.keyHit z (key u.val) b then f (H.reach hl z μ u b) else 0)) =
      ∑ z, (H.scheme hl).w μ z * (H.reach hl z μ u b * f (H.reach hl z μ u b)) := by
  obtain ⟨hA,hB⟩ := H.both
  let F := fun a p => if H.R a b then f (H.gate b p) else 0
  refine ((H.inspect hl u 0).row_test hμ (fun _ => rfl) F).trans ?_
  refine sum_congr rfl fun z _ => congrArg (fun t => (H.scheme hl).w μ z * t) ?_
  unfold reach
  conv_rhs => lhs; unfold gate
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : H.R a b <;> simp [F,h,row0]

theorem reach_loss (hμ : μ ∈ ArrayLaw.domain n) (u : Left n) (b : Right n) :
    ∑ z, (H.scheme hl).w μ z * (1 - H.reach hl z μ u b) ≤ 1/10^200 := by
  have h := H.reach_test hl hμ u b (fun _ => 1)
  simp only [mul_one] at h
  simp only [mul_sub, mul_one, sum_sub_distrib, ← h]
  rw [← sum_sub_distrib]
  refine le_trans (le_of_eq ?_) (H.key_miss hl hμ (key u.val) b)
  refine sum_congr rfl fun z _ => ?_
  by_cases h' : H.keyHit z (key u.val) b <;> simp [h']

private theorem log_cost_le (m : ℝ) (hm : 0 ≤ m) : m * -log m ≤ 1 - m := by
  rcases hm.eq_or_lt with h|h
  · simp [← h]
  have hh := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos h) hm
  rw [mul_sub,mul_one,mul_inv_cancel₀ h.ne'] at hh
  linarith only [hh]

theorem cost_mean (hμ : μ ∈ ArrayLaw.domain n) (u : Left n) (b : Right n) :
    ∑ z, (H.scheme hl).w μ z * H.reachCost hl z μ u b ≤ 1/10^200 := by
  unfold reachCost
  rw [H.reach_test hl hμ u b (fun x => -log x)]
  refine le_trans (sum_le_sum fun z _ => ?_) (H.reach_loss hl hμ u b)
  exact mul_le_mul_of_nonneg_left (log_cost_le _ (H.reach_nonneg hl hμ z u b))
    (((H.probability_law hl).1 μ hμ).1 z)

end
end Cube1035.Model.Input
end

/- ReachSite -/
section
/-! A key union bound and a single Markov estimate at one even vertex. -/
namespace Cube1035.Model
open Finset Draw Rows Real
open scoped Classical
noncomputable section
variable {n k : ℕ}

theorem neigh_key {u : Left n} {v : Right n} (hu : u ∈ neigh v) :
    key u.val ∈ nearby (key v.val) := by
  rw [mem_nearby, Keys.dist_comm]
  exact Keys.adjacent _ _ _ (mem_neigh.mp hu)

namespace Input
variable (H : Input n) (hl : k+1 ≤ 10^14) {μ : Right n → ℝ}

def failKeys (z : Ω n (k+1)) (v b : Right n) : Prop :=
  ∃ g ∈ nearby (key v.val), ¬ H.keyHit z g b

theorem failKeys_mass (hμ : μ ∈ ArrayLaw.domain n) (v b : Right n) :
    Height.mass ((H.scheme hl).w μ) (fun z => H.failKeys z v b) ≤ 1/100 := by
  refine (Height.mass_cover _ ((H.probability_law hl).1 μ hμ).1 (nearby (key v.val)) _
    (fun g z => ¬ H.keyHit z g b) (fun _ h => h)).trans ?_
  apply (sum_le_sum fun g _ => H.key_miss hl hμ g b).trans
  rw [sum_const, nsmul_eq_mul]
  have h : ((nearby (key v.val)).card : ℝ) ≤ 801 := by exact_mod_cast nearby_size (key v.val)
  linarith only [h]

theorem access0_cost (hμ : μ ∈ ArrayLaw.domain n) {z : Ω n (k+1)}
    (hz : 0 < (H.scheme hl).w μ z) (v b : Right n) (hk : ¬ H.failKeys z v b) :
    exp (-(∑ u ∈ neigh v, H.reachCost hl z μ u b)) = H.access0 hl z μ v b := by
  rw [← sum_neg_distrib, exp_sum]
  refine prod_congr rfl fun u hu => ?_
  have h : H.keyHit z (key u.val) b := by
    by_contra hn
    exact hk ⟨_,neigh_key hu,hn⟩
  rw [reachCost, ite_eq_left h, neg_neg, exp_log (H.reach_pos hl hμ hz u b h).1]
  rfl

theorem reachCost_nonneg (hμ : μ ∈ ArrayLaw.domain n) {z : Ω n (k+1)}
    (hz : 0 < (H.scheme hl).w μ z) (u : Left n) (b : Right n) :
    0 ≤ H.reachCost hl z μ u b := by
  unfold reachCost
  split
  · next h =>
    have ht := H.reach_pos hl hμ hz u b h
    exact neg_nonneg.mpr (log_nonpos ht.1.le ht.2)
  · exact le_rfl

theorem access0_bad (hμ : μ ∈ ArrayLaw.domain n) (v b : Right n) :
    Height.mass ((H.scheme hl).w μ) (fun z => H.access0 hl z μ v b < exp (-0.000001*n)) ≤
      1/20 := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) H.hn
  let w := (H.scheme hl).w μ
  let c := 0.000001*(n : ℝ)
  have hc : 0 < c := by unfold c; positivity
  have he : ∑ z, w z * ∑ u ∈ neigh v, H.reachCost hl z μ u b ≤ (n : ℝ) * (1/10^200) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine (sum_le_sum fun u _ => H.cost_mean hl hμ u b).trans_eq ?_
    rw [sum_const,card_neigh,nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ hc
  refine le_trans ?_ ((add_le_add
    (mul_le_mul_of_nonneg_left (H.failKeys_mass hl hμ v b) hc.le) he).trans ?_)
  · unfold Height.mass
    rw [mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    have hw : 0 ≤ w z := ((H.probability_law hl).1 μ hμ).1 z
    rcases hw.eq_or_lt with hw|hw
    · change c * (if _ then w z else 0) ≤ c * (if _ then w z else 0) + _
      simp [← hw]
    have hh : 0 ≤ w z * ∑ u ∈ neigh v, H.reachCost hl z μ u b :=
      mul_nonneg hw.le (sum_nonneg fun u _ => H.reachCost_nonneg hl hμ hw u b)
    split
    · next h =>
      by_cases hk : H.failKeys z v b
      · rw [ite_eq_left hk]
        exact le_add_of_nonneg_right hh
      rw [ite_eq_right hk,mul_zero,zero_add,mul_comm]
      apply mul_le_mul_of_nonneg_left _ hw.le
      dsimp only at h
      rw [← H.access0_cost hl hμ hw v b hk, exp_lt_exp] at h
      unfold c
      linarith only [h]
    · rw [mul_zero]
      exact add_nonneg (mul_nonneg hc.le (by split; exact hw.le; exact le_rfl)) hh
  · unfold c
    linarith only [Nat.cast_nonneg (α := ℝ) n]

def reached (z : Ω n (k+1)) (μ : Right n → ℝ) (v b : Right n) : ℝ :=
  if exp (-0.000001*n) ≤ H.access0 hl z μ v b then 1 else 0

theorem reached_mean (hμ : μ ∈ ArrayLaw.domain n) (v b : Right n) :
    0.95 ≤ ∑ z, (H.scheme hl).w μ z * H.reached hl z μ v b := by
  have h : (∑ z, (H.scheme hl).w μ z * H.reached hl z μ v b) +
      Height.mass ((H.scheme hl).w μ) (fun z => H.access0 hl z μ v b < exp (-0.000001*n)) = 1 := by
    unfold Height.mass
    rw [← sum_add_distrib, ← ((H.probability_law hl).1 μ hμ).2]
    refine sum_congr rfl fun z _ => ?_
    rcases lt_or_ge (H.access0 hl z μ v b) (exp (-0.000001*n)) with he | he
    · simp only [reached,ite_eq_left he,ite_eq_right he.not_ge,mul_zero,zero_add]
    · simp only [reached,ite_eq_left he,ite_eq_right he.not_gt,mul_one,add_zero]
  linarith only [h,H.access0_bad hl hμ v b]

end Input
end
end Cube1035.Model
end

/- Reach -/
section
/-! Concentrate the number of even sites reaching each b at level zero. -/
namespace Cube1035.Model
open Finset Draw Rows Real
noncomputable section
variable {n k : ℕ}

def consulted0 (v : Right n) : Finset (Triple n) :=
  (neigh v).biUnion fun u => consult u 0

lemma zone_neigh {u : Left n} {v : Right n} (hu : u ∈ neigh v) :
    zone u.val 2 ⊆ zone v.val 3 := by
  intro g hg
  apply mem_zone.mpr
  exact (Keys.dist_triangle _ (key u.val).val _).trans
    (Nat.add_le_add (mem_nearby.mp (neigh_key hu)) (mem_zone.mp hg))

lemma consulted0_keys {v : Right n} {i : Triple n} (hi : i ∈ consulted0 v) :
    nearby i.2.1 ⊆ zone v.val 3 := by
  obtain ⟨u,hu,hi⟩ := mem_biUnion.mp hi
  exact (consult_keys hi).trans (zone_neigh hu)

lemma consulted0_disjoint (v w : Right n)
    (h : ¬ close (fun x : Right n => x.val) 6 v w) :
    Disjoint (zone v.val 3) (zone w.val 3) ∧ Disjoint (consulted0 v) (consulted0 w) := by
  have hd : Disjoint (zone v.val 3) (zone w.val 3) := zone_disjoint fun h' => h (.inl h')
  refine ⟨hd,disjoint_left.mpr fun i hi hi' => ?_⟩
  have he : i.2.1 ∈ nearby i.2.1 := by simp
  exact disjoint_left.mp hd (consulted0_keys hi he) (consulted0_keys hi' he)

set_option maxRecDepth 4096 in
theorem reach_exp (hn : 1000000 ≤ n) {D : ℝ} (hd : 0 < D)
    (hD : D ≤ (Fintype.card (Right n) : ℝ) / (n : ℝ)^190) :
    2*exp (-(Fintype.card (Right n) : ℝ)*(1 / (n : ℝ)^41)^2 /
      (8*D*(n : ℝ)^2)) ≤ exp (-19*(n : ℝ)) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hN : 0 < (Fintype.card (Right n) : ℝ) := by
    rw [card_right (by omega)]
    positivity
  refine le_trans (le_of_eq ?_) (column_exp hn hN hd hD)
  congr 2
  field_simp

namespace Input
variable (H : Input n) (hl : k+1 ≤ 10^14) {μ : Right n → ℝ}

theorem reached_local (μ : Right n → ℝ) (v b : Right n) :
    (H.scheme hl).Local (zone v.val 3) (consulted0 v) (fun z => H.reached hl z μ v b) := by
  refine ⟨fun i hi => consulted0_keys hi, ?_⟩
  intro z z' hk hi
  have he : H.access0 hl z μ v b = H.access0 hl z' μ v b := by
    unfold access0 access
    refine prod_congr rfl fun u hu => ?_
    have hr : H.row0 hl z μ u = H.row0 hl z' μ u := by
      funext a
      exact (H.row_local hl μ u 0 a).2 z z' (fun g hg => hk g (zone_neigh hu hg))
        (fun i hi' => hi i (mem_biUnion.mpr ⟨u,hu,hi'⟩))
    rw [hr]
  simp only [reached,he]

def ReachMany (z : Ω n (k+1)) (μ : Right n → ℝ) (b : Right n) : Prop :=
  ∃ s : Finset (Right n), 0.85 * (Fintype.card (Right n) : ℝ) ≤ s.card ∧
    ∀ v ∈ s, exp (-0.000001*n) ≤ H.access0 hl z μ v b

theorem many_of_close (hμ : μ ∈ ArrayLaw.domain n) (z : Ω n (k+1)) (b : Right n)
    (hc : |(∑ v, H.reached hl z μ v b) -
        ∑ v, ∑ y, (H.scheme hl).w μ y * H.reached hl y μ v b| <
      (Fintype.card (Right n) : ℝ) * (1 / (n : ℝ)^41)) :
    H.ReachMany hl z μ b := by
  let s := univ.filter fun v => exp (-0.000001*n) ≤ H.access0 hl z μ v b
  refine ⟨s,?_,fun _ h => (mem_filter.mp h).2⟩
  have he : ∑ v, H.reached hl z μ v b = (s.card : ℝ) := by
    unfold reached
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hm := sum_le_sum (s := univ) fun v _ => H.reached_mean hl hμ v b
  rw [sum_const,card_univ,nsmul_eq_mul] at hm
  have hn : (1000000 : ℝ) ≤ n := by exact_mod_cast H.hn
  have ht : 1 / (n : ℝ)^41 ≤ 0.1 := by
    have hs : (10 : ℝ) ≤ (n : ℝ)^41 :=
      le_trans (by linarith only [hn]) (le_self_pow₀ (by linarith only [hn]) (by decide))
    exact (one_div_le_one_div_of_le (by norm_num) hs).trans (by norm_num)
  have h := mul_le_mul_of_nonneg_left ht
    (Nat.cast_nonneg (Fintype.card (Right n)) (α := ℝ))
  linarith only [h,hm,he,(abs_lt.mp hc).1]

theorem reach_tail (hμ : μ ∈ ArrayLaw.domain n) (hlog : 10^5 ≤ log (n:ℝ))
    (hs : Sparse n) (b : Right n) :
    Height.mass ((H.scheme hl).w μ) (fun z => ¬ H.ReachMany hl z μ b) ≤ exp (-19*(n : ℝ)) := by
  obtain ⟨hA,hB⟩ := H.both
  let pos : Right n → Word n := fun v => v.val
  have hp : Function.Injective pos := Subtype.val_injective
  have hn : 0 < n := lt_of_lt_of_le (by decide) H.hn
  have ha : ((6:ℕ) : ℝ) ≤ 1000 * log n := by push_cast; linarith only [hlog]
  obtain ⟨hd,hdegree⟩ := close_degree pos hp hn hs ha
  let X (v : Right n) (z : Ω n (k+1)) := H.reached hl z μ v b
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb (v : Right n) (z : Ω n (k+1)) : 0 ≤ X v z ∧ X v z ≤ (n : ℝ) := by
    unfold X reached
    split
    · exact ⟨zero_le_one,h1⟩
    · exact ⟨le_rfl, Nat.cast_nonneg _⟩
  have ht : 1 / (n : ℝ)^41 ≤ n := (div_le_self zero_le_one (one_le_pow₀ h1)).trans h1
  have h := (H.scheme hl).local_tail hμ (fun v => zone (pos v) 3) consulted0
    X (fun v => H.reached_local hl μ v b) (close pos 6) (close_symm pos 6) (close_refl pos 6)
    consulted0_disjoint hd hdegree
    (fun v => ∑ y, (H.scheme hl).w μ y * X v y) (fun _ => rfl) hb (by positivity) ht
  have hu := colDegree_le n
  rw [balanced hn] at hu
  rw [sum_filter] at h
  refine le_trans ?_ (h.trans (reach_exp H.hn (by exact_mod_cast hd) hu))
  refine sum_le_sum fun z _ => ?_
  split
  · next he =>
    split
    · exact le_rfl
    · next hx => exact (he (H.many_of_close hl hμ z b (lt_of_not_ge hx))).elim
  · split
    · exact (H.scheme hl).w_nonneg hμ z
    · exact le_rfl

theorem reach_bad (hμ : μ ∈ ArrayLaw.domain n) (hlog : 10^5 ≤ log (n:ℝ))
    (hs : Sparse n) :
    Height.mass ((H.scheme hl).w μ) (fun z => ¬ ∀ b, ∃ s : Finset (Right n),
      0.85 * (Fintype.card (Right n) : ℝ) ≤ s.card ∧
      ∀ v ∈ s, exp (-0.000001*n) ≤ H.access0 hl z μ v b) ≤ 1/20 := by
  refine (Height.mass_cover _ ((H.probability_law hl).1 μ hμ).1 univ _
    (fun b z => ¬ H.ReachMany hl z μ b) (fun z hz => ?_)).trans ?_
  · obtain ⟨b,hb⟩ := not_forall.mp hz
    exact ⟨b,mem_univ _,hb⟩
  apply (sum_le_sum fun b _ => H.reach_tail hl hμ hlog hs b).trans
  rw [sum_const,card_univ,nsmul_eq_mul,← balanced (lt_of_lt_of_le (by decide) H.hn)]
  exact (column_union H.hn).trans (by norm_num)

end Input
end
end Cube1035.Model
end

/- RowEvent -/
section
/-! Simultaneous row and access estimates in §3 after discarding positive
height rows and their neighboring even vertices. -/
namespace Cube1035.Model.Input
open Finset Draw Levels Rows Real Height
open scoped Classical
noncomputable section

private theorem mass_join {X : Type} [Fintype X] {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    {P Q : X → Prop} {a b : ℝ} (hp : mass w P ≤ a) (hq : mass w Q ≤ b) :
    mass w (fun x => P x ∨ Q x) ≤ a + b := by
  refine le_trans ?_ (add_le_add hp hq)
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases p : P x <;> by_cases q : Q x <;> simp [p,q,hw x]

variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14) {μ : Right n → ℝ}

private theorem discard_common {n : ℕ} (hn : 1 ≤ n) (S T : Finset (Left n))
    (hs : 2 * (Fintype.card (Left n) : ℝ) * (n:ℝ)^(-0.0001:ℝ) ≤ S.card)
    (ht : (T.card : ℝ) ≤ (Fintype.card (Left n) : ℝ) / (n:ℝ)^2) :
    1 ≤ t n * ((S \ T).card : ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hn'
  have hd : 1 / (n:ℝ)^2 ≤ (n:ℝ)^(-0.0001:ℝ) := by
    rw [rpow_def_of_pos hp,one_div,←exp_log hp,log_exp,←exp_nat_mul,←exp_neg,exp_le_exp]
    norm_num
    linarith only [log_nonneg hn']
  have he : (S.card : ℝ) ≤ ((S \ T).card : ℝ) + T.card := by
    exact_mod_cast card_le_card_sdiff_add_card (s := S) (t := T)
  have hT : (Fintype.card (Left n) : ℝ) * (n:ℝ)^(-0.0001:ℝ) ≤ ((S \ T).card : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hd
      (Nat.cast_nonneg (α := ℝ) (Fintype.card (Left n)))
    rw [← mul_div_assoc,mul_one] at h
    linarith only [hs,ht,he,h]
  have hN : 0 < (Fintype.card (Left n) : ℝ) := by
    rw [balanced hn, card_right hn]
    positivity
  have ha := rpow_pos_of_pos hp (0.0001:ℝ)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hT
    (show 0 ≤ t n by unfold t; positivity))
  rw [t,rpow_neg hp.le,←mul_assoc,div_mul_cancel₀ _ hN.ne',mul_inv_cancel₀ ha.ne']

private theorem overlaps_of_counts (hk : 10^14 ≤ k+1)
    (hμ : μ ∈ ArrayLaw.domain n) (hlog : 10^5 ≤ log (n:ℝ)) (z : Ω n (k+1))
    (hc : ∀ a, 1 - H.Δ hl μ a ≤ ∑ u, H.p hl z μ u a ∧
      (∑ u, H.p hl z μ u a) ≤ 1 + 2 / (n : ℝ)^40)
    (ho : ¬ ∃ a b, ((H.common z a b).card : ℝ) <
      2 * (Fintype.card (Left n) : ℝ) * (n:ℝ)^(-0.0001:ℝ))
    (hr : ((H.raised z).card:ℝ) ≤ (Fintype.card (Left n):ℝ) / (n:ℝ)^2) :
    Overlaps (H.p hl z μ) (H.Δ hl μ) (t n) := by
  refine ⟨H.t_pos, H.t_le, H.p_nonneg hl z hμ, H.p_sum hl z hμ,
    H.delta_nonneg hl μ hμ, H.sum_delta_le hl μ hμ (H.bad_left_zero hl hk hμ),
    hc, ?_, H.hh hl hlog hμ z⟩
  intro a b
  refine ⟨H.common z a b \ H.raised z, discard_common (le_trans (by decide) H.hn) _ _
    (not_lt.mp fun h => ho ⟨a,b,h⟩) hr, ?_⟩
  intro u hu
  obtain ⟨hu,hz⟩ := mem_sdiff.mp hu
  have he : H.ht z u.val = 0 := Nat.eq_zero_of_not_pos (fun h => hz (H.mem_raised.mpr h))
  obtain ⟨ha,hb⟩ := (mem_filter.mp hu).2
  exact ⟨H.p_zero_lower hl hlog hμ he ha, H.p_zero_lower hl hlog hμ he hb⟩

private theorem reach_after_discard (μ : Right n → ℝ) (z : Ω n (k+1))
    (hr : ∀ b, ∃ s : Finset (Right n), 0.85 * (Fintype.card (Right n):ℝ) ≤ s.card ∧
      ∀ v ∈ s, exp (-0.000001*n) ≤ H.access0 hl z μ v b)
    (ht : ((H.touched z).card:ℝ) ≤ (Fintype.card (Right n):ℝ) / 100) :
    ∀ b, ∃ s : Finset (Right n), 0.8*(Fintype.card (Right n):ℝ) ≤ s.card ∧
      ∀ v ∈ s, exp (-0.000001*n) ≤ access (H.p hl z μ) H.R v b := by
  intro b
  obtain ⟨s,hs,hv⟩ := hr b
  refine ⟨s \ H.touched z,?_,?_⟩
  · have h : (s.card : ℝ) ≤ ((s \ H.touched z).card : ℝ) + (H.touched z).card := by
      exact_mod_cast card_le_card_sdiff_add_card (s := s) (t := H.touched z)
    linarith only [h,hs,ht,Nat.cast_nonneg (α := ℝ) (Fintype.card (Right n))]
  intro v hv'
  obtain ⟨hv',hn⟩ := mem_sdiff.mp hv'
  refine (hv v hv').trans_eq ?_
  unfold access0 access
  refine prod_congr rfl fun u hu => ?_
  have he : H.ht z u.val = (0 : Level n).val :=
    Nat.eq_zero_of_not_pos (fun h => hn (H.mem_touched.mpr ⟨u,hu,h⟩))
  rw [H.p_eq hl z he]
  rfl

/-- Five simultaneous tests suffice for the row event needed by the array
selection step. The input on access is evaluated before the height change. -/
theorem rows_good (hk : 10^14 ≤ k+1) (hμ : μ ∈ ArrayLaw.domain n)
    (hlog : 10^5 ≤ log (n:ℝ)) (hs : Sparse n) :
    mass ((H.scheme hl).w μ) (fun z => ¬(H.L hl).arrayGood H.R μ z) ≤ 1/4 := by
  have hw := ((H.probability_law hl).1 μ hμ).1
  have hc := H.columns_bad hl hμ (H.tail hl hk hμ) hlog hs
  have ho := H.overlap_tail hl hμ hlog hs
  have hreach := H.reach_bad hl hμ hlog hs
  have h := mass_join hw hc (mass_join hw ho (mass_join hw (H.raised_tail hl hk hμ)
    (mass_join hw (H.touched_tail hl hk hμ) hreach)))
  refine le_trans (mass_mono _ hw ?_) (h.trans (by norm_num))
  intro z hz
  by_contra hn
  simp only [not_or, not_not, not_lt] at hn
  obtain ⟨hc,ho,hr,ht,ha⟩ := hn
  exact hz ⟨H.overlaps_of_counts hl hk hμ hlog z hc ho hr,
    H.reach_after_discard hl μ z ha ht⟩

end
end Cube1035.Model.Input
end

/- Spatial -/
section
/-! Local dependence in §7. A witness that raises the height at a vertex
must be within Hamming distance J, so one more step covers all neighbors. -/

namespace Cube1035.Model
open Finset Draw Levels Rows
noncomputable section
variable {n k l : ℕ}

def region (v : Right n) : Finset (Triple n) :=
  univ.filter fun i => Keys.dist (key v.val).val i.2.1.val ≤ J n+5 ∧
    Height.ham v.val i.1 ≤ n/1000 + J n + 5

@[simp] theorem mem_region {v : Right n} {i : Triple n} :
    i ∈ region v ↔ Keys.dist (key v.val).val i.2.1.val ≤ J n+5 ∧
      Height.ham v.val i.1 ≤ n/1000 + J n + 5 := by simp [region]

theorem region_keys {v : Right n} {i : Triple n} (hi : i ∈ region v) :
    nearby i.2.1 ⊆ zone v.val (J n+6) := by
  intro a ha
  apply mem_zone.mpr
  exact (Keys.dist_triangle _ i.2.1.val _).trans
    ((Nat.add_le_add (mem_region.mp hi).1 (mem_nearby.mp ha)).trans (by omega))

theorem key_bound (x y : Word n) : Keys.dist (key x).val (key y).val ≤ Height.ham x y :=
  Keys.key_lipschitz (Keys.partition n) x y

theorem consult_region {v : Right n} {u : Left n} (hu : Height.ham v.val u.val ≤ J n+1)
    (j : Level n) : consult u j ⊆ region v := by
  intro i hi
  obtain ⟨_,hk,hd⟩ := (mem_filter.mp hi).2
  apply mem_region.mpr
  constructor
  · have hk' : Keys.dist (key u.val).val i.2.1.val ≤ 1 := by
      rw [Keys.dist_comm]
      exact mem_nearby.mp hk
    exact (Keys.dist_triangle _ (key u.val).val _).trans
      ((Nat.add_le_add ((key_bound _ _).trans hu) hk').trans (by omega))
  · exact (Height.ham_triangle _ u.val _).trans ((Nat.add_le_add hu hd).trans (by omega))

theorem pool_region {v w : Right n} (hw : Height.ham v.val w.val ≤ J n+1)
    (j : Level n) : pool w j ⊆ region v := by
  intro i hi
  obtain ⟨hk,_,hd⟩ := (mem_filter.mp hi).2
  apply mem_region.mpr
  constructor
  · rw [hk]
    exact (key_bound _ _).trans (hw.trans (by omega))
  · exact (Height.ham_triangle _ w.val _).trans ((Nat.add_le_add hw hd).trans (by omega))

theorem ham_neighbor {v : Right n} {u : Left n} (hu : u ∈ neigh v) :
    Height.ham v.val u.val ≤ 1 := by
  rw [Height.ham_comm]
  exact (show Height.ham u.val v.val = 1 from mem_neigh.mp hu).le

structure Agree (v : Right n) (z z' : Ω n l) : Prop where
  keys : ∀ a ∈ zone v.val (J n+6), z.1 a = z'.1 a
  pairs : ∀ i ∈ region v, z.2 i = z'.2 i

namespace Agree
variable {v : Right n}

theorem symm {z z' : Ω n l} (h : Agree v z z') : Agree v z' z :=
  ⟨fun a ha => (h.keys a ha).symm, fun i hi => (h.pairs i hi).symm⟩

theorem candidates_eq {z z' : Ω n l} (h : Agree v z z') {w : Right n}
    (hw : Height.ham v.val w.val ≤ J n+1) (j : Level n) :
    candidates w j z = candidates w j z' := by
  refine filter_congr fun i hi => ?_
  rw [h.pairs i (pool_region hw j hi)]

theorem picks_eq {z z' : Ω n l} (h : Agree v z z') (j : Level n) :
    picks v j z = picks v j z' := by
  have hv : Height.ham v.val v.val ≤ J n+1 := by simp
  rw [picks, picks, h.candidates_eq hv j]
  unfold takePairs
  split
  · next hs =>
    funext i
    have hi := (mem_filter.mp (slots_mem (candidates v j z') _ hs i)).1
    exact congrArg (fun t => Option.getD t (v,v)) (h.pairs _ (pool_region hv j hi))
  · rfl

variable {z z' : Ω n (k+1)} (h : Agree v z z') (H : Input n)

include h in
theorem bad_iff {x : Word n} (hx : Height.ham v.val x ≤ J n+1) (j : Level n) :
    H.bad z x j.val ↔ H.bad z' x j.val := by
  by_cases ho : oddWord x
  · let u : Left n := ⟨x,ho⟩
    have he : observed u j z = observed u j z' :=
      funext fun i => h.pairs i.val (consult_region (u := u) hx j i.property)
    rw [H.bad_left z u j, H.bad_left z' u j]
    simp only [Input.good, he]
  · let w : Right n := ⟨x,ho⟩
    rw [H.bad_right z w j, H.bad_right z' w j, h.candidates_eq (w := w) hx j]

include h in
theorem height_le {x : Word n} (hx : Height.ham v.val x ≤ 1) : H.ht z x ≤ H.ht z' x := by
  apply (Height.height_le_iff (J n) (H.bad z) x _).mpr
  intro y d hd hb
  by_cases hy : Height.ham x y ≤ J n
  · have hvy : Height.ham v.val y ≤ J n+1 :=
      (Height.ham_triangle _ x _).trans ((Nat.add_le_add hx hy).trans (by omega))
    exact (Height.height_le_iff (J n) (H.bad z') x _).mp le_rfl y d hd
      ((h.bad_iff H hvy ⟨d,Nat.lt_succ_of_le hd⟩).mp hb)
  · omega

include h in
theorem height_eq {x : Word n} (hx : Height.ham v.val x ≤ 1) : H.ht z x = H.ht z' x :=
  le_antisymm (h.height_le H hx) (h.symm.height_le H hx)

include h in
theorem event_iff (j : Level n) : H.event z v j ↔ H.event z' v j := by
  unfold Input.event
  rw [h.height_eq H (by simp : Height.ham v.val v.val ≤ 1)]
  refine and_congr_right fun _ => forall_congr' fun u => forall_congr' fun hu => ?_
  rw [h.height_eq H (ham_neighbor hu)]

include h in
theorem p_eq (hl : k+1 ≤ 10^14) (μ : Right n → ℝ) {u : Left n} (hu : u ∈ neigh v) :
    H.p hl z μ u = H.p hl z' μ u := by
  have hu' := ham_neighbor hu
  have hh := h.height_eq H hu'
  by_cases hb : H.ht z u.val ≤ J n
  · let j : Level n := ⟨_,Nat.lt_succ_of_le hb⟩
    rw [H.p_eq hl z (j := j) rfl, H.p_eq hl z' (j := j) hh.symm]
    funext a
    refine (H.row_local hl μ u j a).2 _ _ ?_ ?_
    · intro b hb'
      apply h.keys
      apply mem_zone.mpr
      exact (Keys.dist_triangle _ (key u.val).val _).trans
        ((Nat.add_le_add ((key_bound _ _).trans hu') (mem_zone.mp hb')).trans (by omega))
    · exact fun i hi => h.pairs _ (consult_region (hu'.trans (by omega)) j hi)
  · have hb' : ¬ H.ht z' u.val ≤ J n := by rw [← hh]; exact hb
    funext a
    simp only [Input.p, dite_eq_right hb, dite_eq_right hb']

include h in
theorem r_eq (hl : k+1 ≤ 10^14) (c : ℝ) (μ : Right n → ℝ) {u : Left n} (hu : u ∈ neigh v) :
    H.r hl c z μ u = H.r hl c z' μ u := by
  funext a
  simp only [Input.r, Transport.comparison, Transport.boosted, h.p_eq H hl μ hu]

end Agree
end
end Cube1035.Model
end

/- SpatialMean -/
section
/-!
Locality of the two empirical means in §7. The decoder integrates out the
optional draws at fixed auxiliary tuples. Projection then leaves only the
observed neighboring rows in the mean.
-/

namespace Cube1035.Model.Input
open Finset Draw Levels Rows Likelihood
noncomputable section
open scoped Classical

variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14) {μ : Right n → ℝ}

def ticket (μ : Right n → ℝ) (v : Right n) (j : Level n) (y : Reading n) (x : ListAt j)
    (z : Ω n (k+1)) : ℝ :=
  if H.event z v j ∧ picks v j z = x then
    ∏ i, H.r hl (t n) z μ (order v i).val (y i) else 0

theorem ticket_local (μ : Right n → ℝ) (v : Right n) (j : Level n)
    (y : Reading n) (x : ListAt j) :
    (H.scheme hl).Local (zone v.val (J n+6)) (region v) (H.ticket hl μ v j y x) := by
  refine ⟨fun _ hi => region_keys hi, ?_⟩
  intro z z' hu hv
  have h : Agree v z z' := ⟨hu,hv⟩
  have hf : (H.event z v j ∧ picks v j z = x) ↔ H.event z' v j ∧ picks v j z' = x := by
    rw [h.event_iff H j, h.picks_eq j]
  unfold ticket
  by_cases he : H.event z' v j ∧ picks v j z' = x
  · rw [ite_eq_left he, ite_eq_left (hf.mpr he)]
    refine prod_congr rfl fun i _ => ?_
    rw [h.r_eq H hl (t n) μ (order v i).property]
  · rw [ite_eq_right he, ite_eq_right (mt hf.mp he)]

theorem infer_conditional (μ : Right n → ℝ) (v : Right n) (j : Level n)
    (y : Reading n) (x : ListAt j) (α : Tu n (k+1)) :
    (H.infer hl α v j (t n) y).J μ x =
      (H.scheme hl).conditional μ (H.ticket hl μ v j y x) α := by
  change joint (H.restricted hl α v j μ) (H.readingLaw hl α v j (t n) μ) y x = _
  unfold joint Scheme.conditional
  refine sum_congr rfl fun b _ => ?_
  unfold restricted ticket readingLaw
  by_cases he : H.event (α,b) v j ∧ picks v j (α,b) = x
  · rw [ite_eq_left he, ite_eq_left he]
  · rw [ite_eq_right he, ite_eq_right he, zero_mul, mul_zero]

theorem infer_reads (hμ : μ ∈ ArrayLaw.domain n) (v : Right n) (j : Level n)
    (y : Reading n) (x : ListAt j) :
    Reads (zone v.val (J n+6)) (fun α => (H.infer hl α v j (t n) y).J μ x) := by
  obtain ⟨hA,hB⟩ := H.both
  intro α β he
  exact (H.infer_conditional hl μ v j y x α).trans
    (((H.scheme hl).conditional_local hμ (H.ticket_local hl μ v j y x) α β he).trans
      (H.infer_conditional hl μ v j y x β).symm)

theorem decoder_obs_eq (hμ : μ ∈ ArrayLaw.domain n) {v : Right n}
    {z z' : Ω n (k+1)} (h : Agree v z z') (y : Reading n) :
    (H.decoder hl z v y).obs μ = (H.decoder hl z' v y).obs μ := by
  by_cases he : ∃ j, H.event z v j
  · obtain ⟨j,hj⟩ := he
    rw [H.decoder_eq hl v j y z hj, H.decoder_eq hl v j y z' ((h.event_iff H j).mp hj)]
    have hJ : (H.infer hl z.1 v j (t n) y).J μ = (H.infer hl z'.1 v j (t n) y).J μ :=
      funext fun x => H.infer_reads hl hμ v j y x z.1 z'.1 h.keys
    exact congrArg (fun p : ListAt j → ℝ =>
      (⟨q n j.val, p, ref (Left n) n, ∑ x, p x⟩ : Observation (Right n))) hJ
  · have he' : ¬∃ j, H.event z' v j := fun ⟨j,hj⟩ => he ⟨j,(h.event_iff H j).mpr hj⟩
    rw [decoder, decoder, dite_eq_right he, dite_eq_right he']

theorem mean_reads (μ : Right n → ℝ) (v b c : Right n) (z : Ω n (k+1))
    (p : Mat n) (hp : ∀ i, ∑ a, p i a = 1) :
    mean p ((H.L hl).data μ z) μ b c v =
      ∑ y : Reading n, (∏ i, p (order v i).val (y i)) *
        entry μ ((H.decoder hl z v y).obs μ) b c := by
  let f := (order v).toEmbedding.trans (Function.Embedding.subtype _)
  exact injection_sum p hp f (fun y => entry μ ((H.decoder hl z v y).obs μ) b c)

theorem mean_local (hμ : μ ∈ ArrayLaw.domain n) (v b c : Right n)
    (p : Ω n (k+1) → Mat n)
    (hp : ∀ z i, ∑ a, p z i a = 1)
    (hs : ∀ z z', Agree v z z' → ∀ u ∈ neigh v, p z u = p z' u) :
    (H.scheme hl).Local (zone v.val (J n+6)) (region v)
      (fun z => mean (p z) ((H.L hl).data μ z) μ b c v) := by
  refine ⟨fun _ hi => region_keys hi, ?_⟩
  intro z z' hu hv
  have h : Agree v z z' := ⟨hu,hv⟩
  dsimp only
  rw [H.mean_reads hl μ v b c z _ (hp z), H.mean_reads hl μ v b c z' _ (hp z')]
  refine sum_congr rfl fun y _ => ?_
  rw [H.decoder_obs_eq hl hμ h y]
  refine congrArg (fun t => t * entry μ ((H.decoder hl z' v y).obs μ) b c)
    (prod_congr rfl fun i _ => ?_)
  rw [hs z z' h _ (order v i).property]

theorem original_local (hμ : μ ∈ ArrayLaw.domain n) (v b c : Right n) :
    (H.scheme hl).Local (zone v.val (J n+6)) (region v)
      (fun z => mean ((H.L hl).original μ z) ((H.L hl).data μ z) μ b c v) :=
  H.mean_local hl hμ v b c ((H.L hl).original μ) (fun z => H.p_sum hl z hμ)
    (fun _ _ h _ hu => h.p_eq H hl μ hu)

theorem adjusted_local (hμ : μ ∈ ArrayLaw.domain n) (v b c : Right n) :
    (H.scheme hl).Local (zone v.val (J n+6)) (region v)
      (fun z => mean ((H.L hl).adjusted μ z) ((H.L hl).data μ z) μ b c v) :=
  H.mean_local hl hμ v b c ((H.L hl).adjusted μ)
    (fun z i => (H.r_law hl H.t_pos z hμ i).2.1)
    (fun _ _ h _ hu => h.r_eq H hl (t n) μ hu)

end
end Cube1035.Model.Input
end

