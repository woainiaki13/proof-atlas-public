import Conjectures.Erdos.P66.Weights
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Analysis.SpecificLimits.Basic

/- MathLab, Erdős 66. See Fields for copyright, source and MIT license. -/

/- RemoteEndRows -/
section
/-! The zero shifts at the first four planes and the affine-line bound
at the last three planes. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

variable {F : Type*} [Field F] [Fintype F] {D : Tests F} {w : Planes F → ℝ}
    {U : Endo F} {C : ℝ} {l s : ℕ}

def SparseLines (D : Tests F) (C : ℝ) : Prop :=
  ∀ i, ∀ a b : F × F, b ≠ 0 →
    ((univ.filter fun t : F ↦ a + t • b ∈ D i).card : ℝ) ≤ C

theorem initial_mass (h : GoodMap w C U) (hc : 1 ≤ C) (hw : WeightBound w C)
    (hd : ∀ i, ((D i).card : ℝ) ≤ C * Fintype.card F) (v : Planes F) :
    mass w (live D 0 4 U v) ≤ 5*C^5*height (Fintype.card F)^3 * (Fintype.card F : ℝ)^12 := by
  let p := (Fintype.card F : ℝ)
  have hp : 1 ≤ p := by unfold p; exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F))
  have hh := height_one hp
  let B := fun i : Fin 4 ↦ D (i.castLE (by decide))
  let f := fun x ↦ project (l := 4) (by decide) U (v-x)
  have hs : live D 0 4 U v ⊆ univ.filter (fun x ↦ f x ∈ Fintype.piFinset B) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    have ha := (mem_filter.mp hx).2 (i.castLE (by decide)) i.isLt
    simpa [B,f,project,trunc_apply] using ha
  apply (mass_mono hw.nonneg hs).trans
  unfold mass
  rw [← sum_fiberwise_eq_sum_filter]
  calc
    _ ≤ ∑ _a ∈ Fintype.piFinset B, 5*C*height p^3*p^8 :=
      sum_le_sum fun a _ ↦ h.four hc hw v a
    _ ≤ (C*p)^4 * (5*C*height p^3*p^8) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (box_card B fun i ↦ hd _) (by positivity)
    _ = 5*C^5*height p^3*p^12 := by ring

omit [Fintype F] in
theorem remaining_plane (h : l+s = 16) (hu : Function.Injective U) {x y v : Planes F}
    (hne : y ≠ x)
    (he : prefixKey h.le U v x = prefixKey h.le U v y) :
    ∃ j : Fin s, U (y-x) (index h.le j) ≠ 0 := by
  have hne' : U (y-x) ≠ 0 := by
    rw [map_sub]
    exact sub_ne_zero.mpr (hu.ne hne)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne'
  have hli : l ≤ i.val := by
    by_contra! hl
    have hp := (trunc_eq_iff (start_le h.le) _ _).mp he i hl
    simp only [map_sub,Pi.sub_apply] at hp
    apply hi
    rw [map_sub,Pi.sub_apply]
    change U y i - U x i = 0
    exact sub_eq_zero.mpr (by simpa using hp.symm)
  let j : Fin s := ⟨i.val-l,by omega⟩
  have hij : index h.le j = i := Fin.ext (Nat.add_sub_of_le hli)
  exact ⟨j, by rw [hij]; exact hi⟩

theorem selected_line {h : l+s ≤ 16} {v x y : Planes F} {k : Row F s}
    {S : Finset (Planes F)} (hd : SparseLines D C)
    (hs : ∀ z ∈ S, window h D (U (v-z)) k)
    (j : Fin s) (hj : U (y-x) (index h j) ≠ 0) :
    ((S ∩ line x y).card : ℝ) ≤ C := by
  let i := index h j
  let a := U (v-x) i - k j
  let b := -U (y-x) i
  let T := univ.filter fun t : F ↦ a + t • b ∈ D i
  have hsub : S ∩ line x y ⊆ T.image (fun t ↦ x + t • (y-x)) := by
    intro z hz
    obtain ⟨hz',hz''⟩ := mem_inter.mp hz
    obtain ⟨t,_,rfl⟩ := mem_image.mp hz''
    refine mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    have he : a + t • b = U (v-(x+t • (y-x))) i - k j := by
      unfold a b
      rw [smul_neg, ← sub_eq_add_neg, sub_right_comm,sub_add_eq_sub_sub,
        map_sub U (v-x) (t • (y-x)),map_smul,Pi.sub_apply,Pi.smul_apply]
    rw [he]
    exact hs _ hz' j
  exact (Nat.cast_le.mpr ((card_le_card hsub).trans card_image_le)).trans
    (hd i a b (neg_ne_zero.mpr hj))

theorem final_row (h : GoodMap w C U) (hc : 1 ≤ C) (hw : WeightBound w C)
    (hu : Function.Injective U) (hd : SparseLines D C)
    (ht : tripleLimit C (Fintype.card F) 13 ≤ 1)
    (v : Planes F) (S : Finset (Planes F)) (a : Row F 13) (k : Row F 3) :
    mass w (rowPart (by decide) D U v S a k) ≤ 4*C^2 := by
  let T := rowPart (by decide) D U v S a k
  have he : ∀ x ∈ T, prefixKey (l := 13) (s := 3) (by decide) U v x = a :=
    fun _ hx ↦ (mem_filter.mp (mem_filter.mp hx).1).2
  have he' : ∀ x ∈ T, ∀ y ∈ T,
      project (l := 13) (by decide) U x = project (l := 13) (by decide) U y := by
    intro x hx y hy
    have hxy := (he x hx).trans (he y hy).symm
    simp only [prefixKey,map_sub,sub_right_inj] at hxy
    exact hxy
  have hT : localTriples w T ≤ 1 := (localTriples_le hw.nonneg _ T he').trans
    ((h.2 (13 : Fin 17) (by decide)).trans ht)
  have hc0 := zero_le_one.trans hc
  have hc2 := le_self_pow₀ hc (show 2 ≠ 0 by decide)
  rcases line_case hc0 hw.nonneg hw.point hT with h' | ⟨x,hx,y,hy,hne,ho⟩
  · exact h'.trans (by linarith only [hc,hc2])
  obtain ⟨j,hj⟩ := remaining_plane (l := 13) (s := 3) rfl hu hne ((he x hx).trans (he y hy).symm)
  have hl := selected_line (S := T) (v := v) (k := k) hd
    (fun _ hz ↦ (mem_filter.mp hz).2) j hj
  have hL := (mass_le_card hw.point (T ∩ line x y)).trans (mul_le_mul_of_nonneg_right hl hc0)
  change mass w T ≤ 4*C^2
  rw [← mass_split w T (line x y)]
  linarith only [hL,ho,hc,hc2]

end Erdos66.Remote
end
end

/- RemoteStep -/
section
/-! One simultaneous step of the projection table. The event family
consists of all old weights paired with all p^32 translated targets. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

def nextCoeff (C K : ℝ) (s : ℕ) := exp 2 * C^s * K + 500*C^2
def capacity (p K : ℝ) (n : ℕ) := K * height p^3 * p^n
def rowCap (p C : ℝ) (n : ℕ) := 5*C^2 * height p^2 * p^n

variable {p K C : ℝ} {n l s : ℕ}

theorem capacity_mean (hp : 1 ≤ p) (C K : ℝ) (n s : ℕ) :
    exp 2 * ((C/p)^s * capacity p K (n+s)) ≤ capacity p (nextCoeff C K s) n := by
  have h0 := zero_lt_one.trans_le hp
  have h1 := height_one hp
  unfold capacity nextCoeff
  have he : exp 2 * ((C/p)^s * (K * height p^3 * p^(n+s))) =
      exp 2 * C^s * K * height p^3 * p^n := by
    rw [div_pow,pow_add]
    field_simp
  rw [he,add_mul,add_mul]
  exact le_add_of_nonneg_right (by positivity)

theorem row_probability (hp : 1 ≤ p) (hc : 1 ≤ C) (hk : 0 ≤ K) (n s : ℕ) :
    exp ((1-2) * (capacity p (nextCoeff C K s) n / rowCap p C n)) ≤ exp (-(100*log p)) := by
  have hp' := zero_lt_one.trans_le hp
  have hc' := zero_lt_one.trans_le hc
  have hh := zero_lt_one.trans_le (height_one hp)
  have hb : 0 < rowCap p C n := by unfold rowCap; positivity
  rw [exp_le_exp,show (1:ℝ)-2 = -1 by norm_num,neg_one_mul,neg_le_neg_iff,le_div_iff₀ hb]
  calc
    _ ≤ 100*height p * rowCap p C n := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by unfold height; linarith) (by norm_num)) hb.le
    _ = 500*C^2 * height p^3 * p^n := by unfold rowCap; ring
    _ ≤ _ := by
      unfold capacity nextCoeff
      rw [add_mul,add_mul]
      exact le_add_of_nonneg_left (by positivity)

theorem row_union {Z : ℝ} (hp : 1 < p) (hz : Z ≤ (log p)^6) :
    Z*p^32 * exp (-(100*log p)) < 1 := by
  have hp' := zero_lt_one.trans hp
  have hz' := hz.trans (pow_le_pow_left₀ (log_nonneg hp.le) (log_le_self hp'.le) _)
  calc
    _ ≤ p^6*p^32 * exp (-(100*log p)) := by gcongr
    _ = exp (38*log p) * exp (-(100*log p)) := by
      rw [show (38:ℝ)*log p = log (p^38) by rw [log_pow]; norm_num,exp_log (by positivity)]
      ring
    _ < _ := by rw [← exp_add,exp_lt_one_iff]; linarith only [log_pos hp]

variable {J F : Type*} [Field F] [Fintype F]
    {S : Finset J} {W : J → Planes F → ℝ} {D : Tests F} {U : Endo F}

/-- A single family of shifts for the entire family of weights. -/
def BoundAt (S : Finset J) (W : J → Planes F → ℝ) (D : Tests F) (U : Endo F)
    (l n : ℕ) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∃ f : Shifts F, PrefixShift f ∧ ∀ j ∈ S, ∀ v,
    mass (W j) (live D f l U v) ≤ capacity (Fintype.card F) K n

def RowBound (S : Finset J) (W : J → Planes F → ℝ) (D : Tests F) (U : Endo F)
    (h : l+s ≤ 16) (n : ℕ) (C : ℝ) : Prop :=
  ∀ j ∈ S, ∀ v T a k, mass (W j) (rowPart h D U v T a k) ≤ rowCap (Fintype.card F) C n

theorem BoundAt.step (hp : 1 < (Fintype.card F : ℝ)) (hc : 1 ≤ C)
    (hs : (S.card : ℝ) ≤ (log (Fintype.card F))^6) (hw : ∀ j ∈ S, WeightBound (W j) C)
    (hd : ∀ i, ((D i).card : ℝ) ≤ C * Fintype.card F)
    (h : l+s ≤ 16) (hr : RowBound S W D U h n C) (hi : BoundAt S W D U l (n+s) K) :
    BoundAt S W D U (l+s) n (nextCoeff C K s) := by
  obtain ⟨hk,f,hf,hf'⟩ := hi
  have hc' := zero_lt_one.trans_le hc
  have hp' := zero_lt_one.trans hp
  have hh := zero_lt_one.trans_le (height_one hp.le)
  let T := S ×ˢ (univ : Finset (Planes F))
  let R := fun j : J × Planes F ↦ fun a k ↦
    mass (W j.1) (rowPart h D U j.2 (live D f l U j.2) a k)
  let z := fun _ : J × Planes F ↦ capacity (Fintype.card F) (nextCoeff C K s) n
  have ht : (T.card : ℝ) * exp (-(100*log (Fintype.card F))) < 1 := by
    rw [card_product,card_univ,plane_card,Nat.cast_mul,Nat.cast_pow]
    exact row_union hp hs
  have hb : 0 < rowCap (Fintype.card F) C n := by unfold rowCap; positivity
  have hR : ∀ j ∈ T, ∀ a k, R j a k ∈ Set.Icc (0 : ℝ) (rowCap (Fintype.card F) C n) := by
    intro j hj a k
    have hj' := (mem_product.mp hj).1
    exact ⟨mass_nonneg (hw _ hj').nonneg _,hr j.1 hj' _ _ _ _⟩
  have hm : ∀ j ∈ T, exp 2 * (∑ a, (∑ k, R j a k) / Fintype.card (Row F s)) ≤ z j := by
    intro j hj
    have hj' := (mem_product.mp hj).1
    refine le_trans ?_ (capacity_mean hp.le C K n s)
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact (row_mean h hd (hw _ hj').nonneg U j.2 _).trans
      (mul_le_mul_of_nonneg_left (hf' j.1 hj' j.2) (by positivity))
  obtain ⟨g,hg⟩ := uniform_choices R z hb (by norm_num : (0:ℝ) ≤ 2) hR hm
    (fun _ _ ↦ row_probability hp.le hc hk n s) ht
  refine ⟨by unfold nextCoeff; positivity,patch h f g,patch_prefix h hf g,?_⟩
  intro j hj v
  exact (live_le_rows h D f g U v (hw j hj).nonneg).trans
    (hg (j,v) (mk_mem_product hj (mem_univ v))).le

end Erdos66.Remote
end
end

/- RemoteProjectionBound -/
section
/-! The weighted projection estimate of §3, with an explicit coefficient
depending only on C. The exponent in log p is three. -/


open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Erdos66.Remote

def projectionCoeff (C : ℝ) : ℝ :=
  let k4 := 5*C^5
  let k7 := nextCoeff C k4 3
  let k8 := nextCoeff C k7 1
  let k9 := nextCoeff C k8 1
  let k11 := nextCoeff C k9 2
  let k13 := nextCoeff C k11 2
  nextCoeff C k13 3 * 8

def Ready (C : ℝ) (p : ℕ) : Prop :=
  5 ≤ p ∧ 1 ≤ log p ∧ tripleLimit C p 13 ≤ 1

variable {C : ℝ}

theorem projectionCoeff_nonneg (hc : 1 ≤ C) : 0 ≤ projectionCoeff C := by
  have hc' := zero_lt_one.trans_le hc
  unfold projectionCoeff nextCoeff
  dsimp only
  positivity

theorem eventually_ready (hc : 1 ≤ C) : ∀ᶠ p : ℕ in atTop, Ready C p := by
  have hlog : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (5 : ℕ),hlog.eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_triple_final hc)] with p hp hl ht
  exact ⟨hp,hl,ht⟩

variable {J F : Type*} [Field F] [Fintype F] {D : Tests F} {U : Endo F}
    {W : J → Planes F → ℝ} {S : Finset J}

theorem row_four (hc : 1 ≤ C) (hw : ∀ j ∈ S, WeightBound (W j) C)
    (hg : ∀ j ∈ S, GoodMap (W j) C U) (D : Tests F) :
    RowBound (l := 4) (s := 3) S W D U (by decide) 9 C := by
  intro j hj v T a k
  have hc' := zero_lt_one.trans_le hc
  have hc2 := le_self_pow₀ hc (show 2 ≠ 0 by decide)
  let p := (Fintype.card F : ℝ)
  have hp : 0 < p := by unfold p; positivity
  refine (mass_mono (hw j hj).nonneg (rowPart_cell _ _ _ _ _ _ _)).trans
    (((hg j hj).four hc (hw j hj) v a).trans ?_)
  calc
    5*C*height p^3*p^8 = 5*C*height p^2*(height p*p^8) := by ring
    _ ≤ 5*C^2*height p^2*(p*p^8) := by
      have hh := height_le hp
      have h0 := height_one (show 1 ≤ p by
        unfold p; exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F)))
      gcongr
    _ = rowCap p C 9 := by unfold rowCap; ring

theorem row_middle (hc : 1 ≤ C) (hw : ∀ j ∈ S, WeightBound (W j) C)
    (hg : ∀ j ∈ S, GoodMap (W j) C U) (D : Tests F)
    (i : Fin 17) (hi : i ∈ depths) (s n k : ℕ) (h : i.val+s ≤ 16) (hk : 1 ≤ k)
    (he : 48 ≤ 4*i.val+3*k) (hn : k ≤ n) :
    RowBound S W D U h n C := by
  intro j hj v T a r
  have hc' := zero_lt_one.trans_le hc
  have hc2 := le_self_pow₀ hc (show 2 ≠ 0 by decide)
  have hp : (1 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F))
  refine (mass_mono (hw j hj).nonneg (rowPart_cell _ _ _ _ _ _ _)).trans
    (((hg j hj).middle hc (hw j hj) hi hk he v a).trans ?_)
  unfold rowCap
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (show 4*C ≤ 5*C^2 by linarith only [hc,hc2]) (sq_nonneg _))
    (pow_le_pow_right₀ hp hn) (by positivity) (by positivity)

theorem row_last (hc : 1 ≤ C) (hw : ∀ j ∈ S, WeightBound (W j) C)
    (hg : ∀ j ∈ S, GoodMap (W j) C U) (hu : Function.Injective U)
    (hd : SparseLines D C) (ht : tripleLimit C (Fintype.card F) 13 ≤ 1) :
    RowBound (l := 13) (s := 3) S W D U (by decide) 0 C := by
  intro j hj v T a k
  have hp : (1 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F))
  refine (final_row (hg j hj) hc (hw j hj) hu hd ht v T a k).trans ?_
  rw [rowCap,pow_zero,mul_one]
  exact (show 4*C^2 ≤ 5*C^2 by linarith only [sq_nonneg C]).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (height_one hp)))

theorem shifts_exist (hc : 1 ≤ C) (hp : Ready C (Fintype.card F))
    (hs : (S.card : ℝ) ≤ (log (Fintype.card F))^6) (hw : ∀ j ∈ S, WeightBound (W j) C)
    (hd : ∀ i, ((D i).card : ℝ) ≤ C * Fintype.card F) (hl : SparseLines D C)
    (hu : Function.Injective U) (hg : ∀ j ∈ S, GoodMap (W j) C U) :
    ∃ f : Shifts F, PrefixShift f ∧ ∀ j ∈ S, ∀ v,
      mass (W j) (live D f 16 U v) ≤ projectionCoeff C * (log (Fintype.card F))^3 := by
  have hp' : 1 < (Fintype.card F : ℝ) := by
    exact_mod_cast (show 1 < Fintype.card F by exact lt_of_lt_of_le (by decide) hp.1)
  have hc' := zero_lt_one.trans_le hc
  have h4 : BoundAt S W D U 4 12 (5*C^5) := by
    refine ⟨by positivity,0,fun _ _ _ _ ↦ rfl,?_⟩
    exact fun j hj ↦ initial_mass (hg j hj) hc (hw j hj) hd
  have h7 := BoundAt.step hp' hc hs hw hd _ (row_four hc hw hg D) h4
  have h8 := BoundAt.step hp' hc hs hw hd _
    (row_middle hc hw hg D 7 (by decide) 1 8 7 (by decide) (by decide) (by decide) (by decide)) h7
  have h9 := BoundAt.step hp' hc hs hw hd _
    (row_middle hc hw hg D 8 (by decide) 1 7 6 (by decide) (by decide) (by decide) (by decide)) h8
  have h11 := BoundAt.step hp' hc hs hw hd _
    (row_middle hc hw hg D 9 (by decide) 2 5 4 (by decide) (by decide) (by decide) (by decide)) h9
  have h13 := BoundAt.step hp' hc hs hw hd _
    (row_middle hc hw hg D 11 (by decide) 2 3 2 (by decide) (by decide) (by decide) (by decide)) h11
  obtain ⟨hK,f,hf,hf'⟩ := BoundAt.step hp' hc hs hw hd _
    (row_last hc hw hg hu hl hp.2.2) h13
  let K := nextCoeff C (nextCoeff C (nextCoeff C (nextCoeff C (nextCoeff C
    (nextCoeff C (5*C^5) 3) 1) 1) 2) 2) 3
  have h0 : 0 ≤ K := hK
  have hh := height_one hp'.le
  have hb : height (Fintype.card F) ≤ 2 * log (Fintype.card F) := by
    unfold height
    linarith only [hp.2.1]
  refine ⟨f,hf,fun j hj v ↦ (hf' j hj v).trans ?_⟩
  change capacity (Fintype.card F) K 0 ≤ K*8 * (log (Fintype.card F))^3
  rw [capacity,pow_zero,mul_one]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hh) hb 3) h0).trans_eq
    (by ring)

/-- Lemma 3.1. The map and every row shift are selected before the
translated target v. No condition on the size of v is used. -/
theorem projection_estimate (hc : 1 ≤ C) (hp : Ready C (Fintype.card F))
    (hs : (S.card : ℝ) ≤ (log (Fintype.card F))^6) (hw : ∀ j ∈ S, WeightBound (W j) C)
    (hd : ∀ i, ((D i).card : ℝ) ≤ C * Fintype.card F) (hl : SparseLines D C) :
    ∃ (U : Planes F ≃ₗ[F] Planes F) (f : Shifts F), PrefixShift f ∧ ∀ j ∈ S, ∀ v,
      (∑ x, if accepts D f (U (v-x)) then W j x else 0) ≤
        projectionCoeff C * (log (Fintype.card F))^3 := by
  obtain ⟨U,hU⟩ := choose_linear hp.1 hc hs hw
  obtain ⟨f,hf,h⟩ := shifts_exist hc hp hs hw hd hl U.injective hU
  refine ⟨U,f,hf,?_⟩
  intro j hj v
  have he (z : Planes F) : passes D f 16 z ↔ accepts D f z :=
    ⟨fun h i ↦ h i i.isLt,fun h i _ ↦ h i⟩
  have h' := h j hj v
  simp only [mass,live,sum_filter,he] at h'
  exact h'

end Erdos66.Remote
end
end

/- RemoteWeights -/
section
/-! Weighted transport of old tests. All 32 borrows are allowed.
Multiplicities are retained in the transport even when the old points
or their translates have equal images. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

variable {q : ℕ} {P D : Finset ℕ} {F : Type*} [Field F]

def scale (q : ℕ) (P : Finset ℕ) : ℝ :=
  if (P.card : ℝ) ≤ √(q : ℝ) then 1 else √(q : ℝ) / P.card

theorem scale_pos (hq : 0 < q) (P : Finset ℕ) : 0 < scale q P := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  unfold scale
  split_ifs with h
  · exact zero_lt_one
  · exact div_pos (Real.sqrt_pos.mpr hq') ((Real.sqrt_nonneg _).trans_lt (lt_of_not_ge h))

theorem scale_bounds (q : ℕ) (P : Finset ℕ) : scale q P ∈ Set.Icc (0 : ℝ) 1 := by
  unfold scale
  split_ifs with h
  · exact ⟨zero_le_one,le_rfl⟩
  · have hs := (Real.sqrt_nonneg _).trans_lt (lt_of_not_ge h)
    exact ⟨by positivity, (div_le_one hs).mpr (le_of_not_ge h)⟩

theorem scale_total (q : ℕ) (P : Finset ℕ) : P.card * scale q P ≤ √(q : ℝ) := by
  unfold scale
  split_ifs with h
  · simpa using h
  · have hs := (Real.sqrt_nonneg _).trans_lt (lt_of_not_ge h)
    rw [mul_div_cancel₀ _ hs.ne']

theorem unscale {a b : ℝ} (hq : 0 < q) (hb : 0 ≤ b) (h : a*scale q P ≤ b) :
    a ≤ b * (1+P.card / √(q : ℝ)) := by
  have hsq : 0 < √(q : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)
  have hs : 1 ≤ (1+P.card / √(q : ℝ)) * scale q P := by
    unfold scale
    split_ifs with h'
    · rw [mul_one]
      exact le_add_of_nonneg_right (by positivity)
    · have hp := hsq.trans (lt_of_not_ge h')
      rw [add_mul, div_mul_div_cancel₀ hsq.ne', div_self hp.ne']
      exact le_add_of_nonneg_left (by positivity)
  rw [← mul_le_mul_iff_left₀ (scale_pos hq P), mul_assoc]
  exact h.trans (le_mul_of_one_le_right hb hs)

namespace Decoder

variable (R : Decoder F q)

def weight (P : Finset ℕ) (x : Planes F) : ℝ :=
  ∑ h ∈ R.H, ∑ y ∈ P, if R.π y + h = x then scale q P else 0

theorem weight_nonneg (P : Finset ℕ) (x : Planes F) : 0 ≤ R.weight P x :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by
    split_ifs <;> first | exact (scale_bounds q P).1 | exact le_rfl

theorem weight_le (hp : ∀ y ∈ P, y < q) (x : Planes F) :
    R.weight P x ≤ (R.H.card : ℝ) * R.K := by
  rw [weight, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun h _ ↦ ?_
  calc
    _ ≤ ∑ y ∈ P, if R.π y = x - h then (1 : ℝ) else 0 := by
      refine sum_le_sum fun y _ ↦ ?_
      simp only [← eq_sub_iff_add_eq]
      split_ifs <;> first | exact (scale_bounds q P).2 | exact le_rfl
    _ ≤ (R.K : ℝ) := by
      rw [sum_boole]
      exact Nat.cast_le.mpr ((card_le_card
        (filter_subset_filter _ (show P ⊆ range q from fun y hy ↦ mem_range.mpr (hp y hy)))).trans
          (R.size _))

variable [Fintype F]

theorem weight_sum (P : Finset ℕ) (g : Planes F → ℝ) :
    (∑ x, R.weight P x * g x) = ∑ y ∈ P, ∑ h ∈ R.H, scale q P * g (R.π y + h) := by
  simp only [weight,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun h _ ↦ ?_
  rw [sum_comm]
  simp

theorem weight_total (P : Finset ℕ) :
    (∑ x, R.weight P x) ≤ (R.H.card : ℝ) * √(q : ℝ) := by
  have h := R.weight_sum P (fun _ ↦ 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at h
  rw [h,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (scale_total q P) (Nat.cast_nonneg _)

/-- The ordinary target n ignores the slope indices. Each admissible pair
gives one actual borrow and contributes its full scaled weight. -/
theorem weighted_pairs (hd : ∀ x ∈ D, x < q) (hp : ∀ y ∈ P, y < q)
    {A : Planes F → Prop} (ha : ∀ x ∈ D, A (R.π x)) (n : ℕ) :
    (sumPairs D P n).card * scale q P ≤
      ∑ z, if A (R.π n - z) then R.weight P z else 0 := by
  let g := fun z ↦ if A (R.π n - z) then (1 : ℝ) else 0
  have hg (z : Planes F) : 0 ≤ g z := by unfold g; split_ifs <;> simp
  have he : (∑ z, if A (R.π n - z) then R.weight P z else 0) =
      ∑ z, R.weight P z * g z := by simp [g,mul_ite]
  rw [he,R.weight_sum,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum_of_injOn Prod.snd ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ h ⟨x',y'⟩ h' he
    have he₁ : x+y=n := (mem_filter.mp h).2
    have he₂ : x'+y'=n := (mem_filter.mp h').2
    change y=y' at he
    exact Prod.ext (show x=x' by omega) he
  · exact image_subset_iff.mpr fun _ h ↦ (mem_product.mp (mem_filter.mp h).1).2
  · rintro ⟨x,y⟩ h
    obtain ⟨h',he⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp h'
    obtain ⟨u,hu,hu'⟩ := R.borrow x (hd x hx) y (hp y hy)
    change x+y=n at he
    rw [he,← sub_add_eq_sub_sub] at hu'
    refine le_trans ?_ (single_le_sum (f := fun u ↦ scale q P * g (R.π y + u))
      (fun u _ ↦ mul_nonneg (scale_bounds q P).1 (hg _)) hu)
    simp [g,hu',ha x hx]
  · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (scale_bounds q P).1 (hg _)

theorem cyclic_of_weights (hq : 0 < q) (hd : ∀ x ∈ D, x < q) (hp : ∀ y ∈ P, y < q)
    {A : Planes F → Prop} (ha : ∀ x ∈ D, A (R.π x)) {B : ℝ} (hb : 0 ≤ B)
    (hw : ∀ v, (∑ z, if A (v - z) then R.weight P z else 0) ≤ B) :
    CyclicBound q P D (2*B * (1 + P.card / √(q : ℝ))) := by
  apply CyclicBound.swap
  intro v _
  have hs : cyclicPairs q D P v ⊆ sumPairs D P v ∪ sumPairs D P (v+q) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨⟨hx,hy⟩,he⟩ := mem_cyclicPairs.mp hxy
    change (x+y) % q = v at he
    have hm := mk_mem_product hx hy
    by_cases hl : x+y < q
    · rw [Nat.mod_eq_of_lt hl] at he
      exact mem_union_left _ (mem_filter.mpr ⟨hm,he⟩)
    · have hx' := hd x hx
      have hy' := hp y hy
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (show x+y-q<q by omega)] at he
      exact mem_union_right _ (mem_filter.mpr ⟨hm,show x+y=v+q by omega⟩)
  apply unscale hq (by positivity)
  have hcard := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hs).trans (card_union_le _ _))
  rw [Nat.cast_add] at hcard
  apply (mul_le_mul_of_nonneg_right hcard (scale_bounds q P).1).trans
  rw [add_mul, two_mul]
  exact add_le_add ((R.weighted_pairs hd hp ha v).trans (hw _))
    ((R.weighted_pairs hd hp ha (v+q)).trans (hw _))

end Decoder
end Erdos66.Remote
end
end

/- RemoteTests -/
section
/-! The old-set tests and the hash refinement of §4.3. The threshold for q
is chosen before the prime, the family of tests, and the accepted digit. -/


open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Erdos66.Remote

variable {F : Type*} [Field F] [Fintype F] {q M : ℕ} {C B : ℝ}
    {S : Finset (Finset ℕ)} {D : Finset ℕ}

/-- A retained color class may be subdivided at will. -/
theorem refined_class {K J : Type*} [Nonempty K] [DecidableEq J] {g : ℕ → K} {τ : ℕ → J} {P : Finset ℕ}
    (hr : ∀ x ∈ D, ∀ y ∈ D, τ x = τ y → g x = g y)
    (h : ∀ c, CyclicBound q P (hashClass D g c) B) (u : J) :
    CyclicBound q P (D.filter fun x ↦ τ x = u) B := by
  rcases (D.filter fun x ↦ τ x = u).eq_empty_or_nonempty with he | ⟨x,hx⟩
  · rw [he]
    exact (h (Classical.arbitrary K)).subsets (Subset.refl _) (empty_subset _)
  · obtain ⟨hx',he⟩ := mem_filter.mp hx
    apply (h (g x)).subsets (Subset.refl _)
    intro y hy
    obtain ⟨hy',he'⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy',hr y hy' x hx' (he'.trans he.symm)⟩

def HashAvailable (B : ℝ) (q : ℕ) : Prop :=
  ∀ (D : Finset ℕ) (S : Finset (Finset ℕ)), (S.card : ℝ) ≤ (log q)^5 →
    (∀ P ∈ S, ∀ y ∈ P, y < q) →
    (∀ P ∈ S, CyclicBound q P D (B*(log q)^3 * (1 + P.card / √(q : ℝ)))) →
    ∃ f : ℕ → Fin ((hashSize q)^2), ∀ P ∈ S, ∀ c,
      CyclicBound q P (hashClass D f c)
        (20*(log (log q))^2 + 20*(P.card / √(q : ℝ) / hashSize q))

structure TestScale (C : ℝ) (q p : ℕ) : Prop where
  ready : Ready C p
  pq : p ≤ q
  count : (log q)^5 ≤ (log p)^6
  hash : HashAvailable (2*projectionCoeff C) q

theorem scaled_tests {p : ℕ} (hp : 0 < p) (hl : (33 : ℝ)^5 ≤ log p)
    (hm : M ≤ p) (hq : q ≤ M*p^32) (hpq : p ≤ q) : (log q)^5 ≤ (log p)^6 := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_of_lt (hp.trans_le hpq)
  have h : (q : ℝ) ≤ (p : ℝ)^33 := by
    exact_mod_cast hq.trans ((Nat.mul_le_mul_right _ hm).trans_eq (pow_succ' p 32).symm)
  have h' := log_le_log (zero_lt_one.trans_le hq') h
  rw [log_pow,Nat.cast_ofNat] at h'
  calc
    _ ≤ (33*log p)^5 := pow_le_pow_left₀ (log_nonneg hq') h' _
    _ ≤ _ := by
      rw [mul_pow,pow_succ' _ 5]
      exact mul_le_mul_of_nonneg_right hl (pow_nonneg ((by norm_num : (0:ℝ) ≤ 33^5).trans hl) _)

theorem eventually_test_scale (hc : 1 ≤ C) (M : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℕ, p ≤ q → q ≤ M*p^32 → TestScale C q p := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ready hc).and
    ((eventually_ge_atTop M).and (log_nat_atTop.eventually_ge_atTop (33^5))))
  filter_upwards [eventually_hash_exists (2*projectionCoeff C),
    eventually_gt_atTop (M*N^32)] with q hh hq
  intro p hpq hqp
  have hn : N ≤ p := by
    by_contra! h
    exact not_lt_of_ge (hqp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le _))) hq
  obtain ⟨hp,hm,hl⟩ := hN p hn
  exact ⟨hp,hpq,scaled_tests ((by decide : 0 < 5).trans_le hp.1) hl hm hqp hpq,hh⟩

theorem sqrt_scaled (hm : 0 < M) (hq : q ≤ M*(Fintype.card F)^32) :
    √(q : ℝ) ≤ M * (Fintype.card F : ℝ)^16 := by
  have h : (M : ℝ) ≤ (M : ℝ)^2 := le_self_pow₀ (by exact_mod_cast Nat.one_le_of_lt hm) (by decide)
  calc
    _ ≤ √((M : ℝ)*(Fintype.card F : ℝ)^32) := Real.sqrt_le_sqrt (by exact_mod_cast hq)
    _ ≤ √(((M:ℝ)*(Fintype.card F : ℝ)^16)^2) := by
      rw [mul_pow,← pow_mul]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h (by positivity))
    _ = _ := Real.sqrt_sq (by positivity)

theorem Decoder.weightBound (R : Decoder F q)
    (hpoint : (R.H.card : ℝ) * R.K ≤ C)
    (htotal : (R.H.card : ℝ) * √(q : ℝ) ≤ C * (Fintype.card F : ℝ)^16)
    {P : Finset ℕ} (hp : P ⊆ range q) : WeightBound (R.weight P) C :=
  ⟨R.weight_nonneg P, fun x ↦ (R.weight_le (fun _ hy ↦ mem_range.mp (hp hy)) x).trans hpoint,
    (R.weight_total P).trans htotal⟩

/-- A single realization of U and f works for all supplied tests. The
optional hash is chosen only after the slope restrictions have been imposed. -/
theorem Decoder.choose (R : Decoder F q) (hc : 1 ≤ C)
    (hscale : TestScale C q (Fintype.card F))
    (hpoint : (R.H.card : ℝ) * R.K ≤ C)
    (htotal : (R.H.card : ℝ) * √(q : ℝ) ≤ C * (Fintype.card F : ℝ)^16)
    {A : Tests F} (ha : ∀ i, ((A i).card : ℝ) ≤ C * Fintype.card F)
    (hl : SparseLines A C) (hs : (S.card : ℝ) ≤ (log q)^5)
    (hp : ∀ P ∈ S, P ⊆ range q) :
    ∃ (U : Planes F ≃ₗ[F] Planes F) (f : Shifts F), PrefixShift f ∧
      ∀ D : Finset ℕ, (∀ x ∈ D, x < q) → (∀ x ∈ D, accepts A f (U (R.π x))) →
      ∃ g : ℕ → Fin ((hashSize q)^2),
        (∀ P ∈ S, CyclicBound q P D (2*projectionCoeff C*(log q)^3*(1 + P.card/√(q:ℝ)))) ∧
        ∀ P ∈ S, ∀ c, CyclicBound q P (hashClass D g c)
          (20*(log (log q))^2 + 20*(P.card/√(q:ℝ)/hashSize q)) := by
  obtain ⟨U,f,hf,h⟩ := projection_estimate hc hscale.ready (hs.trans hscale.count)
    (fun P hP ↦ R.weightBound hpoint htotal (hp P hP)) ha hl
  refine ⟨U,f,hf,?_⟩
  intro D hd hx
  have hq := Fintype.card_pos.trans_le hscale.pq
  have hp' : ∀ P ∈ S, ∀ y ∈ P, y < q := fun P hP _ hy ↦ mem_range.mp (hp P hP hy)
  have ha' := projectionCoeff_nonneg hc
  have hl' := zero_le_one.trans hscale.ready.2.1
  have hold : ∀ P ∈ S, CyclicBound q P D (2*projectionCoeff C*(log q)^3*(1+P.card/√(q:ℝ))) := by
    intro P hP
    refine (R.cyclic_of_weights hq hd (hp' P hP)
      (A := fun z ↦ accepts A f (U z)) hx (by positivity) (h P hP)).weaken ?_
    rw [← mul_assoc]
    have hlog := log_le_log (Nat.cast_pos.mpr (Fintype.card_pos (α := F)))
      (Nat.cast_le.mpr hscale.pq)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hl' hlog _) (by positivity)) (by positivity)
  obtain ⟨g,hg⟩ := hscale.hash D S hs hp' hold
  exact ⟨g,hold,hg⟩

end Erdos66.Remote
end
end

/- RemoteEncoding -/
section
/-! Specialization to the raw integer words of §4.2. The projection-map
coefficient is uniform in the prime, the target radix and all old tests. -/


open Finset Real Filter
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Digit

def volume (m : Fin 16 → ℕ) (f : ℕ) := (∏ i, m i) * f^33

def sourceCost (m : Fin 16 → ℕ) (f K : ℕ) : ℝ :=
  max 1 (max ((↑(2^32 : ℕ) : ℝ) * ↑(K * volume m f))
    (∑ i, (↑(m i * (m i+1)) : ℝ)))

theorem source_one (m : Fin 16 → ℕ) (f K : ℕ) : 1 ≤ sourceCost m f K :=
  le_max_left _ _

theorem source_raw (m : Fin 16 → ℕ) (f K : ℕ) :
    ((↑(2^32 : ℕ) : ℝ) * ↑(K * volume m f)) ≤ sourceCost m f K :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem source_plane (m : Fin 16 → ℕ) (f K : ℕ) (i : Fin 16) :
    (↑(m i * (m i+1)) : ℝ) ≤ sourceCost m f K :=
  (single_le_sum (f := fun i ↦ (↑(m i * (m i+1)) : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
    (mem_univ i)).trans ((le_max_right _ _).trans (le_max_right _ _))

variable {m : Fin 16 → ℕ} {f K q p : ℕ} {ε : ℝ} {S : Finset (Finset ℕ)}

theorem volume_pos (hm : ∀ i, 0 < m i) (hf : 0 < f) : 0 < volume m f :=
  Nat.mul_pos (prod_pos fun i _ ↦ hm i) (pow_pos hf _)

theorem raw_period (p : ℕ) (m : Fin 16 → ℕ) (f : ℕ) :
    Raw.pos p ((∏ i, m i)*f) f 32 = volume m f * p^32 := by
  rw [Raw.pos,volume,mul_pow]
  ring

theorem choose_encoding [Fact p.Prime] (hm : ∀ i, 0 < m i) (hf : 2 ≤ f) (hK : 0 < K)
    (A : Plane.Atlas m (ZMod p)) (ha : ∀ i, (A i).Good ε)
    (hscale : TestScale (sourceCost m f K) q p)
    (hq : q ≤ K * (volume m f * p^32)) (hs : (S.card : ℝ) ≤ (log q)^5)
    (hp : ∀ P ∈ S, P ⊆ range q) :
    ∃ E : Encoding m p, E.f = f ∧ E.A = A ∧ PrefixShift E.shifts ∧
      ∃ g : ℕ → Fin ((hashSize q)^2),
        (∀ P ∈ S, CyclicBound q P (E.D q)
          (2*projectionCoeff (sourceCost m f K)*(log q)^3*(1 + P.card/√(q:ℝ)))) ∧
        ∀ P ∈ S, ∀ c, CyclicBound q P (hashClass (E.D q) g c)
          (20*(log (log q))^2 + 20*(P.card/√(q:ℝ)/hashSize q)) := by
  have hf' : 0 < f := lt_of_lt_of_le (by decide) hf
  have hi : 0 < ∏ i, m i := prod_pos fun i _ ↦ hm i
  have hM := Nat.mul_pos hi hf'
  have hq' := hq
  rw [← raw_period] at hq'
  let R := Raw.decoder p ((∏ i,m i)*f) f K q hM hf' hq'
  let C := sourceCost m f K
  have hK' : R.K = K * volume m f := by
    change K * ((∏ i,m i)*f * f^32) = K * ((∏ i,m i)*f^33)
    ring
  have hH : (R.H.card : ℝ) * ↑(K * volume m f) ≤ C :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Raw.shifts_card p)) (Nat.cast_nonneg _)).trans
      (source_raw _ _ _)
  have hsize : q ≤ (K * volume m f) * Fintype.card (ZMod p)^32 := by
    rw [ZMod.card,Nat.mul_assoc]
    exact hq
  have ht : (R.H.card : ℝ) * √(q : ℝ) ≤ C * (Fintype.card (ZMod p) : ℝ)^16 := by
    have hs' := sqrt_scaled (Nat.mul_pos hK (volume_pos hm hf')) hsize
    refine (mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg R.H.card)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hH (by positivity)
  have hd : ∀ i, ((A i).domain.card : ℝ) ≤ C * Fintype.card (ZMod p) := by
    intro i
    have h := (Nat.cast_le (α := ℝ)).mpr (ha i).total
    rw [Nat.cast_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (source_plane m f K i) (Nat.cast_nonneg _))
  have hl : SparseLines (fun i ↦ (A i).domain) C := by
    intro i a b hb
    refine le_trans (le_of_eq ?_)
      ((Nat.cast_le.mpr ((ha i).line a b hb)).trans (source_plane m f K i))
    exact congrArg (fun T : Finset (ZMod p) ↦ (T.card : ℝ))
      (filter_congr_decidable univ (fun t ↦ a + t • b ∈ (A i).domain) _)
  have hscale' : TestScale C q (Fintype.card (ZMod p)) := by rw [ZMod.card]; exact hscale
  obtain ⟨U,r,hr,h⟩ := R.choose (source_one m f K) hscale'
    (by rw [hK']; exact hH) ht hd hl hs hp
  let E : Encoding m p := ⟨hm,f,hf,A,U,r⟩
  exact ⟨E,rfl,rfl,hr,h (E.D q) (fun _ hx ↦ (E.mem_D.mp hx).1) E.accepts⟩

end Erdos66.Remote
end
end

/- Factory -/
section
/-! The finite proposition, before the independent choice of any stage.
    The threshold and the constant are uniform in all supplied sets. -/


noncomputable section
open Finset Filter Real
open scoped Classical
namespace Erdos66.Digit
open Remote

def FiniteInput : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ q : ℕ in atTop,
    ∀ S : Finset (Finset ℕ), (S.card : ℝ) ≤ (log q)^5 →
      (∀ P ∈ S, P ⊆ range q) →
    ∃ A : Tile q, A.Good δ C ∧
      (∀ P ∈ S, CyclicBound q P A.D (C*(log q)^3*(1 + (P.card:ℝ)/√(q:ℝ)))) ∧
      ∀ P ∈ S, ∀ u : Fin q, CyclicBound q P (A.D.filter fun x ↦ A.τ x = u)
        (20*(log (log q))^2 + 20*((P.card:ℝ)/√(q:ℝ)/(hashSize q:ℝ)))

end Erdos66.Digit
end
end

/- RemoteFactory -/
section
/-! The finite proposition from a family of plane encodings. The order
of choices is δ, the fixed word parameters, the prime interval factor,
the total coefficient, the radix threshold, and finally the old sets. -/


open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Erdos66.Digit

open Remote

theorem WordInput.finiteInput (h : WordInput) : FiniteInput := by
  intro δ hd hd'
  obtain ⟨ε,_,m,f,B,k,a,hm,hf,hB,hk,ha,ht⟩ := h δ hd hd'
  have hv := volume_pos hm (show 0 < f by omega)
  have hv' := Nat.mul_pos hB hv
  obtain ⟨K,hK,hp⟩ := ap_inner_period hk ha hv' (show 0 < 32 by decide)
  have hK' := Nat.mul_pos (Nat.zero_lt_of_lt hK) hB
  obtain ⟨C,hC,hc⟩ := ht (K*B) hK'
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  let R := sourceCost m f (K*B)
  let C' := max C (2*projectionCoeff R)
  have hle : C ≤ C' := le_max_left _ _
  have hr : 2*projectionCoeff R ≤ C' := le_max_right _ _
  refine ⟨C',hC.trans hle,?_⟩
  filter_upwards [hp N, eventually_test_scale (source_one m f (K*B))
    ((K*B)*volume m f)] with q hp' hscale
  obtain ⟨p,hprime,hmod,hNp,hlo,hhi⟩ := hp'
  let : Fact p.Prime := ⟨hprime⟩
  obtain ⟨A,hA,hT⟩ := hN p hNp hmod
  have hpq : p ≤ q :=
    (Nat.le_self_pow (show 32 ≠ 0 by decide) p).trans
      ((Nat.le_mul_of_pos_left _ hv').trans hlo)
  have hlo' : B * (volume m f * p^32) ≤ q := by rw [← Nat.mul_assoc]; exact hlo
  have hhi' : q ≤ K*B * (volume m f * p^32) := by
    rw [Nat.mul_assoc,← Nat.mul_assoc B]
    exact hhi.le
  have hsc := hscale p hpq (by rw [Nat.mul_assoc]; exact hhi')
  intro S hs hS
  obtain ⟨E,hf',hA',hpre,g,hold,hg⟩ := choose_encoding hm hf hK' A hA hsc hhi' hs hS
  obtain ⟨T,hD,hgood,href⟩ := hT q hlo' hhi' E hf' hA' hpre g
  refine ⟨T,{ hgood with hi := hgood.hi.trans hle },?_,?_⟩
  · intro P hP
    rw [hD]
    have hlog : 0 ≤ log q := log_nonneg
      (by exact_mod_cast Nat.one_le_of_lt (hprime.pos.trans_le hpq))
    exact (hold P hP).weaken (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hr (by positivity)) (by positivity))
  · intro P hP u
    let : NeZero ((hashSize q)^2) := ⟨(pow_pos (hashSize_pos q) 2).ne'⟩
    rw [← hD] at hg
    exact refined_class (D := T.D) (g := g) (τ := T.τ) (P := P) href (hg P hP) u

end Erdos66.Digit
end
end

/- Word -/
section
/-! Labelled words are concatenated from the low end. The radix is
stored with the word, so cuts need no choices of temporary label types. -/


noncomputable section
open Finset
open scoped Classical
namespace Erdos66
open Digit

structure Word where
  q : ℕ
  tile : Tile q
  periodic : tile.Periodic

namespace Word
variable (A B C : Word)

def D := A.tile.D
def code (x : ℕ) := (A.tile.τ x).val

theorem pos : 0 < A.q := A.tile.pos
theorem lt (x : ℕ) (hx : x ∈ A.D) : x < A.q := A.tile.lt x hx
theorem code_lt (x : ℕ) : A.code x < A.q := (A.tile.τ x).isLt
theorem code_mod (x : ℕ) : A.code (x % A.q) = A.code x := congrArg Fin.val (A.periodic x)

theorem ext {A B : Word} (hq : A.q = B.q) (hd : ∀ x, x ∈ A.D ↔ x ∈ B.D)
    (hc : ∀ x, A.code x = B.code x) : A = B := by
  cases A with | mk q F hp =>
    cases B with | mk r G hp' =>
      dsimp only at hq
      subst r
      cases F with | mk p D d τ =>
        cases G with | mk p' D' d' τ' =>
          have hD : D = D' := Finset.ext hd
          have hτ : τ = τ' := funext fun x ↦ Fin.ext (hc x)
          subst D'
          subst τ'
          rfl

def join : Word := ⟨A.q * B.q,A.tile.join B.tile,A.periodic.join B.periodic⟩

@[simp] theorem join_q : (A.join B).q = A.q*B.q := rfl

theorem join_D : (A.join B).D = packSet A.q A.D B.D := rfl

theorem join_card : #(A.join B).D = #A.D * #B.D := Tile.join_card A.tile B.tile

theorem join_mem (x : ℕ) : x ∈ (A.join B).D ↔ x % A.q ∈ A.D ∧ x/A.q ∈ B.D := Tile.mem_join _ _

theorem join_code (x : ℕ) : (A.join B).code x = A.code x + A.q*B.code (x/A.q) := by
  change ((A.tile.join B.tile).τ x).val = _
  rw [Tile.join_val, A.periodic]
  rfl

theorem join_assoc : (A.join B).join C = A.join (B.join C) := by
  refine ext (mul_assoc _ _ _) ?_ ?_
  · intro x
    rw [join_mem, join_mem, join_mem, join_mem, join_q, Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),
      Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, and_assoc]
  intro x
  simp only [join_code, join_q, Nat.div_div_eq_div_mul]
  ring

def free (w : ℕ) : Word :=
  ⟨2^w,Tile.free _ (by positivity),Tile.periodic_free _⟩

@[simp] theorem free_q (w : ℕ) : (free w).q = 2^w := rfl
theorem free_D (w : ℕ) : (free w).D = range (2^w) := rfl
theorem free_code (w x : ℕ) : (free w).code x = x % (2^w) := rfl

theorem free_join (w r : ℕ) : (free w).join (free r) = free (w+r) := by
  refine ext (pow_add _ _ _).symm ?_ ?_
  · intro x
    rw [join_mem, free_D, free_D, free_D, free_q, mem_range, mem_range, mem_range,
      and_iff_right (Nat.mod_lt _ (by positivity : 0 < (2:ℕ)^w)), pow_add,
      Nat.div_lt_iff_lt_mul (by positivity), mul_comm ((2:ℕ)^r)]
  intro x
  rw [join_code, free_code, free_code, free_code, free_q, pow_add]
  simpa only [Nat.mod_mod_of_dvd x (dvd_mul_right ((2:ℕ)^w) ((2:ℕ)^r)),
    Nat.mod_mul_right_div_self] using Nat.mod_add_div (x % (2^w * 2^r)) (2^w)

theorem empty_join : (free 0).join A = A := by
  refine ext (by simp) ?_ ?_
  · intro x
    simp [join_mem, free_D, Nat.mod_one]
  intro x
  simp [join_code, free_code, Nat.mod_one]

theorem join_empty : A.join (free 0) = A := by
  refine ext (by simp) ?_ ?_
  · intro x
    rw [join_mem, free_D, pow_zero, mem_range, Nat.div_lt_iff_lt_mul A.pos, one_mul]
    exact ⟨fun ⟨h,hx⟩ ↦ (Nat.mod_eq_of_lt hx) ▸ h, fun h ↦
      ⟨by rw [Nat.mod_eq_of_lt (A.lt _ h)]; exact h,A.lt _ h⟩⟩
  intro x
  simp [join_code, free_code, Nat.mod_one]

/-- Product of the factors indexed by [x,x+w). -/
def gather (f : ℕ → Word) (x : ℕ) : ℕ → Word
  | 0 => free 0
  | w+1 => (gather f x w).join (f (x+w))

theorem gather_add (f : ℕ → Word) (x w r : ℕ) :
    gather f x (w+r) = (gather f x w).join (gather f (x+w) r) := by
  induction r with
  | zero => rw [gather, join_empty, add_zero]
  | succ r ih =>
    rw [← Nat.add_assoc, gather, gather, ih, join_assoc, Nat.add_assoc x w]

theorem gather_one (f : ℕ → Word) (x : ℕ) : gather f x 1 = f x := by
  rw [gather, gather, empty_join, add_zero]

theorem gather_eq {f g : ℕ → Word} {x w : ℕ} (h : ∀ i, x ≤ i → i < x+w → f i = g i) :
    gather f x w = gather g x w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [gather, gather, ih (fun i hi hi' ↦ h i hi (by omega)), h _ (by omega) (by omega)]

theorem gather_const {f : ℕ → Word} {x w n : ℕ}
    (h : ∀ i, x ≤ i → i < x+w → f i = free n) :
    gather f x w = free (w*n) := by
  induction w with
  | zero => rw [gather,zero_mul]
  | succ w ih =>
    rw [gather, ih (fun i hi hi' ↦ h i hi (by omega)), h _ (by omega) (by omega),
      free_join, Nat.succ_mul]

end Word
end Erdos66
end
end

/- Grid -/
section
/-! A reverse-order implementation of the grid. At each stage a single
block is free. The lower a groups have not yet been visited. A group has
length h and consists of s short digits of length l, with s = 1 or 2.
The 2r upper groups are already restricted. The top starts at m. -/


open Filter
namespace Erdos66

structure Grid where
  l : ℕ
  s : ℕ
  a : ℕ
  r : ℕ

namespace Grid
variable (g : Grid)

def h := g.s * g.l
def d := g.a + 1 + g.r
def m := (g.a + 1 + 2*g.r) * g.h
def low := g.a * g.h
def high := g.low + g.h
def width := g.a * g.s + 1 + 2*g.r

structure Valid (g : Grid) : Prop where
  split : g.s = 1 ∨ g.s = 2
  big : 8 ≤ g.d
  delayed : g.d ≤ g.l

def seed (B : ℕ → ℕ) : Grid := ⟨max 8 (B 8), 1, 7, 0⟩

def advance (B : ℕ → ℕ) (g : Grid) : Grid :=
  if 0 < g.a then {g with a := g.a - 1, r := g.r + 1}
  else if 2*g.d ≤ g.h ∧ B (2*g.d) ≤ g.h then ⟨g.h,1,2*g.d-1,0⟩
  else ⟨g.h,2,g.d-1,0⟩

def schedule (B : ℕ → ℕ) : ℕ → Grid
  | 0 => seed B
  | j+1 => advance B (schedule B j)

theorem d_pos : 0 < g.d := by unfold d; omega

theorem m_decomp : g.m = g.low + g.h + 2*g.r*g.h := by unfold m low; ring

theorem high_le : g.high ≤ g.m := by rw [m_decomp, high]; omega

theorem m_lo : g.d * g.h ≤ g.m :=
  Nat.mul_le_mul_right _ (show g.d ≤ g.a+1+2*g.r by unfold d; omega)

theorem m_hi : g.m + g.h ≤ 2*g.d*g.h := by
  rw [m, ← Nat.succ_mul]
  apply Nat.mul_le_mul_right
  unfold d
  omega

variable {g} (B : ℕ → ℕ)

namespace Valid
variable (v : g.Valid)
include v

theorem l_pos : 0 < g.l := (by decide : 0 < 8).trans_le (v.big.trans v.delayed)

theorem l_le : g.l ≤ g.h := Nat.le_mul_of_pos_left _ (by have := v.split; omega)

theorem h_pos : 0 < g.h := v.l_pos.trans_le v.l_le

theorem h_le : g.h ≤ 2*g.l := Nat.mul_le_mul_right _ (by have := v.split; omega)

theorem d_le : g.d ≤ g.h := v.delayed.trans v.l_le

theorem width_le : g.width ≤ 2*g.d := by
  unfold width d
  rcases v.split with h | h <;> rw [h] <;> omega

theorem m_square : g.m ≤ 2*g.h^2 := by
  refine (Nat.le_add_right _ _).trans (g.m_hi.trans ?_)
  rw [pow_two, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ v.d_le)

theorem next : (advance B g).Valid := by
  have hb := v.big
  have hd := v.delayed
  have hh := v.d_le
  unfold advance
  split_ifs with ha h
  · exact ⟨v.split, by dsimp [d]; unfold d at hb; omega, by dsimp [d]; unfold d at hd; omega⟩
  · exact ⟨Or.inl rfl,by simp only [d] at *; omega,by simp only [d] at *; omega⟩
  · exact ⟨Or.inr rfl,by simp only [d] at *; omega,by simp only [d] at *; omega⟩

theorem next_delay (h0 : B g.d ≤ g.l) : B (advance B g).d ≤ (advance B g).l := by
  have hb := g.d_pos
  unfold advance
  split_ifs with ha h
  · dsimp only [d]
    rw [show g.a - 1 + 1 + (g.r + 1) = g.d by unfold d; omega]
    exact h0
  · change B (2*g.d-1+1+0) ≤ g.h
    rw [show 2*g.d-1+1+0 = 2*g.d by omega]
    exact h.2
  · change B (g.d-1+1+0) ≤ g.h
    rw [show g.d-1+1+0 = g.d by omega]
    exact h0.trans v.l_le

omit v

theorem next_m : (advance B g).m = g.m + g.h := by
  have hd := g.d_pos
  unfold advance
  split_ifs with ha h
  · change (g.a-1+1+2*(g.r+1))*g.h = _
    rw [show g.a-1+1+2*(g.r+1) = (g.a+1+2*g.r)+1 by omega, Nat.succ_mul]
    rfl
  · change (2*g.d-1+1+2*0)*(1*g.h) = _
    rw [show 2*g.d-1+1+2*0 = (g.a+1+2*g.r)+1 by unfold d; omega,
      one_mul, Nat.succ_mul]
    rfl
  · change (g.d-1+1+2*0)*(2*g.h) = _
    rw [← mul_assoc, show (g.d-1+1+2*0)*2 = (g.a+1+2*g.r)+1 by unfold d; omega, Nat.succ_mul]
    rfl

theorem next_d : g.d ≤ (advance B g).d ∧ (advance B g).d ≤ 2*g.d := by
  unfold advance
  split_ifs <;> dsimp [d] <;> omega

theorem next_h : g.h ≤ (advance B g).h ∧ (advance B g).h ≤ 2*g.h := by
  unfold advance
  split_ifs <;> dsimp [h] <;> omega

end Valid

theorem valid_delay (j : ℕ) :
    (schedule B j).Valid ∧ B (schedule B j).d ≤ (schedule B j).l := by
  induction j with
  | zero =>
    exact ⟨⟨Or.inl rfl,le_rfl,le_max_left _ _⟩, le_max_right _ _⟩
  | succ j ih =>
    rw [schedule]
    exact ⟨ih.1.next B, ih.1.next_delay B ih.2⟩

theorem valid (j : ℕ) : (schedule B j).Valid := (valid_delay B j).1

theorem step (j : ℕ) :
    (schedule B (j+1)).m = (schedule B j).m + (schedule B j).h :=
  Valid.next_m B

theorem strict_m : StrictMono (fun j ↦ (schedule B j).m) :=
  strictMono_nat_of_lt_succ fun j ↦ by
    rw [step]
    exact Nat.lt_add_of_pos_right (valid B j).h_pos

theorem mono_h : Monotone (fun j ↦ (schedule B j).h) :=
  monotone_nat_of_le_succ fun j ↦ (Valid.next_h (g := schedule B j) B).1

theorem mono_d : Monotone (fun j ↦ (schedule B j).d) :=
  monotone_nat_of_le_succ fun j ↦ (Valid.next_d (g := schedule B j) B).1

end Grid
end Erdos66
end

/- GridGrowth -/
section
/-! The delays may be arbitrarily large. Every parameter is nevertheless
eventually attained, and a full interval is separated from the preceding cut. -/


open Filter
namespace Erdos66.Grid
variable (B : ℕ → ℕ)

theorem grow_h : Tendsto (fun j ↦ (schedule B j).h) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (2*n^2+1)] with j hj
  have hu := ((strict_m B).id_le j).trans (valid B j).m_square
  by_contra! h
  exact (not_lt_of_ge (hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le 2)))) hj

theorem grow_l : Tendsto (fun j ↦ (schedule B j).l) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [(grow_h B).eventually (eventually_ge_atTop (2*n))] with j hj
  have h : 2*n ≤ 2*(schedule B j).l := hj.trans (valid B j).h_le
  omega

theorem wrap_after (j : ℕ) : ∃ k ≥ j, (schedule B k).a = 0 := by
  have h (i : ℕ) (hi : i ≤ (schedule B j).a) :
      (schedule B (j+i)).a = (schedule B j).a - i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hle := ih (by omega)
      have hpos : 0 < (schedule B (j+i)).a := by omega
      rw [← Nat.add_assoc, schedule, advance, ite_eq_left hpos]
      dsimp only
      omega
  exact ⟨j+(schedule B j).a, Nat.le_add_right _ _, (h _ le_rfl).trans (Nat.sub_self _)⟩

theorem grow_d : Tendsto (fun j ↦ (schedule B j).d) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  induction n with
  | zero => exact Eventually.of_forall fun _ ↦ Nat.zero_le _
  | succ n ih =>
    obtain ⟨J,hJ⟩ := eventually_atTop.1
      (ih.and ((grow_h B).eventually (eventually_ge_atTop (max (2*n) (B (2*n))))))
    obtain ⟨k,hk,hwrap⟩ := wrap_after B J
    obtain ⟨hd,hh⟩ := hJ k hk
    have he : n+1 ≤ (schedule B (k+1)).d := by
      rcases hd.eq_or_lt with hd | hd
      · change n = (schedule B k).d at hd
        have hpos := (schedule B k).d_pos
        have h₁ : 2*(schedule B k).d ≤ (schedule B k).h ∧
            B (2*(schedule B k).d) ≤ (schedule B k).h := by
          rw [← hd]
          exact max_le_iff.mp hh
        rw [schedule, advance, ite_eq_right (show ¬ 0 < (schedule B k).a by omega), ite_eq_left h₁]
        change n+1 ≤ 2*(schedule B k).d-1+1+0
        omega
      · exact hd.trans_le ((mono_d B) (Nat.le_succ k))
    filter_upwards [eventually_ge_atTop (k+1)] with j hj
    exact he.trans (mono_d B hj)

def bits (j : ℕ) := (schedule B (j+2)).m

def X (j : ℕ) := 2^(bits B j)

theorem strict_bits : StrictMono (bits B) :=
  fun _ _ hij ↦ strict_m B (Nat.add_lt_add_right hij 2)

theorem strict_X : StrictMono (X B) :=
  fun _ _ hij ↦ Nat.pow_lt_pow_right (by decide : 1 < 2) (strict_bits B hij)

theorem X_pos (j : ℕ) : 0 < X B j := pow_pos (by decide : 0 < 2) _

theorem bits_step (j : ℕ) :
    bits B (j+1) = bits B j + (schedule B (j+2)).h := step B (j+2)

theorem X_step (j : ℕ) : X B (j+1) = X B j * 2^(schedule B (j+2)).h := by
  unfold X
  rw [bits_step, pow_add]

theorem gap_X (C : ℕ) : ∀ᶠ j in atTop, C * X B j + 2 ≤ X B (j+1) := by
  filter_upwards [(grow_h B).eventually (eventually_ge_atTop (C+2))] with j hj
  have he : C+2 ≤ 2^(schedule B (j+2)).h :=
    (hj.trans (mono_h B (Nat.le_add_right _ 2))).trans (Nat.lt_two_pow_self).le
  rw [X_step, mul_comm (X B j)]
  exact (show C*X B j+2 ≤ (C+2)*X B j by rw [add_mul]; have := X_pos B j; omega).trans
    (Nat.mul_le_mul_right _ he)

theorem m_bounds (j : ℕ) :
    let g := schedule B j
    g.m + 2*g.h ≤ bits B j ∧ bits B j ≤ g.m + 3*g.h ∧
      bits B (j+1) ≤ g.m + 7*g.h := by
  have h₁ : (schedule B (j+1)).h ≤ 2*(schedule B j).h :=
    (Valid.next_h (g := schedule B j) B).2
  have h₂ : (schedule B (j+2)).h ≤ 2*(schedule B (j+1)).h :=
    (Valid.next_h (g := schedule B (j+1)) B).2
  have h₃ : (schedule B j).h ≤ (schedule B (j+1)).h := mono_h B (Nat.le_succ _)
  rw [bits_step, bits, step B (j+1), step B j]
  dsimp only
  omega

theorem bits_bounds (j : ℕ) :
    let g := schedule B j
    g.d * g.h ≤ bits B j ∧ bits B (j+1) ≤ 3*g.d*g.h := by
  obtain ⟨h₁,_,h₂⟩ := m_bounds B j
  have h₃ := (schedule B j).m_hi
  have h₄ := Nat.mul_le_mul_right (schedule B j).h (valid B j).big
  have h₅ := (schedule B j).m_lo
  dsimp only
  simp only [mul_assoc] at h₃ ⊢
  omega

end Erdos66.Grid
end

/- GridSlots -/
section
/-! The lower partition and the actual boundaries of a stage. -/


namespace Erdos66.Grid
variable (g : Grid)

def Slot (x w : ℕ) : Prop :=
  (w = g.l ∧ g.l ∣ x ∧ x < g.low) ∨
  (w = g.h ∧ g.h ∣ x ∧ g.low ≤ x ∧ x < g.m)

def Restricted (x w : ℕ) : Prop := g.Slot x w ∧ x ≠ g.low

def Released (x w : ℕ) : Prop := g.m ≤ x ∨ (g.low ≤ x ∧ x+w ≤ g.high)

def Edge (y : ℕ) : Prop := ∀ x w, g.Slot x w → y ≤ x ∨ x+w ≤ y

def freeBits (y : ℕ) := min (y-g.low) g.h + (y-g.m)

theorem freeBits_mono : Monotone g.freeBits := by
  intro x y h
  unfold freeBits
  omega

theorem freeBits_m : g.freeBits g.m = g.h := by
  have := g.high_le
  unfold high at this
  unfold freeBits
  omega

theorem freeBits_top {x : ℕ} (hx : g.m ≤ x) :
    g.freeBits x = g.h + (x-g.m) := by
  have := g.high_le
  unfold high at this
  unfold freeBits
  omega

theorem h_dvd_low : g.h ∣ g.low := dvd_mul_left _ _
theorem h_dvd_high : g.h ∣ g.high := dvd_add g.h_dvd_low (dvd_refl _)
theorem h_dvd_m : g.h ∣ g.m := dvd_mul_left _ _
theorem l_dvd_h : g.l ∣ g.h := dvd_mul_left _ _

theorem between_multiples {w x y : ℕ} (hx : w ∣ x) (hy : w ∣ y) (h : x < y) :
    x + w ≤ y := by
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hy hx)
  omega

variable {g} {x y w z : ℕ}

theorem Slot.l_dvd (h : g.Slot x w) : g.l ∣ x :=
  h.elim (fun a ↦ a.2.1) (fun a ↦ g.l_dvd_h.trans a.2.1)

theorem Slot.range (h : g.Slot x w) (v : g.Valid) : g.l ≤ w ∧ w ≤ g.h := by
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact ⟨by first | exact le_rfl | exact v.l_le,
    by first | exact le_rfl | exact v.l_le⟩

theorem Slot.end_le (h : g.Slot x w) : x+w ≤ g.m := by
  rcases h with ⟨rfl,hx,hl⟩ | ⟨rfl,hx,_,hm⟩
  · have := between_multiples hx (g.l_dvd_h.trans g.h_dvd_low) hl
    have := g.high_le
    unfold high at this
    omega
  · exact between_multiples hx g.h_dvd_m hm

theorem Slot.unique (h : g.Slot x w) (h' : g.Slot x z) : w = z := by
  unfold Slot at h h'
  omega

theorem Slot.before (h : g.Slot x w) (h' : g.Slot y z) (hxy : x < y) : x+w ≤ y := by
  rcases h with ⟨rfl,hd,_⟩ | ⟨rfl,hd,hl,_⟩
  · exact between_multiples hd h'.l_dvd hxy
  · rcases h' with ⟨_,_,hl'⟩ | ⟨_,hd',_⟩
    · omega
    · exact between_multiples hd hd' hxy

theorem Slot.start_edge (h : g.Slot x w) : g.Edge x := by
  intro a b ha
  exact (le_or_gt x a).imp_right (ha.before h)

theorem Slot.end_edge (h : g.Slot x w) : g.Edge (x+w) := by
  intro a b ha
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · exact Or.inl (h.before ha hlt)
  · rw [h.unique ha]
    exact Or.inr le_rfl
  · have := ha.before h hgt
    omega

theorem edge_top (hm : g.m ≤ x) : g.Edge x :=
  fun _ _ h ↦ Or.inr (h.end_le.trans hm)

theorem edge_zero (g : Grid) : g.Edge 0 := fun _ _ _ ↦ Or.inl (Nat.zero_le _)

theorem Slot.cases (h : g.Slot x w) :
    g.Restricted x w ∨ (x = g.low ∧ w = g.h) := by
  by_cases he : x = g.low
  · unfold Slot at h
    exact Or.inr ⟨he,by omega⟩
  · exact Or.inl ⟨h,he⟩

theorem Restricted.outside (h : g.Restricted x w) : x+w ≤ g.low ∨ g.high ≤ x := by
  obtain ⟨h,hn⟩ := h
  rcases h with ⟨rfl,hd,hl⟩ | ⟨rfl,hd,hl,_⟩
  · exact Or.inl (between_multiples hd (g.l_dvd_h.trans g.h_dvd_low) hl)
  · exact Or.inr (between_multiples g.h_dvd_low hd (lt_of_le_of_ne hl (Ne.symm hn)))

theorem Restricted.bits (h : g.Restricted x w) : g.freeBits (x+w) = g.freeBits x := by
  have he := h.1.end_le
  have ho := h.outside
  unfold high at ho
  unfold freeBits
  omega

theorem Released.bits (h : g.Released x w) : g.freeBits (x+w) = g.freeBits x + w := by
  have h' := g.high_le
  unfold Released high at h
  unfold high at h'
  unfold freeBits
  omega

theorem Released.excludes (h : g.Released x w) (hr : g.Restricted y z)
    (hy : x ≤ y) (hy' : y < x+w) (hz : 0 < z) : False := by
  have he := hr.1.end_le
  have ho := hr.outside
  unfold Released at h
  omega

theorem Valid.free_slot (v : g.Valid) : g.Slot g.low g.h :=
  Or.inr ⟨rfl,g.h_dvd_low,le_rfl,(Nat.lt_add_of_pos_right v.h_pos).trans_le g.high_le⟩

theorem Valid.cover (v : g.Valid) (hx : x < g.m) :
    ∃ a w, g.Slot a w ∧ a ≤ x ∧ x < a+w := by
  by_cases hl : x < g.low
  · refine ⟨g.l*(x/g.l),g.l,Or.inl ⟨rfl,dvd_mul_right _ _,
      (Nat.mul_div_le _ _).trans_lt hl⟩,Nat.mul_div_le _ _,?_⟩
    simpa only [Nat.mul_succ] using Nat.lt_mul_div_succ x v.l_pos
  · have hh := Nat.mul_div_le x g.h
    have hhd : g.h ∣ g.h*(x/g.h) := dvd_mul_right _ _
    have hh' : x < g.h*(x/g.h)+g.h := by
      simpa only [Nat.mul_succ] using Nat.lt_mul_div_succ x v.h_pos
    refine ⟨_,_,Or.inr ⟨rfl,hhd,?_,hh.trans_lt hx⟩,hh,hh'⟩
    by_contra! hn
    have := between_multiples hhd g.h_dvd_low hn
    omega

theorem Edge.begins (h : g.Edge x) (v : g.Valid) (hx : x < g.m) :
    ∃ w, g.Slot x w := by
  obtain ⟨a,w,ha,h₁,h₂⟩ := v.cover hx
  have := h a w ha
  exact ⟨w, (show a = x by omega) ▸ ha⟩

end Erdos66.Grid
end

/- GridChange -/
section
/-! A merger only acts on released positions. All older slots remain
entirely in one slot, including across a change of the epoch parameter. -/


namespace Erdos66.Grid
variable {g g' : Grid} {x w : ℕ}

def SameOrFree (g : Grid) (x w : ℕ) : Prop :=
  g.Restricted x w ∨ (g.low ≤ x ∧ x+w ≤ g.high)

structure Aligned (g g' : Grid) : Prop where
  grows : g'.m = g.m + g.h
  old : ∀ x w, g.Slot x w → g'.SameOrFree x w
  extra : g'.SameOrFree g.m g.h

theorem align_inside (v : g.Valid)
    (hm : g'.m = g.m + g.h) (hl : g'.l = g.l) (hh : g'.h = g.h)
    (ha : g'.high = g.low) : g.Aligned g' := by
  have hp := v.h_pos
  have he : g'.low + g.h = g.low := by rw [← hh]; exact ha
  constructor
  · exact hm
  · intro x w h
    rcases h with ⟨rfl,hx,hlo⟩ | ⟨rfl,hx,hlo,hhi⟩
    · by_cases hx' : x < g'.low
      · exact Or.inl ⟨Or.inl ⟨hl.symm,hl.symm ▸ hx,hx'⟩,hx'.ne⟩
      · have hend := between_multiples hx (g.l_dvd_h.trans g.h_dvd_low) hlo
        exact Or.inr ⟨le_of_not_gt hx',hend.trans_eq ha.symm⟩
    · exact Or.inl ⟨Or.inr ⟨hh.symm,hh.symm ▸ hx,by omega,by omega⟩, by omega⟩
  · have := g.high_le
    unfold high at this
    exact Or.inl ⟨Or.inr ⟨hh.symm,hh.symm ▸ g.h_dvd_m,by omega,by omega⟩,by omega⟩

theorem align_wrap (v : g.Valid) (v' : g'.Valid) (ha : g.a = 0)
    (hm : g'.m = g.m + g.h) (hl : g'.l = g.h) (hr : g'.r = 0) :
    g.Aligned g' := by
  have hhi : g'.high = g'.m := by rw [g'.m_decomp,hr,high]; simp
  have hlo : g.low = 0 := by rw [low, ha, zero_mul]
  have hv := v'.l_le
  have hp := v.h_pos
  constructor
  · exact hm
  · intro x w h
    rcases h with ⟨_,_,hlo'⟩ | ⟨rfl,hx,_,hhi'⟩
    · omega
    by_cases hx' : x < g'.low
    · exact Or.inl ⟨Or.inl ⟨hl.symm,hl.symm ▸ hx,hx'⟩,hx'.ne⟩
    · exact Or.inr ⟨le_of_not_gt hx',by omega⟩
  · unfold high at hhi
    unfold SameOrFree high
    exact Or.inr ⟨by omega,by omega⟩

theorem Valid.align (v : g.Valid) (B : ℕ → ℕ) : g.Aligned (advance B g) := by
  have v' := v.next B
  have hm := Valid.next_m (g := g) B
  by_cases ha : 0 < g.a
  · refine align_inside v hm ?_ ?_ ?_
    · rw [advance, ite_eq_left ha]
    · rw [advance, ite_eq_left ha]
      rfl
    · rw [advance, ite_eq_left ha]
      change (g.a-1)*g.h + g.h = g.a*g.h
      rw [← Nat.succ_mul, show (g.a-1).succ = g.a by omega]
  · refine align_wrap v v' (by omega) hm ?_ ?_ <;> rw [advance, ite_eq_right ha] <;>
      split_ifs <;> rfl

theorem Aligned.edge (h : g.Aligned g') (v' : g'.Valid) {y : ℕ}
    (hc : g'.Edge y) : g.Edge y := by
  intro a b hab
  rcases h.old a b hab with h | ⟨h₁,h₂⟩
  · exact hc a b h.1
  · have h := hc _ _ v'.free_slot
    unfold high at h₂
    omega

theorem previous_edge {B : ℕ → ℕ} {i j x : ℕ} (hij : i ≤ j)
    (hx : (schedule B j).Edge x) : (schedule B i).Edge x := by
  induction j, hij using Nat.le_induction with
  | base => exact hx
  | succ j hij ih =>
    exact ih (((valid B j).align B).edge (valid B (j+1)) hx)

theorem earlier_edges {B : ℕ → ℕ} {i j x w : ℕ} (hij : i ≤ j)
    (hx : (schedule B j).Slot x w) :
    (schedule B i).Edge x ∧ (schedule B i).Edge (x+w) :=
  ⟨previous_edge hij hx.start_edge, previous_edge hij hx.end_edge⟩

theorem lower_step {B : ℕ → ℕ} {j : ℕ} :
    let a := schedule B j
    let b := schedule B (j+1)
    a.Aligned b ∧ a.l ≤ b.l ∧ b.h ≤ 2*a.h := by
  refine ⟨(valid B j).align B,?_,(Valid.next_h B).2⟩
  rw [schedule, advance]
  have := (valid B j).l_le
  split_ifs <;> first | exact le_rfl | exact this

end Erdos66.Grid
end

/- GridSlice -/
section
/-! Read a position of any earlier word. Restricted digits are placed
at their starting bit. Their remaining bits contribute identity factors.
The cutoff y only clips free bits. In particular y=0 gives the zero-free-bit
projection without imposing any condition on a restricted digit. -/


noncomputable section
open Finset
open scoped Classical
namespace Erdos66
open Digit

abbrev Library := ℕ → ℕ → Word

def Radices (A : Library) : Prop := ∀ x w, (A x w).q = 2^w

namespace Word

def frozen (w : ℕ) : Word :=
  let F := (free w)
  ⟨F.q, {F.tile with D := {0}, lt := fun x hx ↦ by rw [mem_singleton.mp hx]; exact F.pos}, F.periodic⟩

@[simp] theorem frozen_q (w : ℕ) : (frozen w).q = 2^w := rfl
theorem frozen_D (w : ℕ) : (frozen w).D = {0} := rfl
theorem frozen_code (w x : ℕ) : (frozen w).code x = x % (2^w) := rfl

theorem frozen_join (w r : ℕ) : (frozen w).join (frozen r) = frozen (w+r) := by
  refine ext (pow_add _ _ _).symm ?_ ?_
  · intro x
    simp [join_D, frozen_D, packSet, pack]
  intro x
  exact congrArg (fun W ↦ W.code x) (free_join w r)

theorem frozen_zero : frozen 0 = free 0 := by
  refine ext rfl (fun x ↦ ?_) (fun _ ↦ rfl)
  simp [frozen_D, free_D]

theorem gather_frozen {f : ℕ → Word} {x w : ℕ}
    (h : ∀ i, x ≤ i → i < x+w → f i = frozen 1) :
    gather f x w = frozen w := by
  induction w with
  | zero => rw [gather, frozen_zero]
  | succ w ih =>
    rw [gather, ih (fun i hi hi' ↦ h i hi (by omega)), h _ (by omega) (by omega), frozen_join]

end Word

namespace Grid
variable (g : Grid) (A : Library)

def inside (i : ℕ) : Prop := ∃ x w, g.Restricted x w ∧ x < i ∧ i < x+w

def atom (y i : ℕ) : Word :=
  if h : ∃ w, g.Restricted i w then A i h.choose
  else if g.inside i then Word.free 0
  else if i < y then Word.free 1 else Word.frozen 1

def slice (y x w : ℕ) : Word := Word.gather (g.atom A y) x w
def full (x w : ℕ) : Word := g.slice A (x+w) x w
def lower : Word := g.full A 0 g.m

theorem slice_add (y x w r : ℕ) :
    g.slice A y x (w+r) = (g.slice A y x w).join (g.slice A y (x+w) r) :=
  Word.gather_add _ _ _ _

theorem slice_zero (y x : ℕ) : g.slice A y x 0 = Word.free 0 := rfl

theorem full_zero (x : ℕ) : g.full A x 0 = Word.free 0 := rfl

theorem full_eq {x w y : ℕ} (h : x+w ≤ y) :
    g.full A x w = g.slice A y x w := by
  apply Word.gather_eq
  intro i _ hi
  simp only [atom, hi, hi.trans_le h, ↓reduceIte]

theorem full_add (x w r : ℕ) :
    g.full A x (w+r) = (g.full A x w).join (g.full A (x+w) r) := by
  rw [full, slice_add, full_eq g A (by omega : x+w ≤ x+(w+r)), full, add_assoc]

variable {g} {x w : ℕ}

theorem Restricted.start (hr : g.Restricted x w) (y : ℕ) : g.atom A y x = A x w := by
  have h : ∃ z, g.Restricted x z := ⟨w,hr⟩
  rw [atom, dite_eq_left h, h.choose_spec.1.unique hr.1]

theorem inside.atom_unit {i : ℕ} (h : g.inside i) (y : ℕ) :
    g.atom A y i = Word.free 0 := by
  have hn : ¬∃ w, g.Restricted i w := by
    obtain ⟨x,w,hr,h₁,h₂⟩ := h
    rintro ⟨z,hz⟩
    exact h₂.not_ge (hr.1.before hz.1 h₁)
  rw [atom, dite_eq_right hn, ite_eq_left h]

theorem Restricted.word (hr : g.Restricted x w) (v : g.Valid) (y : ℕ) :
    g.slice A y x w = A x w := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (v.l_pos.trans_le (hr.1.range v).1).ne'
  rw [Nat.succ_eq_one_add] at hr ⊢
  rw [slice_add, slice, Word.gather_one, hr.start, slice,
    Word.gather_const (n := 0) (by
      intro i h₁ h₂
      exact inside.atom_unit A ⟨x,1+w,hr,by omega,by omega⟩ y), mul_zero, Word.join_empty]

theorem Restricted.full (hr : g.Restricted x w) (v : g.Valid) :
    g.full A x w = A x w := hr.word A v _

theorem Released.atom {i : ℕ} (hr : g.Released x w) (v : g.Valid)
    (h₁ : x ≤ i) (h₂ : i < x+w) (y : ℕ) :
    g.atom A y i = if i < y then Word.free 1 else Word.frozen 1 := by
  have hn : ¬∃ z, g.Restricted i z := by
    rintro ⟨z,hz⟩
    exact hr.excludes hz h₁ h₂ (v.l_pos.trans_le (hz.1.range v).1)
  have hi : ¬ g.inside i := by
    rintro ⟨a,z,hz,ha,hz'⟩
    have ho := hz.outside
    have he := hz.1.end_le
    unfold Released at hr
    omega
  rw [Grid.atom, dite_eq_right hn, ite_eq_right hi]

theorem Released.all_free (hr : g.Released x w) (v : g.Valid) {y : ℕ} (hy : x+w ≤ y) :
    g.slice A y x w = Word.free w := by
  simpa only [slice, mul_one] using Word.gather_const (f := g.atom A y) (n := 1) (x := x) (w := w)
    (fun _ h₁ h₂ ↦ (hr.atom A v h₁ h₂ y).trans (ite_eq_left (h₂.trans_le hy)))

theorem Released.full (hr : g.Released x w) (v : g.Valid) :
    g.full A x w = Word.free w := hr.all_free A v le_rfl

theorem Released.frozen (hr : g.Released x w) (v : g.Valid) {y : ℕ} (hy : y ≤ x) :
    g.slice A y x w = Word.frozen w := by
  apply Word.gather_frozen
  exact fun _ h₁ h₂ ↦ (hr.atom A v h₁ h₂ y).trans (ite_eq_right (not_lt.mpr (hy.trans h₁)))

theorem Released.clip (hr : g.Released x w) (v : g.Valid) (y : ℕ) :
    let k := min w (y-x)
    g.slice A y x w = (Word.free k).join (Word.frozen (w-k)) := by
  dsimp only
  by_cases hy : y ≤ x
  · rw [hr.frozen A v hy, Nat.sub_eq_zero_of_le hy, Nat.min_zero, Nat.sub_zero, Word.empty_join]
  let k := min w (y-x)
  have e : k+(w-k) = w := by omega
  have hL : g.Released x k := by unfold Released at hr ⊢; omega
  have hR : g.Released (x+k) (w-k) := by unfold Released at hr ⊢; omega
  rw [← e, slice_add, e]
  rw [hL.all_free A v (by omega : x+k ≤ y)]
  by_cases hw : w ≤ y-x
  · have ek : k = w := min_eq_left hw
    rw [ek, min_eq_left hw, Nat.sub_self, slice_zero, Word.frozen_zero]
  · rw [hR.frozen A v (by omega : y ≤ x+k)]

end Grid
end Erdos66
end
end

/- GridSegments -/
section
/-! Induction on aligned segments, with both endpoints included as cuts. -/


noncomputable section
open Finset
open scoped Classical
namespace Erdos66.Grid
variable {g : Grid} {A A' : Library} {x w y : ℕ}

theorem segment_induction (v : g.Valid) {P : ℕ → ℕ → Prop}
    (empty : ∀ a, g.Edge a → P a 0)
    (atom : ∀ a z, g.Slot a z → P a z)
    (top : ∀ a z, g.m ≤ a → P a z)
    (join : ∀ a z r, g.Edge a → g.Edge (a+z) → g.Edge (a+(z+r)) →
      P a z → P (a+z) r → P a (z+r))
    (hx : g.Edge x) (hw : g.Edge (x+w)) : P x w := by
  induction w using Nat.strong_induction_on generalizing x with
  | ind w ih =>
    by_cases hz : w = 0
    · exact hz.symm ▸ empty x hx
    by_cases htop : g.m ≤ x
    · exact top x w htop
    obtain ⟨z,ha⟩ := hx.begins v (lt_of_not_ge htop)
    have hp := v.l_pos.trans_le (ha.range v).1
    have hle := hw x z ha
    have hzr : z + (w-z) = w := by omega
    have h' : g.Edge (x+z+(w-z)) := by rwa [add_assoc,hzr]
    have h'' : g.Edge (x+(z+(w-z))) := by rwa [hzr]
    exact hzr ▸ join x z (w-z) hx ha.end_edge h'' (atom x z ha)
      (ih (w-z) (by omega) ha.end_edge h')

theorem lower_induction (v : g.Valid) {P : ℕ → ℕ → Prop}
    (empty : ∀ a, g.Edge a → P a 0)
    (atom : ∀ a z, g.Slot a z → P a z)
    (join : ∀ a z r, P a z → P (a+z) r → P a (z+r)) :
    P 0 g.m := by
  refine segment_induction v (P := fun a z ↦ a+z ≤ g.m → P a z)
    (fun a ha _ ↦ empty a ha) (fun a z h _ ↦ atom a z h) ?_ ?_ (edge_zero _)
    (edge_top (by omega)) (by omega)
  · intro a z ha h
    rw [show z=0 by omega]
    exact empty a (edge_top ha)
  intro a z r _ _ _ h₁ h₂ h
  exact join a z r (h₁ (by omega)) (h₂ (by omega))

theorem Released.radix (hr : g.Released x w) (A : Library) (v : g.Valid) (y : ℕ) :
    (g.slice A y x w).q = 2^w := by
  rw [hr.clip A v y, Word.join_q, Word.free_q, Word.frozen_q, ← pow_add]
  rw [Nat.add_sub_of_le (min_le_left _ _)]

theorem Slot.radix (h : g.Slot x w) (v : g.Valid) (hA : Radices A) (y : ℕ) :
    (g.slice A y x w).q = 2^w := by
  rcases h.cases with hr | ⟨h₁,h₂⟩
  · rw [hr.word A v y, hA]
  · exact Released.radix (g := g) (Or.inr ⟨h₁.ge,by rw [h₁,h₂]; exact le_rfl⟩) A v y

theorem slice_radix (v : g.Valid) (hA : Radices A) (y : ℕ)
    (hx : g.Edge x) (hw : g.Edge (x+w)) :
    (g.slice A y x w).q = 2^w := by
  refine segment_induction v (P := fun x w ↦ (g.slice A y x w).q = 2^w)
    (fun _ _ ↦ rfl) (fun _ _ h ↦ h.radix v hA y)
    (fun _ _ h ↦ Released.radix (g := g) (Or.inl h) A v y) ?_ hx hw
  intro a z r _ _ _ h₁ h₂
  rw [slice_add, Word.join_q, h₁, h₂, pow_add]

theorem full_radix (v : g.Valid) (hA : Radices A) (hx : g.Edge x) (hw : g.Edge (x+w)) :
    (g.full A x w).q = 2^w := slice_radix v hA _ hx hw

theorem lower_radix (v : g.Valid) (hA : Radices A) :
    (g.lower A).q = 2^g.m := full_radix v hA (edge_zero _) (edge_top (by omega))

theorem slice_congr (hw : g.Edge (x+w))
    (h : ∀ i r, x ≤ i → i+r ≤ x+w → g.Restricted i r → A i r = A' i r) :
    g.slice A y x w = g.slice A' y x w := by
  refine Word.gather_eq fun i hi hi' ↦ ?_
  unfold atom
  split_ifs with he
  · have hs := he.choose_spec.1
    have hend := hw _ _ hs
    exact h i _ hi (by omega) he.choose_spec
  all_goals rfl

theorem slice_smaller (hw : g.Edge (x+w)) (hne : ¬g.Restricted x w)
    (h : ∀ i r, r < w → A i r = A' i r) :
    g.slice A y x w = g.slice A' y x w := by
  apply slice_congr hw
  intro i r hi hr hrs
  apply h
  by_contra! h'
  have e : i = x := by omega
  have e' : r = w := by omega
  exact hne (e ▸ e' ▸ hrs)

end Erdos66.Grid
end
end

/- Endpoint -/
section
/-! Uniform cost of the initial segment in the ideal convolution.
    The cutoff may move arbitrarily with the target. -/


noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace Erdos66
open Arcsine

theorem ideal_left_cut {c : ℝ} (hc : 0 < c) {m n K : ℕ}
    (hk : 0 < K) (h : (K^2+1)*m + 2 ≤ n) :
    conv (cut (weight c) 0 m) (weight c) n ≤ c * log ((n : ℝ)+2) * (2 / (K : ℝ)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
  have hc0 := mul_nonneg hc.le
    (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (r+2)] :
      1 ≤ ((r+2 : ℕ) : ℝ) + 2))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (left_tail hk
    (by omega : (K^2+1)*m ≤ r)) hc0)
  rw [conv, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ', mul_sum]
  simp only [cut, Nat.zero_le, true_and, weight_zero, ite_self, zero_mul, mul_zero, zero_add]
  refine sum_le_sum fun p hp ↦ ?_
  by_cases ht : p.1+1 < m
  · simp only [ht, show p.1 < m by omega, ↓reduceIte]
    exact shifted_product_le hc hp
  · simp only [ht, ↓reduceIte, zero_mul]
    exact mul_nonneg hc0 (by split_ifs; exact mul_nonneg (pos _).le (pos _).le; exact le_rfl)

theorem ideal_pair_cut {c : ℝ} (hc : 0 < c) {m n K : ℕ}
    (hk : 0 < K) (h : (K^2+1)*m + 2 ≤ n) {r : ℕ} (hr : r ≤ m) (a b : ℕ) :
    conv (cut (weight c) 0 r) (cut (weight c) a b) n ≤
      c * log ((n : ℝ)+2) * (2 / (K : ℝ)) := by
  refine le_trans ?_ (ideal_left_cut hc hk h)
  unfold conv
  refine sum_le_sum fun p _ ↦ ?_
  have h1 : cut (weight c) 0 r p.1 ≤ cut (weight c) 0 m p.1 := by
    have hp := weight_nonneg c p.1
    unfold cut
    split_ifs <;> first | omega | linarith
  have h2 : cut (weight c) a b p.2 ≤ weight c p.2 := by
    unfold cut
    split_ifs
    · exact le_rfl
    · exact weight_nonneg _ _
  exact mul_le_mul h1 h2 (cut_nonneg (weight_nonneg c) _ _ _) (cut_nonneg (weight_nonneg c) _ _ _)

theorem ideal_pair_uniform {c : ℝ} (hc : 0 < c) {X : ℕ → ℕ} (hX : StrictMono X)
    (hgap : ∀ C : ℕ, ∀ᶠ j in atTop, C * X j + 2 ≤ X (j+1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ n ≥ X (j+1), ∀ r ≤ X j, ∀ a b,
      conv (cut (weight c) 0 r) (cut (weight c) a b) n ≤ ε * log n := by
  obtain ⟨K,hK⟩ := exists_nat_gt (4*c / ε)
  have hk : 0 < (K : ℝ) := (by positivity : 0 < 4*c / ε).trans hK
  have hkn : 0 < K := by exact_mod_cast hk
  have he : 4*c / (K : ℝ) ≤ ε := by
    rw [div_le_iff₀ hk, mul_comm ε]
    exact ((div_lt_iff₀ hε).mp hK).le
  have hlog : ∀ᶠ n : ℕ in atTop, log ((n : ℝ)+2) ≤ 2 * log n ∧ 0 < log n := by
    filter_upwards [log_add_two_ratio.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      tendsto_log_nat.eventually (eventually_gt_atTop 0)] with n hn hn'
    exact ⟨((div_lt_iff₀ hn').mp hn).le, hn'⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlog
  filter_upwards [hgap (K^2+1), hX.tendsto_atTop.eventually (eventually_ge_atTop N)]
    with j hj hj'
  intro n hn r hr a b
  obtain ⟨hn₁,hn₂⟩ := hN n (hj'.trans ((hX (Nat.lt_succ_self _)).le.trans hn))
  calc
    _ ≤ _ := ideal_pair_cut hc hkn (hj.trans hn) hr a b
    _ ≤ c * (2 * log n) * (2 / (K : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn₁ hc.le) (by positivity)
    _ = 4*c / (K : ℝ) * log n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he hn₂.le

end Erdos66
end
end

/- FullTail -/
section
/-! The full tail from the two uniform estimates of Sections 6 and 7. -/


noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace Erdos66

def StageGood (c : ℝ) (X : ℕ → ℕ) (A : Set ℕ) (j : ℕ) (ε : ℝ) : Prop :=
  let t := X j
  let u := X (j+1)
  let v := X (j+2)
  let f := memWeight A
  let g := weight c
  ∀ n : ℕ,
    |conv (cut f u v) (cut f u v) n - conv (cut g u v) (cut g u v) n| ≤ ε * log u ∧
    |conv (cut f t u) (cut f u v) n - conv (cut g t u) (cut g u v) n| ≤ ε * log u ∧
    conv (cut f 0 t) (cut f u v) n ≤ ε * log u

theorem memWeight_nonneg (A : Set ℕ) (x : ℕ) : 0 ≤ memWeight A x := by
  unfold memWeight
  split_ifs <;> norm_num

theorem stageGood_mono {c : ℝ} {X : ℕ → ℕ} {A : Set ℕ} {j : ℕ} {ε δ : ℝ}
    (h : StageGood c X A j ε) (he : ε ≤ δ) (hx : 1 ≤ X (j+1)) :
    StageGood c X A j δ := by
  intro n
  have he' := mul_le_mul_of_nonneg_right he (log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ X (j+1)))
  exact ⟨(h n).1.trans he', (h n).2.1.trans he', (h n).2.2.trans he'⟩

theorem stageGood_estimate {c : ℝ} {X : ℕ → ℕ} (hX : StrictMono X)
    {A : Set ℕ} {j n : ℕ} {ε : ℝ} (he : 0 ≤ ε) (hn : X (j+1) ≤ n)
    (h : StageGood c X A j ε)
    (hi : conv (cut (weight c) 0 (X j)) (cut (weight c) (X (j+1)) (X (j+2))) n ≤ ε * log n) :
    let t := X j
    let u := X (j+1)
    let v := X (j+2)
    let f := memWeight A
    let g := weight c
    |(conv (cut f u v) (cut f u v) n + 2 * conv (cut f t u) (cut f u v) n +
      2 * conv (cut f 0 t) (cut f u v) n) -
     (conv (cut g u v) (cut g u v) n + 2 * conv (cut g t u) (cut g u v) n +
      2 * conv (cut g 0 t) (cut g u v) n)| ≤ 5 * (ε * log n) := by
  have hlog : ε * log (X (j+1)) ≤ ε * log n := by
    exact mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr
      ((Nat.succ_pos j).trans_le (hX.id_le _))) (by exact_mod_cast hn)) he
  obtain ⟨h₁,h₂,h₃⟩ := h n
  have h₄ := conv_cut_nonneg (memWeight_nonneg A) 0 (X j) (X (j+1)) (X (j+2)) n
  have h₅ := conv_cut_nonneg (weight_nonneg c) 0 (X j) (X (j+1)) (X (j+2)) n
  rw [abs_le] at h₁ h₂
  dsimp only
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃,hi,h₄,h₅,hlog]

theorem exists_stage {X : ℕ → ℕ} (hX : StrictMono X)
    {J n : ℕ} (hn : X (J+2) ≤ n) :
    ∃ j ≥ J, X (j+2) ≤ n ∧ n < X (j+3) := by
  have h : ∃ i : ℕ, n < X (i+3) :=
    ⟨n, (show n < n+3 by omega).trans_le (hX.id_le _)⟩
  let j := Nat.find h
  have hj : n < X (j+3) := Nat.find_spec h
  refine ⟨j, ?_, ?_, hj⟩
  · have := hX.lt_iff_lt.mp (hn.trans_lt hj)
    omega
  by_cases hz : j = 0
  · exact (hX.monotone (by omega : j+2 ≤ J+2)).trans hn
  · have hmin : ¬ n < X (j-1+3) := Nat.find_min h (show j-1 < j by omega)
    rwa [show j-1+3 = j+2 by omega, not_lt] at hmin

theorem tail_estimate {c : ℝ} (hc : 0 < c) {X : ℕ → ℕ} (hX : StrictMono X)
    (hgap : ∀ C : ℕ, ∀ᶠ j in atTop, C * X j + 2 ≤ X (j+1))
    {A : Set ℕ} {ε : ℝ} (he : 0 < ε)
    (h : ∀ᶠ j in atTop, StageGood c X A j ε) :
    ∀ᶠ n : ℕ in atTop,
      |conv (memWeight A) (memWeight A) n - ideal c n| ≤ 10 * (ε * log n) := by
  obtain ⟨J,hJ⟩ := eventually_atTop.1 ((h.and (hgap 2)).and (ideal_pair_uniform hc hX hgap he))
  filter_upwards [eventually_ge_atTop (X (J+2))] with n hn
  obtain ⟨j,hj,hv,hw⟩ := exists_stage hX hn
  have hu := (hX (Nat.lt_succ_self (j+1))).le
  have ht := (hX (Nat.lt_succ_self j)).le
  obtain ⟨⟨h₁,_⟩,g₁⟩ := hJ j hj
  obtain ⟨⟨h₂,hgap'⟩,g₂⟩ := hJ (j+1) (by omega)
  have half : 2 * X (j+1) ≤ n := (Nat.le_add_right _ 2).trans (hgap'.trans hv)
  have h₃ := stageGood_estimate hX he.le (hu.trans hv) h₁
    (g₁ n (hu.trans hv) _ le_rfl _ _)
  have h₄ := stageGood_estimate hX he.le hv h₂ (g₂ n hv _ le_rfl _ _)
  change |conv (memWeight A) (memWeight A) n - conv (weight c) (weight c) n| ≤ _
  rw [full_tail_identity _ ht hu hv hw half, full_tail_identity (weight c) ht hu hv hw half]
  dsimp only at h₃ h₄
  rw [abs_le] at h₃ h₄ ⊢
  constructor <;> linarith only [h₃.1,h₃.2,h₄.1,h₄.2]

theorem ordered_limit_of_stage_estimates {c : ℝ} (hc : 0 < c) {X : ℕ → ℕ} (hX : StrictMono X)
    (hgap : ∀ C : ℕ, ∀ᶠ j in atTop, C * X j + 2 ≤ X (j+1))
    {A : Set ℕ} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, StageGood c X A j ε) :
    Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
      (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / log n) atTop (𝓝 c) := by
  have hd : Tendsto (fun n : ℕ ↦ (conv (memWeight A) (memWeight A) n - ideal c n) /
      log n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have he' : 0 < ε/20 := by positivity
    filter_upwards [tail_estimate hc hX hgap he' (h _ he'),
      tendsto_log_nat.eventually (eventually_gt_atTop 0)] with n hn hn'
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn', div_lt_iff₀ hn']
    exact hn.trans_lt (by linarith [mul_pos he hn'])
  have h' := hd.add (tendsto_ideal hc)
  rw [zero_add] at h'
  refine h'.congr fun n ↦ ?_
  rw [sub_div, sub_add_cancel, conv_memWeight]

end Erdos66
end
end

/- Compact -/
section
/-! Finite experiments suffice. Take the failure threshold simultaneously for
all horizons, then pass to one set using agreement on every finite interval. -/


noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace Erdos66

theorem choose_slow {P : ℕ → ℕ → Prop} (h : ∀ k, ∀ᶠ j in atTop, P k j) :
    ∃ a : ℕ → ℕ, Tendsto a atTop atTop ∧ ∀ᶠ j in atTop, P (a j) j := by
  refine ⟨fun j ↦ Nat.findGreatest (fun k ↦ P k j) j, tendsto_atTop.2 ?_, ?_⟩
  · intro k
    filter_upwards [h k, eventually_ge_atTop k] with j hj hkj
    exact Nat.le_findGreatest (P := fun k ↦ P k j) hkj hj
  · filter_upwards [h 0] with j hj
    exact Nat.findGreatest_spec (P := fun k ↦ P k j) (Nat.zero_le j) hj

theorem cut_eq_on_prefix {A B : Set ℕ} {a b m : ℕ} (hb : b ≤ m)
    (h : ∀ x < m, x ∈ A ↔ x ∈ B) :
    cut (memWeight A) a b = cut (memWeight B) a b := by
  funext x
  unfold cut
  split_ifs with hx
  · simp only [memWeight, h x (hx.2.trans_le hb)]
  · exact rfl

theorem stageGood_local {c : ℝ} {X : ℕ → ℕ} (hX : StrictMono X)
    {A B : Set ℕ} {j : ℕ} {ε : ℝ} (h : ∀ x < X (j+2), x ∈ A ↔ x ∈ B) :
    StageGood c X A j ε ↔ StageGood c X B j ε := by
  unfold StageGood
  dsimp only
  rw [cut_eq_on_prefix le_rfl h, cut_eq_on_prefix (hX.monotone (by omega : j+1 ≤ j+2)) h,
    cut_eq_on_prefix (hX.monotone (by omega : j ≤ j+2)) h]

theorem prefix_compactness {X : ℕ → ℕ} (hX : StrictMono X) {c : ℝ} {e : ℕ → ℝ} {J : ℕ}
    (h : ∀ N : ℕ, ∃ A : Set ℕ, (∀ x ∈ A, 0 < x) ∧
      ∀ j ∈ Ico J N, StageGood c X A j (e j)) :
    ∃ A : Set ℕ, (∀ x ∈ A, 0 < x) ∧ ∀ᶠ j in atTop, StageGood c X A j (e j) := by
  choose B hpos hgood using h
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let A := {x | ∀ᶠ N in u, x ∈ B N}
  refine ⟨A, ?_, ?_⟩
  · intro x hx
    obtain ⟨N,hN⟩ := (show ∀ᶠ N in u, x ∈ B N from hx).exists
    exact hpos N x hN
  · filter_upwards [eventually_ge_atTop J] with j hj
    have hmem : ∀ᶠ N in u, ∀ x ∈ range (X (j+2)), x ∈ B N ↔ x ∈ A := by
      apply (eventually_all_finset _).2
      intro x _
      by_cases hx : x ∈ A
      · exact (show ∀ᶠ N in u, x ∈ B N from hx).mono fun _ hn ↦ iff_of_true hn hx
      · have h' : ∀ᶠ N in u, x ∉ B N := Ultrafilter.eventually_not.mpr hx
        exact h'.mono fun _ hn ↦ iff_of_false hn hx
    have ht : ∀ᶠ N in u, j < N := (eventually_gt_atTop j).filter_mono (Ultrafilter.of_le _)
    obtain ⟨N,hN,hN'⟩ := (hmem.and ht).exists
    exact (stageGood_local hX (fun x hx ↦ hN x (mem_range.mpr hx))).mp
      (hgood N j (mem_Ico.mpr ⟨hj,hN'⟩))

theorem exists_avoiding {Ω : Type*} {s : Finset Ω} {w : Ω → ℝ} (hs : ∑ x ∈ s, w x = 1)
    {E : Ω → Prop} (h : eventMass s w E < 1) : ∃ x ∈ s, ¬ E x := by
  by_contra! hh
  rw [eventMass, filter_true_of_mem hh, hs] at h
  exact (lt_irrefl _ h)

theorem exists_finite_horizon {Ω : Type*} {s : Finset Ω} {w : Ω → ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (hs : ∑ x ∈ s, w x = 1)
    {E : ℕ → Ω → Prop} {J N : ℕ}
    (h : ∀ j ∈ Ico J N, eventMass s w (E j) ≤ (1/4 : ℝ) * (1/2)^j) :
    ∃ x ∈ s, ∀ j ∈ Ico J N, ¬ E j x := by
  have h₁ : eventMass s w (fun x ↦ ∃ j ∈ Ico J N, E j x) < 1 := by
    refine (eventMass_union_bound hw (Ico J N) E).trans_lt ((sum_le_sum h).trans_lt ?_)
    rw [← mul_sum]
    have h₂ : (∑ j ∈ Ico J N, (1 / 2 : ℝ)^j) ≤ ∑ j ∈ range N, (1 / 2 : ℝ)^j :=
      sum_le_sum_of_subset_of_nonneg (fun _ hm ↦ mem_range.mpr (mem_Ico.mp hm).2)
        fun _ _ _ ↦ by positivity
    linarith [sum_geometric_two_le N]
  obtain ⟨x,hx,hx'⟩ := exists_avoiding hs h₁
  exact ⟨x,hx,fun j hj h' ↦ hx' ⟨j,hj,h'⟩⟩

theorem ordered_limit_of_finite_experiments {Ω : ℕ → Type*}
    {s : ∀ N, Finset (Ω N)} {w : ∀ N, Ω N → ℝ} {A : ∀ N, Ω N → Set ℕ}
    {c : ℝ} (hc : 0 < c) {X : ℕ → ℕ} (hX : StrictMono X)
    (hgap : ∀ C : ℕ, ∀ᶠ j in atTop, C * X j + 2 ≤ X (j+1))
    (hw : ∀ N, ∀ ω ∈ s N, 0 ≤ w N ω) (hs : ∀ N, ∑ ω ∈ s N, w N ω = 1)
    (ha : ∀ N, ∀ ω ∈ s N, ∀ x ∈ A N ω, 0 < x)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ N > j,
      eventMass (s N) (w N) (fun ω ↦ ¬ StageGood c X (A N ω) j ε) ≤ (1/4 : ℝ) * (1/2)^j) :
    ∃ A : Set ℕ, (∀ x ∈ A, 0 < x) ∧ Tendsto (fun n : ℕ ↦
      (((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / log n) atTop (𝓝 c) := by
  obtain ⟨a,ha₁,ha₂⟩ := choose_slow (fun k : ℕ ↦ h (1/((k:ℝ)+1)) (by positivity))
  let e (j : ℕ) := (1 : ℝ) / ((a j : ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp ha₁
  obtain ⟨J,hJ⟩ := eventually_atTop.1 ha₂
  have hfin : ∀ N : ℕ, ∃ B : Set ℕ, (∀ x ∈ B, 0 < x) ∧
      ∀ j ∈ Ico J N, StageGood c X B j (e j) := by
    intro N
    obtain ⟨ω,hω,hω'⟩ := exists_finite_horizon (hw N) (hs N) (J := J) (N := N)
      (E := fun j ω ↦ ¬ StageGood c X (A N ω) j (e j))
      (fun j hj ↦ hJ j (mem_Ico.mp hj).1 N (mem_Ico.mp hj).2)
    exact ⟨A N ω,ha N ω hω, fun j hj ↦ not_not.mp (hω' j hj)⟩
  obtain ⟨B,hB,hB'⟩ := prefix_compactness hX hfin
  refine ⟨B,hB,ordered_limit_of_stage_estimates hc hX hgap ?_⟩
  intro ε hε
  filter_upwards [he.eventually (gt_mem_nhds hε),hB'] with j hj hj'
  exact stageGood_mono hj' (le_of_lt hj) ((Nat.succ_pos j).trans_le (hX.id_le _))

end Erdos66
end
end

/- Quality -/
section
/-! Each width chooses its own accuracy, independently of the schedule.
    Every fixed accuracy and cost target is attained for all larger widths. -/


noncomputable section
open Finset Filter Real
open scoped Classical Topology
namespace Erdos66
open Remote Digit

def precision (d : ℕ) := exp (-((2:ℝ)^(512*d))) / 4

theorem precision_pos (d : ℕ) : 0 < precision d := by unfold precision; positivity
theorem precision_le (d : ℕ) : precision d ≤ exp (-((2:ℝ)^(512*d))) :=
  div_le_self (exp_pos _).le (by norm_num)
theorem precision_lt (d : ℕ) : precision d < 1/2 := by
  have h : exp (-((2:ℝ)^(512*d))) ≤ 1 := exp_le_one_iff.mpr (by simp)
  unfold precision
  linarith

theorem precision_anti : Antitone precision := by
  intro a b hab
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr (neg_le_neg
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hab)))) (by norm_num)

theorem Digit.Tile.Good.relax {q : ℕ} {A : Tile q} {δ δ' C C' : ℝ}
    (h : A.Good δ C) (hδ : δ ≤ δ') (hc : C ≤ C') : A.Good δ' C' where
  lo := h.lo
  hi := h.hi.trans hc
  det := h.det
  edge := h.edge
  flat t ht := (h.flat t ht).trans (mul_le_mul_of_nonneg_right hδ (A.table A).mean_nonneg)
  repeats t ht := (h.repeats t ht).trans (mul_le_mul_of_nonneg_right hδ (A.table A).mean_nonneg)
  records := h.records.trans (mul_le_mul_of_nonneg_right hδ
    (log_nonneg (by exact_mod_cast (show 1 ≤ q from A.pos))))

namespace Word

def fiber (W : Word) (a : ℕ) := W.D.filter (fun x ↦ W.code x = W.code a)

theorem fiber_sub (W : Word) (a : ℕ) : W.fiber a ⊆ W.D := filter_subset _ _

theorem mem_fiber (W : Word) (a x : ℕ) :
    x ∈ W.fiber a ↔ x ∈ W.D ∧ W.code x = W.code a := mem_filter

def cost (W : Word) := log (log W.q)
def coarse (W : Word) := W.cost * (log W.q)^3
def fine (W : Word) := 20 * W.cost^2

structure Tested (W : Word) (P : Finset ℕ) : Prop where
  full : CyclicBound W.q P W.D (W.coarse * (1+(P.card:ℝ)/√(W.q:ℝ)))
  label : ∀ a, CyclicBound W.q P (W.fiber a)
    (W.fine + 20*((P.card:ℝ)/√(W.q:ℝ)/(hashSize W.q:ℝ)))

structure Quality (W : Word) (d : ℕ) (S : Finset (Finset ℕ)) : Prop where
  core : W.tile.Good (precision d) W.cost
  old : ∀ P ∈ S, W.Tested P

theorem Quality.weaken {W : Word} {d d' : ℕ} {S : Finset (Finset ℕ)}
    (h : W.Quality d S) (hd : d' ≤ d) : W.Quality d' S :=
  ⟨h.core.relax (precision_anti hd) le_rfl,h.old⟩

end Word

def Admissible (q : ℕ) (S : Finset (Finset ℕ)) : Prop :=
  (S.card:ℝ) ≤ (log q)^5 ∧ ∀ P ∈ S, P ⊆ range q

theorem quality_eventually (hf : FiniteInput) (d : ℕ) :
    ∀ᶠ w : ℕ in atTop, ∀ S, Admissible (2^w) S →
      ∃ W : Word, W.q = 2^w ∧ W.Quality d S := by
  obtain ⟨C,_,hC⟩ := hf (precision d) (precision_pos d) (precision_lt d)
  have hp : Tendsto (fun w : ℕ ↦ (2:ℕ)^w) atTop atTop :=
    tendsto_atTop_mono (fun w ↦ ((show w < (2:ℕ)^w from Nat.lt_two_pow_self)).le) tendsto_id
  filter_upwards [hp.eventually hC, hp.eventually
    (loglog_nat_atTop.eventually (eventually_ge_atTop C))] with w hw hcost
  intro S hs
  obtain ⟨A,ha,hfull,hlabel⟩ := hw S hs.1 hs.2
  let W : Word := ⟨2^w,A.modulo,A.periodic_modulo⟩
  refine ⟨W,rfl,ha.modulo.relax le_rfl hcost,?_⟩
  intro P hP
  constructor
  · have hl : 0 ≤ log ((2^w : ℕ) : ℝ) :=
      log_nonneg (by exact_mod_cast (show 1 ≤ (2:ℕ)^w by exact A.pos))
    exact (hfull P hP).weaken (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcost (pow_nonneg hl _)) (by positivity))
  · intro a
    have he : W.fiber a = A.D.filter (fun x ↦ A.τ x = A.modulo.τ a) := by
      refine filter_congr fun x hx ↦ ?_
      change (A.modulo.τ x).val = (A.modulo.τ a).val ↔ _
      rw [A.modulo_eq hx, Fin.val_inj]
    rw [he]
    exact hlabel P hP _

structure Supply where
  threshold : ℕ → ℕ
  select : ℕ → Finset (Finset ℕ) → Word
  radix : ∀ w S, (select w S).q = 2^w
  quality : ∀ d w, threshold d ≤ w → ∀ S, Admissible (2^w) S → (select w S).Quality d S

theorem supply_exists (hf : FiniteInput) : Nonempty Supply := by
  obtain ⟨k,hk,hk'⟩ := choose_slow (quality_eventually hf)
  let Works (w : ℕ) (S : Finset (Finset ℕ)) :=
    ∃ W : Word, W.q = 2^w ∧ W.Quality (k w) S
  let select := fun w S ↦ if h : Works w S then h.choose else Word.free w
  have hselect (w S) : (select w S).q = 2^w := by
    unfold select
    split_ifs with h
    · exact h.choose_spec.1
    · rfl
  have he (d : ℕ) := eventually_atTop.mp (hk'.and (hk.eventually (eventually_ge_atTop d)))
  choose T hT using he
  refine ⟨⟨T,select,hselect,?_⟩⟩
  intro d w hw S hS
  obtain ⟨hne,hge⟩ := hT d w hw
  have h : Works w S := hne S hS
  rw [show select w S = h.choose by unfold select; rw [dite_eq_left h]]
  exact h.choose_spec.2.weaken hge

end Erdos66
end
end

/- Supply -/
section
/-! The only recursive dependence is on strictly shorter subintervals.
    The range y=0 supplies the zero-free-bit projection. -/


noncomputable section
open Finset Filter Real
open scoped Classical
namespace Erdos66

def short (A : Library) (w : ℕ) : Library :=
  fun x r ↦ if r < w then A x r else Word.free r

def tiny (w : ℕ) := 2^(w/2)

def tests (B : ℕ → ℕ) (A : Library) (x w : ℕ) : Finset (Finset ℕ) :=
  insert (range (tiny w)) (((range (w^2)) ×ˢ (range (w^2))).image
    (fun p ↦ ((Grid.schedule B p.1).slice A p.2 x w).D ∩ range (2^w)))

theorem log_two_lower : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  linarith

theorem log_power_two (w : ℕ) : log (↑(2^w : ℕ)) = w * log 2 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]

theorem tests_budget (B : ℕ → ℕ) (A : Library) (x w : ℕ) (hw : 64 ≤ w) :
    Admissible (2^w) (tests B A x w) := by
  constructor
  · have hcard : #(tests B A x w) ≤ w^2*w^2+1 := by
      unfold tests
      apply (card_insert_le _ _).trans
      apply Nat.add_le_add_right
      exact card_image_le.trans_eq (by rw [card_product, card_range])
    have h := (Nat.cast_le (α := ℝ)).mpr hcard
    push_cast at h
    rw [log_power_two]
    have hw' : 64 ≤ (w:ℝ) := by exact_mod_cast hw
    calc
      _ ≤ _ := h
      _ ≤ 2 * (w:ℝ)^4 := by nlinarith [one_le_pow₀ (by linarith : 1 ≤ (w:ℝ)) (n := 4)]
      _ ≤ (w:ℝ)^4 * (w/32 : ℝ) := by
        rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((w:ℝ)*(1/2))^5 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left log_two_lower (Nat.cast_nonneg _)) _
  · intro P hP
    rcases mem_insert.mp hP with rfl | hP
    · exact range_mono (Nat.pow_le_pow_right (by decide) (Nat.div_le_self w 2))
    obtain ⟨p,_,rfl⟩ := mem_image.mp hP
    exact inter_subset_right

def Supply.build (U : Supply) (B : ℕ → ℕ) (x w : ℕ) : Word :=
  U.select w (tests B (fun a r ↦ if _h : r < w then U.build B a r else Word.free r) x w)
termination_by w

theorem Supply.equation (U : Supply) (B : ℕ → ℕ) (x w : ℕ) :
    U.build B x w = U.select w (tests B (short (U.build B) w) x w) := by
  rw [Supply.build]
  unfold short
  simp only [dite_eq_ite]

theorem Supply.radices (U : Supply) (B : ℕ → ℕ) : Radices (U.build B) := by
  intro x w
  rw [U.equation, U.radix]

structure Prepared (B : ℕ → ℕ) (A : Library) : Prop where
  radix : Radices A
  quality : ∀ x w d, B d ≤ w → (A x w).Quality d (tests B (short A w) x w)

theorem Supply.prepared {U : Supply} {B : ℕ → ℕ}
    (h : ∀ d, 64 ≤ B d ∧ U.threshold d ≤ B d) :
    Prepared B (U.build B) := by
  refine ⟨U.radices B,fun x w d hw ↦ ?_⟩
  have he := U.quality d w ((h d).2.trans hw) _ (tests_budget B (short (U.build B) w)
    x w ((h d).1.trans hw))
  exact (U.equation B x w).symm ▸ he

namespace Prepared
variable {B : ℕ → ℕ} {A : Library} {x w i j d y : ℕ}

theorem test_tiny (hA : Prepared B A) (hw : B d ≤ w) :
    (A x w).Tested (range (tiny w)) :=
  (hA.quality x w d hw).old _ (mem_insert_self _ _)

theorem test_earlier (hA : Prepared B A) (hw : B d ≤ w)
    (hi : i < w^2) (hy : y < w^2)
    (hl : (Grid.schedule B i).Edge x) (hr : (Grid.schedule B i).Edge (x+w))
    (hn : ¬ (Grid.schedule B i).Restricted x w) :
    (A x w).Tested ((Grid.schedule B i).slice A y x w).D := by
  let g := Grid.schedule B i
  have he : g.slice (short A w) y x w = g.slice A y x w :=
    Grid.slice_smaller hr hn (fun _ _ h ↦ ite_eq_left h)
  have hq := Grid.slice_radix (Grid.valid B i) hA.radix y hl hr
  refine (hA.quality x w d hw).old _ (mem_insert_of_mem ?_)
  refine mem_image.mpr ⟨(i,y),mk_mem_product (mem_range.mpr hi) (mem_range.mpr hy),?_⟩
  change (g.slice (short A w) y x w).D ∩ range (2^w) = (g.slice A y x w).D
  rw [he,inter_eq_left]
  exact fun z hz ↦ mem_range.mpr (((g.slice A y x w).lt z hz).trans_eq hq)

theorem stage_core (hA : Prepared B A) (hx : (Grid.schedule B j).Slot x w) :
    (A x w).tile.Good (precision (Grid.schedule B j).d) (A x w).cost :=
  (hA.quality x w _ ((Grid.valid_delay B j).2.trans (hx.range (Grid.valid B j)).1)).core

end Prepared
end Erdos66
end
end

/- GridFiber -/
section
/-! The fiber of a code and the exact number of old free strings.
    The clipping radius y is allowed to be inside a new digit. -/


noncomputable section
open Finset
open scoped Classical
namespace Erdos66
open Digit

namespace Word
variable (W D : Word)

theorem fiber_mem (a : ℕ) (ha : a ∈ W.D) : a ∈ W.fiber a :=
  (W.mem_fiber a a).mpr ⟨ha,rfl⟩

theorem code_pair (x y : ℕ) :
    (W.join D).code x = (W.join D).code y ↔
      W.code (x % W.q) = W.code (y % W.q) ∧ D.code (x/W.q) = D.code (y/W.q) := by
  rw [join_code, join_code, code_mod, code_mod]
  exact ⟨pack_inj (W.code_lt _) (W.code_lt _),
    fun ⟨h₁,h₂⟩ ↦ by rw [h₁,h₂]⟩

theorem fiber_join (a : ℕ) :
    (W.join D).fiber a = packSet W.q (W.fiber (a % W.q)) (D.fiber (a/W.q)) := by
  ext x
  rw [mem_packSet (fun _ hx ↦ W.lt _ (W.fiber_sub _ hx)), mem_fiber, join_mem,
    code_pair, mem_fiber, mem_fiber]
  tauto

theorem free_frozen_D (k n : ℕ) :
    ((free k).join (frozen n)).D = range (2^k) := by
  ext x
  rw [join_mem, free_q, free_D, frozen_D, mem_singleton, mem_range, mem_range,
    and_iff_right (Nat.mod_lt _ (by positivity : 0 < 2^k)), Nat.div_eq_zero_iff]
  simp

theorem free_frozen_code (k n x : ℕ) :
    ((free k).join (frozen n)).code x = x % (2^(k+n)) :=
  congrArg (fun W ↦ W.code x) (free_join k n)

theorem free_frozen_fiber (k n a : ℕ) (ha : a ∈ ((free k).join (frozen n)).D) :
    ((free k).join (frozen n)).fiber a = {a} := by
  ext x
  rw [mem_fiber, mem_singleton]
  constructor
  · rintro ⟨hx,he⟩
    have h₁ := ((free k).join (frozen n)).lt _ hx
    have h₂ := ((free k).join (frozen n)).lt _ ha
    rw [join_q, free_q, frozen_q, ← pow_add] at h₁ h₂
    rwa [free_frozen_code, free_frozen_code, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at he
  · rintro rfl
    exact ⟨ha,rfl⟩

end Word

namespace Grid
variable (g : Grid) (A : Library)

def freeCount (y x w : ℕ) : ℕ :=
  2^(g.freeBits (min y (x+w)) - g.freeBits (min y x))

theorem freeCount_pos (y x w : ℕ) : 0 < g.freeCount y x w := by
  unfold freeCount
  positivity

theorem freeCount_add (y x w n : ℕ) :
    g.freeCount y x (w+n) = g.freeCount y x w * g.freeCount y (x+w) n := by
  have h₁ := g.freeBits_mono (show min y x ≤ min y (x+w) by omega)
  have h₂ := g.freeBits_mono (show min y (x+w) ≤ min y (x+w+n) by omega)
  unfold freeCount
  rw [← add_assoc, ← pow_add]
  congr 1
  omega

theorem lower_extend (v : g.Valid) (n : ℕ) :
    g.full A 0 (g.m+n) = (g.lower A).join (Word.free n) := by
  rw [full_add, zero_add, Released.full A (g := g) (Or.inl le_rfl) v]
  rfl

variable {g} {x w y : ℕ}

theorem Restricted.freeCount_eq (h : g.Restricted x w) (hy : g.m ≤ y) :
    g.freeCount y x w = 1 := by
  have he := h.1.end_le.trans hy
  rw [freeCount, min_eq_right he, min_eq_right (by omega : x ≤ y), h.bits, Nat.sub_self, pow_zero]

theorem Released.freeCount_eq (h : g.Released x w) (hy : g.m ≤ y) :
    g.freeCount y x w = 2^(min w (y-x)) := by
  unfold freeCount
  congr 1
  have hhi := g.high_le
  unfold Released high at h
  unfold high at hhi
  unfold freeBits
  omega

theorem Released.slice_D (hr : g.Released x w) (v : g.Valid) (hy : g.m ≤ y) :
    (g.slice A y x w).D = range (g.freeCount y x w) := by
  rw [hr.clip A v y, Word.free_frozen_D, hr.freeCount_eq hy]

theorem Released.slice_fiber (hr : g.Released x w) (v : g.Valid) {a : ℕ}
    (ha : a ∈ (g.slice A y x w).D) : (g.slice A y x w).fiber a = {a} := by
  rw [hr.clip A v y] at ha ⊢
  exact Word.free_frozen_fiber _ _ _ ha

theorem Released.full_fiber (hr : g.Released x w) (v : g.Valid) {a : ℕ}
    (ha : a ∈ (g.full A x w).D) : (g.full A x w).fiber a = {a} :=
  hr.slice_fiber A v ha

theorem Released.zero_D (hr : g.Released x w) (v : g.Valid) :
    (g.slice A 0 x w).D = {0} := by
  rw [hr.frozen A v (Nat.zero_le _),Word.frozen_D]

end Grid
end Erdos66
end
end

/- RemoteLocal -/
section
/-! The three cases in §7.1: a later free position, an unchanged
restriction, or a fresh restriction tested against previous projections. -/


open Finset Real
open scoped Classical

noncomputable section

namespace Erdos66.Remote

open Digit

/-- At one position, fixing a variable restricts the available words. -/
structure Position where
  q : ℕ
  pos : 0 < q
  old : Finset ℕ
  fresh : Finset ℕ
  oldFixed : Finset ℕ
  freshFixed : Finset ℕ
  old_lt : ∀ x ∈ old, x < q
  fresh_lt : ∀ x ∈ fresh, x < q
  old_sub : oldFixed ⊆ old
  fresh_sub : freshFixed ⊆ fresh

namespace Position

def block (A : Position) (left right : Bool) : Block where
  q := A.q
  pos := A.pos
  left := if left then A.oldFixed else A.old
  right := if right then A.freshFixed else A.fresh
  left_lt x hx := by
    split_ifs at hx
    · exact A.old_lt x (A.old_sub hx)
    · exact A.old_lt x hx
  right_lt x hx := by
    split_ifs at hx
    · exact A.fresh_lt x (A.fresh_sub hx)
    · exact A.fresh_lt x hx

/-- k is the product of the square roots of the old lambda factors
at this position. f is 1 for a restricted position and W₀ at the top. -/
structure Bounds (A : Position) (B P k u f T : ℝ) : Prop where
  neither : CyclicBound A.q A.old A.fresh (B*k*√(u*f))
  fixOld : CyclicBound A.q A.oldFixed A.fresh (B*k*√f)
  fixNew : CyclicBound A.q A.old A.freshFixed (P*k*(1 + √u/T))
  both : CyclicBound A.q A.oldFixed A.freshFixed (P*k)

/-- Equations (5) and (6) for one supplied projection and a specified later label.
H absorbs the additive term 20 (log log Q)^2. -/
structure Tested (A : Position) (X : Finset ℕ) (C H Tq : ℝ) : Prop where
  full : CyclicBound A.q X A.fresh (C * (1 + X.card / √(A.q : ℝ)))
  label : CyclicBound A.q X A.freshFixed (H + 20 * (X.card / √(A.q : ℝ) / Tq))

variable {A : Position} {B P k u f T C H Tq : ℝ}

theorem free (hB : 1 ≤ B) (hP : 1 ≤ P) (hk : 1 ≤ k) (hT : 1 ≤ T)
    (ha : (A.old.card : ℝ) ≤ k * √(u*f)) (hb : (A.oldFixed.card : ℝ) ≤ k * √f)
    (hc : (A.freshFixed.card : ℝ) ≤ 1) : Bounds A B P k u f T := by
  have hpk := one_le_mul_of_one_le_of_one_le hP hk
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  refine ⟨(cyclicBound_left A.old A.fresh_lt).weaken (ha.trans ?_),
    (cyclicBound_left A.oldFixed A.fresh_lt).weaken (hb.trans ?_),
    (cyclicBound_right A.freshFixed A.old_lt).weaken (hc.trans ?_),
    (cyclicBound_right A.freshFixed
      (fun x hx ↦ A.old_lt x (A.old_sub hx))).weaken (hc.trans hpk)⟩
  · rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hB
  · rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hB
  · exact one_le_mul_of_one_le_of_one_le hpk (le_add_of_nonneg_right (by positivity))

theorem unchanged {D : Finset ℕ} {L : ℝ}
    (hD : CyclicBound A.q D D L) (ho : A.old ⊆ D) (hn : A.fresh ⊆ D)
    (h0 : 0 ≤ L) (hB : L ≤ B) (hP : L ≤ P) (hk : 1 ≤ k)
    (hu : 1 ≤ u) (hf : 1 ≤ f) (hT : 1 ≤ T) : Bounds A B P k u f T := by
  have hbk := hB.trans (le_mul_of_one_le_right (h0.trans hB) hk)
  have hpk := hP.trans (le_mul_of_one_le_right (h0.trans hP) hk)
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have h := hD.subsets ho hn
  refine ⟨h.weaken ?_, (h.subsets A.old_sub (Subset.refl _)).weaken ?_,
    (h.subsets (Subset.refl _) A.fresh_sub).weaken ?_,
    (h.subsets A.old_sub A.fresh_sub).weaken hpk⟩
  · exact hbk.trans (le_mul_of_one_le_right (h0.trans hbk)
      (Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hu hf)))
  · exact hbk.trans (le_mul_of_one_le_right (h0.trans hbk) (Real.one_le_sqrt.mpr hf))
  · exact hpk.trans (le_mul_of_one_le_right (h0.trans hpk) (le_add_of_nonneg_right (by positivity)))

theorem scale_full {x a : ℝ} (hC : 0 ≤ C) (hB : 2*C ≤ B)
    (hk : 1 ≤ k) (ha : 1 ≤ a) (hx : x ≤ k*a) : C*(1+x) ≤ B*k*a := by
  calc
    _ ≤ C*(k*a + k*a) := mul_le_mul_of_nonneg_left
      (add_le_add (one_le_mul_of_one_le_of_one_le hk ha) hx) hC
    _ = (2*C)*k*a := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (zero_le_one.trans hk))
      (zero_le_one.trans ha)

theorem scale_label {x a : ℝ} (hH : 0 ≤ H) (hP : H+20 ≤ P)
    (hk : 1 ≤ k) (hT : 1 ≤ T) (hTq : T ≤ Tq)
    (hx0 : 0 ≤ x) (hx : x ≤ k*a) : H+20*(x/Tq) ≤ P*k*(1+a/T) := by
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hP0 : 0 ≤ P := by linarith
  have h₁ : H ≤ P*k := (show H ≤ P by linarith).trans (le_mul_of_one_le_right hP0 hk)
  have h₂ : x/Tq ≤ k*a/T := (div_le_div_of_nonneg_left hx0 hT0 hTq).trans
    (div_le_div_of_nonneg_right hx hT0.le)
  calc
    _ ≤ P*k + P*(k*a/T) := add_le_add h₁
      (mul_le_mul (by linarith : (20 : ℝ) ≤ P) h₂
        (div_nonneg hx0 (hT0.le.trans hTq)) hP0)
    _ = _ := by ring

theorem scale_both {x : ℝ} (hH : 0 ≤ H) (hP : H+20 ≤ P)
    (hk : 1 ≤ k) (hTq : 1 ≤ Tq) (hx0 : 0 ≤ x) (hx : x ≤ k) :
    H + 20*(x/Tq) ≤ P*k := by
  calc
    _ ≤ H*k + 20*k := add_le_add (le_mul_of_one_le_right hH hk)
      (mul_le_mul_of_nonneg_left ((div_le_self hx0 hTq).trans hx) (by norm_num))
    _ = (H+20)*k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hP (zero_le_one.trans hk)

/-- The old fixed projection need only be a subset of a translate of X₀.
Its old labels may be ignored. Both incoming carries are covered later
by the same cyclic bound. -/
theorem restricted {X₀ : Finset ℕ} {d : ℕ}
    (hold : Tested A A.old C H Tq) (hzero : Tested A X₀ C H Tq)
    (hshift : A.oldFixed ⊆ X₀.image (· + d))
    (hsize : (A.old.card : ℝ) ≤ k * √((A.q : ℝ)*u))
    (hsize₀ : (X₀.card : ℝ) ≤ k * √(A.q : ℝ))
    (hC : 0 ≤ C) (hB : 2*C ≤ B) (hH : 0 ≤ H) (hP : H+20 ≤ P)
    (hk : 1 ≤ k) (hu : 1 ≤ u) (hT : 1 ≤ T) (hTq : T ≤ Tq) :
    Bounds A B P k u 1 T := by
  have hq : 0 < (A.q : ℝ) := by exact_mod_cast A.pos
  have hr := Real.sqrt_pos.mpr hq
  have ha : (A.old.card : ℝ) / √(A.q : ℝ) ≤ k * √u := by
    apply (div_le_iff₀ hr).mpr
    rw [Real.sqrt_mul hq.le] at hsize
    exact hsize.trans_eq (by ring)
  have hz := (div_le_iff₀ hr).mpr hsize₀
  refine ⟨hold.full.weaken ?_, (hzero.full.translate d hshift).weaken ?_,
    hold.label.weaken (scale_label hH hP hk hT hTq (by positivity) ha),
    (hzero.label.translate d hshift).weaken
      (scale_both hH hP hk (hT.trans hTq) (by positivity) hz)⟩
  · rw [mul_one]
    exact scale_full hC hB hk (Real.one_le_sqrt.mpr hu) ha
  · rw [Real.sqrt_one]
    exact scale_full hC hB hk le_rfl (by rw [mul_one]; exact hz)

end Position

/-- The four actual counts are formed from the same radices in the same order.
No factor for choosing an outgoing carry occurs. -/
theorem position_table (A : ℕ → Position) (n v : ℕ)
    {k u f : ℕ → ℝ} {B P T U V W W₀ : ℝ}
    (hk : ∀ i < n, 0 ≤ k i) (hu : ∀ i < n, 1 ≤ u i) (hf : ∀ i < n, 0 ≤ f i)
    (hp : 0 ≤ P) (ht : 1 ≤ T)
    (hU : (∏ i ∈ range n, u i) = U) (hF : (∏ i ∈ range n, f i) = V * W₀ / W)
    (h : ∀ i < n, (A i).Bounds B P (k i) (u i) (f i) T) :
    let pairs := fun a b ↦
      let X := concatenate (fun i ↦ (A i).block a b) n
      ((sumPairs X.left X.right v).card : ℝ)
    pairs false false ≤ B ^ n * (∏ i ∈ range n, k i) * √(U * V * W₀ / W) ∧
    pairs true false ≤ B ^ n * (∏ i ∈ range n, k i) * √(V * W₀ / W) ∧
    pairs false true ≤ (2*P) ^ n * (∏ i ∈ range n, k i) * (1 + √U / T) ∧
    pairs true true ≤ P ^ n * ∏ i ∈ range n, k i := by
  let a := fun i ↦ B*k i*√(u i*f i)
  let b := fun i ↦ B*k i*√(f i)
  let c := fun i ↦ P*k i*(1+√(u i)/T)
  let e := fun i ↦ P*k i
  have hn {i : ℕ} {x : ℝ} {D : Block} (hD : CyclicBound D.q D.left D.right x) :
      0 ≤ x := (Nat.cast_nonneg _).trans (hD _ (Nat.mod_lt i D.pos))
  have ha : ∀ i < n, CyclicBound ((A i).block false false).q
      ((A i).block false false).left ((A i).block false false).right (a i) :=
    fun i hi ↦ (h i hi).neither
  have hb : ∀ i < n, CyclicBound ((A i).block true false).q
      ((A i).block true false).left ((A i).block true false).right (b i) :=
    fun i hi ↦ (h i hi).fixOld
  have hc : ∀ i < n, CyclicBound ((A i).block false true).q
      ((A i).block false true).left ((A i).block false true).right (c i) :=
    fun i hi ↦ (h i hi).fixNew
  have he : ∀ i < n, CyclicBound ((A i).block true true).q
      ((A i).block true true).left ((A i).block true true).right (e i) :=
    fun i hi ↦ (h i hi).both
  have H := product_table (range n) (a := a) (b := b) (c := c) (e := e) (B := B)
    (fun i hi ↦ hk i (mem_range.mp hi)) (fun i hi ↦ hu i (mem_range.mp hi))
    (fun i hi ↦ hf i (mem_range.mp hi)) hp ht hU hF
    (fun i hi ↦ ⟨hn (i := v) (ha i (mem_range.mp hi)), le_rfl⟩)
    (fun i hi ↦ ⟨hn (i := v) (hb i (mem_range.mp hi)), le_rfl⟩)
    (fun i hi ↦ ⟨hn (i := v) (hc i (mem_range.mp hi)), le_rfl⟩)
    (fun i hi ↦ ⟨hn (i := v) (he i (mem_range.mp hi)), le_rfl⟩)
  rw [card_range] at H
  exact ⟨(concatenated_pairs _ n v ha).trans H.1,
    (concatenated_pairs _ n v hb).trans H.2.1, (concatenated_pairs _ n v hc).trans H.2.2.1,
    (concatenated_pairs _ n v he).trans H.2.2.2⟩

end Erdos66.Remote
end
end

