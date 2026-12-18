import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Finset
namespace NearCount
noncomputable section
abbrev T := (ℕ × ℕ) × (ℕ × ℕ)
def I (X : ℕ) := Ioc X (2*X)
def Q (X : ℕ) := (I X ×ˢ I X) ×ˢ (I X ×ˢ I X)
def a (X : ℕ) (t : T) := |(t.1.1:ℝ)+t.1.2-t.2.1-t.2.2|/X
def b (X : ℕ) (t : T) := |(t.1.1:ℝ)*t.1.2-t.2.1*(t.2.2:ℝ)|/(X:ℝ)^2
def S (X : ℕ) (r : ℝ) := (Q X).filter fun t => a X t ≤ r ∧ b X t ≤ r
lemma size (X : ℕ) : (I X).card = X := by unfold I; rw [Nat.card_Ioc]; omega

lemma width (s : Finset ℕ) (c w : ℝ) (hw : 0 ≤ w)
    (h : ∀ i ∈ s, |(i:ℝ)-c| ≤ w) : (s.card:ℝ) ≤ 1+2*w := by
  by_cases hs : s.Nonempty
  · have hm := min'_mem s hs
    have hn := max'_mem s hs
    have hle := min'_le s _ hn
    have sub : s ⊆ Icc (s.min' hs) (s.max' hs) :=
      fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi, le_max' _ _ hi⟩
    have hc := card_le_card sub
    rw [Nat.card_Icc] at hc
    have hcast : (s.card:ℝ) + s.min' hs ≤ s.max' hs + (1:ℝ) := by exact_mod_cast (show s.card + s.min' hs ≤ s.max' hs + 1 by omega)
    linarith [(abs_le.mp (h _ hm)).1, (abs_le.mp (h _ hn)).2]
  · rw [not_nonempty_iff_eq_empty.mp hs]; simp; linarith

lemma fibers {α β : Type} [DecidableEq β] (s : Finset α) (t : Finset β)
    (f : α → β) (h : ∀ x ∈ s, f x ∈ t) :
    (s.card:ℝ) = ∑ y ∈ t, ((s.filter fun x => f x = y).card:ℝ) := by
  simpa using (sum_fiberwise_of_maps_to (s := s) (t := t) (g := f) h (fun _ => (1:ℝ))).symm

lemma injectWidth (s : Finset T) (f : T → ℕ) (c w : ℝ) (hw : 0 ≤ w)
    (h : ∀ i ∈ s, |(f i:ℝ)-c| ≤ w)
    (hi : Set.InjOn f (s : Set T)) : (s.card:ℝ) ≤ 1+2*w := by
  rw [← card_image_of_injOn hi]
  apply width _ c _ hw
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  exact h i hi

lemma bounds {X : ℕ} (hx : 2 ≤ X) {r : ℝ} (_hr : 0 ≤ r) {t : T} (ht : t ∈ S X r) :
    |(t.1.1:ℝ)+t.1.2-t.2.1-t.2.2| ≤ r*X ∧
    |(t.2.1:ℝ)-t.1.1| * |(t.2.1:ℝ)-t.1.2| ≤ 3*X^2*r := by
  obtain ⟨hq,h1,h2⟩ := mem_filter.mp ht
  have xp : (0:ℝ) < X := by positivity
  have ha := (div_le_iff₀ xp).mp h1
  have hb := (div_le_iff₀ (pow_pos xp 2)).mp h2
  have hk : (t.2.1:ℝ) ≤ 2*X := by
    exact_mod_cast (mem_Ioc.mp (mem_product.mp (mem_product.mp hq).2).1).2
  refine ⟨ha,?_⟩
  rw [← abs_mul, show ((t.2.1:ℝ)-t.1.1)*(t.2.1-t.1.2) =
    (t.1.1*t.1.2-t.2.1*(t.2.2:ℝ)) - t.2.1*(t.1.1+t.1.2-t.2.1-(t.2.2:ℝ)) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul (t.2.1:ℝ), show |(t.2.1:ℝ)| = (t.2.1:ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
  linarith only [hb, mul_le_mul hk ha (abs_nonneg _) (by positivity)]

def dist (i k : ℕ) := i-k+(k-i)
lemma block {X : ℕ} (hx : 2 ≤ X) {r : ℝ} (hr : 0 ≤ r)
    (s : Finset T) (k i d : ℕ) (hd : dist i k = d)
    (h : ∀ t ∈ s, t ∈ S X r ∧ t.2.1 = k ∧ t.1.1 = i) :
    (s.card:ℝ) ≤ ((if d=0 then (X:ℝ) else 1+6*(X:ℝ)^2*r*(d:ℝ)⁻¹))*(1+2*r*X) := by
  let J := s.image (fun t => t.1.2)
  have hj : (J.card:ℝ) ≤ (if d=0 then (X:ℝ) else 1+6*(X:ℝ)^2*r*(d:ℝ)⁻¹) := by
    split
    · apply le_trans (b := ((I X).card:ℝ)) _ (by rw [size])
      apply Nat.cast_le.mpr
      apply card_le_card
      intro j hmem
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hmem
      exact (mem_product.mp (mem_product.mp (mem_filter.mp (h t ht).1).1).1).2
    next hne =>
      refine (width J k (3*X^2*r*(d:ℝ)⁻¹) (by positivity) ?_).trans ?_
      swap
      · exact le_of_eq (by ring)
      intro j hmem
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hmem
      obtain ⟨hs,hk,hi⟩ := h t ht
      have he := (bounds hx hr hs).2
      rw [hk,hi] at he
      have hh : |(k:ℝ)-i| = d := by
        unfold dist at hd
        rcases le_total i k with hl|hl
        · rw [abs_of_nonneg (by exact_mod_cast sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr hl) : (0:ℝ) ≤ k-i)]
          rw [← Nat.cast_sub hl]; exact_mod_cast (show k-i=d by omega)
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hl)), ← Nat.cast_sub hl]
          exact_mod_cast (show i-k=d by omega)
      rw [hh, abs_sub_comm] at he
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0:ℝ)<d),mul_comm]
      exact he
  rw [fibers s J (fun t => t.1.2) (fun t ht => mem_image_of_mem _ ht)]
  apply le_trans (b := ∑ _j ∈ J, (1+2*r*X:ℝ))
  · apply sum_le_sum
    intro j _
    rw [show (1+2*r*X:ℝ) = 1+2*(r*X) by ring]
    apply injectWidth _ (fun t => t.2.2) ((i:ℝ)+j-k) _ (by positivity)
    · intro t ht
      obtain ⟨ht,hj⟩ := mem_filter.mp ht
      obtain ⟨hs,hk,hi⟩ := h t ht
      rw [abs_sub_comm, ← hi, ← hj, ← hk]
      exact (bounds hx hr hs).1
    intro t ht u hu eq
    obtain ⟨ht,hjt⟩ := mem_filter.mp ht
    obtain ⟨hu,hju⟩ := mem_filter.mp hu
    exact Prod.ext (Prod.ext ((h t ht).2.2.trans (h u hu).2.2.symm) (hjt.trans hju.symm))
      (Prod.ext ((h t ht).2.1.trans (h u hu).2.1.symm) eq)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hj (by positivity)

lemma countBound {X : ℕ} (hx : 2 ≤ X) {r : ℝ} (hr : 0 ≤ r) :
    ((S X r).card:ℝ) ≤ 106*(X:ℝ)^2*(1+Real.log X)*(1+X*r)^2 := by
  let D := Icc 1 X
  let W := fun d : ℕ => if d=0 then (X:ℝ) else 1+6*(X:ℝ)^2*r*(d:ℝ)⁻¹
  have wp (d) : 0 ≤ W d := by unfold W; split <;> positivity
  have hK (t : T) (ht : t ∈ S X r) : t.2.1 ∈ I X :=
    (mem_product.mp (mem_product.mp (mem_filter.mp ht).1).2).1
  have hI (t : T) (ht : t ∈ S X r) : t.1.1 ∈ I X :=
    (mem_product.mp (mem_product.mp (mem_filter.mp ht).1).1).1
  rw [fibers _ _ _ hK]
  apply le_trans (b := ∑ k ∈ I X, ∑ d ∈ insert 0 D, 2 * W d * (1+2*r*X))
  · apply sum_le_sum
    intro k hk
    let B := (S X r).filter fun t => t.2.1 = k
    have hd (t : T) (ht : t ∈ B) : dist t.1.1 k ∈ insert 0 D := by
      have h1 := mem_Ioc.mp hk
      have h2 := mem_Ioc.mp (hI t (mem_filter.mp ht).1)
      simp only [mem_insert,D,mem_Icc,dist]
      omega
    rw [fibers B _ _ hd]
    apply sum_le_sum
    intro d _
    let G := B.filter fun t => dist t.1.1 k = d
    let J := G.image fun t => t.1.1
    have hj : J.card ≤ 2 := by
      apply le_trans (b := (insert (k+d) {k-d} : Finset ℕ).card)
      · apply card_le_card
        intro y hy
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
        have he := (mem_filter.mp ht).2
        simp only [mem_insert,mem_singleton]
        unfold dist at he
        omega
      · exact (card_insert_le _ _).trans (by simp)
    rw [fibers G J (fun t => t.1.1) (fun t ht => mem_image_of_mem _ ht)]
    apply le_trans (b := ∑ _i ∈ J, W d * (1+2*r*X))
    · apply sum_le_sum
      intro i hi
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
      apply block hx hr _ k t.1.1 d (mem_filter.mp ht).2
      intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      exact ⟨(mem_filter.mp (mem_filter.mp hy).1).1,(mem_filter.mp (mem_filter.mp hy).1).2,he⟩
    rw [sum_const,nsmul_eq_mul, mul_assoc 2 (W d)]
    exact mul_le_mul_of_nonneg_right (show (J.card:ℝ) ≤ 2 by exact_mod_cast hj) (mul_nonneg (wp d) (by positivity : (0:ℝ) ≤ 1+2*r*X))
  rw [sum_const,nsmul_eq_mul,size, ← sum_mul, ← mul_sum, sum_insert (by simp [D])]
  have hh := harmonic_le_one_add_log X
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  have hl : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have hw : ∑ d ∈ D, W d ≤ X + 6*(X:ℝ)^2*r*(1+Real.log X) := by
    calc
      _ = ∑ d ∈ D, (1+6*(X:ℝ)^2*r*(d:ℝ)⁻¹) := by
        apply sum_congr rfl
        intro d hd
        have hn : d ≠ 0 := by have := (mem_Icc.mp hd).1; omega
        simp [W,hn]
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, sum_const,nsmul_eq_mul,mul_one,
          show D.card = X by unfold D; rw [Nat.card_Icc]; omega]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [show W 0 = X by simp [W]]
  apply le_trans (b := (X:ℝ) * (2 * (X + (X + 6*(X:ℝ)^2*r*(1+Real.log X))) * (1+2*r*X)))
  · gcongr
  have h1 : (1:ℝ)+2*r*X ≤ 2*(1+X*r) := by linarith
  have h2 : (X:ℝ)+(X+6*(X:ℝ)^2*r*(1+Real.log X)) ≤
      26*X*(1+Real.log X)*(1+X*r) := by
    linarith only [show 0 ≤ (X:ℝ) by positivity, show 0 ≤ X*Real.log X by positivity,
      show 0 ≤ (X:ℝ)^2*r*(1+Real.log X) by positivity]
  apply le_trans (b := (X:ℝ) * (2 * (26*X*(1+Real.log X)*(1+X*r)) * (2*(1+X*r))))
  · gcongr
  linarith only [show 0 ≤ (X:ℝ)^2*(1+Real.log X)*(1+X*r)^2 by positivity]

lemma zero {X : ℕ} (hx : 2 ≤ X) : (S X 0).card = 2*X^2-X := by
  let J := I X ×ˢ I X
  let U := J.image (fun p => (p,p))
  let V := J.image (fun p => (p,p.swap))
  let D := (I X).image (fun i => ((i,i),(i,i)))
  have hu : U.card = X^2 := by
    unfold U
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    simp [J, size, sq]
  have hv : V.card = X^2 := by
    unfold V
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    simp [J, size, sq]
  have hd : D.card = X := by
    unfold D
    rw [card_image_of_injective _ (fun _ _ h => congrArg (fun t : T => t.1.1) h),size]
  have hi : U ∩ V = D := by
    ext ⟨⟨i,j⟩,k,l⟩
    simp [U,V,D,J,Prod.ext_iff]
    <;> grind
  have he : S X 0 = U ∪ V := by
    ext ⟨⟨i,j⟩,k,l⟩
    constructor
    · intro h
      have hq := (mem_product.mp (mem_filter.mp h).1).1
      obtain ⟨ha,hb⟩ := bounds hx le_rfl h
      change |(i:ℝ)+j-k-l| ≤ 0*X at ha
      change |(k:ℝ)-i| * |(k:ℝ)-j| ≤ 3*X^2*0 at hb
      have he : i+j=k+l := by
        have h1 : (i:ℝ)+j=k+l := by linarith [le_abs_self ((i:ℝ)+j-k-l),neg_le_abs ((i:ℝ)+j-k-l)]
        exact_mod_cast h1
      have hh : |(k:ℝ)-i| * |(k:ℝ)-j| = 0 :=
        le_antisymm (by simpa using hb) (by positivity)
      simp only [mul_eq_zero,abs_eq_zero,sub_eq_zero,Nat.cast_inj] at hh
      rcases hh with h1|h1
      · exact mem_union_left _ (mem_image.mpr ⟨(i,j),hq,by simp [h1,show j=l by omega]⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨(i,j),hq,by simp [h1,show i=l by omega]⟩)
    · intro h
      have hp : (0:ℝ) < X := by positivity
      simp only [U,V,J,mem_union,mem_image,mem_product,Prod.exists,Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨i,j,⟨hi,hj⟩,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨i,j,⟨hi,hj⟩,⟨rfl,rfl⟩,rfl,rfl⟩ <;>
        apply mem_filter.mpr <;> constructor
      · exact mem_product.mpr ⟨mem_product.mpr ⟨hi,hj⟩,mem_product.mpr ⟨hi,hj⟩⟩
      · simp only [a,b]; ring_nf; simp
      · exact mem_product.mpr ⟨mem_product.mpr ⟨hi,hj⟩,mem_product.mpr ⟨hj,hi⟩⟩
      · simp only [a,b]; ring_nf; simp [mul_comm]
  have hh := card_union_add_card_inter U V
  rw [hi,hu,hv,hd] at hh
  rw [he]
  omega

lemma numeric (x u y : ℝ) (hx : 0 ≤ x) (hu : 0 < u) (hy : 1 ≤ y) :
    (1+x*(y/u))^2 * (1/y^5) ≤
    4 * (1+(x/u)^2) * (1/y-1/(y+1)) := by
  have hy0 : 0 < y := by linarith
  have he : (1+x*(y/u))^2 ≤ 2*(1+(x/u)^2)*y^2 := by
    apply le_trans (b := (y+x*(y/u))^2)
    · gcongr
    have hh := mul_nonneg (sq_nonneg (1-x/u)) (sq_nonneg y)
    rw [show x*(y/u)=x/u*y by ring]
    nlinarith only [sq_nonneg (y-x/u*y)]
  apply (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1/y^5)).trans
  have hh : 1/y^3 ≤ 2 * (1/y-1/(y+1)) := by
    field_simp
    nlinarith
  apply le_trans (b := 2*(1+(x/u)^2)*(1/y^3))
  · exact le_of_eq (by field_simp)
  apply le_trans (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*(1+(x/u)^2)))
  exact le_of_eq (by ring)

def weight (X : ℕ) (U : ℝ) (t : T) := 1/(1+U*(a X t+b X t))^5
def idx (X : ℕ) (U : ℝ) (t : T) := ⌊U*(a X t+b X t)⌋₊
def coef (X : ℕ) (U : ℝ) := 106*(X:ℝ)^2*(1+Real.log X) * (4*(1+((X:ℝ)/U)^2))
lemma layer {X : ℕ} (hx : 2 ≤ X) {U : ℝ} (hu : 1 ≤ U) (n : ℕ) :
    (∑ t ∈ Q X with idx X U t = n, weight X U t) ≤
      coef X U * (1/((n:ℝ)+1)-1/((n:ℝ)+1+1)) := by
  let y := (n:ℝ)+1
  have hp : 0 < U := by linarith
  have hy : 1 ≤ y := by unfold y; simp
  have hy0 : 0 < y := by linarith
  have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega) : (1:ℝ) ≤ X)
  let G := (Q X).filter fun t => idx X U t = n
  have hsub : G ⊆ S X (y/U) := by
    intro t ht
    obtain ⟨ht,hi⟩ := mem_filter.mp ht
    have ha : 0 ≤ a X t := by unfold a; positivity
    have hb : 0 ≤ b X t := by unfold b; positivity
    have h : U*(a X t+b X t) < y := by
      unfold y
      rw [← hi]
      exact Nat.lt_floor_add_one _
    refine mem_filter.mpr ⟨ht, ?_, ?_⟩ <;> rw [le_div_iff₀ hp] <;> nlinarith
  calc
    _ ≤ ∑ _t ∈ G, 1/y^5 := by
      apply sum_le_sum
      intro t ht
      have hi := (mem_filter.mp ht).2
      have ha : 0 ≤ a X t := by unfold a; positivity
      have hb : 0 ≤ b X t := by unfold b; positivity
      have he : y ≤ 1+U*(a X t+b X t) := by
        unfold y
        rw [← hi,add_comm]
        exact add_le_add le_rfl (Nat.floor_le (by positivity))
      unfold weight
      gcongr
    _ ≤ (106*(X:ℝ)^2*(1+Real.log X)*(1+X*(y/U))^2) * (1/y^5) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hsub)).trans
        (countBound hx (by positivity))) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, coef, mul_assoc (106*(X:ℝ)^2*(1+Real.log X))]
      exact mul_le_mul_of_nonneg_left (numeric X U y (by positivity) hp hy) (by positivity)

lemma weighted {X : ℕ} (hx : 2 ≤ X) {U : ℝ} (hu : 1 ≤ U) :
    U/(X:ℝ)^4 * (∑ t ∈ Q X, weight X U t) ≤
      424*(1+Real.log X)*(1/U+U/(X:ℝ)^2) := by
  let N := (Q X).sup (idx X U) + 1
  have hm (t : T) (ht : t ∈ Q X) : idx X U t ∈ range N :=
    mem_range.mpr (Nat.lt_succ_of_le (le_sup ht))
  have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega) : (1:ℝ) ≤ X)
  have hp : 0 < U := by linarith
  have hc : 0 ≤ coef X U := by unfold coef; positivity
  have h : ∑ t ∈ Q X, weight X U t ≤ coef X U := by
    rw [← sum_fiberwise_of_maps_to hm (weight X U)]
    apply (sum_le_sum (fun n (_ : n ∈ range N) => layer hx hu n)).trans
    rw [← mul_sum]
    apply mul_le_of_le_one_right hc
    let f (n : ℕ) := -(1/((n:ℝ)+1))
    calc
      _ = ∑ n ∈ range N, (f (n+1)-f n) := by
        apply sum_congr rfl
        intro n _
        simp only [f,Nat.cast_add,Nat.cast_one]
        ring
      _ = f N - f 0 := sum_range_sub f N
      _ ≤ 1 := by
        simp only [f,Nat.cast_zero,zero_add,div_one]
        linarith [show 0 ≤ 1/((N:ℝ)+1) by positivity]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ U/(X:ℝ)^4)).trans
  unfold coef
  exact le_of_eq (by field_simp; ring)
end
end NearCount
theorem Conjectures.TwinPrimes.NearProductsSumAndProduct : (
by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
    let I := Finset.Ioc X (2*X)
    let Q := (I ×ˢ I) ×ˢ (I ×ˢ I)
    let a := fun t : (ℕ × ℕ) × (ℕ × ℕ) => |(t.1.1:ℝ)+t.1.2-t.2.1-t.2.2|/X
    let b := fun t : (ℕ × ℕ) × (ℕ × ℕ) => |(t.1.1:ℝ)*t.1.2-t.2.1*(t.2.2:ℝ)|/(X:ℝ)^2
    let count := fun r : ℝ => (Q.filter fun t => a t ≤ r ∧ b t ≤ r).card
    count 0 = 2*X^2-X ∧ (∀ r : ℝ, 0 ≤ r →
     (count r:ℝ) ≤ 106*(X:ℝ)^2*(1+Real.log X)*(1+X*r)^2) ∧
    ∀ U : ℝ, 1 ≤ U → U/(X:ℝ)^4 * (∑ t ∈ Q, 1/(1+U*(a t+b t))^5) ≤
     C*(1+Real.log X)*(1/U+U/(X:ℝ)^2)
) := by
  refine ⟨424, by norm_num, ?_⟩
  intro X hx I Q a b count
  exact ⟨NearCount.zero hx, fun _ hr => NearCount.countBound hx hr,
    fun _ hu => NearCount.weighted hx hu⟩

