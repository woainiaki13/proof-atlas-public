import Mathlib
import Conjectures.Goldbach.FareyHyperbolaRectangles

/- The fiber and completion congruences are equivalent to a determinant condition. -/

open Finset

namespace ChowlaFiber

private theorem nat_eq_of_dvd_sub {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (n : ℤ) ∣ (a : ℤ) - (b : ℤ)) : a = b := by
  have hm := Int.modEq_iff_dvd.mpr h
  dsimp [Int.ModEq] at hm
  rw [Int.emod_eq_of_lt (by positivity) (Int.ofNat_lt.mpr hb),
    Int.emod_eq_of_lt (by positivity) (Int.ofNat_lt.mpr ha)] at hm
  exact_mod_cast hm.symm

def relates (H α x y k : ℕ) : Prop :=
  ∃ z : ℤ, (y : ℤ) = (α : ℤ) * (x : ℤ) + (H : ℤ) * z ∧
    (x : ℤ) ∣ z * (k : ℤ) - 1

def determinantCondition (H x y k : ℕ) : Prop :=
  x.Coprime k ∧ (x : ℤ) ∣ (y : ℤ) * (k : ℤ) - (H : ℤ)

private theorem coprime_of_inverse {x k : ℕ} {z : ℤ}
    (h : (x : ℤ) ∣ z * (k : ℤ) - 1) :
    Nat.Coprime x z.natAbs ∧ Nat.Coprime x k := by
  obtain ⟨w, hw⟩ := h
  have hz : IsCoprime (x : ℤ) z := ⟨-w, (k : ℤ), by linear_combination hw⟩
  have hk : IsCoprime (x : ℤ) (k : ℤ) := ⟨-w, z, by linear_combination hw⟩
  exact ⟨by simpa using Int.isCoprime_iff_nat_coprime.mp hz, hk.natCoprime⟩

theorem relates_determinant {H α x y k : ℕ}
    (h : relates H α x y k) : determinantCondition H x y k := by
  obtain ⟨z, hz, hd⟩ := h
  obtain ⟨w, hw⟩ := hd
  refine ⟨(coprime_of_inverse ⟨w, hw⟩).2, ⟨(α : ℤ) * k + (H : ℤ) * w, ?_⟩⟩
  linear_combination (k : ℤ) * hz + (H : ℤ) * hw

theorem exists_fiber {H x y k : ℕ} (hH : 0 < H)
    (h : determinantCondition H x y k) : ∃ α < H, relates H α x y k := by
  obtain ⟨s, t, hst⟩ := h.1.isCoprime
  obtain ⟨d, hd⟩ := h.2
  let a : ℤ := s * y + t * d
  let α : ℕ := (a % (H : ℤ)).toNat
  have hH' : (0 : ℤ) < H := by exact_mod_cast hH
  have hα : (α : ℤ) = a % (H : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hH'.ne')
  have hαH : α < H := by exact_mod_cast (hα.trans_lt (Int.emod_lt_of_pos a hH'))
  let b : ℤ := a / (H : ℤ)
  have ha : a = (α : ℤ) + (H : ℤ) * b := by
    rw [hα]
    exact (Int.emod_add_mul_ediv a H).symm
  refine ⟨α, hαH, t + b * x, ?_, ⟨b * k - s, ?_⟩⟩
  · dsimp [a] at ha
    linear_combination -(y : ℤ) * hst + t * hd + (x : ℤ) * ha
  · linear_combination hst

private theorem same_completion {H α x y k l : ℕ} (hH : 0 < H)
    (hkx : k < x) (hlx : l < x) (hk : relates H α x y k)
    (hl : relates H α x y l) : k = l := by
  obtain ⟨z, hz, ⟨w, hw⟩⟩ := hk
  obtain ⟨z', hz', ⟨w', hw'⟩⟩ := hl
  have hH' : (H : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hH)
  have hzz : z = z' := by
    apply mul_left_cancel₀ hH'
    linear_combination hz' - hz
  subst z'
  obtain ⟨s, t, hst⟩ := Int.isCoprime_iff_nat_coprime.mpr
    (by simpa using (coprime_of_inverse ⟨w, hw⟩).1 :
      Nat.Coprime (x : ℤ).natAbs z.natAbs)
  apply nat_eq_of_dvd_sub hkx hlx
  refine ⟨s * ((k : ℤ) - l) + t * (w - w'), ?_⟩
  linear_combination t * (hw - hw') - ((k : ℤ) - l) * hst

private theorem same_fiber {H α β x y k : ℕ} (hx : 0 < x)
    (hα : α < H) (hβ : β < H) (h₁ : relates H α x y k)
    (h₂ : relates H β x y k) : α = β := by
  obtain ⟨z, hz, ⟨w, hw⟩⟩ := h₁
  obtain ⟨z', hz', ⟨w', hw'⟩⟩ := h₂
  have hxx : (x : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hx
  have hsub : ((α : ℤ) - β) * x = (H : ℤ) * (z' - z) := by
    linear_combination hz' - hz
  have hsub' : ((α : ℤ) - β) * k = (H : ℤ) * (w' - w) := by
    apply mul_right_cancel₀ hxx
    linear_combination (k : ℤ) * hsub + (H : ℤ) * (hw' - hw)
  obtain ⟨s, t, hst⟩ := (coprime_of_inverse ⟨w, hw⟩).2.isCoprime
  apply nat_eq_of_dvd_sub hα hβ
  refine ⟨s * (z' - z) + t * (w' - w), ?_⟩
  linear_combination s * hsub + t * hsub' - ((α : ℤ) - β) * hst

def completionWindow (S : ℕ) (ap bp : ℕ → ℤ) (c₁ c₂ : ℝ) (x k : ℕ) : Prop :=
  c₁ * (x : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ c₂ * (x : ℝ) ∧
    ∀ p ∈ S.primeFactors, (p : ℤ) ∣ ap p * (x : ℤ) + bp p * (k : ℤ)

noncomputable def determinantPoints (H : ℕ) (X Y : Finset ℕ)
    (S : ℕ) (ap bp : ℕ → ℤ) (c₁ c₂ : ℝ) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact (X ×ˢ Y).biUnion (fun xy =>
    ((range xy.1).filter (fun k => determinantCondition H xy.1 xy.2 k ∧
      completionWindow S ap bp c₁ c₂ xy.1 k)).image (fun k => (xy.1, xy.2, k)))

theorem determinantPoints_iff {H : ℕ} {X Y : Finset ℕ}
    {S : ℕ} {ap bp : ℕ → ℤ} {c₁ c₂ : ℝ} {x y k : ℕ} :
    (x, y, k) ∈ determinantPoints H X Y S ap bp c₁ c₂ ↔
      x ∈ X ∧ y ∈ Y ∧ k < x ∧ determinantCondition H x y k ∧
        completionWindow S ap bp c₁ c₂ x k := by
  classical
  constructor
  · intro h
    obtain ⟨⟨x', y'⟩, hxy, h⟩ := mem_biUnion.mp h
    obtain ⟨k', h', he⟩ := mem_image.mp h
    change (x', y', k') = (x, y, k) at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨(mem_product.mp hxy).1, (mem_product.mp hxy).2,
      mem_range.mp (mem_filter.mp h').1, (mem_filter.mp h').2⟩
  · rintro ⟨hx, hy, hk, hd, hw⟩
    exact mem_biUnion.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩,
      mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_range.mpr hk, hd, hw⟩, rfl⟩⟩

theorem fiber_card (H : ℕ) (hH : 0 < H) (X Y : Finset ℕ)
    (S : ℕ) (ap bp : ℕ → ℤ) (c₁ c₂ : ℝ) :
    (by
      classical
      exact ((range H ×ˢ (X ×ˢ Y)).filter (fun t : ℕ × ℕ × ℕ =>
        ∃ z : ℤ, (t.2.2 : ℤ) = (t.1 : ℤ) * (t.2.1 : ℤ) + (H : ℤ) * z ∧
          Nat.Coprime t.2.1 z.natAbs ∧
          ∃ k ∈ range t.2.1, (t.2.1 : ℤ) ∣ z * (k : ℤ) - 1 ∧
            completionWindow S ap bp c₁ c₂ t.2.1 k)).card) =
      (determinantPoints H X Y S ap bp c₁ c₂).card := by
  classical
  let P (t : ℕ × ℕ × ℕ) (k : ℕ) := k < t.2.1 ∧
    relates H t.1 t.2.1 t.2.2 k ∧ completionWindow S ap bp c₁ c₂ t.2.1 k
  let f := (range H ×ˢ (X ×ˢ Y)).filter (fun t => ∃ k, P t k)
  have hconv : (range H ×ˢ (X ×ˢ Y)).filter (fun t : ℕ × ℕ × ℕ =>
      ∃ z : ℤ, (t.2.2 : ℤ) = (t.1 : ℤ) * (t.2.1 : ℤ) + (H : ℤ) * z ∧
        Nat.Coprime t.2.1 z.natAbs ∧
        ∃ k ∈ range t.2.1, (t.2.1 : ℤ) ∣ z * (k : ℤ) - 1 ∧
          completionWindow S ap bp c₁ c₂ t.2.1 k) = f := by
    apply filter_congr
    intro t _
    constructor
    · rintro ⟨z, hz, -, k, hk, hd, hw⟩
      exact ⟨k, mem_range.mp hk, ⟨z, hz, hd⟩, hw⟩
    · rintro ⟨k, hk, ⟨z, hz, hd⟩, hw⟩
      exact ⟨z, hz, (coprime_of_inverse hd).1, k, mem_range.mpr hk, hd, hw⟩
  rw [hconv]
  let getK (t : ℕ × ℕ × ℕ) (ht : t ∈ f) := (mem_filter.mp ht).2.choose
  have hget (t : ℕ × ℕ × ℕ) (ht : t ∈ f) : P t (getK t ht) :=
    (mem_filter.mp ht).2.choose_spec
  refine card_bij (fun t ht => (t.2.1, t.2.2, getK t ht)) ?_ ?_ ?_
  · intro t ht
    obtain ⟨hk, hr, hw⟩ := hget t ht
    have hxy := mem_product.mp (mem_product.mp (mem_filter.mp ht).1).2
    exact determinantPoints_iff.mpr ⟨hxy.1, hxy.2, hk, relates_determinant hr, hw⟩
  · rintro ⟨a, x, y⟩ h₁ ⟨b, x', y'⟩ h₂ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, he⟩ := he
    obtain ⟨hk, r₁, _⟩ := hget (a, x, y) h₁
    obtain ⟨_, r₂, _⟩ := hget (b, x, y) h₂
    have ha := mem_range.mp (mem_product.mp (mem_filter.mp h₁).1).1
    have hb := mem_range.mp (mem_product.mp (mem_filter.mp h₂).1).1
    have hab := same_fiber (Nat.zero_lt_of_lt hk) ha hb r₁ (he ▸ r₂)
    exact congrArg (fun c => (c, x, y)) hab
  · rintro ⟨x, y, k⟩ ht
    obtain ⟨hx, hy, hk, hd, hw⟩ := determinantPoints_iff.mp ht
    obtain ⟨α, hα, hr⟩ := exists_fiber hH hd
    have hα' : (α, x, y) ∈ f := mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_range.mpr hα, mem_product.mpr ⟨hx, hy⟩⟩, ⟨k, hk, hr, hw⟩⟩
    obtain ⟨hl, hlr, _⟩ := hget (α, x, y) hα'
    exact ⟨(α, x, y), hα', congrArg (fun l => (x, y, l))
      (same_completion hH hl hk hlr hr)⟩

end ChowlaFiber

open Finset

namespace ChowlaFiber

noncomputable def integerWindow (a b : ℝ) : Finset ℤ :=
  Icc ⌈a⌉ ⌊b⌋

theorem mem_integerWindow {a b : ℝ} {x : ℤ} :
    x ∈ integerWindow a b ↔ a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b := by
  simp [integerWindow, Int.ceil_le, Int.le_floor]

theorem integerWindow_discrepancy {a b : ℝ} (hab : a ≤ b) :
    |((integerWindow a b).card : ℝ) - (b - a)| ≤ 1 := by
  rw [integerWindow, Int.card_Icc]
  have hpos : 0 ≤ ⌊b⌋ + 1 - ⌈a⌉ := by
    linarith [Int.ceil_mono hab, Int.ceil_le_floor_add_one b]
  have hcast :
      (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℝ) =
        (⌊b⌋ : ℝ) + 1 - (⌈a⌉ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hpos
  rw [hcast, abs_le]
  constructor <;> linarith [Int.floor_le b, Int.lt_floor_add_one b,
    Int.le_ceil a, Int.ceil_lt_add_one a]

def progressionEmbedding {d : ℤ} (hd : d ≠ 0) (r : ℤ) : ℤ ↪ ℤ where
  toFun n := r + d * n
  inj' := fun _ _ h => mul_left_cancel₀ hd (add_left_cancel h)

theorem progressionWindow_eq {a b : ℝ} {d : ℤ} (hd : 0 < d) (r : ℤ) :
    {x ∈ integerWindow a b | x ≡ r [ZMOD d]} =
      (integerWindow ((a - r) / d) ((b - r) / d)).map (progressionEmbedding hd.ne' r) := by
  classical
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  ext x
  simp only [mem_filter, mem_integerWindow, mem_map, Int.modEq_iff_dvd]
  change (_ ∧ d ∣ r - x) ↔ ∃ n : ℤ, _ ∧ r + d * n = x
  constructor
  · rintro ⟨⟨hx₁, hx₂⟩, n, hn⟩
    have hx : x = r + d * (-n) := by linarith
    refine ⟨-n, ⟨(div_le_iff₀ hd').mpr ?_, (le_div_iff₀ hd').mpr ?_⟩, hx.symm⟩
    · rw [hx] at hx₁
      push_cast at hx₁ ⊢
      nlinarith
    · rw [hx] at hx₂
      push_cast at hx₂ ⊢
      nlinarith
  · rintro ⟨n, ⟨hn₁, hn₂⟩, rfl⟩
    push_cast
    exact ⟨⟨by linarith [(div_le_iff₀ hd').mp hn₁],
      by linarith [(le_div_iff₀ hd').mp hn₂]⟩, -n, by ring⟩

theorem progressionWindow_discrepancy {a b : ℝ} (hab : a ≤ b)
    {d : ℤ} (hd : 0 < d) (r : ℤ) :
    |({x ∈ integerWindow a b | x ≡ r [ZMOD d]}.card : ℝ) - (b - a) / d| ≤ 1 := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [progressionWindow_eq hd, card_map]
  have h := integerWindow_discrepancy
    (div_le_div_of_nonneg_right (sub_le_sub_right hab (r : ℝ)) hd'.le)
  convert h using 2
  ring

end ChowlaFiber

namespace ChowlaFiber

abbrev MatrixPoint := (ℤ × ℤ) × (ℤ × ℤ)

def determinant (M : MatrixPoint) : ℤ :=
  M.1.1 * M.2.2 - M.1.2 * M.2.1

theorem shortRow_modulus {u S : ℕ} {c v D d₀ : ℤ} :
    (∃ d : ℤ, u * d - c * v = D ∧ d ≡ d₀ [ZMOD S]) ↔
      ((c * v : ℤ) : ZMod (u * S)) = ((u : ℤ) * d₀ - D : ℤ) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · rintro ⟨d, hd, hm⟩
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hm
    refine ⟨k, ?_⟩
    push_cast
    linear_combination hd + (u : ℤ) * hk
  · rintro ⟨k, hk⟩
    push_cast at hk
    refine ⟨d₀ - (S : ℤ) * k, ?_, ?_⟩
    · linear_combination hk
    · exact Int.modEq_iff_dvd.mpr ⟨k, by ring⟩

theorem shortRow_unique {u c v d₁ d₂ D : ℤ} (hu : u ≠ 0)
    (h₁ : u * d₁ - c * v = D) (h₂ : u * d₂ - c * v = D) : d₁ = d₂ := by
  apply mul_left_cancel₀ hu
  linear_combination h₁ - h₂

theorem coprime_shortRow {u S : ℕ} {c : ℤ} (hc : IsUnit (c : ZMod S)) :
    IsUnit (c : ZMod (u * S)) ↔ u.Coprime c.natAbs := by
  have isUnit_int (q : ℕ) : IsUnit (c : ZMod q) ↔ c.natAbs.Coprime q := by
    rw [ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_nat_coprime]
    simpa only [Int.natAbs_natCast] using Nat.coprime_comm (m := c.natAbs) (n := q)
  rw [isUnit_int] at hc ⊢
  rw [Nat.coprime_mul_iff_right, and_iff_left hc, Nat.coprime_comm]

theorem shear_determinant (x c y d k : ℤ) :
    x * (d + k * y) - (c + k * x) * y = x * d - c * y := by
  ring

theorem swap_ratio {x c y d D : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hdet : x * d - c * y = D) :
    (d : ℝ) / y = (c : ℝ) / x + (D : ℝ) / ((x : ℝ) * y) := by
  have hx' : (x : ℝ) ≠ 0 := by exact_mod_cast hx
  have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy
  have hdet' : (x : ℝ) * d - (c : ℝ) * y = D := by exact_mod_cast hdet
  field_simp
  linarith

theorem gcd_topRow_dvd_det (M : MatrixPoint) :
    (Int.gcd M.1.1 M.1.2 : ℤ) ∣ determinant M :=
  dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
    (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)

theorem rescale_topRow (e x c y d : ℤ) :
    determinant ((e * x, e * c), (y, d)) = e * determinant ((x, c), (y, d)) := by
  simp [determinant]
  ring

end ChowlaFiber

/- Complete the two arithmetic progressions and bound their Fourier error. -/

namespace ChowlaFiberFourier

open Finset MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem scaledChar (u s : ℕ) [NeZero u] [NeZero s] (j : ℤ) :
    ZMod.stdAddChar ((s : ZMod (s * u)) * (j : ZMod (s * u))) =
      ZMod.stdAddChar (j : ZMod u) := by
  rw [← Int.cast_natCast s, ← Int.cast_mul, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  push_cast
  congr 1
  have hs : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have hu : (u : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne u)
  field_simp

private theorem stepped_fourier_norm (u s : ℕ) [NeZero u] [NeZero s]
    (a : ℤ) (L m : ℕ) :
    ‖∑ j ∈ range L, ZMod.stdAddChar ((m : ZMod (s * u)) *
      ((a : ZMod (s * u)) + (s : ZMod (s * u)) * (j : ZMod (s * u))))‖ =
      ‖intervalFourier u 0 L (m : ZMod u)‖ := by
  have he (j : ℕ) :
      ZMod.stdAddChar ((m : ZMod (s * u)) *
        ((a : ZMod (s * u)) + (s : ZMod (s * u)) * (j : ZMod (s * u)))) =
      ZMod.stdAddChar ((m : ZMod (s * u)) * (a : ZMod (s * u))) *
        ZMod.stdAddChar ((m : ZMod u) * (j : ZMod u)) := by
    rw [mul_add, AddChar.map_add_eq_mul, mul_left_comm (m : ZMod (s * u))]
    congr 1
    simpa only [Int.cast_mul, Int.cast_natCast] using scaledChar u s ((m : ℤ) * j)
  simp_rw [he, ← mul_sum, norm_mul, stdAddChar_norm, one_mul]
  simp [intervalFourier]

private theorem sum_zmod_cast_range {M : Type*} [AddCommMonoid M] (q : ℕ) [NeZero q]
    (f : ZMod q → M) : (∑ m : ZMod q, f m) = ∑ k ∈ range q, f k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun i _ => congrArg f (ZMod.natCast_zmod_val i).symm)

private theorem sum_zmod_reduce (u s : ℕ) [NeZero u] [NeZero s]
    (f : ZMod u → ℝ) : (∑ m ∈ range (s * u), f m) = (s : ℝ) * ∑ m : ZMod u, f m := by
  classical
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ ij : Fin s × Fin u, f (↑(finProdFinEquiv ij).val : ZMod u) :=
      (Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm
    _ = ∑ ij : Fin s × Fin u, f (ij.2.val : ZMod u) := by
      apply sum_congr rfl
      intro ij _
      simp [finProdFinEquiv]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [sum_zmod_cast_range, ← Fin.sum_univ_eq_sum_range]

private theorem stepped_completion (u s : ℕ) [NeZero u] [NeZero s]
    (d a : ℤ) (L : ℕ) (hL : L ≤ 3 * u) (B : ℝ)
    (hB : ∀ m : ZMod (s * u), ‖completeKloosterman (s * u) m d‖ ≤ B) :
    ‖∑ j ∈ range L, reciprocalPhase (s * u) d
      ((a : ZMod (s * u)) + (s : ZMod (s * u)) * (j : ZMod (s * u)))‖ ≤
      (5 + 2 * Real.log u) * B := by
  let q := s * u
  let F (m : ZMod q) := ∑ j ∈ range L,
    ZMod.stdAddChar (m * ((a : ZMod q) + (s : ZMod q) * (j : ZMod q)))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have he : (∑ j ∈ range L, reciprocalPhase q d
      ((a : ZMod q) + (s : ZMod q) * (j : ZMod q))) = (q : ℂ)⁻¹ *
      ∑ m : ZMod q, F m * completeKloosterman q (-m) d := by
    simp_rw [reciprocalPhase_fourier]
    rw [← mul_sum, sum_comm]
    simp_rw [← sum_mul]
    rfl
  change ‖∑ j ∈ range L, reciprocalPhase q d _‖ ≤ _
  rw [he, norm_mul, norm_inv, Complex.norm_natCast]
  have hu : 0 < (u : ℝ) := Nat.cast_pos.mpr (NeZero.pos u)
  have hs : 0 < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  have htotal : ∑ m : ZMod u, ‖intervalFourier u 0 L m‖ ≤
      (u : ℝ) * (5 + 2 * Real.log u) := by
    rw [sum_zmod_cast_range, sum_range_eq_add_Ico _ (NeZero.pos u)]
    have hnonzero : ∑ k ∈ Ico 1 u, ‖intervalFourier u 0 L k‖ ≤
        (u : ℝ) * (2 * (harmonic u : ℝ)) := by
      calc
        _ ≤ ∑ k ∈ Ico 1 u, (u : ℝ) * ((k : ℝ)⁻¹ + ((u - k : ℕ) : ℝ)⁻¹) :=
          sum_le_sum fun k hk => intervalFourier_norm_le_reciprocals 0 L k
            (mem_Ico.mp hk).1 (mem_Ico.mp hk).2
        _ = (u : ℝ) * (2 * ∑ k ∈ Ico 1 u, (k : ℝ)⁻¹) := by
          rw [← mul_sum, sum_add_distrib,
            sum_Ico_reflect (fun n : ℕ => (n : ℝ)⁻¹) 1 (m := u) (n := u) (by omega)]
          simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right]
          ring
        _ ≤ _ := by
          gcongr
          rw [harmonic_eq_sum_Icc, Rat.cast_sum]
          simp only [Rat.cast_inv, Rat.cast_natCast]
          exact sum_le_sum_of_subset_of_nonneg
            (fun k hk => mem_Icc.mpr ⟨(mem_Ico.mp hk).1, (mem_Ico.mp hk).2.le⟩)
            (fun _ _ _ => by positivity)
    have hzero : ‖intervalFourier u 0 L (0 : ZMod u)‖ ≤ 3 * (u : ℝ) :=
      (intervalFourier_norm_le_length 0 L 0).trans (by exact_mod_cast hL)
    have hh := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log u) hu.le
    simp only [Nat.cast_zero]
    nlinarith
  have hF : ∑ m : ZMod q, ‖F m‖ ≤ (q : ℝ) * (5 + 2 * Real.log u) := by
    rw [sum_zmod_cast_range]
    dsimp only [F, q]
    simp_rw [stepped_fourier_norm]
    rw [sum_zmod_reduce u s (fun m => ‖intervalFourier u 0 L m‖), Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left htotal hs.le
  calc
    _ ≤ (q : ℝ)⁻¹ * ∑ m : ZMod q, ‖F m‖ * B := by
      gcongr
      refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB (-m)) (norm_nonneg _)
    _ ≤ (q : ℝ)⁻¹ * (((q : ℝ) * (5 + 2 * Real.log u)) * B) := by
      rw [← sum_mul]
      gcongr
    _ = _ := by
      have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne s) (NeZero.ne u))
      field_simp

private theorem shifted_indicator (u s : ℕ) [NeZero u] [NeZero s]
    (a b t : ℤ) (i j : ℕ)
    (hres : (a : ZMod s) * (b : ZMod s) = (t : ZMod s)) :
    let q := s * u
    let c : ZMod q := (a : ZMod q) + (s : ZMod q) * (i : ZMod q)
    (if IsUnit c ∧ c * ((b : ZMod q) + (s : ZMod q) * (j : ZMod q)) = (t : ZMod q)
      then (1 : ℂ) else 0) = (u : ℂ)⁻¹ * ∑ m : ZMod u,
      ZMod.stdAddChar (m * (j : ZMod u)) *
        (ZMod.stdAddChar ((m.val : ZMod q) * (b : ZMod q)) *
          reciprocalPhase q (-((m.val : ℤ) * t)) c) := by
  classical
  dsimp only
  let q := s * u
  let c : ZMod q := (a : ZMod q) + (s : ZMod q) * (i : ZMod q)
  change (if IsUnit c ∧ c * _ = _ then (1 : ℂ) else 0) = (u : ℂ)⁻¹ * ∑ m : ZMod u,
      ZMod.stdAddChar (m * (j : ZMod u)) *
        (ZMod.stdAddChar ((m.val : ZMod q) * (b : ZMod q)) *
          reciprocalPhase q (-((m.val : ℤ) * t)) c)
  by_cases hc : IsUnit c
  · have hcinv : c * c⁻¹ = 1 := by
      obtain ⟨w, hw⟩ := hc
      rw [← hw, ZMod.inv_coe_unit, ← Units.val_mul, mul_inv_cancel]
      rfl
    let d : ℤ := b - t * (c⁻¹).val
    have hd : (d : ZMod q) = (b : ZMod q) - (t : ZMod q) * c⁻¹ := by
      simp [d]
    let red := ZMod.castHom (m := s) (n := q) (dvd_mul_right s u) (ZMod s)
    have hredc : red c = (a : ZMod s) := by
      dsimp only [c]
      rw [map_add, map_mul, map_intCast, map_natCast, map_natCast]
      simp
    have hredi : red c⁻¹ * (a : ZMod s) = 1 := by
      have h := congrArg red hcinv
      rwa [map_mul, hredc, map_one, mul_comm] at h
    have hdr : red (d : ZMod q) = 0 := by
      rw [hd, map_sub, map_mul, map_intCast, map_intCast, ← hres]
      rw [mul_right_comm, mul_comm _ (red c⁻¹), hredi, one_mul, sub_self]
    rw [map_intCast] at hdr
    obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd d s).mp hdr
    have hz (x : ℤ) : ((s : ZMod q) * (x : ZMod q) = 0) ↔ (x : ZMod u) = 0 := by
      rw [← ZMod.injective_stdAddChar.eq_iff, AddChar.map_zero_eq_one, scaledChar,
        ← (ZMod.stdAddChar (N := u)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff]
    let w : ZMod u := ((r + (j : ℤ) : ℤ) : ZMod u)
    have hdet : c * ((b : ZMod q) + (s : ZMod q) * (j : ZMod q)) = (t : ZMod q) ↔ w = 0 := by
      have he : (s : ZMod q) * ((r + (j : ℤ) : ℤ) : ZMod q) =
          (b : ZMod q) + (s : ZMod q) * (j : ZMod q) - (t : ZMod q) * c⁻¹ := by
        have h := congrArg (fun x : ℤ => (x : ZMod q)) hr
        push_cast at h ⊢
        rw [hd] at h
        linear_combination -h
      rw [← hz, he, sub_eq_zero]
      constructor
      · intro hv
        have h := congrArg (· * c⁻¹) hv
        rwa [mul_right_comm c _ c⁻¹, hcinv, one_mul] at h
      · intro hv
        rw [hv, mul_left_comm, hcinv, mul_one]
    have hterm (m : ZMod u) : ZMod.stdAddChar (m * (j : ZMod u)) *
        (ZMod.stdAddChar ((m.val : ZMod q) * (b : ZMod q)) *
          reciprocalPhase q (-((m.val : ℤ) * t)) c) = ZMod.stdAddChar (w * m) := by
      simp only [reciprocalPhase, hc, ite_true, Int.cast_neg, Int.cast_mul,
        Int.cast_natCast, ← AddChar.map_add_eq_mul]
      have hleft : (m.val : ZMod q) * (b : ZMod q) +
          -((m.val : ZMod q) * (t : ZMod q)) * c⁻¹ =
          (s : ZMod q) * (((m.val : ℤ) * r : ℤ) : ZMod q) := by
        have h := congrArg (fun x : ℤ => (x : ZMod q)) hr
        push_cast at h ⊢
        rw [hd] at h
        linear_combination (m.val : ZMod q) * h
      rw [hleft, scaledChar, ← AddChar.map_add_eq_mul]
      congr 1
      push_cast
      rw [ZMod.natCast_zmod_val]
      dsimp [w]
      push_cast
      ring
    simp only [hc, true_and, hdet, hterm]
    by_cases hw : w = 0
    · have hu : (u : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne u)
      simp [hw, hu]
    · have hs : (∑ x : ZMod u, ZMod.stdAddChar (w * x)) = 0 :=
        AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar u hw)
      simp [hw, hs]
  · simp [reciprocalPhase, hc]

private theorem sqrt_gcd_product (u s k n : ℕ) [NeZero u] [NeZero s] :
    Real.sqrt (((s * u).gcd (k * n) : ℕ) : ℝ) ≤
      Real.sqrt (u.gcd k : ℝ) * (Real.sqrt (s : ℝ) * Real.sqrt ((s * u).gcd n : ℝ)) := by
  let q := s * u
  have hq : 0 < q := Nat.mul_pos (NeZero.pos s) (NeZero.pos u)
  have h1 : q.gcd (k * n) ≤ q.gcd k * q.gcd n :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hq) (Nat.gcd_pos_of_pos_left _ hq))
      (gcd_mul_dvd_mul_gcd q k n)
  have h2 : q.gcd k ≤ s * u.gcd k := by
    have h := gcd_mul_dvd_mul_gcd k s u
    change k.gcd q ∣ k.gcd s * k.gcd u at h
    rw [Nat.gcd_comm k q, Nat.gcd_comm k u] at h
    exact (Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ (NeZero.pos s))
      (Nat.gcd_pos_of_pos_left _ (NeZero.pos u))) h).trans
      (Nat.mul_le_mul_right _ (Nat.le_of_dvd (NeZero.pos s) (Nat.gcd_dvd_right _ _)))
  change Real.sqrt (q.gcd (k * n) : ℝ) ≤ _
  rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ s),
    ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (u.gcd k : ℝ))]
  apply Real.sqrt_le_sqrt
  have h3 : q.gcd (k * n) ≤ u.gcd k * (s * q.gcd n) := h1.trans <| by
    simpa only [mul_assoc, mul_left_comm] using Nat.mul_le_mul_right (q.gcd n) h2
  exact_mod_cast h3

theorem progression_count (u s : ℕ) [NeZero u] [NeZero s]
    (a b t : ℤ) (L J : ℕ) (hL : L ≤ 3 * u)
    (hres : (a : ZMod s) * (b : ZMod s) = (t : ZMod s)) :
    let q := s * u
    let c (i : ℕ) : ZMod q := (a : ZMod q) + (s : ZMod q) * (i : ZMod q)
    let v (j : ℕ) : ZMod q := (b : ZMod q) + (s : ZMod q) * (j : ZMod q)
    let n := ((range L ×ˢ range J).filter
      (fun ij => IsUnit (c ij.1) ∧ c ij.1 * v ij.2 = (t : ZMod q))).card
    let k := ((range L).filter (fun i => IsUnit (c i))).card
    |(n : ℝ) - (k : ℝ) * J / u| ≤
      2 * (u.divisors.card : ℝ) * (1 + Real.log u) * (5 + 2 * Real.log u) *
        (q.divisors.card : ℝ) * Real.sqrt (s : ℝ) * Real.sqrt (q.gcd t.natAbs : ℝ) * Real.sqrt q := by
  classical
  dsimp only
  let q := s * u
  let c (i : ℕ) : ZMod q := (a : ZMod q) + (s : ZMod q) * (i : ZMod q)
  let v (j : ℕ) : ZMod q := (b : ZMod q) + (s : ZMod q) * (j : ZMod q)
  let n := ((range L ×ˢ range J).filter
    (fun ij => IsUnit (c ij.1) ∧ c ij.1 * v ij.2 = (t : ZMod q))).card
  let k := ((range L).filter (fun i => IsUnit (c i))).card
  let V := fun m : ZMod u => intervalFourier u 0 J m
  let P := fun m : ZMod u => ZMod.stdAddChar ((m.val : ZMod q) * (b : ZMod q))
  let R := fun m : ZMod u => ∑ i ∈ range L, reciprocalPhase q (-((m.val : ℤ) * t)) (c i)
  let term (m : ZMod u) (i j : ℕ) := ZMod.stdAddChar (m * (j : ZMod u)) *
      (P m * reciprocalPhase q (-((m.val : ℤ) * t)) (c i))
  have hId : (n : ℂ) = (u : ℂ)⁻¹ * ∑ m : ZMod u, V m * (P m * R m) := by
    rw [show (n : ℂ) = ∑ ij ∈ range L ×ˢ range J,
      (if IsUnit (c ij.1) ∧ c ij.1 * v ij.2 = (t : ZMod q) then (1 : ℂ) else 0) from
        (sum_boole _ _).symm, Finset.sum_product]
    simp_rw [show ∀ i j : ℕ, (if IsUnit (c i) ∧ c i * v j = (t : ZMod q)
      then (1 : ℂ) else 0) = (u : ℂ)⁻¹ * ∑ m : ZMod u, term m i j from
        fun i j => shifted_indicator u s a b t i j hres]
    simp_rw [← mul_sum]
    congr 1
    calc
      _ = ∑ i ∈ range L, ∑ m : ZMod u, ∑ j ∈ range J, term m i j := by
        exact sum_congr rfl (fun i _ => sum_comm)
      _ = ∑ m : ZMod u, ∑ i ∈ range L, ∑ j ∈ range J, term m i j := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro m _
        have he : (∑ j ∈ range J, ZMod.stdAddChar (m * (j : ZMod u))) = V m := by
          simp [V, intervalFourier]
        simp_rw [term, ← sum_mul, he, ← mul_sum]
        rfl
  have hZero : V 0 * (P 0 * R 0) = (k : ℂ) * J := by
    simp only [V, P, R, intervalFourier, Int.cast_zero, zero_add, zero_mul, ZMod.val_zero,
      Nat.cast_zero, neg_zero, AddChar.map_zero_eq_one, sum_const, card_range, nsmul_eq_mul, mul_one,
      reciprocalPhase, one_mul]
    rw [sum_boole]
    exact mul_comm _ _
  have hErr : ‖(u : ℂ)⁻¹ * ∑ m ∈ (univ : Finset (ZMod u)).erase 0, V m * (P m * R m)‖ =
      |(n : ℝ) - (k : ℝ) * J / u| := by
    rw [← sum_erase_add _ _ (mem_univ (0 : ZMod u)), hZero, mul_add] at hId
    have he : (u : ℂ)⁻¹ * (∑ m ∈ (univ : Finset (ZMod u)).erase 0, V m * (P m * R m)) =
        ((n : ℝ) - (k : ℝ) * J / u : ℝ) := by
      push_cast
      linear_combination -hId
    rw [he, Complex.norm_real, Real.norm_eq_abs]
  change |(n : ℝ) - (k : ℝ) * J / u| ≤ _
  rw [← hErr, norm_mul, norm_inv, Complex.norm_natCast]
  let B : ℝ := (5 + 2 * Real.log u) * (q.divisors.card : ℝ) *
      Real.sqrt (s : ℝ) * Real.sqrt (q.gcd t.natAbs : ℝ) * Real.sqrt q
  have hu : 0 < (u : ℝ) := Nat.cast_pos.mpr (NeZero.pos u)
  have hlog : 0 ≤ Real.log (u : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.pos u)
  have hB : ∀ m : ZMod u, ‖R m‖ ≤ Real.sqrt (u.gcd m.val : ℝ) * B := by
    intro m
    let d := -((m.val : ℤ) * t)
    have hd : d.natAbs = m.val * t.natAbs := by
      dsimp only [d]
      rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
    have h := stepped_completion u s d a L hL
      ((q.divisors.card : ℝ) * Real.sqrt (q.gcd d.natAbs : ℝ) * Real.sqrt q)
      (completeKloosterman_gcd_envelope d (fun f => completeKloosterman_weil_zmod q f d))
    refine h.trans ?_
    rw [hd]
    have hg := sqrt_gcd_product u s m.val t.natAbs
    calc
      _ ≤ (5 + 2 * Real.log u) * ((q.divisors.card : ℝ) *
          (Real.sqrt (u.gcd m.val : ℝ) * (Real.sqrt (s : ℝ) * Real.sqrt (q.gcd t.natAbs : ℝ))) *
          Real.sqrt q) := by gcongr
      _ = _ := by dsimp [B]; ring
  have hmass : ∑ m ∈ (univ : Finset (ZMod u)).erase 0, ‖V m‖ * Real.sqrt (u.gcd m.val : ℝ) ≤
      2 * (u : ℝ) * u.divisors.card * (1 + Real.log u) :=
    FareyHD8006.sum_weighted_intervalFourier u (fun m => ‖V m‖)
      (intervalFourier_norm_le_reciprocals 0 J)
  calc
    _ ≤ (u : ℝ)⁻¹ * ∑ m ∈ (univ : Finset (ZMod u)).erase 0,
        (‖V m‖ * Real.sqrt (u.gcd m.val : ℝ)) * B := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hu.le)
      refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
      rw [norm_mul, norm_mul, stdAddChar_norm, one_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hB m) (norm_nonneg _)
    _ ≤ (u : ℝ)⁻¹ * ((2 * (u : ℝ) * u.divisors.card * (1 + Real.log u)) * B) := by
      rw [← sum_mul]
      gcongr
    _ = _ := by dsimp [B, q]; field_simp

theorem progression_count_power {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u s : ℕ) [NeZero u] [NeZero s],
    ∀ (a b t : ℤ) (L J : ℕ), L ≤ 3 * u →
    (a : ZMod s) * (b : ZMod s) = (t : ZMod s) →
    let q := s * u
    let c (i : ℕ) : ZMod q := (a : ZMod q) + (s : ZMod q) * (i : ZMod q)
    let v (j : ℕ) : ZMod q := (b : ZMod q) + (s : ZMod q) * (j : ZMod q)
    let n := ((range L ×ˢ range J).filter
      (fun ij => IsUnit (c ij.1) ∧ c ij.1 * v ij.2 = (t : ZMod q))).card
    let k := ((range L).filter (fun i => IsUnit (c i))).card
    |(n : ℝ) - (k : ℝ) * J / u| ≤
      C * Real.sqrt (s : ℝ) * Real.sqrt (q.gcd t.natAbs : ℝ) * (q : ℝ) ^ (1 / 2 + ε) := by
  obtain ⟨C, hC, hpay⟩ := divisors_completion_loss (ε := ε / 2) (by positivity)
  refine ⟨2 * C ^ 2, by positivity, ?_⟩
  intro u s huI hsI a b t L J hL hres
  apply (progression_count u s a b t L J hL hres).trans
  let q := s * u
  have hq : 0 < q := Nat.mul_pos (NeZero.pos s) (NeZero.pos u)
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have huR : 0 < (u : ℝ) := Nat.cast_pos.mpr (NeZero.pos u)
  have huq : (u : ℝ) ≤ q := by
    exact_mod_cast (Nat.le_mul_of_pos_left u (NeZero.pos s))
  have hulog : 0 ≤ Real.log (u : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.pos u)
  have hlog := Real.log_le_log huR huq
  have h1 := (hpay u (NeZero.pos u)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow huR.le huq (by positivity : 0 ≤ ε / 2)) hC.le)
  have h2 := hpay q hq
  have hfactor : 2 * (u.divisors.card : ℝ) * (1 + Real.log u) * (5 + 2 * Real.log u) *
      (q.divisors.card : ℝ) ≤ (2 * C ^ 2) * (q : ℝ) ^ ε := by
    calc
      _ = (2 * (1 + Real.log u)) * (5 + 2 * Real.log u) *
          ((u.divisors.card : ℝ) * q.divisors.card) := by ring
      _ ≤ (3 + 2 * Real.log u) * (2 * (3 + 2 * Real.log q)) *
          ((u.divisors.card : ℝ) * q.divisors.card) := by
        gcongr <;> linarith
      _ = 2 * (((u.divisors.card : ℝ) * (3 + 2 * Real.log u)) *
          ((q.divisors.card : ℝ) * (3 + 2 * Real.log q))) := by ring
      _ ≤ 2 * ((C * (q : ℝ) ^ (ε / 2)) * (C * (q : ℝ) ^ (ε / 2))) := by gcongr
      _ = 2 * C ^ 2 * ((q : ℝ) ^ (ε / 2) * (q : ℝ) ^ (ε / 2)) := by ring
      _ = _ := by rw [← Real.rpow_add hqR, show ε / 2 + ε / 2 = ε by ring]
  change (2 * (u.divisors.card : ℝ) * (1 + Real.log u) * (5 + 2 * Real.log u) *
      (q.divisors.card : ℝ)) * Real.sqrt (s : ℝ) * Real.sqrt (q.gcd t.natAbs : ℝ) *
        Real.sqrt (q : ℝ) ≤ _
  calc
    _ ≤ (2 * C ^ 2) * (q : ℝ) ^ ε * Real.sqrt (s : ℝ) * Real.sqrt (q.gcd t.natAbs : ℝ) *
        Real.sqrt (q : ℝ) := by gcongr
    _ = 2 * C ^ 2 * Real.sqrt (s : ℝ) * Real.sqrt (q.gcd t.natAbs : ℝ) *
        ((q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ ε) := by
      rw [Real.sqrt_eq_rpow (q : ℝ)]
      ring
    _ = _ := by rw [← Real.rpow_add hqR]

end ChowlaFiberFourier

namespace ChowlaFiberFourier

open Finset

theorem gcd_determinant_linear (u s : ℕ) (hu : 0 < u) (hs : 0 < s) (d₀ D : ℤ) :
    (s * u).gcd ((u : ℤ) * d₀ - D).natAbs ≤ s * u.gcd D.natAbs := by
  let n := ((u : ℤ) * d₀ - D).natAbs
  have h := gcd_mul_dvd_mul_gcd n s u
  change n.gcd (s * u) ∣ n.gcd s * n.gcd u at h
  have he : u.gcd n = u.gcd D.natAbs := by
    have he' : Int.gcd (u : ℤ) ((u : ℤ) * d₀ - D) = Int.gcd (u : ℤ) D := by
      rw [show (u : ℤ) * d₀ - D = -(D - (u : ℤ) * d₀) by ring, Int.gcd_neg,
        Int.gcd_sub_mul_left_right]
    simpa only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast] using he'
  rw [Nat.gcd_comm n (s * u), Nat.gcd_comm n u, he] at h
  exact (Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ hs)
    (Nat.gcd_pos_of_pos_left _ hu)) h).trans
    (Nat.mul_le_mul_right _ (Nat.le_of_dvd hs (Nat.gcd_dvd_right _ _)))

theorem determinant_progression_power {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u s : ℕ) [NeZero u] [NeZero s],
    ∀ (a b d₀ D : ℤ) (L J : ℕ), L ≤ 3 * u →
    (a : ZMod s) * (b : ZMod s) = (u : ZMod s) * (d₀ : ZMod s) - (D : ZMod s) →
    let q := s * u
    let c (i : ℕ) : ZMod q := (a : ZMod q) + (s : ZMod q) * (i : ZMod q)
    let v (j : ℕ) : ZMod q := (b : ZMod q) + (s : ZMod q) * (j : ZMod q)
    let n := ((range L ×ˢ range J).filter (fun ij => IsUnit (c ij.1) ∧ c ij.1 * v ij.2 =
      (u : ZMod q) * (d₀ : ZMod q) - (D : ZMod q))).card
    let k := ((range L).filter (fun i => IsUnit (c i))).card
    |(n : ℝ) - (k : ℝ) * J / u| ≤ C * (s : ℝ) ^ (3 / 2 + ε) * (u : ℝ) ^ (1 / 2 + ε) *
      Real.sqrt (u.gcd D.natAbs : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := progression_count_power hε
  refine ⟨C, hC, ?_⟩
  intro u s huI hsI a b d₀ D L J hL hres
  let t : ℤ := (u : ℤ) * d₀ - D
  let q := s * u
  let r : ℝ := 1 / 2 + ε
  have hres' : (a : ZMod s) * (b : ZMod s) = (t : ZMod s) := by
    simpa only [t, Int.cast_sub, Int.cast_mul, Int.cast_natCast] using hres
  have he := hbound u s a b t L J hL hres'
  dsimp only at he ⊢
  simp only [t, Int.cast_sub, Int.cast_mul, Int.cast_natCast] at he
  refine he.trans ?_
  have hs : 0 < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  have hu : 0 < (u : ℝ) := Nat.cast_pos.mpr (NeZero.pos u)
  have hg : (q.gcd t.natAbs : ℝ) ≤ ((s * u.gcd D.natAbs : ℕ) : ℝ) := by
    exact_mod_cast gcd_determinant_linear u s (NeZero.pos u) (NeZero.pos s) d₀ D
  change C * Real.sqrt (s : ℝ) * Real.sqrt (q.gcd t.natAbs : ℝ) * (q : ℝ) ^ r ≤ _
  calc
    _ ≤ C * Real.sqrt (s : ℝ) * Real.sqrt ((s * u.gcd D.natAbs : ℕ) : ℝ) * (q : ℝ) ^ r := by
      gcongr
    _ = C * (s : ℝ) * Real.sqrt (u.gcd D.natAbs : ℝ) * (q : ℝ) ^ r := by
      rw [Nat.cast_mul, Real.sqrt_mul hs.le]
      linear_combination (C * Real.sqrt (u.gcd D.natAbs : ℝ) * (q : ℝ) ^ r) *
        Real.mul_self_sqrt hs.le
    _ = C * ((s : ℝ) ^ (1 : ℝ) * (s : ℝ) ^ r) * (u : ℝ) ^ r *
        Real.sqrt (u.gcd D.natAbs : ℝ) := by
      rw [Real.rpow_one, show (q : ℝ) = (s : ℝ) * u by simp [q], Real.mul_rpow hs.le hu.le]
      ring
    _ = _ := by
      rw [← Real.rpow_add hs, show (1 : ℝ) + r = 3 / 2 + ε by dsimp [r]; ring]

end ChowlaFiberFourier

namespace ChowlaFiberFourier

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem partition_error_budget (U V S C T : ℝ)
    (hU : 1 ≤ U) (hUV : U ≤ V) (hS : 1 ≤ S) (hC : 0 ≤ C) (hT : 0 ≤ T) :
    let M : ℕ := Nat.ceil (32 * U ^ (1 / 8 : ℝ))
    (M : ℝ) * C * S ^ (3 / 2 + 1 / 100 : ℝ) * V * U ^ (1 / 2 + 1 / 100 : ℝ) * T +
      C * S ^ (3 / 2 + 1 / 100 : ℝ) * U * V * T / M ≤
        (34 * C) * S ^ 2 * U * V * T * U ^ (-1 / 8 : ℝ) := by
  dsimp only
  let M : ℕ := Nat.ceil (32 * U ^ (1 / 8 : ℝ))
  have hpU : 0 < U := by linarith
  have hV : 0 ≤ V := by linarith
  have hpS : 0 ≤ S := by linarith
  have h8 : 1 ≤ U ^ (1 / 8 : ℝ) := Real.one_le_rpow hU (by norm_num)
  have hlo : U ^ (1 / 8 : ℝ) ≤ (M : ℝ) := by
    have hc := Nat.le_ceil (32 * U ^ (1 / 8 : ℝ))
    change 32 * U ^ (1 / 8 : ℝ) ≤ (M : ℝ) at hc
    linarith
  have hhi : (M : ℝ) ≤ 33 * U ^ (1 / 8 : ℝ) := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 32 * U ^ (1 / 8 : ℝ) by positivity)
    change (M : ℝ) < 32 * U ^ (1 / 8 : ℝ) + 1 at hc
    linarith
  have hS' : S ^ (3 / 2 + 1 / 100 : ℝ) ≤ S ^ 2 := by
    rw [← Real.rpow_natCast S 2]
    exact Real.rpow_le_rpow_of_exponent_le hS (by norm_num)
  have hinv : (M : ℝ)⁻¹ ≤ U ^ (-1 / 8 : ℝ) := by
    rw [show (-1 / 8 : ℝ) = -(1 / 8 : ℝ) by ring, Real.rpow_neg hpU.le]
    exact inv_anti₀ (lt_of_lt_of_le zero_lt_one h8) hlo
  have hpow : (M : ℝ) * U ^ (1 / 2 + 1 / 100 : ℝ) ≤ 33 * (U * U ^ (-1 / 8 : ℝ)) := by
    have hr : (1 / 8 + (1 / 2 + 1 / 100) : ℝ) ≤ (1 + (-1 / 8) : ℝ) := by norm_num
    calc
      _ ≤ (33 * U ^ (1 / 8 : ℝ)) * U ^ (1 / 2 + 1 / 100 : ℝ) := by gcongr
      _ = 33 * U ^ (1 / 8 + (1 / 2 + 1 / 100) : ℝ) := by rw [mul_assoc, ← Real.rpow_add hpU]
      _ ≤ 33 * U ^ (1 + (-1 / 8) : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU hr) (by norm_num)
      _ = _ := by rw [Real.rpow_add hpU, Real.rpow_one]
  let B := C * S ^ 2 * V * T
  have hB : 0 ≤ B := by dsimp [B]; positivity
  change (M : ℝ) * C * S ^ (3 / 2 + 1 / 100 : ℝ) * V * U ^ (1 / 2 + 1 / 100 : ℝ) * T +
    C * S ^ (3 / 2 + 1 / 100 : ℝ) * U * V * T / (M : ℝ) ≤ _
  calc
    _ = (C * S ^ (3 / 2 + 1 / 100 : ℝ) * V * T) *
        ((M : ℝ) * U ^ (1 / 2 + 1 / 100 : ℝ) + U * (M : ℝ)⁻¹) := by
      rw [div_eq_mul_inv]
      ring
    _ ≤ B * (33 * (U * U ^ (-1 / 8 : ℝ)) + U * U ^ (-1 / 8 : ℝ)) := by
      apply mul_le_mul _ _ (by positivity) hB
      · dsimp [B]
        gcongr
      · exact add_le_add hpow (mul_le_mul_of_nonneg_left hinv hpU.le)
    _ = _ := by dsimp [B]; ring

theorem divisor_scale_error_budget :
    ∃ K : ℝ, 0 < K ∧ ∀ H : ℕ, 1 ≤ H → ∀ A B : ℝ,
      (H : ℝ) ^ (1 / 100 : ℝ) ≤ A → (H : ℝ) ^ (1 / 100 : ℝ) ≤ B →
      (H.divisors.card : ℝ) ^ 3 * (min A B) ^ (-1 / 8 : ℝ) ≤ K * (H : ℝ) ^ (-1 / 100000 : ℝ) := by
  obtain ⟨K, hK, hpay⟩ := divisors_completion_loss (ε := (1 / 10000 : ℝ)) (by norm_num)
  refine ⟨K ^ 3, by positivity, ?_⟩
  intro H hH A B hA hB
  let q : ℝ := H
  let m : ℝ := min A B
  have hq : 1 ≤ q := by
    change (1 : ℝ) ≤ (H : ℝ)
    exact_mod_cast hH
  have hq0 : 0 < q := by linarith
  have hbase : q ^ (1 / 100 : ℝ) ≤ m := le_min hA hB
  have hm : 0 < m := (Real.rpow_pos_of_pos hq0 _).trans_le hbase
  have hlog := Real.log_nonneg hq
  have hlog' : 1 ≤ 3 + 2 * Real.log q := by linarith
  have hτ : (H.divisors.card : ℝ) ≤ K * q ^ (1 / 10000 : ℝ) :=
    (le_mul_of_one_le_right (by positivity) hlog').trans (hpay H (by omega))
  have hmin : m ^ (-1 / 8 : ℝ) ≤ q ^ (-1 / 800 : ℝ) := by
    calc
      _ = (m ^ (1 / 8 : ℝ))⁻¹ := by
        rw [show (-1 / 8 : ℝ) = -(1 / 8 : ℝ) by ring, Real.rpow_neg hm.le]
      _ ≤ ((q ^ (1 / 100 : ℝ)) ^ (1 / 8 : ℝ))⁻¹ := by
        apply inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hq0 _) _)
        exact Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      _ = _ := by
        rw [← Real.rpow_mul hq0.le, ← Real.rpow_neg hq0.le]
        congr 1
        ring
  change (H.divisors.card : ℝ) ^ 3 * m ^ (-1 / 8 : ℝ) ≤ K ^ 3 * q ^ (-1 / 100000 : ℝ)
  have hr : (1 / 10000 : ℝ) * (3 : ℕ) + (-1 / 800 : ℝ) ≤ (-1 / 100000 : ℝ) := by norm_num
  calc
    _ ≤ (K * q ^ (1 / 10000 : ℝ)) ^ 3 * q ^ (-1 / 800 : ℝ) := by gcongr
    _ = K ^ 3 * (q ^ (1 / 10000 : ℝ)) ^ 3 * q ^ (-1 / 800 : ℝ) := by ring
    _ = K ^ 3 * q ^ ((1 / 10000 : ℝ) * (3 : ℕ) + (-1 / 800 : ℝ)) := by
      rw [← Real.rpow_mul_natCast hq0.le, mul_assoc, ← Real.rpow_add hq0]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hq hr) (by positivity)

theorem rescaled_error_budget (m U k : ℝ) (hm : 0 < m) (hk : 1 ≤ k) (hU : m / k ≤ U) :
    U ^ (-1 / 8 : ℝ) / k ≤ m ^ (-1 / 8 : ℝ) := by
  have hk0 : 0 < k := by linarith
  have hpow : U ^ (-1 / 8 : ℝ) ≤ (m / k) ^ (-1 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (div_pos hm hk0) hU (by norm_num)
  have hden : 1 ≤ k ^ (-1 / 8 : ℝ) * k := by
    calc
      _ ≤ k ^ (-1 / 8 + 1 : ℝ) := Real.one_le_rpow hk (by norm_num)
      _ = _ := by rw [Real.rpow_add hk0, Real.rpow_one]
  calc
    _ ≤ (m / k) ^ (-1 / 8 : ℝ) / k := div_le_div_of_nonneg_right hpow hk0.le
    _ = m ^ (-1 / 8 : ℝ) / (k ^ (-1 / 8 : ℝ) * k) := by
      rw [Real.div_rpow hm.le hk0.le, div_div]
    _ ≤ m ^ (-1 / 8 : ℝ) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hden
    _ = _ := div_one _

end ChowlaFiberFourier

/- Möbius inversion gives the primitive-row density and the divisor weights. -/

namespace ChowlaMobius

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

private noncomputable def divWeight (k : ℕ) (f : ArithmeticFunction ℝ) :
    ArithmeticFunction ℝ :=
  ⟨fun n => f n / (n : ℝ) ^ k, by simp⟩

private theorem divWeight_mul (k : ℕ) (f g : ArithmeticFunction ℝ) :
    divWeight k (f * g) = divWeight k f * divWeight k g := by
  ext n
  change (f * g) n / (n : ℝ) ^ k = (divWeight k f * divWeight k g) n
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro st hst
  change f st.1 * g st.2 / (n : ℝ) ^ k =
    f st.1 / (st.1 : ℝ) ^ k * (g st.2 / (st.2 : ℝ) ^ k)
  rw [← (Nat.mem_divisorsAntidiagonal.mp hst).1, Nat.cast_mul, mul_pow, div_mul_div_comm]

private theorem divWeight_one (k : ℕ) : divWeight k 1 = 1 := by
  ext n
  change (1 : ArithmeticFunction ℝ) n / (n : ℝ) ^ k = _
  by_cases hn : n = 1
  · subst n
    simp
  · simp [hn]

theorem divisor_cancellation (H : ℕ) (hH : 0 < H) :
    (∑ e ∈ H.divisors, (μ e : ℝ) / e * (∑ g ∈ (H / e).divisors, (1 : ℝ) / g)) = 1 := by
  have heq :
      divWeight 1 (μ : ArithmeticFunction ℝ) *
        (divWeight 1 (ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) = ζ := by
    rw [← mul_assoc, ← divWeight_mul, coe_moebius_mul_coe_zeta, divWeight_one, one_mul]
  have h := congrArg (fun f : ArithmeticFunction ℝ => f H) heq
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun e g => divWeight 1 (μ : ArithmeticFunction ℝ) e *
      (divWeight 1 (ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) g)] at h
  rw [natCoe_apply, zeta_apply_ne hH.ne', Nat.cast_one] at h
  refine Eq.trans (sum_congr rfl fun e he => ?_) h
  rw [coe_mul_zeta_apply]
  change (μ e : ℝ) / e * (∑ g ∈ (H / e).divisors, (1 : ℝ) / g) =
    (μ e : ℝ) / (e : ℝ) ^ 1 * (∑ g ∈ (H / e).divisors, divWeight 1 (ζ : ArithmeticFunction ℝ) g)
  rw [pow_one]
  congr 1
  refine sum_congr rfl fun g hg => ?_
  change (1 : ℝ) / g = (ζ g : ℝ) / (g : ℝ) ^ 1
  rw [zeta_apply_ne (Nat.pos_of_mem_divisors hg).ne', Nat.cast_one, pow_one]

noncomputable def coprimeMobiusTerm (S d : ℕ) : ℝ :=
  if d.Coprime S then (μ d : ℝ) / (d : ℝ) ^ 2 else 0

theorem norm_coprimeMobiusTerm_le (S d : ℕ) : ‖coprimeMobiusTerm S d‖ ≤ (1 : ℝ) / (d : ℝ) ^ 2 := by
  rw [Real.norm_eq_abs]
  unfold coprimeMobiusTerm
  split_ifs
  · rw [abs_div, abs_of_nonneg (sq_nonneg (d : ℝ))]
    apply div_le_div_of_nonneg_right _ (sq_nonneg (d : ℝ))
    exact_mod_cast (abs_moebius_le_one (n := d))
  · rw [abs_zero]
    positivity

theorem summable_coprimeMobiusTerm (S : ℕ) : Summable (coprimeMobiusTerm S) :=
  Summable.of_norm_bounded hasSum_zeta_two.summable (norm_coprimeMobiusTerm_le S)

theorem tsum_coprimeMobiusTerm (S : ℕ) [NeZero S] :
    ∑' d : ℕ, coprimeMobiusTerm S d =
      (6 / Real.pi ^ 2) * ∏ p ∈ S.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹ := by
  let χ : DirichletCharacter ℂ S := 1
  have hre : 1 < (2 : ℂ).re := by norm_num
  have hχ (d : ℕ) : χ (d : ZMod S) = if d.Coprime S then 1 else 0 := by
    change (1 : DirichletCharacter ℂ S) (d : ZMod S) = _
    by_cases hd : d.Coprime S
    · rw [ite_eq_left hd, MulChar.one_apply ((ZMod.isUnit_iff_coprime d S).mpr hd)]
    · rw [ite_eq_right hd, MulChar.map_nonunit _ (fun h => hd ((ZMod.isUnit_iff_coprime d S).mp h))]
  have hz : LSeries (1 : ℕ → ℂ) 2 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
    rw [← hasSum_zeta_two.tsum_eq, Complex.ofReal_tsum]
    apply tsum_congr
    intro d
    cases d with
    | zero => simp
    | succ d => rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero d), Complex.cpow_two]; push_cast; rfl
  have hprod : LSeries (fun d : ℕ => χ (d : ZMod S)) 2 =
      (((Real.pi ^ 2 / 6) * ∏ p ∈ S.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹) : ℝ) : ℂ) := by
    have h := DirichletCharacter.LSeries_changeLevel (one_dvd S) (1 : DirichletCharacter ℂ 1) hre
    rw [DirichletCharacter.changeLevel_one] at h
    change LSeries (fun d : ℕ => χ (d : ZMod S)) 2 = _
    rw [h, DirichletCharacter.modOne_eq_one, hz]
    push_cast
    simp [DirichletCharacter.modOne_eq_one', Complex.cpow_neg]
  have hseries : LSeries (fun d : ℕ => χ (d : ZMod S) * (μ d : ℂ)) 2 =
      ((∑' d : ℕ, coprimeMobiusTerm S d : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro d
    cases d with
    | zero => simp [coprimeMobiusTerm]
    | succ d =>
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero d), Complex.cpow_two, hχ]
      by_cases hc : (d + 1).Coprime S
      · rw [ite_eq_left hc, one_mul, coprimeMobiusTerm, ite_eq_left hc]
        push_cast
        rfl
      · rw [ite_eq_right hc, zero_mul, zero_div, coprimeMobiusTerm, ite_eq_right hc, Complex.ofReal_zero]
  have hm := DirichletCharacter.LSeries.mul_mu_eq_one χ hre
  change LSeries (fun d : ℕ => χ (d : ZMod S)) 2 *
    LSeries (fun d : ℕ => χ (d : ZMod S) * (μ d : ℂ)) 2 = 1 at hm
  rw [hprod, hseries, ← Complex.ofReal_mul, ← Complex.ofReal_one] at hm
  have hm' := Complex.ofReal_injective hm
  have hpositive (p : ℕ) (hp : p ∈ S.primeFactors) : 0 < 1 - ((p : ℝ) ^ 2)⁻¹ := by
    have hp' : 1 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hps : 1 < (p : ℝ) ^ 2 := by nlinarith
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hps)
  have hnonzero : (∏ p ∈ S.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)) ≠ 0 :=
    (prod_pos hpositive).ne'
  have hcancel : (∏ p ∈ S.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)) *
      (∏ p ∈ S.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹) = 1 := by
    rw [← prod_mul_distrib]
    trans ∏ _p ∈ S.primeFactors, (1 : ℝ)
    · exact prod_congr rfl fun p hp => mul_inv_cancel₀ (hpositive p hp).ne'
    · simp
  apply mul_left_cancel₀ (mul_ne_zero (by positivity : Real.pi ^ 2 / 6 ≠ 0) hnonzero)
  rw [hm']
  symm
  calc
    _ = (Real.pi ^ 2 / 6 * (6 / Real.pi ^ 2)) *
        ((∏ p ∈ S.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)) *
          (∏ p ∈ S.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹)) := by ring
    _ = 1 := by rw [hcancel, mul_one]; field_simp

end ChowlaMobius


namespace ChowlaMobius

open Finset

noncomputable def intBox (l u : ℝ) : Finset ℤ := Icc ⌈l⌉ ⌊u⌋

theorem mem_intBox {l u : ℝ} {x : ℤ} : x ∈ intBox l u ↔ l ≤ (x : ℝ) ∧ (x : ℝ) ≤ u := by
  simp [intBox, Int.ceil_le, Int.le_floor]

theorem intBox_card (l u : ℝ) (hlu : l ≤ u) : |((intBox l u).card : ℝ) - (u - l)| ≤ 1 := by
  have hb : ⌈l⌉ ≤ ⌊u⌋ + 1 := (Int.ceil_le_floor_add_one l).trans (by gcongr)
  have hcard : ((intBox l u).card : ℝ) = (⌊u⌋ : ℝ) + 1 - (⌈l⌉ : ℝ) := by
    exact_mod_cast (Int.card_Icc_of_le _ _ hb)
  rw [hcard, abs_le]
  constructor <;> linarith [Int.floor_le u, Int.sub_one_lt_floor u, Int.le_ceil l, Int.ceil_lt_add_one l]

noncomputable def intProgression (l u : ℝ) (m a : ℤ) : Finset ℤ :=
  (intBox l u).filter (fun x => a ≡ x [ZMOD m])

theorem intProgression_card (l u : ℝ) (hlu : l ≤ u) (m a : ℤ) (hm : 0 < m) :
    |((intProgression l u m a).card : ℝ) - (u - l) / (m : ℝ)| ≤ 1 := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  let L := (l - (a : ℝ)) / (m : ℝ)
  let U := (u - (a : ℝ)) / (m : ℝ)
  have hb (k : ℤ) : k ∈ intBox L U ↔ a + m * k ∈ intBox l u := by
    rw [mem_intBox, mem_intBox]
    unfold L U
    push_cast
    rw [div_le_iff₀ hmR, le_div_iff₀ hmR]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have hcard : (intBox L U).card = (intProgression l u m a).card := by
    apply card_bij (fun k _ => a + m * k)
    · intro k hk
      refine mem_filter.mpr ⟨(hb k).mp hk, Int.modEq_iff_dvd.mpr ⟨k, ?_⟩⟩
      ring
    · intro k hk b hb' heq
      exact mul_left_cancel₀ hm.ne' (add_left_cancel heq)
    · intro x hx
      obtain ⟨hxbox, hxmod⟩ := mem_filter.mp hx
      obtain ⟨k, hk⟩ := hxmod.dvd
      have heq : a + m * k = x := by linarith only [hk]
      exact ⟨k, (hb k).mpr (heq.symm ▸ hxbox), heq⟩
  rw [← hcard, show (u - l) / (m : ℝ) = U - L by dsimp [U, L]; ring]
  exact intBox_card L U (div_le_div_of_nonneg_right (sub_le_sub_right hlu _) hmR.le)

noncomputable def natBox (l u : ℝ) : Finset ℕ := Icc ⌈l⌉₊ ⌊u⌋₊

theorem mem_natBox {l u : ℝ} (hu : 0 ≤ u) {x : ℕ} :
    x ∈ natBox l u ↔ l ≤ (x : ℝ) ∧ (x : ℝ) ≤ u := by
  simp [natBox, Nat.ceil_le, Nat.le_floor_iff hu]

theorem natProgression_card (l u : ℝ) (hl : 0 ≤ l) (hlu : l ≤ u) (m a : ℕ) (hm : 0 < m) :
    |(((natBox l u).filter (fun x => a ≡ x [MOD m])).card : ℝ) - (u - l) / (m : ℝ)| ≤ 1 := by
  have hbox (x : ℕ) : x ∈ natBox l u ↔ (x : ℤ) ∈ intBox l u := by
    rw [mem_natBox (hl.trans hlu), mem_intBox, Int.cast_natCast]
  have hcard : ((natBox l u).filter (fun x => a ≡ x [MOD m])).card =
      (intProgression l u m a).card := by
    apply card_bij (fun (x : ℕ) _ => (x : ℤ))
    · intro x hx
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(hbox x).mp h₁, Int.natCast_modEq_iff.mpr h₂⟩
    · intro x hx y hy heq
      exact_mod_cast heq
    · intro x hx
      obtain ⟨hxbox,hxmod⟩ := mem_filter.mp hx
      have hxnonneg : 0 ≤ x := by
        exact_mod_cast hl.trans (mem_intBox.mp hxbox).1
      have hxeq := Int.toNat_of_nonneg hxnonneg
      refine ⟨x.toNat, mem_filter.mpr ⟨(hbox _).mpr (hxeq.symm ▸ hxbox), ?_⟩, hxeq⟩
      exact Int.natCast_modEq_iff.mp (hxeq.symm ▸ hxmod)
  rw [hcard]
  simpa using intProgression_card l u hlu (m : ℤ) (a : ℤ) (by exact_mod_cast hm)

theorem mixedProgression_card (l u : ℝ) (hl : 0 ≤ l) (hlu : l ≤ u) (S a d : ℕ)
    (hS : 0 < S) (hd : 0 < d) (hcop : d.Coprime S) :
    |(((natBox l u).filter (fun x => a ≡ x [MOD S] ∧ d ∣ x)).card : ℝ) -
      (u - l) / ((d : ℝ) * (S : ℝ))| ≤ 1 := by
  let b := (Nat.chineseRemainder hcop 0 a : ℕ)
  have hmod (x : ℕ) : (a ≡ x [MOD S] ∧ d ∣ x) ↔ b ≡ x [MOD d * S] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
    have h₁ : b ≡ 0 [MOD d] := (Nat.chineseRemainder hcop 0 a).property.1
    have h₂ : b ≡ a [MOD S] := (Nat.chineseRemainder hcop 0 a).property.2
    constructor
    · rintro ⟨ha, hx⟩
      exact ⟨h₁.trans hx.modEq_zero_nat.symm, h₂.trans ha⟩
    · rintro ⟨hd', ha⟩
      exact ⟨h₂.symm.trans ha, Nat.modEq_zero_iff_dvd.mp (hd'.symm.trans h₁)⟩
  simp_rw [hmod]
  simpa using natProgression_card l u hl hlu (d * S) b (Nat.mul_pos hd hS)

end ChowlaMobius

namespace ChowlaMobius

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable def primitiveFactor (S q : ℕ) : ℝ :=
  ∑ d ∈ q.divisors.filter (fun d => d.Coprime S), (μ d : ℝ) / (d : ℝ)

theorem primitiveFactor_mem_Icc (S q : ℕ) (hq : 0 < q) :
    primitiveFactor S q ∈ Set.Icc (0 : ℝ) 1 := by
  let f : ArithmeticFunction ℝ := ⟨fun n => if n.Coprime S then 1 / (n : ℝ) else 0, by simp⟩
  have hval (n : ℕ) : f n = if n.Coprime S then 1 / (n : ℝ) else 0 := rfl
  have hf : f.IsMultiplicative := by
    refine ⟨by simp [hval], ?_⟩
    intro m n _
    simp only [hval, Nat.coprime_mul_iff_left]
    by_cases hm : m.Coprime S
    · by_cases hn : n.Coprime S
      · rw [ite_eq_left (And.intro hm hn), ite_eq_left hm, ite_eq_left hn, Nat.cast_mul]
        simp [one_div, mul_comm]
      · rw [ite_eq_right (fun h : m.Coprime S ∧ n.Coprime S => hn h.2), ite_eq_right hn, mul_zero]
    · rw [ite_eq_right (fun h : m.Coprime S ∧ n.Coprime S => hm h.1), ite_eq_right hm, zero_mul]
  have heq : primitiveFactor S q = ∏ p ∈ q.primeFactors, (1 - f p) := by
    rw [hf.prodPrimeFactors_one_sub f hq.ne', primitiveFactor, sum_filter]
    apply sum_congr rfl
    intro p hp
    rw [hval]
    split_ifs <;> ring
  have hnonneg (p : ℕ) (hp : p ∈ q.primeFactors) : 0 ≤ f p := by
    rw [hval]
    split_ifs <;> positivity
  have hone (p : ℕ) (hp : p ∈ q.primeFactors) : f p ≤ 1 := by
    rw [hval]
    split_ifs
    · have h : 1 ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
      simpa [one_div] using inv_le_one_of_one_le₀ h
    · norm_num
  rw [heq]
  exact ⟨prod_nonneg (fun p hp => sub_nonneg.mpr (hone p hp)),
    prod_le_one₀ (fun p hp => sub_nonneg.mpr (hone p hp)) (fun p hp => sub_le_self _ (hnonneg p hp))⟩

private theorem intMixedProgression_card (l u : ℝ) (hlu : l ≤ u) (S a d : ℕ)
    (hS : 0 < S) (hd : 0 < d) (hcop : d.Coprime S) :
    |(((intProgression l u (S : ℤ) (a : ℤ)).filter (fun x => (d : ℤ) ∣ x)).card : ℝ) -
      (u - l) / ((d : ℝ) * (S : ℝ))| ≤ 1 := by
  let b := (Nat.chineseRemainder hcop 0 a : ℕ)
  have hmod (x : ℤ) : ((a : ℤ) ≡ x [ZMOD (S : ℤ)] ∧ (d : ℤ) ∣ x) ↔
      (b : ℤ) ≡ x [ZMOD ((d : ℤ) * (S : ℤ))] := by
    have hc : (d : ℤ).natAbs.Coprime (S : ℤ).natAbs := by simpa using hcop
    rw [← Int.modEq_and_modEq_iff_modEq_mul hc]
    have h₁ : (b : ℤ) ≡ (0 : ℤ) [ZMOD (d : ℤ)] := by
      simpa using Int.natCast_modEq_iff.mpr (Nat.chineseRemainder hcop 0 a).property.1
    have h₂ : (b : ℤ) ≡ (a : ℤ) [ZMOD (S : ℤ)] :=
      Int.natCast_modEq_iff.mpr (Nat.chineseRemainder hcop 0 a).property.2
    constructor
    · rintro ⟨ha, hx⟩
      exact ⟨h₁.trans (Int.modEq_iff_dvd.mpr (by simpa using hx)), h₂.trans ha⟩
    · rintro ⟨hd', ha⟩
      exact ⟨h₂.symm.trans ha, by simpa using (h₁.symm.trans hd').dvd⟩
  simp only [intProgression, filter_filter, hmod]
  simpa [intProgression] using intProgression_card l u hlu ((d : ℤ) * (S : ℤ)) b (by positivity)

set_option maxHeartbeats 800000 in
theorem intPrimitiveProgression_card (q S a : ℕ) (hq : 0 < q) (hS : 0 < S) (ha : a.Coprime S)
    (l u : ℝ) (hlu : l ≤ u) :
    |(((intProgression l u (S : ℤ) (a : ℤ)).filter (fun x => q.Coprime x.natAbs)).card : ℝ) -
      ((u - l) / (S : ℝ)) * primitiveFactor S q| ≤ (q.divisors.card : ℝ) := by
  classical
  let U := intProgression l u (S : ℤ) (a : ℤ)
  let D := q.divisors.filter (fun d => d.Coprime S)
  let count (d : ℕ) := ((U.filter (fun x => (d : ℤ) ∣ x)).card : ℝ)
  let len := (u - l) / (S : ℝ)
  have hcop (x : ℤ) (hx : x ∈ U) : x.natAbs.Coprime S := by
    have he := (ZMod.intCast_eq_intCast_iff (a : ℤ) x S).mpr (mem_filter.mp hx).2
    rw [Int.cast_natCast] at he
    have hxS : IsUnit (x : ZMod S) := he ▸ (ZMod.isUnit_iff_coprime a S).mpr ha
    have hg := Int.isCoprime_iff_gcd_eq_one.mp ((ZMod.isUnit_intCast_iff_isCoprime x S).mp hxS)
    rw [Int.gcd_def, Int.natAbs_natCast] at hg
    exact (Nat.coprime_iff_gcd_eq_one.mpr hg).symm
  have hdiv (x : ℤ) : (q.gcd x.natAbs).divisors = q.divisors.filter (fun d => d ∣ x.natAbs) := by
    have hpos : 0 < q.gcd x.natAbs := Nat.gcd_pos_of_pos_left _ hq
    ext d
    simp [Nat.dvd_gcd_iff, hpos.ne', hq.ne']
  have hindicator (x : ℤ) (hx : x ∈ U) : (if q.Coprime x.natAbs then (1 : ℝ) else 0) =
      ∑ d ∈ D, if (d : ℤ) ∣ x then (μ d : ℝ) else 0 := by
    rw [← sum_filter]
    have hfilt : D.filter (fun (d : ℕ) => (d : ℤ) ∣ x) = (q.gcd x.natAbs).divisors := by
      rw [hdiv x]
      ext d
      have hcast : (d : ℤ) ∣ x ↔ d ∣ x.natAbs := by rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
      simp only [D, mem_filter, hcast]
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · exact fun h => ⟨⟨h.1, (hcop x hx).of_dvd_left h.2⟩, h.2⟩
    rw [hfilt]
    have hz := congrArg (fun f : ArithmeticFunction ℝ => f (q.gcd x.natAbs)) coe_moebius_mul_coe_zeta
    rw [coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hz
    simpa [Nat.coprime_iff_gcd_eq_one] using hz.symm
  have hexch : (((U.filter (fun x => q.Coprime x.natAbs)).card : ℝ)) =
      ∑ d ∈ D, (μ d : ℝ) * count d := by
    calc
      _ = ∑ x ∈ U, if q.Coprime x.natAbs then (1 : ℝ) else 0 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ x ∈ U, ∑ d ∈ D, if (d : ℤ) ∣ x then (μ d : ℝ) else 0 :=
        sum_congr rfl hindicator
      _ = ∑ d ∈ D, ∑ x ∈ U, if (d : ℤ) ∣ x then (μ d : ℝ) else 0 := sum_comm
      _ = _ := by simp only [← sum_filter, sum_const, nsmul_eq_mul, count, mul_comm]
  change |(((U.filter (fun x => q.Coprime x.natAbs)).card : ℝ)) - len * primitiveFactor S q| ≤ _
  rw [hexch, primitiveFactor, mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ d ∈ D, (1 : ℝ) := by
      apply sum_le_sum
      intro d hd
      have hd' := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
      have hcount := intMixedProgression_card l u hlu S a d hS hd' (mem_filter.mp hd).2
      have hlen : (u - l) / ((d : ℝ) * (S : ℝ)) = len / (d : ℝ) := by dsimp [len]; ring
      rw [hlen] at hcount
      rw [show len * ((μ d : ℝ) / (d : ℝ)) = (μ d : ℝ) * (len / (d : ℝ)) by ring,
        ← mul_sub, abs_mul]
      have hm : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
      simpa using mul_le_mul hm hcount (abs_nonneg _) zero_le_one
    _ ≤ (q.divisors.card : ℝ) := by
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_le_card (filter_subset (fun d => d.Coprime S) q.divisors)

end ChowlaMobius

namespace ChowlaMobius

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius

private theorem reciprocalSquare_tail (N : ℕ) (hN : 1 ≤ N) :
    (∑' n : ℕ, (1 : ℝ) / ((n + (N + 1) : ℕ) : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
  apply Real.tsum_le_of_sum_range_le (fun _ => by positivity)
  intro M
  let f (n : ℕ) := (1 : ℝ) / ((n : ℝ) + (N : ℝ))
  have hterm (n : ℕ) : (1 : ℝ) / ((n + (N + 1) : ℕ) : ℝ) ^ 2 ≤ f n - f (n + 1) := by
    have hN' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    let t := (n : ℝ) + (N : ℝ)
    have ht : 0 < t := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hN'
    simp only [f, Nat.cast_add, Nat.cast_one]
    have ht1 : 0 < t + 1 := by linarith
    suffices (1 : ℝ) / (t + 1) ^ 2 ≤ 1 / t - 1 / (t + 1) by
      simpa [t, add_assoc, add_left_comm, add_comm] using this
    rw [div_sub_div _ _ ht.ne' ht1.ne']
    have hnum : (1 : ℝ) * (t + 1) - t * 1 = 1 := by ring
    rw [hnum]
    apply one_div_le_one_div_of_le (mul_pos ht ht1)
    nlinarith
  calc
    (∑ n ∈ range M, (1 : ℝ) / ((n + (N + 1) : ℕ) : ℝ) ^ 2) ≤
        ∑ n ∈ range M, (f n - f (n + 1)) := sum_le_sum fun n _ => hterm n
    _ = f 0 - f M := by
      induction M with
      | zero => simp
      | succ M ih => rw [sum_range_succ, ih]; ring
    _ ≤ 1 / (N : ℝ) := by
      have hf : 0 ≤ f M := by dsimp [f]; positivity
      simp [f] at hf ⊢
      linarith

private theorem reciprocalHarmonic (N : ℕ) :
    (∑ d ∈ Icc 1 N, (1 : ℝ) / d) ≤ 1 + Real.log (N : ℝ) := by
  have hs : (∑ d ∈ Icc 1 N, (1 : ℝ) / d) = (harmonic N : ℝ) := by
    rw [harmonic, Rat.cast_sum, ← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
    simp [one_div, add_comm]
  rw [hs]
  exact harmonic_le_one_add_log N

set_option maxHeartbeats 2400000 in
theorem progression_mobius (S : ℕ) [NeZero S] (a : ℕ) (l u : ℝ)
    (hl : 0 < l) (hlu : l ≤ u) (hu : 1 ≤ u) :
    |(∑ x ∈ (natBox l u).filter (fun x => a ≡ x [MOD S]),
         ∑ d ∈ x.divisors.filter (fun d => d.Coprime S), (μ d : ℝ) / d) -
      ((u - l) / (S : ℝ)) * ((6 / Real.pi ^ 2) *
        ∏ p ∈ S.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹)| ≤ 3 + Real.log u := by
  classical
  let N := ⌊u⌋₊
  let D := (Icc 1 N).filter (fun d => d.Coprime S)
  let B := (natBox l u).filter (fun x => a ≡ x [MOD S])
  let w (d : ℕ) := (μ d : ℝ) / d
  let k (d : ℕ) := ((natBox l u).filter (fun x => a ≡ x [MOD S] ∧ d ∣ x)).card
  let len := (u - l) / (S : ℝ)
  have hN : 1 ≤ N := (Nat.le_floor_iff (by positivity)).mpr (by simpa using hu)
  have hDpos (d : ℕ) (hd : d ∈ D) : 0 < d :=
    (mem_Icc.mp (mem_filter.mp hd).1).1
  have hDcop (d : ℕ) (hd : d ∈ D) : d.Coprime S := (mem_filter.mp hd).2
  have hfilters (x : ℕ) (hx : x ∈ B) : x.divisors.filter (fun d => d.Coprime S) =
      D.filter (fun d => d ∣ x) := by
    have hxL := (mem_natBox (by positivity : 0 ≤ u)).mp (mem_filter.mp hx).1
    have hx0 : x ≠ 0 := by
      intro hxzero
      simp [hxzero] at hxL
      linarith [hxL.1]
    have hxN : x ≤ N := (Nat.le_floor_iff (by positivity)).mpr hxL.2
    ext d
    simp only [mem_filter, Nat.mem_divisors, D, mem_Icc]
    constructor
    · rintro ⟨⟨hd,h₀⟩,hc⟩
      have hd0 : d ≠ 0 := by intro hd0; simp [hd0, h₀] at hd
      exact ⟨⟨⟨Nat.pos_of_ne_zero hd0, (Nat.le_of_dvd (Nat.pos_of_ne_zero h₀) hd).trans hxN⟩,hc⟩,hd⟩
    · rintro ⟨⟨_,hc⟩,hd⟩
      exact ⟨⟨hd,hx0⟩,hc⟩
  have hexch : (∑ x ∈ B, ∑ d ∈ x.divisors.filter (fun d => d.Coprime S), w d) =
      ∑ d ∈ D, w d * (k d : ℝ) := by
    calc
      _ = ∑ x ∈ B, ∑ d ∈ D, if d ∣ x then w d else 0 := by
        apply sum_congr rfl
        intro x hx
        rw [hfilters x hx, sum_filter]
      _ = ∑ d ∈ D, ∑ x ∈ B, if d ∣ x then w d else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro d hd
        have h : B.filter (fun x => d ∣ x) = (natBox l u).filter (fun x => a ≡ x [MOD S] ∧ d ∣ x) := by
          dsimp only [B]
          rw [filter_filter]
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
        rw [h]
  have hmain : (∑ d ∈ D, w d * (len / d)) =
      len * ∑ d ∈ range (N + 1), coprimeMobiusTerm S d := by
    rw [mul_sum]
    have hcalc (d : ℕ) (hd : d ∈ D) : w d * (len / d) = len * coprimeMobiusTerm S d := by
      rw [coprimeMobiusTerm, ite_eq_left (hDcop d hd)]
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (hDpos d hd).ne'
      dsimp [w]
      field_simp
    rw [sum_congr rfl hcalc]
    apply sum_subset
    · intro d hd
      have := (mem_Icc.mp (mem_filter.mp hd).1).2
      simp; omega
    · intro d hd hn
      by_cases hd0 : d = 0
      · simp [hd0, coprimeMobiusTerm]
      · have hn' : ¬ d.Coprime S := by
          intro hdc
          exact hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd0, by have := mem_range.mp hd; omega⟩,hdc⟩)
        simp [coprimeMobiusTerm, hn']
  have herr : |(∑ d ∈ D, w d * (k d : ℝ)) - (∑ d ∈ D, w d * (len / d))|
      ≤ 1 + Real.log u := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ d ∈ D, (1 : ℝ) / d := by
        apply sum_le_sum
        intro d hd
        rw [← mul_sub, abs_mul]
        have hk := mixedProgression_card l u hl.le hlu S a d (NeZero.pos S) (hDpos d hd) (hDcop d hd)
        have hlden : (u - l) / ((d : ℝ) * (S : ℝ)) = len / d := by dsimp [len]; ring
        rw [hlden] at hk
        have hw : |w d| ≤ (1 : ℝ) / d := by
          dsimp [w]
          have hdd : |(d : ℝ)| = (d : ℝ) := abs_of_nonneg (Nat.cast_nonneg d)
          rw [abs_div, hdd]
          exact div_le_div_of_nonneg_right (by exact_mod_cast (abs_moebius_le_one (n := d))) (Nat.cast_nonneg d)
        simpa using mul_le_mul hw hk (abs_nonneg _) (by positivity : 0 ≤ (1 : ℝ) / d)
      _ ≤ ∑ d ∈ Icc 1 N, (1 : ℝ) / d :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ 1 + Real.log u := by
        have hNR : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        exact (reciprocalHarmonic N).trans
          (add_le_add_right (Real.log_le_log hNR (Nat.floor_le (by positivity))) _)
  have ht : |(len * ∑ d ∈ range (N + 1), coprimeMobiusTerm S d) -
      len * ∑' d : ℕ, coprimeMobiusTerm S d| ≤ 2 := by
    have hEq := (summable_coprimeMobiusTerm S).sum_add_tsum_nat_add (N + 1)
    rw [← hEq, mul_add, sub_add_cancel_left, abs_neg, abs_mul]
    have hlen : 0 ≤ len := div_nonneg (sub_nonneg.mpr hlu) (Nat.cast_nonneg S)
    rw [abs_of_nonneg hlen]
    have hsabs : |∑' n : ℕ, coprimeMobiusTerm S (n + (N + 1))| ≤ 1 / (N : ℝ) := by
      rw [← Real.norm_eq_abs]
      have hinj : Function.Injective (fun n : ℕ => n + (N + 1)) := fun _ _ h => Nat.add_right_cancel h
      have h₁ : Summable (fun n : ℕ => ‖coprimeMobiusTerm S (n + (N + 1))‖) :=
        (summable_coprimeMobiusTerm S).norm.comp_injective hinj
      have h₂ : Summable (fun n : ℕ => (1 : ℝ) / ((n + (N + 1) : ℕ) : ℝ) ^ 2) :=
        hasSum_zeta_two.summable.comp_injective hinj
      exact (norm_tsum_le_tsum_norm h₁).trans
        ((h₁.tsum_le_tsum (fun n => norm_coprimeMobiusTerm_le S (n + (N + 1))) h₂).trans
          (reciprocalSquare_tail N hN))
    have hlenle : len ≤ 2 * (N : ℝ) := by
      have hS : 1 ≤ (S : ℝ) := by exact_mod_cast (NeZero.pos S)
      have hNR : 1 ≤ (N : ℝ) := by exact_mod_cast hN
      have hfloor := Nat.lt_floor_add_one u
      apply (div_le_iff₀ (by positivity : 0 < (S : ℝ))).mpr
      nlinarith
    have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    calc
      _ ≤ (2 * (N : ℝ)) * (1 / (N : ℝ)) := mul_le_mul hlenle hsabs (abs_nonneg _) (by positivity)
      _ = 2 := by field_simp
  change |(∑ x ∈ B, ∑ d ∈ x.divisors.filter (fun d => d.Coprime S), w d) - _| ≤ _
  rw [hexch, ← tsum_coprimeMobiusTerm S]
  rw [← hmain] at ht
  calc
    _ ≤ |(∑ d ∈ D, w d * (k d : ℝ)) - (∑ d ∈ D, w d * (len / d))| +
        |(∑ d ∈ D, w d * (len / d)) - len * ∑' d : ℕ, coprimeMobiusTerm S d| := abs_sub_le _ _ _
    _ ≤ 3 + Real.log u := by linarith

end ChowlaMobius

namespace ChowlaMobius

open Finset

theorem sum_gcd_le (W : Finset ℕ) {N D : ℕ} (hD : 0 < D)
    (hW : ∀ x ∈ W, 0 < x ∧ x ≤ N) :
    (∑ x ∈ W, x.gcd D) ≤ N * D.divisors.card := by
  have hmajor (x : ℕ) : x.gcd D ≤ ∑ d ∈ D.divisors.filter (fun d => d ∣ x), d := by
    apply single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) (a := x.gcd D)
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right x D, hD.ne'⟩, Nat.gcd_dvd_left x D⟩
  have hcount (d : ℕ) (hd : d ∈ D.divisors) : d * (W.filter (fun x => d ∣ x)).card ≤ N := by
    have hcard : (W.filter (fun x => d ∣ x)).card ≤ (Icc 1 (N / d)).card := by
      apply card_le_card_of_injOn (fun x => x / d)
      · intro x hx
        obtain ⟨hxW, hdvd⟩ := mem_filter.mp hx
        obtain ⟨hxpos, hxN⟩ := hW x hxW
        have hmul : x / d * d = x := Nat.div_mul_cancel hdvd
        have hdiv : 0 < x / d := Nat.pos_of_ne_zero (by intro hzero; simp [hzero] at hmul; omega)
        exact mem_Icc.mpr ⟨hdiv, Nat.div_le_div_right hxN⟩
      · intro x hx y hy heq
        change x / d = y / d at heq
        rw [← Nat.div_mul_cancel (mem_filter.mp hx).2, ← Nat.div_mul_cancel (mem_filter.mp hy).2, heq]
    have hcard' : (W.filter (fun x => d ∣ x)).card ≤ N / d := by
      simpa [Nat.card_Icc] using hcard
    calc
      _ ≤ d * (N / d) := Nat.mul_le_mul_left _ hcard'
      _ ≤ N := by rw [mul_comm]; exact Nat.div_mul_le_self ..
  calc
    _ ≤ ∑ x ∈ W, ∑ d ∈ D.divisors.filter (fun d => d ∣ x), d := sum_le_sum fun x _ => hmajor x
    _ = ∑ x ∈ W, ∑ d ∈ D.divisors, if d ∣ x then d else 0 := by simp_rw [sum_filter]
    _ = ∑ d ∈ D.divisors, ∑ x ∈ W, if d ∣ x then d else 0 := sum_comm
    _ ≤ ∑ d ∈ D.divisors, N := by
      apply sum_le_sum
      intro d hd
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      exact hcount d hd
    _ = _ := by simp [mul_comm]

end ChowlaMobius

namespace ChowlaMobius

open Finset

set_option maxHeartbeats 2400000 in
theorem sum_rectangular_sections :
    ∀ C : ℝ, 0 < C → ∃ C' : ℝ, 0 < C' ∧
    ∀ (S : ℕ) [NeZero S] (D aResidue : ℕ) (U V a b W longWidth : ℝ) (g : ℕ → ℝ),
    0 < D → 1 ≤ U → U ≤ V → 1 ≤ a → a ≤ b → b ≤ 16 →
    0 ≤ W → W ≤ 2 → 0 ≤ longWidth → longWidth ≤ 16 * V →
    let T := (natBox (U * a) (U * b)).filter (fun u => aResidue ≡ u [MOD S])
    (∀ u ∈ T, |g u - (W * (longWidth / (S : ℝ) ^ 2)) * primitiveFactor S u| ≤
      C * (S : ℝ) ^ ((3 : ℝ) / 2 + 1 / 100) * (u : ℝ) ^ ((1 : ℝ) / 2 + 1 / 100) *
        Real.sqrt (u.gcd D : ℝ) +
      (longWidth / (S : ℝ) + 1) * (u.divisors.card : ℝ) / u + 2 / (S : ℝ)) →
    |(∑ u ∈ T, g u) - W * (longWidth / (S : ℝ) ^ 2) * ((U * b - U * a) / S) *
      ((6 / Real.pi ^ 2) * ∏ p ∈ S.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹)| ≤
      C' * (S : ℝ) ^ ((3 : ℝ) / 2 + 1 / 100) * V * (U ^ ((1 : ℝ) / 2 + 1 / 100)) * D.divisors.card := by
  classical
  intro C hC
  let ε : ℝ := 1 / 100
  let β : ℝ := 1 / 2 + ε
  have hε : 0 < ε := by norm_num [ε]
  have hβ : ε ≤ β := by norm_num [β]
  have hβ₂ : (1 : ℝ) ≤ 2 * β := by norm_num [β, ε]
  obtain ⟨K, hK, hdivisor⟩ :=
    MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.divisors_completion_loss hε
  let F := (16 : ℝ) ^ β
  let R := (16 : ℝ) ^ ε
  let C' := (16 * C + 160) * F + 272 * K * R + 32
  have hF : 0 < F := by dsimp [F]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨C', by dsimp [C']; positivity, ?_⟩
  intro S inst D aResidue U V a b W longWidth g hD hU hUV ha hab hb hW hW₂ hlong hlong₂ T hrow
  let σ := (S : ℝ) ^ ((3 : ℝ) / 2 + 1 / 100)
  let τ := (D.divisors.card : ℝ)
  let N := ⌊16 * U⌋₊
  let P := W * (longWidth / (S : ℝ) ^ 2)
  let p := (6 / Real.pi ^ 2) * ∏ p ∈ S.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹
  have hS₁ : 1 ≤ (S : ℝ) := by exact_mod_cast (NeZero.pos S)
  have hS : 0 < (S : ℝ) := zero_lt_one.trans_le hS₁
  have hσ : 1 ≤ σ := Real.one_le_rpow hS₁ (by norm_num)
  have hτ : 1 ≤ τ := by
    have hn : 1 ≤ D.divisors.card := card_pos.mpr ⟨D, Nat.mem_divisors_self D hD.ne'⟩
    change (1 : ℝ) ≤ (D.divisors.card : ℝ)
    exact_mod_cast hn
  have hU₀ : 0 < U := zero_lt_one.trans_le hU
  have hV : 1 ≤ V := hU.trans hUV
  have hUa : (1 : ℝ) ≤ U * a := by nlinarith
  have hUb : (1 : ℝ) ≤ U * b := hUa.trans (mul_le_mul_of_nonneg_left hab hU₀.le)
  have hUb₁ : U * b ≤ 16 * U := by nlinarith only [mul_le_mul_of_nonneg_left hb hU₀.le]
  have hN : (N : ℝ) ≤ 16 * U := Nat.floor_le (by positivity)
  have hu (u : ℕ) (hu : u ∈ T) : U ≤ (u : ℝ) ∧ (u : ℝ) ≤ 16 * U := by
    have hM := (mem_natBox (zero_le_one.trans hUb)).mp (mem_filter.mp hu).1
    exact ⟨(by nlinarith only [ha, hU₀, mul_nonneg hU₀.le (sub_nonneg.mpr ha)] : U ≤ U * a) |>.trans hM.1,
      hM.2.trans hUb₁⟩
  have huNat (u : ℕ) (hum : u ∈ T) : 0 < u ∧ u ≤ N := by
    have h := hu u hum
    exact ⟨by exact_mod_cast hU₀.trans_le h.1, (Nat.le_floor_iff (by positivity)).mpr h.2⟩
  have hcard : (T.card : ℝ) ≤ 16 * U := by
    have hT : T ⊆ Icc 1 N := fun u hm => mem_Icc.mpr (huNat u hm)
    have hT' : T.card ≤ N := by
      calc
        T.card ≤ (Icc 1 N).card := card_le_card hT
        _ = N := by simp [Nat.card_Icc]
    exact (Nat.cast_le.mpr hT').trans hN
  have hgcd : (∑ u ∈ T, (u.gcd D : ℝ)) ≤ (16 * U) * τ := by
    have hcast : (∑ u ∈ T, (u.gcd D : ℝ)) ≤ (N : ℝ) * τ := by
      change (∑ u ∈ T, (u.gcd D : ℝ)) ≤ (N : ℝ) * (D.divisors.card : ℝ)
      exact_mod_cast sum_gcd_le T hD huNat
    exact hcast.trans (mul_le_mul_of_nonneg_right hN (zero_le_one.trans hτ))
  have hdiv (u : ℕ) (hu : 0 < u) : (u.divisors.card : ℝ) ≤ K * (u : ℝ) ^ ε := by
    have hu' : 1 ≤ (u : ℝ) := by exact_mod_cast hu
    have hf : 1 ≤ 3 + 2 * Real.log (u : ℝ) := by linarith [Real.log_nonneg hu']
    exact (le_mul_of_one_le_right (by positivity) hf).trans (hdivisor u hu)
  have hwidth : longWidth / (S : ℝ) + 1 ≤ 17 * V := by
    linarith only [div_le_self hlong hS₁, hlong₂, hV]
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hPbound : P ≤ 32 * V := by
    have hs₂ : 1 ≤ (S : ℝ) ^ 2 := by nlinarith
    have ht := mul_le_mul hW₂ ((div_le_self hlong hs₂).trans hlong₂)
      (div_nonneg hlong (sq_nonneg _)) (show (0 : ℝ) ≤ 2 by norm_num)
    dsimp [P]; linarith only [ht]
  let power := U ^ β
  let little := U ^ ε
  have hp : 1 ≤ power := Real.one_le_rpow hU (by linarith)
  have hlp : little ≤ power := Real.rpow_le_rpow_of_exponent_le hU hβ
  have hpower : (16 * U) ^ β = F * power := Real.mul_rpow (by norm_num) hU₀.le
  have hlittle : (16 * U) ^ ε = R * little := Real.mul_rpow (by norm_num) hU₀.le
  let A := C * σ * (F * power)
  let B := (17 * V) * (K * (R * little)) / U + 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpoint (u : ℕ) (hum : u ∈ T) :
      |g u - P * primitiveFactor S u| ≤ A * (u.gcd D : ℝ) + B := by
    have hu₀ : 0 < (u : ℝ) := hU₀.trans_le (hu u hum).1
    have hg : 1 ≤ (u.gcd D : ℝ) := by
      exact_mod_cast (Nat.gcd_pos_of_pos_left _ (huNat u hum).1)
    have hg' : Real.sqrt (u.gcd D : ℝ) ≤ (u.gcd D : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      simpa using Real.rpow_le_rpow_of_exponent_le hg (show (1 : ℝ) / 2 ≤ 1 by norm_num)
    have hf : (u : ℝ) ^ β ≤ F * power := by
      rw [← hpower]
      exact Real.rpow_le_rpow hu₀.le (hu u hum).2 (by linarith)
    have hsmall : (u.divisors.card : ℝ) ≤ K * (R * little) := by
      apply (hdiv u (huNat u hum).1).trans
      rw [← hlittle]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu₀.le (hu u hum).2 hε.le) hK.le
    have ha' : C * σ * (u : ℝ) ^ β * Real.sqrt (u.gcd D : ℝ) ≤ A * (u.gcd D : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hf (by positivity)) hg' (Real.sqrt_nonneg _) hA
    have hb₁ : (longWidth / (S : ℝ) + 1) * (u.divisors.card : ℝ) / u ≤
        (17 * V) * (K * (R * little)) / U := by
      have hmul := mul_le_mul hwidth hsmall (show (0 : ℝ) ≤ u.divisors.card by positivity)
        (by positivity : 0 ≤ 17 * V)
      exact (div_le_div_of_nonneg_right hmul hu₀.le).trans
        (div_le_div_of_nonneg_left (by positivity) hU₀ (hu u hum).1)
    have hb₂ : 2 / (S : ℝ) ≤ 2 := div_le_self (by norm_num) hS₁
    have hbound := hrow u hum
    change |g u - P * primitiveFactor S u| ≤ C * σ * (u : ℝ) ^ β *
      Real.sqrt (u.gcd D : ℝ) +
      (longWidth / (S : ℝ) + 1) * (u.divisors.card : ℝ) / u + 2 / (S : ℝ) at hbound
    exact hbound.trans (by simpa only [B, add_assoc] using add_le_add (add_le_add ha' hb₁) hb₂)
  have hsum : |(∑ u ∈ T, g u) - P * ∑ u ∈ T, primitiveFactor S u| ≤
      A * (16 * U * τ) + (16 * U) * B := by
    rw [mul_sum, ← sum_sub_distrib]
    calc
      _ ≤ ∑ u ∈ T, |g u - P * primitiveFactor S u| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ T, (A * (u.gcd D : ℝ) + B) := sum_le_sum hpoint
      _ = A * (∑ u ∈ T, (u.gcd D : ℝ)) + (T.card : ℝ) * B := by
        simp [sum_add_distrib, ← mul_sum, nsmul_eq_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hgcd hA) (mul_le_mul_of_nonneg_right hcard hB)
  have hpavg : |(∑ u ∈ T, primitiveFactor S u) - ((U*b - U*a) / S) * p| ≤ 3 + Real.log (U*b) :=
    progression_mobius S aResidue (U*a) (U*b) (zero_lt_one.trans_le hUa)
      (mul_le_mul_of_nonneg_left hab hU₀.le) hUb
  have hlog : 3 + Real.log (U*b) ≤ 5 * (F * power) := by
    have he : (U*b) ^ β ≤ F * power := by
      rw [← hpower]
      exact Real.rpow_le_rpow (zero_le_one.trans hUb) hUb₁ (by linarith)
    have h₁ : 1 ≤ F * power := by
      rw [← hpower]; exact Real.one_le_rpow (by nlinarith only [hU]) (by linarith)
    have h₂ : 0 < β := by linarith
    have h₃ := (Real.log_le_rpow_div (zero_le_one.trans hUb) h₂).trans
      (div_le_div_of_nonneg_right he h₂.le)
    have h₄ : F * power / β ≤ 2 * (F * power) := by
      apply (div_le_iff₀ h₂).mpr
      calc
        F * power = 1 * (F * power) := by ring
        _ ≤ (2 * β) * (F * power) := mul_le_mul_of_nonneg_right hβ₂ (by positivity)
        _ = _ := by ring
    linarith only [h₁, h₃, h₄]
  have havg : |P * (∑ u ∈ T, primitiveFactor S u) - P * (((U*b - U*a) / S) * p)| ≤
      (160 * F) * V * power := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hP]
    calc
      _ ≤ (32 * V) * (5 * (F * power)) :=
        mul_le_mul hPbound (hpavg.trans hlog) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  let Q := σ * V * power * τ
  have hQ : V * power ≤ Q := by
    dsimp [Q]
    calc
      V * power ≤ σ * (V * power) := le_mul_of_one_le_left (by positivity) hσ
      _ ≤ σ * V * power * τ := by
        rw [← mul_assoc]
        exact le_mul_of_one_le_right (by positivity) hτ
  have hfirst : A * (16 * U * τ) ≤ (16 * C * F) * Q := by
    dsimp [A, Q]
    calc
      _ = (16*C*F) * (σ * U * power * τ) := by ring
      _ ≤ _ := by gcongr
  have hsecond : (16 * U) * B ≤ (272 * K * R + 32) * Q := by
    have he : (16 * U) * B = (272 * K * R) * (V * little) + 32 * U := by
      dsimp [B]; field_simp; ring
    rw [he, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hlp (by positivity)).trans hQ)
      (by positivity)) (mul_le_mul_of_nonneg_left (hUV.trans
        ((le_mul_of_one_le_right (show 0 ≤ V by positivity) hp).trans hQ)) (by positivity))
  change |(∑ u ∈ T, g u) - P * ((U*b - U*a) / S) * p| ≤ C' * σ * V * power * τ
  rw [mul_assoc P, show C' * σ * V * power * τ = C' * Q by dsimp [Q]; ring]
  calc
    _ ≤ |(∑ u ∈ T, g u) - P * (∑ u ∈ T, primitiveFactor S u)| +
        |P * (∑ u ∈ T, primitiveFactor S u) - P * (((U * b - U * a) / S) * p)| := abs_sub_le _ _ _
    _ ≤ (A * (16 * U * τ) + (16 * U) * B) + (160 * F) * V * power := add_le_add hsum havg
    _ ≤ (16 * C * F) * Q + (272 * K * R + 32) * Q + (160 * F) * Q := by
      have hh : (160 * F) * V * power ≤ (160 * F) * Q := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hQ (by positivity)
      exact add_le_add (add_le_add hfirst hsecond) hh
    _ = _ := by dsimp [C']; ring

end ChowlaMobius

/- Count determinant-compatible projective-line classes by the Chinese remainder theorem. -/

namespace ChowlaHadicResidues

open Finset

abbrev Entries (R : Type*) := (R × R) × (R × R)

def det {R : Type*} [Ring R] (M : Entries R) : R :=
  M.1.1 * M.2.2 - M.1.2 * M.2.1

def row {R : Type*} [Ring R] (a b : R) (M : Entries R) : R :=
  a * M.1.1 + b * M.1.2

def LineClass {R : Type*} [Ring R] (D a b : R) :=
  {M : Entries R // det M = D ∧ row a b M = 0}

private noncomputable def fieldClassEquiv {F : Type*} [Field F]
    (D a b : F) (hD : D ≠ 0) (hab : ¬ (a = 0 ∧ b = 0)) :
    LineClass D a b ≃ ({t : F // t ≠ 0} × F) := by
  classical
  by_cases hb : b = 0
  · have ha : a ≠ 0 := fun ha => hab ⟨ha, hb⟩
    have hu (M : LineClass D a b) : M.1.1.1 = 0 := by
      have h := M.2.2
      unfold row at h
      simpa [hb, ha] using h
    have hc (M : LineClass D a b) : M.1.1.2 ≠ 0 := by
      intro he
      exact hD (M.2.1.symm.trans (by simp [det, hu M, he]))
    refine {
      toFun := fun M => (⟨M.1.1.2, hc M⟩, M.1.2.2)
      invFun := fun w => ⟨((0, w.1), (-D / w.1, w.2)), ?_, ?_⟩
      left_inv := ?_
      right_inv := fun _ => rfl
    }
    · simp only [det, zero_mul, zero_sub]
      rw [mul_comm (↑w.1 : F), div_mul_cancel₀ _ w.1.2]
      simp
    · simp [row, hb]
    · intro M
      apply Subtype.ext
      apply Prod.ext
      · exact Prod.ext (hu M).symm rfl
      · refine Prod.ext ?_ rfl
        apply (div_eq_iff (hc M)).2
        have h := M.2.1
        simp only [det, hu M, zero_mul, zero_sub] at h
        linear_combination h
  · have hu (M : LineClass D a b) : M.1.1.1 ≠ 0 := by
      intro he
      have hc : M.1.1.2 = 0 := by
        have h := M.2.2
        unfold row at h
        simpa [he, hb] using h
      exact hD (M.2.1.symm.trans (by simp [det, he, hc]))
    refine {
      toFun := fun M => (⟨M.1.1.1, hu M⟩, M.1.2.1)
      invFun := fun w =>
        let c := -(a * (w.1 : F)) / b
        ⟨((w.1, c), (w.2, (D + c * w.2) / w.1)), ?_, ?_⟩
      left_inv := ?_
      right_inv := fun _ => rfl
    }
    · dsimp only [det]
      rw [mul_comm (↑w.1 : F), div_mul_cancel₀ _ w.1.2]
      ring
    · dsimp only [row]
      rw [mul_comm b, div_mul_cancel₀ _ hb]
      ring
    · intro M
      have hc : -(a * M.1.1.1) / b = M.1.1.2 := by
        apply (div_eq_iff hb).2
        have h := M.2.2
        unfold row at h
        linear_combination -h
      apply Subtype.ext
      apply Prod.ext
      · exact Prod.ext rfl hc
      · refine Prod.ext rfl ?_
        dsimp only
        rw [hc]
        apply (div_eq_iff (hu M)).2
        have h := M.2.1
        unfold det at h
        linear_combination -h


noncomputable def classes (S : ℕ) [NeZero S] (D : ℤ) (ap bp : ℕ → ℤ) :
    Finset (Entries (ZMod S)) := by
  classical
  exact univ.filter fun M => det M = (D : ZMod S) ∧
    ∀ p ∈ S.primeFactors,
      (ap p : ZMod p) * ZMod.cast M.1.1 + (bp p : ZMod p) * ZMod.cast M.1.2 = 0

private noncomputable def residueEquiv (S : ℕ) (hS : Squarefree S) :
    ZMod S ≃+* (∀ p : S.primeFactors, ZMod (p : ℕ)) := by
  classical
  have hprod : (∏ p : S.primeFactors, (p : ℕ)) = S := by
    exact (Finset.prod_coe_sort S.primeFactors id).trans (Nat.prod_primeFactors_of_squarefree hS)
  have hcop : Pairwise fun p q : S.primeFactors => (p : ℕ).Coprime q := by
    intro p q hpq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.2)
      (Nat.prime_of_mem_primeFactors q.2)).2 (fun h => hpq (Subtype.ext h))
  exact (ZMod.ringEquivCongr hprod.symm).trans <|
    ZMod.prodEquivPi (fun p : S.primeFactors => (p : ℕ)) hcop

private noncomputable def classEquivPi (S : ℕ) [NeZero S] (hS : Squarefree S)
    (D : ℤ) (ap bp : ℕ → ℤ) :
    ↥(classes S D ap bp) ≃
      (∀ p : S.primeFactors, LineClass (D : ZMod (p : ℕ)) (ap p : ZMod (p : ℕ)) (bp p : ZMod (p : ℕ))) := by
  classical
  let e := residueEquiv S hS
  have he (w : ZMod S) (p : S.primeFactors) : e w p = (ZMod.cast w : ZMod (p : ℕ)) := by
    let f := (Pi.evalRingHom (fun q : S.primeFactors => ZMod (q : ℕ)) p).comp e.toRingHom
    let g := ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod (p : ℕ))
    exact DFunLike.congr_fun (RingHom.ext_zmod f g) w
  let toLocal (M : Entries (ZMod S)) (p : S.primeFactors) : Entries (ZMod (p : ℕ)) :=
    ((e M.1.1 p, e M.1.2 p), (e M.2.1 p, e M.2.2 p))
  let fromLocal (M : ∀ p : S.primeFactors, Entries (ZMod (p : ℕ))) : Entries (ZMod S) :=
    ((e.symm (fun p => (M p).1.1), e.symm (fun p => (M p).1.2)),
      (e.symm (fun p => (M p).2.1), e.symm (fun p => (M p).2.2)))
  have left (M : Entries (ZMod S)) : fromLocal (toLocal M) = M := by
    rcases M with ⟨⟨u, c⟩, v, d⟩
    simp [toLocal, fromLocal]
  have right (M : ∀ p : S.primeFactors, Entries (ZMod (p : ℕ))) (p : S.primeFactors) :
      toLocal (fromLocal M) p = M p := by
    simp [toLocal, fromLocal]
  have hdet (M : Entries (ZMod S)) (p : S.primeFactors) :
      e (det M) p = det (toLocal M p) := by
    simp [det, toLocal]
  have hD (p : S.primeFactors) : e (D : ZMod S) p = (D : ZMod (p : ℕ)) := by
    rw [he]
    exact ZMod.cast_intCast (Nat.dvd_of_mem_primeFactors p.2) D
  refine {
    toFun := fun M p => ⟨toLocal M p, ?_, ?_⟩
    invFun := fun M => ⟨fromLocal (fun p => (M p).1), ?_⟩
    left_inv := ?_
    right_inv := ?_
  }
  · have h := (mem_filter.mp M.2).2.1
    rw [← hdet, h, hD]
  · simpa only [row, toLocal, he] using (mem_filter.mp M.2).2.2 p p.2
  · apply mem_filter.mpr
    refine ⟨mem_univ _, ?_, ?_⟩
    · apply e.injective
      funext p
      rw [hdet, right, (M p).2.1, hD]
    · intro p hp
      have h := (M ⟨p, hp⟩).2.2
      rw [← right (fun p => (M p).1) ⟨p, hp⟩] at h
      simpa only [row, toLocal, he] using h
  · intro M
    exact Subtype.ext (left M)
  · intro M
    funext p
    exact Subtype.ext (right (fun p => (M p).1) p)

private theorem field_classes_card (p : ℕ) [Fact p.Prime] (D a b : ZMod p)
    (hD : D ≠ 0) (hab : ¬ (a = 0 ∧ b = 0)) :
    Nat.card (LineClass D a b) = p * (p - 1) := by
  classical
  rw [Nat.card_congr (fieldClassEquiv D a b hD hab), Nat.card_prod, Nat.card_zmod]
  have h : Nat.card {t : ZMod p // t ≠ 0} = p - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun t : ZMod p => t = 0),
      Fintype.card_subtype_eq, ZMod.card]
  rw [h, mul_comm]

theorem classes_card {S : ℕ} [NeZero S] (hS : Squarefree S)
    (D : ℤ) (hDS : S.Coprime D.natAbs) (ap bp : ℕ → ℤ)
    (hline : ∀ p ∈ S.primeFactors, ¬ ((p : ℤ) ∣ ap p ∧ (p : ℤ) ∣ bp p)) :
    (classes S D ap bp).card = ∏ p ∈ S.primeFactors, p * (p - 1) := by
  classical
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr (classEquivPi S hS D ap bp),
    Nat.card_pi, ← Finset.prod_coe_sort S.primeFactors (fun p => p * (p - 1))]
  apply Finset.prod_congr rfl
  intro p _
  have hp : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
  let : Fact (p : ℕ).Prime := ⟨hp⟩
  have hD : (D : ZMod (p : ℕ)) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hh
    have hd : (p : ℕ) ∣ D.natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hh
    have ho := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors p.2) hd
    exact hp.not_dvd_one (hDS.gcd_eq_one ▸ ho)
  exact field_classes_card p D (ap p) (bp p) hD (by
    simpa only [ZMod.intCast_zmod_eq_zero_iff_dvd] using hline p p.2)

theorem classes_density {S : ℕ} [NeZero S] (hS : Squarefree S)
    (D : ℤ) (hDS : S.Coprime D.natAbs) (ap bp : ℕ → ℤ)
    (hline : ∀ p ∈ S.primeFactors, ¬ ((p : ℤ) ∣ ap p ∧ (p : ℤ) ∣ bp p)) :
    ((classes S D ap bp).card : ℝ) /
        ((S : ℝ)^3 * ∏ p ∈ S.primeFactors, (1 - ((p : ℝ)^2)⁻¹)) =
      ∏ p ∈ S.primeFactors, 1 / ((p : ℝ) + 1) := by
  have hpow : ((S : ℝ)^3) = ∏ p ∈ S.primeFactors, (p : ℝ)^3 := by
    rw [Finset.prod_pow, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hS]
  rw [classes_card hS D hDS ap bp hline, Nat.cast_prod, hpow,
    ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have hpR : 1 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one]
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have h2 : 0 < (p : ℝ)^2 - 1 := by nlinarith
  have hd : (1 - ((p : ℝ)^2)⁻¹) ≠ 0 := by
    intro he
    have hpow : (p : ℝ)^2 ≠ 0 := pow_ne_zero _ hp0
    field_simp at he
    linarith
  field_simp
  ring

theorem classes_card_le {S : ℕ} [NeZero S] (hS : Squarefree S)
    (D : ℤ) (hDS : S.Coprime D.natAbs) (ap bp : ℕ → ℤ)
    (hline : ∀ p ∈ S.primeFactors, ¬ ((p : ℤ) ∣ ap p ∧ (p : ℤ) ∣ bp p)) :
    (classes S D ap bp).card ≤ S^2 := by
  rw [classes_card hS D hDS ap bp hline]
  calc
    _ ≤ ∏ p ∈ S.primeFactors, p^2 := by
      apply Finset.prod_le_prod
      intro p _
      rw [pow_two]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = _ := by rw [Finset.prod_pow, Nat.prod_primeFactors_of_squarefree hS]

theorem exists_shear_unit {S : ℕ} [NeZero S] (hS : Squarefree S) (M : Entries (ZMod S))
    (hM : IsUnit (det M)) : ∃ k : ℕ, k < S ∧ IsUnit (M.1.2 + (k : ZMod S) * M.1.1) := by
  classical
  let e := residueEquiv S hS
  let kp (p : S.primeFactors) : ZMod (p : ℕ) := if e M.1.2 p = 0 then 1 else 0
  let k := e.symm kp
  have hk : e k = kp := e.apply_symm_apply kp
  refine ⟨k.val, ZMod.val_lt _, ?_⟩
  rw [ZMod.natCast_zmod_val]
  apply (MulEquiv.isUnit_map e).mp
  apply Pi.isUnit_iff.mpr
  intro p
  have hp : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
  let : Fact (p : ℕ).Prime := ⟨hp⟩
  simp only [map_add, map_mul, Pi.add_apply, Pi.mul_apply, hk]
  by_cases h : e M.1.2 p = 0
  · have hu : e M.1.1 p ≠ 0 := by
      intro hz
      have hu := Pi.isUnit_iff.mp (hM.map e) p
      apply (not_isUnit_zero : ¬ IsUnit (0 : ZMod (p : ℕ)))
      simpa [det, h, hz] using hu
    simpa [kp, h] using hu.isUnit
  · simp [kp, h]

end ChowlaHadicResidues




namespace ChowlaHadicResidues

open Finset

def reduceEntries (S : ℕ) (M : Entries ℤ) : Entries (ZMod S) :=
  (((M.1.1 : ℤ), (M.1.2 : ℤ)), ((M.2.1 : ℤ), (M.2.2 : ℤ)))

theorem reduceEntries_det (S : ℕ) (M : Entries ℤ) :
    det (reduceEntries S M) = ((det M : ℤ) : ZMod S) := by
  simp [det, reduceEntries]

theorem reduceEntries_line {S p : ℕ} (hp : p ∈ S.primeFactors) (M : Entries ℤ)
    (a b : ℤ) :
    (a : ZMod p) * ZMod.cast (reduceEntries S M).1.1 +
        (b : ZMod p) * ZMod.cast (reduceEntries S M).1.2 = 0 ↔
      (p : ℤ) ∣ row a b M := by
  have hcast (z : ℤ) : (ZMod.cast (z : ZMod S) : ZMod p) = z :=
    ZMod.cast_intCast (Nat.dvd_of_mem_primeFactors hp) z
  simp only [reduceEntries, hcast, row, ← Int.cast_mul, ← Int.cast_add,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem reduceEntries_mem_classes {S : ℕ} [NeZero S] {D : ℤ} {M : Entries ℤ}
    (hM : det M = D) (ap bp : ℕ → ℤ) :
    reduceEntries S M ∈ classes S D ap bp ↔
      ∀ p ∈ S.primeFactors, (p : ℤ) ∣ row (ap p) (bp p) M := by
  simp only [classes, mem_filter, mem_univ, true_and, reduceEntries_det, hM, eq_self]
  exact ⟨fun h p hp => (reduceEntries_line hp M (ap p) (bp p)).mp (h p hp),
    fun h p hp => (reduceEntries_line hp M (ap p) (bp p)).mpr (h p hp)⟩

noncomputable def lineFilter {T : Type*} (F : Finset T) (entries : T → Entries ℤ)
    (S : ℕ) (ap bp : ℕ → ℤ) : Finset T := by
  classical
  exact F.filter fun t => ∀ p ∈ S.primeFactors, (p : ℤ) ∣ row (ap p) (bp p) (entries t)

noncomputable def residueFilter {T : Type*} (F : Finset T) (entries : T → Entries ℤ)
    {S : ℕ} (r : Entries (ZMod S)) : Finset T := by
  classical
  exact F.filter fun t => reduceEntries S (entries t) = r

theorem lineFilter_card_eq_sum_classes {T : Type*} (F : Finset T) (entries : T → Entries ℤ)
    {S : ℕ} [NeZero S] {D : ℤ} (ap bp : ℕ → ℤ) (hD : ∀ t ∈ F, det (entries t) = D) :
    (lineFilter F entries S ap bp).card =
      ∑ r ∈ classes S D ap bp, (residueFilter F entries r).card := by
  classical
  have hu : lineFilter F entries S ap bp =
      (classes S D ap bp).biUnion (residueFilter F entries) := by
    ext t
    simp only [lineFilter, residueFilter, mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hF, hline⟩
      exact ⟨reduceEntries S (entries t),
        (reduceEntries_mem_classes (hD t hF) ap bp).mpr hline, hF, rfl⟩
    · rintro ⟨r, hr, hF, he⟩
      exact ⟨hF, (reduceEntries_mem_classes (hD t hF) ap bp).mp (he.symm ▸ hr)⟩
  rw [hu]
  apply card_biUnion
  intro r hr s hs hne
  apply disjoint_left.mpr
  intro t htr hts
  have h1 : reduceEntries S (entries t) = r := (mem_filter.mp htr).2
  have h2 : reduceEntries S (entries t) = s := (mem_filter.mp hts).2
  exact hne (h1.symm.trans h2)

end ChowlaHadicResidues

namespace ChowlaHadicGrid

open Finset

noncomputable def cut (a b : ℝ) (N j : ℕ) : ℝ :=
  a + (b - a) * (j : ℝ) / (N : ℝ)

def InCell (a b : ℝ) (N j : ℕ) (x : ℝ) : Prop :=
  cut a b N j ≤ x ∧
    if j + 1 = N then x ≤ cut a b N (j + 1) else x < cut a b N (j + 1)

theorem cut_zero (a b : ℝ) (N : ℕ) : cut a b N 0 = a := by
  simp [cut]

theorem cut_final (a b : ℝ) {N : ℕ} (hN : 0 < N) : cut a b N N = b := by
  have hnR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [cut, mul_div_cancel_right₀, hnR]

theorem cut_succ_sub (a b : ℝ) (N j : ℕ) :
    cut a b N (j + 1) - cut a b N j = (b - a) / (N : ℝ) := by
  simp only [cut, Nat.cast_add, Nat.cast_one]
  ring

theorem sum_width (a b : ℝ) {N : ℕ} (hN : 0 < N) :
    (∑ j ∈ range N, (cut a b N (j + 1) - cut a b N j)) = b - a := by
  have hnR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [cut_succ_sub, nsmul_eq_mul, mul_div_cancel₀ _ hnR]

theorem cut_mono {a b : ℝ} (hab : a ≤ b) (N : ℕ) : Monotone (cut a b N) := by
  intro i j hij
  dsimp only [cut]
  gcongr

theorem inCell_bounds {a b x : ℝ} {N j : ℕ} (h : InCell a b N j x) :
    cut a b N j ≤ x ∧ x ≤ cut a b N (j + 1) := by
  refine ⟨h.1, ?_⟩
  have h₂ := h.2
  split_ifs at h₂
  · exact h₂
  · exact h₂.le

theorem window_iff_exists_cell {a b x : ℝ} {N : ℕ} (hN : 0 < N) (hab : a ≤ b) :
    (a ≤ x ∧ x ≤ b) ↔ ∃ j ∈ range N, InCell a b N j x := by
  classical
  constructor
  · intro hx
    let j := Nat.findGreatest (fun k => cut a b N k ≤ x) (N - 1)
    have hj : j ≤ N - 1 := Nat.findGreatest_le _
    have hj' : cut a b N j ≤ x :=
      Nat.findGreatest_spec (P := fun k => cut a b N k ≤ x) (m := 0)
        (Nat.zero_le _) (by simpa [cut_zero] using hx.1)
    refine ⟨j, mem_range.mpr (by omega), hj', ?_⟩
    split_ifs with he
    · simpa [he, cut_final _ _ hN] using hx.2
    · apply lt_of_not_ge
      intro h
      have hh : j + 1 ≤ j := Nat.le_findGreatest (by omega : j + 1 ≤ N - 1) h
      omega
  · rintro ⟨j, hj, hx⟩
    have hj' : j < N := mem_range.mp hj
    refine ⟨?_, ?_⟩
    · calc
        a = cut a b N 0 := (cut_zero _ _ _).symm
        _ ≤ cut a b N j := cut_mono hab _ (Nat.zero_le _)
        _ ≤ x := hx.1
    · calc
        x ≤ cut a b N (j + 1) := (inCell_bounds hx).2
        _ ≤ cut a b N N := cut_mono hab _ (by omega)
        _ = b := cut_final _ _ hN

theorem inCell_unique {a b x : ℝ} {N i j : ℕ} (hab : a ≤ b) (hi : i < N) (hj : j < N)
    (hxi : InCell a b N i x) (hxj : InCell a b N j x) : i = j := by
  have hsmall {k l : ℕ} (hkl : k < l) (hl : l < N) (hxk : InCell a b N k x)
      (hxl : InCell a b N l x) : False := by
    have hk : k + 1 ≠ N := by omega
    have hright : x < cut a b N (k + 1) := by simpa [hk] using hxk.2
    exact (not_lt_of_ge ((cut_mono hab N (by omega : k + 1 ≤ l)).trans hxl.1)) hright
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact (hsmall hlt hj hxi hxj).elim
  · exact heq
  · exact (hsmall hgt hi hxj hxi).elim

noncomputable def windowFilter {T : Type*} (F : Finset T) (x : T → ℝ) (P : T → Prop)
    (a b : ℝ) : Finset T := by
  classical
  exact F.filter fun q => P q ∧ a ≤ x q ∧ x q ≤ b

noncomputable def cellFilter {T : Type*} (F : Finset T) (x : T → ℝ) (P : T → Prop)
    (a b : ℝ) (N j : ℕ) : Finset T := by
  classical
  exact F.filter fun q => P q ∧ InCell a b N j (x q)

theorem windowFilter_card_eq_sum {T : Type*} (F : Finset T) (x : T → ℝ) (P : T → Prop)
    {a b : ℝ} {N : ℕ} (hN : 0 < N) (hab : a ≤ b) :
    (windowFilter F x P a b).card = ∑ j ∈ range N, (cellFilter F x P a b N j).card := by
  classical
  have hUnion : windowFilter F x P a b = (range N).biUnion (cellFilter F x P a b N) := by
    ext t
    simp only [windowFilter, cellFilter, mem_filter, mem_biUnion]
    constructor
    · rintro ⟨ht, hP, hx⟩
      obtain ⟨j, hj, hjx⟩ := (window_iff_exists_cell hN hab).mp hx
      exact ⟨j, hj, ht, hP, hjx⟩
    · rintro ⟨j, hj, ht, hP, hx⟩
      exact ⟨ht, hP, (window_iff_exists_cell hN hab).mpr ⟨j, hj, hx⟩⟩
  rw [hUnion]
  apply card_biUnion
  intro i hi j hj hne
  apply disjoint_left.mpr
  intro t hti htj
  have hxi := (mem_filter.mp hti).2.2
  have hxj := (mem_filter.mp htj).2.2
  exact hne (inCell_unique hab (mem_range.mp hi) (mem_range.mp hj) hxi hxj)

noncomputable def shift (K x y : ℝ) : ℝ := K / (x * y)

theorem cell_shift_error {a b x y K : ℝ} {N j : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hy : 1 ≤ y) (_hN : 0 < N)
    (hK₀ : 0 ≤ K) (hK₁ : K ≤ 1) (hx : InCell a b N j x) :
    0 ≤ shift K (cut a b N j) y - shift K x y ∧
      shift K (cut a b N j) y - shift K x y ≤ (b - a) / (N : ℝ) := by
  let l := cut a b N j
  have hl : 1 ≤ l := ha.trans ((cut_zero a b N).symm.trans_le (cut_mono hab N (Nat.zero_le _)))
  have hlx : l ≤ x := hx.1
  have hwidth : x - l ≤ (b - a) / (N : ℝ) := by
    rw [← cut_succ_sub a b N j]
    exact sub_le_sub_right (inCell_bounds hx).2 _
  have hx1 : 1 ≤ x := hl.trans hlx
  have hxl : 0 ≤ x - l := sub_nonneg.mpr hlx
  have hnum : 0 ≤ K * (x - l) := mul_nonneg hK₀ hxl
  have hyx : 1 ≤ y * x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hx1)]
  have hprod : 1 ≤ y * x * l := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr hl)]
  have heq : shift K l y - shift K x y = K * (x - l) / (y * x * l) := by
    unfold shift
    have hxl : x ≠ 0 := by linarith
    have hll : l ≠ 0 := by linarith
    have hyl : y ≠ 0 := by linarith
    field_simp
  change 0 ≤ shift K l y - shift K x y ∧ shift K l y - shift K x y ≤ _
  rw [heq]
  refine ⟨div_nonneg hnum (by linarith), ?_⟩
  calc
    _ ≤ K * (x - l) := div_le_self hnum hprod
    _ ≤ 1 * (x - l) := mul_le_mul_of_nonneg_right hK₁ (sub_nonneg.mpr hlx)
    _ ≤ (b - a) / (N : ℝ) := by simpa only [one_mul] using hwidth

theorem cell_shift_sandwich {a b x y K c₁ c₂ t : ℝ} {N j : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hy : 1 ≤ y) (_hN : 0 < N)
    (hK₀ : 0 ≤ K) (hK₁ : K ≤ 1) (hx : InCell a b N j x) :
    let L := shift K (cut a b N j) y
    let δ := (b - a) / (N : ℝ)
    ((c₁ - L + δ ≤ t ∧ t ≤ c₂ - L) → (c₁ ≤ t + shift K x y ∧ t + shift K x y ≤ c₂)) ∧
    ((c₁ ≤ t + shift K x y ∧ t + shift K x y ≤ c₂) → (c₁ - L ≤ t ∧ t ≤ c₂ - L + δ)) := by
  dsimp only
  obtain ⟨hl, hu⟩ := cell_shift_error ha hab hy _hN hK₀ hK₁ hx
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem window_sandwich {T : Type*} (F : Finset T) (x y t : T → ℝ) (P : T → Prop)
    {a b K c₁ c₂ : ℝ} {N : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hN : 0 < N)
    (hK₀ : 0 ≤ K) (hK₁ : K ≤ 1) (hy : ∀ q ∈ F, P q → 1 ≤ y q) :
    let δ := (b - a) / (N : ℝ)
    let mid := windowFilter F x (fun q => P q ∧ c₁ ≤ t q + shift K (x q) (y q) ∧
      t q + shift K (x q) (y q) ≤ c₂) a b
    let lower j := cellFilter F x (fun q => P q ∧
      c₁ - shift K (cut a b N j) (y q) + δ ≤ t q ∧ t q ≤ c₂ - shift K (cut a b N j) (y q)) a b N j
    let upper j := cellFilter F x (fun q => P q ∧
      c₁ - shift K (cut a b N j) (y q) ≤ t q ∧ t q ≤ c₂ - shift K (cut a b N j) (y q) + δ) a b N j
    (∑ j ∈ range N, (lower j).card) ≤ mid.card ∧ mid.card ≤ ∑ j ∈ range N, (upper j).card := by
  classical
  dsimp only
  rw [windowFilter_card_eq_sum F x _ hN hab]
  constructor
  · apply sum_le_sum
    intro j _
    apply card_le_card
    intro q hq
    simp only [cellFilter, mem_filter] at hq ⊢
    obtain ⟨hF, ⟨hP, hl, hu⟩, hc⟩ := hq
    refine ⟨hF, ⟨hP, ?_⟩, hc⟩
    exact (cell_shift_sandwich (c₁ := c₁) (c₂ := c₂) (t := t q) ha hab (hy q hF hP) hN
      hK₀ hK₁ hc).1 ⟨hl, hu⟩
  · apply sum_le_sum
    intro j _
    apply card_le_card
    intro q hq
    simp only [cellFilter, mem_filter] at hq ⊢
    obtain ⟨hF, ⟨hP, hl, hu⟩, hc⟩ := hq
    refine ⟨hF, ⟨hP, ?_⟩, hc⟩
    exact (cell_shift_sandwich (c₁ := c₁) (c₂ := c₂) (t := t q) ha hab (hy q hF hP) hN
      hK₀ hK₁ hc).2 ⟨hl, hu⟩

end ChowlaHadicGrid






namespace ChowlaHadicGrid

open Finset

theorem rollup_window_error {N : ℕ} {a b K len δ E mid : ℝ}
    (hN : 0 < N) (hab : a ≤ b) (hK : 0 ≤ K) (hlen : 0 ≤ len) (hδ : 0 ≤ δ)
    (lower upper : ℕ → ℝ)
    (hLower : ∀ j ∈ range N,
      |lower j - K * (cut a b N (j + 1) - cut a b N j) * max 0 (len - δ)| ≤ E)
    (hUpper : ∀ j ∈ range N,
      |upper j - K * (cut a b N (j + 1) - cut a b N j) * max 0 (len + δ)| ≤ E)
    (hmidL : (∑ j ∈ range N, lower j) ≤ mid)
    (hmidU : mid ≤ ∑ j ∈ range N, upper j) :
    |mid - K * (b - a) * len| ≤ (N : ℝ) * E + K * (b - a) * δ := by
  have hmain (w : ℝ) :
      (∑ j ∈ range N, K * (cut a b N (j + 1) - cut a b N j) * w) = K * (b - a) * w := by
    rw [← sum_mul, ← mul_sum, sum_width _ _ hN]
  have hL : K * (b - a) * max 0 (len - δ) - (N : ℝ) * E ≤ mid := by
    have hs : (∑ j ∈ range N, (K * (cut a b N (j + 1) - cut a b N j) * max 0 (len - δ) - E)) ≤
        ∑ j ∈ range N, lower j := by
      apply sum_le_sum
      intro j hj
      linarith only [(abs_le.mp (hLower j hj)).1]
    rw [sum_sub_distrib, hmain, sum_const, card_range, nsmul_eq_mul] at hs
    exact hs.trans hmidL
  have hU : mid ≤ K * (b - a) * max 0 (len + δ) + (N : ℝ) * E := by
    have hs : (∑ j ∈ range N, upper j) ≤
        ∑ j ∈ range N, (K * (cut a b N (j + 1) - cut a b N j) * max 0 (len + δ) + E) := by
      apply sum_le_sum
      intro j hj
      linarith only [(abs_le.mp (hUpper j hj)).2]
    rw [sum_add_distrib, hmain, sum_const, card_range, nsmul_eq_mul] at hs
    exact hmidU.trans hs
  rw [max_eq_right (add_nonneg hlen hδ)] at hU
  have hscale := mul_le_mul_of_nonneg_left (le_max_right 0 (len - δ)) (mul_nonneg hK (sub_nonneg.mpr hab))
  rw [abs_le]
  constructor
  · linarith only [hL, hscale]
  · linarith only [hU]

end ChowlaHadicGrid

namespace ChowlaHadicGrid

noncomputable def cellUpper (a b V : ℝ) (N j : ℕ) : ℝ :=
  if j + 1 = N then V * cut a b N (j + 1) else (⌈V * cut a b N (j + 1)⌉ : ℝ) - 1

theorem integer_inCell_iff {a b V : ℝ} {N j : ℕ} (hV : 0 < V) (v : ℤ) :
    InCell a b N j ((v : ℝ) / V) ↔
      V * cut a b N j ≤ (v : ℝ) ∧ (v : ℝ) ≤ cellUpper a b V N j := by
  unfold InCell cellUpper
  rw [le_div_iff₀ hV, mul_comm (cut a b N j) V]
  split_ifs
  · rw [div_le_iff₀ hV, mul_comm (cut a b N (j + 1)) V]
  · rw [div_lt_iff₀ hV, mul_comm (cut a b N (j + 1)) V, ← Int.lt_ceil,
      ← Int.cast_one, ← Int.cast_sub, Int.cast_le]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁, by omega⟩
theorem cellUpper_bounds (a b V : ℝ) (N j : ℕ) :
    V * cut a b N (j + 1) - 1 ≤ cellUpper a b V N j ∧
      cellUpper a b V N j ≤ V * cut a b N (j + 1) := by
  unfold cellUpper
  split_ifs
  · constructor <;> linarith
  · constructor
    · exact sub_le_sub_right (Int.le_ceil _) _
    · linarith only [Int.ceil_lt_add_one (V * cut a b N (j + 1))]

theorem effective_width_bounds {a b V : ℝ} (hab : a ≤ b) (hV : 0 ≤ V) (N j : ℕ) :
    let width := V * (cut a b N (j + 1) - cut a b N j)
    let widthEff := max 0 (cellUpper a b V N j - V * cut a b N j)
    width - 1 ≤ widthEff ∧ widthEff ≤ width := by
  dsimp only
  obtain ⟨hl, hu⟩ := cellUpper_bounds a b V N j
  have hw : 0 ≤ V * (cut a b N (j + 1) - cut a b N j) :=
    mul_nonneg hV (sub_nonneg.mpr (cut_mono hab N (Nat.le_succ _)))
  constructor
  · apply le_max_of_le_right
    linarith only [hl]
  · apply max_le hw
    linarith only [hu]

end ChowlaHadicGrid

open Finset

namespace ChowlaFiber

theorem integerWindow_image (a b : ℝ) :
    integerWindow a b =
      (range (integerWindow a b).card).image (fun i : ℕ => ⌈a⌉ + (i : ℤ)) := by
  ext x
  simp only [mem_image, integerWindow, mem_Icc, mem_range, Int.card_Icc]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨(x - ⌈a⌉).toNat, ?_, ?_⟩ <;> omega
  · rintro ⟨i, hi, rfl⟩
    constructor <;> omega

noncomputable def progressionWindow (a b : ℝ) (s : ℕ) (r : ℤ) : Finset ℤ :=
  (integerWindow a b).filter (fun x => x ≡ r [ZMOD (s : ℤ)])

noncomputable def progressionStart (a : ℝ) (s : ℕ) (r : ℤ) : ℤ :=
  r + (s : ℤ) * ⌈(a - (r : ℝ)) / (s : ℝ)⌉

theorem progressionWindow_image {s : ℕ} (hs : 0 < s) (r : ℤ) (a b : ℝ) :
    progressionWindow a b s r = (range (progressionWindow a b s r).card).image
      (fun i : ℕ => progressionStart a s r + (s : ℤ) * i) := by
  have hs' : 0 < (s : ℤ) := by exact_mod_cast hs
  unfold progressionWindow
  rw [progressionWindow_eq hs', card_map]
  conv_lhs => rw [integerWindow_image]
  ext x
  simp only [mem_map, mem_image, exists_exists_and_eq_and, progressionEmbedding,
    Int.cast_natCast, progressionStart]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, by change r + (s : ℤ) * _ + (s : ℤ) * i = r + (s : ℤ) * (_ + i); ring⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, by change r + (s : ℤ) * (_ + i) = r + (s : ℤ) * _ + (s : ℤ) * i; ring⟩

theorem progressionStart_cast (a : ℝ) (s : ℕ) (r : ℤ) :
    (progressionStart a s r : ZMod s) = (r : ZMod s) := by
  simp [progressionStart]

noncomputable def primitiveSection (u s : ℕ) (D r v₀ d₀ : ℤ) (L R l h : ℝ) :
    Finset (ℤ × ℤ) := by
  classical
  exact ((progressionWindow L R s r) ×ˢ (progressionWindow l h s v₀)).filter
    (fun cv => u.Coprime cv.1.natAbs ∧ ∃ d : ℤ, (u : ℤ) * d - cv.1 * cv.2 = D ∧
      d ≡ d₀ [ZMOD (s : ℤ)])

noncomputable def unitProgression (u s : ℕ) (r : ℤ) (L R : ℝ) : Finset ℤ :=
  (progressionWindow L R s r).filter (fun c => u.Coprime c.natAbs)

theorem section_progressions (u s : ℕ) [NeZero u] [NeZero s] (D r v₀ d₀ : ℤ)
    (L R l h : ℝ) (hr : IsUnit (r : ZMod s)) :
    let nc := (progressionWindow L R s r).card
    let nw := (progressionWindow l h s v₀).card
    let q := s * u
    let c (i : ℕ) : ZMod q := (progressionStart L s r : ℤ) + (s : ZMod q) * (i : ZMod q)
    let v (j : ℕ) : ZMod q := (progressionStart l s v₀ : ℤ) + (s : ZMod q) * (j : ZMod q)
    by
      classical
      exact ((range nc ×ˢ range nw).filter (fun ij : ℕ × ℕ =>
        IsUnit (c ij.1) ∧ c ij.1 * v ij.2 = (u : ZMod q) * (d₀ : ZMod q) - (D : ZMod q))).card =
        (primitiveSection u s D r v₀ d₀ L R l h).card ∧
        ((range nc).filter (fun i => IsUnit (c i))).card =
          (unitProgression u s r L R).card := by
  classical
  dsimp only
  let c₀ := progressionStart L s r
  let w₀ := progressionStart l s v₀
  let nc := (progressionWindow L R s r).card
  let nw := (progressionWindow l h s v₀).card
  let t := (u : ℤ) * d₀ - D
  have hs : 0 < s := NeZero.pos s
  have hs' : (s : ℤ) ≠ 0 := by exact_mod_cast hs.ne'
  let c (i : ℕ) := c₀ + (s : ℤ) * i
  let v (i : ℕ) := w₀ + (s : ℤ) * i
  have hcimg : progressionWindow L R s r = (range nc).image c := progressionWindow_image hs r L R
  have hvimg : progressionWindow l h s v₀ = (range nw).image v := progressionWindow_image hs v₀ l h
  have hunit (i : ℕ) : IsUnit (c i : ZMod (s * u)) ↔ u.Coprime (c i).natAbs := by
    rw [Nat.mul_comm s u]
    apply coprime_shortRow
    simpa [c, c₀, progressionStart_cast] using hr
  have hc_inj : Function.Injective c := by
    intro i j hij
    have h : (i : ℤ) = (j : ℤ) := mul_left_cancel₀ hs' (add_left_cancel hij)
    exact_mod_cast h
  have hv_inj : Function.Injective v := by
    intro i j hij
    have h : (i : ℤ) = (j : ℤ) := mul_left_cancel₀ hs' (add_left_cancel hij)
    exact_mod_cast h
  have hdet (i j : ℕ) :
      ((c i : ℤ) : ZMod (s * u)) * ((v j : ℤ) : ZMod (s * u)) = (t : ZMod (s * u)) ↔
        ∃ d : ℤ, (u : ℤ) * d - c i * v j = D ∧ d ≡ d₀ [ZMOD (s : ℤ)] := by
    rw [Nat.mul_comm s u, shortRow_modulus, Int.cast_mul]
  have hcnt :
      (((range nc ×ˢ range nw).filter (fun ij : ℕ × ℕ =>
          IsUnit (c ij.1 : ZMod (s * u)) ∧
          (c ij.1 : ZMod (s * u)) * (v ij.2 : ZMod (s * u)) = t))).card =
        (primitiveSection u s D r v₀ d₀ L R l h).card := by
    unfold primitiveSection
    rw [hcimg, hvimg]
    refine card_nbij (fun ij => (c ij.1, v ij.2)) ?_ ?_ ?_
    · intro ij hij
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hij
      obtain ⟨hi, hj⟩ := mem_product.mp h₁
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem c hi,
        mem_image_of_mem v hj⟩, (hunit _).mp h₂.1, (hdet _ _).mp h₂.2⟩
    · rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ he
      exact Prod.ext (hc_inj (congrArg Prod.fst he)) (hv_inj (congrArg Prod.snd he))
    · rintro ⟨a', b'⟩ hab
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hab
      obtain ⟨ha, hb⟩ := mem_product.mp h₁
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
      exact ⟨(i, j), mem_filter.mpr ⟨mem_product.mpr ⟨hi, hj⟩,
        (hunit _).mpr h₂.1, (hdet _ _).mpr h₂.2⟩, rfl⟩
  have huc :
      ((range nc).filter (fun i => IsUnit (c i : ZMod (s * u)))).card =
        (unitProgression u s r L R).card := by
    unfold unitProgression
    rw [hcimg]
    refine card_nbij c ?_ hc_inj.injOn ?_
    · intro i hi
      exact mem_filter.mpr ⟨mem_image_of_mem c (mem_filter.mp hi).1,
        (hunit i).mp (mem_filter.mp hi).2⟩
    · intro a' ha
      obtain ⟨hm, hu⟩ := mem_filter.mp ha
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
      exact ⟨i, mem_filter.mpr ⟨hi, (hunit i).mpr hu⟩, rfl⟩
  exact ⟨by simpa [c, v, t, nc, nw] using hcnt, by simpa [c, nc] using huc⟩

end ChowlaFiber

open Finset

namespace ChowlaFiber

theorem unitProgression_discrepancy (u s : ℕ) [NeZero u] [NeZero s] (r : ℤ)
    (L R : ℝ) (hLR : L ≤ R) (hr : IsUnit (r : ZMod s)) :
    |((unitProgression u s r L R).card : ℝ) -
        ((R - L) / (s : ℝ)) * ChowlaMobius.primitiveFactor s u| ≤ (u.divisors.card : ℝ) := by
  let a := (r : ZMod s).val
  have ha : (a : ZMod s) = (r : ZMod s) := ZMod.natCast_zmod_val _
  have hc : a.Coprime s := (ZMod.isUnit_iff_coprime _ _).mp (ha.symm ▸ hr)
  have he : progressionWindow L R s r = ChowlaMobius.intProgression L R s a := by
    classical
    unfold progressionWindow ChowlaMobius.intProgression
    change (integerWindow L R).filter _ = (integerWindow L R).filter _
    ext x
    simp only [mem_filter]
    rw [← ZMod.intCast_eq_intCast_iff x r s, ← ZMod.intCast_eq_intCast_iff (a : ℤ) x s,
      Int.cast_natCast, ha, eq_comm (a := (x : ZMod s))]
  simpa [unitProgression, he] using
    ChowlaMobius.intPrimitiveProgression_card u s a (NeZero.pos u) (NeZero.pos s) hc L R hLR

theorem section_power_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ (u s : ℕ) [NeZero u] [NeZero s],
      ∀ (D r v₀ d₀ : ℤ) (L R l h : ℝ), l ≤ h → R - L ≤ 2 * (u : ℝ) →
      IsUnit (r : ZMod s) →
      (r : ZMod s) * (v₀ : ZMod s) = (u : ZMod s) * (d₀ : ZMod s) - (D : ZMod s) →
      |((primitiveSection u s D r v₀ d₀ L R l h).card : ℝ) -
          ((max 0 (R - L) / (u : ℝ)) * ((h - l) / (s : ℝ)^2)) *
            ChowlaMobius.primitiveFactor s u| ≤
        C * (s : ℝ)^((3 : ℝ)/2 + 1/100) * (u : ℝ)^((1 : ℝ)/2 + 1/100) *
          Real.sqrt (u.gcd D.natAbs : ℝ) +
        ((h - l) / (s : ℝ) + 1) * (u.divisors.card : ℝ) / u + 2 / (s : ℝ) := by
  classical
  obtain ⟨C, hC, hbound⟩ := ChowlaFiberFourier.determinant_progression_power
    (show (0 : ℝ) < 1/100 by norm_num)
  refine ⟨C, hC, ?_⟩
  intro u s huI hsI D r v₀ d₀ L R l h hlh hwidth hr hcompat
  have hu : 0 < (u : ℝ) := by exact_mod_cast NeZero.pos u
  have hs : 0 < (s : ℝ) := by exact_mod_cast NeZero.pos s
  have hs₁ : 1 ≤ (s : ℝ) := by exact_mod_cast NeZero.pos s
  have hu₁ : 1 ≤ (u : ℝ) := by exact_mod_cast NeZero.pos u
  by_cases hLR : L ≤ R
  · let U := ((unitProgression u s r L R).card : ℝ)
    let V := ((progressionWindow l h s v₀).card : ℝ)
    let P := ChowlaMobius.primitiveFactor s u
    let W := (R - L) / (s : ℝ) * P
    let T := (h - l) / (s : ℝ)
    let A := ((primitiveSection u s D r v₀ d₀ L R l h).card : ℝ)
    have hW : 0 ≤ W := mul_nonneg (div_nonneg (sub_nonneg.mpr hLR) hs.le)
      (ChowlaMobius.primitiveFactor_mem_Icc s u (NeZero.pos u)).1
    have hW' : W / u ≤ 2 / (s : ℝ) := by
      apply (div_le_iff₀ hu).mpr
      have hP := (ChowlaMobius.primitiveFactor_mem_Icc s u (NeZero.pos u)).2
      calc
        W ≤ (R - L) / s := mul_le_of_le_one_right
          (div_nonneg (sub_nonneg.mpr hLR) hs.le) hP
        _ ≤ (2 * (u : ℝ)) / s := div_le_div_of_nonneg_right hwidth hs.le
        _ = 2 / (s : ℝ) * u := by ring
    have hU : |U - W| ≤ (u.divisors.card : ℝ) :=
      unitProgression_discrepancy u s r L R hLR hr
    have hV : |V - T| ≤ 1 := by
      simpa [V, T, progressionWindow] using progressionWindow_discrepancy hlh
        (show (0 : ℤ) < s by exact_mod_cast NeZero.pos s) v₀
    have hsmall : (progressionWindow L R s r).card ≤ 3 * u := by
      have hc := (abs_le.mp (progressionWindow_discrepancy hLR
        (show (0 : ℤ) < s by exact_mod_cast NeZero.pos s) r)).2
      change ((progressionWindow L R s r).card : ℝ) - (R - L) / (s : ℝ) ≤ 1 at hc
      have hdiv : (R - L) / (s : ℝ) ≤ 2 * (u : ℝ) :=
        (div_le_self (sub_nonneg.mpr hLR) hs₁).trans hwidth
      have hreal : ((progressionWindow L R s r).card : ℝ) ≤ (3 : ℝ) * u := by linarith
      exact_mod_cast hreal
    have hr' : (progressionStart L s r : ZMod s) * (progressionStart l s v₀ : ZMod s) =
        (u : ZMod s) * (d₀ : ZMod s) - (D : ZMod s) := by
      simpa only [progressionStart_cast] using hcompat
    have hf := hbound u s (progressionStart L s r) (progressionStart l s v₀) d₀ D
      (progressionWindow L R s r).card (progressionWindow l h s v₀).card hsmall hr'
    obtain ⟨hn, hk⟩ := section_progressions u s D r v₀ d₀ L R l h hr
    dsimp only at hf hn hk
    rw [hn, hk] at hf
    change |A - U * V / (u : ℝ)| ≤ _ at hf
    rw [max_eq_right (sub_nonneg.mpr hLR)]
    have hmain : ((R - L) / (u : ℝ)) * ((h - l) / (s : ℝ)^2) * P = W * T / u := by
      dsimp [W, T]
      ring
    rw [hmain]
    have hV₀ : 0 ≤ V := by dsimp [V]; positivity
    have hV₁ : V ≤ T + 1 := by linarith [(abs_le.mp hV).2]
    have hUV : |U * V / (u : ℝ) - W * T / (u : ℝ)| ≤
        (T + 1) * (u.divisors.card : ℝ) / u + 2 / (s : ℝ) := by
      rw [show U * V / (u : ℝ) - W * T / (u : ℝ) =
        (V / (u : ℝ)) * (U - W) + (W / (u : ℝ)) * (V - T) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hV₀ hu.le),
        abs_of_nonneg (div_nonneg hW hu.le)]
      have hh₁ := mul_le_mul (div_le_div_of_nonneg_right hV₁ hu.le) hU
        (abs_nonneg _) (div_nonneg (hV₀.trans hV₁) hu.le)
      have hh₂ := mul_le_mul hW' hV (abs_nonneg _) (by positivity : 0 ≤ 2 / (s : ℝ))
      have hrewrite : (T + 1) / (u : ℝ) * (u.divisors.card : ℝ) =
          (T + 1) * (u.divisors.card : ℝ) / u := by ring
      rw [hrewrite] at hh₁
      nlinarith only [hh₁, hh₂]
    exact (abs_sub_le A (U * V / (u : ℝ)) _).trans (by
      simpa [A, T, P, add_assoc] using add_le_add hf hUV)
  · have hne : R < L := lt_of_not_ge hLR
    have hzero : integerWindow L R = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hLR ((mem_integerWindow.mp hx).1.trans (mem_integerWindow.mp hx).2)
    rw [max_eq_left (sub_nonpos.mpr hne.le)]
    simp [primitiveSection, progressionWindow, hzero]
    positivity

end ChowlaFiber

open Finset

namespace ChowlaFiber

noncomputable def matrixPoints (D : ℤ) (X Y : Finset ℤ) (C : ℤ → ℤ → Finset ℤ) :
    Finset MatrixPoint := by
  classical
  exact (X ×ˢ Y).biUnion (fun xy =>
    ((C xy.1 xy.2).filter (fun c => xy.1 ≠ 0 ∧ xy.1 ∣ D + c * xy.2)).image
      (fun c => ((xy.1, c), (xy.2, (D + c * xy.2) / xy.1))))

theorem mem_matrixPoints {D : ℤ} {X Y : Finset ℤ} {C : ℤ → ℤ → Finset ℤ}
    {x c y d : ℤ} :
    ((x, c), (y, d)) ∈ matrixPoints D X Y C ↔
      x ∈ X ∧ y ∈ Y ∧ x ≠ 0 ∧ c ∈ C x y ∧ determinant ((x, c), (y, d)) = D := by
  classical
  constructor
  · intro h
    obtain ⟨⟨x', y'⟩, hxy, h⟩ := mem_biUnion.mp h
    obtain ⟨c', hc, he⟩ := mem_image.mp h
    change ((x', c'), (y', (D + c' * y') / x')) = ((x, c), (y, d)) at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨rfl, rfl⟩, rfl, hd⟩ := he
    obtain ⟨hC, hx, hdiv⟩ := mem_filter.mp hc
    refine ⟨(mem_product.mp hxy).1, (mem_product.mp hxy).2, hx, hC, ?_⟩
    unfold determinant
    dsimp
    rw [← hd, Int.mul_ediv_cancel' hdiv]
    ring
  · rintro ⟨hx, hy, hx₀, hc, hd⟩
    have he : D + c * y = x * d := by
      unfold determinant at hd
      dsimp at hd
      linarith
    have hdiv : x ∣ D + c * y := ⟨d, he⟩
    refine mem_biUnion.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩,
      mem_image.mpr ⟨c, mem_filter.mpr ⟨hc, hx₀, hdiv⟩, ?_⟩⟩
    change ((x, c), (y, (D + c * y) / x)) = ((x, c), (y, d))
    rw [he, Int.mul_ediv_cancel_left _ hx₀]

def entryResidues (S : ℕ) (M : MatrixPoint) : (ZMod S × ZMod S) × (ZMod S × ZMod S) :=
  ((M.1.1, M.1.2), (M.2.1, M.2.2))

def swapRows (M : MatrixPoint) : MatrixPoint := M.swap

theorem determinant_swapRows (M : MatrixPoint) :
    determinant (swapRows M) = -determinant M := by
  simp [determinant, swapRows]
  ring

def shear (k : ℤ) (M : MatrixPoint) : MatrixPoint :=
  ((M.1.1, M.1.2 + k * M.1.1), (M.2.1, M.2.2 + k * M.2.1))

theorem determinant_shear (k : ℤ) (M : MatrixPoint) :
    determinant (shear k M) = determinant M :=
  shear_determinant _ _ _ _ _

theorem shear_cancel (k : ℤ) (M : MatrixPoint) : shear (-k) (shear k M) = M := by
  rcases M with ⟨⟨x, c⟩, y, d⟩
  simp [shear]

theorem isCoprime_shear (k : ℤ) (M : MatrixPoint) :
    IsCoprime (shear k M).1.1 (shear k M).1.2 ↔ IsCoprime M.1.1 M.1.2 := by
  rcases M with ⟨⟨x, c⟩, y, d⟩
  change IsCoprime x (c + k * x) ↔ IsCoprime x c
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨a + b * k, b, by linear_combination h⟩
  · rintro ⟨a, b, h⟩
    exact ⟨a - b * k, b, by linear_combination h⟩

end ChowlaFiber

open Finset

namespace ChowlaFiber

theorem determinant_to_matrix_card (H : ℕ) (X Y : Finset ℕ) (S : ℕ)
    (ap bp : ℕ → ℤ) (c₁ c₂ : ℝ) (hx : ∀ x ∈ X, 1 < x)
    (hc₁ : 0 ≤ c₁) (hc₂ : c₂ ≤ 1) :
    (determinantPoints H X Y S ap bp c₁ c₂).card =
      (by
        classical
        exact ((matrixPoints (-(H : ℤ)) (X.map Nat.castEmbedding) (Y.map Nat.castEmbedding)
          (fun x _ => integerWindow (c₁ * (x : ℝ)) (c₂ * (x : ℝ)))).filter
          (fun M => IsCoprime M.1.1 M.1.2 ∧
            ∀ p ∈ S.primeFactors, (p : ℤ) ∣ ap p * M.1.1 + bp p * M.1.2)).card) := by
  classical
  let f (t : ℕ × ℕ × ℕ) : MatrixPoint :=
    (((t.1 : ℤ), (t.2.2 : ℤ)), ((t.2.1 : ℤ),
      ((t.2.1 : ℤ) * (t.2.2 : ℤ) - (H : ℤ)) / (t.1 : ℤ)))
  refine card_nbij f ?_ ?_ ?_
  · rintro ⟨x, y, k⟩ ht
    obtain ⟨hX, hY, _, ⟨hcop, hd⟩, h₁, h₂, hp⟩ := determinantPoints_iff.mp ht
    have hx₀ : (x : ℤ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by have := hx x hX; omega)
    apply mem_filter.mpr
    refine ⟨mem_matrixPoints.mpr ⟨mem_map_of_mem _ hX, mem_map_of_mem _ hY,
      hx₀, mem_integerWindow.mpr ?_, ?_⟩, hcop.isCoprime, hp⟩
    · push_cast
      exact ⟨h₁, h₂⟩
    · dsimp [f, determinant]
      rw [Int.mul_ediv_cancel' hd]
      ring
  · rintro ⟨x, y, k⟩ _ ⟨x', y', k'⟩ _ he
    have hx' := congrArg (fun M : MatrixPoint => M.1.1) he
    have hy' := congrArg (fun M : MatrixPoint => M.2.1) he
    have hk' := congrArg (fun M : MatrixPoint => M.1.2) he
    dsimp [f] at hx' hy' hk'
    norm_cast at hx' hy' hk'
    rw [hx', hy', hk']
  · rintro ⟨⟨x, c⟩, y, d⟩ hm
    obtain ⟨hM, hc, hp⟩ := mem_filter.mp hm
    obtain ⟨hX, hY, hx₀, hw, hd⟩ := mem_matrixPoints.mp hM
    obtain ⟨x, hxX, rfl⟩ := mem_map.mp hX
    obtain ⟨y, hyY, rfl⟩ := mem_map.mp hY
    simp only [Nat.castEmbedding_apply, Int.cast_natCast] at hx₀ hw hd hc hp
    obtain ⟨hw₁, hw₂⟩ := mem_integerWindow.mp hw
    have hcR : (0 : ℝ) ≤ c := (mul_nonneg hc₁ (Nat.cast_nonneg x)).trans hw₁
    lift c to ℕ using (by exact_mod_cast hcR)
    push_cast at hw₁ hw₂
    have hcx : c ≤ x := by
      have hle : (c : ℝ) ≤ (x : ℝ) := hw₂.trans (by
        simpa using mul_le_mul_of_nonneg_right hc₂ (Nat.cast_nonneg x))
      exact_mod_cast hle
    have hcop : x.Coprime c := hc.natCoprime
    have hlt : c < x := by
      apply lt_of_le_of_ne hcx
      intro he
      subst c
      have hxx := hcop.gcd_eq_one
      rw [Nat.gcd_self] at hxx
      have hxX' := hx x hxX
      omega
    have hdf : (y : ℤ) * c - H = (x : ℤ) * d := by
      simpa [determinant] using (show (y : ℤ) * c - H = (x : ℤ) * d by
        dsimp [determinant] at hd
        linear_combination -hd)
    refine ⟨(x, y, c), determinantPoints_iff.mpr
      ⟨hxX, hyY, hlt, ⟨hcop, ⟨d, hdf⟩⟩, hw₁, hw₂, hp⟩, ?_⟩
    dsimp [f]
    rw [hdf, Int.mul_ediv_cancel_left _ hx₀]
    rfl

end ChowlaFiber

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ChowlaFiber

def scaleTop (e : ℤ) (M : MatrixPoint) : MatrixPoint :=
  ((e * M.1.1, e * M.1.2), M.2)

theorem scaleTop_injective {e : ℤ} (he : e ≠ 0) : Function.Injective (scaleTop e) := by
  rintro ⟨⟨x, c⟩, v⟩ ⟨⟨y, d⟩, w⟩ h
  simp only [scaleTop, Prod.mk.injEq] at h ⊢
  exact ⟨⟨mul_left_cancel₀ he h.1.1, mul_left_cancel₀ he h.1.2⟩, h.2⟩

theorem determinant_scaleTop (e : ℤ) (M : MatrixPoint) :
    determinant (scaleTop e M) = e * determinant M :=
  rescale_topRow e _ _ _ _

theorem gcd_scaleTop (e : ℕ) (M : MatrixPoint) :
    Int.gcd (scaleTop e M).1.1 (scaleTop e M).1.2 = e * Int.gcd M.1.1 M.1.2 := by
  simp [scaleTop, Int.gcd_eq_natAbs, Int.natAbs_mul, Nat.gcd_mul_left]

theorem divisible_row_card (F G : Finset MatrixPoint) {e : ℤ} (he : e ≠ 0)
    (hG : ∀ M, M ∈ G ↔ scaleTop e M ∈ F) :
    (by
      classical
      exact (F.filter (fun M => e ∣ M.1.1 ∧ e ∣ M.1.2)).card) = G.card := by
  classical
  symm
  refine card_nbij (scaleTop e) ?_ (scaleTop_injective he).injOn ?_
  · intro M hM
    exact mem_filter.mpr ⟨(hG M).mp hM, dvd_mul_right _ _, dvd_mul_right _ _⟩
  · rintro ⟨⟨x, c⟩, r⟩ hm
    obtain ⟨hF, ⟨x', hx'⟩, ⟨c', hc'⟩⟩ := mem_filter.mp hm
    refine ⟨((x', c'), r), (hG _).mpr ?_, ?_⟩ <;> simpa only [scaleTop, ← hx', ← hc']

theorem exact_row_gcd_card (F G : Finset MatrixPoint) {g : ℕ} (hg : 0 < g)
    (hG : ∀ M, M ∈ G ↔ scaleTop g M ∈ F) :
    (by
      classical
      exact (F.filter (fun M => Int.gcd M.1.1 M.1.2 = g)).card) =
      (by
      classical
      exact (G.filter (fun M => IsCoprime M.1.1 M.1.2)).card) := by
  classical
  have hg' : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  let F' := F.filter (fun M => Int.gcd M.1.1 M.1.2 = g)
  let G' := G.filter (fun M => IsCoprime M.1.1 M.1.2)
  change F'.card = G'.card
  calc
    _ = (F'.filter (fun M => (g : ℤ) ∣ M.1.1 ∧ (g : ℤ) ∣ M.1.2)).card := by
      apply congrArg Finset.card
      symm
      apply filter_eq_self.mpr
      intro M hM
      have h := (mem_filter.mp hM).2
      have h₁ := Int.gcd_dvd_left M.1.1 M.1.2
      have h₂ := Int.gcd_dvd_right M.1.1 M.1.2
      rw [h] at h₁ h₂
      exact ⟨h₁, h₂⟩
    _ = G'.card := by
      apply divisible_row_card F' G' hg'
      intro M
      simp only [F', G', mem_filter, hG, gcd_scaleTop, Int.isCoprime_iff_gcd_eq_one]
      have h (n : ℕ) : g * n = g ↔ n = 1 := by
        simpa only [mul_one] using (mul_left_cancel_iff_of_pos hg :
          g * n = g * 1 ↔ n = 1)
      rw [h]

private theorem int_dvd_gcd_row {e : ℕ} {x y : ℤ} :
    e ∣ Int.gcd x y ↔ (e : ℤ) ∣ x ∧ (e : ℤ) ∣ y := by
  constructor
  · intro he
    exact ⟨dvd_trans (by exact_mod_cast he) (Int.gcd_dvd_left x y),
      dvd_trans (by exact_mod_cast he) (Int.gcd_dvd_right x y)⟩
  · rintro ⟨hx, hy⟩
    have he := Int.dvd_gcd hx hy
    exact_mod_cast he

theorem matrix_mobius_inversion (F : Finset MatrixPoint) {H : ℕ} (hH : 0 < H)
    (hdet : ∀ M ∈ F, determinant M = -(H : ℤ)) :
    (by
      classical
      exact ((F.filter (fun M => IsCoprime M.1.1 M.1.2)).card : ℝ)) =
      ∑ e ∈ H.divisors, (μ e : ℝ) *
        (by
      classical
      exact ((F.filter (fun M => (e : ℤ) ∣ M.1.1 ∧ (e : ℤ) ∣ M.1.2)).card : ℝ)) := by
  classical
  have hg (M : MatrixPoint) (hM : M ∈ F) : Int.gcd M.1.1 M.1.2 ∣ H := by
    have h := gcd_topRow_dvd_det M
    rw [hdet M hM, dvd_neg] at h
    exact_mod_cast h
  have hμ (M : MatrixPoint) (hM : M ∈ F) :
      (if IsCoprime M.1.1 M.1.2 then (1 : ℝ) else 0) =
        ∑ e ∈ H.divisors, if (e : ℤ) ∣ M.1.1 ∧ (e : ℤ) ∣ M.1.2 then (μ e : ℝ) else 0 := by
    have hg0 : Int.gcd M.1.1 M.1.2 ≠ 0 := (Nat.pos_of_dvd_of_pos (hg M hM) hH).ne'
    have hd :
        H.divisors.filter (fun e : ℕ => (e : ℤ) ∣ M.1.1 ∧ (e : ℤ) ∣ M.1.2) =
          (Int.gcd M.1.1 M.1.2).divisors := by
      ext e
      simp only [mem_filter, Nat.mem_divisors, ← int_dvd_gcd_row]
      exact ⟨fun h => ⟨h.2, hg0⟩, fun h => ⟨⟨h.1.trans (hg M hM), hH.ne'⟩, h.1⟩⟩
    rw [← sum_filter, hd]
    simp only [Int.isCoprime_iff_gcd_eq_one]
    have h := congrArg (fun f : ArithmeticFunction ℝ => f (Int.gcd M.1.1 M.1.2))
      coe_moebius_mul_coe_zeta
    rw [coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
    simpa [intCoe_apply] using h.symm
  rw [← sum_boole]
  simp_rw [← sum_boole, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  exact sum_congr rfl hμ

end ChowlaFiber

open Finset

namespace ChowlaFiber

noncomputable def sliceMatrices (D : ℤ) (u : ℕ) (L R l h : ℝ) :
    Finset MatrixPoint :=
  matrixPoints D {(u : ℤ)} (integerWindow l h) (fun _ _ => integerWindow L R)

theorem slice_card_eq_section {D : ℤ} {u s : ℕ} (hu : 0 < u)
    (r v₀ d₀ : ℤ) (L R l h : ℝ) :
    (by
      classical
      exact ((sliceMatrices D u L R l h).filter
        (fun M => IsCoprime M.1.1 M.1.2 ∧
          M.1.2 ≡ r [ZMOD (s : ℤ)] ∧ M.2.1 ≡ v₀ [ZMOD (s : ℤ)] ∧
            M.2.2 ≡ d₀ [ZMOD (s : ℤ)])).card) =
      (primitiveSection u s D r v₀ d₀ L R l h).card := by
  classical
  have hu' : (u : ℤ) ≠ 0 := by exact_mod_cast hu.ne'
  refine card_bij (fun M _ => (M.1.2, M.2.1)) ?_ ?_ ?_
  · rintro ⟨⟨x, c⟩, v, d⟩ hx
    obtain ⟨hp, hcop, hr, hv, hd₀⟩ := mem_filter.mp hx
    obtain ⟨hx, hvW, _, hcW, hD⟩ := mem_matrixPoints.mp hp
    simp only [mem_singleton] at hx
    subst x
    have hcop' := Int.isCoprime_iff_nat_coprime.mp hcop
    simp only [Int.natAbs_natCast] at hcop'
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨hcW, hr⟩, mem_filter.mpr ⟨hvW, hv⟩⟩, hcop', d, hD, hd₀⟩
  · rintro ⟨⟨x, c⟩, v, d⟩ hx ⟨⟨x', c'⟩, v', d'⟩ hx' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hx, _, _, _, hD⟩ := mem_matrixPoints.mp (mem_filter.mp hx).1
    obtain ⟨hx', _, _, _, hD'⟩ := mem_matrixPoints.mp (mem_filter.mp hx').1
    simp only [mem_singleton] at hx hx'
    subst x x'
    have hd := shortRow_unique hu' hD hD'
    change d = d' at hd
    rw [hd]
  · rintro ⟨c, v⟩ hcv
    obtain ⟨h₁, hcop, d, hD, hd₀⟩ := mem_filter.mp hcv
    obtain ⟨hc, hv⟩ := mem_product.mp h₁
    exact ⟨((u, c), (v, d)),
      mem_filter.mpr ⟨mem_matrixPoints.mpr
        ⟨mem_singleton_self _, (mem_filter.mp hv).1, hu', (mem_filter.mp hc).1, hD⟩,
        Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop),
        (mem_filter.mp hc).2, (mem_filter.mp hv).2, hd₀⟩, rfl⟩

noncomputable def rectMatrices (D : ℤ) (X : Finset ℕ) (L R : ℕ → ℝ) (l h : ℝ) :
    Finset MatrixPoint :=
  matrixPoints D (X.map Nat.castEmbedding) (integerWindow l h)
    (fun x _ => integerWindow (L x.toNat) (R x.toNat))

theorem rect_card_sum_sections (D : ℤ) (s : ℕ) (a : ℕ) (r v₀ d₀ : ℤ) (X : Finset ℕ)
    (L R : ℕ → ℝ) (l h : ℝ) (hX : ∀ x ∈ X, 0 < x) :
    (by
      classical
      exact ((rectMatrices D X L R l h).filter
        (fun M => IsCoprime M.1.1 M.1.2 ∧
          (a : ℤ) ≡ M.1.1 [ZMOD (s : ℤ)] ∧ M.1.2 ≡ r [ZMOD (s : ℤ)] ∧
          M.2.1 ≡ v₀ [ZMOD (s : ℤ)] ∧ M.2.2 ≡ d₀ [ZMOD (s : ℤ)])).card) =
      (by
        classical
        exact ∑ x ∈ X.filter (fun x => a ≡ x [MOD s]),
          (primitiveSection x s D r v₀ d₀ (L x) (R x) l h).card) := by
  classical
  let F := (rectMatrices D X L R l h).filter (fun M => IsCoprime M.1.1 M.1.2 ∧
    (a : ℤ) ≡ M.1.1 [ZMOD (s : ℤ)] ∧ M.1.2 ≡ r [ZMOD (s : ℤ)] ∧
    M.2.1 ≡ v₀ [ZMOD (s : ℤ)] ∧ M.2.2 ≡ d₀ [ZMOD (s : ℤ)])
  let Y := X.filter (fun x => a ≡ x [MOD s])
  have hMap (M : MatrixPoint) (hM : M ∈ F) : M.1.1.toNat ∈ Y := by
    rcases M with ⟨⟨x, c⟩, v, d⟩
    obtain ⟨hM, _, ha, _⟩ := mem_filter.mp hM
    obtain ⟨w, hw, rfl⟩ := mem_map.mp (mem_matrixPoints.mp hM).1
    exact mem_filter.mpr ⟨hw, Int.natCast_modEq_iff.mp ha⟩
  change F.card = ∑ x ∈ Y, _
  rw [card_eq_sum_card_fiberwise (f := fun M : MatrixPoint => M.1.1.toNat) hMap]
  apply sum_congr rfl
  intro x hx
  obtain ⟨hxX, hxmod⟩ := mem_filter.mp hx
  rw [← slice_card_eq_section (hX x hxX)]
  apply congrArg Finset.card
  ext M
  rcases M with ⟨⟨w, c⟩, v, d⟩
  simp only [F, mem_filter, rectMatrices, sliceMatrices, mem_matrixPoints, mem_singleton]
  constructor
  · rintro ⟨⟨⟨hwX, hvW, hw₀, hcW, hD⟩, hc, hmod, hr, hv, hd⟩, hw⟩
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hwX
    change u = x at hw
    subst u
    exact ⟨⟨rfl, hvW, hw₀, hcW, hD⟩, hc, hr, hv, hd⟩
  · rintro ⟨⟨rfl, hvW, hw₀, hcW, hD⟩, hc, hr, hv, hd⟩
    exact ⟨⟨⟨mem_map_of_mem _ hxX, hvW, hw₀, hcW, hD⟩, hc,
      Int.natCast_modEq_iff.mpr hxmod, hr, hv, hd⟩, rfl⟩

end ChowlaFiber

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace ChowlaFiber

theorem weighted_det_error (H : ℕ) (hH : 0 < H)
    (W E : ℝ) (hE : 0 ≤ E) (N : ℕ → ℕ → ℝ)
    (hN : ∀ e ∈ H.divisors, ∀ g ∈ (H / e).divisors,
      |N e g - W / (e : ℝ) / (g : ℝ)| ≤ E) :
    |(∑ e ∈ H.divisors, (μ e : ℝ) * (∑ g ∈ (H / e).divisors, N e g)) - W| ≤
      (H.divisors.card : ℝ)^2 * E := by
  classical
  have hmain :
      (∑ e ∈ H.divisors, (μ e : ℝ) * (∑ g ∈ (H / e).divisors,
        W / (e : ℝ) / (g : ℝ))) = W := by
    have hEq (e : ℕ) :
        (μ e : ℝ) * (∑ g ∈ (H / e).divisors, W / (e : ℝ) / (g : ℝ)) =
          W * ((μ e : ℝ) / e * (∑ g ∈ (H/e).divisors, (1 : ℝ) / g)) := by
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro g _
      ring
    rw [sum_congr rfl (fun e _ => hEq e), ← mul_sum, ChowlaMobius.divisor_cancellation H hH, mul_one]
  rw [← hmain, ← sum_sub_distrib]
  simp_rw [← mul_sub, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ e ∈ H.divisors, ((H / e).divisors.card : ℝ) * E := by
      apply sum_le_sum
      intro e he
      rw [abs_mul]
      have hμ : |(μ e : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := e))
      apply (mul_le_of_le_one_left (abs_nonneg _) hμ).trans
      apply (abs_sum_le_sum_abs _ _).trans
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum (hN e he)
    _ ≤ ∑ e ∈ H.divisors, (H.divisors.card : ℝ) * E := by
      apply sum_le_sum
      intro e he
      apply mul_le_mul_of_nonneg_right _ hE
      exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hH.ne'
        (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp he).1))
    _ = _ := by rw [sum_const, nsmul_eq_mul, pow_two, mul_assoc]

theorem scaled_min_bound {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {e g : ℕ} (he : 0 < e) (hg : 0 < g) (hswap : B ≤ A / (e : ℝ)) :
    min A B / ((e : ℝ) * g) ≤ B / (g : ℝ) := by
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  rw [div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ hg'.le
  exact (div_le_self ((lt_min hA hB).le) he').trans (min_le_right ..)

theorem scaled_min_bound_other {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {e g : ℕ} (he : 0 < e) (hg : 0 < g) :
    min A B / ((e : ℝ) * g) ≤ A / (e : ℝ) / (g : ℝ) := by
  rw [div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg e)) (Nat.cast_nonneg g)

theorem scaled_error {A B U P e g : ℝ} (hA : 0 < A) (hB : 0 < B)
    (he : 1 ≤ e) (hg : 1 ≤ g)
    (hp : P = A * B / (e * g))
    (hm : min A B / (e * g) ≤ U) :
    P * U ^ (-(1 : ℝ) / 8) ≤ A * B * min A B ^ (-(1 : ℝ) / 8) := by
  have he₀ : 0 < e := by linarith
  have hg₀ : 0 < g := by linarith
  have hm₀ : 0 < min A B := lt_min hA hB
  have hd : 0 < e * g := mul_pos he₀ hg₀
  have hd₁ : 1 ≤ e * g := one_le_mul_of_one_le_of_one_le he hg
  have hr : U ^ (-(1 : ℝ) / 8) ≤ (min A B / (e * g)) ^ (-(1 : ℝ) / 8) :=
    Real.rpow_le_rpow_of_nonpos (div_pos hm₀ hd) hm (by norm_num)
  rw [hp]
  apply (mul_le_mul_of_nonneg_left hr (by positivity)).trans
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (ChowlaFiberFourier.rescaled_error_budget _ _ _ hm₀ hd₁ le_rfl) (mul_nonneg hA.le hB.le)

end ChowlaFiber

/- Sum the primitive sections of a rectangle in one matrix residue class. -/

open Finset

namespace ChowlaFiber

noncomputable def classRect (D : ℤ) (s : ℕ) (r : (ZMod s × ZMod s) × (ZMod s × ZMod s))
    (X : Finset ℕ) (L R : ℕ → ℝ) (l h : ℝ) : Finset MatrixPoint := by
  classical
  exact (rectMatrices D X L R l h).filter
    (fun M => IsCoprime M.1.1 M.1.2 ∧ entryResidues s M = r)

noncomputable def eulerConstant (s : ℕ) : ℝ :=
  (6 / Real.pi ^ 2) * ∏ p ∈ s.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹

theorem eulerConstant_nonneg (s : ℕ) : 0 ≤ eulerConstant s := by
  unfold eulerConstant
  apply mul_nonneg (by positivity)
  apply prod_nonneg
  intro p hp
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
  apply inv_nonneg.mpr
  apply sub_nonneg.mpr
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hpR)

set_option maxHeartbeats 800000 in
theorem unit_class_rect_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) [NeZero s] (D : ℤ)
      (r : (ZMod s × ZMod s) × (ZMod s × ZMod s))
      (U V a b Lw l h : ℝ) (L R : ℕ → ℝ), D ≠ 0 →
      1 ≤ U → U ≤ V → 1 ≤ a → a ≤ b → b ≤ 16 → 0 ≤ Lw → Lw ≤ 2 →
      max 0 (h - l) ≤ 16 * V →
      IsUnit r.1.2 → ChowlaHadicResidues.det r = (D : ZMod s) →
      (∀ u ∈ ChowlaMobius.natBox (U*a) (U*b), max 0 (R u - L u) = Lw * u) →
      |((classRect D s r (ChowlaMobius.natBox (U * a) (U * b)) L R l h).card : ℝ) -
        Lw * (max 0 (h - l) / (s : ℝ)^2) * ((U*b - U*a) / s) * eulerConstant s| ≤
      C * (s : ℝ)^((3 : ℝ)/2 + 1/100) * V * U^((1 : ℝ)/2 + 1/100) *
        D.natAbs.divisors.card := by
  classical
  obtain ⟨K, hK, hSection⟩ := section_power_estimate
  obtain ⟨C, hC, hsum⟩ := ChowlaMobius.sum_rectangular_sections K hK
  refine ⟨C, hC, ?_⟩
  intro s hs D r U V a b W l h L R hD hU hUV ha hab hb hW hW₂ hlong hr hdet hWrow
  have hUr : 0 < U := by linarith
  have hUb : 0 ≤ U * b := mul_nonneg hUr.le (by linarith)
  let X := ChowlaMobius.natBox (U * a) (U * b)
  have hX (u : ℕ) (hu : u ∈ X) : 0 < u := by
    have hf := (ChowlaMobius.mem_natBox hUb).mp hu
    have huR : 0 < (u : ℝ) := (mul_pos hUr (by linarith)).trans_le hf.1
    exact_mod_cast huR
  by_cases hlh : l ≤ h
  · let a₀ := r.1.1.val
    let r₀ : ℤ := r.1.2.val
    let v₀ : ℤ := r.2.1.val
    let d₀ : ℤ := r.2.2.val
    have ha₀ : (a₀ : ZMod s) = r.1.1 := ZMod.natCast_zmod_val _
    have hr₀ : (r₀ : ZMod s) = r.1.2 := by
      simpa [r₀] using ZMod.natCast_zmod_val r.1.2
    have hv₀ : (v₀ : ZMod s) = r.2.1 := by
      simpa [v₀] using ZMod.natCast_zmod_val r.2.1
    have hd₀ : (d₀ : ZMod s) = r.2.2 := by
      simpa [d₀] using ZMod.natCast_zmod_val r.2.2
    have hclass : classRect D s r X L R l h =
      (rectMatrices D X L R l h).filter (fun M => IsCoprime M.1.1 M.1.2 ∧
        (a₀ : ℤ) ≡ M.1.1 [ZMOD (s : ℤ)] ∧ M.1.2 ≡ r₀ [ZMOD (s : ℤ)] ∧
        M.2.1 ≡ v₀ [ZMOD (s : ℤ)] ∧ M.2.2 ≡ d₀ [ZMOD (s : ℤ)]) := by
      ext M
      rcases M with ⟨⟨m, c⟩, y, d⟩
      simp only [classRect, mem_filter, entryResidues, Prod.mk.injEq,
        ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ha₀, hr₀, hv₀, hd₀]
      aesop
    rw [max_eq_right (sub_nonneg.mpr hlh)] at hlong ⊢
    change |((classRect D s r X L R l h).card : ℝ) - _| ≤ _
    rw [hclass, rect_card_sum_sections D s a₀ r₀ v₀ d₀ X L R l h hX, Nat.cast_sum]
    apply hsum s D.natAbs a₀ U V a b W (h-l)
      (fun u => ((primitiveSection u s D r₀ v₀ d₀ (L u) (R u) l h).card : ℝ))
      (Int.natAbs_pos.mpr hD) hU hUV ha hab hb hW hW₂ (sub_nonneg.mpr hlh) hlong
    intro u hu
    obtain ⟨huX, hua⟩ := mem_filter.mp hu
    have hu₀ : (0 : ℝ) < u := by exact_mod_cast hX u huX
    letI : NeZero u := ⟨(hX u huX).ne'⟩
    have humod : (u : ZMod s) = r.1.1 := by
      rw [← ha₀]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hua.symm
    have hcompat : (r₀ : ZMod s) * (v₀ : ZMod s) =
        (u : ZMod s) * (d₀ : ZMod s) - (D : ZMod s) := by
      rw [hr₀, hv₀, humod, hd₀, ← hdet]
      unfold ChowlaHadicResidues.det
      ring
    have hwidth : R u - L u ≤ 2 * (u : ℝ) :=
      (le_max_right _ _).trans ((hWrow u huX).trans_le (mul_le_mul_of_nonneg_right hW₂ hu₀.le))
    have hrow := hSection u s D r₀ v₀ d₀ (L u) (R u) l h hlh hwidth (hr₀.symm ▸ hr) hcompat
    rw [hWrow u huX, mul_div_cancel_right₀ _ hu₀.ne'] at hrow
    exact hrow
  · have hzero : integerWindow l h = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      exact hlh ((mem_integerWindow.mp hq).1.trans (mem_integerWindow.mp hq).2)
    rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge hlh))]
    simp [classRect, rectMatrices, matrixPoints, hzero]
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg s) _)) (hUr.le.trans hUV))
      (Real.rpow_nonneg hUr.le _)) (Nat.cast_nonneg _)

end ChowlaFiber

open Finset

namespace ChowlaFiber

noncomputable def region (D : ℤ) (A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) : Finset MatrixPoint :=
  matrixPoints D (integerWindow (A*a₁) (A*a₂)) (integerWindow (B*b₁) (B*b₂))
    (fun x _ => integerWindow (c₁ * (x : ℝ)) (c₂ * (x : ℝ)))

theorem region_iff {D : ℤ} {A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} {M : MatrixPoint} :
    M ∈ region D A B a₁ a₂ b₁ b₂ c₁ c₂ ↔
      A * a₁ ≤ (M.1.1 : ℝ) ∧ (M.1.1 : ℝ) ≤ A * a₂ ∧
      B * b₁ ≤ (M.2.1 : ℝ) ∧ (M.2.1 : ℝ) ≤ B * b₂ ∧ M.1.1 ≠ 0 ∧
      c₁ * (M.1.1 : ℝ) ≤ (M.1.2 : ℝ) ∧ (M.1.2 : ℝ) ≤ c₂ * (M.1.1 : ℝ) ∧
      determinant M = D := by
  rcases M with ⟨⟨x, c⟩, y, d⟩
  simp only [region, mem_matrixPoints, mem_integerWindow]
  tauto

def lineCondition (S : ℕ) (ap bp : ℕ → ℤ) (M : MatrixPoint) : Prop :=
  ∀ p ∈ S.primeFactors, (p : ℤ) ∣ ap p * M.1.1 + bp p * M.1.2

noncomputable def lineRegion (D : ℤ) (A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (S : ℕ) (ap bp : ℕ → ℤ) :
    Finset MatrixPoint := by
  classical
  exact (region D A B a₁ a₂ b₁ b₂ c₁ c₂).filter (lineCondition S ap bp)

theorem scaleTop_line (S e : ℕ) (hSe : S.Coprime e) (ap bp : ℕ → ℤ) (M : MatrixPoint) :
    lineCondition S ap bp (scaleTop e M) ↔ lineCondition S ap bp M := by
  unfold lineCondition
  apply forall₂_congr
  intro p hp
  have hpE : Nat.Coprime p e := hSe.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
  change (p : ℤ) ∣ ap p * ((e : ℤ) * M.1.1) + bp p * ((e : ℤ) * M.1.2) ↔ _
  rw [show ap p * ((e : ℤ) * M.1.1) + bp p * ((e : ℤ) * M.1.2) =
    (e : ℤ) * (ap p * M.1.1 + bp p * M.1.2) by ring]
  exact ⟨hpE.isCoprime.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩

theorem scaleTop_region_iff (D : ℤ) (A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ)
    (e : ℕ) (he : 0 < e) (M : MatrixPoint) :
    scaleTop e M ∈ region ((e : ℤ) * D) A B a₁ a₂ b₁ b₂ c₁ c₂ ↔
      M ∈ region D (A / (e : ℝ)) B a₁ a₂ b₁ b₂ c₁ c₂ := by
  have he' : 0 < (e : ℝ) := by exact_mod_cast he
  have he'' : (e : ℤ) ≠ 0 := by exact_mod_cast he.ne'
  rw [region_iff, region_iff, determinant_scaleTop]
  simp only [scaleTop, Int.cast_mul, Int.cast_natCast,
    mul_ne_zero_iff, Ne, he'', not_false_eq_true, true_and, mul_right_inj' he'']
  have h₁ : A * a₁ ≤ (e : ℝ) * (M.1.1 : ℝ) ↔
      (A / (e : ℝ)) * a₁ ≤ (M.1.1 : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ he', mul_comm (M.1.1 : ℝ)]
  have h₂ : (e : ℝ) * (M.1.1 : ℝ) ≤ A * a₂ ↔
      (M.1.1 : ℝ) ≤ (A / (e : ℝ)) * a₂ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ he', mul_comm]
  have h₃ : c₁ * ((e : ℝ) * (M.1.1 : ℝ)) ≤ (e : ℝ) * (M.1.2 : ℝ) ↔
      c₁ * (M.1.1 : ℝ) ≤ (M.1.2 : ℝ) := by
    rw [mul_left_comm, mul_le_mul_iff_right₀ he']
  have h₄ : (e : ℝ) * (M.1.2 : ℝ) ≤ c₂ * ((e : ℝ) * (M.1.1 : ℝ)) ↔
      (M.1.2 : ℝ) ≤ c₂ * (M.1.1 : ℝ) := by
    rw [mul_left_comm c₂, mul_le_mul_iff_right₀ he']
  rw [h₁, h₂, h₃, h₄]

def scaleBottom (g : ℤ) (M : MatrixPoint) : MatrixPoint :=
  swapRows (scaleTop g (swapRows M))

theorem determinant_scaleBottom (g : ℤ) (M : MatrixPoint) :
    determinant (scaleBottom g M) = g * determinant M := by
  rw [scaleBottom, determinant_swapRows, determinant_scaleTop, determinant_swapRows]
  ring

theorem scaleBottom_region_iff (D : ℤ) (A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ)
    (g : ℕ) (hg : 0 < g) (M : MatrixPoint) :
    scaleBottom g M ∈ region ((g : ℤ) * D) A B a₁ a₂ b₁ b₂ c₁ c₂ ↔
      M ∈ region D A (B / (g : ℝ)) a₁ a₂ b₁ b₂ c₁ c₂ := by
  have hg' : 0 < (g : ℝ) := by exact_mod_cast hg
  have hg'' : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [region_iff, region_iff, determinant_scaleBottom]
  simp only [scaleBottom, swapRows, scaleTop, Prod.swap, Int.cast_mul, Int.cast_natCast,
    mul_right_inj' hg'']
  have h₁ : B * b₁ ≤ (g : ℝ) * (M.2.1 : ℝ) ↔
      (B / (g : ℝ)) * b₁ ≤ (M.2.1 : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hg', mul_comm (M.2.1 : ℝ)]
  have h₂ : (g : ℝ) * (M.2.1 : ℝ) ≤ B * b₂ ↔
      (M.2.1 : ℝ) ≤ (B / (g : ℝ)) * b₂ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hg', mul_comm]
  rw [h₁, h₂]

end ChowlaFiber

open Finset

namespace ChowlaFiber

theorem shear_mem_rectMatrices_iff {D : ℤ} {X : Finset ℕ} {L R : ℕ → ℝ} {l h : ℝ}
    (k : ℤ) (M : MatrixPoint) :
    shear k M ∈ rectMatrices D X (fun u => L u + (k : ℝ) * u) (fun u => R u + (k : ℝ) * u) l h ↔
      M ∈ rectMatrices D X L R l h := by
  rcases M with ⟨⟨x, c⟩, y, d⟩
  have hdet := determinant_shear k ((x, c), (y, d))
  simp only [shear] at hdet
  simp only [shear, rectMatrices, mem_matrixPoints, hdet]
  by_cases hx : x ∈ X.map Nat.castEmbedding
  · obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    simp only [Nat.castEmbedding_apply, Int.toNat_natCast, mem_integerWindow, Int.cast_add,
      Int.cast_mul, Int.cast_natCast]
    simp only [add_le_add_iff_right]
  · simp only [hx, false_and]

def shearResidues {S : ℕ} (k : ℤ) (r : (ZMod S × ZMod S) × (ZMod S × ZMod S)) :
    (ZMod S × ZMod S) × (ZMod S × ZMod S) :=
  ((r.1.1, r.1.2 + (k : ZMod S) * r.1.1), (r.2.1, r.2.2 + (k : ZMod S) * r.2.1))

theorem entryResidues_shear (S : ℕ) (k : ℤ) (M : MatrixPoint) :
    entryResidues S (shear k M) = shearResidues k (entryResidues S M) := by
  simp [entryResidues, shear, shearResidues]

theorem shearResidues_cancel {S : ℕ} (k : ℤ) (r : (ZMod S × ZMod S) × (ZMod S × ZMod S)) :
    shearResidues (-k) (shearResidues k r) = r := by
  rcases r with ⟨⟨u, c⟩, v, d⟩
  simp [shearResidues]

theorem entryResidues_unshear_iff {S : ℕ} (k : ℤ) (M : MatrixPoint)
    (r : (ZMod S × ZMod S) × (ZMod S × ZMod S)) :
    entryResidues S (shear (-k) M) = r ↔ entryResidues S M = shearResidues k r := by
  rw [entryResidues_shear]
  constructor
  · intro h
    have hc := congrArg (shearResidues (S := S) k) h
    simpa only [show ∀ r : (ZMod S × ZMod S) × (ZMod S × ZMod S),
        shearResidues k (shearResidues (-k) r) = r from
      fun r => by simpa only [neg_neg] using shearResidues_cancel (-k) r] using hc
  · intro h
    rw [h, shearResidues_cancel]

theorem rect_card_shear_coprime_residue {D : ℤ} (X : Finset ℕ) (L R : ℕ → ℝ) (l h : ℝ)
    (k : ℤ) {S : ℕ} (r : (ZMod S × ZMod S) × (ZMod S × ZMod S)) :
    (by
      classical
      exact ((rectMatrices D X L R l h).filter (fun M =>
        IsCoprime M.1.1 M.1.2 ∧ entryResidues S M = r)).card) =
    (by
      classical
      exact ((rectMatrices D X (fun u => L u + (k : ℝ) * u) (fun u => R u + (k : ℝ) * u) l h).filter
        (fun M => IsCoprime M.1.1 M.1.2 ∧ entryResidues S M = shearResidues k r)).card) := by
  classical
  have hInv (M : MatrixPoint) : shear k (shear (-k) M) = M := by
    simpa only [neg_neg] using shear_cancel (-k) M
  refine card_bij' (fun M _ => shear k M) (fun M _ => shear (-k) M) ?_ ?_ ?_ ?_
  · intro M hM
    obtain ⟨hW, hCop, hr⟩ := mem_filter.mp hM
    exact mem_filter.mpr ⟨(shear_mem_rectMatrices_iff k M).mpr hW,
      (isCoprime_shear k M).mpr hCop, by rw [entryResidues_shear, hr]⟩
  · intro M hM
    obtain ⟨hW, hCop, hr⟩ := mem_filter.mp hM
    refine mem_filter.mpr ⟨(shear_mem_rectMatrices_iff k (shear (-k) M)).mp ?_,
      (isCoprime_shear (-k) M).mpr hCop, (entryResidues_unshear_iff k M r).mpr hr⟩
    simpa only [hInv] using hW
  · intro M _
    exact shear_cancel k M
  · intro M _
    exact hInv M

end ChowlaFiber

open Finset

namespace ChowlaFiber

theorem det_shearResidues {s : ℕ} (k : ℤ) (r : (ZMod s × ZMod s) × (ZMod s × ZMod s)) :
    ChowlaHadicResidues.det (shearResidues k r) = ChowlaHadicResidues.det r := by
  simp only [shearResidues, ChowlaHadicResidues.det]
  ring

theorem class_rect_estimate_of_unit {C : ℝ}
    (hEstimate : ∀ (s : ℕ) [NeZero s] (D : ℤ)
      (r : (ZMod s × ZMod s) × (ZMod s × ZMod s))
      (U V a b Lw l h : ℝ) (L R : ℕ → ℝ), D ≠ 0 →
      1 ≤ U → U ≤ V → 1 ≤ a → a ≤ b → b ≤ 16 → 0 ≤ Lw → Lw ≤ 2 →
      max 0 (h - l) ≤ 16 * V →
      IsUnit r.1.2 → ChowlaHadicResidues.det r = (D : ZMod s) →
      (∀ u ∈ ChowlaMobius.natBox (U*a) (U*b), max 0 (R u - L u) = Lw * u) →
      |((classRect D s r (ChowlaMobius.natBox (U * a) (U * b)) L R l h).card : ℝ) -
        Lw * (max 0 (h - l) / (s : ℝ)^2) * ((U*b - U*a) / s) * eulerConstant s| ≤
      C * (s : ℝ)^((3 : ℝ)/2 + 1/100) * V * U^((1 : ℝ)/2 + 1/100) *
        D.natAbs.divisors.card) :
    ∀ (s : ℕ) [NeZero s] (D : ℤ)
      (r : (ZMod s × ZMod s) × (ZMod s × ZMod s))
      (U V a b Lw l h : ℝ) (L R : ℕ → ℝ), D ≠ 0 →
      1 ≤ U → U ≤ V → 1 ≤ a → a ≤ b → b ≤ 16 → 0 ≤ Lw → Lw ≤ 2 →
      max 0 (h - l) ≤ 16 * V →
      Squarefree s → s.Coprime D.natAbs → ChowlaHadicResidues.det r = (D : ZMod s) →
      (∀ u ∈ ChowlaMobius.natBox (U*a) (U*b), max 0 (R u - L u) = Lw * u) →
      |((classRect D s r (ChowlaMobius.natBox (U * a) (U * b)) L R l h).card : ℝ) -
        Lw * (max 0 (h - l) / (s : ℝ)^2) * ((U*b - U*a) / s) * eulerConstant s| ≤
      C * (s : ℝ)^((3 : ℝ)/2 + 1/100) * V * U^((1 : ℝ)/2 + 1/100) *
        D.natAbs.divisors.card := by
  intro s hs D r U V a b W l h L R hD hU hUV ha hab hb hW hW₂ hlong hSq hDS hdet hwidth
  have huDet : IsUnit (ChowlaHadicResidues.det r) := by
    rw [hdet, ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact hDS
  obtain ⟨k, _, hk⟩ := ChowlaHadicResidues.exists_shear_unit hSq r huDet
  let K : ℤ := k
  let L' (u : ℕ) : ℝ := L u + (K : ℝ) * u
  let R' (u : ℕ) : ℝ := R u + (K : ℝ) * u
  let r' := shearResidues K r
  have hru : IsUnit r'.1.2 := by simpa [r', shearResidues, K] using hk
  have hrD : ChowlaHadicResidues.det r' = (D : ZMod s) := (det_shearResidues K r).trans hdet
  have hwidth' (u : ℕ) (hu : u ∈ ChowlaMobius.natBox (U*a) (U*b)) :
      max 0 (R' u - L' u) = W * u := by
    have he : R' u - L' u = R u - L u := by dsimp only [L', R']; ring
    rw [he, hwidth u hu]
  have hcard : (classRect D s r (ChowlaMobius.natBox (U*a) (U*b)) L R l h).card =
      (classRect D s r' (ChowlaMobius.natBox (U*a) (U*b)) L' R' l h).card :=
    rect_card_shear_coprime_residue (D := D) _ L R l h K r
  rw [hcard]
  exact hEstimate s D r' U V a b W l h L' R' hD hU hUV ha hab hb hW hW₂ hlong hru hrD hwidth'

end ChowlaFiber

open Finset

namespace ChowlaFiber

theorem line_condition_card_estimate {S : ℕ} [NeZero S] (hS : Squarefree S)
    {D : ℤ} (hSD : S.Coprime D.natAbs) (F : Finset MatrixPoint)
    (ap bp : ℕ → ℤ) (hline : ∀ p ∈ S.primeFactors, ¬ ((p : ℤ) ∣ ap p ∧ (p : ℤ) ∣ bp p))
    (hD : ∀ M ∈ F, determinant M = D) (w E : ℝ) (hE : 0 ≤ E)
    (hClass : ∀ r ∈ ChowlaHadicResidues.classes S D ap bp,
      |((ChowlaHadicResidues.residueFilter F id r).card : ℝ) -
        w * eulerConstant S / (S : ℝ)^3| ≤ E) :
    (by
      classical
      exact |((F.filter (lineCondition S ap bp)).card : ℝ) -
          (6 / Real.pi ^ 2) * w * (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1))| ≤
        (S : ℝ)^2 * E) := by
  classical
  have hF : F.filter (lineCondition S ap bp) = ChowlaHadicResidues.lineFilter F id S ap bp := by
    ext M
    simp [lineCondition, ChowlaHadicResidues.lineFilter, ChowlaHadicResidues.row]
  have hcount : (F.filter (lineCondition S ap bp)).card =
      ∑ r ∈ ChowlaHadicResidues.classes S D ap bp, (ChowlaHadicResidues.residueFilter F id r).card := by
    rw [hF]
    exact ChowlaHadicResidues.lineFilter_card_eq_sum_classes F id ap bp hD
  have hmain : (∑ _ ∈ ChowlaHadicResidues.classes S D ap bp, w * eulerConstant S / (S : ℝ)^3) =
      (6 / Real.pi ^ 2) * w * (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) := by
    rw [sum_const, nsmul_eq_mul, eulerConstant, prod_inv_distrib,
      ← ChowlaHadicResidues.classes_density hS D hSD ap bp hline]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hcount, Nat.cast_sum, ← hmain, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ ChowlaHadicResidues.classes S D ap bp, E := sum_le_sum hClass
    _ = ((ChowlaHadicResidues.classes S D ap bp).card : ℝ) * E := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hE
      exact_mod_cast ChowlaHadicResidues.classes_card_le hS D hSD ap bp hline

theorem eulerConstant_le_modulus (S : ℕ) [NeZero S] : eulerConstant S ≤ (S : ℝ) := by
  have hπ : (6 : ℝ) / Real.pi ^ 2 ≤ 1 := by
    apply (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
    nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
  have hInv p (hp : p ∈ S.primeFactors) : ((p : ℝ)^2)⁻¹ ≤ (1 : ℝ) / 4 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp4 : (4 : ℝ) ≤ (p : ℝ)^2 := by nlinarith [sq_nonneg ((p : ℝ) - 2)]
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp4
  have hpos p (hp : p ∈ S.primeFactors) : 0 < 1 - ((p : ℝ)^2)⁻¹ := by
    linarith [hInv p hp]
  unfold eulerConstant
  calc
    _ ≤ ∏ p ∈ S.primeFactors, (1 - ((p : ℝ)^2)⁻¹)⁻¹ :=
      mul_le_of_le_one_left (prod_nonneg fun p hp => inv_nonneg.mpr (hpos p hp).le) hπ
    _ ≤ ∏ p ∈ S.primeFactors, (p : ℝ) := by
      apply prod_le_prod₀ (fun p hp => inv_nonneg.mpr (hpos p hp).le)
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hi : (3 : ℝ) / 4 ≤ 1 - ((p : ℝ)^2)⁻¹ := by linarith [hInv p hp]
      have hm := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg p)
      rw [← one_div (1 - ((p : ℝ)^2)⁻¹), div_le_iff₀ (hpos p hp)]
      linarith only [hm, hp2]
    _ ≤ (S : ℝ) := by
      rw [← Nat.cast_prod, Nat.cast_le]
      exact Nat.le_of_dvd (NeZero.pos S) (Nat.prod_primeFactors_dvd S)

end ChowlaFiber

namespace ChowlaFiberFourier

open Finset

private theorem positive_integer_card (w : ℝ) (hw : 0 ≤ w) :
    ((Icc (1 : ℤ) ⌊w⌋).card : ℝ) ≤ w := by
  have hl : (1 : ℤ) ≤ ⌊w⌋ + 1 := by linarith [Int.floor_nonneg.mpr hw]
  have he : ((Icc (1 : ℤ) ⌊w⌋).card : ℤ) = ⌊w⌋ := by
    rw [Int.card_Icc_of_le 1 ⌊w⌋ hl]
    ring
  calc
    _ = (⌊w⌋ : ℝ) := by exact_mod_cast he
    _ ≤ _ := Int.floor_le w

theorem tiny_scale_count {α : Type*} (F : Finset α) (u c v : α → ℤ)
    (U V : ℝ) (hU : 0 < U) (hU' : U < 1) (hV : 0 ≤ V)
    (hu : ∀ a ∈ F, 0 < u a ∧ (u a : ℝ) ≤ 16 * U)
    (hv : ∀ a ∈ F, 0 < v a ∧ (v a : ℝ) ≤ 16 * V)
    (hc : ∀ a ∈ F, -(u a : ℝ) ≤ (c a : ℝ) ∧ (c a : ℝ) ≤ 2 * (u a : ℝ))
    (hi : (F : Set α).InjOn (fun a => (u a, c a, v a))) :
    (F.card : ℝ) ≤ (16 * 49 * 16) * U * V := by
  let X := Icc (1 : ℤ) ⌊16 * U⌋
  let Y := Icc (-16 : ℤ) 32
  let Z := Icc (1 : ℤ) ⌊16 * V⌋
  have hcount : F.card ≤ (X ×ˢ (Y ×ˢ Z)).card := by
    refine card_le_card_of_injOn (fun a => (u a, c a, v a)) ?_ hi
    intro a ha
    change a ∈ F at ha
    obtain ⟨hu0, huu⟩ := hu a ha
    obtain ⟨hv0, hvv⟩ := hv a ha
    obtain ⟨hcl, hcr⟩ := hc a ha
    have hub : (u a : ℝ) ≤ 16 := by linarith
    have hXa : u a ∈ X := mem_Icc.mpr ⟨by omega, Int.le_floor.mpr huu⟩
    have hZa : v a ∈ Z := mem_Icc.mpr ⟨by omega, Int.le_floor.mpr hvv⟩
    have hYa : c a ∈ Y := mem_Icc.mpr ⟨
      by exact_mod_cast (show (-16 : ℝ) ≤ (c a : ℝ) by linarith),
      by exact_mod_cast (show (c a : ℝ) ≤ 32 by linarith)⟩
    change (u a, c a, v a) ∈ X ×ˢ (Y ×ˢ Z)
    exact mem_product.mpr ⟨hXa, mem_product.mpr ⟨hYa, hZa⟩⟩
  have hx : (X.card : ℝ) ≤ 16 * U := positive_integer_card _ (by positivity)
  have hz : (Z.card : ℝ) ≤ 16 * V := positive_integer_card _ (by positivity)
  have hy : (Y.card : ℝ) = 49 := by norm_num [Y, Int.card_Icc]
  rw [card_product, card_product] at hcount
  calc
    _ ≤ (X.card : ℝ) * ((Y.card : ℝ) * (Z.card : ℝ)) := by exact_mod_cast hcount
    _ ≤ (16 * U) * (49 * (16 * V)) := by rw [hy]; gcongr
    _ = _ := by ring

end ChowlaFiberFourier

open Finset

namespace ChowlaFiber

noncomputable def classRegion (D : ℤ) (A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (s : ℕ)
    (r : (ZMod s × ZMod s) × (ZMod s × ZMod s)) (top : Bool) : Finset MatrixPoint := by
  classical
  exact (region D A B a₁ a₂ b₁ b₂ c₁ c₂).filter (fun M =>
    (if top then IsCoprime M.1.1 M.1.2 else IsCoprime M.2.1 M.2.2) ∧ entryResidues s M = r)

theorem classRegion_card_tiny (D : ℤ) (A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (s : ℕ)
    (r : (ZMod s × ZMod s) × (ZMod s × ZMod s)) (top : Bool)
    (hD : D < 0) (hDAB : (D.natAbs : ℝ) ≤ A * B) (hA : 0 < A) (hB : 0 < B)
    (hmin : min A B < 1) (ha₁ : 1 ≤ a₁) (ha₂ : a₂ ≤ 16) (hb₁ : 1 ≤ b₁) (hb₂ : b₂ ≤ 16)
    (hc₁ : 0 ≤ c₁) (hc₂ : c₂ ≤ 1) :
    ((classRegion D A B a₁ a₂ b₁ b₂ c₁ c₂ s r top).card : ℝ) ≤ (16 * 49 * 16) * A * B := by
  classical
  let F := classRegion D A B a₁ a₂ b₁ b₂ c₁ c₂ s r top
  have hdata (M : MatrixPoint) (hm : M ∈ F) : A ≤ (M.1.1 : ℝ) ∧ (M.1.1 : ℝ) ≤ 16 * A ∧
      B ≤ (M.2.1 : ℝ) ∧ (M.2.1 : ℝ) ≤ 16 * B ∧ 0 ≤ (M.1.2 : ℝ) ∧
      (M.1.2 : ℝ) ≤ (M.1.1 : ℝ) ∧ determinant M = D := by
    have hm' : M ∈ region D A B a₁ a₂ b₁ b₂ c₁ c₂ := by
      exact (mem_filter.mp (show M ∈ (region D A B a₁ a₂ b₁ b₂ c₁ c₂).filter _ from hm)).1
    obtain ⟨hxl, hxu, hyl, hyu, _, hcl, hcu, hd⟩ := region_iff.mp hm'
    have hx : A ≤ (M.1.1 : ℝ) := (show A ≤ A * a₁ by nlinarith).trans hxl
    have hy : B ≤ (M.2.1 : ℝ) := (show B ≤ B * b₁ by nlinarith).trans hyl
    have hxpos := hA.trans_le hx
    exact ⟨hx, hxu.trans (by nlinarith), hy, hyu.trans (by nlinarith),
      (mul_nonneg hc₁ hxpos.le).trans hcl, hcu.trans (by nlinarith), hd⟩
  have hxpos (M : MatrixPoint) (hM : M ∈ F) : 0 < M.1.1 := by
    exact_mod_cast hA.trans_le (hdata M hM).1
  have hypos (M : MatrixPoint) (hM : M ∈ F) : 0 < M.2.1 := by
    exact_mod_cast hB.trans_le (hdata M hM).2.2.1
  have hxbound (M : MatrixPoint) (hM : M ∈ F) : 0 < M.1.1 ∧ (M.1.1 : ℝ) ≤ 16 * A :=
    ⟨hxpos M hM, (hdata M hM).2.1⟩
  have hybound (M : MatrixPoint) (hM : M ∈ F) : 0 < M.2.1 ∧ (M.2.1 : ℝ) ≤ 16 * B :=
    ⟨hypos M hM, (hdata M hM).2.2.2.1⟩
  have hDdet (M : MatrixPoint) (hM : M ∈ F) : determinant M = D :=
    (hdata M hM).2.2.2.2.2.2
  by_cases hAB : A ≤ B
  · have hcomp (M : MatrixPoint) (hM : M ∈ F) :
        -(M.1.1 : ℝ) ≤ (M.1.2 : ℝ) ∧ (M.1.2 : ℝ) ≤ 2 * (M.1.1 : ℝ) := by
      obtain ⟨hx, _, _, _, hc0, hcx, _⟩ := hdata M hM
      constructor <;> linarith
    have hinj : (F : Set MatrixPoint).InjOn (fun M => (M.1.1, M.1.2, M.2.1)) := by
      rintro ⟨⟨x, c⟩, y, d⟩ hM ⟨⟨x', c'⟩, y', d'⟩ hN he
      change (x, c, y) = (x', c', y') at he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      have hd := shortRow_unique (hxpos ((x, c), y, d) hM).ne'
        (hDdet ((x, c), y, d) hM) (hDdet ((x, c), y, d') hN)
      cases hd
      rfl
    exact ChowlaFiberFourier.tiny_scale_count F (fun M => M.1.1) (fun M => M.1.2) (fun M => M.2.1)
      A B hA (by simpa [min_eq_left hAB] using hmin) hB.le hxbound hybound hcomp hinj
  · have hBA : B ≤ A := le_of_lt (lt_of_not_ge hAB)
    have hD' : (D : ℝ) < 0 := by exact_mod_cast hD
    have hDnat : (D.natAbs : ℝ) = -(D : ℝ) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using
        congrArg (fun z : ℤ => (z : ℝ)) (Int.ofNat_natAbs_of_nonpos hD.le)
    have hcomp (M : MatrixPoint) (hM : M ∈ F) :
        -(M.2.1 : ℝ) ≤ (M.2.2 : ℝ) ∧ (M.2.2 : ℝ) ≤ 2 * (M.2.1 : ℝ) := by
      obtain ⟨hx, _, hy, _, hc0, hcx, hd⟩ := hdata M hM
      have hx0 := hA.trans_le hx
      have hy0 := hB.trans_le hy
      have hxy : A * B ≤ (M.1.1 : ℝ) * (M.2.1 : ℝ) :=
        mul_le_mul hx hy hB.le hx0.le
      have hcy0 : 0 ≤ (M.1.2 : ℝ) * (M.2.1 : ℝ) := mul_nonneg hc0 hy0.le
      have hcyx : (M.1.2 : ℝ) * (M.2.1 : ℝ) ≤ (M.1.1 : ℝ) * (M.2.1 : ℝ) :=
        mul_le_mul_of_nonneg_right hcx hy0.le
      have hdet : (M.1.1 : ℝ) * (M.2.2 : ℝ) - (M.1.2 : ℝ) * (M.2.1 : ℝ) = (D : ℝ) := by
        change M.1.1 * M.2.2 - M.1.2 * M.2.1 = D at hd
        exact_mod_cast hd
      constructor
      · apply (mul_le_mul_iff_left₀ hx0).mp
        nlinarith only [hxy, hcy0, hdet, hDnat, hDAB]
      · apply (mul_le_mul_iff_left₀ hx0).mp
        nlinarith only [hcyx, hdet, hD', mul_nonneg hx0.le hy0.le]
    have hinj : (F : Set MatrixPoint).InjOn (fun M => (M.2.1, M.2.2, M.1.1)) := by
      rintro ⟨⟨x, c⟩, y, d⟩ hM ⟨⟨x', c'⟩, y', d'⟩ hN he
      change (y, d, x) = (y', d', x') at he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      have hM' := hDdet ((x, c), y, d) hM
      have hN' := hDdet ((x, c'), y, d) hN
      change x * d - c * y = D at hM'
      change x * d - c' * y = D at hN'
      have hc := shortRow_unique (D := -D) (u := y) (v := x) (c := d) (d₁ := c) (d₂ := c')
        (hypos ((x, c), y, d) hM).ne' (by linear_combination -hM') (by linear_combination -hN')
      cases hc
      rfl
    have h := ChowlaFiberFourier.tiny_scale_count F (fun M => M.2.1) (fun M => M.2.2) (fun M => M.1.1)
      B A hB (by simpa [min_eq_right hBA] using hmin) hA.le hybound hxbound hcomp hinj
    exact h.trans_eq (by ring)

theorem classRegion_tiny_error (D : ℤ) (A B a₁ a₂ b₁ b₂ c₁ c₂ K : ℝ) (s : ℕ)
    (r : (ZMod s × ZMod s) × (ZMod s × ZMod s)) (top : Bool)
    (hD : D < 0) (hDAB : (D.natAbs : ℝ) ≤ A * B) (hA : 0 < A) (hB : 0 < B)
    (hmin : min A B < 1) (hs : 1 ≤ s) (hK : 0 ≤ K) (hKS : K ≤ (s : ℝ))
    (ha₁ : 1 ≤ a₁) (haa : a₁ ≤ a₂) (ha₂ : a₂ ≤ 16) (hb₁ : 1 ≤ b₁) (hbb : b₁ ≤ b₂)
    (hb₂ : b₂ ≤ 16) (hc₁ : 0 ≤ c₁) (hcc : c₁ ≤ c₂) (hc₂ : c₂ ≤ 1) :
    |((classRegion D A B a₁ a₂ b₁ b₂ c₁ c₂ s r top).card : ℝ) -
      A * B * (a₂ - a₁) * (b₂ - b₁) * (c₂ - c₁) * K / (s : ℝ) ^ 3| ≤
        12800 * (s : ℝ) ^ 2 * A * B * (min A B) ^ (-1 / 8 : ℝ) * (D.natAbs.divisors.card : ℝ) := by
  let N : ℝ := (classRegion D A B a₁ a₂ b₁ b₂ c₁ c₂ s r top).card
  let P : ℝ := A * B * (a₂ - a₁) * (b₂ - b₁) * (c₂ - c₁) * K / (s : ℝ) ^ 3
  change |N - P| ≤ _
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsP : 0 < (s : ℝ) := by linarith
  have haW : a₂ - a₁ ≤ 16 := by linarith
  have hbW : b₂ - b₁ ≤ 16 := by linarith
  have hcW : c₂ - c₁ ≤ 1 := by linarith
  have hsP' : (s : ℝ) ≤ (s : ℝ) ^ 3 := by
    calc
      _ = (s : ℝ) * 1 := by ring
      _ ≤ (s : ℝ) * ((s : ℝ) * s) :=
        mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hsR hsR) hsP.le
      _ = _ := by ring
  have hq : K / (s : ℝ) ^ 3 ≤ 1 := (div_le_one (by positivity)).mpr (hKS.trans hsP')
  have hN : N ≤ (16 * 49 * 16) * A * B :=
    classRegion_card_tiny D A B a₁ a₂ b₁ b₂ c₁ c₂ s r top hD hDAB hA hB hmin ha₁ ha₂ hb₁ hb₂ hc₁ hc₂
  have hP : P ≤ 256 * A * B := by
    calc
      _ = A * B * (a₂ - a₁) * (b₂ - b₁) * (c₂ - c₁) * (K / (s : ℝ) ^ 3) := by
        dsimp [P]
        ring
      _ ≤ A * B * 16 * 16 * 1 * 1 := by gcongr
      _ = _ := by ring
  have hdivD : (1 : ℝ) ≤ (D.natAbs.divisors.card : ℝ) := by
    have hDne : D.natAbs ≠ 0 := by omega
    exact_mod_cast (one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hDne⟩ : 1 ≤ D.natAbs.divisors.card)
  have hscale : 1 ≤ (min A B) ^ (-1 / 8 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (lt_min hA hB) hmin.le (by norm_num)
  have hsQ : (1 : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
  calc
    _ ≤ |N| + |P| := abs_sub _ _
    _ = N + P := by rw [abs_of_nonneg (by dsimp [N]; positivity), abs_of_nonneg (by dsimp [P]; positivity)]
    _ ≤ 12800 * A * B := by linarith
    _ = 12800 * 1 * A * B * 1 * 1 := by ring
    _ ≤ _ := by gcongr

end ChowlaFiber

/- After swapping the rows, the completion interval is translated by the normalized determinant. -/

open Finset ChowlaHadicGrid

namespace ChowlaFiber

theorem rect_iff {D : ℤ} {U b₁ b₂ l h : ℝ} {L R : ℕ → ℝ}
    (hU : 0 < U) (hb₁ : 1 ≤ b₁) (hb : b₁ ≤ b₂) (M : MatrixPoint) :
    M ∈ rectMatrices D (ChowlaMobius.natBox (U*b₁) (U*b₂)) L R l h ↔
    U*b₁ ≤ (M.1.1 : ℝ) ∧ (M.1.1 : ℝ) ≤ U*b₂ ∧
      l ≤ (M.2.1 : ℝ) ∧ (M.2.1 : ℝ) ≤ h ∧
      L M.1.1.toNat ≤ (M.1.2 : ℝ) ∧ (M.1.2 : ℝ) ≤ R M.1.1.toNat ∧ determinant M = D := by
  rcases M with ⟨⟨u, c⟩, v, d⟩
  have hp := mul_pos hU (show 0 < b₁ by linarith)
  have hp' := hp.trans_le (mul_le_mul_of_nonneg_left hb hU.le)
  simp only [rectMatrices, mem_matrixPoints, mem_integerWindow]
  constructor
  · rintro ⟨hu, hv, _, hc, hd⟩
    obtain ⟨n, hn, rfl⟩ := mem_map.mp hu
    obtain ⟨h₁,h₂⟩ := (ChowlaMobius.mem_natBox hp'.le).mp hn
    exact ⟨by simpa using h₁, by simpa using h₂, hv.1, hv.2, hc.1, hc.2, hd⟩
  · rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆,hd⟩
    have huR : 0 < (u : ℝ) := hp.trans_le h₁
    have hu : 0 ≤ u := by exact_mod_cast huR.le
    have hn : ((u.toNat : ℕ) : ℝ) = (u : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hu
    refine ⟨mem_map.mpr ⟨u.toNat, (ChowlaMobius.mem_natBox hp'.le).mpr
      (by rw [hn]; exact ⟨h₁,h₂⟩), Int.toNat_of_nonneg hu⟩, ⟨h₃,h₄⟩, ?_, ⟨h₅,h₆⟩, hd⟩
    exact_mod_cast huR.ne'

theorem normalized_swap_ratio {D : ℤ} {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    {M : MatrixPoint} (hu : 0 < (M.1.1 : ℝ)) (hv : 0 < (M.2.1 : ℝ))
    (hd : determinant M = D) :
    (M.2.2 : ℝ) / (M.2.1 : ℝ) =
      (M.1.2 : ℝ) / (M.1.1 : ℝ) +
      shift ((D : ℝ) / (V * U)) ((M.2.1 : ℝ) / V) ((M.1.1 : ℝ) / U) := by
  rw [swap_ratio (by exact_mod_cast hu.ne') (by exact_mod_cast hv.ne') hd]
  unfold shift
  field_simp

theorem normalized_shift_bounds {K x y : ℝ} (hK₀ : 0 ≤ K) (hK₁ : K ≤ 1)
    (hx : 1 ≤ x) (hy : 1 ≤ y) : 0 ≤ shift K x y ∧ shift K x y ≤ 1 := by
  have hp : 1 ≤ x * y := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have hp' : 0 < x * y := by linarith
  exact ⟨div_nonneg hK₀ hp'.le, (div_le_one hp').mpr (hK₁.trans hp)⟩

noncomputable def swapAmbient (D : ℤ) (U V a₁ a₂ b₁ b₂ : ℝ) : Finset MatrixPoint :=
  rectMatrices D (ChowlaMobius.natBox (U*b₁) (U*b₂)) (fun n => -2 * (n : ℝ))
    (fun n => 2 * (n : ℝ)) (V*a₁) (V*a₂)

theorem swapAmbient_iff {D : ℤ} {U V a₁ a₂ b₁ b₂ : ℝ}
    (hU : 0 < U) (hb₁ : 1 ≤ b₁) (hb : b₁ ≤ b₂) (M : MatrixPoint) :
    M ∈ swapAmbient D U V a₁ a₂ b₁ b₂ ↔
    U*b₁ ≤ (M.1.1 : ℝ) ∧ (M.1.1 : ℝ) ≤ U*b₂ ∧
      V*a₁ ≤ (M.2.1 : ℝ) ∧ (M.2.1 : ℝ) ≤ V*a₂ ∧
      -2 * (M.1.1 : ℝ) ≤ (M.1.2 : ℝ) ∧ (M.1.2 : ℝ) ≤ 2 * (M.1.1 : ℝ) ∧
      determinant M = D := by
  rw [swapAmbient, rect_iff hU hb₁ hb]
  have h (hu : U*b₁ ≤ (M.1.1 : ℝ)) : ((M.1.1.toNat : ℕ) : ℝ) = (M.1.1 : ℝ) := by
    have hp := (mul_pos hU (show 0 < b₁ by linarith)).le.trans hu
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ M.1.1 by exact_mod_cast hp)
  constructor <;> rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆,hd⟩
  · rw [h h₁] at h₅ h₆
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,hd⟩
  · rw [h h₁]
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,hd⟩

theorem card_swapped_window {D : ℤ} {U V a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (hU : 0 < U) (hV : 0 < V) (ha₁ : 1 ≤ a₁) (hb₁ : 1 ≤ b₁) (hb : b₁ ≤ b₂)
    (hc₁ : 0 ≤ c₁) (hc₂ : c₂ ≤ 1) (hK₀ : 0 ≤ (D : ℝ)/(V*U))
    (hK₁ : (D : ℝ)/(V*U) ≤ 1) (s : ℕ) (r : (ZMod s × ZMod s) × (ZMod s × ZMod s)) :
    (classRegion (-D) V U a₁ a₂ b₁ b₂ c₁ c₂ s r false).card =
      (windowFilter (swapAmbient D U V a₁ a₂ b₁ b₂)
        (fun M => (M.2.1 : ℝ)/V)
        (fun M => (IsCoprime M.1.1 M.1.2 ∧ entryResidues s M = r.swap) ∧
          c₁ ≤ (M.1.2 : ℝ)/(M.1.1 : ℝ) + shift ((D : ℝ)/(V*U)) ((M.2.1 : ℝ)/V) ((M.1.1 : ℝ)/U) ∧
          (M.1.2 : ℝ)/(M.1.1 : ℝ) + shift ((D : ℝ)/(V*U)) ((M.2.1 : ℝ)/V) ((M.1.1 : ℝ)/U) ≤ c₂)
        a₁ a₂).card := by
  classical
  have hm (M : MatrixPoint) :
      swapRows M ∈ classRegion (-D) V U a₁ a₂ b₁ b₂ c₁ c₂ s r false ↔
        M ∈ windowFilter (swapAmbient D U V a₁ a₂ b₁ b₂)
          (fun Q => (Q.2.1 : ℝ)/V)
          (fun Q => (IsCoprime Q.1.1 Q.1.2 ∧ entryResidues s Q = r.swap) ∧
            c₁ ≤ (Q.1.2 : ℝ)/(Q.1.1 : ℝ) + shift ((D : ℝ)/(V*U)) ((Q.2.1 : ℝ)/V) ((Q.1.1 : ℝ)/U) ∧
            (Q.1.2 : ℝ)/(Q.1.1 : ℝ) + shift ((D : ℝ)/(V*U)) ((Q.2.1 : ℝ)/V) ((Q.1.1 : ℝ)/U) ≤ c₂)
          a₁ a₂ := by
    have hr : entryResidues s (swapRows M) = r ↔ entryResidues s M = r.swap := by
      change (entryResidues s M).swap = r ↔ _
      exact ⟨fun h => by simpa using congrArg Prod.swap h, fun h => by simp [h]⟩
    simp only [classRegion, windowFilter, mem_filter, region_iff, swapAmbient_iff hU hb₁ hb,
      determinant_swapRows, neg_inj, Bool.false_eq_true, if_false, hr]
    simp only [swapRows, Prod.swap]
    have hp (hu : U*b₁ ≤ (M.1.1 : ℝ)) (hv : V*a₁ ≤ (M.2.1 : ℝ)) :
        0 < (M.1.1 : ℝ) ∧ 0 < (M.2.1 : ℝ) ∧
          1 ≤ (M.1.1 : ℝ) / U ∧ 1 ≤ (M.2.1 : ℝ) / V := by
      exact ⟨(mul_pos hU (by linarith)).trans_le hu, (mul_pos hV (by linarith)).trans_le hv,
        (le_div_iff₀ hU).mpr (by nlinarith [mul_nonneg hU.le (sub_nonneg.mpr hb₁)]),
        (le_div_iff₀ hV).mpr (by nlinarith [mul_nonneg hV.le (sub_nonneg.mpr ha₁)])⟩
    constructor
    · rintro ⟨⟨hx₁,hx₂,hy₁,hy₂,_,hcL,hcR,hD⟩, hc, hres⟩
      obtain ⟨hu,hv,hy,hx⟩ := hp hy₁ hx₁
      have he := normalized_swap_ratio hU hV hu hv hD
      have hl := (le_div_iff₀ hv).mpr hcL
      have hh := (div_le_iff₀ hv).mpr (by simpa only [mul_comm] using hcR)
      rw [he] at hl hh
      obtain ⟨hshift₀,hshift₁⟩ := normalized_shift_bounds hK₀ hK₁ hx hy
      have hlow : -2 ≤ (M.1.2 : ℝ) / (M.1.1 : ℝ) := by linarith
      have hhigh : (M.1.2 : ℝ) / (M.1.1 : ℝ) ≤ 2 := by linarith
      exact ⟨⟨hy₁,hy₂,hx₁,hx₂,(le_div_iff₀ hu).mp hlow,
        by simpa only [mul_comm] using (div_le_iff₀ hu).mp hhigh,hD⟩,
        ⟨⟨hc,hres⟩,hl,hh⟩,(le_div_iff₀ hV).mpr (by simpa only [mul_comm] using hx₁),
        (div_le_iff₀ hV).mpr (by simpa only [mul_comm] using hx₂)⟩
    · rintro ⟨⟨hy₁,hy₂,hx₁,hx₂,_,_,hD⟩,⟨⟨hc,hres⟩,hl,hh⟩,_,_⟩
      obtain ⟨hu,hv,_,_⟩ := hp hy₁ hx₁
      rw [← normalized_swap_ratio hU hV hu hv hD] at hl hh
      exact ⟨⟨hx₁,hx₂,hy₁,hy₂,by exact_mod_cast hv.ne',
        (le_div_iff₀ hv).mp hl, by simpa only [mul_comm] using (div_le_iff₀ hv).mp hh,hD⟩,hc,hres⟩
  symm
  refine card_nbij swapRows (fun M hM => (hm M).mpr hM) ?_ ?_
  · intro M _ Q _ h
    exact Prod.swap_injective h
  · intro M hM
    exact ⟨swapRows M, (hm (swapRows M)).mp (by simpa [swapRows] using hM), Prod.swap_swap M⟩

theorem swap_cell_eq_rect {D : ℤ} {U V a₁ a₂ b₁ b₂ : ℝ} {N j s : ℕ}
    (hU : 0 < U) (hV : 0 < V) (ha : a₁ ≤ a₂) (hb₁ : 1 ≤ b₁) (hb : b₁ ≤ b₂)
    (hj : j ∈ range N) (r : (ZMod s × ZMod s) × (ZMod s × ZMod s))
    (lo hi : ℝ → ℝ)
    (hlo : ∀ y, 1 ≤ y → -2 ≤ lo y) (hhi : ∀ y, 1 ≤ y → hi y ≤ 2) :
    cellFilter (swapAmbient D U V a₁ a₂ b₁ b₂) (fun M => (M.2.1 : ℝ)/V)
      (fun M => (IsCoprime M.1.1 M.1.2 ∧ entryResidues s M = r) ∧
        lo ((M.1.1 : ℝ)/U) ≤ (M.1.2 : ℝ)/(M.1.1 : ℝ) ∧
        (M.1.2 : ℝ)/(M.1.1 : ℝ) ≤ hi ((M.1.1 : ℝ)/U)) a₁ a₂ N j =
    classRect D s r (ChowlaMobius.natBox (U*b₁) (U*b₂))
      (fun n => lo ((n : ℝ)/U) * n) (fun n => hi ((n : ℝ)/U) * n)
      (V * cut a₁ a₂ N j) (cellUpper a₁ a₂ V N j) := by
  classical
  ext M
  simp only [cellFilter, classRect, mem_filter, swapAmbient_iff hU hb₁ hb, rect_iff hU hb₁ hb]
  rw [integer_inCell_iff hV]
  have hr (hu : U*b₁ ≤ (M.1.1 : ℝ)) :
      0 < (M.1.1 : ℝ) ∧ 1 ≤ (M.1.1 : ℝ)/U ∧ ((M.1.1.toNat : ℕ) : ℝ) = (M.1.1 : ℝ) := by
    have hp := (mul_pos hU (show 0 < b₁ by linarith)).trans_le hu
    exact ⟨hp,(le_div_iff₀ hU).mpr (by nlinarith [mul_nonneg hU.le (sub_nonneg.mpr hb₁)]),
      by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ M.1.1 by exact_mod_cast hp.le)⟩
  constructor
  · rintro ⟨⟨h₁,h₂,_,_,_,_,hD⟩,⟨hP,hl,hh⟩,hvl,hvr⟩
    obtain ⟨hu,_,he⟩ := hr h₁
    rw [he]
    exact ⟨⟨h₁,h₂,hvl,hvr,(le_div_iff₀ hu).mp hl,
      by simpa only [mul_comm] using (div_le_iff₀ hu).mp hh,hD⟩,hP⟩
  · rintro ⟨⟨h₁,h₂,hvl,hvr,hl,hh,hD⟩,hP⟩
    obtain ⟨hu,hy,he⟩ := hr h₁
    rw [he] at hl hh
    have hN : 0 < N := (Nat.zero_le j).trans_lt (mem_range.mp hj)
    have hv := (window_iff_exists_cell hN ha).mpr
      ⟨j,hj,(integer_inCell_iff hV M.2.1).mpr ⟨hvl,hvr⟩⟩
    exact ⟨⟨h₁,h₂,by have h := (le_div_iff₀ hV).mp hv.1; linarith only [h, mul_comm V a₁],
      by have h := (div_le_iff₀ hV).mp hv.2; linarith only [h, mul_comm V a₂],
      (mul_le_mul_of_nonneg_right (hlo _ hy) hu.le).trans hl,
      hh.trans (mul_le_mul_of_nonneg_right (hhi _ hy) hu.le),hD⟩,
      ⟨hP,(le_div_iff₀ hu).mpr hl,(div_le_iff₀ hu).mpr (by simpa only [mul_comm] using hh)⟩,hvl,hvr⟩

end ChowlaFiber

open Finset

namespace ChowlaFiber

theorem classRegion_top (D : ℤ) (A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (s : ℕ)
    (r : (ZMod s × ZMod s) × (ZMod s × ZMod s)) (hA : 0 < A)
    (ha₁ : 1 ≤ a₁) (haa : a₁ ≤ a₂) :
    classRegion D A B a₁ a₂ b₁ b₂ c₁ c₂ s r true =
      classRect D s r (ChowlaMobius.natBox (A * a₁) (A * a₂))
        (fun u => c₁ * (u : ℝ)) (fun u => c₂ * (u : ℝ)) (B * b₁) (B * b₂) := by
  classical
  have hL : 0 < A * a₁ := mul_pos hA (by linarith)
  have hR : 0 ≤ A * a₂ := mul_nonneg hA.le (by linarith)
  have hX (x : ℤ) : x ∈ (ChowlaMobius.natBox (A * a₁) (A * a₂)).map Nat.castEmbedding ↔
      A * a₁ ≤ (x : ℝ) ∧ (x : ℝ) ≤ A * a₂ := by
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      simpa using (ChowlaMobius.mem_natBox hR).mp hy
    · intro hx
      have hxn : 0 ≤ x := by exact_mod_cast (hL.trans_le hx.1).le
      refine mem_map.mpr ⟨x.toNat, ?_, Int.toNat_of_nonneg hxn⟩
      apply (ChowlaMobius.mem_natBox hR).mpr
      simpa only [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hxn] using hx
  ext M
  rcases M with ⟨⟨x, c⟩, y, d⟩
  rw [classRegion, classRect, mem_filter, mem_filter]
  apply and_congr _ (by simp)
  rw [region_iff, rectMatrices, mem_matrixPoints, hX, mem_integerWindow, mem_integerWindow]
  dsimp only
  constructor
  · rintro ⟨hx₁, hx₂, hy₁, hy₂, hx0, hc₁, hc₂, hd⟩
    have hx : 0 ≤ x := by exact_mod_cast (hL.trans_le hx₁).le
    refine ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩, hx0, ?_, hd⟩
    simpa only [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hx] using And.intro hc₁ hc₂
  · rintro ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩, hx0, ⟨hc₁, hc₂⟩, hd⟩
    have hx : 0 ≤ x := by exact_mod_cast (hL.trans_le hx₁).le
    refine ⟨hx₁, hx₂, hy₁, hy₂, hx0, ?_, ?_, hd⟩
    · simpa only [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hx] using hc₁
    · simpa only [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hx] using hc₂

end ChowlaFiber

/- Subdivide the long coordinate and bound the change of the translated completion interval. -/

open Finset ChowlaHadicGrid

namespace ChowlaFiber

set_option maxHeartbeats 1000000 in
theorem large_swapped_class_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℤ) (U V a₁ a₂ b₁ b₂ c₁ c₂ : ℝ)
    (s : ℕ) [NeZero s] (r : (ZMod s × ZMod s) × (ZMod s × ZMod s)),
    0 < D → (D : ℝ) ≤ V*U → 1 ≤ U → U ≤ V →
    Squarefree s → s.Coprime D.natAbs → ChowlaHadicResidues.det r = (-D : ℤ) →
    1 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ 16 → 1 ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ 16 →
    0 ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ 1 →
    |((classRegion (-D) V U a₁ a₂ b₁ b₂ c₁ c₂ s r false).card : ℝ) -
      V*U*(a₂-a₁)*(b₂-b₁)*(c₂-c₁)*eulerConstant s/(s : ℝ)^3| ≤
      C * (s : ℝ)^2 * V * U * D.natAbs.divisors.card * U^(-1/8 : ℝ) := by
  classical
  obtain ⟨C, hC, hunit⟩ := unit_class_rect_estimate
  have hrect := class_rect_estimate_of_unit hunit
  refine ⟨34*(C+3375), by positivity, ?_⟩
  intro D U V a₁ a₂ b₁ b₂ c₁ c₂ s hs r hD hDV hU hUV hsq hcop hdet ha₁ ha ha₂ hb₁ hb hb₂ hc₁ hc hc₂
  have hUr : 0 < U := by linarith
  have hVr : 0 < V := hUr.trans_le hUV
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast NeZero.pos s
  have hs₀ : (0 : ℝ) < s := by linarith
  have hsP := Real.one_le_rpow hs₁ (show (0 : ℝ) ≤ 3/2+1/100 by norm_num)
  have hUP := Real.one_le_rpow hU (show (0 : ℝ) ≤ 1/2+1/100 by norm_num)
  have hτ : 1 ≤ (D.natAbs.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr
      ⟨one_dvd _, (Int.natAbs_pos.mpr hD.ne').ne'⟩⟩)
  let K := (D : ℝ)/(V*U)
  have hK₀ : 0 ≤ K := div_nonneg (by exact_mod_cast hD.le) (by positivity)
  have hK₁ : K ≤ 1 := (div_le_one (mul_pos hVr hUr)).mpr hDV
  let N := Nat.ceil (32 * U^(1/8 : ℝ))
  have hN₀ : (32 : ℝ) ≤ N := by
    have h := Real.one_le_rpow hU (show (0 : ℝ) ≤ 1/8 by norm_num)
    have h' := Nat.le_ceil (32 * U^(1/8 : ℝ))
    linarith only [h,h']
  have hNr : (0 : ℝ) < N := by linarith
  have hN : 0 < N := by exact_mod_cast hNr
  let δ := (a₂-a₁)/(N : ℝ)
  have hδ₀ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr ha) hNr.le
  have hδ₁ : δ ≤ 1 := (div_le_one hNr).mpr (by linarith)
  let k := (U*b₂-U*b₁)*eulerConstant s/(s : ℝ)^3
  have hSn : 0 ≤ U*b₂-U*b₁ := sub_nonneg.mpr (mul_le_mul_of_nonneg_left hb hUr.le)
  have hk₀ : 0 ≤ k :=
    div_nonneg (mul_nonneg hSn (eulerConstant_nonneg s)) (pow_nonneg hs₀.le _)
  have hkU : k ≤ 15*U := by
    have he := (eulerConstant_le_modulus s).trans
      (show (s : ℝ) ≤ (s : ℝ)^3 from
        calc
          (s : ℝ) = (s : ℝ) * 1 ^ 2 := by ring
          _ ≤ (s : ℝ) * (s : ℝ)^2 := by gcongr
          _ = _ := by ring)
    calc
      k ≤ U*b₂-U*b₁ := by
        rw [show k = (U*b₂-U*b₁) * (eulerConstant s/(s : ℝ)^3) by dsimp [k]; ring]
        exact mul_le_of_le_one_right hSn ((div_le_one (by positivity)).mpr he)
      _ ≤ 15*U := by nlinarith [mul_nonneg hUr.le (show 0 ≤ 15 - (b₂-b₁) by linarith)]
  let X (M : MatrixPoint) := (M.2.1 : ℝ)/V
  let Y (M : MatrixPoint) := (M.1.1 : ℝ)/U
  let T (M : MatrixPoint) := (M.1.2 : ℝ)/(M.1.1 : ℝ)
  let P (M : MatrixPoint) := IsCoprime M.1.1 M.1.2 ∧ entryResidues s M = r.swap
  let F := swapAmbient D U V a₁ a₂ b₁ b₂
  have hY (M : MatrixPoint) (hM : M ∈ F) : 1 ≤ Y M := by
    have h := (swapAmbient_iff hUr hb₁ hb M).mp hM
    have hbY := (mul_le_mul_of_nonneg_left hb₁ hUr.le).trans h.1
    exact (le_div_iff₀ hUr).mpr (by simpa only [mul_one, one_mul] using hbY)
  let Mid := windowFilter F X (fun M => P M ∧ c₁ ≤ T M + shift K (X M) (Y M) ∧
    T M + shift K (X M) (Y M) ≤ c₂) a₁ a₂
  let Lo j := cellFilter F X (fun M => P M ∧
    c₁ - shift K (cut a₁ a₂ N j) (Y M) + δ ≤ T M ∧
      T M ≤ c₂ - shift K (cut a₁ a₂ N j) (Y M)) a₁ a₂ N j
  let Hi j := cellFilter F X (fun M => P M ∧
    c₁ - shift K (cut a₁ a₂ N j) (Y M) ≤ T M ∧
      T M ≤ c₂ - shift K (cut a₁ a₂ N j) (Y M) + δ) a₁ a₂ N j
  have hMid : (∑ j ∈ range N, (Lo j).card) ≤ Mid.card ∧ Mid.card ≤ ∑ j ∈ range N, (Hi j).card :=
    window_sandwich F X Y T P ha₁ ha hN hK₀ hK₁ (fun M hM _ => hY M hM)
  have hdet' : ChowlaHadicResidues.det r.swap = (D : ZMod s) := by
    have he : ChowlaHadicResidues.det r.swap = - ChowlaHadicResidues.det r := by
      simp [ChowlaHadicResidues.det]
      ring
    rw [he, hdet, Int.cast_neg, neg_neg]
  let E := (C+3375) * (s : ℝ)^(3/2+1/100 : ℝ) * V * U^(1/2+1/100 : ℝ) * D.natAbs.divisors.card
  have hcell (j : ℕ) (hj : j ∈ range N) (lo hi : ℝ → ℝ) (W : ℝ)
      (hW₀ : 0 ≤ W) (hW₂ : W ≤ 2)
      (hlo : ∀ y, 1 ≤ y → -2 ≤ lo y) (hhi : ∀ y, 1 ≤ y → hi y ≤ 2)
      (hw : ∀ y, hi y - lo y = W ∨ W = 0 ∧ hi y - lo y ≤ 0) :
      |((cellFilter F X (fun M => P M ∧ lo (Y M) ≤ T M ∧ T M ≤ hi (Y M)) a₁ a₂ N j).card : ℝ) -
        (k*V) * (cut a₁ a₂ N (j+1) - cut a₁ a₂ N j) * W| ≤ E := by
    let l := V * cut a₁ a₂ N j
    let h := cellUpper a₁ a₂ V N j
    let d := cut a₁ a₂ N (j+1) - cut a₁ a₂ N j
    have hd₀ : 0 ≤ d := sub_nonneg.mpr (cut_mono ha N (Nat.le_succ _))
    have hd₁ : d ≤ 16 := by
      dsimp [d]
      rw [cut_succ_sub]
      exact (div_le_self (sub_nonneg.mpr ha) (by linarith)).trans (by linarith)
    have hbds : V*d - 1 ≤ max 0 (h-l) ∧ max 0 (h-l) ≤ V*d := effective_width_bounds ha hVr.le N j
    have hlong : max 0 (h-l) ≤ 16*V := hbds.2.trans (by nlinarith [mul_nonneg hVr.le (sub_nonneg.mpr hd₁)])
    have hwidth (u : ℕ) : max 0 (hi ((u : ℝ)/U) * u - lo ((u : ℝ)/U) * u) = W*u := by
      rw [← sub_mul]
      rcases hw ((u : ℝ)/U) with he | ⟨he, he'⟩
      · rw [he, max_eq_right (mul_nonneg hW₀ (Nat.cast_nonneg u))]
      · rw [he, zero_mul, max_eq_left (mul_nonpos_of_nonpos_of_nonneg he' (Nat.cast_nonneg u))]
    rw [show cellFilter F X (fun M => P M ∧ lo (Y M) ≤ T M ∧ T M ≤ hi (Y M)) a₁ a₂ N j =
      classRect D s r.swap (ChowlaMobius.natBox (U*b₁) (U*b₂))
        (fun u => lo ((u : ℝ)/U)*u) (fun u => hi ((u : ℝ)/U)*u) l h from
      swap_cell_eq_rect hUr hVr ha hb₁ hb hj r.swap lo hi hlo hhi]
    have hcRect := hrect s D r.swap U V b₁ b₂ W l h
      (fun u => lo ((u : ℝ)/U)*u) (fun u => hi ((u : ℝ)/U)*u)
      hD.ne' hU hUV hb₁ hb hb₂ hW₀ hW₂ hlong hsq hcop hdet' (fun u _ => hwidth u)
    have hm : W * (max 0 (h-l)/(s : ℝ)^2) * ((U*b₂-U*b₁)/s) * eulerConstant s =
        k * max 0 (h-l) * W := by dsimp [k]; ring
    rw [hm] at hcRect
    refine (abs_sub_le _ (k * max 0 (h-l) * W) _).trans ?_
    have hwidthErr : |k * max 0 (h-l) * W - (k*V)*d*W| ≤ 30*U := by
      rw [show k * max 0 (h-l) * W - (k*V)*d*W = (max 0 (h-l)-V*d) * (k*W) by ring,
        abs_mul, abs_of_nonneg (mul_nonneg hk₀ hW₀)]
      have hh : |max 0 (h-l)-V*d| ≤ 1 := abs_le.mpr (by constructor <;> linarith only [hbds.1,hbds.2])
      calc
        _ ≤ 1*(k*W) := mul_le_mul_of_nonneg_right hh (mul_nonneg hk₀ hW₀)
        _ ≤ 30*U := by nlinarith [mul_le_mul hkU hW₂ hW₀ (by positivity)]
    have hQ : U ≤ (s : ℝ)^(3/2+1/100 : ℝ) * V * U^(1/2+1/100 : ℝ) * D.natAbs.divisors.card := by
      calc
        U ≤ (1 : ℝ)*V*1*1 := by simpa using hUV
        _ ≤ _ := by gcongr
    have hh := add_le_add hcRect (hwidthErr.trans (mul_le_mul_of_nonneg_left hQ (by norm_num : (0 : ℝ) ≤ 30)))
    apply hh.trans
    dsimp [E]
    nlinarith only [mul_nonneg (show (0 : ℝ) ≤ 3345 by norm_num) (hUr.le.trans hQ)]
  let len := c₂-c₁
  have hlen₀ : 0 ≤ len := sub_nonneg.mpr hc
  have hlen₁ : len ≤ 1 := by dsimp [len]; linarith
  have hloHi (j : ℕ) : 1 ≤ cut a₁ a₂ N j :=
    ha₁.trans ((cut_zero a₁ a₂ N).symm.trans_le (cut_mono ha N (Nat.zero_le _)))
  have hL (j : ℕ) (hj : j ∈ range N) :
      |((Lo j).card : ℝ) - (k*V) * (cut a₁ a₂ N (j+1)-cut a₁ a₂ N j) * max 0 (len-δ)| ≤ E := by
    refine hcell j hj (fun y => c₁ - shift K (cut a₁ a₂ N j) y + δ)
      (fun y => c₂ - shift K (cut a₁ a₂ N j) y) (max 0 (len-δ))
      (le_max_left ..) (max_le (by norm_num) (by linarith)) ?_ ?_ ?_
    · intro y hy
      linarith only [(normalized_shift_bounds hK₀ hK₁ (hloHi j) hy).2,hc₁,hδ₀]
    · intro y hy
      exact (sub_le_self c₂ (normalized_shift_bounds hK₀ hK₁ (hloHi j) hy).1).trans
        (hc₂.trans (by norm_num))
    · intro y
      have hdiff : c₂ - shift K (cut a₁ a₂ N j) y - (c₁ - shift K (cut a₁ a₂ N j) y + δ) =
          len-δ := by unfold len; ring
      rw [hdiff]
      by_cases h : 0 ≤ len-δ
      · left
        exact (max_eq_right h).symm
      · right
        exact ⟨max_eq_left (le_of_not_ge h), le_of_not_ge h⟩
  have hR (j : ℕ) (hj : j ∈ range N) :
      |((Hi j).card : ℝ) - (k*V) * (cut a₁ a₂ N (j+1)-cut a₁ a₂ N j) * max 0 (len+δ)| ≤ E := by
    rw [max_eq_right (add_nonneg hlen₀ hδ₀)]
    refine hcell j hj (fun y => c₁ - shift K (cut a₁ a₂ N j) y)
      (fun y => c₂ - shift K (cut a₁ a₂ N j) y + δ) (len+δ)
      (add_nonneg hlen₀ hδ₀) (by linarith) ?_ ?_ ?_
    · intro y hy
      linarith only [(normalized_shift_bounds hK₀ hK₁ (hloHi j) hy).2,hc₁]
    · intro y hy
      exact (add_le_add ((sub_le_self c₂ (normalized_shift_bounds hK₀ hK₁ (hloHi j) hy).1).trans hc₂)
        hδ₁).trans (by norm_num)
    · intro y
      left
      unfold len
      ring
  have hMidL : (∑ j ∈ range N, ((Lo j).card : ℝ)) ≤ (Mid.card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hMid.1
  have hMidU : (Mid.card : ℝ) ≤ ∑ j ∈ range N, ((Hi j).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hMid.2
  have hRoll := rollup_window_error hN ha (mul_nonneg hk₀ hVr.le) hlen₀ hδ₀
    (fun j => ((Lo j).card : ℝ)) (fun j => ((Hi j).card : ℝ)) hL hR hMidL hMidU
  rw [card_swapped_window hUr hVr ha₁ hb₁ hb hc₁ hc₂ hK₀ hK₁ s r]
  change |(Mid.card : ℝ) - _| ≤ _
  have hmain : V*U*(a₂-a₁)*(b₂-b₁)*(c₂-c₁)*eulerConstant s/(s : ℝ)^3 =
      k*V*(a₂-a₁)*len := by dsimp [k,len]; ring
  rw [hmain]
  apply hRoll.trans
  have hLerr : k*V*(a₂-a₁)*δ ≤
      (C+3375) * (s : ℝ)^(3/2+1/100 : ℝ) * U*V*D.natAbs.divisors.card/N := by
    dsimp [δ]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hNr.le
    calc
      _ ≤ (15*U)*V*15*15 := by gcongr <;> linarith
      _ = 3375 * 1 * U * V * 1 := by ring
      _ ≤ _ := by gcongr <;> linarith
  have hbudget := ChowlaFiberFourier.partition_error_budget U V (s : ℝ) (C+3375)
    (D.natAbs.divisors.card : ℝ) hU hUV hs₁ (by positivity) (Nat.cast_nonneg _)
  change (N : ℝ) * (C+3375) * (s : ℝ)^(3/2+1/100 : ℝ) * V * U^(1/2+1/100 : ℝ) *
      D.natAbs.divisors.card + (C+3375) * (s : ℝ)^(3/2+1/100 : ℝ) * U * V *
      D.natAbs.divisors.card/N ≤ _ at hbudget
  have hsum := add_le_add_right hLerr ((N : ℝ)*E)
  apply hsum.trans
  convert hbudget using 1 <;> (try dsimp [E]) <;> ring

end ChowlaFiber

open Finset

namespace ChowlaFiber

def rowGcd (top : Bool) (M : MatrixPoint) : ℕ :=
  if top then Int.gcd M.1.1 M.1.2 else Int.gcd M.2.1 M.2.2

def rowPrimitive (top : Bool) (M : MatrixPoint) : Prop :=
  if top then IsCoprime M.1.1 M.1.2 else IsCoprime M.2.1 M.2.2

noncomputable def primitiveRowLineRegion (D : ℤ) (A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (S : ℕ)
    (ap bp : ℕ → ℤ) (top : Bool) : Finset MatrixPoint := by
  classical
  exact (lineRegion D A B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp).filter (rowPrimitive top)

theorem class_region_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℤ) (A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ)
    (s : ℕ) [NeZero s] (r : (ZMod s × ZMod s) × (ZMod s × ZMod s)) (top : Bool),
    D < 0 → (D.natAbs : ℝ) ≤ A*B → 0 < A → 0 < B →
    (if top then A ≤ B else B ≤ A) →
    Squarefree s → s.Coprime D.natAbs → ChowlaHadicResidues.det r = (D : ZMod s) →
    1 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ 16 → 1 ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ 16 →
    0 ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ 1 →
    |((classRegion D A B a₁ a₂ b₁ b₂ c₁ c₂ s r top).card : ℝ) -
      A*B*(a₂-a₁)*(b₂-b₁)*(c₂-c₁)*eulerConstant s/(s : ℝ)^3| ≤
      C * (s : ℝ)^2 * A * B * min A B^(-1/8 : ℝ) * D.natAbs.divisors.card := by
  classical
  obtain ⟨K, hK, hunit⟩ := unit_class_rect_estimate
  obtain ⟨L, hL, hswap⟩ := large_swapped_class_estimate
  have hrect := class_rect_estimate_of_unit hunit
  let C := 12800+L+K
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro D A B a₁ a₂ b₁ b₂ c₁ c₂ s hs r top hD hDAB hA hB htop hsq hcop hdet ha₁ ha ha₂ hb₁ hb hb₂ hc₁ hc hc₂
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast NeZero.pos s
  have hnonneg : 0 ≤ (s : ℝ)^2 * A * B * min A B^(-1/8 : ℝ) * D.natAbs.divisors.card :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hA.le) hB.le)
      (Real.rpow_nonneg (lt_min hA hB).le _)) (Nat.cast_nonneg _)
  by_cases hmin : min A B < 1
  · apply (classRegion_tiny_error D A B a₁ a₂ b₁ b₂ c₁ c₂ (eulerConstant s) s r top
      hD hDAB hA hB hmin (NeZero.pos s) (eulerConstant_nonneg s) (eulerConstant_le_modulus s)
      ha₁ ha ha₂ hb₁ hb hb₂ hc₁ hc hc₂).trans
    have hm := mul_le_mul_of_nonneg_right (show (12800 : ℝ) ≤ C by dsimp [C]; linarith) hnonneg
    simpa only [mul_assoc] using hm
  · cases top
    · change B ≤ A at htop
      have hB₁ : 1 ≤ B := by simpa [min_eq_right htop] using le_of_not_gt hmin
      have hD' : (↑(-D) : ℝ) ≤ A*B := by
        have he : (D.natAbs : ℤ) = -D := by
          rw [Int.natCast_natAbs, abs_of_neg hD]
        have he' : (D.natAbs : ℝ) = ((-D : ℤ) : ℝ) := by
          simpa only [Int.cast_natCast] using congrArg (fun n : ℤ => (n : ℝ)) he
        rwa [← he']
      have hh := hswap (-D) B A a₁ a₂ b₁ b₂ c₁ c₂ s r (by omega) hD' hB₁ htop hsq
        (by simpa using hcop) (by simpa using hdet) ha₁ ha ha₂ hb₁ hb hb₂ hc₁ hc hc₂
      simp only [neg_neg, Int.natAbs_neg] at hh
      refine hh.trans ?_
      have hm := mul_le_mul_of_nonneg_right (show L ≤ C by dsimp [C]; linarith) hnonneg
      rw [min_eq_right htop] at hm ⊢
      convert hm using 1 <;> ring
    · change A ≤ B at htop
      have hA₁ : 1 ≤ A := by simpa [min_eq_left htop] using le_of_not_gt hmin
      have hw₀ : 0 ≤ c₂-c₁ := sub_nonneg.mpr hc
      have hw₂ : c₂-c₁ ≤ 2 := by linarith
      have hlong₀ : 0 ≤ B*b₂-B*b₁ := sub_nonneg.mpr (mul_le_mul_of_nonneg_left hb hB.le)
      have hlong : max 0 (B*b₂-B*b₁) ≤ 16*B := by
        rw [max_eq_right hlong₀]
        nlinarith [mul_nonneg hB.le (show 0 ≤ 16-(b₂-b₁) by linarith)]
      have hh := hrect s D r A B a₁ a₂ (c₂-c₁) (B*b₁) (B*b₂)
        (fun u => c₁*u) (fun u => c₂*u) hD.ne hA₁ htop ha₁ ha ha₂ hw₀ hw₂ hlong hsq hcop hdet
        (fun u _ => by rw [← sub_mul, max_eq_right (mul_nonneg hw₀ (Nat.cast_nonneg u))])
      rw [classRegion_top D A B a₁ a₂ b₁ b₂ c₁ c₂ s r hA ha₁ ha]
      have hmain : (c₂-c₁) * (max 0 (B*b₂-B*b₁)/(s : ℝ)^2) * ((A*a₂-A*a₁)/s) * eulerConstant s =
          A*B*(a₂-a₁)*(b₂-b₁)*(c₂-c₁)*eulerConstant s/(s : ℝ)^3 := by
        rw [max_eq_right hlong₀]
        ring
      rw [hmain] at hh
      apply hh.trans
      rw [min_eq_left htop]
      have hsp : (s : ℝ)^(3/2+1/100 : ℝ) ≤ (s : ℝ)^2 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hs₁ (by norm_num)
      have hap : A^(1/2+1/100 : ℝ) ≤ A*A^(-1/8 : ℝ) := by
        simpa only [Real.rpow_add hA, Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le hA₁
            (show (1 / 2 + 1 / 100 : ℝ) ≤ 1 + -1 / 8 by norm_num))
      calc
        _ ≤ C * (s : ℝ)^2 * B * (A*A^(-1/8 : ℝ)) * D.natAbs.divisors.card := by
          gcongr
          dsimp [C]
          linarith
        _ = _ := by ring

theorem primitive_row_line_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℤ) (A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ)
    (s : ℕ) [NeZero s] (ap bp : ℕ → ℤ) (top : Bool),
    D < 0 → (D.natAbs : ℝ) ≤ A*B → 0 < A → 0 < B →
    (if top then A ≤ B else B ≤ A) →
    Squarefree s → s.Coprime D.natAbs →
    (∀ p ∈ s.primeFactors, ¬ ((p : ℤ) ∣ ap p ∧ (p : ℤ) ∣ bp p)) →
    1 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ 16 → 1 ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ 16 →
    0 ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ 1 →
    |((primitiveRowLineRegion D A B a₁ a₂ b₁ b₂ c₁ c₂ s ap bp top).card : ℝ) -
      A*B*((6/Real.pi^2)*(a₂-a₁)*(b₂-b₁)*(c₂-c₁)*
        (∏ p ∈ s.primeFactors, (1 : ℝ)/((p : ℝ)+1)))| ≤
      C * (s : ℝ)^4 * A * B * min A B^(-1/8 : ℝ) * D.natAbs.divisors.card := by
  classical
  obtain ⟨C,hC,hclass⟩ := class_region_estimate
  refine ⟨C,hC,?_⟩
  intro D A B a₁ a₂ b₁ b₂ c₁ c₂ s hs ap bp top hD hDAB hA hB htop hsq hcop hline
    ha₁ ha ha₂ hb₁ hb hb₂ hc₁ hc hc₂
  let F := (region D A B a₁ a₂ b₁ b₂ c₁ c₂).filter (rowPrimitive top)
  let W := A*B*(a₂-a₁)*(b₂-b₁)*(c₂-c₁)
  let E := C * (s : ℝ)^2 * A * B * min A B^(-1/8 : ℝ) * D.natAbs.divisors.card
  have hE : 0 ≤ E := by
    dsimp only [E]
    have hm := Real.rpow_nonneg (lt_min hA hB).le (-1/8 : ℝ)
    positivity
  have hFdet (M : MatrixPoint) (hM : M ∈ F) : determinant M = D :=
    (region_iff.mp (mem_filter.mp hM).1).2.2.2.2.2.2.2
  have hClass (r : (ZMod s × ZMod s) × (ZMod s × ZMod s))
      (hr : r ∈ ChowlaHadicResidues.classes s D ap bp) :
      |((ChowlaHadicResidues.residueFilter F id r).card : ℝ) - W*eulerConstant s/(s : ℝ)^3| ≤ E := by
    have he : ChowlaHadicResidues.residueFilter F id r = classRegion D A B a₁ a₂ b₁ b₂ c₁ c₂ s r top := by
      ext M
      simp only [ChowlaHadicResidues.residueFilter, F, mem_filter, classRegion, rowPrimitive, id_eq]
      change (_ ∧ _) ∧ entryResidues s M = r ↔ _
      tauto
    have hdet := (mem_filter.mp hr).2.1
    rw [he]
    exact hclass D A B a₁ a₂ b₁ b₂ c₁ c₂ s r top hD hDAB hA hB htop hsq hcop hdet
      ha₁ ha ha₂ hb₁ hb hb₂ hc₁ hc hc₂
  have he : F.filter (lineCondition s ap bp) = primitiveRowLineRegion D A B a₁ a₂ b₁ b₂ c₁ c₂ s ap bp top := by
    ext M
    simp only [F, primitiveRowLineRegion, lineRegion, mem_filter]
    tauto
  have h := line_condition_card_estimate hsq hcop F ap bp hline hFdet W E hE hClass
  rw [he] at h
  convert h using 1 <;> dsimp [W,E] <;> ring

end ChowlaFiber

namespace ChowlaMobius

theorem final_error_budget :
    ∃ K : ℝ, 0 < K ∧ ∀ (C : ℝ) (H S : ℕ) (A B : ℝ),
      0 ≤ C → 4 ≤ H → 1 ≤ S →
      (H : ℝ) ^ (1 / 100 : ℝ) ≤ A → (H : ℝ) ^ (1 / 100 : ℝ) ≤ B →
      C * (S : ℝ) ^ 4 * A * B * (H.divisors.card : ℝ) ^ 3 * (min A B) ^ (-1 / 8 : ℝ) ≤
        (C * K) * (S : ℝ) ^ 5 * A * B * (H : ℝ) ^ (-1 / 100000 : ℝ) := by
  obtain ⟨K, hK, hbound⟩ := ChowlaFiberFourier.divisor_scale_error_budget
  refine ⟨K, hK, ?_⟩
  intro C H S A B hC hH hS hA hB
  have hH' : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hA' := (Real.rpow_pos_of_pos hH' (1 / 100 : ℝ)).trans_le hA
  have hB' := (Real.rpow_pos_of_pos hH' (1 / 100 : ℝ)).trans_le hB
  have hS' : 1 ≤ (S : ℝ) := by exact_mod_cast hS
  have hpower : (S : ℝ) ^ 4 ≤ (S : ℝ) ^ 5 := by
    rw [show (5 : ℕ) = 4 + 1 by rfl, pow_succ]
    exact le_mul_of_one_le_right (by positivity) hS'
  have hτ := hbound H (by omega) A B hA hB
  calc
    _ = (C * (S : ℝ) ^ 4 * A * B) *
        ((H.divisors.card : ℝ) ^ 3 * (min A B) ^ (-1 / 8 : ℝ)) := by ring
    _ ≤ (C * (S : ℝ) ^ 5 * A * B) * (K * (H : ℝ) ^ (-1 / 100000 : ℝ)) := by
      exact mul_le_mul (by gcongr) hτ (by positivity) (by positivity)
    _ = _ := by ring

theorem normalize_final_error {N m A B E : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hcount : |N - A * B * m| ≤ E * A * B) : |N / (A * B) - m| ≤ E := by
  have hAB := mul_pos hA hB
  have hv : (N - A * B * m) / (A * B) = N / (A * B) - m := by
    field_simp
  rw [← hv, abs_div, abs_of_nonneg hAB.le]
  apply (div_le_iff₀ hAB).mpr
  simpa only [mul_assoc] using hcount

theorem normalized_count_error :
    ∃ K : ℝ, 0 < K ∧ ∀ (C : ℝ) (H S : ℕ) (A B N m : ℝ),
      0 ≤ C → 4 ≤ H → 1 ≤ S →
      (H : ℝ) ^ (1 / 100 : ℝ) ≤ A → (H : ℝ) ^ (1 / 100 : ℝ) ≤ B →
      |N - A * B * m| ≤ C * (S : ℝ) ^ 4 * A * B * (H.divisors.card : ℝ) ^ 3 *
        (min A B) ^ (-1 / 8 : ℝ) →
      |N / (A * B) - m| ≤ (C * K) * (S : ℝ) ^ 5 * (H : ℝ) ^ (-1 / 100000 : ℝ) := by
  obtain ⟨K, hK, hbound⟩ := final_error_budget
  refine ⟨K, hK, ?_⟩
  intro C H S A B N m hC hH hS hA hB hcount
  have hH' : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hA' := (Real.rpow_pos_of_pos hH' (1 / 100 : ℝ)).trans_le hA
  have hB' := (Real.rpow_pos_of_pos hH' (1 / 100 : ℝ)).trans_le hB
  apply normalize_final_error hA' hB'
  refine (hcount.trans (hbound C H S A B hC hH hS hA hB)).trans_eq ?_
  ring

end ChowlaMobius

namespace ChowlaFiber

open Finset ChowlaMobius

noncomputable def primitiveLineRegion (D : ℤ) (A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ)
    (S : ℕ) (ap bp : ℕ → ℤ) : Finset MatrixPoint := by
  classical
  exact (lineRegion D A B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp).filter (fun M => IsCoprime M.1.1 M.1.2)

theorem map_natBox_integerWindow {l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) :
    (natBox l u).map Nat.castEmbedding = integerWindow l u := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn, rfl⟩ := mem_map.mp hx
    exact mem_integerWindow.mpr (by simpa using (mem_natBox hu).mp hn)
  · intro hx
    have h := mem_integerWindow.mp hx
    have hx₀ : 0 ≤ x := by exact_mod_cast hl.trans h.1
    have hxNat := Int.toNat_of_nonneg hx₀
    have hxCast : (x.toNat : ℝ) = (x : ℝ) := by
      have h' := congrArg (fun z : ℤ => (z : ℝ)) hxNat
      simpa only [Int.cast_natCast] using h'
    have hm : x.toNat ∈ natBox l u := (mem_natBox hu).mpr (by
      rw [hxCast]
      exact h)
    exact mem_map.mpr ⟨x.toNat, hm, hxNat⟩

theorem fiber_matrix_card (H : ℕ) (hH : 4 ≤ H) (A B : ℝ)
    (hA : (H : ℝ) ^ ((1 : ℝ) / 100) ≤ A) (hB : (H : ℝ) ^ ((1 : ℝ) / 100) ≤ B)
    (S : ℕ) (ap bp : ℕ → ℤ) (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ)
    (ha₁ : 1 ≤ a₁) (ha₂ : a₁ ≤ a₂) (hb₁ : 1 ≤ b₁) (hb₂ : b₁ ≤ b₂)
    (hc₁ : 0 ≤ c₁) (hc₂ : c₂ ≤ 1) :
    (by
      classical
      exact ((range H ×ˢ ((natBox (A*a₁) (A*a₂)) ×ˢ (natBox (B*b₁) (B*b₂)))).filter
        (fun t : ℕ × ℕ × ℕ =>
          ∃ z : ℤ, (t.2.2 : ℤ) = (t.1 : ℤ) * (t.2.1 : ℤ) + (H : ℤ) * z ∧
            Nat.Coprime t.2.1 z.natAbs ∧
            ∃ k ∈ range t.2.1, (t.2.1 : ℤ) ∣ z * (k : ℤ) - 1 ∧
              completionWindow S ap bp c₁ c₂ t.2.1 k)).card) =
    (primitiveLineRegion (-(H : ℤ)) A B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp).card := by
  classical
  have hHr : 1 < (H : ℝ) := by exact_mod_cast (show 1 < H by omega)
  have hHrpow := Real.one_lt_rpow hHr (show (0 : ℝ) < 1 / 100 by norm_num)
  have hA₁ := hHrpow.trans_le hA
  have hB₁ := hHrpow.trans_le hB
  have hA₀ : 0 ≤ A := zero_le_one.trans hA₁.le
  have hB₀ : 0 ≤ B := zero_le_one.trans hB₁.le
  have hAa : 0 ≤ A*a₂ := mul_nonneg hA₀ (zero_le_one.trans (ha₁.trans ha₂))
  have hBb : 0 ≤ B*b₂ := mul_nonneg hB₀ (zero_le_one.trans (hb₁.trans hb₂))
  have hx (x : ℕ) (hm : x ∈ natBox (A*a₁) (A*a₂)) : 1 < x := by
    have hmul : A ≤ A*a₁ := le_mul_of_one_le_right hA₀ ha₁
    exact_mod_cast hA₁.trans_le (hmul.trans ((mem_natBox hAa).mp hm).1)
  rw [fiber_card H (by omega), determinant_to_matrix_card H _ _ S ap bp c₁ c₂ hx hc₁ hc₂,
    map_natBox_integerWindow (mul_nonneg hA₀ (zero_le_one.trans ha₁)) hAa,
    map_natBox_integerWindow (mul_nonneg hB₀ (zero_le_one.trans hb₁)) hBb,
    primitiveLineRegion, lineRegion, region, filter_filter]
  apply congrArg Finset.card
  apply filter_congr
  intro M _
  exact and_comm

end ChowlaFiber

namespace ChowlaFiber

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

theorem primitive_line_card_mobius (H : ℕ) (hH : 0 < H) (S : ℕ) (hSH : S.Coprime H)
    (A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (ap bp : ℕ → ℤ) :
    ((primitiveLineRegion (-(H : ℤ)) A B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp).card : ℝ) =
      ∑ e ∈ H.divisors, (μ e : ℝ) *
        ((lineRegion (-((H / e : ℕ) : ℤ)) (A / (e : ℝ)) B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp).card : ℝ) := by
  classical
  let F := lineRegion (-(H : ℤ)) A B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp
  have hdet (M : MatrixPoint) (hM : M ∈ F) : determinant M = -(H : ℤ) := by
    obtain ⟨_,_,_,_,_,_,_,hd⟩ := region_iff.mp (mem_filter.mp hM).1
    exact hd
  rw [primitiveLineRegion, matrix_mobius_inversion F hH hdet]
  apply sum_congr rfl
  intro e he
  have hepos := Nat.pos_of_mem_divisors he
  have hediv := Nat.dvd_of_mem_divisors he
  have hSe : S.Coprime e := hSH.of_dvd_right hediv
  have hemul : (e : ℤ) * (-((H / e : ℕ) : ℤ)) = -(H : ℤ) := by
    rw [mul_neg, neg_inj]
    exact_mod_cast (mul_comm e (H/e)).trans (Nat.div_mul_cancel hediv)
  have hezero : (e : ℤ) ≠ 0 := by exact_mod_cast hepos.ne'
  have hc := divisible_row_card F
    (lineRegion (-((H / e : ℕ) : ℤ)) (A/(e : ℝ)) B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp) hezero (by
      intro M
      simp only [F, lineRegion, mem_filter, scaleTop_line S e hSe ap bp]
      rw [← hemul, scaleTop_region_iff _ A B a₁ a₂ b₁ b₂ c₁ c₂ e hepos])
  exact congrArg (fun n : ℕ => (μ e : ℝ) * (n : ℝ)) hc

end ChowlaFiber

open Finset

namespace ChowlaFiber

theorem exact_bottom_row_gcd_card (F G : Finset MatrixPoint) {g : ℕ} (hg : 0 < g)
    (hG : ∀ M, M ∈ G ↔ scaleBottom g M ∈ F) :
    (by
      classical
      exact (F.filter (fun M => Int.gcd M.2.1 M.2.2 = g)).card) =
      (by
      classical
      exact (G.filter (fun M => IsCoprime M.2.1 M.2.2)).card) := by
  classical
  let σ : MatrixPoint ≃ MatrixPoint := Equiv.prodComm _ _
  have hswap (M : MatrixPoint) : scaleBottom g (σ.symm M) = σ.symm (scaleTop g M) := by
    rcases M with ⟨⟨x, y⟩, z, w⟩
    rfl
  have hG' (M : MatrixPoint) : M ∈ G.map σ.toEmbedding ↔ scaleTop g M ∈ F.map σ.toEmbedding := by
    rw [mem_map_equiv, mem_map_equiv, hG, hswap]
  have h := exact_row_gcd_card (F.map σ.toEmbedding) (G.map σ.toEmbedding) hg hG'
  rw [filter_map, filter_map, card_map, card_map] at h
  exact h

theorem line_region_card_sum_gcd (H : ℕ) (hH : 0 < H) (A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ)
    (S : ℕ) (ap bp : ℕ → ℤ) (top : Bool) (hcop : S.Coprime H) :
    (lineRegion (-(H : ℤ)) A B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp).card =
      ∑ g ∈ H.divisors,
        (primitiveRowLineRegion (-(↑(H / g) : ℤ)) (if top then A / (g : ℝ) else A)
          (if top then B else B / (g : ℝ)) a₁ a₂ b₁ b₂ c₁ c₂ S ap bp top).card := by
  classical
  let F := lineRegion (-(H : ℤ)) A B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp
  have hFdet (M : MatrixPoint) (hM : M ∈ F) : determinant M = -(H : ℤ) :=
    (region_iff.mp (mem_filter.mp hM).1).2.2.2.2.2.2.2
  have hmap : (F : Set MatrixPoint).MapsTo (rowGcd top) H.divisors := by
    intro M hM
    have hD := hFdet M hM
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hH.ne'⟩
    cases top
    · have h := gcd_topRow_dvd_det (swapRows M)
      rw [determinant_swapRows, hD, neg_neg] at h
      change Int.gcd M.2.1 M.2.2 ∣ H
      change (Int.gcd M.2.1 M.2.2 : ℤ) ∣ (H : ℤ) at h
      exact_mod_cast h
    · have h := gcd_topRow_dvd_det M
      rw [hD, dvd_neg] at h
      change Int.gcd M.1.1 M.1.2 ∣ H
      exact_mod_cast h
  change F.card = _
  rw [card_eq_sum_card_fiberwise hmap]
  refine sum_congr rfl fun g hg => ?_
  have hgd := (Nat.mem_divisors.mp hg).1
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hgd hH
  let D : ℤ := -(↑(H / g) : ℤ)
  have hmul : (g : ℤ) * D = -(H : ℤ) := by
    have he : ((H / g : ℕ) : ℤ) * (g : ℤ) = (H : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel hgd
    dsimp only [D]
    linear_combination -he
  cases top
  · let G := lineRegion D A (B / (g : ℝ)) a₁ a₂ b₁ b₂ c₁ c₂ S ap bp
    have hG (M : MatrixPoint) : M ∈ G ↔ scaleBottom g M ∈ F := by
      have he := scaleBottom_region_iff D A B a₁ a₂ b₁ b₂ c₁ c₂ g hg0 M
      rw [hmul] at he
      have hline : lineCondition S ap bp (scaleBottom g M) ↔ lineCondition S ap bp M := by rfl
      simp only [F, G, lineRegion, mem_filter, he, hline]
    have hp : rowPrimitive false = fun M => IsCoprime M.2.1 M.2.2 := by
      funext M
      simp [rowPrimitive]
    simpa [rowGcd, hp, primitiveRowLineRegion, G, D] using
      exact_bottom_row_gcd_card F G hg0 hG
  · let G := lineRegion D (A / (g : ℝ)) B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp
    have hG (M : MatrixPoint) : M ∈ G ↔ scaleTop g M ∈ F := by
      have he := scaleTop_region_iff D A B a₁ a₂ b₁ b₂ c₁ c₂ g hg0 M
      rw [hmul] at he
      simp only [F, G, lineRegion, mem_filter, he, scaleTop_line S g (hcop.coprime_dvd_right hgd)]
    have hp : rowPrimitive true = fun M => IsCoprime M.1.1 M.1.2 := by
      funext M
      simp [rowPrimitive]
    simpa [rowGcd, hp, primitiveRowLineRegion, G, D] using
      exact_row_gcd_card F G hg0 hG

end ChowlaFiber

/- Sum over the top-row divisor and then over the gcd of the shorter row. -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace ChowlaFiber

set_option maxHeartbeats 1000000 in
theorem primitive_matrix_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ (H S : ℕ) (A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (ap bp : ℕ → ℤ),
    0 < H → 0 < S → 0 < A → 0 < B → (H : ℝ) ≤ A*B →
    Squarefree S → S.Coprime H →
    (∀ p ∈ S.primeFactors, ¬ ((p : ℤ) ∣ ap p ∧ (p : ℤ) ∣ bp p)) →
    1 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ 16 → 1 ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ 16 →
    0 ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ 1 →
    |((primitiveLineRegion (-(H : ℤ)) A B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp).card : ℝ) -
      A*B*((6/Real.pi^2)*(a₂-a₁)*(b₂-b₁)*(c₂-c₁)*
        (∏ p ∈ S.primeFactors, (1 : ℝ)/((p : ℝ)+1)))| ≤
      C * (S : ℝ)^4 * A * B * (H.divisors.card : ℝ)^3 * min A B^(-1/8 : ℝ) := by
  classical
  obtain ⟨C,hC,hrect⟩ := primitive_row_line_estimate
  refine ⟨C,hC,?_⟩
  intro H S A B a₁ a₂ b₁ b₂ c₁ c₂ ap bp hH hS hA hB hHAB hsq hcop hline
    ha₁ ha ha₂ hb₁ hb hb₂ hc₁ hc hc₂
  letI : NeZero S := ⟨hS.ne'⟩
  let top (e : ℕ) : Bool := decide (A/(e : ℝ) ≤ B)
  let A' (e g : ℕ) : ℝ := if top e then A/(e : ℝ)/(g : ℝ) else A/(e : ℝ)
  let B' (e g : ℕ) : ℝ := if top e then B else B/(g : ℝ)
  let N (e g : ℕ) := (primitiveRowLineRegion (-((H/e/g : ℕ) : ℤ)) (A' e g) (B' e g)
    a₁ a₂ b₁ b₂ c₁ c₂ S ap bp (top e)).card
  let m := (6/Real.pi^2)*(a₂-a₁)*(b₂-b₁)*(c₂-c₁)*
    (∏ p ∈ S.primeFactors, (1 : ℝ)/((p : ℝ)+1))
  let W := A*B*m
  let E := C * (S : ℝ)^4 * A * B * min A B^(-1/8 : ℝ) * H.divisors.card
  have hE : 0 ≤ E := by
    dsimp [E]
    have hm := Real.rpow_nonneg (lt_min hA hB).le (-1/8 : ℝ)
    positivity
  have hsplit (e : ℕ) (he : e ∈ H.divisors) :
      (lineRegion (-((H/e : ℕ) : ℤ)) (A/(e : ℝ)) B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp).card =
        ∑ g ∈ (H/e).divisors, N e g := by
    have hEd := Nat.div_dvd_of_dvd (Nat.mem_divisors.mp he).1
    have hEpos := Nat.pos_of_dvd_of_pos hEd hH
    simpa only [N,A',B'] using
      line_region_card_sum_gcd (H/e) hEpos
        (A/(e : ℝ)) B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp (top e) (hcop.coprime_dvd_right hEd)
  have hlocal (e : ℕ) (he : e ∈ H.divisors) (g : ℕ) (hg : g ∈ (H/e).divisors) :
      |(N e g : ℝ) - W/(e : ℝ)/(g : ℝ)| ≤ E := by
    have hed := (Nat.mem_divisors.mp he).1
    have hgd := (Nat.mem_divisors.mp hg).1
    have he₀ : 0 < e := Nat.pos_of_dvd_of_pos hed hH
    have hEd := Nat.div_dvd_of_dvd hed
    have hEpos := Nat.pos_of_dvd_of_pos hEd hH
    have hg₀ : 0 < g := Nat.pos_of_dvd_of_pos hgd hEpos
    let d := H/e/g
    have hdd : d ∣ H := (Nat.div_dvd_of_dvd hgd).trans hEd
    have hd₀ : 0 < d := Nat.pos_of_dvd_of_pos hdd hH
    have he₁ : (1 : ℝ) ≤ e := by exact_mod_cast he₀
    have hg₁ : (1 : ℝ) ≤ g := by exact_mod_cast hg₀
    have her : (0 : ℝ) < e := by linarith
    have hgr : (0 : ℝ) < g := by linarith
    have hAₑ : 0 < A/(e : ℝ) := div_pos hA her
    have ha' : 0 < A' e g := by unfold A'; split_ifs <;> positivity
    have hb' : 0 < B' e g := by unfold B'; split_ifs <;> positivity
    have hprod : A' e g * B' e g = A*B/((e : ℝ)*g) := by
      unfold A' B'
      split_ifs <;> ring
    have hshort : if top e then A' e g ≤ B' e g else B' e g ≤ A' e g := by
      unfold A' B'
      split_ifs with ht
      · exact (div_le_self hAₑ.le hg₁).trans (of_decide_eq_true ht)
      · exact (div_le_self hB.le hg₁).trans (le_of_not_ge (fun hh => ht (decide_eq_true hh)))
    have hmin : min A B / ((e : ℝ)*g) ≤ min (A' e g) (B' e g) := by
      by_cases ht : top e = true
      · have hh : A' e g ≤ B' e g := by simpa [ht] using hshort
        rw [min_eq_left hh]
        simpa [A', ht] using scaled_min_bound_other hA hB he₀ hg₀
      · have ht' : top e = false := Bool.eq_false_iff.mpr ht
        have hh : B' e g ≤ A' e g := by simpa [ht'] using hshort
        rw [min_eq_right hh]
        simpa [B', ht'] using scaled_min_bound hA hB he₀ hg₀
          (le_of_not_ge (fun hh : A/(e : ℝ) ≤ B => ht (decide_eq_true hh)))
    have hD' : (d : ℝ) ≤ A' e g * B' e g := by
      rw [hprod, le_div_iff₀ (mul_pos her hgr)]
      have heq : (e : ℝ) * (↑(H/e : ℕ) : ℝ) = H := by exact_mod_cast Nat.mul_div_cancel' hed
      have hgq : (g : ℝ) * (d : ℝ) = (↑(H/e : ℕ) : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hgd
      calc
        _ = (e : ℝ) * ((g : ℝ) * (d : ℝ)) := by ring
        _ = H := by rw [hgq,heq]
        _ ≤ _ := hHAB
    have hbound := hrect (-(d : ℤ)) (A' e g) (B' e g) a₁ a₂ b₁ b₂ c₁ c₂ S ap bp (top e)
      (neg_lt_zero.mpr (show (0 : ℤ) < d by exact_mod_cast hd₀))
      (by simpa using hD') ha' hb' hshort hsq (by simpa using hcop.coprime_dvd_right hdd) hline
      ha₁ ha ha₂ hb₁ hb hb₂ hc₁ hc hc₂
    have hmain : A' e g * B' e g * m = W/(e : ℝ)/(g : ℝ) := by
      rw [hprod]
      dsimp [W]
      ring
    change |(N e g : ℝ) - A' e g * B' e g * m| ≤ _ at hbound
    rw [hmain] at hbound
    apply hbound.trans
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    have hδ : (d.divisors.card : ℝ) ≤ H.divisors.card := by
      exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hH.ne' hdd)
    have hscale := scaled_error hA hB he₁ hg₁ hprod hmin
    have hpr : 0 ≤ (A' e g * B' e g) * min (A' e g) (B' e g)^(-1/8 : ℝ) :=
      mul_nonneg (mul_nonneg ha'.le hb'.le) (Real.rpow_nonneg (lt_min ha' hb').le _)
    have hlast := mul_le_mul hscale hδ (Nat.cast_nonneg _) (hpr.trans hscale)
    have hlast' := mul_le_mul_of_nonneg_left hlast
      (mul_nonneg hC.le (pow_nonneg (Nat.cast_nonneg S) 4))
    dsimp only [E]
    simpa only [mul_assoc] using hlast'
  have hcount := primitive_line_card_mobius H hH S hcop A B a₁ a₂ b₁ b₂ c₁ c₂ ap bp
  rw [hcount]
  have hEq : (∑ e ∈ H.divisors, (μ e : ℝ) *
      ((lineRegion (-((H/e : ℕ) : ℤ)) (A/(e : ℝ)) B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp).card : ℝ)) =
      ∑ e ∈ H.divisors, (μ e : ℝ) * (∑ g ∈ (H/e).divisors, (N e g : ℝ)) := by
    exact sum_congr rfl (fun e he => by rw [hsplit e he, Nat.cast_sum])
  rw [hEq]
  have h := weighted_det_error H hH W E hE (fun e g => (N e g : ℝ)) hlocal
  calc
    _ ≤ (H.divisors.card : ℝ)^2 * E := h
    _ = _ := by dsimp [E]; ring

end ChowlaFiber

theorem Conjectures.Goldbach.ChowlaHadicFiberEquidistribution : (by
  classical
  exact ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
    ∀ A B₀ : ℝ, (H : ℝ) ^ ((1 : ℝ) / 100) ≤ A → (H : ℝ) ^ ((1 : ℝ) / 100) ≤ B₀ → (H : ℝ) ≤ A * B₀ →
    ∀ S : ℕ, 1 ≤ S → Squarefree S → Nat.Coprime S H → (S : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 10000) →
    ∀ ap bp : ℕ → ℤ, (∀ p ∈ S.primeFactors, ¬ ((p : ℤ) ∣ ap p ∧ (p : ℤ) ∣ bp p)) →
    ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
      1 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ 16 →
      1 ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ 2 →
      0 ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ 1 →
      let pts := ((Finset.range H) ×ˢ ((Finset.Icc (Nat.ceil (A * a₁)) (Nat.floor (A * a₂))) ×ˢ (Finset.Icc (Nat.ceil (B₀ * b₁)) (Nat.floor (B₀ * b₂))))).filter
        (fun t : ℕ × ℕ × ℕ =>
          let α : ℕ := t.1
          let x : ℕ := t.2.1
          let y : ℕ := t.2.2
          ∃ z : ℤ, (y : ℤ) = (α : ℤ) * (x : ℤ) + (H : ℤ) * z ∧ Nat.Coprime x z.natAbs ∧
            ∃ x₀ ∈ Finset.range x, (x : ℤ) ∣ z * (x₀ : ℤ) - 1 ∧
              c₁ * (x : ℝ) ≤ (x₀ : ℝ) ∧ (x₀ : ℝ) ≤ c₂ * (x : ℝ) ∧
              ∀ p ∈ S.primeFactors, (p : ℤ) ∣ ap p * (x : ℤ) + bp p * (x₀ : ℤ))
      |(pts.card : ℝ) / (A * B₀) -
        (6 / Real.pi ^ 2) * (a₂ - a₁) * (b₂ - b₁) * (c₂ - c₁) *
          (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1))| ≤
        C * (S : ℝ) ^ 5 * (H : ℝ) ^ (-c₀)) := by
  classical
  obtain ⟨C, hC, hmat⟩ := ChowlaFiber.primitive_matrix_estimate
  obtain ⟨K, hK, hnorm⟩ := ChowlaMobius.normalized_count_error
  refine ⟨(1 : ℝ) / 100000, C * K, by norm_num, mul_pos hC hK, 4, by norm_num, ?_⟩
  intro H hH hEven A B₀ hA hB hAB S hS hSq hSH hSsize ap bp hLine
    a₁ a₂ b₁ b₂ c₁ c₂ ha₁ ha₁₂ ha₂ hb₁ hb₁₂ hb₂ hc₁ hc₁₂ hc₂
  have hcard := ChowlaFiber.fiber_matrix_card H hH A B₀ hA hB S ap bp a₁ a₂ b₁ b₂ c₁ c₂
    ha₁ ha₁₂ hb₁ hb₁₂ hc₁ hc₂
  simp only [ChowlaMobius.natBox, ChowlaFiber.completionWindow] at hcard
  dsimp only
  conv_lhs =>
    arg 1
    arg 1
    arg 1
    equals ((ChowlaFiber.primitiveLineRegion (-(H : ℤ)) A B₀ a₁ a₂ b₁ b₂ c₁ c₂ S ap bp).card : ℝ) =>
      apply congrArg (fun n : ℕ => (n : ℝ))
      refine Eq.trans ?_ hcard
      apply congrArg Finset.card
      ext t
      simp only [Finset.mem_filter]
      exact ⟨fun h => Finset.mem_filter.mpr h, fun h => Finset.mem_filter.mp h⟩
  have hH₀ : 0 < H := by omega
  have hHreal : 0 < (H : ℝ) := by exact_mod_cast hH₀
  have hA₀ := (Real.rpow_pos_of_pos hHreal (1 / 100 : ℝ)).trans_le hA
  have hB₀ := (Real.rpow_pos_of_pos hHreal (1 / 100 : ℝ)).trans_le hB
  have hm := hmat H S A B₀ a₁ a₂ b₁ b₂ c₁ c₂ ap bp hH₀ hS hA₀ hB₀ hAB hSq hSH hLine
    ha₁ ha₁₂ ha₂ hb₁ hb₁₂ (hb₂.trans (by norm_num)) hc₁ hc₁₂ hc₂
  have h := hnorm C H S A B₀ _ _ hC.le hH hS hA hB hm
  simpa only [neg_div] using h


