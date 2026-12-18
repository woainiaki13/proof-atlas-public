import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Combinatorics.Additive.FreimanHom
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Push

-- Extracted from Conjectures.Goldbach.DyadicExceptionLittleOSqrt.
/-! The prime modelling lemma is from Gabriel Dahia, ChangFreimanRuzsa, revision
dfa8b875201637ab9718569c180468a8fabf9eae. The sampling, large spectrum,
and dense Bogolyubov theorems are from Joris Roos, lean-trilinearht, revision
7b4209609e6a7fb9d9935973ee8541495f943660. Both sources use the Apache-2.0 license. -/
namespace KcFifthModel
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/


/-!
# Ruzsa's model lemma

A subset `X` of `ZMod q` with small doubling has a subset `X₁` of density `1 / s` in `X` that is
Freiman `s`-isomorphic to a subset of `ZMod m`, for any `m` with `#(s • X - s • X) ≤ m`. When
`#(X + X) ≤ κ * #X`, the Plünnecke–Ruzsa inequality allows `m ≤ κ ^ (2 * s) * #X`, so the density
of the image of `X₁` in `ZMod m` is bounded below in terms of `κ` and `s` alone.

The construction is Ruzsa's. Fix an invertible dilation `l` of `ZMod q`, which uses that `q` is
prime, and consider the integer representative `(l * x).val < q`. Splitting `Set.Ico 0 q` into `s`
intervals `Set.Ico (j * L) ((j + 1) * L)` of length `L = (q + s - 1) / s` and keeping the
interval `j` that contains the most dilated points produces `X₁` and the integer coordinate
`modelInt L j l x = (l * x).val - j * L`, which lies in `Set.Ico 0 L` and whose `s`-fold sums do
not wrap around modulo `q`. Reducing that coordinate modulo `m` is a Freiman `s`-isomorphism when
the dilation is good (`IsGoodDilation`): no nonzero element of `s • X - s • X` is dilated onto a
residue divisible by `m`. A good dilation exists by counting, because there are only
`#(s • X - s • X) ≤ m` elements to avoid and each of them rules out at most `(q - 1) / m`
dilations.

## Main statements

* `exists_subset_card_le_mul_card_isAddFreimanIso`: Ruzsa's model lemma over an arbitrary modulus
  `m` with `#(s • X - s • X) ≤ m`.
* `exists_subset_card_le_mul_card_isAddFreimanIso_of_card_add_le`: the same statement with the
  Plünnecke–Ruzsa bound `m ≤ κ ^ (2 * s) * #X` for the modulus.
-/


namespace ChangFreimanRuzsa

open Finset
open scoped Pointwise

noncomputable section

namespace RuzsaModel

variable {q m s L j : ℕ}

/-! ### Good dilations -/

/-- A dilation `l` of `ZMod q` is `m`-good for `D` when no nonzero element of `D` is dilated onto a
residue whose representative is divisible by `m`. -/
def IsGoodDilation (m : ℕ) (D : Finset (ZMod q)) (l : ZMod q) : Prop :=
  ∀ d ∈ D, d ≠ 0 → ¬ m ∣ (l * d).val

lemma IsGoodDilation.subset {D D' : Finset (ZMod q)} {l : ZMod q} (h : IsGoodDilation m D l)
    (hsub : D' ⊆ D) : IsGoodDilation m D' l := fun d hd ↦ h d (hsub hd)

/-- The nonzero residues of `ZMod q` whose canonical representative is divisible by `m`. Each
nonzero element of `D` forbids the dilations landing in this set. -/
def dvdResidues (q m : ℕ) [NeZero q] : Finset (ZMod q) :=
  univ.filter fun y ↦ y ≠ 0 ∧ m ∣ y.val

lemma mem_dvdResidues [NeZero q] {y : ZMod q} : y ∈ dvdResidues q m ↔ y ≠ 0 ∧ m ∣ y.val := by
  simp [dvdResidues]

/-- There are at most `(q - 1) / m` nonzero residues with representative divisible by `m`. -/
lemma card_dvdResidues_le (q m : ℕ) [NeZero q] : #(dvdResidues q m) ≤ (q - 1) / m := by
  suffices h : #(dvdResidues q m) ≤ #(Icc 1 ((q - 1) / m)) by simpa using h
  apply card_le_card_of_injOn (fun y ↦ y.val / m)
  · intro y hy
    obtain ⟨hy0, hdvd⟩ := mem_dvdResidues.1 hy
    have hval : 0 < y.val := ZMod.val_pos.2 hy0
    simp only [coe_Icc, Set.mem_Icc]
    exact ⟨(Nat.one_le_div_iff (Nat.pos_of_dvd_of_pos hdvd hval)).2 (Nat.le_of_dvd hval hdvd),
      Nat.div_le_div_right (by grind [ZMod.val_lt y])⟩
  · intro y hy z hz hyz
    obtain ⟨-, hy⟩ := mem_dvdResidues.1 hy
    obtain ⟨-, hz⟩ := mem_dvdResidues.1 hz
    apply ZMod.val_injective q
    rw [← Nat.div_mul_cancel hy, ← Nat.div_mul_cancel hz]
    exact congrArg (· * m) hyz

/-- The dilations `l` that send some nonzero `d ∈ D` into `dvdResidues q m`. -/
def forbiddenDilations [NeZero q] (m : ℕ) (D : Finset (ZMod q)) : Finset (ZMod q) :=
  (D.erase 0).biUnion fun d ↦ (dvdResidues q m).image (· * d⁻¹)

lemma card_forbiddenDilations_le [NeZero q] (m : ℕ) (D : Finset (ZMod q)) :
    #(forbiddenDilations m D) ≤ #(D.erase 0) * #(dvdResidues q m) := by
  apply card_biUnion_le.trans
  simpa using sum_le_card_nsmul _ _ _ fun d _ ↦ card_image_le

/-- If `0 ∈ D` and `#D ≤ m`, fewer than `q - 1` dilations are forbidden. -/
lemma card_forbiddenDilations_lt [NeZero q] (hq : 2 ≤ q) {D : Finset (ZMod q)} (h0 : 0 ∈ D)
    (hD : #D ≤ m) : #(forbiddenDilations m D) < q - 1 := by
  have h := card_forbiddenDilations_le m D
  rw [card_erase_of_mem h0] at h
  rcases Nat.eq_zero_or_pos #(dvdResidues q m) with hK | hK
  · grind
  · have hKm : #(dvdResidues q m) * m ≤ q - 1 :=
      (Nat.mul_le_mul_right m (card_dvdResidues_le q m)).trans (Nat.div_mul_le_self _ _)
    grind [Nat.mul_le_mul_right #(dvdResidues q m) (Nat.sub_le_sub_right hD 1),
      Nat.sub_one_mul m #(dvdResidues q m)]

/-- A nonzero dilation outside `forbiddenDilations m D` is good. -/
lemma isGoodDilation_of_notMem_forbiddenDilations [Fact q.Prime] {D : Finset (ZMod q)}
    {l : ZMod q} (hl : l ≠ 0) (hlD : l ∉ forbiddenDilations m D) : IsGoodDilation m D l := by
  intro d hd hd0 hdvd
  apply hlD
  rw [forbiddenDilations, mem_biUnion]
  refine ⟨d, mem_erase.2 ⟨hd0, hd⟩, mem_image.2 ⟨l * d, ?_, mul_inv_cancel_right₀ hd0 l⟩⟩
  exact mem_dvdResidues.2 ⟨mul_ne_zero hl hd0, hdvd⟩

/-- A set `D` of at most `m` residues, containing `0`, admits a nonzero dilation that maps no
nonzero element of `D` onto a multiple of `m`.

A nonzero `d ∈ D` forbids only the dilations `l` with `l * d ∈ dvdResidues q m`, of which there
are at most `(q - 1) / m`, so at most `(#D - 1) * ((q - 1) / m) < q - 1` dilations are forbidden
altogether. -/
lemma exists_isGoodDilation (hq : q.Prime) {D : Finset (ZMod q)} (h0 : 0 ∈ D) (hD : #D ≤ m) :
    ∃ l : ZMod q, l ≠ 0 ∧ IsGoodDilation m D l := by
  have := Fact.mk hq
  obtain ⟨l, hl, hlD⟩ := exists_mem_notMem_of_card_lt_card
    (s := forbiddenDilations m D) (t := univ.erase 0)
    (by simpa using card_forbiddenDilations_lt hq.two_le h0 hD)
  exact ⟨l, ne_of_mem_erase hl,
    isGoodDilation_of_notMem_forbiddenDilations (ne_of_mem_erase hl) hlD⟩

/-! ### The model map -/

/-- The integer coordinate of the Ruzsa model: the representative of the dilated point, translated
so that the selected interval `Set.Ico (j * L) ((j + 1) * L)` starts at `0`. -/
def modelInt (L j : ℕ) (l x : ZMod q) : ℤ := ((l * x).val : ℤ) - j * L

/-- The Ruzsa model map: the integer coordinate `modelInt`, read in `ZMod m`. -/
def modelMap (m L j : ℕ) (l x : ZMod q) : ZMod m := (modelInt L j l x : ZMod m)

/-- The model coordinate of a point of the interval `j` is nonnegative. -/
lemma modelInt_nonneg {l x : ZMod q} (hx : (l * x).val / L = j) : 0 ≤ modelInt L j l x := by
  subst hx
  grind [modelInt, Nat.div_mul_le_self (l * x).val L]

/-- The model coordinate of a point of the interval `j` is smaller than the length `L`. -/
lemma modelInt_le (hL : 0 < L) {l x : ZMod q} (hx : (l * x).val / L = j) :
    modelInt L j l x ≤ L - 1 := by
  subst hx
  grind [modelInt, Nat.lt_div_mul_add (a := (l * x).val) hL]

/-- Read back in `ZMod q`, the model coordinate is the dilated point translated by `-(j * L)`. -/
lemma intCast_modelInt [NeZero q] (L j : ℕ) (l x : ZMod q) :
    (modelInt L j l x : ZMod q) = l * x - j * L := by
  simp [modelInt]

/-- The sum of the model coordinates of a multiset `σ`, read back in `ZMod q`, is
`l * σ.sum - card σ * (j * L)`. -/
lemma intCast_modelInt_sum [NeZero q] (L j : ℕ) (l : ZMod q) (σ : Multiset (ZMod q)) :
    ((σ.map (modelInt L j l)).sum : ZMod q) = l * σ.sum - Multiset.card σ * (j * L) := by
  induction σ using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.card_cons, Int.cast_add,
      intCast_modelInt, ih]
    push_cast
    ring

/-- For two multisets of the same size, the difference of the sums of their model coordinates is
congruent to the dilated difference of their sums modulo `q`. -/
lemma intCast_modelInt_sum_sub [NeZero q] (L j : ℕ) (l : ZMod q) {σ τ : Multiset (ZMod q)}
    (h : Multiset.card σ = Multiset.card τ) :
    (((σ.map (modelInt L j l)).sum - (τ.map (modelInt L j l)).sum : ℤ) : ZMod q) =
      l * (σ.sum - τ.sum) := by
  rw [Int.cast_sub, intCast_modelInt_sum, intCast_modelInt_sum, h]
  ring

/-- The model map is the integer coordinate read modulo `m`, so its multiset sums agree. -/
lemma intCast_modelInt_sum_eq_modelMap_sum (m L j : ℕ) (l : ZMod q) (σ : Multiset (ZMod q)) :
    ((σ.map (modelInt L j l)).sum : ZMod m) = (σ.map (modelMap m L j l)).sum := by
  induction σ using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [modelMap, ih]

/-- The sum of `n` elements of `A` lies in the `n`-fold sumset of `A`. -/
lemma multiset_sum_mem_nsmul {G : Type*} [AddCommMonoid G] [DecidableEq G] {A : Finset G}
    {σ : Multiset G} (hσ : ∀ x ∈ σ, x ∈ A) : σ.sum ∈ Multiset.card σ • A := by
  induction σ using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, succ_nsmul']
    exact add_mem_add (hσ a (Multiset.mem_cons_self a t))
      (ih fun x hx ↦ hσ x (Multiset.mem_cons_of_mem hx))

/-- A good dilation forbids divisibility by `m` of the representative of a dilated nonzero
element, in the form used at the two signs of a difference of model sums. -/
lemma not_dvd_of_isGoodDilation [NeZero q] {D : Finset (ZMod q)} {l d : ZMod q}
    (hgood : IsGoodDilation m D l) (hd : d ∈ D) (hd0 : d ≠ 0) {u : ℤ} (hu0 : 0 < u)
    (huq : u < q) (hcong : (u : ZMod q) = l * d) : ¬ (m : ℤ) ∣ u := by
  intro hdvd
  refine hgood d hd hd0 (Int.natCast_dvd_natCast.1 ?_)
  rw [← hcong, ZMod.val_intCast, Int.emod_eq_of_lt hu0.le huq]
  exact hdvd

/-- The sum of the model coordinates of a multiset of elements of a single interval is
nonnegative. -/
lemma modelInt_sum_nonneg {A : Finset (ZMod q)} {l : ZMod q}
    (hA : ∀ x ∈ A, (l * x).val / L = j) {ρ : Multiset (ZMod q)} (hρ : ∀ x ∈ ρ, x ∈ A) :
    0 ≤ (ρ.map (modelInt L j l)).sum := by
  apply Multiset.sum_nonneg
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
  exact modelInt_nonneg (hA x (hρ x hx))

/-- The sum of the model coordinates of a multiset `ρ` of elements of a single interval is at most
`card ρ * (L - 1)`. -/
lemma modelInt_sum_le {A : Finset (ZMod q)} {l : ZMod q} (hL : 0 < L)
    (hA : ∀ x ∈ A, (l * x).val / L = j) {ρ : Multiset (ZMod q)} (hρ : ∀ x ∈ ρ, x ∈ A) :
    (ρ.map (modelInt L j l)).sum ≤ Multiset.card ρ * (L - 1 : ℤ) := by
  refine (Multiset.sum_le_card_nsmul _ (L - 1 : ℤ) ?_).trans_eq (by simp)
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
  exact modelInt_le hL (hA x (hρ x hx))

/-- For multisets of `s` elements of a single interval, with `s * L < q + s`, the difference of the
sums of model coordinates has absolute value less than `q`. -/
lemma abs_modelInt_sum_sub_lt {A : Finset (ZMod q)} {l : ZMod q} (hL : 0 < L)
    (hLwrap : s * L < q + s) (hA : ∀ x ∈ A, (l * x).val / L = j)
    {σ τ : Multiset (ZMod q)} (hσ : ∀ x ∈ σ, x ∈ A) (hτ : ∀ x ∈ τ, x ∈ A)
    (hcσ : Multiset.card σ = s) (hcτ : Multiset.card τ = s) :
    |(σ.map (modelInt L j l)).sum - (τ.map (modelInt L j l)).sum| < q := by
  rw [abs_lt]
  constructor <;> grind [modelInt_sum_le hL hA hσ, modelInt_sum_le hL hA hτ,
    modelInt_sum_nonneg hA hσ, modelInt_sum_nonneg hA hτ]

/-- For multisets `σ`, `τ` of `s` elements of a single interval with distinct sums, a positive
difference of the sums of model coordinates is not divisible by `m` when the dilation is good. -/
lemma not_dvd_modelInt_sum_sub_of_pos [NeZero q] {A : Finset (ZMod q)} {l : ZMod q} (hL : 0 < L)
    (hLwrap : s * L < q + s) (hA : ∀ x ∈ A, (l * x).val / L = j)
    (hgood : IsGoodDilation m (s • A - s • A) l) {σ τ : Multiset (ZMod q)}
    (hσ : ∀ x ∈ σ, x ∈ A) (hτ : ∀ x ∈ τ, x ∈ A) (hcσ : Multiset.card σ = s)
    (hcτ : Multiset.card τ = s) (hne : σ.sum ≠ τ.sum)
    (hpos : 0 < (σ.map (modelInt L j l)).sum - (τ.map (modelInt L j l)).sum) :
    ¬ (m : ℤ) ∣ (σ.map (modelInt L j l)).sum - (τ.map (modelInt L j l)).sum := by
  refine not_dvd_of_isGoodDilation hgood (sub_mem_sub (hcσ ▸ multiset_sum_mem_nsmul hσ)
    (hcτ ▸ multiset_sum_mem_nsmul hτ)) (sub_ne_zero.2 hne) hpos ?_
    (intCast_modelInt_sum_sub L j l (hcσ.trans hcτ.symm))
  exact (le_abs_self _).trans_lt (abs_modelInt_sum_sub_lt hL hLwrap hA hσ hτ hcσ hcτ)

/-- For multisets `σ`, `τ` of `s` elements of `A`, the difference of the two sums of model
coordinates is divisible by `m` if and only if the two multiset sums agree in `ZMod q`.

Both implications use that the difference of the two integer sums has absolute value less than
`q`. It is congruent to `l * (σ.sum - τ.sum)` modulo `q`, hence vanishes when the sums agree.
Conversely, a nonzero difference divisible by `m` would exhibit a nonzero element of
`s • A - s • A` dilated onto a multiple of `m`, which a good dilation forbids. -/
lemma dvd_modelInt_sum_sub_iff [NeZero q] {A : Finset (ZMod q)} {l : ZMod q} (hl : IsUnit l)
    (hL : 0 < L) (hLwrap : s * L < q + s) (hA : ∀ x ∈ A, (l * x).val / L = j)
    (hgood : IsGoodDilation m (s • A - s • A) l) {σ τ : Multiset (ZMod q)}
    (hσ : ∀ x ∈ σ, x ∈ A) (hτ : ∀ x ∈ τ, x ∈ A) (hcσ : Multiset.card σ = s)
    (hcτ : Multiset.card τ = s) :
    (m : ℤ) ∣ (σ.map (modelInt L j l)).sum - (τ.map (modelInt L j l)).sum ↔ σ.sum = τ.sum := by
  constructor
  · intro hdvd
    by_contra hne
    rcases lt_trichotomy ((σ.map (modelInt L j l)).sum - (τ.map (modelInt L j l)).sum) 0 with
      hneg | hzero | hpos
    · exact not_dvd_modelInt_sum_sub_of_pos hL hLwrap hA hgood hτ hσ hcτ hcσ (Ne.symm hne)
        (by grind) (dvd_sub_comm.1 hdvd)
    · apply hne
      rw [← sub_eq_zero, ← hl.mul_right_eq_zero,
        ← intCast_modelInt_sum_sub L j l (hcσ.trans hcτ.symm), hzero, Int.cast_zero]
    · exact not_dvd_modelInt_sum_sub_of_pos hL hLwrap hA hgood hσ hτ hcσ hcτ hne hpos hdvd
  · intro heq
    have hq : (q : ℤ) ∣ (σ.map (modelInt L j l)).sum - (τ.map (modelInt L j l)).sum := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, intCast_modelInt_sum_sub L j l (hcσ.trans hcτ.symm),
        heq, sub_self, mul_zero]
    simp [Int.eq_zero_of_abs_lt_dvd hq (abs_modelInt_sum_sub_lt hL hLwrap hA hσ hτ hcσ hcτ)]

/-- For multisets `σ`, `τ` of `s` elements of `A`, the sums of their images under the model map
agree if and only if their sums agree. -/
lemma modelMap_sum_eq_iff [NeZero q] {A : Finset (ZMod q)} {l : ZMod q} (hl : IsUnit l)
    (hL : 0 < L) (hLwrap : s * L < q + s) (hA : ∀ x ∈ A, (l * x).val / L = j)
    (hgood : IsGoodDilation m (s • A - s • A) l) {σ τ : Multiset (ZMod q)}
    (hσ : ∀ x ∈ σ, x ∈ A) (hτ : ∀ x ∈ τ, x ∈ A) (hcσ : Multiset.card σ = s)
    (hcτ : Multiset.card τ = s) :
    (σ.map (modelMap m L j l)).sum = (τ.map (modelMap m L j l)).sum ↔ σ.sum = τ.sum := by
  rw [← intCast_modelInt_sum_eq_modelMap_sum, ← intCast_modelInt_sum_eq_modelMap_sum,
    ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact dvd_modelInt_sum_sub_iff hl hL hLwrap hA hgood hσ hτ hcσ hcτ

/-- For `0 < s`, the model map is injective on `A`. -/
lemma injOn_modelMap [NeZero q] {A : Finset (ZMod q)} {l : ZMod q} (hl : IsUnit l) (hs : 0 < s)
    (hL : 0 < L) (hLwrap : s * L < q + s) (hA : ∀ x ∈ A, (l * x).val / L = j)
    (hgood : IsGoodDilation m (s • A - s • A) l) : Set.InjOn (modelMap m L j l) A := by
  rintro x (hx : x ∈ A) y (hy : y ∈ A) hxy
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  simpa using (modelMap_sum_eq_iff hl hL hLwrap hA hgood
    (σ := x ::ₘ Multiset.replicate n y) (τ := y ::ₘ Multiset.replicate n y)
    (by simp [Multiset.mem_replicate, hx, hy]) (by simp [Multiset.mem_replicate, hy])
    (by simp) (by simp)).1 (by simp [hxy])

/-- On a set `A` all of whose dilates land in the same interval of length `L`, and for a good
dilation, reduction of the model coordinate modulo `m` is a Freiman `s`-isomorphism onto its
image. -/
lemma isAddFreimanIso_modelMap [NeZero q] {A : Finset (ZMod q)} {l : ZMod q} (hl : IsUnit l)
    (hs : 0 < s) (hL : 0 < L) (hLwrap : s * L < q + s) (hA : ∀ x ∈ A, (l * x).val / L = j)
    (hgood : IsGoodDilation m (s • A - s • A) l) :
    IsAddFreimanIso s (A : Set (ZMod q)) (A.image (modelMap m L j l) : Set (ZMod m))
      (modelMap m L j l) := by
  refine ⟨?_, fun σ τ hσ hτ hcσ hcτ ↦ modelMap_sum_eq_iff hl hL hLwrap hA hgood hσ hτ hcσ hcτ⟩
  rw [coe_image]
  exact (injOn_modelMap hl hs hL hLwrap hA hgood).bijOn_image

/-- For `0 < s` and `2 ≤ q`, there is an interval length `0 < L` with `q ≤ s * L < q + s`. -/
lemma exists_pos_le_mul_lt_add (hs : 0 < s) (hq : 2 ≤ q) : ∃ L, 0 < L ∧ q ≤ s * L ∧ s * L < q + s :=
  ⟨(q + s - 1) / s, (Nat.one_le_div_iff hs).2 (by grind), by
    grind [Nat.div_add_mod (q + s - 1) s, Nat.mod_lt (q + s - 1) hs], by
    grind [Nat.div_add_mod (q + s - 1) s]⟩

/-- If `s` intervals of length `L` cover `Set.Ico 0 q`, one of them contains at least a proportion
`1 / s` of the dilates of `X`. -/
lemma exists_card_le_mul_card_filter [NeZero q] (hs : 0 < s) (hL : 0 < L) (hcover : q ≤ s * L)
    (X : Finset (ZMod q)) (l : ZMod q) : ∃ j, #X ≤ s * #{x ∈ X | (l * x).val / L = j} := by
  obtain ⟨j, -, hj⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (f := fun x ↦ (l * x).val / L) (t := range s) (b := (#X : ℚ) / s)
    (fun x _ ↦ mem_range.2 ((Nat.div_lt_iff_lt_mul hL).2 ((ZMod.val_lt _).trans_le hcover)))
    ⟨0, mem_range.2 hs⟩ (by simp [field])
  refine ⟨j, ?_⟩
  rw [mul_comm]
  exact_mod_cast (div_le_iff₀ (by positivity : (0 : ℚ) < s)).1 hj

end RuzsaModel

open RuzsaModel

/-- **Ruzsa's model lemma.** A nonempty `X : Finset (ZMod q)`, `q` prime, has a subset `X₁` of
density at least `1 / s` which is Freiman `s`-isomorphic to a subset of `ZMod m`, for any modulus
`m` with `#(s • X - s • X) ≤ m`.

Only the invertibility of the dilation uses that `q` is prime. -/
lemma exists_subset_card_le_mul_card_isAddFreimanIso {q s m : ℕ} (hq : q.Prime) (hs : 0 < s)
    {X : Finset (ZMod q)} (hX : X.Nonempty) (hm : #(s • X - s • X) ≤ m) :
    ∃ X₁ ⊆ X, #X ≤ s * #X₁ ∧ ∃ φ : ZMod q → ZMod m,
      IsAddFreimanIso s (X₁ : Set (ZMod q)) (X₁.image φ : Set (ZMod m)) φ := by
  have := Fact.mk hq
  obtain ⟨l, hl0, hgood⟩ := exists_isGoodDilation hq hX.nsmul.zero_mem_sub hm
  obtain ⟨L, hL, hcover, hwrap⟩ := exists_pos_le_mul_lt_add hs hq.two_le
  obtain ⟨j, hj⟩ := exists_card_le_mul_card_filter hs hL hcover X l
  refine ⟨_, filter_subset _ _, hj, modelMap m L j l,
    isAddFreimanIso_modelMap (isUnit_iff_ne_zero.2 hl0) hs hL hwrap (by simp) (hgood.subset ?_)⟩
  gcongr
  all_goals exact filter_subset _ _

/-- Ruzsa's model lemma with the Plünnecke–Ruzsa bound on the modulus. If `#(X + X) ≤ κ * #X`,
the model group can be taken of size at most `κ ^ (2 * s) * #X`. The image of `X₁` then has
density at least `(s * κ ^ (2 * s))⁻¹` in `ZMod m`, a bound independent of `q`. -/
lemma exists_subset_card_le_mul_card_isAddFreimanIso_of_card_add_le {q s : ℕ} {κ : ℝ}
    (hq : q.Prime) (hs : 0 < s) {X : Finset (ZMod q)} (hX : X.Nonempty)
    (hXX : #(X + X) ≤ κ * #X) :
    ∃ (m : ℕ) (X₁ : Finset (ZMod q)) (φ : ZMod q → ZMod m),
      0 < m ∧ m ≤ κ ^ (2 * s) * #X ∧ X₁ ⊆ X ∧ #X ≤ s * #X₁ ∧
      IsAddFreimanIso s (X₁ : Set (ZMod q)) (X₁.image φ : Set (ZMod m)) φ := by
  obtain ⟨X₁, hX₁, hcard, φ, hφ⟩ :=
    exists_subset_card_le_mul_card_isAddFreimanIso hq hs hX le_rfl
  refine ⟨#(s • X - s • X), X₁, φ, card_pos.2 ⟨0, hX.nsmul.zero_mem_sub⟩, ?_, hX₁, hcard, hφ⟩
  have h := (NNRat.cast_le (K := ℝ)).2 (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hX X s s)
  push_cast at h
  refine h.trans ?_
  rw [two_mul]
  gcongr
  exact (div_le_iff₀ (Nat.cast_pos.2 hX.card_pos)).2 hXX

end

end ChangFreimanRuzsa
/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/


/-!
# Khintchine inequality and empirical sampling

This file was automatically generated by Codex.

The Khintchine upper moment inequality for finite sums in real or complex
inner product spaces, two independent sign randomizations, and the empirical
sampling estimate for complex functions on arbitrary finite abelian groups.
For exponent p at least two and n positive independent uniform samples, the
expected pth power of the normalized Lp sampling error is at most
(4 sqrt(p/n) times the Lp norm of the function) to the pth power.
All statements and supporting definitions use only Mathlib and this module.
The sampling theorem is extended to the Croot-Sisask almost-period argument
using Markov's inequality, diagonal tuple fibers and translation invariance.
Probability-normalized Fourier inversion and Parseval give the general
trilinear correlation extraction estimate used by the finite inverse theorem.

Verified source: blueprint/formalization_blueprint.tex, lem:finite-fourier,
lines 177-209. The proof uses independent-copy symmetrization, the Khintchine
inequality and finite probability-space norm inequalities. The upper-moment
proof is adapted from ../lean-variationalsw as attributed below.
-/


section

namespace Auto
open Filter Polynomial MeasureTheory
open scoped Topology BigOperators ENNReal ComplexConjugate

/-- Probability-counting expectation written as a finite sum. -/
noncomputable def finiteAverage {G : Type*} [Fintype G] (f : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x, f x

/-- Probability-normalized convolution, with the source's subtraction convention. -/
noncomputable def finiteConvolution {G : Type*} [Fintype G] [AddGroup G]
    (f g : G → ℂ) (x : G) : ℂ := finiteAverage (fun y => f y * g (x - y))

section Signs
variable {ι : Type*} [DecidableEq ι]

/-! The following sign-moment helpers are adapted from
`../lean-variationalsw/VariationalSW/Auto/KhintchineInequality.lean`
(Copyright 2026 Joris Roos, Apache 2.0; original author Claude).
Only the upper-moment argument is needed here. -/
/-- The Rademacher signed sum `∑_{i ∈ s} ε_i v_i` attached to the sign pattern `u ⊆ s`:
`ε_i = 1` if `i ∈ u` and `ε_i = -1` otherwise. -/
def rademacherSum {G : Type*} [AddCommGroup G] (s u : Finset ι) (v : ι → G) : G :=
  ∑ i ∈ s, if i ∈ u then v i else -v i

/-- The uniform average `2^{-|s|} ∑_{u ⊆ s} F u` over all sign patterns on `s`. -/
noncomputable def rademacherMean (s : Finset ι) (F : Finset ι → ℝ) : ℝ :=
  (2 ^ s.card : ℝ)⁻¹ * ∑ u ∈ s.powerset, F u

/-- Adding a new index `a` with sign `-1`. -/
theorem rademacherSum_insert_of_subset {G : Type*} [AddCommGroup G] {s u : Finset ι} {a : ι}
    (ha : a ∉ s) (hu : u ⊆ s) (v : ι → G) :
    rademacherSum (insert a s) u v = -v a + rademacherSum s u v := by
  have hau : a ∉ u := fun h => ha (hu h)
  unfold rademacherSum
  rw [Finset.sum_insert ha]
  simp [hau]

/-- Adding a new index `a` with sign `+1`. -/
theorem rademacherSum_insert_insert {G : Type*} [AddCommGroup G] {s u : Finset ι} {a : ι}
    (ha : a ∉ s) (v : ι → G) :
    rademacherSum (insert a s) (insert a u) v = v a + rademacherSum s u v := by
  unfold rademacherSum
  rw [Finset.sum_insert ha]
  simp only [Finset.mem_insert_self, ↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hia : i ≠ a := fun h => ha (h ▸ hi)
  simp [Finset.mem_insert, hia]

end Signs

/-- Real two-point inequality driving the upper moment bound:
if `w² ≤ 4PA` and `4m ≤ c + 3`, `1 ≤ c`, then
`(P+A+w)^m + (P+A-w)^m ≤ 2 (P + cA)^m`. -/
theorem two_point_pow_aux {P A w c : ℝ} (hP : 0 ≤ P) (hA : 0 ≤ A) (hw : w ^ 2 ≤ 4 * P * A)
    (hc : 1 ≤ c) (hQ : 0 < P + c * A) :
    ∀ m : ℕ, 4 * (m : ℝ) ≤ c + 3 →
      (P + A + w) ^ m + (P + A - w) ^ m ≤ 2 * (P + c * A) ^ m ∧
        (P + c * A) * (w * ((P + A + w) ^ m - (P + A - w) ^ m)) ≤
          2 * m * w ^ 2 * (P + c * A) ^ m := by
  set Q := P + c * A with hQdef
  set u := P + A with hudef
  have huQ : u ≤ Q := by nlinarith only [hA, hc]
  have hu : 0 ≤ u := by positivity
  intro m
  induction m with
  | zero => intro _; norm_num
  | succ m ih =>
    intro hm
    have hm' : 4 * (m : ℝ) ≤ c + 3 := by push_cast at hm; linarith
    obtain ⟨hF, hG⟩ := ih hm'
    have hQm : 0 ≤ Q ^ m := pow_nonneg hQ.le m
    have hstep1 : (u + w) ^ (m + 1) + (u - w) ^ (m + 1) =
        u * ((u + w) ^ m + (u - w) ^ m) + w * ((u + w) ^ m - (u - w) ^ m) := by ring
    have hstep2 : (u + w) ^ (m + 1) - (u - w) ^ (m + 1) =
        u * ((u + w) ^ m - (u - w) ^ m) + w * ((u + w) ^ m + (u - w) ^ m) := by ring
    have hmc : 4 * (m : ℝ) + 1 ≤ c := by push_cast at hm; linarith
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    constructor
    · -- Q * F_{m+1} ≤ 2 Q^{m+2}
      have key : Q * ((u + w) ^ (m + 1) + (u - w) ^ (m + 1)) ≤ Q * (2 * Q ^ (m + 1)) := by
        rw [hstep1]
        have h1 : Q * (u * ((u + w) ^ m + (u - w) ^ m)) ≤ Q * (u * (2 * Q ^ m)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF hu) hQ.le
        have h2 : u * Q + m * w ^ 2 ≤ Q ^ 2 := by
          have : m * w ^ 2 ≤ m * (4 * P * A) := mul_le_mul_of_nonneg_left hw hm0
          have hPA : 0 ≤ P * A := mul_nonneg hP hA
          have hcc : c ≤ c * c := by nlinarith only [hc]
          have hid : Q ^ 2 - u * Q - m * (4 * P * A) =
              (c - 4 * m - 1) * (P * A) + (c * c - c) * A ^ 2 := by
            rw [hQdef, hudef]; ring
          nlinarith only [mul_le_mul_of_nonneg_left hmc hPA,
              mul_le_mul_of_nonneg_left hcc (sq_nonneg A), hw]
        have : Q * (u * ((u + w) ^ m + (u - w) ^ m)) + Q * (w * ((u + w) ^ m - (u - w) ^ m))
            ≤ Q * (u * (2 * Q ^ m)) + 2 * m * w ^ 2 * Q ^ m := by
          linarith
        calc Q * (u * ((u + w) ^ m + (u - w) ^ m) + w * ((u + w) ^ m - (u - w) ^ m))
            = Q * (u * ((u + w) ^ m + (u - w) ^ m)) + Q * (w * ((u + w) ^ m - (u - w) ^ m)) := by
              ring
          _ ≤ Q * (u * (2 * Q ^ m)) + 2 * m * w ^ 2 * Q ^ m := this
          _ = 2 * Q ^ m * (u * Q + m * w ^ 2) := by ring
          _ ≤ 2 * Q ^ m * (Q ^ 2) := by
              exact mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = Q * (2 * Q ^ (m + 1)) := by ring
      exact le_of_mul_le_mul_left key hQ
    · rw [hstep2]
      have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
      have h1 : u * (Q * (w * ((u + w) ^ m - (u - w) ^ m))) ≤ u * (2 * m * w ^ 2 * Q ^ m) :=
        mul_le_mul_of_nonneg_left hG hu
      have h2 : Q * w ^ 2 * ((u + w) ^ m + (u - w) ^ m) ≤ Q * w ^ 2 * (2 * Q ^ m) :=
        mul_le_mul_of_nonneg_left hF (mul_nonneg hQ.le hw2)
      have h3 : u * (2 * m * w ^ 2 * Q ^ m) ≤ Q * (2 * m * w ^ 2 * Q ^ m) :=
        mul_le_mul_of_nonneg_right huQ (by positivity)
      calc Q * (w * (u * ((u + w) ^ m - (u - w) ^ m) + w * ((u + w) ^ m + (u - w) ^ m)))
          = u * (Q * (w * ((u + w) ^ m - (u - w) ^ m))) +
              Q * w ^ 2 * ((u + w) ^ m + (u - w) ^ m) := by ring
        _ ≤ Q * (2 * m * w ^ 2 * Q ^ m) + Q * w ^ 2 * (2 * Q ^ m) := by linarith
        _ = 2 * ((m + 1 : ℕ) : ℝ) * w ^ 2 * Q ^ (m + 1) := by push_cast; ring

section Vectors
variable {ι : Type*} [DecidableEq ι]
variable (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
include 𝕜

/-- Two-point inequality in an inner product space:
`(‖x+a‖²+μ)^n + (‖x-a‖²+μ)^n ≤ 2 (‖x‖²+μ+c‖a‖²)^n` whenever `1 ≤ c` and `4n ≤ c+3`. -/
theorem two_point_norm_pow (x a : H) {μ c : ℝ} (hμ : 0 ≤ μ) (hc : 1 ≤ c) (n : ℕ)
    (hn : 4 * (n : ℝ) ≤ c + 3) :
    (‖x + a‖ ^ 2 + μ) ^ n + (‖x - a‖ ^ 2 + μ) ^ n ≤ 2 * (‖x‖ ^ 2 + μ + c * ‖a‖ ^ 2) ^ n := by
  have hadd := norm_add_sq (𝕜 := 𝕜) x a
  have hsub := norm_sub_sq (𝕜 := 𝕜) x a
  set t := RCLike.re (inner 𝕜 x a) with ht
  have htle : t ^ 2 ≤ (‖x‖ * ‖a‖) ^ 2 := by
    have h1 : |t| ≤ ‖x‖ * ‖a‖ :=
      (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := 𝕜) x a)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hP : 0 ≤ ‖x‖ ^ 2 + μ := by positivity
  have hA : 0 ≤ ‖a‖ ^ 2 := by positivity
  have hw : (2 * t) ^ 2 ≤ 4 * (‖x‖ ^ 2 + μ) * ‖a‖ ^ 2 := by
    have : 0 ≤ μ * ‖a‖ ^ 2 := mul_nonneg hμ hA
    nlinarith only [hμ, htle]
  rcases (show 0 ≤ ‖x‖ ^ 2 + μ + c * ‖a‖ ^ 2 by positivity).lt_or_eq with hQ | hQ
  · have := (two_point_pow_aux hP hA hw hc hQ n hn).1
    have e1 : ‖x + a‖ ^ 2 + μ = ‖x‖ ^ 2 + μ + ‖a‖ ^ 2 + 2 * t := by rw [hadd]; ring
    have e2 : ‖x - a‖ ^ 2 + μ = ‖x‖ ^ 2 + μ + ‖a‖ ^ 2 - 2 * t := by rw [hsub]; ring
    rw [e1, e2]
    exact this
  · have hx : ‖x‖ ^ 2 = 0 := by nlinarith only [sq_nonneg ‖x‖, sq_nonneg ‖a‖, hμ, hc, hQ]
    have ha : ‖a‖ ^ 2 = 0 := by nlinarith only [sq_nonneg ‖x‖, sq_nonneg ‖a‖, hμ, hc, hQ]
    have hμ0 : μ = 0 := by nlinarith only [sq_nonneg ‖x‖, sq_nonneg ‖a‖, hμ, hc, hQ]
    have hx0 : x = 0 := by simpa using hx
    have ha0 : a = 0 := by simpa using ha
    subst hx0 ha0 hμ0
    rcases n with _ | n <;> norm_num

/-- Even-moment bound with a free base point: for `1 ≤ c`, `4n ≤ c+3`, `μ ≥ 0`,
`∑_{u ⊆ s} (‖x + ∑ ε_i v_i‖² + μ)^n ≤ 2^{|s|} (‖x‖² + μ + c ∑ ‖v_i‖²)^n`. -/
theorem sum_powerset_norm_sq_add_pow_le (s : Finset ι) (v : ι → H) {c : ℝ} (hc : 1 ≤ c)
    (n : ℕ) (hn : 4 * (n : ℝ) ≤ c + 3) :
    ∀ (x : H) (μ : ℝ), 0 ≤ μ →
      ∑ u ∈ s.powerset, (‖x + rademacherSum s u v‖ ^ 2 + μ) ^ n ≤
        2 ^ s.card * (‖x‖ ^ 2 + μ + c * ∑ i ∈ s, ‖v i‖ ^ 2) ^ n := by
  induction s using Finset.induction_on with
  | empty => intro x μ _; simp [rademacherSum]
  | @insert a s ha ih =>
    intro x μ hμ
    rw [Finset.sum_powerset_insert ha]
    have e1 : ∀ u ∈ s.powerset, (‖x + rademacherSum (insert a s) u v‖ ^ 2 + μ) ^ n =
        (‖(x - v a) + rademacherSum s u v‖ ^ 2 + μ) ^ n := by
      intro u hu
      rw [rademacherSum_insert_of_subset ha (Finset.mem_powerset.mp hu)]
      rw [sub_eq_add_neg, add_assoc]
    have e2 : ∀ u ∈ s.powerset, (‖x + rademacherSum (insert a s) (insert a u) v‖ ^ 2 + μ) ^ n =
        (‖(x + v a) + rademacherSum s u v‖ ^ 2 + μ) ^ n := by
      intro u _
      rw [rademacherSum_insert_insert ha]
      rw [add_assoc]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
    set S := ∑ i ∈ s, ‖v i‖ ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hμ' : 0 ≤ μ + c * S := by nlinarith only [hc, hμ, hS]
    have htp := two_point_norm_pow 𝕜 x (v a) hμ' hc n hn
    calc _ ≤ 2 ^ s.card * (‖x - v a‖ ^ 2 + μ + c * S) ^ n +
          2 ^ s.card * (‖x + v a‖ ^ 2 + μ + c * S) ^ n := add_le_add (ih _ _ hμ) (ih _ _ hμ)
      _ = 2 ^ s.card * ((‖x + v a‖ ^ 2 + (μ + c * S)) ^ n +
          (‖x - v a‖ ^ 2 + (μ + c * S)) ^ n) := by ring
      _ ≤ 2 ^ s.card * (2 * (‖x‖ ^ 2 + (μ + c * S) + c * ‖v a‖ ^ 2) ^ n) :=
          mul_le_mul_of_nonneg_left htp (by positivity)
      _ = _ := by
          rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, pow_succ]
          ring

/-- Even moments: `∑_{u ⊆ s} ‖∑ ε_i v_i‖^{2n} ≤ 2^{|s|} (c ∑ ‖v_i‖²)^n` for `1 ≤ c`, `4n ≤ c+3`. -/
theorem sum_powerset_norm_rademacherSum_pow_le (s : Finset ι) (v : ι → H) {c : ℝ}
    (hc : 1 ≤ c) (n : ℕ) (hn : 4 * (n : ℝ) ≤ c + 3) :
    ∑ u ∈ s.powerset, ‖rademacherSum s u v‖ ^ (2 * n) ≤
      2 ^ s.card * (c * ∑ i ∈ s, ‖v i‖ ^ 2) ^ n := by
  have := sum_powerset_norm_sq_add_pow_le 𝕜 s v hc n hn 0 0 le_rfl
  simpa [pow_mul] using this

/-- The explicit upper Khintchine constant `C_p = √(4 ⌈p/2⌉)`. -/
noncomputable def khintchineUpperConst (p : ℝ) : ℝ := Real.sqrt (4 * (⌈p / 2⌉₊ : ℝ))

omit 𝕜 in
/-- Positivity of the upper Khintchine constant. -/
theorem khintchineUpperConst_pos {p : ℝ} (hp : 0 < p) : 0 < khintchineUpperConst p := by
  unfold khintchineUpperConst
  have : (0 : ℝ) < ⌈p / 2⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr (half_pos hp)
  positivity

/-- Upper Khintchine inequality, `p`-th power form:
`2^{-|s|} ∑_{u ⊆ s} ‖∑ ε_i v_i‖^p ≤ (C_p (∑ ‖v_i‖²)^{1/2})^p` for `0 < p`. -/
theorem khintchine_upper_rpow (s : Finset ι) (v : ι → H) {p : ℝ} (hp : 0 < p) :
    rademacherMean s (fun u => ‖rademacherSum s u v‖ ^ p) ≤
      (khintchineUpperConst p * Real.sqrt (∑ i ∈ s, ‖v i‖ ^ 2)) ^ p := by
  set n := ⌈p / 2⌉₊ with hndef
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (half_pos hp)).ne'
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set c : ℝ := 4 * (n : ℝ) with hcdef
  have hc : 1 ≤ c := by linarith only [hn1']
  have hnc : 4 * (n : ℝ) ≤ c + 3 := by linarith
  set S := ∑ i ∈ s, ‖v i‖ ^ 2 with hSdef
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  set N : ℝ := 2 ^ s.card with hNdef
  have hN : 0 < N := by positivity
  have heven := sum_powerset_norm_rademacherSum_pow_le 𝕜 s v hc n hnc
  set q : ℝ := 2 * n / p with hqdef
  have hpn : p ≤ 2 * n := by
    have := Nat.le_ceil (p / 2)
    rw [← hndef] at this
    linarith only [this]
  have hq : 1 ≤ q := by rw [hqdef, le_div_iff₀ hp]; linarith
  have hq0 : 0 < q := by linarith
  have hw : ∑ _u ∈ s.powerset, N⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ hN.ne'
  have hpm := Real.rpow_arith_mean_le_arith_mean_rpow s.powerset (fun _ => N⁻¹)
    (fun u => ‖rademacherSum s u v‖ ^ p) (fun _ _ => (inv_pos.mpr hN).le) hw
    (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hq
  have hzq : ∀ u : Finset ι,
      (‖rademacherSum s u v‖ ^ p) ^ q = ‖rademacherSum s u v‖ ^ (2 * n) := by
    intro u
    rw [← Real.rpow_mul (norm_nonneg _), hqdef, mul_div_cancel₀ _ hp.ne', ← Real.rpow_natCast]
    push_cast; ring_nf
  simp only [hzq] at hpm
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hpm
  have hM : 0 ≤ rademacherMean s (fun u => ‖rademacherSum s u v‖ ^ p) := by
    unfold rademacherMean
    exact mul_nonneg (inv_nonneg.mpr (by positivity))
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hMq : (rademacherMean s (fun u => ‖rademacherSum s u v‖ ^ p)) ^ q ≤ (c * S) ^ n := by
    unfold rademacherMean
    refine hpm.trans ?_
    rw [inv_mul_le_iff₀ hN]
    exact heven
  have hcS : 0 ≤ c * S := by positivity
  calc rademacherMean s (fun u => ‖rademacherSum s u v‖ ^ p)
      = ((rademacherMean s (fun u => ‖rademacherSum s u v‖ ^ p)) ^ q) ^ q⁻¹ :=
        (Real.rpow_rpow_inv hM hq0.ne').symm
    _ ≤ ((c * S) ^ n) ^ q⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg hM _) hMq (inv_nonneg.mpr hq0.le)
    _ = (khintchineUpperConst p * Real.sqrt S) ^ p := by
        unfold khintchineUpperConst
        rw [← hndef, ← hcdef, ← Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow,
          ← Real.rpow_mul hcS, ← Real.rpow_natCast, ← Real.rpow_mul hcS, hqdef]
        congr 1
        field_simp

/-- Upper Khintchine inequality (Blueprint Lemma 2.6 (`lem:khintchine`), upper bound):
for vectors `v_i` in a real or complex inner product space and `0 < p < ∞`,
`(𝔼_ε ‖∑_{i ∈ s} ε_i v_i‖^p)^{1/p} ≤ C_p (∑_{i ∈ s} ‖v_i‖²)^{1/2}`, where the expectation is the
uniform average over the `2^{|s|}` sign patterns and `C_p = khintchineUpperConst p` depends
only on `p`. -/
theorem khintchine_upper (s : Finset ι) (v : ι → H) {p : ℝ} (hp : 0 < p) :
    (rademacherMean s (fun u => ‖rademacherSum s u v‖ ^ p)) ^ (1 / p) ≤
      khintchineUpperConst p * Real.sqrt (∑ i ∈ s, ‖v i‖ ^ 2) := by
  have hC := (khintchineUpperConst_pos hp).le
  have hM : 0 ≤ rademacherMean s (fun u => ‖rademacherSum s u v‖ ^ p) := by
    unfold rademacherMean
    exact mul_nonneg (inv_nonneg.mpr (by positivity))
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  calc _ ≤ ((khintchineUpperConst p * Real.sqrt (∑ i ∈ s, ‖v i‖ ^ 2)) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow hM (khintchine_upper_rpow 𝕜 s v hp) (by positivity)
    _ = _ := by rw [one_div, Real.rpow_rpow_inv (by positivity) hp.ne']

end Vectors

theorem khintchineUpperConst_le {p : ℝ} (hp : 2 ≤ p) :
    khintchineUpperConst p ≤ 2 * Real.sqrt p := by
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hc := Nat.ceil_lt_add_one (show 0 ≤ p / 2 by positivity)
  calc khintchineUpperConst p ≤ Real.sqrt (4 * p) := by
        apply Real.sqrt_le_sqrt
        linarith
    _ = 2 * Real.sqrt p := by rw [Real.sqrt_mul (by norm_num)]; norm_num

/-- The source's dimension-free sign estimate, with the absolute constant `2`. -/
theorem signs_moment_bound {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℂ) {p : ℝ} (hp : 2 ≤ p) :
    (rademacherMean s (fun u => ‖rademacherSum s u a‖ ^ p)) ^ (1 / p) ≤
      2 * Real.sqrt p * Real.sqrt (∑ i ∈ s, ‖a i‖ ^ 2) :=
  (khintchine_upper ℂ s a (by linarith)).trans
    (mul_le_mul_of_nonneg_right (khintchineUpperConst_le hp) (Real.sqrt_nonneg _))

theorem rademacherMean_mono {ι : Type*} (s : Finset ι)
    {f g : Finset ι → ℝ} (h : ∀ u ∈ s.powerset, f u ≤ g u) :
    rademacherMean s f ≤ rademacherMean s g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)

/-! Finite uniform expectations used in sampling symmetrization. -/

noncomputable def uniformMean {A E : Type*} [Fintype A] [AddCommMonoid E]
    [Module ℝ E] (f : A → E) : E := (Fintype.card A : ℝ)⁻¹ • ∑ a, f a

theorem uniformMean_const {A E : Type*} [Fintype A] [Nonempty A]
    [AddCommMonoid E] [Module ℝ E] (c : E) : uniformMean (fun _ : A => c) = c := by
  simp only [uniformMean, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

theorem uniformMean_add {A E : Type*} [Fintype A] [AddCommMonoid E]
    [Module ℝ E] (f g : A → E) :
    uniformMean (fun a => f a + g a) = uniformMean f + uniformMean g := by
  simp [uniformMean, Finset.sum_add_distrib, smul_add]

theorem uniformMean_sub {A E : Type*} [Fintype A] [AddCommGroup E]
    [Module ℝ E] (f g : A → E) :
    uniformMean (fun a => f a - g a) = uniformMean f - uniformMean g := by
  simp [uniformMean, Finset.sum_sub_distrib, smul_sub]

theorem uniformMean_sum {A I E : Type*} [Fintype A] [AddCommMonoid E]
    [Module ℝ E] (s : Finset I) (f : I → A → E) :
    uniformMean (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, uniformMean (f i) := by
  simp only [uniformMean, Finset.smul_sum]
  exact Finset.sum_comm

theorem uniformMean_smul {A E : Type*} [Fintype A] [AddCommMonoid E]
    [Module ℝ E] (c : ℝ) (f : A → E) :
    uniformMean (fun a => c • f a) = c • uniformMean f := by
  simp only [uniformMean, ← Finset.smul_sum]
  exact smul_comm _ _ _

theorem uniformMean_mono {A : Type*} [Fintype A] {f g : A → ℝ}
    (h : ∀ a, f a ≤ g a) : uniformMean f ≤ uniformMean g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => h a)) (by positivity)

theorem uniformMean_nonneg {A : Type*} [Fintype A] {f : A → ℝ}
    (h : ∀ a, 0 ≤ f a) : 0 ≤ uniformMean f := by
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun a _ => h a))

theorem uniformMean_equiv {A B E : Type*} [Fintype A] [Fintype B]
    [AddCommMonoid E] [Module ℝ E] (e : A ≃ B) (f : B → E) :
    uniformMean (fun a => f (e a)) = uniformMean f := by
  unfold uniformMean
  rw [Fintype.card_congr e, Equiv.sum_comp e]

theorem uniformMean_prod {A B E : Type*} [Fintype A] [Fintype B]
    [AddCommMonoid E] [Module ℝ E] (f : A × B → E) :
    uniformMean f = uniformMean (fun a => uniformMean (fun b => f (a, b))) := by
  simp only [uniformMean, Fintype.card_prod, Nat.cast_mul, mul_inv_rev,
    Fintype.sum_prod_type, ← Finset.smul_sum, smul_smul]
  rw [mul_comm]

theorem uniformMean_norm_rpow_le {A : Type*} [Fintype A] [Nonempty A]
    (f : A → ℂ) {p : ℝ} (hp : 1 ≤ p) :
    ‖uniformMean f‖ ^ p ≤ uniformMean (fun a => ‖f a‖ ^ p) := by
  have hcard : 0 < (Fintype.card A : ℝ) := by positivity
  have hn : ‖uniformMean f‖ ≤ uniformMean (fun a => ‖f a‖) := by
    unfold uniformMean
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  refine (Real.rpow_le_rpow (norm_nonneg _) hn (by linarith)).trans ?_
  have hw : ∑ _ : A, (Fintype.card A : ℝ)⁻¹ = 1 := by
    simp [← Nat.cast_smul_eq_nsmul ℝ, hcard.ne']
  simpa only [uniformMean, smul_eq_mul, Finset.mul_sum] using
    Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
      (fun _ : A => (Fintype.card A : ℝ)⁻¹) (fun a => ‖f a‖)
      (fun _ _ => by positivity) hw (fun _ _ => norm_nonneg _) hp

theorem uniformMean_eval {I A E : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [Nonempty A] [AddCommMonoid E] [Module ℝ E]
    (i : I) (f : A → E) : uniformMean (fun a : I → A => f (a i)) = uniformMean f := by
  rw [← uniformMean_equiv (Equiv.funSplitAt i A).symm]
  simp only [Equiv.funSplitAt_symm_apply, dite_true]
  rw [uniformMean_prod]
  simp only [uniformMean_const]

/-- Jensen's introduction of an independent copy of the entire sample. -/
theorem sampling_ghost_bound {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [Nonempty A] (f : A → ℂ) {p : ℝ} (hp : 1 ≤ p) :
    uniformMean (fun a : I → A =>
      ‖∑ i, (f (a i) - uniformMean f)‖ ^ p) ≤
    uniformMean (fun a : I → A => uniformMean (fun b : I → A =>
      ‖∑ i, (f (a i) - f (b i))‖ ^ p)) := by
  apply uniformMean_mono
  intro a
  have heq : uniformMean (fun b : I → A => ∑ i, (f (a i) - f (b i))) =
      ∑ i, (f (a i) - uniformMean f) := by
    rw [uniformMean_sum]
    simp only [uniformMean_sub, uniformMean_const, uniformMean_eval]
  rw [← heq]
  exact uniformMean_norm_rpow_le _ hp

/-- Swapping sample pairs at selected coordinates preserves the uniform distribution. -/
def samplePairSwap {I A : Type*} [DecidableEq I] (u : Finset I) :
    ((I → A) × (I → A)) ≃ ((I → A) × (I → A)) where
  toFun ab := (fun i => if i ∈ u then ab.1 i else ab.2 i,
    fun i => if i ∈ u then ab.2 i else ab.1 i)
  invFun ab := (fun i => if i ∈ u then ab.1 i else ab.2 i,
    fun i => if i ∈ u then ab.2 i else ab.1 i)
  left_inv ab := by ext i <;> dsimp <;> split_ifs <;> rfl
  right_inv ab := by ext i <;> dsimp <;> split_ifs <;> rfl

theorem samplePairSwap_difference {I A : Type*} [Fintype I] [DecidableEq I]
    (u : Finset I) (f : A → ℂ) (ab : (I → A) × (I → A)) :
    (∑ i, (f ((samplePairSwap u ab).1 i) - f ((samplePairSwap u ab).2 i))) =
      rademacherSum Finset.univ u (fun i => f (ab.1 i) - f (ab.2 i)) := by
  apply Finset.sum_congr rfl
  intro i _
  dsimp [samplePairSwap]
  split_ifs <;> simp

theorem uniformMean_rademacherMean_comm {A I : Type*} [Fintype A]
    (s : Finset I) (f : A → Finset I → ℝ) :
    uniformMean (fun a => rademacherMean s (f a)) =
      rademacherMean s (fun u => uniformMean (fun a => f a u)) := by
  simp only [uniformMean, rademacherMean, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem rademacherMean_const {I : Type*} (s : Finset I) (c : ℝ) :
    rademacherMean s (fun _ => c) = c := by
  simp [rademacherMean, Finset.card_powerset]

theorem sampling_sign_symmetrization {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] (f : A → ℂ) (p : ℝ) :
    uniformMean (fun a : I → A => uniformMean (fun b : I → A =>
      ‖∑ i, (f (a i) - f (b i))‖ ^ p)) =
    uniformMean (fun ab : (I → A) × (I → A) =>
      rademacherMean Finset.univ (fun u =>
        ‖rademacherSum Finset.univ u (fun i => f (ab.1 i) - f (ab.2 i))‖ ^ p)) := by
  rw [← uniformMean_prod (fun ab : (I → A) × (I → A) =>
    ‖∑ i, (f (ab.1 i) - f (ab.2 i))‖ ^ p), uniformMean_rademacherMean_comm]
  have heq (u : Finset I) :
      uniformMean (fun ab : (I → A) × (I → A) =>
        ‖rademacherSum Finset.univ u (fun i => f (ab.1 i) - f (ab.2 i))‖ ^ p) =
      uniformMean (fun ab : (I → A) × (I → A) =>
        ‖∑ i, (f (ab.1 i) - f (ab.2 i))‖ ^ p) := by
    simpa only [samplePairSwap_difference] using uniformMean_equiv (samplePairSwap u)
      (fun ab : (I → A) × (I → A) => ‖∑ i, (f (ab.1 i) - f (ab.2 i))‖ ^ p)
  simp only [heq, rademacherMean_const]

theorem signs_moment_le_sum_rpow {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℂ) {p : ℝ} (hp : 2 ≤ p) :
    rademacherMean Finset.univ (fun u => ‖rademacherSum Finset.univ u a‖ ^ p) ≤
      khintchineUpperConst p ^ p * (Fintype.card I : ℝ) ^ (p / 2 - 1) *
        ∑ i, ‖a i‖ ^ p := by
  have hC := (khintchineUpperConst_pos (show 0 < p by linarith)).le
  refine (khintchine_upper_rpow ℂ Finset.univ a (by linarith)).trans ?_
  rw [Real.mul_rpow hC (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (Finset.sum_nonneg (fun i _ => sq_nonneg ‖a i‖))]
  have heq : (1 / 2 : ℝ) * p = p / 2 := by ring
  rw [heq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ
    (f := fun i => ‖a i‖ ^ 2) (show 1 ≤ p / 2 by linarith) (fun i _ => sq_nonneg _)
  convert h using 1
  simp only [Finset.card_univ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  push_cast
  ring

theorem norm_sub_rpow_le (a b : ℂ) {p : ℝ} (hp : 1 ≤ p) :
    ‖a - b‖ ^ p ≤ (2 : ℝ) ^ (p - 1) * (‖a‖ ^ p + ‖b‖ ^ p) := by
  refine (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le a b) (by linarith)).trans ?_
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ
    (f := fun i : Fin 2 => if i = 0 then ‖a‖ else ‖b‖) hp
    (fun i _ => by split_ifs <;> positivity)
  simpa [Fin.sum_univ_two] using h

theorem uniformMean_comm {A B E : Type*} [Fintype A] [Fintype B]
    [AddCommMonoid E] [Module ℝ E] (f : A → B → E) :
    uniformMean (fun a => uniformMean (f a)) =
      uniformMean (fun b => uniformMean (fun a => f a b)) := by
  simp only [uniformMean, ← Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, mul_comm]

theorem sample_difference_moment {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [Nonempty A] (f : A → ℂ) (i : I) {p : ℝ} (hp : 1 ≤ p) :
    uniformMean (fun ab : (I → A) × (I → A) =>
      ‖f (ab.1 i) - f (ab.2 i)‖ ^ p) ≤
        (2 : ℝ) ^ p * uniformMean (fun a => ‖f a‖ ^ p) := by
  refine (uniformMean_mono (fun ab : (I → A) × (I → A) =>
    norm_sub_rpow_le (f (ab.1 i)) (f (ab.2 i)) hp)).trans_eq ?_
  change uniformMean (fun ab : (I → A) × (I → A) =>
    (2 : ℝ) ^ (p - 1) • (‖f (ab.1 i)‖ ^ p + ‖f (ab.2 i)‖ ^ p)) = _
  rw [uniformMean_smul, uniformMean_add]
  rw [uniformMean_prod (fun ab : (I → A) × (I → A) => ‖f (ab.1 i)‖ ^ p),
    uniformMean_prod (fun ab : (I → A) × (I → A) => ‖f (ab.2 i)‖ ^ p)]
  simp only [uniformMean_const, smul_eq_mul]
  rw [uniformMean_eval i (fun a => ‖f a‖ ^ p)]
  rw [Real.rpow_sub (by norm_num), Real.rpow_one]
  ring

/-- Centered sums of independent uniform samples have square-root sample-size growth. -/
theorem sampling_sum_moment_bound {I A : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype A] [Nonempty A] (f : A → ℂ) {p : ℝ} (hp : 2 ≤ p) :
    uniformMean (fun a : I → A => ‖∑ i, (f (a i) - uniformMean f)‖ ^ p) ≤
      (2 * khintchineUpperConst p * Real.sqrt (Fintype.card I)) ^ p *
        uniformMean (fun a => ‖f a‖ ^ p) := by
  let D := khintchineUpperConst p ^ p * (Fintype.card I : ℝ) ^ (p / 2 - 1)
  have hD : 0 ≤ D := by dsimp [D, khintchineUpperConst]; positivity
  have hN : 0 < (Fintype.card I : ℝ) := by positivity
  have hC := (khintchineUpperConst_pos (show 0 < p by linarith)).le
  calc _ ≤ uniformMean (fun a : I → A => uniformMean (fun b : I → A =>
          ‖∑ i, (f (a i) - f (b i))‖ ^ p)) := sampling_ghost_bound f (by linarith)
    _ = _ := sampling_sign_symmetrization f p
    _ ≤ uniformMean (fun ab : (I → A) × (I → A) =>
          D * ∑ i, ‖f (ab.1 i) - f (ab.2 i)‖ ^ p) :=
        uniformMean_mono (fun ab => signs_moment_le_sum_rpow _ hp)
    _ = D * ∑ i, uniformMean (fun ab : (I → A) × (I → A) =>
          ‖f (ab.1 i) - f (ab.2 i)‖ ^ p) := by
        change uniformMean (fun ab : (I → A) × (I → A) =>
          D • ∑ i, ‖f (ab.1 i) - f (ab.2 i)‖ ^ p) = _
        rw [uniformMean_smul, uniformMean_sum, smul_eq_mul]
    _ ≤ D * ∑ _ : I, ((2 : ℝ) ^ p * uniformMean (fun a => ‖f a‖ ^ p)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ =>
          sample_difference_moment f i (by linarith))) hD
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, D]
        rw [Real.mul_rpow (mul_nonneg (by norm_num) hC) (Real.sqrt_nonneg _),
          Real.mul_rpow (by norm_num) hC, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hN.le, Real.rpow_sub hN, Real.rpow_one]
        have he : (1 / 2 : ℝ) * p = p / 2 := by ring
        rw [he]
        field_simp

theorem sampling_mean_moment_bound {I A : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype A] [Nonempty A] (f : A → ℂ) {p : ℝ} (hp : 2 ≤ p) :
    uniformMean (fun a : I → A => ‖uniformMean (fun i => f (a i)) - uniformMean f‖ ^ p) ≤
      (4 * Real.sqrt (p / Fintype.card I)) ^ p * uniformMean (fun a => ‖f a‖ ^ p) := by
  have hN : 0 < (Fintype.card I : ℝ) := by positivity
  have hC := (khintchineUpperConst_pos (show 0 < p by linarith)).le
  have heq (a : I → A) : uniformMean (fun i => f (a i)) - uniformMean f =
      (Fintype.card I : ℝ)⁻¹ • ∑ i, (f (a i) - uniformMean f) := by
    calc _ = uniformMean (fun i => f (a i) - uniformMean f) := by
          rw [uniformMean_sub, uniformMean_const]
      _ = _ := rfl
  simp_rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN.le),
    Real.mul_rpow (inv_nonneg.mpr hN.le) (norm_nonneg _)]
  change uniformMean (fun a : I → A => (Fintype.card I : ℝ)⁻¹ ^ p •
    ‖∑ i, (f (a i) - uniformMean f)‖ ^ p) ≤ _
  rw [uniformMean_smul, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (sampling_sum_moment_bound f hp)
    (by positivity)).trans ?_
  rw [← mul_assoc, ← Real.mul_rpow (inv_nonneg.mpr hN.le) (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (uniformMean_nonneg (fun a => by positivity))
  apply Real.rpow_le_rpow (by positivity) _ (by linarith)
  have hs := Real.sq_sqrt hN.le
  have hs0 : 0 < Real.sqrt (Fintype.card I) := Real.sqrt_pos.mpr hN
  calc (Fintype.card I : ℝ)⁻¹ * (2 * khintchineUpperConst p * Real.sqrt (Fintype.card I))
      = 2 * khintchineUpperConst p / Real.sqrt (Fintype.card I) := by
        field_simp
        nlinarith only [hC, hs]
    _ ≤ 4 * Real.sqrt p / Real.sqrt (Fintype.card I) := by
        apply div_le_div_of_nonneg_right _ hs0.le
        nlinarith [khintchineUpperConst_le hp]
    _ = 4 * Real.sqrt (p / Fintype.card I) := by rw [Real.sqrt_div (by linarith)]; ring

/-- Finite `Lᵖ` norm with probability counting measure. -/
noncomputable def finiteLpNorm {G : Type*} [Fintype G] (p : ℝ) (f : G → ℂ) : ℝ :=
  uniformMean (fun x => ‖f x‖ ^ p) ^ (1 / p)

theorem finiteLpNorm_rpow {G : Type*} [Fintype G] (f : G → ℂ) {p : ℝ} (hp : 0 < p) :
    finiteLpNorm p f ^ p = uniformMean (fun x => ‖f x‖ ^ p) := by
  unfold finiteLpNorm
  rw [one_div]
  exact Real.rpow_inv_rpow (uniformMean_nonneg (fun x : G =>
    Real.rpow_nonneg (norm_nonneg (f x)) p)) hp.ne'

theorem uniformMean_translate {G E : Type*} [AddGroup G] [Fintype G]
    [AddCommMonoid E] [Module ℝ E] (f : G → E) (a : G) :
    uniformMean (fun x => f (x - a)) = uniformMean f :=
  uniformMean_equiv (Equiv.subRight a) f

/-- Sampling estimate for translates; samples may be drawn uniformly from any finite type. -/
theorem sampling_translate_moment_bound {G A I : Type*} [AddCommGroup G] [Fintype G]
    [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I] [Nonempty I]
    (z : A → G) (f : G → ℂ) {p : ℝ} (hp : 2 ≤ p) :
    uniformMean (fun a : I → A => finiteLpNorm p (fun x =>
      uniformMean (fun i => f (x - z (a i))) - uniformMean (fun b => f (x - z b))) ^ p) ≤
      (4 * Real.sqrt (p / Fintype.card I) * finiteLpNorm p f) ^ p := by
  simp only [finiteLpNorm_rpow _ (show 0 < p by linarith)]
  rw [uniformMean_comm]
  refine (uniformMean_mono (fun x =>
    sampling_mean_moment_bound (fun b => f (x - z b)) hp)).trans_eq ?_
  change uniformMean (fun x => (4 * Real.sqrt (p / Fintype.card I)) ^ p •
    uniformMean (fun b => ‖f (x - z b)‖ ^ p)) = _
  rw [uniformMean_smul, uniformMean_comm]
  have ht (b : A) : uniformMean (fun x => ‖f (x - z b)‖ ^ p) =
      uniformMean (fun x => ‖f x‖ ^ p) :=
    uniformMean_translate (fun x => ‖f x‖ ^ p) (z b)
  simp only [ht, uniformMean_const, smul_eq_mul]
  rw [Real.mul_rpow (x := 4 * Real.sqrt (p / Fintype.card I))
      (y := finiteLpNorm p f) (by positivity) (Real.rpow_nonneg
        (uniformMean_nonneg (fun x => Real.rpow_nonneg (norm_nonneg (f x)) p)) _),
    finiteLpNorm_rpow _ (by linarith)]

theorem uniformMean_complex_eq {G : Type*} [Fintype G] (f : G → ℂ) :
    uniformMean f = finiteAverage f := by
  simp [uniformMean, finiteAverage, Complex.real_smul]

/-- The probability-density normalization `1_A / (|A| / |G|)`. -/
noncomputable def finiteSetDensity {G : Type*} [Fintype G] [DecidableEq G]
    (A : Finset G) (x : G) : ℂ :=
  if x ∈ A then (Fintype.card G : ℂ) / A.card else 0

theorem finiteConvolution_comm {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℂ) (x : G) : finiteConvolution f g x = finiteConvolution g f x := by
  unfold finiteConvolution finiteAverage
  congr 1
  simpa only [Equiv.subLeft_apply, sub_sub_cancel, mul_comm] using
    (Equiv.sum_comp (Equiv.subLeft x) (fun y => g y * f (x - y)))

theorem finiteConvolution_setDensity {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) (f : G → ℂ) (x : G) :
    finiteConvolution f (finiteSetDensity A) x = uniformMean (fun a : A => f (x - a)) := by
  rw [finiteConvolution_comm]
  simp only [finiteConvolution, finiteAverage, finiteSetDensity, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, ← Finset.mul_sum]
  rw [uniformMean_complex_eq]
  simp only [finiteAverage, Fintype.card_coe]
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  simp only [Finset.univ_inter]
  congr 1
  exact (A.sum_coe_sort (fun a => f (x - a))).symm

/-- Blueprint `lem:finite-fourier`: the sampling inequality with probability counting
norms and convolution, with the absolute constant `4`. -/
theorem sampling_convolution_bound {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) (hA : A.Nonempty) (n : ℕ) (hn : 0 < n)
    (f : G → ℂ) {p : ℝ} (hp : 2 ≤ p) :
    uniformMean (fun a : Fin n → A => finiteLpNorm p (fun x =>
      uniformMean (fun i => f (x - a i)) - finiteConvolution f (finiteSetDensity A) x) ^ p) ≤
      (4 * Real.sqrt (p / n) * finiteLpNorm p f) ^ p := by
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let : Nonempty A := by obtain ⟨a, ha⟩ := hA; exact ⟨⟨a, ha⟩⟩
  simp only [finiteConvolution_setDensity]
  simpa only [Fintype.card_fin] using
    sampling_translate_moment_bound (I := Fin n) (fun a : A => (a : G)) f hp

/-! ### Finite probability Lp norm laws for almost periods -/

theorem finiteLpNorm_nonneg {G : Type*} [Fintype G] (p : ℝ) (f : G → ℂ) :
    0 ≤ finiteLpNorm p f := Real.rpow_nonneg (uniformMean_nonneg (fun _ => by positivity)) _

theorem finiteLpNorm_eq_scaled_sum {G : Type*} [Fintype G] (p : ℝ) (f : G → ℂ) :
    finiteLpNorm p f = ((Fintype.card G : ℝ)⁻¹) ^ (1 / p) *
      (∑ x, ‖f x‖ ^ p) ^ (1 / p) := by
  unfold finiteLpNorm uniformMean
  rw [smul_eq_mul, Real.mul_rpow (by positivity) (by positivity)]

theorem finiteLpNorm_zero {G : Type*} [Fintype G] {p : ℝ} (hp : 0 < p) :
    finiteLpNorm p (fun _ : G => (0 : ℂ)) = 0 := by
  simp only [finiteLpNorm, uniformMean, norm_zero, Real.zero_rpow hp.ne',
    Finset.sum_const_zero, smul_zero]
  exact Real.zero_rpow (one_div_ne_zero hp.ne')

theorem finiteLpNorm_neg {G : Type*} [Fintype G] (p : ℝ) (f : G → ℂ) :
    finiteLpNorm p (fun x => -f x) = finiteLpNorm p f := by
  simp [finiteLpNorm]

/-- Minkowski for the actual probability-counting norm used by the sampling theorem. -/
theorem finiteLpNorm_add_le {G : Type*} [Fintype G] {p : ℝ} (hp : 1 ≤ p)
    (f g : G → ℂ) :
    finiteLpNorm p (fun x => f x + g x) ≤ finiteLpNorm p f + finiteLpNorm p g := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hroot : 0 ≤ 1 / p := by positivity
  rw [finiteLpNorm_eq_scaled_sum, finiteLpNorm_eq_scaled_sum, finiteLpNorm_eq_scaled_sum,
    ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (∑ x, (‖f x‖ + ‖g x‖) ^ p) ^ (1 / p) := by
      apply Real.rpow_le_rpow (by positivity) _ hroot
      exact Finset.sum_le_sum (fun x _ => Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp0)
    _ ≤ _ := Real.Lp_add_le_of_nonneg Finset.univ (f := fun x => ‖f x‖)
      (g := fun x => ‖g x‖) hp (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)

theorem finiteLpNorm_translate {G : Type*} [AddGroup G] [Fintype G]
    (p : ℝ) (f : G → ℂ) (a : G) :
    finiteLpNorm p (fun x => f (x - a)) = finiteLpNorm p f := by
  unfold finiteLpNorm
  exact congrArg (fun r : ℝ => r ^ (1 / p))
    (uniformMean_translate (fun x => ‖f x‖ ^ p) a)

theorem finiteLpNorm_translate_add {G : Type*} [AddGroup G] [Fintype G]
    (p : ℝ) (f : G → ℂ) (a : G) :
    finiteLpNorm p (fun x => f (x + a)) = finiteLpNorm p f := by
  simpa only [sub_neg_eq_add] using finiteLpNorm_translate p f (-a)

/-! ### Markov counting and the source sample size -/

open Classical in
/-- A nonnegative finite random variable of mean at most half a threshold
is below that threshold on at least half the sample space. The threshold
may be zero. -/
theorem uniformMean_half_good {A : Type*} [Fintype A] [Nonempty A]
    (u : A → ℝ) (hu : ∀ a, 0 ≤ u a) {R : ℝ} (hR : 0 ≤ R)
    (hmean : uniformMean u ≤ R / 2) :
    (Fintype.card A : ℝ) / 2 ≤ ((Finset.univ.filter (fun a => u a ≤ R)).card : ℝ) := by
  classical
  have hn : (0 : ℝ) < Fintype.card A := by positivity
  have hsum : ∑ a, u a ≤ (Fintype.card A : ℝ) * R / 2 := by
    have h := mul_le_mul_of_nonneg_left hmean hn.le
    unfold uniformMean at h
    simp only [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at h
    nlinarith
  by_contra hg
  let B : Finset A := Finset.univ.filter (fun a => ¬u a ≤ R)
  have hc : ((Finset.univ.filter (fun a => u a ≤ R)).card : ℝ) + (B.card : ℝ) =
      Fintype.card A := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun a => u a ≤ R)
  have hb : (Fintype.card A : ℝ) / 2 < B.card := by linarith only [hg, hc]
  have hbpos : 0 < B.card := by exact_mod_cast (show (0 : ℝ) < B.card by linarith)
  obtain ⟨b, hbb⟩ := Finset.card_pos.mp hbpos
  have hstrict : (B.card : ℝ) * R < ∑ a, u a := by
    calc
      _ = ∑ _a ∈ B, R := by simp
      _ < ∑ a ∈ B, u a := Finset.sum_lt_sum
        (fun a ha => (lt_of_not_ge (Finset.mem_filter.mp ha).2).le)
        ⟨b, hbb, lt_of_not_ge (Finset.mem_filter.mp hbb).2⟩
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun a _ _ => hu a)
  have hmul := mul_le_mul_of_nonneg_right hb.le hR
  nlinarith

/-- An explicit universal sample size for the almost-period theorem. -/
noncomputable def almostPeriodSampleSize (p ε : ℝ) : ℕ := ⌈64 * p / ε ^ 2⌉₊

theorem almostPeriodSampleSize_pos {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    0 < almostPeriodSampleSize p ε := by
  unfold almostPeriodSampleSize
  exact Nat.ceil_pos.mpr (by positivity)

/-- At the chosen sample size, the sampling constant is at most `epsilon/2`. -/
theorem almostPeriodSampleSize_factor {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    4 * Real.sqrt (p / almostPeriodSampleSize p ε) ≤ ε / 2 := by
  have hn : (0 : ℝ) < almostPeriodSampleSize p ε := by
    exact_mod_cast almostPeriodSampleSize_pos hp hε
  have hnlow := Nat.le_ceil (64 * p / ε ^ 2)
  change 64 * p / ε ^ 2 ≤ (almostPeriodSampleSize p ε : ℝ) at hnlow
  have hmul := (div_le_iff₀ (sq_pos_of_pos hε)).mp hnlow
  have hratio : p / almostPeriodSampleSize p ε ≤ ε ^ 2 / 64 := by
    apply (div_le_iff₀ hn).mpr
    nlinarith
  have hsq := Real.sq_sqrt (show 0 ≤ p / almostPeriodSampleSize p ε by positivity)
  have hs0 := Real.sqrt_nonneg (p / almostPeriodSampleSize p ε)
  nlinarith only [hε, hratio, hsq]

/-- The actual sample tuples giving the required `Lp` approximation. -/
noncomputable def goodSampleTuples {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (n : ℕ) (f : G → ℂ) (p ε : ℝ) : Finset (Fin n → A) := by
  classical
  exact Finset.univ.filter (fun a => finiteLpNorm p (fun x =>
    uniformMean (fun i => f (x - a i)) - finiteConvolution f (finiteSetDensity A) x) ≤
      ε * finiteLpNorm p f)

theorem mem_goodSampleTuples {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (n : ℕ) (f : G → ℂ) (p ε : ℝ) (a : Fin n → A) :
    a ∈ goodSampleTuples A n f p ε ↔ finiteLpNorm p (fun x =>
      uniformMean (fun i => f (x - a i)) - finiteConvolution f (finiteSetDensity A) x) ≤
        ε * finiteLpNorm p f := by
  classical
  simp [goodSampleTuples]

/-- Blueprint `lem:almostperiods`, lines 777-781: at least half of all
tuples of `ceil(64*p/epsilon^2)` samples are good. -/
theorem goodSampleTuples_card_lower {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) (f : G → ℂ) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    (A.card : ℝ) ^ almostPeriodSampleSize p ε / 2 ≤
      ((goodSampleTuples A (almostPeriodSampleSize p ε) f p ε).card : ℝ) := by
  classical
  let : Nonempty A := by obtain ⟨a, ha⟩ := hA; exact ⟨⟨a, ha⟩⟩
  have hp0 : 0 < p := by linarith
  let n := almostPeriodSampleSize p ε
  let E : (Fin n → A) → ℝ := fun a => finiteLpNorm p (fun x =>
    uniformMean (fun i => f (x - a i)) - finiteConvolution f (finiteSetDensity A) x)
  have hEn (a : Fin n → A) : 0 ≤ E a := finiteLpNorm_nonneg _ _
  have hfn : 0 ≤ finiteLpNorm p f := finiteLpNorm_nonneg _ _
  have htarget : 0 ≤ ε * finiteLpNorm p f := mul_nonneg hε.le hfn
  have hmoment : uniformMean (fun a : Fin n → A => E a ^ p) ≤
      (ε * finiteLpNorm p f) ^ p / 2 := by
    apply (sampling_convolution_bound A hA n (almostPeriodSampleSize_pos hp0 hε) f hp).trans
    calc
      _ ≤ ((1 / 2 : ℝ) * (ε * finiteLpNorm p f)) ^ p := by
        apply Real.rpow_le_rpow (by positivity) _ hp0.le
        have h := mul_le_mul_of_nonneg_right (almostPeriodSampleSize_factor hp0 hε) hfn
        convert h using 1; ring
      _ = (1 / 2 : ℝ) ^ p * (ε * finiteLpNorm p f) ^ p :=
        Real.mul_rpow (by norm_num) htarget
      _ ≤ (1 / 2 : ℝ) ^ (1 : ℝ) * (ε * finiteLpNorm p f) ^ p := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg htarget p)
        exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      _ = _ := by rw [Real.rpow_one]; ring
  have hgood := uniformMean_half_good (fun a : Fin n → A => E a ^ p)
    (fun a => Real.rpow_nonneg (hEn a) p) (Real.rpow_nonneg htarget p) hmoment
  have hsets : (Finset.univ.filter (fun a : Fin n → A => E a ^ p ≤
      (ε * finiteLpNorm p f) ^ p)) = goodSampleTuples A n f p ε := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_goodSampleTuples]
    exact Real.rpow_le_rpow_iff (hEn a) htarget hp0
  rw [hsets] at hgood
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow] using hgood

/-! ### Diagonal tuple fibers -/

/-- A tuple consists of its differences from the first coordinate and its
first coordinate. This explicitly parametrizes diagonal-subgroup cosets. -/
def diagonalTupleEquiv {G : Type*} [AddCommGroup G] (n : ℕ) :
    (Fin (n + 1) → G) ≃ ((Fin n → G) × G) where
  toFun a := (fun i => a i.succ - a 0, a 0)
  invFun z := Fin.cons z.2 (fun i => z.1 i + z.2)
  left_inv a := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv z := by
    apply Prod.ext
    · funext i
      simp
    · simp

/-- The translation parameters whose reconstructed tuples belong to `S`. -/
noncomputable def diagonalTupleFiber {G : Type*} [AddCommGroup G] [Fintype G]
    {n : ℕ} (S : Finset (Fin (n + 1) → G)) (z : Fin n → G) : Finset G := by
  classical
  exact Finset.univ.filter (fun t => Fin.cons t (fun i => z i + t) ∈ S)

theorem mem_diagonalTupleFiber {G : Type*} [AddCommGroup G] [Fintype G]
    {n : ℕ} (S : Finset (Fin (n + 1) → G)) (z : Fin n → G) (t : G) :
    t ∈ diagonalTupleFiber S z ↔ Fin.cons t (fun i => z i + t) ∈ S := by
  classical
  simp [diagonalTupleFiber]

/-- Counting all diagonal fibers counts each tuple exactly once. -/
theorem sum_diagonalTupleFiber_card {G : Type*} [AddCommGroup G] [Fintype G]
    {n : ℕ} (S : Finset (Fin (n + 1) → G)) :
    ∑ z : Fin n → G, (diagonalTupleFiber S z).card = S.card := by
  classical
  calc
    _ = ∑ z : Fin n → G, ∑ t : G,
        if (diagonalTupleEquiv n).symm (z, t) ∈ S then 1 else 0 := by
      simp only [diagonalTupleFiber, Finset.card_filter]
      rfl
    _ = ∑ p : (Fin n → G) × G,
        if (diagonalTupleEquiv n).symm p ∈ S then 1 else 0 := by
      rw [Fintype.sum_prod_type]
    _ = ∑ a : Fin (n + 1) → G, if a ∈ S then 1 else 0 :=
      Equiv.sum_comp (diagonalTupleEquiv n).symm (fun a => if a ∈ S then (1 : ℕ) else 0)
    _ = _ := by simp

/-- Among the `|G|^n` diagonal fibers of `(n+1)`-tuples, one has at least
the average number of members of `S`. -/
theorem exists_large_diagonalTupleFiber {G : Type*} [AddCommGroup G] [Fintype G]
    {n : ℕ} (S : Finset (Fin (n + 1) → G)) :
    ∃ z : Fin n → G, (S.card : ℝ) / (Fintype.card G : ℝ) ^ n ≤
      (diagonalTupleFiber S z).card := by
  classical
  have hq : (0 : ℝ) < Fintype.card G := by positivity
  have hs : (∑ _z : Fin n → G, (S.card : ℝ) / (Fintype.card G : ℝ) ^ n) ≤
      ∑ z : Fin n → G, ((diagonalTupleFiber S z).card : ℝ) := by
    have he : (∑ z : Fin n → G, ((diagonalTupleFiber S z).card : ℝ)) = S.card := by
      exact_mod_cast sum_diagonalTupleFiber_card S
    rw [he]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    field_simp
    rfl
  obtain ⟨z, _, hz⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hs
  exact ⟨z, hz⟩

/-- Good tuples regarded as actual group-valued tuples, forgetting membership proofs. -/
noncomputable def goodGroupSampleTuples {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (n : ℕ) (f : G → ℂ) (p ε : ℝ) : Finset (Fin n → G) := by
  classical
  exact (goodSampleTuples A n f p ε).image (fun a i => (a i : G))

theorem goodGroupSampleTuples_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (n : ℕ) (f : G → ℂ) (p ε : ℝ) :
    (goodGroupSampleTuples A n f p ε).card = (goodSampleTuples A n f p ε).card := by
  classical
  apply Finset.card_image_of_injective
  intro a b h
  funext i
  exact Subtype.ext (congrFun h i)

theorem mem_goodGroupSampleTuples {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (n : ℕ) (f : G → ℂ) (p ε : ℝ) (a : Fin n → G) :
    a ∈ goodGroupSampleTuples A n f p ε ↔ (∀ i, a i ∈ A) ∧
      finiteLpNorm p (fun x => uniformMean (fun i => f (x - a i)) -
        finiteConvolution f (finiteSetDensity A) x) ≤ ε * finiteLpNorm p f := by
  classical
  constructor
  · intro ha
    rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
    exact ⟨fun i => (b i).property, (mem_goodSampleTuples A n f p ε b).mp hb⟩
  · rintro ⟨ha, he⟩
    exact Finset.mem_image.mpr ⟨fun i => ⟨a i, ha i⟩,
      (mem_goodSampleTuples A n f p ε _).mpr he, rfl⟩

/-- Blueprint `lem:almostperiods`, lines 781-783: a diagonal fiber of good
tuples has the required parameter-set density `alpha^(n+1)/2`. -/
theorem good_diagonal_fiber_density {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (f : G → ℂ) (p ε : ℝ) {n : ℕ}
    (hgood : (A.card : ℝ) ^ (n + 1) / 2 ≤
      ((goodSampleTuples A (n + 1) f p ε).card : ℝ)) :
    ∃ z : Fin n → G,
      ((A.card : ℝ) / Fintype.card G) ^ (n + 1) / 2 ≤
        ((diagonalTupleFiber (goodGroupSampleTuples A (n + 1) f p ε) z).card : ℝ) /
          Fintype.card G := by
  obtain ⟨z, hz⟩ := exists_large_diagonalTupleFiber (goodGroupSampleTuples A (n + 1) f p ε)
  rw [goodGroupSampleTuples_card] at hz
  have hq : (0 : ℝ) < Fintype.card G := by positivity
  refine ⟨z, ?_⟩
  calc
    _ = (((A.card : ℝ) ^ (n + 1) / 2) / (Fintype.card G : ℝ) ^ n) /
        Fintype.card G := by rw [div_pow, pow_succ]; field_simp; rw [pow_succ]; ring
    _ ≤ (((goodSampleTuples A (n + 1) f p ε).card : ℝ) /
        (Fintype.card G : ℝ) ^ n) / Fintype.card G := by gcongr
    _ ≤ _ := div_le_div_of_nonneg_right hz hq.le

/-! ### Translation differences of good samples -/

/-- Empirical averages in one diagonal fiber are exact translates of each other. -/
theorem diagonal_empirical_translate {G : Type*} [AddCommGroup G]
    {n : ℕ} (z : Fin n → G) (t t' : G) (f : G → ℂ) (x : G) :
    uniformMean (fun i : Fin (n + 1) =>
      f ((x + t - t') - (Fin.cons t (fun j => z j + t) : Fin (n + 1) → G) i)) =
    uniformMean (fun i : Fin (n + 1) =>
      f (x - (Fin.cons t' (fun j => z j + t') : Fin (n + 1) → G) i)) := by
  congr 1
  funext i
  congr 1
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    abel
  · simp only [Fin.cons_succ]
    abel

/-- Two good tuples in a common diagonal fiber give the source translation error. -/
theorem diagonal_good_samples_almost_period {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) (f : G → ℂ) {p ε : ℝ} (hp : 1 ≤ p)
    {n : ℕ} (z : Fin n → G) {t t' : G}
    (ht : t ∈ diagonalTupleFiber (goodGroupSampleTuples A (n + 1) f p ε) z)
    (ht' : t' ∈ diagonalTupleFiber (goodGroupSampleTuples A (n + 1) f p ε) z) :
    finiteLpNorm p (fun x => finiteConvolution f (finiteSetDensity A) (x + t - t') -
      finiteConvolution f (finiteSetDensity A) x) ≤ 2 * ε * finiteLpNorm p f := by
  let h := finiteConvolution f (finiteSetDensity A)
  let E (s : G) (x : G) : ℂ :=
    uniformMean (fun i : Fin (n + 1) =>
      f (x - (Fin.cons s (fun j => z j + s) : Fin (n + 1) → G) i)) - h x
  have hEt : finiteLpNorm p (E t) ≤ ε * finiteLpNorm p f :=
    ((mem_goodGroupSampleTuples A (n + 1) f p ε _).mp
      ((mem_diagonalTupleFiber _ z t).mp ht)).2
  have hEt' : finiteLpNorm p (E t') ≤ ε * finiteLpNorm p f :=
    ((mem_goodGroupSampleTuples A (n + 1) f p ε _).mp
      ((mem_diagonalTupleFiber _ z t').mp ht')).2
  have hid : (fun x => h (x + t - t') - h x) =
      (fun x => -(E t (x + (t - t'))) + E t' x) := by
    funext x
    dsimp [E]
    rw [show x + (t - t') = x + t - t' by abel, diagonal_empirical_translate]
    ring
  change finiteLpNorm p (fun x => h (x + t - t') - h x) ≤ _
  rw [hid]
  calc
    _ ≤ finiteLpNorm p (fun x => -(E t (x + (t - t')))) + finiteLpNorm p (E t') :=
      finiteLpNorm_add_le hp _ _
    _ = finiteLpNorm p (E t) + finiteLpNorm p (E t') := by
      rw [finiteLpNorm_neg, finiteLpNorm_translate_add]
    _ ≤ ε * finiteLpNorm p f + ε * finiteLpNorm p f := add_le_add hEt hEt'
    _ = _ := by ring

/-- Blueprint `lem:almostperiods`, lines 766-783: for every real `p >= 2`
there is a nonempty set of density at least `alpha^n/2`, where
`n = ceil(64*p/epsilon^2)`, whose pairwise differences are `2*epsilon`
almost periods of the actual convolution `f * mu_A`. -/
theorem sampling_almost_periods {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) (f : G → ℂ) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ X : Finset G, X.Nonempty ∧
      ((A.card : ℝ) / Fintype.card G) ^ almostPeriodSampleSize p ε / 2 ≤
        (X.card : ℝ) / Fintype.card G ∧
      ∀ t ∈ X, ∀ t' ∈ X,
        finiteLpNorm p (fun x => finiteConvolution f (finiteSetDensity A) (x + t - t') -
          finiteConvolution f (finiteSetDensity A) x) ≤ 2 * ε * finiteLpNorm p f := by
  have hp0 : 0 < p := by linarith
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt (almostPeriodSampleSize_pos hp0 hε))
  have hgood := goodSampleTuples_card_lower A hA f hp hε
  rw [hn] at hgood ⊢
  obtain ⟨z, hz⟩ := good_diagonal_fiber_density A f p ε hgood
  let X := diagonalTupleFiber (goodGroupSampleTuples A (n + 1) f p ε) z
  have hq : (0 : ℝ) < Fintype.card G := by positivity
  have ha : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hlower : 0 < ((A.card : ℝ) / Fintype.card G) ^ (n + 1) / 2 := by positivity
  have hXpos : 0 < X.card := by
    have hsize := (le_div_iff₀ hq).mp hz
    have hpos := (mul_pos hlower hq).trans_le hsize
    exact_mod_cast hpos
  refine ⟨X, Finset.card_pos.mp hXpos, hz, ?_⟩
  intro t ht t' ht'
  exact diagonal_good_samples_almost_period A f (by linarith) z ht ht'

open scoped Pointwise

/-! ### Telescoping over iterated sumsets -/

/-- The translation error is subadditive in its translation parameter. -/
theorem finiteLpNorm_translation_add_le {G : Type*} [AddCommGroup G] [Fintype G]
    {p : ℝ} (hp : 1 ≤ p) (f : G → ℂ) (u v : G) :
    finiteLpNorm p (fun x => f (x + (u + v)) - f x) ≤
      finiteLpNorm p (fun x => f (x + u) - f x) +
        finiteLpNorm p (fun x => f (x + v) - f x) := by
  have hid : (fun x => f (x + (u + v)) - f x) =
      (fun x => (f ((x + v) + u) - f (x + v)) + (f (x + v) - f x)) := by
    funext x
    rw [show x + (u + v) = (x + v) + u by abel]
    ring
  rw [hid]
  apply (finiteLpNorm_add_le hp _ _).trans_eq
  congr 1
  exact finiteLpNorm_translate_add p (fun x => f (x + u) - f x) v

/-- A bound on pairwise differences telescopes to every iterated sum-difference set. -/
theorem finiteLpNorm_sumset_difference_bound {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {p : ℝ} (hp : 1 ≤ p) (f : G → ℂ) (X : Finset G) (C : ℝ)
    (hpair : ∀ t ∈ X, ∀ t' ∈ X, finiteLpNorm p (fun x => f (x + (t - t')) - f x) ≤ C) :
    ∀ k : ℕ, ∀ u ∈ k • X - k • X,
      finiteLpNorm p (fun x => f (x + u) - f x) ≤ (k : ℝ) * C := by
  intro k
  induction k with
  | zero =>
    intro u hu
    have hu0 : u = 0 := by simpa using hu
    subst u
    simp [finiteLpNorm_zero (lt_of_lt_of_le zero_lt_one hp)]
  | succ k ih =>
    intro u hu
    rw [show (k + 1) • X = k • X + X by rw [add_nsmul, one_nsmul]] at hu
    rcases Finset.mem_sub.mp hu with ⟨a, ha, b, hb, rfl⟩
    rcases Finset.mem_add.mp ha with ⟨a, ha0, t, ht, rfl⟩
    rcases Finset.mem_add.mp hb with ⟨b, hb0, t', ht', rfl⟩
    rw [show (a + t) - (b + t') = (a - b) + (t - t') by abel]
    calc
      _ ≤ finiteLpNorm p (fun x => f (x + (a - b)) - f x) +
          finiteLpNorm p (fun x => f (x + (t - t')) - f x) :=
        finiteLpNorm_translation_add_le hp f _ _
      _ ≤ (k : ℝ) * C + C := add_le_add (ih _ (Finset.sub_mem_sub ha0 hb0)) (hpair t ht t' ht')
      _ = _ := by push_cast; ring

/-- Blueprint `lem:almostperiods`, lines 766-784, including its final
`kX-kX` conclusion. The universal sampling constant is `64`, the density
is at least `alpha^ceil(64*p/epsilon^2)/2`, and the error is `2*k*epsilon`. -/
theorem sampling_almost_periods_iterated {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) (hA : A.Nonempty) (f : G → ℂ)
    {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ X : Finset G, X.Nonempty ∧
      ((A.card : ℝ) / Fintype.card G) ^ almostPeriodSampleSize p ε / 2 ≤
        (X.card : ℝ) / Fintype.card G ∧
      ∀ k : ℕ, ∀ u ∈ k • X - k • X,
        finiteLpNorm p (fun x => finiteConvolution f (finiteSetDensity A) (x + u) -
          finiteConvolution f (finiteSetDensity A) x) ≤ 2 * k * ε * finiteLpNorm p f := by
  obtain ⟨X, hX, hdensity, hpair⟩ := sampling_almost_periods A hA f hp hε
  refine ⟨X, hX, hdensity, ?_⟩
  intro k u hu
  have h := finiteLpNorm_sumset_difference_bound (by linarith only [hp] : 1 ≤ p)
    (finiteConvolution f (finiteSetDensity A)) X (2 * ε * finiteLpNorm p f)
    (fun t ht t' ht' => by simpa only [add_sub_assoc] using hpair t ht t' ht') k u hu
  convert h using 1; ring

/-! Probability-normalized Fourier analysis on finite cyclic groups. -/

noncomputable def finiteFourier {q : ℕ} [NeZero q] (f : ZMod q → ℂ) (ξ : ZMod q) : ℂ :=
  (q : ℂ)⁻¹ * ZMod.dft f ξ

theorem finiteFourier_eq_average {q : ℕ} [NeZero q] (f : ZMod q → ℂ) (ξ : ZMod q) :
    finiteFourier f ξ = finiteAverage (fun x => f x * ZMod.stdAddChar (-(ξ * x))) := by
  simp only [finiteFourier, ZMod.dft_apply, smul_eq_mul, finiteAverage, ZMod.card]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_comm x ξ, mul_comm]

theorem finiteFourier_inversion {q : ℕ} [NeZero q] (f : ZMod q → ℂ) (x : ZMod q) :
    f x = ∑ ξ, finiteFourier f ξ * ZMod.stdAddChar (ξ * x) := by
  have h := congrFun (ZMod.dft.symm_apply_apply f) x
  rw [ZMod.invDFT_def] at h
  rw [← h]
  simp only [smul_eq_mul, finiteFourier, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ξ _
  ring

theorem stdAddChar_conj {q : ℕ} [NeZero q] (x : ZMod q) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  simp only [ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, ← Circle.coe_inv_eq_conj,
    Circle.coe_inv]

theorem finiteAverage_sum {G I : Type*} [Fintype G] (s : Finset I) (f : I → G → ℂ) :
    finiteAverage (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, finiteAverage (f i) := by
  simp only [← uniformMean_complex_eq, uniformMean_sum]

theorem finiteAverage_mul_const {G : Type*} [Fintype G] (f : G → ℂ) (c : ℂ) :
    finiteAverage (fun x => f x * c) = finiteAverage f * c := by
  simp only [finiteAverage, ← Finset.sum_mul, mul_assoc]

theorem finiteAverage_const_mul {G : Type*} [Fintype G] (c : ℂ) (f : G → ℂ) :
    finiteAverage (fun x => c * f x) = c * finiteAverage f := by
  simp only [finiteAverage, ← Finset.mul_sum]
  ring

theorem finiteAverage_re {G : Type*} [Fintype G] (f : G → ℂ) :
    (finiteAverage f).re = uniformMean (fun x => (f x).re) := by
  rw [← uniformMean_complex_eq]
  simp [uniformMean, Complex.re_sum]

theorem finiteFourier_pairing {q : ℕ} [NeZero q] (f g : ZMod q → ℂ) :
    finiteAverage (fun x => f x * conj (g x)) =
      ∑ ξ, finiteFourier f ξ * conj (finiteFourier g ξ) := by
  have hg (x : ZMod q) : f x * conj (g x) =
      ∑ ξ, (f x * ZMod.stdAddChar (-(ξ * x))) * conj (finiteFourier g ξ) := by
    conv_lhs => rw [finiteFourier_inversion g x]
    simp only [map_sum, map_mul, stdAddChar_conj, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ξ _
    ring
  simp only [hg, finiteAverage_sum, finiteAverage_mul_const, ← finiteFourier_eq_average]

theorem finiteFourier_parseval {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    uniformMean (fun x => ‖f x‖ ^ 2) = ∑ ξ, ‖finiteFourier f ξ‖ ^ 2 := by
  have h := congrArg Complex.re (finiteFourier_pairing f f)
  simpa only [finiteAverage_re, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re, Complex.re_sum] using h

theorem finiteAverage_comm {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℂ) :
    finiteAverage (fun a => finiteAverage (f a)) =
      finiteAverage (fun b => finiteAverage (fun a => f a b)) := by
  simp only [← uniformMean_complex_eq]
  exact uniformMean_comm f

theorem finiteAverage_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (f : B → ℂ) : finiteAverage (fun a => f (e a)) = finiteAverage f := by
  simpa only [← uniformMean_complex_eq] using uniformMean_equiv e f

theorem finiteFourier_translate {q : ℕ} [NeZero q] (f : ZMod q → ℂ) (a ξ : ZMod q) :
    finiteFourier (fun x => f (x - a)) ξ =
      ZMod.stdAddChar (-(ξ * a)) * finiteFourier f ξ := by
  rw [finiteFourier_eq_average]
  rw [← finiteAverage_equiv (Equiv.addRight a)
    (fun x => f (x - a) * ZMod.stdAddChar (-(ξ * x)))]
  simp only [Equiv.coe_addRight, add_sub_cancel_right, mul_add, neg_add,
    AddChar.map_add_eq_mul]
  simp_rw [← mul_assoc]
  rw [finiteAverage_mul_const, ← finiteFourier_eq_average, mul_comm]

theorem finiteFourier_convolution {q : ℕ} [NeZero q] (f g : ZMod q → ℂ) (ξ : ZMod q) :
    finiteFourier (finiteConvolution f g) ξ = finiteFourier f ξ * finiteFourier g ξ := by
  rw [finiteFourier_eq_average]
  simp only [finiteConvolution, ← finiteAverage_mul_const]
  rw [finiteAverage_comm]
  have hi (y : ZMod q) :
      finiteAverage (fun x => f y * g (x - y) * ZMod.stdAddChar (-(ξ * x))) =
        (f y * ZMod.stdAddChar (-(ξ * y))) * finiteFourier g ξ := by
    simp_rw [mul_assoc]
    rw [finiteAverage_const_mul, ← finiteFourier_eq_average, finiteFourier_translate]
  simp only [hi, finiteAverage_mul_const, ← finiteFourier_eq_average]

end Auto

end

end KcFifthModel

namespace FifthLogParameters

open Finset Filter
open scoped Topology

noncomputable section

/-- The saving expressed in terms of the logarithm of the interval scale. -/
def saving (a L : ℝ) : ℝ := a * L ^ (1/5 : ℝ) * (Real.log L) ^ (4/5 : ℝ)

/-- The length at which the progression bound will contradict concentration. -/
def progressionLength (D u : ℝ) : ℕ := ⌈Real.exp (D * u)⌉₊

lemma dyadic_moment_choice {P : ℕ → ℝ} (hpos : ∀ j, 0 < P j) (hmono : Antitone P)
    {J : ℕ} (hJ : 0 < J) {u : ℝ}
    (hloss : Real.log (P 1) - Real.log (P (2^J)) ≤ 2*u) :
    ∃ i < J, Real.log (P (2^i) / P (2^(i+1))) ≤ 2*u/J ∧
      Real.exp (-2*u) * P 1 ≤ P (2^i) := by
  let f (i : ℕ) := Real.log (P (2^i))
  have hsum (n : ℕ) : ∑ i ∈ range n, (f i - f (i+1)) = f 0 - f n := by
    induction n with
    | zero => simp
    | succ J ih => rw [sum_range_succ, ih]; ring
  have hfound : ∃ i < J, Real.log (P (2^i) / P (2^(i+1))) ≤ 2*u/J := by
    by_contra! h
    have hlarge : ∑ _i ∈ range J, (2*u/J) < ∑ i ∈ range J, (f i - f (i+1)) := by
      apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hJ.ne')
      intro i hi
      dsimp [f]
      simpa only [Real.log_div (hpos _).ne' (hpos _).ne'] using h i (mem_range.mp hi)
    have hJR : 0 < (J : ℝ) := by exact_mod_cast hJ
    have hconstant : ∑ _i ∈ range J, (2*u/J) = 2*u := by
      rw [sum_const, card_range, nsmul_eq_mul]
      field_simp
    rw [hconstant, hsum J] at hlarge
    exact hlarge.not_ge (by simpa [f] using hloss)
  obtain ⟨i, hi, hratio⟩ := hfound
  refine ⟨i, hi, hratio, ?_⟩
  have hexp : Real.exp (-2*u) * P 1 ≤ P (2^J) := by
    apply (Real.log_le_log_iff (mul_pos (Real.exp_pos _) (hpos _)) (hpos _)).mp
    rw [Real.log_mul (Real.exp_ne_zero _) (hpos _).ne', Real.log_exp]
    linarith only [hloss]
  exact hexp.trans (hmono (Nat.pow_le_pow_right (by decide) hi.le))

lemma eventual_log_le_rpow_mul {s e : ℝ} (hs : 0 < s) (he : 0 < e) :
    ∀ᶠ L : ℝ in atTop, Real.log L ≤ e * L^s := by
  filter_upwards [(isLittleO_log_rpow_atTop hs).bound he, eventually_ge_atTop (1:ℝ)] with L hL h1
  simpa only [Real.norm_of_nonneg (Real.log_nonneg h1),
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h1) s)] using hL

private lemma choose_order {L : ℝ} (hL : 20 ≤ Real.log L) (hLpos : 0 < L) :
    ∃ J : ℕ, 0 < J ∧ Real.log L / 20 ≤ (J : ℝ) ∧ ((2^J : ℕ) : ℝ) ≤ L^(1/10:ℝ) := by
  let x := Real.log L / (10 * Real.log 2)
  let J : ℕ := ⌊x⌋₊
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hx₀ : 0 < x := div_pos (by linarith) (by positivity)
  have hx₁ : Real.log L / 10 ≤ x := by
    dsimp [x]
    apply (le_div_iff₀ (by positivity : 0 < 10 * Real.log 2)).mpr
    nlinarith only [hlog2le, mul_nonneg (show 0 ≤ Real.log L by linarith) (sub_nonneg.mpr hlog2le)]
  have hfloor := Nat.lt_floor_add_one x
  have hJlower : Real.log L / 20 ≤ (J : ℝ) := by
    change x < (J : ℝ) + 1 at hfloor
    linarith only [hfloor, hx₁, hL]
  have hJpos : 0 < J := by
    exact_mod_cast (show (0:ℝ) < J by linarith only [hJlower, hL])
  refine ⟨J, hJpos, hJlower, ?_⟩
  rw [Nat.cast_pow, Nat.cast_ofNat]
  apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hLpos _)).mp
  rw [Real.log_pow, Real.log_rpow hLpos]
  have hb := mul_le_mul_of_nonneg_right (Nat.floor_le hx₀.le) hlog2.le
  change (J : ℝ) * Real.log 2 ≤ x * Real.log 2 at hb
  have hx : x * Real.log 2 = (1/10 : ℝ) * Real.log L := by
    dsimp [x]
    field_simp
  simpa only [hx] using hb

/-- Some dyadic pair of moments loses only a fraction of the total logarithmic loss. -/
theorem moment_parameters {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (N b : ℝ) (P : ℕ → ℝ),
      0 < N → L = Real.log (3*N) → Real.sqrt N * Real.exp (-saving a L) ≤ b →
      P 1 = 1/b → (∀ j, 0 < P j) → Antitone P →
      (∀ j : ℕ, 1 ≤ j → 1 / (Real.sqrt (3*N) * L * (C * L^2)^j) ≤ P j) →
      ∃ j : ℕ, 1 ≤ j ∧ Real.log (P j / P (2*j)) ≤ 40 * saving a L / Real.log L ∧
        Real.exp (-2*saving a L) ≤ b * P j := by
  have hlogC := Real.log_nonneg hC
  let e := a / (5 + Real.log C)
  have he : 0 < e := by dsimp [e]; positivity
  filter_upwards [(Real.tendsto_log_atTop.eventually_ge_atTop (20:ℝ)),
    eventual_log_le_rpow_mul (s := 1/10) (by norm_num) he, eventually_ge_atTop (1:ℝ)] with L hlogL hsmall hL N b P hN hLdef hb hFirst hP hmono hLower
  let u := saving a L
  have hLpos := zero_lt_one.trans_le hL
  have hlogLpos : 0 < Real.log L := by linarith only [hlogL]
  have hbpos : 0 < b := (mul_pos (Real.sqrt_pos.mpr hN) (Real.exp_pos _)).trans_le hb
  obtain ⟨J, hJ, hJlower, hJupper⟩ := choose_order hlogL hLpos
  have hpowpos : 0 < (L^(1/10:ℝ)) := Real.rpow_pos_of_pos hLpos _
  have hpow1 : 1 ≤ L^(1/10:ℝ) := Real.one_le_rpow hL (by norm_num)
  have hj : 1 ≤ (2 : ℕ) ^ J := one_le_pow₀ (by decide)
  have hlog3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  have hmul : L^(1/10:ℝ) * L^(1/10:ℝ) = L^(1/5:ℝ) := by
    rw [← Real.rpow_add hLpos]
    norm_num
  have hu₀ : a * L^(1/5:ℝ) ≤ u := by
    unfold u saving
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by linarith) (by norm_num))
  have hcost : Real.log 3 / 2 + Real.log L + ((2^J : ℕ) : ℝ) * (Real.log C + 2 * Real.log L) ≤ u := by
    have hcost₀ : Real.log 3 / 2 + Real.log L + ((2^J : ℕ) : ℝ) * (Real.log C + 2 * Real.log L) ≤
        (5 + Real.log C) * L^(1/10:ℝ) * Real.log L := by
      have hlogL1 : 1 ≤ Real.log L := by linarith only [hlogL]
      have hin : Real.log C + 2 * Real.log L ≤ (Real.log C + 2) * Real.log L := by
        nlinarith only [mul_nonneg hlogC (sub_nonneg.mpr hlogL1)]
      have hfac : Real.log L ≤ L^(1/10:ℝ) * Real.log L := le_mul_of_one_le_left hlogLpos.le hpow1
      have hp := mul_le_mul hJupper hin (by positivity : 0 ≤ Real.log C + 2 * Real.log L) hpowpos.le
      calc
        _ ≤ 2 * Real.log L + L^(1/10:ℝ) * ((Real.log C + 2) * Real.log L) := by linarith only [hp, hlog3, hlogL1]
        _ ≤ _ := by nlinarith only [hfac, mul_nonneg hpowpos.le hlogLpos.le]
    apply hcost₀.trans (le_trans _ hu₀)
    calc
      _ ≤ (5 + Real.log C) * L^(1/10:ℝ) * (e * L^(1/10:ℝ)) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = a * L^(1/5:ℝ) := by
        have hden : 0 < 5 + Real.log C := by linarith only [hlogC]
        have hid : (5 + Real.log C) * e = a := mul_div_cancel₀ _ hden.ne'
        calc
          _ = ((5 + Real.log C) * e) * (L^(1/10:ℝ) * L^(1/10:ℝ)) := by ring
          _ = _ := by rw [hid, hmul]
  have hlogb := Real.log_le_log (mul_pos (Real.sqrt_pos.mpr hN) (Real.exp_pos _)) hb
  rw [Real.log_mul (Real.sqrt_pos.mpr hN).ne' (Real.exp_ne_zero _), Real.log_sqrt hN.le,
    Real.log_exp] at hlogb
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hN3 : 0 < 3 * N := by positivity
  have hbase : 0 < C * L ^ 2 := by positivity
  have hweight : 0 < Real.sqrt (3 * N) * L := mul_pos (Real.sqrt_pos.mpr hN3) hLpos
  have hden := mul_pos hweight (pow_pos hbase (2^J))
  have hEnd := Real.log_le_log (one_div_pos.mpr hden) (hLower (2^J) hj)
  rw [Real.log_div one_ne_zero hden.ne', Real.log_one,
    Real.log_mul hweight.ne' (pow_ne_zero _ hbase.ne'),
    Real.log_mul (Real.sqrt_pos.mpr hN3).ne' hLpos.ne', Real.log_sqrt hN3.le,
    Real.log_pow (C * L ^ 2) (2^J), Real.log_mul hCpos.ne' (pow_ne_zero _ hLpos.ne'), Real.log_pow L 2,
    Real.log_mul (by norm_num : (3:ℝ) ≠ 0) hN.ne'] at hEnd
  have hFirst' : Real.log (P 1) = -Real.log b := by rw [hFirst, Real.log_div one_ne_zero hbpos.ne', Real.log_one, zero_sub]
  have hLoss : Real.log (P 1) - Real.log (P (2^J)) ≤ 2*u := by
    rw [hFirst']
    change Real.log N / 2 + -u ≤ Real.log b at hlogb
    norm_num only [Nat.cast_ofNat] at hEnd
    linarith only [hlogb, hEnd, hcost]
  obtain ⟨i, hi, hRatio, hMass⟩ := dyadic_moment_choice hP hmono hJ hLoss
  refine ⟨2^i, one_le_pow₀ (by decide), ?_, ?_⟩
  · have hnn : 0 ≤ u := (mul_pos (mul_pos ha (Real.rpow_pos_of_pos hLpos (1/5 : ℝ)))
      (Real.rpow_pos_of_pos hlogLpos (4/5 : ℝ))).le
    have hcomp : 2*u/(J:ℝ) ≤ 40*u/Real.log L := by
      calc
        _ ≤ 2*u/(Real.log L/20) := div_le_div_of_nonneg_left (by positivity) (by positivity) hJlower
        _ = _ := by ring
    rw [pow_succ, mul_comm (2^i) 2] at hRatio
    exact hRatio.trans hcomp
  · have hh := mul_le_mul_of_nonneg_left hMass hbpos.le
    rw [hFirst] at hh
    calc
      _ = b * (Real.exp (-2*u) * (1/b)) := by
        change Real.exp (-2*u) = b * (Real.exp (-2*u) * (1/b))
        rw [mul_left_comm, mul_one_div_cancel hbpos.ne', mul_one]
      _ ≤ _ := hh

end

end FifthLogParameters
