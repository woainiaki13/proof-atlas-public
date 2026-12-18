import Conjectures.Erdos.P66.Planes
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/- MathLab, Erdős 66. See Fields for copyright, source and MIT license. -/

/- DigitsWord -/
section
/-! The exact integer support of §4.2. The upper cutoff Q can end in the
middle of a copy of the inner radix. -/


open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit
open Plane Remote

structure Encoding (m : Fin 16 → ℕ) (p : ℕ) [Fact p.Prime] where
  pos : ∀ i, 0 < m i
  f : ℕ
  two : 2 ≤ f
  A : Atlas m (ZMod p)
  U : Planes (ZMod p) ≃ₗ[ZMod p] Planes (ZMod p)
  shifts : Shifts (ZMod p)

namespace Encoding

variable {m : Fin 16 → ℕ} {p : ℕ} [hp : Fact p.Prime]

abbrev I (m : Fin 16 → ℕ) := ∏ i, m i

variable (E : Encoding m p)

include E in
theorem I_pos : 0 < I m := Finset.prod_pos fun i _ ↦ E.pos i

theorem f_pos : 0 < E.f := lt_of_lt_of_le (by decide) E.two

def M := I m * E.f

theorem M_pos : 0 < E.M := Nat.mul_pos E.I_pos E.f_pos

def q := Raw.pos p E.M E.f 32

theorem q_pos : 0 < E.q := Raw.pos_pos hp.out.pos E.M_pos E.f_pos _

def idx (x : ℕ) : Idx m := (idxCode m).symm ⟨x % I m, Nat.mod_lt x E.I_pos⟩

@[simp] theorem idx_val (x : ℕ) : (idxCode m (E.idx x)).val = x % I m := by
  rw [idx, Equiv.apply_symm_apply]

def read (x : ℕ) : ChartWord m (ZMod p) := (E.idx x, E.U (Raw.proj p E.M E.f x))

def D (Q : ℕ) := (range Q).filter (fun x ↦ word E.A E.shifts (E.read x))

theorem mem_D {Q x : ℕ} :
    x ∈ E.D Q ↔ x < Q ∧ word E.A E.shifts (E.read x) := by simp [D]

theorem accepts {Q : ℕ} (x : ℕ) (hx : x ∈ E.D Q) :
    Remote.accepts (fun i ↦ (E.A i).domain) E.shifts (E.U (Raw.proj p E.M E.f x)) :=
  fun i ↦ Chart.mem_domain ((E.mem_D.mp hx).2 i)

def buffer (x : ℕ) : Fin E.f := ⟨x / I m % E.f, Nat.mod_lt _ E.f_pos⟩

def coins (x : ℕ) : Fin 33 → Fin E.f :=
  Fin.cases (E.buffer x) (Raw.fillers p E.M E.f E.f_pos x)

@[simp] theorem coins_zero (x : ℕ) : E.coins x 0 = E.buffer x := rfl

@[simp] theorem coins_succ (x : ℕ) (i : Fin 32) :
    E.coins x i.succ = Raw.fillers p E.M E.f E.f_pos x i := rfl

theorem read_injective {x y : ℕ} (ht : x/E.q = y/E.q) (hr : E.read x = E.read y)
    (hc : E.coins x = E.coins y) : x = y := by
  have hi : E.idx x = E.idx y := congrArg Prod.fst hr
  have hidx : x % I m = y % I m := by rw [← E.idx_val x, ← E.idx_val y, hi]
  have hv : Raw.proj p E.M E.f x = Raw.proj p E.M E.f y :=
    E.U.injective (congrArg Prod.snd hr)
  have hf : Raw.fillers p E.M E.f E.f_pos x = Raw.fillers p E.M E.f E.f_pos y :=
    funext fun i ↦ congrFun hc i.succ
  have hb : x/I m % E.f = y/I m % E.f := congrArg Fin.val (congrFun hc 0)
  have he := Raw.tail_eq E.f_pos hv hf ht 0 (Nat.zero_le _)
  simp only [Raw.tail, Raw.pos, pow_zero, Nat.mul_one, M, ← Nat.div_div_eq_div_mul] at he
  exact Raw.eq_of_mod_div hidx (Raw.eq_of_mod_div hb he)

end Encoding
end Erdos66.Digit
end
end

/- AlgebraWordCount -/
section
/-!
Section 4.2. Subtracting the successive translations is a triangular
permutation. For fixed indices the unshifted choices form a Cartesian product.
-/


namespace Erdos66.Plane

open Remote Finset

variable {m : Fin 16 → ℕ} {F : Type*} [Field F] {f : Shifts F}

def residual (f : Shifts F) (x : Planes F) : Planes F := fun i ↦ x i - f i x

theorem residual_injective (hf : PrefixShift f) : Function.Injective (residual f) := by
  intro x y he
  have hs (n : ℕ) : Prefix n x y := by
    induction n with
    | zero => exact fun _ h ↦ (Nat.not_lt_zero _ h).elim
    | succ n ih =>
      intro i hi
      have h := congrFun he i
      unfold residual at h
      have hh := hf i x y (fun j hj ↦ ih j (by omega))
      simp only [hh, sub_left_inj] at h
      exact h
  exact funext (fun i ↦ hs 16 i i.isLt)

variable [DecidableEq F] [Fintype F] {A : Atlas m F} {ε : ℝ}

theorem words_fiber (hA : ∀ i, (A i).Good ε) (hf : PrefixShift f) (q : Idx m) :
    ((words A f).filter fun x ↦ x.1 = q).card =
      ∏ i, (Fintype.card F + m i - 2) := by
  classical
  let T := Fintype.piFinset (fun i ↦ (A i).E (q i))
  have hcard : T.card = ∏ i, (Fintype.card F + m i - 2) := by
    unfold T
    rw [Fintype.card_piFinset]
    exact prod_congr rfl fun i _ ↦ (hA i).card _
  rw [← hcard]
  apply card_bij (fun x _ ↦ residual f x.2)
  · intro x hx
    obtain ⟨hw, he⟩ := mem_filter.mp hx
    unfold T
    rw [← he]
    exact Fintype.mem_piFinset.mpr (mem_words.mp hw)
  · intro x hx y hy h
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      (residual_injective hf h)
  · intro y hy
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective (residual_injective hf) y
    rw [← hx] at hy
    exact ⟨(q, x), mem_filter.mpr ⟨mem_words.mpr (Fintype.mem_piFinset.mp hy), rfl⟩, hx⟩

theorem words_card (hA : ∀ i, (A i).Good ε) (hf : PrefixShift f) :
    (words A f).card = (∏ i, m i) * ∏ i, (Fintype.card F + m i - 2) := by
  classical
  have hs : Set.MapsTo Prod.fst (words A f : Set (ChartWord m F)) (univ : Finset (Idx m)) :=
    fun _ _ ↦ mem_univ _
  rw [card_eq_sum_card_fiberwise hs]
  simp only [words_fiber hA hf, sum_const, card_univ, Idx, Fintype.card_pi,
    Fintype.card_fin, smul_eq_mul]

end Erdos66.Plane
end

/- DigitsRead -/
section
/-! Periodicity and exact enumeration before restricting to the outer
radix. The finite inverse is obtained from injectivity and equal sizes. -/


open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit
open Plane Remote

namespace Raw

theorem value_mod (p M f x : ℕ) {j : ℕ} (hj : j < 32) :
    value p M f (x % pos p M f 32) j = value p M f x j := by
  have hd : pos p M f j * p ∣ pos p M f 32 := by
    refine ⟨f * (p*f)^(32-(j+1)), ?_⟩
    unfold pos
    calc
      _ = M * (p*f)^((j+1)+(32-(j+1))) := by rw [Nat.add_sub_of_le hj]
      _ = _ := by rw [pow_add, pow_succ]; ac_rfl
  have HH := congrArg (fun y ↦ y / pos p M f j) (Nat.mod_mod_of_dvd x hd)
  simp only [Nat.mod_mul_right_div_self] at HH
  exact (ZMod.natCast_eq_natCast_iff' _ _ p).mpr HH

theorem proj_mod (p M f x : ℕ) :
    proj p M f (x % pos p M f 32) = proj p M f x := by
  funext i
  exact Prod.ext (value_mod _ _ _ _ (by omega : 2*i.val < 32))
    (value_mod _ _ _ _ (by omega : 2*i.val+1 < 32))

end Raw

namespace Encoding

variable {m : Fin 16 → ℕ} {p : ℕ} [hp : Fact p.Prime]
variable (E : Encoding m p)

theorem q_eq : E.q = I m * E.f^33 * p^32 := by
  unfold q Raw.pos M
  rw [mul_pow, show E.f^33 = E.f^32 * E.f by rw [pow_succ]]
  ac_rfl

theorem idx_mod (x : ℕ) : E.idx (x % E.q) = E.idx x := by
  apply (idxCode m).injective
  apply Fin.ext
  rw [idx_val, idx_val]
  exact Nat.mod_mod_of_dvd x (dvd_mul_of_dvd_left (dvd_mul_right (I m) E.f) _)

theorem read_mod (x : ℕ) : E.read (x % E.q) = E.read x := by
  unfold read
  rw [idx_mod, q, Raw.proj_mod]

theorem mem_D_mod (Q x : ℕ) : x ∈ E.D Q ↔ x < Q ∧ x % E.q ∈ E.D E.q := by
  rw [mem_D, mem_D, read_mod, and_iff_right (Nat.mod_lt x E.q_pos)]

theorem reader_card :
    Fintype.card (ChartWord m (ZMod p) × (Fin 33 → Fin E.f)) = E.q := by
  rw [Fintype.card_prod, Fintype.card_prod]
  have hi : Fintype.card (Idx m) = I m :=
    (Fintype.card_congr (idxCode m)).trans (Fintype.card_fin _)
  have hc : Fintype.card (Planes (ZMod p)) = p^32 := by
    change Fintype.card (Fin 16 → ZMod p × ZMod p) = _
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, ZMod.card, ← sq, ← pow_mul]
  rw [hi, hc, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, q_eq]
  ac_rfl

def reader : Fin E.q ≃ ChartWord m (ZMod p) × (Fin 33 → Fin E.f) :=
  Equiv.ofBijective (fun x ↦ (E.read x.val, E.coins x.val)) (by
    rw [Fintype.bijective_iff_injective_and_card, E.reader_card, Fintype.card_fin]
    refine ⟨?_,rfl⟩
    intro x y he
    apply Fin.ext
    exact E.read_injective (by rw [Nat.div_eq_of_lt x.isLt, Nat.div_eq_of_lt y.isLt])
      (congrArg Prod.fst he) (congrArg Prod.snd he))

def write (w : ChartWord m (ZMod p)) (u : Fin 33 → Fin E.f) := (E.reader.symm (w,u)).val

theorem write_lt (w : ChartWord m (ZMod p)) (u : Fin 33 → Fin E.f) : E.write w u < E.q :=
  (E.reader.symm (w,u)).isLt

@[simp] theorem read_write (w : ChartWord m (ZMod p)) (u : Fin 33 → Fin E.f) :
    E.read (E.write w u) = w := congrArg Prod.fst (E.reader.apply_symm_apply (w,u))

@[simp] theorem coins_write (w : ChartWord m (ZMod p)) (u : Fin 33 → Fin E.f) :
    E.coins (E.write w u) = u := congrArg Prod.snd (E.reader.apply_symm_apply (w,u))

theorem write_read {x : ℕ} (hx : x < E.q) : E.write (E.read x) (E.coins x) = x :=
  congrArg Fin.val (E.reader.symm_apply_apply ⟨x,hx⟩)

theorem inner_card {ε : ℝ} (hA : ∀ i, (E.A i).Good ε) (hf : PrefixShift E.shifts) :
    #(E.D E.q) = I m * E.f^33 * ∏ i, (p + m i - 2) := by
  have hh : #(E.D E.q) = #(words E.A E.shifts ×ˢ (univ : Finset (Fin 33 → Fin E.f))) := by
    refine card_bij' (fun x _ ↦ (E.read x,E.coins x)) (fun w _ ↦ E.write w.1 w.2)
      ?_ ?_ ?_ ?_
    · exact fun x hx ↦ mk_mem_product (mem_words.mpr (E.mem_D.mp hx).2) (mem_univ _)
    · intro w hw
      rw [E.mem_D, E.read_write]
      exact ⟨E.write_lt _ _,mem_words.mp (mem_product.mp hw).1⟩
    · exact fun x hx ↦ E.write_read (E.mem_D.mp hx).1
    · exact fun _ _ ↦ Prod.ext (E.read_write _ _) (E.coins_write _ _)
  rw [hh, card_product, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    words_card hA hf, ZMod.card]
  exact Nat.mul_right_comm _ _ _

end Encoding
end Erdos66.Digit
end
end

/- DigitsCarry -/
section
/-! Carry arithmetic in §§4.2 and 6. The low overflow at a position may
depend on the entire prescribed carry string. -/


open Finset
namespace Erdos66
namespace Digit

theorem bit_bound (b : Bool) : b.toNat ≤ 1 := by
  cases b <;> decide

/-- Target minus the input bit, reduced to the canonical representative. -/
def adjusted (q t : ℕ) (h : Bool) :=
  if h.toNat > t then q - 1 else t - h.toNat

theorem adjusted_lt {q t : ℕ} (ht : t < q) (h : Bool) : adjusted q t h < q := by
  unfold adjusted
  split <;> omega

/-- Carry from an entry of the list with no incoming bit. -/
theorem adjusted_carry {q t x y : ℕ} {h e : Bool}
    (hx : x < q) (hy : y < q)
    (hs : x + y = adjusted q t h + q * e.toNat) :
    x + y + h.toNat = t + q * (e.toNat + (if h.toNat > t then 1 else 0)) ∧
      e.toNat + (if h.toNat > t then 1 else 0) ≤ 1 := by
  by_cases ht : h.toNat > t
  · have hh := bit_bound h
    cases e <;> simp [adjusted, ht] at hs ⊢ <;> omega
  · simp only [adjusted, ite_eq_right ht, Nat.add_zero] at hs ⊢
    exact ⟨by omega, bit_bound e⟩

/-- The bit marking which half contains each summand fixes the carry.
This also works for odd radices. -/
theorem carry_of_halves {q t x y z w : ℕ} {h e e' : Bool}
    (hx : x < q) (hy : y < q) (hz : z < q) (hw : w < q)
    (h₁ : 2*x < q ↔ 2*z < q) (h₂ : 2*y < q ↔ 2*w < q)
    (hs : x + y + h.toNat = t + q * e.toNat)
    (hs' : z + w + h.toNat = t + q * e'.toNat) : e = e' := by
  cases e <;> cases e' <;> first | rfl | (simp at hs hs'; omega)

/-- A recorded free digit, the target and the input bit determine
the opposite digit and output bit together. -/
theorem free_unique {q t x y z : ℕ} {h e e' : Bool}
    (hy : y < q) (hz : z < q)
    (hs : x + y + h.toNat = t + q * e.toNat)
    (hs' : x + z + h.toNat = t + q * e'.toNat) : y = z ∧ e = e' := by
  cases e <;> cases e' <;> simp at hs hs' ⊢ <;> omega

theorem free_exists {q t x : ℕ} (hx : x < q) (ht : t < q) (h : Bool) :
    ∃ y < q, ∃ e : Bool, x + y + h.toNat = t + q * e.toNat := by
  have hh := bit_bound h
  by_cases H : x + h.toNat ≤ t
  · refine ⟨t - (x + h.toNat), by omega, false, ?_⟩
    simp
    omega
  · refine ⟨t + q - (x + h.toNat), by omega, true, ?_⟩
    simp
    omega

/-- Fixed fillers determine both the low overflow and the full carry. -/
theorem filler_bits_unique {f j x y : ℕ} {d e d' e' : Bool}
    (hf : 2 ≤ f)
    (hs : x + y + d.toNat = j + f * e.toNat)
    (hs' : x + y + d'.toNat = j + f * e'.toNat) : d = d' ∧ e = e' := by
  have hd := bit_bound d
  have hd' := bit_bound d'
  have ee : e = e' := by
    cases e <;> cases e' <;> first | rfl | (simp at hs hs'; omega)
  subst e'
  cases d <;> cases d' <;> simp at hs hs' ⊢ <;> omega

/-- Ordered choices of fillers, including the buffer case. -/
def fillers (f j : ℕ) (d e : Bool) :=
  ((range f ×ˢ range f).filter fun p ↦
    p.1 + p.2 + d.toNat = j + f * e.toNat).card

theorem fillers_eq {f j : ℕ} (hj : j < f) (d e : Bool) :
    fillers f j d e =
      if e then f - j - 1 + d.toNat else j + 1 - d.toNat := by
  let s := j + f * e.toNat
  have hd := bit_bound d
  have H : fillers f j d e =
      #(Ico (s + 1 - (d.toNat + f)) (min f (s + 1 - d.toNat))) := by
    refine card_bij' (fun p _ ↦ p.1) (fun a _ ↦ (a, s - (a + d.toNat))) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product, mem_range] at hp
      simp only [mem_Ico, lt_min_iff]
      unfold s
      omega
    · intro a ha
      simp only [mem_Ico, lt_min_iff] at ha
      simp only [mem_filter, mem_product, mem_range]
      unfold s at ha ⊢
      omega
    · rintro ⟨x, y⟩ hp
      simp only [mem_filter, mem_product, mem_range] at hp
      apply Prod.ext
      · rfl
      · change s - (x + d.toNat) = y
        unfold s
        omega
    · intro a _
      rfl
  rw [H, Nat.card_Ico]
  cases e <;> simp [s] <;> omega

def lower (f j : ℕ) (e : Bool) := if e then f - j - 1 else j

theorem fillers_between {f j : ℕ} (hj : j < f) (d e : Bool) :
    lower f j e ≤ fillers f j d e ∧ fillers f j d e ≤ lower f j e + 1 := by
  rw [fillers_eq hj]
  have hd := bit_bound d
  cases e <;> simp [lower] <;> omega

/-- Sum the separate bounds over all strings of carries. -/
theorem sum_filler_bounds {n f : ℕ} (j : Fin n → ℕ) (hj : ∀ i, j i < f) (a : ℕ) :
    (∑ e : Fin n → Bool, ∏ i, (lower f (j i) (e i) + a)) = (f - 1 + 2*a)^n := by
  rw [← Fintype.prod_sum (fun i b ↦ lower f (j i) b + a)]
  have H (i : Fin n) : (∑ b, (lower f (j i) b + a)) = f - 1 + 2*a := by
    rw [Fintype.sum_bool]
    have hi := hj i
    simp [lower]
    omega
  simp_rw [H]
  simp

/-- The lower and upper product bounds hold for arbitrary dependence
of every low overflow on all n bits. In the manuscript n = 33. -/
theorem filler_sum_between {n f : ℕ} (hf : 0 < f)
    (j : Fin n → ℕ) (hj : ∀ i, j i < f)
    (d : (Fin n → Bool) → Fin n → Bool) :
    (f-1)^n ≤ ∑ e : Fin n → Bool, ∏ i, fillers f (j i) (d e i) (e i) ∧
      (∑ e : Fin n → Bool, ∏ i, fillers f (j i) (d e i) (e i)) ≤ (f+1)^n := by
  have h₀ := sum_filler_bounds j hj 0
  have h₁ := sum_filler_bounds j hj 1
  rw [show f - 1 + 2*1 = f+1 by omega] at h₁
  simp only [Nat.mul_zero, Nat.add_zero] at h₀
  rw [← h₀, ← h₁]
  constructor
  · exact sum_le_sum fun e _ ↦ prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _)
      fun i _ ↦ (fillers_between (hj i) (d e i) (e i)).1
  · exact sum_le_sum fun e _ ↦ prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _)
      fun i _ ↦ (fillers_between (hj i) (d e i) (e i)).2

/-- The set of complete low-part solutions may vary with the prescribed
carry string. Each solution may have a different vector of low overflows. -/
theorem filler_branches {n f a b : ℕ} {α : Type*} (hf : 0 < f)
    (j : Fin n → ℕ) (hj : ∀ i, j i < f) (S : (Fin n → Bool) → Finset α)
    (hs : ∀ e, a ≤ #(S e) ∧ #(S e) ≤ b)
    (d : (Fin n → Bool) → α → Fin n → Bool) :
    let N := ∑ e : Fin n → Bool, ∑ x ∈ S e, ∏ i, fillers f (j i) (d e x i) (e i)
    a * (f-1)^n ≤ N ∧ N ≤ b * (f+1)^n := by
  dsimp only
  have h₀ := sum_filler_bounds j hj 0
  have h₁ := sum_filler_bounds j hj 1
  rw [show f - 1 + 2*1 = f+1 by omega] at h₁
  simp only [Nat.mul_zero, Nat.add_zero] at h₀
  rw [← h₀, ← h₁, mul_sum, mul_sum]
  constructor
  · refine sum_le_sum fun e _ ↦ ?_
    refine (Nat.mul_le_mul_right _ (hs e).1).trans ?_
    rw [← sum_const_nat (s := S e) (f := fun _ ↦ ∏ i, lower f (j i) (e i))
      (fun _ _ ↦ rfl)]
    exact sum_le_sum fun x _ ↦ prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _)
      fun i _ ↦ (fillers_between (hj i) (d e x i) (e i)).1
  · refine sum_le_sum fun e _ ↦ ?_
    refine le_trans ?_ (Nat.mul_le_mul_right _ (hs e).2)
    rw [← sum_const_nat (s := S e) (f := fun _ ↦ ∏ i, (lower f (j i) (e i) + 1))
      (fun _ _ ↦ rfl)]
    exact sum_le_sum fun x _ ↦ prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _)
      fun i _ ↦ (fillers_between (hj i) (d e x i) (e i)).2

end Digit
end Erdos66
end

/- DigitsJoin -/
section
/-! Mixed radix pairs of actual integers. Fully free blocks, restricted
blocks and joined blocks use the same finite convolution. -/


open Finset
namespace Erdos66.Digit

/-- Concatenate a low digit of radix q with a high digit. -/
def pack (q : ℕ) (p : ℕ × ℕ) := p.1 + q * p.2

theorem pack_mod {q x : ℕ} (hx : x < q) (a : ℕ) : (x + q*a) % q = x := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem pack_div {q x : ℕ} (hx : x < q) (a : ℕ) : (x + q*a) / q = a := by
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hx), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem pack_inj {q x y a b : ℕ} (hx : x < q) (hy : y < q)
    (eq : x + q*a = y + q*b) : x = y ∧ a = b := by
  constructor
  · have hh := congrArg (fun i ↦ i % q) eq
    simpa only [pack_mod hx, pack_mod hy] using hh
  · have hh := congrArg (fun i ↦ i / q) eq
    simpa only [pack_div hx, pack_div hy] using hh

def packSet (q : ℕ) (X Y : Finset ℕ) := (X ×ˢ Y).image (pack q)

theorem mem_packSet {q x : ℕ} {X Y : Finset ℕ} (hx : ∀ a ∈ X, a < q) :
    x ∈ packSet q X Y ↔ x % q ∈ X ∧ x / q ∈ Y := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.mp h
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    change (a + q*b) % q ∈ X ∧ (a + q*b) / q ∈ Y
    rw [pack_mod (hx _ ha), pack_div (hx _ ha)]
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    exact mem_image.mpr ⟨(x % q, x/q), mk_mem_product ha hb, Nat.mod_add_div x q⟩

theorem card_packSet {q : ℕ} {X Y : Finset ℕ} (hx : ∀ a ∈ X, a < q) :
    #(packSet q X Y) = #X * #Y := by
  rw [packSet, card_image_of_injOn, card_product]
  intro p hp p' hp' he
  have e := pack_inj (hx _ (mem_product.mp hp).1) (hx _ (mem_product.mp hp').1) he
  exact Prod.ext e.1 e.2

theorem lt_packSet {q m x : ℕ} {X Y : Finset ℕ}
    (hx : ∀ a ∈ X, a < q) (hy : ∀ b ∈ Y, b < m)
    (he : x ∈ packSet q X Y) : x < q*m := by
  obtain ⟨⟨a,b⟩, hp, rfl⟩ := mem_image.mp he
  obtain ⟨ha, hb⟩ := mem_product.mp hp
  calc
    pack q (a,b) < q + q*b := Nat.add_lt_add_right (hx _ ha) _
    _ = q * (b+1) := by ring
    _ ≤ q*m := Nat.mul_le_mul_left q (hy _ hb)

/-- Split an ordinary sum at the boundary between digits.
The intermediate carry is selected by comparing the low sum with q. -/
theorem split_sum {q u t a b : ℕ} (hu : u < 2*q) (ht : t < q) (z : Bool) :
    (u + q*a = t + q*b ∧ decide (q ≤ u) = z) ↔
      u = t + q * z.toNat ∧ a + z.toNat = b := by
  cases z
  · simp
    constructor
    · rintro ⟨h₁, h₂⟩
      exact pack_inj h₂ ht h₁
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, ht⟩
  · simp
    constructor
    · rintro ⟨h₁, h₂⟩
      have h₃ : (u-q) + q*(a+1) = t + q*b := by
        rw [Nat.mul_succ]
        omega
      have h₄ := pack_inj (show u-q < q by omega) ht h₃
      omega
    · rintro ⟨rfl, rfl⟩
      rw [Nat.mul_succ]
      omega

structure Block where
  q : ℕ
  pos : 0 < q
  left : Finset ℕ
  right : Finset ℕ
  left_lt : ∀ x ∈ left, x < q
  right_lt : ∀ x ∈ right, x < q

namespace Block

def join (A B : Block) : Block where
  q := A.q * B.q
  pos := Nat.mul_pos A.pos B.pos
  left := packSet A.q A.left B.left
  right := packSet A.q A.right B.right
  left_lt _ h := lt_packSet A.left_lt B.left_lt h
  right_lt _ h := lt_packSet A.right_lt B.right_lt h

theorem join_left (A B : Block) : #(A.join B).left = #A.left * #B.left :=
  card_packSet A.left_lt

theorem join_right (A B : Block) : #(A.join B).right = #A.right * #B.right :=
  card_packSet A.right_lt

/-- A carry-specific fiber of the ordinary ordered sum. -/
def pairs (A : Block) (t : ℕ) (h e : Bool) :=
  (A.left ×ˢ A.right).filter fun p ↦ p.1 + p.2 + h.toNat = t + A.q * e.toNat

theorem mem_pairs {A : Block} {t : ℕ} {h e : Bool} {p : ℕ × ℕ} :
    p ∈ A.pairs t h e ↔
    (p.1 ∈ A.left ∧ p.2 ∈ A.right) ∧ p.1 + p.2 + h.toNat = t + A.q * e.toNat := by
  rw [pairs, mem_filter, mem_product]

def mid (q : ℕ) (h : Bool) (p : ℕ × ℕ) :=
  decide (q ≤ p.1 % q + p.2 % q + h.toNat)

def lowPair (q : ℕ) (p : ℕ × ℕ) := (p.1 % q, p.2 % q)

def highPair (q : ℕ) (p : ℕ × ℕ) := (p.1 / q, p.2 / q)

def packPair (q : ℕ) (r : (ℕ × ℕ) × (ℕ × ℕ)) :=
  (r.1.1 + q*r.2.1, r.1.2 + q*r.2.2)

theorem split_packPair {q : ℕ} {x y : ℕ × ℕ} (hx : x.1 < q) (hy : x.2 < q) :
    lowPair q (packPair q (x,y)) = x ∧ highPair q (packPair q (x,y)) = y := by
  simp only [packPair, lowPair, highPair, pack_mod hx, pack_mod hy, pack_div hx,
    pack_div hy, Prod.mk.eta, and_self]

theorem pack_splitPair (q : ℕ) (p : ℕ × ℕ) :
    packPair q (lowPair q p, highPair q p) = p := by
  simp only [packPair, lowPair, highPair, Nat.mod_add_div, Prod.mk.eta]

theorem mem_join_filter (A B : Block) {t : ℕ} (ht : t < A.q) (s : ℕ) (h e z : Bool)
    (p : ℕ × ℕ) :
    p ∈ ((A.join B).pairs (t + A.q*s) h e).filter (fun r ↦ mid A.q h r = z) ↔
    (lowPair A.q p, highPair A.q p) ∈ A.pairs t h z ×ˢ B.pairs s z e := by
  have hx := Nat.mod_lt p.1 A.pos
  have hy := Nat.mod_lt p.2 A.pos
  have hh := bit_bound h
  have hu : p.1 % A.q + p.2 % A.q + h.toNat < 2*A.q := by omega
  have heq : p.1 + p.2 + h.toNat =
      (p.1 % A.q + p.2 % A.q + h.toNat) + A.q*(p.1/A.q + p.2/A.q) := by
    rw [Nat.mul_add]
    have hu₁ := Nat.mod_add_div p.1 A.q
    have hu₂ := Nat.mod_add_div p.2 A.q
    omega
  rw [mem_filter, mem_pairs]
  simp only [mem_pairs, join, mem_packSet A.left_lt, mem_packSet A.right_lt,
    mid, lowPair, highPair, mem_product]
  rw [heq, show t + A.q*s + A.q*B.q*e.toNat = t + A.q*(s + B.q*e.toNat) by ring]
  have H := split_sum (a := p.1 / A.q + p.2 / A.q) (b := s + B.q * e.toNat) hu ht z
  tauto

theorem card_join_filter (A B : Block) {t : ℕ} (ht : t < A.q) (s : ℕ) (h e z : Bool) :
    #(((A.join B).pairs (t + A.q*s) h e).filter (fun r ↦ mid A.q h r = z)) =
      #(A.pairs t h z) * #(B.pairs s z e) := by
  rw [← card_product]
  refine card_bij' (fun p _ ↦ (lowPair A.q p, highPair A.q p))
    (fun r _ ↦ packPair A.q r) ?_ ?_ ?_ ?_
  · exact fun p hp ↦ (mem_join_filter A B ht s h e z p).mp hp
  · rintro ⟨x,y⟩ hp
    have hx := (mem_pairs.mp (mem_product.mp hp).1).1
    have H := split_packPair (y := y) (A.left_lt _ hx.1) (A.right_lt _ hx.2)
    rw [mem_join_filter A B ht, H.1, H.2]
    exact hp
  · exact fun p _ ↦ pack_splitPair A.q p
  · rintro ⟨x,y⟩ hp
    have hx := (mem_pairs.mp (mem_product.mp hp).1).1
    have H := split_packPair (y := y) (A.left_lt _ hx.1) (A.right_lt _ hx.2)
    exact Prod.ext H.1 H.2

/-- Split the full integer representation count, with both incoming and
final carries fixed. There is no assumption on either support. -/
theorem card_join (A B : Block) {t : ℕ} (ht : t < A.q) (s : ℕ) (h e : Bool) :
    #((A.join B).pairs (t + A.q*s) h e) =
      ∑ z : Bool, #(A.pairs t h z) * #(B.pairs s z e) := by
  rw [Fintype.sum_bool, ← card_join_filter A B ht s h e true,
    ← card_join_filter A B ht s h e false]
  simpa only [Bool.not_eq_true] using
    (card_filter_add_card_filter_not (s := (A.join B).pairs (t + A.q*s) h e)
      (fun p ↦ mid A.q h p = true)).symm

end Block
end Erdos66.Digit
end

/- DigitsRawCarry -/
section
/-! Exact carry propagation through the initial index block, buffer,
and thirty-two raw coordinates. -/


open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit
open Plane Remote

namespace Raw

def digit (x d r : ℕ) := x/d % r

theorem carry_one (x y : ℕ) : carry x y 1 = false := by simp [carry, Nat.mod_one]

theorem digit_mod {x t d r : ℕ} (h : x % (d*r) = t % (d*r)) :
    digit x d r = digit t d r := by
  simpa only [Nat.mod_mul_right_div_self, digit] using congrArg (· / d) h

theorem digit_mod_of_dvd {x t d r q : ℕ} (hd : d*r ∣ q) (h : x % q = t % q) :
    digit x d r = digit t d r := by
  apply digit_mod
  rw [← Nat.mod_mod_of_dvd x hd, ← Nat.mod_mod_of_dvd t hd, h]

theorem mod_next {x t d r : ℕ} (h : x % d = t % d) (he : digit x d r = digit t d r) :
    x % (d*r) = t % (d*r) := by
  apply eq_of_mod_div (d := d)
  · rw [Nat.mod_mod_of_dvd x (dvd_mul_right _ _), Nat.mod_mod_of_dvd t (dvd_mul_right _ _), h]
  · rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self]
    exact he

theorem carry_digit {d r : ℕ} (hd : 0 < d) (hr : 0 < r) (x y : ℕ) :
    digit x d r + digit y d r + (carry x y d).toNat =
      digit (x+y) d r + r*(carry x y (d*r)).toNat := by
  have h₁ := Nat.mod_add_div (x/d) r
  have h₂ := Nat.mod_add_div (y/d) r
  have h₃ := Nat.mod_add_div ((x+y)/d) r
  have h₄ := div_add x y hd
  have h₅ := congrArg (fun z ↦ r*z) (div_add x y (Nat.mul_pos hd hr))
  simp only [Nat.div_div_eq_div_mul] at h₁ h₂ h₃
  simp only [Nat.mul_add] at h₅
  unfold digit
  omega

def bit (x y r : ℕ) (b : Bool) := decide (r ≤ x+y+b.toNat)

theorem split_bit {x y t r : ℕ} (hx : x < r) (hy : y < r) (h : Bool)
    (he : (x+y+h.toNat) % r = t) :
    x+y+h.toNat = t+r*(bit x y r h).toNat := by
  subst t
  have hb := bit_bound h
  by_cases hh : r ≤ x+y+h.toNat
  · simp only [bit, decide_eq_true hh, Bool.toNat_true, Nat.mul_one]
    rw [Nat.mod_eq_sub_mod hh, Nat.mod_eq_of_lt (show x+y+h.toNat-r < r by omega)]
    omega
  · simp [bit,hh,Nat.mod_eq_of_lt (lt_of_not_ge hh)]

theorem actual_bit {d r : ℕ} (hd : 0 < d) (hr : 0 < r) (x y : ℕ) :
    bit (digit x d r) (digit y d r) r (carry x y d) = carry x y (d*r) := by
  have hc := carry_digit hd hr x y
  have ht : digit (x+y) d r < r := Nat.mod_lt _ hr
  unfold bit
  rw [hc]
  cases carry x y (d*r) <;> simp [ht]

end Raw

namespace Encoding

variable {m : Fin 16 → ℕ} {p : ℕ} [hp : Fact p.Prime]
variable (E : Encoding m p)

def place : ℕ → ℕ
  | 0 => 1
  | i+1 => Raw.pos p E.M E.f i

def radix (m : Fin 16 → ℕ) (p : ℕ) : ℕ → ℕ
  | 0 => I m
  | _+1 => p

theorem place_pos (i : ℕ) : 0 < E.place i := by
  cases i
  · exact Nat.one_pos
  · exact Raw.pos_pos hp.out.pos E.M_pos E.f_pos _

include E in
theorem radix_pos (i : ℕ) : 0 < radix m p i := by
  cases i
  · exact E.I_pos
  · exact hp.out.pos

theorem place_succ (i : ℕ) : E.place (i+1) = E.place i * radix m p i * E.f := by
  cases i with
  | zero => simp [place, radix, Raw.pos, M]
  | succ i =>
    simp only [place, radix, Raw.pos, pow_succ, Nat.mul_assoc]

theorem place_dvd {i j : ℕ} (h : i ≤ j) : E.place i ∣ E.place j := by
  induction h with
  | refl => exact dvd_refl _
  | step h ih =>
    rw [E.place_succ]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ih _) _

theorem place_dvd_q (i : Fin 33) : E.place (i.val+1) ∣ E.q :=
  E.place_dvd i.isLt

def low (x : ℕ) (i : Fin 33) := Raw.digit x (E.place i) (radix m p i)

theorem low_lt (x : ℕ) (i : Fin 33) : E.low x i < radix m p i :=
  Nat.mod_lt _ (E.radix_pos i)

theorem low_zero (x : ℕ) : E.low x 0 = x % I m := by
  simp [low, Raw.digit, place, radix]

theorem coin_val (x : ℕ) (i : Fin 33) :
    (E.coins x i).val = Raw.digit x (E.place i * radix m p i) E.f := by
  cases i using Fin.cases with
  | zero => simp [coins_zero, buffer, Raw.digit, place, radix]
  | succ i => simp [Raw.fillers, Raw.tail, Raw.digit, place, radix, Nat.div_div_eq_div_mul]

abbrev Bits := Fin 33 → Bool

def incoming (b : Bits) : Bits := Fin.cases false (fun i ↦ b i.castSucc)

def bits (x y : ℕ) : Bits := fun i ↦ Raw.carry x y (E.place (i.val+1))

theorem incoming_bits (x y : ℕ) (i : Fin 33) :
    incoming (E.bits x y) i = Raw.carry x y (E.place i) := by
  cases i using Fin.cases with
  | zero => exact (Raw.carry_one x y).symm
  | succ i => rfl

def overflow (x y : ℕ) (b : Bits) (i : Fin 33) :=
  Raw.bit (E.low x i) (E.low y i) (radix m p i) (incoming b i)

theorem overflow_bits (x y : ℕ) (i : Fin 33) :
    E.overflow x y (E.bits x y) i = Raw.carry x y (E.place i * radix m p i) := by
  rw [overflow, incoming_bits]
  exact Raw.actual_bit (E.place_pos i) (E.radix_pos i) x y

def LowSum (t x y : ℕ) (b : Bits) : Prop :=
  ∀ i, (E.low x i + E.low y i + (incoming b i).toNat) % radix m p i = E.low t i

def CoinSum (t x y : ℕ) (b : Bits) : Prop :=
  ∀ i, (E.coins x i).val + (E.coins y i).val + (E.overflow x y b i).toNat =
    (E.coins t i).val + E.f * (b i).toNat

theorem lowSum_bits {t x y : ℕ} (he : (x+y) % E.q = t) : E.LowSum t x y (E.bits x y) := by
  intro i
  have hd := E.place_dvd_q i
  rw [E.place_succ] at hd
  have h := Raw.digit_mod_of_dvd (dvd_trans (dvd_mul_right _ E.f) hd)
    (show (x+y) % E.q = t % E.q by rw [← he, Nat.mod_mod])
  unfold low
  rw [incoming_bits, Raw.carry_digit (E.place_pos i) (E.radix_pos i), ← h]
  exact pack_mod (E.low_lt (x+y) i) _

theorem coinSum_bits {t x y : ℕ} (he : (x+y) % E.q = t) : E.CoinSum t x y (E.bits x y) := by
  intro i
  have hd := E.place_dvd_q i
  rw [E.place_succ] at hd
  have h := Raw.digit_mod_of_dvd hd (show (x+y) % E.q = t % E.q by rw [← he, Nat.mod_mod])
  rw [E.coin_val, E.coin_val, E.coin_val, E.overflow_bits, ← h, bits, E.place_succ]
  exact Raw.carry_digit (Nat.mul_pos (E.place_pos i) (E.radix_pos i)) E.f_pos x y

end Encoding
end Erdos66.Digit
end
end

/- DigitsPath -/
section
/-! Local equations imply the global sum. At fixed fillers, there is
only one possible path of thirty-three output bits. -/


open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit

namespace Raw

theorem sum_step {d r t x y : ℕ} (hd : 0 < d) (hr : 0 < r) (h : (x+y) % d = t % d)
    {e : Bool} (he : digit x d r + digit y d r + (carry x y d).toNat =
      digit t d r + r*e.toNat) :
    (x+y) % (d*r) = t % (d*r) ∧ e = carry x y (d*r) := by
  rw [carry_digit hd hr] at he
  have H := pack_inj (show digit (x+y) d r < r from Nat.mod_lt _ hr)
    (show digit t d r < r from Nat.mod_lt _ hr) he
  refine ⟨mod_next h H.1, ?_⟩
  have H' := H.2
  cases he' : carry x y (d*r) <;> cases e <;> simp_all

end Raw

namespace Encoding

variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime]
variable (E : Encoding m p) {t x y : ℕ} {b : Bits}

theorem unique_bits {x' y' : ℕ} {b' : Bits} (hc : E.CoinSum t x y b)
    (hc' : E.CoinSum t x' y' b') (hx : E.coins x = E.coins x')
    (hy : E.coins y = E.coins y') : b = b' := by
  funext i
  have H := hc i
  rw [hx,hy] at H
  exact (filler_bits_unique E.two H (hc' i)).2

theorem incoming_previous (i : Fin 33)
    (h : ∀ k : Fin 33, k.val+1 = i.val → b k = Raw.carry x y (E.place i.val)) :
    incoming b i = Raw.carry x y (E.place i.val) := by
  cases i using Fin.cases with
  | zero => exact (Raw.carry_one _ _).symm
  | succ i => exact h i.castSucc rfl

theorem sum_prefix (hl : E.LowSum t x y b) (hc : E.CoinSum t x y b)
    (j : ℕ) (hj : j ≤ 33) :
    (x+y) % E.place j = t % E.place j ∧
      ∀ k : Fin 33, k.val+1 = j → b k = Raw.carry x y (E.place j) := by
  induction j with
  | zero =>
    refine ⟨?_,fun k h ↦ (by omega)⟩
    simp [place, Nat.mod_one]
  | succ j ih =>
    let i : Fin 33 := ⟨j,hj⟩
    obtain ⟨hm,hi⟩ := ih (by omega)
    have hin := E.incoming_previous (x := x) (y := y) i hi
    have hlo := Raw.split_bit (E.low_lt x i) (E.low_lt y i) (incoming b i) (hl i)
    change E.low x i + E.low y i + (incoming b i).toNat =
      E.low t i + radix m p i * (E.overflow x y b i).toNat at hlo
    rw [hin] at hlo
    have hstep := Raw.sum_step (E.place_pos i) (E.radix_pos i) hm hlo
    have hco := hc i
    rw [coin_val, coin_val, coin_val, hstep.2] at hco
    have H := Raw.sum_step (Nat.mul_pos (E.place_pos i) (E.radix_pos i)) E.f_pos hstep.1 hco
    rw [place_succ]
    refine ⟨H.1,?_⟩
    intro k hk
    have he : k = i := Fin.ext (Nat.succ.inj hk)
    rw [he]
    exact H.2

theorem sum_iff (ht : t < E.q) :
    (x+y) % E.q = t ↔ ∃ b, E.LowSum t x y b ∧ E.CoinSum t x y b := by
  constructor
  · intro h
    exact ⟨E.bits x y,E.lowSum_bits h,E.coinSum_bits h⟩
  · rintro ⟨b,hl,hc⟩
    exact (E.sum_prefix hl hc 33 le_rfl).1.trans (Nat.mod_eq_of_lt ht)

theorem bits_eq (ht : t < E.q) (hl : E.LowSum t x y b) (hc : E.CoinSum t x y b) :
    b = E.bits x y := by
  have he := (E.sum_iff ht).mpr ⟨b,hl,hc⟩
  exact E.unique_bits hc (E.coinSum_bits he) rfl rfl

end Encoding
end Erdos66.Digit
end
end

/- DigitsCounts -/
section
/-! Cyclic totals, free positions, and the two input states of a digit. -/


open Finset
namespace Erdos66.Digit

theorem mod_eq_two {q t u : ℕ} (hu : u < 2*q) (ht : t < q) :
    u % q = t ↔ u = t + q ∨ u = t := by
  by_cases h : u < q
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : q ≤ u), Nat.mod_eq_of_lt (show u - q < q by omega)]
    omega

namespace Block

theorem extensionality {A B : Block} (hq : A.q = B.q)
    (hl : A.left = B.left) (hr : A.right = B.right) : A = B := by
  cases A
  cases B
  simp_all

def cyclic (A : Block) (t : ℕ) (h : Bool) := ∑ e, #(A.pairs t h e)

theorem cyclic_eq_card (A : Block) {t : ℕ} (ht : t < A.q) (h : Bool) :
    A.cyclic t h =
    #((A.left ×ˢ A.right).filter (fun p ↦ (p.1 + p.2 + h.toNat) % A.q = t)) := by
  have hp := A.pos
  have H : (A.left ×ˢ A.right).filter (fun p ↦ (p.1 + p.2 + h.toNat) % A.q = t) =
      A.pairs t h true ∪ A.pairs t h false := by
    ext p
    rw [mem_filter, mem_union, mem_pairs, mem_pairs, mem_product]
    by_cases hs : p.1 ∈ A.left ∧ p.2 ∈ A.right
    · have hx := A.left_lt _ hs.1
      have hy := A.right_lt _ hs.2
      have hh := bit_bound h
      rw [mod_eq_two (by omega) ht]
      simp [hs]
    · tauto
  have hd : Disjoint (A.pairs t h true) (A.pairs t h false) := by
    rw [disjoint_left]
    intro p h₁ h₂
    simp [mem_pairs] at h₁ h₂
    omega
  rw [H, card_union_of_disjoint hd, cyclic, Fintype.sum_bool]

/-- No loss of a carry state at zero. For a positive input bit and zero
target, the list at q - 1 is moved into the outgoing-one class. -/
theorem pairs_adjusted (A : Block) (t : ℕ) (h e : Bool) :
    A.pairs t h e =
      if h.toNat > t then
        if e then A.pairs (adjusted A.q t h) false false else ∅
      else A.pairs (adjusted A.q t h) false e := by
  have hq := A.pos
  have hh := bit_bound h
  by_cases hu : h.toNat > t
  · cases e <;> ext p <;> simp [hu, adjusted, mem_pairs] <;> omega
  · ext p
    simp only [ite_eq_right hu, adjusted, mem_pairs, Bool.toNat_false]
    apply and_congr_right
    intro _
    omega

theorem cyclic_adjusted (A : Block) (t : ℕ) (h : Bool) :
    A.cyclic t h = A.cyclic (adjusted A.q t h) false := by
  have hq := A.pos
  have hh := bit_bound h
  unfold cyclic
  rw [Fintype.sum_bool, Fintype.sum_bool, pairs_adjusted A t h true, pairs_adjusted A t h false]
  by_cases hu : h.toNat > t
  · have H : A.pairs (A.q - 1) false true = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨⟨hx, hy⟩, hs⟩ := mem_pairs.mp hp
      have hx' := A.left_lt _ hx
      have hy' := A.right_lt _ hy
      simp at hs
      omega
    simp [hu, adjusted, H]
  · simp only [ite_eq_right hu]

theorem cyclic_join (A B : Block) {t : ℕ} (ht : t < A.q) (s : ℕ) (h : Bool) :
    (A.join B).cyclic (t + A.q*s) h =
      ∑ z : Bool, #(A.pairs t h z) * B.cyclic s z := by
  unfold cyclic
  simp_rw [card_join A B ht, mul_sum]
  rw [sum_comm]

/-- Exactly one opposite digit per supported free-side partner. -/
theorem cyclic_right_free (A : Block) (hR : A.right = range A.q) {t : ℕ}
    (ht : t < A.q) (h : Bool) : A.cyclic t h = #A.left := by
  rw [cyclic_eq_card A ht, hR]
  refine card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).1
  · rintro ⟨x,y⟩ hp ⟨x',z⟩ hp' he
    change x = x' at he
    subst x'
    simp only [mem_filter, mem_product, mem_range] at hp hp'
    have hx := A.left_lt _ hp.1.1
    have hh := bit_bound h
    have h₁ := (mod_eq_two (by omega) ht).mp hp.2
    have h₂ := (mod_eq_two (by omega) ht).mp hp'.2
    exact Prod.ext rfl (by omega)
  · intro x hx
    have hx' := A.left_lt _ hx
    obtain ⟨y, hy, e, he⟩ := free_exists hx' ht h
    refine ⟨(x,y), mem_filter.mpr ⟨mk_mem_product hx (mem_range.mpr hy), ?_⟩, rfl⟩
    exact he ▸ pack_mod ht e.toNat

def swap (A : Block) : Block where
  q := A.q
  pos := A.pos
  left := A.right
  right := A.left
  left_lt := A.right_lt
  right_lt := A.left_lt

theorem card_swap (A : Block) (t : ℕ) (h e : Bool) :
    #(A.swap.pairs t h e) = #(A.pairs t h e) := by
  refine card_bij' (fun p _ ↦ p.swap) (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨⟨hx, hy⟩, hs⟩ := mem_pairs.mp hp
    exact mem_pairs.mpr ⟨⟨hy, hx⟩, by rw [Prod.fst_swap, Prod.snd_swap, Nat.add_comm p.2]; exact hs⟩
  · intro p hp
    obtain ⟨⟨hx, hy⟩, hs⟩ := mem_pairs.mp hp
    exact mem_pairs.mpr ⟨⟨hy, hx⟩, by rw [Prod.fst_swap, Prod.snd_swap, Nat.add_comm p.2]; exact hs⟩
  · exact fun _ _ ↦ rfl
  · exact fun _ _ ↦ rfl

theorem cyclic_swap (A : Block) (t : ℕ) (h : Bool) :
    A.swap.cyclic t h = A.cyclic t h :=
  sum_congr rfl fun e _ ↦ A.card_swap t h e

theorem cyclic_left_free (A : Block) (hL : A.left = range A.q) {t : ℕ}
    (ht : t < A.q) (h : Bool) : A.cyclic t h = #A.right := by
  rw [← cyclic_swap]
  exact A.swap.cyclic_right_free hL ht h

end Block
end Erdos66.Digit
end

/- RemoteProduct -/
section
/-! Multiplying the four local bounds of table (*) in §7.
All radices, numbers of free strings, and per-position losses are explicit.
At the top position f is W₀, not W. -/


open Finset Real
open scoped Classical

noncomputable section

namespace Erdos66.Remote

variable {I J : Type*}

/-- A merged position can contain many old restricted digits. Each occurs
in exactly one factor of the product. -/
theorem old_charge (S : Finset I) (old : I → Finset J) (x : J → ℝ)
    (hd : Set.PairwiseDisjoint (S : Set I) old) :
    (∏ i ∈ S, ∏ j ∈ old i, x j) = ∏ j ∈ S.biUnion old, x j :=
  (prod_biUnion hd).symm

theorem old_charge_le (S : Finset I) (old : I → Finset J) (x : J → ℝ)
    (hd : Set.PairwiseDisjoint (S : Set I) old) {K : ℝ} {m : ℕ}
    (hK : 1 ≤ K) (hx : ∀ j ∈ S.biUnion old, x j ∈ Set.Icc (0 : ℝ) K)
    (hm : (S.biUnion old).card ≤ m) :
    (∏ i ∈ S, ∏ j ∈ old i, x j) ≤ K ^ m := by
  rw [old_charge S old x hd]
  calc
    _ ≤ ∏ _j ∈ S.biUnion old, K :=
      prod_le_prod₀ (fun j hj ↦ (hx j hj).1) (fun j hj ↦ (hx j hj).2)
    _ = K ^ (S.biUnion old).card := prod_const _
    _ ≤ _ := pow_le_pow_right₀ hK hm

/-- An elementary two-factor version of the nonempty-subset expansion. -/
theorem two_hash_factors {x y T : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (ht : 1 ≤ T) :
    (1 + x / T) * (1 + y / T) ≤ 2 * (1 + x*y / T) := by
  have ht0 : 0 < T := zero_lt_one.trans_le ht
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have h0 : 0 ≤ 1 - 1 / T := sub_nonneg.mpr ((div_le_one ht0).mpr ht)
  have h : 0 ≤ (1 - 1 / T) + ((x-1)*(y-1))/T + (x*y / T)*(1 - 1/T) := add_nonneg (add_nonneg h0
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)) ht0.le))
      (mul_nonneg (by positivity) h0)
  exact sub_nonneg.mp (by convert h using 1; ring)

theorem hash_product (S : Finset I) {x : I → ℝ} (hx : ∀ i ∈ S, 1 ≤ x i)
    {T : ℝ} (ht : 1 ≤ T) :
    (∏ i ∈ S, (1 + x i / T)) ≤ 2 ^ S.card * (1 + (∏ i ∈ S, x i) / T) := by
  have ht0 : 0 ≤ T := zero_le_one.trans ht
  induction S using Finset.induction_on with
  | empty => simp [ht0]
  | @insert i S hi ih =>
    have hi' := hx i (mem_insert_self _ _)
    have hs : ∀ j ∈ S, 1 ≤ x j := fun j hj ↦ hx j (mem_insert_of_mem hj)
    have hn : 0 ≤ x i := zero_le_one.trans hi'
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, pow_succ]
    calc
      _ ≤ (1 + x i / T) * (2 ^ S.card * (1 + (∏ j ∈ S, x j) / T)) :=
        mul_le_mul_of_nonneg_left (ih hs) (by positivity)
      _ = 2 ^ S.card * ((1 + x i / T) * (1 + (∏ j ∈ S, x j) / T)) := by ring
      _ ≤ 2 ^ S.card * (2 * (1 + (x i * ∏ j ∈ S, x j) / T)) :=
        mul_le_mul_of_nonneg_left (two_hash_factors hi' (one_le_prod₀ hs) ht) (by positivity)
      _ = _ := by ring

theorem product_both_free (S : Finset I) {a k u f : I → ℝ} {B : ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i)
    (hu : ∀ i ∈ S, 0 ≤ u i) (hf : ∀ i ∈ S, 0 ≤ f i)
    (hb : ∀ i ∈ S, a i ≤ B * k i * √(u i * f i)) :
    (∏ i ∈ S, a i) ≤ B ^ S.card * (∏ i ∈ S, k i) *
      √((∏ i ∈ S, u i) * (∏ i ∈ S, f i)) := by
  refine (prod_le_prod₀ ha hb).trans_eq ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_const,
    ← Real.sqrt_prod S (fun i hi ↦ mul_nonneg (hu i hi) (hf i hi)), prod_mul_distrib]

theorem product_old_fixed (S : Finset I) {a k f : I → ℝ} {B : ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) (hf : ∀ i ∈ S, 0 ≤ f i)
    (hb : ∀ i ∈ S, a i ≤ B * k i * √(f i)) :
    (∏ i ∈ S, a i) ≤ B ^ S.card * (∏ i ∈ S, k i) * √(∏ i ∈ S, f i) := by
  refine (prod_le_prod₀ ha hb).trans_eq ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, Real.sqrt_prod S hf]

theorem product_new_fixed (S : Finset I) {a k u : I → ℝ} {P T : ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) (hk : ∀ i ∈ S, 0 ≤ k i) (hu : ∀ i ∈ S, 1 ≤ u i)
    (hp : 0 ≤ P) (ht : 1 ≤ T)
    (hb : ∀ i ∈ S, a i ≤ P * k i * (1 + √(u i) / T)) :
    (∏ i ∈ S, a i) ≤ (2*P) ^ S.card * (∏ i ∈ S, k i) * (1 + √(∏ i ∈ S, u i) / T) := by
  refine (prod_le_prod₀ ha hb).trans ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_const]
  have h := hash_product S (x := fun i ↦ √(u i))
    (fun i hi ↦ Real.one_le_sqrt.mpr (hu i hi)) ht
  rw [← Real.sqrt_prod S (fun i hi ↦ zero_le_one.trans (hu i hi))] at h
  refine (mul_le_mul_of_nonneg_left h
    (mul_nonneg (pow_nonneg hp _) (prod_nonneg hk))).trans_eq ?_
  rw [mul_pow]
  ring

theorem product_both_fixed (S : Finset I) {a k : I → ℝ} {P : ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, a i ≤ P * k i) :
    (∏ i ∈ S, a i) ≤ P ^ S.card * ∏ i ∈ S, k i := by
  refine (prod_le_prod₀ ha hb).trans_eq ?_
  rw [prod_mul_distrib, prod_const]

/-- The four bounds of table (*), with U and VW₀/W expressed by the products
of the older free-string counts and of the later free radices. -/
theorem product_table (S : Finset I) {a b c e k u f : I → ℝ} {B P T U V W W₀ : ℝ}
    (hk : ∀ i ∈ S, 0 ≤ k i) (hu : ∀ i ∈ S, 1 ≤ u i) (hf : ∀ i ∈ S, 0 ≤ f i)
    (hp : 0 ≤ P) (ht : 1 ≤ T)
    (hU : (∏ i ∈ S, u i) = U) (hF : (∏ i ∈ S, f i) = V * W₀ / W)
    (ha : ∀ i ∈ S, a i ∈ Set.Icc (0 : ℝ) (B * k i * √(u i * f i)))
    (hb : ∀ i ∈ S, b i ∈ Set.Icc (0 : ℝ) (B * k i * √(f i)))
    (hc : ∀ i ∈ S, c i ∈ Set.Icc (0 : ℝ) (P * k i * (1 + √(u i) / T)))
    (he : ∀ i ∈ S, e i ∈ Set.Icc (0 : ℝ) (P * k i)) :
    (∏ i ∈ S, a i) ≤ B ^ S.card * (∏ i ∈ S, k i) * √(U * V * W₀ / W) ∧
    (∏ i ∈ S, b i) ≤ B ^ S.card * (∏ i ∈ S, k i) * √(V * W₀ / W) ∧
    (∏ i ∈ S, c i) ≤ (2*P) ^ S.card * (∏ i ∈ S, k i) * (1 + √U / T) ∧
    (∏ i ∈ S, e i) ≤ P ^ S.card * ∏ i ∈ S, k i := by
  have h₁ := product_both_free S (fun i hi ↦ (ha i hi).1)
    (fun i hi ↦ zero_le_one.trans (hu i hi)) hf (fun i hi ↦ (ha i hi).2)
  have h₂ := product_old_fixed S (fun i hi ↦ (hb i hi).1) hf (fun i hi ↦ (hb i hi).2)
  have h₃ := product_new_fixed S (fun i hi ↦ (hc i hi).1) hk hu hp ht (fun i hi ↦ (hc i hi).2)
  rw [hU, hF, ← mul_div_assoc, ← mul_assoc U] at h₁
  rw [hF] at h₂
  rw [hU] at h₃
  exact ⟨h₁, h₂, h₃, product_both_fixed S (fun i hi ↦ (he i hi).1) (fun i hi ↦ (he i hi).2)⟩

end Erdos66.Remote
end
end

/- RemoteCyclic -/
section
/-! Cyclic upper bounds survive fixing old free bits, incoming carries,
and concatenation of arbitrarily many digit positions. -/


open Finset
open scoped Classical

noncomputable section

namespace Erdos66.Remote

open Digit

def cyclicPairs (q : ℕ) (X Y : Finset ℕ) (v : ℕ) : Finset (ℕ × ℕ) :=
  (X ×ˢ Y).filter fun a ↦ (a.1 + a.2) % q = v

def CyclicBound (q : ℕ) (X Y : Finset ℕ) (b : ℝ) : Prop :=
  ∀ v < q, ((cyclicPairs q X Y v).card : ℝ) ≤ b

variable {q : ℕ} {X Y X' Y' : Finset ℕ} {b c : ℝ}

theorem mem_cyclicPairs {a : ℕ × ℕ} {v : ℕ} :
    a ∈ cyclicPairs q X Y v ↔ (a.1 ∈ X ∧ a.2 ∈ Y) ∧ (a.1 + a.2) % q = v := by
  rw [cyclicPairs, mem_filter, mem_product]

theorem CyclicBound.weaken (h : CyclicBound q X Y b) (hle : b ≤ c) : CyclicBound q X Y c :=
  fun v hv ↦ (h v hv).trans hle

theorem CyclicBound.subsets (h : CyclicBound q X Y b) (hx : X' ⊆ X) (hy : Y' ⊆ Y) :
    CyclicBound q X' Y' b := by
  intro v hv
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h v hv)
  exact filter_subset_filter _ (product_subset_product hx hy)

theorem CyclicBound.swap (h : CyclicBound q X Y b) : CyclicBound q Y X b := by
  intro v hv
  refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn Prod.swap ?_ ?_)) (h v hv)
  · intro a ha
    obtain ⟨⟨ha₁, ha₂⟩, hs⟩ := mem_cyclicPairs.mp ha
    refine mem_cyclicPairs.mpr ⟨⟨ha₂, ha₁⟩, ?_⟩
    rw [Prod.fst_swap, Prod.snd_swap, Nat.add_comm a.2]
    exact hs
  · exact fun _ _ _ _ h' ↦ Prod.swap_injective h'

theorem cyclicBound_left (X : Finset ℕ) (hy : ∀ y ∈ Y, y < q) :
    CyclicBound q X Y (X.card : ℝ) := by
  intro v _
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn Prod.fst (fun _ he ↦ (mem_cyclicPairs.mp he).1.1) ?_
  rintro ⟨x,y⟩ he ⟨x',y'⟩ he' hxx
  change x = x' at hxx
  subst x'
  obtain ⟨⟨_, hy₁⟩, heq⟩ := mem_cyclicPairs.mp he
  obtain ⟨⟨_, hy₂⟩, heq'⟩ := mem_cyclicPairs.mp he'
  have hc : x + y ≡ x + y' [MOD q] := heq.trans heq'.symm
  exact Prod.ext rfl ((Nat.ModEq.add_left_cancel' x hc).eq_of_lt_of_lt (hy y hy₁) (hy y' hy₂))

theorem cyclicBound_right (Y : Finset ℕ) (hx : ∀ x ∈ X, x < q) :
    CyclicBound q X Y (Y.card : ℝ) :=
  (cyclicBound_left Y hx).swap

/-- Changing every old free bit adds the same shift to its zero-free projection.
For a nonempty fiber one witness identifies the shifted target. -/
theorem CyclicBound.translate (h : CyclicBound q X Y b) (d : ℕ)
    (hx : X' ⊆ X.image (· + d)) : CyclicBound q X' Y b := by
  intro v hv
  by_cases hn : (cyclicPairs q X' Y v).Nonempty
  · obtain ⟨⟨z,w⟩, hz⟩ := hn
    obtain ⟨⟨hz', _⟩, he⟩ := mem_cyclicPairs.mp hz
    obtain ⟨a, _, ha⟩ := mem_image.mp (hx hz')
    change a + d = z at ha
    change (z+w) % q = v at he
    subst z
    let t := (a+w) % q
    have ht : t < q := Nat.mod_lt _ (Nat.zero_lt_of_lt hv)
    let shift := fun p : ℕ × ℕ ↦ (p.1 + d, p.2)
    have hs : cyclicPairs q X' Y v ⊆ (cyclicPairs q X Y t).image shift := by
      rintro ⟨x,y⟩ hxy
      obtain ⟨⟨hx', hy⟩, he'⟩ := mem_cyclicPairs.mp hxy
      obtain ⟨u, hu, hu'⟩ := mem_image.mp (hx hx')
      change u + d = x at hu'
      change (x+y) % q = v at he'
      subst x
      have heq : u + y + d ≡ a + w + d [MOD q] := by
        rw [Nat.add_right_comm u, Nat.add_right_comm a]
        exact he'.trans he.symm
      exact mem_image.mpr ⟨(u,y), mem_cyclicPairs.mpr
        ⟨⟨hu, hy⟩, Nat.ModEq.add_right_cancel' d heq⟩, rfl⟩
    exact (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans (h t ht)
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
    exact (Nat.cast_nonneg _).trans (h v hv)

theorem cyclicPairs_eq_block (A : Block) {v : ℕ} (hv : v < A.q) :
    (cyclicPairs A.q A.left A.right v).card = A.cyclic v false := by
  rw [A.cyclic_eq_card hv]
  simp [cyclicPairs]

theorem cyclicBound_with_carry (A : Block) (h : CyclicBound A.q A.left A.right b)
    {v : ℕ} (hv : v < A.q) (z : Bool) : (A.cyclic v z : ℝ) ≤ b := by
  rw [A.cyclic_adjusted, ← cyclicPairs_eq_block A (adjusted_lt hv z)]
  exact h _ (adjusted_lt hv z)

theorem joined_bound (A D : Block)
    (ha : CyclicBound A.q A.left A.right b)
    (hd : CyclicBound D.q D.left D.right c) :
    CyclicBound (A.join D).q (A.join D).left (A.join D).right (b*c) := by
  intro v hv
  have ht := Nat.mod_lt v A.pos
  have hu : v / A.q < D.q := (Nat.div_lt_iff_lt_mul A.pos).mpr
    (by rw [Nat.mul_comm]; exact hv)
  have hc : 0 ≤ c := (Nat.cast_nonneg _).trans (hd _ hu)
  rw [cyclicPairs_eq_block _ hv, ← Nat.mod_add_div v A.q, Block.cyclic_join A D ht,
    Nat.cast_sum]
  calc
    _ ≤ ∑ z : Bool, ((A.pairs (v % A.q) false z).card : ℝ) * c := by
      refine sum_le_sum fun z _ ↦ ?_
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (cyclicBound_with_carry D hd hu z) (Nat.cast_nonneg _)
    _ = (A.cyclic (v % A.q) false : ℝ) * c := by rw [← sum_mul, Block.cyclic, Nat.cast_sum]
    _ ≤ b*c := mul_le_mul_of_nonneg_right (cyclicBound_with_carry A ha ht false) hc

/-- Place 0 is the least significant position. -/
def concatenate (A : ℕ → Block) : ℕ → Block
  | 0 => ⟨1, by decide, {0}, {0}, by simp, by simp⟩
  | n+1 => (concatenate A n).join (A n)

theorem concatenate_bound (A : ℕ → Block) (n : ℕ) {B : ℕ → ℝ}
    (h : ∀ i < n, CyclicBound (A i).q (A i).left (A i).right (B i)) :
    CyclicBound (concatenate A n).q (concatenate A n).left (concatenate A n).right
      (∏ i ∈ range n, B i) := by
  induction n with
  | zero =>
    simp only [concatenate, range_zero, prod_empty]
    exact (cyclicBound_left {0} (Y := {0}) (q := 1) (by simp)).weaken (by simp)
  | succ n ih =>
    rw [concatenate, prod_range_succ]
    exact joined_bound _ _ (ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

def sumPairs (X Y : Finset ℕ) (v : ℕ) : Finset (ℕ × ℕ) :=
  (X ×ˢ Y).filter fun a ↦ a.1 + a.2 = v

theorem CyclicBound.ordinary (h : CyclicBound q X Y b) (hq : 0 < q) (v : ℕ) :
    ((sumPairs X Y v).card : ℝ) ≤ b := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h _ (Nat.mod_lt v hq))
  intro a ha
  obtain ⟨hs, he⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hs, congrArg (· % q) he⟩

theorem concatenated_pairs (A : ℕ → Block) (n v : ℕ) {B : ℕ → ℝ}
    (h : ∀ i < n, CyclicBound (A i).q (A i).left (A i).right (B i)) :
    ((sumPairs (concatenate A n).left (concatenate A n).right v).card : ℝ) ≤
      ∏ i ∈ range n, B i :=
  (concatenate_bound A n h).ordinary (concatenate A n).pos v

end Erdos66.Remote
end
end

/- AlgebraOuter -/
section
/-! Section 4.2. Ordered cyclic pairs at the actual cutoff, including a final fragment. -/


namespace Erdos66.Digit.Encoding

open Remote

variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime]

noncomputable def outer_pairs (E : Encoding m p) (Q n : ℕ) : Finset (ℕ × ℕ) :=
  cyclicPairs Q (E.D Q) (E.D Q) n

theorem mem_outer_pairs {E : Encoding m p} {Q n : ℕ} {x : ℕ × ℕ} :
    x ∈ E.outer_pairs Q n ↔ (x.1 ∈ E.D Q ∧ x.2 ∈ E.D Q) ∧ (x.1 + x.2) % Q = n :=
  mem_cyclicPairs

end Erdos66.Digit.Encoding
end

/- DigitsTransform -/
section
/-! Fixing a carry path turns all low-part equations into a single
vector sum plus an index congruence. No independence among translated
planes is assumed. -/


open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit
open Remote Plane

namespace Raw

def even (i : Fin 16) : Fin 32 := ⟨2*i.val, by omega⟩
def odd (i : Fin 16) : Fin 32 := ⟨2*i.val+1, by omega⟩
def half (j : Fin 32) : Fin 16 := ⟨j.val/2, by omega⟩

def pick {F : Type*} (x : Planes F) (i : Fin 32) :=
  if i.val % 2 = 0 then (x (half i)).1 else (x (half i)).2

def group {F : Type*} (x : Fin 32 → F) : Planes F :=
  fun i ↦ (x (even i),x (odd i))

theorem even_or_odd (j : Fin 32) : ∃ i, j = even i ∨ j = odd i := by
  refine ⟨half j,?_⟩
  simp only [Fin.ext_iff, half, even, odd]
  omega

theorem pick_even {F : Type*} (x : Planes F) (i : Fin 16) : pick x (even i) = (x i).1 := by
  have h : half (even i) = i := Fin.ext (by simp [half, even])
  rw [pick, h, ite_eq_left (by simp [even])]

theorem pick_odd {F : Type*} (x : Planes F) (i : Fin 16) : pick x (odd i) = (x i).2 := by
  have h : half (odd i) = i := Fin.ext (by unfold half odd; simp; omega)
  rw [pick, h, ite_eq_right (by unfold odd; simp)]

theorem pick_group {F : Type*} (x : Fin 32 → F) (j : Fin 32) : pick (group x) j = x j := by
  obtain ⟨i,rfl | rfl⟩ := even_or_odd j
  · rw [pick_even]; rfl
  · rw [pick_odd]; rfl

theorem planes_ext {F : Type*} {x y : Planes F} (h : ∀ i, pick x i = pick y i) : x = y := by
  funext i
  exact Prod.ext (by simpa only [pick_even] using h (even i))
    (by simpa only [pick_odd] using h (odd i))

theorem pick_add {F : Type*} [Add F] (x y : Planes F) (i : Fin 32) :
    pick (x+y) i = pick x i + pick y i := by
  unfold pick
  split <;> rfl

theorem pick_proj (p M f x : ℕ) (j : Fin 32) :
    pick (proj p M f x) j = value p M f x j.val := by
  obtain ⟨i,rfl | rfl⟩ := even_or_odd j
  · rw [pick_even]; rfl
  · rw [pick_odd]; rfl

end Raw

namespace Encoding
variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime]
variable (E : Encoding m p)

def lowWord (w : ChartWord m (ZMod p)) : Fin 33 → ℕ :=
  Fin.cases (idxCode m w.1).val (fun j ↦ (Raw.pick (E.U.symm w.2) j).val)

theorem lowWord_read (x : ℕ) (i : Fin 33) : E.lowWord (E.read x) i = E.low x i := by
  cases i using Fin.cases with
  | zero =>
    rw [low_zero]
    exact E.idx_val x
  | succ i =>
    change (Raw.pick (E.U.symm (E.U (Raw.proj p E.M E.f x))) i).val = _
    rw [LinearEquiv.symm_apply_apply, Raw.pick_proj, Raw.value, ZMod.val_natCast]
    rfl

theorem pick_read (x : ℕ) (j : Fin 32) :
    Raw.pick (Raw.proj p E.M E.f x) j = (E.low x j.succ : ZMod p) := by
  rw [Raw.pick_proj]
  exact (ZMod.natCast_mod _ _).symm

def rawTarget (t : ℕ) (b : Bits) : Planes (ZMod p) :=
  Raw.group (fun j ↦ Raw.pick (Raw.proj p E.M E.f t) j - (b j.castSucc).toNat)

def target (t : ℕ) (b : Bits) := E.U (E.rawTarget t b)

theorem low_coord (x y t : ℕ) (b : Bits) (j : Fin 32) :
    Raw.pick (Raw.proj p E.M E.f x + Raw.proj p E.M E.f y) j =
      Raw.pick (E.rawTarget t b) j ↔
    (E.low x j.succ + E.low y j.succ + (incoming b j.succ).toNat) % radix m p j.succ = E.low t j.succ := by
  rw [Raw.pick_add, rawTarget, Raw.pick_group, pick_read, pick_read, pick_read,
    eq_sub_iff_add_eq, ← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
  have hlo : E.low t j.succ < p := E.low_lt t j.succ
  rw [Nat.mod_eq_of_lt hlo]
  rfl

theorem low_iff (t x y : ℕ) (b : Bits) :
    E.LowSum t x y b ↔
    (E.read x).2 + (E.read y).2 = E.target t b ∧
      ((idxCode m (E.read x).1).val + (idxCode m (E.read y).1).val) % I m = t % I m := by
  change _ ↔ E.U (Raw.proj p E.M E.f x) + E.U (Raw.proj p E.M E.f y) = E.U (E.rawTarget t b) ∧
    ((idxCode m (E.idx x)).val + (idxCode m (E.idx y)).val) % I m = t % I m
  rw [← map_add, E.U.injective.eq_iff, E.idx_val, E.idx_val]
  have hzero :
      (E.low x 0 + E.low y 0 + (incoming b 0).toNat) % radix m p 0 = E.low t 0 ↔
        (x % I m + y % I m) % I m = t % I m := by
    rw [low_zero, low_zero, low_zero]
    simp [incoming, radix]
  constructor
  · intro h
    exact ⟨Raw.planes_ext fun j ↦ (E.low_coord x y t b j).mpr (h j.succ), hzero.mp (h 0)⟩
  · rintro ⟨hc,hz⟩ i
    cases i using Fin.cases with
    | zero => exact hzero.mpr hz
    | succ j => exact (E.low_coord x y t b j).mp (congrArg (fun x ↦ Raw.pick x j) hc)

def branches (t : ℕ) (b : Bits) := wordPairs E.A E.shifts (t % I m) (E.target t b)

def reads (x : ℕ × ℕ) : WordPair m (ZMod p) := (E.read x.1,E.read x.2)

theorem mem_branches (t x y : ℕ) (b : Bits) :
    E.reads (x,y) ∈ E.branches t b ↔
      word E.A E.shifts (E.read x) ∧ word E.A E.shifts (E.read y) ∧ E.LowSum t x y b := by
  rw [branches, mem_wordPairs, low_iff]
  rfl

theorem reads_mem {t : ℕ} {x : ℕ × ℕ} (hx : x ∈ E.outer_pairs E.q t) :
    E.reads x ∈ E.branches t (E.bits x.1 x.2) := by
  obtain ⟨⟨hx,hy⟩,he⟩ := mem_outer_pairs.mp hx
  exact (E.mem_branches _ _ _ _).mpr
    ⟨(E.mem_D.mp hx).2, (E.mem_D.mp hy).2, E.lowSum_bits he⟩

end Encoding
end Erdos66.Digit
end
end

/- DigitsSlots -/
section
/-! A bijection at each leaf of the initial segment tree. The buffer is counted
as the first slot. Its overflow comes from the index sum. -/


open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit
open Plane Remote

def fillSlot (f j : ℕ) (d e : Bool) :=
  (univ : Finset (Fin f × Fin f)).filter (fun a ↦ a.1.val + a.2.val + d.toNat = j+f*e.toNat)

theorem fillSlot_card (f j : ℕ) (d e : Bool) : #(fillSlot f j d e) = fillers f j d e := by
  unfold fillers
  refine card_bij' (fun a _ ↦ (a.1.val,a.2.val))
    (fun b h ↦ (⟨b.1,mem_range.mp (mem_product.mp (mem_filter.mp h).1).1⟩,
      ⟨b.2,mem_range.mp (mem_product.mp (mem_filter.mp h).1).2⟩)) ?_ ?_ ?_ ?_
  · intro a ha
    exact mem_filter.mpr ⟨mk_mem_product (mem_range.mpr a.1.isLt) (mem_range.mpr a.2.isLt),
      (mem_filter.mp ha).2⟩
  · intro b hb
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩
  · exact fun _ _ ↦ rfl
  · exact fun _ _ ↦ rfl

namespace Encoding

variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime] (E : Encoding m p)

abbrev Slots (f : ℕ) := Fin 33 → Fin f × Fin f

def delta (b : Bits) (w : WordPair m (ZMod p)) (i : Fin 33) :=
  Raw.bit (E.lowWord w.1 i) (E.lowWord w.2 i) (radix m p i) (incoming b i)

def completions (t : ℕ) (b : Bits) (w : WordPair m (ZMod p)) : Finset (Slots E.f) :=
  Fintype.piFinset (fun i ↦ fillSlot E.f (E.coins t i).val (E.delta b w i) (b i))

theorem card_completions (t : ℕ) (b : Bits) (w : WordPair m (ZMod p)) :
    #(E.completions t b w) =
      ∏ i, fillers E.f (E.coins t i).val (E.delta b w i) (b i) := by
  simp only [completions, Fintype.card_piFinset, fillSlot_card]

def slots (x : ℕ × ℕ) : Slots E.f := fun i ↦ (E.coins x.1 i,E.coins x.2 i)

def writes (w : WordPair m (ZMod p)) (s : Slots E.f) :=
  (E.write w.1 (fun i ↦ (s i).1), E.write w.2 (fun i ↦ (s i).2))

theorem reads_writes (w : WordPair m (ZMod p)) (s : Slots E.f) :
    E.reads (E.writes w s) = w :=
  Prod.ext (E.read_write _ _) (E.read_write _ _)

theorem slots_writes (w : WordPair m (ZMod p)) (s : Slots E.f) :
    E.slots (E.writes w s) = s := by
  funext i
  simp [slots, writes]

theorem writes_reads {x : ℕ × ℕ} {t : ℕ} (hx : x ∈ E.outer_pairs E.q t) :
    E.writes (E.reads x) (E.slots x) = x := by
  obtain ⟨⟨hx,hy⟩,_⟩ := mem_outer_pairs.mp hx
  exact Prod.ext (E.write_read (E.mem_D.mp hx).1) (E.write_read (E.mem_D.mp hy).1)

theorem mem_completions (t : ℕ) (b : Bits) (x : ℕ × ℕ) :
    E.slots x ∈ E.completions t b (E.reads x) ↔ E.CoinSum t x.1 x.2 b := by
  rw [completions, Fintype.mem_piFinset]
  simp only [slots, fillSlot, mem_filter, mem_univ, true_and, delta, reads, lowWord_read]
  rfl

theorem writes_complete {t : ℕ} (ht : t < E.q) {b : Bits} {w : WordPair m (ZMod p)}
    (hw : w ∈ E.branches t b) {s : Slots E.f} (hs : s ∈ E.completions t b w) :
    E.writes w s ∈ E.outer_pairs E.q t ∧
      E.bits (E.writes w s).1 (E.writes w s).2 = b := by
  let x := E.writes w s
  have he : E.reads x = w := E.reads_writes w s
  have he' : E.slots x = s := E.slots_writes w s
  have hC := (E.mem_completions t b x).mp (by rw [he, he']; exact hs)
  have hB : E.reads x ∈ E.branches t b := by rw [he]; exact hw
  obtain ⟨hx,hy,hl⟩ := (E.mem_branches t x.1 x.2 b).mp hB
  exact ⟨mem_outer_pairs.mpr ⟨⟨(E.mem_D).mpr ⟨E.write_lt _ _,hx⟩,
    (E.mem_D).mpr ⟨E.write_lt _ _,hy⟩⟩, (E.sum_iff ht).mpr ⟨b,hl,hC⟩⟩,
    (E.bits_eq ht hl hC).symm⟩

def path (x : ℕ × ℕ) := E.bits x.1 x.2

def restrict (t : ℕ) (S : Bits → Finset (WordPair m (ZMod p))) :=
  (E.outer_pairs E.q t).filter (fun x ↦ E.reads x ∈ S (E.path x))

theorem restricted_fiber {t : ℕ} (ht : t < E.q) {S : Bits → Finset (WordPair m (ZMod p))}
    (hS : ∀ b, S b ⊆ E.branches t b) (b : Bits) {w : WordPair m (ZMod p)} (hw : w ∈ S b) :
    #(((E.restrict t S).filter (fun x ↦ E.path x = b)).filter (fun x ↦ E.reads x = w)) =
      #(E.completions t b w) := by
  refine card_bij' (fun x _ ↦ E.slots x) (fun s _ ↦ E.writes w s) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    rw [← he, ← hb]
    exact (E.mem_completions _ _ _).mpr
      (E.coinSum_bits (mem_outer_pairs.mp (mem_filter.mp hx).1).2)
  · intro s hs
    obtain ⟨hx,hb⟩ := E.writes_complete ht (hS b hw) hs
    have he := E.reads_writes w s
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hx,?_⟩,hb⟩,he⟩
    rw [he,path,hb]
    exact hw
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    rw [← he]
    exact E.writes_reads (mem_filter.mp (mem_filter.mp hx).1).1
  · exact fun _ _ ↦ E.slots_writes _ _

theorem univ_fibers {α β : Type*} [Fintype β] [DecidableEq β] (s : Finset α) (f : α → β) :
    s.card = ∑ b, #(s.filter (fun x ↦ f x = b)) :=
  card_eq_sum_card_fiberwise (s := s) (f := f) (t := univ) fun x _ ↦ mem_univ (f x)

theorem restrict_card {t : ℕ} (ht : t < E.q) {S : Bits → Finset (WordPair m (ZMod p))}
    (hS : ∀ b, S b ⊆ E.branches t b) :
    #(E.restrict t S) =
      ∑ b, ∑ w ∈ S b, ∏ i, fillers E.f (E.coins t i).val (E.delta b w i) (b i) := by
  rw [univ_fibers (E.restrict t S) E.path]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [card_eq_sum_card_fiberwise (f := E.reads) (t := S b)]
  · refine sum_congr rfl fun w hw ↦ ?_
    rw [E.restricted_fiber ht hS b hw, E.card_completions]
  · intro x hx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    rw [← hb]
    exact (mem_filter.mp hx).2

end Encoding
end Erdos66.Digit
end
end

/- AlgebraIndexCarry -/
section
/-!
Section 4.2. A prescribed packed index sum fixes the second index word.
With the lower digits fixed, the carry into the next position is fixed as
well. This follows by reduction modulo the product through that position.
-/


namespace Erdos66.Plane.WordTree

open Finset

variable {m : Fin 16 → ℕ} {t n : ℕ}

def place (m : Fin 16 → ℕ) (i : Fin 16) : ℕ := ∏ j ∈ Iio i, m j

theorem idx_val (x : Idx m) :
    (idxCode m x).val = ∑ i, place m i * (x i).val := by
  rw [idxCode, finPiFinEquiv_apply]
  apply sum_congr rfl
  intro i _
  rw [mul_comm]
  congr 1
  unfold place
  apply prod_bij (fun j _ ↦ Fin.castLE i.isLt.le j)
  · exact fun j _ ↦ mem_Iio.mpr j.isLt
  · exact fun _ _ _ _ he ↦ Fin.ext (congrArg (fun j : Fin 16 ↦ j.val) he)
  · intro j hj
    exact ⟨⟨j.val, (show j < i from mem_Iio.mp hj)⟩, mem_univ _, rfl⟩
  · exact fun _ _ ↦ rfl

theorem place_next (m : Fin 16 → ℕ) (i : Fin 16) :
    place m i * m i = ∏ j ∈ Iic i, m j := by
  rw [mul_comm, ← insert_Iio, prod_insert (by simp)]
  rfl

theorem place_pos (x : Idx m) (i : Fin 16) : 0 < place m i :=
  Finset.prod_pos (fun j _ ↦ Nat.zero_lt_of_lt (x j).isLt)

theorem cut (i : Fin 16) (x y : Idx m) :
    (idxCode m x).val + (idxCode m y).val ≡
      place m i * ((x i).val + (y i).val) +
        ∑ j ∈ Iio i, place m j * ((x j).val + (y j).val) [MOD place m i * m i] := by
  let f := fun j ↦ place m j * ((x j).val + (y j).val)
  have he : (idxCode m x).val + (idxCode m y).val = ∑ j, f j := by
    rw [idx_val, idx_val, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ (mul_add _ _ _).symm
  have hdiv : place m i * m i ∣ ∑ j ∈ univ \ Iic i, f j := by
    apply dvd_sum
    intro j hj
    have hij := lt_of_not_ge (fun h ↦ (mem_sdiff.mp hj).2 (mem_Iic.mpr h))
    apply dvd_mul_of_dvd_left
    rw [place_next]
    exact prod_dvd_prod_of_subset _ _ m
      (fun b hb ↦ mem_Iio.mpr ((mem_Iic.mp hb).trans_lt hij))
  rw [he, ← sum_sdiff (Iic i).subset_univ]
  have h := (Nat.modEq_zero_iff_dvd.mpr hdiv).add_right (∑ j ∈ Iic i, f j)
  rw [zero_add] at h
  refine h.trans ?_
  rw [← insert_Iio, sum_insert (by simp)]

theorem step {i : Fin 16} {x y a b : Idx m}
    (hs : (idxCode m x).val + (idxCode m y).val ≡
      (idxCode m a).val + (idxCode m b).val [MOD ∏ j, m j])
    (hx : ∀ j : Fin 16, j < i → x j = a j)
    (hy : ∀ j : Fin 16, j < i → y j = b j) :
    (x i).val + (y i).val ≡ (a i).val + (b i).val [MOD m i] := by
  have hd : place m i * m i ∣ ∏ j, m j := by
    rw [place_next]
    exact prod_dvd_prod_of_subset _ _ _ (subset_univ _)
  have h := (cut i x y).symm.trans ((hs.of_dvd hd).trans (cut i a b))
  apply Nat.ModEq.mul_left_cancel' (place_pos x i).ne'
  refine Nat.ModEq.add_right_cancel ?_ h
  apply congrArg (fun b ↦ b % (place m i * m i))
  apply sum_congr rfl
  intro j hj
  rw [hx j (mem_Iio.mp hj), hy j (mem_Iio.mp hj)]

def complement (t : ℕ) (x : Idx m) : Idx m :=
  let z := idxCode m x
  let I := ∏ i, m i
  (idxCode m).symm ⟨(t + I - z.val) % I, Nat.mod_lt _ (Nat.zero_lt_of_lt z.isLt)⟩

theorem complement_sum (ht : t < ∏ i, m i) (x : Idx m) :
    ((idxCode m x).val + (idxCode m (complement t x)).val) % (∏ i, m i) = t := by
  unfold complement
  simp only [Equiv.apply_symm_apply]
  have hx := (idxCode m x).isLt
  rw [Nat.add_mod_mod, Nat.add_sub_cancel' (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt ht]

theorem fin_eq {m : ℕ} {a b : Fin m} (h : a.val ≡ b.val [MOD m]) : a = b := by
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h
  exact Fin.ext h

theorem complement_unique (ht : t < ∏ i, m i) {x y : Idx m}
    (he : ((idxCode m x).val + (idxCode m y).val) % (∏ i, m i) = t) :
    y = complement t x := by
  apply (idxCode m).injective
  apply fin_eq
  exact Nat.ModEq.add_left_cancel' (idxCode m x).val (he.trans (complement_sum ht x).symm)

theorem complement_congr (ht : t < ∏ i, m i) (x y : Idx m) :
    (idxCode m x).val + (idxCode m (complement t x)).val ≡
      (idxCode m y).val + (idxCode m (complement t y)).val [MOD ∏ i, m i] :=
  (complement_sum ht x).trans (complement_sum ht y).symm

theorem complement_prefix (ht : t < ∏ i, m i) {x y : Idx m}
    (hx : ∀ j : Fin 16, j.val < n → x j = y j) :
    ∀ j : Fin 16, j.val < n → complement t x j = complement t y j := by
  induction n with
  | zero => exact fun _ h ↦ (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    have h := ih (fun j hj ↦ hx j (by omega))
    intro i hi
    have he := step (i := i) (complement_congr ht x y)
      (fun j hj ↦ hx j (by omega)) (fun j hj ↦ h j (by omega))
    rw [hx i hi] at he
    exact fin_eq (Nat.ModEq.add_left_cancel' _ he)

theorem next_residue (ht : t < ∏ i, m i) {x y : Idx m} {i : Fin 16}
    (hx : ∀ j : Fin 16, j.val < i.val → x j = y j) :
    ((x i).val + (complement t x i).val) % m i =
      ((y i).val + (complement t y i).val) % m i :=
  step (complement_congr ht x y) hx (complement_prefix ht hx)

end Erdos66.Plane.WordTree
end

/- AlgebraWordPrefix -/
section
/-!
Section 4.2. A word pair over a fixed target is parametrized by its first
word. The other word and every local sum target respect prefixes.
-/


namespace Erdos66.Plane.WordTree

open Remote Finset

variable {m : Fin 16 → ℕ} {F : Type*} {f : Shifts F} {n t : ℕ}
    {N : Planes F} {x y : ChartWord m F} {i : Fin 16}

def Same (n : ℕ) (x y : ChartWord m F) : Prop :=
  ∀ j : Fin 16, j.val < n → x.1 j = y.1 j ∧ x.2 j = y.2 j

theorem Same.mono {a : ℕ} (h : Same n x y) (ha : a ≤ n) : Same a x y :=
  fun j hj ↦ h j (hj.trans_le ha)

theorem Same.symm (h : Same n x y) : Same n y x :=
  fun j hj ↦ ⟨(h j hj).1.symm, (h j hj).2.symm⟩

theorem Same.trans {z : ChartWord m F} (h : Same n x y) (g : Same n y z) : Same n x z :=
  fun j hj ↦ ⟨(h j hj).1.trans (g j hj).1, (h j hj).2.trans (g j hj).2⟩

theorem Same.ext (h : Same 16 x y) : x = y :=
  Prod.ext (funext fun j ↦ (h j j.isLt).1) (funext fun j ↦ (h j j.isLt).2)

theorem Same.shift (hf : PrefixShift f) (h : Same i.val x y) : f i x.2 = f i y.2 :=
  hf i _ _ (fun j hj ↦ (h j hj).2)

variable [Field F]

def mate (t : ℕ) (N : Planes F) (x : ChartWord m F) : ChartWord m F :=
  (complement t x.1, N - x.2)

def pair (t : ℕ) (N : Planes F) (x : ChartWord m F) : WordPair m F := (x, mate t N x)

theorem pair_inj (m : Fin 16 → ℕ) (t : ℕ) (N : Planes F) :
    Function.Injective (pair (m := m) t N) := fun _ _ h ↦ congrArg Prod.fst h

theorem Same.mate_eq (ht : t < ∏ j, m j) (h : Same n x y) (N : Planes F) :
    Same n (mate t N x) (mate t N y) := by
  intro j hj
  refine ⟨complement_prefix ht (x := x.1) (y := y.1) (fun k hk ↦ (h k hk).1) j hj, ?_⟩
  simp only [mate, Pi.sub_apply, (h j hj).2]

def residue (t : ℕ) (x : ChartWord m F) (i : Fin 16) : ℕ :=
  ((x.1 i).val + (complement t x.1 i).val) % m i

omit [Field F] in
theorem residue_lt (t : ℕ) (x : ChartWord m F) (i : Fin 16) : residue t x i < m i :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt (x.1 i).isLt)

omit [Field F] in
theorem Same.residue_eq (ht : t < ∏ j, m j) (h : Same i.val x y) :
    residue t x i = residue t y i :=
  next_residue ht (fun j hj ↦ (h j hj).1)

def target (f : Shifts F) (t : ℕ) (N : Planes F) (x : ChartWord m F) (i : Fin 16) : F × F :=
  N i - f i x.2 - f i (mate t N x).2

theorem Same.target_eq (ht : t < ∏ j, m j) (hf : PrefixShift f) (h : Same i.val x y)
    (N : Planes F) : target f t N x i = target f t N y i := by
  rw [target, target, h.shift hf, (h.mate_eq ht N).shift hf]

def entry (f : Shifts F) (t : ℕ) (x : ChartWord m F) (i : Fin 16) : Row (m i) F :=
  ((x.1 i, complement t x.1 i), x.2 i - f i x.2)

theorem entry_right (f : Shifts F) (t : ℕ) (N : Planes F) (x : ChartWord m F) (i : Fin 16) :
    target f t N x i - (entry f t x i).2 = (mate t N x).2 i - f i (mate t N x).2 := by
  simp only [entry, target, mate, Pi.sub_apply]
  abel

theorem Same.entry_eq (ht : t < ∏ j, m j) (hf : PrefixShift f) (h : Same n x y)
    (hi : i.val < n) : entry f t x i = entry f t y i := by
  have hy := (h i hi).1
  have hb := complement_prefix ht (x := x.1) (y := y.1) (fun j hj ↦ (h j hj).1) i hi
  simp only [entry, hy, hb, (h i hi).2, (h.mono hi.le).shift hf]

theorem Same.extend (hf : PrefixShift f) (h : Same i.val x y)
    (he : entry f t x i = entry f t y i) : Same (i.val + 1) x y := by
  intro j hj
  by_cases hji : j = i
  · subst j
    have hh := congrArg Prod.snd he
    simp only [entry, h.shift hf, sub_left_inj] at hh
    exact ⟨congrArg (fun w ↦ w.1.1) he, hh⟩
  · exact h j (by omega)

variable [DecidableEq F] [Fintype F] {A : Atlas m F}

theorem entry_mem (A : Atlas m F) (f : Shifts F) (t : ℕ) (N : Planes F)
    (x : ChartWord m F) (i : Fin 16) :
    entry f t x i ∈ (A i).rows (residue t x i) (target f t N x i) ↔
      x.2 i - f i x.2 ∈ (A i).E (x.1 i) ∧
        (mate t N x).2 i - f i (mate t N x).2 ∈ (A i).E ((mate t N x).1 i) := by
  rw [Chart.mem_rows, residues_mod (residue_lt _ _ _), entry_right]
  exact and_iff_right rfl

theorem entry_code (A : Atlas m F) (f : Shifts F) (t : ℕ) (N : Planes F)
    (x : ChartWord m F) (i : Fin 16) :
    (A i).code (target f t N x i) (entry f t x i) = pairLetters A f (pair t N x) i := by
  rw [Chart.code, entry_right]
  rfl

theorem pair_mem (ht : t < ∏ j, m j) :
    pair t N x ∈ wordPairs A f t N ↔
      ∀ i, entry f t x i ∈ (A i).rows (residue t x i) (target f t N x i) := by
  rw [mem_wordPairs]
  simp only [entry_mem, pair, mate, add_sub_cancel, complement_sum ht, and_true, word,
    forall_and]

theorem eq_pair (ht : t < ∏ j, m j) {w : WordPair m F} (hw : w ∈ wordPairs A f t N) :
    w = pair t N w.1 := by
  obtain ⟨_, _, hs, hi⟩ := mem_wordPairs.mp hw
  exact Prod.ext rfl (Prod.ext (complement_unique ht hi) (by
    change w.2.2 = N - w.1.2
    rw [← hs, add_sub_cancel_left]))

end Erdos66.Plane.WordTree
end

/- AlgebraWordTree -/
section
/-!
Section 4.2. Prefixes are stored as words whose unused suffix is fixed.
At the next position every allowed planar row has exactly one extension.
Restrictions on the available rows can depend on the plane and its local target.
-/


namespace Erdos66.Plane.WordTree

open Finset Remote
open scoped Classical

variable {m : Fin 16 → ℕ} {F : Type*} {n t : ℕ} {x y : ChartWord m F} {i : Fin 16}

def clip (base : ChartWord m F) (n : ℕ) (x : ChartWord m F) : ChartWord m F :=
  (fun j ↦ if j.val < n then x.1 j else base.1 j,
    fun j ↦ if j.val < n then x.2 j else base.2 j)

theorem clip_same (base : ChartWord m F) (n : ℕ) (x : ChartWord m F) :
    Same n (clip base n x) x := by
  intro j hj
  simp [clip, hj]

theorem Same.clip_eq (h : Same n x y) (base : ChartWord m F) :
    clip base n x = clip base n y := by
  apply Prod.ext
  · funext j
    by_cases hj : j.val < n
    · simp [clip, hj, (h j hj).1]
    · simp [clip, hj]
  · funext j
    by_cases hj : j.val < n
    · simp [clip, hj, (h j hj).2]
    · simp [clip, hj]

theorem clip_fix (base : ChartWord m F) (n : ℕ) (x : ChartWord m F) :
    clip base n (clip base n x) = clip base n x := (clip_same base n x).clip_eq base

theorem clip_zero (base x : ChartWord m F) : clip base 0 x = base := by
  simp [clip]

theorem clip_full (base x : ChartWord m F) : clip base 16 x = x :=
  (clip_same base 16 x).ext

variable [Field F] {f : Shifts F}

theorem extend_row (ht : t < ∏ j, m j) (hf : PrefixShift f) (base : ChartWord m F)
    {r : Row (m i) F} (hr : r.1 ∈ residues (m i) (residue t x i)) :
    ∃ y : ChartWord m F, Same i.val y x ∧ clip base (i.val + 1) y = y ∧
      entry f t y i = r := by
  let z : ChartWord m F :=
    (Function.update x.1 i r.1.1, Function.update x.2 i (r.2 + f i x.2))
  have hz : Same i.val z x := by
    intro j hj
    have hne : j ≠ i := by omega
    exact ⟨Function.update_of_ne hne _ _, Function.update_of_ne hne _ _⟩
  have hl : z.1 i = r.1.1 := Function.update_self _ _ _
  have hv : z.2 i = r.2 + f i x.2 := Function.update_self _ _ _
  have hu := (residues_mod (residue_lt t x i) r.1).mp hr
  have hg := (hz.residue_eq ht).trans hu.symm
  unfold residue at hg
  rw [hl] at hg
  have hj : complement t z.1 i = r.1.2 := fin_eq (Nat.ModEq.add_left_cancel' _ hg)
  have he : entry f t z i = r := by
    rw [entry, hl, hj, hz.shift hf, hv, add_sub_cancel_right]
  let y := clip base (i.val + 1) z
  have hy : Same (i.val + 1) y z := clip_same _ _ _
  exact ⟨y, (hy.mono (Nat.le_succ _)).trans hz, clip_fix _ _ _,
    (hy.entry_eq ht hf (Nat.lt_succ_self i.val)).trans he⟩

structure TreeProcess (m : Fin 16 → ℕ) (F : Type*) [Field F] where
  f : Shifts F
  t : ℕ
  N : Planes F
  ht : t < ∏ j, m j
  hf : PrefixShift f
  base : ChartWord m F

abbrev Selection (m : Fin 16 → ℕ) (F : Type*) :=
  (i : Fin 16) → ℕ → F × F → Finset (Row (m i) F)

def Valid (Q : Selection m F) : Prop :=
  ∀ i h s, ∀ r ∈ Q i h s, r.1 ∈ residues (m i) h

namespace TreeProcess

variable (P : TreeProcess m F) (Q : Selection m F)

def allowed (x : ChartWord m F) (i : Fin 16) : Finset (Row (m i) F) :=
  Q i (residue P.t x i) (target P.f P.t P.N x i)

theorem allowed_eq (h : Same i.val x y) : P.allowed Q x i = P.allowed Q y i := by
  rw [allowed, allowed, h.residue_eq P.ht, h.target_eq P.ht P.hf]

variable [DecidableEq F] [Fintype F]

noncomputable def nodes (n : ℕ) : Finset (ChartWord m F) :=
  univ.filter fun x ↦ clip P.base n x = x ∧
    ∀ i : Fin 16, i.val < n → entry P.f P.t x i ∈ P.allowed Q x i

noncomputable def children (i : Fin 16) (x : ChartWord m F) : Finset (ChartWord m F) :=
  (P.nodes Q (i.val + 1)).filter fun y ↦ clip P.base i.val y = x

theorem mem_nodes : x ∈ P.nodes Q n ↔ clip P.base n x = x ∧
    ∀ i : Fin 16, i.val < n → entry P.f P.t x i ∈ P.allowed Q x i := by
  simp only [nodes, mem_filter, mem_univ, true_and]

theorem zero_nodes : P.nodes Q 0 = {P.base} := by
  ext x
  simp only [mem_nodes, clip_zero, Nat.not_lt_zero, false_implies, implies_true,
    and_true, mem_singleton, eq_comm]

theorem lower_node {a : ℕ} (ha : a ≤ n) (hx : x ∈ P.nodes Q n) :
    clip P.base a x ∈ P.nodes Q a := by
  refine (P.mem_nodes Q).mpr ⟨clip_fix _ _ _, ?_⟩
  intro j hj
  have h := clip_same P.base a x
  rw [h.entry_eq P.ht P.hf hj, P.allowed_eq Q (h.mono hj.le)]
  exact ((P.mem_nodes Q).mp hx).2 j (hj.trans_le ha)

theorem mem_children (hx : x ∈ P.nodes Q i.val) :
    y ∈ P.children Q i x ↔
      Same i.val y x ∧ clip P.base (i.val + 1) y = y ∧
        entry P.f P.t y i ∈ P.allowed Q x i := by
  rw [children, mem_filter, mem_nodes]
  constructor
  · rintro ⟨⟨hy, hv⟩, he⟩
    have h : Same i.val y x := by rw [← he]; exact (clip_same _ _ _).symm
    rw [← P.allowed_eq Q h]
    exact ⟨h, hy, hv _ (Nat.lt_succ_self _)⟩
  · rintro ⟨h, hy, hv⟩
    obtain ⟨hfix, hall⟩ := (P.mem_nodes Q).mp hx
    refine ⟨⟨hy, ?_⟩, (h.clip_eq _).trans hfix⟩
    intro j hj
    by_cases he : j = i
    · subst j
      rw [P.allowed_eq Q h]
      exact hv
    · have hj' : j.val < i.val := by omega
      rw [h.entry_eq P.ht P.hf hj', P.allowed_eq Q (h.mono hj'.le)]
      exact hall j hj'

theorem children_card (hq : Valid Q) (hx : x ∈ P.nodes Q i.val) :
    (P.children Q i x).card = (P.allowed Q x i).card := by
  apply card_bij (fun y _ ↦ entry P.f P.t y i)
  · intro y hy
    exact ((P.mem_children Q hx).mp hy).2.2
  · intro y hy z hz he
    obtain ⟨hyx, hcy, _⟩ := (P.mem_children Q hx).mp hy
    obtain ⟨hzx, hcz, _⟩ := (P.mem_children Q hx).mp hz
    have hh := (hyx.trans hzx.symm).extend P.hf he
    exact hcy.symm.trans ((hh.clip_eq _).trans hcz)
  · intro r hr
    obtain ⟨y, hy, hc, he⟩ := extend_row P.ht P.hf P.base
      (x := x) (i := i) (r := r) (hq i _ _ r hr)
    exact ⟨y, (P.mem_children Q hx).mpr ⟨hy, hc, he ▸ hr⟩, he⟩

theorem next_card (hq : Valid Q) (i : Fin 16) :
    (P.nodes Q (i.val + 1)).card = ∑ x ∈ P.nodes Q i.val, (P.allowed Q x i).card := by
  have h : Set.MapsTo (clip P.base i.val) (P.nodes Q (i.val + 1)) (P.nodes Q i.val) :=
    fun _ hx ↦ P.lower_node Q (Nat.le_succ _) hx
  rw [card_eq_sum_card_fiberwise h]
  exact sum_congr rfl (fun _ hx ↦ P.children_card Q hq hx)

end TreeProcess

end Erdos66.Plane.WordTree
end

/- AlgebraWordLevels -/
section
/-!
Section 4.2. Uniform lower and upper branch counts multiply along the tree.
These estimates do not require independence of successive targets.
-/


namespace Erdos66.Plane.WordTree

open Finset Remote

def levels (n : ℕ) := univ.filter (fun i : Fin 16 ↦ i.val < n)

@[simp] theorem mem_levels {n : ℕ} {i : Fin 16} : i ∈ levels n ↔ i.val < n := by
  simp [levels]

@[simp] theorem levels_zero : levels 0 = ∅ := by ext; simp

@[simp] theorem levels_full : levels 16 = univ := by
  ext i
  exact (mem_levels.trans (iff_true_intro i.isLt)).trans (iff_true_intro (mem_univ i)).symm

theorem levels_succ (i : Fin 16) : levels (i.val + 1) = insert i (levels i.val) := by
  ext j
  rw [mem_levels, mem_insert, mem_levels]
  omega

theorem levels_le (i : Fin 16) : levels (i.val + 1) = Iic i := by
  ext j
  rw [mem_levels, mem_Iic]
  omega

theorem prod_next (i : Fin 16) (a : Fin 16 → ℝ) :
    ∏ j ∈ levels (i.val + 1), a j = a i * ∏ j ∈ levels i.val, a j := by
  rw [levels_succ, prod_insert (by simp)]

variable {m : Fin 16 → ℕ} {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {n : ℕ} {i : Fin 16} {x : ChartWord m F} {Q : Selection m F}

namespace TreeProcess

variable (P : TreeProcess m F)

theorem next_lower (hq : Valid Q) {a : ℝ}
    (ha : ∀ h, h < m i → ∀ s, a ≤ ((Q i h s).card : ℝ)) :
    a * (P.nodes Q i.val).card ≤ ((P.nodes Q (i.val + 1)).card : ℝ) := by
  rw [P.next_card Q hq, Nat.cast_sum]
  calc
    _ = ∑ _ ∈ P.nodes Q i.val, a := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := sum_le_sum fun _ _ ↦ ha _ (residue_lt _ _ _) _

theorem next_upper (hq : Valid Q) {b : ℝ}
    (hb : ∀ h, h < m i → ∀ s, ((Q i h s).card : ℝ) ≤ b) :
    ((P.nodes Q (i.val + 1)).card : ℝ) ≤ b * (P.nodes Q i.val).card := by
  rw [P.next_card Q hq, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ P.nodes Q i.val, b := sum_le_sum fun _ _ ↦ hb _ (residue_lt _ _ _) _
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem nodes_lower (hq : Valid Q) {a : Fin 16 → ℝ} (h0 : ∀ j, 0 ≤ a j)
    (ha : ∀ j h, h < m j → ∀ s, a j ≤ ((Q j h s).card : ℝ)) (hn : n ≤ 16) :
    ∏ j ∈ levels n, a j ≤ ((P.nodes Q n).card : ℝ) := by
  induction n with
  | zero => simp [zero_nodes]
  | succ n ih =>
    let j : Fin 16 := ⟨n, hn⟩
    change ∏ i ∈ levels (j.val + 1), a i ≤ ((P.nodes Q (j.val + 1)).card : ℝ)
    rw [prod_next]
    have hg := P.next_lower (i := j) (a := a j) hq (ha j)
    exact le_trans (mul_le_mul_of_nonneg_left (ih (by omega)) (h0 j)) hg

theorem nodes_upper (hq : Valid Q) {b : Fin 16 → ℝ} (h0 : ∀ j, 0 ≤ b j)
    (hb : ∀ j h, h < m j → ∀ s, ((Q j h s).card : ℝ) ≤ b j) (hn : n ≤ 16) :
    ((P.nodes Q n).card : ℝ) ≤ ∏ j ∈ levels n, b j := by
  induction n with
  | zero => simp [zero_nodes]
  | succ n ih =>
    let j : Fin 16 := ⟨n, hn⟩
    change ((P.nodes Q (j.val + 1)).card : ℝ) ≤ ∏ i ∈ levels (j.val + 1), b i
    rw [prod_next]
    have hg := P.next_upper (i := j) (b := b j) hq (hb j)
    exact le_trans hg (mul_le_mul_of_nonneg_left (ih (by omega)) (h0 j))

end TreeProcess

variable (A : Atlas m F)

def allRows : Selection m F := fun i h s ↦ (A i).rows h s

def fixedRows (b : Letters) : Selection m F :=
  fun i h s ↦ ((A i).rows h s).filter fun w ↦ (A i).code s w = (b.1 i, b.2 i)

def markedRows (j : Fin 16) : Selection m F :=
  fun i h s ↦ if i = j then (A i).repeated h s else (A i).rows h s

theorem valid_all : Valid (allRows A) := fun _ _ _ _ h ↦ (Chart.mem_rows.mp h).1

theorem valid_fixed (b : Letters) : Valid (fixedRows A b) :=
  fun _ _ _ _ h ↦ (Chart.mem_rows.mp (mem_filter.mp h).1).1

theorem valid_marked (j : Fin 16) : Valid (markedRows A j) := by
  intro i h s r hr
  unfold markedRows at hr
  split at hr
  · exact (Chart.mem_rows.mp (Chart.mem_repeated.mp hr).1).1
  · exact (Chart.mem_rows.mp hr).1

namespace TreeProcess

variable (P : TreeProcess m F)

theorem mem_all : x ∈ P.nodes (allRows A) 16 ↔ pair P.t P.N x ∈ wordPairs A P.f P.t P.N := by
  rw [mem_nodes, clip_full, and_iff_right rfl, pair_mem P.ht]
  exact ⟨fun h i ↦ h i i.isLt, fun h i _ ↦ h i⟩

theorem mem_fixed (b : Letters) :
    x ∈ P.nodes (fixedRows A b) 16 ↔
      pair P.t P.N x ∈ wordPairs A P.f P.t P.N ∧ codes A P.f (pair P.t P.N x) = b := by
  rw [mem_nodes, clip_full, and_iff_right rfl, pair_mem P.ht]
  constructor
  · intro h
    refine ⟨fun i ↦ (mem_filter.mp (h i i.isLt)).1, ?_⟩
    have he (i : Fin 16) : pairLetters A P.f (pair P.t P.N x) i = (b.1 i, b.2 i) := by
      rw [← entry_code]
      exact (mem_filter.mp (h i i.isLt)).2
    exact Prod.ext (funext fun i ↦ congrArg Prod.fst (he i))
      (funext fun i ↦ congrArg Prod.snd (he i))
  · rintro ⟨h, he⟩ i _
    refine mem_filter.mpr ⟨h i, ?_⟩
    rw [entry_code, pairLetters, he]

theorem image_all :
    (P.nodes (allRows A) 16).image (pair P.t P.N) = wordPairs A P.f P.t P.N := by
  ext w
  rw [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (P.mem_all A).mp hx
  · intro hw
    exact ⟨w.1, (P.mem_all A).mpr (by rwa [← eq_pair P.ht hw]), (eq_pair P.ht hw).symm⟩

theorem image_fixed (b : Letters) :
    (P.nodes (fixedRows A b) 16).image (pair P.t P.N) =
      (wordPairs A P.f P.t P.N).filter fun w ↦ codes A P.f w = b := by
  ext w
  rw [mem_image, mem_filter]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (P.mem_fixed A b).mp hx
  · rintro ⟨hw, he⟩
    exact ⟨w.1, (P.mem_fixed A b).mpr (by rw [← eq_pair P.ht hw]; exact ⟨hw, he⟩),
      (eq_pair P.ht hw).symm⟩

end TreeProcess

end Erdos66.Plane.WordTree
end

/- AlgebraWordMarked -/
section
/-!
Section 4.2. The first differing row of two words with equal labels has
a repeated local code. A label at depth i depends only on the first i+1 rows.
-/


namespace Erdos66.Plane.WordTree

open Finset Remote

variable {m : Fin 16 → ℕ} {F : Type*} [Field F] {x y : ChartWord m F}

theorem first_difference {f : Shifts F} (hf : PrefixShift f) (t : ℕ) (hne : y ≠ x) :
    ∃ i : Fin 16, Same i.val y x ∧ entry f t y i ≠ entry f t x i := by
  by_contra h
  push Not at h
  have hh (n : ℕ) : Same n y x := by
    induction n with
    | zero => exact fun _ hn ↦ (Nat.not_lt_zero _ hn).elim
    | succ n ih =>
      intro i hi
      have hs := ih.mono (show i.val ≤ n by omega)
      exact (hs.extend hf (h i hs)) i (Nat.lt_succ_self _)
  exact hne (hh 16).ext

namespace TreeProcess

variable [DecidableEq F] [Fintype F] (P : TreeProcess m F) (A : Atlas m F)

theorem marked_node
    (hx : pair P.t P.N x ∈ wordPairs A P.f P.t P.N)
    (hy : pair P.t P.N y ∈ wordPairs A P.f P.t P.N) (hne : y ≠ x)
    (he : codes A P.f (pair P.t P.N y) = codes A P.f (pair P.t P.N x)) :
    ∃ i, x ∈ P.nodes (markedRows A i) 16 := by
  obtain ⟨i, h, hd⟩ := first_difference P.hf P.t hne
  have hr := (pair_mem P.ht).mp hy i
  rw [h.residue_eq P.ht, h.target_eq P.ht P.hf] at hr
  refine ⟨i, (P.mem_nodes _).mpr ⟨clip_full _ _, ?_⟩⟩
  intro j _
  rw [allowed, markedRows]
  split
  · rename_i hj
    subst j
    refine Chart.mem_repeated.mpr
      ⟨(pair_mem P.ht).mp hx i, entry P.f P.t y i, hr, hd, ?_⟩
    rw [entry_code, ← h.target_eq P.ht P.hf, entry_code, pairLetters, pairLetters, he]
  · exact (pair_mem P.ht).mp hx j

theorem cover_repeated :
    repeatedPairs A P.f P.t P.N ⊆
      univ.biUnion (fun i ↦ (P.nodes (markedRows A i) 16).image (pair P.t P.N)) := by
  intro w hw
  obtain ⟨hx, v, hy, hn, he⟩ := mem_repeatedPairs.mp hw
  have h1 := eq_pair P.ht hx
  have h2 := eq_pair P.ht hy
  have hne : v.1 ≠ w.1 := fun e ↦ hn (h2.trans ((congrArg (pair P.t P.N) e).trans h1.symm))
  have hxx : pair P.t P.N w.1 ∈ wordPairs A P.f P.t P.N := h1 ▸ hx
  have hyy : pair P.t P.N v.1 ∈ wordPairs A P.f P.t P.N := h2 ▸ hy
  have hcode : codes A P.f (pair P.t P.N v.1) = codes A P.f (pair P.t P.N w.1) := by
    rw [← h2, ← h1, he]
  obtain ⟨i, hi⟩ := P.marked_node A hxx hyy hne hcode
  exact mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr ⟨w.1, hi, h1.symm⟩⟩

theorem letters_same {i : Fin 16} (hs : Same (i.val + 1) y x) :
    pairLetters A P.f (pair P.t P.N y) i = pairLetters A P.f (pair P.t P.N x) i := by
  rw [← entry_code, ← entry_code, (hs.mono (Nat.le_succ i.val)).target_eq P.ht P.hf,
    hs.entry_eq P.ht P.hf (Nat.lt_succ_self i.val)]

theorem letters_card (i : Fin 16) :
    ((wordPairs A P.f P.t P.N).image (fun w ↦ pairLetters A P.f w i)).card ≤
      (P.nodes (allRows A) (i.val + 1)).card := by
  let g := fun x : ChartWord m F ↦ pairLetters A P.f (pair P.t P.N x) i
  refine le_trans (card_le_card ?_) (card_image_le (f := g))
  intro b hb
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hb
  have he := eq_pair P.ht hw
  have hx := (P.mem_all A).mpr (show pair P.t P.N w.1 ∈ wordPairs A P.f P.t P.N by
    rwa [← he])
  refine mem_image.mpr ⟨_, P.lower_node _ i.isLt hx, ?_⟩
  exact (P.letters_same A (i := i) (clip_same _ _ _)).trans
    (congrArg (fun v ↦ pairLetters A P.f v i) he.symm)

end TreeProcess

end Erdos66.Plane.WordTree
end

/- AlgebraWordBounds -/
section
/-!
Section 4.2. Bounds for the full tree of planar pairs, including an arbitrary
fixed pair of label words, the mass of repetitions, and the number of label
pairs seen at one level.
-/


namespace Erdos66.Plane

open Remote Finset WordTree

variable {m : Fin 16 → ℕ} {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {A : Atlas m F} {f : Shifts F} {t : ℕ} {ε : ℝ}

namespace WordTree

theorem product_sizes (m : Fin 16 → ℕ) (a : ℝ) :
    ∏ i, (a * m i) = a ^ 16 * ((∏ i, m i : ℕ) : ℝ) := by
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Nat.cast_prod]

theorem rows_lower (hA : ∀ i, (A i).Good ε) (i : Fin 16) (h : ℕ)
    (hh : h < m i) (s : F × F) :
    (1 - ε) * m i ≤ ((allRows A i h s).card : ℝ) := by
  unfold allRows
  linarith [(abs_le.mp ((hA i).flat h hh s)).1]

theorem rows_upper (hA : ∀ i, (A i).Good ε) (i : Fin 16) (h : ℕ)
    (hh : h < m i) (s : F × F) :
    ((allRows A i h s).card : ℝ) ≤ (1 + ε) * m i := by
  unfold allRows
  linarith [(abs_le.mp ((hA i).flat h hh s)).2]

namespace TreeProcess

variable (P : TreeProcess m F)

theorem pair_card (A : Atlas m F) :
    (wordPairs A P.f P.t P.N).card = (P.nodes (allRows A) 16).card := by
  rw [← P.image_all A, card_image_of_injective _ (pair_inj _ _ _)]

theorem lower (hA : ∀ i, (A i).Good ε) (h1 : ε ≤ 1) :
    (1 - ε) ^ 16 * ((∏ i, m i : ℕ) : ℝ) ≤ ((wordPairs A P.f P.t P.N).card : ℝ) := by
  have h := P.nodes_lower (valid_all A) (a := fun i ↦ (1 - ε) * m i)
    (fun _ ↦ mul_nonneg (sub_nonneg.mpr h1) (Nat.cast_nonneg _))
    (rows_lower hA) (le_refl 16)
  rwa [levels_full, product_sizes, ← P.pair_card] at h

theorem upper (hA : ∀ i, (A i).Good ε) (h0 : 0 ≤ ε) :
    ((wordPairs A P.f P.t P.N).card : ℝ) ≤ (1 + ε) ^ 16 * ((∏ i, m i : ℕ) : ℝ) := by
  have h := P.nodes_upper (valid_all A) (b := fun i ↦ (1 + ε) * m i)
    (fun _ ↦ by positivity) (rows_upper hA) (le_refl 16)
  rwa [levels_full, product_sizes, ← P.pair_card] at h

theorem weight (hA : ∀ i, (A i).Good ε) (b : Letters) :
    ((wordPairs A P.f P.t P.N).filter fun w ↦ codes A P.f w = b).card ≤ 2 ^ 16 := by
  have h := P.nodes_upper (valid_fixed A b) (b := fun _ ↦ 2) (fun _ ↦ by norm_num)
    (fun i j hj s ↦ by exact_mod_cast (hA i).weight j hj s (b.1 i, b.2 i)) (le_refl 16)
  rw [levels_full, prod_const, card_univ, Fintype.card_fin] at h
  rw [← P.image_fixed A, card_image_of_injective _ (pair_inj _ _ _)]
  exact_mod_cast h

theorem marked (hA : ∀ i, (A i).Good ε) (h0 : 0 ≤ ε) (i : Fin 16) :
    ((P.nodes (markedRows A i) 16).card : ℝ) ≤
      ε * ((1 + ε) ^ 16 * ((∏ j, m j : ℕ) : ℝ)) := by
  let b (j : Fin 16) := (if j = i then ε else 1) * ((1 + ε) * m j)
  have hb (j : Fin 16) : 0 ≤ b j := by
    unfold b
    split <;> positivity
  have hu (j : Fin 16) (h : ℕ) (hh : h < m j) (s : F × F) :
      ((markedRows A i j h s).card : ℝ) ≤ b j := by
    by_cases hji : j = i
    · subst j
      simp only [markedRows, b, ite_true]
      refine ((hA i).mass h hh s).trans ?_
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg _)
        (le_add_of_nonneg_right h0)) h0
    · simp only [markedRows, b, hji, ite_false, one_mul]
      exact rows_upper hA _ _ hh _
  have h := P.nodes_upper (valid_marked A i) hb hu (le_refl 16)
  unfold b at h
  rw [levels_full, prod_mul_distrib, product_sizes] at h
  simpa only [prod_ite_eq', mem_univ, ite_true] using h

theorem mass (hA : ∀ i, (A i).Good ε) (h0 : 0 ≤ ε) :
    ((repeatedPairs A P.f P.t P.N).card : ℝ) ≤
      16 * ε * (1 + ε) ^ 16 * ((∏ i, m i : ℕ) : ℝ) := by
  have hc := (card_le_card (P.cover_repeated A)).trans card_biUnion_le
  refine le_trans (Nat.cast_le.mpr hc) ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ : Fin 16, ε * ((1 + ε) ^ 16 * ((∏ j, m j : ℕ) : ℝ)) := by
      apply sum_le_sum
      intro i _
      exact (Nat.cast_le.mpr card_image_le).trans (P.marked hA h0 i)
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring

theorem letters (hA : ∀ i, (A i).Good ε) (h1 : ε ≤ 1) (i : Fin 16) :
    ((wordPairs A P.f P.t P.N).image (fun w ↦ pairLetters A P.f w i)).card ≤
      ∏ j ∈ Iic i, 2 * m j := by
  have hu (j : Fin 16) (h : ℕ) (hh : h < m j) (s : F × F) :
      ((allRows A j h s).card : ℝ) ≤ 2 * m j :=
    (rows_upper hA j h hh s).trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have h := P.nodes_upper (valid_all A) (b := fun j ↦ 2 * m j) (fun _ ↦ by positivity) hu
    (show i.val + 1 ≤ 16 from i.isLt)
  rw [levels_le] at h
  refine (P.letters_card A i).trans ?_
  exact_mod_cast h

end TreeProcess

def run (hf : PrefixShift f) (ht : t < ∏ i, m i) (N : Planes F) : TreeProcess m F :=
  ⟨f, t, N, ht, hf, ((idxCode m).symm ⟨t, ht⟩, 0)⟩

end WordTree

theorem wordPairs_lower (hA : ∀ i, (A i).Good ε) (hf : PrefixShift f) (h1 : ε ≤ 1)
    (ht : t < ∏ i, m i) (N : Planes F) :
    (1 - ε) ^ 16 * ((∏ i, m i : ℕ) : ℝ) ≤ ((wordPairs A f t N).card : ℝ) :=
  (WordTree.run hf ht N).lower hA h1

theorem wordPairs_upper (hA : ∀ i, (A i).Good ε) (hf : PrefixShift f) (h0 : 0 ≤ ε)
    (ht : t < ∏ i, m i) (N : Planes F) :
    ((wordPairs A f t N).card : ℝ) ≤ (1 + ε) ^ 16 * ((∏ i, m i : ℕ) : ℝ) :=
  (WordTree.run hf ht N).upper hA h0

theorem wordPairs_weight (hA : ∀ i, (A i).Good ε) (hf : PrefixShift f)
    (ht : t < ∏ i, m i) (N : Planes F) (b : Letters) :
    ((wordPairs A f t N).filter fun w ↦ codes A f w = b).card ≤ 2 ^ 16 :=
  (WordTree.run hf ht N).weight hA b

theorem repeatedPairs_card (hA : ∀ i, (A i).Good ε) (hf : PrefixShift f) (h0 : 0 ≤ ε)
    (ht : t < ∏ i, m i) (N : Planes F) :
    ((repeatedPairs A f t N).card : ℝ) ≤
      16 * ε * (1 + ε) ^ 16 * ((∏ i, m i : ℕ) : ℝ) := (WordTree.run hf ht N).mass hA h0

theorem pairLetters_card (hA : ∀ i, (A i).Good ε) (hf : PrefixShift f) (h1 : ε ≤ 1)
    (ht : t < ∏ i, m i) (N : Planes F) (i : Fin 16) :
    ((wordPairs A f t N).image (fun w ↦ pairLetters A f w i)).card ≤
      ∏ j ∈ Iic i, 2 * m j := (WordTree.run hf ht N).letters hA h1 i

end Erdos66.Plane
end

/- DigitsInner -/
section
/-! Summing the leaf counts separately for every path yields the two
flatness bounds and the repeated-pair bound for the inner period. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit
open Plane Remote

theorem branch_estimate {n f : ℕ} {α : Type*} {a b : ℝ} (hf : 0 < f)
    (j : Fin n → ℕ) (hj : ∀ i, j i < f) (S : (Fin n → Bool) → Finset α)
    (hs : ∀ e, a ≤ (#(S e):ℝ) ∧ (#(S e):ℝ) ≤ b)
    (d : (Fin n → Bool) → α → Fin n → Bool) :
    let N := ∑ e : Fin n → Bool, ∑ x ∈ S e, ∏ i, fillers f (j i) (d e x i) (e i)
    a * ((f:ℝ)-1)^n ≤ N ∧ (N:ℝ) ≤ b * ((f:ℝ)+1)^n := by
  dsimp only
  have h₀ := sum_filler_bounds j hj 0
  have h₁ := sum_filler_bounds j hj 1
  rw [show f - 1 + 2*1 = f+1 by omega] at h₁
  simp only [Nat.mul_zero, Nat.add_zero] at h₀
  have he₀ : ((f:ℝ)-1)^n = ((∑ e : Fin n → Bool, ∏ i, lower f (j i) (e i) : ℕ):ℝ) := by
    rw [h₀, Nat.cast_pow, Nat.cast_sub hf, Nat.cast_one]
  have he₁ : ((f:ℝ)+1)^n = ((∑ e : Fin n → Bool, ∏ i, (lower f (j i) (e i)+1) : ℕ):ℝ) := by
    rw [h₁, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  rw [he₀,he₁]
  simp only [Nat.cast_sum, mul_sum]
  constructor
  · refine sum_le_sum fun e _ ↦ ?_
    refine (mul_le_mul_of_nonneg_right (hs e).1 (Nat.cast_nonneg _)).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun x _ ↦ Nat.cast_le.mpr ?_
    exact prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun i _ ↦ (fillers_between (hj i) (d e x i) (e i)).1
  · refine sum_le_sum fun e _ ↦ ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hs e).2 (Nat.cast_nonneg _))
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun x _ ↦ Nat.cast_le.mpr ?_
    exact prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun i _ ↦ (fillers_between (hj i) (d e x i) (e i)).2

namespace Encoding
variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime] (E : Encoding m p)

theorem restrict_bounds {t : ℕ} (ht : t < E.q)
    {S : Bits → Finset (WordPair m (ZMod p))} (hS : ∀ b, S b ⊆ E.branches t b)
    {a b : ℝ} (h : ∀ e, a ≤ (#(S e):ℝ) ∧ (#(S e):ℝ) ≤ b) :
    a * ((E.f:ℝ)-1)^33 ≤ #(E.restrict t S) ∧
      (#(E.restrict t S):ℝ) ≤ b * ((E.f:ℝ)+1)^33 := by
  rw [E.restrict_card ht hS]
  exact branch_estimate E.f_pos (fun i ↦ (E.coins t i).val)
    (fun i ↦ (E.coins t i).isLt) S h E.delta

theorem restrict_all (t : ℕ) : E.restrict t (E.branches t) = E.outer_pairs E.q t :=
  filter_true_of_mem fun _ hx ↦ E.reads_mem hx

def badBranches (t : ℕ) (b : Bits) :=
  repeatedPairs E.A E.shifts (t % I m) (E.target t b)

def bad (t : ℕ) := E.restrict t (E.badBranches t)

theorem bad_subset (t : ℕ) (b : Bits) : E.badBranches t b ⊆ E.branches t b :=
  filter_subset _ _

theorem inner_bounds {θ : ℝ} (hA : ∀ i, (E.A i).Good θ)
    (hf : PrefixShift E.shifts) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) {t : ℕ} (ht : t < E.q) :
    (1-θ)^16 * (I m:ℝ) * ((E.f:ℝ)-1)^33 ≤ #(E.outer_pairs E.q t) ∧
      (#(E.outer_pairs E.q t):ℝ) ≤ (1+θ)^16 * (I m:ℝ) * ((E.f:ℝ)+1)^33 := by
  rw [← E.restrict_all t]
  exact E.restrict_bounds ht (fun _ ↦ Subset.rfl) (fun b ↦
    ⟨wordPairs_lower hA hf h₁ (Nat.mod_lt t E.I_pos) (E.target t b),
      wordPairs_upper hA hf h₀ (Nat.mod_lt t E.I_pos) (E.target t b)⟩)

theorem inner_bad {θ : ℝ} (hA : ∀ i, (E.A i).Good θ)
    (hf : PrefixShift E.shifts) (h₀ : 0 ≤ θ) {t : ℕ} (ht : t < E.q) :
    (#(E.bad t):ℝ) ≤ 16*θ*((1+θ)^16 * (I m:ℝ) * ((E.f:ℝ)+1)^33) := by
  refine (E.restrict_bounds ht (E.bad_subset t) (fun b ↦ ⟨Nat.cast_nonneg _,
    repeatedPairs_card hA hf h₀ (Nat.mod_lt t E.I_pos) (E.target t b)⟩)).2.trans_eq ?_
  simp only [mul_assoc]

end Encoding
end Erdos66.Digit
end
end

/- DigitsRecords -/
section
/-! Reconstruct the full weighted graph on the actual labels. Each row is
the multiplicity function of a multiset, with the output carry as first
argument. Both input carries are retained in a graph. -/


open Finset
open scoped Classical
noncomputable section
namespace Erdos66.Digit

variable {α β γ δ : Type*}

structure Labeled (α β : Type*) extends Block where
  l : ℕ → α
  r : ℕ → β

abbrev Row (α β : Type*) := Bool → α → β → ℕ
abbrev Graph (α β : Type*) := Bool → Row α β

namespace Labeled

def fiber (A : Labeled α β) (u : α) (v : β) : Block where
  q := A.q
  pos := A.pos
  left := A.left.filter (fun x ↦ A.l x = u)
  right := A.right.filter (fun y ↦ A.r y = v)
  left_lt _ h := A.left_lt _ (mem_filter.mp h).1
  right_lt _ h := A.right_lt _ (mem_filter.mp h).1

theorem mem_fiber_left (A : Labeled α β) (u : α) (v : β) (x : ℕ) :
    x ∈ (A.fiber u v).left ↔ x ∈ A.left ∧ A.l x = u := mem_filter

theorem mem_fiber_right (A : Labeled α β) (u : α) (v : β) (x : ℕ) :
    x ∈ (A.fiber u v).right ↔ x ∈ A.right ∧ A.r x = v := mem_filter

def entry (A : Labeled α β) (t : ℕ) : Graph α β :=
  fun h e u v ↦ #((A.fiber u v).pairs t h e)

theorem entry_eq (A : Labeled α β) (t : ℕ) (h e : Bool) (u : α) (v : β) :
    A.entry t h e u v =
      #((A.pairs t h e).filter (fun p ↦ (A.l p.1, A.r p.2) = (u,v))) := by
  unfold entry
  congr 1
  ext p
  rw [mem_filter, Block.mem_pairs, Block.mem_pairs]
  simp only [fiber, mem_filter, Prod.mk.injEq]
  tauto

theorem entry_pos {A : Labeled α β} {t : ℕ} {h e : Bool} {u : α} {v : β} :
    0 < A.entry t h e u v ↔
    ∃ p ∈ A.pairs t h e, A.l p.1 = u ∧ A.r p.2 = v := by
  rw [entry_eq, card_pos]
  simp only [Finset.Nonempty, mem_filter, Prod.mk.injEq]

theorem sum_entries [Fintype α] [Fintype β] (A : Labeled α β) (t : ℕ) (h e : Bool) :
    (∑ u, ∑ v, A.entry t h e u v) = #(A.pairs t h e) := by
  have H := card_eq_sum_card_fiberwise (s := A.pairs t h e)
    (t := (univ : Finset (α × β))) (f := fun p ↦ (A.l p.1, A.r p.2))
    (fun _ _ ↦ mem_univ _)
  rw [Fintype.sum_prod_type] at H
  simp_rw [entry_eq]
  exact H.symm

/-- Record the two ordinary rows and a bit for target zero. -/
def record (A : Labeled α β) (t : ℕ) : Row α β × Row α β × Bool :=
  (A.entry t false, A.entry (adjusted A.q t true) false, decide (t = 0))

def replay (s : Row α β × Row α β × Bool) : Graph α β := fun h e u v ↦
  if h then
    if s.2.2 then (if e then s.2.1 false u v else 0)
    else s.2.1 e u v
  else s.1 e u v

theorem replay_record (A : Labeled α β) (t : ℕ) : replay (A.record t) = A.entry t := by
  funext h e u v
  cases h
  · rfl
  · change _ = #((A.fiber u v).pairs t true e)
    rw [Block.pairs_adjusted]
    cases t <;> cases e <;> simp [record, replay, entry, fiber]

def rows (A : Labeled α β) := (range A.q).image (fun t ↦ A.entry t false)

def graphs (A : Labeled α β) := (range A.q).image A.entry

theorem card_graphs_le_radix (A : Labeled α β) : #A.graphs ≤ A.q :=
  card_image_le.trans_eq (card_range _)

/-- One bit and two ordinary lists suffice, independently of the size
of the label alphabets. -/
theorem card_graphs_le_rows (A : Labeled α β) :
    A.graphs.card ≤ A.rows.card * (A.rows.card * 2) := by
  have H : #A.graphs ≤ #(A.rows ×ˢ (A.rows ×ˢ (univ : Finset Bool))) := by
    refine card_le_card_of_surjOn replay ?_
    intro g hg
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hg
    refine ⟨A.record t, ?_, A.replay_record t⟩
    have ht' := adjusted_lt (mem_range.mp ht) true
    exact mk_mem_product (mem_image_of_mem _ ht)
      (mk_mem_product (mem_image_of_mem _ (mem_range.mpr ht')) (mem_univ _))
  simpa only [card_product, card_univ, Fintype.card_bool] using H

/-- Label the concatenation by the ordered pair of actual digit labels. -/
def join (A : Labeled α β) (B : Labeled γ δ) : Labeled (α × γ) (β × δ) where
  toBlock := A.toBlock.join B.toBlock
  l x := (A.l (x % A.q), B.l (x / A.q))
  r y := (A.r (y % A.q), B.r (y / A.q))

theorem fiber_join (A : Labeled α β) (B : Labeled γ δ) (u : α × γ) (v : β × δ) :
    (A.join B).fiber u v = (A.fiber u.1 v.1).join (B.fiber u.2 v.2) := by
  apply Block.extensionality
  · rfl
  · ext x
    rw [mem_fiber_left]
    change x ∈ packSet A.q A.left B.left ∧ _ ↔ x ∈ packSet _ _ _
    rw [mem_packSet A.left_lt, mem_packSet (A.fiber u.1 v.1).left_lt]
    simp only [mem_fiber_left, join, Prod.ext_iff]
    tauto
  · ext y
    rw [mem_fiber_right]
    change y ∈ packSet A.q A.right B.right ∧ _ ↔ y ∈ packSet _ _ _
    rw [mem_packSet A.right_lt, mem_packSet (A.fiber u.1 v.1).right_lt]
    simp only [mem_fiber_right, join, Prod.ext_iff]
    tauto

def compose (g : Graph α β) (g' : Graph γ δ) : Graph (α × γ) (β × δ) :=
  fun h e u v ↦ ∑ z : Bool, g h z u.1 v.1 * g' z e u.2 v.2

/-- Reconstructing from the two component graphs is an equality of
functions on the unchanged variables, including multiplicities. -/
theorem entry_join (A : Labeled α β) (B : Labeled γ δ) {t : ℕ} (ht : t < A.q) (s : ℕ) :
    (A.join B).entry (t + A.q*s) = compose (A.entry t) (B.entry s) := by
  funext h e u v
  unfold entry
  rw [fiber_join]
  exact Block.card_join (A.fiber u.1 v.1) (B.fiber u.2 v.2) ht s h e

theorem card_graphs_join (A : Labeled α β) (B : Labeled γ δ) :
    #(A.join B).graphs ≤ #A.graphs * #B.graphs := by
  rw [← card_product]
  refine card_le_card_of_surjOn (fun p ↦ compose p.1 p.2) ?_
  intro g hg
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hg
  have hn' : n < A.q * B.q := mem_range.mp hn
  have ht := Nat.mod_lt n A.pos
  have hs : n / A.q < B.q := (Nat.div_lt_iff_lt_mul A.pos).mpr (by rwa [Nat.mul_comm])
  refine ⟨(A.entry (n % A.q), B.entry (n / A.q)), ?_, ?_⟩
  · exact mk_mem_product (mem_image_of_mem _ (mem_range.mpr ht))
      (mem_image_of_mem _ (mem_range.mpr hs))
  · dsimp only
    rw [← A.entry_join B ht, Nat.mod_add_div]

end Labeled
end Erdos66.Digit
end
end

/- DigitsTile -/
section
/-! One labelled support at a prescribed radix. The labels of a joined
tile are packed in the same low-to-high order as its digits. -/


open Finset
noncomputable section

namespace Erdos66.Digit

structure Tile (q : ℕ) where
  pos : 0 < q
  D : Finset ℕ
  lt : ∀ x ∈ D, x < q
  τ : ℕ → Fin q

namespace Tile
variable {q r : ℕ}

def free (q : ℕ) (hq : 0 < q) : Tile q where
  pos := hq
  D := range q
  lt _ h := mem_range.mp h
  τ x := ⟨x % q, Nat.mod_lt x hq⟩

def table (A B : Tile q) : Labeled (Fin q) (Fin q) where
  q := q
  pos := A.pos
  left := A.D
  right := B.D
  left_lt := A.lt
  right_lt := B.lt
  l := A.τ
  r := B.τ

def pair (q r : ℕ) : Fin q × Fin r ≃ Fin (q*r) :=
  (Equiv.prodComm (Fin q) (Fin r)).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm r q)))

theorem pair_val (u : Fin q) (v : Fin r) :
    (pair q r (u,v)).val = u.val + q*v.val := rfl

def join (A : Tile q) (B : Tile r) : Tile (q*r) where
  pos := Nat.mul_pos A.pos B.pos
  D := packSet q A.D B.D
  lt _ h := lt_packSet A.lt B.lt h
  τ x := pair q r (A.τ (x % q), B.τ (x/q))

@[simp] theorem mem_free (hq : 0 < q) {x : ℕ} : x ∈ (free q hq).D ↔ x < q := mem_range

theorem free_val (hq : 0 < q) (x : ℕ) : ((free q hq).τ x).val = x % q := rfl

theorem free_val_of_lt (hq : 0 < q) {x : ℕ} (hx : x < q) :
    ((free q hq).τ x).val = x := Nat.mod_eq_of_lt hx

theorem free_inj (hq : 0 < q) : Set.InjOn (free q hq).τ (free q hq).D := by
  intro x hx y hy h
  have hv := congrArg Fin.val h
  rwa [free_val_of_lt hq ((mem_free hq).mp hx), free_val_of_lt hq ((mem_free hq).mp hy)] at hv

@[simp] theorem mem_join (A : Tile q) (B : Tile r) {x : ℕ} :
    x ∈ (A.join B).D ↔ x % q ∈ A.D ∧ x/q ∈ B.D := mem_packSet A.lt

theorem mem_join_pack (A : Tile q) (B : Tile r) {x : ℕ} (hx : x < q) (y : ℕ) :
    x+q*y ∈ (A.join B).D ↔ x ∈ A.D ∧ y ∈ B.D := by
  rw [mem_join, pack_mod hx, pack_div hx]

theorem join_card (A : Tile q) (B : Tile r) : #(A.join B).D = #A.D * #B.D := card_packSet A.lt

theorem join_val (A : Tile q) (B : Tile r) (x : ℕ) :
    ((A.join B).τ x).val = (A.τ (x % q)).val + q*(B.τ (x/q)).val := rfl

theorem join_val_pack (A : Tile q) (B : Tile r) {x : ℕ} (hx : x < q) (y : ℕ) :
    ((A.join B).τ (x+q*y)).val = (A.τ x).val + q*(B.τ y).val := by
  rw [join_val, pack_mod hx, pack_div hx]

theorem join_eq (A : Tile q) (B : Tile r) (x y : ℕ) :
    (A.join B).τ x = (A.join B).τ y ↔
      A.τ (x % q) = A.τ (y % q) ∧ B.τ (x/q) = B.τ (y/q) := by
  rw [join, (pair q r).injective.eq_iff, Prod.mk.injEq]

end Tile
end Erdos66.Digit
end
end

