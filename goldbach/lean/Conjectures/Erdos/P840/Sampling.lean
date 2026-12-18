import Conjectures.Erdos.P840.Digits

/-
Erdős 840. Lower bound via the digit construction of Will Howe,
Grant Huffman, Jensen Kohlmeyer and Liam Kruer.
Source and original formalization assisted by OpenAI Codex
https://github.com/Ghuffy1/Erdos840/blob/8814a1ad1731b0eff3a4da746f4aab1c533fe97b/Erdos840.lean
Mathematical precedent by Cinna Davis
https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-819-quasi-sidon
This adaptation retains the lower bound argument, splits the development
into modules for version 4.36, and uses a one-point distribution.
The upper bound, extremum and numerical search are not needed.
Original authors retain their rights. The Apache license printed in
Intervals applies to the Formal Conjectures material as in the source.
-/

section PartAsymptoticLaws

namespace Erdos840.Asymptotic

def Laws (B : ℕ) (m : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → ∀ d : ℕ, 3 ≤ d → ∃ C : ℝ, 0 ≤ C ∧
    ∀ N : ℕ, ∃ P : ℕ, N ≤ P ∧
      Expectation.Model (B*P) d (C/P) ((1+α)*m/P) α (α/P)

end Erdos840.Asymptotic

end PartAsymptoticLaws

section PartMixture

open Finset Erdos840.Sampling
open scoped Classical
noncomputable section
namespace Erdos840.Tagged

variable {T M d : ℕ} {δ μ β : ℝ}

private def uniform (T : ℕ) : Fin T → ℝ := fun _ => 1 / (T : ℝ)

private theorem uniform_nonneg (i : Fin T) : 0 ≤ uniform T i := by
  unfold uniform
  positivity

private theorem uniform_total (hT : 0 < T) : ∑ i, uniform T i = 1 := by
  have h : (T : ℝ) ≠ 0 := by positivity
  simp [uniform, h]

private def hit (i j : Fin T) : ℝ := if i = j then 1 else 0

private theorem hit_nonneg (i j : Fin T) : 0 ≤ hit i j := by
  unfold hit
  split <;> norm_num

private theorem hit_avg (i : Fin T) : avg (uniform T) (hit i) = 1 / (T : ℝ) := by
  simp [avg, hit, uniform]

private theorem avg_support_le {X : Type} [Fintype X] {w f : X → ℝ} {c : ℝ}
    (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) (hf : ∀ x, 0 < w x → f x ≤ c) :
    avg w f ≤ c := by
  refine le_trans ?_ (avg_const h1 c).le
  refine sum_le_sum fun x _ => ?_
  rcases (hw x).eq_or_lt with he | hp
  · simp [← he]
  · exact mul_le_mul_of_nonneg_left (hf x hp) hp.le

private theorem uniform_le (hT : 0 < T) {f : Fin T → ℝ} {c : ℝ}
    (hf : ∀ i, f i ≤ c) : avg (uniform T) f ≤ c :=
  avg_support_le uniform_nonneg (uniform_total hT) (fun i _ => hf i)

private theorem avg_switch {X Y : Type} [Fintype X] [Fintype Y]
    (w : X → ℝ) (u : Y → ℝ) (f : X → Y → ℝ) :
    avg w (fun x => avg u (f x)) = avg u (fun y => avg w (fun x => f x y)) := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {A : Type} [Fintype A] {p : Tagged T A}

private theorem mix_avg (p : Tagged T A) (f : Fin T × A → ℝ) :
    avg p.weight f = avg (uniform T) (fun i => avg (p.ρ i) (fun a => f (i,a))) := by
  simp only [avg, Fintype.sum_prod_type, weight, uniform, mul_sum, mul_assoc]

private theorem mix_pair (p : Tagged T A) (f : Fin T × A → Fin T × A → ℝ) :
    pairLaw p.weight f = pairLaw (uniform T) (fun i j =>
      avg (p.ρ i) (fun a => avg (p.ρ j) (fun b => f (i,a) (j,b)))) := by
  simp only [pairLaw, mix_avg]
  apply congrArg (avg (uniform T))
  funext i
  exact avg_switch _ _ _

private theorem weight_nonneg (hp : p.Valid M d δ μ β) (a : Fin T × A) :
    0 ≤ p.weight a := mul_nonneg (uniform_nonneg a.1) (hp.nonneg _ _)

private theorem weight_total (hp : p.Valid M d δ μ β) : ∑ a, p.weight a = 1 := by
  simpa only [avg, mul_one] using
    (show avg p.weight (fun _ => 1) = 1 by
      rw [mix_avg]
      simp only [avg_const (hp.total _), avg_const (uniform_total hp.pos)])

private theorem reject_bound (hp : p.Valid M d δ μ β) (hβ : 0 ≤ β) :
    pairLaw p.weight (fun a b => if ¬ p.good a b then 1 else 0) ≤ β + 1 / (T : ℝ) := by
  rw [mix_pair, pairLaw]
  refine uniform_le hp.pos fun i => ?_
  calc
    _ ≤ avg (uniform T) (fun j => β + hit i j) := by
      refine avg_mono uniform_nonneg fun j => ?_
      by_cases hij : i = j
      · rw [hit, ite_eq_left hij]
        refine le_trans ?_ (le_add_of_nonneg_left hβ)
        refine avg_support_le (hp.nonneg i) (hp.total i) fun a _ =>
          avg_support_le (hp.nonneg j) (hp.total j) fun b _ => ?_
        split <;> norm_num
      · rw [hit, ite_eq_right hij, add_zero]
        refine Eq.trans_le ?_ (hp.bad i j hij)
        unfold avg loss
        refine sum_congr rfl fun a _ => congrArg (fun z => p.ρ i a * z) ?_
        refine sum_congr rfl fun b _ => ?_
        by_cases h : p.ok i j a b <;> simp [good, h]
    _ = _ := by rw [avg_add, avg_const (uniform_total hp.pos), hit_avg]

private theorem near_bound (hp : p.Valid M d δ μ β) (hμ : 0 ≤ μ)
    (a b : Fin T × A) (i j : Fin T) :
    avg (p.ρ i) (fun c => avg (p.ρ j) (fun e =>
      if Expectation.conflict p.val p.good d a b (i,c) (j,e) then 1 else 0)) ≤
      (2 * (d : ℝ) + 1) * μ := by
  let S := Icc (p.val a + p.val b - d) (p.val a + p.val b + d)
  have hc : S.card ≤ 2*d+1 := by
    unfold S
    rw [Nat.card_Icc]
    omega
  let event := fun (c e : A) (s : ℕ) =>
    if p.ok i j c e ∧ p.v i c + p.v j e = s then (1 : ℝ) else 0
  calc
    _ ≤ avg (p.ρ i) (fun c => avg (p.ρ j) (fun e => ∑ s ∈ S, event c e s)) := by
      refine avg_mono (hp.nonneg i) fun c => avg_mono (hp.nonneg j) fun e => ?_
      have he (s : ℕ) (_ : s ∈ S) : 0 ≤ event c e s := by
        unfold event
        split <;> norm_num
      split
      · next h =>
          have hgood : p.ok i j c e := h.2.1
          have h₁ : p.val a + p.val b < p.v i c + p.v j e + d := h.2.2.1
          have h₂ : p.v i c + p.v j e < p.val a + p.val b + d := h.2.2.2.1
          have hs : p.v i c + p.v j e ∈ S := mem_Icc.mpr (by omega)
          refine le_trans ?_ (single_le_sum he hs)
          simp [event, hgood]
      · exact sum_nonneg he
    _ ≤ ∑ _s ∈ S, μ := by
      simp_rw [avg_sum]
      exact sum_le_sum fun s _ => hp.bound i j s
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hμ

private def repeats (r s i j : Fin T) : ℝ :=
  (hit r i + hit s i) + (hit r j + hit s j)

private theorem repeats_ge_one {r s i j : Fin T}
    (h : ¬(r ≠ i ∧ r ≠ j ∧ s ≠ i ∧ s ≠ j)) : 1 ≤ repeats r s i j := by
  have hh (k : Fin T) : 1 ≤ hit k k := by simp [hit]
  have hp := hit_nonneg r i
  have hq := hit_nonneg r j
  have hu := hit_nonneg s i
  have hv := hit_nonneg s j
  unfold repeats
  push Not at h
  by_cases hri : r = i
  · subst i
    linarith only [hh r, hq, hu, hv]
  by_cases hrj : r = j
  · subst j
    linarith only [hh r, hp, hu, hv]
  by_cases hsi : s = i
  · subst i
    linarith only [hh s, hp, hq, hv]
  have hsj := h hri hrj hsi
  subst j
  linarith only [hh s, hp, hq, hu]

private theorem conditional_bound (hp : p.Valid M d δ μ β) (hμ : 0 ≤ μ)
    (a b : Fin T × A) (ha : 0 < p.weight a) (hb : 0 < p.weight b) (i j : Fin T) :
    avg (p.ρ i) (fun c => avg (p.ρ j) (fun e =>
      if Expectation.conflict p.val p.good d a b (i,c) (j,e) then 1 else 0)) ≤
      repeats a.1 b.1 i j * ((2 * (d : ℝ) + 1) * μ) := by
  by_cases ht : a.1 ≠ i ∧ a.1 ≠ j ∧ b.1 ≠ i ∧ b.1 ≠ j
  · have hT := hp.pos
    have hz : repeats a.1 b.1 i j = 0 := by
      simp [repeats, hit, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2]
    rw [hz, zero_mul]
    refine avg_support_le (hp.nonneg i) (hp.total i) fun c hc =>
      avg_support_le (hp.nonneg j) (hp.total j) fun e he => ?_
    have hwc : 0 < p.weight (i,c) := mul_pos (by positivity) hc
    have hwe : 0 < p.weight (j,e) := mul_pos (by positivity) he
    split
    · next h =>
        exact False.elim (hp.avoid a b (i,c) (j,e) ha hb hwc hwe h
          ⟨hp.disjoint _ _ _ _ h.1, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2,
            hp.disjoint _ _ _ _ h.2.1⟩)
    · exact le_rfl
  · exact (near_bound hp hμ a b i j).trans
      (le_mul_of_one_le_left (by positivity) (repeats_ge_one ht))

private theorem cross_bound (hp : p.Valid M d δ μ β) (hμ : 0 ≤ μ) :
    quadLaw p.weight (fun a b c e =>
      if Expectation.conflict p.val p.good d a b c e then 1 else 0) ≤
      4 * (2 * (d : ℝ) + 1) * μ / T := by
  unfold quadLaw
  refine avg_support_le (weight_nonneg hp) (weight_total hp) fun a ha =>
    avg_support_le (weight_nonneg hp) (weight_total hp) fun b hb => ?_
  rw [mix_pair]
  calc
    _ ≤ pairLaw (uniform T) (fun i j =>
        repeats a.1 b.1 i j * ((2 * (d : ℝ) + 1) * μ)) :=
      avg_mono uniform_nonneg fun i => avg_mono uniform_nonneg fun j =>
        conditional_bound hp hμ a b ha hb i j
    _ = _ := by
      simp only [pairLaw, repeats, avg_mul, avg_add, avg_const (uniform_total hp.pos), hit_avg]
      ring

theorem Valid.model (hp : p.Valid M d δ μ β) (hμ : 0 ≤ μ) (hβ : 0 ≤ β) :
    Expectation.Model M d δ μ (β + 1 / (T : ℝ)) (4 * (2 * (d : ℝ) + 1) * μ / T) := by
  have hw := weight_total hp
  have hn : Nonempty (Fin T × A) := by
    by_contra hempty
    let _ := not_nonempty_iff.mp hempty
    simp at hw
  refine ⟨Fin T × A, inferInstance, ⟨Classical.choice hn⟩, p.weight, p.val, p.good,
    inferInstance, weight_nonneg hp, hw, fun a => hp.small _ _, hp.dpos, ?_, ?_,
    reject_bound hp hβ, cross_bound hp hμ⟩
  · intro t
    rw [mix_avg]
    exact uniform_le hp.pos fun i => hp.atom i t
  · intro s
    rw [mix_pair, pairLaw]
    exact uniform_le hp.pos fun i => uniform_le hp.pos fun j => hp.bound i j s

end Erdos840.Tagged
end

end PartMixture

section PartRowPeak

open Finset Erdos840.Sampling
open scoped Classical
noncomputable section

namespace Erdos840.RowPeak

private theorem read_sum {H J s : ℕ} (hH : 0 < H) (hJ : 0 < J)
    {u v : Fin H} {r t : ℕ}
    (h : s = u.val + (v.val + H * (r + J*t))) :
    v.val = (s - u.val) % H ∧
    r % J = ((s - u.val - v.val) / H) % J ∧
    t = ((s - u.val - v.val) / H - r) / J := by
  rw [h, Nat.add_sub_cancel_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.isLt,
    Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hH, Nat.add_mul_mod_self_left,
    Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hJ]
  exact ⟨rfl,rfl,rfl⟩

private theorem avg_swap {A B : Type} [Fintype A] [Fintype B]
    (α : A → ℝ) (β : B → ℝ) (f : A → B → ℝ) :
    avg α (fun a => avg β (fun b => f a b)) =
      avg β (fun b => avg α (fun a => f a b)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_left_comm _ _ _

variable {T B H : ℕ} {A X : Type} [Fintype A] [Fintype X]
    {m₀ ε : ℝ} {p : Chip T A} (w : Profile B m₀ X)

private def buffer (H : ℕ) (_v : Fin H) : ℝ := 1 / H

private theorem buffer_total (hH : 0 < H) : ∑ v, buffer H v = 1 := by
  have hp : (0:ℝ) < H := by exact_mod_cast hH
  simp [buffer, hp.ne']

private theorem avg_rows (p : Chip T A) (i : Fin T) (f : A × Fin H × X → ℝ) :
    avg ((Tagged.rows p w H).ρ i) f =
      avg (buffer H) (fun u => avg (p.ρ i) (fun a => avg w.μ (fun x => f (a,u,x)))) := by
  rw [avg_swap]
  simp only [avg, Tagged.rows, Fintype.sum_prod_type, buffer, mul_sum, mul_assoc]

private theorem pair_rows (p : Chip T A) (i j : Fin T)
    (f : (A × Fin H × X) → (A × Fin H × X) → ℝ) :
    avg ((Tagged.rows p w H).ρ i) (fun x => avg ((Tagged.rows p w H).ρ j) (f x)) =
      avg (buffer H) (fun u => avg (buffer H) (fun v =>
        avg (p.ρ i) (fun a => avg (p.ρ j) (fun b =>
          avg w.μ (fun x => avg w.μ (fun y => f (a,u,x) (b,v,y))))))) := by
  simp_rw [avg_rows w p, avg_swap w.μ (buffer H), avg_swap (p.ρ i) (buffer H),
    avg_swap w.μ (p.ρ j)]

private def event (p : Chip T A) (i j : Fin T) (s : ℕ) (a b : A × Fin H × X) :=
  if (Tagged.rows p w H).ok i j a b ∧
      (Tagged.rows p w H).v i a + (Tagged.rows p w H).v j b = s then (1:ℝ) else 0

omit [Fintype A] in
private theorem profile_bound (hH : 0 < H) (hJ : 0 < p.J) (i j : Fin T) (s : ℕ)
    (u v : Fin H) (a b : A) :
    avg w.μ (fun x => avg w.μ (fun y => event w p i j s (a,u,x) (b,v,y))) ≤
    (if v.val = (s-u.val) % H then (1:ℝ) else 0) *
    ((if p.ok i j a b ∧ (p.v i a + p.v j b) % p.J =
      ((s - u.val - v.val) / H) % p.J then (1:ℝ) else 0) * m₀) := by
  let t := ((s-u.val-v.val)/H - (p.v i a+p.v j b)) / p.J
  let z := (if v.val = (s-u.val) % H then (1:ℝ) else 0) *
    (if p.ok i j a b ∧ (p.v i a + p.v j b) % p.J =
      ((s - u.val - v.val) / H) % p.J then (1:ℝ) else 0)
  have hz : 0 ≤ z := by unfold z; split_ifs <;> norm_num
  rw [← mul_assoc]
  calc
    _ ≤ avg w.μ (fun x => avg w.μ (fun y =>
        z * (if w.f x + w.f y = t then (1:ℝ) else 0))) := by
      refine avg_mono w.nonneg fun x => avg_mono w.nonneg fun y => ?_
      unfold event
      split
      · rename_i h
        have hm : s = u.val + (v.val + H * (p.v i a + p.v j b + p.J*(w.f x+w.f y))) := by
          rw [← h.2]
          simp only [Tagged.rows]
          ring
        obtain ⟨hv,hr,ht⟩ := read_sum hH hJ (u:=u) (v:=v) hm
        have hok : p.ok i j a b := h.1.2
        have ht' : w.f x + w.f y = t := ht
        simp only [z, ite_eq_left hv, ite_eq_left (And.intro hok hr), ite_eq_left ht', one_mul, le_refl]
      · exact mul_nonneg hz (by split <;> norm_num)
    _ ≤ z * m₀ := by
      simp_rw [avg_const_mul]
      exact mul_le_mul_of_nonneg_left (w.peak t) hz

private theorem chip_bound (hp : p.Valid (Chip.allKeys T) (1+ε) ε)
    (hH : 0 < H) (hm : 0 ≤ m₀) (hε : 0 ≤ ε) (i j : Fin T) (hij : i ≠ j)
    (s : ℕ) (u v : Fin H) :
    avg (p.ρ i) (fun a => avg (p.ρ j) (fun b =>
      avg w.μ (fun x => avg w.μ (fun y => event w p i j s (a,u,x) (b,v,y))))) ≤
    (if v.val = (s-u.val) % H then (1:ℝ) else 0) * (((1+ε) / p.J) * m₀) := by
  refine (avg_mono (hp.nonneg i) (fun a => avg_mono (hp.nonneg j)
    (profile_bound w hH hp.pos i j s u v a))).trans ?_
  simp_rw [avg_const_mul, avg_mul]
  apply mul_le_mul_of_nonneg_left _ (by split <;> norm_num)
  apply mul_le_mul_of_nonneg_right _ hm
  refine (hp.bound i j hij (((s-u.val-v.val)/H) % p.J)).trans ?_
  exact div_le_div_of_nonneg_right (by split <;> linarith) (Nat.cast_nonneg _)

private theorem low_bound (hp : p.Valid (Chip.allKeys T) (1+ε) ε)
    (hH : 0 < H) (hm : 0 ≤ m₀) (hε : 0 ≤ ε) (i j : Fin T) (hij : i ≠ j)
    (s : ℕ) (u : Fin H) :
    avg (buffer H) (fun v => avg (p.ρ i) (fun a => avg (p.ρ j) (fun b =>
      avg w.μ (fun x => avg w.μ (fun y => event w p i j s (a,u,x) (b,v,y)))))) ≤
    (1+ε) * m₀ / ((H*p.J:ℕ):ℝ) := by
  have hbuf (v : Fin H) : 0 ≤ buffer H v := by unfold buffer; positivity
  refine (avg_mono hbuf (chip_bound w hp hH hm hε i j hij s u)).trans (le_of_eq ?_)
  let t : Fin H := ⟨(s-u.val) % H, Nat.mod_lt _ hH⟩
  unfold avg
  rw [sum_eq_single t]
  · simp only [ite_eq_left (show t.val = (s-u.val) % H from rfl)]
    unfold buffer
    rw [Nat.cast_mul]
    ring
  · intro v _ hvt
    simp only [ite_eq_right (show v.val ≠ (s-u.val) % H from fun h => hvt (Fin.ext h)), zero_mul, mul_zero]
  · simp

end Erdos840.RowPeak

namespace Erdos840.Tagged
open Erdos840.RowPeak

theorem rows_peak {T B H : ℕ} {A X : Type} [Fintype A] [Fintype X] {m₀ ε : ℝ}
    {p : Chip T A} (w : Profile B m₀ X) (hp : p.Valid (Chip.allKeys T) (1+ε) ε)
    (hH : 0 < H) (hm : 0 ≤ m₀) (hε : 0 ≤ ε) (i j : Fin T) (s : ℕ) :
    (rows p w H).peak i j s ≤ (1+ε) * m₀ / ((H*p.J:ℕ):ℝ) := by
  by_cases hij : i = j
  · subst j
    simp only [peak, rows, ne_eq, not_true_eq_false, false_and, ite_false,
      mul_zero, sum_const_zero]
    positivity
  change avg ((rows p w H).ρ i) (fun x => avg ((rows p w H).ρ j)
    (event w p i j s x)) ≤ _
  rw [pair_rows w p i j (event w p i j s)]
  have hbuf (v : Fin H) : 0 ≤ buffer H v := by unfold buffer; positivity
  exact (avg_mono hbuf (low_bound w hp hH hm hε i j hij s)).trans
    (avg_const (buffer_total hH) _).le

end Erdos840.Tagged
end

end PartRowPeak

section PartRowValid

open Finset Erdos840.Sampling
open scoped Classical
noncomputable section
namespace Erdos840.Tagged

variable {T B H d : ℕ} {A X : Type} [Fintype A] [Fintype X]
  {ε m₀ : ℝ} {p : Chip T A}

private theorem uniform_mass (hH : 0 < H) : (∑ _ : Fin H, (1:ℝ)/H) = 1 := by
  have h : (0:ℝ) < H := by exact_mod_cast hH
  simp [h.ne']

private theorem row_average (p : Chip T A) (w : Profile B m₀ X)
    (i : Fin T) (f : A × Fin H × X → ℝ) :
    avg ((rows p w H).ρ i) f =
      avg (p.ρ i) (fun a => avg (fun _ : Fin H => (1:ℝ)/H)
        (fun u => avg w.μ (fun x => f (a,u,x)))) := by
  simp only [rows, avg, Fintype.sum_prod_type, mul_sum, mul_assoc]

private theorem chip_marginal (p : Chip T A) (w : Profile B m₀ X)
    (hH : 0 < H) (i : Fin T) (f : A → ℝ) :
    avg ((rows p w H).ρ i) (fun z => f z.1) = avg (p.ρ i) f := by
  rw [row_average]
  simp_rw [avg_const w.total, avg_const (uniform_mass hH)]

private theorem row_nonneg (hp : p.Valid (Chip.allKeys T) (1+ε) ε)
    (w : Profile B m₀ X) (i : Fin T) (z : A × Fin H × X) :
    0 ≤ (rows p w H).ρ i z :=
  mul_nonneg (mul_nonneg (hp.nonneg i z.1) (by positivity)) (w.nonneg z.2.2)

private theorem row_atom (hp : p.Valid (Chip.allKeys T) (1+ε) ε)
    (w : Profile B m₀ X) (hH : 0 < H) (i : Fin T) (t : ℕ) :
    avg ((rows p w H).ρ i) (fun z => if (rows p w H).v i z = t then 1 else 0) ≤
      (1:ℝ)/H := by
  let u₀ : Fin H := ⟨t % H, Nat.mod_lt _ hH⟩
  refine (avg_mono (row_nonneg hp w i) (G := fun z => if z.2.1 = u₀ then 1 else 0)
    ?_).trans ?_
  · intro z
    split
    next he =>
      have hu : z.2.1 = u₀ := by
        apply Fin.ext
        change z.2.1.val = t % H
        rw [← he, show (rows p w H).v i z =
          z.2.1.val + H * (p.J * w.f z.2.2 + p.v i z.1) by dsimp [rows]; ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt z.2.1.isLt]
      simp [hu]
    next => split <;> norm_num
  · have hu : avg (fun _ : Fin H => (1:ℝ)/H)
        (fun u => if u = u₀ then 1 else 0) = (1:ℝ)/H := by simp [avg]
    rw [row_average]
    change avg (p.ρ i) (fun _ => avg (fun _ : Fin H => (1:ℝ)/H)
      (fun u => avg w.μ (fun _ => if u = u₀ then 1 else 0))) ≤ _
    simp only [avg_const w.total, hu, avg_const (hp.total i), le_refl]

private theorem row_loss (p : Chip T A) (w : Profile B m₀ X)
    (hH : 0 < H) (i j : Fin T) (hij : i ≠ j) :
    (rows p w H).loss i j = p.loss i j := by
  have eq (a b : A × Fin H × X) :
      (rows p w H).ok i j a b ↔ p.ok i j a.1 b.1 := and_iff_right hij
  change avg ((rows p w H).ρ i) (fun a => avg ((rows p w H).ρ j)
    (fun b => if (rows p w H).ok i j a b then 0 else 1)) = _
  have inner (a : A) := chip_marginal p w hH j
    (fun b => if p.ok i j a b then (0:ℝ) else 1)
  simp_rw [eq, inner]
  exact chip_marginal p w hH i
    (fun a => avg (p.ρ j) (fun b => if p.ok i j a b then 0 else 1))

private theorem row_small (hp : p.Valid (Chip.allKeys T) (1+ε) ε)
    (w : Profile B m₀ X) (i : Fin T) (a : A × Fin H × X) :
    (rows p w H).v i a < B * (H*p.J) := by
  have h : H*p.v i a.1 + a.2.1.val < H*p.J := by
    calc
      _ < H*p.v i a.1 + H := Nat.add_lt_add_left a.2.1.isLt _
      _ = H*(p.v i a.1+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left H (hp.small i a.1)
  calc
    _ = H*p.J*w.f a.2.2 + (H*p.v i a.1 + a.2.1.val) := Nat.add_assoc _ _ _
    _ < H*p.J*w.f a.2.2 + H*p.J := Nat.add_lt_add_left h _
    _ = (w.f a.2.2+1)*(H*p.J) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (w.small a.2.2)

private theorem chip_positive (hp : p.Valid (Chip.allKeys T) (1+ε) ε)
    (w : Profile B m₀ X) {a : Fin T × A × Fin H × X}
    (ha : 0 < (rows p w H).weight a) : 0 < p.ρ a.1 a.2.1 := by
  rcases (hp.nonneg a.1 a.2.1).eq_or_lt with he | h
  · simp [weight, rows, ← he] at ha
  · exact h

omit [Fintype A] in
private theorem chip_close (p : Chip T A) (w : Profile B m₀ X) (hdH : d ≤ H)
    {a b c e : Fin T × A × Fin H × X}
    (h₁ : (rows p w H).val a + (rows p w H).val b <
       (rows p w H).val c + (rows p w H).val e + d)
    (h₂ : (rows p w H).val c + (rows p w H).val e <
       (rows p w H).val a + (rows p w H).val b + d) :
    p.close a.1 b.1 c.1 e.1 a.2.1 b.2.1 c.2.1 e.2.1 := by
  let q (x : Fin T × A × Fin H × X) := p.J * w.f x.2.2.2 + p.v x.1 x.2.1
  have hval (x : Fin T × A × Fin H × X) :
      (rows p w H).val x = H*q x + x.2.2.1.val := by
    dsimp [val,rows,q]
    ring
  have side (x y z t : Fin T × A × Fin H × X)
      (h : (rows p w H).val x + (rows p w H).val y <
        (rows p w H).val z + (rows p w H).val t + d) : q x + q y ≤ q z + q t + 2 := by
    simp only [hval] at h
    by_contra! he
    have hh := Nat.mul_le_mul_left H (show q z + q t + 3 ≤ q x + q y by omega)
    simp only [mul_add] at hh
    omega
  have hl := side a b c e h₁
  have hr := side c e a b h₂
  refine ⟨((q a + q b : ℕ):ℤ) - ((q c + q e : ℕ):ℤ), by omega, by omega,
    (w.f c.2.2.2:ℤ) + w.f e.2.2.2 - w.f a.2.2.2 - w.f b.2.2.2, ?_⟩
  unfold q
  push_cast
  ring

private theorem row_avoid (hp : p.Valid (Chip.allKeys T) (1+ε) ε)
    (w : Profile B m₀ X) (hdH : d ≤ H) (a b c e : Fin T × A × Fin H × X)
    (ha : 0 < (rows p w H).weight a) (hb : 0 < (rows p w H).weight b)
    (hc : 0 < (rows p w H).weight c) (he : 0 < (rows p w H).weight e)
    (hh : Expectation.conflict (rows p w H).val (rows p w H).good d a b c e) :
    ¬Chip.distinct a.1 b.1 c.1 e.1 := by
  have exclude (x y z t : Fin T × A × Fin H × X)
      (hdist : Chip.distinct x.1 y.1 z.1 t.1)
      (hy : 0 < (rows p w H).weight y) (ht : 0 < (rows p w H).weight t)
      (h₁ : (rows p w H).val x + (rows p w H).val y <
        (rows p w H).val z + (rows p w H).val t + d)
      (h₂ : (rows p w H).val z + (rows p w H).val t <
        (rows p w H).val x + (rows p w H).val y + d) :
      ¬ (rows p w H).good x z := by
    have hkey : Chip.key y.1 t.1 ∈ Chip.allKeys T := by
      have hne := hdist.2.2.2.2.1
      simp only [Chip.key, Chip.allKeys, mem_filter, mem_product, mem_range]
      omega
    exact fun hxz => hp.avoid _ _ _ _ hdist hkey _ _ _ _
      (chip_positive hp w hy) (chip_positive hp w ht) (chip_close p w hdH h₁ h₂) hxz.2
  rintro ⟨ab,ac,ae,bc,be,ce⟩
  obtain ⟨_,_,h₁,h₂,hcross⟩ := hh
  rcases hcross with h|h|h|h
  · exact exclude a b c e ⟨ab,ac,ae,bc,be,ce⟩ hb he h₁ h₂ h
  · exact exclude a b e c ⟨ab,ae,ac,be,bc,ce.symm⟩ hb hc (by omega) (by omega) h
  · exact exclude b a c e ⟨ab.symm,bc,be,ac,ae,ce⟩ ha he (by omega) (by omega) h
  · exact exclude b a e c ⟨ab.symm,be,bc,ae,ac,ce.symm⟩ ha hc (by omega) (by omega) h

theorem rows_valid (hp : p.Valid (Chip.allKeys T) (1+ε) ε)
    (w : Profile B m₀ X) (hT : 0 < T) (hd : 0 < d) (hdH : d ≤ H)
    (hε : 0 ≤ ε) (hm : 0 ≤ m₀) :
    (rows p w H).Valid (B*(H*p.J)) d (1/(H:ℝ)) ((1+ε)*m₀/((H*p.J:ℕ):ℝ)) ε := by
  have hH := hd.trans_le hdH
  refine ⟨hT, hd, row_small hp w, row_nonneg hp w, ?_, row_atom hp w hH,
    rows_peak w hp hH hm hε, ?_, fun _ _ _ _ h => h.1, row_avoid hp w hdH⟩
  · intro i
    simpa only [avg, mul_one, hp.total] using chip_marginal p w hH i (fun _ => 1)
  · intro i j hij
    rw [row_loss p w hH i j hij]
    exact hp.bad i j hij

end Erdos840.Tagged
end

end PartRowValid

section PartLaws

namespace Erdos840.Asymptotic
open Expectation

private theorem model_mono {M d : ℕ} {δ μ β γ δ' μ' β' γ' : ℝ}
    (h : Model M d δ μ β γ)
    (hδ : δ ≤ δ') (hμ : μ ≤ μ') (hβ : β ≤ β') (hγ : γ ≤ γ') :
    Model M d δ' μ' β' γ' := by
  obtain ⟨A,fA,iA,ρ,v,G,dec,hb⟩ := h
  exact ⟨A,fA,iA,ρ,v,G,dec,⟨hb.nonneg, hb.mass, hb.range, hb.positive,
    fun t => (hb.atom t).trans hδ, fun s => (hb.peak s).trans hμ,
    hb.reject.trans hβ, hb.cross.trans hγ⟩⟩

private theorem tag_count {α m : ℝ} (hα : 0 < α) (d : ℕ) :
    ∃ T : ℕ, 0 < T ∧ α/2 + 1/(T:ℝ) ≤ α ∧
      4 * (2 * (d:ℝ) + 1) * ((1+α/2)*m) / T ≤ α := by
  let c := 4 * (2 * (d:ℝ) + 1) * ((1+α/2)*m)
  obtain ⟨T,hT⟩ := exists_nat_gt (max (1/(α/2)) (c/α))
  have ha := (le_max_left _ _).trans_lt hT
  have hc := (le_max_right _ _).trans_lt hT
  have htp : 0 < (T:ℝ) := lt_trans (by positivity) ha
  have h₁ := (div_lt_iff₀ (by positivity : 0 < α/2)).mp ha
  have h₂ := (div_lt_iff₀ hα).mp hc
  have he : 1/(T:ℝ) < α/2 := (div_lt_iff₀ htp).mpr (by rw [mul_comm]; exact h₁)
  exact ⟨T, by exact_mod_cast htp, by linarith only [he],
    ((div_lt_iff₀ htp).mpr (by rw [mul_comm α]; exact h₂)).le⟩

private theorem laws_of_scaled_models {B : ℕ} {m : ℝ} (hm : 0 < m)
    (h : ∀ (T d : ℕ) (ε : ℝ), 0 < T → 0 < d → 0 < ε →
      ∃ J : ℕ, 0 < J ∧ ∀ H ≥ d,
        Model (B*(H*J)) d (1/(H:ℝ)) ((1+ε)*m/((H*J:ℕ):ℝ)) (ε+1/(T:ℝ))
          (4 * (2 * (d:ℝ) + 1) * ((1+ε)*m/((H*J:ℕ):ℝ)) / T)) :
    Laws B m := by
  intro α hα d hd
  have hd' : 0 < d := by omega
  obtain ⟨T,ht,hloss,hcross⟩ := tag_count (m := m) hα d
  obtain ⟨J,hJ,hmodel⟩ := h T d (α/2) ht hd' (by positivity)
  refine ⟨J,Nat.cast_nonneg _,?_⟩
  intro N
  let H := N+d
  have hH : 0 < H := by unfold H; omega
  have hN : N ≤ H := Nat.le_add_right _ _
  refine ⟨H*J,hN.trans (Nat.le_mul_of_pos_right _ hJ),?_⟩
  refine model_mono (hmodel H (Nat.le_add_left _ _)) ?_ ?_ hloss ?_
  · rw [Nat.cast_mul]
    exact le_of_eq (by field_simp)
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hα]) hm.le) (Nat.cast_nonneg _)
  · rw [← mul_div_assoc, div_right_comm]
    exact div_le_div_of_nonneg_right hcross (Nat.cast_nonneg _)

theorem laws_of_available {B : ℕ} {m : ℝ} {X : Type} [Fintype X]
    (w : Profile B m X) (hm : 0 < m)
    (hav : ∀ (T : ℕ) (ε : ℝ), 0 < ε → Chip.Available T ε) : Laws B m := by
  apply laws_of_scaled_models hm
  intro T d ε ht hd hε
  obtain ⟨A,fA,p,hp⟩ := hav T ε hε
  refine ⟨p.J,hp.pos,?_⟩
  intro H hH
  exact (Tagged.rows_valid hp w ht hd hH hε.le hm.le).model (by positivity) hε.le

end Erdos840.Asymptotic

end PartLaws

section PartAsymptoticEstimates

namespace Erdos840.Asymptotic

theorem labels {s t D : ℝ} (hs : 1 ≤ s) (ht : 0 < t) (hD : 1 ≤ D) :
    ∃ N : ℕ, ∀ P : ℕ, N ≤ P → ∃ k : ℕ, 0 < k ∧
      s*P ≤ (k:ℝ)^2 ∧ (k:ℝ)^2 ≤ 4*s*P ∧
      (k:ℝ) ≤ t*(k:ℝ)^2 ∧ D*k ≤ t*P := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (4*s*D^2/t^2))
  refine ⟨N, fun P hP => ?_⟩
  have hP' := hN.trans_le (Nat.cast_le.mpr hP)
  have hP1 : 1 ≤ (P:ℝ) := (le_max_left _ _).trans hP'.le
  have hp : 0 < (P:ℝ) := zero_lt_one.trans_le hP1
  have hbd : 4*s*D^2 ≤ (P:ℝ)*t^2 :=
    (div_le_iff₀ (by positivity : 0 < t^2)).mp ((le_max_right _ _).trans hP'.le)
  let x := Real.sqrt (s*P)
  let k := ⌈x⌉₊
  have hx : 1 ≤ x := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hs hP1)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hx2 : x^2 = s*P := Real.sq_sqrt (by positivity)
  have hk : x ≤ (k:ℝ) := Nat.le_ceil x
  have hk0 : 0 < k := by exact_mod_cast hx0.trans_le hk
  have hk' : (k:ℝ) ≤ 2*x := (Nat.ceil_lt_add_one hx0.le).le.trans (by linarith only [hx])
  have hlow : s*P ≤ (k:ℝ)^2 := by
    rw [← hx2]
    gcongr
  have hhigh : (k:ℝ)^2 ≤ 4*s*P := by
    calc
      _ ≤ (2*x)^2 := by gcongr
      _ = 4*(s*P) := by rw [← hx2]; ring
      _ = _ := by ring
  have hsmall : D*k ≤ t*P := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    calc
      _ = D^2*(k:ℝ)^2 := mul_pow _ _ _
      _ ≤ D^2*(4*s*P) := by gcongr
      _ = 4*s*D^2*P := by ring
      _ ≤ (P:ℝ)*t^2*P := by gcongr
      _ = _ := by ring
  refine ⟨k,hk0,hlow,hhigh,?_,hsmall⟩
  calc
    (k:ℝ) ≤ D*k := le_mul_of_one_le_left (Nat.cast_nonneg _) hD
    _ ≤ t*P := hsmall
    _ ≤ t*(k:ℝ)^2 := mul_le_mul_of_nonneg_left
      ((le_mul_of_one_le_left hp.le hs).trans hlow) ht.le

theorem choose_le (k : ℕ) : (k.choose 2 : ℝ) ≤ (k:ℝ)^2/2 := by
  rw [Nat.cast_choose_two]
  linarith only [Nat.cast_nonneg (α := ℝ) k]

theorem capacity {s t m α : ℝ} {B P k : ℕ}
    (hP : 0 < P) (hk : 0 < k) (hm : 0 < m) (ht : 0 < t)
    (ha : 0 < α) (ha' : α ≤ t/2) (hs : 4 ≤ t*m*s)
    (hscale : s*P ≤ (k:ℝ)^2) :
    ∃ h : ℕ, 0 < h ∧
      (k.choose 2 : ℝ)*((1+α)*m/P) ≤ h ∧
      ((B:ℝ)*m/2)*(k:ℝ)^2 ≤ ((B*P:ℕ):ℝ)*h ∧
      ((B*P:ℕ):ℝ)*h ≤ (1+t)*((B:ℝ)*m/2)*(k:ℝ)^2 := by
  let x := (k:ℝ)^2/2*((1+α)*m/P)
  have hx : 0 < x := by unfold x; positivity
  have hle : x ≤ (⌈x⌉₊:ℝ) := Nat.le_ceil x
  have hpos : 0 < ⌈x⌉₊ := by exact_mod_cast hx.trans_le hle
  have hcast : 0 < (P:ℝ) := by exact_mod_cast hP
  have heq : (B:ℝ)*P*x = (1+α)*((B:ℝ)*m/2)*(k:ℝ)^2 := by
    unfold x
    field_simp
  have herr : (B:ℝ)*P ≤ t/2*((B:ℝ)*m/2)*(k:ℝ)^2 := by
    calc
      _ = (B:ℝ)/4*4*P := by ring
      _ ≤ (B:ℝ)/4*(t*m*s)*P := by gcongr
      _ = t/2*((B:ℝ)*m/2)*(s*P) := by ring
      _ ≤ _ := by gcongr
  refine ⟨⌈x⌉₊, hpos, (mul_le_mul_of_nonneg_right (choose_le k)
    (by positivity : 0 ≤ (1+α)*m/P)).trans hle, ?_, ?_⟩
  · rw [Nat.cast_mul]
    calc
      _ = 1*((B:ℝ)*m/2)*(k:ℝ)^2 := by ring
      _ ≤ (1+α)*((B:ℝ)*m/2)*(k:ℝ)^2 := by gcongr; linarith only [ha]
      _ = (B:ℝ)*P*x := heq.symm
      _ ≤ _ := by gcongr
  · rw [Nat.cast_mul]
    calc
      _ ≤ (B:ℝ)*P*(x+1) :=
        mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hx.le).le (by positivity)
      _ = (1+α)*((B:ℝ)*m/2)*(k:ℝ)^2 + (B:ℝ)*P := by
        rw [mul_add,heq,mul_one]
      _ ≤ (1+t/2)*((B:ℝ)*m/2)*(k:ℝ)^2 + t/2*((B:ℝ)*m/2)*(k:ℝ)^2 := by
        exact add_le_add (by gcongr) herr
      _ = _ := by ring

theorem retained {k v e q r t δ : ℝ}
    (hk : 0 < k) (hv : 0 ≤ v) (hr : 0 < r)
    (ht : 0 < t) (ht1 : 11*t < 1) (htδ : 11*t < δ) (htr : 11*t < δ*r)
    (hk' : k ≤ t*k^2) (hq : r*k^2 ≤ q) (hq' : q ≤ (1+t)*r*k^2)
    (hv' : v ≤ k) (hloss : k*(k-v) ≤ 5*t*k^2)
    (he : (k^2-k)/2 ≤ e + 5*t*k^2) :
    0 < v ∧ |v^2/q - 1/r| < δ ∧ (1-δ)*v^2 ≤ 2*e := by
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hv2 : v^2 ≤ k^2 := by gcongr
  have hv2' : (1-10*t)*k^2 ≤ v^2 := by linarith only [hloss,sq_nonneg (v-k)]
  have hpos : 0 < v := by
    have hh : 0 < (1-10*t)*k^2 := mul_pos (by linarith only [ht,ht1]) (by positivity)
    by_contra! h
    rw [le_antisymm h hv] at hv2'
    linarith only [hh,hv2']
  refine ⟨hpos, ?_, ?_⟩
  · have hδ : 0 < δ := lt_trans (by positivity) htδ
    have hub : v^2/q ≤ 1/r := by
      rw [div_le_div_iff₀ hq0 hr, one_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_left hv2 hr.le).trans hq
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hub),
      div_sub_div _ _ hr.ne' hq0.ne', div_lt_iff₀ (by positivity : 0 < r*q)]
    calc
      _ ≤ 11*t*(r*k^2) := by linarith only [hq',mul_le_mul_of_nonneg_left hv2' hr.le]
      _ < δ*r*(r*k^2) := mul_lt_mul_of_pos_right htr (by positivity)
      _ ≤ δ*r*q := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ (1-11*t)*v^2 := by gcongr
      _ ≤ (1-11*t)*k^2 := mul_le_mul_of_nonneg_left hv2 (by linarith only [ht1])
      _ ≤ _ := by linarith only [hk',he]

open Erdos840.Expectation

theorem budget_le {k M d : ℕ} {δ μ β γ t : ℝ}
    (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (ht : 0 < t) (ht1 : t ≤ 1)
    (hsep : (2*(d:ℝ)+1)*k*δ ≤ t) (hbad : β ≤ t)
    (hboundary : (2*(M:ℝ)/d+1)*μ ≤ t) (hcross : (k:ℝ)^2*γ ≤ t)
    (hvar : 5*(M:ℝ) ≤ t^2*(k:ℝ)^2) :
    budget k M d δ μ β γ ≤ 5*t*(k:ℝ)^2 := by
  let N := (k.choose 2:ℝ)
  have hN : N ≤ (k:ℝ)^2/2 := choose_le k
  have hN' : N ≤ (k:ℝ)^2 := hN.trans (by linarith only [sq_nonneg (k:ℝ)])
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hkδ : (k:ℝ)*δ ≤ 1 := by
    calc
      _ ≤ (2*(d:ℝ)+1)*((k:ℝ)*δ) :=
        le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (by positivity))
      _ ≤ t := by rw [← mul_assoc]; exact hsep
      _ ≤ 1 := ht1
  have h₁ : 2*(k:ℝ)*N*(2*d+1)*δ ≤ (k:ℝ)^2*t := by
    calc
      _ ≤ 2*(k:ℝ)*((k:ℝ)^2/2)*(2*d+1)*δ := by gcongr
      _ = (k:ℝ)^2*((2*(d:ℝ)+1)*k*δ) := by ring
      _ ≤ _ := by gcongr
  have h₂ : N*β ≤ (k:ℝ)^2*t := mul_le_mul hN' hbad hβ (sq_nonneg _)
  have h₃ : N*(2*(2*(M:ℝ)/d+1))*μ ≤ (k:ℝ)^2*t := by
    calc
      _ ≤ (k:ℝ)^2/2*(2*(2*(M:ℝ)/d+1))*μ := by gcongr
      _ = (k:ℝ)^2*((2*(M:ℝ)/d+1)*μ) := by ring
      _ ≤ _ := by gcongr
  have h₄ : N^2*γ ≤ (k:ℝ)^2*t := by
    calc
      _ ≤ ((k:ℝ)^2)^2*γ := by gcongr
      _ = (k:ℝ)^2*((k:ℝ)^2*γ) := by ring
      _ ≤ _ := by gcongr
  have h₅ : Real.sqrt (2*M*N*(1+4*k*δ)) ≤ (k:ℝ)^2*t := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsmall : 1 + 4*(k:ℝ)*δ ≤ 5 := by linarith only [hkδ]
    calc
      _ ≤ 2*(M:ℝ)*((k:ℝ)^2/2)*5 := by gcongr
      _ = 5*(M:ℝ)*(k:ℝ)^2 := by ring
      _ ≤ t^2*(k:ℝ)^2*(k:ℝ)^2 := by gcongr
      _ = _ := by ring
  unfold budget
  dsimp only
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem loss_bound {B P d k : ℕ} {C m s t α : ℝ}
    (hd : 0 < d) (hP : d ≤ P) (hm : 0 < m) (hC : 0 ≤ C)
    (ht : 0 < t) (ht1 : t ≤ 1) (ha : 0 < α) (ha' : α ≤ t/2)
    (hbnd : (2*(B:ℝ)+1)*(2*m) ≤ t*d)
    (hsv : 5*(B:ℝ) ≤ t^2*s) (hsa : 4*s*α ≤ t)
    (hk : s*P ≤ (k:ℝ)^2) (hk' : (k:ℝ)^2 ≤ 4*s*P)
    (hsmall : ((2*(d:ℝ)+1)*(C+1))*k ≤ t*P) :
    budget k (B*P) d (C/P) ((1+α)*m/P) α (α/P) ≤ 5*t*(k:ℝ)^2 := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hp' : 0 < (P:ℝ) := by exact_mod_cast hd.trans_le hP
  refine budget_le (by positivity) (by positivity) ha.le (by positivity) ht ht1 ?_
    (by linarith only [ha',ht]) ?_ ?_ ?_
  · rw [← mul_div_assoc, div_le_iff₀ hp']
    calc
      _ = ((2*(d:ℝ)+1)*C)*k := by ring
      _ ≤ ((2*(d:ℝ)+1)*(C+1))*k := by gcongr; linarith
      _ ≤ _ := hsmall
  · rw [Nat.cast_mul]
    have ha'' : 1+α ≤ 2 := by linarith only [ha',ht1]
    have hdp : (d:ℝ)/P ≤ 1 := (div_le_one hp').mpr (by exact_mod_cast hP)
    calc
      _ = (2*(B:ℝ)+(d:ℝ)/P)*((1+α)*m)/d := by field_simp
      _ ≤ (2*(B:ℝ)+1)*(2*m)/d := by gcongr
      _ ≤ _ := (div_le_iff₀ hd').mpr hbnd
  · rw [← mul_div_assoc, div_le_iff₀ hp']
    calc
      _ ≤ 4*s*P*α := by gcongr
      _ = 4*s*α*P := by ring
      _ ≤ _ := by gcongr
  · rw [Nat.cast_mul, ← mul_assoc]
    calc
      _ ≤ t^2*s*P := by gcongr
      _ = t^2*(s*P) := by ring
      _ ≤ _ := by gcongr

end Erdos840.Asymptotic

end PartAsymptoticEstimates

section PartGraphApprox

namespace Erdos840

def GraphApprox (r : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ (ι V E : Type) (_ : Fintype ι) (fV : Fintype V) (fE : Fintype E)
      (p : Graph.Data ι V E) (M h : ℕ),
      0 < M ∧ 0 < h ∧ 0 < @Fintype.card V fV ∧ p.Valid M h ∧
      |(@Fintype.card V fV : ℝ)^2 / ((M : ℝ) * h) - r| < δ ∧
      (1-δ) * (@Fintype.card V fV : ℝ)^2 ≤ 2 * (@Fintype.card E fE : ℝ)

end Erdos840

end PartGraphApprox

section PartGraphSelect

open Finset
noncomputable section
namespace Erdos840.Graph.Selection

abbrev Pair := ℕ × ℕ

def number (S : Finset Pair) (e : Pair) : ℕ :=
  if he : e ∈ S then (S.equivFin ⟨e,he⟩).val else 0

theorem number_lt {S : Finset Pair} {e : Pair} (he : e ∈ S) : number S e < S.card := by
  rw [number, dite_eq_left he]
  exact Fin.isLt _

theorem number_inj {S : Finset Pair} {e f : Pair} (he : e ∈ S) (hf : f ∈ S)
    (heq : number S e = number S f) : e = f := by
  rw [number, dite_eq_left he, number, dite_eq_left hf] at heq
  exact congrArg Subtype.val (S.equivFin.injective (Fin.ext heq))

theorem high_number (S : Finset Pair) (h : ℕ) :
    (S.filter fun e => h ≤ number S e).card ≤ S.card - h := by
  refine (card_le_card_of_injOn (t := range (S.card - h))
    (fun e => number S e - h) ?_ ?_).trans (card_range _).le
  · intro e he
    obtain ⟨he,hh⟩ := mem_filter.mp he
    apply mem_range.mpr
    change number S e - h < S.card - h
    have := number_lt he
    omega
  · intro e he f hf heq
    obtain ⟨he,he'⟩ := mem_filter.mp he
    obtain ⟨hf,hf'⟩ := mem_filter.mp hf
    apply number_inj he hf
    change number S e - h = number S f - h at heq
    omega

variable (k M h d : ℕ) (x : ℕ → ℕ) (good : ℕ → ℕ → Prop)
  [DecidableRel good] (blocked : Finset (Pair × Pair))

def erased := (closePairs k d x).image Prod.fst

def vertices := range k \ erased k d x

def incident := (erased k d x ×ˢ range k) ∪ (range k ×ˢ erased k d x)

def overflow := (range (2*M)).biUnion fun s =>
  (fiber k x good s).filter fun e => h ≤ number (fiber k x good s) e

def losses := incident k d x ∪ rejected k good ∪ boundary k d x good ∪
  blocked.image Prod.fst ∪ overflow k M h x good

def retained := pairs k \ losses k M h d x good blocked

theorem vertex_count : (vertices k d x).card ≤ k ∧
    k ≤ (vertices k d x).card + (closePairs k d x).card := by
  constructor
  · exact (card_le_card (sdiff_subset : range k \ erased k d x ⊆ range k)).trans
      (card_range k).le
  · calc
      k = (range k).card := (card_range k).symm
      _ ≤ (vertices k d x).card + (erased k d x).card := card_le_card_sdiff_add_card
      _ ≤ _ := Nat.add_le_add_left card_image_le _

theorem incident_count :
    (incident k d x).card ≤ 2 * k * (closePairs k d x).card := by
  have he : (erased k d x).card ≤ (closePairs k d x).card := card_image_le
  unfold incident
  refine (card_union_le _ _).trans ?_
  rw [card_product, card_product, card_range, mul_comm (erased k d x).card,
    ← two_mul, ← mul_assoc]
  exact Nat.mul_le_mul_left _ he

theorem overflow_count :
    (overflow k M h x good).card ≤ excess k M h x good :=
  card_biUnion_le.trans (sum_le_sum fun s _ => high_number (fiber k x good s) h)

theorem edge_count : k.choose 2 ≤ (retained k M h d x good blocked).card +
    (2*k*(closePairs k d x).card + (rejected k good).card +
      (boundary k d x good).card + blocked.card + excess k M h x good) := by
  rw [← card_pairs]
  refine (card_le_card_sdiff_add_card (t := losses k M h d x good blocked)).trans
    (Nat.add_le_add_left ?_ _)
  unfold losses
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (overflow_count k M h x good))
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ card_image_le)
  refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  exact (card_union_le _ _).trans (Nat.add_le_add_right (incident_count k d x) _)

def total (e : Pair) : ℕ := x e.1 + x e.2

def rank (e : Pair) := number (fiber k x good (total x e)) e

structure Kept (e : Pair) : Prop where
  pair : e ∈ pairs k
  first : e.1 ∈ vertices k d x
  second : e.2 ∈ vertices k d x
  accepted : good e.1 e.2
  interior : 0 < total x e % d ∧ total x e % d + 1 < d
  free : ∀ f, (e,f) ∉ blocked
  low : rank k x good e < h

variable {k M h d x good blocked} {e f : Pair}

theorem kept (hd : 0 < d) (hx : ∀ i < k, x i < M)
    (he : e ∈ retained k M h d x good blocked) :
    Kept k h d x good blocked e := by
  obtain ⟨hp,hl⟩ := mem_sdiff.mp he
  simp only [losses, mem_union, not_or] at hl
  obtain ⟨⟨⟨⟨hi,hr⟩,hb⟩,hc⟩,ho⟩ := hl
  have hp' := mem_pairs.mp hp
  have ha := hp'.1.trans hp'.2
  have hg : good e.1 e.2 := by
    by_contra hn
    exact hr (mem_filter.mpr ⟨hp,hn⟩)
  refine ⟨hp, mem_sdiff.mpr ⟨mem_range.mpr ha, ?_⟩,
    mem_sdiff.mpr ⟨mem_range.mpr hp'.2, ?_⟩, hg, ?_, ?_, ?_⟩
  · exact fun h => hi (mem_union.mpr (.inl (mem_product.mpr ⟨h, mem_range.mpr hp'.2⟩)))
  · exact fun h => hi (mem_union.mpr (.inr (mem_product.mpr ⟨mem_range.mpr ha,h⟩)))
  · have hn : ¬(total x e % d = 0 ∨ total x e % d + 1 = d) :=
      fun h => hb (mem_filter.mpr ⟨hp,hg,h⟩)
    have ht := Nat.mod_lt (total x e) hd
    omega
  · intro f hf
    exact hc (mem_image.mpr ⟨(e,f),hf,rfl⟩)
  · by_contra! hn
    have hrange : total x e ∈ range (2*M) := by
      apply mem_range.mpr
      unfold total
      have := hx _ ha
      have := hx _ hp'.2
      omega
    exact ho (mem_biUnion.mpr ⟨total x e,hrange,
      mem_filter.mpr ⟨mem_filter.mpr ⟨hp,hg,rfl⟩,hn⟩⟩)

theorem Kept.distinct (he : Kept k h d x good blocked e)
    (hf : Kept k h d x good blocked f) (hs : total x e = total x f)
    (hr : rank k x good e = rank k x good f) : e = f := by
  unfold rank at hr
  rw [hs] at hr
  exact number_inj (S := fiber k x good (total x f))
    (mem_filter.mpr ⟨he.pair,he.accepted,hs⟩)
    (mem_filter.mpr ⟨hf.pair,hf.accepted,rfl⟩) hr

end Erdos840.Graph.Selection
end

end PartGraphSelect

section PartGraphExtract

open Finset
noncomputable section
namespace Erdos840.Graph
namespace Selection

variable {k M h d : ℕ} {x : ℕ → ℕ} {good : ℕ → ℕ → Prop}
  [DecidableRel good] {blocked : Finset (Pair × Pair)} {e f g : Pair}

theorem separated {i j : ℕ} (hi : i ∈ vertices k d x) (hj : j ∈ vertices k d x)
    (hij : x i ≤ x j + d) (hji : x j ≤ x i + d) : i = j := by
  obtain ⟨hki,hni⟩ := mem_sdiff.mp hi
  obtain ⟨hkj,hnj⟩ := mem_sdiff.mp hj
  rcases lt_trichotomy i j with lt|eq|gt
  · exfalso
    exact hni (mem_image.mpr ⟨(i,j),mem_filter.mpr
      ⟨mem_pairs.mpr ⟨lt,mem_range.mp hkj⟩,hij,hji⟩,rfl⟩)
  · exact eq
  · exfalso
    exact hnj (mem_image.mpr ⟨(j,i),mem_filter.mpr
      ⟨mem_pairs.mpr ⟨gt,mem_range.mp hki⟩,hji,hij⟩,rfl⟩)

theorem near {a b : ℕ} (hd : 0 < d) (hs : a/d = b/d) : a < b + d := by
  have ha := Nat.div_add_mod a d
  rw [hs] at ha
  have hb := Nat.div_add_mod b d
  have hm := Nat.mod_lt a hd
  omega

theorem same_block {a b : ℕ} (hi : 0 < a % d ∧ a % d + 1 < d)
    (h₁ : -1 ≤ (a : ℤ) - b) (h₂ : (a : ℤ) - b ≤ 1) : a/d = b/d := by
  have ha := Nat.div_add_mod a d
  symm
  apply Nat.div_eq_of_lt_le
  · rw [mul_comm]
    omega
  · rw [add_mul, one_mul, mul_comm (a/d)]
    omega

theorem Kept.matching (he : Kept k h d x good blocked e)
    (hf : Kept k h d x good blocked f) (hd : 0 < d)
    (hs : total x e / d = total x f / d) {v : ℕ} (hve : v = e.1 ∨ v = e.2)
    (hvf : v = f.1 ∨ v = f.2) : e = f := by
  have h₁ := near hd hs
  have h₂ := near hd hs.symm
  unfold total at h₁ h₂
  have he' := (mem_pairs.mp he.pair).1
  have hf' := (mem_pairs.mp hf.pair).1
  rcases hve with rfl|rfl <;> rcases hvf with eq|eq <;> rw [eq] at h₁ h₂
  · exact Prod.ext eq (separated he.second hf.second (by omega) (by omega))
  · have := separated he.second hf.first (by omega) (by omega)
    omega
  · have := separated he.first hf.second (by omega) (by omega)
    omega
  · exact Prod.ext (separated he.first hf.first (by omega) (by omega)) eq

theorem Kept.induced (he : Kept k h d x good blocked e)
    (hf : Kept k h d x good blocked f) (hg : Kept k h d x good blocked g)
    (hd : 0 < d) (hc : Covers k d x good blocked)
    (hs : total x f / d = total x g / d)
    (hl : e.1 = f.1 ∨ e.1 = f.2) (hr : e.2 = g.1 ∨ e.2 = g.2) : e = f := by
  by_cases hfg : f = g
  · subst g
    have := (mem_pairs.mp he.pair).1
    have := (mem_pairs.mp hf.pair).1
    exact Prod.ext (by omega) (by omega)
  exfalso
  apply hf.free g
  exact hc f hf.pair g hg.pair
    (fun q => hfg (hf.matching hg hd hs (.inl rfl) (.inl q)))
    (fun q => hfg (hf.matching hg hd hs (.inl rfl) (.inr q)))
    (fun q => hfg (hf.matching hg hd hs (.inr rfl) (.inl q)))
    (fun q => hfg (hf.matching hg hd hs (.inr rfl) (.inr q)))
    hf.accepted hg.accepted (near hd hs) (near hd hs.symm) e.1 e.2 hl hr he.accepted

def occupied (k M h d : ℕ) (x : ℕ → ℕ) (good : ℕ → ℕ → Prop)
    [DecidableRel good] (blocked : Finset (Pair × Pair)) :=
  (retained k M h d x good blocked).image fun e => total x e / d

def pack (h : ℕ) (good : ℕ → ℕ → Prop) [DecidableRel good] (blocked : Finset (Pair × Pair))
    (hd : 0 < d) (hx : ∀ i < k, x i < M) :
    Data (occupied k M h d x good blocked) (vertices k d x) (retained k M h d x good blocked) where
  row i := x i.val
  left e := ⟨e.val.1,(kept hd hx e.property).first⟩
  right e := ⟨e.val.2,(kept hd hx e.property).second⟩
  slot e := ⟨total x e.val / d,mem_image_of_mem _ e.property⟩
  rank e := rank k x good e.val

theorem valid (hd : 0 < d) (hx : ∀ i < k, x i < M) (hc : Covers k d x good blocked) :
    (pack h good blocked hd hx).Valid M h := by
  constructor
  · intro i j hij
    change (x i.val : ℤ) = x j.val at hij
    apply Subtype.ext
    exact separated i.property j.property (by omega) (by omega)
  · intro i
    have := hx i.val (mem_range.mp (mem_sdiff.mp i.property).1)
    change 0 ≤ (x i.val : ℤ) ∧ (x i.val : ℤ) < M
    omega
  · intro e he
    have := (mem_pairs.mp (kept hd hx e.property).pair).1.ne
    exact this (congrArg Subtype.val he)
  · intro e f h₁ h₂
    apply Subtype.ext
    exact same_block (kept hd hx e.property).interior h₁ h₂
  · intro e f hs hr
    apply Subtype.ext
    change (total x e.val : ℤ) = total x f.val at hs
    change (rank k x good e.val : ℤ) = rank k x good f.val at hr
    exact (kept hd hx e.property).distinct (kept hd hx f.property)
      (Int.ofNat_injective hs) (Int.ofNat_injective hr)
  · intro e
    have := (kept hd hx e.property).low
    change 0 ≤ (rank k x good e.val : ℤ) ∧ (rank k x good e.val : ℤ) < h
    omega
  · intro e f v hs he hf
    apply Subtype.ext
    refine (kept hd hx e.property).matching (kept hd hx f.property) hd
      (congrArg Subtype.val hs) (v := v.val) ?_ ?_
    · exact he.imp (congrArg Subtype.val) (congrArg Subtype.val)
    · exact hf.imp (congrArg Subtype.val) (congrArg Subtype.val)
  · intro e f g hs hl hr
    apply Subtype.ext
    refine (kept hd hx e.property).induced (kept hd hx f.property) (kept hd hx g.property)
      hd hc (congrArg Subtype.val hs) ?_ ?_
    · exact hl.imp (congrArg Subtype.val) (congrArg Subtype.val)
    · exact hr.imp (congrArg Subtype.val) (congrArg Subtype.val)

theorem blocks (hd : 0 < d) (hx : ∀ i < k, x i < M) :
    (pack h good blocked hd hx).Blocks d := by
  refine ⟨hd, ?_, ?_, ?_⟩
  · intro s
    obtain ⟨e,he,hs⟩ := mem_image.mp s.property
    exact ⟨⟨e,he⟩,Subtype.ext hs⟩
  · intro e f
    change _ ↔ (↑(total x e.val / d) : ℤ) = ↑(total x f.val / d)
    constructor
    · intro h
      exact congrArg (fun n : ℕ => (n : ℤ)) (congrArg Subtype.val h)
    · exact fun h => Subtype.ext (Int.ofNat_injective h)
  · intro e
    change 0 < (↑(total x e.val % d) : ℤ) ∧ (↑(total x e.val % d) : ℤ) + 1 < d
    have := (kept hd hx e.property).interior
    omega

end Selection

open Selection
variable {k M h d : ℕ} {x : ℕ → ℕ} {good : ℕ → ℕ → Prop}
  [DecidableRel good] {blocked : Finset ((ℕ × ℕ) × (ℕ × ℕ))}

theorem extract (hd : 0 < d) (hx : ∀ i < k, x i < M)
    (hc : Covers k d x good blocked) :
    ∃ (ι V E : Type) (_ : Fintype ι) (fV : Fintype V) (fE : Fintype E) (p : Data ι V E),
      p.Valid M h ∧ p.Blocks d ∧ @Fintype.card V fV ≤ k ∧
      k ≤ @Fintype.card V fV + (closePairs k d x).card ∧
      k.choose 2 ≤ @Fintype.card E fE +
        (2*k*(closePairs k d x).card + (rejected k good).card +
          (boundary k d x good).card + blocked.card + excess k M h x good) := by
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance,
    pack h good blocked hd hx, valid hd hx hc, blocks hd hx, ?_⟩
  simp only [Fintype.card_coe]
  exact ⟨(vertex_count k d x).1, (vertex_count k d x).2, edge_count k M h d x good blocked⟩

theorem extractReal (hd : 0 < d) (hx : ∀ i < k, x i < M)
    (hc : Covers k d x good blocked) :
    ∃ (ι V E : Type) (_ : Fintype ι) (fV : Fintype V) (fE : Fintype E) (p : Data ι V E),
      p.Valid M h ∧ p.Blocks d ∧ @Fintype.card V fV ≤ k ∧
      k ≤ @Fintype.card V fV + (closePairs k d x).card ∧
      (k.choose 2 : ℝ) ≤ @Fintype.card E fE + cost k M h d x good blocked := by
  obtain ⟨ι,V,E,fι,fV,fE,p,hp,hb,hv,hv',he⟩ := extract (h := h) hd hx hc
  refine ⟨ι,V,E,fι,fV,fE,p,hp,hb,hv,hv',?_⟩
  rw [cost, ← cast_excess]
  exact_mod_cast he

end Erdos840.Graph
end

end PartGraphExtract
