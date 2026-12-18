import Conjectures.Erdos.P840.Sampling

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

section PartSampling

open Finset
noncomputable section
namespace Erdos840.Sampling

variable {Ω A : Type*} [Fintype Ω] [Fintype A]

def cov (ρ : Ω → ℝ) (F G : Ω → ℝ) : ℝ :=
  avg ρ (fun ω => F ω * G ω) - avg ρ F * avg ρ G

theorem variance_expansion {I : Type*} (E : Finset I) {ρ : Ω → ℝ} (h1 : ∑ ω, ρ ω = 1)
    (F : Ω → I → ℝ) :
    avg ρ (fun ω => ((∑ e ∈ E, F ω e) - avg ρ (fun a => ∑ e ∈ E, F a e)) ^ 2) =
    ∑ e ∈ E, ∑ f ∈ E, cov ρ (fun ω => F ω e) (fun ω => F ω f) := by
  let X := fun ω => ∑ e ∈ E, F ω e
  have he : avg ρ (fun ω => (X ω - avg ρ X)^2) =
      avg ρ (fun ω => X ω * X ω) - avg ρ X * avg ρ X := by
    simp only [sub_sq]
    simp only [sq, avg_add, avg_sub, avg_mul, avg_const_mul, avg_const h1]
    ring
  rw [show avg ρ (fun ω => ((∑ e ∈ E, F ω e) - avg ρ (fun a => ∑ e ∈ E, F a e)) ^ 2) =
      avg ρ (fun ω => X ω * X ω) - avg ρ X * avg ρ X from he]
  unfold X cov
  simp only [avg_sum, mul_sum, sum_mul, sum_sub_distrib]
  exact congrArg₂ (· - ·) sum_comm sum_comm

theorem l1_le_sqrt {I : Type*} (S : Finset I) {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω)
    (h1 : ∑ ω, ρ ω = 1) (F : Ω → I → ℝ) :
    avg ρ (fun ω => ∑ s ∈ S, |F ω s|) ≤
      Real.sqrt ((S.card:ℝ) * ∑ s ∈ S, avg ρ (fun ω => (F ω s)^2)) := by
  have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul ((univ : Finset Ω) ×ˢ S)
    (r := fun p => ρ p.1 * |F p.1 p.2|) (f := fun p => ρ p.1)
    (g := fun p => ρ p.1 * (F p.1 p.2)^2)
    (fun p _ => hρ p.1) (fun p _ => mul_nonneg (hρ p.1) (sq_nonneg _))
    (fun p _ => by rw [mul_pow, sq_abs]; exact le_of_eq (by ring))
  simp only [sum_product, sum_const, nsmul_eq_mul, ← mul_sum, h1, mul_one] at hc
  rw [← avg_sum]
  exact Real.le_sqrt_of_sq_le hc

theorem avg_excess_le {I : Type*} (S : Finset I) {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω)
    (h1 : ∑ ω, ρ ω = 1) (X : Ω → I → ℝ) {h V : ℝ}
    (hmean : ∀ s ∈ S, avg ρ (fun ω => X ω s) ≤ h)
    (hvar : (∑ s ∈ S, avg ρ (fun ω => (X ω s - avg ρ (fun a => X a s))^2)) ≤ V) :
    avg ρ (fun ω => ∑ s ∈ S, max (X ω s - h) 0) ≤ Real.sqrt ((S.card:ℝ) * V) := by
  refine le_trans ?_ ((l1_le_sqrt S hρ h1 (fun ω s => X ω s - avg ρ (fun a => X a s))).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg _))))
  refine avg_mono hρ fun ω => sum_le_sum fun s hs => max_le ?_ (abs_nonneg _)
  exact (sub_le_sub_left (hmean s hs) _).trans (le_abs_self _)

variable [Inhabited A] {k M d : ℕ} {ρ : A → ℝ} {E : Finset (ℕ × ℕ)}
    {v : A → ℕ} {Good : A → A → Prop} [DecidableRel Good] {δ μ h : ℝ}

theorem avg_edge_filter (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < k) (h1 : ∑ a, ρ a = 1)
    (P : A → A → Prop) [DecidableRel P] :
    avg (iid k ρ) (fun ω => ((E.filter fun e => P (get ω e.1) (get ω e.2)).card : ℝ)) =
    (E.card:ℝ) * pairLaw ρ (fun a b => if P a b then 1 else 0) := by
  have hc (ω : Fin k → A) : ((E.filter fun e => P (get ω e.1) (get ω e.2)).card : ℝ) =
      ∑ e ∈ E, if P (get ω e.1) (get ω e.2) then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [hc]
  rw [avg_sum]
  refine (sum_congr rfl (g := fun _ => pairLaw ρ (fun a b => if P a b then 1 else 0)) ?_).trans
    (by simp)
  intro e he
  obtain ⟨he₁,he₂⟩ := hE e he
  exact iid_pair h1 (he₁.trans he₂) he₂ he₁.ne (fun a b => if P a b then 1 else 0)

private def edgeMark (v : A → ℕ) (Good : A → A → Prop) [DecidableRel Good]
    (s : ℕ) (a b : A) : ℝ := if Good a b ∧ v a + v b = s then 1 else 0

private def hit (v : A → ℕ) (Good : A → A → Prop) [DecidableRel Good]
    (s : ℕ) (e : ℕ × ℕ) (ω : Fin k → A) : ℝ :=
  edgeMark v Good s (get ω e.1) (get ω e.2)

private def labelSum (v : A → ℕ) (ω : Fin k → A) (e : ℕ × ℕ) : ℕ :=
  v (get ω e.1) + v (get ω e.2)

omit [Fintype A] in
private theorem hit_nonneg (v : A → ℕ) (Good : A → A → Prop) [DecidableRel Good]
    (s : ℕ) (e : ℕ × ℕ) (ω : Fin k → A) : 0 ≤ hit v Good s e ω := by
  unfold hit edgeMark
  split <;> norm_num

omit [Fintype A] in
private theorem joint_le (v : A → ℕ) (Good : A → A → Prop) [DecidableRel Good]
    (S : Finset ℕ) (e f : ℕ × ℕ) (ω : Fin k → A) :
    (∑ s ∈ S, hit v Good s e ω * hit v Good s f ω) ≤
    if labelSum v ω e = labelSum v ω f then 1 else 0 := by
  let c : ℝ := if labelSum v ω e = labelSum v ω f then 1 else 0
  have hc : 0 ≤ c := by unfold c; split <;> norm_num
  calc
    _ ≤ ∑ s ∈ S, if labelSum v ω e = s then c else 0 := by
      refine sum_le_sum fun s _ => ?_
      by_cases he : Good (get ω e.1) (get ω e.2) ∧ labelSum v ω e = s
      · by_cases hf : Good (get ω f.1) (get ω f.2) ∧ labelSum v ω f = s
        · unfold labelSum at he hf
          simp [hit, edgeMark, c, labelSum, he.1, hf.1, he.2, hf.2]
        · unfold labelSum at he hf
          simp only [hit, edgeMark, labelSum, ite_eq_right hf, he.2, ite_true, mul_zero]
          exact hc
      · unfold labelSum at he
        simp only [hit, edgeMark, ite_eq_right he, zero_mul]
        split <;> first | exact le_rfl | exact hc
    _ ≤ c := by
      rw [sum_ite_eq]
      split <;> first | exact le_rfl | exact hc

private theorem cov_le_joint (hρ : ∀ a, 0 ≤ ρ a)
    (v : A → ℕ) (Good : A → A → Prop) [DecidableRel Good] (S : Finset ℕ)
    (e f : ℕ × ℕ) : (∑ s ∈ S, cov (iid k ρ) (hit v Good s e) (hit v Good s f)) ≤
    avg (iid k ρ) (fun ω => if labelSum v ω e = labelSum v ω f then 1 else 0) := by
  refine le_trans ?_ (avg_mono (iid_nonneg k hρ) (joint_le v Good S e f))
  rw [avg_sum]
  exact sum_le_sum fun s _ => sub_le_self _ (mul_nonneg
    (avg_nonneg (iid_nonneg k hρ) (hit_nonneg v Good s e))
    (avg_nonneg (iid_nonneg k hρ) (hit_nonneg v Good s f)))

private def fan (k : ℕ) (e : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (({e.1,e.2} : Finset ℕ) ×ˢ range k) ∪ (range k ×ˢ ({e.1,e.2} : Finset ℕ))

private theorem card_fan (k : ℕ) (e : ℕ × ℕ) : (fan k e).card ≤ 4*k := by
  have hc : ({e.1,e.2} : Finset ℕ).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  unfold fan
  refine le_trans (card_union_le _ _) ?_
  rw [card_product, card_product, card_range]
  exact (Nat.add_le_add (Nat.mul_le_mul_right k hc) (Nat.mul_le_mul_left k hc)).trans
    (by omega)

private theorem cov_disjoint (h1 : ∑ a, ρ a = 1) (v : A → ℕ)
    (Good : A → A → Prop) [DecidableRel Good] (s : ℕ)
    {e f : ℕ × ℕ} (he : e.1 < e.2 ∧ e.2 < k) (hf : f.1 < f.2 ∧ f.2 < k)
    (hdis : f ∉ fan k e) : cov (iid k ρ) (hit v Good s e) (hit v Good s f) = 0 := by
  have h₁ := he.1.trans he.2
  have h₂ := hf.1.trans hf.2
  have hi : e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 := by
    simp only [fan, mem_union, mem_product, mem_insert, mem_singleton, mem_range] at hdis
    omega
  unfold cov hit
  rw [iid_pair h1 h₁ he.2 he.1.ne (edgeMark v Good s),
    iid_pair h1 h₂ hf.2 hf.1.ne (edgeMark v Good s),
    iid_quad h1 h₁ he.2 h₂ hf.2 he.1.ne hf.1.ne hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
      (fun a b c d => edgeMark v Good s a b * edgeMark v Good s c d), quad_mul, sub_self]

private theorem shared_indices {e f : ℕ × ℕ} (he : e.1 < e.2 ∧ e.2 < k)
    (hf : f.1 < f.2 ∧ f.2 < k) (hne : f ≠ e) (hf₀ : f ∈ fan k e) :
    ∃ i j : ℕ, i < k ∧ j < k ∧ i ≠ j ∧
    ∀ x : ℕ → ℕ, x e.1 + x e.2 = x f.1 + x f.2 → x i = x j := by
  have hd : f.1 ≠ e.1 ∨ f.2 ≠ e.2 := by
    by_contra! h
    exact hne (Prod.ext h.1 h.2)
  simp only [fan, mem_union, mem_product, mem_insert, mem_singleton] at hf₀
  rcases hf₀ with ⟨h | h,_⟩ | ⟨_,h | h⟩
  · refine ⟨e.2, f.2, he.2, hf.2, by omega, fun x hsum => ?_⟩
    rw [h] at hsum
    omega
  · refine ⟨e.1, f.2, by omega, hf.2, by omega, fun x hsum => ?_⟩
    rw [h] at hsum
    omega
  · refine ⟨e.2, f.1, he.2, by omega, by omega, fun x hsum => ?_⟩
    rw [h] at hsum
    omega
  · refine ⟨e.1, f.1, by omega, by omega, by omega, fun x hsum => ?_⟩
    rw [h] at hsum
    omega

theorem collision_bound (hρ : ∀ a, 0 ≤ ρ a) (h1 : ∑ a, ρ a = 1)
    (hatom : ∀ t : ℕ, avg ρ (fun a => if v a = t then 1 else 0) ≤ δ)
    {i j : ℕ} (hi : i < k) (hj : j < k) (hij : i ≠ j) :
    avg (iid k ρ) (fun ω => if v (get ω i) = v (get ω j) then 1 else 0) ≤ δ := by
  rw [iid_pair h1 hi hj hij (fun a b => if v a = v b then 1 else 0)]
  unfold pairLaw
  refine le_trans (avg_mono hρ (G := fun _ => δ) ?_) (avg_const h1 δ).le
  intro a
  refine le_trans (avg_mono hρ ?_) (hatom (v a))
  intro b
  by_cases he : v a = v b
  · simp [he]
  · simp [he, Ne.symm he]

private theorem cov_shared (hρ : ∀ a, 0 ≤ ρ a) (h1 : ∑ a, ρ a = 1)
    (hatom : ∀ t : ℕ, avg ρ (fun a => if v a = t then 1 else 0) ≤ δ)
    (Good : A → A → Prop) [DecidableRel Good] (S : Finset ℕ)
    {e f : ℕ × ℕ} (he : e.1 < e.2 ∧ e.2 < k) (hf : f.1 < f.2 ∧ f.2 < k)
    (hne : f ≠ e) (hf₀ : f ∈ fan k e) :
    (∑ s ∈ S, cov (iid k ρ) (hit v Good s e) (hit v Good s f)) ≤ δ := by
  obtain ⟨i,j,hi,hj,hij,himp⟩ := shared_indices he hf hne hf₀
  refine (cov_le_joint hρ v Good S e f).trans
    (le_trans (avg_mono (iid_nonneg k hρ) ?_) (collision_bound hρ h1 hatom hi hj hij))
  intro ω
  by_cases hs : labelSum v ω e = labelSum v ω f
  · have hc : v (get ω i) = v (get ω j) := himp (fun n => v (get ω n)) hs
    simp only [ite_eq_left hs, ite_eq_left hc, le_refl]
  · rw [ite_eq_right hs]
    split <;> norm_num

private theorem cov_row (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < k)
    (hρ : ∀ a, 0 ≤ ρ a) (h1 : ∑ a, ρ a = 1) (hδ : 0 ≤ δ)
    (hatom : ∀ t : ℕ, avg ρ (fun a => if v a = t then 1 else 0) ≤ δ)
    (Good : A → A → Prop) [DecidableRel Good] (S : Finset ℕ) {e : ℕ × ℕ} (he : e ∈ E) :
    (∑ f ∈ E, ∑ s ∈ S, cov (iid k ρ) (hit v Good s e) (hit v Good s f)) ≤
      1 + 4 * (k:ℝ) * δ := by
  calc
    _ ≤ ∑ f ∈ E, ((if e = f then (1:ℝ) else 0) + (if f ∈ fan k e then δ else 0)) := by
      refine sum_le_sum fun f hf => ?_
      by_cases hef : e = f
      · subst f
        have hx := cov_le_joint (k := k) hρ v Good S e e
        simp only [ite_true, avg_const (iid_one k h1)] at hx ⊢
        exact hx.trans (le_add_of_nonneg_right (by split <;> first | exact hδ | exact le_rfl))
      by_cases hfan : f ∈ fan k e
      · rw [ite_eq_right hef, zero_add, ite_eq_left hfan]
        exact cov_shared hρ h1 hatom Good S (hE e he) (hE f hf) (Ne.symm hef) hfan
      · simp only [cov_disjoint h1 v Good _ (hE e he) (hE f hf) hfan,
          sum_const_zero, ite_eq_right hef, ite_eq_right hfan, add_zero, le_refl]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_ite_eq_of_mem _ e _ he, ← sum_filter, sum_const, nsmul_eq_mul]
      have hh : (E.filter fun f => f ∈ fan k e).card ≤ 4*k :=
        (card_le_card (fun _ h => (mem_filter.mp h).2)).trans (card_fan k e)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) hδ)

theorem variance_bound (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < k)
    (hρ : ∀ a, 0 ≤ ρ a) (h1 : ∑ a, ρ a = 1) (hδ : 0 ≤ δ)
    (hatom : ∀ t : ℕ, avg ρ (fun a => if v a = t then 1 else 0) ≤ δ)
    (Good : A → A → Prop) [DecidableRel Good] (S : Finset ℕ) :
    (∑ s ∈ S, avg (iid k ρ) (fun ω =>
      (((E.filter fun e => Good (get ω e.1) (get ω e.2) ∧
        v (get ω e.1) + v (get ω e.2) = s).card : ℝ) -
        avg (iid k ρ) (fun a => ((E.filter fun e => Good (get a e.1) (get a e.2) ∧
          v (get a e.1) + v (get a e.2) = s).card : ℝ))) ^ 2)) ≤
      (E.card:ℝ) * (1 + 4 * (k:ℝ) * δ) := by
  have hc (s : ℕ) (ω : Fin k → A) : ((E.filter fun e => Good (get ω e.1) (get ω e.2) ∧
        v (get ω e.1) + v (get ω e.2) = s).card : ℝ) =
      ∑ e ∈ E, hit v Good s e ω := by
    unfold hit edgeMark
    rw [← sum_filter]
    simp
  simp_rw [hc, variance_expansion E (iid_one k h1)]
  rw [sum_comm]
  calc
    _ ≤ ∑ _e ∈ E, (1 + 4 * (k:ℝ) * δ) := by
      refine sum_le_sum fun e he => ?_
      rw [sum_comm]
      exact cov_row hE hρ h1 hδ hatom Good S he
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem multiplicity_bound (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < k)
    (hρ : ∀ a, 0 ≤ ρ a) (h1 : ∑ a, ρ a = 1) (hδ : 0 ≤ δ)
    (hatom : ∀ t : ℕ, avg ρ (fun a => if v a = t then 1 else 0) ≤ δ)
    (hpeak : ∀ s : ℕ, pairLaw ρ (fun a b =>
      if Good a b ∧ v a + v b = s then 1 else 0) ≤ μ)
    (hcap : (E.card:ℝ) * μ ≤ h) (M : ℕ) :
    avg (iid k ρ) (fun ω => ∑ s ∈ range (2*M), max (((E.filter fun e =>
      Good (get ω e.1) (get ω e.2) ∧ v (get ω e.1) + v (get ω e.2) = s).card : ℝ) - h) 0) ≤
    Real.sqrt (2 * (M:ℝ) * ((E.card:ℝ) * (1 + 4 * (k:ℝ) * δ))) := by
  let X := fun (ω : Fin k → A) (s : ℕ) => ((E.filter fun e =>
    Good (get ω e.1) (get ω e.2) ∧ v (get ω e.1) + v (get ω e.2) = s).card : ℝ)
  have hmean (s : ℕ) (_ : s ∈ range (2*M)) : avg (iid k ρ) (fun ω => X ω s) ≤ h := by
    unfold X
    rw [avg_edge_filter hE h1 (fun a b => Good a b ∧ v a + v b = s)]
    exact (mul_le_mul_of_nonneg_left (hpeak s) (Nat.cast_nonneg _)).trans hcap
  have hc := avg_excess_le (range (2*M)) (iid_nonneg k hρ) (iid_one k h1)
    X hmean (variance_bound hE hρ h1 hδ hatom Good (range (2*M)))
  rw [card_range, Nat.cast_mul, Nat.cast_ofNat] at hc
  exact hc

theorem separation_bound (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < k)
    (hρ : ∀ a, 0 ≤ ρ a) (h1 : ∑ a, ρ a = 1) (hδ : 0 ≤ δ)
    (hatom : ∀ t : ℕ, avg ρ (fun a => if v a = t then 1 else 0) ≤ δ) (d : ℕ) :
    avg (iid k ρ) (fun ω => ((E.filter fun e =>
      v (get ω e.1) ≤ v (get ω e.2) + d ∧ v (get ω e.2) ≤ v (get ω e.1) + d).card : ℝ)) ≤
    (E.card:ℝ) * ((2 * d + 1) * δ) := by
  rw [avg_edge_filter hE h1 (fun a b => v a ≤ v b + d ∧ v b ≤ v a + d)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold pairLaw
  refine le_trans (avg_mono hρ ?_) (avg_const h1 ((2 * d + 1) * δ)).le
  intro a
  let S := Icc (v a - d) (v a + d)
  have hc : S.card ≤ 2*d+1 := by
    unfold S
    rw [Nat.card_Icc]
    omega
  calc
    _ = avg ρ (fun b => ∑ t ∈ S, if v b = t then 1 else 0) := by
      refine congrArg (avg ρ) (funext fun b => ?_)
      rw [sum_ite_eq]
      have he : v b ∈ S ↔ v a ≤ v b + d ∧ v b ≤ v a + d := by
        rw [show S = Icc (v a - d) (v a + d) from rfl, mem_Icc]
        omega
      simp only [he]
    _ ≤ ∑ _t ∈ S, δ := by
      rw [avg_sum]
      exact sum_le_sum fun t _ => hatom t
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hδ

private def boundarySums (M d : ℕ) : Finset ℕ :=
  ((range (2*M/d+1)).image fun j => d*j) ∪
  ((range (2*M/d+1)).image fun j => d*j + (d-1))

private theorem mem_boundarySums {s : ℕ} (hs : s < 2*M)
    (hb : s % d = 0 ∨ s % d + 1 = d) : s ∈ boundarySums M d := by
  have hq : s/d ∈ range (2*M/d+1) := mem_range.mpr
    (Nat.lt_succ_of_le (Nat.div_le_div_right hs.le))
  have he := Nat.div_add_mod s d
  rcases hb with hb | hb
  · exact mem_union_left _ (mem_image.mpr ⟨s/d,hq,by omega⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨s/d,hq,by omega⟩)

private theorem card_boundarySums (M : ℕ) (hd : 0 < d) :
    ((boundarySums M d).card : ℝ) ≤ 2 * (2 * (M:ℝ) / d + 1) := by
  have hc : (boundarySums M d).card ≤ 2 * (2*M/d+1) := by
    unfold boundarySums
    rw [two_mul (2*M/d+1)]
    exact (card_union_le _ _).trans
      (Nat.add_le_add (card_image_le.trans (card_range _).le)
        (card_image_le.trans (card_range _).le))
  have hq : ((2*M/d:ℕ) : ℝ) ≤ 2 * (M:ℝ) / d := by
    apply (le_div_iff₀ (show 0 < (d:ℝ) by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self (2*M) d
  calc
    _ ≤ 2 * (((2*M/d:ℕ) : ℝ) + 1) := by exact_mod_cast hc
    _ ≤ _ := by gcongr

theorem boundary_bound (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < k)
    (hρ : ∀ a, 0 ≤ ρ a) (h1 : ∑ a, ρ a = 1) (hμ : 0 ≤ μ)
    (hpeak : ∀ s : ℕ, pairLaw ρ (fun a b =>
      if Good a b ∧ v a + v b = s then 1 else 0) ≤ μ)
    (hv : ∀ a, v a < M) (hd : 0 < d) :
    avg (iid k ρ) (fun ω => ((E.filter fun e => Good (get ω e.1) (get ω e.2) ∧
      ((v (get ω e.1) + v (get ω e.2)) % d = 0 ∨
       (v (get ω e.1) + v (get ω e.2)) % d + 1 = d)).card : ℝ)) ≤
    (E.card:ℝ) * (2 * (2 * (M:ℝ) / d + 1) * μ) := by
  rw [avg_edge_filter hE h1 (fun a b =>
    Good a b ∧ ((v a + v b) % d = 0 ∨ (v a + v b) % d + 1 = d))]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  let S := boundarySums M d
  calc
    _ ≤ pairLaw ρ (fun a b => ∑ s ∈ S, edgeMark v Good s a b) := by
      refine avg_mono hρ fun a => avg_mono hρ fun b => ?_
      have hpos (s : ℕ) (_ : s ∈ S) : 0 ≤ edgeMark v Good s a b := by
        unfold edgeMark
        split <;> norm_num
      dsimp only
      split
      · rename_i hh
        have hs : v a + v b ∈ S := mem_boundarySums (by have := hv a; have := hv b; omega) hh.2
        refine le_trans ?_ (single_le_sum hpos hs)
        simp [edgeMark, hh.1]
      · exact sum_nonneg hpos
    _ ≤ ∑ _s ∈ S, μ := by
      unfold pairLaw
      simp_rw [avg_sum]
      exact sum_le_sum fun s _ => hpeak s
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_boundarySums M hd) hμ

end Erdos840.Sampling
end

end PartSampling

section PartExpectation

open Finset Erdos840.Sampling Erdos840.Graph
noncomputable section
namespace Erdos840.Expectation

theorem exists_sample {Ω : Type*} [Fintype Ω] {p F : Ω → ℝ} {C : ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (h : avg p F ≤ C) :
    ∃ ω, 0 < p ω ∧ F ω ≤ C := by
  have hpos : ∃ ω, 0 < p ω := by
    by_contra! hn
    have : ∑ ω, p ω ≤ 0 := sum_nonpos fun ω _ => hn ω
    linarith
  by_contra! hn
  have hlt : avg p (fun _ => C) < avg p F := by
    unfold avg
    refine sum_lt_sum (fun ω _ => ?_) ?_
    · rcases (hp ω).eq_or_lt with hz | hw
      · simp [← hz]
      · exact (mul_lt_mul_of_pos_left (hn ω hw) hw).le
    · obtain ⟨ω, hw⟩ := hpos
      exact ⟨ω, mem_univ _, mul_lt_mul_of_pos_left (hn ω hw) hw⟩
  rw [avg_const hp1] at hlt
  exact hlt.not_ge h

variable {A : Type*} [Inhabited A] {k M h d : ℕ}

def disjointEdges (k : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (pairs k ×ˢ pairs k).filter fun z =>
    z.1.1 ≠ z.2.1 ∧ z.1.1 ≠ z.2.2 ∧ z.1.2 ≠ z.2.1 ∧ z.1.2 ≠ z.2.2

def sampled (Good : A → A → Prop) (ω : Fin k → A) (i j : ℕ) : Prop :=
  Good (get ω i) (get ω j)

instance (Good : A → A → Prop) [DecidableRel Good] (ω : Fin k → A) :
    DecidableRel (sampled Good ω) :=
  fun i j => inferInstanceAs (Decidable (Good (get ω i) (get ω j)))

def blocked (v : A → ℕ) (Good : A → A → Prop) [DecidableRel Good]
    (d : ℕ) (ω : Fin k → A) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (disjointEdges k).filter fun z =>
    conflict v Good d (get ω z.1.1) (get ω z.1.2) (get ω z.2.1) (get ω z.2.2)

theorem blocked_covers (v : A → ℕ) (Good : A → A → Prop) [DecidableRel Good]
    (d : ℕ) (ω : Fin k → A) :
    Covers k d (v ∘ get ω) (sampled Good ω) (blocked v Good d ω) := by
  intro f hf g hg ha hb hc he hgf hgg hs ht i j hi hj hij
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hf,hg⟩,ha,hb,hc,he⟩,
    hgf, hgg, hs, ht, ?_⟩
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact Or.inl hij
  · exact Or.inr (Or.inl hij)
  · exact Or.inr (Or.inr (Or.inl hij))
  · exact Or.inr (Or.inr (Or.inr hij))

variable [Fintype A] {ρ : A → ℝ} {v : A → ℕ} {Good : A → A → Prop}
  [DecidableRel Good] {δ μ β γ : ℝ}

omit [Inhabited A] in
theorem Bounds.atom_nonneg (hs : Bounds ρ v Good M d δ μ β γ) : 0 ≤ δ := by
  refine le_trans ?_ (hs.atom 0)
  exact avg_nonneg hs.nonneg fun a => by split <;> norm_num

omit [Inhabited A] in
theorem Bounds.peak_nonneg (hs : Bounds ρ v Good M d δ μ β γ) : 0 ≤ μ := by
  refine le_trans ?_ (hs.peak 0)
  exact avg_nonneg hs.nonneg fun a => avg_nonneg hs.nonneg fun b => by
    dsimp only
    split <;> norm_num

omit [Inhabited A] in
theorem Bounds.cross_nonneg (hs : Bounds ρ v Good M d δ μ β γ) : 0 ≤ γ := by
  refine le_trans ?_ hs.cross
  exact avg_nonneg hs.nonneg fun a => avg_nonneg hs.nonneg fun b =>
    avg_nonneg hs.nonneg fun c => avg_nonneg hs.nonneg fun e => by
      dsimp only
      split <;> norm_num

theorem expected_rejected (k : ℕ) (hs : Bounds ρ v Good M d δ μ β γ) :
    avg (iid k ρ) (fun ω => ((rejected k (sampled Good ω)).card : ℝ)) ≤
      (k.choose 2 : ℝ) * β := by
  simp only [rejected, natCast_card_filter, avg_sum]
  calc
    _ ≤ ∑ _e ∈ pairs k, β := by
      refine sum_le_sum fun e he => ?_
      obtain ⟨hij,hj⟩ := mem_pairs.mp he
      exact (iid_pair hs.mass (hij.trans hj) hj hij.ne
        (fun a b => if ¬Good a b then 1 else 0)).le.trans hs.reject
    _ = _ := by rw [sum_const, card_pairs, nsmul_eq_mul]

theorem expected_blocked (k : ℕ) (hs : Bounds ρ v Good M d δ μ β γ) :
    avg (iid k ρ) (fun ω => ((blocked v Good d ω).card : ℝ)) ≤
      (k.choose 2 : ℝ) ^ 2 * γ := by
  simp only [blocked, natCast_card_filter, avg_sum]
  calc
    _ ≤ ∑ _z ∈ disjointEdges k, γ := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨ht,hil,him,hjl,hjm⟩ := mem_filter.mp hz
      obtain ⟨hf,hg⟩ := mem_product.mp ht
      obtain ⟨hij,hj⟩ := mem_pairs.mp hf
      obtain ⟨hlm,hm⟩ := mem_pairs.mp hg
      exact (iid_quad hs.mass (hij.trans hj) hj (hlm.trans hm) hm hij.ne hlm.ne
        hil him hjl hjm (fun a b c e => if conflict v Good d a b c e then 1 else 0)).le.trans hs.cross
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hs.cross_nonneg
      have hcard : (disjointEdges k).card ≤ (pairs k ×ˢ pairs k).card := card_filter_le _ _
      rw [card_product, card_pairs] at hcard
      rw [sq]
      exact_mod_cast hcard

theorem vertex_cost {m : ℕ} {x : ℕ → ℕ} {good : ℕ → ℕ → Prop} [DecidableRel good]
    {blocks : Finset ((ℕ × ℕ) × (ℕ × ℕ))}
    (hv : k ≤ m + (closePairs k d x).card) :
    (k : ℝ) * (k - (m : ℝ)) ≤ cost k M h d x good blocks := by
  have hl : (k : ℝ) ≤ (m : ℝ) + (closePairs k d x).card := by exact_mod_cast hv
  calc
    _ ≤ (k : ℝ) * (closePairs k d x).card :=
      mul_le_mul_of_nonneg_left (by linarith only [hl]) (Nat.cast_nonneg _)
    _ ≤ _ := by
      unfold cost
      have he : 0 ≤ excessReal k M h x good :=
        sum_nonneg fun _ _ => le_max_right _ _
      linarith only [he, Nat.cast_nonneg (α := ℝ) (rejected k good).card,
        Nat.cast_nonneg (α := ℝ) (boundary k d x good).card,
        Nat.cast_nonneg (α := ℝ) blocks.card,
        show 0 ≤ (k : ℝ) * (closePairs k d x).card by positivity]

def sampleCost (v : A → ℕ) (Good : A → A → Prop) [DecidableRel Good] (M h d : ℕ)
    (ω : Fin k → A) : ℝ :=
  cost k M h d (v ∘ get ω) (sampled Good ω) (blocked v Good d ω)

theorem exists_graph_of_avg_cost {C : ℝ} (hρ : ∀ a, 0 ≤ ρ a) (h1 : ∑ a, ρ a = 1)
    (hv : ∀ a, v a < M) (hd : 0 < d)
    (hc : avg (iid k ρ) (sampleCost v Good M h d) ≤ C) :
    AlmostFull k M h d C := by
  obtain ⟨ω, _, hω⟩ := exists_sample (iid_nonneg k hρ) (iid_one k h1) hc
  have hx : ∀ i < k, (v ∘ get ω) i < M := fun i _ => hv (get ω i)
  obtain ⟨ι,V,E,fi,fv,fe,p,hp,hb,hs,hs',he⟩ :=
    extractReal (h := h) hd hx (blocked_covers v Good d ω)
  refine AlmostFull.mono ?_ hω
  exact ⟨ι, V, E, fi, fv, fe, p, hp, hb, hs, vertex_cost hs', he⟩

theorem expected_cost (hs : Bounds ρ v Good M d δ μ β γ)
    (hcap : (k.choose 2 : ℝ) * μ ≤ h) :
    avg (iid k ρ) (sampleCost v Good M h d) ≤ budget k M d δ μ β γ := by
  have hE : ∀ e ∈ pairs k, e.1 < e.2 ∧ e.2 < k := fun _ he => mem_pairs.mp he
  have hc : ((pairs k).card : ℝ) * μ ≤ h := by rwa [card_pairs]
  have hs₁ := separation_bound hE hs.nonneg hs.mass hs.atom_nonneg hs.atom d
  have hs₂ := boundary_bound hE hs.nonneg hs.mass hs.peak_nonneg hs.peak hs.range hs.positive
  have hs₃ := multiplicity_bound hE hs.nonneg hs.mass hs.atom_nonneg hs.atom hs.peak hc M
  unfold sampleCost cost
  rw [avg_add, avg_add, avg_add, avg_add, avg_const_mul]
  refine (add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hs₁ (show 0 ≤ 2 * (k : ℝ) by positivity))
    (expected_rejected k hs)) hs₂) (expected_blocked k hs)) hs₃).trans_eq ?_
  simp only [budget, card_pairs, mul_assoc]

theorem exists_graph (hs : Bounds ρ v Good M d δ μ β γ)
    (hcap : (k.choose 2 : ℝ) * μ ≤ h) :
    AlmostFull k M h d (budget k M d δ μ β γ) :=
  exists_graph_of_avg_cost hs.nonneg hs.mass hs.range hs.positive (expected_cost hs hcap)

theorem Model.exists_graph (hs : Model M d δ μ β γ)
    (hcap : (k.choose 2 : ℝ) * μ ≤ h) :
    AlmostFull k M h d (budget k M d δ μ β γ) := by
  obtain ⟨A, fA, iA, ρ, v, Good, dec, hb⟩ := hs
  exact Expectation.exists_graph hb hcap

end Erdos840.Expectation
end

end PartExpectation

section PartAsymptotic

namespace Erdos840.Asymptotic

theorem block_graph {B : ℕ} {m : ℝ} (hB : 0 < B) (hm : 0 < m) (law : Laws B m)
    (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (ι V E : Type) (_ : Fintype ι) (fV : Fintype V) (fE : Fintype E)
      (p : Graph.Data ι V E) (M h d : ℕ),
      0 < M ∧ 0 < h ∧ n < @Fintype.card V fV ∧ n < d ∧ p.Valid M h ∧ p.Blocks d ∧
      |(@Fintype.card V fV : ℝ)^2 / ((M:ℝ)*h) - 2/((B:ℝ)*m)| < δ ∧
      (1-δ)*(@Fintype.card V fV : ℝ)^2 ≤ 2*(@Fintype.card E fE : ℝ) := by
  let r := (B:ℝ)*m/2
  have hr : 0 < r := by unfold r; positivity
  let t := min (1/22) (min (δ/22) (δ*r/22))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/22 := min_le_left _ _
  have ht1 : 11*t < 1 := by linarith only [ht']
  have htδ : 11*t < δ := by
    have : t ≤ δ/22 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [this,hδ]
  have htr : 11*t < δ*r := by
    have : t ≤ δ*r/22 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [this,ht]
  obtain ⟨d,hd⟩ := exists_nat_gt (max (2*(n:ℝ)+3) ((2*(B:ℝ)+1)*(2*m)/t))
  have hdn : 2*n+3 ≤ d := by exact_mod_cast (le_max_left _ _).trans hd.le
  have hd3 : 3 ≤ d := by omega
  have hd0 : 0 < d := by omega
  have hbnd : (2*(B:ℝ)+1)*(2*m) ≤ t*d := by
    rw [mul_comm t]
    exact (div_le_iff₀ ht).mp ((le_max_right _ _).trans hd.le)
  let s := max 1 (max (5*(B:ℝ)/t^2) (4/(t*m)))
  have hs : 1 ≤ s := le_max_left _ _
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hsv : 5*(B:ℝ) ≤ t^2*s := by
    rw [mul_comm (t^2)]
    exact (div_le_iff₀ (by positivity)).mp ((le_max_left _ _).trans (le_max_right _ _))
  have hsc : 4 ≤ t*m*s := by
    rw [mul_comm (t*m)]
    exact (div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans (le_max_right _ _))
  let α := min (t/2) (t/(4*s))
  have ha : 0 < α := by unfold α; positivity
  have ha' : α ≤ t/2 := min_le_left _ _
  have hsa : 4*s*α ≤ t := by
    rw [mul_comm (4*s)]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨C,hC,hmodel⟩ := law α ha d hd3
  have hD : 1 ≤ (2*(d:ℝ)+1)*(C+1) := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_left hC)
  obtain ⟨N,hN⟩ := labels hs ht hD
  obtain ⟨P,hP,hmodel⟩ := hmodel (max (d^2) N)
  have hPd2 := (le_max_left _ _).trans hP
  have hPd : d ≤ P := le_trans (by rw [sq]; exact Nat.le_mul_of_pos_left d hd0) hPd2
  have hP0 := hd0.trans_le hPd
  obtain ⟨k,hk,hkl,hku,hkt,hsmall⟩ := hN P ((le_max_right _ _).trans hP)
  obtain ⟨h,hh,hcap,hq,hq'⟩ := capacity (B := B) hP0 hk hm ht ha ha' hsc hkl
  have hcost := loss_bound hd0 hPd hm hC ht (by linarith only [ht']) ha ha'
    hbnd hsv hsa hkl hku hsmall
  obtain ⟨ι,V,E,fi,fv,fe,p,hp,hblocks,hv,hloss,he⟩ := (hmodel.exists_graph hcap).mono hcost
  have he' : ((k:ℝ)^2-k)/2 ≤ (@Fintype.card E fe:ℝ) + 5*t*(k:ℝ)^2 := by
    rw [Nat.cast_choose_two] at he
    linarith only [he]
  obtain ⟨_,hclose,hdense⟩ := retained (by exact_mod_cast hk)
    (Nat.cast_nonneg _) hr ht ht1 htδ htr hkt hq hq' (Nat.cast_le.mpr hv) hloss he'
  have heq : 1/r = 2 / ((B:ℝ)*m) := by
    unfold r
    rw [div_div_eq_mul_div,one_mul]
  rw [heq] at hclose
  have hdk : (d:ℝ) ≤ k := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    calc
      _ ≤ (P:ℝ) := by exact_mod_cast hPd2
      _ ≤ s*P := le_mul_of_one_le_left (Nat.cast_nonneg _) hs
      _ ≤ _ := hkl
  have hkv : (k:ℝ) ≤ 2*(@Fintype.card V fv:ℝ) := by
    refine (mul_le_mul_iff_right₀ (by exact_mod_cast hk : 0 < (k:ℝ))).mp ?_
    have ht5 : 5*t ≤ 1/2 := by linarith only [ht1]
    linarith only [hloss, mul_le_mul_of_nonneg_right ht5 (sq_nonneg (k:ℝ))]
  have hnv : n < @Fintype.card V fv := by
    have h : d ≤ 2*(@Fintype.card V fv) := by exact_mod_cast hdk.trans hkv
    omega
  exact ⟨ι,V,E,fi,fv,fe,p,B*P,h,d,Nat.mul_pos hB hP0,hh,
    hnv,by omega,hp,hblocks,hclose,hdense⟩

theorem graphApprox {B : ℕ} {m : ℝ} (hB : 0 < B) (hm : 0 < m) (law : Laws B m) :
    GraphApprox (2 / ((B:ℝ)*m)) := by
  intro δ hδ
  obtain ⟨ι,V,E,fi,fv,fe,p,M,h,_,hM,hh,hv,_,hp,_,hc,he⟩ := block_graph hB hm law 0 δ hδ
  exact ⟨ι,V,E,fi,fv,fe,p,M,h,hM,hh,hv,hp,hc,he⟩

end Erdos840.Asymptotic

end PartAsymptotic

section PartModuli

open Finset

namespace Erdos840.Moduli

structure Data (σ : Type) [Fintype σ] (k h : ℕ) where
  b : ℕ
  q : ℕ
  Q : Option σ → ℕ
  T : Option σ → ℕ
  K : Option σ → ℕ
  H : ℕ
  R : Option σ → ℕ
  hb : 0 < b
  hq : 0 < q
  hH : 0 < H
  hQ : ∀ u, 0 < Q u
  hT : ∀ u, 0 < T u
  hK : ∀ u, 0 < K u
  hR : ∀ u, 0 < R u
  qmax : ∀ u, Q u ≤ q
  aux : Q none = 1
  large : ∀ s, k < Q (some s)
  rank : ∀ s, h*b < Q (some s)
  H_eq : H = (∏ u, Q u * T u)^2
  factor : ∀ u, H = (Q u * T u) * (Q u * T u) * R u
  coprime : ∀ u, ∃ z : ℤ, z * R u ≡ 1 [ZMOD
    ((Q u : ℤ) * T u) * ((Q u : ℤ) * T u)]
  sep : ∀ u v, v ≠ u → (Q u * T u) * (Q u * T u) ∣ R v
  inv : ∀ u, ∃ z : ℤ, z * K u ≡ 1 [ZMOD (Q u : ℤ) * T u]
  small : ∀ u (a : ℤ), 0 < a → a ≤ k → a ∣ (K u : ℤ)
  diff : ∀ s (a : ℤ), 0 < a → a ≤ k → (Q (some s) : ℤ) - a ∣ (K (some s) : ℤ)

end Erdos840.Moduli

end PartModuli

section PartStageEstimate

open Finset
namespace Erdos840.Stage

theorem tolerance {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ * (1+4*(r+1)) < ε := by
  let C := 1+4*(r+1)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨min 1 (ε/2/C), by positivity, min_le_left _ _, ?_⟩
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) hC.le) ?_
  rw [div_mul_cancel₀ _ hC.ne']
  linarith

theorem scale {C δ : ℝ} (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ 1 ≤ δ*n ∧ C/n ≤ δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (C/δ)
  have hn' := (div_lt_iff₀ hδ).mp hn
  rw [mul_comm] at hn'
  have hp : 0 < (n:ℝ) := pos_of_mul_pos_right ((zero_lt_one.trans_le hC).trans hn') hδ.le
  exact ⟨n, by exact_mod_cast hp, hC.trans hn'.le, (div_le_iff₀ hp).mpr hn'.le⟩

private theorem score_bound {r δ ε x k e F W : ℝ}
    (hδ : 0 < δ) (hd : δ ≤ 1) (herr : δ * (1+4*(r+1)) < ε)
    (hx : |x-r| < δ) (he : (1-δ)*k^2 ≤ 2*e)
    (hF : 1 ≤ δ*(k*F)) (hW : 0 < W)
    (hlo : (1-δ)*x ≤ (k*F)^2/W) (hhi : (k*F)^2/W ≤ x) :
    |(k*F)^2/W-r| + ((k*F)^2 + k*F - 2*(1-δ)*e*F^2)/W < ε := by
  have hnear := (abs_lt.mp hx)
  have hu : x ≤ r+1 := by linarith only [hnear.2, hd]
  have hpos : 0 ≤ k*F := (pos_of_mul_pos_right (zero_lt_one.trans_le hF) hδ.le).le
  have hlin : k*F ≤ δ*(k*F)^2 := by
    linarith only [mul_le_mul_of_nonneg_right hF hpos]
  have hedge : (1-2*δ)*(k*F)^2 ≤ 2*(1-δ)*e*F^2 := by
    have h := mul_le_mul_of_nonneg_right he
      (mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg F))
    linarith only [h, sq_nonneg (δ*k*F)]
  have hdef : ((k*F)^2 + k*F - 2*(1-δ)*e*F^2)/W ≤ 3*δ*x := by
    calc
      _ ≤ (3*δ*(k*F)^2)/W :=
        div_le_div_of_nonneg_right (by linarith only [hlin, hedge]) hW.le
      _ = 3*δ*((k*F)^2/W) := mul_div_assoc _ _ _
      _ ≤ 3*δ*x := mul_le_mul_of_nonneg_left hhi (by positivity)
  have habs : |(k*F)^2/W-r| ≤ δ + δ*x := by
    have hxp : 0 ≤ x := (div_nonneg (sq_nonneg _) hW.le).trans hhi
    exact abs_le.mpr ⟨by linarith only [hnear.1, hlo],
      by linarith only [hnear.2, hhi, mul_nonneg hδ.le hxp]⟩
  linarith only [habs, hdef, mul_le_mul_of_nonneg_left hu hδ.le, herr]

theorem estimate {σ : Type} [Fintype σ] {k h e M n : ℕ} {r δ ε : ℝ}
    (p : Moduli.Data σ k h) (hM : 0 < M) (hh : 0 < h) (hk : 0 < k)
    (hδ : 0 < δ) (hd : δ ≤ 1) (herr : δ * (1+4*(r+1)) < ε)
    (hx : |(k:ℝ)^2 / ((M:ℝ)*h) - r| < δ)
    (he : (1-δ)*(k:ℝ)^2 ≤ 2*(e:ℝ))
    (hn : 1 ≤ δ*n) (hnb : n ≤ p.b)
    (hbq : h*p.b ≤ p.q) (hnq : n*(p.q-h*p.b) ≤ p.b) :
    let F : ℝ := ((p.b * ∏ u, p.Q u * p.T u : ℕ) : ℝ)
    let W : ℝ := ((M*p.b*p.q*p.H : ℕ) : ℝ)
    |((k:ℝ)*F)^2/W-r| +
      (((k:ℝ)*F)^2 + k*F - 2*(1-δ)*e*F^2)/W < ε := by
  let t := ∏ u, p.Q u * p.T u
  have ht : 0 < t := prod_pos fun u _ => Nat.mul_pos (p.hQ u) (p.hT u)
  have hb := p.hb
  have hq := p.hq
  have hH := p.hH
  have hnF : n ≤ k*(p.b*t) :=
    (hnb.trans (Nat.le_mul_of_pos_right _ ht)).trans (Nat.le_mul_of_pos_left _ hk)
  have hF : 1 ≤ δ*((k:ℝ)*((p.b*t:ℕ):ℝ)) :=
    hn.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hnF) hδ.le)
  have hW : 0 < ((M*p.b*p.q*p.H:ℕ):ℝ) := by positivity
  have hsub : (p.q:ℝ) - h*(p.b:ℝ) ≤ δ*p.q := by
    have ha : (n:ℝ) * ((p.q:ℝ) - h*(p.b:ℝ)) ≤ (p.q:ℝ) := by
      have hh' := hnq.trans ((Nat.le_mul_of_pos_left _ hh).trans hbq)
      have hh'' := Nat.cast_le (α := ℝ) |>.mpr hh'
      rwa [Nat.cast_mul, Nat.cast_sub hbq, Nat.cast_mul] at hh''
    have hs : 0 ≤ (p.q:ℝ) - h*(p.b:ℝ) :=
      sub_nonneg.mpr (by exact_mod_cast hbq)
    linarith only [mul_le_mul_of_nonneg_right hn hs, mul_le_mul_of_nonneg_left ha hδ.le]
  have hratio : ((k:ℝ)*((p.b*t:ℕ):ℝ))^2 / ((M*p.b*p.q*p.H:ℕ):ℝ) =
      (h*(p.b:ℝ)/p.q) * ((k:ℝ)^2 / ((M:ℝ)*h)) := by
    rw [show p.H = t^2 from p.H_eq]
    simp only [Nat.cast_mul, Nat.cast_pow]
    field_simp
  have hq' : 0 < (p.q:ℝ) := by positivity
  have hlo : 1-δ ≤ h*(p.b:ℝ)/p.q := (le_div_iff₀ hq').mpr (by linarith only [hsub])
  have hhi : h*(p.b:ℝ)/p.q ≤ 1 := (div_le_one hq').mpr (by exact_mod_cast hbq)
  have hx' : 0 ≤ (k:ℝ)^2 / ((M:ℝ)*h) := by positivity
  apply score_bound hδ hd herr hx he hF hW
  · rw [hratio]
    exact mul_le_mul_of_nonneg_right hlo hx'
  · rw [hratio]
    exact mul_le_of_le_one_left hx' hhi

end Erdos840.Stage

end PartStageEstimate

section PartModuliBuild

open Finset
namespace Erdos840.Moduli

private theorem unit_step {a D : ℕ} (h : a ∣ D) (x : ℕ) :
    Nat.Coprime (1 + D*x) a :=
  (Nat.add_coprime_iff_left (dvd_mul_of_dvd_left h x)).mpr (Nat.coprime_one_left _)

private theorem step_lt {D c : ℕ} (hd : c.factorial ∣ D)
    (x i j : ℕ) (hi : i < j) (hj : j < c) :
    Nat.Coprime (1 + D*(x+i)) (1 + D*(x+j)) := by
  have hz : j-i ∣ D := (Nat.dvd_factorial (by omega : 0 < j-i) (by omega : j-i ≤ c)).trans hd
  have he : 1 + D*(x+j) = 1 + D*(x+i) + D*(j-i) := by
    rw [add_assoc, ← mul_add, add_assoc, Nat.add_sub_of_le hi.le]
  rw [he, Nat.coprime_self_add_right, Nat.coprime_mul_iff_right]
  exact ⟨unit_step (dvd_refl _) _, unit_step hz _⟩

private theorem step_pairs {σ : Type} [Fintype σ] {D : ℕ}
    (hd : (Fintype.card σ).factorial ∣ D) (x : ℕ) :
    Pairwise (fun i j : σ => Nat.Coprime (1+D*(x+(Fintype.equivFin σ i).val))
      (1+D*(x+(Fintype.equivFin σ j).val))) := by
  intro i j h
  have he : (Fintype.equivFin σ i).val ≠ (Fintype.equivFin σ j).val :=
    fun e => h ((Fintype.equivFin σ).injective (Fin.ext e))
  rcases lt_or_gt_of_ne he with hlt | hgt
  · exact step_lt hd x _ _ hlt (Fintype.equivFin σ j).isLt
  · exact (step_lt hd x _ _ hgt (Fintype.equivFin σ i).isLt).symm

private theorem first_factors (σ : Type) [Fintype σ] (k h n : ℕ) (hh : 0 < h) :
    ∃ (b q : ℕ) (Q : σ → ℕ),
      0 < b ∧ 0 < q ∧ n ≤ b ∧ n ≤ q ∧ h*b ≤ q ∧ n*(q-h*b) ≤ b ∧
      (∀ s, k < Q s) ∧ (∀ s, h*b < Q s) ∧ (∀ s, Q s ≤ q) ∧
      (∀ s, Nat.Coprime (Q s) k.factorial) ∧ Pairwise (fun i j => Nat.Coprime (Q i) (Q j)) := by
  let c := Fintype.card σ
  let D := c.factorial * k.factorial
  have hd : 0 < D := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  let r := D*c+1
  let L := n*r+k+1
  let b := D*L
  let q := h*b+r
  let Q := fun s : σ => 1 + D*(h*L+(Fintype.equivFin σ s).val)
  have hl : L ≤ b := Nat.le_mul_of_pos_left L hd
  have hm : n*r+k+1 ≤ b := hl
  have hr : 0 < r := Nat.succ_pos _
  have hn : n ≤ n*r := Nat.le_mul_of_pos_right _ hr
  have hb : b ≤ h*b := Nat.le_mul_of_pos_left _ hh
  have hq : h*b ≤ q := Nat.le_add_right _ _
  have hlq (s : σ) : h*b < Q s := by
    have he : h*b = D*(h*L) := by unfold b; ring
    unfold Q
    rw [he, mul_add D (h*L) (Fintype.equivFin σ s).val]
    omega
  refine ⟨b, q, Q, by omega, by omega, by omega, by omega, hq, ?_, ?_, hlq, ?_, ?_, ?_⟩
  · unfold q
    rw [Nat.add_sub_cancel_left]
    omega
  · intro s
    have hs := hlq s
    omega
  · intro s
    have hs := Nat.mul_le_mul_left D (show (Fintype.equivFin σ s).val ≤ c from
      (Fintype.equivFin σ s).isLt.le)
    have he : h*b = D*(h*L) := by unfold b; ring
    unfold Q q r
    rw [he, mul_add D (h*L) (Fintype.equivFin σ s).val]
    omega
  · intro s
    exact unit_step (dvd_mul_left _ _) _
  · exact step_pairs (dvd_mul_right _ _) _

private def multiplier (k r : ℕ) : ℕ :=
  k.factorial * ∏ i : Fin k, (r - (i.val+1))

private theorem multiplier_pos {k r : ℕ} (hr : k < r) : 0 < multiplier k r := by
  apply Nat.mul_pos (Nat.factorial_pos _)
  apply prod_pos
  intro i _
  have := i.isLt
  omega

private theorem multiplier_coprime {k r : ℕ} (hr : k < r)
    (hc : Nat.Coprime r k.factorial) : Nat.Coprime (multiplier k r) r := by
  apply Nat.coprime_mul_iff_left.mpr
  refine ⟨hc.symm, Nat.coprime_fintype_prod_left_iff.mpr ?_⟩
  intro i
  have hi : i.val + 1 ≤ k := i.isLt
  rw [Nat.coprime_self_sub_left (hi.trans hr.le)]
  exact hc.symm.of_dvd_left (Nat.dvd_factorial (Nat.succ_pos _) hi)

private theorem factorial_int_dvd {k K : ℕ} (hd : k.factorial ∣ K) (a : ℤ)
    (ha : 0 < a) (hk : a ≤ k) : a ∣ (K : ℤ) := by
  have he : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha.le
  have ht : a.toNat ∣ K :=
    (Nat.dvd_factorial (by omega : 0 < a.toNat) (by omega : a.toNat ≤ k)).trans hd
  rw [← he]
  exact_mod_cast ht

private theorem multiplier_diff {k r : ℕ} (hr : k < r) (a : ℤ)
    (ha : 0 < a) (hk : a ≤ k) : (r : ℤ) - a ∣ (multiplier k r : ℤ) := by
  let i : Fin k := ⟨a.toNat-1, by omega⟩
  have hi : i.val + 1 = a.toNat := by change a.toNat-1+1 = _; omega
  have hd : r - (i.val+1) ∣ multiplier k r :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem (fun j : Fin k => r - (j.val+1)) (mem_univ i)) _
  rw [hi] at hd
  have he : (r : ℤ) - a = ((r - a.toNat : ℕ) : ℤ) := by omega
  rw [he]
  exact_mod_cast hd

private theorem second_factors {σ : Type} [Fintype σ] (n q : ℕ) (Q K : σ → ℕ)
    (hQ : ∀ i, 0 < Q i) (hK : ∀ i, 0 < K i) :
    ∃ T : σ → ℕ, (∀ i, 0 < T i) ∧ (∀ i, n*q*(K i+1) ≤ T i) ∧
      (∀ i j, Nat.Coprime (Q i) (T j)) ∧ (∀ i, Nat.Coprime (K i) (T i)) ∧
      Pairwise (fun i j => Nat.Coprime (T i) (T j)) := by
  let D := (Fintype.card σ).factorial * ((∏ i, Q i) * ∏ i, K i)
  let L := ∑ i, n*q*(K i+1)
  have hd : 0 < D := Nat.mul_pos (Nat.factorial_pos _)
    (Nat.mul_pos (prod_pos (fun i _ => hQ i)) (prod_pos (fun i _ => hK i)))
  let T := fun i : σ => 1 + D*(L+(Fintype.equivFin σ i).val)
  refine ⟨T, fun i => Nat.add_pos_left (by decide) _, ?_, ?_, ?_, step_pairs (dvd_mul_right _ _) _⟩
  · intro i
    have ha : n*q*(K i+1) ≤ L :=
      single_le_sum (f := fun j => n*q*(K j+1)) (fun j _ => Nat.zero_le _) (mem_univ i)
    have hb := Nat.le_mul_of_pos_left (L+(Fintype.equivFin σ i).val) hd
    unfold T
    omega
  · intro i j
    have ha : Q i ∣ D := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_prod_of_mem Q (mem_univ i)) _) _
    exact (unit_step ha _).symm
  · intro i
    have ha : K i ∣ D := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_prod_of_mem K (mem_univ i)) _) _
    exact (unit_step ha _).symm

private theorem combine {σ : Type} {Q T : σ → ℕ}
    (hp : Pairwise (fun i j => Nat.Coprime (Q i) (Q j)))
    (ht : Pairwise (fun i j => Nat.Coprime (T i) (T j)))
    (hc : ∀ i j, Nat.Coprime (Q i) (T j)) :
    Pairwise (fun i j => Nat.Coprime (Q i * T i) (Q j * T j)) := by
  intro i j h
  exact Nat.coprime_mul_iff_left.mpr
    ⟨Nat.coprime_mul_iff_right.mpr ⟨hp h, hc i j⟩,
     Nat.coprime_mul_iff_right.mpr ⟨(hc j i).symm, ht h⟩⟩

private theorem inverse {a b c : ℕ} (h : Nat.Coprime a (b*c)) :
    ∃ z : ℤ, z * a ≡ 1 [ZMOD (b : ℤ) * c] := by
  obtain ⟨z,hz⟩ := Int.mod_coprime h
  refine ⟨z, ?_⟩
  rw [mul_comm z, ← Nat.cast_mul]
  exact hz

private theorem data_of_coprime {σ : Type} [Fintype σ]
    {k h b q : ℕ} (Q T K : Option σ → ℕ)
    (hb : 0 < b) (hq : 0 < q)
    (hQ : ∀ u, 0 < Q u) (hT : ∀ u, 0 < T u) (hK : ∀ u, 0 < K u)
    (qmax : ∀ u, Q u ≤ q) (aux : Q none = 1)
    (large : ∀ s, k < Q (some s)) (rank : ∀ s, h*b < Q (some s))
    (pair : Pairwise (fun i j => Nat.Coprime (Q i * T i) (Q j * T j)))
    (unit : ∀ u, Nat.Coprime (K u) (Q u * T u))
    (small : ∀ u, k.factorial ∣ K u)
    (diff : ∀ s (a : ℤ), 0 < a → a ≤ k → (Q (some s) : ℤ) - a ∣ (K (some s) : ℤ)) :
    ∃ p : Data σ k h, p.b = b ∧ p.q = q ∧ p.Q = Q ∧ p.T = T ∧ p.K = K := by
  classical
  let t := fun u => Q u * T u
  let H := (∏ u, t u)^2
  let R := fun u => ∏ v ∈ univ.erase u, t v * t v
  have ht (u) : 0 < t u := Nat.mul_pos (hQ _) (hT _)
  have hH : 0 < H := pow_pos (prod_pos (fun u _ => ht u)) _
  have hR (u) : 0 < R u := prod_pos (fun v _ => Nat.mul_pos (ht _) (ht _))
  have factor (u) : H = t u * t u * R u := by
    unfold H R
    rw [sq, ← prod_mul_distrib]
    exact (mul_prod_erase _ _ (mem_univ u)).symm
  have sep (u v) (hne : v ≠ u) : t u * t u ∣ R v :=
    dvd_prod_of_mem (fun i => t i * t i) (mem_erase.mpr ⟨hne.symm, mem_univ _⟩)
  have cop (u) : Nat.Coprime (R u) (t u * t u) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro v hv
    have hc : Nat.Coprime (t v) (t u) := pair (mem_erase.mp hv).1
    have he := Nat.coprime_mul_iff_right.mpr ⟨hc, hc⟩
    exact Nat.coprime_mul_iff_left.mpr ⟨he, he⟩
  have hc (u) : ∃ z : ℤ, z * R u ≡ 1 [ZMOD
      ((Q u : ℤ) * T u) * ((Q u : ℤ) * T u)] := by
    rw [← Nat.cast_mul]
    exact inverse (cop u)
  exact ⟨⟨b,q,Q,T,K,H,R,hb,hq,hH,hQ,hT,hK,hR,qmax,aux,large,rank,rfl,factor,
    hc,sep,fun u => inverse (unit u),fun u => factorial_int_dvd (small u),diff⟩,
    rfl,rfl,rfl,rfl,rfl⟩

private def extend {σ : Type} (a : ℕ) (f : σ → ℕ) : Option σ → ℕ
  | none => a
  | some s => f s

private theorem extend_pos {σ : Type} {a : ℕ} {f : σ → ℕ}
    (ha : 0 < a) (hf : ∀ s, 0 < f s) : ∀ u, 0 < extend a f u
  | none => ha
  | some s => hf s

private theorem auxiliary_pairs {σ : Type} [Fintype σ] {Q T : σ → ℕ}
    (hp : Pairwise (fun i j => Nat.Coprime (Q i * T i) (Q j * T j)))
    (k m : ℕ) :
    let d := k.factorial * ∏ s, Q s * T s
    let t := fun u => extend 1 Q u * extend (1+d*m) T u
    Pairwise (fun i j => Nat.Coprime (t i) (t j)) := by
  intro d t
  have ha (s) : Nat.Coprime (t none) (t (some s)) := by
    have hd : Q s * T s ∣ d :=
      dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i => Q i * T i) (mem_univ s)) _
    change Nat.Coprime (1 * (1+d*m)) (Q s * T s)
    rw [one_mul]
    exact unit_step hd _
  rintro (_|i) (_|j) h
  · exact False.elim (h rfl)
  · exact ha j
  · exact (ha i).symm
  · exact hp (fun he => h (congrArg some he))

theorem exists_stage (σ : Type) [Fintype σ] (k h n : ℕ) (hh : 0 < h) :
    ∃ b q d J N : ℕ, 0 < b ∧ 0 < q ∧ 0 < d ∧ 0 < J ∧ n ≤ b ∧ n ≤ q ∧
      h*b ≤ q ∧ n*(q-h*b) ≤ b ∧ ∀ m ≥ N, ∃ p : Data σ k h, p.b = b ∧ p.q = q ∧
      p.H = J*(1+d*m)^2 ∧ (∀ s, n ≤ p.Q (some s)) ∧ (∀ u, n*q*(p.K u+1) ≤ p.T u) := by
  obtain ⟨b,q,Q,hb,hq,nb,nq,hbq,close,large,rank,qmax,avoids,pairQ⟩ :=
    first_factors σ k h n hh
  let K := fun s => multiplier k (Q s)
  have hQ (s) : 0 < Q s := (Nat.zero_le _).trans_lt (large s)
  have hK (s) : 0 < K s := multiplier_pos (large s)
  obtain ⟨T,hT,bound,cross,unitT,pairT⟩ := second_factors n q Q K hQ hK
  let P := ∏ s, Q s * T s
  let d := k.factorial * P
  have hP : 0 < P := prod_pos (fun i _ => Nat.mul_pos (hQ _) (hT _))
  have hd : 0 < d := Nat.mul_pos (Nat.factorial_pos _) hP
  refine ⟨b,q,d,P^2,n*q*(k.factorial+1),hb,hq,hd,pow_pos hP _,nb,nq,hbq,close,?_⟩
  intro m hm
  let a := 1+d*m
  let Q' := extend 1 Q
  let T' := extend a T
  let K' := extend k.factorial K
  have ha : 0 < a := Nat.add_pos_left (by decide) _
  have pair := auxiliary_pairs (combine pairQ pairT cross) k m
  have unit (u) : Nat.Coprime (K' u) (Q' u * T' u) := by
    cases u with
    | none =>
      change Nat.Coprime k.factorial (1 * (1+d*m))
      rw [one_mul]
      exact (unit_step (show k.factorial ∣ d from dvd_mul_right _ _) _).symm
    | some s =>
      exact Nat.coprime_mul_iff_right.mpr
        ⟨multiplier_coprime (large s) (avoids s), unitT s⟩
  have small (u) : k.factorial ∣ K' u := by
    cases u with
    | none => exact dvd_refl _
    | some s => exact dvd_mul_right _ _
  have qm (u) : Q' u ≤ q := by
    cases u with
    | none => exact hq
    | some s => exact qmax s
  obtain ⟨p,pb,pq,pQ,pT,pK⟩ := data_of_coprime Q' T' K' hb hq
    (extend_pos (by decide) hQ) (extend_pos ha hT) (extend_pos (Nat.factorial_pos _) hK)
    qm rfl large rank pair unit small (fun s => multiplier_diff (large s))
  refine ⟨p,pb,pq,?_,?_,?_⟩
  · rw [p.H_eq, pQ, pT, Fintype.prod_option]
    change (1 * a * P)^2 = P^2 * a^2
    ring
  · intro s
    rw [pQ]
    exact (nb.trans (Nat.le_mul_of_pos_left _ hh)).trans (rank s).le
  · intro u
    rw [pK,pT]
    cases u with
    | none => exact hm.trans ((Nat.le_mul_of_pos_left m hd).trans (Nat.le_add_left _ _))
    | some s => exact bound s

end Erdos840.Moduli

end PartModuliBuild
