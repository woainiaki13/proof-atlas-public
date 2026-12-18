import Conjectures.Erdos.P1035.Concentration

/- Assembly -/
section
/-! Assembly of the deterministic consequences of the probabilistic estimates.
E is the sum of expected capped weights under the original rows, in the units
of PairComparison. It is defined before choosing the balanced measure μ. -/
namespace Cube1035
open Finset Balance
variable {n : ℕ}

noncomputable def cutoff (n : ℕ) := Real.exp ((n:ℝ) / 10000)

def Realized (R : Left n → Right n → Prop) (μ : Right n → ℝ)
    (E : Right n → Right n → ℝ) : Prop :=
  ∃ (f : Left n ↪ Left n) (obs : Right n → Observation (Right n)),
    (∀ v, (obs v).Valid n μ (lists R f v)) ∧
    (∀ b, Fintype.card (Right n) * Real.exp (-(n:ℝ) / 250000) ≤
      ((univ.filter fun v => b ∈ lists R f v).card : ℝ)) ∧
    ∃ Ehat F Fhat P : Right n → Right n → ℝ,
      (∀ b c, Ehat b c ≤ 1001/1000 * μ c) ∧
      (∀ b c, E b c - μ c / 1000 ≤ F b c) ∧
      (∀ b c, Fhat b c ≤ Ehat b c + μ c / 1000) ∧
      (∀ b c, 999/1000 * F b c ≤ P b c) ∧
      (∀ b c, P b c ≤ 1001/1000 * Fhat b c) ∧
      (∀ b c, |(∑ v, (obs v).weight n μ b c) - P b c| ≤ μ c / 1000)

def Experiment (R : Left n → Right n → Prop) : Prop :=
  ∃ (δ η : ℝ) (E : (Right n → ℝ) → Right n → Right n → ℝ),
    0 ≤ δ ∧ δ ≤ 1/1000 ∧ 4*η ≤ δ/4 ∧
    (∀ b c, ContinuousOn (fun μ => E μ b c) {μ | Admissible δ (cutoff n) μ}) ∧
    (∀ μ, Admissible δ (cutoff n) μ →
      Fintype.card (Right n) * (1-η) ≤ ∑ b, ∑ c, E μ b c) ∧
    (∀ μ, Admissible δ (cutoff n) μ → ∀ b c, E μ b c ≤ (1+η) * μ c) ∧
    (∀ μ, Admissible δ (cutoff n) μ → Realized R μ (E μ))

theorem estimates_of_experiment (hd : 1004017 ≤ n) (R : Left n → Right n → Prop)
    (h : Experiment R) : estimates n R := by
  have hn : 0 < n := by omega
  have hN : 0 < Fintype.card (Right n) := by
    have := twice_right hn
    have h2 : 0 < (2:ℕ)^n := by positivity
    omega
  have : Nonempty (Right n) := Fintype.card_pos_iff.mp hN
  have hm : 1 < cutoff n := Real.one_lt_exp_iff.mpr (by positivity)
  obtain ⟨δ,η,E,hδ,hδ',hη,hc,hl,hu,hr⟩ := h
  obtain ⟨μ,hμ,hfloor,bad,hbad,hlo⟩ :=
    choose_of_pairs E hm hδ hδ' hη hc hl hu
  obtain ⟨f,obs,hobs,hdeg,Ehat,F,Fhat,P,hh,hf,hg,hp,hp',hreal⟩ := hr μ hμ
  let W := fun v => (obs v).weight n μ
  have hpos (c) : 0 < μ c := by
    by_contra! hc
    have ht := mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg (α := ℝ) (Fintype.card (Right n))) hc
    linarith only [ht,hfloor c]
  have hcomp : PairComparison μ bad (fun b c => ∑ v, W v b c) :=
    ⟨fun b => (hpos b).le,hμ.1,fun b => by linarith only [hfloor b],
      E μ,Ehat,F,Fhat,P,hh,hlo,hf,hg,hp,hp',hreal⟩
  obtain ⟨hup,hdown⟩ := marginal_transfer μ bad _ hcomp
  have hw (v) := (obs v).weight_bounds hd μ hμ.1 hpos _ (hobs v)
  refine ⟨f,μ,W,bad,hμ.1,hfloor,fun v => (hw v).1,fun v => (hw v).2.1,
    fun v => (hw v).2.2.1,fun v => (hw v).2.2.2,hbad,hup,?_,hdeg⟩
  intro b hb
  rw [sum_comm]
  simpa only [sum_add_distrib] using hdown b hb

theorem of_experiments {ε : ℝ} (hε : 0 < ε) (d : ℕ)
    (he : ∀ n, d ≤ n → ∀ R : Left n → Right n → Prop,
      (∀ a, (missed R a : ℝ) ≤ ε * Fintype.card (Right n)) →
      (∀ b, (missed (flip R) b : ℝ) ≤ ε * Fintype.card (Right n)) →
      Experiment R) : Goal := by
  refine of_construction hε ⟨max d 1004017, ?_⟩
  intro n hn R hL hR
  exact estimates_of_experiment (le_trans (le_max_right _ _) hn) R
    (he n (le_trans (le_max_left _ _) hn) R hL hR)

end Cube1035
end

/- Access -/
section
namespace Cube1035.Rows
open Finset Equiv Height
variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ}

/-- The mass of a rectangular event under independent row draws. -/
theorem rectangle {P : B → B → ℝ} (hr : ∀ b, ∑ a, P b a = 1)
    (S : Finset B) (H : B → Prop) [DecidablePred H] :
    mass (product P) (fun x => ∀ i ∈ S, H (x i)) =
      ∏ i ∈ S, ∑ a, if H a then P i a else 0 := by
  classical
  let f := fun i a => if i ∈ S then (if H a then P i a else 0) else P i a
  have he (x : B → B) :
      (if ∀ i ∈ S, H (x i) then product P x else 0) = ∏ i, f i (x i) := by
    split
    next h =>
      exact prod_congr rfl fun i _ => by by_cases hi : i ∈ S <;> simp [f,hi,h]
    next h =>
      push Not at h
      obtain ⟨i,hi,ha⟩ := h
      exact (prod_eq_zero (mem_univ i) (by simp [f,hi,ha])).symm
  calc
    _ = ∑ x : B → B, ∏ i, f i (x i) := by
      unfold mass
      refine sum_congr rfl fun x _ => ?_
      convert he x using 1
      split <;> rfl
    _ = _ := by
      rw [← Fintype.prod_sum (κ := fun _ : B => B) f,←prod_mul_prod_compl S]
      have ho : (∏ i ∈ Sᶜ, ∑ a, f i a) = 1 :=
        prod_eq_one fun i hi => by simp [f, mem_compl.mp hi,hr]
      rw [ho,mul_one]
      exact prod_congr rfl fun i hi => by simp [f,hi]

noncomputable def access (p : Left n → Left n → ℝ)
    (R : Left n → Right n → Prop) (v b : Right n) : ℝ := by
  classical
  exact ∏ i ∈ neigh v, ∑ a, if R a b then p i a else 0

def sees (R : Left n → Right n → Prop) (b v : Right n) (x : Left n → Left n) :=
  ∀ i ∈ neigh v, R (x i) b

theorem sees_local (R : Left n → Right n → Prop) (b v : Right n) :
    LocalEvent (neigh v) (sees R b v) := by
  intro x y h
  exact forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]

theorem sees_lists (R : Left n → Right n → Prop) (b v : Right n) (π : Perm (Left n)) :
    sees R b v π ↔ b ∈ lists R π.toEmbedding v := by
  simp [sees,mem_lists]

theorem access_mass (P : Left n → Left n → ℝ) (hr : ∀ b, ∑ a, P b a = 1)
    (R : Left n → Right n → Prop) (b v : Right n) :
    mass (product P) (sees R b v) = access P R v b := by
  classical
  exact rectangle hr (neigh v) (fun a => R a b)

theorem access_tail {P : Left n → Left n → ℝ}
    (hp : ∀ x y, 0 ≤ P x y) (hr : ∀ b, ∑ a, P b a = 1)
    {m : ℕ} {ρ : ℝ} (hm : 1 ≤ m) (hρ : 0 ≤ ρ) (hb : Controls P m ρ)
    (R : Left n → Right n → Prop) (b : Right n)
    (s : Finset (Right n)) {a L : ℝ} (ha : ∀ v ∈ s, a ≤ access P R v b)
    (hL : L*m + m*((n:ℝ)^2+1) ≤ s.card) :
    mass (law P) (fun π => ((univ.filter fun v => b ∈ lists R π.toEmbedding v).card:ℝ) < L) ≤
      Fintype.card (Right n) * (ρ^(m*n) * Real.exp (-(m:ℝ)*a)) := by
  classical
  have h := hit_count hp hr hm hρ hb (sees R b) (sees_local R b) s
    (fun v hv => (ha v hv).trans_eq (access_mass P hr R b v).symm) hL
  have he (π : Perm (Left n)) :
      (univ.filter fun v => b ∈ lists R π.toEmbedding v) =
      (univ.filter fun v => sees R b v π) := by
    ext v
    rw [mem_filter,mem_filter,sees_lists]
  simp_rw [he]
  exact h

end Cube1035.Rows
end

/- EmpNum -/
section
/-!
Sample size, discarded proportion and union bound for §7, equation (29), of
https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1035-spanning-hypercube/proof.md
-/

namespace Cube1035
open Real

namespace EmpNum

theorem linear {d : ℝ} (hd : 1000000 ≤ d) : d ≤ exp (0.003*d) := by
  have hd0 : 0 < d := by linarith
  calc
    _ ≤ (0.0015*d)^2 := by linarith [mul_le_mul_of_nonneg_right hd hd0.le]
    _ ≤ exp (0.0015*d)^2 := pow_le_pow_left₀ (by positivity)
      (by linarith [add_one_le_exp (0.0015*d)]) 2
    _ = _ := by rw [sq, ← exp_add]; congr 1; ring

theorem size {d m : ℝ} (hd : 1000000 ≤ d) (hm : m ≤ exp (0.01*d) + 1) :
    m ≤ exp (0.013*d) := by
  have h := mul_le_mul_of_nonneg_left (linear hd) (exp_pos (0.01*d)).le
  rw [← exp_add, show (0.01 : ℝ)*d + 0.003*d = 0.013*d by ring] at h
  linarith only [h, hm, add_one_le_exp (0.01*d), hd,
    mul_le_mul_of_nonneg_left hd (exp_pos (0.01*d)).le]

theorem discard {d m N : ℝ} (hd : 1000000 ≤ d) (hm : m ≤ exp (0.013*d))
    (hN : exp (0.4*d) ≤ N) :
    m*(d^2+1)*exp (0.0001*d) ≤ N/2000 := by
  have hd0 : 0 < d := by linarith
  have hg : (d^2+1)*2000 ≤ exp (0.009*d) := by
    calc
      _ ≤ d^3 := by
        have h := mul_le_mul_of_nonneg_right hd (sq_nonneg d)
        linarith [mul_le_mul_of_nonneg_right hd hd0.le]
      _ ≤ exp (0.003*d)^3 := pow_le_pow_left₀ hd0.le (linear hd) 3
      _ = _ := by rw [← exp_nat_mul]; congr 1; norm_num; ring
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2000)]
  calc
    _ = m * ((d^2+1)*2000) * exp (0.0001*d) := by ring
    _ ≤ exp (0.013*d) * exp (0.009*d) * exp (0.0001*d) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hm hg (by positivity) (exp_pos _).le) (exp_pos _).le
    _ ≤ exp (0.4*d) := by rw [← exp_add, ← exp_add, exp_le_exp]; linarith
    _ ≤ N := hN

theorem drift {d m : ℕ} (hmd : (m:ℝ)*d ≤ exp (0.02*(d:ℝ))) :
    (1 + exp (-0.1 * (d:ℝ)))^(m*d) ≤ exp 1 := by
  calc
    _ ≤ exp (exp (-0.1 * (d:ℝ)))^(m*d) := pow_le_pow_left₀ (by positivity)
      (by linarith only [add_one_le_exp (exp (-0.1 * (d:ℝ)))]) _
    _ ≤ exp 1 := by
      rw [← exp_nat_mul, exp_le_exp, Nat.cast_mul]
      refine (mul_le_mul_of_nonneg_right hmd (exp_pos _).le).trans ?_
      rw [← exp_add, exp_le_one_iff]
      linarith [Nat.cast_nonneg (α := ℝ) d]

theorem decay {d m : ℝ} (hd : 1000000 ≤ d) (hm : exp (0.01*d) ≤ m) :
    exp (-m * (1/2000)^2 / (8 * exp (0.0001*d)^2)) ≤ exp (-4*d) := by
  have hg : 128000000*d ≤ exp (0.0098*d) := by
    have hd0 : 0 < d := by linarith
    calc
      _ ≤ d^3 := by
        have h : 128000000 ≤ d^2 := by linarith [mul_le_mul_of_nonneg_right hd hd0.le]
        linarith only [mul_le_mul_of_nonneg_right h hd0.le]
      _ ≤ exp (0.003*d)^3 := pow_le_pow_left₀ hd0.le (linear hd) 3
      _ ≤ exp (0.0098*d) := by rw [← exp_nat_mul, exp_le_exp]; norm_num; linarith
  have h := mul_le_mul_of_nonneg_right hg (sq_nonneg (exp (0.0001*d)))
  rw [sq, ← exp_add, ← exp_add, show (0.0098:ℝ)*d + (0.0001*d + 0.0001*d) = 0.01*d by ring] at h
  rw [exp_le_exp, div_le_iff₀ (by positivity), sq (exp _)]
  rw [← exp_add]
  linarith only [h,hm]

theorem union {d N u v : ℝ} (hd : 1000000 ≤ d) (hN0 : 0 ≤ N) (hN : N ≤ exp d)
    (hu : u ≤ exp 1) (hv : v ≤ exp (-4*d)) (hv0 : 0 ≤ v) (hu0 : 0 ≤ u) :
    N^2 * (N * (u * (2*v))) ≤ 1/4 := by
  calc
    _ ≤ exp d ^ 2 * (exp d * (exp 1 * (2*exp (-4*d)))) := by
      exact mul_le_mul (pow_le_pow_left₀ hN0 hN 2)
        (mul_le_mul hN (mul_le_mul hu (mul_le_mul_of_nonneg_left hv (by norm_num))
          (by positivity) (exp_pos _).le) (by positivity) (exp_pos _).le) (by positivity)
        (sq_nonneg _)
    _ = 2 * exp (-(d-1)) := by
      rw [show -(d-1) = d + d + d + 1 + -4*d by ring]
      simp only [exp_add]
      ring
    _ ≤ 1/4 := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
      linarith [add_one_le_exp (d-1)]

end EmpNum

theorem emp_num {d : ℕ} {N : ℝ} (hd : 1000000 ≤ d) (hN : N = (2:ℝ)^(d-1)) :
    let m : ℕ := ⌈exp (0.01 * (d:ℝ))⌉₊
    let ρ := 1+exp (-0.1 * (d:ℝ))
    let M := exp (0.0001 * (d:ℝ))
    let t : ℝ := 1/2000
    1 ≤ m ∧ (m:ℝ)*d ≤ exp (0.02*d) ∧ (m:ℝ)*((d:ℝ)^2+1)*M ≤ N/2000 ∧
      N^2*(N * (ρ^(m*d) * (2*exp (-(m:ℝ)*t^2/(8*M^2))))) ≤ 1/4 := by
  have hd' : (1000000:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := Nat.cast_nonneg (α := ℝ) d
  obtain ⟨hl,hu⟩ := Ratio.cube_scale (d := d) (by omega)
  rw [← hN] at hl hu
  let m : ℕ := ⌈exp (0.01 * (d:ℝ))⌉₊
  have hmin : exp (0.01 * (d:ℝ)) ≤ (m:ℝ) := Nat.le_ceil _
  have hm : (m:ℝ) ≤ exp (0.013 * (d:ℝ)) :=
    EmpNum.size hd' (Nat.ceil_lt_add_one (exp_pos _).le).le
  have hmd : (m:ℝ)*d ≤ exp (0.02*(d:ℝ)) := by
    refine (mul_le_mul hm (EmpNum.linear hd') hd0 (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    linarith
  exact ⟨Nat.ceil_pos.mpr (exp_pos _), hmd, EmpNum.discard hd' hm hl,
    EmpNum.union hd' ((exp_pos _).le.trans hl) hu (EmpNum.drift hmd)
      (EmpNum.decay hd' hmin) (exp_pos _).le (by positivity)⟩

end Cube1035
end

/- HitNum -/
section
/-! Numerical estimates for the final one-label argument in §7. -/

namespace Cube1035
namespace HitNum

open Real

theorem exponential {d : ℝ} (hd : 10^14 ≤ d) :
    10*d ≤ exp (0.000001*d) := by
  have hd0 : 0 ≤ d := by linarith
  calc
    _ ≤ (0.0000005*d)^2 := by linarith only [mul_le_mul_of_nonneg_right hd hd0, hd0]
    _ ≤ exp (0.0000005*d)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (0.0000005*d)]) 2
    _ = _ := by rw [sq, ← exp_add]; congr 1; ring

theorem length {d m : ℝ} (hd : 10^14 ≤ d) (hm : m ≤ 2 * exp (0.000002*d)) :
    m*d ≤ exp (0.02*d) := by
  have hd0 : 0 ≤ d := by linarith
  calc
    _ ≤ 2 * exp (0.000002*d) * d := mul_le_mul_of_nonneg_right hm hd0
    _ = exp (0.000002*d) * (2*d) := by ring
    _ ≤ exp (0.000002*d) * exp (0.000001*d) :=
      mul_le_mul_of_nonneg_left (by linarith [exponential hd]) (exp_pos _).le
    _ ≤ _ := by rw [← exp_add, exp_le_exp]; linarith

theorem budget {d m N : ℝ} (hd : 10^14 ≤ d) (hm : m ≤ 2 * exp (0.000002*d))
    (hN : exp (0.4*d) ≤ N) :
    N * exp (-d/250000) * m + m * (d^2+1) ≤ 0.8 * N := by
  have hd0 : 0 ≤ d := by linarith
  have hn := (exp_pos _).trans_le hN
  have hl : N * exp (-d/250000) * m ≤ 0.4 * N := by
    have h0 : exp (-0.000002*d) ≤ 1/5 := by
      rw [neg_mul, exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (0.000002*d)])
    calc
      _ ≤ N * exp (-d/250000) * (2 * exp (0.000002*d)) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 2*N * exp (-0.000002*d) := by
        rw [show (-0.000002 : ℝ)*d = -d/250000 + 0.000002*d by ring, exp_add]
        ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left h0 hn.le]
  have hr : m * (d^2+1) ≤ 0.4 * N := by
    have hsq : (10*d)^2 ≤ exp (0.000002*d) := by
      have h := pow_le_pow_left₀ (by positivity) (exponential hd) 2
      rw [sq (exp _), ← exp_add, show (0.000001:ℝ)*d + 0.000001*d = 0.000002*d by ring] at h
      exact h
    have hpoly : 2 * (d^2+1) ≤ 0.4 * exp (0.000002*d) := by
      linarith [sq_nonneg (d-1)]
    calc
      _ ≤ 2 * exp (0.000002*d) * (d^2+1) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = 2 * (d^2+1) * exp (0.000002*d) := by ring
      _ ≤ 0.4 * exp (0.000002*d) * exp (0.000002*d) :=
        mul_le_mul_of_nonneg_right hpoly (exp_pos _).le
      _ ≤ _ := by
        rw [mul_assoc, ← exp_add]
        exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr (by linarith)).trans hN) (by norm_num)
  linarith only [hl,hr]

theorem all_miss {d N : ℝ} {m t : ℕ} (hd : 10^14 ≤ d) (hN : 0 < N) (hn : N ≤ exp d)
    (hm : exp (0.000002*d) ≤ m) (ht : (t:ℝ) ≤ exp (0.02*d)) :
    N * (N * ((1+exp (-0.1*d))^t *
      exp (-(m:ℝ)*((1/2)*exp (-0.000001*d))))) ≤ 1/4 := by
  have hd0 : 0 ≤ d := by linarith
  have hp : (1+exp (-0.1*d))^t ≤ exp 1 := by
    calc
      _ ≤ (exp (exp (-0.1*d)))^t := pow_le_pow_left₀ (by positivity)
        (by linarith only [add_one_le_exp (exp (-0.1*d))]) _
      _ ≤ _ := by
        rw [← exp_nat_mul, exp_le_exp]
        apply (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans
        rw [← exp_add]
        exact (exp_le_exp.mpr (show 0.02*d + -0.1*d ≤ 0 by linarith)).trans_eq exp_zero
  have ht' : exp (-(m:ℝ)*((1/2)*exp (-0.000001*d))) ≤ exp (-5*d) := by
    apply exp_le_exp.mpr
    have hz := mul_le_mul_of_nonneg_right hm (exp_pos (-0.000001*d)).le
    rw [← exp_add, show (0.000002:ℝ)*d + -0.000001*d = 0.000001*d by ring] at hz
    linarith only [hz, exponential hd]
  have hh : N*N ≤ exp d * exp d := mul_self_le_mul_self hN.le hn
  rw [← mul_assoc N]
  calc
    _ ≤ exp d * exp d * (exp 1 * exp (-5*d)) :=
      mul_le_mul hh (mul_le_mul hp ht' (exp_pos _).le (exp_pos _).le)
        (by positivity) (by positivity)
    _ ≤ exp (-3) := by simp only [← exp_add,exp_le_exp]; linarith
    _ ≤ _ := by
      rw [exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 3])

end HitNum

open Real Filter

theorem hit_num_of_ge {d : ℕ} (hd : 10^14 ≤ d) :
    let N := (2 : ℝ)^(d-1)
    let m := ⌈exp (0.000002*d)⌉₊
    let ρ := 1 + exp (-0.1*d)
    let L := N * exp (-(d:ℝ)/250000)
    let a := (1/2 : ℝ) * exp (-0.000001*d)
    1 ≤ m ∧ (m:ℝ)*d ≤ exp (0.02*d) ∧
      L*m + (m:ℝ)*((d:ℝ)^2+1) ≤ 0.8*N ∧
      N*(N*(ρ^(m*d) * exp (-(m:ℝ)*a))) ≤ 1/4 := by
  intro N m ρ L a
  have hd' : (10:ℝ)^14 ≤ d := by exact_mod_cast hd
  have hml : exp (0.000002*d) ≤ (m:ℝ) := Nat.le_ceil _
  have hmu : (m:ℝ) ≤ 2 * exp (0.000002*d) := by
    have hf : (m:ℝ) < exp (0.000002*d) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
    linarith only [hf,hd',add_one_le_exp (0.000002*d)]
  have hmp : 0 < (m:ℝ) := lt_of_lt_of_le (exp_pos _) hml
  have hm : 0 < m := by exact_mod_cast hmp
  have hlen := HitNum.length hd' hmu
  obtain ⟨hN₁,hN₂⟩ := Ratio.cube_scale (d := d) (by omega)
  refine ⟨hm,hlen,HitNum.budget hd' hmu hN₁,?_⟩
  exact HitNum.all_miss (t := m*d) hd' (by positivity) hN₂ hml (by rw [Nat.cast_mul]; exact hlen)

theorem hit_num : ∀ᶠ d : ℕ in Filter.atTop,
    let N := (2 : ℝ)^(d-1)
    let m := ⌈exp (0.000002*d)⌉₊
    let ρ := 1 + exp (-0.1*d)
    let L := N * exp (-(d:ℝ)/250000)
    let a := (1/2 : ℝ) * exp (-0.000001*d)
    1 ≤ m ∧ (m:ℝ)*d ≤ exp (0.02*d) ∧
      L*m + (m:ℝ)*((d:ℝ)^2+1) ≤ 0.8*N ∧
      N*(N*(ρ^(m*d) * exp (-(m:ℝ)*a))) ≤ 1/4 :=
  (eventually_ge_atTop (10^14 : ℕ)).mono fun _ h => hit_num_of_ge h

end Cube1035
end

/- Select -/
section
namespace Cube1035.Rows
open Height Finset Equiv
variable {Ω B : Type} [Fintype Ω] [Fintype B]

theorem select_three (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (h1 : ∑ o, w o = 1)
    (A C : B → Ω → Prop) (D : B × B → Ω → Prop)
    (hA : ∑ b, mass w (A b) ≤ 1/4) (hC : ∑ b, mass w (C b) ≤ 1/4)
    (hD : ∑ p, mass w (D p) ≤ 1/4) :
    ∃ o, 0 < w o ∧ (∀ b, ¬ A b o) ∧ (∀ b, ¬ C b o) ∧ (∀ p, ¬ D p o) := by
  classical
  by_contra h
  let a := fun o => ∃ b, A b o
  let c := fun o => ∃ b, C b o
  let d := fun o => ∃ p, D p o
  have ha : mass w a ≤ 1/4 :=
    (mass_cover w hw univ a A fun _ ⟨b,hb⟩ => ⟨b,mem_univ _,hb⟩).trans hA
  have hc : mass w c ≤ 1/4 :=
    (mass_cover w hw univ c C fun _ ⟨b,hb⟩ => ⟨b,mem_univ _,hb⟩).trans hC
  have hd : mass w d ≤ 1/4 :=
    (mass_cover w hw univ d D fun _ ⟨p,hp⟩ => ⟨p,mem_univ _,hp⟩).trans hD
  have he : ∑ o, w o ≤ mass w a + mass w c + mass w d := by
    unfold mass
    rw [←sum_add_distrib,←sum_add_distrib]
    refine sum_le_sum fun o _ => ?_
    have ho := hw o
    split <;> split <;> split <;> try linarith only [ho]
    rename_i h1' h2' h3'
    by_cases hw' : 0 < w o
    · exact False.elim (h ⟨o,hw',not_exists.mp h1',not_exists.mp h2',not_exists.mp h3'⟩)
    linarith
  linarith

variable {n : ℕ}

/-- Local normalized observable, before multiplying by the base mass μ(c)/N. -/
noncomputable def entry (μ : Right n → ℝ)
    (o : Observation (Right n)) (b c : Right n) : ℝ :=
  o.weight n μ b c / base μ (b,c)

theorem center_entry (μ : Right n → ℝ) (b c : Right n) (hpos : 0 < μ c)
    (obs : Right n → Observation (Right n)) (Z : Right n → ℝ)
    (h : |∑ v, (entry μ (obs v) b c - Z v)| ≤ (Fintype.card (Right n):ℝ) / 1000) :
    |(∑ v, (obs v).weight n μ b c) - (∑ v, Z v) * base μ (b,c)| ≤ μ c / 1000 := by
  have he : Nonempty (Right n) := ⟨b⟩
  have hN : 0 < (Fintype.card (Right n):ℝ) := by positivity
  have hq : 0 < base μ (b,c) := div_pos hpos hN
  have hmul := mul_le_mul_of_nonneg_right h hq.le
  rw [←abs_of_pos hq,←abs_mul] at hmul
  simp_rw [sum_mul,sub_mul,entry,div_mul_cancel₀ _ hq.ne',sum_sub_distrib] at hmul
  rw [sum_mul]
  apply hmul.trans
  rw [abs_of_pos hq,base]
  dsimp
  field_simp
  exact le_rfl


theorem card_right (hn : 0 < n) : (Fintype.card (Right n) : ℝ) = (2:ℝ)^(n-1) := by
  have h : (2:ℕ) * Fintype.card (Right n) = 2 * 2^(n-1) := by
    rw [twice_right hn, ←pow_succ',Nat.sub_add_cancel hn]
  exact_mod_cast Nat.eq_of_mul_eq_mul_left (by decide : 0 < (2:ℕ)) h

noncomputable def rho (n : ℕ) : ℝ := 1 + Real.exp (-0.1 * (n:ℝ))

def Sampling (P : Left n → Left n → ℝ) :=
  ∀ m : ℕ, (m:ℝ)*n ≤ Real.exp (0.02 * (n:ℝ)) → Controls P m (rho n)

theorem hit_total {P : Left n → Left n → ℝ} (hd : 10^14 ≤ n)
    (hp : ∀ x y, 0 ≤ P x y) (hr : ∀ b, ∑ a, P b a = 1) (hb : Sampling P)
    (R : Left n → Right n → Prop)
    (h : ∀ b, ∃ s : Finset (Right n), 0.8*(Fintype.card (Right n):ℝ) ≤ s.card ∧
      ∀ v ∈ s, (1/2:ℝ) * Real.exp (-0.000001*n) ≤ access P R v b) :
    (∑ b : Right n, mass (law P) (fun π =>
      ((univ.filter fun v => b ∈ lists R π.toEmbedding v).card:ℝ) <
        (Fintype.card (Right n):ℝ) * Real.exp (-(n:ℝ)/250000))) ≤ 1/4 := by
  have hN := card_right (n := n) (by omega)
  obtain ⟨hm,hlen,hbudget,hmiss⟩ := hit_num_of_ge hd
  rw [←hN] at hbudget hmiss
  let m := ⌈Real.exp (0.000002*n)⌉₊
  let a := (1/2:ℝ) * Real.exp (-0.000001*n)
  calc
    _ ≤ ∑ _b : Right n, (Fintype.card (Right n):ℝ) *
        ((rho n)^(m*n) * Real.exp (-(m:ℝ)*a)) := by
      refine sum_le_sum fun b _ => ?_
      obtain ⟨s,hs,ha⟩ := h b
      exact access_tail hp hr hm (by unfold rho; positivity) (hb _ hlen) R b s ha
        (hbudget.trans hs)
    _ ≤ _ := by rw [sum_const,card_univ,nsmul_eq_mul]; exact hmiss


lemma mass_mono (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o)
    {p q : Ω → Prop} (h : ∀ o, p o → q o) : mass w p ≤ mass w q := by
  classical
  unfold mass
  apply sum_le_sum
  intro o _
  by_cases hp : p o
  · simp [hp,h o hp]
  · simp only [ite_eq_right hp]
    split
    · exact hw o
    · exact le_rfl

theorem empirical_total {P : Left n → Left n → ℝ} (hd : 1000000 ≤ n)
    (hp : ∀ x y, 0 ≤ P x y) (hr : ∀ b, ∑ a, P b a = 1) (hb : Sampling P)
    (F : Right n × Right n → Right n → (Left n → Left n) → ℝ)
    (hs : ∀ p v, Reads (neigh v) (F p v))
    (hc : ∀ p v, ∑ x, product P x * F p v x = 0)
    (hM : ∀ p v x, |F p v x| ≤ Real.exp (0.0001*(n:ℝ))) :
    (∑ p, mass (law P) (fun π =>
      (Fintype.card (Right n):ℝ)/1000 < |∑ v, F p v π|)) ≤ 1/4 := by
  let N := (Fintype.card (Right n):ℝ)
  let m := ⌈Real.exp (0.01*(n:ℝ))⌉₊
  let M := Real.exp (0.0001*(n:ℝ))
  let t : ℝ := 1/2000
  obtain ⟨hm,hlen,hrem,htot⟩ := emp_num hd (card_right (n := n) (by omega))
  have ht : 0 < t := by unfold t; norm_num
  have htM : t ≤ M := by
    unfold t M
    linarith [Real.add_one_le_exp (0.0001*(n:ℝ)), Nat.cast_nonneg (α := ℝ) n]
  have hdiscard : N*t + (m:ℝ)*((n:ℝ)^2+1)*M ≤ N/1000 := by
    unfold N m M t
    linarith only [hrem]
  calc
    _ ≤ ∑ _ : Right n × Right n, N * ((rho n)^(m*n) *
        (2*Real.exp (-(m:ℝ)*t^2/(8*M^2)))) := by
      refine sum_le_sum fun p _ => ?_
      refine (mass_mono _ (law_nonneg P hp) ?_).trans
        (empirical hp hr hm (by unfold rho; positivity) (hb _ hlen) (F p) (hs p) ht htM
          (hc p) (hM p))
      exact fun _ h => lt_of_le_of_lt hdiscard h
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,←sq]
      exact htot

end Cube1035.Rows
end

/- Compare -/
section
/-! Independent row comparisons on a set of observations, equation (28) of
https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1035-spanning-hypercube/proof.md -/
namespace Cube1035.Rows

open Finset

private theorem power_upper {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (d : ℕ) :
    (1 - (d : ℝ) * a) * (1+a)^d ≤ 1 := by
  have lo : 1 - (d : ℝ) * a ≤ (1-a)^d := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (show -2 ≤ -a by linarith) d
  refine (mul_le_mul_of_nonneg_right lo (by positivity : 0 ≤ (1+a)^d)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith)

theorem small_error_pow {d : ℕ} (hd : 2 ≤ d) :
    999/1000 ≤ (1 - 1/(d : ℝ)^30)^d ∧ (1 + 1/(d : ℝ)^30)^d ≤ 1001/1000 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : 1 ≤ (d : ℝ) := by linarith
  have h₀ : 0 < (d : ℝ) := by linarith
  have ht : 1/(d : ℝ)^30 ≤ 1 := (div_le_iff₀ (by positivity)).mpr
    (by rw [one_mul]; exact one_le_pow₀ h₁)
  have he : (d : ℝ) * (1/(d : ℝ)^30) ≤ 1/2000 := by
    rw [← mul_div_assoc,mul_one]
    apply (div_le_iff₀ (by positivity)).mpr
    have hh : (2000 : ℝ) ≤ (d : ℝ)^29 :=
      (show (2000 : ℝ) ≤ 2^29 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hd' 29)
    linarith only [mul_le_mul_of_nonneg_left hh h₀.le]
  constructor
  · have h := one_add_mul_le_pow (show -2 ≤ -(1/(d : ℝ)^30) by linarith) d
    rw [← sub_eq_add_neg] at h
    linarith only [h,he]
  · have hl : 1999/2000 ≤ 1 - (d : ℝ) * (1/(d : ℝ)^30) := by linarith
    have h := (mul_le_mul_of_nonneg_right hl
      (by positivity : 0 ≤ (1 + 1/(d : ℝ)^30)^d)).trans (power_upper (by positivity) ht d)
    linarith only [h]

theorem rho_correction {d : ℕ} (hd : 1600 ≤ d) :
    0 ≤ ((1+Real.exp (-0.1*d)) * (1+1/(d : ℝ)^30))^d ∧
    ((1+Real.exp (-0.1*d)) * (1+1/(d : ℝ)^30))^d ≤ 2 := by
  have hd' : (1600 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : 0 < (d : ℝ) := by linarith
  have h : 4*(d : ℝ) ≤ Real.exp (0.1*d) := by
    calc
      _ ≤ (0.05*(d : ℝ))^2 := by linarith [mul_le_mul_of_nonneg_left hd' hd₀.le]
      _ ≤ (Real.exp (0.05*d))^2 :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (0.05*d)]) 2
      _ = _ := by rw [sq,← Real.exp_add]; congr 1; ring
  have ha : (d : ℝ) * Real.exp (-0.1*d) ≤ 1/4 := by
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
  have hr := power_upper (Real.exp_pos (-0.1*d)).le
    (Real.exp_le_one_iff.mpr (by linarith)) d
  have hρ : (1+Real.exp (-0.1*d))^d ≤ 4/3 := by
    have h₀ : 0 ≤ (1+Real.exp (-0.1*d))^d := by positivity
    linarith only [hr,mul_le_mul_of_nonneg_right ha h₀]
  refine ⟨by positivity,?_⟩
  rw [mul_pow]
  exact (mul_le_mul hρ (small_error_pow (by omega : 2 ≤ d)).2
    (by positivity) (by norm_num)).trans (by norm_num)


variable {B : Type} [Fintype B] [DecidableEq B]

/-- Only the observed rows contribute multiplicative losses. -/
theorem compare_rows (p phat P : B → B → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hP : ∀ i a, 0 ≤ P i a)
    (hp1 : ∀ i, ∑ a, p i a = 1) (hh1 : ∀ i, ∑ a, phat i a = 1) (hP1 : ∀ i, ∑ a, P i a = 1)
    {α β : ℝ} (hα : 0 ≤ α)
    (h : ∀ i a, α * p i a ≤ P i a ∧ P i a ≤ β * phat i a)
    (F : (B → B) → ℝ) (hf : ∀ x, 0 ≤ F x) (S : Finset B) (hF : Reads S F) :
    α^S.card * (∑ x, product p x * F x) ≤ (∑ x, product P x * F x) ∧
    (∑ x, product P x * F x) ≤ β^S.card * (∑ x, product phat x * F x) := by
  let G := fun y : ↥S → B => F (fun b => if h : b ∈ S then y ⟨b,h⟩ else b)
  have he (x : B → B) : G (fun i => x i.val) = F x :=
    hF _ _ fun b hb => by simp [hb]
  have project (Q : B → B → ℝ) (hQ : ∀ i, ∑ a, Q i a = 1) :
      (∑ x, product Q x * F x) = ∑ y : ↥S → B, (∏ i : ↥S, Q i.val (y i)) * G y := by
    simpa only [he] using projected_sum hQ S G
  rw [project p hp1,project phat hh1,project P hP1,Finset.mul_sum,Finset.mul_sum]
  have hG (y) : 0 ≤ G y := hf _
  constructor
  · refine sum_le_sum fun y _ => ?_
    have lo := prod_le_prod₀ (s := univ) (fun i _ => mul_nonneg hα (hp i.val (y i)))
      (fun i _ => (h i.val (y i)).1)
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_coe] at lo
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right lo (hG y)
  · refine sum_le_sum fun y _ => ?_
    have hi := prod_le_prod₀ (s := univ) (fun i _ => hP i.val (y i))
      (fun i _ => (h i.val (y i)).2)
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_coe] at hi
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hi (hG y)

/-- Compare the corrected row law with the original and comparison laws
at the cube neighbors, §7 equation (28), using (14). -/
theorem compare (p phat P : B → B → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hh : ∀ i a, 0 ≤ phat i a) (hP : ∀ i a, 0 ≤ P i a)
    (hp1 : ∀ i, ∑ a, p i a = 1) (hh1 : ∀ i, ∑ a, phat i a = 1) (hP1 : ∀ i, ∑ a, P i a = 1)
    {d : ℕ} (hd : 2 ≤ d)
    (h14 : ∀ i a, (1-1/(d : ℝ)^30) * p i a ≤ P i a ∧
      P i a ≤ (1+1/(d : ℝ)^30) * phat i a)
    (F : (B → B) → ℝ) (hf : ∀ x, 0 ≤ F x) (S : Finset B) (hc : S.card = d) (hF : Reads S F) :
    999/1000 * (∑ x, product p x * F x) ≤ (∑ x, product P x * F x) ∧
    (∑ x, product P x * F x) ≤ 1001/1000 * (∑ x, product phat x * F x) := by
  have hd₁ : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hα : 0 ≤ 1-1/(d : ℝ)^30 :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (one_le_pow₀ hd₁) |>.trans (by norm_num))
  have h := compare_rows p phat P hp hP hp1 hh1 hP1 hα h14 F hf S hF
  rw [hc] at h
  obtain ⟨lo,hi⟩ := small_error_pow hd
  exact ⟨(mul_le_mul_of_nonneg_right lo (sum_nonneg fun x _ =>
    mul_nonneg (product_nonneg hp x) (hf x))).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right hi (sum_nonneg fun x _ =>
      mul_nonneg (product_nonneg hh x) (hf x)))⟩


end Cube1035.Rows
end

/- Correct -/
section
namespace Cube1035.Rows
open Finset Equiv Height

variable {n : ℕ}
abbrev Mat (n : ℕ) := Left n → Left n → ℝ
abbrev Data (n : ℕ) := Right n → (Left n → Left n) → Observation (Right n)

structure Corrected (p q P : Mat n) : Prop where
  pos : ∀ i a, 0 ≤ p i a
  posq : ∀ i a, 0 ≤ q i a
  posP : ∀ i a, 0 ≤ P i a
  row : ∀ i, ∑ a, p i a = 1
  rowq : ∀ i, ∑ a, q i a = 1
  rowP : ∀ i, ∑ a, P i a = 1
  colP : ∀ a, ∑ i, P i a = 1
  bound : ∀ i a, (1-1/(n : ℝ)^30) * p i a ≤ P i a ∧
    P i a ≤ (1+1/(n : ℝ)^30) * q i a
  sample : Sampling P

variable {p q P : Mat n}

theorem Corrected.test (h : Corrected p q P) (hd : 2 ≤ n)
    (v : Right n) (F : (Left n → Left n) → ℝ)
    (hf : ∀ x, 0 ≤ F x) (hF : Reads (neigh v) F) :
    999/1000 * (∑ x, product p x * F x) ≤ (∑ x, product P x * F x) ∧
    (∑ x, product P x * F x) ≤ 1001/1000 * (∑ x, product q x * F x) :=
  compare p q P h.pos h.posq h.posP h.row h.rowq h.rowP hd h.bound
    F hf _ (card_neigh v) hF

theorem Corrected.event (h : Corrected p q P) (hd : 2 ≤ n)
    (v : Right n) (H : (Left n → Left n) → Prop) (hH : LocalEvent (neigh v) H) :
    999/1000 * mass (product p) H ≤ mass (product P) H ∧
    mass (product P) H ≤ 1001/1000 * mass (product q) H := by
  classical
  let F := fun x => if H x then (1:ℝ) else 0
  have hF : Reads (neigh v) F := fun x y e => by simp [F,hH x y e]
  simpa [mass,F] using h.test hd v F (fun _ => by unfold F; split <;> norm_num) hF

theorem Corrected.hit (h : Corrected p q P) (hd : 10^14 ≤ n)
    (R : Left n → Right n → Prop)
    (h13 : ∀ b, ∃ s : Finset (Right n), 0.8*(Fintype.card (Right n):ℝ) ≤ s.card ∧
      ∀ v ∈ s, Real.exp (-0.000001*n) ≤ access p R v b) :
    (∑ b : Right n, mass (law P) (fun π =>
      ((univ.filter fun v => b ∈ lists R π.toEmbedding v).card:ℝ) <
        (Fintype.card (Right n):ℝ) * Real.exp (-(n:ℝ)/250000))) ≤ 1/4 := by
  refine hit_total hd h.posP h.rowP h.sample R fun b => ?_
  obtain ⟨s,hs,ha⟩ := h13 b
  refine ⟨s,hs,fun v hv => ?_⟩
  have hx := (h.event (by omega) v _ (sees_local R b v)).1
  rw [access_mass p h.row,access_mass P h.rowP] at hx
  linarith only [hx,ha v hv,Real.exp_pos (-(0.000001:ℝ)*n)]

lemma mass_nonneg {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o)
    (H : Ω → Prop) : 0 ≤ mass w H := by
  unfold mass
  refine sum_nonneg fun o _ => ?_
  split
  · exact hw o
  · exact le_rfl

theorem Corrected.bad (h : Corrected p q P) (hd : 10^14 ≤ n)
    (H : Right n → (Left n → Left n) → Prop)
    (hs : ∀ v, LocalEvent (neigh v) (H v))
    (ht : ∑ v, mass (product q) (H v) ≤ 1/100) :
    (∑ v, mass (law P) (fun π => H v π)) ≤ 1/4 := by
  have hρ : 0 ≤ rho n := by unfold rho; positivity
  have hsize : (1:ℝ)*n ≤ Real.exp (0.02*(n:ℝ)) := by
    have hn : (100000:ℝ) ≤ n := by exact_mod_cast (show 100000 ≤ n by omega)
    have h1 := Real.add_one_le_exp (0.01*(n:ℝ))
    rw [show (0.02:ℝ)*n = 0.01*n + 0.01*n by ring, Real.exp_add]
    nlinarith [Real.exp_pos (0.01*(n:ℝ))]
  have hh (v : Right n) : mass (law P) (fun π => H v π) ≤ 2 * mass (product q) (H v) := by
    have hsam := h.sample 1 (by simpa using hsize) (neigh v) (by simp)
    have htrans := transfer_mass h.rowP _ _ hsam (H v) (hs v)
    rw [card_neigh] at htrans
    have ha : 0 ≤ 1 - 1/(n:ℝ)^30 := by
      have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ hn) |>.trans
        (by norm_num))
    classical
    let F := fun x => if H v x then (1:ℝ) else 0
    have hF : Reads (neigh v) F := fun x y e => by simp [F,hs v x y e]
    have hu := (compare_rows p q P h.pos h.posP h.row h.rowq h.rowP ha h.bound F
      (fun _ => by unfold F; split <;> norm_num) _ hF).2
    have hu' : mass (product P) (H v) ≤ (1+1/(n:ℝ)^30)^n * mass (product q) (H v) := by
      simpa [mass,F] using hu
    refine (htrans.trans (mul_le_mul_of_nonneg_left hu' (pow_nonneg hρ n))).trans ?_
    rw [← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right (rho_correction (by omega : 1600 ≤ n)).2
      (mass_nonneg _ (product_nonneg h.posq) _)
  refine (sum_le_sum (fun v _ => hh v)).trans ?_
  rw [←mul_sum]
  linarith

end Cube1035.Rows
end

/- Realize -/
section
namespace Cube1035.Rows
open Finset Equiv Height
variable {n : ℕ}
variable {p q P : Mat n}

noncomputable def allowed (R : Left n → Right n → Prop) (v : Right n)
    (x : Left n → Left n) : Finset (Right n) := by
  classical
  exact univ.filter fun b => sees R b v x

lemma allowed_eq (R : Left n → Right n → Prop) (v : Right n) (π : Perm (Left n)) :
    allowed R v π = lists R π.toEmbedding v := by
  classical
  ext b
  simp only [allowed,mem_filter,mem_univ,true_and,sees_lists]

def validFailure (R : Left n → Right n → Prop) (μ : Right n → ℝ)
    (o : Data n) (v : Right n) (x : Left n → Left n) :=
  ¬ (o v x).Valid n μ (allowed R v x)

def OnNeighbors (o : Data n) :=
  ∀ v x y, (∀ i ∈ neigh v, x i = y i) → o v x = o v y

lemma failure_local (R : Left n → Right n → Prop) (μ : Right n → ℝ)
    (o : Data n) (ho : OnNeighbors o) (v : Right n) :
    LocalEvent (neigh v) (validFailure R μ o v) := by
  intro x y h
  have he : allowed R v x = allowed R v y := by
    classical
    ext b
    simp only [allowed,mem_filter,sees_local R b v x y h]
  unfold validFailure
  rw [ho v x y h,he]

noncomputable def mean (p : Mat n) (o : Data n) (μ : Right n → ℝ)
    (b c v : Right n) :=
  ∑ x, product p x * entry μ (o v x) b c

noncomputable def expected (p : Mat n) (o : Data n) (μ : Right n → ℝ)
    (b c : Right n) :=
  (∑ v, mean p o μ b c v) * base μ (b,c)

noncomputable def centered (P : Mat n) (o : Data n) (μ : Right n → ℝ)
    (bc : Right n × Right n) (v : Right n) (x : Left n → Left n) :=
  entry μ (o v x) bc.1 bc.2 - mean P o μ bc.1 bc.2 v

def Bounded (o : Data n) (μ : Right n → ℝ) :=
  ∀ v x b c, 0 ≤ entry μ (o v x) b c ∧
    entry μ (o v x) b c ≤ Real.exp (0.0001*(n:ℝ))

theorem Corrected.means (h : Corrected p q P) (hd : 2 ≤ n) (μ : Right n → ℝ)
    (hμ : ∀ c, 0 < μ c) (o : Data n) (ho : OnNeighbors o) (hb : Bounded o μ)
    (b c : Right n) :
    999/1000 * expected p o μ b c ≤ expected P o μ b c ∧
    expected P o μ b c ≤ 1001/1000 * expected q o μ b c := by
  have hbase : 0 ≤ base μ (b,c) := div_nonneg (hμ c).le (Nat.cast_nonneg _)
  have hcomp (v) : 999/1000 * mean p o μ b c v ≤ mean P o μ b c v ∧
      mean P o μ b c v ≤ 1001/1000 * mean q o μ b c v :=
    h.test hd v (fun x => entry μ (o v x) b c) (fun x => (hb v x b c).1)
      (fun x y hy => congrArg (fun z => entry μ z b c) (ho v x y hy))
  unfold expected
  rw [←mul_assoc,←mul_assoc (1001/1000:ℝ),mul_sum,mul_sum (a := 1001/1000)]
  exact ⟨mul_le_mul_of_nonneg_right (sum_le_sum fun v _ => (hcomp v).1) hbase,
    mul_le_mul_of_nonneg_right (sum_le_sum fun v _ => (hcomp v).2) hbase⟩

theorem Corrected.concentrates (h : Corrected p q P) (hd : 10^14 ≤ n)
    (μ : Right n → ℝ) (o : Data n) (ho : OnNeighbors o) (hb : Bounded o μ) :
    (∑ bc, mass (law P) (fun π => (Fintype.card (Right n):ℝ)/1000 <
      |∑ v, centered P o μ bc v π|)) ≤ 1/4 := by
  have hw := product_nonneg h.posP
  have hw1 := product_sum h.rowP
  refine empirical_total (by omega) h.posP h.rowP h.sample (centered P o μ) ?_ ?_ ?_
  · intro bc v x y he
    unfold centered
    rw [ho v x y he]
  · intro bc v
    unfold centered
    simp_rw [mul_sub,sum_sub_distrib,←sum_mul,hw1,one_mul]
    exact sub_self _
  · intro bc v x
    have hlo : 0 ≤ mean P o μ bc.1 bc.2 v :=
      sum_nonneg fun y _ => mul_nonneg (hw y) (hb v y _ _).1
    have hup : mean P o μ bc.1 bc.2 v ≤ Real.exp (0.0001*(n:ℝ)) := by
      refine le_trans (sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hb v y bc.1 bc.2).2 (hw y)) ?_
      rw [←sum_mul,hw1,one_mul]
    unfold centered
    rw [abs_le]
    obtain ⟨h1,h2⟩ := hb v x bc.1 bc.2
    constructor <;> linarith


/-- At this point all auxiliary data are fixed. No odd permutation has
been chosen. Tests (27) use the two independent observation laws. -/
structure Tests (R : Left n → Right n → Prop) (μ : Right n → ℝ)
    (E : Right n → Right n → ℝ) (p q : Mat n) (o : Data n) : Prop where
  localData : OnNeighbors o
  bounded : Bounded o μ
  exception : ∑ v, mass (product q) (validFailure R μ o v) ≤ 1/100
  access13 : ∀ b, ∃ s : Finset (Right n), 0.8*(Fintype.card (Right n):ℝ) ≤ s.card ∧
    ∀ v ∈ s, Real.exp (-0.000001*n) ≤ access p R v b
  original27 : ∀ b c, E b c - μ c / 1000 ≤ expected p o μ b c
  comparison27 : ∃ Ehat : Right n → Right n → ℝ,
    (∀ b c, Ehat b c ≤ 1001/1000 * μ c) ∧
    (∀ b c, expected q o μ b c ≤ Ehat b c + μ c / 1000)

theorem Corrected.realize (h : Corrected p q P) (hd : 10^14 ≤ n)
    (R : Left n → Right n → Prop) (μ : Right n → ℝ) (hμ : ∀ c, 0 < μ c)
    (E : Right n → Right n → ℝ) (o : Data n) (ht : Tests R μ E p q o) :
    Realized R μ E := by
  have ha := h.bad hd _ (failure_local R μ o ht.localData) ht.exception
  have hc := h.hit hd R ht.access13
  have hd' := h.concentrates hd μ o ht.localData ht.bounded
  obtain ⟨π,_,hv,hg,hz⟩ := select_three (law P) (law_nonneg P h.posP)
    (sum_law P h.posP h.rowP h.colP) _ _ _ ha hc hd'
  obtain ⟨Ehat,hu,hh⟩ := ht.comparison27
  have hcomp := h.means (by omega) μ hμ o ht.localData ht.bounded
  refine ⟨π.toEmbedding, (fun v => o v π), ?_, (fun b => le_of_not_gt (hg b)),
    Ehat, expected p o μ, expected q o μ, expected P o μ, hu, ht.original27,hh,
    (fun b c => (hcomp b c).1),(fun b c => (hcomp b c).2),?_⟩
  · intro v
    rw [←allowed_eq]
    exact not_not.mp (hv v)
  · intro b c
    exact center_entry μ b c (hμ c) (fun v => o v π) (mean P o μ b c)
      (le_of_not_gt (hz (b,c)))

end Cube1035.Rows
end

/- Bridge -/
section
namespace Cube1035.Rows
open Finset Transport Balance
variable {n : ℕ}

/-- Fixed-data estimates needed for the transportation step: (9), (12)
and the common-support estimate of Section 3. -/
structure Overlaps (p : Mat n) (Δ : Left n → ℝ) (t : ℝ) : Prop where
  ht : 0 < t
  ht' : t ≤ (n:ℝ) / Fintype.card (Left n)
  hp : ∀ u a, 0 ≤ p u a
  hrow : ∀ u, ∑ a, p u a = 1
  hΔ : ∀ a, 0 ≤ Δ a
  hΔ' : (∑ a, Δ a) ≤ 2 * Fintype.card (Left n) / (n:ℝ)^40
  hcol : ∀ a, 1 - Δ a ≤ ∑ u, p u a ∧ (∑ u, p u a) ≤ 1 + 2 / (n:ℝ)^40
  hover : ∀ a b, ∃ T : Finset (Left n), 1 ≤ t * (T.card : ℝ) ∧
    ∀ u ∈ T, 1 / ((n:ℝ)*Fintype.card (Left n)) ≤ p u a ∧
      1 / ((n:ℝ)*Fintype.card (Left n)) ≤ p u b
  hh : ∀ u a, comparison p Δ t u a ≤ Real.exp (0.000002 * (n:ℝ)) / Fintype.card (Left n)

theorem Overlaps.corrected {p : Mat n} {Δ : Left n → ℝ} {t : ℝ}
    (h : Overlaps p Δ t) (hd : 40000 ≤ n) :
    ∃ P : Mat n, Corrected p (comparison p Δ t) P := by
  have hn : 0 < n := by omega
  have hN : (Fintype.card (Left n) : ℝ) = (2:ℝ)^(n-1) := by
    rw [balanced hn, card_right hn]
  have hN' : 0 < (Fintype.card (Left n) : ℝ) := by rw [hN]; positivity
  have : Nonempty (Left n) := Fintype.card_pos_iff.mp (by exact_mod_cast hN')
  have hd' : (2000:ℝ) ≤ n := by exact_mod_cast (show 2000 ≤ n by omega)
  obtain ⟨P,hP,hr,hc,h14,_,hmax,hgram⟩ := of_overlaps p Δ hd' hN' h.ht h.ht'
    h.hp h.hrow h.hΔ h.hΔ' h.hcol h.hover h.hh
  have hboost (u a) : 0 ≤ boosted p Δ t u a := by
    unfold boosted
    refine add_nonneg (h.hp u a) ?_
    split
    · exact mul_nonneg h.ht.le (h.hΔ _)
    · exact le_rfl
  refine ⟨P,h.hp,?_,hP,h.hrow,?_,hr,hc,h14,?_⟩
  · exact fun u a => div_nonneg (hboost u a) (sum_nonneg fun i _ => hboost u i)
  · exact fun u => (comparison_row p Δ h.ht h.hΔ le_rfl u (h.hp u) (h.hrow u)).1
  · intro m hm S hs A
    exact weighted_sampling P hP hr hc hd hN hmax hgram A S
      (by rw [hs,Nat.cast_mul]; exact hm)

/-- Only the auxiliary array still needs constructing. Its hypotheses are
about independent draws, with no permutation and no matching supplied. -/
def Auxiliary (R : Left n → Right n → Prop) : Prop :=
  ∃ (δ η : ℝ) (E : (Right n → ℝ) → Right n → Right n → ℝ),
    0 ≤ δ ∧ δ ≤ 1/1000 ∧ 4*η ≤ δ/4 ∧
    (∀ b c, ContinuousOn (fun μ => E μ b c) {μ | Admissible δ (cutoff n) μ}) ∧
    (∀ μ, Admissible δ (cutoff n) μ →
      Fintype.card (Right n) * (1-η) ≤ ∑ b, ∑ c, E μ b c) ∧
    (∀ μ, Admissible δ (cutoff n) μ → ∀ b c, E μ b c ≤ (1+η) * μ c) ∧
    (∀ μ, Admissible δ (cutoff n) μ →
      ∃ p Δ t o, Overlaps p Δ t ∧ Tests R μ (E μ) p (comparison p Δ t) o)

theorem experiment_of_auxiliary (hd : 10^14 ≤ n) {R : Left n → Right n → Prop}
    (h : Auxiliary R) : Experiment R := by
  obtain ⟨δ,η,E,hδ,hδ',hη,hc,hl,hu,h⟩ := h
  refine ⟨δ,η,E,hδ,hδ',hη,hc,hl,hu,fun μ hμ => ?_⟩
  obtain ⟨p,Δ,t,o,hp,ht⟩ := h μ hμ
  obtain ⟨P,hP⟩ := hp.corrected (by omega)
  refine hP.realize hd R μ (fun c => ?_) _ o ht
  have : Nonempty (Right n) := ⟨c⟩
  exact lt_of_lt_of_le (mul_pos (by linarith only [hδ']) (uniform_pos _)) (hμ.2 c).1

theorem of_auxiliary {ε : ℝ} (hε : 0 < ε) (d : ℕ)
    (he : ∀ n, d ≤ n → ∀ R : Left n → Right n → Prop,
      (∀ a, (missed R a : ℝ) ≤ ε * Fintype.card (Right n)) →
      (∀ b, (missed (flip R) b : ℝ) ≤ ε * Fintype.card (Right n)) →
      Auxiliary R) : Goal := by
  refine of_experiments hε (max d (10^14)) ?_
  intro n hn R hL hR
  exact experiment_of_auxiliary ((le_max_right ..).trans hn)
    (he n ((le_max_left ..).trans hn) R hL hR)

end Cube1035.Rows
end

/- Kernel -/
section
namespace Cube1035.Rows
open Finset Balance
variable {n : ℕ}

/-- A raw (unnormalized) conditional mass and its reference likelihood.
The data have fixed list length on the parameter domain. -/
structure Kernel (n : ℕ) where
  len : ℕ
  J : (Right n → ℝ) → (Fin len → Right n × Right n) → ℝ
  T : ℝ

namespace Kernel

noncomputable def mass (k : Kernel n) (μ : Right n → ℝ) := ∑ x, k.J μ x

noncomputable def obs (k : Kernel n) (μ : Right n → ℝ) : Observation (Right n) :=
  ⟨k.len,k.J μ,k.T,k.mass μ⟩

def Regular (k : Kernel n) (S : Set (Right n → ℝ)) : Prop :=
  (∀ μ ∈ S, ∀ x, 0 ≤ k.J μ x) ∧
  (∀ x, ContinuousOn (fun μ => k.J μ x) S) ∧
  ((∀ μ ∈ S, k.mass μ = 0) ∨ (∀ μ ∈ S, k.mass μ ≠ 0))

theorem regular_weight {k : Kernel n} {S : Set (Right n → ℝ)}
    (h : k.Regular S) (b c : Right n) :
    ContinuousOn (fun μ => (k.obs μ).weight n μ b c) S := by
  have hm : ContinuousOn k.mass S := continuousOn_finsetSum univ (fun x _ => h.2.1 x)
  have hdiv (x) : ContinuousOn (fun μ => k.J μ x / k.mass μ) S := by
    rcases h.2.2 with hz|hn
    · exact (continuousOn_const (c := (0:ℝ))).congr fun μ hμ => by simp [hz μ hμ]
    · exact (h.2.1 x).div hm hn
  have hbase : ContinuousOn (fun μ => base μ (b,c)) S :=
    (continuous_apply c).continuousOn.div_const _
  have havg : ContinuousOn (fun μ => Cap.avg (fun x => k.J μ x / k.mass μ) (b,c)) S := by
    unfold Cap.avg
    refine ContinuousOn.div_const (continuousOn_finsetSum univ fun x _ =>
      continuousOn_finsetSum univ fun i _ => ?_) _
    by_cases he : x i = (b,c)
    · simp only [he,ite_true]
      exact hdiv x
    · simp only [he,ite_false]
      exact continuousOn_const
  exact havg.inf (continuousOn_const.mul hbase)

theorem entry_bounds (k : Kernel n) (μ : Right n → ℝ) (hμ : ∀ b, 0 < μ b)
    (h : ∀ x, 0 ≤ k.J μ x) (b c : Right n) :
    0 ≤ entry μ (k.obs μ) b c ∧
    entry μ (k.obs μ) b c ≤ Real.exp (0.0001*(n:ℝ)) := by
  have : Nonempty (Right n) := ⟨b⟩
  have hq : 0 < base μ (b,c) := div_pos (hμ c) (by positivity)
  have hm : 0 ≤ k.mass μ := sum_nonneg fun x _ => h x
  have ha := Cap.avg_nonneg (fun x => k.J μ x / k.mass μ)
    (fun x => div_nonneg (h x) hm) (b,c)
  exact ⟨div_nonneg (le_min ha (mul_nonneg (Real.exp_pos _).le hq.le)) hq.le,
    (div_le_iff₀ hq).mpr (min_le_right _ _)⟩

end Kernel

/-- Continuity after averaging over independent row observations. -/
theorem continuous_expected {S : Set (Right n → ℝ)} {p : (Right n → ℝ) → Mat n}
    (k : Right n → (Left n → Left n) → Kernel n)
    (hμ : ∀ μ ∈ S, ∀ c, 0 < μ c)
    (hp : ∀ i a, ContinuousOn (fun μ => p μ i a) S)
    (hk : ∀ v x, (k v x).Regular S) (b c : Right n) :
    ContinuousOn (fun μ => expected (p μ) (fun v x => (k v x).obs μ) μ b c) S := by
  have : Nonempty (Right n) := ⟨c⟩
  have hbase : ContinuousOn (fun μ => base μ (b,c)) S :=
    (continuous_apply c).continuousOn.div_const _
  have hpos (μ) (h : μ ∈ S) : base μ (b,c) ≠ 0 :=
    (div_pos (hμ μ h c) (by positivity : (0:ℝ) < Fintype.card (Right n))).ne'
  refine ContinuousOn.mul (continuousOn_finsetSum univ fun v _ =>
    continuousOn_finsetSum univ fun x _ => ?_) hbase
  exact (continuousOn_finsetProd univ fun i _ => hp i (x i)).mul
    ((Kernel.regular_weight (hk v x) b c).div hbase hpos)

end Cube1035.Rows
end

/- EntropyMix -/
section
/-!
The cost of adding nonnegative corrections to a row, §5 (25) of
https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1035-spanning-hypercube/proof.md
The only comparison needed is p ≤ (1+e) q, where p and q are probability rows.
-/

namespace Cube1035.EntropyMix
open Finset Real Rows

variable {A I : Type} [Fintype A] {e N : ℝ}

private theorem cross {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hdom : p ≤ (1+e)*q) :
    p * log q ≤ p * log p + (q-p) := by
  rcases hp.eq_or_lt with rfl | hp
  · simpa using hq
  have hq' : 0 < q := hq.lt_of_ne (by
    intro hz
    rw [← hz, mul_zero] at hdom
    exact hp.not_ge hdom)
  have h := Cap.rel_lower hp.le hq'
  rw [log_div hp.ne' hq'.ne'] at h
  linarith

private theorem split_log {a : ℝ} (ha : 0 ≤ a) (hN : 0 < N) :
    a * log (a / (1 / N)) = a * log a + a * log N := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  rw [one_div, div_inv_eq_mul, log_mul ha.ne' hN.ne', mul_add]

/-- The comparison used by the transport correction also bounds its entropy cost. -/
theorem kl_dom [Nonempty A] (p q : A → ℝ) (hN : N = Fintype.card A)
    (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (hq : ∀ a, 0 ≤ q a)
    (hq1 : ∑ a, q a = 1) (he : 0 ≤ e) (hdom : ∀ a, p a ≤ (1+e)*q a) :
    (∑ a, q a * log (q a / (1/N))) ≤ (∑ a, p a * log (p a / (1/N))) + e * log N := by
  have hn : 0 < N := by rw [hN]; positivity
  have hkl : 0 ≤ ∑ a, q a * log (q a / (1/N)) := by
    refine le_trans ?_ (sum_le_sum fun a _ => Cap.rel_lower (hq a) (by positivity))
    rw [sum_sub_distrib, hq1, sum_const, card_univ, nsmul_eq_mul, ← hN,
      mul_one_div, div_self hn.ne', sub_self]
  have hb (a : A) :
      (1+e) * (q a * log (q a / (1/N))) ≤ p a * log (p a / (1/N)) + (q a - p a) +
        ((1+e)*q a - p a) * log N := by
    have hqle : q a ≤ 1 := (single_le_sum (fun b _ => hq b) (mem_univ a)).trans_eq hq1
    have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hdom a))
      (log_nonpos (hq a) hqle)
    rw [split_log (hq a) hn, split_log (hp a) hn]
    linarith only [h, cross (hp a) (hq a) (hdom a)]
  have h := sum_le_sum (s := univ) fun a _ => hb a
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    sum_sub_distrib, ← mul_sum, hp1, hq1] at h
  linarith only [h, mul_nonneg he hkl]

noncomputable def mix (p h : A → ℝ) (a : A) : ℝ := (p a + h a) / (1 + ∑ x, h x)

theorem mix_props (p h : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (hh : ∀ a, 0 ≤ h a) (hh1 : ∑ a, h a ≤ e) :
    (∀ a, 0 ≤ mix p h a) ∧ (∑ a, mix p h a) = 1 ∧ ∀ a, p a ≤ (1+e) * mix p h a := by
  have ht := sum_nonneg (s := univ) fun a _ => hh a
  have ht' : 0 < 1 + ∑ a, h a := by positivity
  have hq (a : A) : 0 ≤ mix p h a := div_nonneg (add_nonneg (hp a) (hh a)) ht'.le
  refine ⟨hq, ?_, ?_⟩
  · unfold mix
    rw [← sum_div, sum_add_distrib, hp1, div_self ht'.ne']
  · intro a
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_le_add_right hh1 1) (hq a))
    rw [mix, mul_div_cancel₀ _ ht'.ne']
    exact le_add_of_nonneg_right (hh a)

theorem kl_mix [Nonempty A] (p h : A → ℝ) (hN : N = Fintype.card A)
    (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (hh : ∀ a, 0 ≤ h a)
    (hh1 : ∑ a, h a ≤ e) :
    (∑ a, mix p h a * log (mix p h a / (1/N))) ≤
      (∑ a, p a * log (p a / (1/N))) + e * log N := by
  obtain ⟨hq,hq1,hdom⟩ := mix_props p h hp hp1 hh hh1
  exact kl_dom p _ hN hp hp1 hq hq1 ((sum_nonneg fun a _ => hh a).trans hh1) hdom

/-- Specialization to the row envelope of §3. -/
theorem comparison_dom (p : A → A → ℝ) (Δ : A → ℝ) {t : ℝ}
    (ht : 0 < t) (hΔ : ∀ a, 0 ≤ Δ a) (htΔ : t * (∑ a, Δ a) ≤ e)
    (hp : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1) (i : A) :
    (∀ a, 0 ≤ Transport.comparison p Δ t i a) ∧
    (∑ a, Transport.comparison p Δ t i a) = 1 ∧
    ∀ a, p i a ≤ (1+e)*Transport.comparison p Δ t i a := by
  let h := fun a => if 0 < p i a then t * Δ a else 0
  have hh (a : A) : 0 ≤ h a := ite_nonneg (mul_nonneg ht.le (hΔ a)) le_rfl
  have hh1 : ∑ a, h a ≤ e := by
    rw [mul_sum] at htΔ
    refine le_trans (sum_le_sum fun a _ => ?_) htΔ
    unfold h
    split
    · exact le_rfl
    · exact mul_nonneg ht.le (hΔ a)
  have heq : Transport.comparison p Δ t i = mix (p i) h := by
    funext a
    unfold Transport.comparison Transport.boosted mix
    rw [sum_add_distrib, hp1]
  rw [heq]
  exact mix_props (p i) h (hp i) (hp1 i) hh hh1

variable [Fintype I] [DecidableEq I]

omit [Fintype A] [DecidableEq I] in
private theorem prod_dom (p q : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a) (he : 0 ≤ e)
    (hdom : ∀ i a, p i a ≤ (1+e)*q i a) (x : I → A) :
    (1 - Fintype.card I * e) * product p x ≤ product q x := by
  let B := 1 / (1+e)
  have hb : 0 ≤ B := by unfold B; positivity
  have hb' : 1-e ≤ B := by
    unfold B
    rw [le_div_iff₀ (by positivity)]
    linarith [sq_nonneg e]
  have hpow : 1 - Fintype.card I * e ≤ B ^ Fintype.card I := by
    refine le_trans ?_ (one_add_mul_sub_le_pow (show -1 ≤ B by linarith) _)
    linarith only [mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]
  refine (mul_le_mul_of_nonneg_right hpow (product_nonneg hp x)).trans ?_
  calc
    _ = ∏ i, B * p i (x i) := by rw [prod_mul_distrib, prod_const, card_univ, product]
    _ ≤ product q x := by
      refine prod_le_prod₀ (fun i _ => mul_nonneg hb (hp i _)) fun i _ => ?_
      unfold B
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      exact hdom i _

/-- Uniform bound for arbitrary [0,1]-valued tests of all the rows. -/
theorem expectation (p q : I → A → ℝ) (f : (I → A) → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (hq1 : ∀ i, ∑ a, q i a = 1) (he : 0 ≤ e)
    (hdom : ∀ i a, p i a ≤ (1+e)*q i a) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |(∑ x, product q x * f x) - ∑ x, product p x * f x| ≤ Fintype.card I * e := by
  have bound (g : (I → A) → ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
      (∑ x, product p x * g x) - Fintype.card I * e ≤ ∑ x, product q x * g x := by
    have hu : (∑ x, product p x * g x) ≤ 1 := by
      refine le_trans (sum_le_sum fun x _ => ?_) (product_sum hp1).le
      exact mul_le_of_le_one_right (product_nonneg hp x) (hg x).2
    calc
      _ ≤ (1 - Fintype.card I * e) * ∑ x, product p x * g x := by
        linarith only [mul_le_of_le_one_right (show 0 ≤ Fintype.card I * e by positivity) hu]
      _ ≤ _ := by
        rw [mul_sum]
        refine sum_le_sum fun x _ => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (prod_dom p q hp he hdom x) (hg x).1
  have h := bound (fun x => 1-f x) (fun x => ⟨sub_nonneg.mpr (hf x).2, sub_le_self _ (hf x).1⟩)
  simp only [mul_sub, mul_one, sum_sub_distrib, product_sum hp1, product_sum hq1] at h
  exact abs_le.mpr ⟨by linarith only [bound f hf], by linarith only [h]⟩

theorem expectation_mix (p h : I → A → ℝ) (f : (I → A) → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (hh : ∀ i a, 0 ≤ h i a) (hh1 : ∀ i, ∑ a, h i a ≤ e)
    (he : 0 ≤ e) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |(∑ x, product (fun i => mix (p i) (h i)) x * f x) - ∑ x, product p x * f x| ≤
      Fintype.card I * e := by
  have hm (i : I) := mix_props (p i) (h i) (hp i) (hp1 i) (hh i) (hh1 i)
  exact expectation p _ f hp hp1 (fun i => (hm i).2.1) he (fun i => (hm i).2.2) hf

/-- Only the rows read by a test count towards the correction cost. -/
theorem expectation_local (p q : I → I → ℝ) (f : (I → I) → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (hq1 : ∀ i, ∑ a, q i a = 1) (he : 0 ≤ e)
    (hdom : ∀ i a, p i a ≤ (1+e)*q i a) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (S : Finset I) (hs : Reads S f) :
    |(∑ x, product q x * f x) - ∑ x, product p x * f x| ≤ S.card * e := by
  let g := fun y : ↥S → I => f (fun i => if h : i ∈ S then y ⟨i,h⟩ else i)
  have hg (x : I → I) : g (fun i => x i.val) = f x := hs _ _ fun i hi => by simp [hi]
  have project (Q : I → I → ℝ) (hQ : ∀ i, ∑ a, Q i a = 1) :
      (∑ x, product Q x * f x) = ∑ y, product (fun i : ↥S => Q i.val) y * g y := by
    simpa only [hg, product] using projected_sum hQ S g
  rw [project p hp1, project q hq1]
  simpa only [Fintype.card_coe] using
    expectation (fun i : ↥S => p i.val) (fun i => q i.val) g
      (fun i => hp i.val) (fun i => hp1 i.val) (fun i => hq1 i.val) he
      (fun i => hdom i.val) (fun _ => hf _)

end Cube1035.EntropyMix
end

/- Array -/
section
namespace Cube1035.Rows
open Finset Transport Balance Height
variable {Ω : Type} [Fintype Ω] {n : ℕ}

theorem pow_error {e : ℝ} (he : 0 ≤ e) (ht : n*e ≤ 1/10^90) :
    (1+e)^n ≤ 1+1/10^80 := by
  have h : 1 + e ≤ Real.exp e := by linarith [Real.add_one_le_exp e]
  apply (pow_le_pow_left₀ (by positivity) h n).trans
  rw [← Real.exp_nat_mul]
  have hl : 1-1/10^90 ≤ Real.exp (-(n*e)) := by
    linarith [Real.add_one_le_exp (-(n*e))]
  have hm := mul_le_mul_of_nonneg_left hl (Real.exp_pos (n*e)).le
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at hm
  linarith

/-- Cost of working with corrected rows in estimates on the d neighbors of v. -/
theorem expected_dom (p : Mat n) (Δ : Left n → ℝ) {t : ℝ}
    (ht : 0 < t) (hΔ : ∀ a, 0 ≤ Δ a)
    (he : n * (t * ∑ a, Δ a) ≤ 1/10^90)
    (hp : ∀ i a, 0 ≤ p i a) (hr : ∀ i, ∑ a, p i a = 1)
    (o : Data n) (ho : OnNeighbors o) (μ : Right n → ℝ) (hb : Bounded o μ)
    (hμ : ∀ c, 0 < μ c) (b c : Right n) :
    expected p o μ b c ≤ (1+1/10^80) * expected (comparison p Δ t) o μ b c := by
  let e := t * ∑ a, Δ a
  have hcomp := EntropyMix.comparison_dom p Δ ht hΔ (le_refl e) hp hr
  have hpos : 0 ≤ e := mul_nonneg ht.le (sum_nonneg fun a _ => hΔ a)
  have hbase : 0 ≤ base μ (b,c) := div_nonneg (hμ c).le (Nat.cast_nonneg _)
  unfold expected
  rw [←mul_assoc,mul_sum]
  refine mul_le_mul_of_nonneg_right (sum_le_sum fun v _ => ?_) hbase
  let F := fun x => entry μ (o v x) b c
  have hF : Reads (neigh v) F :=
    fun x y hy => congrArg (fun z => entry μ z b c) (ho v x y hy)
  have hc := (compare_rows p (comparison p Δ t) p hp hp hr (fun i => (hcomp i).2.1) hr
    (show (0:ℝ) ≤ 1 by norm_num) (β := 1+e)
    (fun i a => ⟨by rw [one_mul],(hcomp i).2.2 a⟩)
    F (fun x => (hb v x b c).1) _ hF).2
  rw [card_neigh] at hc
  apply hc.trans
  exact mul_le_mul_of_nonneg_right (pow_error hpos he) (sum_nonneg fun x _ =>
    mul_nonneg (product_nonneg (fun i => (hcomp i).1) x) (hb v x b c).1)

structure ArrayLaw (n : ℕ) (Ω : Type) where
  w : (Right n → ℝ) → Ω → ℝ
  p : Ω → (Right n → ℝ) → Mat n
  Δ : (Right n → ℝ) → Left n → ℝ
  t : ℝ
  k : Ω → Right n → (Left n → Left n) → Kernel n

namespace ArrayLaw
noncomputable section
variable (L : ArrayLaw n Ω) (μ : Right n → ℝ)
def original (z : Ω) := L.p z μ
def adjusted (z : Ω) := comparison (L.p z μ) (L.Δ μ) L.t
def data (z : Ω) : Data n := fun v x => (L.k z v x).obs μ
def average (r : Ω → Mat n) (b c : Right n) :=
  ∑ z, L.w μ z * expected (r z) (L.data μ z) μ b c

theorem continuous_average {S : Set (Right n → ℝ)} (hμ : ∀ μ ∈ S, ∀ c, 0 < μ c)
    (hw : ∀ z, ContinuousOn (fun μ => L.w μ z) S)
    (hp : ∀ z i a, ContinuousOn (fun μ => L.p z μ i a) S)
    (hk : ∀ z v x, (L.k z v x).Regular S) (b c : Right n) :
    ContinuousOn (fun μ => L.average μ (L.original μ) b c) S := by
  exact continuousOn_finsetSum univ fun z _ =>
    (hw z).mul (continuous_expected (L.k z) hμ (hp z) (hk z) b c)

theorem original_upper (hw : ∀ z, 0 ≤ L.w μ z)
    (ht : 0 < L.t) (hΔ : ∀ a, 0 ≤ L.Δ μ a)
    (he : n * (L.t * ∑ a, L.Δ μ a) ≤ 1/10^90)
    (hp : ∀ z i a, 0 ≤ L.p z μ i a) (hr : ∀ z i, ∑ a, L.p z μ i a = 1)
    (ho : ∀ z, OnNeighbors (L.data μ z)) (hb : ∀ z, Bounded (L.data μ z) μ)
    (hμ : ∀ c, 0 < μ c)
    (h22 : ∀ b c, L.average μ (L.adjusted μ) b c ≤ (1+1/10^140) * μ c)
    (b c : Right n) :
    L.average μ (L.original μ) b c ≤ (1+1/10^60) * μ c := by
  calc
    _ ≤ (1+1/10^80) * L.average μ (L.adjusted μ) b c := by
      unfold average
      rw [mul_sum]
      refine sum_le_sum fun z _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (expected_dom _ _ ht hΔ he (hp z) (hr z) _ (ho z) μ (hb z) hμ b c) (hw z)
    _ ≤ _ := by linarith only [h22 b c,hμ c]

/-- One even role before summing the weights over all roles. -/
def cell (r : Ω → Mat n) (v b c : Right n) :=
  ∑ z, L.w μ z * ∑ x, product (r z) x * (L.data μ z v x).weight n μ b c

theorem average_eq (r : Ω → Mat n) (hμ : ∀ c, 0 < μ c) (b c : Right n) :
    L.average μ r b c = ∑ v, L.cell μ r v b c := by
  have : Nonempty (Right n) := ⟨b⟩
  have hb : 0 < base μ (b,c) := div_pos (hμ c) (by positivity)
  unfold average cell expected mean entry
  rw [sum_comm (f := fun v z => L.w μ z *
    ∑ x, product (r z) x * (L.data μ z v x).weight n μ b c)]
  refine sum_congr rfl fun z _ => ?_
  rw [←mul_sum,sum_mul]
  refine congrArg (fun a => L.w μ z * a) (sum_congr rfl fun v _ => ?_)
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_assoc,div_mul_cancel₀ _ hb.ne']

theorem from22 (hμ : ∀ c, 0 < μ c)
    (h22 : ∀ v b c, L.cell μ (L.adjusted μ) v b c ≤ (1+1/10^140) * base μ (b,c))
    (b c : Right n) :
    L.average μ (L.adjusted μ) b c ≤ (1+1/10^140) * μ c := by
  have : Nonempty (Right n) := ⟨b⟩
  rw [average_eq L μ _ hμ]
  apply le_trans (sum_le_sum (fun v _ => h22 v b c))
  rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm,base,
    mul_div_cancel₀ _ (by positivity : (Fintype.card (Right n):ℝ) ≠ 0)]

theorem from23 (hμ : ∀ c, 0 < μ c)
    (h23 : ∀ v, 1-1/10^100 ≤ ∑ b, ∑ c, L.cell μ (L.original μ) v b c) :
    Fintype.card (Right n) * (1-1/10^60) ≤ ∑ b, ∑ c, L.average μ (L.original μ) b c := by
  simp_rw [average_eq L μ _ hμ]
  simp_rw [sum_comm (f := fun c v => L.cell μ (L.original μ) v _ c)]
  rw [sum_comm]
  have h := sum_le_sum (s := univ) fun v _ => h23 v
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  exact (mul_le_mul_of_nonneg_left (by norm_num) (Nat.cast_nonneg _)).trans h

end
end ArrayLaw
end Cube1035.Rows
end

/- Ensemble -/
section
namespace Cube1035.Rows
open Finset Transport Balance Height
variable {Ω : Type} [Fintype Ω] {n : ℕ}

/-- Simultaneously fix the auxiliary array, charging the conditional
failure probability before drawing any permutation. -/
theorem fix_array (w : Ω → ℝ) (hw : ∀ z, 0 ≤ w z) (h1 : ∑ z, w z = 1)
    (A B : Ω → Prop) (r : Ω → ℝ) (hr : ∀ z, 0 ≤ r z)
    (ha : mass w (fun z => ¬ A z) ≤ 1/4)
    (hb : mass w (fun z => ¬ B z) ≤ 1/4)
    (hm : ∑ z, w z * r z ≤ 1/400) : ∃ z, A z ∧ B z ∧ r z ≤ 1/100 := by
  classical
  by_contra h
  have ht : (∑ z, w z) ≤ mass w (fun z => ¬ A z) + mass w (fun z => ¬ B z) +
      100 * (∑ z, w z * r z) := by
    unfold mass
    rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    have hn := mul_nonneg (hw z) (hr z)
    by_cases a : A z
    · by_cases b : B z
      · have hgt : 1/100 < r z := lt_of_not_ge fun he => h ⟨z,a,b,he⟩
        simp only [a,b,not_true_eq_false,ite_false,zero_add]
        linarith only [mul_le_mul_of_nonneg_left hgt.le (hw z)]
      · simp [a,b]
        linarith only [hn]
    · by_cases b : B z <;> simp [a,b] <;> linarith only [hn,hw z]
  linarith

namespace ArrayLaw
noncomputable section
variable (L : ArrayLaw n Ω) (R : Left n → Right n → Prop) (μ : Right n → ℝ)

def arrayGood (z : Ω) : Prop :=
  Overlaps (L.original μ z) (L.Δ μ) L.t ∧
  ∀ b, ∃ s : Finset (Right n), 0.8*(Fintype.card (Right n):ℝ) ≤ s.card ∧
    ∀ v ∈ s, Real.exp (-0.000001*n) ≤ access (L.original μ z) R v b

def nearMean (z : Ω) : Prop :=
  (∀ b c, L.average μ (L.original μ) b c - μ c / 1000 ≤
    expected (L.original μ z) (L.data μ z) μ b c) ∧
  (∀ b c, expected (L.adjusted μ z) (L.data μ z) μ b c ≤
    L.average μ (L.adjusted μ) b c + μ c / 1000)

def risk (z : Ω) : ℝ :=
  ∑ v, mass (product (L.adjusted μ z)) (validFailure R μ (L.data μ z) v)

def domain (n : ℕ) : Set (Right n → ℝ) :=
  {μ | Admissible (1/10^40) (cutoff n) μ}

theorem positive (h : μ ∈ domain n) (c) : 0 < μ c := by
  have : Nonempty (Right n) := ⟨c⟩
  exact lt_of_lt_of_le (mul_pos (by norm_num) (uniform_pos _)) (h.2 c).1

structure Estimates : Prop where
  nonneg : ∀ z, 0 ≤ L.w μ z
  prob : ∑ z, L.w μ z = 1
  ht : 0 < L.t
  hΔ : ∀ a, 0 ≤ L.Δ μ a
  change_bound : n * (L.t * ∑ a, L.Δ μ a) ≤ 1/10^90
  hp : ∀ z i a, 0 ≤ L.p z μ i a
  hr : ∀ z i, ∑ a, L.p z μ i a = 1
  localData : ∀ z, OnNeighbors (L.data μ z)
  bound22 : ∀ v b c, L.cell μ (L.adjusted μ) v b c ≤ (1+1/10^140) * base μ (b,c)
  bound23 : ∀ v, 1-1/10^100 ≤ ∑ b, ∑ c, L.cell μ (L.original μ) v b c
  rows : mass (L.w μ) (fun z => ¬ L.arrayGood R μ z) ≤ 1/4
  close27 : mass (L.w μ) (fun z => ¬ L.nearMean μ z) ≤ 1/4
  exceptions : ∑ z, L.w μ z * L.risk R μ z ≤ 1/400

structure Works : Prop where
  weight : ∀ z, ContinuousOn (fun μ => L.w μ z) (domain n)
  prior : ∀ z i a, ContinuousOn (fun μ => L.p z μ i a) (domain n)
  kernel : ∀ z v x, (L.k z v x).Regular (domain n)
  estimates : ∀ μ ∈ domain n, L.Estimates R μ

theorem aux (h : L.Works R) : Auxiliary R := by
  have hb (μ) (hm : μ ∈ domain n) (z) : Bounded (L.data μ z) μ :=
    fun v x b c => (L.k z v x).entry_bounds μ (positive μ hm) ((h.kernel z v x).1 μ hm) b c
  refine ⟨1/10^40,1/10^60,fun μ => L.average μ (L.original μ),by norm_num,by norm_num,
    by norm_num,L.continuous_average positive h.weight h.prior h.kernel,?_,?_,?_⟩
  · exact fun μ hm => L.from23 μ (positive μ hm) (h.estimates μ hm).bound23
  · intro μ hm
    have g := h.estimates μ hm
    exact L.original_upper μ g.nonneg g.ht g.hΔ g.change_bound g.hp g.hr g.localData
      (hb μ hm) (positive μ hm) (L.from22 μ (positive μ hm) g.bound22)
  · intro μ hm
    have g := h.estimates μ hm
    have hr (z) : 0 ≤ L.risk R μ z := by
      have hq (i) : ∀ a, 0 ≤ L.adjusted μ z i a :=
        (EntropyMix.comparison_dom (L.p z μ) _ g.ht g.hΔ le_rfl (g.hp z) (g.hr z) i).1
      exact sum_nonneg fun _ _ => mass_nonneg _ (product_nonneg hq) _
    obtain ⟨z,⟨hz,h13⟩,⟨hl,hu⟩,hex⟩ :=
      fix_array _ g.nonneg g.prob _ _ _ hr g.rows g.close27 g.exceptions
    refine ⟨L.original μ z,L.Δ μ,L.t,L.data μ z,hz, g.localData z,hb μ hm z,hex,h13,hl,
      L.average μ (L.adjusted μ),?_,hu⟩
    intro b c
    have h22 := L.from22 μ (positive μ hm) g.bound22 b c
    linarith only [h22, positive μ hm c]

end
end ArrayLaw

theorem of_arrays {ε : ℝ} (hε : 0 < ε) (d : ℕ)
    (he : ∀ n, d ≤ n → ∀ R : Left n → Right n → Prop,
      (∀ a, (missed R a : ℝ) ≤ ε * Fintype.card (Right n)) →
      (∀ b, (missed (flip R) b : ℝ) ≤ ε * Fintype.card (Right n)) →
      ∃ (Ω : Type) (inst : Fintype Ω) (L : ArrayLaw n Ω), @ArrayLaw.Works Ω inst n L R) : Goal := by
  refine of_auxiliary hε d fun n hn R ha hb => ?_
  obtain ⟨Ω,inst,L,hL⟩ := he n hn R ha hb
  exact L.aux R hL

end Cube1035.Rows
end

/- CubeLaw -/
section
namespace Cube1035.Model
open Finset Draw Levels Rows
noncomputable section

variable {n : ℕ}

def keySet (n : ℕ) := univ.image (Keys.weightKey (Keys.partition n))
abbrev Index (n : ℕ) := ↥(keySet n)
def key (x : Word n) : Index n :=
  ⟨Keys.weightKey (Keys.partition n) x, mem_image_of_mem _ (mem_univ _)⟩
def nearby (g : Index n) := univ.filter fun h : Index n => Keys.dist g.val h.val ≤ 1
@[simp] theorem mem_nearby {g h : Index n} : h ∈ nearby g ↔ Keys.dist g.val h.val ≤ 1 := by
  simp [nearby]

lemma nearby_size (g : Index n) : (nearby g).card ≤ 801 := by
  rw [← card_image_of_injective _ (Subtype.val_injective (p := fun k => k ∈ keySet n))]
  apply Keys.card_one g.val
  intro y hy
  obtain ⟨h,hh,rfl⟩ := mem_image.mp hy
  exact mem_nearby.mp hh

abbrev Level (n : ℕ) := Fin (J n + 1)
abbrev Triple (n : ℕ) := Word n × Index n × Level n
abbrev Ω (n l : ℕ) := Sample (Index n) (Triple n) (Left n) (Right n) l
instance (n l : ℕ) : Fintype (Ω n l) := by
  unfold Ω Sample
  exact instFintypeProd _ _

def rate (i : Triple n) : ℝ :=
  2 * (q n i.2.2.val : ℝ) / (Height.ball i.1 (n/1000)).card

theorem probability (hn : 1000000 ≤ n) (i : Triple n) :
    0 ≤ rate i ∧ rate i ≤ 1 := by
  have h := Levels.fits i.1 hn (Nat.le_of_lt_succ i.2.2.isLt)
  have hp := q_pos (show 2 ≤ n by omega) i.2.2.val
  have hb : 0 < (Height.ball i.1 (n/1000)).card := by omega
  unfold rate
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast h

structure Input (n : ℕ) where
  hn : 1000000 ≤ n
  R : Left n → Right n → Prop
  ha : ∀ a, (missed R a : ℝ) ≤ 1 / 10^200 * Fintype.card (Right n)
  hb : ∀ b, (missed (flip R) b : ℝ) ≤ 1 / 10^200 * Fintype.card (Right n)

namespace Input
variable (H : Input n)

def scheme {l : ℕ} (hl : l ≤ 10^14) :
    Scheme (Index n) (Triple n) (Left n) (Right n) l where
  R := H.R
  left := H.ha
  right := by rw [balanced (by have := H.hn; omega)]; exact H.hb
  keys i := nearby i.2.1
  size i := nearby_size _
  length := hl
  rate := rate
  prob := probability H.hn

include H in
lemma both : Nonempty (Left n) ∧ Nonempty (Right n) := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) H.hn
  have hp : 0 < Fintype.card (Right n) := by
    have hh := twice_right hn
    have h : 0 < 2 ^ n := by positivity
    omega
  exact ⟨Fintype.card_pos_iff.mp (by rwa [balanced hn]),Fintype.card_pos_iff.mp hp⟩

theorem probability_law {l : ℕ} (hl : l ≤ 10^14) :
    (∀ μ ∈ ArrayLaw.domain n, (∀ z : Ω n l, 0 ≤ (H.scheme hl).w μ z) ∧
      (∑ z, (H.scheme hl).w μ z) = 1) ∧
    (∀ z : Ω n l, ContinuousOn (fun μ => (H.scheme hl).w μ z) (ArrayLaw.domain n)) ∧
    (∀ μ ∈ ArrayLaw.domain n, ∀ ρ ∈ ArrayLaw.domain n, ∀ z : Ω n l,
      0 < (H.scheme hl).w μ z ↔ 0 < (H.scheme hl).w ρ z) := by
  obtain ⟨hA,hB⟩ := H.both
  exact ⟨fun _ hμ => ⟨(H.scheme hl).w_nonneg hμ, (H.scheme hl).sum_w hμ⟩,
    (H.scheme hl).continuous_w (fun _ hμ => hμ),
    fun _ hμ _ hρ => (H.scheme hl).w_support hμ hρ⟩

end Input
end
end Cube1035.Model
end

/- Posterior -/
section
/-!
The first-coordinate posterior at a fixed level, §3, equation (7) of
https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1035-spanning-hypercube/proof.md.
For a tuple of length k+1 the tail has length k, which can be zero.
-/
namespace Cube1035.Posterior

open Finset

variable {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}

structure Weights (w : (Fin (k+1) → A) → ℝ) (S : Finset A) (W : ℝ) : Prop where
  outside : ∀ x, ¬(∀ i, x i ∈ S) → w x = 0
  inside : ∀ x, (∀ i, x i ∈ S) → 1 ≤ w x ∧ w x ≤ W

noncomputable def firstMass (w : (Fin (k+1) → A) → ℝ) (a : A) : ℝ :=
  ∑ x, if x 0 = a then w x else 0

noncomputable def posterior (w : (Fin (k+1) → A) → ℝ) (a : A) : ℝ :=
  firstMass w a / ∑ x, w x

variable {w : (Fin (k+1) → A) → ℝ} {S : Finset A} {W : ℝ}

theorem sum_firstMass (w : (Fin (k+1) → A) → ℝ) :
    ∑ a, firstMass w a = ∑ x, w x := by
  unfold firstMass
  rw [sum_comm]
  simp

theorem Weights.zero (hw : Weights w S W) {a : A} (ha : a ∉ S) : firstMass w a = 0 := by
  refine sum_eq_zero fun x _ => ?_
  split
  · next hx => exact hw.outside x fun h => ha (hx ▸ h 0)
  · rfl

theorem Weights.posterior_zero (hw : Weights w S W) {a : A} (ha : a ∉ S) :
    posterior w a = 0 := by
  rw [posterior, hw.zero ha, zero_div]

private def join : (A × (Fin k → A)) ≃ (Fin (k+1) → A) :=
  Fin.consEquiv (fun _ : Fin (k+1) => A)

private theorem mass_tail (w : (Fin (k+1) → A) → ℝ) (a : A) :
    firstMass w a = ∑ y : Fin k → A, w (join (a,y)) := by
  unfold firstMass
  rw [← Equiv.sum_comp (join (A := A) (k := k)), Fintype.sum_prod_type]
  have head (b : A) (y : Fin k → A) : join (b,y) 0 = b := by
    simp [join]
  simp_rw [head]
  rw [sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem Weights.mass_bound (hw : Weights w S W) {a : A} (ha : a ∈ S) :
    (S.card : ℝ)^k ≤ firstMass w a ∧ firstMass w a ≤ (S.card : ℝ)^k * W := by
  let T := Fintype.piFinset (fun _ : Fin k => S)
  have hT : T.card = S.card ^ k := by simp [T]
  have ht (y : Fin k → A) : (∀ i : Fin (k+1), join (a,y) i ∈ S) ↔ y ∈ T := by
    simp [Fin.forall_fin_succ,join,ha,T]
  have hm : firstMass w a = ∑ y ∈ T, w (join (a,y)) := by
    rw [mass_tail]
    exact (sum_subset (subset_univ T) fun y _ hy =>
      hw.outside _ (fun h => hy ((ht y).mp h))).symm
  have lo := sum_le_sum (s := T) fun y hy => (hw.inside _ ((ht y).mpr hy)).1
  have hi := sum_le_sum (s := T) fun y hy => (hw.inside _ ((ht y).mpr hy)).2
  rw [hm]
  simpa only [sum_const, nsmul_eq_mul, mul_one, hT, Nat.cast_pow] using And.intro lo hi

theorem Weights.total_bound (hw : Weights w S W) :
    (S.card : ℝ) * (S.card : ℝ)^k ≤ ∑ x, w x ∧
    (∑ x, w x) ≤ (S.card : ℝ) * ((S.card : ℝ)^k * W) := by
  have hsum : ∑ a ∈ S, firstMass w a = ∑ x, w x :=
    (sum_subset (subset_univ S) fun _ _ ha => hw.zero ha).trans (sum_firstMass w)
  have h₁ := sum_le_sum (s := S) fun _ ha => (hw.mass_bound ha).1
  have h₂ := sum_le_sum (s := S) fun _ ha => (hw.mass_bound ha).2
  simpa only [hsum, sum_const, nsmul_eq_mul] using And.intro h₁ h₂


theorem Weights.total_pos (hw : Weights w S W) (hS : S.Nonempty) : 0 < ∑ x, w x := by
  have hs : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hS
  exact lt_of_lt_of_le (by positivity) hw.total_bound.1

theorem Weights.sum_one (hw : Weights w S W) (hS : S.Nonempty) :
    ∑ a, posterior w a = 1 := by
  unfold posterior
  rw [← sum_div, sum_firstMass, div_self (hw.total_pos hS).ne']

omit [Fintype A] [DecidableEq A] in
theorem Weights.one_le (hw : Weights w S W) (hS : S.Nonempty) : 1 ≤ W := by
  obtain ⟨a,ha⟩ := hS
  exact le_trans (hw.inside (fun _ => a) (fun _ => ha)).1
    (hw.inside (fun _ => a) (fun _ => ha)).2

theorem Weights.bound (hw : Weights w S W) {a : A} (ha : a ∈ S) :
    1 / (W * (S.card : ℝ)) ≤ posterior w a ∧ posterior w a ≤ W / S.card := by
  have hS : S.Nonempty := ⟨a,ha⟩
  have hs : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hS
  have hw' : 0 < W := zero_lt_one.trans_le (hw.one_le hS)
  have hz := hw.total_pos hS
  obtain ⟨hm₁,hm₂⟩ := hw.mass_bound ha
  obtain ⟨ht₁,ht₂⟩ := hw.total_bound
  unfold posterior
  constructor
  · apply (div_le_div_iff₀ (mul_pos hw' hs) hz).mpr
    linarith only [ht₂,mul_le_mul_of_nonneg_right hm₁ (mul_pos hw' hs).le]
  · apply (div_le_div_iff₀ hz hs).mpr
    linarith only [mul_le_mul_of_nonneg_right hm₂ hs.le,
      mul_le_mul_of_nonneg_left ht₁ hw'.le]

theorem Weights.support (hw : Weights w S W) (a : A) :
    0 < posterior w a ↔ a ∈ S := by
  constructor
  · intro hp
    exact by_contra fun ha => hp.ne' (hw.posterior_zero ha)
  · intro ha
    have hs : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨a,ha⟩)
    have hw' : 0 < W := zero_lt_one.trans_le (hw.one_le ⟨a,ha⟩)
    exact lt_of_lt_of_le (by positivity) (hw.bound ha).1

/-- A general form of (7). The upper bound pays for the likelihood tilt
and the inverse relative size of the support. -/
theorem Weights.exp_bound (hw : Weights w S W) {s t : ℝ}
    (hW : W ≤ Real.exp s) (hsize : Real.exp (-t) * (Fintype.card A : ℝ) ≤ S.card)
    {a : A} (ha : a ∈ S) :
    Real.exp (-s) / (Fintype.card A : ℝ) ≤ posterior w a ∧
    posterior w a ≤ Real.exp (s+t) / (Fintype.card A : ℝ) := by
  have hs : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨a,ha⟩)
  have hsn : (S.card : ℝ) ≤ Fintype.card A := by exact_mod_cast S.card_le_univ
  have hN := hs.trans_le hsn
  have hw' : 0 < W := zero_lt_one.trans_le (hw.one_le ⟨a,ha⟩)
  constructor
  · refine le_trans ?_ (hw.bound ha).1
    rw [Real.exp_neg, ← one_div, div_div]
    exact one_div_le_one_div_of_le (mul_pos hw' hs)
      (mul_le_mul hW hsn hs.le (Real.exp_pos _).le)
  · refine le_trans (hw.bound ha).2 ?_
    apply (div_le_div_iff₀ hs hN).mpr
    have h := mul_le_mul_of_nonneg_left hsize (Real.exp_pos (s+t)).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel_right] at h
    exact (mul_le_mul_of_nonneg_right hW hN.le).trans h


/-- Equation (7), with the paper's values σ = 10^(-35) and C = 10^8.
The lower bound retains the smaller likelihood exponent σ C q. -/
theorem Weights.eq7 (hw : Weights w S W) {q : ℝ} (hq : 0 ≤ q)
    (hW : W ≤ Real.exp ((1/10^35) * 10^8 * q))
    (hsize : Real.exp (-((1/10^12) * q)) * (Fintype.card A : ℝ) ≤ S.card)
    {a : A} (ha : a ∈ S) :
    Real.exp (-((1/10^35) * 10^8 * q)) / (Fintype.card A : ℝ) ≤ posterior w a ∧
    posterior w a ≤ Real.exp ((2/10^12) * q) / (Fintype.card A : ℝ) := by
  obtain ⟨hl,hu⟩ := hw.exp_bound hW hsize ha
  refine ⟨hl,hu.trans ?_⟩
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hq])) (by positivity)


end Cube1035.Posterior
end

/- Bayes -/
section
/-!
Finite Bayes identities for §3.  The likelihood for one observation is a
scalar multiple of its weight function on hidden tuples.  No strict
positivity is required, even for the normalizing constant.
-/
namespace Cube1035.Bayes

open Finset Posterior

variable {A Ω : Type} [Fintype A] [DecidableEq A] {k : ℕ}

theorem joint_raw (ℓ w : (Fin (k+1) → A) → ℝ) (c : ℝ)
    (hn : ∀ x, 0 ≤ ℓ x) (hf : ∀ x, ℓ x = c * w x) (a : A) :
    (∑ x, ℓ x) * posterior w a = firstMass ℓ a := by
  have htot : (∑ x, ℓ x) = c * ∑ x, w x := by simp_rw [hf, mul_sum]
  by_cases hz : (∑ x, w x) = 0
  · have hzero : (∑ x, ℓ x) = 0 := by rw [htot, hz, mul_zero]
    have hpoint (x) : ℓ x = 0 :=
      le_antisymm ((single_le_sum (f := ℓ) (fun y _ => hn y) (mem_univ x)).trans_eq hzero) (hn x)
    simp [firstMass, hpoint]
  · have hfirst : firstMass ℓ a = c * firstMass w a := by
      unfold firstMass
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      split <;> simp [hf]
    rw [htot, posterior, hfirst]
    field_simp

theorem first_uniform [Nonempty A] (k : ℕ) (a : A) :
    firstMass (fun _ : Fin (k+1) → A => 1 / (Fintype.card (Fin (k+1) → A) : ℝ)) a =
      1 / (Fintype.card A : ℝ) := by
  let e : (A × (Fin k → A)) ≃ (Fin (k+1) → A) := Fin.consEquiv (fun _ : Fin (k+1) => A)
  unfold firstMass
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have head (b : A) (y : Fin k → A) : e (b,y) 0 = b := by simp [e]
  simp_rw [head]
  rw [sum_eq_single a]
  · simp [pow_succ]
    field_simp
  · intro b _ hb
    simp [hb]
  · simp

variable (L : (Fin (k+1) → A) → Ω → ℝ) (c : Ω → ℝ) (w : Ω → (Fin (k+1) → A) → ℝ)

/-- Joint probability of observing o and having first coordinate a. -/
theorem joint (hn : ∀ x o, 0 ≤ L x o) (hf : ∀ x o, L x o = c o * w o x) (o : Ω) (a : A) :
    (∑ x, (1 / (Fintype.card (Fin (k+1) → A) : ℝ)) * L x o) * posterior (w o) a =
      ∑ x, if x 0 = a then (1 / (Fintype.card (Fin (k+1) → A) : ℝ)) * L x o else 0 := by
  let p : ℝ := 1 / (Fintype.card (Fin (k+1) → A) : ℝ)
  exact joint_raw (fun x => p * L x o) (w o) (p * c o)
    (fun x => mul_nonneg (by unfold p; positivity) (hn x o))
    (fun x => by rw [hf x o, mul_assoc]) a

/-- Averaging over all observations restores the uniform law on the first coordinate. -/
theorem mean [Fintype Ω] [Nonempty A] (hn : ∀ x o, 0 ≤ L x o) (hr : ∀ x, ∑ o, L x o = 1)
    (hf : ∀ x o, L x o = c o * w o x) (a : A) :
    ∑ o, (∑ x, (1 / (Fintype.card (Fin (k+1) → A) : ℝ)) * L x o) * posterior (w o) a =
      1 / (Fintype.card A : ℝ) := by
  simp_rw [joint L c w hn hf _ a]
  rw [sum_comm]
  refine Eq.trans ?_ (first_uniform k a)
  unfold firstMass
  refine sum_congr rfl fun x _ => ?_
  by_cases he : x 0 = a
  · simp only [he, ite_true, ← mul_sum, hr, mul_one]
  · simp [he]


/-- For the fixed-level good event, truncation only loses mass. The sum of the
coordinate deficits is exactly the probability of failing the good event. -/
theorem truncated [Fintype Ω] [Nonempty A] (hn : ∀ x o, 0 ≤ L x o)
    (hr : ∀ x, ∑ o, L x o = 1) (hf : ∀ x o, L x o = c o * w o x)
    (G : Ω → Prop) [DecidablePred G] :
    let P := fun o => ∑ x, (1 / (Fintype.card (Fin (k+1) → A) : ℝ)) * L x o
    let T := fun a => ∑ o, P o * (if G o then posterior (w o) a else 0)
    (∀ a, T a ≤ 1 / (Fintype.card A : ℝ)) ∧
      ∑ a, (1 / (Fintype.card A : ℝ) - T a) = ∑ o, if G o then 0 else P o := by
  intro P T
  let F (o : Ω) (a : A) := P o * posterior (w o) a
  have hnon (o : Ω) (a : A) : 0 ≤ F o a := by
    unfold F P
    rw [joint L c w hn hf]
    refine sum_nonneg fun x _ => ?_
    split
    · exact mul_nonneg (by positivity) (hn x o)
    · exact le_rfl
  have hsum (o : Ω) : ∑ a, F o a = P o := by
    unfold F P
    simp_rw [joint L c w hn hf o]
    rw [sum_comm]
    simp
  have hdiff (a : A) :
      1 / (Fintype.card A : ℝ) - T a = ∑ o, if G o then 0 else F o a := by
    unfold T
    rw [← mean L c w hn hr hf a, ← sum_sub_distrib]
    refine sum_congr rfl fun o _ => ?_
    by_cases hg : G o <;> simp [F, P, hg]
  constructor
  · intro a
    apply sub_nonneg.mp
    rw [hdiff]
    exact sum_nonneg fun o _ => by split <;> first | exact le_rfl | exact hnon o a
  · simp_rw [hdiff]
    rw [sum_comm]
    refine sum_congr rfl fun o _ => ?_
    by_cases hg : G o <;> simp [hg, hsum]

/-- Squared deviations from any subprobability vector are bounded by the
corresponding ℓ¹ error, even when all likelihood weights vanish. -/
theorem sq_le_l1 (v : (Fin (k+1) → A) → ℝ) (hv : ∀ x, 0 ≤ v x)
    (r : A → ℝ) (hr : ∀ a, 0 ≤ r a) (hr1 : ∑ a, r a ≤ 1) :
    (∑ a, (posterior v a - r a)^2) ≤ (∑ a, |posterior v a - r a|) ∧
      (∑ a, |posterior v a - r a|) ≤ 2 := by
  have hp (a : A) : 0 ≤ posterior v a := by
    apply div_nonneg _ (sum_nonneg fun x _ => hv x)
    exact sum_nonneg fun x _ => by split <;> first | exact hv x | exact le_rfl
  have hp1 : ∑ a, posterior v a ≤ 1 := by
    unfold posterior
    rw [← sum_div, sum_firstMass]
    by_cases hz : ∑ x, v x = 0
    · simp [hz]
    · exact (div_self hz).le
  constructor
  · refine sum_le_sum fun a _ => ?_
    have hpa := (single_le_sum (fun b _ => hp b) (mem_univ a)).trans hp1
    have hra := (single_le_sum (fun b _ => hr b) (mem_univ a)).trans hr1
    have h : |posterior v a - r a| ≤ 1 := abs_le.mpr
      ⟨by linarith only [hp a, hra], by linarith only [hr a, hpa]⟩
    rw [← sq_abs]
    exact pow_le_of_le_one (abs_nonneg _) h (by decide)
  · calc
      _ ≤ ∑ a, (posterior v a + r a) := sum_le_sum fun a _ => by
        simpa only [abs_of_nonneg (hp a), abs_of_nonneg (hr a)] using
          abs_sub (posterior v a) (r a)
      _ ≤ 2 := by rw [sum_add_distrib]; linarith only [hp1, hr1]


end Cube1035.Bayes
end

/- Panel -/
section
namespace Cube1035.Draw
open Finset Balance Rows Posterior
noncomputable section

variable {K I A B T : Type} {k : ℕ} [Fintype A] [Fintype B]
/-- A fixed set of triple locations observed at a given level.
Every one of them reads the hidden key g. -/
structure Panel (s : Scheme K I A B (k+1)) (g : K) (T : Type) where
  loc : T → I
  near : ∀ j, g ∈ s.keys (loc j)

namespace Panel
variable {s : Scheme K I A B (k+1)} {g : K} (P : Panel s g T)
variable [DecidableEq K] (α : Tuples K A (k+1)) (μ : B → ℝ)

def others (j : T) (z : B × B) : Prop :=
  ∀ h ∈ s.keys (P.loc j), h ≠ g → ∀ a, s.R (α h a) z.1 ∧ s.R (α h a) z.2

def allows (R : A → B → Prop) (a : A) : Option (B × B) → Prop
  | none => True
  | some z => R a z.1 ∧ R a z.2

omit [DecidableEq K] in
lemma near_key (j : T) : g ∈ s.keys (P.loc j) := P.near j

lemma fits_update (j : T) (z : B × B) (x : Fin (k+1) → A) :
    fits s.R (s.entries (P.loc j) (Function.update α g x)) z ↔
      P.others α j z ∧ ∀ a, allows s.R (x a) (some z) := by
  constructor
  · intro h
    constructor
    · intro b hb he a
      simpa only [Scheme.entries,Function.update_of_ne he] using h (⟨b,hb⟩,a)
    · intro a
      simpa only [Scheme.entries,Function.update_self,allows] using h (⟨g,P.near j⟩,a)
  · rintro ⟨ho,hx⟩ ⟨⟨b,hb⟩,a⟩
    by_cases he : b = g
    · subst b
      simpa only [Scheme.entries,Function.update_self,allows] using hx a
    · simpa only [Scheme.entries,Function.update_of_ne he] using ho b hb he a

open scoped Classical in
def fixed (j : T) : Option (B × B) → ℝ
  | none => 1 - s.rate (P.loc j)
  | some z => if P.others α j z then s.rate (P.loc j) * base μ z else 0

open scoped Classical in
def factor (j : T) (x : Fin (k+1) → A) : Option (B × B) → ℝ
  | none => 1
  | some z => if ∀ a, allows s.R (x a) (some z)
    then (Aux.ξ s.R (s.entries (P.loc j) (Function.update α g x)) μ)⁻¹ else 0

lemma single (j : T) (x : Fin (k+1) → A) (z) :
    s.draw μ (Function.update α g x) (P.loc j) z =
    P.fixed α μ j z * P.factor α μ j x z := by
  cases z with
  | none => simp [Scheme.draw,optional,fixed,factor]
  | some z =>
    by_cases h : P.others α j z <;> by_cases ha : ∀ a, allows s.R (x a) (some z) <;>
      simp [Scheme.draw,optional,pair,raw,P.fits_update,fixed,factor,h,ha,div_eq_mul_inv,mul_assoc]

variable [Fintype T]
abbrev Obs (T B : Type) := T → Option (B × B)
def scale (y : Obs T B) := ∏ j, P.fixed α μ j (y j)
def tilt (y : Obs T B) (x : Fin (k+1) → A) := ∏ j, P.factor α μ j x (y j)
def law (x : Fin (k+1) → A) (y : Obs T B) :=
  product (fun j => s.draw μ (Function.update α g x) (P.loc j)) y

lemma factorization (x : Fin (k+1) → A) (y : Obs T B) :
    P.law α μ x y = P.scale α μ y * P.tilt α μ y x := by
  unfold law scale tilt product
  simp_rw [P.single, prod_mul_distrib]

variable [Fintype K] [Nonempty A] [Nonempty B] {M : ℝ} {μ : B → ℝ}

lemma law_nonneg (hμ : Admissible (1/10^40) M μ) (x y) : 0 ≤ P.law α μ x y :=
  product_nonneg (fun _ => s.draw_nonneg hμ _ _) y

lemma law_sum [DecidableEq T] (hμ : Admissible (1/10^40) M μ) (x) :
    ∑ y, P.law α μ x y = 1 := product_sum (fun _ => s.sum_draw hμ _ _)

theorem mean [DecidableEq T] [DecidableEq A] (hμ : Admissible (1/10^40) M μ) (a : A) :
    ∑ y, (∑ x, uniform (Fin (k+1) → A) * P.law α μ x y) *
      posterior (P.tilt α μ y) a = uniform A :=
  Bayes.mean _ _ _ (P.law_nonneg α hμ) (P.law_sum α hμ) (P.factorization α μ) a

end Panel
end
end Cube1035.Draw
end

/- Tilt -/
section
namespace Cube1035.Draw.Panel
open Finset Balance Posterior
noncomputable section

variable {K I A B T : Type} {k : ℕ} [Fintype A] [Fintype B] [Fintype T]
variable {s : Scheme K I A B (k+1)} {g : K} (P : Panel s g T)
variable [DecidableEq K] (α : Tuples K A (k+1)) {μ : B → ℝ} {M : ℝ}

open scoped Classical in
def compatible (R : A → B → Prop) (y : Obs T B) :=
  univ.filter fun a : A => ∀ j, allows R a (y j)

omit [Fintype B] in
@[simp] theorem mem_compatible {y : Obs T B} {R : A → B → Prop} {a : A} :
    a ∈ compatible R y ↔ ∀ j, allows R a (y j) := by
  simp [compatible]

def active (y : Obs T B) := univ.filter fun j => (y j).isSome

lemma outside (y : Obs T B) (x : Fin (k+1) → A) (h : ¬∀ a, x a ∈ compatible s.R y) :
    P.tilt α μ y x = 0 := by
  simp only [mem_compatible] at h
  obtain ⟨a,ha⟩ := not_forall.mp h
  obtain ⟨j,hj⟩ := not_forall.mp ha
  apply prod_eq_zero (mem_univ j)
  cases he : y j with
  | none => simp [he,allows] at hj
  | some b =>
    rw [he] at hj
    exact ite_eq_right (fun h => hj (h a))

variable [Fintype K] [Nonempty A] [Nonempty B]

omit [Fintype T] in
lemma inv_ge_one (hμ : Admissible (1/10^40) M μ) (j : T)
    (β : Tuples K A (k+1)) :
    1 ≤ (Aux.ξ s.R (s.entries (P.loc j) β) μ)⁻¹ := by
  have h := ((s.eq4 (P.loc j) hμ).1 β).1
  rw [one_le_inv₀ h]
  let f := s.entries (P.loc j) β
  have hm : ∀ b, 0 ≤ μ b := fun b => (Scheme.mu_pos hμ b).le
  have h1 := Aux.loss_nonneg s.R f (fun _ => (uniform_pos B).le)
  have h2 := Aux.loss_nonneg s.R f hm
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (Aux.loss_le _ _ hm hμ.1))
    (sub_le_self _ h1)).trans (sub_le_self _ h2)

theorem weights (hμ : Admissible (1/10^40) M μ) (y : Obs T B) :
    Weights (P.tilt α μ y) (compatible s.R y)
      (Real.exp ((active y).card * (1/10^35))) := by
  refine ⟨P.outside α y, ?_⟩
  intro x hx
  have hf (j : T) : 1 ≤ P.factor α μ j x (y j) ∧
      P.factor α μ j x (y j) ≤ if (y j).isSome then Real.exp (1/10^35) else 1 := by
    have ha (a) := mem_compatible.mp (hx a) j
    cases he : y j with
    | none => simp [factor]
    | some b =>
      simp only [he] at ha
      simp only [factor,ite_eq_left ha,Option.isSome_some,ite_true]
      exact ⟨P.inv_ge_one hμ j _, ((s.eq4 _ hμ).1 _).2⟩
  constructor
  · exact one_le_prod₀ fun j _ => (hf j).1
  · apply le_trans (prod_le_prod₀ (s := univ) (fun j _ => zero_le_one.trans (hf j).1)
      (fun j _ => (hf j).2))
    rw [←prod_filter,prod_const,←Real.exp_nat_mul]
    exact le_rfl

theorem row_bounds [DecidableEq A] (hμ : Admissible (1/10^40) M μ) (y : Obs T B)
    {q : ℝ} (hq : 0 ≤ q) (hc : ((active y).card : ℝ) ≤ 10^8 * q)
    (hs : Real.exp (-((1/10^12)*q)) * (Fintype.card A : ℝ) ≤ (compatible s.R y).card) :
    (∑ a, posterior (P.tilt α μ y) a = 1) ∧
    (∀ a, 0 < posterior (P.tilt α μ y) a ↔ a ∈ compatible s.R y) ∧
    ∀ a ∈ compatible s.R y,
      Real.exp (-((1/10^35)*10^8*q)) / (Fintype.card A : ℝ) ≤ posterior (P.tilt α μ y) a ∧
      posterior (P.tilt α μ y) a ≤ Real.exp ((2/10^12)*q) / (Fintype.card A : ℝ) := by
  have hp : 0 < ((compatible s.R y).card : ℝ) := lt_of_lt_of_le (by positivity) hs
  have hw := P.weights α hμ y
  refine ⟨hw.sum_one (card_pos.mp (by exact_mod_cast hp)), hw.support,
    fun _ ha => hw.eq7 hq (Real.exp_le_exp.mpr ?_) hs ha⟩
  linarith only [hc]

end
end Cube1035.Draw.Panel
end

/- Resample -/
section
namespace Cube1035.Draw
open Finset Balance Rows Posterior
noncomputable section

variable {K I A B X : Type} {k : ℕ}

theorem resample [Fintype K] [DecidableEq K] [Fintype X] [Nonempty X]
    (g : K) (F : (K → X) → ℝ) :
    ∑ α, uniform (K → X) * F α =
      ∑ α, uniform (K → X) * ∑ x, uniform X * F (Function.update α g x) := by
  let swap (z : (K → X) × X) := (Function.update z.1 g z.2, z.1 g)
  have hi : Function.Involutive swap := by
    intro z
    simp [swap]
  let G (z : (K → X) × X) := uniform (K → X) * (uniform X * F z.1)
  have he : ∑ z, G z = ∑ z, G (swap z) :=
    Fintype.sum_equiv hi.toPerm _ _ (fun z => congrArg G (hi z).symm)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  unfold G swap at he
  have hu (β : K → X) : ∑ _ : X, uniform (K → X) * (uniform X * F β) =
      uniform (K → X) * F β := by
    rw [←mul_sum,←sum_mul,sum_uniform,one_mul]
  simp only [hu] at he
  exact he.trans (sum_congr rfl fun β _ => (mul_sum _ _ _).symm)

namespace Panel
variable [Fintype A] [Fintype B] [DecidableEq K]
variable {s : Scheme K I A B (k+1)} {g : K} {S : Finset I} (P : Panel s g (↥S))
variable (α : Tuples K A (k+1)) (μ : B → ℝ)

lemma tilt_update (x) (y : Obs (↥S) B) :
    P.tilt (Function.update α g x) μ y = P.tilt α μ y := by
  funext u
  unfold tilt
  refine prod_congr rfl fun j _ => ?_
  cases hy : y j <;> simp [factor]

def row [DecidableEq A] (z : Sample K I A B (k+1)) (a : A) :=
  posterior (P.tilt z.1 μ (fun i => z.2 i.val)) a

variable [Fintype K] [Fintype I] [DecidableEq I] [DecidableEq A] [DecidableEq B]
variable [Nonempty A] [Nonempty B] {M : ℝ} {μ : B → ℝ}

theorem row_mean (hμ : Admissible (1/10^40) M μ) (hl : ∀ i, P.loc i = i.val) (a : A) :
    ∑ z, s.w μ z * P.row μ z a = uniform A := by
  let F (β : Tuples K A (k+1)) :=
    ∑ v, product (s.draw μ β) v * P.row μ (β,v) a
  have hF (β : Tuples K A (k+1)) (x) :
      F (Function.update β g x) =
      ∑ y, P.law β μ x y * posterior (P.tilt β μ y) a := by
    unfold F row
    simp_rw [P.tilt_update]
    rw [projected_sum (s.sum_draw hμ _) S (fun y => posterior (P.tilt β μ y) a)]
    simp only [law,product,hl]
  have hb (β : Tuples K A (k+1)) :
      ∑ x, uniform (Fin (k+1) → A) * F (Function.update β g x) = uniform A := by
    simp_rw [hF,mul_sum,←mul_assoc]
    rw [sum_comm]
    simp_rw [←sum_mul]
    exact P.mean β hμ a
  rw [Fintype.sum_prod_type]
  simp only [Scheme.w,mul_assoc,←mul_sum]
  rw [mul_sum]
  change ∑ β, uniform (Tuples K A (k+1)) * F β = _
  rw [resample g F]
  simp only [hb,←sum_mul,sum_uniform,one_mul]

omit [Fintype I] [DecidableEq I] [DecidableEq B] in
theorem row_nonneg (hμ : Admissible (1/10^40) M μ) (z) (a : A) : 0 ≤ P.row μ z a := by
  have h := P.weights z.1 hμ (fun i : ↥S => z.2 i.val)
  by_cases ha : a ∈ compatible s.R (fun i : ↥S => z.2 i.val)
  · exact ((h.support a).mpr ha).le
  · exact (h.posterior_zero ha).symm.le

theorem truncated_mean (hμ : Admissible (1/10^40) M μ) (hl : ∀ i, P.loc i = i.val)
    (G : Sample K I A B (k+1) → Prop) [DecidablePred G] (a : A) :
    ∑ z, s.w μ z * (if G z then P.row μ z a else 0) ≤ uniform A := by
  apply le_trans _ (P.row_mean hμ hl a).le
  refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (s.w_nonneg hμ z)
  split
  · exact le_rfl
  · exact P.row_nonneg hμ z a

end Panel
end
end Cube1035.Draw
end

/- OddLaw -/
section
namespace Cube1035.Model
open Finset Draw Levels Rows
noncomputable section
variable {n k : ℕ}

def consult (u : Left n) (j : Level n) : Finset (Triple n) :=
  univ.filter fun i => Nat.dist j.val i.2.2.val ≤ 1 ∧ key u.val ∈ nearby i.2.1 ∧
    Height.ham u.val i.1 ≤ n/1000+1

def observed (u : Left n) (j : Level n) {l : ℕ} (z : Ω n l) :
    Panel.Obs (↥(consult u j)) (Right n) := fun i => z.2 i.val

namespace Input
variable (H : Input n) (hl : k+1 ≤ 10^14)

def inspect (u : Left n) (j : Level n) :
    Panel (H.scheme hl) (key u.val) (↥(consult u j)) where
  loc i := i.val
  near i := (mem_filter.mp i.property).2.2.1

def good (u : Left n) (j : Level n) (z : Ω n (k+1)) : Prop :=
  ((Panel.active (observed u j z)).card : ℝ) ≤ 10^8 * (q n j.val : ℝ) ∧
  Real.exp (-((1/10^12)*(q n j.val : ℝ))) * Fintype.card (Left n) ≤
    (Panel.compatible H.R (observed u j z)).card

variable (μ : Right n → ℝ)

open scoped Classical in
def T (u : Left n) (z : Ω n (k+1)) (a : Left n) :=
  if H.good u 0 z then (H.inspect hl u 0).row μ z a else 0

def Δ (a : Left n) := 1 - (∑ u, ∑ z, (H.scheme hl).w μ z * H.T hl μ u z a) +
  1 / (n : ℝ)^40

theorem T_mean (hμ : μ ∈ ArrayLaw.domain n) (u a : Left n) :
    ∑ z, (H.scheme hl).w μ z * H.T hl μ u z a ≤ Balance.uniform (Left n) := by
  classical
  obtain ⟨hA,hB⟩ := H.both
  exact (H.inspect hl u 0).truncated_mean hμ (fun _ => rfl) (H.good u 0) a

theorem delta_nonneg (hμ : μ ∈ ArrayLaw.domain n) (a : Left n) : 0 ≤ H.Δ hl μ a := by
  obtain ⟨hA,hB⟩ := H.both
  exact add_nonneg (sub_nonneg.mpr
    ((sum_le_sum fun u _ => H.T_mean hl μ hμ u a).trans_eq (Balance.sum_uniform (Left n))))
    (by positivity)

end Input
end
end Cube1035.Model
end

/- Prior -/
section
namespace Cube1035
open Finset Balance Rows Posterior Draw
noncomputable section
namespace Draw.Panel
variable {K I A B T : Type} {k : ℕ} [Fintype A] [Fintype B]
variable {s : Scheme K I A B (k+1)} {g : K} (P : Panel s g T)
variable [Fintype K] [DecidableEq K] [Nonempty A] [Nonempty B]
variable (α : Tuples K A (k+1)) {S : Set (B → ℝ)} {M : ℝ}

theorem continuous_factor (hs : ∀ μ ∈ S, Admissible (1/10^40) M μ)
    (j : T) (x : Fin (k+1) → A) (z) :
    ContinuousOn (fun μ => P.factor α μ j x z) S := by
  cases z with
  | none => exact continuousOn_const
  | some b =>
    by_cases h : ∀ a, allows s.R (x a) (some b)
    · simp only [factor,ite_eq_left h]
      exact (s.continuous_ξ _ _).continuousOn.inv₀
        fun μ hμ => ((s.eq4 _ (hs μ hμ)).1 _).1.ne'
    · simp only [factor,ite_eq_right h]
      exact continuousOn_const

variable [Fintype T]

theorem continuous_tilt (hs : ∀ μ ∈ S, Admissible (1/10^40) M μ)
    (y : Obs T B) (x : Fin (k+1) → A) :
    ContinuousOn (fun μ => P.tilt α μ y x) S :=
  continuousOn_finsetProd univ (fun j _ => P.continuous_factor α hs j x (y j))

theorem continuous_posterior [DecidableEq A] (hs : ∀ μ ∈ S, Admissible (1/10^40) M μ)
    (y : Obs T B) (a : A) :
    ContinuousOn (fun μ => posterior (P.tilt α μ y) a) S := by
  by_cases ha : a ∈ compatible s.R y
  · have hd : ContinuousOn (fun μ => ∑ x, P.tilt α μ y x) S :=
      continuousOn_finsetSum univ fun x _ => P.continuous_tilt α hs y x
    apply ContinuousOn.div _ hd
      (fun μ hμ => ((P.weights α (hs μ hμ) y).total_pos ⟨a,ha⟩).ne')
    refine continuousOn_finsetSum univ fun x _ => ?_
    by_cases h : x 0 = a
    · simp only [ite_eq_left h]
      exact P.continuous_tilt α hs y x
    · simp only [ite_eq_right h]
      exact continuousOn_const
  · exact (continuousOn_const (c := (0:ℝ))).congr fun μ hμ =>
      (P.weights α (hs μ hμ) y).posterior_zero ha
end Draw.Panel

namespace Model.Input
variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14)

theorem continuous_row (u : Left n) (j : Level n) (z : Ω n (k+1)) (a : Left n) :
    ContinuousOn (fun μ => (H.inspect hl u j).row μ z a) (ArrayLaw.domain n) := by
  obtain ⟨hA,hB⟩ := H.both
  exact (H.inspect hl u j).continuous_posterior z.1 (fun _ hμ => hμ)
    (observed u j z) a

theorem good_row {μ : Right n → ℝ} (hμ : μ ∈ ArrayLaw.domain n)
    {u : Left n} {j : Level n} {z : Ω n (k+1)} (hg : H.good u j z) :
    (∑ a, (H.inspect hl u j).row μ z a = 1) ∧
    (∀ a, 0 < (H.inspect hl u j).row μ z a ↔ a ∈ Panel.compatible H.R (observed u j z)) ∧
    ∀ a ∈ Panel.compatible H.R (observed u j z),
      Real.exp (-((1/10^35)*10^8*(Levels.q n j.val:ℝ))) / (Fintype.card (Left n) : ℝ)
          ≤ (H.inspect hl u j).row μ z a ∧
      (H.inspect hl u j).row μ z a ≤
        Real.exp ((2/10^12)*(Levels.q n j.val:ℝ)) / (Fintype.card (Left n) : ℝ) := by
  obtain ⟨hA,hB⟩ := H.both
  exact (H.inspect hl u j).row_bounds z.1 hμ (observed u j z)
    (Nat.cast_nonneg _) hg.1 hg.2

end Model.Input
end
end Cube1035
end

/- Counts -/
section
/-! Exponential activation count estimates for §2, equation (5).
https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1035-spanning-hypercube/proof.md
-/

namespace Cube1035.Counts

open Finset Real

variable {I Ω : Type} [Fintype I] [Fintype Ω]

theorem bern_moment (w Y : Ω → ℝ) (hw1 : ∑ o, w o = 1)
    (hY : ∀ o, Y o = 0 ∨ Y o = 1) (s : ℝ) :
    (∑ o, w o * exp (s * Y o)) ≤ exp ((∑ o, w o * Y o) * (exp s - 1)) := by
  calc
    _ = ∑ o, (w o + (w o * Y o) * (exp s - 1)) := by
      refine sum_congr rfl fun o _ => ?_
      rcases hY o with he | he
      · simp [he]
      · rw [he, mul_one, mul_one]
        ring
    _ = (∑ o, w o * Y o) * (exp s - 1) + 1 := by
      rw [sum_add_distrib, ← sum_mul, hw1, add_comm]
    _ ≤ _ := add_one_le_exp _

variable (w : Ω → ℝ) (X : I → Ω → ℝ) {q : ℝ}

theorem sum_moment (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1)
    (hX : ∀ i o, X i o = 0 ∨ X i o = 1) (hi : Hoeffding.Independent w X) (s : ℝ) :
    (∑ o, w o * exp (s * ∑ i, X i o)) ≤ exp ((∑ i, ∑ o, w o * X i o) * (exp s - 1)) := by
  simp_rw [mul_sum, exp_sum]
  rw [hi (fun _ x => exp (s*x)), sum_mul, exp_sum]
  exact prod_le_prod₀ (fun i _ => sum_nonneg fun o _ => mul_nonneg (hw o) (exp_pos _).le)
    (fun i _ => bern_moment w (X i) hw1 (hX i) s)

private theorem exp_neg_one : exp (-1) ≤ 4/9 := by
  have hh : (3 : ℝ)/2 ≤ exp (1/2) := by linarith [add_one_le_exp (1/2)]
  have h := mul_self_le_mul_self (by norm_num) hh
  rw [← exp_add, show (1:ℝ)/2 + 1/2 = 1 by norm_num] at h
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
  linarith

private theorem exp_one : exp 1 ≤ 4 := by
  have hh : exp (1/2) ≤ 2 := by
    linarith [Hoeffding.exp_upper (show (1:ℝ)/2 ≤ 1/2 by norm_num)]
  have h := mul_self_le_mul_self (exp_pos _).le hh
  rw [← exp_add, show (1:ℝ)/2 + 1/2 = 1 by norm_num] at h
  linarith

theorem few (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1)
    (hX : ∀ i o, X i o = 0 ∨ X i o = 1) (hi : Hoeffding.Independent w X)
    (hq : 0 ≤ q) (hmean : 2*q ≤ ∑ i, ∑ o, w o * X i o) :
    (∑ o ∈ univ.filter (fun o => (∑ i, X i o) < q), w o) ≤ exp (-0.1*q) := by
  have hm : (∑ o, w o * exp (1 * (-(∑ i, X i o)))) ≤
      exp ((∑ i, ∑ o, w o * X i o) * (exp (-1) - 1)) := by
    simpa only [one_mul, neg_mul] using sum_moment w X hw hw1 hX hi (-1)
  have hp := Hoeffding.markov (u := -q) w (fun o => -(∑ i, X i o)) hw zero_le_one hm
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun o _ _ => hw o)) (hp.trans ?_)
  · intro o ho
    obtain ⟨hu,h⟩ := mem_filter.mp ho
    exact mem_filter.mpr ⟨hu,neg_le_neg h.le⟩
  · apply exp_le_exp.mpr
    have h0 : 0 ≤ ∑ i, ∑ o, w o * X i o := by linarith
    linarith only [hq,hmean,mul_le_mul_of_nonneg_left exp_neg_one h0]

theorem many_relaxed (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1)
    (hX : ∀ i o, X i o = 0 ∨ X i o = 1) (hi : Hoeffding.Independent w X)
    (hq : 0 ≤ q) (hmean : (∑ i, ∑ o, w o * X i o) ≤ 12000000*q) :
    (∑ o ∈ univ.filter (fun o => (∑ i, X i o) > 10^8*q), w o) ≤ exp (-0.1*q) := by
  have hm := sum_moment w X hw hw1 hX hi 1
  have hp := Hoeffding.markov (u := 10^8*q) w (fun o => ∑ i, X i o) hw zero_le_one hm
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun o _ _ => hw o)) (hp.trans ?_)
  · intro o ho
    obtain ⟨hu,h⟩ := mem_filter.mp ho
    exact mem_filter.mpr ⟨hu,h.le⟩
  · apply exp_le_exp.mpr
    have h0 : 0 ≤ ∑ i, ∑ o, w o * X i o := by
      refine sum_nonneg fun i _ => sum_nonneg fun o _ => mul_nonneg (hw o) ?_
      rcases hX i o with h | h <;> simp [h]
    linarith only [hq,hmean,mul_le_mul_of_nonneg_left exp_one h0]

theorem many (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1)
    (hX : ∀ i o, X i o = 0 ∨ X i o = 1) (hi : Hoeffding.Independent w X)
    (hq : 0 ≤ q) (hmean : (∑ i, ∑ o, w o * X i o) ≤ 11214000*q) :
    (∑ o ∈ univ.filter (fun o => (∑ i, X i o) > 10^8*q), w o) ≤ exp (-0.1*q) :=
  many_relaxed w X hw hw1 hX hi hq (by linarith)

/-- One activation may be prescribed, increasing the expected count by at most one. -/
theorem many_prescribed (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1)
    (hX : ∀ i o, X i o = 0 ∨ X i o = 1) (hi : Hoeffding.Independent w X)
    (hq : 1 ≤ q) (hmean : (∑ i, ∑ o, w o * X i o) ≤ 11214000*q+1) :
    (∑ o ∈ univ.filter (fun o => (∑ i, X i o) > 10^8*q), w o) ≤ exp (-0.1*q) :=
  many_relaxed w X hw hw1 hX hi (by linarith) (by linarith)

end Cube1035.Counts
end

/- Even -/
section
namespace Cube1035.Model
open Finset Draw Levels Rows
noncomputable section
variable {n : ℕ}

def pool (v : Right n) (j : Level n) : Finset (Triple n) :=
  univ.filter fun i => i.2.1 = key v.val ∧ i.2.2 = j ∧ Height.ham v.val i.1 ≤ n/1000

def candidates (v : Right n) (j : Level n) {l : ℕ} (z : Ω n l) : Finset (Triple n) :=
  (pool v j).filter fun i => (z.2 i).isSome

end
end Cube1035.Model
end

/- Actual -/
section
namespace Cube1035.Model.Input
open Finset Draw Levels Rows Balance
noncomputable section

variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14)
variable (z : Ω n (k+1))

def bad (x : Word n) (d : ℕ) : Prop :=
  ∃ hd : d ≤ J n, if h : oddWord x then ¬H.good ⟨x,h⟩ ⟨d,Nat.lt_succ_of_le hd⟩ z
    else (candidates ⟨x,h⟩ ⟨d,Nat.lt_succ_of_le hd⟩ z).card < q n d

@[simp] lemma bad_left (u : Left n) (j : Level n) :
    H.bad z u.val j.val ↔ ¬H.good u j z := by
  simp [bad,u.property,Nat.le_of_lt_succ j.isLt]

@[simp] lemma bad_right (v : Right n) (j : Level n) :
    H.bad z v.val j.val ↔ (candidates v j z).card < q n j.val := by
  simp [bad,v.property,Nat.le_of_lt_succ j.isLt]

def ht (x : Word n) := Height.height (J n) (H.bad z) x

lemma good_left {u : Left n} {j : Level n} (hj : H.ht z u.val = j.val) :
    H.good u j z := by
  by_contra hn
  have he := (H.bad_left z u j).mpr hn
  have hd := Height.height_dominates (J n) (H.bad z) u.val (Nat.le_of_lt_succ j.isLt) he
  change 1 + j.val ≤ H.ht z u.val at hd
  omega

lemma good_right {v : Right n} {j : Level n} (hj : H.ht z v.val = j.val) :
    q n j.val ≤ (candidates v j z).card := by
  by_contra! hn
  have he := (H.bad_right z v j).mpr hn
  have hd := Height.height_dominates (J n) (H.bad z) v.val (Nat.le_of_lt_succ j.isLt) he
  change 1 + j.val ≤ H.ht z v.val at hd
  omega

/-- Overflow rows are defined to be uniform so every sampled matrix is stochastic.
Events used for inference exclude overflow at the vertex and all its neighbors. -/
def p (μ : Right n → ℝ) (u a : Left n) : ℝ :=
  if hu : H.ht z u.val ≤ J n then
    (H.inspect hl u ⟨_,Nat.lt_succ_of_le hu⟩).row μ z a
  else uniform (Left n)

variable {μ : Right n → ℝ}

lemma p_eq {u : Left n} {j : Level n} (hj : H.ht z u.val = j.val) :
    H.p hl z μ u = (H.inspect hl u j).row μ z := by
  funext a
  have h : H.ht z u.val ≤ J n := hj.trans_le (Nat.le_of_lt_succ j.isLt)
  rw [p,dite_eq_left h,show (⟨_,Nat.lt_succ_of_le h⟩ : Level n) = j from Fin.ext hj]

theorem p_nonneg (hμ : μ ∈ ArrayLaw.domain n) (u a : Left n) : 0 ≤ H.p hl z μ u a := by
  obtain ⟨hA,hB⟩ := H.both
  unfold p
  split
  · exact Panel.row_nonneg _ hμ z a
  · exact (uniform_pos _).le

theorem p_sum (hμ : μ ∈ ArrayLaw.domain n) (u : Left n) : ∑ a, H.p hl z μ u a = 1 := by
  by_cases h : H.ht z u.val ≤ J n
  · let j : Level n := ⟨_,Nat.lt_succ_of_le h⟩
    have he : H.ht z u.val = j.val := rfl
    rw [H.p_eq hl z he]
    exact (H.good_row hl hμ (H.good_left z he)).1
  · have := H.both.1
    simpa only [p,dite_eq_right h] using sum_uniform (Left n)

theorem continuous_p (u a : Left n) :
    ContinuousOn (fun μ => H.p hl z μ u a) (ArrayLaw.domain n) := by
  by_cases h : H.ht z u.val ≤ J n
  · simp only [p,dite_eq_left h]
    exact H.continuous_row hl u _ z a
  · simp only [p,dite_eq_right h]
    exact continuousOn_const

theorem p_support (hμ : μ ∈ ArrayLaw.domain n) {ρ : Right n → ℝ}
    (hρ : ρ ∈ ArrayLaw.domain n) (u a : Left n) :
    0 < H.p hl z μ u a ↔ 0 < H.p hl z ρ u a := by
  by_cases h : H.ht z u.val ≤ J n
  · let j : Level n := ⟨_,Nat.lt_succ_of_le h⟩
    have he : H.ht z u.val = j.val := rfl
    have hg := H.good_left z he
    rw [H.p_eq hl z he,H.p_eq hl z he,(H.good_row hl hμ hg).2.1 a,
      (H.good_row hl hρ hg).2.1 a]
  · simp only [p,dite_eq_right h]

def event (v : Right n) (j : Level n) : Prop :=
  H.ht z v.val = j.val ∧ ∀ u ∈ neigh v, H.ht z u.val ≤ J n

lemma unique_event {v : Right n} {i j : Level n} (hi : H.event z v i)
    (hj : H.event z v j) : i = j := Fin.ext (hi.1.symm.trans hj.1)

theorem consults_candidate {v : Right n} {j : Level n} (hv : H.event z v j)
    {u : Left n} (hu : u ∈ neigh v) {l : Level n} (hl' : H.ht z u.val = l.val)
    {i : Triple n} (hi : i ∈ candidates v j z) : i ∈ consult u l := by
  have edge' : Height.ham u.val v.val = 1 := mem_neigh.mp hu
  have hd : Nat.dist (H.ht z u.val) (H.ht z v.val) ≤ 1 :=
    Height.height_adjacent _ _ edge'
  obtain ⟨hg,hj,hx⟩ := (mem_filter.mp (mem_filter.mp hi).1).2
  rw [hl',hv.1] at hd
  refine mem_filter.mpr ⟨mem_univ _,hj.symm ▸ hd,?_,?_⟩
  · rw [hg,mem_nearby,Keys.dist_comm]
    exact Keys.adjacent _ _ _ edge'
  · have := Height.ham_triangle u.val v.val i.1
    omega

theorem available (hμ : μ ∈ ArrayLaw.domain n) {v : Right n} {j : Level n}
    (hv : H.event z v j) {u : Left n} (hu : u ∈ neigh v)
    {a : Left n} (ha : 0 < H.p hl z μ u a) {i : Triple n} (hi : i ∈ candidates v j z) :
    Panel.allows H.R a (z.2 i) := by
  let l : Level n := ⟨_,Nat.lt_succ_of_le (hv.2 u hu)⟩
  have he : H.ht z u.val = l.val := rfl
  rw [H.p_eq hl z he,(H.good_row hl hμ (H.good_left z he)).2.1 a] at ha
  exact Panel.mem_compatible.mp ha ⟨i,H.consults_candidate z hv hu he hi⟩

end
end Cube1035.Model.Input
end

/- Delta -/
section
/-! The exact loss of mass after level-zero truncation in §3. -/
namespace Cube1035.Model.Input

open Finset Draw Levels Rows
open scoped Classical

variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14) (μ : Right n → ℝ)

theorem T_sum (hμ : μ ∈ ArrayLaw.domain n) (u : Left n) (z : Ω n (k+1)) :
    ∑ a, H.T hl μ u z a = if H.good u 0 z then 1 else 0 := by
  by_cases hg : H.good u 0 z
  · simp only [T, hg, ite_true]
    exact (H.good_row hl hμ hg).1
  · simp [T, hg]

theorem T_defect (hμ : μ ∈ ArrayLaw.domain n) (u : Left n) :
    1 - (∑ a, ∑ z, (H.scheme hl).w μ z * H.T hl μ u z a) =
      Height.mass ((H.scheme hl).w μ) (fun z => ¬ H.good u 0 z) := by
  rw [sum_comm, ← ((H.probability_law hl).1 μ hμ).2, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_sum, H.T_sum hl μ hμ]
  by_cases hg : H.good u 0 z <;> simp [hg]

theorem sum_delta (hμ : μ ∈ ArrayLaw.domain n) :
    ∑ a, H.Δ hl μ a =
    (∑ u, Height.mass ((H.scheme hl).w μ) (fun z => ¬ H.good u 0 z)) +
      (Fintype.card (Left n) : ℝ) * (1 / (n : ℝ)^40) := by
  simp_rw [← H.T_defect hl μ hμ]
  unfold Δ
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    sum_const (b := 1 / (n : ℝ)^40), card_univ, nsmul_eq_mul]
  rw [sum_comm (f := fun a u => ∑ z, (H.scheme hl).w μ z * H.T hl μ u z a)]

theorem sum_delta_le (hμ : μ ∈ ArrayLaw.domain n)
    (hbad : ∀ u : Left n, Height.mass ((H.scheme hl).w μ) (fun z => ¬ H.good u 0 z) ≤
      1 / (n : ℝ)^40) :
    ∑ a, H.Δ hl μ a ≤ 2 * (Fintype.card (Left n) : ℝ) / (n : ℝ)^40 := by
  have ht := sum_le_sum (s := univ) fun u _ => hbad u
  rw [sum_const, card_univ, nsmul_eq_mul] at ht
  rw [H.sum_delta hl μ hμ]
  exact (add_le_add ht le_rfl).trans_eq (by ring)

theorem continuous_T (u : Left n) (z : Ω n (k+1)) (a : Left n) :
    ContinuousOn (fun μ => H.T hl μ u z a) (ArrayLaw.domain n) := by
  by_cases hg : H.good u 0 z
  · simp only [T, hg, ite_true]
    exact H.continuous_row hl u 0 z a
  · simp only [T, ite_eq_right hg]
    exact continuousOn_const

theorem continuous_delta (a : Left n) :
    ContinuousOn (fun μ => H.Δ hl μ a) (ArrayLaw.domain n) := by
  unfold Δ
  refine (continuousOn_const.sub ?_).add continuousOn_const
  exact continuousOn_finsetSum univ fun u _ =>
    continuousOn_finsetSum univ fun z _ =>
      ((H.probability_law hl).2.1 z).mul (H.continuous_T hl u z a)


end Cube1035.Model.Input
end

/- Adjusted -/
section
namespace Cube1035.Model.Input
open Finset Draw Levels Rows Transport
noncomputable section

variable {n k : ℕ} (H : Input n) (hl : k+1 ≤ 10^14) {c : ℝ} (hc : 0 < c)
variable (z : Ω n (k+1)) {μ : Right n → ℝ}

def r (c : ℝ) (z : Ω n (k+1)) (μ : Right n → ℝ) :=
  comparison (H.p hl z μ) (H.Δ hl μ) c

include hc in
theorem r_law (hμ : μ ∈ ArrayLaw.domain n) (u : Left n) :
    (∀ a, 0 ≤ H.r hl c z μ u a) ∧ (∑ a, H.r hl c z μ u a) = 1 ∧
    ∀ a, H.p hl z μ u a ≤ (1+c * ∑ i, H.Δ hl μ i)*H.r hl c z μ u a :=
  EntropyMix.comparison_dom _ _ hc (H.delta_nonneg hl μ hμ) le_rfl
    (H.p_nonneg hl z hμ) (H.p_sum hl z hμ) u

include hc in
theorem boost_ge (hμ : μ ∈ ArrayLaw.domain n) (u a : Left n) :
    H.p hl z μ u a ≤ boosted (H.p hl z μ) (H.Δ hl μ) c u a := by
  unfold boosted
  apply le_add_of_nonneg_right
  split
  · exact mul_nonneg hc.le (H.delta_nonneg hl μ hμ _)
  · exact le_rfl

include hc in
theorem den_ge (hμ : μ ∈ ArrayLaw.domain n) (u : Left n) :
    1 ≤ ∑ a, boosted (H.p hl z μ) (H.Δ hl μ) c u a :=
  (H.p_sum hl z hμ u).symm.le.trans (sum_le_sum fun a _ => H.boost_ge hl hc z hμ u a)

include hc in
theorem r_pos (hμ : μ ∈ ArrayLaw.domain n) (u a : Left n) :
    0 < H.r hl c z μ u a ↔ 0 < H.p hl z μ u a := by
  rw [r,comparison,div_pos_iff_of_pos_right (zero_lt_one.trans_le (H.den_ge hl hc z hμ u))]
  by_cases hp : 0 < H.p hl z μ u a
  · exact iff_of_true (hp.trans_le (H.boost_ge hl hc z hμ u a)) hp
  · simp [boosted,hp]

include hc in
theorem r_support (hμ : μ ∈ ArrayLaw.domain n) {ρ : Right n → ℝ}
    (hρ : ρ ∈ ArrayLaw.domain n) (u a : Left n) :
    0 < H.r hl c z μ u a ↔ 0 < H.r hl c z ρ u a := by
  rw [H.r_pos hl hc z hμ,H.r_pos hl hc z hρ,H.p_support hl z hμ hρ]

theorem continuous_boost (c : ℝ) (u a : Left n) :
    ContinuousOn (fun μ => boosted (H.p hl z μ) (H.Δ hl μ) c u a) (ArrayLaw.domain n) := by
  by_cases h : ∃ ρ ∈ ArrayLaw.domain n, 0 < H.p hl z ρ u a
  · obtain ⟨ρ,hρ,hp⟩ := h
    refine ((H.continuous_p hl z u a).add
      ((continuousOn_const (c := c)).mul (H.continuous_delta hl a))).congr ?_
    intro μ hμ
    simp [boosted,(H.p_support hl z hρ hμ u a).mp hp]
  · refine (H.continuous_p hl z u a).congr ?_
    intro μ hμ
    have he : ¬0 < H.p hl z μ u a := fun hp => h ⟨μ,hμ,hp⟩
    simp [boosted,he]

include hc in
theorem continuous_r (u a : Left n) :
    ContinuousOn (fun μ => H.r hl c z μ u a) (ArrayLaw.domain n) :=
  (H.continuous_boost hl z c u a).div (continuousOn_finsetSum univ fun b _ =>
    H.continuous_boost hl z c u b) fun _ hμ => (zero_lt_one.trans_le
      (H.den_ge hl hc z hμ u)).ne'

theorem delta_le (hμ : μ ∈ ArrayLaw.domain n) (a : Left n) : H.Δ hl μ a ≤ 2 := by
  obtain ⟨hA,hB⟩ := H.both
  have h : 0 ≤ ∑ u, ∑ y, (H.scheme hl).w μ y * H.T hl μ u y a := by
    refine sum_nonneg fun u _ => sum_nonneg fun y _ =>
      mul_nonneg ((H.scheme hl).w_nonneg hμ y) ?_
    unfold T
    split
    · exact Panel.row_nonneg _ hμ y a
    · exact le_rfl
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from le_trans (by decide) H.hn)
  have he : (1:ℝ)/(n:ℝ)^40 ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ hn)
  unfold Δ
  linarith only [h,he]

include hc in
theorem r_le (hμ : μ ∈ ArrayLaw.domain n) (u a : Left n) :
    H.r hl c z μ u a ≤ H.p hl z μ u a + c * 2 := by
  apply (div_le_self ((H.p_nonneg hl z hμ u a).trans (H.boost_ge hl hc z hμ u a))
    (H.den_ge hl hc z hμ u)).trans
  unfold boosted
  apply add_le_add_right
  split
  · exact mul_le_mul_of_nonneg_left (H.delta_le hl hμ a) hc.le
  · positivity

end
end Cube1035.Model.Input
end

