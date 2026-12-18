import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 900000 in

theorem Conjectures.Vizing.RationalBoxRelaxationAndRefinement : (by
  classical
  exact ∀ p₀ p p₁ q₀ q q₁ L U V : ℝ,
    0 ≤ p₀ → p₀ ≤ p → p ≤ p₁ → p₁ ≤ 251/500 →
    0 ≤ q₀ → q₀ ≤ q → q ≤ q₁ → q₁ ≤ 251/500 →
    0 ≤ L → 0 ≤ U → U ≤ V →
    let d : ℝ := 1401/2000
    let t := 3*d-2
    let σ := fun (c : ℕ) (p q L : ℝ) =>
      if c = 1 then 1 - q else if c = 2 then 2 - 3*q/2 - L/2
      else if c = 3 then 3 - 2*q - 2*L/3 - (d-p)/(1-p)
      else 4 - 5*q/2 - 5*L/6 - 9*(d-p)/(4*(1-p))
    let den := fun (c : ℕ) (x s : ℝ) =>
      let b : ℝ := 7/(72*((c : ℝ)-1))
      (7/12)*(x-7/12)+(119/144-b)*(1-x)+b*s
    let upper := fun a b : ℝ => min (4*(t+b)/(2-b)) (2*(d-a)/(1-a))
    L ≤ upper q q →
    (∀ c : ℕ, 2 ≤ c → c ≤ 4 → L * den c q (σ c p q U) ≤ t+q) →
    L ≤ upper q₀ q₁ ∧
    (∀ c : ℕ, 1 ≤ c → c ≤ 4 →
      let s := σ c p₀ q₁ V
      let D := fun y : ℝ => den c y s
      s ≤ σ c p q U ∧
      (2 ≤ c → 0 < D q₀ → 0 < D q₁ →
        L ≤ max ((t+q₀)/D q₀) ((t+q₁)/D q₁)) ∧
      (∀ a b e j : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ e →
        a*(2*σ c p q U-1+q) ≤ j + b*(d+t+q-p*(2-q))*e →
        a*(2*s-1+q₀) ≤ j + b*(d+t+q₁-p₀*(2-q₁))*e)) ∧
    q*(t+q-p) ≤ (t+q₀+q₁)*q-p*q-q₀*q₁ ∧
    (∀ a b m h f : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ h → 0 ≤ f →
      (1-q)*(a-b*p) + (a-b*p₁)*h + a*(1-q₁)*f ≤
        (1-q)*(a-b*p) + (a-b*p)*h + a*(1-q)*f)) := by
  intro p₀ p p₁ q₀ q q₁ L U V hp0 hp hp' hp1 hq0 hq hq' hq1 hl hu huv d t σ den upper hlq hden
  have hp'0 : 0 < 1-p := by linarith
  have hp00 : 0 < 1-p₀ := by linarith
  have hq'0 : 0 < 1-q := by linarith
  have hq00 : 0 < 1-q₀ := by linarith
  have hq10 : 0 < 2-q₁ := by linarith
  have rd : (d-p)/(1-p) ≤ (d-p₀)/(1-p₀) := by
    rw [div_le_div_iff₀ hp'0 hp00]
    dsimp [d]; linarith
  have rd' : 9*(d-p)/(4*(1-p)) ≤ 9*(d-p₀)/(4*(1-p₀)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    dsimp [d]; linarith
  refine ⟨?_,?_,?_,?_⟩
  · exact le_trans hlq (min_le_min (by
      rw [div_le_div_iff₀ (by linarith : 0 < 2-q) hq10]
      dsimp [t,d]; linarith) (by
      rw [div_le_div_iff₀ hq'0 hq00]
      dsimp [d]; linarith))
  · intro c hc hc' s D
    have hs : s ≤ σ c p q U := by
      dsimp only [s,σ]
      split_ifs <;> linarith
    refine ⟨hs,?_,?_⟩
    · intro hc2 _ hpos
      apply le_max_of_le_right
      rw [le_div_iff₀ hpos]
      have hm : D q₁ ≤ den c q (σ c p q U) := by
        dsimp only [D,den]
        interval_cases c <;> norm_num <;> linarith only [hq',hs]
      exact (mul_le_mul_of_nonneg_left hm hl).trans ((hden c hc2 hc').trans (by linarith))
    · intro a b e j ha hb he hj
      have hm : p₀ * (2-q₁) ≤ p * (2-q) :=
        mul_le_mul hp (by linarith) hq10.le (hp0.trans hp)
      exact (mul_le_mul_of_nonneg_left (by linarith : 2*s-1+q₀ ≤ 2*σ c p q U-1+q) ha).trans
        (hj.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hb) he)))
  · linarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hq')]
  · intro a b m h f ha hb hh hf
    exact add_le_add (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hp' hb) _) hh))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) ha) hf)
