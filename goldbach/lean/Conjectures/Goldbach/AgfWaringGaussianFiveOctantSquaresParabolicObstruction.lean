import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


theorem Conjectures.Goldbach.AgfWaringGaussianFiveOctantSquaresParabolicObstruction : (by
  classical
  exact
    let inOct : GaussianInt → Prop := fun q => 0 < q.im ∧ q.im < q.re
    (∀ q₁ q₂ q₃ q₄ q₅ : GaussianInt,
      inOct q₁ → inOct q₂ → inOct q₃ → inOct q₄ → inOct q₅ →
      let z := q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2 + q₄ ^ 2 + q₅ ^ 2
      2 * z.im ≤ z.re ^ 2 - 5) ∧
    (∀ m : ℕ, 3 ≤ m →
      ¬ ∃ q₁ q₂ q₃ q₄ q₅ : GaussianInt,
        inOct q₁ ∧ inOct q₂ ∧ inOct q₃ ∧ inOct q₄ ∧ inOct q₅ ∧
        Prime q₁ ∧ Prime q₂ ∧ Prime q₃ ∧ Prime q₄ ∧ Prime q₅ ∧
        q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2 + q₄ ^ 2 + q₅ ^ 2 = ⟨5, 4 * (m : ℤ)⟩)) := by
  have one (q : GaussianInt) (h : 0 < q.im ∧ q.im < q.re) :
      0 ≤ (q^2).re ∧ 2 * (q^2).im ≤ (q^2).re ^ 2 - 1 := by
    obtain ⟨h1,h2⟩ := h
    have h3 : 1 ≤ q.re - q.im := by omega
    have h4 : 0 ≤ q.re + q.im := by omega
    have hh := le_mul_of_one_le_left h4 h3
    rw [sq q]
    change 0 ≤ q.re * q.re + (-1) * q.im * q.im ∧
      2 * (q.re * q.im + q.im * q.re) ≤ (q.re * q.re + (-1) * q.im * q.im)^2 - 1
    have he : q.re * q.re + (-1) * q.im * q.im = (q.re-q.im)*(q.re+q.im) := by ring
    rw [he]
    refine ⟨h4.trans hh, ?_⟩
    have hy := pow_le_pow_left₀ h4 hh 2
    nlinarith [one_le_pow₀ h3 (n := 2)]
  have add (a b : GaussianInt)
      (ha : 0 ≤ a.re ∧ 2*a.im ≤ a.re^2-1) (k : ℤ)
      (hb : 0 ≤ b.re ∧ 2*b.im ≤ b.re^2-k) :
      0 ≤ (b+a).re ∧ 2*(b+a).im ≤ (b+a).re^2-(k+1) := by
    change 0 ≤ b.re+a.re ∧ 2*(b.im+a.im) ≤ (b.re+a.re)^2-(k+1)
    constructor
    · exact add_nonneg hb.1 ha.1
    · nlinarith [mul_nonneg hb.1 ha.1, hb.2, ha.2]
  constructor
  · intro a b c d e ha hb hc hd he
    exact (add _ _ (one e he) 4 (add _ _ (one d hd) 3 (add _ _ (one c hc) 2
      (add _ _ (one b hb) 1 (one a ha))))).2
  · rintro m hm ⟨a,b,c,d,e,ha,hb,hc,hd,he,_,_,_,_,_,hs⟩
    have h := (add _ _ (one e he) 4 (add _ _ (one d hd) 3 (add _ _ (one c hc) 2
      (add _ _ (one b hb) 1 (one a ha))))).2
    rw [hs] at h
    change 2 * (4 * (m:ℤ)) ≤ 5^2-(4+1) at h
    omega
