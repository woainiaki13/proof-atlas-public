import Mathlib.Data.Rat.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open Finset

theorem Conjectures.Vizing.ClosedBoxAffineCertificateSoundness : (by
  classical
  exact ∀ (m : ℕ) (A : ℝ → ℝ → ℝ → ℝ → Finset ((Fin m → ℚ) × ℚ)),
    let d : ℝ := 1401/2000
    let cap : ℝ := 251/500
    let cert := fun a b c e : ℝ =>
      ∃ w : ((Fin m → ℚ) × ℚ) → ℕ,
        (∀ j, 0 ≤ ∑ r ∈ A a b c e, (w r : ℚ) * r.1 j) ∧
        0 < ∑ r ∈ A a b c e, (w r : ℚ) * r.2
    let leaf := fun a b c e : ℝ =>
      b < c ∨ 3*d-2 < a-e ∨ d < a+c-a*c ∨ cert a b c e
    let checked := fun a b c e : ℝ =>
      ∀ B : ℝ → ℝ → ℝ → ℝ → Prop,
        (∀ x y z t, leaf x y z t → B x y z t) →
        (∀ x y z t s, x < s → s < y → B x s z t → B s y z t → B x y z t) →
        (∀ x y z t s, z < s → s < t → B x y z s → B x y s t → B x y z t) →
        B a b c e
    ∀ a b c e p q : ℝ,
    0 ≤ a → a ≤ p → p ≤ b → b ≤ cap →
    0 ≤ c → c ≤ q → q ≤ e → e ≤ cap →
    q ≤ p → p-q ≤ 3*d-2 → p+q-p*q ≤ d → checked a b c e →
    ∃ x y z t : ℝ, a ≤ x ∧ x ≤ p ∧ p ≤ y ∧ y ≤ b ∧
      c ≤ z ∧ z ≤ q ∧ q ≤ t ∧ t ≤ e ∧ cert x y z t ∧
      ¬ ∃ f : Fin m → ℝ, (∀ j, 0 ≤ f j) ∧
        ∀ r ∈ A x y z t, (∑ j, (r.1 j : ℝ) * f j) + (r.2 : ℝ) ≤ 0) := by
  classical
  intro m A d cap cert leaf checked a b c e p q ha hap hpb hb hc hcq hqe he hqp hpq hsum h
  let B := fun l r u v : ℝ =>
    a ≤ l → l ≤ p → p ≤ r → r ≤ b → c ≤ u → u ≤ q → q ≤ v → v ≤ e →
      ∃ x y z t : ℝ, a ≤ x ∧ x ≤ p ∧ p ≤ y ∧ y ≤ b ∧ c ≤ z ∧ z ≤ q ∧
        q ≤ t ∧ t ≤ e ∧ cert x y z t
  have ok : B a b c e := by
    apply h B
    · intro l r u v hleaf al lp pr rb cu uq qv ve
      rcases hleaf with bad|bad|bad|good
      · linarith
      · linarith
      · have hp1 : p ≤ 1 := by dsimp [cap] at hb; linarith
        have hu1 : u ≤ 1 := by dsimp [cap] at he; linarith
        linarith [mul_nonneg (sub_nonneg.mpr lp) (sub_nonneg.mpr hu1),
          mul_nonneg (sub_nonneg.mpr uq) (sub_nonneg.mpr hp1)]
      exact ⟨l,r,u,v,al,lp,pr,rb,cu,uq,qv,ve,good⟩
    · intro l r u v s ls sr left right al lp pr rb cu uq qv ve
      rcases le_total p s with ps|sp
      · exact left al lp ps (sr.le.trans rb) cu uq qv ve
      exact right (al.trans ls.le) sp pr rb cu uq qv ve
    · intro l r u v s us sv left right al lp pr rb cu uq qv ve
      rcases le_total q s with qs|sq
      · exact left al lp pr rb cu uq qs (sv.le.trans ve)
      exact right al lp pr rb (cu.trans us.le) sq qv ve
  obtain ⟨x,y,z,t,ax,xp,py,yb,cz,zq,qt,te,hw⟩ :=
    ok le_rfl hap hpb le_rfl le_rfl hcq hqe le_rfl
  refine ⟨x,y,z,t,ax,xp,py,yb,cz,zq,qt,te,hw,?_⟩
  obtain ⟨w,hj,ht⟩ := hw
  rintro ⟨f,hf,hf'⟩
  let S := A x y z t
  have pos : 0 < ∑ r ∈ S, (w r : ℝ) * (r.2 : ℝ) := by
    dsimp [S]
    exact_mod_cast ht
  have nonneg : 0 ≤ ∑ r ∈ S, (w r : ℝ) * (∑ j, (r.1 j : ℝ) * f j) := by
    simp_rw [mul_sum, ← mul_assoc]
    rw [sum_comm]
    apply sum_nonneg
    intro j _
    rw [← sum_mul]
    apply mul_nonneg _ (hf j)
    dsimp [S]
    exact_mod_cast hj j
  have hn : (∑ r ∈ S, (w r : ℝ) * ((∑ j, (r.1 j : ℝ) * f j) + (r.2 : ℝ))) ≤ 0 :=
    sum_nonpos fun r hr => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hf' r hr)
  simp only [mul_add, sum_add_distrib] at hn
  exact (not_lt_of_ge hn) (add_pos_of_nonneg_of_pos nonneg pos)
