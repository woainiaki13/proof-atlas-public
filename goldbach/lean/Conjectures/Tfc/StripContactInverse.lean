import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

theorem Conjectures.Tfc.StripContactInverse : (by
    classical
    exact
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (T : X ≃L[ℝ] X)
      (v : X) (b : X →L[ℝ] ℝ),
    let z := T.symm v;
    let op := fun p : X × ℝ => (T p.1 - p.2 • v, b p.1);
    let C := ‖T.symm.toContinuousLinearMap‖;
    ((∃ L : (X × ℝ) ≃L[ℝ] (X × ℝ), ∀ p, L p = op p) ↔ b z ≠ 0) ∧
    (∀ m : ℝ, 0 < m → m ≤ |b z| → ∀ x : X, ∀ t : ℝ,
      let f := T x - t • v;
      ‖x‖ + |t| ≤ C * ‖f‖ + (1 + ‖z‖) * (|b x| + ‖b‖ * C * ‖f‖) / m)) := by
  intro X _ _ T v b z op C
  have eqv : T z = v := T.apply_symm_apply _
  have back (x : X) (t : ℝ) : T.symm (T x - t • v) = x - t • z := by
    rw [map_sub, map_smul, T.symm_apply_apply]
  constructor
  · constructor
    · rintro ⟨L,hL⟩ hz
      have he : L (z,1) = L (0,0) := by
        rw [hL,hL]
        simp [op,eqv,hz]
      exact one_ne_zero (congrArg Prod.snd (L.injective he))
    · intro hz
      let r (q : X × ℝ) := (q.2 - b (T.symm q.1)) / b z
      let g (q : X × ℝ) := (T.symm q.1 + r q • z, r q)
      have hleft : Function.LeftInverse g op := by
        rintro ⟨x,t⟩
        have hr : r (op (x,t)) = t := by
          simp only [r,op,back,map_sub,map_smul,smul_eq_mul,sub_sub_cancel]
          exact mul_div_cancel_right₀ _ hz
        simp only [g,hr,op,back,sub_add_cancel]
      have hright : Function.RightInverse g op := by
        intro q
        apply Prod.ext
        · simp [op,g,map_add,map_smul,eqv]
        · change b (T.symm q.1 + r q • z) = q.2
          rw [map_add,map_smul,smul_eq_mul,show r q * b z = _ from div_mul_cancel₀ _ hz]
          exact add_sub_cancel _ _
      refine ⟨{ toFun := op
                invFun := g
                left_inv := hleft
                right_inv := hright
                map_add' := ?_
                map_smul' := ?_
                continuous_toFun := ?_
                continuous_invFun := ?_ },fun _ => rfl⟩
      · intro a c
        apply Prod.ext
        · simp only [op, Prod.fst_add, Prod.snd_add, map_add, add_smul]
          abel
        · simp [op]
      · intro a c
        apply Prod.ext
        · simp [op, map_smul, smul_sub, smul_smul]
        · simp [op, map_smul]
      · unfold op
        fun_prop
      · unfold g r
        fun_prop
  · intro m hm hmb x t f
    have hC : ‖x - t • z‖ ≤ C * ‖f‖ := by
      rw [← back]
      exact T.symm.toContinuousLinearMap.le_opNorm f
    have hb := (b.le_opNorm (x - t • z)).trans
      (mul_le_mul_of_nonneg_left hC (norm_nonneg b))
    rw [map_sub,map_smul,smul_eq_mul,Real.norm_eq_abs,← mul_assoc] at hb
    have ht : |t| ≤ (|b x| + ‖b‖ * C * ‖f‖) / m := by
      rw [le_div_iff₀ hm]
      apply le_trans (mul_le_mul_of_nonneg_left hmb (abs_nonneg t))
      rw [← abs_mul]
      have ha := abs_sub (b x) (b x - t * b z)
      rw [sub_sub_cancel] at ha
      exact ha.trans (add_le_add_right hb _)
    have hx : ‖x‖ ≤ C * ‖f‖ + |t| * ‖z‖ := by
      have h := norm_add_le (x - t • z) (t • z)
      rw [sub_add_cancel, norm_smul,Real.norm_eq_abs] at h
      exact h.trans (add_le_add_left hC _)
    rw [mul_div_assoc]
    have h := mul_le_mul_of_nonneg_left ht (add_nonneg zero_le_one (norm_nonneg z))
    linarith only [hx,h]
