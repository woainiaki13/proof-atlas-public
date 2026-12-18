import SeparatedGMM.AffineSketch

/-! Present the random power sketch in the learner's original coordinate order. -/
noncomputable section
open Matrix MeasureTheory
open scoped Matrix ENNReal
namespace SeparatedGMM.AffineFit

private theorem quad_perm {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (M : Matrix κ κ ℝ) (x : ι → ℝ) :
    quad (M.submatrix e e) x = quad M (x ∘ e.symm) := by
  unfold quad
  rw [Matrix.submatrix_mulVec_equiv]
  exact dotProduct_comp_equiv_symm x _ e.symm

private theorem energy_perm {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (x : κ → ℝ) :
    PowerSketch.energy (x ∘ e) = PowerSketch.energy x := by
  simp only [energy_dot,comp_equiv_dotProduct_comp_equiv]

private theorem power_perm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (M : Matrix κ κ ℝ) (q : ℕ) :
    (M.submatrix e e)^q = (M^q).submatrix e e := by
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ,pow_succ,ih, Matrix.submatrix_mul_equiv]

theorem physicalPower {d n m : ℕ} (e : Slot (n+1) m ≃ Fin d) (hd : n+1+m=d)
    (M : Matrix (Fin d) (Fin d) ℝ) (sym : M.IsHermitian)
    (w : Fin (n+1) → ℝ) (v : Fin (n+1) → Point d)
    {c δ R b : ℝ} (hw : ∀ i, 0 ≤ w i) (hδ : 0 ≤ δ) (hc : δ < c) (hR : 0 ≤ R) (hb : 0 < b)
    (hsc : ∀ x, |quad M x - (∑ i, w i*(x ⬝ᵥ v i)^2) - c*PowerSketch.energy x| ≤
      δ*PowerSketch.energy x) :
    let q := steps d R b
    Eigenbasis.sketchLaw (Fin d) (Fin (n+1))
      {G | let A := M^q*Matrix.of G
           ¬ (LinearIndependent ℝ A.col ∧ ∀ x, PowerSketch.energy x=1 → x ᵥ* A=0 →
             quad M x ≤ (1+b/(R+1)^2)*(c+δ))} ≤ ENNReal.ofReal (21/10000) := by
  classical
  subst d
  let D := n+1+m
  let P := Fin (n+1)
  let M' := M.submatrix e e
  have gs := (measurePreserving_piCongrLeft (fun _ : Fin D => Eigenbasis.standardRow P) e).symm
  have gs' : MeasurePreserving (fun X : Fin D → P → ℝ => X ∘ e)
      (Eigenbasis.sketchLaw (Fin D) P) (Eigenbasis.sketchLaw (Slot (n+1) m) P) := by
    exact gs
  have sym' : M'.IsHermitian := by
    ext a c
    exact congrFun (congrFun sym.eq (e a)) (e c)
  have sc' (z : Slot (n+1) m → ℝ) :
      |quad M' z - (∑ i,w i * (z ⬝ᵥ (v i ∘ e))^2) - c*PowerSketch.energy z| ≤
        δ*PowerSketch.energy z := by
    have hEn := energy_perm e.symm z
    simpa only [M',quad_perm,←dotProduct_comp_equiv_symm,Equiv.symm_symm,hEn] using hsc (z ∘ e.symm)
  have up := observedPower M' sym' w (fun i => v i ∘ e) hw hδ hc hR hb sc'
  apply (measure_mono ?_).trans ((gs'.measure_preimage_le _).trans up)
  intro X hX hgood
  apply hX
  let q := steps D R b
  let A := M^q * Matrix.of X
  have perm : M'^q*Matrix.of (X ∘ e) = A.submatrix e id := by
    change (M.submatrix e e)^q * (Matrix.of X).submatrix e id = _
    rw [power_perm,Matrix.submatrix_mul_equiv]
  change LinearIndependent ℝ (M'^q*Matrix.of (X ∘ e)).col ∧ _ at hgood
  rw [perm] at hgood
  refine ⟨LinearIndependent.of_comp (LinearMap.funLeft ℝ ℝ e) hgood.1,?_⟩
  intro x en ker
  have ker' : (x ∘ e) ᵥ* A.submatrix e id = 0 := by
    funext i
    exact (comp_equiv_dotProduct_comp_equiv x (A.col i) e).trans (congrFun ker i)
  have z := hgood.2 (x ∘ e) ((energy_perm e x).trans en) ker'
  simpa only [M',quad_perm,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using z

end SeparatedGMM.AffineFit
