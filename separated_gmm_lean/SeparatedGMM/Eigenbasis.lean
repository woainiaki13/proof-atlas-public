import SeparatedGMM.PowerSketch

/-! # Orthogonal changes of coordinates for a Gaussian matrix

The reference sketch is sampled as independent scalar Gaussians in the original
coordinates. Left multiplication by a fixed orthogonal matrix preserves its entire
row-major product law, so its top and bottom blocks in an eigenbasis have the
independent laws used in the range-finding theorem.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix
namespace SeparatedGMM.Eigenbasis

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

abbrev standardRow (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1
abbrev sketchLaw (ι κ : Type*) [Fintype ι] [Fintype κ] : Measure (ι → κ → ℝ) :=
  Measure.pi fun _ => standardRow κ

private def phase (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*Complex.I)
private theorem phase_sum (x : ι → ℝ) : phase (∑ i, x i) = ∏ i, phase (x i) := by
  simp [phase, Finset.sum_mul, Complex.exp_sum]
private theorem phase_one (w : ℝ) :
    (∫ x, phase (w*x) ∂gaussianReal 0 1) = Complex.exp (-((w:ℂ)^2)/2) := by
  simpa only [charFun_apply_real, phase, NNReal.coe_one, Complex.ofReal_mul, Complex.ofReal_zero,
    Complex.ofReal_one, mul_zero, zero_mul, one_mul, zero_sub, neg_div]
    using charFun_gaussianReal (μ := 0) (v := 1) w

private theorem phase_row (w : ι → ℝ) : (∫ x, phase (w ⬝ᵥ x) ∂standardRow ι) =
    Complex.exp (-(↑(w ⬝ᵥ w):ℂ)/2) := by
  unfold dotProduct standardRow
  simp_rw [phase_sum]
  rw [integral_fintype_prod_eq_prod (fun i x => phase (w i*x))]
  simp_rw [phase_one]
  rw [← Complex.exp_sum]
  congr 1
  simp [← Finset.sum_div, ← Finset.sum_neg_distrib, pow_two]

private def pair (W X : ι → κ → ℝ) := ∑ i, W i ⬝ᵥ X i

private theorem phase_matrix (W : ι → κ → ℝ) :
    (∫ X, phase (pair W X) ∂sketchLaw ι κ) = Complex.exp (-(↑(pair W W):ℂ)/2) := by
  unfold pair sketchLaw
  simp_rw [phase_sum]
  rw [integral_fintype_prod_eq_prod (fun i x => phase (W i ⬝ᵥ x))]
  simp_rw [phase_row]
  rw [← Complex.exp_sum]
  congr 1
  simp [← Finset.sum_div, ← Finset.sum_neg_distrib]

private theorem pair_columns (W X : ι → κ → ℝ) :
    pair W X = ∑ j, (fun i => W i j) ⬝ᵥ (fun i => X i j) := Finset.sum_comm

private theorem allForms (L : StrongDual ℝ (ι → κ → ℝ)) :
    ∃ W : ι → κ → ℝ, ∀ X, L X = pair W X := by
  classical
  let R := fun i => L.comp (ContinuousLinearMap.single ℝ (fun _ : ι => κ → ℝ) i)
  let C := fun i j => (R i).comp (ContinuousLinearMap.single ℝ (fun _ : κ => ℝ) j)
  refine ⟨fun i j => C i j 1, fun X => ?_⟩
  rw [← ContinuousLinearMap.sum_comp_single ℝ (fun _ : ι => κ → ℝ) L X]
  apply Finset.sum_congr rfl
  intro i _
  change R i (X i) = _
  rw [← ContinuousLinearMap.sum_comp_single ℝ (fun _ : κ => ℝ) (R i) (X i)]
  apply Finset.sum_congr rfl
  intro j _
  simpa [mul_comm] using (C i j).map_smul (X i j) (1:ℝ)

private theorem orthogonal_energy [DecidableEq ι] (Q : Matrix ι ι ℝ) (hQ : Q*Qᵀ = 1)
    (v : ι → ℝ) : (v ᵥ* Q) ⬝ᵥ (v ᵥ* Q) = v ⬝ᵥ v := by
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_vecMul, hQ, Matrix.one_mulVec]

/-- Left multiplication in the row-major coordinates of the matrix sampling law. -/
def rotate (Q : Matrix ι ι ℝ) (X : ι → κ → ℝ) : ι → κ → ℝ := fun i j => (Q * Matrix.of X) i j

/-- Every fixed real orthogonal matrix preserves the joint product law of an iid Gaussian
rectangular matrix when applied to each of its columns. The hypothesis is row orthonormality. -/
theorem orthogonalSketchLaw [DecidableEq ι] (Q : Matrix ι ι ℝ) (hQ : Q*Qᵀ = 1) :
    MeasurePreserving (rotate (κ := κ) Q)
      (sketchLaw ι κ) (sketchLaw ι κ) := by
  have hm : Measurable (rotate (κ := κ) Q) := by
    apply measurable_pi_lambda; intro i; apply measurable_pi_lambda; intro j
    simp only [rotate, Matrix.mul_apply, Matrix.of_apply]; fun_prop
  refine ⟨hm, Measure.ext_of_charFunDual ?_⟩
  funext L
  obtain ⟨W, hW⟩ := allForms L
  let V (i : ι) (j : κ) := ((fun r => W r j) ᵥ* Q) i
  have hpair (X : ι → κ → ℝ) : pair W (rotate Q X) = pair V X := by
    rw [pair_columns, pair_columns]
    apply Finset.sum_congr rfl; intro j _
    exact Matrix.dotProduct_mulVec (fun i => W i j) Q (fun i => X i j)
  have hnorm : pair V V = pair W W := by
    rw [pair_columns, pair_columns]
    exact Finset.sum_congr rfl fun j _ => orthogonal_energy Q hQ (fun i => W i j)
  rw [charFunDual_apply, charFunDual_apply, integral_map hm.aemeasurable (by fun_prop)]
  change (∫ X, phase (L (rotate Q X)) ∂sketchLaw ι κ) =
    ∫ X, phase (L X) ∂sketchLaw ι κ
  simp_rw [hW, hpair]
  rw [phase_matrix, phase_matrix, hnorm]

/-- Splitting the rotated sketch at its top eigenspace produces the same independent block
law consumed by the power-sketch theorem. -/
theorem eigenbasisBlocks {n m p : ℕ}
    (Q : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) (hQ : Q*Qᵀ = 1) :
    MeasurePreserving (fun X : (Fin n ⊕ Fin m) → Fin p → ℝ =>
      let Y := rotate Q X
      (fun i => Y (.inl i), fun j => Y (.inr j)))
      (sketchLaw (Fin n ⊕ Fin m) (Fin p)) ((PowerSketch.gaussianRows n p).prod
        (PowerSketch.gaussianRows m p)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => standardRow (Fin p))).comp
    (orthogonalSketchLaw Q hQ)

omit [Fintype κ] in
/-- Conjugating the actual matrix power sketch produces the power sketch in eigenbasis
coordinates. The relation between the matrices is stated in its intertwining form. -/
theorem powerCoordinates [DecidableEq ι] (Q M : Matrix ι ι ℝ) (ev : ι → ℝ)
    (hM : Q*M = Matrix.diagonal ev*Q) (q : ℕ) (G : Matrix ι κ ℝ) :
    Q*(M^q*G) = (Matrix.diagonal ev)^q*(Q*G) := by
  have hq : Q * M^q = (Matrix.diagonal ev)^q * Q := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hM, ← Matrix.mul_assoc]
  rw [← Matrix.mul_assoc, hq, Matrix.mul_assoc]

/-- Starting with the Gaussian samples in their original coordinates gives the same 0.0021
failure bound for rank and the Rayleigh estimate after passing to any fixed eigenbasis. -/
theorem originalCoordinatePowerSketch {n m d : ℕ} (hd : n+1+m = d)
    (Q : Matrix (Fin (n+1) ⊕ Fin m) (Fin (n+1) ⊕ Fin m) ℝ) (hQ : Q*Qᵀ = 1)
    (ev : Fin (n+1) ⊕ Fin m → ℝ) {T R b : ℝ} (hb : 0 < b) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hev : ∀ i, 0 ≤ ev i) (htop : ∀ i, 0 < ev (.inl i)) (hbottom : ∀ j, ev (.inr j) ≤ T) :
    let q := ⌈1000000*((d:ℝ)+1)^3*(R+1)^2/b⌉₊
    sketchLaw (Fin (n+1) ⊕ Fin m) (Fin (n+1))
      {X | let A := (Matrix.diagonal ev)^q * Matrix.of (rotate Q X)
           ¬ (LinearIndependent ℝ (fun i => A.col i) ∧ ∀ z, PowerSketch.energy z = 1 →
             z ᵥ* A = 0 → (∑ i, z i^2 * ev i) ≤ (1+b/(R+1)^2)*T)} ≤
      ENNReal.ofReal (21/10000) := by
  let q := ⌈1000000*((d:ℝ)+1)^3*(R+1)^2/b⌉₊
  let bad : Set (((Fin (n+1) → Fin (n+1) → ℝ)) × (Fin m → Fin (n+1) → ℝ)) :=
    {t | let A := (Matrix.diagonal ev)^q * Matrix.fromRows t.1 t.2
         ¬ (LinearIndependent ℝ (fun i => A.col i) ∧ ∀ z, PowerSketch.energy z = 1 →
           z ᵥ* A = 0 → (∑ i, z i^2 * ev i) ≤ (1+b/(R+1)^2)*T)}
  have h := ((eigenbasisBlocks (p := n+1) Q hQ).measure_preimage_le bad).trans
    (PowerSketch.gaussianPowerSketch hd ev hb hR hT hev htop hbottom)
  apply (measure_mono ?_).trans h
  intro X hX
  change ¬ _ at hX ⊢
  apply hX.imp
  have hre : Matrix.fromRows (fun i => rotate Q X (.inl i)) (fun j => rotate Q X (.inr j)) =
      Matrix.of (rotate Q X) := by ext i j; cases i <;> rfl
  simp only [hre, q, imp_self]

end SeparatedGMM.Eigenbasis
