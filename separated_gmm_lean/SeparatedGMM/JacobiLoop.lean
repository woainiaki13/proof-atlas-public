import SeparatedGMM.Training
import Mathlib.Data.List.MinMax

/-! A capped, observable complex Hermitian Jacobi loop. The working index
set has two distinguished pivot slots; a data-dependent permutation moves a
largest off-diagonal pair into these slots and is undone after rotation. -/
noncomputable section
open scoped ComplexConjugate
namespace SeparatedGMM.JacobiLoop
open Jacobi
abbrev Idx (m : ℕ) := Fin 2 ⊕ Fin m
abbrev Mat (m : ℕ) := Matrix (Idx m) (Idx m) ℂ
variable {m : ℕ}
def Hermitian (A : Mat m) : Prop := A.conjTranspose = A
private theorem herm_entry {A : Mat m} (h : Hermitian A) (i j : Idx m) : conj (A j i) = A i j := congrFun (congrFun h i) j
private abbrev first : Idx m := Sum.inl 0
private abbrev second : Idx m := Sum.inl 1
private theorem fs : (first : Idx m) ≠ second := by simp [first,second]

def indices (m : ℕ) : List (Idx m) :=
  (List.finRange 2).map Sum.inl ++ (List.finRange m).map Sum.inr

private theorem memIndices (i : Idx m) : i ∈ indices m := by cases i <;> simp [indices]

def pairs (m : ℕ) := (indices m).flatMap (fun i => (indices m).map (fun j => (i,j)))

private theorem memPairs (i j : Idx m) : (i,j) ∈ pairs m := by
  apply List.mem_flatMap.mpr
  exact ⟨i,memIndices i,List.mem_map.mpr ⟨j,memIndices j,rfl⟩⟩

def score (A : Mat m) (p : Idx m × Idx m) : ℝ := if p.1=p.2 then -1 else ‖A p.1 p.2‖

/-- A deterministic scan of the finite index pairs, with the first maximum
in scan order selected by List.argmax. Diagonal entries have score -1. -/
def pivot (A : Mat m) : Idx m × Idx m := ((pairs m).argmax (score A)).getD (first,second)

theorem pivotSpec (A : Mat m) :
    (pivot A).1 ≠ (pivot A).2 ∧ ∀ i j, i ≠ j → ‖A i j‖ ≤ ‖A (pivot A).1 (pivot A).2‖ := by
  have hmax (i j : Idx m) : score A (i,j) ≤ score A (pivot A) := by
    have h : (pairs m).argmax (score A) ≠ none := by
      intro hn
      have hp := memPairs (first : Idx m) second
      rw [List.argmax_eq_none.mp hn] at hp
      exact (List.not_mem_nil hp)
    cases hp : (pairs m).argmax (score A) with
    | none => exact False.elim (h hp)
    | some ij => simpa [pivot,hp] using
        List.le_of_mem_argmax (f:=score A) (memPairs i j) (show ij ∈ (pairs m).argmax (score A) from hp)
  have hdiff : (pivot A).1 ≠ (pivot A).2 := by
    intro h
    have hh := hmax first second
    simp [score,h] at hh
    linarith [norm_nonneg (A first second)]
  exact ⟨hdiff,fun i j hij => by simpa [score,hij,hdiff] using hmax i j⟩

def move (i j : Idx m) : Equiv.Perm (Idx m) :=
  let s := Equiv.swap first i
  (Equiv.swap second (s j)).trans s

theorem move_first (i j : Idx m) (hi : i ≠ j) : move i j first = i := by
  let s := Equiv.swap first i
  have hj : first ≠ s j := by
    intro h
    have h' := congrArg s h
    simp [s] at h'
    exact hi h'
  simp [move, s,Equiv.swap_apply_of_ne_of_ne fs hj]

theorem move_second (i j : Idx m) : move i j second = j := by simp [move]

def reorder (e : Equiv.Perm (Idx m)) (A : Mat m) : Mat m := A.submatrix e e

private theorem energyReindex {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : κ ≃ ι) (A : Matrix ι ι ℂ) : offEnergy (A.submatrix e e) = offEnergy A := by
  let f (i j : ι) := if i=j then (0:ℝ) else ‖A i j‖^2
  calc _ = ∑ i, ∑ j, f (e i) (e j) := by simp [offEnergy,f,Matrix.submatrix_apply]
       _ = ∑ i, ∑ j, f (e i) j := Finset.sum_congr rfl (fun i _ => Equiv.sum_comp e (f (e i)))
       _ = _ := Equiv.sum_comp e (fun i => ∑ j, f i j)

private theorem reorder_energy (e : Equiv.Perm (Idx m)) (A : Mat m) :
    offEnergy (reorder e A) = offEnergy A := energyReindex e A

private theorem reorder_conj (e : Equiv.Perm (Idx m)) (A : Mat m) :
    (reorder e A).conjTranspose = reorder e A.conjTranspose := Matrix.conjTranspose_submatrix ..

private theorem reorder_mul (e : Equiv.Perm (Idx m)) (A B : Mat m) :
    reorder e A * reorder e B = reorder e (A*B) := Matrix.submatrix_mul_equiv _ _ _ e _

private theorem reorder_inv (e : Equiv.Perm (Idx m)) (A : Mat m) :
    reorder e.symm (reorder e A) = A := by ext i j; simp [reorder]

private theorem reordered_hermitian (e : Equiv.Perm (Idx m)) {A : Mat m} (h : Hermitian A) :
    Hermitian (reorder e A) := (reorder_conj e A).trans (congrArg (reorder e) h)

/-- Scalar formulas for the phase and slope in the nonzero branch. -/
def blockRotation (a b : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let p := conj z / (‖z‖ : ℂ)
  let t := ((b-a)+Real.sqrt ((b-a)^2+4*‖z‖^2))/(2*‖z‖)
  let c := 1 / Real.sqrt (1+t^2)
  let s := t / Real.sqrt (1+t^2)
  jacobiMatrix c s p

def blockUpdate (A : Mat m) : Mat m :=
  Matrix.fromBlocks (blockRotation (A first first).re (A second second).re (A first second))
    0 0 (1 : Matrix (Fin m) (Fin m) ℂ)

private theorem diagonalReal (A : Mat m) (h : Hermitian A) (i : Idx m) :
    ((A i i).re : ℂ) = A i i := by
  have hc := herm_entry h i i
  apply Complex.ext
  · rfl
  · have hi := congrArg Complex.im hc
    change -(A i i).im = (A i i).im at hi
    change 0 = (A i i).im; linarith

private theorem decompose (A : Mat m) (h : Hermitian A) :
    A = Matrix.fromBlocks (pivotBlock (A first first).re (A second second).re (A first second))
      (crossBlock (fun i => A (.inr i) first) (fun i => A (.inr i) second)).conjTranspose
      (crossBlock (fun i => A (.inr i) first) (fun i => A (.inr i) second)) A.toBlocks₂₂ := by
  ext i j; cases i with
  | inl i =>
      cases j with
      | inl j =>
          fin_cases i <;> fin_cases j
          · exact (diagonalReal A h first).symm
          · rfl
          · exact (herm_entry h second first).symm
          · exact (diagonalReal A h second).symm
      | inr j =>
          fin_cases i
          · exact (herm_entry h first (.inr j)).symm
          · exact (herm_entry h second (.inr j)).symm
  | inr i =>
      cases j with
      | inl j => fin_cases j <;> rfl
      | inr j => rfl

private theorem energyBlocks (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (D : Matrix (Fin m) (Fin 2) ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    offEnergy (Matrix.fromBlocks Q D.conjTranspose D A) =
      (‖Q 0 1‖^2 + ‖Q 1 0‖^2) + 2*(∑ i, (‖D i 0‖^2 + ‖D i 1‖^2)) + offEnergy A := by
  simp [offEnergy,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.conjTranspose_apply,Finset.sum_add_distrib]
  ring

private theorem eraseEnergy (A : Matrix (Fin m) (Fin m) ℂ) :
    offEnergy A = ∑ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  have he : Finset.univ.erase i = Finset.univ.filter (fun j => i ≠ j) := by ext j; simp [eq_comm]
  rw [he, Finset.sum_filter]
  exact Finset.sum_congr rfl (fun j _ => by by_cases h : i = j <;> simp [h])

private theorem explicitRotation {a b : ℝ} {z : ℂ} (hz : z ≠ 0)
    (u v : Fin m → ℂ) (A : Matrix (Fin m) (Fin m) ℂ)
    (hu : ∀ i, ‖u i‖ ≤ ‖z‖) (hv : ∀ i, ‖v i‖ ≤ ‖z‖)
    (hA : ∀ i j, i ≠ j → ‖A i j‖ ≤ ‖z‖) :
    let U := blockRotation a b z
    let T := Matrix.fromBlocks U 0 0 (1 : Matrix (Fin m) (Fin m) ℂ)
    let K := Matrix.fromBlocks (pivotBlock a b z) (crossBlock u v).conjTranspose (crossBlock u v) A
    T.conjTranspose*T = 1 ∧ offEnergy (T.conjTranspose*K*T) ≤
      (1-2/(((m:ℝ)+2)*(m+1)))*offEnergy K := by
  let p := conj z / (‖z‖ : ℂ)
  let t := ((b-a)+Real.sqrt ((b-a)^2+4*‖z‖^2))/(2*‖z‖)
  let c := 1 / Real.sqrt (1+t^2)
  let s := t / Real.sqrt (1+t^2)
  have hphase := phasePivot z hz
  have hrot := rotatePivot a b ‖z‖ (norm_ne_zero_iff.mpr hz)
  have hU := jacobiConjugation a b c s z p hphase.1 hphase.2 hrot.1 hrot.2
  intro U T K
  have hunit : U.conjTranspose*U=1 := hU.1
  constructor
  · dsimp only [T]
    simp [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,hunit,Matrix.fromBlocks_one]
  · dsimp only [T,K]
    rw [show U = jacobiMatrix c s p from rfl]
    rw [blockConjugation,energyBlocks,hU.2,conjugatePivot _ hU.2,crossBlockJacobi,eraseEnergy,offEnergyPivotBlocks]
    simpa [blockOffEnergy,crossBlock] using largestPivotContraction z u v A hu hv hA c s hrot.1 p hphase.1

def factor (m : ℕ) : ℝ := 1-2/(((m:ℝ)+2)*(m+1))

/-- A largest zero pivot leaves the basis unchanged. Every other pivot uses
the stated phase, positive square roots and scalar divisions inside its two-slot block. -/
def rotation (A : Mat m) : Mat m :=
  let ij := pivot A
  if A ij.1 ij.2 = 0 then 1 else
    let e := move ij.1 ij.2
    reorder e.symm (blockUpdate (reorder e A))

def next (A : Mat m) := (rotation A).conjTranspose*A*rotation A

theorem stepSpec (A : Mat m) (hA : Hermitian A) :
    (rotation A).conjTranspose*rotation A = 1 ∧ Hermitian (next A) ∧
    offEnergy (next A) ≤ factor m * offEnergy A := by
  let ij := pivot A
  obtain ⟨hne,hmax⟩ := pivotSpec A
  have herm : Hermitian (next A) := by
    unfold Hermitian next
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hA,Matrix.mul_assoc]
  by_cases hz : A ij.1 ij.2 = 0
  · have rot : rotation A = 1 := by simp only [rotation,ij,if_pos hz]
    have he : offEnergy A=0 := by
      unfold offEnergy
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      by_cases hd : i=j
      · simp [hd]
      · have hh := hmax i j hd
        change ‖A i j‖ ≤ ‖A ij.1 ij.2‖ at hh
        rw [hz,norm_zero] at hh
        simp [hd,le_antisymm hh (norm_nonneg _)]
    simp [rot,next,he,hA]
  · let e := move ij.1 ij.2
    let K := reorder e A
    have h₁ : e first=ij.1 := move_first _ _ hne
    have h₂ : e second=ij.2 := move_second _ _
    have hp : K first second = A ij.1 ij.2 := by simp [K,reorder,h₁,h₂]
    have hm (i j : Idx m) (hi : i ≠ j) : ‖K i j‖ ≤ ‖K first second‖ := by
      rw [hp]
      exact hmax (e i) (e j) (e.injective.ne hi)
    have hK := reordered_hermitian e hA
    let T := blockUpdate K
    have rot : rotation A = reorder e.symm T := by unfold rotation; rw [if_neg hz]
    have hrot := explicitRotation (a:=(K first first).re) (b:=(K second second).re)
      (z:=K first second) (hp ▸ hz)
      (fun i => K (.inr i) first) (fun i => K (.inr i) second) K.toBlocks₂₂
      (fun i => hm (.inr i) first (by simp [first]))
      (fun i => hm (.inr i) second (by simp [second]))
      (fun i j h => hm (.inr i) (.inr j) (by simpa using h))
    let Z := Matrix.fromBlocks (pivotBlock (K first first).re (K second second).re (K first second))
      (crossBlock (fun i => K (.inr i) first) (fun i => K (.inr i) second)).conjTranspose
      (crossBlock (fun i => K (.inr i) first) (fun i => K (.inr i) second)) K.toBlocks₂₂
    have hde : K = Z := decompose K hK
    have hdrop : offEnergy (T.conjTranspose*K*T) ≤ factor m*offEnergy K := by
      simpa only [hde] using (show offEnergy (T.conjTranspose*Z*T) ≤ factor m*offEnergy Z from hrot.2)
    have hu : T.conjTranspose*T=1 := hrot.1
    have hj : next A = reorder e.symm (T.conjTranspose*K*T) := by
      unfold next
      rw [rot,reorder_conj,←reorder_mul,←reorder_mul,reorder_inv]
    refine ⟨?_,herm,?_⟩
    · rw [rot,reorder_conj,reorder_mul,hu]
      exact Matrix.submatrix_one_equiv _
    · simpa only [hj,reorder_energy,K] using hdrop

/-- Each iteration keeps the diagonalizing basis as the product of all
chosen rotations, in their original coordinate order. -/
def run (A : Mat m) : ℕ → Mat m × Mat m
  | 0 => (A,1)
  | j+1 => let S := run A j
           (next S.1, S.2*rotation S.1)

theorem runSpec (A : Mat m) (hA : Hermitian A) (j : ℕ) :
    let S := run A j
    S.2.conjTranspose*S.2 = 1 ∧ S.1 = S.2.conjTranspose*A*S.2 ∧
      Hermitian S.1 ∧ offEnergy S.1 ≤ (factor m)^j * offEnergy A := by
  have hf : 0 ≤ factor m := by
    have h : (2:ℝ) ≤ ((m:ℝ)+2)*(m+1) := by nlinarith [Nat.cast_nonneg (α:=ℝ) m,sq_nonneg (m:ℝ)]
    unfold factor
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr h)
  induction j with
  | zero => simp [run,hA]
  | succ j ih =>
    obtain ⟨hu,he,hh,hE⟩ := ih
    let S := run A j
    obtain ⟨hrot,hherm,hdrop⟩ := stepSpec S.1 hh
    change (S.2*rotation S.1).conjTranspose*(S.2*rotation S.1)=1 ∧ _ ∧ _ ∧ _
    refine ⟨?_,?_,hherm,?_⟩
    · rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc S.2.conjTranspose S.2,
        show S.2.conjTranspose*S.2=1 from hu,Matrix.one_mul,hrot]
    · change (rotation S.1).conjTranspose*S.1*rotation S.1 =
        (S.2*rotation S.1).conjTranspose*A*(S.2*rotation S.1)
      have hx : S.1 = S.2.conjTranspose*A*S.2 := he
      calc _ = (rotation S.1).conjTranspose*(S.2.conjTranspose*A*S.2)*rotation S.1 :=
             congrArg (fun X => (rotation S.1).conjTranspose*X*rotation S.1) hx
           _ = _ := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    · exact hdrop.trans ((mul_le_mul_of_nonneg_left hE hf).trans_eq (by rw [pow_succ',mul_assoc]))

/-- A dyadic energy schedule with a fixed integer loop count. Increasing
the cap to one full dimension-square per requested bit avoids evaluating a
logarithm in the update or choosing a stopping time from the data. -/
theorem capped (A : Mat m) (hA : Hermitian A) {L : ℕ} {initial target : ℝ}
    (hE : offEnergy A ≤ initial)
    (htol : initial ≤ (2:ℝ)^L*target) :
    let S := run A ((m+2)*(m+1)*L)
    S.2.conjTranspose*S.2 = 1 ∧ S.1 = S.2.conjTranspose*A*S.2 ∧ offEnergy S.1 ≤ target := by
  let D := (m+2)*(m+1)
  have hp : 0 < D := by unfold D; positivity
  have hD : (D:ℝ) = ((m:ℝ)+2)*(m+1) := by simp [D]
  have hge : (2:ℝ) ≤ D := by rw [hD]; nlinarith [Nat.cast_nonneg (α:=ℝ) m,sq_nonneg (m:ℝ)]
  have hfac : 0 ≤ factor m := by unfold factor; rw [←hD]; exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hge)
  have hdec : (factor m)^D ≤ 1/2 := by
    have hf : factor m ≤ Real.exp (-(2/(D:ℝ))) := by
      unfold factor; rw [←hD]; linarith only [Real.add_one_le_exp (-(2/(D:ℝ)))]
    have a := pow_le_pow_left₀ hfac hf D
    rw [←Real.exp_nat_mul,show (D:ℝ) * -(2/(D:ℝ)) = -2 by field_simp] at a
    apply a.trans
    rw [Real.exp_neg]
    rw [← one_div]
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2)
    linarith [Real.add_one_le_exp (2:ℝ)]
  obtain ⟨hu,hK,_,h⟩ := runSpec A hA (D*L)
  refine ⟨hu,hK,h.trans ?_⟩
  rw [pow_mul]
  have hh := mul_le_mul (pow_le_pow_left₀ (pow_nonneg hfac _) hdec L) hE
    (show 0 ≤ offEnergy A by unfold offEnergy; positivity) (by positivity : 0 ≤ (1/2:ℝ)^L)
  apply hh.trans
  rw [one_div,inv_pow,←div_eq_inv_mul]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith [mul_comm ((2:ℝ)^L) target])


/-- Unpack the empirical matrix entries into the layout used by the training loop. -/
def flatten (A : Mat m) : Training.V (Idx m × Idx m) := WithLp.toLp 2 (fun ij => A ij.1 ij.2)

def columns (U : Mat m) (i : Idx m) : Training.V (Idx m) :=
  WithLp.toLp 2 (fun j => U j i)

private theorem ortho (U : Mat m) (h : U.conjTranspose*U=1) : Orthonormal ℂ (columns U) := by
  rw [orthonormal_iff_ite]
  intro i j
  simpa [PiLp.inner_apply,RCLike.inner_apply',Matrix.mul_apply,Matrix.conjTranspose_apply,
    columns,Matrix.one_apply,mul_comm] using congrFun (congrFun h i) j

/-- The vectors of this basis are literally the stored columns of U. -/
def columnBasis (U : Mat m) (h : U.conjTranspose*U=1) :
    OrthonormalBasis (Idx m) ℂ (Training.V (Idx m)) :=
  let o := ortho U h
  let b := basisOfOrthonormalOfCardEqFinrank o (by simp [Training.V])
  b.toOrthonormalBasis (by simpa only [b,coe_basisOfOrthonormalOfCardEqFinrank] using o)

theorem basisColumns (U : Mat m) (h) :
    ⇑(columnBasis U h) = columns U := by
  simp [columnBasis,Module.Basis.coe_toOrthonormalBasis]

private theorem coordinate (U : Mat m) (h : U.conjTranspose*U=1) (w : Training.V (Idx m)) :
    (columnBasis U h).repr w = U.conjTranspose.toEuclideanLin w := by
  ext i
  rw [OrthonormalBasis.repr_apply_apply,basisColumns]
  simp only [PiLp.inner_apply,RCLike.inner_apply',Matrix.toEuclideanLin_apply,columns]
  rfl

private theorem flatForm (A : Mat m) (w : Training.V (Idx m)) :
    Training.form (flatten A) w = (inner ℂ w (A.toEuclideanLin w)).re := by
  have hr (u v : Training.V (Idx m × Idx m)) : inner ℝ u v = (inner ℂ u v).re := by
    simp only [PiLp.inner_apply,Complex.re_sum]
    exact Finset.sum_congr rfl (fun i _ => real_inner_eq_re_inner ℂ _ _)
  unfold Training.form
  rw [hr]
  congr 1
  simp only [PiLp.inner_apply,RCLike.inner_apply',Fintype.sum_prod_type,Matrix.toEuclideanLin_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j, conj (w i * conj (w j)) * A i j) = conj (w i) * ∑ j, A i j * w j
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by simp [mul_comm,mul_assoc])

private theorem diagonalForm (A : Mat m) (U : Mat m) (h : U.conjTranspose*U=1)
    (w : Training.V (Idx m)) :
    let x := U.conjTranspose.toEuclideanLin w
    (inner ℂ x ((Matrix.diagonal A.diag).toEuclideanLin x)).re =
      diagForm (columnBasis U h) (fun i => (A i i).re) w := by
  intro x
  rw [PiLp.inner_apply,Complex.re_sum]
  unfold diagForm
  apply Finset.sum_congr rfl
  intro i _
  have hx : x i = inner ℂ ((columnBasis U h) i) w := by
    rw [←OrthonormalBasis.repr_apply_apply,coordinate]
  rw [RCLike.inner_apply']
  change (conj (x i) * ((Matrix.diagonal A.diag).mulVec x i)).re = _
  rw [Matrix.mulVec_diagonal,hx]
  change (conj _ * (A i i * _)).re = _
  rw [mul_left_comm,←Complex.normSq_eq_conj_mul_self,Complex.mul_re,Complex.normSq_eq_norm_sq]
  simp [-Complex.ofReal_pow]

private theorem actMul (A B : Mat m) (w : Training.V (Idx m)) :
    (A*B).toEuclideanLin w = A.toEuclideanLin (B.toEuclideanLin w) := by
  change WithLp.toLp 2 ((A*B).mulVec w) = WithLp.toLp 2 (A.mulVec (B.mulVec w))
  rw [Matrix.mulVec_mulVec]

/-- Every input vector satisfies the numerical quadratic residual used by
the retained-subspace theorem, in the actual accumulated basis of the loop. -/
theorem cappedForm (A : Mat m) (hA : Hermitian A) (L : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : offEnergy A ≤ (2:ℝ)^L*ε^2) :
    let S := run A ((m+2)*(m+1)*L)
    let B := columnBasis S.2 (runSpec A hA _).1
    ∀ w, |Training.form (flatten A) w - diagForm B (fun i => (S.1 i i).re) w| ≤ ε * ‖w‖^2 := by
  intro S B w
  obtain ⟨hu,he,hE'⟩ := capped A hA (le_refl _) hE
  let U := S.2
  let K := S.1
  let x := U.conjTranspose.toEuclideanLin w
  have hi : U*U.conjTranspose = 1 := Matrix.mul_eq_one_comm.mp hu
  have hx : U.toEuclideanLin x = w := by
    change U.toEuclideanLin (U.conjTranspose.toEuclideanLin w) = w
    rw [←actMul,hi,Matrix.toEuclideanLin_apply,Matrix.one_mulVec,WithLp.toLp_ofLp]
  have hn : ‖x‖ = ‖w‖ := by
    change ‖S.2.conjTranspose.toEuclideanLin w‖ = ‖w‖
    rw [←coordinate S.2 hu,LinearIsometryEquiv.norm_map]
  have hq : inner ℂ w (A.toEuclideanLin w) = inner ℂ x (K.toEuclideanLin x) := by
    have he' : K = U.conjTranspose*A*U := he
    rw [he',actMul,actMul,hx,Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,hx]
  rw [flatForm,hq,←diagonalForm K U hu w,←Complex.sub_re,←inner_sub_right]
  change |(inner ℂ x (K.toEuclideanLin x - (Matrix.diagonal K.diag).toEuclideanLin x)).re| ≤ _
  rw [←LinearMap.sub_apply,←map_sub]
  calc
    _ ≤ ‖inner ℂ x ((K-Matrix.diagonal K.diag).toEuclideanLin x)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖x‖ * ‖(K-Matrix.diagonal K.diag).toEuclideanLin x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (ε*‖x‖) := mul_le_mul_of_nonneg_left (diagonalResidual K hε hE' x) (norm_nonneg _)
    _ = _ := by rw [hn]; ring


def asMatrix (v : Training.V (Idx m × Idx m)) : Mat m := fun i j => v (i,j)

private theorem flatMatrix (v : Training.V (Idx m × Idx m)) : flatten (asMatrix v) = v := rfl

theorem off_le_norm (v : Training.V (Idx m × Idx m)) :
    offEnergy (asMatrix v) ≤ ‖v‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  change (if i=j then 0 else ‖v (i,j)‖^2) ≤ ‖v (i,j)‖^2
  split <;> first | positivity | rfl

theorem symEntry (x y : Training.V (Idx m)) (i j : Idx m) :
    conj (Training.symOuter x y (j,i)) = Training.symOuter x y (i,j) := by
  simp only [Training.symOuter,Training.outer,PiLp.smul_apply,PiLp.add_apply,PiLp.toLp_apply,
    Complex.real_smul,map_mul,map_add,Complex.conj_ofReal,Complex.conj_conj]
  ring

private theorem maskedEntry {κ : Type*} {d : ℕ} (X : κ → (Fin d → ℝ) → Training.V (Idx m))
    (H : ℝ) (ρ b : κ → ℝ) (p : Option κ × Training.Pair d) (i j : Idx m) :
    conj (Training.masked X H ρ b p (j,i)) = Training.masked X H ρ b p (i,j) := by
  rcases p with ⟨_ | c,p⟩
  · simp [Training.masked]
  · exact symEntry _ _ i j

private theorem batchHermitian {κ : Type*} {d N : ℕ} (X : κ → (Fin d → ℝ) → Training.V (Idx m))
    (H : ℝ) (ρ b : κ → ℝ) (t : Fin N → Option κ × Training.Pair d) :
    Hermitian (asMatrix (Empirical.batchMean (Training.masked X H ρ b) t)) := by
  let bmean := fun j => Training.masked X H ρ b (t j)
  have ev (i : Idx m × Idx m) : (∑ j, bmean j) i = ∑ j, bmean j i :=
    map_sum (PiLp.proj (𝕜:=ℂ) 2 (fun _ : Idx m × Idx m => ℂ) i) bmean Finset.univ
  ext i j
  change conj (((N:ℝ)⁻¹ • ∑ j, bmean j) (j,i)) = ((N:ℝ)⁻¹ • ∑ j, bmean j) (i,j)
  simp only [PiLp.smul_apply,ev,Complex.real_smul,map_mul,Complex.conj_ofReal,map_sum]
  exact congrArg _ (Finset.sum_congr rfl (fun q _ => maskedEntry X H ρ b (t q) i j))

private theorem batchEnergy {κ : Type*} {d N : ℕ} (hN : 0 < N)
    (X : κ → (Fin d → ℝ) → Training.V (Idx m)) {H : ℝ} (hH : 0 ≤ H)
    (ρ b : κ → ℝ) (t : Fin N → Option κ × Training.Pair d) :
    offEnergy (asMatrix (Empirical.batchMean (Training.masked X H ρ b) t)) ≤ H^4 := by
  apply (off_le_norm _).trans
  have bound (p : Option κ × Training.Pair d) : ‖Training.masked X H ρ b p‖ ≤ H^2 := by
    rcases p with ⟨_ | c,p⟩
    · simpa [Training.masked] using sq_nonneg H
    · exact Training.normIncrement _ hH ..
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have h : ‖Empirical.batchMean (Training.masked X H ρ b) t‖ ≤ H^2 := by
    unfold Empirical.batchMean
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_le_iff₀ hn]
    apply (norm_sum_le _ _).trans
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => bound (t j))
  simpa [←pow_mul] using pow_le_pow_left₀ (norm_nonneg _) h 2

/-- The actual masked empirical Gram matrix supplies its own Hermitian and
initial energy certificates, on every tape, including empty screens. -/
theorem maskedBatchForm {κ : Type*} {d N : ℕ} (hN : 0 < N)
    (X : κ → (Fin d → ℝ) → Training.V (Idx m)) {H : ℝ} (hH : 0 ≤ H) (ρ b : κ → ℝ)
    (L : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hbudget : H^4 ≤ (2:ℝ)^L*ε^2)
    (t : Fin N → Option κ × Training.Pair d) :
    let empirical := Empirical.batchMean (Training.masked X H ρ b) t
    let A := asMatrix empirical
    let S := run A ((m+2)*(m+1)*L)
    let B := columnBasis S.2 (runSpec A (batchHermitian X H ρ b t) _).1
    ∀ w, |Training.form empirical w - diagForm B (fun i => (S.1 i i).re) w| ≤ ε * ‖w‖^2 := by
  simpa only [flatMatrix] using cappedForm _ (batchHermitian X H ρ b t) L hε
    ((batchEnergy hN X hH ρ b t).trans hbudget)


/-- Return the basis held in the accumulator and the final real diagonal. -/
def output (A : Mat m) (hA : Hermitian A) (L : ℕ) :
    OrthonormalBasis (Idx m) ℂ (Training.V (Idx m)) × (Idx m → ℝ) :=
  let S := run A ((m+2)*(m+1)*L)
  (columnBasis S.2 (runSpec A hA _).1, fun i => (S.1 i i).re)

open MeasureTheory Training

/-- On the same measurable event as the fresh tensor estimate, the capped Jacobi
output realizes the stated rank and capture guarantees. The Jacobi conclusions
apply pointwise on every tape, so their use here costs no failure probability. -/
theorem freshJacobiTensorStage {κ : Type*} [Fintype κ]
    [MeasurableSpace (Option κ)] [MeasurableSingletonClass (Option κ)]
    (μ : Measure (Option κ)) [IsProbabilityMeasure μ] {N M L n r j J : ℕ} (hN : 0 < N)
    (Hprev : Submodule ℂ (Capture.TensorSpace r j))
    (e : V (Idx m) →ₗᵢ[ℂ] Capture.TensorSpace r (j+1))
    (hrange : LinearMap.range e.toLinearMap = Capture.liftedSpace Hprev)
    (u : κ → V (Fin r)) (scale : κ → ℂ) (ρ b : κ → ℝ)
    {θ H q low tol s : ℝ} (hθ : 0 < θ) (hH : 0 < H) (hq₀ : 0 ≤ q) (hq : q ≤ 1)
    (hu : ∀ i, ρ i^2+b i^2=1) (hρ : ∀ i, 0 ≤ ρ i) (hρq : ∀ i, ρ i ≤ q)
    (hrank : 2*(Fintype.card κ*(r+r+L).choose L) ≤ M) (htrace : q^(L+1)*H^2 ≤ M*θ/100)
    (hlow : 0 < low) (htol : 0 ≤ tol) (hthresh : 3*θ/2 ≤ low*tol^2)
    (hj : j+1 ≤ n) (hs : 0 < s) (hcard : (Fintype.card (Idx m) : ℝ) ≤ s^2)
    (hbudget : s*5^n/H ≤ tol) (hrot : H^4 ≤ (2:ℝ)^J*(θ/4)^2) :
    let ν := μ.prod (pairLaw (r+r))
    let X := fun i => rawTensor e (u i) (scale i)
    let Y := masked X H ρ b
    ∃ G : Set (Fin N → Option κ × Pair (r+r)), MeasurableSet G ∧
      (Empirical.batchLaw ν N).real Gᶜ ≤ 16*H^4/(N*θ^2) ∧ ∀ t ∈ G,
      let A := asMatrix (Empirical.batchMean Y t)
      let (B,a) := output A (batchHermitian X H ρ b t) J
      Module.finrank ℂ (Jacobi.retained B a θ) ≤ M ∧
        ∀ i, low ≤ μ.real {some i} → 1 ≤ ‖u i‖ → ‖u i‖ ≤ 2 → 20*n*‖scale i‖^2 ≤ 1 →
          ‖Capture.tensorExtend (u i) (Hprev.starProjection (Capture.tensorPower j (u i))) -
            ((Jacobi.retained B a θ).map e.toLinearMap).starProjection (Capture.tensorPower (j+1) (u i))‖ ≤ 2*tol := by
  intro ν X Y
  obtain ⟨G,hG,hp,good⟩ := freshTensorStage μ hN Hprev e hrange u scale ρ b hθ hH
    hq₀ hq hu hρ hρq hrank htrace hlow htol hthresh hj hs hcard hbudget
  refine ⟨G,hG,hp,?_⟩
  intro t ht
  exact good t ht _ _ (maskedBatchForm hN X hH.le ρ b J (by positivity) hrot t)


private def position (p : Idx m × Idx m) := @List.idxOf _ (instBEqOfDecidableEq) p (pairs m)

local instance matrixMeas : MeasurableSpace (Mat m) :=
  inferInstanceAs (MeasurableSpace (Idx m → Idx m → ℂ))

local instance pairMeas : MeasurableSpace (Idx m × Idx m) := ⊤
local instance pairSingleton : MeasurableSingletonClass (Idx m × Idx m) := ⟨fun _ => trivial⟩

private theorem singletonPivot (a : Idx m × Idx m) (A : Mat m) :
    pivot A = a ↔ ∀ x : Idx m × Idx m,
      if position a ≤ position x then score A x ≤ score A a
      else score A x < score A a := by
  have eq : pivot A = a ↔ (pairs m).argmax (score A) = some a := by
    cases hh : (pairs m).argmax (score A) with
    | none =>
        have hm := memPairs (first : Idx m) second
        rw [List.argmax_eq_none.mp hh] at hm
        exact False.elim (List.not_mem_nil hm)
    | some b => simp [pivot,hh]
  rw [eq,List.argmax_eq_some_iff]
  unfold position
  constructor
  · rintro ⟨_,hm,hi⟩ x
    have mem := memPairs x.1 x.2
    split
    · exact hm x mem
    · rename_i hn; exact lt_of_not_ge (fun h => hn (hi x mem h))
  · intro h
    refine ⟨memPairs a.1 a.2, ?_, ?_⟩
    · intro x _
      have hp := h x
      split at hp <;> first | exact hp | exact hp.le
    · intro x _ hx
      by_contra hn
      exact (not_lt_of_ge hx) (by simpa only [if_neg hn] using h x)

private theorem entryMeas (i j : Idx m) : Measurable (fun A : Mat m => A i j) :=
  (measurable_pi_apply _).comp (measurable_pi_apply _)

private theorem scoreMeas (p : Idx m × Idx m) : Measurable (fun A : Mat m => score A p) := by
  by_cases h : p.1=p.2
  · simpa only [score,if_pos h] using (measurable_const : Measurable (fun _ : Mat m => (-1:ℝ)))
  · simpa only [score,if_neg h] using (entryMeas p.1 p.2).norm

theorem pivotMeas : Measurable (pivot (m:=m)) := by
  apply measurable_to_countable'
  intro a
  have eq : pivot ⁻¹' {a} = ⋂ x : Idx m × Idx m,
      {A : Mat m | if position a ≤ position x then score A x ≤ score A a
        else score A x < score A a} := by
    ext A
    simpa only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iInter,Set.mem_setOf_eq]
      using singletonPivot a A
  rw [eq]
  apply MeasurableSet.iInter
  intro x
  by_cases h : position a ≤ position x
  · simpa only [if_pos h] using measurableSet_le (scoreMeas x) (scoreMeas a)
  · simpa only [if_neg h] using measurableSet_lt (scoreMeas x) (scoreMeas a)

private theorem fixedRotationMeas (i j : Idx m) :
    Measurable (fun A : Mat m => if A i j = 0 then 1 else
      reorder (move i j).symm (blockUpdate (reorder (move i j) A))) := by
  let e := move i j
  apply Measurable.ite (measurableSet_eq_fun (entryMeas i j) measurable_const) measurable_const
  apply measurable_pi_lambda
  intro k
  apply measurable_pi_lambda
  intro l
  change Measurable (fun A : Mat m => blockUpdate (reorder e A) (e.symm k) (e.symm l))
  cases hi : e.symm k with
  | inr k' =>
      cases hj : e.symm l <;> simpa only [blockUpdate] using measurable_const
  | inl k' =>
      cases hj : e.symm l with
      | inr l' => exact measurable_const
      | inl l' =>
        change Measurable (fun A : Mat m =>
          blockRotation (A (e first) (e first)).re (A (e second) (e second)).re (A (e first) (e second)) k' l')
        let z (A : Mat m) := A (e first) (e second)
        let δ (A : Mat m) := (A (e second) (e second)).re - (A (e first) (e first)).re
        let t (A : Mat m) := (δ A + Real.sqrt ((δ A)^2+4*‖z A‖^2))/(2*‖z A‖)
        let c (A : Mat m) := (1:ℝ) / Real.sqrt (1+(t A)^2)
        let s (A : Mat m) := t A / Real.sqrt (1+(t A)^2)
        let p (A : Mat m) := conj (z A) / (‖z A‖ : ℂ)
        have ht : Measurable t := by dsimp [t,δ,z]; fun_prop
        have hc : Measurable c := by dsimp only [c]; fun_prop
        have hs : Measurable s := by dsimp only [s]; fun_prop
        have hp : Measurable p := by dsimp only [p,z]; fun_prop
        fin_cases k' <;> fin_cases l'
        · change Measurable (fun A => (c A : ℂ)); fun_prop
        · change Measurable (fun A => -(s A : ℂ)); fun_prop
        · change Measurable (fun A => p A*(s A : ℂ)); fun_prop
        · change Measurable (fun A => p A*(c A : ℂ)); fun_prop

theorem rotationMeas : Measurable (rotation (m:=m)) := by
  let f (v : Mat m × (Idx m × Idx m)) := if v.1 v.2.1 v.2.2 = 0 then 1 else
    reorder (move v.2.1 v.2.2).symm (blockUpdate (reorder (move v.2.1 v.2.2) v.1))
  have h : Measurable f := measurable_from_prod_countable_left (fun x => fixedRotationMeas x.1 x.2)
  exact h.comp (measurable_id.prodMk pivotMeas)

private theorem productMeas {Ω : Type*} [MeasurableSpace Ω] {A B : Ω → Mat m}
    (ha : Measurable A) (hb : Measurable B) : Measurable (fun ω => A ω*B ω) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ (fun l _ => ((entryMeas i l).comp ha).mul ((entryMeas l j).comp hb))

private theorem daggerMeas {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Mat m}
    (ha : Measurable A) : Measurable (fun ω => (A ω).conjTranspose) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  exact Complex.continuous_conj.measurable.comp ((entryMeas j i).comp ha)

/-- Both working matrix and accumulated numerical basis are Borel functions of
the input. This remains true at pivot ties and when the matrix is already diagonal. -/
theorem runMeas (j : ℕ) : Measurable (fun A : Mat m => run A j) := by
  induction j with
  | zero => exact measurable_id.prodMk measurable_const
  | succ j ih =>
    let h := rotationMeas.comp ih.fst
    exact (productMeas (productMeas (daggerMeas h) ih.fst) h).prodMk (productMeas ih.snd h)


private def slots (m : ℕ) : Idx m ≃ Fin (m+2) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 2 m))

/-- Ordinary finite-index interface, including zero and one dimensions. -/
def execute (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (L : ℕ) :
    Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ :=
  match n with
  | 0 => (A,1)
  | 1 => (A,1)
  | m+2 =>
    let e := slots m
    let S := run (A.submatrix e e) ((m+2)*(m+1)*L)
    (S.1.submatrix e.symm e.symm, S.2.submatrix e.symm e.symm)

private theorem smallEnergy {ι : Type*} [Fintype ι] [DecidableEq ι] [Subsingleton ι]
    (A : Matrix ι ι ℂ) : offEnergy A = 0 := by
  unfold offEnergy
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  simp [Subsingleton.elim i j]

/-- Numerical operator residual in all finite dimensions, using the computed
unitary columns and a public cap. For dimensions at most one no pivots are needed. -/
theorem executeSpec (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.conjTranspose=A)
    (L : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hE : offEnergy A ≤ (2:ℝ)^L*ε^2) :
    let S := execute n A L
    S.2.conjTranspose*S.2 = 1 ∧ S.1 = S.2.conjTranspose*A*S.2 ∧
    ∀ w : EuclideanSpace ℂ (Fin n),
      ‖WithLp.toLp 2 ((S.1-Matrix.diagonal S.1.diag).mulVec w)‖ ≤ ε*‖w‖ := by
  cases n with
  | zero =>
    simp only [execute,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,true_and]
    exact diagonalResidual A hε ((smallEnergy A).le.trans (sq_nonneg _))
  | succ n =>
    cases n with
    | zero =>
      letI : Subsingleton (Fin (0+1)) := ⟨by intro i j; apply Fin.ext; omega⟩
      simp only [execute,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,true_and]
      exact diagonalResidual A hε ((smallEnergy A).le.trans (sq_nonneg _))
    | succ m =>
      let e := slots m
      let K := A.submatrix e e
      let S := run K ((m+2)*(m+1)*L)
      let back := fun M : Mat m => M.submatrix e.symm e.symm
      have hK : Hermitian K := by unfold Hermitian K; rw [Matrix.conjTranspose_submatrix,hA]
      have hb : back K = A := by ext i j; simp [back,K]
      have hh : offEnergy K ≤ (2:ℝ)^L*ε^2 := by simpa only [K,energyReindex] using hE
      obtain ⟨hu,he,hf⟩ := capped K hK (le_refl _) hh
      have hm (M N : Mat m) : back M * back N = back (M*N) :=
        Matrix.submatrix_mul_equiv _ _ _ e.symm _
      have hc (M : Mat m) : (back M).conjTranspose = back M.conjTranspose :=
        Matrix.conjTranspose_submatrix ..
      change (back S.2).conjTranspose*back S.2=1 ∧ back S.1=(back S.2).conjTranspose*A*back S.2 ∧ _
      refine ⟨?_,?_,?_⟩
      · rw [hc,hm,show S.2.conjTranspose*S.2=1 from hu]; exact Matrix.submatrix_one_equiv _
      · rw [hc,←hb,hm,hm,←show S.1=S.2.conjTranspose*K*S.2 from he]
      · apply diagonalResidual (back S.1) hε
        simpa only [back,energyReindex] using hf

end SeparatedGMM.JacobiLoop
