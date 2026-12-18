import SeparatedGMM.JacobiLoop

/-! Coordinatewise right and adjoint-left Jacobi multiplication. -/
noncomputable section
open scoped ComplexConjugate
namespace SeparatedGMM.JacobiArray
open JacobiLoop
variable {m : ℕ}

def embed (i j : Idx m) (B : Matrix (Fin 2) (Fin 2) ℂ) : Mat m :=
  reorder (move i j).symm (Matrix.fromBlocks B 0 0 (1 : Matrix (Fin m) (Fin m) ℂ))

theorem actual (A : Mat m) :
    let i := (pivot A).1
    let j := (pivot A).2
    rotation A=embed i j (if A i j=0 then 1 else blockRotation (A i i).re (A j j).re (A i j)) := by
  intro i j
  have n : i≠j := (pivotSpec A).1
  by_cases h : A i j=0
  · rw [if_pos h]
    change (if A i j=0 then 1 else _) = _
    rw [if_pos h]; simp [embed,reorder,Matrix.fromBlocks_one]
  · change (if A i j=0 then 1 else _) = _
    rw [if_neg h,if_neg h]
    unfold embed blockUpdate
    change reorder (move i j).symm (Matrix.fromBlocks
      (blockRotation (A (move i j (.inl 0)) (move i j (.inl 0))).re
        (A (move i j (.inl 1)) (move i j (.inl 1))).re
        (A (move i j (.inl 0)) (move i j (.inl 1)))) 0 0 1) = _
    rw [show move i j (.inl 0)=i from move_first i j n,
      show move i j (.inl 1)=j from move_second i j]

def right (M : Mat m) (i j : Idx m) (B : Matrix (Fin 2) (Fin 2) ℂ) : Mat m := fun a b =>
  if b=i then M a i*B 0 0+M a j*B 1 0
  else if b=j then M a i*B 0 1+M a j*B 1 1 else M a b

theorem right_eq (M : Mat m) (i j : Idx m) (ne : i≠j) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    right M i j B=M*embed i j B := by
  let e := move i j
  have fi : e (.inl 0)=i := move_first i j ne
  have se : e (.inl 1)=j := move_second i j
  let D := Matrix.fromBlocks B 0 0 (1 : Matrix (Fin m) (Fin m) ℂ)
  ext a b
  obtain ⟨v,rfl⟩ := e.surjective b
  rw [Matrix.mul_apply]
  change _ = ∑ x, M a x * D (e.symm x) (e.symm (e v))
  rw [←Equiv.sum_comp e (fun x => M a x*D (e.symm x) (e.symm (e v)))]
  simp only [Equiv.symm_apply_apply,Fintype.sum_sum_type,Fin.sum_univ_two]
  cases v with
  | inl v =>
    fin_cases v <;> simp [right,D,fi,se,ne.symm]
  | inr k =>
    have n₁ : e (.inr k)≠i := fi ▸ fun z => Sum.noConfusion (e.injective z)
    have n₂ : e (.inr k)≠j := se ▸ fun z => Sum.noConfusion (e.injective z)
    simp [right,D,n₁,n₂,Matrix.one_apply]

def left (M : Mat m) (i j : Idx m) (B : Matrix (Fin 2) (Fin 2) ℂ) : Mat m := fun a b =>
  if a=i then M i b*conj (B 0 0)+M j b*conj (B 1 0)
  else if a=j then M i b*conj (B 0 1)+M j b*conj (B 1 1) else M a b

theorem left_eq (M : Mat m) (i j : Idx m) (ne : i≠j) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    left M i j B=(embed i j B).conjTranspose*M := by
  rw [← Matrix.conjTranspose_conjTranspose M,←Matrix.conjTranspose_mul,←right_eq _ _ _ ne]
  ext a b
  simp only [left,right,Matrix.conjTranspose_apply,starRingEnd_apply,star_star]
  split_ifs <;> simp

theorem sweep (A U : Mat m) :
    let i := (pivot A).1
    let j := (pivot A).2
    let B := if A i j=0 then 1 else blockRotation (A i i).re (A j j).re (A i j)
    (left (right A i j B) i j B, right U i j B) = (next A,U*rotation A) := by
  intro i j B
  have eq : rotation A=embed i j B := actual A
  have ne : i≠j := (pivotSpec A).1
  rw [right_eq _ _ _ ne, left_eq _ _ _ ne, right_eq _ _ _ ne, ←eq]
  unfold next;rw [Matrix.mul_assoc]

end SeparatedGMM.JacobiArray
