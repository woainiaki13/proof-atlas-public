import SeparatedGMM.MachineJacobiPivot
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.FinRange

/-! Agreement of the array pivot scan with the exact first maximizing ordered
pair specified by the training recursion. -/
noncomputable section
namespace SeparatedGMM.MachineJacobiPivot
open JacobiLoop Machine MachineCompiler
variable {m : ℕ}

def width (m : ℕ) := 2+m
def pairIndex (m : ℕ) : Idx m × Idx m ≃ Fin (width m*width m) :=
  (Equiv.prodCongr finSumFinEquiv finSumFinEquiv).trans finProdFinEquiv

def entry (m : ℕ) (j : ℕ) : Idx m × Idx m :=
  if h : j<width m*width m then (pairIndex m).symm ⟨j,h⟩ else (.inl 0,.inl 0)

theorem pairIndex_val (ij : Idx m × Idx m) :
    (pairIndex m ij).val = (finSumFinEquiv ij.1).val*width m+(finSumFinEquiv ij.2).val := by
  change (finSumFinEquiv ij.2).val + width m * (finSumFinEquiv ij.1).val = _; ring

private theorem enumeration (m : ℕ) : JacobiLoop.indices m=List.ofFn (finSumFinEquiv.symm : Fin (2+m) → Idx m) := by
  have eq : (finSumFinEquiv.symm : Fin (2+m) → Idx m) = Fin.append Sum.inl Sum.inr := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  rw [eq, List.ofFn_fin_append]; simp only [JacobiLoop.indices,List.ofFn_eq_map]

private theorem pairsArray (m : ℕ) : JacobiLoop.pairs m = (List.range (width m*width m)).map (entry m) := by
  have range : (List.range (width m*width m)).map (entry m) = List.ofFn (pairIndex m).symm := by
    rw [← List.map_coe_finRange, List.ofFn_eq_map, List.map_map]
    apply List.map_congr_left
    intro i _
    simp [entry,i.isLt,Function.comp]
  rw [range,List.ofFn_mul]
  unfold JacobiLoop.pairs
  rw [enumeration]
  simp only [List.ofFn_eq_map,List.flatMap_map,List.map_map,List.flatten_eq_flatMap, List.flatMap_map]
  congr 1
  funext i
  apply List.map_congr_left; intro j _
  apply (pairIndex m).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [pairIndex_val]; simp [width]

private theorem gap_block {n b : ℕ} (h : gap n b=0) (k : ℕ) (hk : k≤n) :
    gap n (b+(k+1))=n-k := by
  induction k with
  | zero => simp [gap,h]
  | succ k ih => rw [←Nat.add_assoc, gap,ih (by omega),if_neg (by omega)]; omega

private theorem gap_start (n t : ℕ) : gap n (t*(n+1))=0 := by
  induction t with
  | zero => simp [gap]
  | succ t ih => rw [Nat.succ_mul,gap_block ih n le_rfl,Nat.sub_self]

theorem gap_diagonal {n : ℕ} (a b : Fin n) : gap n (a.val*n+b.val)=0 ↔ a=b := by
  by_cases eq : a=b
  · subst b
    simp only [iff_true]; rw [←Nat.mul_succ]; exact gap_start n a.val
  · apply iff_of_false _ eq
    have ne : a.val≠b.val := fun h => eq (Fin.ext h)
    rcases lt_or_gt_of_ne ne with lt|gt
    · let step := b.val-a.val-1
      have id : a.val*n+b.val=a.val*(n+1)+(step+1) := by dsimp [step]; rw [Nat.mul_succ];omega
      rw [id,gap_block (gap_start n a.val) step (by dsimp [step];omega)]
      dsimp [step];omega
    · let step := n+b.val-a.val
      have id : a.val*n+b.val=(a.val-1)*(n+1)+(step+1) := by
        dsimp [step]; obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a.val≠0)
        rw [hz,Nat.succ_sub_one,Nat.succ_mul,Nat.mul_succ];omega
      rw [id,gap_block (gap_start n (a.val-1)) step (by dsimp [step];omega)]
      dsimp [step];omega

def transformScore (v : ℝ) := if v<0 then v else v^2

private theorem transformStrict : StrictMono transformScore := by
  intro a b hab
  unfold transformScore
  split_ifs <;> first | assumption | linarith [sq_nonneg b] | nlinarith [mul_pos (sub_pos.mpr hab) (show 0<a+b by linarith)]

def flattened (A : Mat m) (z : ℕ) := A (entry m z).1 (entry m z).2

private theorem scoreMatches (A : Mat m) {z : ℕ} (hz : z<width m*width m) :
    readScore (width m) (flattened A) z = transformScore (JacobiLoop.score A (entry m z)) := by
  let ij := entry m z
  have enc : (pairIndex m ij).val=z := by simp [ij,entry,hz]
  have di : gap (width m) z=0 ↔ ij.1=ij.2 := by
    rw [← enc,pairIndex_val,gap_diagonal]
    exact finSumFinEquiv.injective.eq_iff
  change (if gap (width m) z=0 then -1 else Complex.normSq (A ij.1 ij.2)) =
    transformScore (if ij.1=ij.2 then -1 else ‖A ij.1 ij.2‖)
  rw [if_congr di rfl rfl]
  split_ifs with h
  · norm_num [transformScore]
  · simp [transformScore,not_lt.mpr (norm_nonneg _),Complex.sq_norm]

private theorem argmax_range {β : Type*} (u : ℕ → β) (f : β → ℝ) (s : ℕ → ℝ) (N : ℕ) (pos : 0<N)
    (lb : ∀ j<N,-2<s j)
    (compare : ∀ i<N,∀ j<N, s i≤s j ↔ f (u i)≤f (u j)) :
    ((List.range N).map u).argmax f=some (u (best s N).1) ∧ (best s N).1<N ∧ (best s N).2=s (best s N).1 := by
  induction N with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [best,List.argmax, List.argAux,show ¬s 0≤ -2 by linarith [lb 0 (by decide)]]
    | succ k =>
      obtain ⟨e,small,val⟩ := ih (by omega) (fun j hj => lb j (by omega))
        (fun i hi j hj => compare i (by omega) j (by omega))
      rw [List.range_succ,List.map_append,List.map_singleton,List.argmax_concat,e]
      rw [show best s (k+1+1) = (if s (k+1)≤(best s (k+1)).2 then best s (k+1) else (k+1,s (k+1))) from rfl]
      change (if f (u (best s (k+1)).1) < f (u (k+1)) then _ else _) = _ ∧ _
      have cmp := compare (k+1) (by omega) (best s (k+1)).1 (by omega)
      by_cases shorter : s (k+1)≤(best s (k+1)).2
      · have c := cmp.mp (shorter.trans_eq val)
        simp only [if_pos shorter,if_neg (not_lt.mpr c),true_and];exact ⟨Nat.lt_succ_of_lt small,val⟩
      · have c := lt_of_not_ge (fun h => shorter ((cmp.mpr h).trans_eq val.symm))
        simp [shorter,c]

theorem pivot_agreement (A : Mat m) :
    entry m (best (readScore (width m) (flattened A)) (width m*width m)).1 = JacobiLoop.pivot A := by
  have h := argmax_range (entry m) (JacobiLoop.score A) (readScore (width m) (flattened A))
    (width m*width m) (by dsimp [width];positivity)
    (fun z hz => by
      rw [scoreMatches A hz]; unfold JacobiLoop.score;split_ifs
      · norm_num [transformScore]
      · simp only [transformScore,if_neg (not_lt.mpr (norm_nonneg _))]; nlinarith [sq_nonneg ‖A (entry m z).1 (entry m z).2‖])
    (fun i hi j hj => by rw [scoreMatches A hi,scoreMatches A hj];exact transformStrict.le_iff_le)
  simp [JacobiLoop.pivot,pairsArray,h.1]

/-- The winner index returned by the fixed scalar instructions decodes to the
same ordered pivot as JacobiLoop, including in matrices with tied entries. -/
theorem execute {d l} (xs : List Bool) (tape : Tape d l) (s : State) (A : Mat m) (base : ℕ)
    (dim : s.ints 700=width m) (ptr : s.ints 701=base) (count : s.ints 702=width m*width m)
    (lo : 3≤base) (re : ∀ i<width m*width m,s.reals (base+2*i)=(flattened A i).re)
    (im : ∀ i<width m*width m,s.reals (base+2*i+1)=(flattened A i).im) :
    ∃ t c, Executes xs tape code s t c ∧ c≤144*(width m*width m)+96 ∧ Frame s t ∧
      entry m (t.ints 711)=JacobiLoop.pivot A := by
  obtain ⟨t,c,ex,b,h⟩ := scanExec xs tape s _ _ _ (flattened A) dim ptr count lo re im
  exact ⟨t,c,ex,b,h.toFrame,h.winner ▸ pivot_agreement A⟩

end SeparatedGMM.MachineJacobiPivot
