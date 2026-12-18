import SeparatedGMM.TensorPacked

/-! Identify the ascending numerical scan of the final real Jacobi diagonal
with the exact ordered retained basis and its conjugated learned coefficients. -/
noncomputable section
open scoped ComplexConjugate
namespace SeparatedGMM.TensorColumnSelection
open JacobiLoop RecursiveTraining TensorProgram TensorPacked Training Capture

def chosen {m} (diagonal : Idx m → ℝ) (cut : ℝ) :=
  (List.finRange (2+m)).filter (fun i=>decide (cut<diagonal (finSumFinEquiv.symm i)))

theorem sortEq {m} (diagonal : Idx m → ℝ) (cut : ℝ) :
    (selected diagonal cut).sort (·≤·)=chosen diagonal cut := by
  apply List.eq_of_perm_of_sorted (r:=(· ≤ ·))
  · apply List.perm_of_nodup_nodup_toFinset_eq
    · exact Finset.sort_nodup ..
    · exact (List.nodup_finRange _).filter _
    · ext x; simp [chosen,selected]
  · exact Finset.sort_sorted ..
  · exact (List.pairwise_le_finRange (2+m)).filter _

theorem len {m} (diagonal : Idx m → ℝ) (cut : ℝ) : (chosen diagonal cut).length=(selected diagonal cut).card := by
  rw [←sortEq,Finset.length_sort]

theorem ordinal {m} (diagonal : Idx m → ℝ) (cut : ℝ) (b : Fin (selected diagonal cut).card) :
    name (selected diagonal cut) b=finSumFinEquiv.symm ((chosen diagonal cut)[b]'(by rw [len]; exact b.isLt)) := by
  unfold name
  change finSumFinEquiv.symm ((selected diagonal cut).orderEmbOfFin rfl b)=_
  apply congrArg finSumFinEquiv.symm
  rw [Finset.orderEmbOfFin_apply]
  simp only [sortEq]

theorem fromAccumulator {m} (A : Mat m) (hh : Hermitian A) (rounds : ℕ) (i j : Idx m) :
    (JacobiLoop.output A hh rounds).1 i j=(JacobiLoop.run A ((m+2)*(m+1)*rounds)).2 j i := by
  unfold JacobiLoop.output
  rw [basisColumns]; rfl

theorem coefficient {r h j N} (f : Features r j h) (hd : 2≤r*h) (c : Schedule) (t : Batch r N)
    (b : Fin (selected (solve f hd c t).2 c.threshold).card) (i : Fin r) (k : Fin h) :
    jacobiCoeff hd (solve f hd c t).1 (selected (solve f hd c t).2 c.threshold) b i k =
      conj ((JacobiLoop.run (asMatrix (covariance f hd c t)) (((r*h-2)+2)*((r*h-2)+1)*c.sweeps)).2
        ((slots r h hd).symm (i,k)) (finSumFinEquiv.symm ((chosen (solve f hd c t).2 c.threshold)[b]'(by rw [len]; exact b.isLt)))) := by
  unfold jacobiCoeff
  rw [ordinal]
  apply congrArg (starRingEnd ℂ)
  exact fromAccumulator .. 

end SeparatedGMM.TensorColumnSelection
