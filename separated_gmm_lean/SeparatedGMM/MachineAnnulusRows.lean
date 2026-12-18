import SeparatedGMM.MachineAnnulusPrefix
import SeparatedGMM.LowReadout

/-! The content of each output row after an increasing prefix of panel indices. -/
namespace SeparatedGMM.MachineAnnulusRows
open MachineAnnulusPrefix

def indices (m : ℕ) := (List.ofFn (id : Fin m → Fin m))
noncomputable def earlier {m E} [PseudoMetricSpace E] (X : Fin m → E) (w i : ℕ) :=
  ((indices m).take i).filterMap (first? X w)

def rowAt {m} (l : List (Finset (Fin m))) (r : ℕ) := l[r]?.getD ∅

theorem earlier_step {m E} [PseudoMetricSpace E] (X : Fin m → E) (w : ℕ) (j : Fin m) :
    earlier X w (j.val+1)=earlier X w j.val++(first? X w j).toList := by
  unfold earlier
  rw [List.take_succ_eq_append_getElem (by simp [indices]),List.filterMap_append]
  have get : (indices m)[j.val]'(by simp [indices])=j := by simp [indices]
  rw [get]; cases eq : first? X w j <;> simp [eq]

theorem earlier_full {m E} [PseudoMetricSpace E] (X : Fin m → E) (w : ℕ) :
    earlier X w m=LowReadout.sorted (LowInitializer.selected X w) := by
  have result := MachineAnnulusOrdering.ordered X w (first? X w) (firstSpec X w)
  unfold earlier; rw [List.take_of_length_le (by simp [indices])]
  exact result

theorem rowAppend {m} (l : List (Finset (Fin m))) (U : Finset (Fin m)) (r : ℕ) :
    rowAt (l++[U]) r=if r=l.length then U else rowAt l r := by
  unfold rowAt
  by_cases before : r<l.length
  · rw [List.getElem?_append_left before,if_neg (by omega)]
  · rw [List.getElem?_append_right (by omega)]
    by_cases eq : r=l.length
    · simp [eq]
    · have rest : r-l.length≠0 := by omega
      simp [eq,List.getElem?_eq_none (by omega : l.length≤r)]
      cases hn : r-l.length with
      | zero => contradiction
      | succ i => rfl

end SeparatedGMM.MachineAnnulusRows
