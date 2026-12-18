import SeparatedGMM.MachineAnnulusMaxScan
import Mathlib.Data.List.OfFn

/-! Visiting panel indices in ascending order and emitting a winner exactly
at its least member reproduces the lexicographic node ordering of LowReadout. -/
namespace SeparatedGMM.MachineAnnulusOrdering
open MachineAnnulusMaximal LowInitializer

private theorem listHead {m} (U : Finset (Fin m)) (j : Fin m) (hj : j∈U) (lo : ∀ k∈U,j≤k) :
    ∃ t, U.sort (·≤·)=j::t := by
  have ne : U.Nonempty := ⟨j,hj⟩
  have pos : 0<(U.sort (·≤·)).length := by rw [Finset.length_sort]; exact Finset.card_pos.mpr ne
  have e := U.sorted_zero_eq_min'_aux pos ne
  have mj : U.min' ne=j := le_antisymm (U.min'_le _ hj) (lo _ (U.min'_mem ne))
  rw [mj] at e
  cases eq : U.sort (·≤·) with
  | nil => simp [eq] at pos
  | cons a l =>
    have head : a=j := by simpa [eq] using e
    exact ⟨l,by rw [head]⟩

def emitted {m} (f : Fin m → Option (Finset (Fin m))) := (List.ofFn (id : Fin m → Fin m)).filterMap f

theorem ordered {m E} [PseudoMetricSpace E] (X : Fin m → E) (w : ℕ) (f : Fin m → Option (Finset (Fin m)))
    (spec : ∀ j U, f j=some U ↔ Winner X w j U ∧ ∀ k∈U,j ≤ k) :
    emitted f = LowReadout.sorted (selected X w) := by
  let R (U V : Finset (Fin m)) := U.sort (·≤·) ≤ V.sort (·≤·)
  let S (U V : Finset (Fin m)) := U.sort (·≤·) < V.sort (·≤·)
  have anti : IsAntisymm (Finset (Fin m)) R := ⟨fun U V uv vu=> by
    have eq := le_antisymm (show U.sort (·≤·) ≤ V.sort (·≤·) from uv) vu
    ext j; rw [←Finset.mem_sort (·≤·),eq,Finset.mem_sort]⟩
  letI := anti
  letI : IsTrans (Finset (Fin m)) R := ⟨fun _ _ _ => le_trans⟩
  letI : IsTotal (Finset (Fin m)) R := ⟨fun U V => le_total (U.sort (·≤·)) (V.sort (·≤·))⟩
  have sorted : (emitted f).Pairwise S := by
    apply List.Pairwise.filterMap f (R:=(·<· : Fin m → Fin m → Prop))
    · intro i j lt U hit V found
      obtain ⟨ui,ul⟩ := (spec i U).mp hit
      obtain ⟨vj,vl⟩ := (spec j V).mp found
      obtain ⟨a,ua⟩ := listHead U i ui.1.2.2 ul
      obtain ⟨b,vb⟩ := listHead V j vj.1.2.2 vl
      change U.sort _ < V.sort _
      rw [ua,vb,List.cons_lt_cons_iff]; exact Or.inl lt
    · exact List.pairwise_ofFn.mpr fun i j lt => lt
  have nodup : (emitted f).Nodup := sorted.imp (fun {a b} lt eq=>by subst b; exact (lt_irrefl _) lt)
  have mem (U : Finset (Fin m)) : U∈emitted f ↔ U∈selected X w := by
    simp only [emitted,List.mem_filterMap,List.mem_ofFn]
    constructor
    · rintro ⟨j,_,hit⟩; exact ((winner_iff _ _ _ _).mp ((spec j U).mp hit).1).1
    · intro ok
      obtain ⟨j,has,_⟩ := (firstIndex X w U).mpr ok
      exact ⟨j,⟨j,rfl⟩,(spec j U).mpr has⟩
  have perm := (List.perm_ext_iff_of_nodup nodup (LowReadout.sortedNodup (selected X w))).mpr
    (fun U=>(mem U).trans (LowReadout.sortedMem _ _).symm)
  apply List.eq_of_perm_of_sorted (r:=R) perm (sorted.imp fun h=>le_of_lt h)
  unfold LowReadout.sorted
  exact Finset.sort_sorted _ _

end SeparatedGMM.MachineAnnulusOrdering
