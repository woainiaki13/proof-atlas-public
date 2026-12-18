import Conjectures.Erdos.P811V2.Conclusion
import Conjectures.Erdos.P811V2.Support

open Filter
theorem Conjectures.Erdos.P811V2 : (
letI := Classical.propDecidable;
let IsBalanced (n m : ℕ) (c : Sym2 (Fin n) → Fin m) : Prop :=
  ∀ v : Fin n, ∀ i : Fin m,
    Set.ncard {e : Sym2 (Fin n) | e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet ∧ c e = i ∧ v ∈ e} = n / m;
let HasRainbowCopy (n m : ℕ) (c : Sym2 (Fin n) → Fin m) (H : SimpleGraph (Fin 6)) : Prop :=
  ∃ f : Fin 6 → Fin n, Function.Injective f ∧
    ∀ u v x y : Fin 6, H.Adj u v → H.Adj x y → Sym2.mk u v ≠ Sym2.mk x y →
      c (Sym2.mk (f u) (f v)) ≠ c (Sym2.mk (f x) (f y));
∀ᶠ n : ℕ in Filter.atTop, ∀ c : Sym2 (Fin (6 * n + 1)) → Fin 6,
  IsBalanced (6 * n + 1) 6 c → HasRainbowCopy (6 * n + 1) 6 c (SimpleGraph.cycleGraph 6)
) := by
  classical
  obtain ⟨N, good⟩ := P811.eventual_rainbow P811.trace_bound
  apply Filter.eventually_atTop.2
  refine ⟨N, ?_⟩
  intro n hn c balanced
  have large : N ≤ 6 * n + 1 := by omega
  have residue : (6 * n + 1) % 6 = 1 := by omega
  obtain ⟨f, hf⟩ := good _ large residue c (P811.balanced_of_incidence c balanced)
  exact ⟨f, P811.rainbow_to_frozen hf⟩
