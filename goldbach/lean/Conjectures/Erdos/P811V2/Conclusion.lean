import Conjectures.Erdos.P811V2.Limit
import Conjectures.Erdos.P811V2.Separation
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

set_option maxHeartbeats 80000000 in
section
set_option maxRecDepth 64000 in
section
namespace P811

open Erdos811LawSystem

theorem eventual_rainbow (bound : TraceBound) :
    ∃ N : ℕ, ∀ n ≥ N, n % 6 = 1 →
      ∀ c : Sym2 (Fin n) → Fin 6, Balanced c → ∃ f, RainbowC6 c f := by
  obtain ⟨δ, positive, threshold, separated⟩ := Erdos811RobustClosing.robust_closing
  by_contra! bad
  have arbitrarilyLarge : ∀ N, ∃ n ≥ N, n % 6 = 1 ∧
      ∃ c : Sym2 (Fin n) → Fin 6,
        Balanced c ∧ (∀ f, ¬ RainbowC6 c f) ∧ farFromCuts δ c := by
    intro N
    obtain ⟨n, hn, hmod, c, hc, free⟩ := bad (max N threshold)
    exact ⟨n, (le_max_left N threshold).trans hn, hmod, c, hc, free,
      separated n ((le_max_right N threshold).trans hn) hmod c hc free⟩
  obtain ⟨μ, laws, positiveMass⟩ := limit_of_counterexamples positive arbitrarilyLarge
  exact positiveMass (bound _ μ laws)


/- Translation between incident edges and neighbours, and between the two cycle presentations -/

lemma balanced_of_incidence {n: ℕ} (c: Sym2 (Fin n)→ Fin 6)
    (h : ∀ v: Fin n, ∀ i: Fin 6,
      Set.ncard {e: Sym2 (Fin n) |
        e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet∧ c e= i∧ v ∈ e}= n / 6) :
    Balanced c:= by
  classical
  intro v i
  let U:= (Finset.univ: Finset (Fin n)).filter (fun w=> w ≠ v∧ c s(v,w)= i)
  let E:= Sym2.mkEmbedding v
  have himage: (E: Fin n→ Sym2 (Fin n)) '' (U: Set (Fin n)) =
      {e: Sym2 (Fin n) |
        e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet∧ c e= i∧ v ∈ e}:= by
    ext e
    constructor
    · rintro ⟨w,hw,rfl⟩
      have hw' : w ≠ v∧ c s(v,w)= i:= by simpa [U] using hw
      change s(v,w) ∈ (⊤ : SimpleGraph (Fin n)).edgeSet∧ c s(v,w)= i∧ v ∈ s(v,w)
      exact ⟨by simpa only [SimpleGraph.mem_edgeSet,SimpleGraph.top_adj] using hw'.1.symm,
        hw'.2,Sym2.mem_mk_left _ _⟩
    · rintro ⟨he,hcolor,hm⟩
      have hw' := (⊤ : SimpleGraph (Fin n)).edge_other_ne he hm
      refine ⟨Sym2.Mem.other hm, ?_,Sym2.other_spec hm⟩
      simpa [U,Sym2.other_spec hm] using And.intro hw' hcolor
  have hcard:= Set.ncard_image_of_injective (U: Set (Fin n)) E.injective
  rw [himage,Set.ncard_coe_finset] at hcard
  exact hcard.symm.trans (h v i)
private lemma edge_orientation : ∀ u v: Fin 6,
    (SimpleGraph.cycleGraph 6).Adj u v→ u+1=v∨ v+1=u:= by decide
lemma rainbow_to_frozen {n: ℕ} {c: Sym2 (Fin n)→ Fin 6} {f: Fin 6→ Fin n}
    (h: RainbowC6 c f) :
    Function.Injective f ∧
    ∀ u v x y: Fin 6,(SimpleGraph.cycleGraph 6).Adj u v →
      (SimpleGraph.cycleGraph 6).Adj x y→ s(u,v) ≠ s(x,y) →
      c s(f u,f v) ≠ c s(f x,f y):= by
  have order (u v: Fin 6) (huv: (SimpleGraph.cycleGraph 6).Adj u v) :
      ∃ k: Fin 6,s(u,v)= s(k,k+1)∧ c s(f u,f v)= c s(f k,f (k+1)):= by
    rcases edge_orientation u v huv with he | he
    · exact ⟨u,by rw [he],by rw [he]⟩
    · exact ⟨v,by rw [he,Sym2.eq_swap],by rw [he,Sym2.eq_swap]⟩
  refine ⟨h.1, ?_⟩
  intro u v x y huv hxy hne heq
  obtain ⟨i,hi,hci⟩ := order u v huv
  obtain ⟨j,hj,hcj⟩ := order x y hxy
  have hij:= h.2 (hci.symm.trans (heq.trans hcj))
  exact hne (hi.trans (hij ▸ hj.symm))

end P811
end
end
