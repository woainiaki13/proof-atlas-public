import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
open Finset

set_option maxHeartbeats 900000 in

theorem Conjectures.Vizing.OneEdgeDropAndPackingPairCompletion : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let minD (F : SimpleGraph V) (T : Finset V) (n : ℕ) :=
      IsLeast {k : ℕ | ∃ X : Finset V, X.card = k ∧ ∀ v ∈ T, ∃ u ∈ X, u = v ∨ F.Adj u v} n
    let covered (X : Finset V) (v : V) := ∃ u ∈ X, u = v ∨ G.Adj u v
    let covers (X T : Finset V) := ∀ v ∈ T, covered X v
    let rem (P : Finset V) := Finset.univ.filter fun x => ¬ covered P x
    let rest (a b : V) := (rem {a}).erase b
    ∀ g : ℕ, 2 ≤ g → minD G Finset.univ g →
    (∀ P : Finset V, P.card ≤ g →
      (minD G (rem P) (g - P.card) ↔
        ∃ Q : Finset V, P ⊆ Q ∧ Q.card = g ∧ covers Q Finset.univ)) ∧
    ∀ u v : V, u ≠ v → ¬ G.Adj u v →
    let dropOne := minD (G ⊔ SimpleGraph.edge u v) Finset.univ (g-1)
    let viable (a b : V) := minD G (rest a b) (g-2)
    (dropOne ↔ viable u v ∨ viable v u) ∧
    (∀ a b : V, ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) →
      ∀ X : Finset V, X.card = g-2 → covers X (rest a b) →
        a ∉ X ∧ (∀ x ∈ X, x ≠ b ∧ ¬ G.Adj x b) ∧
        rem (insert a X) = {b} ∧ (insert b (insert a X)).card = g ∧
        covers (insert b (insert a X)) Finset.univ) ∧
    (dropOne → minD G (rem {u,v}) (g-2) ∧
      ∃ Q : Finset V, {u,v} ⊆ Q ∧ Q.card = g ∧ covers Q Finset.univ ∧
        (rem (Q.erase u) = {u} ∨ rem (Q.erase v) = {v}))) := by
  classical
  intro V _ G minD covered covers rem rest g hg hmin
  have lb (X : Finset V) (hX : covers X univ) : g ≤ X.card := hmin.2 ⟨X,rfl,hX⟩
  have mono {X Y : Finset V} (h : X ⊆ Y) {v} (hv : covered X v) : covered Y v := by
    obtain ⟨u,hu,he⟩ := hv
    exact ⟨u,h hu,he⟩
  have glue (P X : Finset V) (hx : covers X (rem P)) : covers (P ∪ X) univ := by
    intro a _
    by_cases h : covered P a
    · exact mono subset_union_left h
    exact mono subset_union_right (hx a (mem_filter.mpr ⟨mem_univ _,h⟩))
  have opt (P : Finset V) (hp : P.card ≤ g) :
      minD G (rem P) (g-P.card) ↔
        ∃ Q : Finset V, P ⊆ Q ∧ Q.card = g ∧ covers Q univ := by
    constructor
    · intro h
      obtain ⟨X,hc,hx⟩ := h.1
      have ha := glue P X hx
      exact ⟨_,subset_union_left,by have := lb _ ha; have := card_union_le P X; omega,ha⟩
    · rintro ⟨Q,hp',he,hq⟩
      constructor
      · refine ⟨Q \ P,by rw [card_sdiff_of_subset hp',he],?_⟩
        intro a ha
        obtain ⟨x,hx,h⟩ := hq a (mem_univ _)
        exact ⟨x,mem_sdiff.mpr ⟨hx,fun k => (mem_filter.mp ha).2 ⟨x,k,h⟩⟩,h⟩
      · rintro _ ⟨X,rfl,hx⟩
        have := lb _ (glue P X hx)
        have := card_union_le P X
        omega
  refine ⟨opt,?_⟩
  intro u v uv _ drop viable
  let H := G ⊔ SimpleGraph.edge u v
  let ed := fun a b => (a = u ∧ b = v) ∨ (a = v ∧ b = u)
  have almost (a b : V) (X : Finset V) (hx : covers X (rest a b)) :
      ∀ y, y ≠ b → covered (insert a X) y := by
    intro y ne
    by_cases h : covered {a} y
    · exact mono (singleton_subset_iff.mpr (mem_insert_self _ _)) h
    exact mono (subset_insert _ _) (hx y (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,h⟩⟩))
  have full (a b : V) (X : Finset V) (hx : covers X (rest a b)) :
      covers (insert b (insert a X)) univ := by
    intro y _
    by_cases e : y = b
    · exact ⟨b,mem_insert_self _ _,Or.inl e.symm⟩
    exact mono (subset_insert _ _) (almost a b X hx y e)
  have tight (a b : V) (X : Finset V) (hc : X.card = g-2) (hx : covers X (rest a b)) :
      a ∉ X ∧ (∀ x ∈ X, x ≠ b ∧ ¬ G.Adj x b) ∧
      rem (insert a X) = {b} ∧ (insert b (insert a X)).card = g ∧
      covers (insert b (insert a X)) univ := by
    have hq := full a b X hx
    have h1 := lb _ hq
    have h2 := card_insert_le b (insert a X)
    have h3 := card_insert_le a X
    have no : ¬ covered (insert a X) b := by
      intro h
      have h4 := lb (insert a X) (fun y _ => by
        by_cases e : y = b
        · exact e.symm ▸ h
        exact almost a b X hx y e)
      omega
    refine ⟨?_,?_,?_,by omega,hq⟩
    · intro e
      rw [insert_eq_of_mem e] at h2 h1
      omega
    · intro x hx'
      exact ⟨fun he => no ⟨x,mem_insert_of_mem hx',Or.inl he⟩,
        fun he => no ⟨x,mem_insert_of_mem hx',Or.inr he⟩⟩
    · ext y
      dsimp only [rem]
      rw [mem_singleton,mem_filter]
      exact ⟨fun h => Classical.byContradiction fun e => h.2 (almost a b X hx y e),
        fun e => ⟨mem_univ _,e.symm ▸ no⟩⟩
  let dominates := fun (Q : Finset V) => ∀ y ∈ (univ : Finset V), ∃ x ∈ Q, x = y ∨ H.Adj x y
  have extract (Q : Finset V) (hQ : dominates Q) (hs : Q.card < g) :
      ∃ a b, ed a b ∧ a ∈ Q ∧ covers (Q.erase a) (rest a b) := by
    have fail : ¬ ∀ y ∈ (univ : Finset V), covered Q y := fun h => hs.not_ge (lb _ h)
    push Not at fail
    obtain ⟨b,hb,hb'⟩ := fail
    obtain ⟨a,ha,had⟩ := hQ b hb
    have e : ed a b := by
      rcases had with eq | (adj|adj)
      · exact (hb' ⟨a,ha,Or.inl eq⟩).elim
      · exact (hb' ⟨a,ha,Or.inr adj⟩).elim
      exact ((SimpleGraph.edge_adj ..).mp adj).1
    refine ⟨a,b,e,ha,?_⟩
    intro y hy
    obtain ⟨ne,hrem⟩ := mem_erase.mp hy
    have no := (mem_filter.mp hrem).2
    have ya : y ≠ a := fun g => no ⟨a,mem_singleton_self _,Or.inl g.symm⟩
    obtain ⟨x,hx,hxy⟩ := hQ y (mem_univ _)
    have xy : x = y ∨ G.Adj x y := by
      rcases hxy with eq | (adj|adj)
      · exact Or.inl eq
      · exact Or.inr adj
      rcases ((SimpleGraph.edge_adj ..).mp adj).1 with ⟨_,rfl⟩|⟨_,rfl⟩ <;>
        rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> contradiction
    exact ⟨x,mem_erase.mpr ⟨fun eq => no ⟨x,mem_singleton.mpr eq,xy⟩,hx⟩,xy⟩
  have get (h : drop) : ∃ a b, ed a b ∧ viable a b := by
    obtain ⟨Q,hc,hq⟩ := h.1
    obtain ⟨a,b,e,ha,hr⟩ := extract _ hq (by omega)
    refine ⟨a,b,e,⟨Q.erase a,by rw [card_erase_of_mem ha,hc]; omega,hr⟩,?_⟩
    rintro _ ⟨X,rfl,hx⟩
    have := lb _ (full a b X hx)
    have := card_insert_le a X
    have := card_insert_le b (insert a X)
    omega
  have build (a b : V) (e : ed a b) (h : viable a b) : drop := by
    obtain ⟨X,hc,hx⟩ := h.1
    have ha := (tight a b X hc hx).1
    refine ⟨⟨insert a X,by rw [card_insert_of_notMem ha,hc]; omega,?_⟩,?_⟩
    · intro y _
      by_cases yb : y = b
      · subst y
        have ne : a ≠ b := by rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | exact uv | exact Ne.symm uv
        exact ⟨a,mem_insert_self _ _,Or.inr (Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨e,ne⟩))⟩
      obtain ⟨x,hh,he⟩ := almost a b X hx y yb
      exact ⟨x,hh,he.imp_right Or.inl⟩
    · rintro _ ⟨Q,rfl,hq⟩
      by_cases hs : Q.card < g
      · obtain ⟨i,j,_,hi,hr⟩ := extract _ hq hs
        have h1 := lb _ (full i j _ hr)
        rw [insert_erase hi] at h1
        have := card_insert_le j Q
        omega
      omega
  refine ⟨⟨?_,?_⟩,fun a b _ => tight a b,?_⟩
  · intro h
    obtain ⟨a,b,e,hh⟩ := get h
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl hh
    · exact Or.inr hh
  · rintro (h|h)
    · exact build u v (Or.inl ⟨rfl,rfl⟩) h
    · exact build v u (Or.inr ⟨rfl,rfl⟩) h
  · intro h
    obtain ⟨a,b,e,hh⟩ := get h
    obtain ⟨X,hc,hx⟩ := hh.1
    obtain ⟨_,_,hr,he,hq⟩ := tight a b X hc hx
    have ne : b ∉ insert a X := by
      intro hb
      rw [insert_eq_of_mem hb] at he
      have := card_insert_le a X
      omega
    have sub : ({u,v} : Finset V) ⊆ insert b (insert a X) := by
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> intro z hz <;> simp at hz ⊢ <;> tauto
    have pair : ({u,v} : Finset V).card = 2 := by simp [uv]
    refine ⟨?_,_,sub,he,hq,?_⟩
    · have h0 := (opt {u,v} (by omega)).mpr ⟨_,sub,he,hq⟩
      rw [pair] at h0
      exact h0
    · have hb : rem ((insert b (insert a X)).erase b) = {b} := by rw [erase_insert ne,hr]
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inr hb
      · exact Or.inl hb
