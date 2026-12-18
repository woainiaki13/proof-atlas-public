import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.SuccPred
private theorem iwExtend {m n : ℕ} (h : m < n) (f : Fin m → Fin n)
    (hf : Function.Injective f) :
    ∃ g : Fin (m+1) → Fin n, Function.Injective g ∧ ∀ i : Fin m, g i.castSucc = f i := by
  classical
  have hex : ∃ y, ∀ i, f i ≠ y := by
    by_contra! hh
    have hh' : Function.Surjective f := hh
    have hc := Fintype.card_le_of_surjective f hh'
    simp at hc
    omega
  obtain ⟨y,hy⟩ := hex
  let g := fun i : Fin (m+1) => if a : i.val < m then f ⟨i.val,a⟩ else y
  refine ⟨g, ?_, ?_⟩
  · intro i j he
    dsimp only [g] at he
    split at he <;> split at he
    · have hh := hf he
      exact Fin.ext (congrArg (fun z : Fin m => z.val) hh)
    · exact False.elim (hy _ he)
    · exact False.elim (hy _ he.symm)
    · omega
  · intro i
    simp [g,i.isLt]

private theorem iwLower {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ X : Finset (Fin n), (∀ v, ∃ u ∈ X, u = v ∨ G.Adj u v) → 4 ≤ X.card)
    (X V : Finset (Fin n)) (hc : ∀ v ∈ V, ∃ u ∈ X, u = v ∨ G.Adj u v) :
    4 ≤ X.card + (n-V.card) := by
  classical
  have hh : ∀ v, ∃ u ∈ X ∪ (Finset.univ \ V), u = v ∨ G.Adj u v := by
    intro v
    by_cases hv : v ∈ V
    · obtain ⟨u,hu,h⟩ := hc v hv
      exact ⟨u, Finset.mem_union_left _ hu,h⟩
    · exact ⟨v, Finset.mem_union_right _ (by simp [hv]), Or.inl rfl⟩
  have hh' := (h _ hh).trans (Finset.card_union_le _ _)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin] at hh'
  exact hh'

private theorem iwGood {m n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin m → Fin n)
    (hn : 4 ≤ n)
    (h : ∀ X : Finset (Fin n), (∀ v, ∃ u ∈ X, u = v ∨ G.Adj u v) → 4 ≤ X.card)
    (hf : Function.Injective f) [DecidableRel (G.comap f).Adj] :
    (∀ v, (Finset.univ.filter ((G.comap f).Adj v)).card ≤ n-4) ∧
    (∀ X : Finset (Fin m), (∀ v, ∃ u ∈ X, u = v ∨ (G.comap f).Adj u v) →
      4 ≤ X.card + (n-m)) := by
  classical
  constructor
  · intro v
    let N := Finset.univ.filter ((G.comap f).Adj v)
    have hv : v ∉ N := by simp [N]
    have hc : ∀ x ∈ (insert v N).image f, ∃ y ∈ ({f v} : Finset (Fin n)), y = x ∨ G.Adj y x := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      refine ⟨_, Finset.mem_singleton_self _, ?_⟩
      rcases Finset.mem_insert.mp hi with rfl|h
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_filter.mp h).2
    have h0 := iwLower G h _ _ hc
    rw [Finset.card_singleton, Finset.card_image_of_injective _ hf,
      Finset.card_insert_of_notMem hv] at h0
    change N.card ≤ n-4
    omega
  · intro X hx
    have hc : ∀ x ∈ Finset.univ.image f, ∃ y ∈ X.image f, y = x ∨ G.Adj y x := by
      intro x he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨u,hu,h⟩ := hx i
      exact ⟨_, Finset.mem_image_of_mem f hu,h.imp (congrArg f) (fun t => t)⟩
    have h0 := iwLower G h _ _ hc
    rwa [Finset.card_image_of_injective _ hf,Finset.card_image_of_injective _ hf,
      Finset.card_univ,Fintype.card_fin] at h0


theorem Conjectures.Vizing.PrefixExtensionWitnessesForCriticalGraphs : (by
  classical
  exact
    ∀ (n : ℕ), 4 ≤ n →
    let dom {m : ℕ} (G : SimpleGraph (Fin m)) (X : Finset (Fin m)) :=
      ∀ v, ∃ u ∈ X, u = v ∨ G.Adj u v
    let iso {m : ℕ} (G H : SimpleGraph (Fin m)) :=
      ∃ e : Equiv.Perm (Fin m), ∀ u v, (G.Adj u v ↔ H.Adj (e u) (e v))
    let good {m : ℕ} (G : SimpleGraph (Fin m)) :=
      (∀ v, (Finset.univ.filter (G.Adj v)).card ≤ n-4) ∧
      (∀ X, dom G X → 4 ≤ X.card + (n-m))
    let four (G : SimpleGraph (Fin n)) :=
      IsLeast {k : ℕ | ∃ X, dom G X ∧ X.card = k} 4
    let triple (G : SimpleGraph (Fin n)) (u v : Fin n) :=
      ∃ X : Finset (Fin n), X.card = 3 ∧ dom (G ⊔ SimpleGraph.edge u v) X
    let witness (G : SimpleGraph (Fin n)) (u v : Fin n) :=
      ∃ X : Finset (Fin n), X.card = 3 ∧ u ∈ X ∧
        ∀ x, ((∃ y ∈ X, y = x ∨ G.Adj y x) ↔ x ≠ v)
    let target (G : SimpleGraph (Fin n)) :=
      four G ∧ ∀ u v, u ≠ v → ¬ G.Adj u v → triple G u v
    (∀ G, four G → ∀ u v, u ≠ v → ¬ G.Adj u v →
      (triple G u v ↔ witness G u v ∨ witness G v u)) ∧
    ∀ (R : (m : ℕ) → Finset (SimpleGraph (Fin m))) (out : List (SimpleGraph (Fin n))),
    (⊥ : SimpleGraph (Fin 0)) ∈ R 0 →
    (∀ m, m < n → ∀ G ∈ R m, ∀ H : SimpleGraph (Fin (m+1)),
      (∀ i j : Fin m, H.Adj i.castSucc j.castSucc ↔ G.Adj i j) →
      good H → ∃ K ∈ R (m+1), iso H K) →
    (∀ i, out.get i ∈ R n ∧ target (out.get i)) →
    (∀ G ∈ R n, target G → ∃ i, iso G (out.get i)) →
    (∀ G, target G → ∃ i, iso G (out.get i)) ∧
    (∀ bucket : SimpleGraph (Fin n) → ℕ, (∀ G H, iso G H → bucket G = bucket H) →
      ((∀ G, target G → ∃! i, iso G (out.get i)) ↔
       (∀ i j, i ≠ j → bucket (out.get i) = bucket (out.get j) →
         ∀ e : Equiv.Perm (Fin n), ∃ u v,
           ¬ ((out.get i).Adj u v ↔ (out.get j).Adj (e u) (e v)))))) := by
  classical
  intro n hn dom iso good four triple witness target
  constructor
  · intro G hf u v huv hnon
    constructor
    · rintro ⟨X,hX,hdom⟩
      let C := fun x => ∃ y ∈ X, y = x ∨ G.Adj y x
      have h : ∃ x, ¬ C x := by
        by_contra! hh
        have h4 : 4 ≤ X.card := hf.2 ⟨X,hh,rfl⟩
        omega
      obtain ⟨x,hx⟩ := h
      have he : ∀ y, C y ∨ (u ∈ X ∧ y = v) ∨ (v ∈ X ∧ y = u) := by
        intro y
        obtain ⟨z,hz,h⟩ := hdom y
        rw [SimpleGraph.sup_adj,SimpleGraph.edge_adj] at h
        rcases h with h | h | ⟨h|h,-⟩
        · exact Or.inl ⟨z,hz,Or.inl h⟩
        · exact Or.inl ⟨z,hz,Or.inr h⟩
        · exact Or.inr (Or.inl ⟨h.1 ▸ hz,h.2⟩)
        · exact Or.inr (Or.inr ⟨h.1 ▸ hz,h.2⟩)
      have hself : ∀ y ∈ X, C y := fun y hy => ⟨y,hy,Or.inl rfl⟩
      rcases (he x).resolve_left hx with ⟨hu,rfl⟩|⟨hv,rfl⟩
      · refine Or.inl ⟨X,hX,hu,?_⟩
        intro y
        constructor
        · exact fun hy e => hx (e ▸ hy)
        · intro hy
          rcases he y with h|h|h
          · exact h
          · exact False.elim (hy h.2)
          · exact h.2.symm ▸ hself _ hu
      · refine Or.inr ⟨X,hX,hv,?_⟩
        intro y
        constructor
        · exact fun hy e => hx (e ▸ hy)
        · intro hy
          rcases he y with h|h|h
          · exact h
          · exact h.2.symm ▸ hself _ hv
          · exact False.elim (hy h.2)
    · rintro (⟨X,hX,hu,h⟩|⟨X,hX,hv,h⟩)
      · refine ⟨X,hX,?_⟩
        intro x
        by_cases hx : x = v
        · subst x
          exact ⟨u,hu,Or.inr (by simp [SimpleGraph.sup_adj,SimpleGraph.edge_adj,huv])⟩
        obtain ⟨w,hw,hd⟩ := (h x).mpr hx
        exact ⟨w,hw,hd.imp_right fun e => (SimpleGraph.sup_adj _ _ _ _).mpr (Or.inl e)⟩
      · refine ⟨X,hX,?_⟩
        intro x
        by_cases hx : x = u
        · subst x
          exact ⟨v,hv,Or.inr (by simp [SimpleGraph.sup_adj,SimpleGraph.edge_adj,huv.symm])⟩
        obtain ⟨w,hw,hd⟩ := (h x).mpr hx
        exact ⟨w,hw,hd.imp_right fun e => (SimpleGraph.sup_adj _ _ _ _).mpr (Or.inl e)⟩
  · intro R out h0 hstep hout hend
    have full : ∀ G, target G → ∃ i, iso G (out.get i) := by
      intro G hG
      have hh : ∀ X, dom G X → 4 ≤ X.card := fun X hX => hG.1.2 ⟨X,hX,rfl⟩
      have stage : ∀ m, m ≤ n → ∃ K ∈ R m, ∃ f : Fin m → Fin n,
          Function.Injective f ∧ ∀ i j, K.Adj i j ↔ G.Adj (f i) (f j) := by
        intro m
        induction m with
        | zero =>
          intro _
          exact ⟨⊥, h0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
        | succ m ih =>
          intro hm
          obtain ⟨K,hK,f,hf,hf'⟩ := ih (by omega)
          obtain ⟨g,hg,hg'⟩ := iwExtend hm f hf
          obtain ⟨L,hL,e,he⟩ := hstep m hm K hK (G.comap g)
            (fun i j => by rw [SimpleGraph.comap_adj, hg', hg',hf']) (iwGood G g hn hh hg)
          refine ⟨L,hL,fun i => g (e.symm i),hg.comp e.symm.injective,?_⟩
          intro i j
          simpa only [e.apply_symm_apply,SimpleGraph.comap_adj] using (he (e.symm i) (e.symm j)).symm
      obtain ⟨K,hK,f,hf,hf'⟩ := stage n le_rfl
      let e : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
      have he : ∀ i j, K.Adj i j ↔ G.Adj (e i) (e j) := hf'
      have back : ∀ (A B : SimpleGraph (Fin n)), (∀ i j, A.Adj i j ↔ B.Adj (e i) (e j)) →
          ∀ X, dom B X → dom A (X.image e.symm) := by
        intro A B he' X hX v
        obtain ⟨u,hu,hd⟩ := hX (e v)
        refine ⟨e.symm u,Finset.mem_image_of_mem _ hu,?_⟩
        rw [he',e.apply_symm_apply]
        exact hd.imp_left fun h => by rw [h,e.symm_apply_apply]
      have hk : target K := by
        constructor
        · constructor
          · obtain ⟨X,hX,hc⟩ := hG.1.1
            exact ⟨_,back K G he X hX,by rw [Finset.card_image_of_injective _ e.symm.injective,hc]⟩
          · rintro k ⟨X,hX,rfl⟩
            have hd : dom G (X.image e) := by
              intro v
              obtain ⟨u,hu,h⟩ := hX (e.symm v)
              refine ⟨e u,Finset.mem_image_of_mem _ hu,?_⟩
              rcases h with h|h
              · exact Or.inl (by rw [h,e.apply_symm_apply])
              · exact Or.inr (by simpa using (he _ _).mp h)
            simpa [Finset.card_image_of_injective _ e.injective] using hh _ hd
        · intro u v huv hne
          obtain ⟨X,hX,hd⟩ := hG.2 (e u) (e v) (e.injective.ne huv)
            (fun h => hne ((he u v).mpr h))
          refine ⟨X.image e.symm, by rw [Finset.card_image_of_injective _ e.symm.injective,hX],
            back _ _ ?_ X hd⟩
          intro i j
          simp only [SimpleGraph.sup_adj,SimpleGraph.edge_adj, he,Ne,e.injective.eq_iff]
      obtain ⟨i,a,ha⟩ := hend K hK hk
      refine ⟨i,e.symm.trans a,?_⟩
      intro u v
      simpa only [e.apply_symm_apply,Equiv.trans_apply] using
        ((he (e.symm u) (e.symm v)).symm.trans (ha _ _))
    refine ⟨full,?_⟩
    intro bucket hb
    constructor
    · intro hu i j hij _ e
      by_contra! h
      obtain ⟨k,_,hk⟩ := hu (out.get i) (hout i).2
      have h1 : i = k := hk i ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩
      have h2 : j = k := hk j ⟨e,h⟩
      exact hij (h1.trans h2.symm)
    · intro hu G hG
      obtain ⟨i,e,he⟩ := full G hG
      refine ⟨i,⟨e,he⟩,?_⟩
      rintro j ⟨a,ha⟩
      by_contra hji
      let b := a.symm.trans e
      have h : ∀ x y, (out.get j).Adj x y ↔ (out.get i).Adj (b x) (b y) := by
        intro x y
        simpa only [a.apply_symm_apply,b,Equiv.trans_apply] using
          ((ha (a.symm x) (a.symm y)).symm.trans (he _ _))
      obtain ⟨x,y,hxy⟩ := hu j i hji (hb _ _ ⟨b,h⟩) b
      exact hxy (h x y)
