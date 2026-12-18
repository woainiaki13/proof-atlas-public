import SeparatedGMM.MachineAnnulusComponent
import SeparatedGMM.LowReadout

/-! A laminar node family permits an exact maximality scan at each panel point.
Among passing nodes containing j, greatest cardinality singles out one set even
when the table contains duplicate threshold/root triples. -/
namespace SeparatedGMM.MachineAnnulusMaximal
open LowInitializer
open scoped BigOperators

def Eligible {m E} [PseudoMetricSpace E] (X : Fin m → E) (w : ℕ) (j : Fin m) (U : Finset (Fin m)) :=
  U∈nodes X ∧ passes X w U ∧ j∈U

def Winner {m E} [PseudoMetricSpace E] (X : Fin m → E) (w : ℕ) (j : Fin m) (U : Finset (Fin m)) :=
  Eligible X w j U ∧ ∀ V, Eligible X w j V → V.card≤U.card

theorem winner_iff {m E} [PseudoMetricSpace E] (X : Fin m → E) (w : ℕ) (j : Fin m) (U : Finset (Fin m)) :
    Winner X w j U ↔ U∈selected X w ∧ j∈U := by
  constructor
  · rintro ⟨⟨node,pass,mem⟩,best⟩
    refine ⟨Finset.mem_filter.mpr ⟨node,pass,?_⟩,mem⟩
    intro V nv pv sub
    exact (Finset.eq_of_subset_of_card_le sub (best V ⟨nv,pv,sub mem⟩)).symm
  · rintro ⟨chosen,mem⟩
    obtain ⟨nu,pu,maximal⟩ := Finset.mem_filter.mp chosen
    refine ⟨⟨nu,pu,mem⟩,?_⟩
    rintro V ⟨nv,pv,jv⟩
    rcases laminar X nu nv mem jv with sub|sub
    · rw [maximal V nv pv sub]
    · exact Finset.card_le_card sub

theorem uniqueWinner {m E} [PseudoMetricSpace E] {X : Fin m → E} {w : ℕ} {j : Fin m} {U V : Finset (Fin m)}
    (u : Winner X w j U) (v : Winner X w j V) : U=V := by
  rcases laminar X u.1.1 v.1.1 u.1.2.2 v.1.2.2 with sub|sub
  · exact Finset.eq_of_subset_of_card_le sub (u.2 _ v.1)
  · exact (Finset.eq_of_subset_of_card_le sub (v.2 _ u.1)).symm

theorem nonemptyNode {m E} [PseudoMetricSpace E] (X : Fin m → E) {U : Finset (Fin m)} (h : U∈nodes X) :
    U.Nonempty := by
  obtain ⟨a,b,x,rfl⟩ := (memNodes X _).mp h
  exact ⟨x,PhaseRecovery.component_self _ _⟩

theorem selectedDisjoint {m E} [PseudoMetricSpace E] {X : Fin m → E} {w : ℕ} {U V : Finset (Fin m)}
    (u : U∈selected X w) (v : V∈selected X w) (ne : U≠V) : Disjoint U V := by
  apply Finset.disjoint_left.mpr
  intro j ju jv
  exact ne (uniqueWinner ((winner_iff _ _ _ _).mpr ⟨u,ju⟩) ((winner_iff _ _ _ _).mpr ⟨v,jv⟩))

/-- A maximal node has a unique emitting index. -/
theorem firstIndex {m E} [PseudoMetricSpace E] (X : Fin m → E) (w : ℕ) (U : Finset (Fin m)) :
    (∃! j, Winner X w j U ∧ ∀ i∈U, j ≤ i) ↔ U∈selected X w := by
  constructor
  · rintro ⟨j,⟨h,_⟩,_⟩; exact ((winner_iff _ _ _ _).mp h).1
  · intro h
    have ne := nonemptyNode X (Finset.mem_filter.mp h).1
    let j := U.min' ne
    have jmem : j∈U := U.min'_mem ne
    refine ⟨j,⟨(winner_iff _ _ _ _).mpr ⟨h,jmem⟩,fun i hi=>U.min'_le i hi⟩,?_⟩
    rintro i ⟨iw,first⟩
    exact le_antisymm (first j jmem) (U.min'_le i iw.1.2.2)

noncomputable def score {m E} [PseudoMetricSpace E] (X : Fin m → E) (w : ℕ) (j : Fin m) (U : Finset (Fin m)) : ℝ :=
  MachineAnnulusWitness.mask U j*(if passes X w U then 1 else 0)*(U.card:ℝ)

theorem score_pos {m E} [PseudoMetricSpace E] (X : Fin m → E) (w : ℕ) (j : Fin m) (U : Finset (Fin m)) :
    0<score X w j U ↔ passes X w U ∧ j∈U := by
  by_cases p : passes X w U <;> by_cases hm : j∈U <;> simp [score,MachineAnnulusWitness.mask,p,hm]
  exact ⟨j,hm⟩

theorem score_eq {m E} [PseudoMetricSpace E] {X : Fin m → E} {w : ℕ} {j : Fin m} {U : Finset (Fin m)}
    (h : Eligible X w j U) : score X w j U=U.card := by simp [score,MachineAnnulusWitness.mask,h.2.1,h.2.2]

theorem bestSelected {m N E} [PseudoMetricSpace E] (X : Fin m → E) (w : ℕ) (j : Fin m)
    (table : Fin N → Finset (Fin m)) (coverage : ∀ U, U∈nodes X ↔ ∃ i,table i=U)
    (i : Fin N) (pos : 0<score X w j (table i)) (maximal : ∀ v, score X w j (table v)≤score X w j (table i)) :
    table i∈selected X w ∧ j∈table i := by
  have active := (score_pos _ _ _ _).mp pos
  have e : Eligible X w j (table i) := ⟨(coverage _).mpr ⟨i,rfl⟩,active⟩
  apply (winner_iff X w j _).mp
  refine ⟨e,?_⟩
  intro V hv; obtain ⟨v,rfl⟩ := (coverage V).mp hv.1
  have bound := maximal v
  rw [score_eq hv,score_eq e] at bound
  exact_mod_cast bound

theorem noneSelected {m N E} [PseudoMetricSpace E] (X : Fin m → E) (w : ℕ) (j : Fin m)
    (table : Fin N → Finset (Fin m)) (coverage : ∀ U, U∈nodes X ↔ ∃ i,table i=U)
    (zero : ∀ i,score X w j (table i)≤0) : ¬∃ U∈selected X w, j∈U := by
  rintro ⟨U,sel,ju⟩
  obtain ⟨nu,pu,_⟩ := Finset.mem_filter.mp sel
  obtain ⟨i,rfl⟩ := (coverage _).mp nu
  exact (not_lt_of_ge (zero i)) ((score_pos _ _ _ _).mpr ⟨pu,ju⟩)

end SeparatedGMM.MachineAnnulusMaximal
