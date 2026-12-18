import SeparatedGMM.SeededPhysical
import SeparatedGMM.LowReadout

/-! Fixed-size observable readout of the final graph from the saved bands. -/
noncomputable section
open MeasureTheory Set
namespace SeparatedGMM.HighReadout
open PhaseRecovery
open AffineSampling (vec)
variable {k d : ℕ}

def graph {H : ℕ} (x : Fin H → Estimate (Vec d)) (D : ℝ) : SimpleGraph (Fin H) where
  Adj i j := i≠j ∧ near D (x i) (x j)
  symm := by intro i j h; exact ⟨h.1.symm,by simpa [near,dist_comm,max_comm] using h.2⟩
  loopless := by intro i h; exact h.1 rfl

private def indexWith {H : ℕ} (G : SimpleGraph (Fin H)) [DecidableRel G.Adj] (j : ℕ) : ℕ :=
  if h : j<(keys G 1).card then ((keys G 1).orderIsoOfFin rfl ⟨j,h⟩).val.val else H

private def keyIndex {H : ℕ} (G : SimpleGraph (Fin H)) := @indexWith H G (Classical.decRel G.Adj)

def centers (k : ℕ) (l : List (Estimate (Vec d))) (D : ℝ) (i : Fin k) : Point d :=
  WithLp.ofLp (SavedRecords.cell l (keyIndex (graph (fun j : Fin l.length => SavedRecords.cell l j.val) D) i.val)).center

private theorem atIndex {H : ℕ} (G : SimpleGraph (Fin H)) [dr : DecidableRel G.Adj]
    (i : Fin (keys G 1).card) : keyIndex G i.val = (((keys G 1).orderIsoOfFin rfl i).val:ℕ) := by
  unfold keyIndex
  rw [Subsingleton.elim (Classical.decRel G.Adj) dr]
  exact dif_pos i.isLt

private theorem geteq (l : List (Estimate (Vec d))) (i : Fin l.length) :
    SavedRecords.cell l i.val = l.get i := by
  simp [SavedRecords.cell]

private theorem graphEq (l : List (Estimate (Vec d))) (D : ℝ) :
    graph (fun j : Fin l.length => SavedRecords.cell l j.val) D=mergeGraph l D := by
  ext i j
  change _ ∧ near D (SavedRecords.cell l i.val) (SavedRecords.cell l j.val) ↔ _
  rw [geteq l i,geteq l j]; rfl

theorem ofFits (P : Parameters k d) (l : List (Estimate (Vec d))) {D a e : ℝ}
    (h : ∃ τ : Fin (finalKeys l D).card ≃ Fin k, ∀ j, Fits (fun i => vec (P.center i))
      (fun i => (P.scale i:ℝ)) a e (representatives l D j) (τ j)) : LowReadout.matched P a (centers k l D) := by
  classical
  obtain ⟨τ,hτ⟩ := h
  let K := finalKeys l D
  have count : K.card=k := by simpa only [Fintype.card_fin] using Fintype.card_congr τ
  let perm := τ.symm.trans (finCongr count)
  refine ⟨perm,fun i => ?_⟩
  let j := τ.symm i
  have eq : centers k l D (perm i) = WithLp.ofLp (representatives l D j).center := by
    unfold centers; rw [graphEq]
    change WithLp.ofLp (SavedRecords.cell l (keyIndex (mergeGraph l D) j.val)).center = _
    rw [atIndex (mergeGraph l D) j,geteq]
    rfl
  rw [eq,AffineFit.dist_eq]
  have close := (hτ j).1
  rw [show τ j=i from τ.apply_symm_apply i] at close
  simpa only [dist_eq_norm_sub,norm_sub_rev (representatives _ _ _).center] using close

private theorem keyM {Ω : Type*} [MeasurableSpace Ω] {H : ℕ}
    (c : Ω → Fin H → Estimate (Vec d)) (D : ℝ) (mc : ∀ i, Measurable (fun w => (c w i).center))
    (ms : ∀ i, Measurable (fun w => (c w i).scale)) (j : ℕ) :
    Measurable (fun w => keyIndex (graph (c w) D) j) := by
  classical
  letI : MeasurableSpace (SimpleGraph (Fin H)) := ⊤
  letI : MeasurableSingletonClass (SimpleGraph (Fin H)) := ⟨fun _ => trivial⟩
  let P := fun w => Panel.mk (fun i => (c w i).center) (graph (c w) D) (Classical.decRel _)
  have adj (i j : Fin H) : MeasurableSet {w | (P w).graph.Adj i j} := by
    by_cases h : i=j
    · subst j; simp
    · exact (measurableSet_le ((mc i).dist (mc j)) ((measurable_const (a:=D)).mul ((ms i).max (ms j)))).congr (by
        ext; simp [P,graph,near,h])
  exact (measurable_of_countable (fun G : SimpleGraph (Fin H) => keyIndex G j)).comp (SavedRecords.graph P adj)

theorem measurableCenters {Ω : Type*} [MeasurableSpace Ω] (l : Ω → List (Estimate (Vec d)))
    (ml : SavedRecords.Borel l) (k : ℕ) (D : ℝ) : Measurable (fun w => centers k (l w) D) := by
  apply measurable_pi_lambda; intro j
  apply (PiLp.continuous_ofLp 2 _).measurable.comp
  let index := fun w => keyIndex (graph (fun i : Fin (l w).length => SavedRecords.cell (l w) i.val) D) j.val
  have mi : Measurable index := by
    apply RecursiveTraining.glue (fun w => (l w).length) (SavedRecords.length ml); intro H
    let chart := {w // (l w).length=H}
    let c := fun w : chart => fun i : Fin H => SavedRecords.cell (l w.val) i.val
    have m := keyM c D (fun i => (SavedRecords.center ml i.val).comp measurable_subtype_coe)
      (fun i => (SavedRecords.scale ml i.val).comp measurable_subtype_coe) j.val
    convert m using 1
    funext w
    dsimp [c,index]
    cases w with | mk x eq =>
      dsimp at eq ⊢
      subst H; rfl
  apply RecursiveTraining.glue index mi; intro n
  have e (w : {w // index w=n}) : index w.val=n := w.property
  change Measurable (fun w : {w // index w=n} => (SavedRecords.cell (l w.val) (index w.val)).center)
  simp only [e]; exact (SavedRecords.center ml n).comp measurable_subtype_coe

end SeparatedGMM.HighReadout
