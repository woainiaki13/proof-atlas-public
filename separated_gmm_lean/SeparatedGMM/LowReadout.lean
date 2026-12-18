import SeparatedGMM.LowSample
import SeparatedGMM.AffineReadout
import Mathlib.Data.List.NodupEquivFin

/-! A fixed-size, observable array of low-dimensional centers. Each selected
node is encoded by its sorted list of sample indices; merge-sort puts the nodes
in lexicographic order. Out-of-range slots use the empty node. -/
noncomputable section
open MeasureTheory Set
namespace SeparatedGMM.LowReadout
open LowInitializer AffineSampling
variable {k d m : ℕ}

private def ranked (U V : Finset (Fin m)) := U.sort (·≤·) ≤ V.sort (·≤·)
private instance : DecidableRel (ranked (m:=m)) :=
  fun U V => inferInstanceAs (Decidable (U.sort (·≤·) ≤ V.sort (·≤·)))
private instance : IsTrans (Finset (Fin m)) ranked := ⟨fun _ _ _ => le_trans⟩
private instance : IsTotal (Finset (Fin m)) ranked := ⟨fun U V => le_total (U.sort (·≤·)) (V.sort (·≤·))⟩
private instance : IsAntisymm (Finset (Fin m)) ranked := ⟨fun U V uv vu => by
  have eq := le_antisymm (show U.sort (·≤·) ≤ V.sort (·≤·) from uv) vu
  ext i
  rw [←Finset.mem_sort (·≤·),eq,Finset.mem_sort]⟩

def sorted (nodes : Finset (Finset (Fin m))) : List (Finset (Fin m)) :=
  nodes.sort ranked

theorem sortedMem (nodes : Finset (Finset (Fin m))) (U : Finset (Fin m)) :
    U∈sorted nodes ↔ U∈nodes := Finset.mem_sort ranked

theorem sortedNodup (nodes : Finset (Finset (Fin m))) : (sorted nodes).Nodup := Finset.sort_nodup ranked nodes

def groupAt (s : ℕ) (X : Fin m → Vec d) (j : ℕ) : Finset (Fin m) :=
  (sorted (selected X s))[j]?.getD ∅

def centers (k s : ℕ) (X : Fin m → Point d) (j : Fin k) : Point d :=
  WithLp.ofLp (PhaseRecovery.groupMean (fun n => vec (X n)) (groupAt s (fun n => vec (X n)) j.val))

theorem centersMeasurable (k s m d : ℕ) : Measurable (centers (m:=m) (d:=d) k s) := by
  classical
  let X (t : Fin m → Point d) := fun i => vec (t i)
  have mx : Measurable X := measurable_pi_lambda _ (fun i => (mvec d).comp (measurable_pi_apply i))
  apply measurable_pi_lambda; intro j
  apply (PiLp.continuous_ofLp 2 _).measurable.comp
  have measU (U : Finset (Fin m)) : MeasurableSet {t | groupAt s (X t) j.val=U} := by
    change MeasurableSet (X ⁻¹' {Y | groupAt s Y j.val=U})
    apply mx
    apply LowInitializer.ofSignature
    intro Y Z eq h
    simpa only [groupAt,←LowInitializer.selectedCongr s Y Z eq] using h
  have measMean (U : Finset (Fin m)) : Measurable (fun t : Fin m → Point d => PhaseRecovery.groupMean (X t) U) := by
    exact measurable_const.smul (Finset.measurable_sum _ fun i _ => (mvec d).comp (measurable_pi_apply i))
  have sum : Measurable (fun t : Fin m → Point d => ∑ U : Finset (Fin m),
      if groupAt s (X t) j.val=U then PhaseRecovery.groupMean (X t) U else 0) :=
    Finset.measurable_sum Finset.univ (fun U _ => (measMean U).ite (measU U) measurable_const)
  simpa only [Finset.sum_ite_eq,Finset.mem_univ,if_true] using sum

def matched (θ : Parameters k d) (a : ℝ) (c : Fin k → Point d) : Prop :=
  ∃ τ : Equiv.Perm (Fin k), ∀ i, Parameters.dist₂ (θ.center i) (c (τ i)) ≤ a*(θ.scale i:ℝ)

theorem ofSuccess (θ : Parameters k d) (s : ℕ) (a : ℝ) (t : Fin m → Point d)
    (h : LowInitializer.Success θ s a (fun j => vec (t j))) : matched θ a (centers k s t) := by
  classical
  let X := fun j => vec (t j)
  let nodes := selected X s
  let L := sorted nodes
  obtain ⟨f,hf⟩ := LowInitializer.successMatching θ s a X h
  let positions : Fin L.length ≃ nodes :=
    ((sortedNodup nodes).getEquiv L).trans (Equiv.subtypeEquivRight (fun U => sortedMem nodes U))
  let perm0 := f.trans positions.symm
  have len : k=L.length := by simpa only [Fintype.card_fin] using Fintype.card_congr perm0
  let perm := perm0.trans (finCongr len.symm)
  refine ⟨perm,fun i => ?_⟩
  have same : L.get (perm0 i) = (f i).val := by
    have e := congrArg Subtype.val (positions.apply_symm_apply (f i))
    exact e
  have id : groupAt s X (perm i).val = (f i).val := by
    change L[(perm0 i).val]?.getD ∅ = _
    rw [List.getElem?_eq_getElem (perm0 i).isLt]
    exact same
  have close := hf i
  change dist (PhaseRecovery.groupMean X (f i).val) (vec (θ.center i)) ≤ _ at close
  change Parameters.dist₂ (θ.center i) (WithLp.ofLp (PhaseRecovery.groupMean X (groupAt s X _))) ≤ _
  rw [id,AffineFit.dist_eq]
  simpa only [dist_eq_norm_sub,norm_sub_rev (PhaseRecovery.groupMean _ _)] using close

theorem matchedMeasurable (θ : Parameters k d) (a : ℝ) : MeasurableSet {c | matched θ a c} := by
  unfold matched
  rw [setOf_exists]
  apply MeasurableSet.iUnion; intro f
  rw [setOf_forall]
  exact MeasurableSet.iInter (fun i => measurableSet_le (by unfold Parameters.dist₂; fun_prop) measurable_const)

/-- A matched projected panel lifts to a fixed array of ambient centers, with
the error measured in each component's original standard deviation. -/
theorem liftMatched {q : ℕ} (P : AffineFit.Plane d q) (θ : Parameters k d) (hk : 0<k)
    (orth : (Matrix.of P.2)*(Matrix.of P.2).transpose=1)
    (ok : AffineFit.quality P θ (θ.scale (AffineFit.leastIndex θ hk)))
    (c : Fin k → Point q) (low : matched (AffineFit.projectedParameters P.2 P.1 θ) (1/16) c) :
    matched θ (1/10) (fun i => AffineFit.liftCenter P (c i)) := by
  obtain ⟨π,hπ⟩ := low
  refine ⟨π,fun i => ?_⟩
  have h := AffineFit.liftDistance P orth (θ.center i) (c (π i))
  have m := hπ i
  change Parameters.dist₂ (AffineFit.project P.2 P.1 (θ.center i)) (c (π i)) ≤ (1/16:ℝ)*(θ.scale i:ℝ) at m
  linarith [ok i,(show (θ.scale (AffineFit.leastIndex θ hk):ℝ)≤θ.scale i from AffineFit.leastIndex_spec θ hk i),
    (θ.scale i).coe_nonneg]

end SeparatedGMM.LowReadout
