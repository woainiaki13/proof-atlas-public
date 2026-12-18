import SeparatedGMM.EMRecovery
import SeparatedGMM.BasinHistory

/-! The physical §8 pilot and §9 refinement on consecutive segments of one original
finite history. A coarse procedure supplies the affine plane and its lifted centers. -/
noncomputable section
open MeasureTheory Set Matrix
namespace SeparatedGMM.EMAssembly
open EMRecovery BasinInitialization PhysicalPopulation
variable {k d p h s R sep t : ℕ}

abbrev prefixSize (h k s p : ℕ) := h+pilotSize k s p
abbrev totalSize (h k d s R p t : ℕ) :=
  prefixSize h k s p + iterations d t * samples d k s R t

def pilot (hk : 0<k) (hs : 0<s)
    (plane : History d h → AffineFit.Plane d p) (coarse : History d h → Fin k → Point d)
    (z : History d h × (Fin (pilotSize k s p) → Point d)) :=
  estimate (Matrix.of (plane z.1).2) (plane z.1).1 hk (pilotPositive hk hs) (coarse z.1) z.2

def saved (hk : 0<k) (hs : 0<s)
    (plane : History d h → AffineFit.Plane d p) (coarse : History d h → Fin k → Point d)
    (x : History d (prefixSize h k s p)) :=
  pilot hk hs plane coarse (AffineFit.pastAndFresh d h (pilotSize k s p) x)

theorem pilot_borel (hk : 0<k) (hs : 0<s)
    (plane : History d h → AffineFit.Plane d p) (coarse : History d h → Fin k → Point d)
    (mplane : Measurable plane) (mc : Measurable coarse) : BorelParameters (pilot hk hs plane coarse) :=
  measurableEstimate _ _ _ _ _ Prod.snd
    (fun i j => (measurable_pi_apply j).comp ((measurable_pi_apply i).comp ((measurable_snd.comp mplane).comp measurable_fst)))
    ((measurable_fst.comp mplane).comp measurable_fst) (fun i => ((measurable_pi_apply i).comp mc).comp measurable_fst) measurable_snd

theorem saved_borel (P : Parameters k d) (hk : 0<k) (hs : 0<s)
    (plane : History d h → AffineFit.Plane d p) (coarse : History d h → Fin k → Point d)
    (mplane : Measurable plane) (mc : Measurable coarse) : BorelParameters (saved hk hs plane coarse) := by
  have m := pilot_borel hk hs plane coarse mplane mc
  have read := (AffineFit.pastAndFreshLaw P h (pilotSize k s p)).measurable
  exact ⟨fun i => (m.weight i).comp read,fun i => (m.center i).comp read,fun i => (m.scale i).comp read⟩

def fittedFromCoarse (hk : 0<k) (hs : 0<s) (hn : 0<samples d k s R t)
    (plane : History d h → AffineFit.Plane d p) (coarse : History d h → Fin k → Point d)
    (x : History d (totalSize h k d s R p t)) : Parameters k d :=
  let parts := physicalTape d k s R t (prefixSize h k s p) x
  fitted d k s R t hk hn (saved hk hs plane coarse parts.1) parts.2

theorem fitted_borel (P : Parameters k d) (hk : 0<k) (hs : 0<s) (hn : 0<samples d k s R t)
    (plane : History d h → AffineFit.Plane d p) (coarse : History d h → Fin k → Point d)
    (mplane : Measurable plane) (mc : Measurable coarse) :
    BorelParameters (fittedFromCoarse hk hs hn plane coarse) := by
  let split := physicalTape d k s R t (prefixSize h k s p)
  have m := saved_borel P hk hs plane coarse mplane mc
  have ms := (physicalTapeLaw P s R t (prefixSize h k s p)).measurable
  exact EMIteration.run_borel hk hn _ _ _ ⟨fun i => (m.weight i).comp ms.fst,
    fun i => (m.center i).comp ms.fst,fun i => (m.scale i).comp ms.fst⟩ _ ms.snd

/-- Joint coarse-to-final learning on one flat history. The good prefix supplies only
the coarse plane and centers, and no property of the pilot or EM samples is assumed. -/
theorem from_coarse_history (P : Parameters k d) (hk : 3≤k) (ks : k≤s) (pk : p≤k)
    (hd : 1≤d) (hR : 1≤R) (ht : 1≤t) (hc : separationConstant≤sep) (h32 : 32≤sep)
    (hp : P.Promised s R sep)
    (plane : History d h → AffineFit.Plane d p) (coarse : History d h → Fin k → Point d)
    (mplane : Measurable plane) (mc : Measurable coarse) (G : Set (History d h)) (mg : MeasurableSet G)
    {δ : ℝ} (prior : (historyLaw P h).real Gᶜ≤δ)
    (orth : ∀ w∈G, (Matrix.of (plane w).2)*(Matrix.of (plane w).2)ᵀ=1)
    (rough : ∀ w∈G, ∃ τ,BasinNearest.Rough P (coarse w) τ)
    (res : ∀ w∈G, ∀ i,AffineFit.error (plane w).2 (plane w).1 (P.center i)≤(P.scale i:ℝ)/100) :
    let hn := (budget_pos (R:=R) hd (by omega : 0<k) (by omega : 0<s) ht).2.1
    let Y := fittedFromCoarse (by omega : 0<k) (by omega : 0<s) hn plane coarse
    (historyLaw P (totalSize h k d s R p t)).real {x | ¬P.Accurate (Y x) t} ≤ δ+3/100 := by
  intro hn Y
  have kp : 0<k := by omega
  have sp : 0<s := by omega
  let raw := historyLaw P (totalSize h k d s R p t)
  let prev := historyLaw P (prefixSize h k s p)
  let q := saved kp sp plane coarse
  let G₁ := {x : History d (prefixSize h k s p) | ∃ τ,Basin P (q x) τ}
  have mQ := saved_borel P kp sp plane coarse mplane mc
  have mg₁ : MeasurableSet G₁ := by
    unfold G₁; rw [setOf_exists]; exact MeasurableSet.iUnion fun τ => measurableBasin P q mQ τ
  have pcost : prev.real G₁ᶜ ≤ δ+1/100 := by
    have bd := afterHistory (historyLaw P h) P plane coarse mplane mc G mg prior hk ks pk hd hR h32 hp orth rough res
    have mp := pilot_borel kp sp plane coarse mplane mc
    have me : MeasurableSet {z | ∃ τ,Basin P (pilot kp sp plane coarse z) τ} := by
      rw [setOf_exists]; exact MeasurableSet.iUnion (fun τ => measurableBasin P _ mp τ)
    have stat := (AffineFit.pastAndFreshLaw P h (pilotSize k s p)).measureReal_preimage me.compl.nullMeasurableSet
    exact stat.trans_le bd
  let split := physicalTape d k s R t (prefixSize h k s p)
  have spl := physicalTapeLaw P s R t (prefixSize h k s p)
  have pull := ((measurePreserving_fst (μ:=prev) (ν:=tapeLaw P s R t)).comp spl).measureReal_preimage mg₁.compl.nullMeasurableSet
  have em := physical_failure P kp hd ks (by omega) hR ht hc hp hn q mQ
  have inc : {x | ¬P.Accurate (Y x) t} ⊆ (fun x => (split x).1) ⁻¹' G₁ᶜ ∪
      split ⁻¹' savedFailure P s R t kp hn q := by
    intro x bad
    by_cases g : (split x).1 ∈ G₁
    · obtain ⟨τ,hit⟩ := g
      exact Or.inr ⟨⟨τ,hit.1⟩,bad⟩
    · exact Or.inl g
  apply (measureReal_mono (μ:=raw) inc).trans ((measureReal_union_le _ _).trans _)
  have left : raw.real ((fun x => (split x).1) ⁻¹' G₁ᶜ) ≤ δ+1/100 := pull.trans_le pcost
  exact (add_le_add left em).trans_eq (by ring)

end SeparatedGMM.EMAssembly
