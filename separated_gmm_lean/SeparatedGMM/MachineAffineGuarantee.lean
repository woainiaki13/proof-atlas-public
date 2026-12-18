import SeparatedGMM.MachineAffineReference

/-! The branch-independent probability bound for the affine program on the two physical tapes. -/
noncomputable section
namespace SeparatedGMM.MachineAffineReference
open Machine MachineCompiler MeasureTheory MachineAffineThin MachineAffineHistory MachineAffineSchedule MachineAffineSpatial

def plane (d k N : ℕ) (t : State) : AffineFit.Plane d (min d k) :=
  (fun j => t.reals (means d k N+j),fun i j => t.reals (basis d k N+i.val*d+j))

theorem planeEq {d k N} {t : State} {P : AffineFit.Plane d (min d k)} (h : ReferenceOut (k:=k) t N P) :
    plane d k N t=P := Prod.ext (funext h.origin) (funext fun i=>funext (h.basis_ i))

/-- A single public choice of the sketch constant suffices for all physical tapes and input sizes.
Failure means there is no within-budget execution whose stored plane fits every population center. -/
theorem success : ∃ A : ℕ, 1≤A ∧ ∀ {d n C} (x : Fin 5 → ℕ) (θ : Parameters (x 1) d)
    (hk : 0<x 1) (_hd : 0<d) (_hs : 0<x 2) (_hR : 0<x 3) (_rd : x 0=d),
    θ.Promised (x 2) (x 3) C →
    AffineFit.seedSize A (x 1) d (x 3)+AffineSampling.sampleSize (x 1) d (x 2) (x 3)≤n →
    ∀ (xs : List Bool) (s : State), (∀ j : Fin 5,s.ints j=x j) → s.samples=0 → s.coins=0 →
    (historyLaw θ n).real {h | ¬∃ t c, Executes xs ⟨h.1,h.2⟩ (code A) s t c ∧ c≤fuel A x ∧
      AffineFit.quality (plane d (x 1) (AffineSampling.sampleSize (x 1) d (x 2) (x 3)) t)
        θ (θ.scale (AffineFit.leastIndex θ hk))} ≤ 141/10000 := by
  obtain ⟨A,hA,spec⟩ := AffineFit.referenceSuccess
  refine ⟨A,hA,?_⟩
  intro d n C x θ hk hd hs hR rd hp cap xs s regs sc bc
  let N := AffineSampling.sampleSize (x 1) d (x 2) (x 3)
  let S := AffineFit.seedSize A (x 1) d (x 3)
  let bad := {h | ¬AffineFit.quality (AffineFit.reference A (x 1) d (x 2) (x 3) hk hd h) θ (θ.scale (AffineFit.leastIndex θ hk))}
  have phys := (reorderedLaw θ N S cap).measure_preimage_le bad
  have bound := ENNReal.toReal_mono (measure_ne_top (historyLaw θ (N+S)) bad) phys
  refine (measureReal_mono (μ:=historyLaw θ n) (s₂:=reordered N S cap ⁻¹' bad) ?_).trans (bound.trans (spec θ hk hd hs hR hp))
  intro h noWitness good
  obtain ⟨t,c,ex,hc,output,_⟩ := run xs ⟨h.1,h.2⟩ s A x hA hk hd hs hR rd regs sc bc cap
  exact noWitness ⟨t,c,ex,hc,by rwa [planeEq output]⟩
end SeparatedGMM.MachineAffineReference
