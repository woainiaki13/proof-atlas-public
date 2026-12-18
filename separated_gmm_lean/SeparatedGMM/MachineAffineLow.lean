import SeparatedGMM.MachineAffineLowCost
import SeparatedGMM.MachineAffineLowHistory
import SeparatedGMM.MachineAnnulusPhysical

/-! Physical low-dimensional center initialization, including affine fitting, the
complete annulus scan, ordered padded means and the lift to the original space. -/
namespace SeparatedGMM.MachineAffineLow
open Machine MachineCompiler MachineAffineThin MachineAffineHistory MachineAffineLowHistory MachineTapeLayout
open MachineAffineLowLayout MachineAffineFresh
open MachineAffinePower (inVec)

def code (A : ℕ) := Stmt.seq (MachineAffineLowPanel.code A) MachineAnnulusPhysical.code
abbrev fuel := MachineAffineLowCost.fuel
abbrev needed (A k d sc R : ℕ) := AffineFit.seedSize A k d R+AffineSampling.sampleSize k d sc R+LowInitializer.sampleCount k (min d k) sc

theorem run {d n} (xs : List Bool) (tape : Tape d n) (s : State) (A : ℕ) (x : Fin 5 → ℕ)
    (hA : 0<A) (hk : 0<x 1) (hd : 0<d) (hs : 0<x 2) (hR : 0<x 3)
    (rd : x 0=d) (regs : ∀ j : Fin 5,s.ints j=x j) (sc : s.samples=0) (bc : s.coins=0)
    (cap : needed A (x 1) d (x 2) (x 3)≤n) :
    let N := AffineSampling.sampleSize (x 1) d (x 2) (x 3)
    let S := AffineFit.seedSize A (x 1) d (x 3)
    let p := min d (x 1)
    let M := LowInitializer.sampleCount (x 1) p (x 2)
    let start := MachineAffineReference.consumed A (x 1) d (x 2) (x 3)
    let L := numbers d (x 1) N M p
    let observed := canonical (x 1) N S M cap (history tape)
    let P := AffineFit.reference A (x 1) d (x 2) (x 3) hk hd (reordered N S (by unfold needed at cap; omega) (history tape))
    ∃ t c, Executes xs tape (code A) s t c ∧ c≤fuel A x ∧
      (∀ i : Fin (x 1),inVec t (L.result+i.val*d) (LowReadout.read A (x 1) d (x 2) (x 3) hk hd observed i)) ∧
      ReferenceOut (k:=x 1) t N P ∧ Book t L ∧ Stored t d (x 1) N M p ∧
      (∀ j : Fin 5,t.ints j=x j) ∧ t.samples=start+M ∧ t.coins=start ∧ t.outputRev=s.outputRev ∧ t.inputPos=s.inputPos := by
  intro N S p M start L observed P
  change S+N+M≤n at cap
  have refCap : S+N≤n := by omega
  have batchCap : start+M≤n := by change (if d≤x 1 then 0 else S+N)+M≤n; split <;> omega
  let X := MachineAffineBatch.rows tape start M batchCap
  obtain ⟨u,c₁,h₁,f₁,panel,store,ui,us,uc,uo,up⟩ := MachineAffineLowPanel.run xs tape s A x hA hk hd hs hR rd regs sc bc refCap batchCap
  have pos : 0<M := by dsimp [M,LowInitializer.sampleCount,LowInitializer.threshold]; positivity
  obtain ⟨t,c₂,h₂,f₂,outs,exactP,ti,st,book,ports⟩ := MachineAnnulusPhysical.runFrame xs tape u x N rd ui
    (Nat.min_le_right ..) pos P X panel store
  have lim := f₂.trans (MachineAffineLowCost.bounds x d rd)
  have match_ := readEq A (x 2) (x 3) hk hd (history tape) cap
  refine ⟨t,_,h₁.seq h₂,Nat.add_le_add f₁ lim,?_,exactP,book,ports,ti,st.samples.trans us,st.coins.trans uc,
    st.output.trans uo,st.inputPos.trans up⟩
  intro i
  change inVec t _ (LowReadout.read _ _ _ _ _ _ _ (canonical _ _ _ _ cap (history tape)) i)
  rw [match_]; exact outs i

theorem fuelPolynomial (A : ℕ) : ∃ B a : ℕ, ∀ T (x : Fin 5 → ℕ), 1≤T → (∀ i,x i≤T) → fuel A x≤B*T^a :=
  MachineAffineLowCost.polynomial A

/-- Pointwise equality of the actual finite machine with the observable mathematical
reader transfers its original-space statistical guarantee to the stored centers. -/
theorem success : ∃ A : ℕ, 1≤A ∧ ∀ {d n} (x : Fin 5 → ℕ) (θ : Parameters (x 1) d)
    (_hk : 0<x 1) (_hd : 0<d) (_rd : x 0=d), 2≤x 2 → x 1≤x 2 → 1≤x 3 →
    ∀ D : ℝ, 0≤D → ((min d (x 1):ℕ):ℝ)≤D*Real.log ((x 2:ℝ)*(x 3:ℝ)) →
    θ.Promised (x 2) (x 3) (LowReadout.separationConstant D+1) → needed A (x 1) d (x 2) (x 3)≤n →
    ∀ (xs : List Bool) (s : State), (∀ i : Fin 5,s.ints i=x i) → s.samples=0 → s.coins=0 →
    let N := AffineSampling.sampleSize (x 1) d (x 2) (x 3)
    let p := min d (x 1)
    let M := LowInitializer.sampleCount (x 1) p (x 2)
    let L := numbers d (x 1) N M p
    (historyLaw θ n).real {h | ¬∃ t c, Executes xs ⟨h.1,h.2⟩ (code A) s t c ∧ c≤fuel A x ∧
      LowReadout.matched θ (1/10) (fun i j=>t.reals (L.result+i.val*d+j.val))} ≤ 161/10000 := by
  obtain ⟨A,hA,spec⟩ := LowReadout.lowCenters
  refine ⟨A,hA,?_⟩
  intro d n x θ hk hd rd hs ks hR D hD dim hp cap xs s regs sc bc N p M L
  let S := AffineFit.seedSize A (x 1) d (x 3)
  let bad := {h | ¬LowReadout.matched θ (1/10) (LowReadout.read A (x 1) d (x 2) (x 3) hk hd h)}
  have measure := (canonicalLaw θ N S M cap).measure_preimage_le bad
  have bound := ENNReal.toReal_mono (MeasureTheory.measure_ne_top (historyLaw θ (N+S+M)) bad) measure
  refine (MeasureTheory.measureReal_mono (μ:=historyLaw θ n) (s₂:=canonical (x 1) N S M cap ⁻¹' bad) ?_).trans
    (bound.trans (spec θ hk hd hs ks hR D hD dim hp))
  intro h noWitness good
  obtain ⟨t,c,ex,lim,out,_⟩ := run xs ⟨h.1,h.2⟩ s A x hA hk hd (by omega) hR rd regs sc bc cap
  have eq : (fun i j=>t.reals (L.result+i.val*d+j.val))=LowReadout.read A (x 1) d (x 2) (x 3) hk hd (canonical (x 1) N S M cap h) :=
    funext fun i=>funext (out i)
  exact noWitness ⟨t,c,ex,lim,by rwa [eq]⟩
end SeparatedGMM.MachineAffineLow
