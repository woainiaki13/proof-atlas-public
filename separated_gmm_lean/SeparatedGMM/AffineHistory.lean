import SeparatedGMM.AffineFit

/-! A single finite input history supplies both the independent covariance batch
and the simulated normals for the width-k affine fit. -/
noncomputable section
open Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix ENNReal
namespace SeparatedGMM.AffineFit

def leastIndex {k d : ℕ} (p : Parameters k d) (hk : 0<k) : Fin k :=
  (Finset.exists_min_image Finset.univ p.scale ⟨⟨0,hk⟩,Finset.mem_univ _⟩).choose

theorem leastIndex_spec {k d : ℕ} (p : Parameters k d) (hk : 0<k) (j : Fin k) :
    p.scale (leastIndex p hk) ≤ p.scale j :=
  (Finset.exists_min_image Finset.univ p.scale
    (show (Finset.univ : Finset (Fin k)).Nonempty from ⟨⟨0,hk⟩,Finset.mem_univ _⟩)).choose_spec.2 j (Finset.mem_univ _)

abbrev seedSize (A k d R : ℕ) := TapeLayout.nObs k (d*k) (GaussianTape.rejectCount k (d*k)) +
  TapeLayout.nBits (d*k) (GaussianTape.rootCount A k R (d*k))

def generated (A k d R : ℕ) (hk : 0<k) (hd : 0<d) (h : History d (seedSize A k d R)) : Seed d k :=
  TapeLayout.blocks k d (TapeLayout.simulate k d R (d*k) A hk hd h)

def partition {d : ℕ} (N S : ℕ) (h : History d (N+S)) : Draws d N × History d S :=
  ((TapeLayout.split N S h.1).1, (TapeLayout.split N S h.1).2,(TapeLayout.split N S h.2).2)

theorem partitionLaw {d k : ℕ} (p : Parameters k d) (N S : ℕ) :
    MeasurePreserving (partition N S) (historyLaw p (N+S)) ((Sampling.tape p.law N).prod (historyLaw p S)) := by
  let O := Sampling.tape p.law
  let B := Sampling.tape fair
  have bit := (measurePreserving_snd (μ:=B N) (ν:=B S)).comp (TapeLayout.splitLaw fair N S)
  exact (measurePreserving_prodAssoc (O N) (O S) (B S)).comp ((TapeLayout.splitLaw p.law N S).prod bit)

def input (A k d s R : ℕ) (hk : 0<k) (hd : 0<d)
    (h : History d (AffineSampling.sampleSize k d s R+seedSize A k d R)) :=
  Prod.map id (generated A k d R hk hd) (partition (AffineSampling.sampleSize k d s R) (seedSize A k d R) h)

theorem generatedMeasurable {k d : ℕ} (A R : ℕ) (p : Parameters k d) (hk : 0<k) (hd : 0<d) :
    Measurable (generated A k d R hk hd) := by
  let q := d*k
  let root := GaussianTape.rootCount A k R q
  let L := GaussianTape.rejectCount k q
  have lay := (TapeLayout.layoutLaw p q L root (Nat.le_add_right ..) (Nat.le_add_left ..)).measurable
  have run := (GaussianTape.outputMeasurable hk (⟨0,hd⟩ : Fin d) R root L q (GaussianTape.eta q)).comp lay
  exact (TapeLayout.blocksLaw (gaussianReal 0 1) k d).measurable.comp run

theorem inputMeasurable {k d : ℕ} (A s R : ℕ) (p : Parameters k d) (hk : 0<k) (hd : 0<d) :
    Measurable (input A k d s R hk hd) :=
  (measurable_id.prodMap (generatedMeasurable A R p hk hd)).comp (partitionLaw p _ _).measurable

/-- A single universal simulation constant works for all mixture parameters. The
real input tape is i.i.d. unmarked mixture samples together with independent fair bits. -/
theorem promisedReference :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ {k d s R C : ℕ} (p : Parameters k d) (hk : 0<k) (hd : 0<d)
      (h : k≤d), 1≤s → 1≤R → p.Promised s R C →
      let N := AffineSampling.sampleSize k d s R
      let S := seedSize A k d R
      let σ : ℝ := p.scale (leastIndex p hk)
      (historyLaw p (N+S)).real (input A k d s R hk hd ⁻¹' failure h s R p σ) ≤ 141/10000 := by
  obtain ⟨A,hA,simulate⟩ := TapeLayout.canonicalNormalTape
  refine ⟨A,hA,?_⟩
  intro k d s R C p hk hd h hs hR hp
  cases k with
  | zero => omega
  | succ n =>
    let k := n+1
    let N := AffineSampling.sampleSize k d s R
    let S := seedSize A k d R
    let raw := historyLaw p S
    let O := Sampling.tape p.law N
    let G := Eigenbasis.sketchLaw (Fin d) (Fin k)
    let σ : ℝ := p.scale (leastIndex p hk)
    let seed := generated A k d R hk hd
    let E := failure (N:=N) h s R p σ
    have me := failureMeasurable (N:=N) h s R p σ
    have ms := generatedMeasurable A R p hk hd
    haveI : IsProbabilityMeasure (raw.map seed) := Measure.isProbabilityMeasure_map ms.aemeasurable
    have sim : SimulatorTransfer.EventBound (raw.map seed) G (ENNReal.ofReal (1/100)) := by
      intro B mB
      let blocks := TapeLayout.blocks k d (X:=ℝ)
      have pb := TapeLayout.blocksLaw (gaussianReal 0 1) k d
      have bound := simulate p hk hd (by omega) hR hp (d*k) (blocks ⁻¹' B) (pb.measurable mB)
      have ideal := congrArg ENNReal.toReal (pb.measure_preimage mB.nullMeasurableSet)
      change (Sampling.tape (gaussianReal 0 1) (d*k)).real (blocks ⁻¹' B) = G.real B at ideal
      rw [ideal] at bound
      change |raw.real (seed ⁻¹' B)-G.real B| ≤ 1/100 at bound
      rw [Measure.map_apply ms mB,←ofReal_measureReal,←ofReal_measureReal (μ:=G),
        ← ENNReal.ofReal_add measureReal_nonneg (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp bound).2] :
        raw.real (seed ⁻¹' B) ≤ G.real B + 1/100)
    have cap := iidFailure h hs hR p (σ:=σ) (p.positive _) (fun j => leastIndex_spec p hk j)
      (fun j => hp.2.1 j (leastIndex p hk)) hp.1
    have tr := (SimulatorTransfer.fixedLeft O (raw.map seed) G sim) E me
    have erase : MeasurePreserving (input A k d s R hk hd) (historyLaw p (N+S)) (O.prod (raw.map seed)) :=
      ((MeasurePreserving.id O).prod (show MeasurePreserving seed raw (raw.map seed) from
        ⟨ms,rfl⟩)).comp (partitionLaw p N S)
    apply (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp
    rw [ofReal_measureReal,erase.measure_preimage me.nullMeasurableSet]
    apply tr.trans
    rw [← ofReal_measureReal,← ENNReal.ofReal_add measureReal_nonneg (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    linarith

end SeparatedGMM.AffineFit
