import SeparatedGMM.FreshBatches
import SeparatedGMM.GaussianTape

/-! Reindex the observations and fair bits of one canonical machine history
into the fixed blocks used by the joint Gaussian simulator. -/
noncomputable section
open MeasureTheory
namespace SeparatedGMM.TapeLayout

variable {X : Type*} [MeasurableSpace X]
def split (a b : ℕ) (x : Fin (a+b) → X) :=
  (fun i => x (Fin.castAdd b i), fun j => x (Fin.natAdd a j))

theorem splitLaw (μ : Measure X) [IsProbabilityMeasure μ] (a b : ℕ) :
    MeasurePreserving (split a b) (Sampling.tape μ (a+b))
      ((Sampling.tape μ a).prod (Sampling.tape μ b)) := by
  let e : Fin a ⊕ Fin b ≃ Fin (a+b) := finSumFinEquiv
  exact (measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => μ)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin (a+b) => μ) e).symm

def reshape (a b : ℕ) (h : a = b) (x : Fin a → X) (i : Fin b) := x (Fin.cast h.symm i)

theorem reshapeLaw (μ : Measure X) [IsProbabilityMeasure μ] {a b : ℕ} (h : a = b) :
    MeasurePreserving (reshape a b h) (Sampling.tape μ a) (Sampling.tape μ b) := by
  subst b; exact MeasurePreserving.id _

/-- Split into q consecutive blocks, each of width m, preserving their order. -/
def blocks (m : ℕ) : (q : ℕ) → (Fin (q*m) → X) → (Fin q → Fin m → X)
  | 0 => fun _ i => Fin.elim0 i
  | q+1 => fun x =>
    let y := split (q*m) m (reshape _ _ (Nat.succ_mul q m) x)
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q+1) => Fin m → X) (Fin.last q)).symm
      (y.2,blocks m q y.1)

theorem blocksLaw (μ : Measure X) [IsProbabilityMeasure μ] (m q : ℕ) :
    MeasurePreserving (blocks (X:=X) m q) (Sampling.tape μ (q*m))
      (Sampling.tape (Sampling.tape μ m) q) := by
  induction q with
  | zero =>
    have m0 : Measurable (blocks (X:=X) m 0) := measurable_pi_lambda _ (fun i => Fin.elim0 i)
    refine ⟨m0,?_⟩
    haveI := Measure.isProbabilityMeasure_map (μ:=Sampling.tape μ (0*m)) m0.aemeasurable
    ext S _
    rcases Set.eq_empty_or_nonempty S with hs | ⟨y,hy⟩
    · simp [hs]
    · have hs : S = Set.univ := Set.eq_univ_of_forall (fun z => (Subsingleton.elim y z) ▸ hy)
      simp [hs]
  | succ q ih =>
    let tr := (splitLaw μ (q*m) m).comp (reshapeLaw μ (Nat.succ_mul q m))
    let swap := Measure.measurePreserving_swap (μ:=Sampling.tape μ (q*m)) (ν:=Sampling.tape μ m)
    let put := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (q+1) => Sampling.tape μ m) (Fin.last q)).symm
    exact put.comp (((MeasurePreserving.id _).prod ih).comp (swap.comp tr))

abbrev nObs (k q L : ℕ) := (34000*k + 34000*k) + q*(L+L)
abbrev nBits (q root : ℕ) := q*root^2

/-- Read only the two needed prefixes of the machine tape. -/
def layout {d n : ℕ} (k q L root : ℕ) (ho : nObs k q L ≤ n) (hb : nBits q root ≤ n)
    (h : History d n) :=
  let y := split (34000*k+34000*k) (q*(L+L)) (FreshBatches.pastTape ho h.1)
  (y.1,fun i : Fin q => (blocks (root^2) q (FreshBatches.pastTape hb h.2) i, blocks (L+L) q y.2 i))

theorem layoutLaw {k d n : ℕ} (p : Parameters k d) (q L root : ℕ)
    (ho : nObs k q L ≤ n) (hb : nBits q root ≤ n) :
    MeasurePreserving (layout k q L root ho hb) (historyLaw p n)
      ((Sampling.tape p.law (34000*k+34000*k)).prod
        (Sampling.tape ((Sampling.tape fair (root^2)).prod (Sampling.tape p.law (L+L))) q)) := by
  let μ := Sampling.tape p.law (34000*k+34000*k)
  let ζ := Sampling.tape (Sampling.tape p.law (L+L)) q
  let β := Sampling.tape (Sampling.tape fair (root^2)) q
  have obs := ((MeasurePreserving.id μ).prod (blocksLaw p.law (L+L) q)).comp
    ((splitLaw p.law (34000*k+34000*k) (q*(L+L))).comp (FreshBatches.prefixLaw p.law ho))
  have bits := (blocksLaw fair (root^2) q).comp (FreshBatches.prefixLaw fair hb)
  have assoc := measurePreserving_prodAssoc μ ζ β
  have swap := Measure.measurePreserving_swap (μ:=ζ) (ν:=β)
  have join := (measurePreserving_arrowProdEquivProdArrow (Fin (root^2) → Bool) (Fin (L+L) → Point d)
    (Fin q) (fun _ => Sampling.tape fair (root^2)) (fun _ => Sampling.tape p.law (L+L))).symm
  exact ((MeasurePreserving.id μ).prod (join.comp swap)).comp (assoc.comp (obs.prod bits))

open GaussianTape ProbabilityTheory
open scoped ENNReal

/-- One source history with enough slots for both resources. Extra coordinates
of its two streams are ignored. No mixture parameters occur in this reader. -/
def simulate (k d R Q A : ℕ) (hk : 0 < k) (hd : 0 < d) :=
  let root := rootCount A k R Q
  let L := rejectCount k Q
  let n := nObs k Q L + nBits Q root
  fun h : History d n =>
    GaussianTape.output hk ⟨0,hd⟩ R root L Q (eta Q)
      (layout k Q L root (Nat.le_add_right ..) (Nat.le_add_left ..) h)

/-- On the exact input history of the card, the public simulator has absolute
error at most 1/100 on *every* Borel event involving all Q coordinates. -/
theorem canonicalNormalTape :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ {k d s R C : ℕ} (p : Parameters k d) (hk : 0 < k)
      (hd : 0 < d), 0 < s → 1 ≤ R → p.Promised s R C → ∀ Q,
      let n := nObs k Q (rejectCount k Q) + nBits Q (rootCount A k R Q)
      ∀ S : Set (Fin Q → ℝ), MeasurableSet S →
        |(historyLaw p n).real (simulate k d R Q A hk hd ⁻¹' S) -
          (Sampling.tape (gaussianReal 0 1) Q).real S| ≤ 1/100 := by
  obtain ⟨A,ha,guarantee⟩ := GaussianTape.promisedTape
  refine ⟨A,ha,?_⟩
  intro k d s R C p hk hd hs hR promised Q n S mS
  let root := rootCount A k R Q
  let L := rejectCount k Q
  let j : Fin d := ⟨0,hd⟩
  have m := GaussianTape.outputMeasurable hk j R root L Q (eta Q)
  have mp := layoutLaw p Q L root (Nat.le_add_right ..) (Nat.le_add_left ..)
  have out : MeasurePreserving (simulate k d R Q A hk hd) (historyLaw p n)
      (GaussianTape.outputLaw p hk j R root L Q (eta Q)) :=
    (show MeasurePreserving (GaussianTape.output hk j R root L Q (eta Q)) _ _ from ⟨m,rfl⟩).comp mp
  have e := congrArg ENNReal.toReal (out.measure_preimage mS.nullMeasurableSet)
  rw [show (historyLaw p n).real (simulate k d R Q A hk hd ⁻¹' S) = _ from e]
  exact guarantee p hk j Q hs hR promised S mS

end SeparatedGMM.TapeLayout
