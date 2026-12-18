import SeparatedGMM.PhysicalLayout
import SeparatedGMM.HighReadout
import SeparatedGMM.ScheduledBands

/-! The high branch on two flat raw streams, with no latent labels in its input. -/
noncomputable section
set_option synthInstance.maxSize 1200
open MeasureTheory ProbabilityTheory Set
namespace SeparatedGMM.HighPhysical
open PhysicalLayout
variable {k d r n N T J L : ℕ}

abbrev RawRow (d r : ℕ) := (Point d × Point d) × Point (r+r)
abbrev RawPacket (d r n N T : ℕ) := (Fin n → Fin N → RawRow d r) × (Fin T → Point d)
abbrev RowTape (k d r n N T L : ℕ) := SeededPhysical.Seed k d × (Fin L → RawPacket d r n N T)

def row (d r : ℕ) : Layout d (RawRow d r) := pair (pair (draw d) (draw d)) (normals d (r+r))
def packet (d r n N T : ℕ) : Layout d (RawPacket d r n N T) := pair (array n (array N (row d r))) (draws d T)
def layout (k d r n N T L : ℕ) : Layout d (RowTape k d r n N T L) :=
  pair (pair (draws d (3400*k+3400*k)) (normals d (d*d))) (array L (packet d r n N T))

def eraseRow (x : PhysicalViews.Row k d r) : RawRow d r := (PhysicalViews.raw x.1,x.2)
def erase (t : SavedExperiment.Packet k d r n N T) : RawPacket d r n N T :=
  (fun i j => eraseRow (t.1 i j),fun i => (t.2 i).2)

def injectRow (hk : 0<k) (x : RawRow d r) : PhysicalViews.Row k d r :=
  (((⟨0,hk⟩,x.1.1),(⟨0,hk⟩,x.1.2)),x.2)
def inject (hk : 0<k) (t : RawPacket d r n N T) : SavedExperiment.Packet k d r n N T :=
  (fun i j => injectRow hk (t.1 i j),fun i => (⟨0,hk⟩,t.2 i))

theorem eraseLaw (P : Parameters k d) :
    MeasurePreserving (fun t : SeededPhysical.Seed k d × (Fin L → SavedExperiment.Packet k d r n N T) =>
      (t.1,fun i => erase (t.2 i)))
      ((SeededPhysical.seedLaw P).prod (Sampling.tape (SeededBands.packetLaw P (PhysicalViews.RowLaw P r) n N T) L))
      ((layout k d r n N T L).law P.law) := by
  have rowLaw : MeasurePreserving (eraseRow (k:=k) (d:=d) (r:=r)) (PhysicalViews.RowLaw P r) ((row d r).law P.law) :=
    ((Latent.forgetOne P).prod (Latent.forgetOne P)).prod (MeasurePreserving.id _)
  have pktLaw : MeasurePreserving (erase (n:=n) (N:=N) (T:=T)) (SeededBands.packetLaw P (PhysicalViews.RowLaw P r) n N T)
      ((packet d r n N T).law P.law) :=
    (measurePreserving_pi _ _ (fun _ : Fin n => measurePreserving_pi _ _ (fun _ : Fin N => rowLaw))).prod
      (measurePreserving_pi _ _ (fun _ : Fin T => Latent.forgetOne P))
  exact (MeasurePreserving.id _).prod (measurePreserving_pi _ _ (fun _ : Fin L => pktLaw))

theorem measurableInject (hk : 0<k) : Measurable (inject (d:=d) (r:=r) (n:=n) (N:=N) (T:=T) hk) := by
  have mr : Measurable (injectRow (d:=d) (r:=r) hk) :=
    ((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk
      (measurable_const.prodMk (measurable_snd.comp measurable_fst))).prodMk measurable_snd
  exact (measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j =>
    mr.comp ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst))))).prodMk
    (measurable_pi_lambda _ (fun i => measurable_const.prodMk ((measurable_pi_apply i).comp measurable_snd)))

/-- Setting every analytic tag to zero leaves the arrays read during every
trained phase and thus the entire output invariant, including on bad tapes. -/
theorem ignoreLabels {m : ℕ} (plan : SeededBands.Setup (SeededPhysical.Seed k d) d r m)
    (hk : 0<k) (t : Fin L → SavedExperiment.Packet k d r n N T) (z : SeededPhysical.Seed k d)
    (first rad : ℝ) (h v : ℕ) :
    SeededBands.savedPrefix (J:=J) plan z (fun i => inject hk (erase (t i))) first rad h v =
      SeededBands.savedPrefix (J:=J) plan z t first rad h v := by
  unfold SeededBands.savedPrefix
  have eq : SeededBands.reader (J:=J) plan z (fun i => inject hk (erase (t i))) first =
      SeededBands.reader (J:=J) plan z t first := by
    funext i f
    unfold SeededBands.reader
    split_ifs <;> rfl
  rw [eq]

structure Design (k d : ℕ) where
  r : ℕ
  m : ℕ
  n : ℕ
  N : ℕ
  T : ℕ
  J : ℕ
  L : ℕ
  C : SeededBands.Setup (SeededPhysical.Seed k d) d r m
  mQ : ∀ z i j, Measurable (fun x => C.Q x z i j)
  first : SeededPhysical.Seed k d → ℝ
  mf : Measurable first
  h : ℕ
  D : ℝ

def output (A : Design k d) (hk : 0<k) (t : RowTape k d A.r A.n A.N A.T A.L) : Fin k → Point d :=
  HighReadout.centers k (SeededBands.savedPrefix (J:=A.J) A.C t.1 (fun i => inject hk (t.2 i)) (A.first t.1) (Real.sqrt d) A.h A.L) A.D

attribute [local irreducible] SeededBands.savedPrefix HighReadout.centers inject

theorem measurableOutput (A : Design k d) (hk : 0<k) : Measurable (output A hk) := by
  have fixed := SeededBands.prefixMeasurable (k:=k) (L:=A.L) (T:=A.T) (N:=A.N) (n:=A.n) (J:=A.J)
    A.C A.mQ A.first A.mf (Real.sqrt d) A.h A.L
  have inj : Measurable (fun w : RowTape k d A.r A.n A.N A.T A.L => (w.1,fun i => inject hk (w.2 i))) :=
    measurable_fst.prodMk (measurable_pi_lambda _ (fun i => (measurableInject hk).comp ((measurable_pi_apply i).comp measurable_snd)))
  unfold output
  exact (HighReadout.measurableCenters _ fixed k A.D).comp inj

theorem risk (A : Design k d) (P : Parameters k d) (hk : 0<k) (a e : ℝ)
    (bound : ((SeededPhysical.seedLaw P).prod (Sampling.tape (SeededBands.packetLaw P (PhysicalViews.RowLaw P A.r) A.n A.N A.T) A.L)).real
      {z | let data := SeededBands.savedPrefix (J:=A.J) A.C z.1 z.2 (A.first z.1) (Real.sqrt d) A.h A.L
           ¬∃ τ : Fin (PhaseRecovery.finalKeys data A.D).card ≃ Fin k, ∀ j, PhaseRecovery.Fits
             (fun i => AffineSampling.vec (P.center i)) (fun i => (P.scale i:ℝ)) a e (PhaseRecovery.representatives data A.D j) (τ j)}≤3/100) :
    ((layout k d A.r A.n A.N A.T A.L).law P.law).real {w | ¬LowReadout.matched P a (output A hk w)} ≤3/100 := by
  let bad := {w | ¬LowReadout.matched P a (output A hk w)}
  have mB : MeasurableSet bad := ((measurableOutput A hk) (LowReadout.matchedMeasurable P a)).compl
  rw [←(eraseLaw P).measureReal_preimage mB.nullMeasurableSet]
  refine (measureReal_mono ?_).trans bound
  intro z h fail
  apply h
  unfold output
  dsimp only [Function.comp_apply]
  rw [ignoreLabels]
  exact HighReadout.ofFits P _ fail

end SeparatedGMM.HighPhysical
