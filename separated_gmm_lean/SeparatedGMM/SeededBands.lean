import SeparatedGMM.SavedExperiment

/-! # Independent phase packets, observed phase history and global band recovery -/
noncomputable section
set_option synthInstance.maxSize 512
open MeasureTheory Set
open scoped Matrix
namespace SeparatedGMM.SeededBands
open PhaseRecovery SavedExperiment
variable {k d r m n N T J : ℕ} {I : Type*} [MeasurableSpace I]

/-- Public scale multipliers, band width and fixed training schedule, together
with the chosen rotation at each phase. -/
structure Setup (I : Type*) (d r m : ℕ) where
  c : RecursiveTraining.Schedule
  Q : I → ℕ → PhysicalSplit.Rotation d
  dim : (r+r)+m≤d
  C : ℝ
  e : ℝ
  initialMultiplier : ℝ
  noiseMultiplier : ℝ

def observe (A : Setup I d r m) (i : I) (first : ℝ) (j : ℕ) (past : List (Estimate (Vec d)))
    (packet : Packet k d r n N T) : Panel (Vec d) T :=
  let b := SavedPhase.band first A.e j
  SavedExperiment.panel (J:=J) A.c (A.Q i j) A.dim past b A.C A.e (b*A.initialMultiplier) (b*A.noiseMultiplier) packet

def reader {L : ℕ} (A : Setup I d r m) (i : I) (t : Fin L → Packet k d r n N T)
    (first : ℝ) (j : ℕ) (past : List (Estimate (Vec d))) : Panel (Vec d) T :=
  if h : j<L then observe (J:=J) A i first j past (t ⟨j,h⟩) else ⟨fun _ => 0,⊥,fun _ _ => isFalse id⟩

def savedPrefix {L : ℕ} (A : Setup I d r m) (i : I) (t : Fin L → Packet k d r n N T)
    (first rad : ℝ) (h j : ℕ) :=
  history (reader (J:=J) A i t first) rad h j

omit [MeasurableSpace I] in
/-- A saved history is insensitive to all unused phase packets. -/
theorem prefixAgrees {L U : ℕ} (A : Setup I d r m) (i : I) (t : Fin L → Packet k d r n N T)
    (hU : U≤L) (first rad : ℝ) (h j : ℕ) (hj : j≤U) :
    savedPrefix (J:=J) A i t first rad h j = savedPrefix (J:=J) A i (FreshBatches.pastTape hU t) first rad h j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have eq := ih (Nat.le_of_lt hj)
    change _ ++ entries (reader A i t first j _) rad h =
      _ ++ entries (reader A i (FreshBatches.pastTape hU t) first j _) rad h
    simp only [reader,dif_pos (show j<L from Nat.lt_of_lt_of_le hj hU),dif_pos (show j<U from hj)]
    change savedPrefix (J:=J) A i t first rad h j ++ entries (observe (J:=J) A i first j (savedPrefix (J:=J) A i t first rad h j) _) _ _ = _
    rw [eq]; rfl

/-- The pilot's finite minimum of observed distances is Borel in the original
raw tape, including the zero-distance inputs. -/
theorem firstMeasurable (k d R : ℕ) (hk : 0<k) : Measurable (GlobalBands.first k d R hk) := by
  have dist (i : Fin (3400*k)) : Continuous (fun x : GlobalBands.Raw k d =>
      ScalePilot.distance (ScalePilot.makePairs x i)) := by
    unfold ScalePilot.distance ScalePilot.makePairs Screen.radius Screen.sqDistance
    fun_prop
  have c := Continuous.finset_inf'_apply (f:=fun i (x : GlobalBands.Raw k d) => ScalePilot.distance (ScalePilot.makePairs x i))
    (s:=Finset.univ) (⟨⟨0,Nat.mul_pos (by decide : 0<3400) hk⟩,Finset.mem_univ _⟩) (fun i _ => dist i)
  exact (c.div_const _).measurable

theorem prefixMeasurable {L : ℕ} (A : Setup I d r m) (mQ : ∀ z i j, Measurable (fun x => A.Q x z i j))
    (first : I → ℝ) (mf : Measurable first) (rad : ℝ) (h j : ℕ) :
    SavedRecords.Borel (fun z : I × (Fin L → Packet k d r n N T) => savedPrefix (J:=J) A z.1 z.2 (first z.1) rad h j) := by
  apply SavedRecords.history
  intro z past mh
  by_cases hz : z<L
  · have db : Measurable (fun x : I × (Fin L → Packet k d r n N T) => SavedPhase.band (first x.1) A.e z) :=
      (mf.comp measurable_fst).mul_const _
    simpa only [reader,dif_pos hz,observe] using
      SavedExperiment.measurablePanel (J:=J) A.c (fun x : I × (Fin L → Packet k d r n N T) => A.Q x.1 z)
        A.dim past (fun x => SavedPhase.band (first x.1) A.e z) (fun _ => A.C) (fun _ => A.e) _ _
        (fun i j => (mQ z i j).comp measurable_fst) mh db measurable_const measurable_const
        (db.mul_const A.initialMultiplier) (db.mul_const A.noiseMultiplier) _
        ((measurable_pi_apply (⟨z,hz⟩ : Fin L)).comp measurable_snd)
  · simp only [reader,dif_neg hz]
    exact ⟨fun _ => measurable_const,fun _ _ => MeasurableSet.empty⟩

/-- Exact joint law of the pilot seed, all previous entire packets, and the next
fresh packet. No graph event is assumed independent of earlier graph events. -/
theorem nextLaw {X : Type*} [MeasurableSpace X] (π : Measure I) [IsProbabilityMeasure π]
    (ν : Measure X) [IsProbabilityMeasure ν] (L : ℕ) (j : Fin L) :
    MeasurePreserving (fun t : I × (Fin L → X) => ((t.1,FreshBatches.pastTape (Nat.le_of_lt j.isLt) t.2),t.2 j))
      (π.prod (Sampling.tape ν L)) ((π.prod (Sampling.tape ν j.val)).prod ν) :=
  (measurePreserving_prodAssoc π (Sampling.tape ν j.val) ν).symm.comp
    ((MeasurePreserving.id π).prod (FreshBatches.nextGivenPrefix ν L j))

def bracket (p : Parameters k d) (first e : ℝ) (L : ℕ) :=
  ∀ i, first ≤ p.scale i ∧ (p.scale i:ℝ) ≤ first*(1+e)^L

def eligible (p : Parameters k d) {L : ℕ} (A : Setup I d r m) (first : I → ℝ)
    (a err rad : ℝ) (h : ℕ) (j : Fin L) (x : I × (Fin j.val → Packet k d r n N T)) :=
  bracket p (first x.1) A.e L ∧ Invariant (fun i => WithLp.toLp 2 (p.center i)) (fun i => (p.scale i:ℝ))
    (SavedPhase.target p (first x.1) A.e) a err j (savedPrefix (J:=J) A x.1 x.2 (first x.1) rad h j)

/-- True lower scale positivity follows on the bracket even for degenerate pilot outcomes. -/
theorem positiveOnBracket (p : Parameters k d) {first e : ℝ} {L : ℕ} (hk : 0<k) (he : 0≤e)
    (hb : bracket p first e L) : 0<first := by
  let i : Fin k := ⟨0,hk⟩
  have pos : 0 < first*(1+e)^L := (show 0<(p.scale i:ℝ) from p.positive i).trans_le (hb i).2
  by_contra! hn
  exact (not_le_of_gt pos) (mul_nonpos_of_nonpos_of_nonneg hn (by positivity))

private theorem eligibleMeasurable (p : Parameters k d) {L : ℕ} (A : Setup I d r m)
    (mQ : ∀ z i j, Measurable (fun x => A.Q x z i j)) (first : I → ℝ) (mf : Measurable first)
    (a err rad : ℝ) (h : ℕ) (j : Fin L) :
    MeasurableSet {x : I × (Fin j.val → Packet k d r n N T) | eligible (J:=J) p A first a err rad h j x} := by
  have mb : MeasurableSet {x : I × (Fin j.val → Packet k d r n N T) | bracket p (first x.1) A.e L} := by
    apply (MeasurableSet.iInter (fun i : Fin k => (measurableSet_le (mf.comp measurable_fst) (measurable_const (a:=(p.scale i:ℝ)))).inter
      (measurableSet_le (measurable_const (a:=(p.scale i:ℝ))) ((mf.comp measurable_fst).mul_const ((1+A.e)^L))))).congr
    ext; simp [bracket]
  apply mb.inter
  apply SavedRecords.invariant p _ (prefixMeasurable A mQ first mf rad h j) _ _
  intro l i
  exact (measurableSet_le ((mf.comp measurable_fst).mul_const _) measurable_const).inter
    (measurableSet_le measurable_const (((mf.comp measurable_fst).mul_const _).mul_const _))


def fails (p : Parameters k d) {L : ℕ} (A : Setup I d r m) (first : I → ℝ)
    (a ε : ℝ) (h : ℕ) (j : Fin L) (x : I × (Fin j.val → Packet k d r n N T))
    (pkt : Packet k d r n N T) :=
  let past := savedPrefix (J:=J) A x.1 x.2 (first x.1) (Real.sqrt d) h j
  ¬PanelGood (fun i => WithLp.toLp 2 (p.center i)) (fun i => (p.scale i:ℝ))
    (observe (J:=J) A x.1 (first x.1) j past pkt) (fun u => (pkt.2 u).1)
    (SavedPhase.target p (first x.1) A.e j) h (Real.sqrt d) a (Real.sqrt d*ε)

theorem failsMeasurable (p : Parameters k d) {L : ℕ} (A : Setup I d r m)
    (mQ : ∀ z i j, Measurable (fun x => A.Q x z i j)) (first : I → ℝ) (mf : Measurable first)
    (a ε : ℝ) (h : ℕ) (j : Fin L) :
    MeasurableSet {x : (I × (Fin j.val → Packet k d r n N T)) × Packet k d r n N T |
      fails (J:=J) p A first a ε h j x.1 x.2} := by
  let W := (I × (Fin j.val → Packet k d r n N T)) × Packet k d r n N T
  let seed := fun x : W => x.1.1
  let low := fun x : W => first (seed x)
  let b := fun x : W => SavedPhase.band (low x) A.e j
  have fb : Measurable b := ((mf.comp measurable_fst).comp measurable_fst).mul_const _
  let past := fun x : W => savedPrefix (J:=J) A x.1.1 x.1.2 (low x) (Real.sqrt d) h j
  have mp : SavedRecords.Borel past := (prefixMeasurable A mQ first mf (Real.sqrt d) h j).comp measurable_fst
  let packet := fun x : W => x.2
  have P := SavedExperiment.measurablePanel (J:=J) A.c (fun x : W => A.Q (seed x) j) A.dim past b
    (fun _ => A.C) (fun _ => A.e) _ _ (fun i l => ((mQ j i l).comp measurable_fst).comp measurable_fst)
    mp fb measurable_const measurable_const (fb.mul_const A.initialMultiplier) (fb.mul_const A.noiseMultiplier)
    packet measurable_snd
  apply MeasurableSet.compl
  apply HistoryPanels.panelMeasurable _ _ _ _ _ _ _ _ _ P.1 P.2
  · exact measurable_pi_lambda _ (fun i => measurable_fst.comp ((measurable_pi_apply i).comp
      (measurable_snd.comp measurable_snd)))
  · intro i
    exact (measurableSet_le fb measurable_const).inter (measurableSet_le measurable_const (fb.mul_const _))

/-- Integrate the fixed-history physical panel bound on the correct fresh phase law,
paying only on an eligible history. This produces the phase premise in the global recovery theorem. -/
theorem stepBoundOn (p : Parameters k d) (π : Measure I) [IsProbabilityMeasure π]
    (ν : Measure (Packet k d r n N T)) [IsProbabilityMeasure ν]
    {L : ℕ} (A : Setup I d r m) (mQ : ∀ z i j, Measurable (fun x => A.Q x z i j))
    (first : I → ℝ) (mf : Measurable first) (a err ε : ℝ) (h : ℕ) (j : Fin L) {δ : ℝ} (hδ : 0≤δ)
    (safe : Set I) (msafe : MeasurableSet safe)
    (conditional : ∀ x, x.1 ∈ safe → eligible (J:=J) p A first a err (Real.sqrt d) h j x →
      ν.real {pkt | fails (J:=J) p A first a ε h j x pkt} ≤ δ) :
    (π.prod (Sampling.tape ν L)).real {x | let y := (x.1,FreshBatches.pastTape (Nat.le_of_lt j.isLt) x.2)
      x.1 ∈ safe ∧ eligible (J:=J) p A first a err (Real.sqrt d) h j y ∧ fails (J:=J) p A first a ε h j y (x.2 j)} ≤ δ := by
  let E := {x : (I × (Fin j.val → Packet k d r n N T)) × Packet k d r n N T |
    x.1.1 ∈ safe ∧ eligible (J:=J) p A first a err (Real.sqrt d) h j x.1 ∧ fails (J:=J) p A first a ε h j x.1 x.2}
  have mE : MeasurableSet E := (measurable_fst (measurable_fst msafe)).inter ((measurable_fst (eligibleMeasurable (J:=J) p A mQ first mf a err (Real.sqrt d) h j)).inter
    (failsMeasurable p A mQ first mf a ε h j))
  have given (x) : ν.real (Prod.mk x ⁻¹' E) ≤ δ := by
    by_cases hsafe : x.1 ∈ safe
    case neg =>
      rw [show Prod.mk x ⁻¹' E = ∅ by ext; simp [E,hsafe],measureReal_empty]; exact hδ
    by_cases hgood : eligible (J:=J) p A first a err (Real.sqrt d) h j x
    · exact (measureReal_mono (show Prod.mk x ⁻¹' E ⊆ _ from fun _ h => h.2.2)).trans (conditional x hsafe hgood)
    · rw [show Prod.mk x ⁻¹' E = ∅ by ext; simp [E,hgood,hsafe],measureReal_empty]; exact hδ
  have joint := HistoryPanels.integrateTraining (π.prod (Sampling.tape ν j.val)) ν E mE Set.univ
    MeasurableSet.univ hδ (show (π.prod (Sampling.tape ν j.val)).real Set.univᶜ ≤ 0 by simp) (fun x _ => given x)
  exact ((nextLaw π ν L j).measureReal_preimage mE.nullMeasurableSet).le.trans (by simpa only [zero_add] using joint)


/-- Integrate the fixed-history physical panel bound on the correct fresh phase law,
paying only on an eligible history. This produces the phase premise in the global recovery theorem. -/
theorem stepBound (p : Parameters k d) (π : Measure I) [IsProbabilityMeasure π]
    (ν : Measure (Packet k d r n N T)) [IsProbabilityMeasure ν]
    {L : ℕ} (A : Setup I d r m) (mQ : ∀ z i j, Measurable (fun x => A.Q x z i j))
    (first : I → ℝ) (mf : Measurable first) (a err ε : ℝ) (h : ℕ) (j : Fin L) {δ : ℝ} (hδ : 0≤δ)
    (conditional : ∀ x, eligible (J:=J) p A first a err (Real.sqrt d) h j x →
      ν.real {pkt | fails (J:=J) p A first a ε h j x pkt} ≤ δ) :
    (π.prod (Sampling.tape ν L)).real {x | let y := (x.1,FreshBatches.pastTape (Nat.le_of_lt j.isLt) x.2)
      eligible (J:=J) p A first a err (Real.sqrt d) h j y ∧ fails (J:=J) p A first a ε h j y (x.2 j)} ≤ δ := by
  let E := {x : (I × (Fin j.val → Packet k d r n N T)) × Packet k d r n N T |
    eligible (J:=J) p A first a err (Real.sqrt d) h j x.1 ∧ fails (J:=J) p A first a ε h j x.1 x.2}
  have mE : MeasurableSet E := (measurable_fst (eligibleMeasurable (J:=J) p A mQ first mf a err (Real.sqrt d) h j)).inter
    (failsMeasurable p A mQ first mf a ε h j)
  have given (x) : ν.real (Prod.mk x ⁻¹' E) ≤ δ := by
    by_cases hgood : eligible (J:=J) p A first a err (Real.sqrt d) h j x
    · exact (measureReal_mono (show Prod.mk x ⁻¹' E ⊆ _ from fun _ h => h.2)).trans (conditional x hgood)
    · rw [show Prod.mk x ⁻¹' E = ∅ by ext; simp [E,hgood],measureReal_empty]; exact hδ
  have joint := HistoryPanels.integrateTraining (π.prod (Sampling.tape ν j.val)) ν E mE Set.univ
    MeasurableSet.univ hδ (show (π.prod (Sampling.tape ν j.val)).real Set.univᶜ ≤ 0 by simp) (fun x _ => given x)
  exact ((nextLaw π ν L j).measureReal_preimage mE.nullMeasurableSet).le.trans (by simpa only [zero_add] using joint)


omit [MeasurableSpace I] in
/-- The actual conditional event is definitionally the trained-grid panel
failure for the mask constructed from this particular saved history. -/
theorem failureEq (p : Parameters k d) {L : ℕ} (A : Setup I d r m) (first : I → ℝ)
    (a ε : ℝ) (h : ℕ) (j : Fin L) (x : I × (Fin j.val → Packet k d r n N T)) :
    let F := savedPrefix (J:=J) A x.1 x.2 (first x.1) (Real.sqrt d) h j
    let b := SavedPhase.band (first x.1) A.e j
    let mask := SavedPhase.mask (A.Q x.1 j) A.dim F b A.C A.e
    let S₀ := b*A.initialMultiplier
    let read := fun i : Fin (J+1) => PhysicalViews.observe (k:=k) mask (A.Q x.1 j) A.dim (PhysicalEdge.grid S₀ i) (b*A.noiseMultiplier)
    {pkt | fails (J:=J) p A first a ε h j x pkt} =
      HistoryPanels.failure p (GridTraining.test A.c read (A.Q x.1 j) A.dim mask S₀)
      (fun _ => mask.target p) T h a ε := by rfl

omit [MeasurableSpace I] in
theorem eligibleMaskGood (p : Parameters k d) {L : ℕ} (A : Setup I d r m) (first : I → ℝ)
    (a err : ℝ) (h : ℕ) (j : Fin L) (x : I × (Fin j.val → Packet k d r n N T))
    (hk : 0<k) (hQ : A.Q x.1 j*(A.Q x.1 j)ᵀ=1) (hC : 0≤A.C) (he : 0<A.e) (he' : A.e≤1/2)
    (small : A.C*A.e≤1/4) (tagDim : Real.sqrt n≤2*A.e*Real.sqrt m)
    (centerBudget : a≤A.C*Real.sqrt n) (scaleBudget : err≤A.C*A.e)
    (good : eligible (J:=J) p A first a err (Real.sqrt d) h j x) :
    let F := savedPrefix (J:=J) A x.1 x.2 (first x.1) (Real.sqrt d) h j
    let b := SavedPhase.band (first x.1) A.e j
    (SavedPhase.mask (A.Q x.1 j) A.dim F b A.C A.e).Good (A.Q x.1 j) A.dim p n :=
  SavedPhase.good p (A.Q x.1 j) hQ A.dim _ j (positiveOnBracket p hk he.le good.1) hC he he'
    small tagDim centerBudget scaleBudget (fun i => (good.1 i).1) good.2

def packetLaw (p : Parameters k d) (ξ : Measure (Row k d r)) (n N T : ℕ) : Measure (Packet k d r n N T) :=
  (GridTraining.law ξ n N).prod (Sampling.tape (Latent.oneDraw p) T)
instance (p : Parameters k d) (ξ : Measure (Row k d r)) [IsProbabilityMeasure ξ] :
    IsProbabilityMeasure (packetLaw p ξ n N T) := inferInstanceAs (IsProbabilityMeasure (Measure.prod _ _))

/-- On the original pilot-plus-physical-packets experiment, the final coarse
representatives cover all k true components under a permutation. The only
probabilistic premise left here concerns one fresh packet on one fixed
eligible saved history; failureEq identifies it with the physical grid theorem. -/
theorem recovery (p : Parameters k d) (π : Measure I) [IsProbabilityMeasure π]
    (ξ : Measure (Row k d r)) [IsProbabilityMeasure ξ] {R h : ℕ}
    (hk : 0<k) (hd : 0<d) (hR : 1≤R) (hh : 0<h)
    (raw : I → GlobalBands.Raw k d) (rp : MeasurePreserving raw π (Measure.pi (fun _ : Fin (3400*k+3400*k) => p.law)))
    (A : Setup I d r m) (mQ : ∀ z i j, Measurable (fun x => A.Q x z i j))
    {lo hi a err ε D : ℝ} (hlo : 0<lo) (hmin : ∀ i, lo≤p.scale i) (hmax : ∀ i, (p.scale i:ℝ)≤hi)
    (hRatio : hi≤R*lo) (he : 0≤A.e) (hw : 1≤Real.sqrt d*A.e) (ha : 0≤a)
    (hsum : a+Real.sqrt d*ε≤err*Real.sqrt d) (hD : 4*a≤D) (he' : err≤1/2)
    (sep : ∀ i j, i≠j → (2*a+2*D)*max (p.scale i:ℝ) (p.scale j:ℝ) <
      dist (WithLp.toLp 2 (p.center i) : Vec d) (WithLp.toLp 2 (p.center j))) :
    let L := GlobalBands.lastPhase k d R A.e he hw+1
    let first := fun u => GlobalBands.first k d R hk (raw u)
    let ν := packetLaw p ξ n N T
    ∀ δ : Fin L → ℝ, (∀ j, 0≤δ j) →
      (∀ j x, eligible (J:=J) p A first a err (Real.sqrt d) h j x →
        ν.real {pkt | fails (J:=J) p A first a ε h j x pkt} ≤ δ j) →
      (π.prod (Sampling.tape ν L)).real {z |
        let data := savedPrefix (J:=J) A z.1 z.2 (first z.1) (Real.sqrt d) h L
        ¬∃ τ : Fin (finalKeys data D).card ≃ Fin k, ∀ j,
          Fits (fun i => WithLp.toLp 2 (p.center i)) (fun i => (p.scale i:ℝ)) a err (representatives data D j) (τ j)}
        ≤ 1/100+∑ j, δ j := by
  intro L first ν δ hδ cond
  let Ω := I × (Fin L → Packet k d r n N T)
  let joint := π.prod (Sampling.tape ν L)
  let labs := fun (z : Ω) (j : ℕ) (i : Fin T) =>
    if ij : j<L then ((z.2 ⟨j,ij⟩).2 i).1 else (⟨0,hk⟩ : Fin k)
  have init : MeasurePreserving (fun z : Ω => raw z.1) joint (Measure.pi (fun _ : Fin (3400*k+3400*k) => p.law)) :=
    rp.comp (measurePreserving_fst ..)
  have hrad := Real.sqrt_pos.mpr (show (0:ℝ)<d by exact_mod_cast hd)
  apply GlobalBands.rawGridAndAdaptiveRecovery joint p hk hd hR hh (fun z => raw z.1) init
    (fun z => reader (J:=J) A z.1 z.2) labs hlo hmin hmax hRatio he hw hrad ha hsum hD he' sep δ
  intro j
  have mf : Measurable first := (firstMeasurable k d R hk).comp rp.measurable
  apply le_trans _ (stepBound (J:=J) p π ν A mQ first mf a err ε h j (hδ j) (cond j))
  refine measureReal_mono ?_ (measure_ne_top (π.prod (Sampling.tape ν L)) _)
  intro z hz
  let cut := FreshBatches.pastTape (Nat.le_of_lt j.isLt) z.2
  have eq := prefixAgrees (J:=J) A z.1 z.2 (Nat.le_of_lt j.isLt) (first z.1) (Real.sqrt d) h j (le_refl _)
  have inv := hz.2.1
  have fail := hz.2.2
  change Invariant _ _ (SavedPhase.target p (first z.1) A.e) a err j
    (savedPrefix (J:=J) A z.1 z.2 (first z.1) (Real.sqrt d) h j) at inv
  rw [eq] at inv
  refine ⟨⟨hz.1,inv⟩,?_⟩
  change ¬PanelGood _ _ (reader (J:=J) A z.1 z.2 (first z.1) j (savedPrefix (J:=J) A z.1 z.2 (first z.1) (Real.sqrt d) h j))
    (labs z j) (SavedPhase.target p (first z.1) A.e j) _ _ _ _ at fail
  have jl : j.val<L := j.isLt
  simp only [reader,labs,dif_pos jl,eq] at fail
  exact fail



/-- A seed that fails the rotation certificate costs its probability once over all bands. -/
theorem recoveryOn (p : Parameters k d) (π : Measure I) [IsProbabilityMeasure π]
    (ξ : Measure (Row k d r)) [IsProbabilityMeasure ξ] {R h : ℕ}
    (hk : 0<k) (hd : 0<d) (hR : 1≤R) (hh : 0<h)
    (raw : I → GlobalBands.Raw k d) (rp : MeasurePreserving raw π (Measure.pi (fun _ : Fin (3400*k+3400*k) => p.law)))
    (A : Setup I d r m) (mQ : ∀ z i j, Measurable (fun x => A.Q x z i j))
    (safe : Set I) (msafe : MeasurableSet safe) {seedRisk : ℝ} (seedBound : π.real safeᶜ≤seedRisk)
    {lo hi a err ε D : ℝ} (hlo : 0<lo) (hmin : ∀ i, lo≤p.scale i) (hmax : ∀ i, (p.scale i:ℝ)≤hi)
    (hRatio : hi≤R*lo) (he : 0≤A.e) (hw : 1≤Real.sqrt d*A.e) (ha : 0≤a)
    (hsum : a+Real.sqrt d*ε≤err*Real.sqrt d) (hD : 4*a≤D) (he' : err≤1/2)
    (sep : ∀ i j, i≠j → (2*a+2*D)*max (p.scale i:ℝ) (p.scale j:ℝ) <
      dist (WithLp.toLp 2 (p.center i) : Vec d) (WithLp.toLp 2 (p.center j))) :
    let L := GlobalBands.lastPhase k d R A.e he hw+1
    let first := fun u => GlobalBands.first k d R hk (raw u)
    let ν := packetLaw p ξ n N T
    ∀ δ : Fin L → ℝ, (∀ j, 0≤δ j) →
      (∀ j x, x.1 ∈ safe → eligible (J:=J) p A first a err (Real.sqrt d) h j x →
        ν.real {pkt | fails (J:=J) p A first a ε h j x pkt} ≤ δ j) →
      (π.prod (Sampling.tape ν L)).real {z |
        let data := savedPrefix (J:=J) A z.1 z.2 (first z.1) (Real.sqrt d) h L
        ¬∃ τ : Fin (finalKeys data D).card ≃ Fin k, ∀ j,
          Fits (fun i => WithLp.toLp 2 (p.center i)) (fun i => (p.scale i:ℝ)) a err (representatives data D j) (τ j)}
        ≤ seedRisk+1/100+∑ j, δ j := by
  intro L first ν δ hδ cond
  let Ω := I × (Fin L → Packet k d r n N T)
  let joint := π.prod (Sampling.tape ν L)
  let phase (j : Fin L) (z : Ω) := (z.1,FreshBatches.pastTape (Nat.le_of_lt j.isLt) z.2)
  let bad (j : Fin L) := {z : Ω | z.1∈safe ∧ eligible (J:=J) p A first a err (Real.sqrt d) h j (phase j z) ∧
    fails (J:=J) p A first a ε h j (phase j z) (z.2 j)}
  have mf : Measurable first := (firstMeasurable k d R hk).comp rp.measurable
  have sum : joint.real (⋃ j,bad j) ≤ ∑ j, δ j := (measureReal_iUnion_fintype_le bad).trans
    (Finset.sum_le_sum (fun j _ => stepBoundOn p π ν A mQ first mf a err ε h j (hδ j) safe msafe (cond j)))
  let B := {x : GlobalBands.Raw k d | ¬ bracket p (GlobalBands.first k d R hk x) A.e L}
  let pilot := fun z : Ω => raw z.1
  have seed : MeasurePreserving (Prod.fst : Ω → I) joint π := measurePreserving_fst
  have init := rp.comp seed
  have bracketBad : joint.real (pilot ⁻¹' B) ≤ 1/100 :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (init.measure_preimage_le B)).trans
      (GlobalBands.bracketFailure p hd hk hR hlo hmin hmax hRatio he hw)
  have seedBad : joint.real (Prod.fst ⁻¹' safeᶜ) ≤ seedRisk :=
    (seed.measureReal_preimage msafe.compl.nullMeasurableSet).le.trans seedBound
  have total : joint.real ((Prod.fst ⁻¹' safeᶜ ∪ pilot ⁻¹' B) ∪ ⋃ j,bad j) ≤ seedRisk+1/100+∑ j,δ j :=
    (measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans (add_le_add seedBad bracketBad)) sum)
  apply le_trans _ total
  refine measureReal_mono ?_ (measure_ne_top (π.prod (Sampling.tape ν L)) _)
  intro z fail
  by_contra none
  have good : z.1 ∈ safe := by by_contra hn; exact none (Or.inl (Or.inl hn))
  have valid : bracket p (first z.1) A.e L := by by_contra hn; exact none (Or.inl (Or.inr hn))
  apply fail
  let labs := fun (j : ℕ) (i : Fin T) => if ij : j<L then ((z.2 ⟨j,ij⟩).2 i).1 else (⟨0,hk⟩ : Fin k)
  apply highDimensionalRecovery (fun i => WithLp.toLp 2 (p.center i)) (fun i => (p.scale i:ℝ))
    (reader (J:=J) A z.1 z.2 (first z.1)) labs hh (Real.sqrt_pos.mpr (by exact_mod_cast hd)) ha
    (fun i => (p.scale i).coe_nonneg) hsum hD he' valid sep
  intro l hl
  dsimp only
  intro H
  by_contra failP
  let j : Fin L := ⟨l,hl⟩
  have eq := prefixAgrees (J:=J) A z.1 z.2 (Nat.le_of_lt j.isLt) (first z.1) (Real.sqrt d) h j (le_refl _)
  change Invariant _ _ (SavedPhase.target p (first z.1) A.e) a err j (savedPrefix (J:=J) A z.1 z.2 (first z.1) _ _ j) at H
  rw [eq] at H
  apply none (Or.inr (mem_iUnion.mpr ⟨j,good,⟨valid,H⟩,?_⟩))
  change ¬PanelGood _ _ (reader (J:=J) A z.1 z.2 (first z.1) l (savedPrefix (J:=J) A z.1 z.2 (first z.1) (Real.sqrt d) h j))
    (labs l) (SavedPhase.target p (first z.1) A.e l) _ _ _ _ at failP
  have jl : l<L := hl
  simp only [reader,labs,dif_pos jl,eq] at failP
  exact failP

end SeparatedGMM.SeededBands
