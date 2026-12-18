import SeparatedGMM.RademacherApprox

/-! Joint normal-tape simulation on raw iid mixture observations and iid fair bits.
The shared pilot is observable, and each coordinate uses fresh fixed-length blocks. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace SeparatedGMM.GaussianTape

abbrev Pilot (k d : ℕ) := Fin (34000*k+34000*k) → Point d
abbrev Block (d root L : ℕ) := (Fin (root^2) → Bool) × (Fin (L+L) → Point d)

private def pairMin {k d : ℕ} (hk : 0 < k) (c : Fin d)
    (x : Fin (34000*k) → Point d × Point d) : ℝ :=
  Finset.univ.inf' ⟨⟨0,Nat.mul_pos (by norm_num) hk⟩, Finset.mem_univ _⟩
    (fun i => |(x i).1 c-(x i).2 c|)

/-- The half-batch pairing uses fresh raw observations in both entries. -/
def pilot {k d : ℕ} (hk : 0 < k) (c : Fin d) (x : Pilot k d) : ℝ :=
  pairMin hk c (ScalePilot.makePairs x)

private theorem mpilot {k d : ℕ} (hk : 0 < k) (c : Fin d) : Measurable (pilot hk c) := by
  unfold pilot pairMin ScalePilot.makePairs
  apply Continuous.measurable
  apply Continuous.finset_inf'_apply
  intro i _
  fun_prop

private abbrev pilotLaw {k d : ℕ} (p : Parameters k d) :=
  Sampling.tape p.law (34000*k+34000*k)

private theorem pilotError {k d : ℕ} (p : Parameters k d) (hk : 0 < k) (c : Fin d)
    {lo hi : ℝ} (hp : 0 < lo) (hm : ∀ i, lo ≤ p.scale i) (hM : ∀ i, (p.scale i:ℝ) ≤ hi) :
    pilotLaw p {x | lo/(200000000*k) ≤ pilot hk c x ∧ pilot hk c x ≤ 4*hi}ᶜ ≤
      ENNReal.ofReal (1/400) := by
  let bad := {z : Fin (34000*k) → Point d × Point d | pairMin hk c z < lo/(200000000*k) ∨
    4*hi < pairMin hk c z}
  have mm : Measurable (pairMin hk c) := by
    unfold pairMin
    apply Continuous.measurable
    apply Continuous.finset_inf'_apply
    intro i _
    fun_prop
  have mb : MeasurableSet bad :=
    (measurableSet_lt mm measurable_const).union (measurableSet_lt measurable_const mm)
  have e : {x | lo/(200000000*k) ≤ pilot hk c x ∧ pilot hk c x ≤ 4*hi}ᶜ =
      ScalePilot.makePairs ⁻¹' bad := by
    ext x
    change ¬(_ ≤ pairMin hk c _ ∧ pairMin hk c _ ≤ _) ↔ _ < _ ∨ _ < _
    simp only [not_and_or,not_le]
  rw [e,(ScalePilot.makePairsLaw p.law (34000*k)).measure_preimage mb.nullMeasurableSet,
    ←ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (ScalePilot.simulatorPilot p c hk hp hm hM)

private def readBits (root : ℕ) (b : Fin (root^2) → Bool) := (∑ i, ScalarSimulator.sign (b i))/(root:ℝ)

private theorem readBitsLaw (root : ℕ) (hr : 0 < root) :
    MeasurePreserving (readBits root) (Sampling.tape fair (root^2)) (ScalarSimulator.signsLaw (root^2)) := by
  have eq : readBits root = ScalarSimulator.signs (root^2) := by
    funext x
    rw [ScalarSimulator.signs_eq (root^2) (pow_pos hr _) x]
    simp [readBits,Real.sqrt_sq (Nat.cast_nonneg root)]
  have m : Measurable (readBits root) := by
    have h : Measurable ScalarSimulator.sign := Measurable.of_discrete
    unfold readBits
    fun_prop
  exact ⟨m,by rw [eq]; rfl⟩

private def scaled {d : ℕ} (c : Fin d) (fac : ℝ) (z : Point d × Point d) :=
  fac*(z.1 c-z.2 c)

/-- On a zero pilot the reader returns zero. On all positive pilots it divides
the sign sum by its public integer normalization and scans at most L fresh pairs. -/
def reader {d : ℕ} (c : Fin d) (k R root L : ℕ) (η ell : ℝ) (z : Block d root L) :=
  if 0 < ell then
    readBits root z.1 + Sampling.firstHit (Icc (-η) η) 0 L
      (fun i => scaled c (η/(800000000*k*R*ell)) (ScalePilot.makePairs z.2 i))
  else 0

private theorem mreader {d : ℕ} (c : Fin d) (k R root L : ℕ) (η : ℝ) :
    Measurable (Function.uncurry (reader c k R root L η)) := by
  have h : Measurable ScalarSimulator.sign := Measurable.of_discrete
  have hit := Sampling.measurableFirstHit (Icc (-η) η) measurableSet_Icc 0 L
  unfold Function.uncurry reader readBits scaled ScalePilot.makePairs
  apply Measurable.ite (measurableSet_lt measurable_const measurable_fst) _ measurable_const
  apply Measurable.add
  · fun_prop
  · apply hit.comp
    apply measurable_pi_lambda
    intro i
    fun_prop

abbrev blockLaw {k d : ℕ} (p : Parameters k d) (root L : ℕ) :=
  (Sampling.tape fair (root^2)).prod (Sampling.tape p.law (L+L))

private theorem readerLaw {k d : ℕ} (p : Parameters k d) (j : Fin d) (R root L : ℕ)
    (η ell : ℝ) (hp : 0 < ell) (hr : 0 < root) :
    let fac := η/(800000000*k*R*ell)
    let raw := (p.law.prod p.law).map (fun z => fac*(z.1 j-z.2 j))
    (blockLaw p root L).map (reader j k R root L η ell) =
      SmoothingTransfer.addNoise (ScalarSimulator.signsLaw (root^2))
        (ScalarSimulator.capped raw (Icc (-η) η) id L) := by
  intro fac raw
  let A := Icc (-η) η
  let g := scaled j fac
  have mg : Measurable g := by unfold g scaled; fun_prop
  haveI : IsProbabilityMeasure raw := Measure.isProbabilityMeasure_map mg.aemeasurable
  have first : MeasurePreserving g (ScalePilot.pairLaw p) raw := ⟨mg,rfl⟩
  have tape := (measurePreserving_pi (fun _ : Fin L => ScalePilot.pairLaw p) (fun _ => raw)
    (fun _ => first)).comp (ScalePilot.makePairsLaw p.law L)
  have hit : MeasurePreserving (Sampling.firstHit A 0 L) (Sampling.tape raw L)
      (ScalarSimulator.capped raw A id L) := ⟨Sampling.measurableFirstHit A measurableSet_Icc 0 L,rfl⟩
  have both := (readBitsLaw root hr).prod (hit.comp tape)
  have plus : MeasurePreserving (fun u : ℝ × ℝ => u.1+u.2)
      ((ScalarSimulator.signsLaw (root^2)).prod (ScalarSimulator.capped raw A id L))
      (SmoothingTransfer.addNoise (ScalarSimulator.signsLaw (root^2)) (ScalarSimulator.capped raw A id L)) :=
    ⟨by fun_prop,rfl⟩
  have out := (plus.comp both).map_eq
  convert out using 2
  funext z
  simp [reader,hp]
  rfl

private def liftReader {Θ X Y : Type*} (f : Θ → X → Y) (Q : ℕ)
    (z : Θ × (Fin Q → X)) (i : Fin Q) := f z.1 (z.2 i)

private theorem measurableLift {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
    (f : Θ → X → Y) (mf : Measurable (Function.uncurry f)) (Q : ℕ) :
    Measurable (liftReader f Q) := measurable_pi_lambda _ (fun i => mf.comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

/-- The same observed pilot is used in all coordinates. The scalar block laws
are independent of this pilot and of one another. -/
def output {k d : ℕ} (hk : 0 < k) (j : Fin d) (R root L Q : ℕ) (η : ℝ) :=
  liftReader (fun z => reader j k R root L η (pilot hk j z)) Q

private theorem pilotReaderMeasurable {k d : ℕ} (hk : 0 < k) (j : Fin d) (R root L : ℕ) (η : ℝ) :
    Measurable (Function.uncurry (fun x => reader j k R root L η (pilot hk j x))) :=
  (mreader j k R root L η).comp (((mpilot hk j).comp measurable_fst).prodMk measurable_snd)

theorem outputMeasurable {k d : ℕ} (hk : 0 < k) (j : Fin d) (R root L Q : ℕ) (η : ℝ) :
    Measurable (output hk j R root L Q η) :=
  measurableLift _ (pilotReaderMeasurable hk j R root L η) Q

def outputLaw {k d : ℕ} (p : Parameters k d) (hk : 0 < k) (j : Fin d) (R root L Q : ℕ) (η : ℝ) :=
  ((pilotLaw p).prod (Sampling.tape (blockLaw p root L) Q)).map (output hk j R root L Q η)

instance {k d : ℕ} (p : Parameters k d) (hk : 0 < k) (j : Fin d) (R root L Q : ℕ) (η : ℝ) :
    IsProbabilityMeasure (outputLaw p hk j R root L Q η) :=
  Measure.isProbabilityMeasure_map (outputMeasurable hk j R root L Q η).aemeasurable

/-- Two-sided real event errors follow on probabilities by applying the
one-sided inequality to both the event and its complement. -/
theorem absEvent {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ} (he : 0 ≤ ε)
    (bound : SimulatorTransfer.EventBound μ ν (ENNReal.ofReal ε)) (S : Set α) (hS : MeasurableSet S) :
    |μ.real S - ν.real S| ≤ ε := by
  have one (T : Set α) (ht : MeasurableSet T) : μ.real T ≤ ν.real T+ε := by
    have h := ENNReal.toReal_mono (show ν T+ENNReal.ofReal ε ≠ ⊤ by finiteness) (bound T ht)
    simpa [measureReal_def,ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal he] using h
  have h := one Sᶜ hS.compl
  rw [measureReal_compl hS,measureReal_compl hS,measureReal_univ_eq_one,measureReal_univ_eq_one] at h
  exact abs_le.mpr ⟨by linarith,by linarith [one S hS]⟩


def epsDen (Q : ℕ) : ℕ := 1600*(Q+1)
def eta (Q : ℕ) : ℝ := 1/(epsDen Q:ℝ)
def rejectCount (k Q : ℕ) : ℕ := 17*k*epsDen Q
def cdfBase (k R Q : ℕ) : ℕ := 54400000000*k^2*R^2*(epsDen Q)^3
def rootCount (A k R Q : ℕ) : ℕ := A*(cdfBase k R Q)^4
def bitCount (A k R Q : ℕ) : ℕ := (rootCount A k R Q)^2

theorem schedule (A k R Q : ℕ) (hA : 0 < A) (hk : 0 < k) (hR : 0 < R) :
    0 < eta Q ∧ eta Q ≤ 1/10 ∧ 0 < bitCount A k R Q ∧
    17*(k:ℝ) ≤ (rejectCount k Q:ℝ)*eta Q ∧
    ((A:ℝ)/(eta Q^3/(54400000000*(k:ℝ)^2*(R:ℝ)^2))^4)^2 ≤ (bitCount A k R Q:ℝ) := by
  have de : 0 < epsDen Q := by unfold epsDen; positivity
  have de' : (0:ℝ) < epsDen Q := by exact_mod_cast de
  have ed : (10:ℝ) ≤ epsDen Q := by unfold epsDen; push_cast; linarith
  have ce : ((cdfBase k R Q):ℝ) = 54400000000*(k:ℝ)^2*(R:ℝ)^2*(epsDen Q:ℝ)^3 := by
    unfold cdfBase; push_cast; rfl
  have kp : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have rp : (R:ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have ep : 0 < eta Q := by unfold eta; positivity
  refine ⟨ep, (div_le_div_iff₀ de' (by norm_num : (0:ℝ)<10)).2 (by linarith), ?_, ?_, ?_⟩
  · unfold bitCount rootCount cdfBase; positivity
  · unfold rejectCount eta; push_cast; exact le_of_eq (by field_simp)
  · unfold eta bitCount rootCount; push_cast; rw [ce]
    exact le_of_eq (by field_simp)

/-- Budget for the common pilot failure plus all scalar total-variation errors. -/
theorem errorBudget (Q : ℕ) :
    ENNReal.ofReal (1/400) + Q • ENNReal.ofReal (8*eta Q) ≤ ENNReal.ofReal (1/100) := by
  have h : 0 ≤ 8*eta Q := by unfold eta; positivity
  have h' : 0 ≤ (Q:ℝ)*(8*eta Q) := by positivity
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast Q, ← ENNReal.ofReal_mul (Nat.cast_nonneg Q),
    ← ENNReal.ofReal_add (by norm_num) h']
  apply ENNReal.ofReal_le_ofReal
  unfold eta epsDen; push_cast
  have pp : 0 < (Q:ℝ)+1 := by positivity
  field_simp
  linarith [Nat.cast_nonneg (α:=ℝ) Q]

/-- Total number of scalar source draws (two for each pilot or rejection pair)
and fair bits needed for a tape of length Q. The constant A is universal. -/
theorem totalBudget (A k R Q : ℕ) :
    let T := 1+k+R+Q
    2*(34000*k+Q*rejectCount k Q) + Q*bitCount A k R Q ≤
      (2*(34000+27200)+A^2*(54400000000*1600^3)^8)*T^57 := by
  let T := 1+k+R+Q
  change _ ≤ _*T^57
  have hT : 1 ≤ T := by dsimp [T]; omega
  have hk : k ≤ T := by dsimp [T]; omega
  have hR : R ≤ T := by dsimp [T]; omega
  have hQ : Q ≤ T := by dsimp [T]; omega
  have he : epsDen Q ≤ 1600*T := by unfold epsDen; gcongr; dsimp [T]; omega
  have hL : rejectCount k Q ≤ 27200*T^2 := calc
    _ ≤ 17*T*(1600*T) := by unfold rejectCount; gcongr
    _ = _ := by ring
  have hb : cdfBase k R Q ≤ (54400000000*1600^3)*T^7 := calc
    _ ≤ 54400000000*T^2*T^2*(1600*T)^3 := by unfold cdfBase; gcongr
    _ = _ := by ring
  have hn : bitCount A k R Q ≤ A^2*(54400000000*1600^3)^8*T^56 := calc
    _ ≤ (A*((54400000000*1600^3)*T^7)^4)^2 := by unfold bitCount rootCount; gcongr
    _ = _ := by simp only [mul_pow, ← pow_mul, mul_assoc]; rfl
  have t1 : T ≤ T^57 := by simpa only [pow_one] using (pow_le_pow_right₀ hT (show 1 ≤ 57 by decide))
  have t3 : T^3 ≤ T^57 := pow_le_pow_right₀ hT (by decide)
  have ql : Q*rejectCount k Q ≤ 27200*T^57 := calc
    _ ≤ T*(27200*T^2) := Nat.mul_le_mul hQ hL
    _ = 27200*T^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ t3
  have qn : Q*bitCount A k R Q ≤ A^2*(54400000000*1600^3)^8*T^57 := calc
    _ ≤ T*(A^2*(54400000000*1600^3)^8*T^56) := Nat.mul_le_mul hQ hn
    _ = _ := by rw [pow_succ T 56]; ac_rfl
  calc
    _ ≤ 2*(34000*T^57+27200*T^57)+A^2*(54400000000*1600^3)^8*T^57 := by gcongr; exact hk.trans t1
    _ = _ := by simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]

/-- A single public schedule simulates any requested number of joint standard
Gaussian coordinates. Only the independent fair-bit blocks and the samples from
the unknown mixture occur in the source probability space. -/
theorem normalTape :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ {k d : ℕ} (p : Parameters k d) (hk : 0 < k) (j : Fin d)
      (R Q : ℕ), 1 ≤ R → (∀ i, 0 < p.weight i) →
      ∀ lo hi : ℝ, 0 < lo → (∀ i, lo ≤ p.scale i) → (∀ i, (p.scale i:ℝ) ≤ hi) →
      hi ≤ R*lo →
      SimulatorTransfer.EventBound (outputLaw p hk j R (rootCount A k R Q) (rejectCount k Q) Q (eta Q))
        (Sampling.tape (gaussianReal 0 1) Q) (ENNReal.ofReal (1/100)) := by
  obtain ⟨A,hA,scalar⟩ := RademacherApprox.scalarOnPilot
  refine ⟨A,hA,?_⟩
  intro k d p hk j R Q hR hwt lo hi hlo hm hM ratio
  obtain ⟨he,he',hn,hl,grid⟩ := schedule A k R Q hA hk hR
  let root := rootCount A k R Q
  let L := rejectCount k Q
  have hr : 0 < root := by
    by_contra! h
    have z : root = 0 := Nat.eq_zero_of_le_zero h
    change 0 < root^2 at hn
    simp [z] at hn
  let η := eta Q
  let good := {z : Pilot k d | lo/(200000000*k) ≤ pilot hk j z ∧ pilot hk j z ≤ 4*hi}
  have mg : MeasurableSet good := (measurableSet_le measurable_const (mpilot hk j)).inter
    (measurableSet_le (mpilot hk j) measurable_const)
  let f := fun z => reader j k R root L η (pilot hk j z)
  have mf : Measurable (Function.uncurry f) := pilotReaderMeasurable hk j R root L η
  have cond (z : Pilot k d) (hz : z ∈ good) :
      SimulatorTransfer.EventBound ((blockLaw p root L).map (f z)) (gaussianReal 0 1) (ENNReal.ofReal (8*η)) := by
    obtain ⟨low,high⟩ := hz
    have kp : (0:ℝ) < k := by exact_mod_cast hk
    have hp : 0 < pilot hk j z := (by positivity : 0 < lo/(200000000*k)).trans_le low
    unfold f
    rw [readerLaw p j R root L η _ hp hr]
    exact scalar p j hk hwt lo hi R _ η hlo hm hM (by exact_mod_cast hR) ratio low high he he'
      (root^2) L hn hl grid
  have joint := SimulatorTransfer.sharedPilot (pilotLaw p) (blockLaw p root L) (gaussianReal 0 1)
    f mf good mg (pilotError p hk j hlo hm hM) cond Q
  intro S hS
  exact (joint S hS).trans (add_le_add_left (errorBudget Q) _)

/-- Under the question's promises the reader is determined by the public
integers. The probability of every measurable joint event differs by at most 1/100. -/
theorem promisedTape :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ {k d s R C : ℕ} (p : Parameters k d) (hk : 0 < k)
      (j : Fin d) (Q : ℕ), 0 < s → 1 ≤ R → p.Promised s R C →
      ∀ S : Set (Fin Q → ℝ), MeasurableSet S →
      |(outputLaw p hk j R (rootCount A k R Q) (rejectCount k Q) Q (eta Q)).real S -
        (Sampling.tape (gaussianReal 0 1) Q).real S| ≤ 1/100 := by
  obtain ⟨A,hA,h⟩ := normalTape
  refine ⟨A,hA,?_⟩
  intro k d s R C p hk j Q hs hR hp S hS
  have ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,Finset.mem_univ _⟩
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ p.scale ne
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image Finset.univ p.scale ne
  have w (i) : 0 < p.weight i := by
    have sr : 0 < (s:ℝ) := by exact_mod_cast hs
    exact_mod_cast (show 0 < (p.weight i:ℝ) from (by positivity : 0 < 1/(s:ℝ)).trans_le (hp.1 i))
  apply absEvent _ _ (by norm_num) _ S hS
  exact h p hk j R Q hR w (p.scale a) (p.scale b) (p.positive a) (fun i => ha i (Finset.mem_univ _))
    (fun i => hb i (Finset.mem_univ _)) (hp.2.1 b a)

end SeparatedGMM.GaussianTape
