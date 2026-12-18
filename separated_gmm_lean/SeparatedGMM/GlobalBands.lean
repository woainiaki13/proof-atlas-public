import SeparatedGMM.ScalePilot
import SeparatedGMM.PhaseRecovery

/-! The independent-pair bracket, deterministic public schedule, adaptive phase history
and final deduplication for the high-dimensional projected experiment. -/
noncomputable section
open MeasureTheory
namespace SeparatedGMM.GlobalBands
open PhaseRecovery

def cap (k d R : ℕ) := 8000000*k*R^2*d
def ratio (k d R : ℕ) : ℝ := 8000000*k*(R:ℝ)^2*Real.sqrt d
def start (d R : ℕ) (v : ℝ) := v/(4*(R:ℝ)*Real.sqrt d)

/-- The paper chooses the relative band width sqrt(A*n/d). This gives the one public
width inequality needed by the loop bound at every positive dimension. -/
theorem manuscriptWidth (d A n : ℕ) (hd : 0 < d) (hA : 0 < A) (hn : 0 < n) :
    1 ≤ Real.sqrt (d:ℝ) * Real.sqrt ((A:ℝ)*n/d) := by
  have dd : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [← Real.sqrt_mul (Nat.cast_nonneg d), show (d:ℝ)*((A:ℝ)*n/d)=(A:ℝ)*n by field_simp]
  apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
  norm_num
  exact_mod_cast Nat.mul_pos hA hn

theorem scheduleExists (k d R : ℕ) (e : ℝ) (he : 0 ≤ e) (hwidth : 1 ≤ Real.sqrt d * e) :
    ∃ j ≤ cap k d R, ratio k d R ≤ (1+e)^(j+1) := by
  refine ⟨cap k d R,le_rfl,?_⟩
  have h := one_add_mul_le_pow (show -2 ≤ e by linarith) (cap k d R+1)
  have hd : Real.sqrt d ≤ (d:ℝ)*e := by
    have := mul_le_mul_of_nonneg_left hwidth (Real.sqrt_nonneg (d:ℝ))
    rw [← mul_assoc,←sq,Real.sq_sqrt (Nat.cast_nonneg d),mul_one] at this
    exact this
  apply le_trans _ h
  unfold cap ratio
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ 8000000*(k:ℝ)*(R:ℝ)^2 by positivity),he]

/-- Index of the first grid phase whose upper endpoint reaches the public ratio.
A loop with the cap above and comparison after each multiplication computes it. -/
def lastPhase (k d R : ℕ) (e : ℝ) (he : 0 ≤ e) (hw : 1 ≤ Real.sqrt d*e) :=
  Nat.find (scheduleExists k d R e he hw)

theorem scheduleSpec (k d R : ℕ) (e : ℝ) (he : 0 ≤ e) (hw : 1 ≤ Real.sqrt d*e) :
    lastPhase k d R e he hw ≤ cap k d R ∧ ratio k d R ≤ (1+e)^(lastPhase k d R e he hw+1) :=
  Nat.find_spec (scheduleExists k d R e he hw)

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Raw (k d : ℕ) := Fin (3400*k+3400*k) → Point d
def first (k d R : ℕ) (hk : 0 < k) (raw : Raw k d) : ℝ :=
  start d R (ScalePilot.pilotMin (Nat.mul_pos (by decide : 0 < 3400) hk) (ScalePilot.makePairs raw))

theorem bracketFailure {k d R : ℕ} (p : Parameters k d) (hd : 0 < d) (hk : 0 < k)
    (hR : 1 ≤ R) {lo hi e : ℝ} (hlo : 0 < lo) (hmin : ∀ i, lo ≤ p.scale i)
    (hmax : ∀ i, (p.scale i:ℝ) ≤ hi) (hratio : hi ≤ R*lo)
    (he : 0 ≤ e) (hw : 1 ≤ Real.sqrt d*e) :
    let J := lastPhase k d R e he hw
    (Measure.pi (fun _ : Fin (3400*k+3400*k) => p.law)).real {x |
      ¬ ∀ i, first k d R hk x ≤ p.scale i ∧ (p.scale i:ℝ) ≤ first k d R hk x*(1+e)^(J+1)} ≤ 1/100 := by
  dsimp only
  have hRR : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have hdR := Real.sqrt_pos.mpr (show 0 < (d:ℝ) by exact_mod_cast hd)
  have hpos : 0 < 4*(R:ℝ)*Real.sqrt d := by positivity
  apply le_trans _ (ScalePilot.rawScaleGrid p hd hk hlo hmin hmax hRR hratio)
  apply measureReal_mono (μ := Measure.pi (fun _ : Fin (3400*k+3400*k) => p.law)) _ (measure_ne_top _ _)
  intro x hx hg
  apply hx
  intro i
  let v := ScalePilot.pilotMin (Nat.mul_pos (by decide : 0 < 3400) hk) (ScalePilot.makePairs x)
  have comp : 2000000*(k:ℝ)*R*v = start d R v * ratio k d R := by
    unfold start ratio; field_simp; ring
  refine ⟨(hg.2 i).1,((hg.2 i).2.trans_eq comp).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (scheduleSpec k d R e he hw).2 (div_nonneg hg.1.le hpos.le)

/-- The next band test receives its observed first scale and earlier saved records.
Its single-stage obligation is charged only on a valid bracket and a still-valid history. -/
theorem rawGridAndAdaptiveRecovery {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {k d R m h : ℕ} (p : Parameters k d)
    (hk : 0 < k) (hd : 0 < d) (hR : 1 ≤ R) (hh : 0 < h)
    (raw : Ω → Raw k d)
    (hlaw : MeasurePreserving raw ν (Measure.pi (fun _ : Fin (3400*k+3400*k) => p.law)))
    (readPanel : Ω → ℝ → ℕ → List (Estimate (E d)) → Panel (E d) m)
    (label : Ω → ℕ → Fin m → Fin k)
    {lo hi e rad a b errScale D : ℝ} (hlo : 0 < lo)
    (hmin : ∀ i, lo ≤ p.scale i) (hmax : ∀ i, (p.scale i:ℝ) ≤ hi) (hRatio : hi ≤ R*lo)
    (he : 0 ≤ e) (hw : 1 ≤ Real.sqrt d*e) (hr : 0 < rad) (ha : 0 ≤ a)
    (hsum : a+b ≤ errScale*rad) (hD : 4*a ≤ D) (he' : errScale ≤ 1/2)
    (sep : ∀ i j, i ≠ j → (2*a+2*D)*max (p.scale i:ℝ) (p.scale j:ℝ) <
      dist (WithLp.toLp 2 (p.center i) : E d) (WithLp.toLp 2 (p.center j))) :
    let J := lastPhase k d R e he hw
    let μ (i : Fin k) : E d := WithLp.toLp 2 (p.center i)
    let σ (i : Fin k) : ℝ := p.scale i
    let low (ω : Ω) := first k d R hk (raw ω)
    let target (ω : Ω) (j : ℕ) (i : Fin k) :=
      low ω*(1+e)^j ≤ σ i ∧ σ i ≤ (low ω*(1+e)^j)*(1+e)
    let bracket (ω : Ω) := ∀ i, low ω ≤ σ i ∧ σ i ≤ low ω*(1+e)^(J+1)
    let prev (ω : Ω) := history (readPanel ω (low ω)) rad h
    ∀ (errors : Fin (J+1) → ℝ),
      (∀ j : Fin (J+1), ν.real {ω | bracket ω ∧
        Invariant μ σ (target ω) a errScale j (prev ω j) ∧
        ¬ PanelGood μ σ (readPanel ω (low ω) j (prev ω j)) (label ω j)
          (target ω j) h rad a b} ≤ errors j) →
      ν.real {ω | let past := prev ω (J+1)
        ¬ ∃ τ : Fin (finalKeys past D).card ≃ Fin k, ∀ j,
          Fits μ σ a errScale (representatives past D j) (τ j)} ≤ 1/100 + ∑ j, errors j := by
  intro J μ σ low target bracket prev errors hb
  let bad (j : Fin (J+1)) := {ω | bracket ω ∧
    Invariant μ σ (target ω) a errScale j (prev ω j) ∧
    ¬ PanelGood μ σ (readPanel ω (low ω) j (prev ω j)) (label ω j) (target ω j) h rad a b}
  have stage : ν.real (⋃ j, bad j) ≤ ∑ j, errors j :=
    (measureReal_iUnion_fintype_le bad).trans (Finset.sum_le_sum (fun j _ => hb j))
  let S := {x : Raw k d | ¬ ∀ i, first k d R hk x ≤ σ i ∧ σ i ≤ first k d R hk x*(1+e)^(J+1)}
  have transfer := hlaw.measure_preimage_le S
  have initial : ν.real {ω | ¬ bracket ω} ≤ 1/100 :=
    (ENNReal.toReal_mono (measure_ne_top _ _) transfer).trans
      (bracketFailure p hd hk hR hlo hmin hmax hRatio he hw)
  refine (measureReal_mono (μ:=ν) (s₂ := {ω | ¬bracket ω} ∪ ⋃ j, bad j) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add initial stage))
  intro ω fail
  by_contra hnone
  have good : bracket ω := by by_contra no; exact hnone (Or.inl no)
  apply fail
  apply highDimensionalRecovery μ σ (readPanel ω (low ω)) (label ω) hh hr ha
    (fun i => (p.scale i).coe_nonneg) hsum hD he' good sep
  intro j hj
  dsimp only
  intro inv
  by_contra panel
  exact hnone (Or.inr (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,good,inv,panel⟩))

end SeparatedGMM.GlobalBands
