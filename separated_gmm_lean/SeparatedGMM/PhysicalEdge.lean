import SeparatedGMM.EdgePanel
import SeparatedGMM.TensorTesting
import SeparatedGMM.PhysicalMask

/-! Fresh test edges conditional on an observed phase history and fixed trained spaces. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace
namespace SeparatedGMM.PhysicalEdge
open Capture TensorTesting
abbrev V (r : ℕ) := EuclideanSpace ℂ (Fin r)
def scale {r : ℕ} (S : ℝ) (z : V r) : V r := ((S:ℂ)⁻¹) • z
def score {r n : ℕ} (K : Submodule ℂ (TensorSpace r n)) (S : ℝ) (z : V r) :=
  ‖K.starProjection (tensorPower n (scale S z))‖^2

theorem ctensor {r : ℕ} (n : ℕ) : Continuous (tensorPower (r:=r) n) := by
  unfold tensorPower
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fun_prop

theorem cscore {r n : ℕ} (K : Submodule ℂ (TensorSpace r n)) (S : ℝ) : Continuous (score K S) := by
  unfold score scale
  exact ((K.starProjection.continuous.comp ((ctensor n).comp (continuous_const.smul continuous_id))).norm).pow 2

private theorem scShift {r : ℕ} (u : V r) (s S : ℝ) (z : Fin r → ℂ) :
    scale S (shifted u s z) = shifted (scale S u) (s/S) z := by
  ext i
  simp [scale,shifted,div_eq_mul_inv]
  ring

def sigLaw {r : ℕ} (u : V r) (s : ℝ) := (Holomorphic.noise r).map (shifted u s)
private theorem cshift {r : ℕ} (u : V r) (s : ℝ) : Continuous (shifted u s) := by
  unfold shifted
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fun_prop

instance {r : ℕ} (u : V r) (s : ℝ) : IsProbabilityMeasure (sigLaw u s) :=
  Measure.isProbabilityMeasure_map (cshift u s).measurable.aemeasurable

theorem centeredScore {r n m : ℕ} (K : Submodule ℂ (TensorSpace r n)) (b : OrthonormalBasis (Fin m) ℂ K)
    (τ S : ℝ) : (sigLaw (0 : V r) τ).real {z | (1/4:ℝ)^n/4 ≤ score K S z} ≤
    4*m*n.factorial*(8*(τ/S)^2)^n := by
  rw [sigLaw, map_measureReal_apply (cshift _ _).measurable (measurableSet_le measurable_const (cscore K S).measurable)]
  change (Holomorphic.noise r).real {x | _ ≤ score K S (shifted 0 τ x)} ≤ _
  simp only [score,scShift,show scale S (0 : V r) = 0 from smul_zero _]
  exact centeredFalsePositive K b (τ/S)

theorem matchedScore {r n : ℕ} (K : Submodule ℂ (TensorSpace r n)) (u : V r) {τ S : ℝ}
    (ht : 0 < τ) (hS : 0 < S) (hu : 1 ≤ ‖scale S u‖)
    (capture : ‖tensorPower n (scale S u)-K.starProjection (tensorPower n (scale S u))‖^2 ≤
      (1/200:ℝ)^n*(‖scale S u‖^2)^n) :
    (sigLaw u τ).real {z | score K S z < (1/4:ℝ)^n/4} ≤
      Real.exp (-‖scale S u‖^2/(8*(τ/S)^2)) + 4*(4/200:ℝ)^n*Real.exp
        (2*(n:ℝ)^2*(τ/S)^2/‖scale S u‖^2) := by
  rw [sigLaw, map_measureReal_apply (cshift _ _).measurable (measurableSet_lt (cscore K S).measurable measurable_const)]
  change (Holomorphic.noise r).real {x | score K S (shifted u τ x) < _} ≤ _
  simp only [score,scShift]
  exact matchedFalseNegative K (scale S u) (div_pos ht hS) hu capture

/-- The cutoff statistic for a known phase history is a measurable function of
the observations and makes one comparison at each trained variance-band scale. -/
def test {d r n J : ℕ} (scr : EdgePanel.Test d) (sig : Point d × Point d → V r)
    (B : ℝ) (K : Fin J → Submodule ℂ (TensorSpace r n)) (S : Fin J → ℝ) : EdgePanel.Test d :=
  EdgePanel.boundedTest scr (fun x => ‖sig x‖) B (fun j x => score (K j) (S j) (sig x)) ((1/4:ℝ)^n/4)

theorem testMeasurable {d r n J : ℕ} (scr : EdgePanel.Test d) (ms : Measurable scr)
    (sig : Point d × Point d → V r) (mg : Measurable sig)
    (B : ℝ) (K : Fin J → Submodule ℂ (TensorSpace r n)) (S : Fin J → ℝ) :
    Measurable (test scr sig B K S) :=
  EdgePanel.boundedTestMeasurable scr ms _ mg.norm B _ (fun j => (cscore (K j) (S j)).measurable.comp mg) _

/-- Ordinary Markov/union bounds on the same-label decision. No independence
among grid scales, the norm event or the screen event is assumed. -/
theorem rejectBound {d r n J : ℕ} (μ : Measure (Point d × Point d)) [IsProbabilityMeasure μ]
    (scr : EdgePanel.Test d) (sig : Point d × Point d → V r) (B τ : ℝ)
    (K : Fin J → Submodule ℂ (TensorSpace r n)) (S : Fin J → ℝ)
    (rank : Fin J → ℕ) (bases : ∀ i, OrthonormalBasis (Fin (rank i)) ℂ (K i))
    (law : MeasurePreserving sig μ (sigLaw 0 τ)) {se ne : ℝ}
    (hs : μ.real {x | scr x=false} ≤ se)
    (hn : (sigLaw (0:V r) τ).real {z | B < ‖z‖} ≤ ne) :
    μ.real {x | test scr sig B K S x = false} ≤ se+ne+∑ j, 4*rank j*n.factorial*(8*(τ/S j)^2)^n := by
  let T (j : Fin J) := {x | (1/4:ℝ)^n/4 ≤ score (K j) (S j) (sig x)}
  have sub : {x | test scr sig B K S x = false} ⊆
      ({x | scr x=false} ∪ sig ⁻¹' {z | B < ‖z‖}) ∪ ⋃ j, T j := by
    intro x bad
    by_contra! ok
    have t := not_or.mp (show ¬((_ ∨ _) ∨ _) from ok)
    have g := not_or.mp t.1
    have s : scr x=true := by cases h : scr x <;> simp_all
    have a : ‖sig x‖ ≤ B := le_of_not_gt g.2
    have b (j : Fin J) : score (K j) (S j) (sig x) < (1/4:ℝ)^n/4 :=
      lt_of_not_ge (fun h => t.2 (mem_iUnion.mpr ⟨j,h⟩))
    have yes := (EdgePanel.boundedTest_near scr (fun y => ‖sig y‖) B (fun j y => score (K j) (S j) (sig y)) ((1/4:ℝ)^n/4) x).mpr ⟨⟨s,a⟩,b⟩
    exact Bool.noConfusion ((show test scr sig B K S x = true from yes).symm.trans bad)
  have hnorm := congrArg ENNReal.toReal (law.measure_preimage (s := {z : V r | B < ‖z‖}) (measurableSet_lt measurable_const
    (continuous_norm.measurable (α:=V r))).nullMeasurableSet)
  have tor (j : Fin J) : μ.real (T j) ≤ 4*rank j*n.factorial*(8*(τ/S j)^2)^n := by
    refine (congrArg ENNReal.toReal (law.measure_preimage
      (measurableSet_le measurable_const (cscore (K j) (S j)).measurable).nullMeasurableSet)).le.trans ?_
    exact centeredScore (K j) (bases j) τ (S j)
  exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add hs (hnorm.le.trans hn)))
      ((measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum (fun i _ => tor i)))))

/-- A different-label near edge must pass the mask and the norm cutoff and
pass every single matched test. Each of the three restrictions alone bounds its mass. -/
theorem acceptScreen {d r n J : ℕ} (μ : Measure (Point d × Point d)) [IsProbabilityMeasure μ]
    (scr : EdgePanel.Test d) (sig : Point d × Point d → V r) (B : ℝ)
    (K : Fin J → Submodule ℂ (TensorSpace r n)) (S : Fin J → ℝ) :
    μ.real {x | test scr sig B K S x=true} ≤ μ.real {x | scr x=true} :=
  measureReal_mono (fun x hx => ((EdgePanel.boundedTest_near scr _ _ _ _ x).mp hx).1.1)

theorem acceptNorm {d r n J : ℕ} (μ : Measure (Point d × Point d)) [IsProbabilityMeasure μ]
    (scr : EdgePanel.Test d) (sig : Point d × Point d → V r) (B : ℝ)
    (K : Fin J → Submodule ℂ (TensorSpace r n)) (S : Fin J → ℝ) {u : V r} {τ : ℝ}
    (law : MeasurePreserving sig μ (sigLaw u τ)) :
    μ.real {x | test scr sig B K S x=true} ≤ (sigLaw u τ).real {z | ‖z‖ ≤ B} := by
  have pr := law.measure_preimage (s:={z : V r | ‖z‖ ≤ B}) (measurableSet_le (continuous_norm.measurable (α:=V r)) measurable_const).nullMeasurableSet
  apply le_trans _ (congrArg ENNReal.toReal pr).le
  exact measureReal_mono (fun x hx => ((EdgePanel.boundedTest_near scr _ _ _ _ x).mp hx).1.2)

theorem acceptMatched {d r n J : ℕ} (μ : Measure (Point d × Point d)) [IsProbabilityMeasure μ]
    (scr : EdgePanel.Test d) (sig : Point d × Point d → V r) (B : ℝ)
    (K : Fin J → Submodule ℂ (TensorSpace r n)) (S : Fin J → ℝ) {u : V r} {τ : ℝ}
    (law : MeasurePreserving sig μ (sigLaw u τ)) (j : Fin J) :
    μ.real {x | test scr sig B K S x=true} ≤ (sigLaw u τ).real {z | score (K j) (S j) z < (1/4:ℝ)^n/4} := by
  have pr := law.measure_preimage (s:={z | score (K j) (S j) z < (1/4:ℝ)^n/4}) (measurableSet_lt (cscore (K j) (S j)).measurable measurable_const).nullMeasurableSet
  apply le_trans _ (congrArg ENNReal.toReal pr).le
  exact measureReal_mono (fun x hx => ((EdgePanel.boundedTest_near scr _ _ _ _ x).mp hx).2 j)

def grid (S₀ : ℝ) {J : ℕ} (j : Fin (J+1)) : ℝ := S₀*2^j.val
theorem scaleNorm {r : ℕ} {S : ℝ} (hS : 0 < S) (u : V r) : ‖scale S u‖ = ‖u‖/S := by
  simp [scale,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hS,div_eq_inv_mul]

def matchError (n : ℕ) (v : ℝ) := Real.exp (-1/(8*v^2)) +
  4*(4/200:ℝ)^n*Real.exp (2*(n:ℝ)^2*v^2)

theorem gridBounds {J : ℕ} {S₀ : ℝ} (hS : 0 < S₀) (j : Fin (J+1)) : S₀ ≤ grid S₀ j := by
  apply le_mul_of_one_le_right hS.le
  exact one_le_pow₀ (by norm_num)

theorem gridMatched {r n J : ℕ} (u : V r) {τ S₀ v : ℝ} (ht : 0 < τ) (hS : 0 < S₀)
    (vbound : τ/S₀ ≤ v) (lo : S₀ ≤ ‖u‖) (hi : ‖u‖ ≤ S₀*2^(J+1))
    (K : Fin (J+1) → Submodule ℂ (TensorSpace r n))
    (capture : ∀ j, 1 ≤ ‖scale (grid S₀ j) u‖ → ‖scale (grid S₀ j) u‖ ≤ 2 →
      ‖tensorPower n (scale (grid S₀ j) u)-(K j).starProjection (tensorPower n (scale (grid S₀ j) u))‖^2 ≤
      (1/200:ℝ)^n*(‖scale (grid S₀ j) u‖^2)^n) :
    ∃ j, (sigLaw u τ).real {z | score (K j) (grid S₀ j) z < (1/4:ℝ)^n/4} ≤ matchError n v := by
  obtain ⟨a,ha,lb,ub⟩ := PhaseRecovery.grid_coverage J S₀ 2 ‖u‖ lo hi
  let j : Fin (J+1) := ⟨a,ha⟩
  let S := grid S₀ j
  have ss := gridBounds hS j
  have sp : 0 < S := hS.trans_le ss
  have hu : 1 ≤ ‖scale S u‖ := (scaleNorm sp u).symm ▸ ((one_le_div sp).2 lb)
  have up : ‖scale S u‖ ≤ 2 := by rw [scaleNorm sp,div_le_iff₀ sp,mul_comm]; exact ub
  have q : 0 < τ/S := div_pos ht sp
  have hq : τ/S ≤ v := (div_le_div_of_nonneg_left ht.le hS ss).trans vbound
  have p2 : 1 ≤ ‖scale S u‖^2 := one_le_pow₀ hu
  have q2 : (τ/S)^2 ≤ v^2 := pow_le_pow_left₀ q.le hq 2
  have vp : 0 < v := q.trans_le hq
  have e1 : -‖scale S u‖^2/(8*(τ/S)^2) ≤ -1/(8*v^2) := by
    rw [neg_div,neg_div,neg_le_neg_iff,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [q2, mul_nonneg (sq_nonneg v) (sub_nonneg.mpr p2)]
  have e2 : 2*(n:ℝ)^2*(τ/S)^2/‖scale S u‖^2 ≤ 2*(n:ℝ)^2*v^2 := by
    apply (div_le_self (by positivity) p2).trans
    gcongr
  exact ⟨j,(matchedScore (K j) u ht sp hu (capture j hu up)).trans
    (add_le_add (Real.exp_le_exp.mpr e1) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e2) (by positivity)))⟩

/-- A common tail event for the signal norm. There are 2r independent real
Gaussian coordinates behind the r complex entries. -/
def noiseRadius (r n : ℕ) : ℝ := 2*(Real.sqrt r+Real.sqrt n)

theorem radial (r n : ℕ) :
    (Holomorphic.noise r).real {z | noiseRadius r n ≤ ‖WithLp.toLp 2 z‖} ≤ Real.exp (-(n:ℝ)) := by
  let A := {z : Fin r → ℂ | noiseRadius r n ≤ ‖WithLp.toLp 2 z‖}
  have mA : MeasurableSet A := measurableSet_le measurable_const (PiLp.continuous_toLp 2 _).norm.measurable
  have map := congrArg ENNReal.toReal ((Training.complexCoordsPreserves r).measure_preimage mA.nullMeasurableSet)
  apply map.symm.le.trans
  have sub : Training.complexCoords r ⁻¹' A ⊆
      {x : Point (r+r) | (noiseRadius r n)^2 ≤ Screen.sqDistance 0 x} := by
    intro x hx
    rw [Set.mem_setOf_eq,←PhysicalSplit.chartNormSq]
    exact pow_le_pow_left₀ (by unfold noiseRadius; positivity) hx 2
  apply (measureReal_mono sub).trans ((Adaptive.radialTail (r+r) ((noiseRadius r n)^2)).trans (Real.exp_le_exp.mpr ?_))
  unfold noiseRadius
  push_cast
  have l : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith [mul_nonneg (Real.sqrt_nonneg (r:ℝ)) (Real.sqrt_nonneg (n:ℝ)),
    Real.sq_sqrt (Nat.cast_nonneg r), Real.sq_sqrt (Nat.cast_nonneg n),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (sub_nonneg.mpr l)]

private theorem shiftEq {r : ℕ} (u : V r) (τ : ℝ) (z : Fin r → ℂ) :
    shifted u τ z = u+(τ:ℂ) • WithLp.toLp 2 z := rfl

theorem centerNorm {r n : ℕ} {τ B : ℝ} (ht : 0 < τ) (hB : τ*noiseRadius r n ≤ B) :
    (sigLaw (0 : V r) τ).real {v | B < ‖v‖} ≤ Real.exp (-(n:ℝ)) := by
  rw [sigLaw,map_measureReal_apply (cshift _ _).measurable (measurableSet_lt measurable_const continuous_norm.measurable)]
  apply (le_trans (measureReal_mono _) (radial r n))
  intro z hz
  change B < ‖shifted 0 τ z‖ at hz
  rw [shiftEq,zero_add,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at hz
  exact (mul_le_mul_iff_right₀ ht).1 (hB.trans hz.le)

theorem farNorm {r n : ℕ} (u : V r) {τ B : ℝ} (ht : 0 < τ) (hB : B+τ*noiseRadius r n ≤ ‖u‖) :
    (sigLaw u τ).real {v | ‖v‖ ≤ B} ≤ Real.exp (-(n:ℝ)) := by
  rw [sigLaw,map_measureReal_apply (cshift _ _).measurable (measurableSet_le continuous_norm.measurable measurable_const)]
  apply (le_trans (measureReal_mono _) (radial r n))
  intro z hz
  change ‖shifted u τ z‖ ≤ B at hz
  have tri := norm_sub_le (shifted u τ z) ((τ:ℂ) • WithLp.toLp 2 z)
  rw [shiftEq,add_sub_cancel_right,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at tri
  rw [shiftEq] at hz
  apply (mul_le_mul_iff_right₀ ht).1
  linarith

abbrev componentPair {k d : ℕ} (p : Parameters k d) (i j : Fin k) :=
  (Screen.spherical (p.center i) (p.scale i)).prod (Screen.spherical (p.center j) (p.scale j))

abbrev taggedPair {k d : ℕ} (p : Parameters k d) := (Latent.oneDraw p).prod (Latent.oneDraw p)

theorem aggregate {k d : ℕ} (p : Parameters k d) (T : EdgePanel.Test d) (mt : Measurable T)
    (target : Fin k → Prop) (q : ℝ) (hq : 0 ≤ q)
    (same : ∀ i, target i → (componentPair p i i).real {x | T x=false} ≤ q)
    (diff : ∀ i j, i≠j → (componentPair p i j).real {x | T x=true} ≤ q) :
    (taggedPair p).real (EdgePanel.badPair T target) ≤ q := by
  rw [EdgePanel.badPairMixture p T mt target]
  have per (i j : Fin k) : (componentPair p i j).real
      {x | ((i,x.1),(j,x.2)) ∈ EdgePanel.badPair T target} ≤ q := by
    by_cases eq : i=j
    · subst j
      by_cases hi : target i
      · simpa [EdgePanel.badPair,hi] using same i hi
      · simpa [EdgePanel.badPair,hi] using hq
    · simpa [EdgePanel.badPair,eq] using diff i j eq
  have wt : ∑ i, (p.weight i : ℝ) = 1 := by exact_mod_cast p.total
  calc
    _ ≤ ∑ i, ∑ j, (p.weight i : ℝ)*(p.weight j : ℝ)*q := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (per i j) (by positivity)
    _ = _ := by simp only [mul_assoc,←Finset.mul_sum,←Finset.sum_mul,wt,one_mul]

def centerError (n M : ℕ) (v : ℝ) : ℝ := 4*M*n.factorial*(8*v^2)^n

/-- The grid union is bounded uniformly over the center scale and over the
orientation of each independently trained retained subspace. -/
theorem centeredGrid {d r J n M : ℕ} (μ : Measure (Point d × Point d)) [IsProbabilityMeasure μ]
    (scr : EdgePanel.Test d) (sig : Point d × Point d → V r) (B τ : ℝ)
    (K : Fin (J+1) → Submodule ℂ (TensorSpace r n)) (rank : Fin (J+1) → ℕ)
    (bases : ∀ i, OrthonormalBasis (Fin (rank i)) ℂ (K i)) (hM : ∀ i, rank i ≤ M)
    (law : MeasurePreserving sig μ (sigLaw 0 τ)) {S₀ v se : ℝ} (hp : 0 < S₀)
    (ht : 0 < τ) (hv : τ/S₀ ≤ v) (hs : μ.real {x | scr x=false} ≤ se)
    (hB : τ*noiseRadius r n ≤ B) :
    μ.real {x | test scr sig B K (grid S₀) x=false} ≤
      se+Real.exp (-(n:ℝ))+(J+1:ℕ)*centerError n M v := by
  have ub := rejectBound μ scr sig B τ K (grid S₀) rank bases law hs (centerNorm ht hB)
  apply ub.trans (add_le_add_left _ _)
  calc
    _ ≤ ∑ _i : Fin (J+1), centerError n M v := by
      apply Finset.sum_le_sum
      intro i _
      have h : τ/grid S₀ i ≤ v := (div_le_div_of_nonneg_left ht.le hp (gridBounds hp i)).trans hv
      have hn : 0 ≤ τ/grid S₀ i := div_nonneg ht.le (hp.trans_le (gridBounds hp i)).le
      dsimp [centerError]
      gcongr
      exact_mod_cast hM i
    _ = _ := by simp

def observedSignal {d r m : ℕ} (Q : PhysicalSplit.Rotation d) (h : (r+r)+m≤d) (z : Point d × Point d) :=
  PhysicalSplit.signal Q h z.1 - PhysicalSplit.signal Q h z.2

def meanDiff {k d r m : ℕ} (p : Parameters k d) (Q : PhysicalSplit.Rotation d) (h : (r+r)+m≤d)
    (i j : Fin k) := PhysicalSplit.signal Q h (p.center i) - PhysicalSplit.signal Q h (p.center j)

def std {k d : ℕ} (p : Parameters k d) (i j : Fin k) : ℝ := PhysicalSplit.pairScale (p.scale i) (p.scale j)

theorem positiveStd {k d : ℕ} (p : Parameters k d) (i j : Fin k) : 0 < std p i j := by
  change 0 < (↑(NNReal.sqrt (p.scale i^2+p.scale j^2)) : ℝ)
  exact_mod_cast (NNReal.sqrt_pos.mpr (add_pos (sq_pos_of_pos (p.positive i)) (sq_pos_of_pos (p.positive j))))

theorem sameStd {k d : ℕ} (p : Parameters k d) (i : Fin k) : std p i i = Real.sqrt 2*p.scale i := by
  rw [std,PhysicalSplit.pairScale,Real.coe_sqrt]
  push_cast
  rw [←two_mul,Real.sqrt_mul (by norm_num),Real.sqrt_sq (p.scale i).coe_nonneg]

def normCut (b : ℝ) (d n : ℕ) := 4*b*(Real.sqrt d+Real.sqrt (2*n))
def stdCap (b e : ℝ) := Real.sqrt 2*b*(1+8*e)

/-- The paper's norm cutoff covers the target noise, and a mean above the top
grid scale is far enough that the same central tail controls a false near edge. -/
theorem normGeometry (d r n : ℕ) {b e : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e) (he' : e ≤ 1/32)
    (hr : r ≤ d) : stdCap b e * noiseRadius r n ≤ normCut b d n ∧
    normCut b d n + stdCap b e*noiseRadius r n ≤ 32*b*(Real.sqrt d+Real.sqrt n) := by
  have t : Real.sqrt 2 ≤ 3/2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have s : stdCap b e ≤ 2*b := by
    unfold stdCap
    have h := mul_le_mul_of_nonneg_right t (show 0 ≤ 1+8*e by positivity)
    have ob : Real.sqrt 2*(1+8*e) ≤ 2 := by nlinarith only [h,he']
    nlinarith only [mul_le_mul_of_nonneg_left ob hb]
  have rs : Real.sqrt (r:ℝ) ≤ Real.sqrt (d:ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hr)
  have nr : Real.sqrt (n:ℝ) ≤ Real.sqrt (2*(n:ℝ)) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have nr' : Real.sqrt (2*(n:ℝ)) ≤ 2*Real.sqrt (n:ℝ) := by
    rw [Real.sqrt_mul (by norm_num)]
    gcongr
    linarith only [t]
  have bnd : stdCap b e*noiseRadius r n ≤ 4*b*(Real.sqrt d+Real.sqrt n) := by
    calc
      _ ≤ (2*b)*(2*(Real.sqrt d+Real.sqrt n)) := by unfold noiseRadius; gcongr
      _ = _ := by ring
  unfold normCut
  constructor
  · exact bnd.trans (by gcongr)
  · have nc := mul_le_mul_of_nonneg_left (add_le_add_left nr' (Real.sqrt d)) (by positivity : 0 ≤ 4*b)
    nlinarith only [bnd,nc,mul_nonneg hb (Real.sqrt_nonneg d),mul_nonneg hb (Real.sqrt_nonneg n)]

def risk (H m J n M : ℕ) (e α v : ℝ) :=
  let tag := Real.exp (-(m:ℝ)*e^2/16)
  let gauss := Real.exp (-(n:ℝ))
  max ((2*(H:ℝ)+1)*tag + gauss + (J+1:ℕ)*centerError n M v)
    (max α (max tag (max gauss (matchError n v))))

/-- Per-pair total failure probability after fixing the history, rotation and
trained subspaces. The training input is a deterministic residual assertion
only for admissible, positive-mass tags and their matched dyadic scales. -/
theorem freshPair {k d r m H J n M : ℕ} (p : Parameters k d) (Q : PhysicalSplit.Rotation d)
    (dim : (r+r)+m≤d) (mask : PhysicalMask.Mask m H)
    (good : mask.Good Q dim p n) (hsmall : mask.e ≤ 1/32)
    (K : Fin (J+1) → Submodule ℂ (TensorSpace r n)) (rank : Fin (J+1) → ℕ)
    (bases : ∀ i, OrthonormalBasis (Fin (rank i)) ℂ (K i)) (hM : ∀ i, rank i ≤ M)
    {S₀ w α : ℝ} (hS : 0 < S₀) (hw : 0 ≤ w) (ha : 0 ≤ α) (hwt : ∀ i, w ≤ p.weight i)
    (top : 32*mask.b*(Real.sqrt d+Real.sqrt n) ≤ S₀*2^J)
    (sep : ∀ i j, i≠j → mask.admissible p i j → S₀ ≤ ‖meanDiff p Q dim i j‖)
    (capture : ∀ i j, i≠j → mask.admissible p i j →
      w^2*α ≤ (p.weight i:ℝ)*p.weight j*mask.acceptance Q dim p i j →
      ∀ a : Fin (J+1), let u := scale (grid S₀ a) (meanDiff p Q dim i j)
      1 ≤ ‖u‖ → ‖u‖ ≤ 2 → ‖tensorPower n u-(K a).starProjection (tensorPower n u)‖^2 ≤
        (1/200:ℝ)^n*(‖u‖^2)^n) :
    (taggedPair p).real (EdgePanel.badPair
      (test (mask.screen Q dim) (observedSignal Q dim) (normCut mask.b d n) K (grid S₀))
      (mask.target p)) ≤ risk H m J n M mask.e α (stdCap mask.b mask.e/S₀) := by
  let scr := mask.screen Q dim
  let sig := observedSignal Q dim
  let B := normCut mask.b d n
  let T := test scr sig B K (grid S₀)
  let cap := stdCap mask.b mask.e
  let v := cap/S₀
  let err := risk H m J n M mask.e α v
  let tag := Real.exp (-(m:ℝ)*mask.e^2/16)
  let g := Real.exp (-(n:ℝ))
  have noise := normGeometry d r n good.hb.le good.he.le hsmall (by omega)
  have mt : Measurable T := testMeasurable scr (mask.screenMeasurable Q dim) sig
    (PhysicalSplit.signalDifferenceLaw Q good.orthogonal dim 0 0 1 1).measurable B _ _
  have law (i j) : MeasurePreserving sig (componentPair p i j) (sigLaw (meanDiff p Q dim i j) (std p i j)) :=
    PhysicalSplit.signalDifferenceLaw Q good.orthogonal dim (p.center i) (p.center j) (p.scale i) (p.scale j)
  have left : (2*(H:ℝ)+1)*tag+g+(J+1:ℕ)*centerError n M v ≤ err := le_max_left _ _
  have right : max α (max tag (max g (matchError n v))) ≤ err := le_max_right _ _
  have hr : α ≤ err := (le_max_left ..).trans right
  have hout : tag ≤ err := (le_max_left ..).trans ((le_max_right ..).trans right)
  have hfar : g ≤ err := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans right))
  have hten : matchError n v ≤ err := (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans right))
  apply aggregate p T mt (mask.target p) err (ha.trans hr)
  · intro i target
    have eq : meanDiff p Q dim i i = 0 := sub_self _
    have law₀ := law i i
    rw [eq] at law₀
    have tc : std p i i ≤ cap := by
      rw [sameStd]
      dsimp [cap,stdCap]
      calc
        _ ≤ Real.sqrt 2*(mask.b*(1+mask.e)) := by gcongr; exact target.2
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (by linarith [good.he]) (mul_nonneg (Real.sqrt_nonneg _) good.hb.le)
    apply (centeredGrid _ scr sig B _ K rank bases hM law₀ hS (positiveStd p i i)
      (div_le_div_of_nonneg_right tc hS.le) (mask.targetReject Q dim p n good i target) _).trans left
    exact (mul_le_mul_of_nonneg_right tc (show 0 ≤ noiseRadius r n by unfold noiseRadius; positivity)).trans noise.1
  · intro i j hij
    have ma := acceptScreen (componentPair p i j) scr sig B K (grid S₀)
    by_cases ad : mask.admissible p i j
    · by_cases rare : mask.acceptance Q dim p i j < α
      · exact ma.trans (rare.le.trans hr)
      have mass : w^2*α ≤ (p.weight i:ℝ)*p.weight j*mask.acceptance Q dim p i j := by
        rw [sq]
        gcongr <;> first | exact hwt _ | exact le_of_not_gt rare
      have capτ : std p i j ≤ cap := ad.2.2
      have var := div_le_div_of_nonneg_right capτ hS.le
      by_cases inGrid : ‖meanDiff p Q dim i j‖ ≤ S₀*2^(J+1)
      · obtain ⟨a,bound⟩ := gridMatched (meanDiff p Q dim i j) (positiveStd p i j) hS var
          (sep i j hij ad) inGrid K (capture i j hij ad mass)
        exact (acceptMatched _ scr sig B K (grid S₀) (law i j) a).trans (bound.trans hten)
      · apply (acceptNorm _ scr sig B K (grid S₀) (law i j)).trans ((farNorm _ (positiveStd p i j) _).trans hfar)
        calc
          _ ≤ B+cap*noiseRadius r n := add_le_add_left (mul_le_mul_of_nonneg_right capτ (by unfold noiseRadius; positivity)) _
          _ ≤ S₀*2^J := noise.2.trans top
          _ ≤ S₀*2^(J+1) := by gcongr <;> norm_num
          _ ≤ _ := le_of_not_ge inGrid
    · exact ma.trans ((mask.outsideAccept Q dim p n good i j ad).trans hout)

/-- A rotation retaining one third of each pair difference and the raw separation
promise imply the lower grid cutoff for every admissible tag. -/
theorem admissibleSeparation {k d r m H s R C : ℕ} (p : Parameters k d) (hp : p.Promised s R C)
    (Q : PhysicalSplit.Rotation d) (dim : (r+r)+m ≤ d) (mask : PhysicalMask.Mask m H)
    (hb : 0 ≤ mask.b) (width : Screen.lowerSlack mask.C*mask.e ≤ 1/2)
    (rotation : ∀ i j, i≠j → Parameters.dist₂ (p.center i) (p.center j)/3 ≤ ‖meanDiff p Q dim i j‖)
    {S₀ : ℝ} (scaleChoice : S₀ ≤ C*mask.b*Real.sqrt (Real.log ((s:ℝ)*R))/6)
    (i j : Fin k) (ne : i≠j) (ad : mask.admissible p i j) : S₀ ≤ ‖meanDiff p Q dim i j‖ := by
  have a : mask.b/2 ≤ (p.scale i:ℝ) := (by
    nlinarith only [mul_nonneg hb (sub_nonneg.mpr width)] :
    mask.b/2 ≤ mask.b*(1-Screen.lowerSlack mask.C*mask.e)).trans ad.1
  have b : (C:ℝ)*(mask.b/2)*Real.sqrt (Real.log ((s:ℝ)*R)) ≤
      C*max (p.scale i:ℝ) (p.scale j:ℝ)*Real.sqrt (Real.log ((s:ℝ)*R)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (a.trans (le_max_left _ _)) (Nat.cast_nonneg C)) (Real.sqrt_nonneg _)
  linarith only [scaleChoice,b.trans (hp.2.2 i j ne),rotation i j ne]

/-- The terminal grid index depends only on the public normalized cutoff,
dimension and tensor degree. The unknown common band scale cancels. -/
private theorem gridCap (d n : ℕ) (B₀ : ℝ) (hB : 1 ≤ B₀) (hn : 0 < n) :
    32*(Real.sqrt d+Real.sqrt n) ≤ (B₀*Real.sqrt n)*2^(32*(d+n+2)) := by
  have one : 1 ≤ Real.sqrt (n:ℝ) := (Real.one_le_sqrt).2 (by exact_mod_cast hn)
  have p : 1 ≤ B₀*Real.sqrt (n:ℝ) := one_le_mul_of_one_le_of_one_le hB one
  have dn (x : ℕ) : Real.sqrt (x:ℝ) ≤ x+1 := by
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith [sq_nonneg (x:ℝ), Nat.cast_nonneg (α:=ℝ) x]
  have step (j : ℕ) : (j:ℝ) ≤ 2^j := by
    have := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) j
    norm_num at this
    linarith
  calc
    32*(Real.sqrt d+Real.sqrt n) ≤ ((32*(d+n+2):ℕ):ℝ) := by push_cast; linarith only [dn d,dn n]
    _ ≤ _ := (step _).trans (le_mul_of_one_le_left (by positivity) p)

private theorem gridExists (d n : ℕ) (B₀ : ℝ) (hB : 1 ≤ B₀) (hn : 0 < n) :
    ∃ j : ℕ, 32*(Real.sqrt d+Real.sqrt n) ≤ (B₀*Real.sqrt n)*2^j :=
  ⟨_,gridCap d n B₀ hB hn⟩

def gridLast (d n : ℕ) (B₀ : ℝ) (hB : 1 ≤ B₀) (hn : 0 < n) :=
  Nat.find (gridExists d n B₀ hB hn)

theorem gridLastSpec (d n : ℕ) (B₀ : ℝ) (hB : 1 ≤ B₀) (hn : 0 < n) {b : ℝ} (hb : 0 < b) :
    let J := gridLast d n B₀ hB hn
    let S₀ := B₀*b*Real.sqrt n
    32*b*(Real.sqrt d+Real.sqrt n) ≤ S₀*2^J ∧
    (∀ i < J, S₀*2^i < 32*b*(Real.sqrt d+Real.sqrt n)) ∧ J ≤ 32*(d+n+2) := by
  intro J S₀
  have last := Nat.find_spec (gridExists d n B₀ hB hn)
  change 32*(Real.sqrt d+Real.sqrt n) ≤ B₀*Real.sqrt n*2^J at last
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left last hb.le]
  refine ⟨?_,?_⟩
  · intro i hi
    have h := lt_of_not_ge (Nat.find_min (gridExists d n B₀ hB hn) hi)
    dsimp [S₀]
    nlinarith only [mul_lt_mul_of_pos_left h hb]
  · exact Nat.find_min' (gridExists d n B₀ hB hn) (gridCap d n B₀ hB hn)


/-- Exponential failure for a matched tag with a positive coordinate standard
deviation and n*v² ≤ 1/128. -/
theorem matchErrorSmall (n : ℕ) (hn : 0 < n) {v : ℝ} (hv : 0 < v)
    (hs : v^2 ≤ 1/(128*(n:ℝ))) : matchError n v ≤ 5*Real.exp (-2*(n:ℝ)) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have nv := (le_div_iff₀ (by positivity : 0 < 128*(n:ℝ))).mp hs
  have term₁ : Real.exp (-1/(8*v^2)) ≤ Real.exp (-2*(n:ℝ)) :=
    Real.exp_le_exp.mpr ((div_le_iff₀ (by positivity : (0:ℝ)<8*v^2)).2 (by nlinarith only [nv]))
  have exp1 : Real.exp 1 ≤ 3 := by
    have e := Real.exp_bound' (x:=1) (n:=2) (by norm_num) le_rfl (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at e
    linarith
  have unit : Real.exp 3 ≤ 27 := calc
    _ = Real.exp 1 ^ (3:ℕ) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (3:ℝ)^3 := pow_le_pow_left₀ (Real.exp_pos _).le exp1 _
    _ = _ := by norm_num
  have base : (4/200:ℝ) ≤ Real.exp (-3) := by
    rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos 3)]
    norm_num; linarith
  have product : (4/200:ℝ)^n * Real.exp (2*(n:ℝ)^2*v^2) ≤ Real.exp (-2*(n:ℝ)) := calc
    _ ≤ (Real.exp (-3))^n * Real.exp (2*(n:ℝ)^2*v^2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) base n) (Real.exp_pos _).le
    _ = Real.exp ((n:ℝ)*(-3)+2*(n:ℝ)^2*v^2) := by rw [Real.exp_add,Real.exp_nat_mul]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left nv np.le, np.le])
  unfold matchError
  linarith only [term₁,product]

/-- Exponential failure for one centered scale, with a possibly exponentially
large retained rank. No independence between retained directions is needed. -/
theorem centerErrorSmall (n M : ℕ) {a v : ℝ} (hM : (M:ℝ) ≤ Real.exp (a*n))
    (hs : 8*(n:ℝ)*v^2 ≤ Real.exp (-(a+3))) :
    centerError n M v ≤ 4*Real.exp (-3*(n:ℝ)) := by
  have fac : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast n.factorial_le_pow
  calc
    centerError n M v ≤ 4*(M:ℝ)*(n:ℝ)^n*(8*v^2)^n := by unfold centerError; gcongr
    _ = 4*(M:ℝ)*(8*(n:ℝ)*v^2)^n := by
      rw [mul_assoc (4*(M:ℝ)),← mul_pow]
      ring_nf
    _ ≤ 4*Real.exp (a*n)*Real.exp (-(a+3))^n := by gcongr
    _ = 4*Real.exp (-3*(n:ℝ)) := by
      rw [← Real.exp_nat_mul, mul_assoc,← Real.exp_add]
      congr 2; ring

/-- Uniform variance cap for the lowest grid scale B₀ b √n. -/
theorem stdCapRatioSq {b e B : ℝ} {n : ℕ} (hb : 0 < b) (hB : 0 < B) (hn : 0 < n)
    (he : 0 ≤ e) (he' : e ≤ 1/32) :
    (stdCap b e/(B*b*Real.sqrt (n:ℝ)))^2 ≤ 4/(B^2*(n:ℝ)) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold stdCap
  rw [div_pow,mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt np.le,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have small : (1+8*e)^2 ≤ (5/4:ℝ)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg B) (sq_nonneg b)) np.le)
    (sub_nonneg.mpr small), mul_nonneg (mul_nonneg (sq_nonneg B) (sq_nonneg b)) np.le]

/-- A single integer multiplier of the first tensor scale can accommodate the
worst allowed exponential rank rate a. The multiplier is independent of the
unknown absolute band scale, all means, the grid size and the tensor degree. -/
theorem testScaleChoice (a : ℝ) : ∃ B : ℕ, 1 ≤ B ∧ 512 ≤ (B:ℝ)^2 ∧ 32*Real.exp (a+3) ≤ (B:ℝ)^2 := by
  obtain ⟨B,h⟩ := exists_nat_ge (max 512 (32*Real.exp (a+3)))
  have f : 512 ≤ (B:ℝ) := (le_max_left _ _).trans h
  have p : 1 ≤ (B:ℝ) := by linarith
  have sq : (B:ℝ) ≤ (B:ℝ)^2 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) B) (sub_nonneg.mpr p)]
  exact ⟨B,by exact_mod_cast p,f.trans sq,((le_max_right _ _).trans h).trans sq⟩

theorem riskExponential {n M : ℕ} (hn : 0 < n) {a b e B α : ℝ} (hb : 0 < b)
    (hB : 0 < B) (big : 512 ≤ B^2) (hbRank : 32*Real.exp (a+3) ≤ B^2)
    (he : 0 ≤ e) (he' : e ≤ 1/32) (rank : (M:ℝ) ≤ Real.exp (a*n)) (H m J : ℕ) :
    risk H m J n M e α (stdCap b e/(B*b*Real.sqrt n)) ≤
    max ((2*(H:ℝ)+1)*Real.exp (-(m:ℝ)*e^2/16) + Real.exp (-(n:ℝ)) +
      (J+1:ℕ)*(4*Real.exp (-3*(n:ℝ))))
      (max α (max (Real.exp (-(m:ℝ)*e^2/16)) (max (Real.exp (-(n:ℝ))) (5*Real.exp (-2*(n:ℝ)))))) := by
  let v := stdCap b e/(B*b*Real.sqrt (n:ℝ))
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have hv : 0 < v := by dsimp [v,stdCap]; positivity
  have vs := stdCapRatioSq hb hB hn he he'
  change v^2 ≤ _ at vs
  have vsmall : v^2 ≤ 1/(128*(n:ℝ)) := vs.trans ((div_le_div_iff₀ (by positivity) (by positivity)).2
    (by nlinarith only [mul_le_mul_of_nonneg_right big np.le]))
  have vns : 8*(n:ℝ)*v^2 ≤ Real.exp (-(a+3)) := by
    rw [Real.exp_neg,le_inv_comm₀ (by positivity) (Real.exp_pos _),←one_div,le_div_iff₀ (by positivity)]
    have t := (le_div_iff₀ (mul_pos (sq_pos_of_pos hB) np)).mp vs
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hB)).1
    nlinarith only [mul_le_mul_of_nonneg_left t (mul_nonneg (by norm_num : (0:ℝ)≤8) (Real.exp_pos (a+3)).le),hbRank]
  unfold risk
  change max (_ + ↑(J+1)*centerError n M v) (max _ (max _ (max _ (matchError n v)))) ≤ _
  exact max_le_max (add_le_add_left (mul_le_mul_of_nonneg_left (centerErrorSmall n M rank vns) (Nat.cast_nonneg _)) _)
    (max_le_max_left _ (max_le_max_left _ (max_le_max_left _ (matchErrorSmall n hn hv vsmall))))

private theorem logBudget {x C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (h : Real.log (C/ε) ≤ x) :
    C*Real.exp (-x) ≤ ε := by
  have h' := (Real.log_le_iff_le_exp (div_pos hC hε)).mp h
  rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  exact ((div_le_iff₀ hε).mp h').trans_eq (mul_comm _ _)

/-- Explicit logarithmic error allocation for a prescribed per-pair tolerance.
Multiplication by the number of pairs tested can be done afterward by EdgePanel. -/
theorem riskAtTolerance {n M H m J : ℕ} (hn : 0 < n) {a b e B α ε : ℝ} (hb : 0 < b)
    (hB : 0 < B) (big : 512 ≤ B^2) (hbRank : 32*Real.exp (a+3) ≤ B^2)
    (he : 0 ≤ e) (he' : e ≤ 1/32) (rank : (M:ℝ) ≤ Real.exp (a*n)) (hε : 0 < ε) (rare : α ≤ ε)
    (hdeg : Real.log (16*((J:ℝ)+1)/ε) ≤ n)
    (hdim : Real.log (4*(2*(H:ℝ)+1)/ε) ≤ m*e^2/16) :
    risk H m J n M e α (stdCap b e/(B*b*Real.sqrt n)) ≤ ε := by
  apply (riskExponential hn hb hB big hbRank he he' rank H m J).trans
  have a1 := logBudget (by positivity) hε hdeg
  have a2 := logBudget (by positivity) hε hdim
  rw [←neg_div,←neg_mul] at a2
  have e1 : 0 < Real.exp (-(n:ℝ)) := Real.exp_pos _
  have t1 : 0 < Real.exp (-(m:ℝ)*e^2/16) := Real.exp_pos _
  have e2 : Real.exp (-2*(n:ℝ)) ≤ Real.exp (-(n:ℝ)) := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have e3 : Real.exp (-3*(n:ℝ)) ≤ Real.exp (-(n:ℝ)) := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hj := mul_nonneg (Nat.cast_nonneg (α:=ℝ) J) e1.le
  have hh := mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) t1.le
  push_cast
  apply max_le
  · have e3' := mul_le_mul_of_nonneg_left e3 (by positivity : 0 ≤ ((J:ℝ)+1)*4)
    nlinarith only [a1,a2,e3',hj,e1.le]
  · exact max_le rare (max_le (by nlinarith only [a2,hh,t1.le]) (max_le
      (by nlinarith only [a1,hj,e1.le]) (by nlinarith only [e2,a1,hj,e1.le])))

end SeparatedGMM.PhysicalEdge
