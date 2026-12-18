import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projection loss, matched tests and component recovery

Deterministic parts of Sections 5 and 6 of the separated spherical GMM manuscript.
The statements expose the local training and test events as hypotheses. All
projections below are mathlib orthogonal projections on complex inner-product spaces.
-/

namespace SeparatedGMM.Capture

open scoped BigOperators InnerProductSpace

section Projection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The rank-one lower bound for a clipped conditional mean and the
    Rayleigh upper bound on discarded directions control its residual. -/
theorem discardedClippedMean (K : Submodule ℂ V) [K.HasOrthogonalProjection]
    (c : V) {ω a : ℝ} (hω : 0 < ω) (ha : 0 ≤ a)
    (hdom : ∀ v ∈ Kᗮ, ω * ‖⟪v, c⟫_ℂ‖ ^ 2 ≤ ω * a ^ 2 * ‖v‖ ^ 2) :
    ‖c - K.starProjection c‖ ≤ a := by
  let D := c - K.starProjection c
  have hD : D ∈ Kᗮ := K.sub_starProjection_mem_orthogonal c
  have hort : ⟪D, K.starProjection c⟫_ℂ = 0 :=
    K.starProjection_inner_eq_zero c _ (K.starProjection_apply_mem c)
  have hinner : ⟪D, D⟫_ℂ = ⟪D, c⟫_ℂ := by
    change ⟪D, c - K.starProjection c⟫_ℂ = _
    rw [inner_sub_right, hort, sub_zero]
  have h := hdom D hD
  rw [← hinner, ← inner_self_re_eq_norm, inner_self_eq_norm_sq] at h
  change ‖D‖ ≤ a
  by_cases hzero : ‖D‖ = 0
  · simpa [hzero] using ha
  have hpos := lt_of_le_of_ne (norm_nonneg D) (Ne.symm hzero)
  have hprod : (ω * ‖D‖ ^ 2) * ‖D‖ ^ 2 ≤ (ω * ‖D‖ ^ 2) * a ^ 2 := by
    nlinarith only [h]
  have hsq := (mul_le_mul_iff_right₀ (mul_pos hω (sq_pos_of_pos hpos))).mp hprod
  nlinarith only [hsq, ha, norm_nonneg D]

/-- Removing the clipping bias increases the discarded norm by at most
    another tolerance, since orthogonal projection is a contraction. -/
theorem discardedUnclippedMean (K : Submodule ℂ V) [K.HasOrthogonalProjection]
    (m c : V) {a : ℝ} (hclip : ‖c - K.starProjection c‖ ≤ a) (hbias : ‖m - c‖ ≤ a) :
    ‖m - K.starProjection m‖ ≤ 2 * a := by
  have h := Kᗮ.norm_starProjection_apply_le (m - c)
  rw [map_sub, K.starProjection_orthogonal_val, K.starProjection_orthogonal_val] at h
  have htri := norm_sub_norm_le (m - K.starProjection m) (c - K.starProjection c)
  linarith

/-- Squared loss splits exactly between the two successive projection stages. -/
theorem nestedProjectionLoss (small large : Submodule ℂ V)
    [small.HasOrthogonalProjection] [large.HasOrthogonalProjection]
    (hle : small ≤ large) (v : V) :
    ‖v - small.starProjection v‖ ^ 2 =
      ‖v - large.starProjection v‖ ^ 2 +
        ‖large.starProjection v - small.starProjection v‖ ^ 2 := by
  have horth := large.starProjection_inner_eq_zero v _
    (large.sub_mem (large.starProjection_apply_mem v) (hle (small.starProjection_apply_mem v)))
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  simpa [sub_add_sub_cancel, pow_two] using h

/-- One level of the recurrence, separating the inherited tensor loss from the
    newly discarded part. -/
theorem projectionLossStep (small large : Submodule ℂ V)
    [small.HasOrthogonalProjection] [large.HasOrthogonalProjection]
    (hle : small ≤ large) (v : V) {inherited a : ℝ}
    (hprev : ‖v - large.starProjection v‖ ^ 2 ≤ inherited)
    (hlocal : ‖large.starProjection v - small.starProjection v‖ ≤ 2 * a) :
    ‖v - small.starProjection v‖ ^ 2 ≤ inherited + 4 * a ^ 2 := by
  rw [nestedProjectionLoss small large hle v]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hlocal 2
  nlinarith only [hprev, hsq]

end Projection

/-- Accumulated error at each level, including the empty level. -/
theorem lossGeometricSum (E : ℕ → ℝ) {q δ : ℝ} (hq : 0 ≤ q) {n : ℕ}
    (hzero : E 0 = 0)
    (hstep : ∀ j < n, E (j + 1) ≤ q * E j + δ) :
    E n ≤ δ * ∑ j ∈ Finset.range n, q ^ j := by
  have hgeom (j : ℕ) :
      ∑ h ∈ Finset.range (j + 1), q ^ h = q * (∑ h ∈ Finset.range j, q ^ h) + 1 := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp [pow_succ']
  have bound (j : ℕ) (hj : j ≤ n) :
      E j ≤ δ * ∑ h ∈ Finset.range j, q ^ h := by
    induction j with
    | zero => simp [hzero]
    | succ j ih =>
      calc
        E (j + 1) ≤ q * E j + δ := hstep j hj
        _ ≤ q * (δ * ∑ h ∈ Finset.range j, q ^ h) + δ :=
          add_le_add_right (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj)) hq) _
        _ = δ * ∑ h ∈ Finset.range (j + 1), q ^ h := by rw [hgeom]; ring
  exact bound n le_rfl

/-- The manuscript's clipping tolerance, written using an ordinary square root. -/
noncomputable def clippingTolerance (n : ℕ) : ℝ :=
  Real.sqrt ((1 / 200 : ℝ) ^ n) / (4 * Real.sqrt (n : ℝ))

theorem clippingBudget {n : ℕ} (hn : 0 < n) :
    4 * clippingTolerance n ^ 2 * n = (1 / 200 : ℝ) ^ n / 4 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold clippingTolerance
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp [hn']

/-- The stated end-of-training relative loss for a matched scale. Here
    `q = ‖u‖²` and the input inequality is the one-step loss above. -/
theorem matchedCapture (E : ℕ → ℝ) {n : ℕ} {q : ℝ} (hn : 0 < n) (hq : 1 ≤ q)
    (hzero : E 0 = 0)
    (hstep : ∀ j < n, E (j + 1) ≤ q * E j + 4 * clippingTolerance n ^ 2) :
    E n ≤ (1 / 200 : ℝ) ^ n * q ^ n := by
  have hsum : (∑ j ∈ Finset.range n, q ^ j) ≤ n * q ^ n := by
    calc
      _ ≤ ∑ _j ∈ Finset.range n, q ^ n := Finset.sum_le_sum fun j hj =>
        pow_le_pow_right₀ hq (Nat.le_of_lt (Finset.mem_range.mp hj))
      _ = _ := by simp
  calc
    E n ≤ (4 * clippingTolerance n ^ 2) * ∑ j ∈ Finset.range n, q ^ j :=
      lossGeometricSum E (zero_le_one.trans hq) hzero hstep
    _ ≤ (4 * clippingTolerance n ^ 2 * n) * q ^ n := by
      rw [mul_assoc (4 * clippingTolerance n ^ 2)]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (1 / 200 : ℝ) ^ n * q ^ n := by
      rw [clippingBudget hn]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (zero_le_one.trans hq) _)
      linarith [show (0 : ℝ) ≤ (1 / 200 : ℝ) ^ n by positivity]

section Testing

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- In the matched test, `T,W` represent the two pure tensors, `r = ‖u‖`,
    and `c = ⟪u,w⟫`. The hypotheses specify their tensor identities and the
    two good noise events. The conclusion is the actual squared-norm test. -/
theorem matchedTestFires (K : Submodule ℂ V) [K.HasOrthogonalProjection]
    (T W : V) (n : ℕ) {r : ℝ} {c : ℂ} (hr : 1 ≤ r)
    (hnorm : ‖T‖ = r ^ n) (hpure : ⟪T, W⟫_ℂ = c ^ n)
    (hphase : r ^ 2 / 2 ≤ c.re)
    (hnoise : ‖⟪T - K.starProjection T, W⟫_ℂ‖ ≤
      (1 / 2 : ℝ) ^ n / 2 * (r ^ n) ^ 2) :
    (1 / 4 : ℝ) ^ n / 4 ≤ ‖K.starProjection W‖ ^ 2 := by
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hrn : 1 ≤ r ^ n := one_le_pow₀ hr
  have hrnp : 0 < r ^ n := pow_pos hrpos _
  have ha : 0 ≤ (1 / 2 : ℝ) ^ n / 2 := by positivity
  have hsignal := pow_le_pow_left₀ (by positivity : 0 ≤ r ^ 2 / 2)
    (hphase.trans (Complex.re_le_norm c)) n
  have hscale : (r ^ 2 / 2) ^ n = (1 / 2 : ℝ) ^ n * (r ^ n) ^ 2 := by
    rw [show r ^ 2 / 2 = (1 / 2 : ℝ) * r ^ 2 by ring, mul_pow,
      ← pow_mul, ← pow_mul, Nat.mul_comm 2 n]
  rw [hscale, ← norm_pow, ← hpure] at hsignal
  have horth := inner_eq_zero_symm.mp
    (K.starProjection_inner_eq_zero W _ (K.starProjection_apply_mem T))
  rw [inner_sub_right, sub_eq_zero] at horth
  have hsplit : ⟪T - K.starProjection T, W⟫_ℂ + ⟪K.starProjection T, K.starProjection W⟫_ℂ =
      ⟪T, W⟫_ℂ := by rw [← horth, inner_sub_left, sub_add_cancel]
  have hbound : ‖⟪T, W⟫_ℂ‖ ≤ ‖⟪T - K.starProjection T, W⟫_ℂ‖ +
      r ^ n * ‖K.starProjection W‖ := by
    calc
      _ = ‖⟪T - K.starProjection T, W⟫_ℂ + ⟪K.starProjection T, K.starProjection W⟫_ℂ‖ :=
        congrArg norm hsplit.symm
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          ((K.norm_starProjection_apply_le T).trans_eq hnorm) (norm_nonneg _))) _)
  have hprod : r ^ n * ((1 / 2 : ℝ) ^ n / 2 * r ^ n) ≤ r ^ n * ‖K.starProjection W‖ := by
    nlinarith only [hsignal, hnoise, hbound]
  have htest : (1 / 2 : ℝ) ^ n / 2 ≤ ‖K.starProjection W‖ := by
    calc
      _ ≤ (1 / 2 : ℝ) ^ n / 2 * r ^ n := le_mul_of_one_le_right ha hrn
      _ ≤ _ := (mul_le_mul_iff_right₀ hrnp).mp hprod
  calc
    (1 / 4 : ℝ) ^ n / 4 = ((1 / 2 : ℝ) ^ n / 2) ^ 2 := by
      rw [div_pow ((1 / 2 : ℝ) ^ n) 2 2, ← pow_mul, Nat.mul_comm n 2, pow_mul]
      norm_num
    _ ≤ _ := pow_le_pow_left₀ ha htest 2

end Testing

section CoordinateTensors

/-- Full tensor power in the orthonormal coordinate basis indexed by words. -/
noncomputable def tensorPower {r : ℕ} (n : ℕ) (u : EuclideanSpace ℂ (Fin r)) :
    EuclideanSpace ℂ (Fin n → Fin r) :=
  WithLp.toLp 2 (fun p => ∏ j, u (p j))

/-- Coordinates of the tensor space of order `j` on `r` signal coordinates. -/
abbrev TensorSpace (r j : ℕ) := EuclideanSpace ℂ (Fin j → Fin r)

private theorem sumWordsSucc {r j : ℕ} {A : Type*} [AddCommMonoid A]
    (f : (Fin (j + 1) → Fin r) → A) :
    (∑ p, f p) = ∑ i : Fin r, ∑ p : Fin j → Fin r, f (Fin.cons i p) := by
  let e := Fin.consEquiv (fun _ : Fin (j + 1) => Fin r)
  calc
    _ = ∑ t : Fin r × (Fin j → Fin r), f (e t) := (e.sum_comp f).symm
    _ = _ := Fintype.sum_prod_type _

/-- Fix the newly added tensor index to one coordinate. -/
noncomputable def tensorSlice {r j : ℕ} (x : TensorSpace r (j + 1)) (i : Fin r) :
    TensorSpace r j := WithLp.toLp 2 (fun p => x (Fin.cons i p))

/-- Multiply the preceding tensor by the newly added vector. -/
noncomputable def tensorExtend {r j : ℕ} (u : EuclideanSpace ℂ (Fin r)) (x : TensorSpace r j) :
    TensorSpace r (j + 1) := WithLp.toLp 2 (fun p => u (p 0) * x (Fin.tail p))

private theorem sliceExtend {r j : ℕ} (u : EuclideanSpace ℂ (Fin r)) (x : TensorSpace r j)
    (i : Fin r) : tensorSlice (tensorExtend u x) i = u i • x := by
  ext p
  simp only [tensorSlice, tensorExtend, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Fin.cons_zero (α := fun _ : Fin (j + 1) => Fin r) i p,
    Fin.tail_cons (α := fun _ : Fin (j + 1) => Fin r) i p]

private theorem extendSub {r j : ℕ} (u : EuclideanSpace ℂ (Fin r)) (x y : TensorSpace r j) :
    tensorExtend u (x - y) = tensorExtend u x - tensorExtend u y := by
  ext p
  simp [tensorExtend, mul_sub]

private theorem powerSucc {r j : ℕ} (u : EuclideanSpace ℂ (Fin r)) :
    tensorPower (j + 1) u = tensorExtend u (tensorPower j u) := by
  ext p
  simp [tensorPower, tensorExtend, Fin.prod_univ_succ, Fin.tail]

private theorem innerSlices {r j : ℕ} (x y : TensorSpace r (j + 1)) :
    ⟪x, y⟫_ℂ = ∑ i, ⟪tensorSlice x i, tensorSlice y i⟫_ℂ := by
  simp only [PiLp.inner_apply, tensorSlice, PiLp.toLp_apply]
  exact sumWordsSucc _

theorem normSqTensorExtend {r j : ℕ} (u : EuclideanSpace ℂ (Fin r)) (x : TensorSpace r j) :
    ‖tensorExtend u x‖ ^ 2 = ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
  have h (v : TensorSpace r (j + 1)) :
      ‖v‖ ^ 2 = ∑ i, ‖tensorSlice v i‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, tensorSlice, PiLp.toLp_apply]
    exact sumWordsSucc _
  rw [h, EuclideanSpace.norm_sq_eq u, Finset.sum_mul]
  simp only [sliceExtend, norm_smul, mul_pow]

/-- The tensor-product subspace `H ⊗ ℂʳ`, characterized by its coordinate slices. -/
noncomputable def liftedSpace {r j : ℕ} (H : Submodule ℂ (TensorSpace r j)) :
    Submodule ℂ (TensorSpace r (j + 1)) where
  carrier := {v | ∀ i, tensorSlice v i ∈ H}
  zero_mem' := by intro i; exact H.zero_mem
  add_mem' := by intro v w hv hw i; exact H.add_mem (hv i) (hw i)
  smul_mem' := by intro c v hv i; exact H.smul_mem c (hv i)

/-- Projection before compression acts on the previous tensor factor. -/
theorem projectExtendedTensor {r j : ℕ} (H : Submodule ℂ (TensorSpace r j))
    [H.HasOrthogonalProjection] [(liftedSpace H).HasOrthogonalProjection]
    (u : EuclideanSpace ℂ (Fin r)) (x : TensorSpace r j) :
    (liftedSpace H).starProjection (tensorExtend u x) =
      tensorExtend u (H.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · intro i
    rw [sliceExtend]
    exact H.smul_mem _ (H.starProjection_apply_mem x)
  · intro w hw
    rw [← extendSub, innerSlices]
    apply Finset.sum_eq_zero
    intro i _
    rw [sliceExtend, inner_smul_left, H.starProjection_inner_eq_zero x _ (hw i), mul_zero]

/-- End-to-end deterministic capture in full tensor coordinates. The input
    training event bounds only the newly discarded part at each level. -/
theorem tensorCapture {r n : ℕ} (hn : 0 < n) (u : EuclideanSpace ℂ (Fin r)) (hu : 1 ≤ ‖u‖)
    (H : (j : ℕ) → Submodule ℂ (TensorSpace r j)) [∀ j, (H j).HasOrthogonalProjection]
    [∀ j, (liftedSpace (H j)).HasOrthogonalProjection]
    (hzero : tensorPower 0 u ∈ H 0)
    (hnested : ∀ j < n, H (j + 1) ≤ liftedSpace (H j))
    (hlocal : ∀ j < n, ‖tensorExtend u ((H j).starProjection (tensorPower j u)) -
      (H (j + 1)).starProjection (tensorPower (j + 1) u)‖ ≤ 2 * clippingTolerance n) :
    ‖tensorPower n u - (H n).starProjection (tensorPower n u)‖ ^ 2 ≤
      (1 / 200 : ℝ) ^ n * (‖u‖ ^ 2) ^ n := by
  apply matchedCapture (fun j => ‖tensorPower j u - (H j).starProjection (tensorPower j u)‖ ^ 2)
    hn (one_le_pow₀ hu)
  · rw [(H 0).starProjection_eq_self_iff.mpr hzero]; simp
  · intro j hj
    apply projectionLossStep (H (j + 1)) (liftedSpace (H j)) (hnested j hj)
    · rw [powerSucc, projectExtendedTensor, ← extendSub, normSqTensorExtend]
    · have hproj : (liftedSpace (H j)).starProjection (tensorPower (j + 1) u) =
          tensorExtend u ((H j).starProjection (tensorPower j u)) := by
        rw [powerSucc, projectExtendedTensor]
      rw [hproj]
      exact hlocal j hj

theorem innerTensorPower {r : ℕ} (n : ℕ) (u w : EuclideanSpace ℂ (Fin r)) :
    ⟪tensorPower n u, tensorPower n w⟫_ℂ = ⟪u, w⟫_ℂ ^ n := by
  classical
  simp only [PiLp.inner_apply, tensorPower, PiLp.toLp_apply, RCLike.inner_apply,
    map_prod, Fintype.sum_pow, Finset.prod_mul_distrib]

theorem normTensorPower {r : ℕ} (n : ℕ) (u : EuclideanSpace ℂ (Fin r)) :
    ‖tensorPower n u‖ = ‖u‖ ^ n := by
  apply (sq_eq_sq₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)).mp
  calc
    ‖tensorPower n u‖ ^ 2 = ‖⟪tensorPower n u, tensorPower n u⟫_ℂ‖ :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans (inner_self_re_eq_norm _)
    _ = (‖u‖ ^ 2) ^ n := by
      rw [innerTensorPower, norm_pow, ← inner_self_re_eq_norm, inner_self_eq_norm_sq]
    _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 n]

/-- For the actual tensor feature, only the two observed noise-event bounds
    and the matched-scale norm lower bound are needed. -/
theorem matchedTensorTest {r : ℕ} (n : ℕ) (u w : EuclideanSpace ℂ (Fin r))
    (K : Submodule ℂ (EuclideanSpace ℂ (Fin n → Fin r))) [K.HasOrthogonalProjection]
    (hu : 1 ≤ ‖u‖) (hphase : ‖u‖ ^ 2 / 2 ≤ (⟪u, w⟫_ℂ).re)
    (hnoise : ‖⟪tensorPower n u - K.starProjection (tensorPower n u), tensorPower n w⟫_ℂ‖ ≤
      (1 / 2 : ℝ) ^ n / 2 * (‖u‖ ^ n) ^ 2) :
    (1 / 4 : ℝ) ^ n / 4 ≤ ‖K.starProjection (tensorPower n w)‖ ^ 2 :=
  matchedTestFires K _ _ n hu (normTensorPower n u) (innerTensorPower n u w) hphase hnoise

end CoordinateTensors

section Components

variable {V L : Type*} (G : SimpleGraph V) (label : V → L)

/-- Purity survives the transitive closure taken when forming connected components. -/
theorem labelEqOfReachable
    (hpure : ∀ ⦃v w⦄, G.Adj v w → label v = label w)
    {v w : V} (h : G.Reachable v w) : label v = label w := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hpure h).trans ih

/-- The component containing a target point equals its whole label fiber,
    including the singleton case. Other labels only require edge purity. -/
theorem targetComponentIff
    (hpure : ∀ ⦃v w⦄, G.Adj v w → label v = label w)
    (i : L) (hclique : ∀ ⦃v w⦄, label v = i → label w = i → v ≠ w → G.Adj v w)
    {v : V} (hv : label v = i) (w : V) :
    G.connectedComponentMk v = G.connectedComponentMk w ↔ label w = i := by
  constructor
  · intro h
    exact (labelEqOfReachable G label hpure (SimpleGraph.ConnectedComponent.exact h)).symm.trans hv
  · intro hw
    by_cases h : v = w
    · exact congrArg _ h
    · exact SimpleGraph.ConnectedComponent.sound (hclique hv hw h).reachable

/-- After deduplication with pure edges, a clique for every label and label
    coverage, connected components correspond bijectively to all labels. -/
noncomputable def componentEquivLabels
    (hpure : ∀ ⦃v w⦄, G.Adj v w → label v = label w)
    (hclique : ∀ ⦃v w⦄, label v = label w → v ≠ w → G.Adj v w)
    (hcover : Function.Surjective label) : G.ConnectedComponent ≃ L := by
  let f : G.ConnectedComponent → L :=
    Quot.lift label (fun _ _ h => labelEqOfReachable G label hpure h)
  apply Equiv.ofBijective f
  constructor
  · intro a b
    refine Quot.induction_on₂ a b ?_
    intro v w hvw
    change label v = label w at hvw
    by_cases heq : v = w
    · exact congrArg G.connectedComponentMk heq
    · exact SimpleGraph.ConnectedComponent.sound (hclique hvw heq).reachable
  · intro i
    obtain ⟨v, hv⟩ := hcover i
    exact ⟨G.connectedComponentMk v, hv⟩

end Components

end SeparatedGMM.Capture
