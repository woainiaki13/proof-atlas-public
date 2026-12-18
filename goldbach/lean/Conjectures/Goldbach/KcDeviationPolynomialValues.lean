import Mathlib
import Conjectures.Goldbach.KcDeviationSquaresCount
import Conjectures.Goldbach.KcDeviationPolynomialValues.WeightedMeanValue
import Conjectures.Cuts.Task157a2f6b200deda9a95f7a2e
import Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b

-- Circle moment identities adapted from KcDeviationNearPointAccuracy by socralee.
namespace KcPolyMoment

/-- Number of pairs (x, y) of s-tuples from T with equal sums of e-values. -/

def solCount (s : ℕ) (T : Finset ℕ) (e : ℕ → ℕ) : ℕ :=

  ((Fintype.piFinset (fun _ : Fin s => T) ×ˢ Fintype.piFinset (fun _ : Fin s => T)).filter

    (fun xy => ∑ i, e (xy.1 i) = ∑ i, e (xy.2 i))).card


theorem circle_fourier_integrable (k : ℤ) (c : ℂ) :

    MeasureTheory.Integrable (fun α : AddCircle (1:ℝ) => c * fourier (T := (1:ℝ)) k α)

      AddCircle.haarAddCircle :=

  (continuous_const.mul (fourier (T := (1:ℝ)) k).continuous).integrable_of_hasCompactSupport

    (HasCompactSupport.of_compactSpace _)


theorem circle_integral_term (k : ℤ) (c : ℂ) :

    ∫ α : AddCircle (1:ℝ), c * fourier (T := (1:ℝ)) k α ∂AddCircle.haarAddCircle = if k = 0 then c else 0 := by

  rw [MeasureTheory.integral_const_mul, KcSq.integral_fourier_eq]

  split_ifs <;> simp


theorem circle_fourier_sum {ι : Type*} (S : Finset ι) (g : ι → ℤ) (α : AddCircle (1:ℝ)) :

    ∏ i ∈ S, fourier (g i) α = fourier (∑ i ∈ S, g i) α := by

  classical

  induction S using Finset.induction_on with

  | empty => simp

  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, fourier_add]


theorem circle_pow_pointwise (s : ℕ) (T : Finset ℕ) (u : ℕ → ℂ) (α : AddCircle (1:ℝ)) :

    ((‖KcSq.kPoly T u α‖ ^ (2 * s) : ℝ) : ℂ) =

      ∑ xy ∈ Fintype.piFinset (fun _ : Fin s => T) ×ˢ Fintype.piFinset (fun _ : Fin s => T),

        ((∏ i, u (xy.1 i)) * ∏ i, (starRingEnd ℂ) (u (xy.2 i))) *

          fourier ((∑ i, (xy.2 i : ℤ)) - ∑ i, (xy.1 i : ℤ)) α := by

  classical

  have hz : ((‖KcSq.kPoly T u α‖ ^ (2 * s) : ℝ) : ℂ) =

      (KcSq.kPoly T u α) ^ s * ((starRingEnd ℂ) (KcSq.kPoly T u α)) ^ s := by

    rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]

    push_cast

    ring

  have hc : (starRingEnd ℂ) (KcSq.kPoly T u α) =

      ∑ n ∈ T, (starRingEnd ℂ) (u n) * fourier (n:ℤ) α := by

    unfold KcSq.kPoly

    rw [map_sum]

    refine Finset.sum_congr rfl (fun n _ => ?_)

    rw [map_mul, fourier_neg, Complex.conj_conj]

  have h1 : (KcSq.kPoly T u α) ^ s = ∑ x ∈ Fintype.piFinset (fun _ : Fin s => T),

      (∏ i, u (x i)) * fourier (-(∑ i, (x i : ℤ))) α := by

    have e : (KcSq.kPoly T u α) ^ s = ∏ _i : Fin s, ∑ n ∈ T, u n * fourier (-(n:ℤ)) α := by

      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

      rfl

    rw [e, Finset.prod_univ_sum]

    refine Finset.sum_congr rfl (fun x _ => ?_)

    rw [Finset.prod_mul_distrib, circle_fourier_sum, Finset.sum_neg_distrib]

  have h2 : ((starRingEnd ℂ) (KcSq.kPoly T u α)) ^ s =

      ∑ y ∈ Fintype.piFinset (fun _ : Fin s => T),

        (∏ i, (starRingEnd ℂ) (u (y i))) * fourier (∑ i, (y i : ℤ)) α := by

    have e : ((starRingEnd ℂ) (KcSq.kPoly T u α)) ^ s =

        ∏ _i : Fin s, ∑ n ∈ T, (starRingEnd ℂ) (u n) * fourier (n:ℤ) α := by

      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hc]

    rw [e, Finset.prod_univ_sum]

    refine Finset.sum_congr rfl (fun x _ => ?_)

    rw [Finset.prod_mul_distrib, circle_fourier_sum]

  rw [hz, h1, h2, Finset.sum_mul_sum, ← Finset.sum_product']

  refine Finset.sum_congr rfl (fun xy _ => ?_)

  rw [sub_eq_add_neg, add_comm, fourier_add]

  ring


theorem circle_moment (s : ℕ) (T : Finset ℕ) (u : ℕ → ℂ) (hu : ∀ n ∈ T, ‖u n‖ ≤ 1) :

    (∫ α, ‖KcSq.kPoly T u α‖ ^ (2 * s) ∂AddCircle.haarAddCircle) ≤ (solCount s T id : ℝ) := by

  classical

  have hI : ((∫ α, ‖KcSq.kPoly T u α‖ ^ (2 * s) ∂AddCircle.haarAddCircle : ℝ) : ℂ) =

      ∑ xy ∈ (Fintype.piFinset (fun _ : Fin s => T) ×ˢ Fintype.piFinset (fun _ : Fin s => T)).filter

          (fun xy => ∑ i, id (xy.1 i) = ∑ i, id (xy.2 i)),

        ((∏ i, u (xy.1 i)) * ∏ i, (starRingEnd ℂ) (u (xy.2 i))) := by

    rw [← integral_complex_ofReal]

    have hfun := funext (fun α => circle_pow_pointwise s T u α)

    rw [hfun, MeasureTheory.integral_finsetSum _ (fun xy _ => circle_fourier_integrable _ _),

      Finset.sum_filter]

    refine Finset.sum_congr rfl (fun xy _ => ?_)

    rw [circle_integral_term]

    have key : (∑ i, (xy.2 i : ℤ)) - ∑ i, (xy.1 i : ℤ) = 0 ↔

        ∑ i, id (xy.1 i) = ∑ i, id (xy.2 i) := by

      simp only [id]

      rw [sub_eq_zero, ← Nat.cast_sum, ← Nat.cast_sum, Nat.cast_inj, eq_comm]

    split_ifs with h1 h2 h2

    · rfl

    · exact absurd (key.mp h1) h2

    · exact absurd (key.mpr h2) h1

    · rfl

  have hle : (∫ α, ‖KcSq.kPoly T u α‖ ^ (2 * s) ∂AddCircle.haarAddCircle) ≤

      ‖((∫ α, ‖KcSq.kPoly T u α‖ ^ (2 * s) ∂AddCircle.haarAddCircle : ℝ) : ℂ)‖ := by

    rw [Complex.norm_real]

    exact le_abs_self _

  refine hle.trans ?_

  rw [hI]

  refine (norm_sum_le _ _).trans ?_

  unfold solCount

  rw [Finset.card_eq_sum_ones]

  push_cast

  apply Finset.sum_le_sum

  intro xy hxy

  obtain ⟨hx, hy⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hxy).1

  rw [Fintype.mem_piFinset] at hx hy

  rw [norm_mul, norm_prod, norm_prod]

  have a1 : ∏ i, ‖u (xy.1 i)‖ ≤ 1 :=

    Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hu _ (hx i))

  have a2 : ∏ i, ‖(starRingEnd ℂ) (u (xy.2 i))‖ ≤ 1 :=

    Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => by rw [RCLike.norm_conj]; exact hu _ (hy i))

  have n2 : 0 ≤ ∏ i, ‖(starRingEnd ℂ) (u (xy.2 i))‖ := Finset.prod_nonneg (fun i _ => norm_nonneg _)

  exact (mul_le_mul a1 a2 n2 zero_le_one).trans_eq (one_mul 1)


theorem circle_tangent (q : ℕ) (x t : ℝ) (hx : 0 ≤ x) (ht : 0 < t) :

    ((q:ℝ) + 1) * t ^ q * x - (q:ℝ) * t ^ (q + 1) ≤ x ^ (q + 1) := by

  have hb := one_add_mul_le_pow (a := x / t - 1)

    (by have : 0 ≤ x / t := div_nonneg hx ht.le; linarith) (q + 1)

  rw [add_sub_cancel, div_pow, le_div_iff₀ (pow_pos ht _)] at hb

  have e : (1 + ((q + 1 : ℕ) : ℝ) * (x / t - 1)) * t ^ (q + 1) =

      ((q:ℝ) + 1) * t ^ q * x - (q:ℝ) * t ^ (q + 1) := by

    have htn : t ≠ 0 := ht.ne'

    push_cast

    field_simp

    ring

  linarith


theorem circle_holder (g h : AddCircle (1:ℝ) → ℝ) (M : ℝ) (q : ℕ)

    (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x) (hhM : ∀ x, h x ≤ M)

    (hgi : MeasureTheory.Integrable g AddCircle.haarAddCircle)

    (hghi : MeasureTheory.Integrable (fun x => g x * h x) AddCircle.haarAddCircle)

    (hgpi : MeasureTheory.Integrable (fun x => g x * h x ^ (q + 1)) AddCircle.haarAddCircle) :

    (∫ x, g x * h x ∂AddCircle.haarAddCircle) ^ (q + 1) ≤

      (∫ x, g x ∂AddCircle.haarAddCircle) ^ q *

        ∫ x, g x * h x ^ (q + 1) ∂AddCircle.haarAddCircle := by

  set A := ∫ x, g x ∂AddCircle.haarAddCircle with hA

  set I := ∫ x, g x * h x ∂AddCircle.haarAddCircle with hI

  set J := ∫ x, g x * h x ^ (q + 1) ∂AddCircle.haarAddCircle with hJ

  have hA0 : 0 ≤ A := MeasureTheory.integral_nonneg hg0

  have hI0 : 0 ≤ I := MeasureTheory.integral_nonneg (fun x => mul_nonneg (hg0 x) (hh0 x))

  have hJ0 : 0 ≤ J := MeasureTheory.integral_nonneg

    (fun x => mul_nonneg (hg0 x) (pow_nonneg (hh0 x) _))

  have hIM : I ≤ M * A := by

    rw [hA, ← MeasureTheory.integral_const_mul]

    refine MeasureTheory.integral_mono hghi (hgi.const_mul M) (fun x => ?_)

    change g x * h x ≤ M * g x

    rw [mul_comm M]

    exact mul_le_mul_of_nonneg_left (hhM x) (hg0 x)

  rcases hI0.lt_or_eq with hIp | hIz

  · have hAp : 0 < A := by

      rcases hA0.lt_or_eq with h' | h'

      · exact h'

      · rw [← h', mul_zero] at hIM

        linarith

    set t := I / A with ht

    have htp : 0 < t := div_pos hIp hAp

    have hpt : ∀ x, ((q:ℝ) + 1) * t ^ q * (g x * h x) - (q:ℝ) * t ^ (q + 1) * g x ≤

        g x * h x ^ (q + 1) := by

      intro x

      have := mul_le_mul_of_nonneg_left (circle_tangent q (h x) t (hh0 x) htp) (hg0 x)

      nlinarith [this]

    have hint := MeasureTheory.integral_mono

      ((hghi.const_mul (((q:ℝ) + 1) * t ^ q)).sub (hgi.const_mul ((q:ℝ) * t ^ (q + 1))))

      hgpi hpt

    simp only [Pi.sub_apply] at hint

    rw [MeasureTheory.integral_sub (hghi.const_mul _) (hgi.const_mul _),

      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hint

    have htA : t * A = I := by rw [ht]; field_simp

    have hJt : t ^ q * I ≤ J := by

      have e : (q:ℝ) * t ^ (q + 1) * A = (q:ℝ) * t ^ q * I := by rw [← htA]; ring

      rw [← hI, ← hA, ← hJ] at hint

      nlinarith [hint, e]

    calc I ^ (q + 1) = (t * A) ^ q * I := by rw [htA]; ring

      _ = A ^ q * (t ^ q * I) := by ring

      _ ≤ A ^ q * J := mul_le_mul_of_nonneg_left hJt (pow_nonneg hA0 _)

  · rw [← hIz, zero_pow (Nat.succ_ne_zero q)]

    exact mul_nonneg (pow_nonneg hA0 _) hJ0

end KcPolyMoment

namespace KcPolyDev

open MeasureTheory

private theorem product_moment (D S : AddCircle (1 : ℝ) → ℂ) (A : ℝ) (s : ℕ)
    (hs : 1 ≤ s) (T : Finset ℕ)
    (hD : MemLp D 2 AddCircle.haarAddCircle) (hS : MemLp S 2 AddCircle.haarAddCircle)
    (hA : ∀ t, ‖D t‖ ≤ A) :
    (∑ n ∈ T, ‖fourierCoeff (fun t => D t * S t) (n : ℤ)‖) ^ (2 * s) ≤
      (∫ t, ‖S t‖ ^ 2 ∂AddCircle.haarAddCircle) ^ s *
      ((∫ t, ‖D t‖ ^ 2 ∂AddCircle.haarAddCircle) ^ (s - 1) *
        (A ^ 2 * (KcPolyMoment.solCount s T id : ℝ))) := by
  classical
  let μ := AddCircle.haarAddCircle (T := (1 : ℝ))
  let G := fun t => D t * S t
  have hG : Integrable G μ := hD.integrable_mul hS
  choose w hw1 hw2 using KcSq.duality_unit
  let u := fun n : ℕ => w (fourierCoeff G (n : ℤ))
  let K := KcSq.kPoly T u
  have hKc : Continuous K := KcSq.kPoly_continuous T u
  have hKb : ∀ t, ‖K t‖ ≤ T.card := KcSq.kPoly_norm_le T u (fun n _ => hw1 _)
  have hM : (∫ t, ‖K t‖ ^ (2 * s) ∂μ) ≤ (KcPolyMoment.solCount s T id : ℝ) :=
    KcPolyMoment.circle_moment s T u (fun n _ => hw1 _)
  have hsum : ((∑ n ∈ T, ‖fourierCoeff G (n : ℤ)‖ : ℝ) : ℂ) = ∫ t, K t * G t ∂μ := by
    rw [← KcSq.coeff_pairing T u G hG]
    push_cast
    exact Finset.sum_congr rfl fun n _ => (hw2 _).symm
  have hS0 : 0 ≤ ∑ n ∈ T, ‖fourierCoeff G (n : ℤ)‖ := Finset.sum_nonneg fun n _ => norm_nonneg _
  have hle : ∑ n ∈ T, ‖fourierCoeff G (n : ℤ)‖ ≤ ∫ t, (‖D t‖ * ‖K t‖) * ‖S t‖ ∂μ := by
    calc _ = ‖((∑ n ∈ T, ‖fourierCoeff G (n : ℤ)‖ : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hS0]
      _ ≤ _ := by
        rw [hsum]
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        congr 1
        funext t
        simp only [G, norm_mul]
        ring
  have hf : MemLp (fun t => ‖D t‖ * ‖K t‖) 2 μ := by
    refine MemLp.of_le_mul (c := (T.card : ℝ)) hD.norm
      (hD.norm.aestronglyMeasurable.mul hKc.norm.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall (fun t => ?_)
    rw [norm_mul, norm_norm, norm_norm, mul_comm (T.card : ℝ)]
    exact mul_le_mul_of_nonneg_left (hKb t) (norm_nonneg _)
  have hInt1 : Integrable (fun t => ‖D t‖ ^ 2 * ‖K t‖ ^ 2) μ := by
    simpa only [← mul_pow] using hf.integrable_sq
  have hIntD := hD.norm.integrable_sq
  have hIntK : Integrable (fun t => ‖K t‖ ^ (2 * s)) μ :=
    (hKc.norm.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInt2 : Integrable (fun t => ‖D t‖ ^ 2 * ‖K t‖ ^ (2 * s)) μ := by
    apply Integrable.mono_nonneg (hIntK.const_mul (A ^ 2))
      ((hD.norm.aestronglyMeasurable.pow _).mul (hKc.norm.pow _).aestronglyMeasurable)
    · exact Filter.Eventually.of_forall fun t => mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _)
    · refine Filter.Eventually.of_forall fun t => ?_
      change ‖D t‖ ^ 2 * ‖K t‖ ^ (2 * s) ≤ A ^ 2 * ‖K t‖ ^ (2 * s)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hA t) 2)
        (pow_nonneg (norm_nonneg _) _)
  have hcs := KcSq.integral_mul_sq_le (fun t => ‖D t‖ * ‖K t‖) (fun t => ‖S t‖) hf hS.norm
  simp_rw [mul_pow] at hcs
  have hH := KcPolyMoment.circle_holder (fun t => ‖D t‖ ^ 2) (fun t => ‖K t‖ ^ 2) ((T.card : ℝ) ^ 2)
    (s - 1) (fun t => sq_nonneg _) (fun t => sq_nonneg _)
    (fun t => pow_le_pow_left₀ (norm_nonneg _) (hKb t) _) hIntD hInt1
    (by simpa only [← pow_mul, Nat.sub_add_cancel hs] using hInt2)
  simp_rw [← pow_mul, Nat.sub_add_cancel hs] at hH
  have hBig : (∫ t, ‖D t‖ ^ 2 * ‖K t‖ ^ (2 * s) ∂μ) ≤ A ^ 2 * (KcPolyMoment.solCount s T id : ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hM (sq_nonneg _))
    rw [← integral_const_mul]
    exact integral_mono hInt2 (hIntK.const_mul _) fun t =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hA t) _) (by positivity)
  have hD0 : 0 ≤ ∫ t, ‖D t‖ ^ 2 ∂μ := integral_nonneg fun t => sq_nonneg _
  have hSg0 : 0 ≤ ∫ t, ‖S t‖ ^ 2 ∂μ := integral_nonneg fun t => sq_nonneg _
  change (∑ n ∈ T, ‖fourierCoeff G (n : ℤ)‖) ^ (2 * s) ≤ _
  rw [pow_mul]
  calc _ ≤ (((∫ t, (‖D t‖ * ‖K t‖) * ‖S t‖ ∂μ) ^ 2)) ^ s :=
        pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hS0 hle 2) s
    _ ≤ (((∫ t, ‖D t‖ ^ 2 * ‖K t‖ ^ 2 ∂μ) * (∫ t, ‖S t‖ ^ 2 ∂μ))) ^ s :=
        pow_le_pow_left₀ (sq_nonneg _) hcs s
    _ = (∫ t, ‖S t‖ ^ 2 ∂μ) ^ s * (∫ t, ‖D t‖ ^ 2 * ‖K t‖ ^ 2 ∂μ) ^ s := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hH.trans (mul_le_mul_of_nonneg_left hBig (pow_nonneg hD0 _))) (pow_nonneg hSg0 _)

set_option maxHeartbeats 1000000 in
private theorem scale_moment (s : ℕ) (hs : 1 ≤ s) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℝ, 0 < K ∧ ∃ Z₀ : ℝ, 1 ≤ Z₀ ∧
    ∀ (Z ϑ : ℝ) (T : Finset ℕ), Z₀ ≤ Z → K * Z ^ (-1 / 8 + η) ≤ ϑ →
      (∀ n ∈ T, Even n ∧ Z / 4 ≤ (n : ℝ) ∧ (n : ℝ) ≤ Z ∧
        ϑ * (n : ℝ) < |KcSq.kR n - (n : ℝ) * KcSq.kS n|) →
      ((T.card : ℝ) * ϑ) ^ (2 * s) ≤
        C * Z ^ (1 / 2 + (2 * (s : ℝ) + 1) * η) * (KcPolyMoment.solCount s T id : ℝ) := by
  obtain ⟨C, hC, Z₀, hZ₀, Harc⟩ := KcSq.arc_package hη
  obtain ⟨K, hK, Hlow⟩ := KcSq.bad_coeff_lower hη
  refine ⟨32 ^ (2 * s) * C ^ (s + (s - 1) + 2), by positivity, K, hK, Z₀, hZ₀, ?_⟩
  intro Z ϑ T hZ hϑ hT
  have hZ1 := hZ₀.trans hZ
  have hZp : 0 < Z := by linarith
  have hϑp := (mul_pos hK (Real.rpow_pos_of_pos hZp _)).trans_le hϑ
  obtain ⟨Q, hQ2, hQsmall, hQlarge, hA, hS, hD⟩ := Harc Z hZ
  let D := fun t => KcSq.kF Z t - KcSq.kV Z Q t
  let S := fun t => KcSq.kF Z t + KcSq.kV Z Q t
  let A := C * Z ^ (3 / 4 + η)
  let P := C * Z ^ (1 + η)
  let E := (KcPolyMoment.solCount s T id : ℝ)
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hlower : (T.card : ℝ) * ϑ * Z / 32 ≤ ∑ n ∈ T, ‖fourierCoeff (fun t => D t * S t) (n : ℤ)‖ := by
    calc _ = ∑ _n ∈ T, (ϑ * Z / 32) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun n hn => by
        obtain ⟨hE, hl, hu, hb⟩ := hT n hn
        dsimp only [D, S]
        rw [KcSq.coeff_diff hZ1 Q n hQsmall]
        exact Hlow Z ϑ Q n hZ1 hQ2 hQlarge hE hl hu hϑ hb
  have hdual := product_moment D S A s hs T ((KcSq.kF_memLp hZ1).sub (KcSq.kV_memLp hZp Q))
    ((KcSq.kF_memLp hZ1).add (KcSq.kV_memLp hZp Q)) hA
  have hD0 : 0 ≤ ∫ t, ‖D t‖ ^ 2 ∂AddCircle.haarAddCircle := integral_nonneg fun t => sq_nonneg _
  have hS0 : 0 ≤ ∫ t, ‖S t‖ ^ 2 ∂AddCircle.haarAddCircle := integral_nonneg fun t => sq_nonneg _
  have hbound : ((T.card : ℝ) * ϑ * Z / 32) ^ (2 * s) ≤ P ^ s * (P ^ (s - 1) * (A ^ 2 * E)) :=
    (pow_le_pow_left₀ (by positivity) hlower _).trans (hdual.trans
      (mul_le_mul (pow_le_pow_left₀ hS0 hS _) (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hD0 hD _) (by positivity))
        (by positivity) (pow_nonneg hP0 _)))
  have hbase : (Z ^ (1 + η)) ^ (s + (s - 1)) * (Z ^ (3 / 4 + η)) ^ 2 =
      Z ^ (1 / 2 + (2 * (s : ℝ) + 1) * η) * Z ^ (2 * s : ℕ) := by
    rw [← Real.rpow_mul_natCast hZp.le, ← Real.rpow_mul_natCast hZp.le,
      ← Real.rpow_natCast Z (2 * s), ← Real.rpow_add hZp, ← Real.rpow_add hZp]
    congr 1
    push_cast [Nat.cast_sub hs]
    ring
  have hpow : P ^ s * (P ^ (s - 1) * (A ^ 2 * E)) =
      C ^ (s + (s - 1) + 2) * (Z ^ (1 / 2 + (2 * (s : ℝ) + 1) * η) * Z ^ (2 * s : ℕ)) * E := by
    rw [← hbase]
    dsimp only [P, A]
    rw [pow_add C (s + (s - 1)) 2, pow_add C s (s - 1), pow_add (Z ^ (1 + η)) s (s - 1)]
    simp only [mul_pow]
    ring
  have hscaled := (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 32) (2 * s))).mp
    (by simpa only [div_pow] using hbound)
  have hcancel : ((T.card : ℝ) * ϑ) ^ (2 * s) * Z ^ (2 * s : ℕ) ≤
      (32 ^ (2 * s) * C ^ (s + (s - 1) + 2) * Z ^ (1 / 2 + (2 * (s : ℝ) + 1) * η) * E) *
        Z ^ (2 * s : ℕ) := by
    rw [← mul_pow]
    refine hscaled.trans_eq ?_
    rw [hpow]
    ring
  exact le_of_mul_le_mul_right hcancel (pow_pos hZp _)

end KcPolyDev

namespace KcPolynomial

open Finset

-- The energy estimate is adapted from the polynomial image argument in
-- Conjectures.Goldbach.DyadicExceptionLittleOSqrt.
private theorem imageEnergyAux {X : ℝ} (hX : 0 ≤ X) (S : Finset ℕ) (hI : ∀ n ∈ S, (n : ℝ) ≤ X)
    (P : Polynomial ℤ) (hP : 2 ≤ P.natDegree) (hs : ∀ n ∈ S, ∃ t : ℤ, P.eval t = (n : ℤ))
    {C η : ℝ} (hC : 0 < C) (hη : 0 ≤ η)
    (hτ : ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C*(m : ℝ)^η) :
    (S.addEnergy S : ℝ) ≤ ((P.natDegree : ℝ)^2 + 2*P.natDegree*C*X^η)*(S.card : ℝ)^2 := by
  classical
  let g (n : ℕ) : ℤ := if h : n ∈ S then (hs n h).choose else 0
  have hg (n : ℕ) (hn : n ∈ S) : P.eval (g n) = (n : ℤ) := by
    simpa only [g, dite_eq_left hn] using (hs n hn).choose_spec
  have hinj {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (he : g a = g b) : a = b := by
    exact_mod_cast (hg a ha).symm.trans ((congrArg P.eval he).trans (hg b hb))
  let B := S.image g
  let f (p : ℤ × ℤ) := P.eval p.2 - P.eval p.1
  have hmap (n : ℕ) (hn : n ∈ S) : g n ∈ B := mem_image_of_mem _ hn
  have hquad : S.addEnergy S ≤
      (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun z => f z.1 = f z.2)).card := by
    rw [addEnergy_eq_card_filter]
    apply card_le_card_of_injOn (fun z => ((g z.2.1, g z.1.1), (g z.1.2, g z.2.2)))
    · rintro ⟨⟨a,b⟩,c,d⟩ hz
      simp only [mem_coe, mem_filter, mem_product] at hz
      obtain ⟨⟨⟨ha,hb⟩,hc,hd⟩, he⟩ := hz
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hmap c hc, hmap a ha⟩,
        mem_product.mpr ⟨hmap b hb, hmap d hd⟩⟩, ?_⟩
      change P.eval (g a) - P.eval (g c) = P.eval (g d) - P.eval (g b)
      rw [hg a ha, hg b hb, hg c hc, hg d hd]
      change a+b = c+d at he
      omega
    · rintro ⟨⟨a,b⟩,c,d⟩ hz ⟨⟨a',b'⟩,c',d'⟩ hz' he
      simp only [mem_coe, mem_filter, mem_product] at hz hz'
      obtain ⟨⟨hc,ha⟩,hb,hd⟩ : (g c = g c' ∧ g a = g a') ∧ g b = g b' ∧ g d = g d' := by
        simpa only [Prod.mk.injEq] using he
      exact Prod.ext (Prod.ext (hinj hz.1.1.1 hz'.1.1.1 ha) (hinj hz.1.1.2 hz'.1.1.2 hb))
        (Prod.ext (hinj hz.1.2.1 hz'.1.2.1 hc) (hinj hz.1.2.2 hz'.1.2.2 hd))
  have hvalues (t : ℤ) (ht : t ∈ B) : 0 ≤ ((P.eval t : ℤ) : ℝ) ∧ ((P.eval t : ℤ) : ℝ) ≤ X := by
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
    rw [hg n hn, Int.cast_natCast]
    exact ⟨by positivity, hI n hn⟩
  have hdiff (z : ℤ × ℤ) (hz : z ∈ B ×ˢ B) (hu : f z ≠ 0) :
      ((GoldbachPolynomialDifference.differencePairs P B (f z)).card : ℝ) ≤
        2*P.natDegree*C*X^η := by
    obtain ⟨hl₁, hh₁⟩ := hvalues z.1 (mem_product.mp hz).1
    obtain ⟨hl₂, hh₂⟩ := hvalues z.2 (mem_product.mp hz).2
    have hmag : ((f z).natAbs : ℝ) ≤ X := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      dsimp only [f]
      rw [Int.cast_sub]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hdiv := GoldbachPolynomialDifference.differencePairs_card_le P B (f z) hP hu
    calc
      _ ≤ 2*(P.natDegree : ℝ)*((f z).natAbs.divisors.card : ℝ) := by exact_mod_cast hdiv
      _ ≤ 2*P.natDegree*(C*((f z).natAbs : ℝ)^η) :=
        mul_le_mul_of_nonneg_left (hτ _ (Int.natAbs_pos.mpr hu)) (by positivity)
      _ ≤ 2*P.natDegree*(C*X^η) := by gcongr
      _ = _ := by ring
  rw [GoldbachPolyCollision.card_equal_fibers_sum (B ×ˢ B) f] at hquad
  change S.addEnergy S ≤ ∑ z ∈ B ×ˢ B, (GoldbachPolynomialDifference.differencePairs P B (f z)).card at hquad
  have hagg := GoldbachPolyCollisionAggregation.aggregate P B (by omega) _ (by positivity) hdiff
  have hsize : (B.card : ℝ) ≤ S.card := by exact_mod_cast (card_image_le : B.card ≤ S.card)
  exact (show (S.addEnergy S : ℝ) ≤ ∑ z ∈ B ×ˢ B, ((GoldbachPolynomialDifference.differencePairs P B (f z)).card : ℝ)
    by exact_mod_cast hquad).trans (hagg.trans (by gcongr))

theorem imageEnergy (P : Polynomial ℤ) (hP : 2 ≤ P.natDegree) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (S : Finset ℕ), 1 ≤ X →
      (∀ n ∈ S, (n : ℝ) ≤ X) →
      (∀ n ∈ S, ∃ t : ℤ, P.eval t = (n : ℤ)) →
      (S.addEnergy S : ℝ) ≤ C * X ^ η * (S.card : ℝ) ^ 2 := by
  obtain ⟨D, hD, hdiv⟩ := GoldbachPolynomialDivisors.divisor_bound hη
  refine ⟨(P.natDegree : ℝ)^2 + 2*P.natDegree*D, by positivity, ?_⟩
  intro X S hX hS hpre
  refine (imageEnergyAux (zero_le_one.trans hX) S hS P hP hpre hD hη.le hdiv).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow hX hη.le)) le_rfl

theorem imageCard (P : Polynomial ℤ) (hP : 0 < P.natDegree) (A : Finset ℤ)
    (S : Finset ℕ) (hA : ∀ x ∈ A, (P.eval x).toNat ∈ S)
    (hpos : ∀ x ∈ A, 0 ≤ P.eval x) :
    A.card ≤ S.card * P.natDegree := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise hA]
  calc
    _ ≤ ∑ n ∈ S, P.natDegree := by
      apply Finset.sum_le_sum
      intro n _
      have heq : A.filter (fun x => (P.eval x).toNat = n) =
          A.filter (fun x => P.eval x = (n : ℤ)) := by
        ext x
        simp only [Finset.mem_filter]
        refine and_congr_right fun hx => ?_
        rw [← Nat.cast_inj (R := ℤ), Int.toNat_of_nonneg (hpos x hx)]
      rw [heq]
      exact GoldbachPolynomialDifference.evalFiber_card_le P A n hP
    _ = _ := by simp

end KcPolynomial

namespace KcPolynomial

open Finset Polynomial
open WeycherSparseQuartic.QuarticProgressionCount

private def cubicValue (a b c d x : ℤ) : ℤ := a*x^3 + b*x^2 + c*x + d

private theorem cubic_eval (P : Polynomial ℤ) (hP : P.natDegree = 3) (x : ℤ) :
    P.eval x = cubicValue (P.coeff 3) (P.coeff 2) (P.coeff 1) (P.coeff 0) x := by
  rw [Polynomial.eval_eq_sum_range' (n := 4) (by omega)]
  simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, cubicValue]
  ring

private def cubicOffsets (z : Quad) : ℤ × ℤ := (z.1.1 - z.2.1, z.1.1 - z.2.2)

private theorem cubic_defect (a b c d : ℤ) (z : Quad) (hz : linear z = 0) :
    defect (cubicValue a b c d) z = (cubicOffsets z).1 * (cubicOffsets z).2 *
      (3*a*firstLinear z + 2*b) := by
  obtain ⟨⟨x,y⟩,u,v⟩ := z
  change x+y-u-v = 0 at hz
  have hy : y = u+v-x := by omega
  subst y
  dsimp [defect, cubicOffsets, firstLinear, cubicValue]
  ring

private def cubicDivisors (n : ℕ) : Finset ℤ :=
  (n.divisors.image (fun k : ℕ => (k:ℤ))) ∪ (n.divisors.image (fun k : ℕ => -(k:ℤ)))

private theorem mem_cubicDivisors {k l : ℤ} (hdvd : k ∣ l) (hl : l ≠ 0) :
    k ∈ cubicDivisors l.natAbs := by
  have hm := Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hdvd, Int.natAbs_ne_zero.mpr hl⟩
  by_cases hk : 0 ≤ k
  · exact mem_union_left _ (mem_image.mpr ⟨_,hm,by rw [Int.natCast_natAbs,abs_of_nonneg hk]⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨_,hm,by rw [Int.natCast_natAbs,
      abs_of_neg (lt_of_not_ge hk),neg_neg]⟩)

private theorem cubicOffsets_inj {a b c d t : ℤ} (ha : a ≠ 0) (ht : t ≠ 0)
    (Y : Finset Quad) (hl : ∀ z ∈ Y, linear z = 0)
    (hv : ∀ z ∈ Y, defect (cubicValue a b c d) z = t) :
    Set.InjOn cubicOffsets (Y : Set Quad) := by
  intro z hz w hw h
  have h₁ := (cubic_defect a b c d z (hl z hz)).symm.trans (hv z hz)
  have h₂ := (cubic_defect a b c d w (hl w hw)).symm.trans (hv w hw)
  have h0 : (cubicOffsets z).1 * (cubicOffsets z).2 ≠ 0 := by
    intro he
    rw [he, zero_mul] at h₁
    exact ht h₁.symm
  rw [← h] at h₂
  have he := mul_left_cancel₀ h0 (h₁.trans h₂.symm)
  have hs : firstLinear z = firstLinear w := by
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (3:ℤ) ≠ 0) ha)
    linarith only [he]
  obtain ⟨⟨x,y⟩,u,v⟩ := z
  obtain ⟨⟨x',y'⟩,u',v'⟩ := w
  have hz' : x+y-u-v=0 := hl _ hz
  have hw' : x'+y'-u'-v'=0 := hl _ hw
  change x+y=x'+y' at hs
  simp only [cubicOffsets, Prod.mk.injEq] at h ⊢
  omega

private theorem cubic_nonzero_slice {a b c d t : ℤ} (ha : a ≠ 0) (ht : t ≠ 0)
    (Y : Finset Quad) (hl : ∀ z ∈ Y, linear z = 0)
    (hv : ∀ z ∈ Y, defect (cubicValue a b c d) z = t) :
    Y.card ≤ (2*t.natAbs.divisors.card)^2 := by
  classical
  let V := cubicDivisors t.natAbs
  have hmaps (z : Quad) (hz : z ∈ Y) : cubicOffsets z ∈ V ×ˢ V := by
    have he := (cubic_defect a b c d z (hl z hz)).symm.trans (hv z hz)
    refine mem_product.mpr ⟨mem_cubicDivisors ?_ ht, mem_cubicDivisors ?_ ht⟩
    · rw [← he]
      exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
    · rw [← he]
      exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have hc : V.card ≤ 2*t.natAbs.divisors.card := by
    unfold V cubicDivisors
    rw [two_mul]
    exact (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
  exact (card_le_card_of_injOn cubicOffsets hmaps (cubicOffsets_inj ha ht Y hl hv)).trans
    (by rw [card_product, ← pow_two]; exact Nat.pow_le_pow_left hc 2)

private theorem cubic_zero_slice {a b c d : ℤ} (ha : a ≠ 0) (A : Finset ℤ)
    (Y : Finset Quad) (hY : Y ⊆ population A) (hl : ∀ z ∈ Y, linear z = 0)
    (hv : ∀ z ∈ Y, defect (cubicValue a b c d) z = 0) :
    Y.card ≤ 4*A.card^2 := by
  classical
  let U := Y.filter fun z => z.1.1 = z.2.1
  let V := Y.filter fun z => z.1.1 = z.2.2
  let W := Y.filter fun z => 3*a*firstLinear z + 2*b = 0
  have hsub : Y ⊆ (U ∪ V) ∪ W := by
    intro z hz
    have h := (cubic_defect a b c d z (hl z hz)).symm.trans (hv z hz)
    rcases mul_eq_zero.mp h with h | h
    · apply mem_union_left
      rcases mul_eq_zero.mp h with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨hz, sub_eq_zero.mp h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hz, sub_eq_zero.mp h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,h⟩)
  have hU : U.card ≤ (A ×ˢ A).card := by
    refine card_le_card_of_injOn Prod.fst
      (fun z hz => (mem_product.mp (hY (mem_filter.mp hz).1)).1) ?_
    intro z hz w hw he
    obtain ⟨hz₀,hz₁⟩ := mem_filter.mp hz
    obtain ⟨hw₀,hw₁⟩ := mem_filter.mp hw
    exact Prod.ext he (Prod.ext (by rw [← hz₁, ← hw₁, he]) (by
      have h₁ := hl z hz₀
      have h₂ := hl w hw₀
      dsimp only [linear] at h₁ h₂
      rw [he] at h₁ hz₁
      omega))
  have hV : V.card ≤ (A ×ˢ A).card := by
    refine card_le_card_of_injOn Prod.fst
      (fun z hz => (mem_product.mp (hY (mem_filter.mp hz).1)).1) ?_
    intro z hz w hw he
    obtain ⟨hz₀,hz₁⟩ := mem_filter.mp hz
    obtain ⟨hw₀,hw₁⟩ := mem_filter.mp hw
    exact Prod.ext he (Prod.ext (by
      have h₁ := hl z hz₀
      have h₂ := hl w hw₀
      dsimp only [linear] at h₁ h₂
      rw [he] at h₁ hz₁
      omega) (by rw [← hz₁, ← hw₁, he]))
  have hW : W.card ≤ (A ×ˢ A).card := by
    refine card_le_card_of_injOn (fun z : Quad => (z.1.1,z.2.1)) (fun z hz => ?_) ?_
    · obtain ⟨hz₁,hz₂⟩ := mem_product.mp (hY (mem_filter.mp hz).1)
      exact mem_product.mpr ⟨(mem_product.mp hz₁).1,(mem_product.mp hz₂).1⟩
    · intro z hz w hw he
      have hsz := (mem_filter.mp hz).2
      have hsw := (mem_filter.mp hw).2
      have hs : firstLinear z = firstLinear w := mul_left_cancel₀
        (mul_ne_zero (by decide : (3:ℤ) ≠ 0) ha) (by linarith only [hsz,hsw])
      have h₁ := hl z (mem_filter.mp hz).1
      have h₂ := hl w (mem_filter.mp hw).1
      simp only [Prod.mk.injEq] at he
      dsimp only [linear] at h₁ h₂
      dsimp only [firstLinear] at hs
      exact Prod.ext (Prod.ext he.1 (by omega)) (Prod.ext he.2 (by omega))
  have hb := (card_le_card hsub).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le U V) _))
  simp only [card_product] at hU hV hW
  rw [pow_two]
  omega

private theorem cubic_difference_card {P : Polynomial ℤ} (hP : 2 ≤ P.natDegree)
    (A : Finset ℤ) (t : ℤ) (ht : t ≠ 0) :
    ((A ×ˢ A).filter (fun z => P.eval z.1 - P.eval z.2 = t)).card ≤
      2*P.natDegree*t.natAbs.divisors.card := by
  refine (card_le_card_of_injOn (fun z : ℤ × ℤ => (z.2,z.1)) ?_ ?_).trans
    (GoldbachPolynomialDifference.differencePairs_card_le P A t hP ht)
  · intro z hz
    obtain ⟨hz₁,hz₂⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_product.mpr ((mem_product.mp hz₁).symm),hz₂⟩
  · intro z _ w _ he
    simp only [Prod.mk.injEq] at he
    exact Prod.ext he.2 he.1

private theorem cubic_difference_zero_card {P : Polynomial ℤ} (hP : 0 < P.natDegree)
    (A : Finset ℤ) :
    ((A ×ˢ A).filter (fun z => P.eval z.1 - P.eval z.2 = 0)).card ≤ A.card * P.natDegree := by
  have he : (A ×ˢ A).filter (fun z => P.eval z.1 - P.eval z.2 = 0) =
      GoldbachPolynomialDifference.differencePairs P A 0 := by
    ext z
    simp only [GoldbachPolynomialDifference.differencePairs, mem_filter, sub_eq_zero]
    constructor <;> rintro ⟨hm,he⟩ <;> exact ⟨hm,he.symm⟩
  rw [he]
  exact GoldbachPolynomialDifference.differencePairs_zero_le P A hP

-- The sparse eighth moment uses the finite slicing of Hughes and Wooley.
private theorem cubic_energy (P : Polynomial ℤ) (hP : P.natDegree = 3) (A : Finset ℤ) (N D : ℕ)
    (box : ∀ x∈A, 0≤x ∧ x≤(N:ℤ))
    (div₁ : ∀ t∈A ×ˢ A, let j := WeycherSparseQuartic.QuarticProgressionMoment.firstDifference (P.eval) t;
      j≠0 → j.natAbs.divisors.card ≤ D)
    (div₂ : ∀ t∈population A, let j := defect (P.eval) t;
      j≠0 → j.natAbs.divisors.card ≤ D) :
    let F := P.eval
    (matchSet (population A) (population A) (total F) (total F)).card ≤
      (2*N+1)*(64+24*D+8*D^2)*A.card^4 := by
  classical
  let F := P.eval
  let U := population A
  let T := A ×ˢ A
  let E := U.filter fun t => linear t=0
  let f := WeycherSparseQuartic.QuarticProgressionMoment.firstDifference F
  have hP₁ : 0 < P.natDegree := by omega
  have hP₂ : 2 ≤ P.natDegree := by omega
  have zeroDif : (T.filter fun t => f t=0).card ≤ 4*A.card :=
    (cubic_difference_zero_card hP₁ A).trans (by rw [hP]; omega)
  have ha : P.coeff 3 ≠ 0 := by
    rw [← hP, Polynomial.coeff_natDegree]
    apply Polynomial.leadingCoeff_ne_zero.mpr
    intro h
    simp [h] at hP
  have heval : F = cubicValue (P.coeff 3) (P.coeff 2) (P.coeff 1) (P.coeff 0) :=
    funext (cubic_eval P hP)
  have fourth : (U.filter fun t => defect F t=0).card ≤ (16+6*D)*A.card^2 := by
    rw [show U=population A from rfl,fourth_reindex]
    have r := match_zero_tail T T f f (4*A.card) (3*(2*D)) zeroDif (by
      intro t ht hn
      have bound := cubic_difference_card hP₂ A (f t) hn
      rw [hP] at bound
      refine bound.trans ((Nat.mul_le_mul_left 6 (div₁ t ht hn)).trans_eq ?_)
      ring)
    apply r.trans
    calc
      _ ≤ 4*A.card*(4*A.card)+3*(2*D)*T.card := by gcongr
      _ = _ := by simp [T]; ring
  have zeroSim : (E.filter fun t => defect F t=0).card ≤ 4*A.card^2 :=
    cubic_zero_slice ha A _ (fun t ht => (mem_filter.mp (mem_filter.mp ht).1).1)
      (fun t ht => (mem_filter.mp (mem_filter.mp ht).1).2)
      (fun t ht => by rw [← heval]; exact (mem_filter.mp ht).2)
  have all := match_zero_tail E U (defect F) (defect F) (4*A.card^2) (2*(2*D)^2) zeroSim (by
    intro t ht hn
    have h := cubic_nonzero_slice ha hn (E.filter fun x => defect F x=defect F t)
      (fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2)
      (fun x hx => by rw [← heval]; exact (mem_filter.mp hx).2)
    exact h.trans (by
      have hD : (defect F t).natAbs.divisors.card ≤ D := div₂ t ht hn
      have hp := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hD) 2
      omega))
  let C := Finset.Icc (0:ℤ) (2*N)
  have colors : (U : Set Quad).MapsTo firstLinear C := by
    intro t ht
    have pair := (mem_product.mp ht).1
    obtain ⟨bx,by'⟩ := mem_product.mp pair
    obtain ⟨xl,xr⟩ := box _ bx
    obtain ⟨yl,yr⟩ := box _ by'
    exact mem_Icc.mpr ⟨by dsimp [firstLinear]; omega, by dsimp [firstLinear]; omega⟩
  have cuts := match_by_color U (total F) firstLinear C colors
  rw [show U=population A from rfl,zero_slice_reindex] at cuts
  apply cuts.trans
  have cn : C.card=2*N+1 := by simp [C,Int.card_Icc]; omega
  rw [cn]
  calc
    _ ≤ (2*N+1)*(4*A.card^2*(U.filter fun t => defect F t=0).card+2*(2*D)^2*U.card) := Nat.mul_le_mul_left _ all
    _ ≤ (2*N+1)*(4*A.card^2*((16+6*D)*A.card^2)+2*(2*D)^2*U.card) := by gcongr
    _ = _ := by simp [U,population]; ring

private theorem cubic_poly_size (a b c d e x : ℤ) {N : ℕ} (hN : 1≤N) (hx : x.natAbs ≤ N) :
    (WeycherSparseQuartic.QuarticProgressionMoment.quartic a b c d e x).natAbs ≤ (a.natAbs+b.natAbs+c.natAbs+d.natAbs+e.natAbs)*N^4 := by
  have p (j:ℕ) (hj:j≤4) : x.natAbs^j ≤ N^4 :=
    (Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right hN hj)
  have tri (k l m r s:ℤ) : (k+l+m+r+s).natAbs ≤ k.natAbs+l.natAbs+m.natAbs+r.natAbs+s.natAbs := by
    have a1:=Int.natAbs_add_le k l
    have a2:=Int.natAbs_add_le (k+l) m
    have a3:=Int.natAbs_add_le (k+l+m) r
    have a4:=Int.natAbs_add_le (k+l+m+r) s
    omega
  unfold WeycherSparseQuartic.QuarticProgressionMoment.quartic
  apply (tri _ _ _ _ _).trans
  simp only [Int.natAbs_mul,Int.natAbs_pow]
  calc
    _ ≤ a.natAbs*N^4+b.natAbs*N^4+c.natAbs*N^4+d.natAbs*N^4+e.natAbs*N^4 := by
      have h := Nat.le_mul_of_pos_right e.natAbs (pow_pos hN 4)
      have hx1 : x.natAbs ≤ N^4 := by simpa only [pow_one] using p 1 (by decide)
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left _ (p 4 (by decide)))
          (Nat.mul_le_mul_left _ (p 3 (by decide))))
        (Nat.mul_le_mul_left _ (p 2 (by decide)))) (Nat.mul_le_mul_left _ hx1)) h
    _ = _ := by ring

private theorem cubic_polynomial_energy (P : Polynomial ℤ) (hp:P.natDegree=3) (ε:ℝ) (hε:0<ε) :
    ∃ C:ℝ, 0<C ∧ ∀ N:ℕ, 2≤N → ∀ A : Finset ℤ, (∀ x∈A, 0≤x ∧ x≤(N:ℤ)) →
      ((matchSet (population A) (population A) (total P.eval) (total P.eval)).card:ℝ) ≤
        C*(N:ℝ)^(1+ε)*(A.card:ℝ)^4 := by
  classical
  let a : ℤ := 0
  let b := P.coeff 3
  let c := P.coeff 2
  let d := P.coeff 1
  let e := P.coeff 0
  let F := WeycherSparseQuartic.QuarticProgressionMoment.quartic a b c d e
  let H:=a.natAbs+b.natAbs+c.natAbs+d.natAbs+e.natAbs
  obtain ⟨C,C0,dist⟩ := WeycherSparseQuartic.CubicDivisor.uniform (4*H) (ε/2) (by positivity)
  refine ⟨3*(64+32*(1+C)),by positivity,?_⟩
  intro N hn A box
  have N1 : 1≤N := by omega
  have R1 : 1≤(N:ℝ) := by exact_mod_cast N1
  have Npos : 0<(N:ℝ) := zero_lt_one.trans_le R1
  let B:=4*H*N^4
  let R:=Finset.range (B+1)
  let D:=R.sup (fun v=>v.divisors.card)
  have bound {v:ℕ} (hv:v≤B) : v.divisors.card≤D := le_sup (f:=fun v:ℕ=>v.divisors.card) (mem_range.mpr (by omega))
  have fbd (x:ℤ) (hx:x∈A) : (F x).natAbs ≤ H*N^4 :=
    cubic_poly_size a b c d e x N1 (by obtain ⟨h₁,h₂⟩:=box x hx; exact_mod_cast (show (x.natAbs:ℤ)≤N by rw [Int.natCast_natAbs,abs_of_nonneg h₁]; exact h₂))
  have sub (u v:ℤ) : (u-v).natAbs ≤ u.natAbs+v.natAbs := by simpa [sub_eq_add_neg] using Int.natAbs_add_le u (-v)
  have bd₁ (z:ℤ×ℤ) (hz:z∈A ×ˢ A) : (WeycherSparseQuartic.QuarticProgressionMoment.firstDifference F z).natAbs ≤ B := by
    obtain ⟨xl,xr⟩:=mem_product.mp hz
    have e1 := fbd _ xl; have e2 := fbd _ xr
    have s:=sub (F z.1) (F z.2)
    dsimp [B,WeycherSparseQuartic.QuarticProgressionMoment.firstDifference]; rw [Nat.mul_assoc]; omega
  have bd₂ (t : Quad) (ht:t∈population A) : (defect F t).natAbs ≤ B := by
    obtain ⟨left,right⟩:=mem_product.mp ht
    obtain ⟨lx,ly⟩:=mem_product.mp left
    obtain ⟨rx,ry⟩:=mem_product.mp right
    have s1:=Int.natAbs_add_le (F t.1.1) (F t.1.2)
    have s2:=sub (F t.1.1+F t.1.2) (F t.2.1)
    have s3:=sub (F t.1.1+F t.1.2-F t.2.1) (F t.2.2)
    have b1:=fbd _ lx; have b2:=fbd _ ly; have b3:=fbd _ rx; have b4:=fbd _ ry
    dsimp [defect,B]; rw [Nat.mul_assoc]; omega
  have eqF : P.eval=F := by
    funext x
    rw [cubic_eval P hp]
    simp [F,a,b,c,d,e,cubicValue,WeycherSparseQuartic.QuarticProgressionMoment.quartic]
  have E := cubic_energy P hp A N D box (fun z hz _ => by rw [eqF]; exact bound (bd₁ z hz))
    (fun t ht _ => by rw [eqF]; exact bound (bd₂ t ht))
  apply (Nat.cast_le.mpr E).trans
  obtain ⟨v,hv,vD⟩ := exists_mem_eq_sup R (by simp [R]) (fun v:ℕ=>v.divisors.card)
  have vv : v≤B := Nat.lt_succ_iff.mp (mem_range.mp hv)
  have np : N^4 ≤ (N^2)^3 := by rw [←pow_mul]; exact Nat.pow_le_pow_right N1 (by decide)
  have h := dist (N^2) (by nlinarith) (v:ℤ) (by simpa [B] using vv.trans (Nat.mul_le_mul_left (4*H) np))
  have rr : ((N:ℝ)^2)^(ε/2)=(N:ℝ)^ε := by rw [←Real.rpow_natCast,←Real.rpow_mul Npos.le]; norm_num; congr 1; ring
  have D2 : (2*(D:ℝ))^2 ≤ C*(N:ℝ)^ε := by simpa only [D,vD,Int.natAbs_natCast,Nat.cast_pow,rr] using h
  have npow:=Real.one_le_rpow R1 hε.le
  have ds : 0≤(D:ℝ) := Nat.cast_nonneg _
  have s1 : (64+24*(D:ℝ)+8*(D:ℝ)^2) ≤ (64+32*(1+C))*(N:ℝ)^ε := by
    nlinarith [sq_nonneg ((D:ℝ)-1),mul_le_mul_of_nonneg_right C0.le (sub_nonneg.mpr npow)]
  push_cast
  rw [Real.rpow_add Npos,Real.rpow_one]
  calc
    _ ≤ (3*(N:ℝ))*((64+32*(1+C))*(N:ℝ)^ε)*(A.card:ℝ)^4 := by gcongr; linarith
    _ = _ := by ring

end KcPolynomial

namespace KcPolynomial

open Finset

theorem solCount_two (T : Finset ℕ) : KcPolyMoment.solCount 2 T id = T.addEnergy T := by
  classical
  rw [Finset.addEnergy_eq_card_filter]
  unfold KcPolyMoment.solCount
  let F (x : (Fin 2 → ℕ) × (Fin 2 → ℕ)) := ((x.1 0,x.1 1),(x.2 0,x.2 1))
  let G (x : (ℕ × ℕ) × (ℕ × ℕ)) : (Fin 2 → ℕ) × (Fin 2 → ℕ) :=
    (![(x.1).1, (x.1).2], ![(x.2).1, (x.2).2])
  refine Finset.card_bij' (fun x _ => F x) (fun x _ => G x) ?_ ?_ ?_ ?_
  · intro x hx
    have ⟨hx, hs⟩ := mem_filter.mp hx
    have ⟨h₁,h₂⟩ := mem_product.mp hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨
      mem_product.mpr ⟨Fintype.mem_piFinset.mp h₁ 0, Fintype.mem_piFinset.mp h₁ 1⟩,
      mem_product.mpr ⟨Fintype.mem_piFinset.mp h₂ 0, Fintype.mem_piFinset.mp h₂ 1⟩⟩,
      by simpa only [F, Fin.sum_univ_two, id_eq] using hs⟩
  · intro x hx
    obtain ⟨hm,hs⟩ := mem_filter.mp hx
    obtain ⟨h₁,h₂⟩ := mem_product.mp hm
    obtain ⟨h₁₀,h₁₁⟩ := mem_product.mp h₁
    obtain ⟨h₂₀,h₂₁⟩ := mem_product.mp h₂
    refine mem_filter.mpr ⟨mem_product.mpr ⟨Fintype.mem_piFinset.mpr ?_,
      Fintype.mem_piFinset.mpr ?_⟩, ?_⟩
    · intro i
      fin_cases i <;> simp [G, h₁₀, h₁₁]
    · intro i
      fin_cases i <;> simp [G, h₂₀, h₂₁]
    · simpa [G, Fin.sum_univ_two] using hs
  · intro x _
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  · intro x _
    rfl

end KcPolynomial

namespace KcPolynomial
open Finset PrimePowerMoment

/- Collision refinement adapted from the SingleNPrimeKthPowerGrh proof. -/
private lemma collision_count {X Y : Type*} [Fintype X] [DecidableEq Y]
    (f : X → Y) (T : Finset Y) (hf : ∀ x, f x ∈ T) :
    ((univ : Finset (X × X)).filter
      (fun z => f z.1 = f z.2)).card =
    ∑ b ∈ T, ((univ : Finset X).filter (fun x => f x = b)).card ^ 2 := by
  let R := (univ : Finset (X × X)).filter
    (fun z => f z.1 = f z.2)
  have hm : Set.MapsTo (fun z : X × X => f z.1) (↑R : Set (X × X))
      (↑T : Set Y) := fun z _ => hf z.1
  change R.card = _
  rw [Finset.card_eq_sum_card_fiberwise hm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have he :
      R.filter (fun z => f z.1 = b) =
      ((univ : Finset X).filter (fun x => f x = b)) ×ˢ
      ((univ : Finset X).filter (fun x => f x = b)) := by
    ext z
    simp only [R, mem_filter, mem_univ, true_and, mem_product]
    constructor
    · rintro ⟨heq, hx⟩
      exact ⟨hx, heq.symm.trans hx⟩
    · rintro ⟨hx, hy⟩
      exact ⟨hx.trans hy.symm, hx⟩
  rw [he, Finset.card_product, pow_two]

private lemma collision_refinement
    {X Y Z : Type*} [Fintype X] [DecidableEq Y] [DecidableEq Z]
    (f : X → Y) (g : X → Z)
    (B : Finset Z) (hg : ∀ x, g x ∈ B) :
    ((univ : Finset (X × X)).filter
      (fun z => f z.1 = f z.2)).card ≤
    B.card * ((univ : Finset (X × X)).filter
      (fun z => (f z.1, g z.1) = (f z.2, g z.2))).card := by
  let T := (univ : Finset X).image f
  have hf (x : X) : f x ∈ T := mem_image_of_mem f (mem_univ x)
  have hfg (x : X) : (f x, g x) ∈ T ×ˢ B :=
    mem_product.mpr ⟨hf x, hg x⟩
  rw [collision_count f T hf,
      collision_count (fun x => (f x, g x)) (T ×ˢ B) hfg,
      Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  let S := (univ : Finset X).filter (fun x => f x = b)
  have hs : S.card = ∑ c ∈ B, (S.filter (fun x => g x = c)).card :=
    Finset.card_eq_sum_card_fiberwise (s := S) (t := B) (f := g)
      (fun x _ => hg x)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) B
    (fun _ => 1) (fun c => (S.filter (fun x => g x = c)).card)
  have hbound :
      S.card ^ 2 ≤
        B.card * ∑ c ∈ B, (S.filter (fun x => g x = c)).card ^ 2 := by
    rw [hs]
    simpa only [one_mul, one_pow, Finset.sum_const,
      Nat.nsmul_eq_mul, mul_one] using hc
  simpa only [S, Finset.filter_filter, Prod.mk.injEq] using hbound

private lemma lower_degree_sum (k : ℕ) (hk : 1 ≤ k) :
    (∑ i : Fin (k-1), (i.val+1)) = k*(k-1)/2 := by
  calc
    _ = ∑ i ∈ range (k-1), (i+1) :=
      Fin.sum_univ_eq_sum_range (fun i => i+1) (k-1)
    _ = ∑ i ∈ range k, i := by
      have he := Finset.sum_range_succ' (fun i : ℕ => i) (k-1)
      simpa only [show k-1+1 = k by omega, add_zero] using he.symm
    _ = _ := Finset.sum_range_id k

private def lowerBox (M k s : ℕ) : Finset (Fin (k-1) → ℕ) :=
  Fintype.piFinset fun i : Fin (k-1) =>
    range ((s+1) * M^(i.val+1))

private lemma lowerBox_card (M k s : ℕ) (hk : 1 ≤ k) :
    (lowerBox M k s).card = (s+1)^(k-1) * M^(k*(k-1)/2) := by
  simp only [lowerBox, Fintype.card_piFinset, Finset.card_range]
  rw [Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum, lower_degree_sum k hk]

private lemma score_upper {A : Finset ℕ} {M : ℕ}
    (hA : A ⊆ Icc 1 M) (j s : ℕ) (x : Vec A s) :
    score A j s x ≤ s * M^j := by
  unfold score
  calc
    _ ≤ ∑ _i : Fin s, M^j := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact Nat.pow_le_pow_left (mem_Icc.mp (hA (x i).property)).2 j
    _ = s * M^j := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Nat.nsmul_eq_mul]

private theorem tupleSolCount_eq (A : Finset ℕ) (s : ℕ) (f : ℕ → ℕ) :
    KcPolyMoment.solCount s A f =
      (((univ : Finset (Vec A s × Vec A s)).filter
        (fun z => ∑ i, f (z.1 i) = ∑ i, f (z.2 i))).card) := by
  classical
  unfold KcPolyMoment.solCount
  symm
  refine Finset.card_bij
    (fun z _ => ((fun i => (z.1 i : ℕ)), (fun i => (z.2 i : ℕ)))) ?_ ?_ ?_
  · intro z hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨
      Fintype.mem_piFinset.mpr (fun i => (z.1 i).property),
      Fintype.mem_piFinset.mpr (fun i => (z.2 i).property)⟩, (mem_filter.mp hz).2⟩
  · intro a _ b _ h
    exact Prod.ext (funext fun i => Subtype.ext (congrFun (congrArg Prod.fst h) i))
      (funext fun i => Subtype.ext (congrFun (congrArg Prod.snd h) i))
  · intro z hz
    obtain ⟨⟨h₁, h₂⟩, hs⟩ := mem_filter.mp hz |>.imp mem_product.mp id
    refine ⟨(fun i => ⟨z.1 i, Fintype.mem_piFinset.mp h₁ i⟩,
      fun i => ⟨z.2 i, Fintype.mem_piFinset.mp h₂ i⟩), ?_, rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, hs⟩

private theorem eval_sum_score (P : Polynomial ℤ) {A : Finset ℕ} {s : ℕ} (x : Vec A s) :
    (∑ i, P.eval ((x i : ℕ) : ℤ)) =
      ∑ j ∈ range (P.natDegree + 1), P.coeff j * (score A j s x : ℤ) := by
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [score, Nat.cast_sum, Nat.cast_pow, mul_sum]

private theorem topScore_eq_of_evalSum_eq (P : Polynomial ℤ) {A : Finset ℕ} {s : ℕ}
    (hP : P ≠ 0) (x y : Vec A s)
    (hlo : ∀ j < P.natDegree, score A j s x = score A j s y)
    (he : (∑ i, P.eval ((x i : ℕ) : ℤ)) = ∑ i, P.eval ((y i : ℕ) : ℤ)) :
    score A P.natDegree s x = score A P.natDegree s y := by
  rw [eval_sum_score, eval_sum_score, sum_range_succ, sum_range_succ] at he
  have hlow : (∑ j ∈ range P.natDegree, P.coeff j * (score A j s x : ℤ)) =
      ∑ j ∈ range P.natDegree, P.coeff j * (score A j s y : ℤ) := by
    refine sum_congr rfl fun j hj => ?_
    rw [hlo j (mem_range.mp hj)]
  rw [hlow, add_right_inj] at he
  have hlead : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  exact_mod_cast mul_left_cancel₀ hlead he

private theorem score_zero_eq {A : Finset ℕ} {s : ℕ} (x y : Vec A s) :
    score A 0 s x = score A 0 s y := by simp [score]

private theorem eval_count_le_full (P : Polynomial ℤ) (hk : 1 ≤ P.natDegree)
    {A : Finset ℕ} {M s : ℕ} (hA : A ⊆ Icc 1 M) (hM : 1 ≤ M)
    (hpos : ∀ x ∈ A, 0 ≤ P.eval (x : ℤ)) :
    KcPolyMoment.solCount s A (fun x => (P.eval (x : ℤ)).toNat) ≤
      (s + 1) ^ (P.natDegree - 1) * M ^ (P.natDegree * (P.natDegree - 1) / 2) *
        (fullSolutions A P.natDegree s).card := by
  classical
  let k := P.natDegree
  change _ ≤ (s + 1) ^ (k - 1) * M ^ (k * (k - 1) / 2) * (fullSolutions A k s).card
  let lo : Vec A s → Fin (k - 1) → ℕ := fun x i => score A (i.val + 1) s x
  let f : Vec A s → ℕ := fun x => ∑ i, (P.eval ((x i : ℕ) : ℤ)).toNat
  have hlo (x : Vec A s) : lo x ∈ lowerBox M k s := by
    unfold lowerBox
    apply Fintype.mem_piFinset.mpr
    intro i
    apply mem_range.mpr
    have hpower : 0 < M ^ (i.val + 1) := pow_pos (show 0 < M by omega) _
    have hscore := score_upper hA (i.val + 1) s x
    change score A (i.val + 1) s x < (s + 1) * M ^ (i.val + 1)
    rw [Nat.add_mul, one_mul]
    omega
  let R := (univ : Finset (Vec A s × Vec A s)).filter
    (fun z => (f z.1, lo z.1) = (f z.2, lo z.2))
  have hR : R ⊆ fullSolutions A k s := by
    intro z hz
    have he : (f z.1, lo z.1) = (f z.2, lo z.2) := (mem_filter.mp hz).2
    have hlow := congrArg Prod.snd he
    have hfn : f z.1 = f z.2 := congrArg Prod.fst he
    have hfe : (∑ i, P.eval ((z.1 i : ℕ) : ℤ)) = ∑ i, P.eval ((z.2 i : ℕ) : ℤ) := by
      have hp' (x : Vec A s) : ((f x : ℕ) : ℤ) = ∑ i, P.eval ((x i : ℕ) : ℤ) := by
        dsimp only [f]
        rw [Nat.cast_sum]
        exact sum_congr rfl (fun i _ => Int.toNat_of_nonneg (hpos (x i) (x i).property))
      rw [← hp', ← hp', hfn]
    have hn : ∀ j < k, score A j s z.1 = score A j s z.2 := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hj₀
      · exact score_zero_eq z.1 z.2
      · simpa only [lo, show j - 1 + 1 = j by omega] using
          congrFun hlow (⟨j - 1, by omega⟩ : Fin (k - 1))
    have hP : P ≠ 0 := by
      intro h
      simp [h] at hk
    have htop := topScore_eq_of_evalSum_eq P hP z.1 z.2 hn hfe
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    funext i
    by_cases hi : i.val + 1 < k
    · exact hn (i.val + 1) hi
    · have hi' : i.val + 1 = k := by omega
      simpa only [vectorScore, hi'] using htop
  rw [tupleSolCount_eq]
  have hcount : _ ≤ (lowerBox M k s).card * R.card :=
    collision_refinement f lo (lowerBox M k s) hlo
  rw [lowerBox_card M k s hk] at hcount
  exact hcount.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hR))

private theorem eval_energy_of_full (P : Polynomial ℤ) (hk : 1 ≤ P.natDegree)
    (s : ℕ) (δ : ℝ)
    (hfull : ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (A : Finset ℕ),
      1 ≤ M → A ⊆ Icc 1 M → ((fullSolutions A P.natDegree s).card : ℝ) ≤
        C * (M : ℝ) ^ δ * (A.card : ℝ) ^ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (A : Finset ℕ),
      1 ≤ M → A ⊆ Icc 1 M → (∀ x ∈ A, 0 ≤ P.eval (x : ℤ)) →
      (KcPolyMoment.solCount s A (fun x => (P.eval (x : ℤ)).toNat) : ℝ) ≤
        C * (M : ℝ) ^ (((P.natDegree * (P.natDegree - 1) / 2 : ℕ) : ℝ) + δ) *
          (A.card : ℝ) ^ s := by
  obtain ⟨C, hC, h⟩ := hfull
  let k := P.natDegree
  let u := k * (k - 1) / 2
  refine ⟨(s + 1 : ℝ) ^ (k - 1) * C, by positivity, ?_⟩
  intro M A hM hA hApos
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have h1 : (KcPolyMoment.solCount s A (fun x => (P.eval (x : ℤ)).toNat) : ℝ) ≤
      (s + 1 : ℝ) ^ (k - 1) * (M : ℝ) ^ u * ((fullSolutions A k s).card : ℝ) := by
    exact_mod_cast eval_count_le_full P hk hA hM hApos
  refine h1.trans ((mul_le_mul_of_nonneg_left (h M A hM hA) (by positivity)).trans_eq ?_)
  change (s + 1 : ℝ) ^ (k - 1) * (M : ℝ) ^ u * (C * (M : ℝ) ^ δ * (A.card : ℝ) ^ s) =
    ((s + 1 : ℝ) ^ (k - 1) * C) * (M : ℝ) ^ ((u : ℝ) + δ) * (A.card : ℝ) ^ s
  rw [Real.rpow_add hm, Real.rpow_natCast]
  ring

end KcPolynomial

namespace KcPolyDev

open Finset Filter
open scoped Topology

private def eqCount {ι : Type*} [DecidableEq ι] (s : ℕ) (A : Finset ι) (f : ι → ℕ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin s => A) ×ˢ Fintype.piFinset (fun _ : Fin s => A)).filter
    (fun uv => ∑ i, f (uv.1 i) = ∑ i, f (uv.2 i))).card

private theorem eqCount_image_le {ι : Type*} [DecidableEq ι] (s : ℕ) (A : Finset ι) (f : ι → ℕ) :
    eqCount s (A.image f) id ≤ eqCount s A f := by
  classical
  by_cases hA : A.Nonempty
  · let g (n : ℕ) : ι := if h : n ∈ A.image f then
      (mem_image.mp h).choose else hA.choose
    have hg (n : ℕ) (hn : n ∈ A.image f) : g n ∈ A ∧ f (g n) = n := by
      simpa only [g, dite_eq_left hn] using (mem_image.mp hn).choose_spec
    unfold eqCount
    refine card_le_card_of_injOn
      (fun uv : (Fin s → ℕ) × (Fin s → ℕ) => (g ∘ uv.1, g ∘ uv.2)) ?_ ?_
    · intro uv huv
      obtain ⟨huv,hEq⟩ := mem_filter.mp huv
      obtain ⟨hu,hv⟩ := mem_product.mp huv
      have H₁ := Fintype.mem_piFinset.mp hu
      have H₂ := Fintype.mem_piFinset.mp hv
      refine mem_filter.mpr ⟨mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => (hg _ (H₁ i)).1),
        Fintype.mem_piFinset.mpr (fun i => (hg _ (H₂ i)).1)⟩, ?_⟩
      change (∑ i, f (g (uv.1 i))) = ∑ i, f (g (uv.2 i))
      simp only [(hg _ (H₁ _)).2, (hg _ (H₂ _)).2]
      exact hEq
    · intro uv huv uv' huv' he
      have H₁ := Fintype.mem_piFinset.mp (mem_product.mp (mem_filter.mp huv).1).1
      have H₂ := Fintype.mem_piFinset.mp (mem_product.mp (mem_filter.mp huv).1).2
      have H₁' := Fintype.mem_piFinset.mp (mem_product.mp (mem_filter.mp huv').1).1
      have H₂' := Fintype.mem_piFinset.mp (mem_product.mp (mem_filter.mp huv').1).2
      exact Prod.ext (funext fun i => (hg _ (H₁ i)).2.symm.trans
        ((congrArg f (congrFun (congrArg Prod.fst he) i)).trans (hg _ (H₁' i)).2))
        (funext fun i => (hg _ (H₂ i)).2.symm.trans
          ((congrArg f (congrFun (congrArg Prod.snd he) i)).trans (hg _ (H₂' i)).2))
  · rw [not_nonempty_iff_eq_empty] at hA
    subst A
    cases s with
    | zero =>
      have hu : (univ : Finset (Fin 0)) = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun i _ => i.elim0)
      simp [eqCount, Fintype.piFinset_of_isEmpty, hu]
    | succ s => simp [eqCount]

private theorem polynomial_shell (P : Polynomial ℤ) (hP : 1 ≤ P.natDegree)
    (hLead : 0 < P.leadingCoeff) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ T : ℕ, ∀ M ≥ T, ∀ x ∈ Ioc (M / 2) M,
      a * (M : ℝ) ^ P.natDegree ≤ ((2 * P.eval (x : ℤ) : ℤ) : ℝ) ∧
      ((2 * P.eval (x : ℤ) : ℤ) : ℝ) ≤ b * (M : ℝ) ^ P.natDegree := by
  let Q := P.map (Int.castRingHom ℝ)
  let d := P.natDegree
  let c : ℝ := P.leadingCoeff
  have hc : 0 < c := Int.cast_pos.mpr hLead
  have hcast : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have hP₀ : P ≠ 0 := by
    intro h
    simp [h] at hP
  have hDegree : Q.degree = ((Polynomial.X : Polynomial ℝ) ^ d).degree := by
    dsimp only [Q]
    rw [Polynomial.degree_map_eq_of_injective hcast, Polynomial.degree_eq_natDegree hP₀]
    simp [d]
  have hQLead : Q.leadingCoeff = c := Polynomial.leadingCoeff_map_of_injective hcast _
  have hLimit : Tendsto (fun x : ℝ => Q.eval x / x ^ d) atTop (𝓝 c) := by
    simpa [hQLead] using Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq hDegree
  have hEval (x : ℕ) : Q.eval (x : ℝ) = ((P.eval (x : ℤ) : ℤ) : ℝ) := by
    simpa only [Q, Int.coe_castRingHom, Int.cast_natCast] using
      (Polynomial.eval_map_apply (Int.castRingHom ℝ) (x : ℤ) (p := P))
  have hRatio : Tendsto (fun x : ℕ => ((P.eval (x : ℤ) : ℤ) : ℝ) / (x : ℝ) ^ d) atTop (𝓝 c) := by
    have h := hLimit.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    change Tendsto (fun x : ℕ => Q.eval (x : ℝ) / (x : ℝ) ^ d) atTop (𝓝 c) at h
    simpa only [hEval] using h
  have hLo := hRatio.eventually_const_lt (show c / 2 < c by linarith only [hc])
  have hHi := hRatio.eventually_lt_const (show c < 2 * c by linarith only [hc])
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hLo.and hHi)
  refine ⟨c / (2:ℝ)^d, 4 * c, by positivity, by positivity, 2 * T + 2, ?_⟩
  intro M hM x hx
  obtain ⟨hxLo, hxHi⟩ := mem_Ioc.mp hx
  have hxT : T ≤ x := by omega
  have hx0 : 0 < (x : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hlo, hhi⟩ := hT x hxT
  have hLower := (lt_div_iff₀ (pow_pos hx0 d)).mp hlo
  have hUpper := (div_lt_iff₀ (pow_pos hx0 d)).mp hhi
  have hMx : (M : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast (show M ≤ 2*x by omega)
  push_cast
  change c / (2:ℝ)^d * (M:ℝ)^d ≤ _ ∧ _ ≤ 4*c*(M:ℝ)^d
  constructor
  · calc c / (2:ℝ)^d * (M:ℝ)^d ≤ c / (2:ℝ)^d * (2*(x:ℝ))^d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg M) hMx _) (by positivity)
      _ = c * (x:ℝ)^d := by rw [mul_pow, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      _ ≤ _ := by linarith only [hLower]
  · have hp := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx0.le (Nat.cast_le.mpr hxHi) d) (show 0 ≤ 2*c by positivity)
    linarith only [hUpper, hp]

private theorem geometric_cell {b n : ℝ} (hb₀ : 0 ≤ b) (hb : b ≤ n) {J : ℕ}
    (hn : n ≤ (2 : ℝ)^J * b) :
    ∃ j ≤ J, (2 : ℝ)^j * b / 4 ≤ n ∧ n ≤ (2 : ℝ)^j * b := by
  induction J with
  | zero =>
    simp only [pow_zero, one_mul] at hn
    exact ⟨0, le_rfl, by simp only [pow_zero, one_mul]; linarith only [hb₀, hb], by simpa⟩
  | succ J ih =>
    by_cases h : n ≤ (2 : ℝ)^J * b
    · obtain ⟨j, hj, hl, hu⟩ := ih h
      exact ⟨j, Nat.le_succ_of_le hj, hl, hu⟩
    · refine ⟨J + 1, le_rfl, ?_, hn⟩
      rw [pow_succ]
      have hpow : 0 ≤ (2:ℝ)^J*b := by positivity
      linarith only [lt_of_not_ge h, hpow]

private theorem slice_bound_of_moment {M s d : ℕ} {Z ϑ η a b α u C K : ℝ}
    (hM : 1 ≤ M) (hs : 1 ≤ s) (ha : 0 < a) (hb : 0 < b) (hϑ : 0 < ϑ)
    (hη : 0 < η) (hC : 0 < C) (hK : 0 < K)
    (hZlo : a * (M:ℝ)^d ≤ Z) (hZhi : Z ≤ b * (M:ℝ)^d)
    (hBig : (d:ℝ) * (1/2 + (2*(s:ℝ)+1)*η) + u ≤ (s:ℝ) * α)
    (hSmall : 1 + (d:ℝ) * (2 * (-1/8 + η)) ≤ α) {m : ℕ} (hm : m ≤ M)
    (hMoment : K * Z ^ (-1/8 + η) ≤ ϑ →
      ((m:ℝ) * ϑ) ^ (2*s) ≤ C * Z ^ (1/2 + (2*(s:ℝ)+1)*η) * (M:ℝ)^u * (m:ℝ)^s) :
    (m:ℝ) * ϑ ^ 2 ≤
      (max 1 (C * b ^ (1/2 + (2*(s:ℝ)+1)*η)) + K^2 * a ^ (2*(-1/8+η)) +
        K^2 * b ^ (2*(-1/8+η))) * (M:ℝ)^α := by
  let p : ℝ := 1/2 + (2*(s:ℝ)+1)*η
  let r : ℝ := -1/8 + η
  let L : ℝ := max 1 (C * b^p)
  let Y : ℝ := M
  have hY : 1 ≤ Y := Nat.one_le_cast.mpr hM
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hZ₀ : 0 < Z := (mul_pos ha (pow_pos hY₀ d)).trans_le hZlo
  have hP : 0 ≤ p := by dsimp [p]; positivity
  have hL : 1 ≤ L := le_max_left _ _
  have hrpow (c t : ℝ) (hc : 0 ≤ c) :
      (c * Y^d)^t = c^t * Y^((d:ℝ)*t) := by
    rw [Real.mul_rpow hc (by positivity), ← Real.rpow_natCast_mul hY₀.le]
  have hSum : (m:ℝ) * ϑ ^ 2 ≤ (L + K^2*a^(2*r) + K^2*b^(2*r)) * Y^α := by
    rcases eq_or_ne m 0 with rfl | hm₀
    · simp only [Nat.cast_zero, zero_mul]
      positivity
    by_cases ht : K * Z^r ≤ ϑ
    · have hUpper : Z^p ≤ b^p * Y^((d:ℝ)*p) :=
        (Real.rpow_le_rpow hZ₀.le hZhi hP).trans_eq (hrpow _ _ hb.le)
      have hScale : C * Z^p * Y^u ≤ (L * Y^α)^s := by
        calc C * Z^p * Y^u ≤ C * (b^p * Y^((d:ℝ)*p)) * Y^u := by gcongr
          _ = (C*b^p) * Y^((d:ℝ)*p+u) := by rw [Real.rpow_add hY₀]; ring
          _ ≤ L^s * Y^((s:ℝ)*α) := by
            apply mul_le_mul
            · exact (le_max_right _ _).trans (by simpa only [pow_one] using pow_le_pow_right₀ hL hs)
            · exact Real.rpow_le_rpow_of_exponent_le hY hBig
            · positivity
            · positivity
          _ = (L * Y^α)^s := by
            rw [mul_pow, ← Real.rpow_mul_natCast hY₀.le, mul_comm (s:ℝ)]
      have hPow : ((m:ℝ) * ϑ^2)^s * (m:ℝ)^s ≤ (L * Y^α)^s * (m:ℝ)^s := by
        calc _ = ((m:ℝ) * ϑ)^(2*s) := by rw [pow_mul]; ring
          _ ≤ _ := (hMoment ht).trans (mul_le_mul_of_nonneg_right hScale (by positivity))
      have hmpos : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm₀)
      have hle := (pow_le_pow_iff_left₀ (by positivity : 0 ≤ (m:ℝ)*ϑ^2)
        (by positivity : 0 ≤ L*Y^α) (by omega : s ≠ 0)).mp
          (le_of_mul_le_mul_right hPow (pow_pos hmpos s))
      exact hle.trans (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
        (by positivity))
    · have hsmall : ϑ^2 ≤ K^2 * Z^(2*r) := by
        calc ϑ^2 ≤ (K*Z^r)^2 := pow_le_pow_left₀ hϑ.le (le_of_not_ge ht) _
          _ = _ := by rw [mul_pow, ← Real.rpow_mul_natCast hZ₀.le]; congr 2; push_cast; ring
      have hCast : (m:ℝ) ≤ Y := Nat.cast_le.mpr hm
      have hTwo : Y * Z^(2*r) ≤ (a^(2*r) + b^(2*r)) * Y^α := by
        have hAl (c : ℝ) (hc : 0 < c) (h : Z^(2*r) ≤ (c*Y^d)^(2*r)) :
            Y * Z^(2*r) ≤ c^(2*r) * Y^α := by
          calc _ ≤ Y * (c*Y^d)^(2*r) := mul_le_mul_of_nonneg_left h hY₀.le
            _ = c^(2*r) * Y^(1+(d:ℝ)*(2*r)) := by
              rw [hrpow _ _ hc.le, Real.rpow_add hY₀, Real.rpow_one]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY hSmall) (by positivity)
        rcases le_or_gt 0 (2*r) with hr | hr
        · exact (hAl b hb (Real.rpow_le_rpow hZ₀.le hZhi hr)).trans (by gcongr; linarith [Real.rpow_nonneg ha.le (2*r)])
        · exact (hAl a ha (Real.rpow_le_rpow_of_nonpos (by positivity) hZlo hr.le)).trans (by gcongr; linarith [Real.rpow_nonneg hb.le (2*r)])
      calc (m:ℝ) * ϑ ^ 2 ≤ Y * (K^2 * Z^(2*r)) := by gcongr
        _ = K^2 * (Y * Z^(2*r)) := by ring
        _ ≤ K^2 * ((a^(2*r) + b^(2*r)) * Y^α) := mul_le_mul_of_nonneg_left hTwo (by positivity)
        _ = (K^2*a^(2*r) + K^2*b^(2*r)) * Y^α := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity)
  exact hSum

private theorem polynomial_shell_count (P : Polynomial ℤ) (hP : 1 ≤ P.natDegree)
    (hLead : 0 < P.leadingCoeff) (bad : ℝ → ℕ → Prop) {α : ℝ} (hα : 0 < α)
    (hSlice : ∀ a b : ℝ, 0 < a → 0 < b → ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ,
      ∀ M ≥ T, ∀ Z ϑ : ℝ, 0 < ϑ →
        a * (M : ℝ) ^ P.natDegree ≤ Z → Z ≤ b * (M : ℝ) ^ P.natDegree →
        ∀ A ⊆ Ioc (M/2) M,
          (∀ x ∈ A, bad ϑ x ∧ Z/4 ≤ (((2 * P.eval (x:ℤ)) : ℤ) : ℝ) ∧
            (((2 * P.eval (x:ℤ)) : ℤ) : ℝ) ≤ Z) →
          (A.card : ℝ) * ϑ^2 ≤ C * (M : ℝ)^α) :
    ∃ D : ℝ, 0 < D ∧ ∀ (X ϑ : ℝ), 2 ≤ X → 0 < ϑ → ϑ ≤ 1 →
      ∀ _ : DecidablePred (bad ϑ),
      ((((Icc 1 (Nat.floor X)).filter (bad ϑ)).card : ℕ) : ℝ) ≤ D * (1/ϑ^2) * X^α := by
  classical
  obtain ⟨a, b, ha, hb, T₀, hPval⟩ := polynomial_shell P hP hLead
  obtain ⟨J, hJ₀⟩ := exists_nat_gt (b / a)
  have hJ : b ≤ (2:ℝ)^J * a := by
    have hj := (div_lt_iff₀ ha).mp hJ₀
    have hjpow : (J:ℝ) ≤ (2:ℝ)^J := by exact_mod_cast (Nat.lt_two_pow_self (n := J)).le
    exact hj.le.trans (mul_le_mul_of_nonneg_right hjpow ha.le)
  obtain ⟨C, hC, T₁, hT₁⟩ := hSlice a ((2:ℝ)^J*a) ha (by positivity)
  let T := max 1 (max T₀ T₁)
  let L : ℝ := (J+1 : ℕ) * C + (T:ℝ)
  have hL : 0 < L := by positivity
  have hHalf : (2:ℝ)^(-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hα)
  let D := L / (1 - (2:ℝ)^(-α))
  have hD : 0 < D := div_pos hL (sub_pos.mpr hHalf)
  have hDrel : D * (2:ℝ)^(-α) + L = D := by
    have h := div_mul_cancel₀ L (sub_pos.mpr hHalf).ne'
    change D * (1 - (2:ℝ)^(-α)) = L at h
    linarith only [h]
  refine ⟨D, hD, ?_⟩
  intro X ϑ hX hϑ hϑ₁ inst
  let F (M : ℕ) := (Icc 1 M).filter (bad ϑ)
  let H (M : ℕ) := (Ioc (M/2) M).filter (bad ϑ)
  have hϑ₂ : ϑ^2 ≤ 1 := by nlinarith only [hϑ, hϑ₁]
  have hstep (M : ℕ) (hM : 1 ≤ M) : (H M).card * ϑ^2 ≤ L * (M : ℝ)^α := by
    have hM₁ : (1:ℝ) ≤ (M:ℝ) := Nat.one_le_cast.mpr hM
    by_cases hMT : T ≤ M
    · let Z (j : ℕ) := (2:ℝ)^j * (a * (M:ℝ)^P.natDegree)
      let A (j : ℕ) := (H M).filter (fun x : ℕ => Z j / 4 ≤ (((2 * P.eval (x:ℤ)) : ℤ):ℝ) ∧
        (((2 * P.eval (x:ℤ)) : ℤ):ℝ) ≤ Z j)
      have hCover : H M ⊆ (range (J+1)).biUnion A := by
        intro x hx
        have hxI : x ∈ Ioc (M/2) M := (mem_filter.mp hx).1
        obtain ⟨hlo,hhi⟩ := hPval M (by dsimp [T] at hMT; omega) x hxI
        have hu := mul_le_mul_of_nonneg_right hJ (pow_nonneg (Nat.cast_nonneg M) P.natDegree)
        rw [mul_assoc] at hu
        obtain ⟨j,hj,hjl,hju⟩ := geometric_cell (by positivity) hlo (hhi.trans hu)
        exact mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),mem_filter.mpr ⟨hx,hjl,hju⟩⟩
      have hpiece (j : ℕ) (hj : j ∈ range (J+1)) : (A j).card * ϑ^2 ≤ C*(M:ℝ)^α := by
        have hj' : j ≤ J := by have := mem_range.mp hj; omega
        refine hT₁ M (by dsimp [T] at hMT; omega) (Z j) ϑ hϑ ?_ ?_ (A j) ?_ ?_
        · exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
        · rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj') (by positivity)
        · exact fun x hx => (mem_filter.mp (mem_filter.mp hx).1).1
        · intro x hx
          exact ⟨(mem_filter.mp (mem_filter.mp hx).1).2, (mem_filter.mp hx).2⟩
      calc (H M).card * ϑ^2 ≤ (∑ j ∈ range (J+1), (A j).card : ℕ) * ϑ^2 :=
            mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr ((card_le_card hCover).trans card_biUnion_le)) (sq_nonneg ϑ)
        _ = ∑ j ∈ range (J+1), (A j).card * ϑ^2 := by rw [Nat.cast_sum, sum_mul]
        _ ≤ ∑ _j ∈ range (J+1), C*(M:ℝ)^α := sum_le_sum hpiece
        _ = ((J+1 : ℕ) * C) * (M:ℝ)^α := by simp [mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg T)) (by positivity)
    · have hc : (H M).card ≤ M := by
        refine (card_filter_le _ _).trans ?_
        rw [Nat.card_Ioc]
        exact Nat.sub_le _ _
      calc (H M).card * ϑ^2 ≤ (H M).card := mul_le_of_le_one_right (by positivity) hϑ₂
        _ ≤ T := Nat.cast_le.mpr (hc.trans (le_of_not_ge hMT))
        _ ≤ L * (M:ℝ)^α := by
          exact (le_add_of_nonneg_left (by positivity)).trans
            (le_mul_of_one_le_right hL.le (Real.one_le_rpow hM₁ hα.le))
  have hAll (M : ℕ) : (F M).card * ϑ^2 ≤ D * (M:ℝ)^α := by
    induction M using Nat.strong_induction_on with
    | _ M ih =>
      by_cases hM : M = 0
      · subst M
        simp [F, Real.zero_rpow hα.ne']
      have hM' : 0 < M := Nat.pos_of_ne_zero hM
      have hSub : F M ⊆ F (M/2) ∪ H M := by
        intro x hx
        obtain ⟨hxI,hxB⟩ := mem_filter.mp hx
        obtain ⟨hx₁,hxM⟩ := mem_Icc.mp hxI
        by_cases h : x ≤ M/2
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hx₁,h⟩,hxB⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge h,hxM⟩,hxB⟩)
      have hCast : ((M/2 : ℕ):ℝ) ≤ (M:ℝ)/2 := by
        simpa using (Nat.cast_div_le (α := ℝ) (m := M) (n := 2))
      have hp : ((M/2 : ℕ):ℝ)^α ≤ (M:ℝ)^α * (2:ℝ)^(-α) := by
        rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, ← Real.div_rpow (by positivity) (by norm_num)]
        exact Real.rpow_le_rpow (by positivity) hCast hα.le
      calc (F M).card * ϑ^2 ≤ ((F (M/2)).card + (H M).card : ℕ) * ϑ^2 :=
            mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr ((card_le_card hSub).trans (card_union_le _ _))) (sq_nonneg ϑ)
        _ ≤ D * ((M/2 : ℕ):ℝ)^α + L*(M:ℝ)^α := by
          rw [Nat.cast_add, add_mul]
          exact add_le_add (ih (M/2) (Nat.div_lt_self hM' (by decide))) (hstep M hM')
        _ ≤ D * ((M:ℝ)^α * (2:ℝ)^(-α)) + L*(M:ℝ)^α :=
          (add_le_add_left (mul_le_mul_of_nonneg_left hp hD.le) _)
        _ = (D * (2:ℝ)^(-α) + L) * (M:ℝ)^α := by ring
        _ = D * (M:ℝ)^α := by rw [hDrel]
  have hfloor : ((Nat.floor X : ℕ):ℝ)^α ≤ X^α :=
    Real.rpow_le_rpow (by positivity) (Nat.floor_le (by linarith)) hα.le
  rw [show D*(1/ϑ^2)*X^α = D*X^α/ϑ^2 by ring, le_div_iff₀ (sq_pos_of_pos hϑ)]
  exact (hAll _).trans (mul_le_mul_of_nonneg_left hfloor hD.le)

private def polyTarget (P : Polynomial ℤ) (x : ℕ) : ℤ := 2 * P.eval (x : ℤ)

private def badAt (R S : ℕ → ℝ) (P : Polynomial ℤ) (ϑ : ℝ) (x : ℕ) : Prop :=
  let n := polyTarget P x
  4 ≤ n ∧ ϑ * (n:ℝ) < |R n.toNat - (n:ℝ) * S n.toNat|

private theorem polynomial_from_energy (P : Polynomial ℤ) (hP : 1 ≤ P.natDegree)
    (hLead : 0 < P.leadingCoeff) (R S : ℕ → ℝ) (s D : ℕ) (hs : 1 ≤ s) (hD : 1 ≤ D)
    {α u η : ℝ} (hα : 0 < α) (hη : 0 < η)
    (hBig : (P.natDegree:ℝ) * (1/2 + (2*(s:ℝ)+1)*η) + u ≤ (s:ℝ) * α)
    (hSmall : 1 + (P.natDegree:ℝ) * (2 * (-1/8 + η)) ≤ α)
    (En : Finset ℕ → ℝ)
    (hScale : ∃ C : ℝ, 0 < C ∧ ∃ K : ℝ, 0 < K ∧ ∃ Z₀ : ℝ, 1 ≤ Z₀ ∧
      ∀ (Z ϑ : ℝ) (T : Finset ℕ), Z₀ ≤ Z → K * Z ^ (-1 / 8 + η) ≤ ϑ →
        (∀ n ∈ T, Even n ∧ Z / 4 ≤ (n : ℝ) ∧ (n : ℝ) ≤ Z ∧
          ϑ * (n : ℝ) < |R n - (n : ℝ) * S n|) →
        ((T.card : ℝ) * ϑ) ^ (2 * s) ≤ C * Z ^ (1 / 2 + (2 * (s : ℝ) + 1) * η) * En T)
    (hEnergy : ∀ b : ℝ, 0 < b → ∃ C : ℝ, 0 < C ∧
      ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
        (∀ x ∈ A, 0 ≤ polyTarget P x ∧ (polyTarget P x:ℝ) ≤ b * (M:ℝ)^P.natDegree) →
        let T := A.image (fun x => (polyTarget P x).toNat)
        En T ≤ C * (M:ℝ)^u * (T.card:ℝ)^s)
    (hFib : ∀ A : Finset ℕ, (∀ x ∈ A, 0 ≤ polyTarget P x) →
      A.card ≤ D * (A.image fun x => (polyTarget P x).toNat).card) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X ϑ : ℝ), 2 ≤ X → 0 < ϑ → ϑ ≤ 1 →
      ∀ _ : DecidablePred (badAt R S P ϑ),
        (((Icc 1 (Nat.floor X)).filter (badAt R S P ϑ)).card : ℝ) ≤ C * (1/ϑ^2) * X^α := by
  obtain ⟨C, hC, K, hK, Z₀, hZ₀, H⟩ := hScale
  refine polynomial_shell_count P hP hLead (badAt R S P) hα ?_
  intro a b ha hb
  obtain ⟨E,hE,HE⟩ := hEnergy b hb
  obtain ⟨M₀,hM₀⟩ := exists_nat_gt (Z₀/a)
  let L : ℝ := max 1 (C*E * b^(1/2+(2*(s:ℝ)+1)*η)) + K^2*a^(2*(-1/8+η)) + K^2*b^(2*(-1/8+η))
  have hL : 0 < L := by
    dsimp [L]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (zero_lt_one.trans_le (le_max_left _ _)) (by positivity)) (by positivity)
  refine ⟨D*L, by positivity, max 2 M₀, ?_⟩
  intro M hMM Z ϑ hϑ hZlo hZhi A hA hBad
  have hM₂ : 2 ≤ M := (le_max_left _ _).trans hMM
  have hM : 1 ≤ M := by omega
  have hZ₁ : Z₀ ≤ Z := by
    have hMa := (div_lt_iff₀ ha).mp (hM₀.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hMM)))
    rw [mul_comm] at hMa
    have hpow : (M:ℝ) ≤ (M:ℝ)^P.natDegree := by
      simpa only [pow_one] using pow_le_pow_right₀ (Nat.one_le_cast.mpr hM : 1 ≤ (M:ℝ)) hP
    exact hMa.le.trans ((mul_le_mul_of_nonneg_left hpow ha.le).trans hZlo)
  let T := A.image (fun x => (polyTarget P x).toNat)
  have hPos (x : ℕ) (hx : x ∈ A) : 0 ≤ polyTarget P x := by
    have h := (hBad x hx).1.1
    omega
  have hT (n : ℕ) (hn : n ∈ T) : Even n ∧ Z / 4 ≤ (n:ℝ) ∧ (n:ℝ) ≤ Z ∧
      ϑ * (n:ℝ) < |R n - (n:ℝ) * S n| := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    have hnz : ((polyTarget P x).toNat : ℤ) = polyTarget P x := Int.toNat_of_nonneg (hPos x hx)
    have hnr : (((polyTarget P x).toNat : ℕ):ℝ) = (polyTarget P x:ℝ) := by exact_mod_cast hnz
    have hev : Even (polyTarget P x) := ⟨P.eval (x:ℤ), by unfold polyTarget; ring⟩
    have hev' : Even (polyTarget P x).toNat := by exact_mod_cast (show Even ((polyTarget P x).toNat : ℤ) by rwa [hnz])
    obtain ⟨hb,hlo,hhi⟩ := hBad x hx
    rw [hnr]
    exact ⟨hev', hlo, hhi, hb.2⟩
  have hAI : A ⊆ Icc 1 M := by
    intro x hx
    have h := mem_Ioc.mp (hA hx)
    exact mem_Icc.mpr ⟨by omega,h.2⟩
  have hAm : A.card ≤ M := (card_le_card hAI).trans (by rw [Nat.card_Icc]; omega)
  have hTm : T.card ≤ M := (card_image_le (s := A)).trans hAm
  have hMmt (ht : K * Z ^ (-1 / 8 + η) ≤ ϑ) :
      ((T.card:ℝ) * ϑ)^(2*s) ≤ (C*E) * Z^(1/2+(2*(s:ℝ)+1)*η) * (M:ℝ)^u * (T.card:ℝ)^s := by
    have h := HE M hM₂ A hAI (fun x hx => ⟨hPos x hx,(hBad x hx).2.2.trans hZhi⟩)
    have hZp : 0 < Z := zero_lt_one.trans_le (hZ₀.trans hZ₁)
    exact (H Z ϑ T hZ₁ ht hT).trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring))
  have hMain := slice_bound_of_moment hM hs ha hb hϑ hη (mul_pos hC hE) hK hZlo hZhi hBig hSmall hTm hMmt
  have hc : (A.card:ℝ) ≤ (D:ℝ) * (T.card:ℝ) := by exact_mod_cast hFib A hPos
  calc (A.card:ℝ) * ϑ^2 ≤ ((D:ℝ) * (T.card:ℝ)) * ϑ^2 :=
        mul_le_mul_of_nonneg_right hc (sq_nonneg ϑ)
    _ ≤ ((D:ℝ)*L) * (M:ℝ)^α := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hMain (Nat.cast_nonneg D)

private theorem exponent_budget {d s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s)
    {α u ε : ℝ} (hε : 0 < ε) (hEq : (d:ℝ)/2 + u = (s:ℝ)*α)
    (hSmall : 1-(d:ℝ)/4 ≤ α) :
    ∃ η : ℝ, 0 < η ∧
      (d:ℝ) * (1/2+(2*(s:ℝ)+1)*η) + (u+ε/2) ≤ (s:ℝ)*(α+ε) ∧
      1+(d:ℝ)*(2*(-1/8+η)) ≤ α+ε := by
  have hdR : (1:ℝ) ≤ (d:ℝ) := Nat.one_le_cast.mpr hd
  have hsR : (1:ℝ) ≤ (s:ℝ) := Nat.one_le_cast.mpr hs
  let η := ε / (8 * (d:ℝ) * (2*(s:ℝ)+1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hcalc : (d:ℝ)*(2*(s:ℝ)+1)*η = ε / 8 := by
    dsimp [η]
    have hd₀ : (d:ℝ) ≠ 0 := by positivity
    have hs₀ : 2*(s:ℝ)+1 ≠ 0 := by positivity
    field_simp
  refine ⟨η,hη,?_,?_⟩
  · have hmono := mul_le_mul_of_nonneg_right hsR hε.le
    nlinarith only [hcalc,hEq,hmono,hε]
  · have hmul : (d:ℝ)*(2*η) ≤ (d:ℝ)*(2*(s:ℝ)+1)*η := by
      calc (d:ℝ)*(2*η) = (d:ℝ)*2*η := by ring
        _ ≤ _ := by gcongr; linarith only [hsR]
    nlinarith only [hmul,hcalc,hSmall,hε]

end KcPolyDev

namespace KcPolyDev

open Finset
open WeycherSparseQuartic.QuarticProgressionCount

private noncomputable def doublePoly (P : Polynomial ℤ) := Polynomial.C (2 : ℤ) * P

private theorem degree_double (P : Polynomial ℤ) : (doublePoly P).natDegree = P.natDegree :=
  Polynomial.natDegree_C_mul (by decide : (2 : ℤ) ≠ 0)

private theorem eval_double (P : Polynomial ℤ) (x : ℕ) :
    (doublePoly P).eval (x:ℤ) = polyTarget P x := by simp [doublePoly, polyTarget]

private theorem target_fibres (P : Polynomial ℤ) (hP : 1 ≤ P.natDegree) (A : Finset ℕ)
    (hPos : ∀ x ∈ A, 0 ≤ polyTarget P x) :
    A.card ≤ P.natDegree * (A.image fun x => (polyTarget P x).toNat).card := by
  let B := A.map (Nat.castEmbedding : ℕ ↪ ℤ)
  let S := A.image (fun x => (polyTarget P x).toNat)
  have hp : 0 < (doublePoly P).natDegree := by rw [degree_double]; omega
  have hT (x : ℤ) (hx : x ∈ B) : ((doublePoly P).eval x).toNat ∈ S ∧ 0 ≤ (doublePoly P).eval x := by
    obtain ⟨n,hn,rfl⟩ := mem_map.mp hx
    change ((doublePoly P).eval (n:ℤ)).toNat ∈ S ∧ 0 ≤ (doublePoly P).eval (n:ℤ)
    rw [eval_double]
    exact ⟨mem_image_of_mem _ hn,hPos n hn⟩
  have h := KcPolynomial.imageCard (doublePoly P) hp B S (fun x hx => (hT x hx).1) (fun x hx => (hT x hx).2)
  simpa only [B, card_map, degree_double, mul_comm S.card] using h

private theorem output_energy_of_input (P : Polynomial ℤ) (hP : 1 ≤ P.natDegree) (s : ℕ) (u : ℝ)
    (hEnergy : ∃ E : ℝ, 0 < E ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      (∀ x ∈ A, 0 ≤ polyTarget P x) →
      (eqCount s A (fun x => (polyTarget P x).toNat) : ℝ) ≤ E*(M:ℝ)^u*(A.card:ℝ)^s) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      (∀ x ∈ A, 0 ≤ polyTarget P x) →
      let T := A.image (fun x => (polyTarget P x).toNat)
      (eqCount s T id : ℝ) ≤ C*(M:ℝ)^u*(T.card:ℝ)^s := by
  obtain ⟨E,hE,HE⟩ := hEnergy
  have hd : 0 < (P.natDegree:ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨E*(P.natDegree:ℝ)^s, by positivity, ?_⟩
  intro M hM A hA hp
  let T := A.image (fun x => (polyTarget P x).toNat)
  have hc : (A.card:ℝ) ≤ (P.natDegree:ℝ)*(T.card:ℝ) := by exact_mod_cast target_fibres P hP A hp
  calc (eqCount s T id:ℝ) ≤ (eqCount s A (fun x => (polyTarget P x).toNat):ℝ) := by
        exact_mod_cast eqCount_image_le s A (fun x => (polyTarget P x).toNat)
    _ ≤ _ := (HE M hM A hA hp).trans ?_
  calc E*(M:ℝ)^u*(A.card:ℝ)^s ≤ E*(M:ℝ)^u*((P.natDegree:ℝ)*(T.card:ℝ))^s := by gcongr
    _ = _ := by rw [mul_pow]; ring

private theorem target_four_le (P : Polynomial ℤ) (A : Finset ℕ) (hp : ∀ x ∈ A, 0 ≤ polyTarget P x) :
    let B := A.map (Nat.castEmbedding : ℕ ↪ ℤ)
    eqCount 4 A (fun x => (polyTarget P x).toNat) ≤
      (matchSet (population B) (population B) (total P.eval) (total P.eval)).card := by
  classical
  let B := A.map (Nat.castEmbedding : ℕ ↪ ℤ)
  let f (v : Fin 4 → ℕ) : Quad := ((v 0,v 1),(v 2,v 3))
  have hf (v : Fin 4 → ℕ) (hv : ∀ i, v i ∈ A) : f v ∈ population B := by
    have h (i : Fin 4) : ((v i:ℕ):ℤ) ∈ B := mem_map.mpr ⟨v i,hv i,rfl⟩
    exact mem_product.mpr ⟨mem_product.mpr ⟨h 0,h 1⟩,mem_product.mpr ⟨h 2,h 3⟩⟩
  have hi : Function.Injective f := by
    intro v w he
    funext i
    have h₀ : v 0 = w 0 := Int.ofNat.inj (congrArg (fun z : Quad => z.1.1) he)
    have h₁ : v 1 = w 1 := Int.ofNat.inj (congrArg (fun z : Quad => z.1.2) he)
    have h₂ : v 2 = w 2 := Int.ofNat.inj (congrArg (fun z : Quad => z.2.1) he)
    have h₃ : v 3 = w 3 := Int.ofNat.inj (congrArg (fun z : Quad => z.2.2) he)
    fin_cases i <;> assumption
  unfold eqCount matchSet
  refine card_le_card_of_injOn (fun uv => (f uv.1,f uv.2)) ?_ ?_
  · intro uv huv
    obtain ⟨hm,he⟩ := mem_filter.mp huv
    obtain ⟨hu,hv⟩ := mem_product.mp hm
    have H₁ := Fintype.mem_piFinset.mp hu
    have H₂ := Fintype.mem_piFinset.mp hv
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hf _ H₁,hf _ H₂⟩,?_⟩
    have heZ : (∑ i, polyTarget P (uv.1 i)) = ∑ i, polyTarget P (uv.2 i) := by
      have h (v : Fin 4 → ℕ) (hv : ∀ i, v i ∈ A) :
          ((∑ i, (polyTarget P (v i)).toNat : ℕ):ℤ) = ∑ i, polyTarget P (v i) := by
        rw [Nat.cast_sum]
        exact sum_congr rfl (fun i _ => Int.toNat_of_nonneg (hp _ (hv i)))
      rw [← h _ H₁, ← h _ H₂,he]
    simp only [Fin.sum_univ_four, polyTarget] at heZ
    dsimp [total,pairValue,f]
    linarith only [heZ]
  · intro uv _ uv' _ he
    exact Prod.ext (hi (congrArg Prod.fst he)) (hi (congrArg Prod.snd he))

private theorem input_energy_four (P : Polynomial ℤ) (hP : P.natDegree = 3 ∨ P.natDegree = 4)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      (∀ x ∈ A, 0 ≤ polyTarget P x) →
      (eqCount 4 A (fun x => (polyTarget P x).toNat):ℝ) ≤ C*(M:ℝ)^(1+δ)*(A.card:ℝ)^4 := by
  have h := hP.elim (fun h => KcPolynomial.cubic_polynomial_energy P h δ hδ)
    (fun h => WeycherSparseQuartic.QuarticProgressionCount.polynomial_energy P h δ hδ)
  obtain ⟨C,hC,H⟩ := h
  refine ⟨C,hC,?_⟩
  intro M hM A hA hp
  let B := A.map (Nat.castEmbedding : ℕ ↪ ℤ)
  have hB (x : ℤ) (hx : x ∈ B) : 0 ≤ x ∧ x ≤ (M:ℤ) := by
    obtain ⟨n,hn,rfl⟩ := mem_map.mp hx
    change 0 ≤ (n:ℤ) ∧ (n:ℤ) ≤ (M:ℤ)
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast (mem_Icc.mp (hA hn)).2⟩
  have h₁ : (eqCount 4 A (fun x => (polyTarget P x).toNat):ℝ) ≤
      ((matchSet (population B) (population B) (total P.eval) (total P.eval)).card:ℝ) := by
    exact_mod_cast target_four_le P A hp
  exact h₁.trans (by simpa only [B,card_map] using H M hM B hB)

private theorem output_energy_two (P : Polynomial ℤ) (hP : P.natDegree = 2)
    (δ b : ℝ) (hδ : 0 < δ) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      (∀ x ∈ A, 0 ≤ polyTarget P x ∧ (polyTarget P x:ℝ) ≤ b*(M:ℝ)^P.natDegree) →
      let T := A.image (fun x => (polyTarget P x).toNat)
      (eqCount 2 T id:ℝ) ≤ C*(M:ℝ)^δ*(T.card:ℝ)^2 := by
  obtain ⟨C,hC,H⟩ := KcPolynomial.imageEnergy (doublePoly P) (by rw [degree_double,hP])
    (show 0 < δ/2 by positivity)
  let b' := max 1 b
  have hb' : 0 < b' := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C*b'^(δ/2), by positivity,?_⟩
  intro M hM A _ hA
  let T := A.image (fun x => (polyTarget P x).toNat)
  let Z := b'*(M:ℝ)^2
  have hM₁ : (1:ℝ) ≤ (M:ℝ) := Nat.one_le_cast.mpr (by omega)
  have hZ : 1 ≤ Z := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hM₁)
  have hZ' : ∀ n ∈ T, (n:ℝ) ≤ Z := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    have hcast : (((polyTarget P x).toNat : ℕ):ℝ) = (polyTarget P x:ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (hA x hx).1
    rw [hcast]
    apply (hA x hx).2.trans
    rw [hP]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have hPre : ∀ n ∈ T, ∃ x : ℤ, (doublePoly P).eval x = (n:ℤ) := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    exact ⟨(x:ℤ),(eval_double P x).trans (Int.toNat_of_nonneg (hA x hx).1).symm⟩
  change (KcPolyMoment.solCount 2 T id:ℝ) ≤ _
  rw [KcPolynomial.solCount_two]
  refine (H Z T hZ hZ' hPre).trans_eq ?_
  dsimp only [Z]
  rw [Real.mul_rpow hb'.le (by positivity), ← Real.rpow_natCast_mul (by positivity)]
  norm_num
  rw [show (2:ℝ) * (δ/2) = δ by ring]
  ring

end KcPolyDev

namespace KcPolyDev

open Finset

private theorem deviation_from_budget (P : Polynomial ℤ) (hP : 1 ≤ P.natDegree)
    (hLead : 0 < P.leadingCoeff) {s : ℕ} (hs : 1 ≤ s) {α u ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε)
    (hEq : (P.natDegree:ℝ)/2 + u = (s:ℝ)*α) (hSmall : 1-(P.natDegree:ℝ)/4 ≤ α)
    (hEnergy : ∀ b : ℝ, 0 < b → ∃ C : ℝ, 0 < C ∧
      ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
        (∀ x ∈ A, 0 ≤ polyTarget P x ∧ (polyTarget P x:ℝ) ≤ b * (M:ℝ)^P.natDegree) →
        let T := A.image (fun x => (polyTarget P x).toNat)
        (eqCount s T id:ℝ) ≤ C * (M:ℝ)^(u+ε/2) * (T.card:ℝ)^s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X ϑ : ℝ), 2 ≤ X → 0 < ϑ → ϑ ≤ 1 →
      ∀ _ : DecidablePred (badAt KcSq.kR KcSq.kS P ϑ),
        (((Icc 1 (Nat.floor X)).filter (badAt KcSq.kR KcSq.kS P ϑ)).card : ℝ) ≤
          C * (1/ϑ^2) * X^(α+ε) := by
  obtain ⟨η,hη,hB,hS⟩ := exponent_budget hP hs hε hEq hSmall
  exact polynomial_from_energy P hP hLead KcSq.kR KcSq.kS s P.natDegree hs hP
    (by positivity) hη hB hS (fun T => eqCount s T id) (scale_moment s hs hη) hEnergy
    (target_fibres P hP)

private noncomputable def degreeExponent (d : ℕ) : ℝ :=
  if d = 2 then 1/2 else if d = 3 then 5/8 else if d = 4 then 3/4 else 1 - 1/((d:ℝ) + 1)

private theorem degree_energy_arithmetic {d : ℕ} (hd : 5 ≤ d) :
    (d:ℝ)/2 + ((d * (d-1) / 2 : ℕ):ℝ) = (PrimePowerVM.tri d:ℝ)*degreeExponent d := by
  have htri := PrimePowerVM.interp_tri_cast d
  have hpred := PrimePowerVM.interp_tri_cast (d-1)
  have hhalf : d * (d-1) / 2 = PrimePowerVM.tri (d-1) := by
    unfold PrimePowerVM.tri
    rw [show d-1+1=d by omega, mul_comm]
  rw [hhalf, hpred, htri, Nat.cast_sub (show 1 ≤ d by omega)]
  simp only [Nat.cast_one,degreeExponent,if_neg (show d ≠ 2 by omega),if_neg (show d ≠ 3 by omega),
    if_neg (show d ≠ 4 by omega)]
  field_simp
  ring

private theorem poly_count_of_weighted
    (weighted : ∀ d : ℕ, 5 ≤ d → ∀ δ : ℝ, 0 < δ →
      ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → ∀ A ⊆ Icc 1 M,
        ((PrimePowerMoment.fullSolutions A d (PrimePowerVM.tri d)).card:ℝ) ≤
          C*(M:ℝ)^δ*(A.card:ℝ)^PrimePowerVM.tri d)
    (P : Polynomial ℤ) (hDeg : 2 ≤ P.natDegree) (hLead : 0 < P.leadingCoeff)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X ϑ : ℝ), 2 ≤ X → 0 < ϑ → ϑ ≤ 1 →
      ∀ _ : DecidablePred (badAt KcSq.kR KcSq.kS P ϑ),
        (((Icc 1 (Nat.floor X)).filter (badAt KcSq.kR KcSq.kS P ϑ)).card : ℝ) ≤
          C * (1/ϑ^2) * X^(degreeExponent P.natDegree+ε) := by
  have hd : 1 ≤ P.natDegree := by omega
  have hδ : 0 < ε/2 := by positivity
  rcases eq_or_ne P.natDegree 2 with h₂ | h₂
  · refine deviation_from_budget P hd hLead (s := 2) (u := 0) (by decide) ?_ hε ?_ ?_ ?_
    · norm_num [degreeExponent,h₂]
    · norm_num [degreeExponent,h₂]
    · norm_num [degreeExponent,h₂]
    · intro b hb
      simpa only [zero_add] using output_energy_two P h₂ (ε/2) b hδ hb
  by_cases h₃₄ : P.natDegree = 3 ∨ P.natDegree = 4
  · refine deviation_from_budget P hd hLead (s := 4) (u := 1) (by decide) ?_ hε ?_ ?_ ?_
    · rcases h₃₄ with h | h <;> norm_num [degreeExponent,h]
    · rcases h₃₄ with h | h <;> norm_num [degreeExponent,h]
    · rcases h₃₄ with h | h <;> norm_num [degreeExponent,h]
    · intro _ _
      obtain ⟨C,hC,H⟩ := output_energy_of_input P hd 4 (1+ε/2) (input_energy_four P h₃₄ (ε/2) hδ)
      exact ⟨C,hC,fun M hM A hA hp => H M hM A hA (fun x hx => (hp x hx).1)⟩
  have h₅ : 5 ≤ P.natDegree := by omega
  have hα : 0 < degreeExponent P.natDegree := by
    have h₅r : (5:ℝ) ≤ (P.natDegree:ℝ) := by exact_mod_cast h₅
    simp only [degreeExponent,if_neg h₂,if_neg (show P.natDegree ≠ 3 by omega),
      if_neg (show P.natDegree ≠ 4 by omega)]
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith only [h₅r]))
  have hSmall : 1-(P.natDegree:ℝ)/4 ≤ degreeExponent P.natDegree := by
    have h₅r : (5:ℝ) ≤ (P.natDegree:ℝ) := by exact_mod_cast h₅
    linarith only [hα,h₅r]
  let s := PrimePowerVM.tri P.natDegree
  let u : ℝ := ((P.natDegree * (P.natDegree-1) / 2 : ℕ):ℝ)
  have hs : 1 ≤ s := PrimePowerVM.tri_pos hd
  refine deviation_from_budget P hd hLead hs hα hε (u := u) (degree_energy_arithmetic h₅) hSmall ?_
  have hw := weighted P.natDegree h₅ (ε/2) hδ
  have hw' : ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (A : Finset ℕ),
      1 ≤ M → A ⊆ Icc 1 M → ((PrimePowerMoment.fullSolutions A (doublePoly P).natDegree s).card:ℝ) ≤
        C*(M:ℝ)^(ε/2)*(A.card:ℝ)^s := by
    obtain ⟨C,hC,H⟩ := hw
    exact ⟨C,hC,fun M A hM hA => by rw [degree_double]; exact H M hM A hA⟩
  obtain ⟨C,hC,H⟩ := KcPolynomial.eval_energy_of_full (doublePoly P)
    (by rwa [degree_double]) s (ε/2) hw'
  have hInput : ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      (∀ x ∈ A, 0 ≤ polyTarget P x) →
      (eqCount s A (fun x => (polyTarget P x).toNat):ℝ) ≤ C*(M:ℝ)^(u+ε/2)*(A.card:ℝ)^s := by
    refine ⟨C,hC,?_⟩
    intro M hM A hA hp
    have h := H M A (by omega) hA (fun x hx => by rw [eval_double]; exact hp x hx)
    simpa only [degree_double,eval_double,u,eqCount,KcPolyMoment.solCount] using h
  intro _ _
  obtain ⟨D,hD,HD⟩ := output_energy_of_input P hd s (u+ε/2) hInput
  exact ⟨D,hD,fun M hM A hA hp => HD M hM A hA (fun x hx => (hp x hx).1)⟩

end KcPolyDev

theorem Conjectures.Goldbach.KcDeviationPolynomialValues : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let R := fun n : ℤ => ∑ p ∈ Finset.range (n.toNat+1), w p * w (n.toNat-p); let S := fun n : ℤ => 2 * C2 * ∏ p ∈ (n.toNat).primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ φ : Polynomial ℤ, 2 ≤ φ.natDegree → 0 < φ.leadingCoeff → let d := φ.natDegree; let α : ℝ := if d = 2 then 1 / 2 else if d = 3 then 5 / 8 else if d = 4 then 3 / 4 else 1 - 1 / ((d : ℝ) + 1); ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (X ϑ : ℝ), 2 ≤ X → 0 < ϑ → ϑ ≤ 1 → (((Finset.Icc 1 (Nat.floor X)).filter (fun x : ℕ => let n : ℤ := 2 * φ.eval (x : ℤ); 4 ≤ n ∧ |R n - (n : ℝ) * S n| > ϑ * (n : ℝ))).card : ℝ) ≤ C * (1 / ϑ ^ 2) * X ^ (α + ε)) := by
  classical
  intro w twin C2 R S P hDeg hLead d α ε hε
  obtain ⟨C,hC,H⟩ := KcPolyDev.poly_count_of_weighted (fun d hd δ hδ => KcWeightedVM.sparse_full d (by omega) hδ) P hDeg hLead ε hε
  exact ⟨C,hC,fun X ϑ hX hϑ hϑ₁ => H X ϑ hX hϑ hϑ₁ _⟩
