import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory

private theorem stripMom (μ : Measure ℝ) (f g : ℝ → ℝ) (m : ℝ) (hm : 0 < m)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (ef : (∫ r, f r ∂μ) = m) (eg : (∫ r, g r ∂μ) = m) :
    (∫ r, max (f r) (g r) ∂μ) / m = 1 + 1 * ((∫ r, |f r - g r| ∂μ) / (2 * m)) ∧
    (∫ r, min (f r) (g r) ∂μ) / m = 1 + (-1) * ((∫ r, |f r - g r| ∂μ) / (2 * m)) := by
  have ha : Integrable (fun r => |f r - g r|) μ := (hf.sub hg).abs
  have h₁ (r : ℝ) : max (f r) (g r) = (f r + g r + |f r - g r|) / 2 := by
    rcases le_total (f r) (g r) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have h₂ (r : ℝ) : min (f r) (g r) = (f r + g r - |f r - g r|) / 2 := by
    rcases le_total (f r) (g r) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have hs : Integrable (fun r => f r + g r) μ := hf.add hg
  simp_rw [h₁,h₂]
  rw [integral_div, integral_add hs ha, integral_div, integral_sub hs ha,
    integral_add hf hg,ef,eg]
  constructor <;> field_simp <;> ring

private theorem stripMass (μ : Measure ℝ) [IsFiniteMeasure μ] (f g : ℝ → ℝ) (m : ℝ)
    (hm : 0 < m) (hf : Integrable f μ) (hg : Integrable g μ)
    (ef : (∫ r, f r ∂μ) = m) (eg : (∫ r, g r ∂μ) = m) :
    (∫ z : ℝ × ℝ, max (-(f z.1 - g z.1) * (f z.2 - g z.2)) 0 ∂μ.prod μ) =
      2 * m ^ 2 * ((∫ r, |f r - g r| ∂μ) / (2 * m)) ^ 2 := by
  have hd : Integrable (fun r => f r - g r) μ := hf.sub hg
  have ha : Integrable (fun r => |f r - g r|) μ := hd.abs
  have he (x y : ℝ) : max (-x * y) 0 = (|x| * |y| - x * y) / 2 := by
    rw [← abs_mul,neg_mul]
    rcases le_total (x*y) 0 with h | h
    · rw [max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]
      ring
    · rw [max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
      ring
  simp_rw [he]
  rw [integral_div, integral_sub (ha.mul_prod ha) (hd.mul_prod hd),
    integral_prod_mul (f := fun r => |f r - g r|) (g := fun r => |f r - g r|),
    integral_prod_mul (f := fun r => f r - g r) (g := fun r => f r - g r), integral_sub hf hg, ef, eg]
  field_simp
  ring

private theorem stripCube (J x y : ℝ) (hJ : 0 < J) (hx : x = 0 ∨ J ≤ x)
    (hy : 0 ≤ y) (h : y ≤ x) : J^2 * (x-y) ≤ x^3-y^3 := by
  rcases hx with rfl | hx
  · rw [le_antisymm h hy]
    simp
  have h₁ : J^2 ≤ x^2+x*y+y^2 := by
    nlinarith [mul_nonneg (hJ.le.trans hx) hy]
  linarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h)]

private theorem stripCross (J x y u v : ℝ) (hJ : 0 < J)
    (hx : x = 0 ∨ J ≤ x) (hv : v = 0 ∨ J ≤ v) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (h : y ≤ x) (g : u ≤ v) :
    J^4 * ((x-y) * (v-u)) ≤ x^3*v^3 + y^3*u^3 - (x^3*u^3 + y^3*v^3) := by
  have h₁ := stripCube J x y hJ hx hy h
  have h₂ := stripCube J v u hJ hv hu g
  have p₁ := mul_nonneg (sq_nonneg J) (sub_nonneg.mpr h)
  have p₂ := mul_nonneg (sq_nonneg J) (sub_nonneg.mpr g)
  linarith only [mul_le_mul h₁ h₂ p₂ (p₁.trans h₁)]

private theorem stripGain (J k x y u v : ℝ) (hJ : 0 < J) (hk : 0 ≤ k)
    (hx : x = 0 ∨ J ≤ x) (hy : y = 0 ∨ J ≤ y) (hu : u = 0 ∨ J ≤ u)
    (hv : v = 0 ∨ J ≤ v) :
    J^4 * (k * max (-(x-y)*(u-v)) 0) ≤
      (k * (max x y)^3 * (max u v)^3 + k * (min x y)^3 * (min u v)^3) -
        (k * x^3 * u^3 + k * y^3 * v^3) := by
  have hn (t : ℝ) (ht : t = 0 ∨ J ≤ t) : 0 ≤ t := ht.elim (fun h => h.ge) (hJ.le.trans ·)
  rcases le_total y x with h | h <;> rcases le_total v u with g | g
  · rw [max_eq_left h,min_eq_right h,max_eq_left g,min_eq_right g,
      max_eq_right (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr h)) (sub_nonneg.mpr g))]
    simp
  · rw [max_eq_left h,min_eq_right h,max_eq_right g,min_eq_left g,
      max_eq_left (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sub_nonneg.mpr h)) (sub_nonpos.mpr g))]
    linarith only [mul_le_mul_of_nonneg_left (stripCross J x y u v hJ hx hv (hn _ hy) (hn _ hu) h g) hk]
  · rw [max_eq_right h,min_eq_left h,max_eq_left g,min_eq_right g,
      max_eq_left (mul_nonneg (neg_nonneg.mpr (sub_nonpos.mpr h)) (sub_nonneg.mpr g))]
    linarith only [mul_le_mul_of_nonneg_left (stripCross J y x v u hJ hy hu (hn _ hx) (hn _ hv) h g) hk]
  · rw [max_eq_right h,min_eq_left h,max_eq_right g,min_eq_left g,
      max_eq_right (mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr (sub_nonpos.mpr h)) (sub_nonpos.mpr g))]
    linarith

theorem Conjectures.Tfc.StripSwapDeficit : (by
    classical
    exact
    ∀ (q J M Q D : ℝ) (μ : MeasureTheory.Measure ℝ) (U V : ℝ → ℝ) (K : ℝ × ℝ → ℝ),
    9 < q → q < (9983:ℝ)/1000 → 0 < J → 0 < M → 0 < Q → 0 < D →
    let P := μ.prod μ;
    let A := fun r => max (U r) (V r);
    let B := fun r => min (U r) (V r);
    let I := fun (f : ℝ → ℝ) (z : ℝ × ℝ) => K z * (f z.1)^3 * (f z.2)^3;
    let W := fun z : ℝ × ℝ => max (-(U z.1 - V z.1) * (U z.2 - V z.2)) 0;
    let x := (∫ r, |U r - V r| ∂μ) / (2*M);
    let y := (∫ r, |U r ^ (q/2) - V r ^ (q/2)| ∂μ) / (2*Q);
    let a := 4*(q-9)/(3*(q-2));
    let b := 28/(3*(q-2));
    let F := fun t : ℝ => (1+t*x)^a * (1+t*y)^b;
    MeasureTheory.IsFiniteMeasure μ →
    (∀ r, (U r = 0 ∨ J ≤ U r) ∧ (V r = 0 ∨ J ≤ V r)) →
    (∀ᵐ z ∂P, 0 ≤ K z) →
    (∀ f ∈ ({U,V} : Set (ℝ → ℝ)),
      MeasureTheory.Integrable f μ ∧ (∫ r, f r ∂μ) = M ∧
      MeasureTheory.Integrable (fun r => f r ^ (q/2)) μ ∧ (∫ r, f r ^ (q/2) ∂μ) = Q ∧
      MeasureTheory.Integrable (I f) P ∧ (∫ z, I f z ∂P) = D) →
    (∀ f ∈ ({A,B} : Set (ℝ → ℝ)), MeasureTheory.Integrable (I f) P ∧
      (∫ z, I f z ∂P) ≤ D * (((∫ r, f r ∂μ) / M)^a * ((∫ r, f r ^ (q/2) ∂μ) / Q)^b)) →
    MeasureTheory.Integrable (fun z => K z * W z) P →
    (∫ z, W z ∂P) = 2 * M^2 * x^2 ∧
    J^4 * (∫ z, K z * W z ∂P) ≤ D * (F 1 + F (-1) - 2)) := by
  intro q J M Q D μ U V K hq _ hJ hM hQ _ P A B I W x y a b F hμ hj hk huv hab hw
  letI : IsFiniteMeasure μ := hμ
  obtain ⟨hu,eu,huq,euq,hiu,eiu⟩ := huv U (by simp)
  obtain ⟨hv,ev,hvq,evq,hiv,eiv⟩ := huv V (by simp)
  obtain ⟨ha,ea⟩ := hab A (by simp)
  obtain ⟨hb,eb⟩ := hab B (by simp)
  refine ⟨stripMass μ U V M hM hu hv eu ev, ?_⟩
  have hm := stripMom μ U V M hM hu hv eu ev
  have hqm := stripMom μ (fun r => U r ^ (q/2)) (fun r => V r ^ (q/2)) Q hQ huq hvq euq evq
  have hn (t : ℝ) (ht : t = 0 ∨ J ≤ t) : 0 ≤ t := ht.elim (fun h => h.ge) (hJ.le.trans ·)
  have hpow (r : ℝ) : (A r) ^ (q/2) = max (U r ^ (q/2)) (V r ^ (q/2)) ∧
      (B r) ^ (q/2) = min (U r ^ (q/2)) (V r ^ (q/2)) := by
    unfold A B
    rcases le_total (U r) (V r) with h | h
    · have hp := Real.rpow_le_rpow (hn _ (hj r).1) h (show 0 ≤ q / 2 by linarith)
      rw [max_eq_right h,min_eq_left h,max_eq_right hp,min_eq_left hp]
      exact ⟨rfl,rfl⟩
    · have hp := Real.rpow_le_rpow (hn _ (hj r).2) h (show 0 ≤ q / 2 by linarith)
      rw [max_eq_left h,min_eq_right h,max_eq_left hp,min_eq_right hp]
      exact ⟨rfl,rfl⟩
  have ea' : (∫ z, I A z ∂P) ≤ D * F 1 := by
    simp_rw [fun r => (hpow r).1] at ea
    rw [hqm.1, show (∫ r, A r ∂μ) / M = 1 + 1*x from hm.1] at ea
    exact ea
  have eb' : (∫ z, I B z ∂P) ≤ D * F (-1) := by
    simp_rw [fun r => (hpow r).2] at eb
    rw [hqm.2, show (∫ r, B r ∂μ) / M = 1 + (-1)*x from hm.2] at eb
    exact eb
  have hl : (∫ z, J^4 * (K z * W z) ∂P) ≤
      ∫ z, (I A z + I B z) - (I U z + I V z) ∂P := by
    apply integral_mono_ae (hw.const_mul _) ((ha.add hb).sub (hiu.add hiv))
    filter_upwards [hk] with z hz
    exact stripGain J (K z) (U z.1) (V z.1) (U z.2) (V z.2) hJ hz
      (hj z.1).1 (hj z.1).2 (hj z.2).1 (hj z.2).2
  have s1 : Integrable (fun z => I A z + I B z) P := ha.add hb
  have s2 : Integrable (fun z => I U z + I V z) P := hiu.add hiv
  rw [integral_const_mul, integral_sub s1 s2,
    integral_add ha hb, integral_add hiu hiv,eiu,eiv] at hl
  linarith only [hl,ea',eb']
