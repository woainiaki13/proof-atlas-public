import Conjectures.Goldbach.KcDeviationNearPointGrh.MajorBlockIndex
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic


namespace KcNearPointMeshBounds

theorem endpoint_error (A B q : ℕ) (x y : ℝ)
    (hq : 0 < q) (hxy : x ≤ y) (hx : 0 ≤ x)
    (hA : A = ⌊x⌋₊) (hB : B = ⌊y⌋₊) :
    |x - ((A : ℝ) + 1)| +
      |((A : ℝ) + 1 + (q : ℝ) * ((B-A)/q : ℕ)) - y| ≤ (q : ℝ)+2 := by
  have hAx : (A : ℝ) ≤ x := by subst A; exact Nat.floor_le hx
  have hxA : x < (A : ℝ)+1 := by subst A; exact Nat.lt_floor_add_one _
  have hBy : (B : ℝ) ≤ y := by subst B; exact Nat.floor_le (hx.trans hxy)
  have hyB : y < (B : ℝ)+1 := by subst B; exact Nat.lt_floor_add_one _
  have hAB : A ≤ B := by rw [hA,hB]; exact Nat.floor_mono hxy
  have he : A+q*((B-A)/q)+Nat.mod (B-A) q = B := by
    have hd := Nat.mod_add_div (B-A) q
    change Nat.mod (B-A) q + q*((B-A)/q) = B-A at hd
    omega
  have hrem : Nat.mod (B-A) q < q := Nat.mod_lt _ hq
  have heR : (A : ℝ)+(q : ℝ)*((B-A)/q : ℕ)+(Nat.mod (B-A) q : ℕ) = B := by
    exact_mod_cast he
  have hreR : (Nat.mod (B-A) q : ℝ) < q := by exact_mod_cast hrem
  have hr0 : 0 ≤ (Nat.mod (B-A) q : ℝ) := by positivity
  rw [abs_of_neg (sub_neg.mpr hxA)]
  have h1 : -(x-((A:ℝ)+1)) ≤ 1 := by linarith
  have h2 : |((A:ℝ)+1+(q:ℝ)*((B-A)/q:ℕ))-y| ≤ (q:ℝ)+1 := by
    apply abs_le.mpr
    constructor
    · linarith
    · have hqr : (0:ℝ) < q := by exact_mod_cast hq
      linarith
  linarith [add_le_add h1 h2]

theorem block_length (A B q : ℕ) (x y : ℝ)
    (hx : 0 ≤ x) (hxy : x ≤ y)
    (hA : A = ⌊x⌋₊) (hB : B = ⌊y⌋₊) :
    (q : ℝ)*((B-A)/q : ℕ) ≤ y - x + 1 := by
  have hAB : A ≤ B := by rw [hA,hB]; exact Nat.floor_mono hxy
  have hB' : (B : ℝ) ≤ y := by subst B; exact Nat.floor_le (hx.trans hxy)
  have hA' : x < (A : ℝ)+1 := by subst A; exact Nat.lt_floor_add_one _
  have he : A+q*((B-A)/q) ≤ B := by
    have hd := Nat.mod_add_div (B-A) q
    omega
  have heR : (A:ℝ)+(q:ℝ)*((B-A)/q:ℕ) ≤ B := by exact_mod_cast he
  linarith

end KcNearPointMeshBounds


open Set Finset MeasureTheory
open scoped Interval

namespace KcNearPointQuadrature

theorem single_node {f : ℝ → ℂ} (hf : Continuous f)
    {a b u L : ℝ} (hla : a ≤ b)
    (hLip : ∀ x ∈ Icc a b, ‖f u-f x‖ ≤ L) :
    ‖((b-a : ℝ) : ℂ)*f u - ∫ x in a..b, f x‖ ≤ L*(b-a) := by
  rw [← Complex.real_smul, ← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _)]
  simpa only [abs_of_nonneg (sub_nonneg.mpr hla)] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=a) (b:=b) (f:=fun x => f u-f x) (C:=L) (fun x hx => by
        rw [Set.uIoc_of_le hla] at hx
        exact hLip x ⟨hx.1.le,hx.2⟩))

theorem periodic_mesh {f : ℝ → ℂ} (hf : Continuous f)
    (q n : ℕ) (hq : 0 < q) (a L : ℝ) (hL : 0 ≤ L) (c : ℕ → ℂ)
    (hc : ∀ i < q, ‖c i‖ ≤ 1)
    (hLip : ∀ j < n, ∀ i < q, ∀ x ∈ Icc (a+q*j) (a+q*(j+1)),
      ‖f (a+q*j+i)-f x‖ ≤ L*(q:ℝ)) :
    ‖(∑ j ∈ range n, ∑ i ∈ range q, c i * f (a+q*j+i)) -
      ((∑ i ∈ range q, c i) / (q : ℂ)) * (∫ x in a..(a+q*n), f x)‖ ≤
        (n : ℝ)*L*(q : ℝ)^2 := by
  let edge : ℕ → ℝ := fun j => a+(q:ℝ)*j
  let J (j : ℕ) := ∫ x in edge j..edge (j+1), f x
  have hwhole : (∑ j ∈ range n, J j) = ∫ x in a..(a+q*n), f x := by
    simpa [J,edge] using
      (intervalIntegral.sum_integral_adjacent_intervals (a:=edge) (n:=n)
        (f:=f) (μ:=volume) (fun k _ => hf.intervalIntegrable _ _))
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hjump (j : ℕ) : edge (j+1) - edge j = (q : ℝ) := by
    dsimp [edge]
    push_cast
    ring
  have hpoint (j i : ℕ) (hj : j < n) (hi : i < q) :
      ‖c i * (f (edge j+i) - J j / (q:ℂ))‖ ≤ L*(q:ℝ) := by
    have hmono : edge j ≤ edge (j+1) := sub_nonneg.mp (by rw [hjump]; exact hqR.le)
    have hp := single_node hf hmono
      (fun x hx => hLip j hj i hi x (by simpa [edge, Nat.cast_add] using hx))
    rw [hjump] at hp
    push_cast at hp
    have hfdiv : f (edge j+i)-J j/(q:ℂ) =
        ((q:ℂ)*f (edge j+i)-J j)/(q:ℂ) := by field_simp [hqC]
    rw [norm_mul,hfdiv,norm_div,Complex.norm_natCast]
    have hb : ‖(q:ℂ)*f (edge j+i)-J j‖/(q:ℝ) ≤ L*(q:ℝ) :=
      (div_le_iff₀ hqR).mpr hp
    exact (mul_le_mul_of_nonneg_right (hc i hi) (by positivity)).trans
      (by simpa only [one_mul] using hb)
  have hsplit : (∑ j ∈ range n, ∑ i ∈ range q, c i * f (a+q*j+i)) -
      ((∑ i ∈ range q, c i) / (q : ℂ)) * (∫ x in a..(a+q*n), f x) =
      ∑ j ∈ range n, ∑ i ∈ range q, c i * (f (edge j+i) - J j/(q:ℂ)) := by
    rw [← hwhole, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [edge]
    ring
  rw [hsplit]
  calc
    _ ≤ ∑ j ∈ range n, ‖∑ i ∈ range q, c i * (f (edge j+i) - J j/(q:ℂ))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j ∈ range n, ∑ i ∈ range q, L*(q:ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro i hi
      exact hpoint j i (mem_range.mp hj) (mem_range.mp hi)
    _ = _ := by simp [Finset.sum_const,Finset.card_range]; ring


noncomputable def phase (v : ℝ) : ℂ := Complex.exp (Complex.I * (v : ℂ))

theorem norm_phase (v : ℝ) : ‖phase v‖ = 1 := by
  unfold phase
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

theorem phase_sub_le (u v : ℝ) : ‖phase u - phase v‖ ≤ |u-v| := by
  have eq : phase u - phase v = phase v * (phase (u-v)-1) := by
    unfold phase
    rw [mul_sub,mul_one,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [eq,norm_mul,norm_phase,one_mul]
  simpa only [phase,Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=u-v))

theorem pow_lipschitz {u v U : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huU : u ≤ U) (hvU : v ≤ U) (d : ℕ) :
    |u^d-v^d| ≤ (d : ℝ)*U^(d-1)* |u-v| := by
  have forward (a b : ℝ) (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ U) :
      |b^d-a^d| ≤ (d : ℝ)*U^(d-1)*(b-a) := by
    have hdis : ∀ x ∈ Icc a b,
      HasDerivWithinAt (fun x : ℝ => x^d) ((d : ℝ)*x^(d-1)) (Icc a b) x :=
      fun x _ => (hasDerivAt_pow d x).hasDerivWithinAt
    have hbnd : ∀ x ∈ Ico a b, ‖(d : ℝ)*x^(d-1)‖ ≤ (d : ℝ)*U^(d-1) := by
      intro x hx
      have hx0 := ha.trans hx.1
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 (hx.2.le.trans hb) _) (by positivity)
    simpa only [Real.norm_eq_abs] using
      (norm_image_sub_le_of_norm_deriv_le_segment' hdis hbnd b ⟨hab,le_rfl⟩)
  rcases le_total v u with h | h
  · simpa only [abs_of_nonneg (sub_nonneg.mpr h)] using forward v u h hv huU
  · rw [abs_sub_comm (u^d) (v^d), abs_sub_comm u v]
    simpa only [abs_of_nonneg (sub_nonneg.mpr h)] using forward u v h hu hvU

theorem dyadic_lipschitz {u v U : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huU : u ≤ U) (hvU : v ≤ U) (A : ℝ) (d : ℕ) :
    ‖phase (A*u^d) - phase (A*v^d)‖ ≤ |A| *(d:ℝ)*U^(d-1)* |u-v| := by
  refine (phase_sub_le _ _).trans ?_
  rw [← mul_sub,abs_mul]
  calc
    |A| * |u^d-v^d| ≤ |A| *((d:ℝ)*U^(d-1)* |u-v|) :=
      mul_le_mul_of_nonneg_left (pow_lipschitz hu hv huU hvU d) (abs_nonneg _)
    _ = _ := by ring

theorem scale_dyadic_integral {l Y A : ℝ} (hl : 0 < l) (d : ℕ) :
    (∫ x in Y/l..(2*Y/l), phase (A*(l*x)^d)) =
      l⁻¹ • ∫ x in Y..(2*Y), phase (A*x^d) := by
  rw [intervalIntegral.integral_comp_mul_left (f:=fun t => phase (A*t^d)) hl.ne']
  rw [show l*(Y/l) = Y by field_simp [hl.ne'], show l*(2*Y/l) = 2*Y by field_simp [hl.ne'] ]


theorem integral_endpoints {f : ℝ → ℂ} (hf : Continuous f)
    (hF : ∀ x, ‖f x‖ ≤ 1) (a b c d : ℝ) :
    ‖(∫ x in a..b, f x) - (∫ x in c..d, f x)‖ ≤ |c-a| + |b-d| := by
  have hac := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable a c) (hf.intervalIntegrable c b)
  have hcd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable c d) (hf.intervalIntegrable d b)
  have he : (∫ x in a..b, f x) - (∫ x in c..d, f x) =
      (∫ x in a..c, f x) + (∫ x in d..b, f x) := by
    rw [← hac,← hcd]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [one_mul] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=c) (C:=1)
        (fun x _ => hF x))
  · simpa only [one_mul] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a:=d) (b:=b) (C:=1)
        (fun x _ => hF x))

theorem mesh_plus_remainder {f : ℝ → ℂ} (hf : Continuous f)
    (hF : ∀ x, ‖f x‖ ≤ 1) {co body tail : ℂ} (hc : ‖co‖ ≤ 1)
    {a b c d K R : ℝ}
    (hmesh : ‖body - co*(∫ x in a..b, f x)‖ ≤ K)
    (htail : ‖tail‖ ≤ R) :
    ‖body + tail - co*(∫ x in c..d, f x)‖ ≤ K+R+|c-a|+|b-d| := by
  have he : body+tail-co*(∫ x in c..d,f x) =
      (body-co*(∫ x in a..b,f x))+tail +
      co*((∫ x in a..b,f x)-(∫ x in c..d,f x)) := by ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have hleft := (norm_add_le (body-co*(∫ x in a..b,f x)) tail).trans (add_le_add hmesh htail)
  have hright : ‖co*((∫ x in a..b,f x)-(∫ x in c..d,f x))‖ ≤ |c-a|+|b-d| := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans ?_
    simpa only [one_mul] using integral_endpoints hf hF a b c d
  linarith
end KcNearPointQuadrature


namespace KcNearPointMajorPhase

theorem split_phase (a : ℤ) (q l d n : ℕ) (beta : ℝ) :
    fourier (2 * ((l*n : ℕ) : ℤ)^d)
      (( (a : ℝ) / (q : ℝ) + beta : ℝ) : AddCircle (1 : ℝ)) =
    KcNearPointMajorBlockIndex.rationalPhase (2*a) q l d n *
      Complex.exp (Complex.I * (((4 * Real.pi * beta) * ((l : ℝ) * (n : ℝ))^d : ℝ) : ℂ)) := by
  rw [fourier_coe_apply, KcNearPointMajorBlockIndex.rationalPhase_eq_real, ← Complex.exp_add]
  congr 1
  push_cast
  rw [mul_pow]
  ring

end KcNearPointMajorPhase


open Set Finset
open scoped Interval

namespace KcNearPointMeshArc

open KcNearPointMajorBlockIndex KcNearPointMeshBounds KcNearPointQuadrature

set_option maxHeartbeats 700000 in
theorem one_progression (a : ℤ) (q l d : ℕ) [NeZero q]
    (x y L : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hL : 0 ≤ L)
    (f : ℝ → ℂ) (hf : Continuous f) (hf1 : ∀ t, ‖f t‖ ≤ 1)
    (hLips : ∀ u ∈ Icc x (y+1), ∀ v ∈ Icc x (y+1),
      ‖f u - f v‖ ≤ L * |u-v|) :
    ‖(∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, rationalPhase a q l d n * f n) -
      ( (∑ z : ZMod q, completePhase a l d z) / (q : ℂ)) *
        (∫ t in x..y, f t)‖ ≤ (q : ℝ)*((y-x+1)*L+3)+2 := by
  let A := ⌊x⌋₊
  let B := ⌊y⌋₊
  let m := (B-A)/q
  let v : ℝ := (A : ℝ)+1
  let c : ℕ → ℂ := fun i => rationalPhase a q l d (A+1+i)
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hxm : x ≤ v := (Nat.lt_floor_add_one x).le
  have hlen := block_length A B q x y hx hxy rfl rfl
  have hedges : v+(q:ℝ)*m ≤ y+1 := by
    have hAB : A ≤ B := Nat.floor_mono hxy
    have h : A+q*m ≤ B := by
      have he := division_length A B q
      change B-A = q*m+Nat.mod (B-A) q at he
      omega
    have hr : (A:ℝ)+(q:ℝ)*m ≤ B := by exact_mod_cast h
    have hb : (B:ℝ) ≤ y := Nat.floor_le (hx.trans hxy)
    dsimp [v]
    linarith
  have hmesh := periodic_mesh hf q m hq v L hL c
    (fun i _ => (norm_rationalPhase a q l d (A+1+i)).le) (by
      intro j hj i hi t ht
      let s : ℝ := v+(q:ℝ)*j
      have hiR : (i:ℝ) ≤ q := by exact_mod_cast hi.le
      have hjR : (j:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hj
      have hvs : v ≤ s := le_add_of_nonneg_right (by positivity)
      have hsq : s+(q:ℝ) ≤ v+(q:ℝ)*m := by
        dsimp [s]
        nlinarith [mul_le_mul_of_nonneg_left hjR hqR.le]
      have ht' : t ∈ Icc s (s+(q:ℝ)) := by
        simpa only [s,mul_add,mul_one,add_assoc] using ht
      have hdist : |s+(i:ℝ)-t| ≤ q := by
        apply abs_le.mpr
        constructor <;> linarith [ht'.1, ht'.2, Nat.cast_nonneg (α := ℝ) i]
      exact (hLips (s+i) ⟨by linarith [Nat.cast_nonneg (α := ℝ) i], by linarith [hedges]⟩ t
        ⟨by linarith [ht'.1], by linarith [ht'.2, hedges]⟩).trans
          (mul_le_mul_of_nonneg_left hdist hL))
  let body := ∑ j ∈ range m, ∑ i ∈ range q, c i * f (v+q*j+i)
  let tail := ∑ i ∈ range (Nat.mod (B-A) q),
    rationalPhase a q l d (A+1+q*m+i) * f ((A+1+q*m+i : ℕ) : ℝ)
  let co := (∑ z : ZMod q, completePhase a l d z) / (q : ℂ)
  have hcEq : (∑ i ∈ range q, c i) / (q : ℂ) = co := by
    exact congrArg (fun k : ℂ => k / (q:ℂ)) (complete_phase_sum a l d (A+1))
  have hco : ‖co‖ ≤ 1 := by
    rw [← hcEq, norm_div, Complex.norm_natCast]
    apply (div_le_iff₀ hqR).mpr
    rw [one_mul]
    refine (norm_sum_le _ _).trans ?_
    simpa [c, norm_rationalPhase]
  have htail : ‖tail‖ ≤ (q : ℝ) := by
    simpa [tail, m] using (remainder_norm_le (A:=A) (B:=B) hq (C:=1) zero_le_one
      (fun k => rationalPhase a q l d k * f k)
        (fun k _ => by simpa only [norm_mul, norm_rationalPhase, one_mul] using hf1 k))
  have hbody : (∑ j ∈ range m, ∑ i ∈ range q,
      rationalPhase a q l d (A+1+q*j+i) * f ((A+1+q*j+i : ℕ) : ℝ)) = body := by
    unfold body
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
    have hphase := phase_block_independent a hq l d (A+1) j i
    have hindex : ((A+1+q*j+i : ℕ) : ℝ) = v+(q:ℝ)*j+i := by
      unfold v
      push_cast <;> rfl
    exact congrArg₂ (· * ·) hphase (congrArg f hindex)
  have hsum : (∑ n ∈ Ioc A B, rationalPhase a q l d n * f n) = body+tail := by
    calc
      _ = (∑ j ∈ range m, ∑ i ∈ range q,
        rationalPhase a q l d (A+1+q*j+i) * f ((A+1+q*j+i : ℕ) : ℝ)) + tail :=
          sum_Ioc_blocks (fun n => rationalPhase a q l d n * f n) A B q
      _ = _ := congrArg (fun z : ℂ => z+tail) hbody
  change ‖(∑ n ∈ Ioc A B, rationalPhase a q l d n * f n) -
    co * (∫ t in x..y, f t)‖ ≤ _
  rw [hsum]
  rw [hcEq] at hmesh
  have hwhole := mesh_plus_remainder hf hf1 hco hmesh htail
    (c:=x) (d:=y)
  have hnear := endpoint_error A B q x y hq hxy hx rfl rfl
  change |x-v| + |v+(q:ℝ)*m-y| ≤ (q:ℝ)+2 at hnear
  have hcost : (m:ℝ)*L*(q:ℝ)^2 ≤ (q:ℝ)*((y-x+1)*L) := by
    have h1 := mul_le_mul_of_nonneg_right hlen (mul_nonneg hL hqR.le)
    nlinarith only [h1]
  exact hwhole.trans (by linarith [hcost,hnear])

end KcNearPointMeshArc


open Finset Set
open scoped Interval

namespace KcNearPointDyadicRow

open KcNearPointMajorBlockIndex KcNearPointQuadrature KcNearPointMeshArc

noncomputable def J (Y beta : ℝ) (d : ℕ) : ℂ :=
  ∫ t in Y..(2*Y), phase ((4*Real.pi*beta)*t^d)

set_option maxHeartbeats 700000 in
theorem approx (a : ℤ) (q l d : ℕ) [NeZero q] (Y beta : ℝ)
    (hl : 0 < l) (hlY : (l : ℝ) ≤ Y) :
    ‖(∑ n ∈ Ioc ⌊Y/(l:ℝ)⌋₊ ⌊2*Y/(l:ℝ)⌋₊,
        fourier (2 * ((l*n : ℕ) : ℤ)^d)
          (( (a : ℝ) / (q : ℝ) + beta : ℝ) : AddCircle (1 : ℝ))) -
      (((∑ z : ZMod q, completePhase (2*a) l d z) / (q : ℂ)) / (l : ℂ)) * J Y beta d‖ ≤
      (5+8*Real.pi*(d:ℝ)*3^(d-1)) * (q : ℝ) * (1+|beta| *Y^d) := by
  let x := Y/(l:ℝ)
  let y := 2*Y/(l:ℝ)
  let A := 4*Real.pi*beta
  let L := |A| *(d:ℝ)*(3*Y)^(d-1)*(l:ℝ)
  let f : ℝ → ℂ := fun t => phase (A*((l:ℝ)*t)^d)
  have hLpos : 0 < (l:ℝ) := by exact_mod_cast hl
  have hY : 0 < Y := hLpos.trans_le hlY
  have hx : 0 ≤ x := div_nonneg hY.le hLpos.le
  have hxy : x ≤ y := div_le_div_of_nonneg_right (by linarith) hLpos.le
  have hf : Continuous f := by unfold f phase; fun_prop
  have hnorm : ∀ t, ‖f t‖ ≤ 1 := fun t => (norm_phase _).le
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hyL : (l:ℝ)*(y+1) ≤ 3*Y := by
    dsimp [y]
    rw [mul_add, mul_one]
    rw [show (l:ℝ)*(2*Y/(l:ℝ)) = 2*Y by field_simp]
    linarith
  have hLip : ∀ u ∈ Icc x (y+1), ∀ v ∈ Icc x (y+1),
      ‖f u - f v‖ ≤ L* |u-v| := by
    intro u hu v hv
    have hu0 := mul_nonneg hLpos.le (hx.trans hu.1)
    have hv0 := mul_nonneg hLpos.le (hx.trans hv.1)
    have huY := (mul_le_mul_of_nonneg_left hu.2 hLpos.le).trans hyL
    have hvY := (mul_le_mul_of_nonneg_left hv.2 hLpos.le).trans hyL
    have he : |(l:ℝ)*u-(l:ℝ)*v| = (l:ℝ)*|u-v| := by
      rw [← mul_sub, abs_mul, abs_of_pos hLpos]
    have hh := dyadic_lipschitz hu0 hv0 huY hvY A d
    rw [he] at hh
    convert hh using 1
    unfold L
    ring
  have hrow := one_progression (2*a) q l d x y L hx hxy hL f hf hnorm hLip
  have hsum :
      (∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, fourier (2*((l*n:ℕ):ℤ)^d)
          (((a:ℝ)/(q:ℝ)+beta:ℝ) : AddCircle (1:ℝ))) =
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, rationalPhase (2*a) q l d n * f n := by
    apply Finset.sum_congr rfl
    intro n hn
    exact KcNearPointMajorPhase.split_phase a q l d n beta
  have hconst :
    ((∑ z : ZMod q, completePhase (2*a) l d z) / (q:ℂ)) * (∫ t in x..y, f t) =
      (((∑ z : ZMod q, completePhase (2*a) l d z) / (q:ℂ)) / (l:ℂ)) * J Y beta d := by
    rw [show (∫ t in x..y, f t) = (l:ℝ)⁻¹ • J Y beta d from
      scale_dyadic_integral hLpos d]
    rw [Complex.real_smul]
    push_cast
    ring
  change ‖(∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, fourier (2 * ((l*n : ℕ) : ℤ)^d)
      (((a : ℝ) / (q : ℝ) + beta : ℝ) : AddCircle (1 : ℝ))) -
    (((∑ z : ZMod q, completePhase (2*a) l d z) / (q : ℂ)) / (l : ℂ)) * J Y beta d‖ ≤ _
  rw [hsum, ← hconst]
  refine hrow.trans ?_
  have hqR : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hA : |A| = 4*Real.pi* |beta| := by
    dsimp [A]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4*Real.pi)]
  have hdiv : y-x+1 ≤ 2*Y/(l:ℝ) := by
    have hx1 := (le_div_iff₀ hLpos).mpr (by simpa using hlY : (1:ℝ)*(l:ℝ) ≤ Y)
    change 1 ≤ x at hx1
    dsimp [y]
    linarith
  have hLbound : (y-x+1)*L ≤ (8*Real.pi*(d:ℝ)*3^(d-1))*(|beta| *Y^d) := by
    have e := mul_le_mul_of_nonneg_right hdiv hL
    refine e.trans ?_
    dsimp [L]
    rw [hA, mul_pow]
    have hpow : Y^(d-1)*Y = Y^d ∨ d = 0 := by
      cases d with
      | zero => exact Or.inr rfl
      | succ d => left; simpa only [Nat.succ_sub_one, pow_succ]
    rcases hpow with hp | hd
    · calc
        _ = (8*Real.pi*(d:ℝ)*3^(d-1))* (|beta| *(Y^(d-1)*Y)) := by
          field_simp
          ring
        _ <= _ := by rw [hp] <;> exact le_rfl
    · subst d
      simp
  have hq := mul_le_mul_of_nonneg_left hLbound (by positivity : 0 ≤ (q:ℝ))
  have hpos : 0 ≤ (8*Real.pi*(d:ℝ)*3^(d-1))*(q:ℝ) := by positivity
  have hpos' : 0 ≤ 5*(q:ℝ)*(|beta| *Y^d) := by positivity
  nlinarith only [hq,hqR,hpos,hpos']

end KcNearPointDyadicRow

