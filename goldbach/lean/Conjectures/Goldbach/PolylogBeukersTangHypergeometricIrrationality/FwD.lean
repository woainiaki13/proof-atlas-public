import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.Contracting

import Conjectures.Goldbach.PolylogBeukersTangHypergeometricIrrationality.FwC

namespace PolylogZudilin
namespace Z5
open scoped BigOperators Real Topology
open Complex Filter Finset MeasureTheory Set
lemma z257 {z:ℂ} (hz:0< z.re):z∈Complex.slitPlane:=
 Or.inl hz
lemma z31 {z:ℂ} (hz:0< z.re) :
  -(Real.pi/2)< Complex.arg z∧Complex.arg z< Real.pi/2:=by
 have hz0:z≠0:=by intro h;simp [h] at hz
 have hcos:0< Real.cos (Complex.arg z):=by
  rw [Complex.cos_arg hz0]
  exact div_pos hz (norm_pos_iff.mpr hz0)
 have hlt1:=Complex.neg_pi_lt_arg z
 have hle2:=Complex.arg_le_pi z
 constructor
 ·
  by_contra! hle
  have hcos_le:Real.cos (Complex.arg z) ≤ 0:=by
   rw [← Real.cos_neg]
   exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  linarith
 ·
  by_contra! hge
  have hcos_le:Real.cos (Complex.arg z) ≤ 0:=
   Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
  linarith
lemma z30 {z:ℂ} (hz:0< z.re) :
  Complex.arg z=Real.arctan (z.im/z.re):=by
 have hz0:z≠0:=by intro h;simp [h] at hz
 have hbd:=z31 hz
 have htan:Real.tan (Complex.arg z)=z.im/z.re:=by
  rw [Real.tan_eq_sin_div_cos,Complex.sin_arg,Complex.cos_arg hz0]
  field_simp [(norm_pos_iff.mpr hz0).ne',hz.ne']
 rw [← htan,Real.arctan_tan hbd.1 hbd.2]
lemma z125 {a b:ℂ} (ha:0< a.re) (hb:0< b.re) :
  Complex.log (a*b)=Complex.log a+Complex.log b:=by
 have ha0:a≠0:=by intro h;simp [h] at ha
 have hb0:b≠0:=by intro h;simp [h] at hb
 have hba:=z31 ha
 have hbb:=z31 hb
 have hexp:Complex.exp (Complex.log a+Complex.log b)=a*b:=by
  rw [Complex.exp_add,Complex.exp_log ha0,Complex.exp_log hb0]
 rw [← hexp,Complex.log_exp]
 ·
  simp only [Complex.add_im,Complex.log_im];linarith
 ·
  simp only [Complex.add_im,Complex.log_im];linarith
lemma z123 {a b:ℂ} (ha:0< a.re) (hb:0< b.re) :
  Complex.log (a/b)=Complex.log a-Complex.log b:=by
 have hb0:b≠0:=by intro h;simp [h] at hb
 have hinv_re:0< b⁻¹.re:=by
  rw [Complex.inv_re]
  exact div_pos hb (Complex.normSq_pos.mpr hb0)
 rw [div_eq_mul_inv,z125 ha hinv_re]
 have h1:Complex.log b+Complex.log b⁻¹=0:=by
  rw [← z125 hb hinv_re,mul_inv_cancel₀ hb0,Complex.log_one]
 linear_combination h1
set_option maxHeartbeats 4000000 in
lemma z126 {u:ℂ} (hu:‖u‖ ≤ 1/2) :
  Complex.log (1+u)=∫ t in (0:ℝ)..1,u/(1+(t:ℂ)*u):=by
 have hre:∀ t∈Set.uIcc (0:ℝ) 1,(1/2:ℝ) ≤ (1+(t:ℂ)*u).re:=by
  intro t ht
  rw [Set.uIcc_of_le (by norm_num:(0:ℝ) ≤ 1)] at ht
  have h1:‖(t:ℂ)*u‖ ≤ 1/2:=by
   rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1]
   nlinarith [ht.2,norm_nonneg u]
  have hre_le:|(t*u:ℂ).re| ≤ 1/2:=(Complex.abs_re_le_norm _).trans h1
  simp only [Complex.add_re,Complex.one_re]
  linarith [abs_le.mp hre_le]
 have hderiv:∀ t∈Set.uIcc (0:ℝ) 1,
   HasDerivAt (fun x:ℝ=>Complex.log (1+(x:ℂ)*u))
    (u/(1+(t:ℂ)*u)) t:=by
  intro t ht
  have hslit:1+(t:ℂ)*u∈Complex.slitPlane:=
   z257 (by linarith [hre t ht])
  have hlin:HasDerivAt (fun x:ℝ=>1+(x:ℂ)*u) u t:=by
   have h1:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 t:=Complex.ofRealCLM.hasDerivAt
   have h2:=(h1.mul_const u).const_add (1:ℂ)
   rw [one_mul] at h2
   exact h2
  have hcomp:=(Complex.hasDerivAt_log hslit).comp t hlin
  rw [div_eq_mul_inv,mul_comm]
  exact hcomp
 have hint:IntervalIntegrable (fun t:ℝ=>u/(1+(t:ℂ)*u)) volume 0 1:=by
  refine ContinuousOn.intervalIntegrable ?_
  refine continuousOn_const.div (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)) ?_
  intro t ht heq
  have h1:=congr_arg Complex.re heq
  have h2:=hre t ht
  rw [Complex.zero_re] at h1
  linarith
 have hftc:=intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
 simp only [Complex.ofReal_one,one_mul,Complex.ofReal_zero,zero_mul,add_zero,
  Complex.log_one,sub_zero] at hftc
 exact hftc.symm
lemma z140 {u:ℂ} (hu:‖u‖ ≤ 1/2) :
  ‖Complex.log (1+u)‖ ≤ 2*‖u‖:=by
 rw [z126 hu]
 have hbd:∀ t∈Set.uIoc (0:ℝ) 1,‖u/(1+(t:ℂ)*u)‖ ≤ 2*‖u‖:=by
  intro t ht
  rw [Set.uIoc_of_le (by norm_num:(0:ℝ) ≤ 1)] at ht
  have hnorm_den:(1/2:ℝ) ≤ ‖1+(t:ℂ)*u‖:=by
   have h1:‖(t:ℂ)*u‖ ≤ 1/2:=by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1.le]
    nlinarith [ht.2,norm_nonneg u]
   have h2:=norm_sub_norm_le (1:ℂ) (-(t:ℂ)*u)
   simp only [sub_neg_eq_add,norm_one,neg_mul,norm_neg] at h2
   linarith
  rw [norm_div]
  calc
   ‖u‖ / ‖1+(t:ℂ)*u‖ ≤ ‖u‖ / (1/2):=
     div_le_div_of_nonneg_left (norm_nonneg u) (by norm_num) hnorm_den
   _=2*‖u‖:=by ring
 have h:=intervalIntegral.norm_integral_le_of_norm_le_const hbd
 simpa using h
set_option maxHeartbeats 4000000 in
lemma z141 {u:ℂ} (hu:‖u‖ ≤ 1/2) :
  ‖Complex.log (1+u)-u‖ ≤ 2*‖u‖^2:=by
 rw [z126 hu]
 have hint1:IntervalIntegrable (fun t:ℝ=>u/(1+(t:ℂ)*u)) volume 0 1:=by
  refine ContinuousOn.intervalIntegrable ?_
  refine continuousOn_const.div
   (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)) ?_
  intro t ht heq
  rw [Set.uIcc_of_le (by norm_num:(0:ℝ) ≤ 1)] at ht
  have h1:‖(t:ℂ)*u‖ ≤ 1/2:=by
   rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1]
   nlinarith [ht.2,norm_nonneg u]
  have:=congr_arg Complex.re heq
  have hre_le:|(t*u:ℂ).re| ≤ 1/2:=(Complex.abs_re_le_norm _).trans h1
  simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at this
  linarith [abs_le.mp hre_le]
 have hsub_int:(∫ t in (0:ℝ)..1,u/(1+(t:ℂ)*u))-u =
   ∫ t in (0:ℝ)..1,(u/(1+(t:ℂ)*u)-u):=by
  rw [intervalIntegral.integral_sub hint1 intervalIntegrable_const]
  simp
 rw [hsub_int]
 have hbd:∀ t∈Set.uIoc (0:ℝ) 1,‖u/(1+(t:ℂ)*u)-u‖ ≤ 2*‖u‖^2:=by
  intro t ht
  rw [Set.uIoc_of_le (by norm_num:(0:ℝ) ≤ 1)] at ht
  have hnorm_den:(1/2:ℝ) ≤ ‖1+(t:ℂ)*u‖:=by
   have h1:‖(t:ℂ)*u‖ ≤ 1/2:=by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1.le]
    nlinarith [ht.2,norm_nonneg u]
   have h2:=norm_sub_norm_le (1:ℂ) (-(t:ℂ)*u)
   simp only [sub_neg_eq_add,norm_one,neg_mul,norm_neg] at h2
   linarith
  have hden_ne:1+(t:ℂ)*u≠0:=norm_pos_iff.mp (by linarith)
  have hsub:u/(1+(t:ℂ)*u)-u=-((t:ℂ)*u^2)/(1+(t:ℂ)*u):=by
   rw [eq_div_iff hden_ne,sub_mul,div_mul_cancel₀ _ hden_ne];ring
  rw [hsub,norm_div,norm_neg,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1.le,norm_pow]
  calc
   t*‖u‖^2 / ‖1+(t:ℂ)*u‖
    ≤ 1*‖u‖^2/(1/2):=by
     refine div_le_div₀ (by positivity) (by nlinarith [ht.2,sq_nonneg ‖u‖]) (by norm_num) hnorm_den
   _=2*‖u‖^2:=by ring
 have h:=intervalIntegral.norm_integral_le_of_norm_le_const hbd
 simpa using h
noncomputable def z261 (z:ℂ):ℂ:=
 (z+1/2)*Complex.log (1+1/z)-1
set_option maxHeartbeats 4000000 in
lemma z144 {z:ℂ} (hz:2 ≤ ‖z‖) :
  ‖z261 z‖ ≤ 1 / ‖z‖^2:=by
 have hz0:z≠0:=norm_pos_iff.mp (by linarith)
 set u:ℂ:=1/z
 have hu:‖u‖ ≤ 1/2:=by
  simp only [u,one_div,norm_inv]
  exact inv_le_of_inv_le₀ (by norm_num) (by norm_num;exact hz)
 have hden_ge:∀ t∈Set.uIcc (0:ℝ) 1,(1/2:ℝ) ≤ ‖1+(t:ℂ)*u‖:=by
  intro t ht
  rw [Set.uIcc_of_le (by norm_num:(0:ℝ) ≤ 1)] at ht
  have h1:‖(t:ℂ)*u‖ ≤ 1/2:=by
   rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1]
   nlinarith [ht.2,norm_nonneg u]
  have h2:=norm_sub_norm_le (1:ℂ) (-(t:ℂ)*u)
  simp only [sub_neg_eq_add,norm_one,neg_mul,norm_neg] at h2
  linarith
 have hden_ne:∀ t∈Set.uIcc (0:ℝ) 1,1+(t:ℂ)*u≠0:=fun t ht =>
  norm_pos_iff.mp (by linarith [hden_ge t ht])
 have hint_f:IntervalIntegrable (fun t:ℝ=>(1/2-(t:ℂ))*u/(1+(t:ℂ)*u)) volume 0 1:=by
  refine ContinuousOn.intervalIntegrable ?_
  refine ((continuousOn_const.sub Complex.continuous_ofReal.continuousOn).mul continuousOn_const).div
   (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
   (fun t ht=>hden_ne t ht)
 have hint_f':IntervalIntegrable (fun t:ℝ=>(1/2-((1-t:ℝ):ℂ))*u/(1+((1-t:ℝ):ℂ)*u)) volume 0 1:=by
  refine ContinuousOn.intervalIntegrable ?_
  have hc:Continuous (fun t:ℝ=>((1-t:ℝ):ℂ)):=
   Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)
  refine ((continuousOn_const.sub hc.continuousOn).mul continuousOn_const).div
   (continuousOn_const.add (hc.continuousOn.mul continuousOn_const)) ?_
  intro t ht
  rw [Set.uIcc_of_le (by norm_num:(0:ℝ) ≤ 1)] at ht
  exact hden_ne (1-t) (by rw [Set.uIcc_of_le (by norm_num:(0:ℝ) ≤ 1)];constructor <;> linarith [ht.1,ht.2])
 have hg_int:z261 z=∫ t in (0:ℝ)..1,(1/2-(t:ℂ))*u/(1+(t:ℂ)*u):=by
  unfold z261
  rw [show (1:ℂ)/z=u from rfl,z126 hu,
   ← intervalIntegral.integral_const_mul]
  have hint1:IntervalIntegrable (fun t:ℝ=>(z+1/2)*(u/(1+(t:ℂ)*u))) volume 0 1:=by
   refine ContinuousOn.intervalIntegrable ?_
   refine continuousOn_const.mul (continuousOn_const.div
    (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
    (fun t ht=>hden_ne t ht))
  have hsub1:(∫ t in (0:ℝ)..1,(z+1/2)*(u/(1+(t:ℂ)*u)))-1 =
    ∫ t in (0:ℝ)..1,((z+1/2)*(u/(1+(t:ℂ)*u))-1):=by
   rw [intervalIntegral.integral_sub hint1 intervalIntegrable_const]
   simp
  rw [hsub1]
  refine intervalIntegral.integral_congr fun t ht=>?_
  have hne:=hden_ne t ht
  have hzu:z*u=1:=mul_one_div_cancel hz0
  rw [eq_div_iff hne,sub_mul,mul_assoc,div_mul_cancel₀ _ hne]
  calc
   (z+1/2)*u-1*(1+(t:ℂ)*u)
    = z*u+(1/2-(t:ℂ))*u-1:=by ring
   _=(1/2-(t:ℂ))*u:=by rw [hzu];ring
 have hsymm:(∫ t in (0:ℝ)..1,(1/2-(t:ℂ))*u/(1+(t:ℂ)*u)) =
   ∫ t in (0:ℝ)..1,(1/2-((1-t:ℝ):ℂ))*u/(1+((1-t:ℝ):ℂ)*u):=by
  have h:=intervalIntegral.integral_comp_sub_left
   (f:=fun t:ℝ=>(1/2-(t:ℂ))*u/(1+(t:ℂ)*u)) (a:=0) (b:=1) (1:ℝ)
  simpa using h.symm
 have havg:z261 z =
   ∫ t in (0:ℝ)..1,
    ((1/2-(t:ℂ))^2*u^2)/((1+(t:ℂ)*u)*(1+((1-t:ℝ):ℂ)*u)):=by
  have h2:2*z261 z =
    ∫ t in (0:ℝ)..1,
     ((1/2-(t:ℂ))*u/(1+(t:ℂ)*u) +
      (1/2-((1-t:ℝ):ℂ))*u/(1+((1-t:ℝ):ℂ)*u)):=by
   rw [intervalIntegral.integral_add hint_f hint_f',← hsymm,← hg_int];ring
  have hcongr:(∫ t in (0:ℝ)..1,
     ((1/2-(t:ℂ))*u/(1+(t:ℂ)*u) +
      (1/2-((1-t:ℝ):ℂ))*u/(1+((1-t:ℝ):ℂ)*u))) =
    ∫ t in (0:ℝ)..1,
     2*(((1/2-(t:ℂ))^2*u^2)/((1+(t:ℂ)*u)*(1+((1-t:ℝ):ℂ)*u))):=by
   refine intervalIntegral.integral_congr fun t ht=>?_
   have hne1:=hden_ne t ht
   rw [Set.uIcc_of_le (by norm_num:(0:ℝ) ≤ 1)] at ht
   have hne2:=hden_ne (1-t) (by rw [Set.uIcc_of_le (by norm_num:(0:ℝ) ≤ 1)];constructor <;> linarith [ht.1,ht.2])
   rw [div_add_div _ _ hne1 hne2,← mul_div_assoc]
   push_cast;ring
  rw [hcongr,intervalIntegral.integral_const_mul] at h2
  exact mul_left_cancel₀ (two_ne_zero) h2
 rw [havg]
 have hbd:∀ t∈Set.uIoc (0:ℝ) 1,
   ‖((1/2-(t:ℂ))^2*u^2)/((1+(t:ℂ)*u)*(1+((1-t:ℝ):ℂ)*u))‖ ≤
    1 / ‖z‖^2:=by
  intro t ht
  rw [Set.uIoc_of_le (by norm_num:(0:ℝ) ≤ 1)] at ht
  have h1:=hden_ge t (by rw [Set.uIcc_of_le (by norm_num:(0:ℝ) ≤ 1)];exact ⟨ht.1.le,ht.2⟩)
  have h2:=hden_ge (1-t) (by rw [Set.uIcc_of_le (by norm_num:(0:ℝ) ≤ 1)];constructor <;> linarith [ht.1,ht.2])
  have hnum:‖(1/2-(t:ℂ))^2‖ ≤ 1/4:=by
   have hreal:(1/2-(t:ℂ))=(((1/2-t:ℝ):ℂ)):=by push_cast;rfl
   rw [hreal,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
   nlinarith [ht.1,ht.2]
  have hu2:‖u^2‖=1 / ‖z‖^2:=by simp [u,norm_pow,one_div]
  rw [norm_div,norm_mul,norm_mul,hu2]
  calc
   ‖(1/2-(t:ℂ))^2‖*(1 / ‖z‖^2)/(‖1+(t:ℂ)*u‖*‖1+((1-t:ℝ):ℂ)*u‖)
    ≤ (1/4)*(1 / ‖z‖^2)/((1/2)*(1/2)):=by
     refine div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right hnum (by positivity)) (by norm_num)
      (mul_le_mul h1 h2 (by norm_num) (by linarith))
   _=1 / ‖z‖^2:=by ring
 have h:=intervalIntegral.norm_integral_le_of_norm_le_const hbd
 simpa using h
noncomputable def z260 (s:ℂ):ℂ:=
 ∑' k:ℕ,z261 (s+(k:ℂ))
lemma z137 {s:ℂ} (hre:0< s.re) (k:ℕ) :
  (‖s‖+(k:ℝ))^2/2 ≤ ‖s+(k:ℂ)‖^2:=by
 have hsq:‖s+(k:ℂ)‖^2=‖s‖^2+2*(k:ℝ)*s.re+(k:ℝ)^2:=by
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.natCast_re,Complex.add_im,Complex.natCast_im,add_zero]
  ring
 rw [hsq]
 nlinarith [sq_nonneg (‖s‖ - (k:ℝ)),Nat.cast_nonneg (α:=ℝ) k]
lemma z136 {s:ℂ} (hre:0< s.re) (k:ℕ) :
  ‖s‖ ≤ ‖s+(k:ℂ)‖:=by
 have hsq:‖s+(k:ℂ)‖^2=‖s‖^2+2*(k:ℝ)*s.re+(k:ℝ)^2:=by
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.natCast_re,Complex.add_im,Complex.natCast_im,add_zero]
  ring
 nlinarith [norm_nonneg s,norm_nonneg (s+(k:ℂ)),Nat.cast_nonneg (α:=ℝ) k]
lemma z267 {s:ℂ} (hre:0< s.re) (hnorm:2 ≤ ‖s‖) :
  Summable (fun k:ℕ=>z261 (s+(k:ℂ))):=by
 refine Summable.of_norm_bounded (g:=fun k:ℕ=>2/((k:ℝ)+1)^2) ?_ ?_
 ·
  have h:=(Real.summable_nat_pow_inv.mpr (show 1< 2 by norm_num)).mul_left 2
  have hshift:=(summable_nat_add_iff 1).mpr h
  refine hshift.congr fun k=>by push_cast;rw [div_eq_mul_inv]
 ·
  intro k
  have hge:=z137 hre k
  have hnorm_k:2 ≤ ‖s+(k:ℂ)‖:=hnorm.trans (z136 hre k)
  calc
   ‖z261 (s+(k:ℂ))‖ ≤ 1 / ‖s+(k:ℂ)‖^2:=z144 hnorm_k
   _ ≤ 1/((‖s‖+(k:ℝ))^2/2):=
    div_le_div_of_nonneg_left zero_le_one (by positivity) hge
   _=2/(‖s‖+(k:ℝ))^2:=by rw [div_div_eq_mul_div,one_mul]
   _ ≤ 2/((k:ℝ)+1)^2:=by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    nlinarith [Nat.cast_nonneg (α:=ℝ) k]
lemma z143 {s:ℂ} (hre:0< s.re) (hnorm:2 ≤ ‖s‖) :
  ‖z260 s‖ ≤ 6 / ‖s‖:=by
 have hsumm:=z267 hre hnorm
 have hshift:=hsumm.norm.sum_add_tsum_nat_add 1
 have htel:HasSum (fun k:ℕ=>2*(1/(‖s‖+(k:ℝ))-1/(‖s‖+((k+1:ℕ):ℝ))))
   (2 / ‖s‖):=by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  ·
   have hpart:∀ N:ℕ,
     ∑ k∈Finset.range N,2*(1/(‖s‖+(k:ℝ))-1/(‖s‖+((k+1:ℕ):ℝ))) =
     2 / ‖s‖ - 2/(‖s‖+(N:ℝ)):=by
    intro N;induction N with
    | zero=>simp
    | succ N ih =>
     rw [Finset.sum_range_succ,ih];ring
   simp_rw [hpart]
   have h0:Tendsto (fun N:ℕ=>2/(‖s‖+(N:ℝ))) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=(2:ℝ))).mul
     (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ ‖s‖ tendsto_natCast_atTop_atTop))
   simpa using tendsto_const_nhds.sub h0
  ·
   intro k
   have hk:(0:ℝ) ≤ k:=Nat.cast_nonneg k
   have h1:1/(‖s‖+((k+1:ℕ):ℝ)) ≤ 1/(‖s‖+(k:ℝ)):=
    div_le_div_of_nonneg_left zero_le_one (by linarith) (by push_cast;linarith)
   linarith
 have htail_le:∑' k:ℕ,‖z261 (s+((k+1:ℕ):ℂ))‖ ≤ 2 / ‖s‖:=by
  rw [← htel.tsum_eq]
  refine Summable.tsum_le_tsum (fun k=>?_) ((summable_nat_add_iff 1).mpr hsumm.norm) htel.summable
  have hge:=z137 hre (k+1)
  have hnorm_k:2 ≤ ‖s+((k+1:ℕ):ℂ)‖:=hnorm.trans (z136 hre (k+1))
  have hd1:0 < ‖s‖+(k:ℝ):=by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hd2:0 < ‖s‖+((k+1:ℕ):ℝ):=by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hdiff:2*(1/(‖s‖+(k:ℝ))-1/(‖s‖+((k+1:ℕ):ℝ))) =
    2/((‖s‖+(k:ℝ))*(‖s‖+((k+1:ℕ):ℝ))):=by
   field_simp [hd1.ne',hd2.ne'];push_cast;ring
  rw [hdiff]
  calc
   ‖z261 (s+((k+1:ℕ):ℂ))‖
    ≤ 1 / ‖s+((k+1:ℕ):ℂ)‖^2:=z144 hnorm_k
   _ ≤ 2/(‖s‖+((k+1:ℕ):ℝ))^2:=by
     have:1/((‖s‖+((k+1:ℕ):ℝ))^2/2)=2/(‖s‖+((k+1:ℕ):ℝ))^2:=by
      rw [div_div_eq_mul_div,one_mul]
     rw [← this]
     exact div_le_div_of_nonneg_left zero_le_one (by positivity) hge
   _ ≤ 2/((‖s‖+(k:ℝ))*(‖s‖+((k+1:ℕ):ℝ))):=by
     refine div_le_div_of_nonneg_left (by norm_num) (mul_pos hd1 hd2) ?_
     push_cast;nlinarith [hd2]
 have h0_le:‖z261 s‖ ≤ 1 / ‖s‖:=by
  calc
   ‖z261 s‖ ≤ 1 / ‖s‖^2:=z144 hnorm
   _ ≤ 1 / ‖s‖:=div_le_div_of_nonneg_left zero_le_one (by linarith) (by nlinarith)
 calc
  ‖z260 s‖
   ≤ ∑' k:ℕ,‖z261 (s+(k:ℂ))‖:=norm_tsum_le_tsum_norm hsumm.norm
  _=‖z261 s‖+∑' k:ℕ,‖z261 (s+((k+1:ℕ):ℂ))‖:=by
    simpa using hshift.symm
  _ ≤ 1 / ‖s‖+2 / ‖s‖:=add_le_add h0_le htail_le
  _ ≤ 6 / ‖s‖:=by
    have:(0:ℝ) < ‖s‖:=by linarith
    rw [← add_div];exact div_le_div_of_nonneg_right (by norm_num) this.le
set_option maxHeartbeats 4000000 in
theorem z49 {s:ℂ} (hre:0< s.re) (hnorm:2 ≤ ‖s‖) :
  Complex.Gamma s =
   ((Real.sqrt (2*Real.pi):ℝ):ℂ) *
    Complex.exp ((s-1/2)*Complex.log s-s+z260 s):=by
 let F:ℂ→ ℂ:=fun z =>
  Complex.Gamma z*Complex.exp (-((z-1/2)*Complex.log z-z+z260 z))
 have hper:∀ z:ℂ,0< z.re→ 2 ≤ ‖z‖→ F (z+1)=F z:=by
  intro z hz_re hz_norm
  have hz0:z≠0:=norm_pos_iff.mp (by linarith)
  have h1_re:0< (1+1/z).re:=by
   simp only [Complex.add_re,Complex.one_re,one_div,Complex.inv_re]
   have:0< z.re/Complex.normSq z:=div_pos hz_re (Complex.normSq_pos.mpr hz0)
   linarith
  have hlog_add:Complex.log (z+1)=Complex.log z+Complex.log (1+1/z):=by
   have hmul:z+1=z*(1+1/z):=by field_simp [hz0]
   rw [hmul,z125 hz_re h1_re]
  have hrem:z260 z=z261 z+z260 (z+1):=by
   unfold z260
   have h:=(z267 hz_re hz_norm).sum_add_tsum_nat_add 1
   simp only [Finset.sum_range_one,Nat.cast_zero,add_zero] at h
   rw [← h];congr 1
   exact tsum_congr fun k=>by congr 1;push_cast;ring
  dsimp only [F]
  rw [Complex.Gamma_add_one z hz0,mul_comm z,mul_assoc]
  congr 1
  calc
   z*Complex.exp (-((z+1-1/2)*Complex.log (z+1)-(z+1)+z260 (z+1)))
    = Complex.exp (Complex.log z) *
      Complex.exp (-((z+1-1/2)*Complex.log (z+1)-(z+1)+z260 (z+1))):=by
     rw [Complex.exp_log hz0]
   _=Complex.exp (Complex.log z +
      -((z+1-1/2)*Complex.log (z+1)-(z+1)+z260 (z+1))):=
     (Complex.exp_add _ _).symm
   _=Complex.exp (-((z-1/2)*Complex.log z-z+z260 z)):=by
     congr 1;rw [hlog_add,hrem];unfold z261;ring
 have hshift:∀ N:ℕ,F (s+(N:ℂ))=F s:=by
  intro N;induction N with
  | zero=>simp
  | succ N ih =>
   rw [Nat.cast_succ,← add_assoc,hper (s+(N:ℂ)) (by simp;linarith [Nat.cast_nonneg (α:=ℝ) N])
    (hnorm.trans (z136 hre N)),ih]
 have htend:Tendsto (fun N:ℕ=>F (s+((N+1:ℕ):ℂ))) atTop
   (𝓝 ((Real.sqrt (2*Real.pi):ℝ):ℂ)):=by
  have hG_ne:Complex.Gamma s≠0:=Complex.Gamma_ne_zero_of_re_pos hre
  have hratio1:Tendsto (fun N:ℕ =>
    Complex.Gamma (s+((N+1:ℕ):ℂ)) /
     (Complex.exp (s*Complex.log (N:ℂ))*(N.factorial:ℂ))) atTop (𝓝 1):=by
   have hgs:=(Complex.GammaSeq_tendsto_Gamma s).inv₀ hG_ne
   have hmul:=hgs.const_mul (Complex.Gamma s)
   rw [mul_inv_cancel₀ hG_ne] at hmul
   refine hmul.congr' ?_
   filter_upwards [eventually_ge_atTop 1] with N hN
   have hNpos:(0:ℝ)< N:=Nat.cast_pos.mpr hN
   have hNne:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
   have hfac_ne:(N.factorial:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
   have hprod_gamma:Complex.Gamma (s+((N+1:ℕ):ℂ)) =
     (∏ k∈Finset.range (N+1),(s+(k:ℂ)))*Complex.Gamma s:=by
    clear hgs hmul hN hNpos hNne hfac_ne
    induction N with
    | zero=>simp [Complex.Gamma_add_one s (by intro h;simp [h] at hre)]
    | succ k ih =>
     rw [Finset.prod_range_succ,mul_right_comm,← ih,mul_comm (Complex.Gamma _)]
     have harg:s+((k+1+1:ℕ):ℂ)=(s+((k+1:ℕ):ℂ))+1:=by push_cast;ring
     have hne:s+((k+1:ℕ):ℂ)≠0:=by
      intro h;have:=congr_arg Complex.re h;simp at this;linarith
     rw [harg,Complex.Gamma_add_one _ hne]
   unfold Complex.GammaSeq
   have hcpow:((N:ℂ)^s)=Complex.exp (s*Complex.log (N:ℂ)):=by
    rw [Complex.cpow_def_of_ne_zero hNne,mul_comm]
   rw [hprod_gamma,hcpow]
   have hprod_ne:(∏ k∈Finset.range (N+1),(s+(k:ℂ)))≠0:=by
    refine Finset.prod_ne_zero_iff.mpr fun k _ heq=>?_
    have:=congr_arg Complex.re heq;simp at this;linarith
   field_simp [hprod_ne,hfac_ne,Complex.exp_ne_zero]
  have hratio2:Tendsto (fun N:ℕ =>
    (N.factorial:ℂ) /
     (((Real.sqrt (2*Real.pi):ℝ):ℂ) *
      Complex.exp (((N:ℂ)+1/2)*Complex.log (N:ℂ)-(N:ℂ)))) atTop (𝓝 1):=by
   have hst_real:Tendsto (fun N:ℕ =>
     (N.factorial:ℝ)/(Real.sqrt (2*(N:ℝ)*Real.pi)*((N:ℝ)/Real.exp 1)^N))
     atTop (𝓝 1):=by
    have hsq:Real.sqrt Real.pi≠0:=by positivity
    have h:=Stirling.tendsto_stirlingSeq_sqrt_pi.div_const (Real.sqrt Real.pi)
    rw [div_self hsq] at h
    refine h.congr fun N=>?_
    unfold Stirling.stirlingSeq
    rw [Real.sqrt_mul (by positivity:0 ≤ 2*(N:ℝ)),
     Real.sqrt_mul (by positivity:(0:ℝ) ≤ 2)]
    ring
   have hst_c:=(Complex.continuous_ofReal.tendsto 1).comp hst_real
   simp only [Complex.ofReal_one] at hst_c
   refine hst_c.congr' ?_
   filter_upwards [eventually_ge_atTop 1] with N hN
   have hNpos:(0:ℝ)< N:=Nat.cast_pos.mpr hN
   simp only [Function.comp_apply,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_mul]
   congr 1
   have hsqrt:Real.sqrt (2*(N:ℝ)*Real.pi)=Real.sqrt (2*Real.pi)*Real.sqrt (N:ℝ):=by
    rw [show 2*(N:ℝ)*Real.pi=(2*Real.pi)*(N:ℝ) by ring,
     Real.sqrt_mul (by positivity)]
   have hexp_real:Real.sqrt (N:ℝ)*((N:ℝ)/Real.exp 1)^N =
     Real.exp (((N:ℝ)+1/2)*Real.log (N:ℝ)-(N:ℝ)):=by
    rw [div_pow,← Real.exp_nat_mul,mul_one,Real.sqrt_eq_rpow,
     Real.rpow_def_of_pos hNpos,show ((N:ℝ)^N)=Real.exp ((N:ℝ)*Real.log (N:ℝ)) by
      rw [← Real.rpow_natCast,Real.rpow_def_of_pos hNpos,mul_comm]]
    rw [← mul_div_assoc,← Real.exp_add,← Real.exp_sub]
    congr 1;ring
   rw [← Complex.ofReal_mul,hsqrt,mul_assoc,hexp_real,Complex.ofReal_mul,Complex.ofReal_exp]
   congr 2
   push_cast;rfl
  have hratio3:Tendsto (fun N:ℕ =>
    Complex.exp ((s+(N:ℂ)+1/2)*Complex.log (N:ℂ)-(N:ℂ) -
     ((s+((N+1:ℕ):ℂ)-1/2)*Complex.log (s+((N+1:ℕ):ℂ)) -
      (s+((N+1:ℕ):ℂ))+z260 (s+((N+1:ℕ):ℂ)))))
    atTop (𝓝 1):=by
   suffices h:Tendsto (fun N:ℕ =>
     (s+(N:ℂ)+1/2)*Complex.log (N:ℂ)-(N:ℂ) -
      ((s+((N+1:ℕ):ℂ)-1/2)*Complex.log (s+((N+1:ℕ):ℂ)) -
       (s+((N+1:ℕ):ℂ))+z260 (s+((N+1:ℕ):ℂ)))) atTop (𝓝 0) by
    simpa only [Function.comp_def,Complex.exp_zero] using (Complex.continuous_exp.tendsto 0).comp h
   have hterm1:Tendsto (fun N:ℕ =>
     (s+1)-(s+(N:ℂ)+1/2)*Complex.log (1+(s+1)/(N:ℂ))) atTop (𝓝 0):=by
    refine Metric.tendsto_atTop.mpr fun ε hε=>?_
    obtain ⟨N0,hN0⟩:=exists_nat_gt (max (2*(‖s+1‖+1))
     ((2*‖s+1‖^2+2*‖s+1/2‖*‖s+1‖+1) / ε))
    refine ⟨max N0 1,fun N hN=>?_⟩
    have hNpos:(0:ℝ)< N:=Nat.cast_pos.mpr (by omega)
    have hNge:2*(‖s+1‖+1)< (N:ℝ):=
     lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_trans (le_max_left _ _) hN)))
    set u:ℂ:=(s+1)/(N:ℂ)
    have hu:‖u‖ ≤ 1/2:=by
     simp only [u,norm_div,Complex.norm_natCast]
     rw [div_le_iff₀ hNpos];linarith
    have hdiff_eq:(s+1)-(s+(N:ℂ)+1/2)*Complex.log (1+u) =
      -((N:ℂ)*(Complex.log (1+u)-u))-(s+1/2)*Complex.log (1+u):=by
     have hNu:(N:ℂ)*u=s+1:=by
      simp only [u];field_simp [Nat.cast_ne_zero.mpr (by omega:N≠0)]
     calc
      (s+1)-(s+(N:ℂ)+1/2)*Complex.log (1+u)
       = (N:ℂ)*u-(s+(N:ℂ)+1/2)*Complex.log (1+u):=by rw [hNu]
      _=-((N:ℂ)*(Complex.log (1+u)-u))-(s+1/2)*Complex.log (1+u):=by ring
    rw [dist_zero_right,hdiff_eq]
    have hbd1:‖(N:ℂ)*(Complex.log (1+u)-u)‖ ≤ 2*‖s+1‖^2/(N:ℝ):=by
     rw [norm_mul,Complex.norm_natCast]
     have h:=z141 hu
     have hu2:‖u‖^2=‖s+1‖^2/(N:ℝ)^2:=by simp [u,div_pow]
     rw [hu2] at h
     calc
      (N:ℝ)*‖Complex.log (1+u)-u‖ ≤ (N:ℝ)*(2*(‖s+1‖^2/(N:ℝ)^2)):=
        mul_le_mul_of_nonneg_left h hNpos.le
      _=2*‖s+1‖^2/(N:ℝ):=by field_simp [hNpos.ne']
    have hbd2:‖(s+1/2)*Complex.log (1+u)‖ ≤ 2*‖s+1/2‖*‖s+1‖ / (N:ℝ):=by
     rw [norm_mul]
     have h:=z140 hu
     simp only [u,norm_div,Complex.norm_natCast] at h
     calc
      ‖s+1/2‖*‖Complex.log (1+u)‖ ≤ ‖s+1/2‖*(2*(‖s+1‖ / (N:ℝ))):=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _=2*‖s+1/2‖*‖s+1‖ / (N:ℝ):=by ring
    have htot:‖-((N:ℂ)*(Complex.log (1+u)-u))-(s+1/2)*Complex.log (1+u)‖ ≤
      (2*‖s+1‖^2+2*‖s+1/2‖*‖s+1‖)/(N:ℝ):=by
     calc
      ‖-((N:ℂ)*(Complex.log (1+u)-u))-(s+1/2)*Complex.log (1+u)‖
       ≤ ‖-((N:ℂ)*(Complex.log (1+u)-u))‖+‖(s+1/2)*Complex.log (1+u)‖:=
        norm_sub_le _ _
      _=‖(N:ℂ)*(Complex.log (1+u)-u)‖+‖(s+1/2)*Complex.log (1+u)‖:=by rw [norm_neg]
      _ ≤ 2*‖s+1‖^2/(N:ℝ)+2*‖s+1/2‖*‖s+1‖ / (N:ℝ):=add_le_add hbd1 hbd2
      _=_:=by rw [add_div]
    refine lt_of_le_of_lt htot ?_
    rw [div_lt_iff₀ hNpos]
    have hNge2:(2*‖s+1‖^2+2*‖s+1/2‖*‖s+1‖+1) / ε < (N:ℝ):=
     lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_trans (le_max_left _ _) hN)))
    have hNε:=(div_lt_iff₀ hε).mp hNge2
    linarith
   have hterm2:Tendsto (fun N:ℕ=>z260 (s+((N+1:ℕ):ℂ))) atTop (𝓝 0):=by
    refine squeeze_zero_norm' (a:=fun N:ℕ=>6/((N:ℝ)+1)) ?_ ?_
    ·
     filter_upwards [eventually_ge_atTop 2] with N hN
     have hreN:0< (s+((N+1:ℕ):ℂ)).re:=by simp;linarith
     have hnormN:((N:ℝ)+1) ≤ ‖s+((N+1:ℕ):ℂ)‖:=by
      have:=Complex.re_le_norm (s+((N+1:ℕ):ℂ))
      simp only [Complex.add_re,Complex.natCast_re,Complex.one_re,Nat.cast_add,Nat.cast_one] at this
      rw [Nat.cast_add,Nat.cast_one]
      linarith
     have h2N:2 ≤ ‖s+((N+1:ℕ):ℂ)‖:=by
      have:(2:ℝ) ≤ N:=by exact_mod_cast hN
      linarith
     exact (z143 hreN h2N).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hnormN)
    ·
     simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=(6:ℝ))).mul
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
   have hsub:=hterm1.sub hterm2
   rw [sub_zero] at hsub
   refine hsub.congr' ?_
   filter_upwards [eventually_ge_atTop 1] with N hN
   have hNpos:(0:ℝ)< N:=Nat.cast_pos.mpr hN
   have hNre:0< (N:ℂ).re:=by simpa using hNpos
   have h1re:0< (1+(s+1)/(N:ℂ)).re:=by
    rw [show (N:ℂ)=((N:ℝ):ℂ) by norm_cast]
    simp only [Complex.add_re,Complex.one_re,Complex.div_ofReal_re]
    have:0< (s.re+1)/(N:ℝ):=div_pos (by linarith) hNpos
    linarith
   have hlog_eq:Complex.log (s+((N+1:ℕ):ℂ)) =
     Complex.log (N:ℂ)+Complex.log (1+(s+1)/(N:ℂ)):=by
    have hmul:s+((N+1:ℕ):ℂ)=(N:ℂ)*(1+(s+1)/(N:ℂ)):=by
     have hNne:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
     push_cast;field_simp [hNne];ring
    rw [hmul,z125 hNre h1re]
   rw [hlog_eq]
   push_cast;ring
  have hprod:=((hratio1.mul hratio2).mul hratio3).const_mul ((Real.sqrt (2*Real.pi):ℝ):ℂ)
  simp only [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hfac_ne:(N.factorial:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hsq_ne:((Real.sqrt (2*Real.pi):ℝ):ℂ)≠0:=
   Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  dsimp only [F]
  have hcomb:Complex.exp (s*Complex.log (N:ℂ)) *
    Complex.exp (((N:ℂ)+1/2)*Complex.log (N:ℂ)-(N:ℂ)) =
    Complex.exp ((s+(N:ℂ)+1/2)*Complex.log (N:ℂ)-(N:ℂ)):=by
   rw [← Complex.exp_add];congr 1;ring
  have hexp_cancel:Complex.exp ((s+(N:ℂ)+1/2)*Complex.log (N:ℂ)-(N:ℂ)) *
    Complex.exp (-((s+((N+1:ℕ):ℂ)-1/2)*Complex.log (s+((N+1:ℕ):ℂ)) -
     (s+((N+1:ℕ):ℂ))+z260 (s+((N+1:ℕ):ℂ)))) =
    Complex.exp ((s+(N:ℂ)+1/2)*Complex.log (N:ℂ)-(N:ℂ) -
     ((s+((N+1:ℕ):ℂ)-1/2)*Complex.log (s+((N+1:ℕ):ℂ)) -
      (s+((N+1:ℕ):ℂ))+z260 (s+((N+1:ℕ):ℂ)))):=by
   rw [← Complex.exp_add];congr 1
  rw [← hexp_cancel,← hcomb]
  field_simp [hfac_ne,hsq_ne,Complex.exp_ne_zero]
 have hconst:F s=((Real.sqrt (2*Real.pi):ℝ):ℂ):=by
  have htend':Tendsto (fun _:ℕ=>F s) atTop (𝓝 ((Real.sqrt (2*Real.pi):ℝ):ℂ)):=
   htend.congr (fun N=>hshift (N+1))
  exact tendsto_nhds_unique tendsto_const_nhds htend'
 dsimp only [F] at hconst
 calc
  Complex.Gamma s
   = Complex.Gamma s*Complex.exp (-((s-1/2)*Complex.log s-s+z260 s)) *
     Complex.exp ((s-1/2)*Complex.log s-s+z260 s):=by
    rw [mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]
  _=((Real.sqrt (2*Real.pi):ℝ):ℂ) *
     Complex.exp ((s-1/2)*Complex.log s-s+z260 s):=by rw [hconst]
lemma z131 {m:ℕ} (hm:2 ≤ m) :
  (m.factorial:ℂ) =
   ((Real.sqrt (2*Real.pi):ℝ):ℂ) *
    Complex.exp (((m:ℂ)+1/2)*Complex.log (m:ℂ)-(m:ℂ)+z260 (m:ℂ)):=by
 have hm_pos:(0:ℝ)< m:=Nat.cast_pos.mpr (by omega)
 have hm_re:0< (m:ℂ).re:=by simpa using hm_pos
 have hm_norm:2 ≤ ‖(m:ℂ)‖:=by rw [Complex.norm_natCast];exact_mod_cast hm
 have hm_ne:(m:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
 have h1:(m.factorial:ℂ)=(m:ℂ)*Complex.Gamma (m:ℂ):=by
  rw [← Complex.Gamma_nat_eq_factorial,Complex.Gamma_add_one _ hm_ne]
 rw [h1,z49 hm_re hm_norm]
 calc
  (m:ℂ)*(((Real.sqrt (2*Real.pi):ℝ):ℂ) *
     Complex.exp (((m:ℂ)-1/2)*Complex.log (m:ℂ)-(m:ℂ)+z260 (m:ℂ)))
   = ((Real.sqrt (2*Real.pi):ℝ):ℂ) *
     (Complex.exp (Complex.log (m:ℂ)) *
      Complex.exp (((m:ℂ)-1/2)*Complex.log (m:ℂ)-(m:ℂ)+z260 (m:ℂ))):=by
    rw [Complex.exp_log hm_ne];ring
  _=((Real.sqrt (2*Real.pi):ℝ):ℂ) *
     Complex.exp (((m:ℂ)+1/2)*Complex.log (m:ℂ)-(m:ℂ)+z260 (m:ℂ)):=by
    rw [← Complex.exp_add];congr 2;ring
noncomputable def wPot (z:ℂ):ℂ:=
 I*(Real.pi:ℂ)*(z+1) +
  (∑ u∈Finset.Icc (1:ℕ) 10,(((35-2*u:ℕ):ℂ)*Complex.log ((35-2*u:ℕ):ℂ))) -
  162*Complex.log 27 +
  3*z*Complex.log z +
  3*(27-z)*Complex.log (27-z) +
  3*(z+64)*Complex.log (z+64) -
  3*(z+37)*Complex.log (z+37) +
  ∑ u∈Finset.Icc (1:ℕ) 10,
   ((z+((1+u:ℕ):ℂ))*Complex.log (z+((1+u:ℕ):ℂ)) -
    (z+((36-u:ℕ):ℂ))*Complex.log (z+((36-u:ℕ):ℂ)))
noncomputable def dwPot (z:ℂ):ℂ:=
 I*(Real.pi:ℂ) +
  3*Complex.log z -
  3*Complex.log (27-z) +
  3*Complex.log (z+64) -
  3*Complex.log (z+37) +
  ∑ u∈Finset.Icc (1:ℕ) 10,
   (Complex.log (z+((1+u:ℕ):ℂ))-Complex.log (z+((36-u:ℕ):ℂ)))
noncomputable def z53 (z:ℂ):ℂ:=
 3/z+3/(27-z)+3/(z+64)-3/(z+37) +
  ∑ u∈Finset.Icc (1:ℕ) 10,
   (1/(z+((1+u:ℕ):ℂ))-1/(z+((36-u:ℕ):ℂ)))
noncomputable def z55 (z:ℂ):ℂ:=
 -3/z^2+3/(27-z)^2-3/(z+64)^2+3/(z+37)^2 +
  ∑ u∈Finset.Icc (1:ℕ) 10,
   (-1/(z+((1+u:ℕ):ℂ))^2+1/(z+((36-u:ℕ):ℂ))^2)
lemma z96 (c:ℂ) {z:ℂ} (hre:0< (z+c).re) :
  HasDerivAt (fun w:ℂ=>(w+c)*Complex.log (w+c)) (Complex.log (z+c)+1) z:=by
 have hslit:z+c∈Complex.slitPlane:=z257 hre
 have hne:z+c≠0:=Complex.slitPlane_ne_zero hslit
 have hlin:HasDerivAt (fun w:ℂ=>w+c) 1 z:=(hasDerivAt_id z).add_const c
 have hlog:HasDerivAt (fun w:ℂ=>Complex.log (w+c)) (z+c)⁻¹ z:=by
  rw [← mul_one (z+c)⁻¹]
  exact (Complex.hasDerivAt_log hslit).comp z hlin
 have hmul:=hlin.fun_mul hlog
 rw [show Complex.log (z+c)+1=1*Complex.log (z+c)+(z+c)*(z+c)⁻¹ by
  rw [one_mul,mul_inv_cancel₀ hne]]
 exact hmul
lemma z97 (c:ℂ) {z:ℂ} (hre:0< (c-z).re) :
  HasDerivAt (fun w:ℂ=>(c-w)*Complex.log (c-w)) (-(Complex.log (c-z)+1)) z:=by
 have hslit:c-z∈Complex.slitPlane:=z257 hre
 have hne:c-z≠0:=Complex.slitPlane_ne_zero hslit
 have hlin:HasDerivAt (fun w:ℂ=>c-w) (-1) z:=by
  rw [show (-1:ℂ)=0-1 by ring]
  exact (hasDerivAt_const z c).fun_sub (hasDerivAt_id z)
 have hlog:HasDerivAt (fun w:ℂ=>Complex.log (c-w)) (-(c-z)⁻¹) z:=by
  rw [show -(c-z)⁻¹=(c-z)⁻¹*(-1) by ring]
  exact (Complex.hasDerivAt_log hslit).comp z hlin
 have hmul:=hlin.fun_mul hlog
 rw [show -(Complex.log (c-z)+1)=(-1)*Complex.log (c-z)+(c-z)*-(c-z)⁻¹ by
  rw [neg_one_mul,mul_neg,mul_inv_cancel₀ hne];ring]
 exact hmul
lemma z100 {z:ℂ} (h0:0< z.re) (h27:z.re< 27) :
  HasDerivAt wPot (dwPot z) z:=by
 have h1:HasDerivAt (fun w:ℂ=>I*(Real.pi:ℂ)*(w+1)) (I*(Real.pi:ℂ)) z:=by
  have h:=((hasDerivAt_id z).add_const (1:ℂ)).const_mul (I*(Real.pi:ℂ))
  rw [mul_one] at h
  exact h
 have h2:HasDerivAt (fun w:ℂ=>3*w*Complex.log w) (3*(Complex.log z+1)) z:=by
  have h:=(z96 0 (by simpa using h0)).const_mul (3:ℂ)
  rw [add_zero] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w=>by simp [mul_assoc])
 have h3:HasDerivAt (fun w:ℂ=>3*(27-w)*Complex.log (27-w))
   (3*(-(Complex.log (27-z)+1))) z:=by
  have h:=(z97 27 (by simp;linarith)).const_mul (3:ℂ)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w=>by ring)
 have h4:HasDerivAt (fun w:ℂ=>3*(w+64)*Complex.log (w+64))
   (3*(Complex.log (z+64)+1)) z:=by
  have h:=(z96 64 (by simp;linarith)).const_mul (3:ℂ)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w=>by ring)
 have h5:HasDerivAt (fun w:ℂ=>3*(w+37)*Complex.log (w+37))
   (3*(Complex.log (z+37)+1)) z:=by
  have h:=(z96 37 (by simp;linarith)).const_mul (3:ℂ)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w=>by ring)
 have h6:HasDerivAt (fun w:ℂ=>∑ u∈Finset.Icc (1:ℕ) 10,
   ((w+((1+u:ℕ):ℂ))*Complex.log (w+((1+u:ℕ):ℂ)) -
    (w+((36-u:ℕ):ℂ))*Complex.log (w+((36-u:ℕ):ℂ))))
   (∑ u∈Finset.Icc (1:ℕ) 10,
    (Complex.log (z+((1+u:ℕ):ℂ))-Complex.log (z+((36-u:ℕ):ℂ)))) z:=by
  refine HasDerivAt.fun_sum fun u _=>?_
  have ha:=z96 ((1+u:ℕ):ℂ) (z:=z) (by simp;positivity)
  have hb:=z96 ((36-u:ℕ):ℂ) (z:=z) (by simp;positivity)
  have hsub:=ha.fun_sub hb
  rw [add_sub_add_right_eq_sub] at hsub
  exact hsub
 have htot:=((((((h1.add_const
   (∑ u∈Finset.Icc (1:ℕ) 10,(((35-2*u:ℕ):ℂ)*Complex.log ((35-2*u:ℕ):ℂ)))).sub_const
   (162*Complex.log 27)).fun_add h2).fun_add h3).fun_add h4).fun_sub h5).fun_add h6
 have hval:I*(Real.pi:ℂ)+3*(Complex.log z+1)+3*-(Complex.log (27-z)+1) +
   3*(Complex.log (z+64)+1)-3*(Complex.log (z+37)+1) +
   ∑ u∈Finset.Icc (1:ℕ) 10,(Complex.log (z+((1+u:ℕ):ℂ))-Complex.log (z+((36-u:ℕ):ℂ))) =
   dwPot z:=by
  unfold dwPot;ring
 rw [← hval]
 exact htot
lemma z95 {z:ℂ} (h0:0< z.re) (h27:z.re< 27) :
  HasDerivAt dwPot (z53 z) z:=by
 have hlog_add:∀ c:ℂ,0< (z+c).re →
   HasDerivAt (fun w:ℂ=>Complex.log (w+c)) (1/(z+c)) z:=by
  intro c hc
  rw [one_div,← mul_one (z+c)⁻¹]
  exact (Complex.hasDerivAt_log (z257 hc)).comp z ((hasDerivAt_id z).add_const c)
 have hlog_sub:HasDerivAt (fun w:ℂ=>Complex.log (27-w)) (-(1/(27-z))) z:=by
  have hlin:HasDerivAt (fun w:ℂ=>(27:ℂ)-w) (-1) z:=by
   rw [show (-1:ℂ)=0-1 by ring]
   exact (hasDerivAt_const z (27:ℂ)).fun_sub (hasDerivAt_id z)
  rw [show -(1/(27-z))=(27-z)⁻¹*(-1) by ring]
  exact (Complex.hasDerivAt_log (z257 (by simp;linarith))).comp z hlin
 have h1:HasDerivAt (fun w:ℂ=>3*Complex.log w) (3/z) z:=by
  rw [div_eq_mul_inv]
  exact (Complex.hasDerivAt_log (z257 h0)).const_mul (3:ℂ)
 have h2:HasDerivAt (fun w:ℂ=>3*Complex.log (27-w)) (-(3/(27-z))) z:=by
  have h:=hlog_sub.const_mul (3:ℂ)
  have heq:(3:ℂ)*-(1/(27-z))=-(3/(27-z)):=by ring
  rwa [heq] at h
 have h3:HasDerivAt (fun w:ℂ=>3*Complex.log (w+64)) (3/(z+64)) z:=by
  have h:=(hlog_add 64 (by simp;linarith)).const_mul (3:ℂ)
  have heq:(3:ℂ)*(1/(z+64))=3/(z+64):=by ring
  rwa [heq] at h
 have h4:HasDerivAt (fun w:ℂ=>3*Complex.log (w+37)) (3/(z+37)) z:=by
  have h:=(hlog_add 37 (by simp;linarith)).const_mul (3:ℂ)
  have heq:(3:ℂ)*(1/(z+37))=3/(z+37):=by ring
  rwa [heq] at h
 have h5:HasDerivAt (fun w:ℂ=>∑ u∈Finset.Icc (1:ℕ) 10,
   (Complex.log (w+((1+u:ℕ):ℂ))-Complex.log (w+((36-u:ℕ):ℂ))))
   (∑ u∈Finset.Icc (1:ℕ) 10,
    (1/(z+((1+u:ℕ):ℂ))-1/(z+((36-u:ℕ):ℂ)))) z:=
  HasDerivAt.fun_sum fun u _ =>
   (hlog_add ((1+u:ℕ):ℂ) (by simp;positivity)).fun_sub
    (hlog_add ((36-u:ℕ):ℂ) (by simp;positivity))
 have htot:=((((hasDerivAt_const z (I*(Real.pi:ℂ))).fun_add h1).fun_sub h2).fun_add h3).fun_sub h4 |>.fun_add h5
 have hval:0+3/z - -(3/(27-z))+3/(z+64)-3/(z+37) +
   ∑ u∈Finset.Icc (1:ℕ) 10,(1/(z+((1+u:ℕ):ℂ))-1/(z+((36-u:ℕ):ℂ))) =
   z53 z:=by
  unfold z53;ring
 rw [← hval]
 exact htot
lemma z94 {z:ℂ} (h0:0< z.re) (h27:z.re< 27) :
  HasDerivAt z53 (z55 z) z:=by
 have hinv_add:∀ (a c:ℂ),0< (z+c).re →
   HasDerivAt (fun w:ℂ=>a/(w+c)) (-a/(z+c)^2) z:=by
  intro a c hc
  have hne:z+c≠0:=by intro h;simp [h] at hc
  have h:=(hasDerivAt_const z a).fun_div ((hasDerivAt_id z).add_const c) hne
  rw [show -a/(z+c)^2=(0*(z+c)-a*1)/(z+c)^2 by ring]
  exact h
 have hinv_sub:HasDerivAt (fun w:ℂ=>(3:ℂ)/(27-w)) (3/(27-z)^2) z:=by
  have hne:(27:ℂ)-z≠0:=by
   intro h;have:=congr_arg Complex.re h;simp at this;linarith
  have hlin:HasDerivAt (fun w:ℂ=>(27:ℂ)-w) (-1) z:=by
   rw [show (-1:ℂ)=0-1 by ring]
   exact (hasDerivAt_const z (27:ℂ)).fun_sub (hasDerivAt_id z)
  have h:=(hasDerivAt_const z (3:ℂ)).fun_div hlin hne
  rw [show (3:ℂ)/(27-z)^2=(0*(27-z)-3*(-1))/(27-z)^2 by ring]
  exact h
 have h1:HasDerivAt (fun w:ℂ=>(3:ℂ)/w) (-3/z^2) z:=by
  have h:=hinv_add 3 0 (by simpa using h0)
  rw [add_zero] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w=>by simp)
 have h3:=hinv_add 3 64 (by simp;linarith)
 have h4:=hinv_add 3 37 (by simp;linarith)
 have h5:HasDerivAt (fun w:ℂ=>∑ u∈Finset.Icc (1:ℕ) 10,
   (1/(w+((1+u:ℕ):ℂ))-1/(w+((36-u:ℕ):ℂ))))
   (∑ u∈Finset.Icc (1:ℕ) 10,
    (-1/(z+((1+u:ℕ):ℂ))^2+1/(z+((36-u:ℕ):ℂ))^2)) z:=by
  refine HasDerivAt.fun_sum fun u _=>?_
  have ha:=hinv_add 1 ((1+u:ℕ):ℂ) (by simp;positivity)
  have hb:=hinv_add 1 ((36-u:ℕ):ℂ) (by simp;positivity)
  have hs:=ha.fun_sub hb
  have heq:-1/(z+((1+u:ℕ):ℂ))^2 - -1/(z+((36-u:ℕ):ℂ))^2 =
    -1/(z+((1+u:ℕ):ℂ))^2+1/(z+((36-u:ℕ):ℂ))^2:=by ring
  rwa [heq] at hs
 have htot:=(((h1.fun_add hinv_sub).fun_add h3).fun_sub h4).fun_add h5
 have hval:-3/z^2+3/(27-z)^2+-3/(z+64)^2 - -3/(z+37)^2 +
   ∑ u∈Finset.Icc (1:ℕ) 10,(-1/(z+((1+u:ℕ):ℂ))^2+1/(z+((36-u:ℕ):ℂ))^2) =
   z55 z:=by
  unfold z55;ring
 rw [← hval]
 exact htot
def gMul:ℤ × ℤ→ ℤ × ℤ→ ℤ × ℤ
 | (a1,a2),(b1,b2)=>(a1*b1-a2*b2,a1*b2+a2*b1)
def gPow (a:ℤ × ℤ):ℕ→ ℤ × ℤ
 | 0=>(1,0)
 | n+1 =>
  let half:=gPow a ((n+1)/2)
  let sq:=gMul half half
  if (n+1) % 2=0 then sq else gMul a sq
def z87:ℤ × ℤ→ ℤ
 | (a1,a2)=>a1*a1+a2*a2
def toC (a:ℤ × ℤ):ℂ:=(a.1:ℂ)+(a.2:ℂ)*I
lemma z270 (a b:ℤ × ℤ):toC (gMul a b)=toC a*toC b:=by
 rcases a with ⟨a1,a2⟩;rcases b with ⟨b1,b2⟩
 unfold gMul toC;push_cast;ring_nf;rw [Complex.I_sq];ring
lemma z271 (a:ℤ × ℤ) (n:ℕ):toC (gPow a n)=(toC a)^n:=by
 induction n using Nat.strong_induction_on with
 | ind n ih =>
  cases n with
  | zero=>simp [gPow,toC]
  | succ m =>
   rw [gPow]
   have hlt:(m+1)/2< m+1:=Nat.div_lt_self (Nat.succ_pos m) (by norm_num)
   have hih:=ih ((m+1)/2) hlt
   split_ifs with hmod
   ·
    rw [z270,hih,← pow_add]
    congr 1;omega
   ·
    rw [z270,z270,hih,← pow_add,← pow_succ']
    congr 1;omega
lemma z134 (a:ℤ × ℤ):Complex.normSq (toC a)=(z87 a:ℝ):=by
 rcases a with ⟨a1,a2⟩
 unfold toC z87
 rw [Complex.normSq_apply]
 simp only [Complex.add_re,Complex.intCast_re,Complex.mul_re,Complex.I_re,mul_zero,
  Complex.intCast_im,Complex.I_im,mul_one,sub_self,add_zero,Complex.add_im,zero_add,
  Complex.mul_im]
 push_cast;ring
noncomputable def z284:ℂ:=(234790:ℂ)/10000-((33282:ℂ)/10000)*I
def zNumG:ℤ × ℤ:=
 let xr:ℤ:=234790;let yr:ℤ:=-33282;let D:ℤ:=10000
 let p0:=gMul (-1,0) (gMul (gPow (xr,yr) 3) (gPow (xr+64*D,yr) 3))
 (List.range 10).foldl (fun acc (k:ℕ)=>gMul acc (xr+(2+(k:ℤ))*D,yr)) p0
def zDenG:ℤ × ℤ:=
 let xr:ℤ:=234790;let yr:ℤ:=-33282;let D:ℤ:=10000
 let p0:=gMul (gPow (27*D-xr,-yr) 3) (gPow (xr+37*D,yr) 3)
 (List.range 10).foldl (fun acc (k:ℕ)=>gMul acc (xr+(35-(k:ℤ))*D,yr)) p0
def wNumG:ℤ × ℤ:=
 let xr:ℤ:=234790;let yr:ℤ:=-33282;let D:ℤ:=10000
 let cnum:ℤ:=(List.range 10).foldl (fun acc (k:ℕ)=>acc*((33-2*k:ℕ):ℤ)^(33-2*k)) 1
 let p0:=gMul (-cnum*D^78,0) (gMul (gPow (27*D-xr,-yr) 81) (gPow (xr+64*D,yr) 192))
 (List.range 10).foldl (fun acc (k:ℕ)=>gMul acc (gPow (xr+(2+(k:ℤ))*D,yr) (2+k))) p0
def wDenG:ℤ × ℤ:=
 let xr:ℤ:=234790;let yr:ℤ:=-33282;let D:ℤ:=10000
 let p0:=gMul ((27:ℤ)^162,0) (gPow (xr+37*D,yr) 111)
 (List.range 10).foldl (fun acc (k:ℕ)=>gMul acc (gPow (xr+(35-(k:ℤ))*D,yr) (35-k))) p0
theorem z252 :
  (z87 (zNumG.1-zDenG.1,zNumG.2-zDenG.2)*(100000:ℤ)^2< z87 zDenG ∧
   0< z87 zDenG) ∧
  (z87 wNumG*(68*(10:ℤ)^97)^2< z87 wDenG∧0< z87 wDenG) ∧
  ((2718281829:ℕ)^455< (10:ℕ)^(9*455)*(68*(10:ℕ)^97)^2) ∧
  (9*z87 wNumG*z87 wDenG <
   (gMul wNumG (wDenG.1,-wDenG.2)).2^2*100):=by
 have h1:z87 (zNumG.1-zDenG.1,zNumG.2-zDenG.2)*(100000:ℤ)^2< z87 zDenG:=by
  decide +kernel
 have h2:0< z87 zDenG:=by decide +kernel
 have h3:z87 wNumG*(68*(10:ℤ)^97)^2< z87 wDenG:=by decide +kernel
 have h4:0< z87 wDenG:=by decide +kernel
 have h5:(2718281829:ℕ)^455< (10:ℕ)^(9*455)*(68*(10:ℕ)^97)^2:=by
  decide +kernel
 have h6:9*z87 wNumG*z87 wDenG <
   (gMul wNumG (wDenG.1,-wDenG.2)).2^2*100:=by decide +kernel
 exact ⟨⟨h1,h2⟩,⟨h3,h4⟩,h5,h6⟩
lemma z29 {t:ℝ} (ht:0 ≤ t) :
  t/(1+t^2) ≤ Real.arctan t∧Real.arctan t ≤ t:=by
 constructor
 ·
  have h1:(0:ℝ) ≤ Real.arctan t-t/(1+t^2):=by
   have hderiv:∀ x∈Set.Icc (0:ℝ) t,
     HasDerivAt (fun y=>Real.arctan y-y/(1+t^2))
      (1/(1+x^2)-1/(1+t^2)) x:=by
    intro x _
    have h1:=Real.hasDerivAt_arctan x
    have h2:HasDerivAt (fun y:ℝ=>y/(1+t^2)) (1/(1+t^2)) x:=
     (hasDerivAt_id x).div_const (1+t^2)
    exact h1.fun_sub h2
   have hmono:MonotoneOn (fun y=>Real.arctan y-y/(1+t^2)) (Set.Icc 0 t):=by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    ·
     exact (Real.continuous_arctan.sub (continuous_id.div_const _)).continuousOn
    ·
     intro x hx;exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    ·
     intro x hx
     have hmem:=interior_subset hx
     rw [(hderiv x hmem).deriv]
     have hle:1/(1+t^2) ≤ 1/(1+x^2):=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [hmem.1,hmem.2])
     linarith
   have:=hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
   simpa using this
  linarith
 ·
  have hmono:MonotoneOn (fun y=>y-Real.arctan y) (Set.Icc 0 t):=by
   refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
   ·
    exact (continuous_id.sub Real.continuous_arctan).continuousOn
   ·
    intro x _;exact ((hasDerivAt_id x).fun_sub (Real.hasDerivAt_arctan x)).differentiableAt.differentiableWithinAt
   ·
    intro x _
    have hd:HasDerivAt (fun y=>y-Real.arctan y) (1-1/(1+x^2)) x:=
     (hasDerivAt_id x).fun_sub (Real.hasDerivAt_arctan x)
    rw [hd.deriv,one_div]
    have hle:(1+x^2)⁻¹ ≤ 1:=inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
    linarith
  have:=hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  simp only [Real.arctan_zero,sub_zero] at this
  linarith
lemma z184 {α : Type*} [CommMonoid α] (f:ℕ→ α) :
  ∏ u∈Finset.Icc (1:ℕ) 10,f u =
   f 1*f 2*f 3*f 4*f 5*f 6*f 7*f 8*f 9*f 10:=by
 simp only [Finset.prod_Icc_succ_top (by norm_num:1 ≤ _),Finset.Icc_self,Finset.prod_singleton]
lemma z263 {α : Type*} [AddCommMonoid α] (f:ℕ→ α) :
  ∑ u∈Finset.Icc (1:ℕ) 10,f u =
   f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10:=by
 simp only [Finset.sum_Icc_succ_top (by norm_num:1 ≤ _),Finset.Icc_self,Finset.sum_singleton]
lemma z74 :
  Complex.exp (dwPot z284)=toC zNumG/toC zDenG:=by
 have hz_re:(0:ℝ)< z284.re:=by unfold z284;simp
 have h27_re:z284.re< 27:=by unfold z284;simp;norm_num
 have hne:∀ c:ℂ,0< c.re→ c≠0:=fun c hc h0=>by simp [h0] at hc
 have hexp_sum:Complex.exp (dwPot z284) =
   (-1:ℂ)*(z284^3*(z284+64)^3*∏ u∈Finset.Icc (1:ℕ) 10,(z284+((1+u:ℕ):ℂ))) /
    ((27-z284)^3*(z284+37)^3*∏ u∈Finset.Icc (1:ℕ) 10,(z284+((36-u:ℕ):ℂ))):=by
  unfold dwPot
  simp only [Complex.exp_add,Complex.exp_sub,Complex.exp_sum]
  rw [show I*(Real.pi:ℂ)=(Real.pi:ℂ)*I by ring,Complex.exp_pi_mul_I]
  have h1:=Complex.exp_log (hne z284 hz_re)
  have h2:=Complex.exp_log (hne (27-z284) (by simp;linarith))
  have h3:=Complex.exp_log (hne (z284+64) (by simp;linarith))
  have h4:=Complex.exp_log (hne (z284+37) (by simp;linarith))
  have h5:∀ u∈Finset.Icc (1:ℕ) 10,
    Complex.exp (Complex.log (z284+((1+u:ℕ):ℂ)))=z284+((1+u:ℕ):ℂ):=
   fun u _=>Complex.exp_log (hne _ (by simp;positivity))
  have h6:∀ u∈Finset.Icc (1:ℕ) 10,
    Complex.exp (Complex.log (z284+((36-u:ℕ):ℂ)))=z284+((36-u:ℕ):ℂ):=
   fun u _=>Complex.exp_log (hne _ (by simp;positivity))
  have h3log:∀ c:ℂ,Complex.exp (3*Complex.log c)=(Complex.exp (Complex.log c))^3:=by
   intro c;simpa using Complex.exp_nat_mul (Complex.log c) 3
  rw [h3log,h3log,h3log,h3log,h1,h2,h3,h4]
  have hprod_div:(∏ u∈Finset.Icc (1:ℕ) 10,
    Complex.exp (Complex.log (z284+((1+u:ℕ):ℂ))) /
     Complex.exp (Complex.log (z284+((36-u:ℕ):ℂ)))) =
    (∏ u∈Finset.Icc (1:ℕ) 10,(z284+((1+u:ℕ):ℂ))) /
    (∏ u∈Finset.Icc (1:ℕ) 10,(z284+((36-u:ℕ):ℂ))):=by
   rw [← Finset.prod_div_distrib]
   refine Finset.prod_congr rfl fun u hu=>by rw [h5 u hu,h6 u hu]
  rw [hprod_div]
  simp only [div_eq_mul_inv,mul_inv]
  ring
 rw [hexp_sum]
 have h10z:∀ a:ℤ,(10000:ℂ)*(z284+(a:ℂ))=toC (234790+a*10000,-33282):=by
  intro a;unfold z284 toC;push_cast;ring
 have h10z_add:∀ k:ℕ,toC (234790+(2+(k:ℤ))*10000,-33282) =
   (10000:ℂ)*(z284+((1+(k+1):ℕ):ℂ)):=by
  intro k;unfold z284 toC;push_cast;ring
 have h10z_sub:∀ k:ℕ,k ≤ 9→ toC (234790+(35-(k:ℤ))*10000,-33282) =
   (10000:ℂ)*(z284+((36-(k+1):ℕ):ℂ)):=by
  intro k hk
  have hnat:((36-(k+1):ℕ):ℂ)=35-(k:ℂ):=by
   have:36-(k+1)=35-k:=by omega
   rw [this,Nat.cast_sub (by omega)];push_cast;rfl
  rw [hnat];unfold z284 toC;push_cast;ring
 have h10z0:(10000:ℂ)*z284=toC (234790,-33282):=by
  unfold z284 toC;push_cast;ring
 have h10z27:(10000:ℂ)*(27-z284)=toC (27*10000-234790,-(-33282)):=by
  unfold z284 toC;push_cast;ring
 have hrange10:List.range 10=[0,1,2,3,4,5,6,7,8,9]:=rfl
 have hnum_eq:toC zNumG =
   (10000:ℂ)^16*((-1:ℂ)*(z284^3*(z284+64)^3 *
    ∏ u∈Finset.Icc (1:ℕ) 10,(z284+((1+u:ℕ):ℂ)))):=by
  rw [z184]
  unfold zNumG
  rw [hrange10]
  simp only [List.foldl_cons,List.foldl_nil,z270,z271]
  have hm1:toC (-1,0)=(-1:ℂ):=by unfold toC;simp
  rw [hm1,← h10z0,← h10z 64,h10z_add 0,h10z_add 1,h10z_add 2,h10z_add 3,h10z_add 4,
   h10z_add 5,h10z_add 6,h10z_add 7,h10z_add 8,h10z_add 9]
  push_cast;ring
 have hden_eq:toC zDenG =
   (10000:ℂ)^16*((27-z284)^3*(z284+37)^3 *
    ∏ u∈Finset.Icc (1:ℕ) 10,(z284+((36-u:ℕ):ℂ))):=by
  rw [z184]
  unfold zDenG
  rw [hrange10]
  simp only [List.foldl_cons,List.foldl_nil,z270,z271]
  rw [← h10z27,← h10z 37,h10z_sub 0 (by omega),h10z_sub 1 (by omega),h10z_sub 2 (by omega),
   h10z_sub 3 (by omega),h10z_sub 4 (by omega),h10z_sub 5 (by omega),h10z_sub 6 (by omega),
   h10z_sub 7 (by omega),h10z_sub 8 (by omega),h10z_sub 9 (by omega)]
  push_cast;ring
 rw [hnum_eq,hden_eq,mul_div_mul_left _ _ (pow_ne_zero 16 (by norm_num))]
lemma z139:‖dwPot z284‖ ≤ 2/100000:=by
 have him_bounds:-Real.pi< (dwPot z284).im∧(dwPot z284).im ≤ Real.pi:=by
  have hre_z:z284.re=23479/1000:=by unfold z284;simp;norm_num
  have him_z:z284.im=-33282/10000:=by unfold z284;simp;norm_num
  have harg_pos:∀ (a:ℝ),0< a →
    (Complex.log (z284+(a:ℂ))).im=-Real.arctan ((33282/10000)/(23479/1000+a)):=by
   intro a ha
   rw [Complex.log_im,z30 (by simp [hre_z];linarith)]
   simp only [Complex.add_im,Complex.ofReal_im,add_zero,him_z,Complex.add_re,
    Complex.ofReal_re,hre_z]
   rw [show (-33282/10000:ℝ)/(23479/1000+a)=-((33282/10000)/(23479/1000+a)) by ring,
    Real.arctan_neg]
  have harg0:(Complex.log z284).im=-Real.arctan ((33282/10000)/(23479/1000)):=by
   rw [Complex.log_im,z30 (by rw [hre_z];norm_num),hre_z,him_z]
   rw [show (-33282/10000:ℝ)/(23479/1000)=-((33282/10000)/(23479/1000)) by ring,
    Real.arctan_neg]
  have harg27:(Complex.log (27-z284)).im=Real.arctan ((33282/10000)/(27-23479/1000)):=by
   rw [Complex.log_im,z30 (by simp [hre_z];norm_num)]
   simp only [Complex.sub_im,Complex.im_ofNat,zero_sub,him_z,Complex.sub_re,Complex.re_ofNat,hre_z]
   congr 1;ring
  have ha0:=z29 (show (0:ℝ) ≤ (33282/10000)/(23479/1000) by norm_num)
  have ha27:=z29 (show (0:ℝ) ≤ (33282/10000)/(27-23479/1000) by norm_num)
  have ha37:=z29 (show (0:ℝ) ≤ (33282/10000)/(23479/1000+37) by norm_num)
  have ha64:=z29 (show (0:ℝ) ≤ (33282/10000)/(23479/1000+64) by norm_num)
  have hsum_bd:-2 ≤ (∑ u∈Finset.Icc (1:ℕ) 10,
    (Complex.log (z284+((1+u:ℕ):ℂ))-Complex.log (z284+((36-u:ℕ):ℂ)))).im ∧
    (∑ u∈Finset.Icc (1:ℕ) 10,
     (Complex.log (z284+((1+u:ℕ):ℂ))-Complex.log (z284+((36-u:ℕ):ℂ)))).im ≤ 0:=by
   rw [Complex.im_sum]
   constructor
   ·
    calc (-2:ℝ)=∑ _u∈Finset.Icc (1:ℕ) 10,(-1/5:ℝ):=by norm_num
     _ ≤ _:=Finset.sum_le_sum fun u hu=>by
      have hu1:=(Finset.mem_Icc.mp hu).1
      have hu10:=(Finset.mem_Icc.mp hu).2
      have h36pos:(0:ℝ)< ((36-u:ℕ):ℝ):=Nat.cast_pos.mpr (by omega)
      rw [Complex.sub_im,
       show ((1+u:ℕ):ℂ)=(((1+u:ℕ):ℝ):ℂ) by push_cast;rfl,
       show ((36-u:ℕ):ℂ)=(((36-u:ℕ):ℝ):ℂ) by push_cast;rfl,
       harg_pos ((1+u:ℕ):ℝ) (by positivity),
       harg_pos ((36-u:ℕ):ℝ) h36pos]
      have hb1:=z29 (show (0:ℝ) ≤ (33282/10000)/(23479/1000+((1+u:ℕ):ℝ)) by positivity)
      have hb2:=z29 (show (0:ℝ) ≤ (33282/10000)/(23479/1000+((36-u:ℕ):ℝ)) by positivity)
      have hle1:(33282/10000:ℝ)/(23479/1000+((1+u:ℕ):ℝ)) ≤ 1/5:=by
       rw [div_le_iff₀ (by positivity)]
       have:(1:ℝ) ≤ u:=by exact_mod_cast hu1
       push_cast;linarith
      linarith [hb1.2,hb2.1,show (0:ℝ) ≤ (33282/10000)/(23479/1000+((36-u:ℕ):ℝ)) /
       (1+((33282/10000)/(23479/1000+((36-u:ℕ):ℝ)))^2) by positivity]
   ·
    refine Finset.sum_nonpos fun u hu=>?_
    have hu1:=(Finset.mem_Icc.mp hu).1
    have hu10:=(Finset.mem_Icc.mp hu).2
    have h36pos:(0:ℝ)< ((36-u:ℕ):ℝ):=Nat.cast_pos.mpr (by omega)
    rw [Complex.sub_im,
     show ((1+u:ℕ):ℂ)=(((1+u:ℕ):ℝ):ℂ) by push_cast;rfl,
     show ((36-u:ℕ):ℂ)=(((36-u:ℕ):ℝ):ℂ) by push_cast;rfl,
     harg_pos ((1+u:ℕ):ℝ) (by positivity),
     harg_pos ((36-u:ℕ):ℝ) h36pos]
    have hlt:((1+u:ℕ):ℝ) ≤ ((36-u:ℕ):ℝ):=by exact_mod_cast (show 1+u ≤ 36-u by omega)
    have hdiv:(33282/10000:ℝ)/(23479/1000+((36-u:ℕ):ℝ)) ≤
      (33282/10000:ℝ)/(23479/1000+((1+u:ℕ):ℝ)):=
     div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have hmono:=Real.arctan_mono hdiv
    linarith
  have hdw_im:(dwPot z284).im =
    Real.pi+3*(Complex.log z284).im-3*(Complex.log (27-z284)).im +
     3*(Complex.log (z284+64)).im-3*(Complex.log (z284+37)).im +
     (∑ u∈Finset.Icc (1:ℕ) 10,
      (Complex.log (z284+((1+u:ℕ):ℂ))-Complex.log (z284+((36-u:ℕ):ℂ)))).im:=by
   unfold dwPot
   simp only [Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.I_re,Complex.ofReal_im,
    Complex.I_im,Complex.ofReal_re,Complex.re_ofNat,Complex.im_ofNat]
   ring
  rw [hdw_im,harg0,harg27,
   show (64:ℂ)=((64:ℝ):ℂ) by norm_num,harg_pos 64 (by norm_num),
   show (37:ℂ)=((37:ℝ):ℂ) by norm_num,harg_pos 37 (by norm_num)]
  have hpi3:=Real.pi_gt_three
  constructor <;> nlinarith [ha0.1,ha0.2,ha27.1,ha27.2,ha37.1,ha37.2,ha64.1,ha64.2,
   hsum_bd.1,hsum_bd.2]
 have hdw_eq:dwPot z284=Complex.log (toC zNumG/toC zDenG):=by
  rw [← z74,Complex.log_exp him_bounds.1 him_bounds.2]
 rw [hdw_eq]
 have hden_pos:(0:ℝ)< Complex.normSq (toC zDenG):=by
  rw [z134];exact_mod_cast z252.1.2
 have hden_ne:toC zDenG≠0:=Complex.normSq_pos.mp hden_pos
 set u:ℂ:=toC zNumG/toC zDenG-1
 have hu_le:‖u‖ ≤ 1/100000:=by
  have hu_eq:u=toC (zNumG.1-zDenG.1,zNumG.2-zDenG.2)/toC zDenG:=by
   have hsub:toC (zNumG.1-zDenG.1,zNumG.2-zDenG.2)=toC zNumG-toC zDenG:=by
    unfold toC;push_cast;ring
   rw [hsub,sub_div,div_self hden_ne]
  rw [hu_eq,norm_div,div_le_iff₀ (norm_pos_iff.mpr hden_ne)]
  have hsq:‖toC (zNumG.1-zDenG.1,zNumG.2-zDenG.2)‖^2*100000^2 < ‖toC zDenG‖^2:=by
   rw [Complex.sq_norm,Complex.sq_norm,z134,z134]
   exact_mod_cast z252.1.1
  nlinarith [norm_nonneg (toC (zNumG.1-zDenG.1,zNumG.2-zDenG.2)),norm_nonneg (toC zDenG)]
 have h1u:toC zNumG/toC zDenG=1+u:=by simp [u]
 rw [h1u]
 exact (z140 (hu_le.trans (by norm_num))).trans (by linarith)
lemma z76 :
  Complex.exp (wPot z284-z284*dwPot z284)=toC wNumG/toC wDenG:=by
 have hz_re:(0:ℝ)< z284.re:=by unfold z284;simp
 have h27_re:z284.re< 27:=by unfold z284;simp;norm_num
 have hne:∀ c:ℂ,0< c.re→ c≠0:=fun c hc h0=>by simp [h0] at hc
 have hsub:wPot z284-z284*dwPot z284 =
   I*(Real.pi:ℂ) +
    (∑ u∈Finset.Icc (1:ℕ) 10,(((35-2*u:ℕ):ℂ)*Complex.log ((35-2*u:ℕ):ℂ))) -
    162*Complex.log 27 +
    81*Complex.log (27-z284) +
    192*Complex.log (z284+64) -
    111*Complex.log (z284+37) +
    ∑ u∈Finset.Icc (1:ℕ) 10,
     ((((1+u:ℕ):ℂ)*Complex.log (z284+((1+u:ℕ):ℂ))) -
      (((36-u:ℕ):ℂ)*Complex.log (z284+((36-u:ℕ):ℂ)))):=by
  unfold wPot dwPot
  simp only [mul_add,mul_sub,Finset.mul_sum]
  have hsum_sub:(∑ u∈Finset.Icc (1:ℕ) 10,
    ((z284+((1+u:ℕ):ℂ))*Complex.log (z284+((1+u:ℕ):ℂ)) -
     (z284+((36-u:ℕ):ℂ))*Complex.log (z284+((36-u:ℕ):ℂ)))) -
    (∑ u∈Finset.Icc (1:ℕ) 10,
     (z284*Complex.log (z284+((1+u:ℕ):ℂ))-z284*Complex.log (z284+((36-u:ℕ):ℂ)))) =
    ∑ u∈Finset.Icc (1:ℕ) 10,
     ((((1+u:ℕ):ℂ)*Complex.log (z284+((1+u:ℕ):ℂ))) -
      (((36-u:ℕ):ℂ)*Complex.log (z284+((36-u:ℕ):ℂ)))):=by
   rw [← Finset.sum_sub_distrib]
   refine Finset.sum_congr rfl fun u _=>by ring
  linear_combination hsum_sub
 rw [hsub]
 simp only [Complex.exp_add,Complex.exp_sub,Complex.exp_sum]
 rw [show I*(Real.pi:ℂ)=(Real.pi:ℂ)*I by ring,Complex.exp_pi_mul_I]
 have hlog_pow:∀ (k:ℕ) (c:ℂ),0< c.re →
   Complex.exp ((k:ℂ)*Complex.log c)=c^k:=by
  intro k c hc
  rw [Complex.exp_nat_mul,Complex.exp_log (hne c hc)]
 have h162:Complex.exp (162*Complex.log (27:ℂ))=(27:ℂ)^162:=by
  simpa using hlog_pow 162 27 (by norm_num)
 have h81:Complex.exp (81*Complex.log (27-z284))=(27-z284)^81:=by
  simpa using hlog_pow 81 (27-z284) (by simp;linarith)
 have h192:Complex.exp (192*Complex.log (z284+64))=(z284+64)^192:=by
  simpa using hlog_pow 192 (z284+64) (by simp;linarith)
 have h111:Complex.exp (111*Complex.log (z284+37))=(z284+37)^111:=by
  simpa using hlog_pow 111 (z284+37) (by simp;linarith)
 have hcprod:(∏ u∈Finset.Icc (1:ℕ) 10,
   Complex.exp (((35-2*u:ℕ):ℂ)*Complex.log ((35-2*u:ℕ):ℂ))) =
   ∏ u∈Finset.Icc (1:ℕ) 10,((35-2*u:ℕ):ℂ)^(35-2*u):=
  Finset.prod_congr rfl fun u hu=>hlog_pow _ _ (by
   have:=(Finset.mem_Icc.mp hu).2;simp;omega)
 have huprod:(∏ u∈Finset.Icc (1:ℕ) 10,
   Complex.exp (((1+u:ℕ):ℂ)*Complex.log (z284+((1+u:ℕ):ℂ))) /
    Complex.exp (((36-u:ℕ):ℂ)*Complex.log (z284+((36-u:ℕ):ℂ)))) =
   (∏ u∈Finset.Icc (1:ℕ) 10,(z284+((1+u:ℕ):ℂ))^(1+u)) /
   (∏ u∈Finset.Icc (1:ℕ) 10,(z284+((36-u:ℕ):ℂ))^(36-u)):=by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun u _=>by
   rw [hlog_pow _ _ (by simp;positivity),hlog_pow _ _ (by simp;positivity)]
 rw [h162,h81,h192,h111,hcprod,huprod]
 have h10z:∀ (a:ℤ) (k:ℕ),toC (234790+a*10000,-33282)^k =
   (10000:ℂ)^k*(z284+(a:ℂ))^k:=by
  intro a k
  rw [← mul_pow];congr 1;unfold z284 toC;push_cast;ring
 have h10z_add:∀ k:ℕ,toC (234790+(2+(k:ℤ))*10000,-33282)^(2+k) =
   (10000:ℂ)^(2+k)*(z284+((1+(k+1):ℕ):ℂ))^(1+(k+1)):=by
  intro k
  rw [show (2+k:ℕ)=1+(k+1) by omega,← mul_pow]
  congr 1;unfold z284 toC;push_cast;ring
 have h10z_sub:∀ k:ℕ,k ≤ 9→ toC (234790+(35-(k:ℤ))*10000,-33282)^(35-k) =
   (10000:ℂ)^(35-k)*(z284+((36-(k+1):ℕ):ℂ))^(36-(k+1)):=by
  intro k hk
  have hnat:36-(k+1)=35-k:=by omega
  rw [hnat,← mul_pow]
  congr 1
  rw [Nat.cast_sub (by omega)];unfold z284 toC;push_cast;ring
 have h10z27:toC (27*10000-234790,-(-33282))^81 =
   (10000:ℂ)^81*(27-z284)^81:=by
  rw [← mul_pow];congr 1;unfold z284 toC;push_cast;ring
 have hrange10:List.range 10=[0,1,2,3,4,5,6,7,8,9]:=rfl
 have hnum_eq:toC wNumG =
   (10000:ℂ)^416*((-1:ℂ) *
    (∏ u∈Finset.Icc (1:ℕ) 10,((35-2*u:ℕ):ℂ)^(35-2*u)) *
    (27-z284)^81*(z284+64)^192 *
    (∏ u∈Finset.Icc (1:ℕ) 10,(z284+((1+u:ℕ):ℂ))^(1+u))):=by
  have hfold_prod:∀ (init:ℤ × ℤ),
    toC ((List.range 10).foldl (fun acc (k:ℕ)=>gMul acc (gPow (234790+(2+(k:ℤ))*10000,-33282) (2+k))) init) =
    toC init*(10000:ℂ)^65*∏ u∈Finset.Icc (1:ℕ) 10,(z284+((1+u:ℕ):ℂ))^(1+u):=by
   intro init
   rw [hrange10,z184]
   simp only [List.foldl_cons,List.foldl_nil,z270,z271]
   rw [h10z_add 0,h10z_add 1,h10z_add 2,h10z_add 3,h10z_add 4,
    h10z_add 5,h10z_add 6,h10z_add 7,h10z_add 8,h10z_add 9]
   have h65:∀ x:ℂ,x^65 =
     x^(2+0)*x^(2+1)*x^(2+2) *
     x^(2+3)*x^(2+4)*x^(2+5) *
     x^(2+6)*x^(2+7)*x^(2+8) *
     x^(2+9):=fun x=>by simp only [← pow_add]
   rw [h65 (10000:ℂ)]
   generalize toC init=I0
   generalize (10000:ℂ)^(2+0)=a0;generalize (10000:ℂ)^(2+1)=a1
   generalize (10000:ℂ)^(2+2)=a2;generalize (10000:ℂ)^(2+3)=a3
   generalize (10000:ℂ)^(2+4)=a4;generalize (10000:ℂ)^(2+5)=a5
   generalize (10000:ℂ)^(2+6)=a6;generalize (10000:ℂ)^(2+7)=a7
   generalize (10000:ℂ)^(2+8)=a8;generalize (10000:ℂ)^(2+9)=a9
   generalize (z284+((1+1:ℕ):ℂ))^(1+1)=b0
   generalize (z284+((1+2:ℕ):ℂ))^(1+2)=b1
   generalize (z284+((1+3:ℕ):ℂ))^(1+3)=b2
   generalize (z284+((1+4:ℕ):ℂ))^(1+4)=b3
   generalize (z284+((1+5:ℕ):ℂ))^(1+5)=b4
   generalize (z284+((1+6:ℕ):ℂ))^(1+6)=b5
   generalize (z284+((1+7:ℕ):ℂ))^(1+7)=b6
   generalize (z284+((1+8:ℕ):ℂ))^(1+8)=b7
   generalize (z284+((1+9:ℕ):ℂ))^(1+9)=b8
   generalize (z284+((1+10:ℕ):ℂ))^(1+10)=b9
   ring
  have hcnum_eq:(((List.range 10).foldl (fun acc (k:ℕ)=>acc*((33-2*k:ℕ):ℤ)^(33-2*k)) 1:ℤ):ℂ) =
    ∏ u∈Finset.Icc (1:ℕ) 10,((35-2*u:ℕ):ℂ)^(35-2*u):=by
   rw [hrange10,z184]
   simp only [List.foldl_cons,List.foldl_nil,Int.cast_mul,Int.cast_pow,Int.cast_natCast,one_mul]
  unfold wNumG
  dsimp only
  rw [hfold_prod,z270,z270,z271,z271,h10z27,h10z 64 192]
  have htoC0:∀ x:ℤ,toC (x,0)=(x:ℂ):=fun x=>by unfold toC;simp
  rw [htoC0,Int.cast_mul,Int.cast_neg,Int.cast_pow,Int.cast_ofNat,hcnum_eq]
  have h64:((64:ℤ):ℂ)=(64:ℂ):=by norm_num
  rw [h64]
  have h416:∀ x:ℂ,x^416=x^78*x^81*x^192*x^65:=fun x=>by
   simp only [← pow_add]
  rw [h416 (10000:ℂ)]
  generalize (10000:ℂ)^78=d1;generalize (10000:ℂ)^81=d2
  generalize (10000:ℂ)^192=d3;generalize (10000:ℂ)^65=d4
  generalize (27-z284)^81=A;generalize (z284+64)^192=B
  ring
 have hden_eq:toC wDenG =
   (10000:ℂ)^416*((27:ℂ)^162*(z284+37)^111 *
    (∏ u∈Finset.Icc (1:ℕ) 10,(z284+((36-u:ℕ):ℂ))^(36-u))):=by
  have hfold_prod:∀ (init:ℤ × ℤ),
    toC ((List.range 10).foldl (fun acc (k:ℕ)=>gMul acc (gPow (234790+(35-(k:ℤ))*10000,-33282) (35-k))) init) =
    toC init*(10000:ℂ)^305*∏ u∈Finset.Icc (1:ℕ) 10,(z284+((36-u:ℕ):ℂ))^(36-u):=by
   intro init
   rw [hrange10,z184]
   simp only [List.foldl_cons,List.foldl_nil,z270,z271]
   rw [h10z_sub 0 (by omega),h10z_sub 1 (by omega),h10z_sub 2 (by omega),
    h10z_sub 3 (by omega),h10z_sub 4 (by omega),h10z_sub 5 (by omega),
    h10z_sub 6 (by omega),h10z_sub 7 (by omega),h10z_sub 8 (by omega),
    h10z_sub 9 (by omega)]
   have h305:∀ x:ℂ,x^305 =
     x^(35-0)*x^(35-1)*x^(35-2) *
     x^(35-3)*x^(35-4)*x^(35-5) *
     x^(35-6)*x^(35-7)*x^(35-8) *
     x^(35-9):=fun x=>by simp only [← pow_add]
   rw [h305 (10000:ℂ)]
   generalize toC init=I0
   generalize (10000:ℂ)^(35-0)=a0;generalize (10000:ℂ)^(35-1)=a1
   generalize (10000:ℂ)^(35-2)=a2;generalize (10000:ℂ)^(35-3)=a3
   generalize (10000:ℂ)^(35-4)=a4;generalize (10000:ℂ)^(35-5)=a5
   generalize (10000:ℂ)^(35-6)=a6;generalize (10000:ℂ)^(35-7)=a7
   generalize (10000:ℂ)^(35-8)=a8;generalize (10000:ℂ)^(35-9)=a9
   generalize (z284+((36-1:ℕ):ℂ))^(36-1)=b0
   generalize (z284+((36-2:ℕ):ℂ))^(36-2)=b1
   generalize (z284+((36-3:ℕ):ℂ))^(36-3)=b2
   generalize (z284+((36-4:ℕ):ℂ))^(36-4)=b3
   generalize (z284+((36-5:ℕ):ℂ))^(36-5)=b4
   generalize (z284+((36-6:ℕ):ℂ))^(36-6)=b5
   generalize (z284+((36-7:ℕ):ℂ))^(36-7)=b6
   generalize (z284+((36-8:ℕ):ℂ))^(36-8)=b7
   generalize (z284+((36-9:ℕ):ℂ))^(36-9)=b8
   generalize (z284+((36-10:ℕ):ℂ))^(36-10)=b9
   ring
  unfold wDenG
  dsimp only
  rw [hfold_prod,z270,z271,h10z 37 111]
  have htoC0:toC ((27:ℤ)^162,0)=(27:ℂ)^162:=by
   unfold toC;simp only [Int.cast_zero,zero_mul,add_zero,Int.cast_pow,Int.cast_ofNat]
  rw [htoC0]
  have h37:((37:ℤ):ℂ)=(37:ℂ):=by norm_num
  rw [h37]
  have h416:∀ x:ℂ,x^416=x^111*x^305:=fun x=>by
   simp only [← pow_add]
  rw [h416 (10000:ℂ)]
  generalize (10000:ℂ)^111=d1;generalize (10000:ℂ)^305=d2
  generalize (27:ℂ)^162=A;generalize (z284+37)^111=B
  ring
 have hrewrite :
   (-1:ℂ)*(∏ u∈Finset.Icc (1:ℕ) 10,((35-2*u:ℕ):ℂ)^(35-2*u)) /
    (27:ℂ)^162*(27-z284)^81*(z284+64)^192/(z284+37)^111 *
    ((∏ u∈Finset.Icc (1:ℕ) 10,(z284+((1+u:ℕ):ℂ))^(1+u)) /
     (∏ u∈Finset.Icc (1:ℕ) 10,(z284+((36-u:ℕ):ℂ))^(36-u))) =
   ((-1:ℂ)*(∏ u∈Finset.Icc (1:ℕ) 10,((35-2*u:ℕ):ℂ)^(35-2*u)) *
    (27-z284)^81*(z284+64)^192 *
    (∏ u∈Finset.Icc (1:ℕ) 10,(z284+((1+u:ℕ):ℂ))^(1+u))) /
   ((27:ℂ)^162*(z284+37)^111 *
    (∏ u∈Finset.Icc (1:ℕ) 10,(z284+((36-u:ℕ):ℂ))^(36-u))):=by
  have hgen:∀ (x1 x2 x3 x4 x5 x6 x7:ℂ),
    (-1:ℂ)*x1/x2*x3*x4/x5*(x6/x7) =
    ((-1:ℂ)*x1*x3*x4*x6)/(x2*x5*x7):=fun _ _ _ _ _ _ _=>by
   simp only [div_eq_mul_inv,mul_inv];ring
  exact hgen _ _ _ _ _ _ _
 rw [hrewrite,hnum_eq,hden_eq,mul_div_mul_left _ _ (pow_ne_zero 416 (by norm_num))]
lemma z54 :
  (z53 z284).re∈Set.Icc (707/1000:ℝ) (708/1000) ∧
  (z53 z284).im∈Set.Icc (-384/1000:ℝ) (-382/1000):=by
 unfold z53 z284
 rw [z263]
 simp only [Complex.add_re,Complex.sub_re,Complex.div_re,Complex.add_im,Complex.sub_im,
  Complex.div_im,Complex.normSq_apply,Complex.re_ofNat,Complex.im_ofNat,Complex.one_re,
  Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
  Complex.natCast_re,Complex.natCast_im]
 constructor <;> constructor <;> norm_num
lemma z73_exponential_comparison
    (x : ℝ) (a b c i j k m : ℕ) (hb : 0 < b)
    (h : a ^ i < b ^ (j * i) * (c * b ^ k) ^ m)
    (hpow : x < ((a : ℝ) / (b : ℝ) ^ j) ^ i) :
    x < ((c : ℝ) * (b : ℝ) ^ k) ^ m := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hp := pow_pos (pow_pos hbR j) i
  refine hpow.trans ?_
  rw [div_pow, div_lt_iff₀' hp, ← pow_mul]
  simpa only [Nat.cast_mul, Nat.cast_pow] using (Nat.cast_lt (α := ℝ)).2 h

set_option maxRecDepth 8192 in
theorem z73 :
  ∃ z₀:ℂ,
   ‖z₀-z284‖ ≤ 1/1000 ∧
   dwPot z₀=0 ∧
   (wPot z₀).re ≤ -227.4 ∧
   (1/4:ℝ) ≤ |Real.sin (wPot z₀).im| ∧
   (1/2:ℝ) ≤ (z53 z₀).re ∧
   ‖z53 z₀‖ ≤ 1:=by
 let A:ℂ:=(109:ℂ)/100+((59:ℂ)/100)*I
 let s:Set ℂ:=Metric.closedBall z284 (1/1000)
 let f:ℂ→ ℂ:=fun z=>z-A*dwPot z
 have hA_norm:‖A‖ ≤ 5/4:=by
  have hsq:‖A‖^2 ≤ (5/4:ℝ)^2:=by
   rw [Complex.sq_norm,Complex.normSq_apply]
   simp only [A,Complex.add_re,Complex.div_ofNat_re,Complex.re_ofNat,Complex.mul_re,
    Complex.I_re,mul_zero,Complex.div_ofNat_im,Complex.im_ofNat,Complex.I_im,mul_one,
    sub_self,add_zero,Complex.add_im,zero_add,Complex.mul_im]
   norm_num
  nlinarith [norm_nonneg A]
 have hs_re:∀ z∈s,(234/10:ℝ) ≤ z.re∧z.re ≤ (236/10:ℝ):=by
  intro z hz
  have hd:‖z-z284‖ ≤ 1/1000:=by simpa [s,dist_eq_norm] using hz
  have hre:=(Complex.abs_re_le_norm (z-z284)).trans hd
  have hzt:z284.re=23479/1000:=by unfold z284;simp;norm_num
  simp only [Complex.sub_re,hzt] at hre
  constructor <;> linarith [abs_le.mp hre]
 have hd3_le:∀ z∈s,‖z55 z‖ ≤ 1:=by
  intro z hz
  have hre:=hs_re z hz
  have hinv_le:∀ (c:ℂ) (r:ℝ),0< r→ r ≤ c.re→ ‖1/c^2‖ ≤ 1/r^2:=by
   intro c r hr hcr
   rw [one_div,norm_inv,norm_pow,← one_div]
   refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
   have:=hcr.trans (Complex.re_le_norm c)
   nlinarith
  have hinv3_le:∀ (c:ℂ) (r:ℝ),0< r→ r ≤ c.re→ ‖(3:ℂ)/c^2‖ ≤ 3/r^2:=by
   intro c r hr hcr
   rw [show (3:ℂ)/c^2=3*(1/c^2) by ring,norm_mul,Complex.norm_ofNat,
    show (3:ℝ)/r^2=3*(1/r^2) by ring]
   have:=hinv_le c r hr hcr;linarith
  unfold z55
  have h1:‖(-3:ℂ)/z^2‖ ≤ 3/(23:ℝ)^2:=by
   rw [neg_div,norm_neg];exact hinv3_le z 23 (by norm_num) (by linarith [hre.1])
  have h2:‖(3:ℂ)/(27-z)^2‖ ≤ 3/(3:ℝ)^2:=
   hinv3_le (27-z) 3 (by norm_num) (by simp;linarith [hre.2])
  have h3:‖(3:ℂ)/(z+64)^2‖ ≤ 3/(80:ℝ)^2:=
   hinv3_le (z+64) 80 (by norm_num) (by simp;linarith [hre.1])
  have h4:‖(3:ℂ)/(z+37)^2‖ ≤ 3/(60:ℝ)^2:=
   hinv3_le (z+37) 60 (by norm_num) (by simp;linarith [hre.1])
  have h5:‖∑ u∈Finset.Icc (1:ℕ) 10,
    (-1/(z+((1+u:ℕ):ℂ))^2+1/(z+((36-u:ℕ):ℂ))^2)‖ ≤
    10*(2/(20:ℝ)^2):=by
   refine (norm_sum_le _ _).trans ?_
   calc
    ∑ u∈Finset.Icc (1:ℕ) 10,
      ‖-1/(z+((1+u:ℕ):ℂ))^2+1/(z+((36-u:ℕ):ℂ))^2‖
     ≤ ∑ _u∈Finset.Icc (1:ℕ) 10,(2/(20:ℝ)^2):=by
      refine Finset.sum_le_sum fun u _=>?_
      refine (norm_add_le _ _).trans ?_
      rw [neg_div,norm_neg]
      have ha:=hinv_le (z+((1+u:ℕ):ℂ)) 20 (by norm_num) (by simp;linarith [hre.1,Nat.cast_nonneg (α:=ℝ) u])
      have hb:=hinv_le (z+((36-u:ℕ):ℂ)) 20 (by norm_num) (by simp;linarith [hre.1,Nat.cast_nonneg (α:=ℝ) (36-u)])
      linarith
    _=10*(2/(20:ℝ)^2):=by norm_num
  have htri:‖(-3:ℂ)/z^2+3/(27-z)^2-3/(z+64)^2+3/(z+37)^2 +
    ∑ u∈Finset.Icc (1:ℕ) 10,
     (-1/(z+((1+u:ℕ):ℂ))^2+1/(z+((36-u:ℕ):ℂ))^2)‖ ≤
    ‖(-3:ℂ)/z^2‖+‖(3:ℂ)/(27-z)^2‖+‖(3:ℂ)/(z+64)^2‖ +
     ‖(3:ℂ)/(z+37)^2‖ +
     ‖∑ u∈Finset.Icc (1:ℕ) 10,
      (-1/(z+((1+u:ℕ):ℂ))^2+1/(z+((36-u:ℕ):ℂ))^2)‖:=by
   have t1:=norm_add_le (-3/z^2+3/(27-z)^2-3/(z+64)^2+3/(z+37)^2)
    (∑ u∈Finset.Icc (1:ℕ) 10,(-1/(z+((1+u:ℕ):ℂ))^2+1/(z+((36-u:ℕ):ℂ))^2))
   have t2:=norm_add_le (-3/z^2+3/(27-z)^2-3/(z+64)^2) (3/(z+37)^2)
   have t3:=norm_sub_le (-3/z^2+3/(27-z)^2) (3/(z+64)^2)
   have t4:=norm_add_le (-3/z^2) (3/(27-z)^2)
   linarith
  linarith
 have hd2_zt:‖1-A*z53 z284‖ ≤ 1/100 ∧
   (6/10:ℝ) ≤ (z53 z284).re∧‖z53 z284‖ ≤ 9/10:=by
  have hd2_re_im:=z54
  set a:=(z53 z284).re
  set b:=(z53 z284).im
  have hre1:(1-A*z53 z284).re=1-(109/100*a-59/100*b):=by
   simp only [A,a,b,Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.add_re,
    Complex.div_ofNat_re,Complex.re_ofNat,Complex.I_re,mul_zero,Complex.div_ofNat_im,
    Complex.im_ofNat,Complex.I_im,mul_one,sub_self,add_zero,Complex.add_im,zero_add,
    Complex.mul_im]
   ring
  have him1:(1-A*z53 z284).im=-(109/100*b+59/100*a):=by
   simp only [A,a,b,Complex.sub_im,Complex.one_im,Complex.mul_im,Complex.add_re,
    Complex.div_ofNat_re,Complex.re_ofNat,Complex.I_re,mul_zero,Complex.div_ofNat_im,
    Complex.im_ofNat,Complex.I_im,mul_one,sub_self,add_zero,Complex.add_im,zero_add,
    Complex.mul_re]
   ring
  refine ⟨?_,by linarith [hd2_re_im.1.1],?_⟩
  ·
   have hsq:‖1-A*z53 z284‖^2 ≤ (1/100:ℝ)^2:=by
    rw [Complex.sq_norm,Complex.normSq_apply,hre1,him1]
    nlinarith [hd2_re_im.1.1,hd2_re_im.1.2,hd2_re_im.2.1,hd2_re_im.2.2]
   nlinarith [norm_nonneg (1-A*z53 z284)]
  ·
   have hsq:‖z53 z284‖^2 ≤ (9/10:ℝ)^2:=by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change a*a+b*b ≤ (9/10:ℝ)^2
    nlinarith [hd2_re_im.1.1,hd2_re_im.1.2,hd2_re_im.2.1,hd2_re_im.2.2]
   nlinarith [norm_nonneg (z53 z284)]
 have hf_deriv:∀ z∈s,HasDerivAt f (1-A*z53 z) z:=by
  intro z hz
  have hre:=hs_re z hz
  have hd:=(z95 (by linarith [hre.1]) (by linarith [hre.2])).const_mul A
  exact (hasDerivAt_id z).fun_sub hd
 have hf_deriv_le:∀ z∈s,‖deriv f z‖ ≤ 1/10:=by
  intro z hz
  rw [(hf_deriv z hz).deriv]
  have hd2_diff:‖z53 z-z53 z284‖ ≤ 1/1000:=by
   have hmvt:=Convex.norm_image_sub_le_of_norm_deriv_le (f:=z53) (s:=s) (C:=1)
    (fun w hw=>(z94 (by linarith [(hs_re w hw).1]) (by linarith [(hs_re w hw).2])).differentiableAt)
    (fun w hw=>by
     rw [(z94 (by linarith [(hs_re w hw).1]) (by linarith [(hs_re w hw).2])).deriv]
     exact hd3_le w hw)
    (convex_closedBall z284 _)
    (Metric.mem_closedBall_self (by norm_num)) hz
   have hdist:‖z-z284‖ ≤ 1/1000:=by simpa [s,dist_eq_norm] using hz
   linarith
  have hsplit:1-A*z53 z=(1-A*z53 z284)-A*(z53 z-z53 z284):=by ring
  rw [hsplit]
  calc
   ‖(1-A*z53 z284)-A*(z53 z-z53 z284)‖
    ≤ ‖1-A*z53 z284‖+‖A*(z53 z-z53 z284)‖:=norm_sub_le _ _
   _=‖1-A*z53 z284‖+‖A‖*‖z53 z-z53 z284‖:=by rw [norm_mul]
   _ ≤ 1/100+(5/4)*(1/1000):=add_le_add hd2_zt.1
     (mul_le_mul hA_norm hd2_diff (norm_nonneg _) (by norm_num))
   _ ≤ 1/10:=by norm_num
 have hf_lip:∀ x∈s,∀ y∈s,‖f x-f y‖ ≤ (1/10:ℝ)*‖x-y‖:=by
  intro x hx y hy
  exact Convex.norm_image_sub_le_of_norm_deriv_le
   (fun w hw=>(hf_deriv w hw).differentiableAt) hf_deriv_le (convex_closedBall z284 _) hy hx
 have hf_maps:Set.MapsTo f s s:=by
  intro z hz
  have hz_mem:z∈s:=hz
  simp only [s,Metric.mem_closedBall,dist_eq_norm] at hz ⊢
  have hfz:‖f z-f z284‖ ≤ (1/10:ℝ)*‖z-z284‖:=
   hf_lip z hz_mem z284 (Metric.mem_closedBall_self (by norm_num))
  have h0:‖f z284-z284‖ ≤ 5/4*(2/100000):=by
   have:f z284-z284=-(A*dwPot z284):=by simp [f]
   rw [this,norm_neg,norm_mul]
   exact mul_le_mul hA_norm z139 (norm_nonneg _) (by norm_num)
  calc
   ‖f z-z284‖=‖(f z-f z284)+(f z284-z284)‖:=by ring_nf
   _ ≤ ‖f z-f z284‖+‖f z284-z284‖:=norm_add_le _ _
   _ ≤ (1/10)*(1/1000)+5/4*(2/100000):=by linarith [hfz,h0,hz]
   _ ≤ 1/1000:=by norm_num
 let K:NNReal:=⟨1/10,by norm_num⟩
 have hcontr:ContractingWith K (hf_maps.restrict f s s):=by
  refine ⟨?_,?_⟩
  ·
   change (1/10:ℝ)< 1;norm_num
  ·
   refine LipschitzWith.of_dist_le_mul fun ⟨x,hx⟩ ⟨y,hy⟩=>?_
   rw [Subtype.dist_eq,Subtype.dist_eq,dist_eq_norm,dist_eq_norm]
   exact hf_lip x hx y hy
 obtain ⟨z₀,hz₀_mem,hz₀_fix,_,_⟩:=ContractingWith.exists_fixedPoint'
  (Metric.isClosed_closedBall.isComplete) hf_maps hcontr (Metric.mem_closedBall_self (by norm_num))
  (edist_ne_top _ _)
 have hz₀_dist:‖z₀-z284‖ ≤ 1/1000:=by simpa [s,dist_eq_norm] using hz₀_mem
 have hA_ne:A≠0:=by
  intro h;have:=congr_arg Complex.re h
  simp only [A,Complex.add_re,Complex.div_ofNat_re,Complex.re_ofNat,Complex.mul_re,
   Complex.I_re,mul_zero,Complex.div_ofNat_im,Complex.im_ofNat,Complex.I_im,mul_one,
   sub_self,add_zero,Complex.zero_re] at this
  norm_num at this
 have hdw0:dwPot z₀=0:=by
  have hfix:z₀-A*dwPot z₀=z₀:=hz₀_fix
  have hmul0:A*dwPot z₀=0:=by linear_combination -hfix
  exact (mul_eq_zero.mp hmul0).resolve_left hA_ne
 have hd2_diff0:‖z53 z₀-z53 z284‖ ≤ 1/1000:=by
  have hmvt:=Convex.norm_image_sub_le_of_norm_deriv_le (f:=z53) (s:=s) (C:=1)
   (fun w hw=>(z94 (by linarith [(hs_re w hw).1]) (by linarith [(hs_re w hw).2])).differentiableAt)
   (fun w hw=>by
    rw [(z94 (by linarith [(hs_re w hw).1]) (by linarith [(hs_re w hw).2])).deriv]
    exact hd3_le w hw)
   (convex_closedBall z284 _) (Metric.mem_closedBall_self (by norm_num)) hz₀_mem
  linarith
 have hd2_re0:(1/2:ℝ) ≤ (z53 z₀).re:=by
  have hre:=(Complex.abs_re_le_norm (z53 z₀-z53 z284)).trans hd2_diff0
  simp only [Complex.sub_re] at hre
  linarith [abs_le.mp hre,hd2_zt.2.1]
 have hd2_norm0:‖z53 z₀‖ ≤ 1:=by
  calc
   ‖z53 z₀‖=‖z53 z284+(z53 z₀-z53 z284)‖:=by ring_nf
   _ ≤ ‖z53 z284‖+‖z53 z₀-z53 z284‖:=norm_add_le _ _
   _ ≤ 9/10+1/1000:=add_le_add hd2_zt.2.2 hd2_diff0
   _ ≤ 1:=by norm_num
 have hdw_on_s:∀ z∈s,‖dwPot z‖ ≤ 2/1000:=by
  intro z hz
  have hd2_on_s:∀ w∈s,‖z53 w‖ ≤ 1:=by
   intro w hw
   have hmvt:=Convex.norm_image_sub_le_of_norm_deriv_le (f:=z53) (s:=s) (C:=1)
    (fun u hu=>(z94 (by linarith [(hs_re u hu).1]) (by linarith [(hs_re u hu).2])).differentiableAt)
    (fun u hu=>by
     rw [(z94 (by linarith [(hs_re u hu).1]) (by linarith [(hs_re u hu).2])).deriv]
     exact hd3_le u hu)
    (convex_closedBall z284 _) (Metric.mem_closedBall_self (by norm_num)) hw
   have hw_d:‖w-z284‖ ≤ 1/1000:=by simpa [s,dist_eq_norm] using hw
   calc
    ‖z53 w‖=‖z53 z284+(z53 w-z53 z284)‖:=by ring_nf
    _ ≤ ‖z53 z284‖+‖z53 w-z53 z284‖:=norm_add_le _ _
    _ ≤ 9/10+1/1000:=by linarith [hd2_zt.2.2]
    _ ≤ 1:=by norm_num
  have hmvt:=Convex.norm_image_sub_le_of_norm_deriv_le (f:=dwPot) (s:=s) (C:=1)
   (fun w hw=>(z95 (by linarith [(hs_re w hw).1]) (by linarith [(hs_re w hw).2])).differentiableAt)
   (fun w hw=>by
    rw [(z95 (by linarith [(hs_re w hw).1]) (by linarith [(hs_re w hw).2])).deriv]
    exact hd2_on_s w hw)
   (convex_closedBall z284 _) (Metric.mem_closedBall_self (by norm_num)) hz
  have hz_d:‖z-z284‖ ≤ 1/1000:=by simpa [s,dist_eq_norm] using hz
  calc
   ‖dwPot z‖=‖dwPot z284+(dwPot z-dwPot z284)‖:=by ring_nf
   _ ≤ ‖dwPot z284‖+‖dwPot z-dwPot z284‖:=norm_add_le _ _
   _ ≤ 2/100000+1/1000:=by linarith [z139]
   _ ≤ 2/1000:=by norm_num
 have hw_diff:‖wPot z₀-(wPot z284-z284*dwPot z284)‖ ≤ 1/1000:=by
  have hmvt:=Convex.norm_image_sub_le_of_norm_deriv_le (f:=wPot) (s:=s) (C:=2/1000)
   (fun w hw=>(z100 (by linarith [(hs_re w hw).1]) (by linarith [(hs_re w hw).2])).differentiableAt)
   (fun w hw=>by
    rw [(z100 (by linarith [(hs_re w hw).1]) (by linarith [(hs_re w hw).2])).deriv]
    exact hdw_on_s w hw)
   (convex_closedBall z284 _) (Metric.mem_closedBall_self (by norm_num)) hz₀_mem
  have hzt_norm:‖z284‖ ≤ 25:=by
   have hsq:‖z284‖^2 ≤ 25^2:=by
    rw [Complex.sq_norm,Complex.normSq_apply]
    unfold z284
    simp only [Complex.sub_re,Complex.div_ofNat_re,Complex.re_ofNat,Complex.mul_re,
     Complex.I_re,mul_zero,Complex.div_ofNat_im,Complex.im_ofNat,Complex.I_im,mul_one,
     sub_self,sub_zero,Complex.sub_im,zero_sub,Complex.mul_im]
    norm_num
   nlinarith [norm_nonneg z284]
  calc
   ‖wPot z₀-(wPot z284-z284*dwPot z284)‖
    = ‖(wPot z₀-wPot z284)+z284*dwPot z284‖:=by ring_nf
   _ ≤ ‖wPot z₀-wPot z284‖+‖z284*dwPot z284‖:=norm_add_le _ _
   _=‖wPot z₀-wPot z284‖+‖z284‖*‖dwPot z284‖:=by rw [norm_mul]
   _ ≤ (2/1000)*(1/1000)+25*(2/100000):=by
     have:=mul_le_mul hzt_norm z139 (norm_nonneg _) (by norm_num)
     nlinarith [hmvt,hz₀_dist]
   _ ≤ 1/1000:=by norm_num
 set W:=wPot z284-z284*dwPot z284
 have hW_exp:Complex.exp W=toC wNumG/toC wDenG:=z76
 have hW_den_pos:(0:ℝ)< Complex.normSq (toC wDenG):=by
  rw [z134];exact_mod_cast z252.2.1.2
 have hW_den_ne:toC wDenG≠0:=Complex.normSq_pos.mp hW_den_pos
 have hW_re:W.re ≤ -227.5:=by
  have hnormW:Real.exp W.re=‖toC wNumG‖ / ‖toC wDenG‖:=by
   rw [← Complex.norm_exp,hW_exp,norm_div]
  have hW_lt:‖toC wNumG‖ / ‖toC wDenG‖ < 1/(68*(10:ℝ)^97):=by
   rw [div_lt_div_iff₀ (norm_pos_iff.mpr hW_den_ne) (by positivity),one_mul]
   have hsq:‖toC wNumG‖^2*(68*(10:ℝ)^97)^2 < ‖toC wDenG‖^2:=by
    rw [Complex.sq_norm,Complex.sq_norm,z134,z134]
    exact_mod_cast z252.2.1.1
   nlinarith [norm_nonneg (toC wNumG),norm_nonneg (toC wDenG)]
  have hexp_lt:Real.exp 455< (68*(10:ℝ)^97)^2:=by
   have he:Real.exp 1< (2718281829:ℝ)/(10:ℝ)^9:=by
    have:=Real.exp_one_lt_d9;linarith
   have hpow:(Real.exp 1)^455< ((2718281829:ℝ)/(10:ℝ)^9)^455:=
    pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
   rw [← Real.exp_nat_mul,mul_one] at hpow
   exact z73_exponential_comparison (Real.exp 455) 2718281829 10 68 455 9 97 2
      (by decide) z252.2.2.1 hpow
  have hexp_227:Real.exp 227.5< 68*(10:ℝ)^97:=by
   have hsq:(Real.exp 227.5)^2=Real.exp 455:=by
    rw [sq,← Real.exp_add];norm_num
   nlinarith [Real.exp_pos 227.5,hexp_lt]
  have hlt_exp:Real.exp W.re< Real.exp (-227.5):=by
   rw [hnormW,Real.exp_neg,← one_div]
   exact hW_lt.trans (one_div_lt_one_div_of_lt (Real.exp_pos _) hexp_227)
  exact (Real.exp_lt_exp.mp hlt_exp).le
 have hW_sin:(3/10:ℝ) ≤ |Real.sin W.im|:=by
  have hsin_eq:Real.sin W.im=(Complex.exp W).im / ‖Complex.exp W‖:=by
   rw [Complex.exp_im,Complex.norm_exp,mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  rw [hsin_eq,hW_exp,abs_div,abs_norm]
  have hnum_ne:toC wNumG≠0:=by
   intro h0
   have hexp0:Complex.exp W=0:=by rw [hW_exp,h0,zero_div]
   exact Complex.exp_ne_zero W hexp0
  have him_div:(toC wNumG/toC wDenG).im =
    ((gMul wNumG (wDenG.1,-wDenG.2)).2:ℝ)/Complex.normSq (toC wDenG):=by
   rw [Complex.div_im]
   unfold gMul toC
   simp only [Complex.add_re,Complex.intCast_re,Complex.mul_re,Complex.I_re,mul_zero,
    Complex.intCast_im,Complex.I_im,mul_one,sub_self,add_zero,Complex.add_im,zero_add,
    Complex.mul_im]
   push_cast;ring
  rw [him_div,abs_div,abs_of_pos hW_den_pos,norm_div]
  have hsq_pos:0 < ‖toC wNumG‖*‖toC wDenG‖:=
   mul_pos (norm_pos_iff.mpr hnum_ne) (norm_pos_iff.mpr hW_den_ne)
  have hsimp:|((gMul wNumG (wDenG.1,-wDenG.2)).2:ℝ)| / Complex.normSq (toC wDenG) /
    (‖toC wNumG‖ / ‖toC wDenG‖) =
    |((gMul wNumG (wDenG.1,-wDenG.2)).2:ℝ)| / (‖toC wNumG‖*‖toC wDenG‖):=by
   rw [← Complex.sq_norm]
   field_simp [(norm_pos_iff.mpr hnum_ne).ne',(norm_pos_iff.mpr hW_den_ne).ne']
  rw [hsimp,le_div_iff₀ hsq_pos]
  have hsq:9*(‖toC wNumG‖^2*‖toC wDenG‖^2) <
    ((gMul wNumG (wDenG.1,-wDenG.2)).2:ℝ)^2*100:=by
   rw [Complex.sq_norm,Complex.sq_norm,z134,z134]
   have h6:(9:ℝ)*(z87 wNumG:ℝ)*(z87 wDenG:ℝ) <
     ((gMul wNumG (wDenG.1,-wDenG.2)).2:ℝ)^2*100:=by
    exact_mod_cast z252.2.2.2
   linarith
  have habs_sq:|((gMul wNumG (wDenG.1,-wDenG.2)).2:ℝ)|^2 =
    ((gMul wNumG (wDenG.1,-wDenG.2)).2:ℝ)^2:=sq_abs _
  nlinarith [abs_nonneg ((gMul wNumG (wDenG.1,-wDenG.2)).2:ℝ),hsq_pos]
 have hw0_re:(wPot z₀).re ≤ -227.4:=by
  have h:=(Complex.abs_re_le_norm (wPot z₀-W)).trans hw_diff
  simp only [Complex.sub_re] at h
  linarith [abs_le.mp h,hW_re]
 have hw0_sin:(1/4:ℝ) ≤ |Real.sin (wPot z₀).im|:=by
  have him:=(Complex.abs_im_le_norm (wPot z₀-W)).trans hw_diff
  simp only [Complex.sub_im] at him
  have hlip:|Real.sin (wPot z₀).im-Real.sin W.im| ≤ |(wPot z₀).im-W.im|:=by
   simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (wPot z₀).im W.im
  have htri:=abs_sub_abs_le_abs_sub (Real.sin W.im) (Real.sin (wPot z₀).im)
  rw [abs_sub_comm] at htri
  linarith
 exact ⟨z₀,hz₀_dist,hdw0,hw0_re,hw0_sin,hd2_re0,hd2_norm0⟩
lemma z247 {x y:ℝ} (hx1:(234/10:ℝ) ≤ x) (hx2:x ≤ (236/10:ℝ))
  (hy1:-37 ≤ y) (hy2:y ≤ 0) :
  (1/140:ℝ) ≤ (z53 ((x:ℂ)+(y:ℂ)*I)).re:=by
 have hinv_re:∀ (a:ℝ),(1/((a:ℂ)+(y:ℂ)*I)).re=a/(a^2+y^2):=by
  intro a
  rw [one_div,Complex.inv_re,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,mul_zero,
   Complex.ofReal_im,Complex.I_im,mul_one,sub_self,add_zero,Complex.add_im,zero_add,
   Complex.mul_im]
  ring
 have hpair_pos:∀ (a b:ℝ),0< a→ a< b→ 37^2 ≤ a*b →
   0 ≤ (1/((a:ℂ)+(y:ℂ)*I)-1/((b:ℂ)+(y:ℂ)*I)).re:=by
  intro a b ha hab hab_sq
  rw [Complex.sub_re,hinv_re a,hinv_re b]
  have hda:0< a^2+y^2:=by positivity
  have hdb:0< b^2+y^2:=by nlinarith
  rw [div_sub_div _ _ hda.ne' hdb.ne']
  refine div_nonneg ?_ (mul_pos hda hdb).le
  have hnum:a*(b^2+y^2)-(a^2+y^2)*b=(b-a)*(a*b-y^2):=by ring
  rw [hnum]
  exact mul_nonneg (by linarith) (by nlinarith)
 have hmain:(1/140:ℝ) ≤ ((3:ℂ)/(27-((x:ℂ)+(y:ℂ)*I))).re:=by
  have h1:(27:ℂ)-((x:ℂ)+(y:ℂ)*I)=(((27-x:ℝ):ℂ)+((-y:ℝ):ℂ)*I):=by
   push_cast;ring
  rw [h1,div_eq_mul_one_div (3:ℂ),Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,
   zero_mul,sub_zero,one_div (((27-x:ℝ):ℂ)+((-y:ℝ):ℂ)*I),
   Complex.inv_re,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,mul_zero,
   Complex.ofReal_im,Complex.I_im,mul_one,sub_self,add_zero,Complex.add_im,zero_add,
   Complex.mul_im]
  have hden_pos:0< (27-x)*(27-x)+-y*-y:=by nlinarith
  rw [← mul_div_assoc,le_div_iff₀ hden_pos]
  nlinarith
 have h64:0 ≤ ((3:ℂ)/(((x:ℂ)+(y:ℂ)*I)+64)).re:=by
  have h1:((x:ℂ)+(y:ℂ)*I)+64=(((x+64:ℝ):ℂ)+(y:ℂ)*I):=by push_cast;ring
  rw [h1,div_eq_mul_one_div (3:ℂ),Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,
   zero_mul,sub_zero,hinv_re]
  positivity
 have h037:0 ≤ ((3:ℂ)/((x:ℂ)+(y:ℂ)*I)-3/(((x:ℂ)+(y:ℂ)*I)+37)).re:=by
  have h1:(3:ℂ)/((x:ℂ)+(y:ℂ)*I)-3/(((x:ℂ)+(y:ℂ)*I)+37) =
    3*(1/((x:ℂ)+(y:ℂ)*I)-1/(((x+37:ℝ):ℂ)+(y:ℂ)*I)):=by
   push_cast;ring
  rw [h1,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero]
  have hp:=hpair_pos x (x+37) (by linarith) (by linarith) (by nlinarith)
  linarith
 have hsum:0 ≤ (∑ u∈Finset.Icc (1:ℕ) 10,
   (1/(((x:ℂ)+(y:ℂ)*I)+((1+u:ℕ):ℂ)) -
    1/(((x:ℂ)+(y:ℂ)*I)+((36-u:ℕ):ℂ)))).re:=by
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun u hu=>?_
  have hu1:=(Finset.mem_Icc.mp hu).1
  have hu10:=(Finset.mem_Icc.mp hu).2
  have h1:((x:ℂ)+(y:ℂ)*I)+((1+u:ℕ):ℂ) =
    (((x+((1+u:ℕ):ℝ):ℝ):ℂ)+(y:ℂ)*I):=by push_cast;ring
  have h2:((x:ℂ)+(y:ℂ)*I)+((36-u:ℕ):ℂ) =
    (((x+((36-u:ℕ):ℝ):ℝ):ℂ)+(y:ℂ)*I):=by push_cast;ring
  rw [h1,h2]
  have hu1r:(1:ℝ) ≤ u:=by exact_mod_cast hu1
  have hu10r:(u:ℝ) ≤ 10:=by exact_mod_cast hu10
  have h1u:((1+u:ℕ):ℝ)=1+(u:ℝ):=by push_cast;rfl
  have h36u:((36-u:ℕ):ℝ)=36-(u:ℝ):=Nat.cast_sub (by omega)
  refine hpair_pos _ _ (by linarith) (by linarith) ?_
  rw [h1u,h36u]
  nlinarith
 have hsplit:z53 ((x:ℂ)+(y:ℂ)*I) =
   3/(27-((x:ℂ)+(y:ℂ)*I))+3/(((x:ℂ)+(y:ℂ)*I)+64) +
   (3/((x:ℂ)+(y:ℂ)*I)-3/(((x:ℂ)+(y:ℂ)*I)+37)) +
   ∑ u∈Finset.Icc (1:ℕ) 10,
    (1/(((x:ℂ)+(y:ℂ)*I)+((1+u:ℕ):ℂ)) -
     1/(((x:ℂ)+(y:ℂ)*I)+((36-u:ℕ):ℂ))):=by
  unfold z53;ring
 rw [hsplit]
 simp only [Complex.add_re]
 linarith
lemma z132 {x y:ℝ} (hx1:(234/10:ℝ) ≤ x) (hx2:x ≤ (236/10:ℝ))
  (hy:y ≤ -37) :
  (1:ℝ) ≤ -(dwPot ((x:ℂ)+(y:ℂ)*I)).im:=by
 set Y:ℝ:=-y
 have hY:37 ≤ Y:=by linarith
 have harg_add:∀ a:ℝ,0< x+a →
   (Complex.log (((x:ℂ)+(y:ℂ)*I)+(a:ℂ))).im=-Real.arctan (Y/(x+a)):=by
  intro a ha
  rw [Complex.log_im,z30 (by simp;linarith)]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,mul_zero,
   Complex.ofReal_re,Complex.I_im,mul_one,zero_add,add_zero,Complex.add_re,Complex.mul_re,
   sub_self]
  rw [show y/(x+a)=-(Y/(x+a)) by simp [Y,neg_div],Real.arctan_neg]
 have harg27:(Complex.log (27-((x:ℂ)+(y:ℂ)*I))).im=Real.arctan (Y/(27-x)):=by
  rw [Complex.log_im,z30 (by simp;linarith)]
  simp only [Complex.sub_im,Complex.im_ofNat,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
   Complex.I_re,mul_zero,Complex.ofReal_re,Complex.I_im,mul_one,zero_add,zero_sub,
   Complex.sub_re,Complex.re_ofNat,Complex.add_re,Complex.mul_re,sub_self,add_zero,Y]
 have hdw_im:-(dwPot ((x:ℂ)+(y:ℂ)*I)).im =
   -Real.pi+3*Real.arctan (Y/(27-x)) +
   3*(Real.arctan (Y/x)-Real.arctan (Y/(x+37))) +
   3*Real.arctan (Y/(x+64)) +
   ∑ u∈Finset.Icc (1:ℕ) 10,
    (Real.arctan (Y/(x+((1+u:ℕ):ℝ)))-Real.arctan (Y/(x+((36-u:ℕ):ℝ)))):=by
  unfold dwPot
  simp only [Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.I_re,Complex.ofReal_im,
   Complex.I_im,Complex.ofReal_re,Complex.re_ofNat,Complex.im_ofNat,Complex.im_sum]
  have h0:(Complex.log ((x:ℂ)+(y:ℂ)*I)).im=-Real.arctan (Y/x):=by
   simpa using harg_add 0 (by linarith)
  have h64:(Complex.log (((x:ℂ)+(y:ℂ)*I)+64)).im=-Real.arctan (Y/(x+64)):=by
   simpa using harg_add 64 (by linarith)
  have h37:(Complex.log (((x:ℂ)+(y:ℂ)*I)+37)).im=-Real.arctan (Y/(x+37)):=by
   simpa using harg_add 37 (by linarith)
  have hsum:∑ u∈Finset.Icc (1:ℕ) 10,
    ((Complex.log (((x:ℂ)+(y:ℂ)*I)+((1+u:ℕ):ℂ))).im -
     (Complex.log (((x:ℂ)+(y:ℂ)*I)+((36-u:ℕ):ℂ))).im) =
    -∑ u∈Finset.Icc (1:ℕ) 10,
     (Real.arctan (Y/(x+((1+u:ℕ):ℝ)))-Real.arctan (Y/(x+((36-u:ℕ):ℝ)))):=by
   rw [← Finset.sum_neg_distrib]
   refine Finset.sum_congr rfl fun u _=>?_
   rw [show ((1+u:ℕ):ℂ)=(((1+u:ℕ):ℝ):ℂ) by push_cast;rfl,
    show ((36-u:ℕ):ℂ)=(((36-u:ℕ):ℝ):ℂ) by push_cast;rfl,
    harg_add _ (by positivity),harg_add _ (by positivity)]
   ring
  rw [h0,harg27,h64,h37,hsum];ring
 rw [hdw_im]
 have h1:(1:ℝ) ≤ -Real.pi+3*Real.arctan (Y/(27-x)):=by
  have hdiv:(10:ℝ) ≤ Y/(27-x):=by
   rw [le_div_iff₀ (by linarith)];linarith
  have hmono:=Real.arctan_mono hdiv
  have hinv:Real.arctan 10=Real.pi/2-Real.arctan (1/10):=by
   have h:=Real.arctan_inv_of_pos (by norm_num:(0:ℝ)< 10)
   linarith
  have hsmall:=(z29 (by norm_num:(0:ℝ) ≤ 1/10)).2
  have hpi3:=Real.pi_gt_three
  linarith
 have h2:0 ≤ Real.arctan (Y/x)-Real.arctan (Y/(x+37)):=by
  have hle:Y/(x+37) ≤ Y/x:=div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  linarith [Real.arctan_mono hle]
 have h3:0 ≤ Real.arctan (Y/(x+64)):=by
  rw [← Real.arctan_zero];exact Real.arctan_mono (by positivity)
 have h4:0 ≤ ∑ u∈Finset.Icc (1:ℕ) 10,
   (Real.arctan (Y/(x+((1+u:ℕ):ℝ)))-Real.arctan (Y/(x+((36-u:ℕ):ℝ)))):=by
  refine Finset.sum_nonneg fun u hu=>?_
  have hu1:=(Finset.mem_Icc.mp hu).1
  have hu10:=(Finset.mem_Icc.mp hu).2
  have hle:((1+u:ℕ):ℝ) ≤ ((36-u:ℕ):ℝ):=by exact_mod_cast (show 1+u ≤ 36-u by omega)
  have hdiv:Y/(x+((36-u:ℕ):ℝ)) ≤ Y/(x+((1+u:ℕ):ℝ)):=
   div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
  linarith [Real.arctan_mono hdiv]
 linarith
set_option maxHeartbeats 4000000 in
lemma z249 {z₀:ℂ} (hz₀_re1:(234/10:ℝ) ≤ z₀.re) (hz₀_re2:z₀.re ≤ (236/10:ℝ))
  (hz₀_im1:-4 ≤ z₀.im) (hz₀_im2:z₀.im ≤ -3) (hdw0:dwPot z₀=0)
  {y:ℝ} (hy:y ≤ 0) :
  (wPot ((z₀.re:ℂ)+(y:ℂ)*I)).re-(wPot z₀).re ≤
   if -37 ≤ y then -(y-z₀.im)^2/280 else -|y-z₀.im| / 10:=by
 let φ : ℝ→ ℝ:=fun t=>(wPot ((z₀.re:ℂ)+(t:ℂ)*I)).re
 let φ':ℝ→ ℝ:=fun t=>-(dwPot ((z₀.re:ℂ)+(t:ℂ)*I)).im
 let φ'':ℝ→ ℝ:=fun t=>-(z53 ((z₀.re:ℂ)+(t:ℂ)*I)).re
 have hφ_d:∀ t:ℝ,HasDerivAt φ (φ' t) t:=by
  intro t
  have hlin:HasDerivAt (fun u:ℝ=>(z₀.re:ℂ)+(u:ℂ)*I) I t:=by
   have h:=(Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const I
   rw [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] at h
   exact h.const_add (z₀.re:ℂ)
  have hcomp:=(z100 (z:=(z₀.re:ℂ)+(t:ℂ)*I) (by simp;linarith) (by simp;linarith)).comp t hlin
  have hre:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp
  have hval:Complex.reCLM (dwPot ((z₀.re:ℂ)+(t:ℂ)*I)*I)=φ' t:=by
   simp [φ']
  rwa [hval] at hre
 have hφ'_d:∀ t:ℝ,HasDerivAt φ' (φ'' t) t:=by
  intro t
  have hlin:HasDerivAt (fun u:ℝ=>(z₀.re:ℂ)+(u:ℂ)*I) I t:=by
   have h:=(Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const I
   rw [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] at h
   exact h.const_add (z₀.re:ℂ)
  have hcomp:=(z95 (z:=(z₀.re:ℂ)+(t:ℂ)*I) (by simp;linarith) (by simp;linarith)).comp t hlin
  have him:=(Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hcomp).neg
  have hval:-(Complex.imCLM (z53 ((z₀.re:ℂ)+(t:ℂ)*I)*I))=φ'' t:=by
   simp [φ'']
  rwa [hval] at him
 have hφ'_0:φ' z₀.im=0:=by
  have hz:(z₀.re:ℂ)+(z₀.im:ℂ)*I=z₀:=Complex.re_add_im z₀
  simp [φ',hz,hdw0]
 have hquad:∀ t:ℝ,-37 ≤ t→ t ≤ 0 →
   φ t - φ z₀.im ≤ -(t-z₀.im)^2/280:=by
  intro t ht1 ht2
  let ψ : ℝ→ ℝ:=fun u=>φ u+(u-z₀.im)^2/280
  let ψ':ℝ→ ℝ:=fun u=>φ' u+(u-z₀.im)/140
  have hψ_d:∀ u:ℝ,HasDerivAt ψ (ψ' u) u:=by
   intro u
   have h1:HasDerivAt (fun v:ℝ=>(v-z₀.im)^2/280) ((u-z₀.im)/140) u:=by
    have h:=(((hasDerivAt_id u).sub_const z₀.im).pow 2).div_const 280
    dsimp only [id] at h
    rw [show ((2:ℕ):ℝ)*(u-z₀.im)^(2-1)*1/280=(u-z₀.im)/140 by
     push_cast;ring] at h
    exact h
   exact (hφ_d u).add h1
  have hψ'_d:∀ u:ℝ,HasDerivAt ψ' (φ'' u+1/140) u:=by
   intro u
   have h1:HasDerivAt (fun v:ℝ=>(v-z₀.im)/140) (1/140) u:=by
    simpa using ((hasDerivAt_id u).sub_const z₀.im).div_const 140
   exact (hφ'_d u).add h1
  have hψ'_anti:AntitoneOn ψ' (Set.Icc (-37) 0):=by
   refine antitoneOn_of_deriv_nonpos (convex_Icc (-37) 0) ?_ ?_ ?_
   ·
    exact (fun u _=>(hψ'_d u).continuousAt.continuousWithinAt)
   ·
    intro u _;exact (hψ'_d u).differentiableAt.differentiableWithinAt
   ·
    intro u hu
    have hmem:=interior_subset hu
    rw [(hψ'_d u).deriv]
    have h:=z247 hz₀_re1 hz₀_re2 hmem.1 hmem.2
    simp only [φ''];linarith
  have hψ'_z0:ψ' z₀.im=0:=by simp [ψ',hφ'_0]
  rcases le_or_gt t z₀.im with hle | hgt
  ·
   have hmono:MonotoneOn ψ (Set.Icc t z₀.im):=by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t z₀.im) ?_ ?_ ?_
    ·
     exact fun u _=>(hψ_d u).continuousAt.continuousWithinAt
    ·
     intro u _;exact (hψ_d u).differentiableAt.differentiableWithinAt
    ·
     intro u hu
     have hmem:=interior_subset hu
     rw [(hψ_d u).deriv]
     have h1:=hψ'_anti ⟨by linarith [hmem.1],by linarith [hmem.2]⟩ ⟨by linarith,by linarith⟩ hmem.2
     linarith
   have:=hmono (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
   simp only [ψ,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,add_zero] at this
   linarith
  ·
   have hanti:AntitoneOn ψ (Set.Icc z₀.im t):=by
    refine antitoneOn_of_deriv_nonpos (convex_Icc z₀.im t) ?_ ?_ ?_
    ·
     exact fun u _=>(hψ_d u).continuousAt.continuousWithinAt
    ·
     intro u _;exact (hψ_d u).differentiableAt.differentiableWithinAt
    ·
     intro u hu
     have hmem:=interior_subset hu
     rw [(hψ_d u).deriv]
     have h1:=hψ'_anti ⟨by linarith,by linarith⟩ ⟨by linarith [hmem.1],by linarith [hmem.2]⟩ hmem.1
     linarith
   have:=hanti (Set.left_mem_Icc.mpr hgt.le) (Set.right_mem_Icc.mpr hgt.le) hgt.le
   simp only [ψ,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,add_zero] at this
   linarith
 have hz0_eq:φ z₀.im=(wPot z₀).re:=by simp [φ,Complex.re_add_im]
 change φ y-(wPot z₀).re ≤ _
 rw [← hz0_eq]
 split_ifs with hy37
 ·
  exact hquad y hy37 hy
 ·
  push Not at hy37
  have h37:=hquad (-37) le_rfl (by norm_num)
  have hlin:φ y ≤ φ (-37)+(y+37):=by
   let χ : ℝ→ ℝ:=fun u=>φ u-u
   have hχ_d:∀ u:ℝ,HasDerivAt χ (φ' u-1) u:=fun u=>(hφ_d u).sub (hasDerivAt_id u)
   have hmono:MonotoneOn χ (Set.Icc y (-37)):=by
    refine monotoneOn_of_deriv_nonneg (convex_Icc y (-37)) ?_ ?_ ?_
    ·
     exact fun u _=>(hχ_d u).continuousAt.continuousWithinAt
    ·
     intro u _;exact (hχ_d u).differentiableAt.differentiableWithinAt
    ·
     intro u hu
     have hmem:=interior_subset hu
     rw [(hχ_d u).deriv]
     have:=z132 hz₀_re1 hz₀_re2 hmem.2
     linarith
   have:=hmono (Set.left_mem_Icc.mpr hy37.le) (Set.right_mem_Icc.mpr hy37.le) hy37.le
   simp only [χ] at this;linarith
  have habs:|y-z₀.im|=z₀.im-y:=by
   rw [abs_of_neg (by linarith)];ring
  rw [habs]
  nlinarith [h37,hlin]
end Z5
end PolylogZudilin
