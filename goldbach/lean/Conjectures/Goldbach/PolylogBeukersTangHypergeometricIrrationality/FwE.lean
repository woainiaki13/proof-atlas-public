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

import Conjectures.Goldbach.PolylogBeukersTangHypergeometricIrrationality.FwD

namespace PolylogZudilin
namespace Z5
open scoped BigOperators Real Topology
open Complex Filter Finset MeasureTheory Set
lemma z27 {x y:ℝ} (hx1:(234/10:ℝ) ≤ x) (hx2:x ≤ (236/10:ℝ)) :
  |(dwPot ((x:ℂ)+(y:ℂ)*I)).re| ≤ 120:=by
 have hratio_log:∀ (a b:ℝ),3 ≤ a→ a ≤ 90→ 3 ≤ b→ b ≤ 90 →
   |Real.log ‖((a:ℂ)+(y:ℂ)*I)‖ - Real.log ‖((b:ℂ)+(y:ℂ)*I)‖| ≤ 4:=by
  intro a b ha1 ha2 hb1 hb2
  have hna:0 < ‖(a:ℂ)+(y:ℂ)*I‖:=norm_pos_iff.mpr (by
   intro h;have:=congr_arg Complex.re h;simp at this;linarith)
  have hnb:0 < ‖(b:ℂ)+(y:ℂ)*I‖:=norm_pos_iff.mpr (by
   intro h;have:=congr_arg Complex.re h;simp at this;linarith)
  rw [← Real.log_div hna.ne' hnb.ne']
  have hle:‖(a:ℂ)+(y:ℂ)*I‖ / ‖(b:ℂ)+(y:ℂ)*I‖ ≤ 30:=by
   rw [div_le_iff₀ hnb]
   have hsq:‖(a:ℂ)+(y:ℂ)*I‖^2 ≤ (30*‖(b:ℂ)+(y:ℂ)*I‖)^2:=by
    rw [mul_pow,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,mul_zero,
     Complex.ofReal_im,Complex.I_im,mul_one,sub_self,add_zero,Complex.add_im,zero_add,
     Complex.mul_im]
    nlinarith [sq_nonneg y]
   nlinarith [hna,hnb]
  have hge:(1/30:ℝ) ≤ ‖(a:ℂ)+(y:ℂ)*I‖ / ‖(b:ℂ)+(y:ℂ)*I‖:=by
   rw [div_le_div_iff₀ (by norm_num) hnb,one_mul]
   have hsq:‖(b:ℂ)+(y:ℂ)*I‖^2 ≤ (30*‖(a:ℂ)+(y:ℂ)*I‖)^2:=by
    rw [mul_pow,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,mul_zero,
     Complex.ofReal_im,Complex.I_im,mul_one,sub_self,add_zero,Complex.add_im,zero_add,
     Complex.mul_im]
    nlinarith [sq_nonneg y]
   nlinarith [hna,hnb]
  have hlog30:Real.log 30 ≤ 4:=by
   rw [Real.log_le_iff_le_exp (by norm_num)]
   have he:(2.7:ℝ) ≤ Real.exp 1:=by linarith [Real.exp_one_gt_d9]
   have h4:(2.7:ℝ)^4 ≤ Real.exp 4:=by
    have:=pow_le_pow_left₀ (by norm_num) he 4
    rwa [← Real.exp_nat_mul,mul_one] at this
   linarith [show (30:ℝ) ≤ (2.7:ℝ)^4 by norm_num]
  rw [abs_le]
  constructor
  ·
   have h1:=Real.log_le_log (by norm_num) hge
   rw [one_div,Real.log_inv] at h1;linarith
  ·
   exact (Real.log_le_log (div_pos hna hnb) hle).trans hlog30
 have h27norm:‖(27:ℂ)-((x:ℂ)+(y:ℂ)*I)‖=‖(((27-x:ℝ):ℂ)+(y:ℂ)*I)‖:=by
  have hsq:‖(27:ℂ)-((x:ℂ)+(y:ℂ)*I)‖^2=‖(((27-x:ℝ):ℂ)+(y:ℂ)*I)‖^2:=by
   rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
   simp only [Complex.sub_re,Complex.re_ofNat,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.I_re,mul_zero,Complex.ofReal_im,Complex.I_im,mul_one,sub_self,add_zero,
    Complex.sub_im,Complex.im_ofNat,Complex.add_im,Complex.mul_im,zero_add,zero_sub]
   ring
  nlinarith [norm_nonneg ((27:ℂ)-((x:ℂ)+(y:ℂ)*I)),
   norm_nonneg (((27-x:ℝ):ℂ)+(y:ℂ)*I)]
 have hre_eq:(dwPot ((x:ℂ)+(y:ℂ)*I)).re =
   3*(Real.log ‖(x:ℂ)+(y:ℂ)*I‖ - Real.log ‖(((27-x:ℝ):ℂ)+(y:ℂ)*I)‖) +
   3*(Real.log ‖(((x+64:ℝ):ℂ)+(y:ℂ)*I)‖ - Real.log ‖(((x+37:ℝ):ℂ)+(y:ℂ)*I)‖) +
   ∑ u∈Finset.Icc (1:ℕ) 10,
    (Real.log ‖(((x+((1+u:ℕ):ℝ):ℝ):ℂ)+(y:ℂ)*I)‖ -
     Real.log ‖(((x+((36-u:ℕ):ℝ):ℝ):ℂ)+(y:ℂ)*I)‖):=by
  unfold dwPot
  simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.ofReal_re,
   Complex.I_im,Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat,Complex.log_re,
   Complex.re_sum,h27norm]
  have h64:((x:ℂ)+(y:ℂ)*I)+64=(((x+64:ℝ):ℂ)+(y:ℂ)*I):=by push_cast;ring
  have h37:((x:ℂ)+(y:ℂ)*I)+37=(((x+37:ℝ):ℂ)+(y:ℂ)*I):=by push_cast;ring
  rw [h64,h37]
  have hsum:∑ u∈Finset.Icc (1:ℕ) 10,
    (Real.log ‖((x:ℂ)+(y:ℂ)*I)+((1+u:ℕ):ℂ)‖ -
     Real.log ‖((x:ℂ)+(y:ℂ)*I)+((36-u:ℕ):ℂ)‖) =
    ∑ u∈Finset.Icc (1:ℕ) 10,
     (Real.log ‖(((x+((1+u:ℕ):ℝ):ℝ):ℂ)+(y:ℂ)*I)‖ -
      Real.log ‖(((x+((36-u:ℕ):ℝ):ℝ):ℂ)+(y:ℂ)*I)‖):=by
   refine Finset.sum_congr rfl fun u _=>by
    congr 2 <;> (push_cast;ring)
  rw [hsum];ring
 rw [hre_eq]
 have h1:=hratio_log x (27-x) (by linarith) (by linarith) (by linarith) (by linarith)
 have h2:=hratio_log (x+64) (x+37) (by linarith) (by linarith) (by linarith) (by linarith)
 have h3:|∑ u∈Finset.Icc (1:ℕ) 10,
   (Real.log ‖(((x+((1+u:ℕ):ℝ):ℝ):ℂ)+(y:ℂ)*I)‖ -
    Real.log ‖(((x+((36-u:ℕ):ℝ):ℝ):ℂ)+(y:ℂ)*I)‖)| ≤ 40:=by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
   ∑ u∈Finset.Icc (1:ℕ) 10,
     |Real.log ‖(((x+((1+u:ℕ):ℝ):ℝ):ℂ)+(y:ℂ)*I)‖ -
      Real.log ‖(((x+((36-u:ℕ):ℝ):ℝ):ℂ)+(y:ℂ)*I)‖|
    ≤ ∑ _u∈Finset.Icc (1:ℕ) 10,(4:ℝ):=by
     refine Finset.sum_le_sum fun u hu=>?_
     have hu1:=(Finset.mem_Icc.mp hu).1
     have hu10:=(Finset.mem_Icc.mp hu).2
     have hu1r:(1:ℝ) ≤ u:=by exact_mod_cast hu1
     have hu10r:(u:ℝ) ≤ 10:=by exact_mod_cast hu10
     have h1u:((1+u:ℕ):ℝ)=1+(u:ℝ):=by push_cast;rfl
     have h36u:((36-u:ℕ):ℝ)=36-(u:ℝ):=Nat.cast_sub (by omega)
     exact hratio_log _ _ (by linarith) (by linarith) (by linarith) (by linarith)
   _=40:=by norm_num
 have htri1:=abs_add_le
  (3*(Real.log ‖(x:ℂ)+(y:ℂ)*I‖ - Real.log ‖(((27-x:ℝ):ℂ)+(y:ℂ)*I)‖) +
   3*(Real.log ‖(((x+64:ℝ):ℂ)+(y:ℂ)*I)‖ - Real.log ‖(((x+37:ℝ):ℂ)+(y:ℂ)*I)‖))
  (∑ u∈Finset.Icc (1:ℕ) 10,
   (Real.log ‖(((x+((1+u:ℕ):ℝ):ℝ):ℂ)+(y:ℂ)*I)‖ -
    Real.log ‖(((x+((36-u:ℕ):ℝ):ℝ):ℂ)+(y:ℂ)*I)‖))
 have htri2:=abs_add_le
  (3*(Real.log ‖(x:ℂ)+(y:ℂ)*I‖ - Real.log ‖(((27-x:ℝ):ℂ)+(y:ℂ)*I)‖))
  (3*(Real.log ‖(((x+64:ℝ):ℂ)+(y:ℂ)*I)‖ - Real.log ‖(((x+37:ℝ):ℂ)+(y:ℂ)*I)‖))
 simp only [abs_mul,abs_of_pos (by norm_num:(0:ℝ)< 3)] at htri2
 linarith
set_option maxHeartbeats 4000000 in
lemma z250 {x x₀ y:ℝ}
  (hx1:(234/10:ℝ) ≤ x) (hx2:x ≤ (236/10:ℝ))
  (hx01:(234/10:ℝ) ≤ x₀) (hx02:x₀ ≤ (236/10:ℝ)) :
  |(wPot ((x:ℂ)+(y:ℂ)*I)).re-(wPot ((x₀:ℂ)+(y:ℂ)*I)).re| ≤
   120 * |x-x₀|:=by
 let g:ℝ→ ℝ:=fun t=>(wPot ((t:ℂ)+(y:ℂ)*I)).re
 have hg_d:∀ t∈Set.Icc (234/10:ℝ) (236/10),
   HasDerivAt g (dwPot ((t:ℂ)+(y:ℂ)*I)).re t:=by
  intro t ht
  have hlin:HasDerivAt (fun u:ℝ=>(u:ℂ)+(y:ℂ)*I) 1 t:=
   (Complex.ofRealCLM.hasDerivAt (x:=t)).add_const ((y:ℂ)*I)
  have hcomp:=(z100 (z:=(t:ℂ)+(y:ℂ)*I)
   (by simp;linarith [ht.1]) (by simp;linarith [ht.2])).comp t hlin
  have hre:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp
  have hval:Complex.reCLM (dwPot ((t:ℂ)+(y:ℂ)*I)*1)=(dwPot ((t:ℂ)+(y:ℂ)*I)).re:=by
   simp
  rwa [hval] at hre
 have hmvt:=Convex.norm_image_sub_le_of_norm_deriv_le (f:=g) (s:=Set.Icc (234/10) (236/10))
  (C:=120) (fun t ht=>(hg_d t ht).differentiableAt)
  (fun t ht=>by
   rw [(hg_d t ht).deriv,Real.norm_eq_abs]
   exact z27 ht.1 ht.2)
  (convex_Icc _ _) ⟨hx01,hx02⟩ ⟨hx1,hx2⟩
 simpa [g,Real.norm_eq_abs] using hmvt
noncomputable def z180:ℂ:=
 (1/2:ℂ)*((2*Real.pi:ℝ):ℂ)^5 *
  (∏ u∈Finset.Icc (1:ℕ) 10,((Real.sqrt ((35-2*u:ℕ):ℝ):ℝ):ℂ)) /
  ((27:ℂ)^3)
noncomputable def z182 (ζ : ℂ):ℂ:=
 z180*(37+2*ζ) *
  Complex.exp (-(3/2:ℂ)*Complex.log ζ+(3/2:ℂ)*Complex.log (27 - ζ) +
   (3/2:ℂ)*Complex.log (ζ+64)-(3/2:ℂ)*Complex.log (ζ+37) -
   (1/2:ℂ)*∑ u∈Finset.Icc (1:ℕ) 10,
    (Complex.log (ζ+((1+u:ℕ):ℂ))+Complex.log (ζ+((36-u:ℕ):ℂ))))
noncomputable def z262 (n:ℕ) (ζ : ℂ):ℂ:=
 (∑ u∈Finset.Icc (1:ℕ) 10,z260 (((35-2*u)*n:ℕ):ℂ)) -
  6*z260 ((27*n:ℕ):ℂ) +
  3*z260 ((n:ℂ)*ζ) +
  3*z260 ((n:ℂ)*(27 - ζ)) +
  3*z260 ((n:ℂ)*(ζ+64)) -
  3*z260 ((n:ℂ)*(ζ+37)) +
  ∑ u∈Finset.Icc (1:ℕ) 10,
   (z260 ((n:ℂ)*(ζ+((1+u:ℕ):ℂ))) -
    z260 ((n:ℂ)*(ζ+((36-u:ℕ):ℂ))))
section Laplace
lemma z181:z180≠0:=by
 unfold z180
 refine div_ne_zero ?_ (pow_ne_zero 3 (by norm_num))
 refine mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 5 (Complex.ofReal_ne_zero.mpr (by positivity)))) ?_
 refine Finset.prod_ne_zero_iff.mpr fun u hu=>?_
 have hu2:=(Finset.mem_Icc.mp hu).2
 exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (by omega)))
lemma z183 {ζ : ℂ} (h0:0 < ζ.re):z182 ζ≠0:=by
 unfold z182
 refine mul_ne_zero (mul_ne_zero z181 ?_) (Complex.exp_ne_zero _)
 intro h0'
 have:=congr_arg Complex.re h0'
 simp only [Complex.add_re,Complex.re_ofNat,Complex.mul_re,Complex.im_ofNat,zero_mul,sub_zero,
  Complex.zero_re] at this
 linarith
lemma z50 {ζ : ℂ} (h0:0 < ζ.re) (h27:ζ.re< 27) :
  ContinuousAt z182 ζ:=by
 unfold z182
 have hc_log_add:∀ c:ℂ,0< (ζ+c).re →
   ContinuousAt (fun w:ℂ=>Complex.log (w+c)) ζ:=fun c hc =>
  ContinuousAt.comp (f:=fun w:ℂ=>w+c)
   (Complex.hasDerivAt_log (Or.inl hc)).continuousAt
   (continuousAt_id.add continuousAt_const)
 have hc_log_sub:ContinuousAt (fun w:ℂ=>Complex.log (27-w)) ζ:=by
  have h0:=(Complex.hasDerivAt_log (Or.inl (show (0:ℝ)< (27 - ζ).re by simp;linarith))).continuousAt
  exact h0.comp (continuousAt_const.sub continuousAt_id)
 have hc_sum:ContinuousAt (fun w:ℂ=>∑ u∈Finset.Icc (1:ℕ) 10,
   (Complex.log (w+((1+u:ℕ):ℂ))+Complex.log (w+((36-u:ℕ):ℂ)))) ζ:=
  tendsto_finsetSum _ fun u _ =>
   (hc_log_add _ (by simp;positivity)).add (hc_log_add _ (by simp;positivity))
 have hc_exp:ContinuousAt (fun w:ℂ =>
   Complex.exp (-(3/2:ℂ)*Complex.log w+(3/2:ℂ)*Complex.log (27-w) +
    (3/2:ℂ)*Complex.log (w+64)-(3/2:ℂ)*Complex.log (w+37) -
    (1/2:ℂ)*∑ u∈Finset.Icc (1:ℕ) 10,
     (Complex.log (w+((1+u:ℕ):ℂ))+Complex.log (w+((36-u:ℕ):ℂ))))) ζ:=by
  refine Complex.continuous_exp.continuousAt.comp ?_
  refine ((((continuousAt_const.mul (Complex.hasDerivAt_log (Or.inl h0)).continuousAt).add
   (continuousAt_const.mul hc_log_sub)).add
   (continuousAt_const.mul (hc_log_add 64 (by simp;linarith)))).sub
   (continuousAt_const.mul (hc_log_add 37 (by simp;linarith)))).sub
   (continuousAt_const.mul hc_sum)
 exact (continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul continuousAt_id))).mul hc_exp
lemma z142 {ζ : ℂ} (h1:(234/10:ℝ) ≤ ζ.re) (h2:ζ.re ≤ (236/10:ℝ)) :
  ‖z182 ζ‖ ≤ ‖z180‖*12:=by
 have hnorm_pos:∀ c:ℂ,0< c.re→ 0 < ‖c‖:=fun c hc =>
  norm_pos_iff.mpr (fun h=>by simp [h] at hc)
 have hnorm_ge1:∀ c:ℂ,1 ≤ c.re→ 1 ≤ ‖c‖:=fun c hc =>
  hc.trans (Complex.re_le_norm c)
 have hexp_norm:∀ (r:ℝ) (c:ℂ),‖Complex.exp ((r:ℂ)*Complex.log c)‖=Real.exp (r*Real.log ‖c‖):=by
  intro r c
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.log_re]
 have hlog_bd :
   (-(3/2:ℝ)*Real.log ‖ζ‖+(3/2:ℝ)*Real.log ‖27 - ζ‖ +
    (3/2:ℝ)*Real.log ‖ζ+64‖ - (3/2:ℝ)*Real.log ‖ζ+37‖ -
    (1/2:ℝ)*∑ u∈Finset.Icc (1:ℕ) 10,
     (Real.log ‖ζ+((1+u:ℕ):ℂ)‖+Real.log ‖ζ+((36-u:ℕ):ℂ)‖)) ≤
   Real.log 3-(1/2:ℝ)*(Real.log ‖ζ+((2:ℕ):ℂ)‖+Real.log ‖ζ+((35:ℕ):ℂ)‖):=by
  have h27_le:‖27 - ζ‖ ≤ ‖ζ‖:=by
   have hsq:‖27 - ζ‖^2 ≤ ‖ζ‖^2:=by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.re_ofNat,Complex.sub_im,Complex.im_ofNat,zero_sub]
    nlinarith [sq_nonneg ζ.im]
   nlinarith [norm_nonneg (27 - ζ),norm_nonneg ζ]
  have hlog27:Real.log ‖27 - ζ‖ ≤ Real.log ‖ζ‖:=
   Real.log_le_log (hnorm_pos _ (by simp;linarith)) h27_le
  have h64_le:‖ζ+64‖ ≤ 2*‖ζ+37‖:=by
   have hsq:‖ζ+64‖^2 ≤ (2*‖ζ+37‖)^2:=by
    rw [mul_pow,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.re_ofNat,Complex.add_im,Complex.im_ofNat,add_zero]
    nlinarith [sq_nonneg ζ.im]
   nlinarith [norm_nonneg (ζ+64),norm_nonneg (ζ+37)]
  have hlog64:(3/2:ℝ)*(Real.log ‖ζ+64‖ - Real.log ‖ζ+37‖) ≤ Real.log 3:=by
   have h1':Real.log ‖ζ+64‖ ≤ Real.log (2*‖ζ+37‖):=
    Real.log_le_log (hnorm_pos _ (by simp;linarith)) h64_le
   rw [Real.log_mul (by norm_num) (hnorm_pos _ (by simp;linarith)).ne'] at h1'
   have h32:(3/2:ℝ)*Real.log 2 ≤ Real.log 3:=by
    have h23:Real.log ((2:ℝ)^3) ≤ Real.log ((3:ℝ)^2):=
     Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow,Real.log_pow] at h23
    push_cast at h23;linarith
   linarith
  have hsum_ge:Real.log ‖ζ+((2:ℕ):ℂ)‖+Real.log ‖ζ+((35:ℕ):ℂ)‖ ≤
    ∑ u∈Finset.Icc (1:ℕ) 10,
     (Real.log ‖ζ+((1+u:ℕ):ℂ)‖+Real.log ‖ζ+((36-u:ℕ):ℂ)‖):=by
   have hmem:(1:ℕ)∈Finset.Icc (1:ℕ) 10:=by decide
   have hle:=Finset.single_le_sum (f:=fun u:ℕ =>
     Real.log ‖ζ+((1+u:ℕ):ℂ)‖+Real.log ‖ζ+((36-u:ℕ):ℂ)‖)
    (fun u _=>add_nonneg
     (Real.log_nonneg (hnorm_ge1 _ (by simp;linarith [Nat.cast_nonneg (α:=ℝ) u])))
     (Real.log_nonneg (hnorm_ge1 _ (by simp;linarith [Nat.cast_nonneg (α:=ℝ) (36-u)]))))
    hmem
   exact hle
  have hp1:-(3/2:ℝ)*Real.log ‖ζ‖+(3/2:ℝ)*Real.log ‖27 - ζ‖ ≤ 0:=by linarith
  have hp2:(3/2:ℝ)*Real.log ‖ζ+64‖ - (3/2:ℝ)*Real.log ‖ζ+37‖ ≤ Real.log 3:=by
   rw [← mul_sub];exact hlog64
  have hp3:-(1/2:ℝ)*∑ u∈Finset.Icc (1:ℕ) 10,
     (Real.log ‖ζ+((1+u:ℕ):ℂ)‖+Real.log ‖ζ+((36-u:ℕ):ℂ)‖) ≤
    -(1/2:ℝ)*(Real.log ‖ζ+((2:ℕ):ℂ)‖+Real.log ‖ζ+((35:ℕ):ℂ)‖):=
   mul_le_mul_of_nonpos_left hsum_ge (by norm_num)
  linarith
 have hlin_bd:‖37+2*ζ‖ ≤ 4*Real.sqrt (‖ζ+((2:ℕ):ℂ)‖*‖ζ+((35:ℕ):ℂ)‖):=by
  have hsq1:‖37+2*ζ‖^2 ≤ 16*‖ζ+((2:ℕ):ℂ)‖^2:=by
   rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
   simp only [Complex.add_re,Complex.re_ofNat,Complex.mul_re,Complex.im_ofNat,zero_mul,sub_zero,
    Complex.add_im,Complex.mul_im,add_zero,zero_add,Nat.cast_ofNat]
   nlinarith [sq_nonneg ζ.im]
  have hsq2:‖37+2*ζ‖^2 ≤ 16*‖ζ+((35:ℕ):ℂ)‖^2:=by
   rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
   simp only [Complex.add_re,Complex.re_ofNat,Complex.mul_re,Complex.im_ofNat,zero_mul,sub_zero,
    Complex.add_im,Complex.mul_im,add_zero,zero_add,Nat.cast_ofNat]
   nlinarith [sq_nonneg ζ.im]
  have h1':‖37+2*ζ‖ ≤ 4*‖ζ+((2:ℕ):ℂ)‖:=by nlinarith [norm_nonneg (37+2*ζ),norm_nonneg (ζ+((2:ℕ):ℂ))]
  have h2':‖37+2*ζ‖ ≤ 4*‖ζ+((35:ℕ):ℂ)‖:=by nlinarith [norm_nonneg (37+2*ζ),norm_nonneg (ζ+((35:ℕ):ℂ))]
  have hmul:‖37+2*ζ‖^2 ≤ (4*Real.sqrt (‖ζ+((2:ℕ):ℂ)‖*‖ζ+((35:ℕ):ℂ)‖))^2:=by
   rw [mul_pow,Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
   nlinarith [norm_nonneg (37+2*ζ),norm_nonneg (ζ+((2:ℕ):ℂ)),norm_nonneg (ζ+((35:ℕ):ℂ))]
  nlinarith [norm_nonneg (37+2*ζ),Real.sqrt_nonneg (‖ζ+((2:ℕ):ℂ)‖*‖ζ+((35:ℕ):ℂ)‖)]
 unfold z182
 rw [norm_mul,norm_mul,Complex.norm_exp]
 have hre_exp:(-(3/2:ℂ)*Complex.log ζ+(3/2:ℂ)*Complex.log (27 - ζ) +
    (3/2:ℂ)*Complex.log (ζ+64)-(3/2:ℂ)*Complex.log (ζ+37) -
    (1/2:ℂ)*∑ u∈Finset.Icc (1:ℕ) 10,
     (Complex.log (ζ+((1+u:ℕ):ℂ))+Complex.log (ζ+((36-u:ℕ):ℂ)))).re =
   -(3/2:ℝ)*Real.log ‖ζ‖+(3/2:ℝ)*Real.log ‖27 - ζ‖ +
    (3/2:ℝ)*Real.log ‖ζ+64‖ - (3/2:ℝ)*Real.log ‖ζ+37‖ -
    (1/2:ℝ)*∑ u∈Finset.Icc (1:ℕ) 10,
     (Real.log ‖ζ+((1+u:ℕ):ℂ)‖+Real.log ‖ζ+((36-u:ℕ):ℂ)‖):=by
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.neg_re,Complex.div_ofNat_re,
   Complex.re_ofNat,Complex.one_re,Complex.neg_im,Complex.div_ofNat_im,Complex.im_ofNat,
   Complex.one_im,zero_div,neg_zero,zero_mul,sub_zero,Complex.log_re,Complex.re_sum]
 rw [hre_exp]
 have hexp_le:Real.exp (-(3/2:ℝ)*Real.log ‖ζ‖+(3/2:ℝ)*Real.log ‖27 - ζ‖ +
    (3/2:ℝ)*Real.log ‖ζ+64‖ - (3/2:ℝ)*Real.log ‖ζ+37‖ -
    (1/2:ℝ)*∑ u∈Finset.Icc (1:ℕ) 10,
     (Real.log ‖ζ+((1+u:ℕ):ℂ)‖+Real.log ‖ζ+((36-u:ℕ):ℂ)‖)) ≤
   3/Real.sqrt (‖ζ+((2:ℕ):ℂ)‖*‖ζ+((35:ℕ):ℂ)‖):=by
  have h2p:0 < ‖ζ+((2:ℕ):ℂ)‖:=hnorm_pos _ (by simp;linarith)
  have h35p:0 < ‖ζ+((35:ℕ):ℂ)‖:=hnorm_pos _ (by simp;linarith)
  have hsq_eq:Real.exp (Real.log 3-(1/2:ℝ)*(Real.log ‖ζ+((2:ℕ):ℂ)‖+Real.log ‖ζ+((35:ℕ):ℂ)‖)) =
    3/Real.sqrt (‖ζ+((2:ℕ):ℂ)‖*‖ζ+((35:ℕ):ℂ)‖):=by
   rw [Real.exp_sub,Real.exp_log (by norm_num),← Real.log_mul h2p.ne' h35p.ne',
    mul_comm (1/2:ℝ),← Real.rpow_def_of_pos (mul_pos h2p h35p),← Real.sqrt_eq_rpow]
  rw [← hsq_eq]
  exact Real.exp_le_exp.mpr hlog_bd
 have hsq_pos:0< Real.sqrt (‖ζ+((2:ℕ):ℂ)‖*‖ζ+((35:ℕ):ℂ)‖):=
  Real.sqrt_pos.mpr (mul_pos (hnorm_pos _ (by simp;linarith)) (hnorm_pos _ (by simp;linarith)))
 have hprod_le:‖37+2*ζ‖*Real.exp (-(3/2:ℝ)*Real.log ‖ζ‖+(3/2:ℝ)*Real.log ‖27 - ζ‖ +
    (3/2:ℝ)*Real.log ‖ζ+64‖ - (3/2:ℝ)*Real.log ‖ζ+37‖ -
    (1/2:ℝ)*∑ u∈Finset.Icc (1:ℕ) 10,
     (Real.log ‖ζ+((1+u:ℕ):ℂ)‖+Real.log ‖ζ+((36-u:ℕ):ℂ)‖)) ≤ 12:=by
  calc
   ‖37+2*ζ‖*Real.exp _
    ≤ (4*Real.sqrt (‖ζ+((2:ℕ):ℂ)‖*‖ζ+((35:ℕ):ℂ)‖)) *
      (3/Real.sqrt (‖ζ+((2:ℕ):ℂ)‖*‖ζ+((35:ℕ):ℂ)‖)):=
     mul_le_mul hlin_bd hexp_le (Real.exp_pos _).le (by positivity)
   _=12:=by field_simp [hsq_pos.ne'];ring
 rw [mul_assoc]
 exact mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
lemma z145
  (hrem_le:∀ {s:ℂ},0< s.re→ 2 ≤ ‖s‖→ ‖z260 s‖ ≤ 6 / ‖s‖)
  {n:ℕ} (hn:1 ≤ n) {ζ : ℂ} (h1:(234/10:ℝ) ≤ ζ.re) (h2:ζ.re ≤ (236/10:ℝ)) :
  ‖z262 n ζ‖ ≤ 200/(n:ℝ):=by
 have hn_pos:(0:ℝ)< n:=Nat.cast_pos.mpr hn
 have hbd_c:∀ c:ℂ,3 ≤ c.re→ ‖z260 ((n:ℂ)*c)‖ ≤ 2/(n:ℝ):=by
  intro c hc
  have hre:0< ((n:ℂ)*c).re:=by
   simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
   nlinarith
  have hnorm3:3*(n:ℝ) ≤ ‖(n:ℂ)*c‖:=by
   have:=Complex.re_le_norm ((n:ℂ)*c)
   simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at this
   nlinarith
  have hnorm2:2 ≤ ‖(n:ℂ)*c‖:=by
   have:(1:ℝ) ≤ n:=by exact_mod_cast hn
   linarith
  calc
   ‖z260 ((n:ℂ)*c)‖ ≤ 6 / ‖(n:ℂ)*c‖:=hrem_le hre hnorm2
   _ ≤ 6/(3*(n:ℝ)):=div_le_div_of_nonneg_left (by norm_num) (by positivity) hnorm3
   _=2/(n:ℝ):=by ring
 have hbd_nat:∀ a:ℕ,3 ≤ a→ ‖z260 ((a*n:ℕ):ℂ)‖ ≤ 2/(n:ℝ):=by
  intro a ha
  have hcast:((a*n:ℕ):ℂ)=(n:ℂ)*(a:ℂ):=by push_cast;ring
  rw [hcast]
  exact hbd_c (a:ℂ) (by simp;exact_mod_cast ha)
 unfold z262
 have h1':‖∑ u∈Finset.Icc (1:ℕ) 10,z260 (((35-2*u)*n:ℕ):ℂ)‖ ≤ 20/(n:ℝ):=by
  refine (norm_sum_le _ _).trans ?_
  calc
   ∑ u∈Finset.Icc (1:ℕ) 10,‖z260 (((35-2*u)*n:ℕ):ℂ)‖
    ≤ ∑ _u∈Finset.Icc (1:ℕ) 10,(2/(n:ℝ)):=
     Finset.sum_le_sum fun u hu=>hbd_nat (35-2*u) (by have:=(Finset.mem_Icc.mp hu).2;omega)
   _=20/(n:ℝ):=by simp;ring
 have h2':‖(6:ℂ)*z260 ((27*n:ℕ):ℂ)‖ ≤ 12/(n:ℝ):=by
  rw [norm_mul,Complex.norm_ofNat]
  calc
   (6:ℝ)*‖z260 ((27*n:ℕ):ℂ)‖ ≤ 6*(2/(n:ℝ)):=
     mul_le_mul_of_nonneg_left (hbd_nat 27 (by omega)) (by norm_num)
   _=12/(n:ℝ):=by ring
 have h3':‖(3:ℂ)*z260 ((n:ℂ)*ζ)‖ ≤ 6/(n:ℝ):=by
  rw [norm_mul,Complex.norm_ofNat]
  calc
   (3:ℝ)*‖z260 ((n:ℂ)*ζ)‖ ≤ 3*(2/(n:ℝ)):=
     mul_le_mul_of_nonneg_left (hbd_c ζ (by linarith)) (by norm_num)
   _=6/(n:ℝ):=by ring
 have h4':‖(3:ℂ)*z260 ((n:ℂ)*(27 - ζ))‖ ≤ 6/(n:ℝ):=by
  rw [norm_mul,Complex.norm_ofNat]
  calc
   (3:ℝ)*‖z260 ((n:ℂ)*(27 - ζ))‖ ≤ 3*(2/(n:ℝ)):=
     mul_le_mul_of_nonneg_left (hbd_c (27 - ζ) (by simp;linarith)) (by norm_num)
   _=6/(n:ℝ):=by ring
 have h5':‖(3:ℂ)*z260 ((n:ℂ)*(ζ+64))‖ ≤ 6/(n:ℝ):=by
  rw [norm_mul,Complex.norm_ofNat]
  calc
   (3:ℝ)*‖z260 ((n:ℂ)*(ζ+64))‖ ≤ 3*(2/(n:ℝ)):=
     mul_le_mul_of_nonneg_left (hbd_c (ζ+64) (by simp;linarith)) (by norm_num)
   _=6/(n:ℝ):=by ring
 have h6':‖(3:ℂ)*z260 ((n:ℂ)*(ζ+37))‖ ≤ 6/(n:ℝ):=by
  rw [norm_mul,Complex.norm_ofNat]
  calc
   (3:ℝ)*‖z260 ((n:ℂ)*(ζ+37))‖ ≤ 3*(2/(n:ℝ)):=
     mul_le_mul_of_nonneg_left (hbd_c (ζ+37) (by simp;linarith)) (by norm_num)
   _=6/(n:ℝ):=by ring
 have h7':‖∑ u∈Finset.Icc (1:ℕ) 10,
   (z260 ((n:ℂ)*(ζ+((1+u:ℕ):ℂ))) -
    z260 ((n:ℂ)*(ζ+((36-u:ℕ):ℂ))))‖ ≤ 40/(n:ℝ):=by
  refine (norm_sum_le _ _).trans ?_
  calc
   ∑ u∈Finset.Icc (1:ℕ) 10,
     ‖z260 ((n:ℂ)*(ζ+((1+u:ℕ):ℂ))) -
      z260 ((n:ℂ)*(ζ+((36-u:ℕ):ℂ)))‖
    ≤ ∑ _u∈Finset.Icc (1:ℕ) 10,(4/(n:ℝ)):=by
     refine Finset.sum_le_sum fun u _=>(norm_sub_le _ _).trans ?_
     have ha:=hbd_c (ζ+((1+u:ℕ):ℂ)) (by simp;linarith [Nat.cast_nonneg (α:=ℝ) u])
     have hb:=hbd_c (ζ+((36-u:ℕ):ℂ)) (by simp;linarith [Nat.cast_nonneg (α:=ℝ) (36-u)])
     rw [show (4:ℝ)/(n:ℝ)=2/(n:ℝ)+2/(n:ℝ) by ring];linarith
   _=40/(n:ℝ):=by simp;ring
 have ht1:=norm_add_le
  ((∑ u∈Finset.Icc (1:ℕ) 10,z260 (((35-2*u)*n:ℕ):ℂ)) -
   6*z260 ((27*n:ℕ):ℂ) +
   3*z260 ((n:ℂ)*ζ) +
   3*z260 ((n:ℂ)*(27 - ζ)) +
   3*z260 ((n:ℂ)*(ζ+64)) -
   3*z260 ((n:ℂ)*(ζ+37)))
  (∑ u∈Finset.Icc (1:ℕ) 10,
   (z260 ((n:ℂ)*(ζ+((1+u:ℕ):ℂ))) -
    z260 ((n:ℂ)*(ζ+((36-u:ℕ):ℂ)))))
 have ht2:=norm_sub_le
  ((∑ u∈Finset.Icc (1:ℕ) 10,z260 (((35-2*u)*n:ℕ):ℂ)) -
   6*z260 ((27*n:ℕ):ℂ) +
   3*z260 ((n:ℂ)*ζ) +
   3*z260 ((n:ℂ)*(27 - ζ)) +
   3*z260 ((n:ℂ)*(ζ+64)))
  (3*z260 ((n:ℂ)*(ζ+37)))
 have ht3:=norm_add_le
  ((∑ u∈Finset.Icc (1:ℕ) 10,z260 (((35-2*u)*n:ℕ):ℂ)) -
   6*z260 ((27*n:ℕ):ℂ) +
   3*z260 ((n:ℂ)*ζ) +
   3*z260 ((n:ℂ)*(27 - ζ)))
  (3*z260 ((n:ℂ)*(ζ+64)))
 have ht4:=norm_add_le
  ((∑ u∈Finset.Icc (1:ℕ) 10,z260 (((35-2*u)*n:ℕ):ℂ)) -
   6*z260 ((27*n:ℕ):ℂ) +
   3*z260 ((n:ℂ)*ζ))
  (3*z260 ((n:ℂ)*(27 - ζ)))
 have ht5:=norm_add_le
  ((∑ u∈Finset.Icc (1:ℕ) 10,z260 (((35-2*u)*n:ℕ):ℂ)) -
   6*z260 ((27*n:ℕ):ℂ))
  (3*z260 ((n:ℂ)*ζ))
 have ht6:=norm_sub_le
  (∑ u∈Finset.Icc (1:ℕ) 10,z260 (((35-2*u)*n:ℕ):ℂ))
  (6*z260 ((27*n:ℕ):ℂ))
 have hsum:(20:ℝ)/n+12/n+6/n+6/n+6/n+6/n+40/n ≤ 200/n:=by
  have:(20:ℝ)/n+12/n+6/n+6/n+6/n+6/n+40/n=96/n:=by ring
  rw [this];exact div_le_div_of_nonneg_right (by norm_num) hn_pos.le
 linarith
lemma z75 {x:ℝ} (hx:0< x) :
  Complex.exp ((1/2:ℂ)*Complex.log (x:ℂ))=((Real.sqrt x:ℝ):ℂ):=by
 rw [← Complex.ofReal_log hx.le,show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,
  ← Complex.ofReal_mul,← Complex.ofReal_exp]
 congr 1
 rw [mul_comm,← Real.rpow_def_of_pos hx,← Real.sqrt_eq_rpow]
set_option maxHeartbeats 4000000 in
lemma z90_gamma
  (hlog_mul:∀ {a b:ℂ},0< a.re→ 0< b.re→ Complex.log (a*b)=Complex.log a+Complex.log b)
  (hstirling:∀ {s:ℂ},0< s.re→ 2 ≤ ‖s‖ →
   Complex.Gamma s=((Real.sqrt (2*Real.pi):ℝ):ℂ) *
    Complex.exp ((s-1/2)*Complex.log s-s+z260 s))
  {n : ℕ} (hn : 1 ≤ n)
  : ∀ c:ℂ,3 ≤ c.re →
   Complex.Gamma ((n:ℂ)*c)=((Real.sqrt (2*Real.pi):ℝ):ℂ) *
    Complex.exp (((n:ℂ)*c-1/2)*Complex.log (n:ℂ) +
     ((n:ℂ)*c-1/2)*Complex.log c-(n:ℂ)*c+z260 ((n:ℂ)*c)) := by
  have hn_pos:(0:ℝ)< n:=Nat.cast_pos.mpr hn
  have hn_re:0< (n:ℂ).re:=by simpa using hn_pos
  intro c hc
  have hre_c:0< c.re:=by linarith
  have hre_nc:0< ((n:ℂ)*c).re:=by
   simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
   nlinarith
  have hnorm_nc:2 ≤ ‖(n:ℂ)*c‖:=by
   have:=Complex.re_le_norm ((n:ℂ)*c)
   simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at this
   have hn1:(1:ℝ) ≤ n:=by exact_mod_cast hn
   nlinarith
  rw [hstirling hre_nc hnorm_nc,hlog_mul hn_re hre_c]
  congr 2;ring

set_option maxHeartbeats 4000000 in
lemma z90_gamma_add
  {n : ℕ}
  (hn_ne : (n : ℂ) ≠ 0)
  (hG : ∀ c:ℂ,3 ≤ c.re →
   Complex.Gamma ((n:ℂ)*c)=((Real.sqrt (2*Real.pi):ℝ):ℂ) *
    Complex.exp (((n:ℂ)*c-1/2)*Complex.log (n:ℂ) +
     ((n:ℂ)*c-1/2)*Complex.log c-(n:ℂ)*c+z260 ((n:ℂ)*c)))
  : ∀ c:ℂ,3 ≤ c.re →
   Complex.Gamma ((n:ℂ)*c+1)=((Real.sqrt (2*Real.pi):ℝ):ℂ) *
    Complex.exp (((n:ℂ)*c+1/2)*Complex.log (n:ℂ) +
     ((n:ℂ)*c+1/2)*Complex.log c-(n:ℂ)*c+z260 ((n:ℂ)*c)) := by
  intro c hc
  have hc_ne:c≠0:=by intro h;simp [h] at hc;linarith
  have hnc_ne:(n:ℂ)*c≠0:=mul_ne_zero hn_ne hc_ne
  rw [Complex.Gamma_add_one _ hnc_ne,hG c hc]
  let E :=((n:ℂ)*c-1/2)*Complex.log (n:ℂ) +
   ((n:ℂ)*c-1/2)*Complex.log c-(n:ℂ)*c+z260 ((n:ℂ)*c)
  calc
   (n:ℂ)*c*(((Real.sqrt (2*Real.pi):ℝ):ℂ)*Complex.exp E)
    = ((Real.sqrt (2*Real.pi):ℝ):ℂ) *
      (Complex.exp (Complex.log (n:ℂ))*Complex.exp (Complex.log c)*Complex.exp E):=by
     rw [Complex.exp_log hn_ne,Complex.exp_log hc_ne];ring
   _=((Real.sqrt (2*Real.pi):ℝ):ℂ) *
      Complex.exp (((n:ℂ)*c+1/2)*Complex.log (n:ℂ) +
       ((n:ℂ)*c+1/2)*Complex.log c-(n:ℂ)*c+z260 ((n:ℂ)*c)):=by
     rw [← Complex.exp_add,← Complex.exp_add]
     congr 2;dsimp only [E];ring

set_option maxHeartbeats 4000000 in
lemma z90_factorial
  (hlog_mul:∀ {a b:ℂ},0< a.re→ 0< b.re→ Complex.log (a*b)=Complex.log a+Complex.log b)
  (hfac_stirling:∀ {m:ℕ},2 ≤ m →
   (m.factorial:ℂ)=((Real.sqrt (2*Real.pi):ℝ):ℂ) *
    Complex.exp (((m:ℂ)+1/2)*Complex.log (m:ℂ)-(m:ℂ)+z260 (m:ℂ)))
  {n : ℕ} (hn : 1 ≤ n)
  : ∀ a:ℕ,3 ≤ a →
   (((a*n).factorial:ℕ):ℂ)=((Real.sqrt (2*Real.pi):ℝ):ℂ) *
    ((Real.sqrt (a:ℝ):ℝ):ℂ) *
    Complex.exp ((((a:ℂ)*(n:ℂ)+1/2)*Complex.log (n:ℂ) +
     (a:ℂ)*(n:ℂ)*Complex.log (a:ℂ)-(a:ℂ)*(n:ℂ) +
     z260 ((a*n:ℕ):ℂ))) := by
  have hn_pos:(0:ℝ)< n:=Nat.cast_pos.mpr hn
  have hn_re:0< (n:ℂ).re:=by simpa using hn_pos
  intro a ha
  have ha_pos:(0:ℝ)< a:=Nat.cast_pos.mpr (by omega)
  have ha_re:0< (a:ℂ).re:=by simpa using ha_pos
  rw [hfac_stirling (by nlinarith:2 ≤ a*n)]
  have hcast:((a*n:ℕ):ℂ)=(a:ℂ)*(n:ℂ):=by push_cast;rfl
  rw [hcast,hlog_mul ha_re hn_re,← hcast,← z75 ha_pos]
  rw [mul_assoc,← Complex.exp_add]
  congr 2;push_cast;ring

set_option maxHeartbeats 4000000 in
lemma z90_cos
  {n : ℕ}
  {ζ : ℂ}
  : ((-1:ℂ)^n)*Complex.cos ((Real.pi:ℂ)*((n:ℂ)*ζ)) =
   (1/2:ℂ)*(1+Complex.exp (-2*I*(Real.pi:ℂ)*(n:ℂ)*ζ)) *
    Complex.exp ((n:ℂ)*(I*(Real.pi:ℂ)*(ζ+1))) := by
  have hm1:(-1:ℂ)^n=Complex.exp ((n:ℂ)*(I*(Real.pi:ℂ))):=by
   rw [show (n:ℂ)*(I*(Real.pi:ℂ))=(n:ℂ)*((Real.pi:ℂ)*I) by ring,
    Complex.exp_nat_mul,Complex.exp_pi_mul_I]
  rw [hm1,Complex.cos,neg_mul]
  have hsplit:Complex.exp ((Real.pi:ℂ)*((n:ℂ)*ζ)*I) +
     Complex.exp (-((Real.pi:ℂ)*((n:ℂ)*ζ)*I)) =
    Complex.exp ((Real.pi:ℂ)*((n:ℂ)*ζ)*I) *
     (1+Complex.exp (-2*I*(Real.pi:ℂ)*(n:ℂ)*ζ)):=by
   rw [mul_add,mul_one,← Complex.exp_add]
   congr 2;ring
  rw [hsplit]
  calc
   Complex.exp ((n:ℂ)*(I*(Real.pi:ℂ))) *
     (Complex.exp ((Real.pi:ℂ)*((n:ℂ)*ζ)*I) *
      (1+Complex.exp (-2*I*(Real.pi:ℂ)*(n:ℂ)*ζ))/2)
    = (1/2:ℂ)*(1+Complex.exp (-2*I*(Real.pi:ℂ)*(n:ℂ)*ζ)) *
      (Complex.exp ((n:ℂ)*(I*(Real.pi:ℂ))) *
       Complex.exp ((Real.pi:ℂ)*((n:ℂ)*ζ)*I)):=by ring
   _=_:=by rw [← Complex.exp_add];congr 2;ring

set_option maxHeartbeats 4000000 in
lemma z90_factorial_prod
  {n : ℕ}
  (hFac : ∀ a:ℕ,3 ≤ a →
   (((a*n).factorial:ℕ):ℂ)=((Real.sqrt (2*Real.pi):ℝ):ℂ) *
    ((Real.sqrt (a:ℝ):ℝ):ℂ) *
    Complex.exp ((((a:ℂ)*(n:ℂ)+1/2)*Complex.log (n:ℂ) +
     (a:ℂ)*(n:ℂ)*Complex.log (a:ℂ)-(a:ℂ)*(n:ℂ) +
     z260 ((a*n:ℕ):ℂ))))
  : (∏ u∈Finset.Icc (1:ℕ) 10,((((35-2*u)*n).factorial:ℕ):ℂ)) =
    (((Real.sqrt (2*Real.pi):ℝ):ℂ))^10 *
     (∏ u∈Finset.Icc (1:ℕ) 10,((Real.sqrt ((35-2*u:ℕ):ℝ):ℝ):ℂ)) *
     Complex.exp (∑ u∈Finset.Icc (1:ℕ) 10,
      ((((35-2*u:ℕ):ℂ)*(n:ℂ)+1/2)*Complex.log (n:ℂ) +
       ((35-2*u:ℕ):ℂ)*(n:ℂ)*Complex.log ((35-2*u:ℕ):ℂ) -
       ((35-2*u:ℕ):ℂ)*(n:ℂ) +
       z260 (((35-2*u)*n:ℕ):ℂ))) := by
  have hcongr:(∏ u∈Finset.Icc (1:ℕ) 10,((((35-2*u)*n).factorial:ℕ):ℂ)) =
    ∏ u∈Finset.Icc (1:ℕ) 10,
     (((Real.sqrt (2*Real.pi):ℝ):ℂ)*((Real.sqrt ((35-2*u:ℕ):ℝ):ℝ):ℂ) *
      Complex.exp ((((35-2*u:ℕ):ℂ)*(n:ℂ)+1/2)*Complex.log (n:ℂ) +
       ((35-2*u:ℕ):ℂ)*(n:ℂ)*Complex.log ((35-2*u:ℕ):ℂ) -
       ((35-2*u:ℕ):ℂ)*(n:ℂ) +
       z260 (((35-2*u)*n:ℕ):ℂ))):=
   Finset.prod_congr rfl fun u hu=>hFac (35-2*u) (by have:=(Finset.mem_Icc.mp hu).2;omega)
  rw [hcongr,Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,
   ← Complex.exp_sum]
  simp

set_option maxHeartbeats 4000000 in
lemma z90_factorial_power
  {n : ℕ}
  (hFac : ∀ a:ℕ,3 ≤ a →
   (((a*n).factorial:ℕ):ℂ)=((Real.sqrt (2*Real.pi):ℝ):ℂ) *
    ((Real.sqrt (a:ℝ):ℝ):ℂ) *
    Complex.exp ((((a:ℂ)*(n:ℂ)+1/2)*Complex.log (n:ℂ) +
     (a:ℂ)*(n:ℂ)*Complex.log (a:ℂ)-(a:ℂ)*(n:ℂ) +
     z260 ((a*n:ℕ):ℂ))))
  : ((((27*n).factorial:ℕ):ℂ))^6 =
    (((Real.sqrt (2*Real.pi):ℝ):ℂ))^6*(27:ℂ)^3 *
     Complex.exp (6*((27*(n:ℂ)+1/2)*Complex.log (n:ℂ) +
      27*(n:ℂ)*Complex.log 27-27*(n:ℂ) +
      z260 ((27*n:ℕ):ℂ))) := by
  rw [hFac 27 (by omega),mul_pow,mul_pow,← Complex.exp_nat_mul]
  have hsq27:(((Real.sqrt (27:ℝ):ℝ):ℂ))^6=(27:ℂ)^3:=by
   rw [show (6:ℕ)=2*3 by norm_num,pow_mul,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
   norm_num
  simp only [Nat.cast_ofNat]
  rw [hsq27]

set_option maxHeartbeats 4000000 in
lemma z90_scale_exp
  (n : ℕ)
  : (∑ u∈Finset.Icc (1:ℕ) 10,
      ((((35-2*u:ℕ):ℂ)*(n:ℂ)+1/2)*Complex.log (n:ℂ) +
       ((35-2*u:ℕ):ℂ)*(n:ℂ)*Complex.log ((35-2*u:ℕ):ℂ) -
       ((35-2*u:ℕ):ℂ)*(n:ℂ) +
       z260 (((35-2*u)*n:ℕ):ℂ))) -
     6*((27*(n:ℂ)+1/2)*Complex.log (n:ℂ) +
      27*(n:ℂ)*Complex.log 27-27*(n:ℂ) +
      z260 ((27*n:ℕ):ℂ)) =
    (78*(n:ℂ)+2)*Complex.log (n:ℂ) +
     (n:ℂ)*(∑ u∈Finset.Icc (1:ℕ) 10,
       (((35-2*u:ℕ):ℂ)*Complex.log ((35-2*u:ℕ):ℂ)) -
      162*Complex.log 27) -
     78*(n:ℂ) +
     (∑ u∈Finset.Icc (1:ℕ) 10,z260 (((35-2*u)*n:ℕ):ℂ)) -
     6*z260 ((27*n:ℕ):ℂ) := by
  have hsum35:∑ u∈Finset.Icc (1:ℕ) 10,((35-2*u:ℕ):ℂ)=240:=by
   have:∑ u∈Finset.Icc (1:ℕ) 10,(35-2*u)=240:=by decide
   exact_mod_cast this
  have hsplit1:∑ u∈Finset.Icc (1:ℕ) 10,
    ((((35-2*u:ℕ):ℂ)*(n:ℂ)+1/2)*Complex.log (n:ℂ) +
     ((35-2*u:ℕ):ℂ)*(n:ℂ)*Complex.log ((35-2*u:ℕ):ℂ) -
     ((35-2*u:ℕ):ℂ)*(n:ℂ) +
     z260 (((35-2*u)*n:ℕ):ℂ)) =
    ((∑ u∈Finset.Icc (1:ℕ) 10,((35-2*u:ℕ):ℂ))*(n:ℂ)+5)*Complex.log (n:ℂ) +
    (n:ℂ)*(∑ u∈Finset.Icc (1:ℕ) 10,
     (((35-2*u:ℕ):ℂ)*Complex.log ((35-2*u:ℕ):ℂ))) -
    (∑ u∈Finset.Icc (1:ℕ) 10,((35-2*u:ℕ):ℂ))*(n:ℂ) +
    (∑ u∈Finset.Icc (1:ℕ) 10,z260 (((35-2*u)*n:ℕ):ℂ)):=by
   simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,Finset.mul_sum]
   have hhalf:∑ _u∈Finset.Icc (1:ℕ) 10,(1/2:ℂ)=5:=by norm_num
   have hrew:∑ u∈Finset.Icc (1:ℕ) 10,
     (n:ℂ)*(((35-2*u:ℕ):ℂ)*Complex.log ((35-2*u:ℕ):ℂ)) =
     ∑ u∈Finset.Icc (1:ℕ) 10,
      ((35-2*u:ℕ):ℂ)*(n:ℂ)*Complex.log ((35-2*u:ℕ):ℂ):=
    Finset.sum_congr rfl fun u _=>by ring
   rw [hrew,hhalf]
  rw [hsplit1,hsum35];ring

set_option maxHeartbeats 4000000 in
lemma z90_scale
  {n : ℕ}
  (hFac : ∀ a:ℕ,3 ≤ a →
   (((a*n).factorial:ℕ):ℂ)=((Real.sqrt (2*Real.pi):ℝ):ℂ) *
    ((Real.sqrt (a:ℝ):ℝ):ℂ) *
    Complex.exp ((((a:ℂ)*(n:ℂ)+1/2)*Complex.log (n:ℂ) +
     (a:ℂ)*(n:ℂ)*Complex.log (a:ℂ)-(a:ℂ)*(n:ℂ) +
     z260 ((a*n:ℕ):ℂ))))
  : ((Z4.z286 n:ℚ):ℂ) =
   ((2*Real.pi:ℝ):ℂ)^2 *
    (∏ u∈Finset.Icc (1:ℕ) 10,((Real.sqrt ((35-2*u:ℕ):ℝ):ℝ):ℂ)) /
    ((27:ℂ)^3) *
    Complex.exp ((78*(n:ℂ)+2)*Complex.log (n:ℂ) +
     (n:ℂ)*(∑ u∈Finset.Icc (1:ℕ) 10,
       (((35-2*u:ℕ):ℂ)*Complex.log ((35-2*u:ℕ):ℂ)) -
      162*Complex.log 27) -
     78*(n:ℂ) +
     (∑ u∈Finset.Icc (1:ℕ) 10,z260 (((35-2*u)*n:ℕ):ℂ)) -
     6*z260 ((27*n:ℕ):ℂ)) := by
  have hsq2pi_ne:((Real.sqrt (2*Real.pi):ℝ):ℂ)≠0:=
   Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have hsq2pi_sq:(((Real.sqrt (2*Real.pi):ℝ):ℂ))^2=((2*Real.pi:ℝ):ℂ):=by
   rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
  simp only [Z4.z286,Rat.cast_div,Rat.cast_prod,Rat.cast_pow,Rat.cast_natCast]
  have hnum_fac := z90_factorial_prod hFac
  have hden_fac := z90_factorial_power hFac
  rw [hnum_fac,hden_fac]
  have hexp_simpl := z90_scale_exp n
  have hpow4:(((Real.sqrt (2*Real.pi):ℝ):ℂ))^10/(((Real.sqrt (2*Real.pi):ℝ):ℂ))^6 =
    ((2*Real.pi:ℝ):ℂ)^2:=by
   rw [show (10:ℕ)=4+6 by norm_num,pow_add,mul_div_cancel_right₀ _ (pow_ne_zero 6 hsq2pi_ne),
    show (4:ℕ)=2*2 by norm_num,pow_mul,hsq2pi_sq]
  rw [← hexp_simpl,Complex.exp_sub]
  let En :=∑ u∈Finset.Icc (1:ℕ) 10,
   ((((35-2*u:ℕ):ℂ)*(n:ℂ)+1/2)*Complex.log (n:ℂ) +
    ((35-2*u:ℕ):ℂ)*(n:ℂ)*Complex.log ((35-2*u:ℕ):ℂ) -
    ((35-2*u:ℕ):ℂ)*(n:ℂ) +
    z260 (((35-2*u)*n:ℕ):ℂ))
  let Ed :=6*((27*(n:ℂ)+1/2)*Complex.log (n:ℂ) +
   27*(n:ℂ)*Complex.log 27-27*(n:ℂ) +
   z260 ((27*n:ℕ):ℂ))
  calc
   (((Real.sqrt (2*Real.pi):ℝ):ℂ))^10 *
     (∏ u∈Finset.Icc (1:ℕ) 10,((Real.sqrt ((35-2*u:ℕ):ℝ):ℝ):ℂ))*Complex.exp En /
     ((((Real.sqrt (2*Real.pi):ℝ):ℂ))^6*27^3*Complex.exp Ed)
    = ((((Real.sqrt (2*Real.pi):ℝ):ℂ))^10/(((Real.sqrt (2*Real.pi):ℝ):ℂ))^6) *
      (∏ u∈Finset.Icc (1:ℕ) 10,((Real.sqrt ((35-2*u:ℕ):ℝ):ℝ):ℂ))/27^3 *
      (Complex.exp En/Complex.exp Ed):=by ring
   _=_:=by rw [hpow4]

set_option maxHeartbeats 4000000 in
lemma z90_gamma_block
  {n : ℕ}
  {ζ : ℂ}
  (h1 : (234/10 : ℝ) ≤ ζ.re) (h2 : ζ.re ≤ (236/10 : ℝ))
  (hG : ∀ c:ℂ,3 ≤ c.re →
   Complex.Gamma ((n:ℂ)*c)=((Real.sqrt (2*Real.pi):ℝ):ℂ) *
    Complex.exp (((n:ℂ)*c-1/2)*Complex.log (n:ℂ) +
     ((n:ℂ)*c-1/2)*Complex.log c-(n:ℂ)*c+z260 ((n:ℂ)*c)))
  (hG1 : ∀ c:ℂ,3 ≤ c.re →
   Complex.Gamma ((n:ℂ)*c+1)=((Real.sqrt (2*Real.pi):ℝ):ℂ) *
    Complex.exp (((n:ℂ)*c+1/2)*Complex.log (n:ℂ) +
     ((n:ℂ)*c+1/2)*Complex.log c-(n:ℂ)*c+z260 ((n:ℂ)*c)))
  : Complex.Gamma ((n:ℂ)*ζ)^3*Complex.Gamma ((27*n+1:ℕ)-(n:ℂ)*ζ)^3 *
    (Complex.Gamma ((n:ℂ)*ζ+(64*n+1:ℕ)) /
     Complex.Gamma ((n:ℂ)*ζ+(37*n+1:ℕ)))^3 =
   ((2*Real.pi:ℝ):ℂ)^3 *
    Complex.exp ((162*(n:ℂ))*Complex.log (n:ℂ) +
     (n:ℂ)*(3*ζ*Complex.log ζ+3*(27 - ζ)*Complex.log (27 - ζ) +
      3*(ζ+64)*Complex.log (ζ+64)-3*(ζ+37)*Complex.log (ζ+37)) +
     (-(3/2:ℂ)*Complex.log ζ+(3/2:ℂ)*Complex.log (27 - ζ) +
      (3/2:ℂ)*Complex.log (ζ+64)-(3/2:ℂ)*Complex.log (ζ+37)) -
     162*(n:ℂ) +
     3*z260 ((n:ℂ)*ζ)+3*z260 ((n:ℂ)*(27 - ζ)) +
     3*z260 ((n:ℂ)*(ζ+64))-3*z260 ((n:ℂ)*(ζ+37))) := by
  have hsq2pi_ne:((Real.sqrt (2*Real.pi):ℝ):ℂ)≠0:=
   Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have hsq2pi_sq:(((Real.sqrt (2*Real.pi):ℝ):ℂ))^2=((2*Real.pi:ℝ):ℂ):=by
   rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
  rw [show (((27*n+1:ℕ):ℂ)-(n:ℂ)*ζ)=(n:ℂ)*(27 - ζ)+1 by push_cast;ring,
   show ((n:ℂ)*ζ+((64*n+1:ℕ):ℂ))=(n:ℂ)*(ζ+64)+1 by push_cast;ring,
   show ((n:ℂ)*ζ+((37*n+1:ℕ):ℂ))=(n:ℂ)*(ζ+37)+1 by push_cast;ring]
  rw [hG ζ (by linarith),hG1 (27 - ζ) (by simp;linarith),
   hG1 (ζ+64) (by simp;linarith),hG1 (ζ+37) (by simp;linarith)]
  rw [mul_div_mul_left _ _ hsq2pi_ne,← Complex.exp_sub,mul_pow,mul_pow,
   ← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_nat_mul]
  have hpow6:(((Real.sqrt (2*Real.pi):ℝ):ℂ))^3*(((Real.sqrt (2*Real.pi):ℝ):ℂ))^3 =
    ((2*Real.pi:ℝ):ℂ)^3:=by
   rw [← pow_add,show (3+3:ℕ)=2*3 by norm_num,pow_mul,hsq2pi_sq]
  let E1 :=(3:ℕ)*(((n:ℂ)*ζ - 1/2)*Complex.log (n:ℂ) +
   ((n:ℂ)*ζ - 1/2)*Complex.log ζ - (n:ℂ)*ζ+z260 ((n:ℂ)*ζ))
  let E2 :=(3:ℕ)*(((n:ℂ)*(27 - ζ)+1/2)*Complex.log (n:ℂ) +
   ((n:ℂ)*(27 - ζ)+1/2)*Complex.log (27 - ζ)-(n:ℂ)*(27 - ζ) +
   z260 ((n:ℂ)*(27 - ζ)))
  let E3 :=(3:ℕ)*((((n:ℂ)*(ζ+64)+1/2)*Complex.log (n:ℂ) +
   ((n:ℂ)*(ζ+64)+1/2)*Complex.log (ζ+64)-(n:ℂ)*(ζ+64) +
   z260 ((n:ℂ)*(ζ+64))) -
   (((n:ℂ)*(ζ+37)+1/2)*Complex.log (n:ℂ) +
    ((n:ℂ)*(ζ+37)+1/2)*Complex.log (ζ+37)-(n:ℂ)*(ζ+37) +
    z260 ((n:ℂ)*(ζ+37))))
  calc
   (((Real.sqrt (2*Real.pi):ℝ):ℂ))^3*Complex.exp E1 *
      ((((Real.sqrt (2*Real.pi):ℝ):ℂ))^3*Complex.exp E2)*Complex.exp E3
    = ((((Real.sqrt (2*Real.pi):ℝ):ℂ))^3*(((Real.sqrt (2*Real.pi):ℝ):ℂ))^3) *
      (Complex.exp E1*Complex.exp E2*Complex.exp E3):=by ring
   _=((2*Real.pi:ℝ):ℂ)^3*Complex.exp _:=by
     rw [hpow6,← Complex.exp_add,← Complex.exp_add]
     congr 2;dsimp only [E1,E2,E3];push_cast;ring

set_option maxHeartbeats 4000000 in
lemma z90_gamma_product_exp
  {n : ℕ}
  {ζ : ℂ}
  (h1 : (234/10 : ℝ) ≤ ζ.re)
  (hG : ∀ c:ℂ,3 ≤ c.re →
   Complex.Gamma ((n:ℂ)*c)=((Real.sqrt (2*Real.pi):ℝ):ℂ) *
    Complex.exp (((n:ℂ)*c-1/2)*Complex.log (n:ℂ) +
     ((n:ℂ)*c-1/2)*Complex.log c-(n:ℂ)*c+z260 ((n:ℂ)*c)))
  (hG1 : ∀ c:ℂ,3 ≤ c.re →
   Complex.Gamma ((n:ℂ)*c+1)=((Real.sqrt (2*Real.pi):ℝ):ℂ) *
    Complex.exp (((n:ℂ)*c+1/2)*Complex.log (n:ℂ) +
     ((n:ℂ)*c+1/2)*Complex.log c-(n:ℂ)*c+z260 ((n:ℂ)*c)))
  : (∏ u∈Finset.Icc (1:ℕ) 10,
    (Complex.Gamma ((n:ℂ)*ζ+((1+u)*n:ℕ)) /
     Complex.Gamma ((n:ℂ)*ζ+((36-u)*n+1:ℕ)))) =
    ∏ u∈Finset.Icc (1:ℕ) 10,
     Complex.exp (((-((35-2*u:ℕ):ℂ)*(n:ℂ)-1)*Complex.log (n:ℂ)) +
      (n:ℂ)*((ζ+((1+u:ℕ):ℂ))*Complex.log (ζ+((1+u:ℕ):ℂ)) -
       (ζ+((36-u:ℕ):ℂ))*Complex.log (ζ+((36-u:ℕ):ℂ))) -
      (1/2:ℂ)*(Complex.log (ζ+((1+u:ℕ):ℂ))+Complex.log (ζ+((36-u:ℕ):ℂ))) +
      ((35-2*u:ℕ):ℂ)*(n:ℂ) +
      (z260 ((n:ℂ)*(ζ+((1+u:ℕ):ℂ))) -
       z260 ((n:ℂ)*(ζ+((36-u:ℕ):ℂ))))) := by
  have hsq2pi_ne:((Real.sqrt (2*Real.pi):ℝ):ℂ)≠0:=
   Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  refine Finset.prod_congr rfl fun u hu=>?_
  have hu10:=(Finset.mem_Icc.mp hu).2
  rw [show ((n:ℂ)*ζ+(((1+u)*n:ℕ):ℂ))=(n:ℂ)*(ζ+((1+u:ℕ):ℂ)) by push_cast;ring,
   show ((n:ℂ)*ζ+(((36-u)*n+1:ℕ):ℂ))=(n:ℂ)*(ζ+((36-u:ℕ):ℂ))+1 by push_cast;ring]
  rw [hG _ (by simp;linarith [Nat.cast_nonneg (α:=ℝ) u]),
   hG1 _ (by simp;linarith [Nat.cast_nonneg (α:=ℝ) (36-u)]),
   mul_div_mul_left _ _ hsq2pi_ne,← Complex.exp_sub]
  congr 1
  have hdiff:((36-u:ℕ):ℂ)-((1+u:ℕ):ℂ)=((35-2*u:ℕ):ℂ):=by
   have hnat:(36-u)=(1+u)+(35-2*u):=by omega
   have hc:((36-u:ℕ):ℂ)=((1+u:ℕ):ℂ)+((35-2*u:ℕ):ℂ):=by exact_mod_cast hnat
   linear_combination hc
  linear_combination ((n:ℂ)-(n:ℂ)*Complex.log (n:ℂ))*hdiff

set_option maxHeartbeats 4000000 in
lemma z90_gamma_product
  {n : ℕ}
  {ζ : ℂ}
  (h1 : (234/10 : ℝ) ≤ ζ.re)
  (hG : ∀ c:ℂ,3 ≤ c.re →
   Complex.Gamma ((n:ℂ)*c)=((Real.sqrt (2*Real.pi):ℝ):ℂ) *
    Complex.exp (((n:ℂ)*c-1/2)*Complex.log (n:ℂ) +
     ((n:ℂ)*c-1/2)*Complex.log c-(n:ℂ)*c+z260 ((n:ℂ)*c)))
  (hG1 : ∀ c:ℂ,3 ≤ c.re →
   Complex.Gamma ((n:ℂ)*c+1)=((Real.sqrt (2*Real.pi):ℝ):ℂ) *
    Complex.exp (((n:ℂ)*c+1/2)*Complex.log (n:ℂ) +
     ((n:ℂ)*c+1/2)*Complex.log c-(n:ℂ)*c+z260 ((n:ℂ)*c)))
  : (∏ u∈Finset.Icc (1:ℕ) 10,
    (Complex.Gamma ((n:ℂ)*ζ+((1+u)*n:ℕ)) /
     Complex.Gamma ((n:ℂ)*ζ+((36-u)*n+1:ℕ)))) =
   Complex.exp ((-240*(n:ℂ)-10)*Complex.log (n:ℂ) +
    (n:ℂ)*(∑ u∈Finset.Icc (1:ℕ) 10,
     ((ζ+((1+u:ℕ):ℂ))*Complex.log (ζ+((1+u:ℕ):ℂ)) -
      (ζ+((36-u:ℕ):ℂ))*Complex.log (ζ+((36-u:ℕ):ℂ)))) -
    (1/2:ℂ)*(∑ u∈Finset.Icc (1:ℕ) 10,
     (Complex.log (ζ+((1+u:ℕ):ℂ))+Complex.log (ζ+((36-u:ℕ):ℂ)))) +
    240*(n:ℂ) +
    ∑ u∈Finset.Icc (1:ℕ) 10,
     (z260 ((n:ℂ)*(ζ+((1+u:ℕ):ℂ))) -
      z260 ((n:ℂ)*(ζ+((36-u:ℕ):ℂ))))) := by
  rw [z90_gamma_product_exp h1 hG hG1,← Complex.exp_sum]
  congr 1
  have hsum35:∑ u∈Finset.Icc (1:ℕ) 10,((35-2*u:ℕ):ℂ)=240:=by
   have:∑ u∈Finset.Icc (1:ℕ) 10,(35-2*u)=240:=by decide
   exact_mod_cast this
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,
   Finset.sum_neg_distrib]
  have h10:∑ _u∈Finset.Icc (1:ℕ) 10,(1:ℂ)=10:=by norm_num
  rw [hsum35,h10]

lemma z90_group_factors (n z P T D A1 A2 A3 A4 B1 B2 B3 : ℂ)
    (h : A1 + A2 + A3 + A4 = B1 + B2 + B3) :
    (1/2 : ℂ) * P * Complex.exp A1 * (T^2 * D / 27^3 * Complex.exp A2) *
      (n * (37 + 2*z)) * (T^3 * Complex.exp A3) * Complex.exp A4 =
    n * Complex.exp B1 * ((1/2 : ℂ) * T^5 * D / 27^3 * (37 + 2*z) * Complex.exp B2) *
      P * Complex.exp B3 := by
  calc
    _ = n * ((1/2 : ℂ) * T^5 * D / 27^3 * (37 + 2*z)) * P *
        Complex.exp (A1 + A2 + A3 + A4) := by
      simp only [Complex.exp_add]
      ring
    _ = _ := by
      rw [h]
      simp only [Complex.exp_add]
      ring

lemma z90_exponent_arithmetic (n L phase x f a b c d e g h i F G P Q R S w v V : ℂ) :
    n*phase + ((78*n+2)*L + n*(x-f) - 78*n + F - G) +
      (162*n*L + n*(a+b+c-d) + (e+g+h-i) - 162*n + P+Q+R-S) +
      ((-240*n-10)*L + n*w - v + 240*n + V) =
    -8*L + (e+g+h-i-v) + (n*(phase+x-f+a+b+c-d+w) + (F-G+P+Q+R-S+V)) := by
  ring

set_option maxHeartbeats 4000000 in
lemma z90_assemble
  {n : ℕ} (hn : 1 ≤ n)
  {ζ : ℂ}
  (hcos : ((-1:ℂ)^n)*Complex.cos ((Real.pi:ℂ)*((n:ℂ)*ζ)) =
   (1/2:ℂ)*(1+Complex.exp (-2*I*(Real.pi:ℂ)*(n:ℂ)*ζ)) *
    Complex.exp ((n:ℂ)*(I*(Real.pi:ℂ)*(ζ+1))))
  (hscale : ((Z4.z286 n:ℚ):ℂ) =
   ((2*Real.pi:ℝ):ℂ)^2 *
    (∏ u∈Finset.Icc (1:ℕ) 10,((Real.sqrt ((35-2*u:ℕ):ℝ):ℝ):ℂ)) /
    ((27:ℂ)^3) *
    Complex.exp ((78*(n:ℂ)+2)*Complex.log (n:ℂ) +
     (n:ℂ)*(∑ u∈Finset.Icc (1:ℕ) 10,
       (((35-2*u:ℕ):ℂ)*Complex.log ((35-2*u:ℕ):ℂ)) -
      162*Complex.log 27) -
     78*(n:ℂ) +
     (∑ u∈Finset.Icc (1:ℕ) 10,z260 (((35-2*u)*n:ℕ):ℂ)) -
     6*z260 ((27*n:ℕ):ℂ)))
  (hG_part1 : Complex.Gamma ((n:ℂ)*ζ)^3*Complex.Gamma ((27*n+1:ℕ)-(n:ℂ)*ζ)^3 *
    (Complex.Gamma ((n:ℂ)*ζ+(64*n+1:ℕ)) /
     Complex.Gamma ((n:ℂ)*ζ+(37*n+1:ℕ)))^3 =
   ((2*Real.pi:ℝ):ℂ)^3 *
    Complex.exp ((162*(n:ℂ))*Complex.log (n:ℂ) +
     (n:ℂ)*(3*ζ*Complex.log ζ+3*(27 - ζ)*Complex.log (27 - ζ) +
      3*(ζ+64)*Complex.log (ζ+64)-3*(ζ+37)*Complex.log (ζ+37)) +
     (-(3/2:ℂ)*Complex.log ζ+(3/2:ℂ)*Complex.log (27 - ζ) +
      (3/2:ℂ)*Complex.log (ζ+64)-(3/2:ℂ)*Complex.log (ζ+37)) -
     162*(n:ℂ) +
     3*z260 ((n:ℂ)*ζ)+3*z260 ((n:ℂ)*(27 - ζ)) +
     3*z260 ((n:ℂ)*(ζ+64))-3*z260 ((n:ℂ)*(ζ+37))))
  (hG_part2 : (∏ u∈Finset.Icc (1:ℕ) 10,
    (Complex.Gamma ((n:ℂ)*ζ+((1+u)*n:ℕ)) /
     Complex.Gamma ((n:ℂ)*ζ+((36-u)*n+1:ℕ)))) =
   Complex.exp ((-240*(n:ℂ)-10)*Complex.log (n:ℂ) +
    (n:ℂ)*(∑ u∈Finset.Icc (1:ℕ) 10,
     ((ζ+((1+u:ℕ):ℂ))*Complex.log (ζ+((1+u:ℕ):ℂ)) -
      (ζ+((36-u:ℕ):ℂ))*Complex.log (ζ+((36-u:ℕ):ℂ)))) -
    (1/2:ℂ)*(∑ u∈Finset.Icc (1:ℕ) 10,
     (Complex.log (ζ+((1+u:ℕ):ℂ))+Complex.log (ζ+((36-u:ℕ):ℂ)))) +
    240*(n:ℂ) +
    ∑ u∈Finset.Icc (1:ℕ) 10,
     (z260 ((n:ℂ)*(ζ+((1+u:ℕ):ℂ))) -
      z260 ((n:ℂ)*(ζ+((36-u:ℕ):ℂ))))))
  :
  Z4.z88 n ((n:ℂ)*ζ) =
   ((n:ℂ)^7)⁻¹*z182 ζ *
    (1+Complex.exp (-2*I*(Real.pi:ℂ)*(n:ℂ)*ζ)) *
    Complex.exp ((n:ℂ)*wPot ζ+z262 n ζ) := by
 have hn_ne:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
 unfold Z4.z88
 rw [hcos,hscale,hG_part1,hG_part2]
 have hlin37:(((37*n:ℕ):ℂ)+2*((n:ℂ)*ζ))=(n:ℂ)*(37+2*ζ):=by
  push_cast;ring
 rw [hlin37]
 have hn_log:((n:ℂ)^7)⁻¹=(n:ℂ)*Complex.exp ((-8:ℂ)*Complex.log (n:ℂ)):=by
  have h8:Complex.exp ((-8:ℂ)*Complex.log (n:ℂ))=((n:ℂ)^8)⁻¹:=by
   rw [show (-8:ℂ)*Complex.log (n:ℂ)=-((8:ℕ)*Complex.log (n:ℂ)) by push_cast;ring,
    Complex.exp_neg,Complex.exp_nat_mul,Complex.exp_log hn_ne]
  rw [h8]
  field_simp [hn_ne]
 unfold z182 z180 wPot z262
 rw [hn_log]
 let P1 := 1 + Complex.exp (-2*I*(Real.pi:ℂ)*(n:ℂ)*ζ)
 let A1:=(n:ℂ)*(I*(Real.pi:ℂ)*(ζ+1))
 let A2:=(78*(n:ℂ)+2)*Complex.log (n:ℂ) +
  (n:ℂ)*(∑ u∈Finset.Icc (1:ℕ) 10,
   (((35-2*u:ℕ):ℂ)*Complex.log ((35-2*u:ℕ):ℂ))-162*Complex.log 27) -
  78*(n:ℂ) +
  (∑ u∈Finset.Icc (1:ℕ) 10,z260 (((35-2*u)*n:ℕ):ℂ)) -
  6*z260 ((27*n:ℕ):ℂ)
 let A3:=(162*(n:ℂ))*Complex.log (n:ℂ) +
  (n:ℂ)*(3*ζ*Complex.log ζ+3*(27 - ζ)*Complex.log (27 - ζ) +
   3*(ζ+64)*Complex.log (ζ+64)-3*(ζ+37)*Complex.log (ζ+37)) +
  (-(3/2:ℂ)*Complex.log ζ+(3/2:ℂ)*Complex.log (27 - ζ) +
   (3/2:ℂ)*Complex.log (ζ+64)-(3/2:ℂ)*Complex.log (ζ+37)) -
  162*(n:ℂ) +
  3*z260 ((n:ℂ)*ζ)+3*z260 ((n:ℂ)*(27 - ζ)) +
  3*z260 ((n:ℂ)*(ζ+64))-3*z260 ((n:ℂ)*(ζ+37))
 let A4:=(-240*(n:ℂ)-10)*Complex.log (n:ℂ) +
  (n:ℂ)*(∑ u∈Finset.Icc (1:ℕ) 10,
   ((ζ+((1+u:ℕ):ℂ))*Complex.log (ζ+((1+u:ℕ):ℂ)) -
    (ζ+((36-u:ℕ):ℂ))*Complex.log (ζ+((36-u:ℕ):ℂ)))) -
  (1/2:ℂ)*(∑ u∈Finset.Icc (1:ℕ) 10,
   (Complex.log (ζ+((1+u:ℕ):ℂ))+Complex.log (ζ+((36-u:ℕ):ℂ)))) +
  240*(n:ℂ) +
  ∑ u∈Finset.Icc (1:ℕ) 10,
   (z260 ((n:ℂ)*(ζ+((1+u:ℕ):ℂ))) -
    z260 ((n:ℂ)*(ζ+((36-u:ℕ):ℂ))))
 let B2:=-(3/2:ℂ)*Complex.log ζ+(3/2:ℂ)*Complex.log (27 - ζ) +
  (3/2:ℂ)*Complex.log (ζ+64)-(3/2:ℂ)*Complex.log (ζ+37) -
  (1/2:ℂ)*∑ u∈Finset.Icc (1:ℕ) 10,
   (Complex.log (ζ+((1+u:ℕ):ℂ))+Complex.log (ζ+((36-u:ℕ):ℂ)))
 let B3:=(n:ℂ)*(I*(Real.pi:ℂ)*(ζ+1) +
   (∑ u∈Finset.Icc (1:ℕ) 10,(((35-2*u:ℕ):ℂ)*Complex.log ((35-2*u:ℕ):ℂ))) -
   162*Complex.log 27+3*ζ*Complex.log ζ+3*(27 - ζ)*Complex.log (27 - ζ) +
   3*(ζ+64)*Complex.log (ζ+64)-3*(ζ+37)*Complex.log (ζ+37) +
   ∑ u∈Finset.Icc (1:ℕ) 10,
    ((ζ+((1+u:ℕ):ℂ))*Complex.log (ζ+((1+u:ℕ):ℂ)) -
     (ζ+((36-u:ℕ):ℂ))*Complex.log (ζ+((36-u:ℕ):ℂ)))) +
  ((∑ u∈Finset.Icc (1:ℕ) 10,z260 (((35-2*u)*n:ℕ):ℂ)) -
   6*z260 ((27*n:ℕ):ℂ)+3*z260 ((n:ℂ)*ζ) +
   3*z260 ((n:ℂ)*(27 - ζ))+3*z260 ((n:ℂ)*(ζ+64)) -
   3*z260 ((n:ℂ)*(ζ+37)) +
   ∑ u∈Finset.Icc (1:ℕ) 10,
    (z260 ((n:ℂ)*(ζ+((1+u:ℕ):ℂ))) -
     z260 ((n:ℂ)*(ζ+((36-u:ℕ):ℂ)))))
 have hExp : A1 + A2 + A3 + A4 = (-8:ℂ)*Complex.log (n:ℂ) + B2 + B3 :=
  z90_exponent_arithmetic
   (n : ℂ) (Complex.log (n : ℂ))
   (I * (Real.pi : ℂ) * (ζ + 1))
   (∑ u ∈ Finset.Icc (1 : ℕ) 10,
     ((35-2*u : ℕ) : ℂ) * Complex.log ((35-2*u : ℕ) : ℂ))
   (162 * Complex.log 27)
   (3 * ζ * Complex.log ζ) (3 * (27 - ζ) * Complex.log (27 - ζ))
   (3 * (ζ + 64) * Complex.log (ζ + 64)) (3 * (ζ + 37) * Complex.log (ζ + 37))
   (-(3/2 : ℂ) * Complex.log ζ) ((3/2 : ℂ) * Complex.log (27 - ζ))
   ((3/2 : ℂ) * Complex.log (ζ + 64)) ((3/2 : ℂ) * Complex.log (ζ + 37))
   (∑ u ∈ Finset.Icc (1 : ℕ) 10, z260 (((35-2*u)*n : ℕ) : ℂ))
   (6 * z260 ((27*n : ℕ) : ℂ))
   (3 * z260 ((n : ℂ) * ζ)) (3 * z260 ((n : ℂ) * (27 - ζ)))
   (3 * z260 ((n : ℂ) * (ζ + 64))) (3 * z260 ((n : ℂ) * (ζ + 37)))
   (∑ u ∈ Finset.Icc (1 : ℕ) 10,
     ((ζ + ((1+u : ℕ) : ℂ)) * Complex.log (ζ + ((1+u : ℕ) : ℂ)) -
      (ζ + ((36-u : ℕ) : ℂ)) * Complex.log (ζ + ((36-u : ℕ) : ℂ))))
   ((1/2 : ℂ) * ∑ u ∈ Finset.Icc (1 : ℕ) 10,
     (Complex.log (ζ + ((1+u : ℕ) : ℂ)) + Complex.log (ζ + ((36-u : ℕ) : ℂ))))
   (∑ u ∈ Finset.Icc (1 : ℕ) 10,
     (z260 ((n : ℂ) * (ζ + ((1+u : ℕ) : ℂ))) -
      z260 ((n : ℂ) * (ζ + ((36-u : ℕ) : ℂ)))))
 exact z90_group_factors (n : ℂ) ζ P1 ((2*Real.pi : ℝ) : ℂ)
  (∏ u ∈ Finset.Icc (1 : ℕ) 10, ((Real.sqrt ((35-2*u : ℕ) : ℝ) : ℝ) : ℂ))
  A1 A2 A3 A4 ((-8 : ℂ) * Complex.log (n : ℂ)) B2 B3 hExp


lemma z90
  (hlog_mul:∀ {a b:ℂ},0< a.re→ 0< b.re→ Complex.log (a*b)=Complex.log a+Complex.log b)
  (hstirling:∀ {s:ℂ},0< s.re→ 2 ≤ ‖s‖ →
   Complex.Gamma s=((Real.sqrt (2*Real.pi):ℝ):ℂ) *
    Complex.exp ((s-1/2)*Complex.log s-s+z260 s))
  (hfac_stirling:∀ {m:ℕ},2 ≤ m →
   (m.factorial:ℂ)=((Real.sqrt (2*Real.pi):ℝ):ℂ) *
    Complex.exp (((m:ℂ)+1/2)*Complex.log (m:ℂ)-(m:ℂ)+z260 (m:ℂ)))
  {n:ℕ} (hn:1 ≤ n) {ζ : ℂ} (h1:(234/10:ℝ) ≤ ζ.re) (h2:ζ.re ≤ (236/10:ℝ)) :
  Z4.z88 n ((n:ℂ)*ζ) =
   ((n:ℂ)^7)⁻¹*z182 ζ *
    (1+Complex.exp (-2*I*(Real.pi:ℂ)*(n:ℂ)*ζ)) *
    Complex.exp ((n:ℂ)*wPot ζ+z262 n ζ) := by
 have hn_ne:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
 have hG := z90_gamma hlog_mul hstirling hn
 have hG1 := z90_gamma_add hn_ne hG
 exact z90_assemble hn z90_cos (z90_scale (z90_factorial hlog_mul hfac_stirling hn))
   (z90_gamma_block h1 h2 hG hG1) (z90_gamma_product h1 hG hG1)

lemma z146
  (hdw:∀ {z:ℂ},0< z.re→ z.re< 27→ HasDerivAt wPot (dwPot z) z)
  (hd2w:∀ {z:ℂ},0< z.re→ z.re< 27→ HasDerivAt dwPot (z53 z) z)
  (hd3w:∀ {z:ℂ},0< z.re→ z.re< 27→ HasDerivAt z53 (z55 z) z)
  {z₀:ℂ} (h1:(234/10:ℝ) ≤ z₀.re) (h2:z₀.re ≤ (236/10:ℝ))
  (hdw0:dwPot z₀=0) {h:ℂ} (hh:‖h‖ ≤ 1/10) :
  ‖wPot (z₀+h)-wPot z₀-(1/2:ℂ)*z53 z₀*h^2‖ ≤ 2*‖h‖^3:=by
 let B:Set ℂ:=Metric.closedBall z₀ (1/10)
 have hB_re:∀ w∈B,(23:ℝ) ≤ w.re∧w.re ≤ (24:ℝ):=by
  intro w hw
  have hd:‖w-z₀‖ ≤ 1/10:=by simpa [B,dist_eq_norm] using hw
  have hre:=(Complex.abs_re_le_norm (w-z₀)).trans hd
  simp only [Complex.sub_re] at hre
  constructor <;> linarith [abs_le.mp hre]
 have hd3_le:∀ w∈B,‖z55 w‖ ≤ 2:=by
  intro w hw
  have hre:=hB_re w hw
  have hinv_le:∀ (c:ℂ) (r:ℝ),0< r→ r ≤ c.re→ ‖1/c^2‖ ≤ 1/r^2:=by
   intro c r hr hcr
   rw [one_div,norm_inv,norm_pow,← one_div]
   refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
   have:=hcr.trans (Complex.re_le_norm c);nlinarith
  have hinv3_le:∀ (c:ℂ) (r:ℝ),0< r→ r ≤ c.re→ ‖(3:ℂ)/c^2‖ ≤ 3/r^2:=by
   intro c r hr hcr
   rw [show (3:ℂ)/c^2=3*(1/c^2) by ring,norm_mul,Complex.norm_ofNat,
    show (3:ℝ)/r^2=3*(1/r^2) by ring]
   linarith [hinv_le c r hr hcr]
  unfold z55
  have b1:‖(-3:ℂ)/w^2‖ ≤ 3/(23:ℝ)^2:=by
   rw [neg_div,norm_neg];exact hinv3_le w 23 (by norm_num) (by linarith [hre.1])
  have b2:‖(3:ℂ)/(27-w)^2‖ ≤ 3/(3:ℝ)^2:=
   hinv3_le (27-w) 3 (by norm_num) (by simp;linarith [hre.2])
  have b3:‖(3:ℂ)/(w+64)^2‖ ≤ 3/(80:ℝ)^2:=
   hinv3_le (w+64) 80 (by norm_num) (by simp;linarith [hre.1])
  have b4:‖(3:ℂ)/(w+37)^2‖ ≤ 3/(60:ℝ)^2:=
   hinv3_le (w+37) 60 (by norm_num) (by simp;linarith [hre.1])
  have b5:‖∑ u∈Finset.Icc (1:ℕ) 10,
    (-1/(w+((1+u:ℕ):ℂ))^2+1/(w+((36-u:ℕ):ℂ))^2)‖ ≤ 10*(2/(20:ℝ)^2):=by
   refine (norm_sum_le _ _).trans ?_
   calc
    ∑ u∈Finset.Icc (1:ℕ) 10,
      ‖-1/(w+((1+u:ℕ):ℂ))^2+1/(w+((36-u:ℕ):ℂ))^2‖
     ≤ ∑ _u∈Finset.Icc (1:ℕ) 10,(2/(20:ℝ)^2):=by
      refine Finset.sum_le_sum fun u _=>(norm_add_le _ _).trans ?_
      rw [neg_div,norm_neg]
      have ha:=hinv_le (w+((1+u:ℕ):ℂ)) 20 (by norm_num) (by simp;linarith [hre.1,Nat.cast_nonneg (α:=ℝ) u])
      have hb:=hinv_le (w+((36-u:ℕ):ℂ)) 20 (by norm_num) (by simp;linarith [hre.1,Nat.cast_nonneg (α:=ℝ) (36-u)])
      linarith
    _=10*(2/(20:ℝ)^2):=by norm_num
  have t1:=norm_add_le (-3/w^2+3/(27-w)^2-3/(w+64)^2+3/(w+37)^2)
   (∑ u∈Finset.Icc (1:ℕ) 10,(-1/(w+((1+u:ℕ):ℂ))^2+1/(w+((36-u:ℕ):ℂ))^2))
  have t2:=norm_add_le (-3/w^2+3/(27-w)^2-3/(w+64)^2) (3/(w+37)^2)
  have t3:=norm_sub_le (-3/w^2+3/(27-w)^2) (3/(w+64)^2)
  have t4:=norm_add_le (-3/w^2) (3/(27-w)^2)
  linarith
 have hd2_lip:∀ w∈B,‖z53 w-z53 z₀‖ ≤ 2*‖w-z₀‖:=by
  intro w hw
  exact Convex.norm_image_sub_le_of_norm_deriv_le (f:=z53) (s:=B) (C:=2)
   (fun u hu=>(hd3w (by linarith [(hB_re u hu).1]) (by linarith [(hB_re u hu).2])).differentiableAt)
   (fun u hu=>by
    rw [(hd3w (by linarith [(hB_re u hu).1]) (by linarith [(hB_re u hu).2])).deriv]
    exact hd3_le u hu)
   (convex_closedBall z₀ _) (Metric.mem_closedBall_self (by norm_num)) hw
 have hmem_t:∀ t∈Set.Icc (0:ℝ) 1,z₀+(t:ℂ)*h∈B:=by
  intro t ht
  simp only [B,Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_mul,
   Complex.norm_real,Real.norm_of_nonneg ht.1]
  nlinarith [ht.2,norm_nonneg h]
 let k:ℝ→ ℂ:=fun t=>dwPot (z₀+(t:ℂ)*h)-z53 z₀*((t:ℂ)*h)
 have hk_d:∀ t∈Set.Icc (0:ℝ) 1,
   HasDerivAt k ((z53 (z₀+(t:ℂ)*h)-z53 z₀)*h) t:=by
  intro t ht
  have hre:=hB_re _ (hmem_t t ht)
  have hlin:HasDerivAt (fun u:ℝ=>z₀+(u:ℂ)*h) h t:=by
   have h1':=(Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const h
   rw [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] at h1'
   exact h1'.const_add z₀
  have hc1:=(hd2w (by linarith [hre.1]) (by linarith [hre.2])).comp t hlin
  have hc2:HasDerivAt (fun u:ℝ=>z53 z₀*((u:ℂ)*h)) (z53 z₀*h) t:=by
   have h1':=(Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const h
   rw [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] at h1'
   exact h1'.const_mul (z53 z₀)
  have hsub:=hc1.fun_sub hc2
  rw [show z53 (z₀+(t:ℂ)*h)*h-z53 z₀*h =
    (z53 (z₀+(t:ℂ)*h)-z53 z₀)*h by ring] at hsub
  exact hsub
 have hk_bd:∀ t∈Set.Icc (0:ℝ) 1,‖k t‖ ≤ 2*‖h‖^2:=by
  intro t ht
  have hmvt:=Convex.norm_image_sub_le_of_norm_deriv_le (f:=k) (s:=Set.Icc 0 1) (C:=2*‖h‖^2)
   (fun u hu=>(hk_d u hu).differentiableAt)
   (fun u hu=>by
    rw [(hk_d u hu).deriv,norm_mul]
    have h1':=hd2_lip _ (hmem_t u hu)
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu.1] at h1'
    nlinarith [hu.2,norm_nonneg h,sq_nonneg ‖h‖])
   (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) ht
  have hk0:k 0=0:=by simp [k,hdw0]
  rw [hk0,sub_zero,Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1] at hmvt
  nlinarith [ht.2,sq_nonneg ‖h‖]
 let g:ℝ→ ℂ:=fun t=>wPot (z₀+(t:ℂ)*h)-wPot z₀ -
  (1/2:ℂ)*z53 z₀*((t:ℂ)*h)^2
 have hg_d:∀ t∈Set.Icc (0:ℝ) 1,HasDerivAt g (k t*h) t:=by
  intro t ht
  have hre:=hB_re _ (hmem_t t ht)
  have hlin:HasDerivAt (fun u:ℝ=>z₀+(u:ℂ)*h) h t:=by
   have h1':=(Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const h
   rw [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] at h1'
   exact h1'.const_add z₀
  have hc1:=((hdw (by linarith [hre.1]) (by linarith [hre.2])).comp t hlin).sub_const (wPot z₀)
  have hc2:HasDerivAt (fun u:ℝ=>(1/2:ℂ)*z53 z₀*((u:ℂ)*h)^2)
    (z53 z₀*((t:ℂ)*h)*h) t:=by
   have h1':=(Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const h
   rw [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] at h1'
   have h2':=(h1'.pow 2).const_mul ((1/2:ℂ)*z53 z₀)
   simp only [Complex.ofRealCLM_apply] at h2'
   rw [show (1/2:ℂ)*z53 z₀*(((2:ℕ):ℂ)*((t:ℂ)*h)^(2-1)*h) =
     z53 z₀*((t:ℂ)*h)*h by push_cast;ring] at h2'
   exact h2'
  have hsub:=hc1.fun_sub hc2
  rw [show dwPot (z₀+(t:ℂ)*h)*h-z53 z₀*((t:ℂ)*h)*h=k t*h by
   dsimp only [k];ring] at hsub
  exact hsub
 have hmvt_g:=Convex.norm_image_sub_le_of_norm_deriv_le (f:=g) (s:=Set.Icc 0 1) (C:=2*‖h‖^3)
  (fun u hu=>(hg_d u hu).differentiableAt)
  (fun u hu=>by
   rw [(hg_d u hu).deriv,norm_mul]
   calc
    ‖k u‖*‖h‖ ≤ (2*‖h‖^2)*‖h‖:=mul_le_mul_of_nonneg_right (hk_bd u hu) (norm_nonneg h)
    _=2*‖h‖^3:=by ring)
  (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
 have hg0:g 0=0:=by simp [g]
 have hg1:g 1=wPot (z₀+h)-wPot z₀-(1/2:ℂ)*z53 z₀*h^2:=by
  simp [g]
 rw [hg1,hg0,sub_zero,sub_zero,norm_one,mul_one] at hmvt_g
 exact hmvt_g
lemma z89 (n M:ℕ) (y:ℝ) :
  Z4.z88 n ((M:ℂ)+1/2+((-y:ℝ):ℂ)*I) =
   starRingEnd ℂ (Z4.z88 n ((M:ℂ)+1/2+(y:ℂ)*I)):=by
 set z:ℂ:=(M:ℂ)+1/2+(y:ℂ)*I
 have hz_conj:starRingEnd ℂ z=(M:ℂ)+1/2+((-y:ℝ):ℂ)*I:=by
  simp only [z,map_add,map_div₀,map_one,map_ofNat,map_natCast,map_mul,Complex.conj_I,
   Complex.conj_ofReal]
  push_cast;ring
 rw [← hz_conj]
 unfold Z4.z88
 have hrat:starRingEnd ℂ ((Z4.z286 n:ℚ):ℂ)=((Z4.z286 n:ℚ):ℂ):=by
  rw [show ((Z4.z286 n:ℚ):ℂ)=(((Z4.z286 n:ℚ):ℝ):ℂ) by norm_cast,
   Complex.conj_ofReal]
 have hpi:starRingEnd ℂ ((Real.pi:ℂ)*z)=(Real.pi:ℂ)*starRingEnd ℂ z:=by
  rw [map_mul,Complex.conj_ofReal]
 have hsub27:starRingEnd ℂ (((27*n+1:ℕ):ℂ)-z)=((27*n+1:ℕ):ℂ)-starRingEnd ℂ z:=by
  rw [map_sub,map_natCast]
 have hadd:∀ m:ℕ,starRingEnd ℂ (z+(m:ℂ))=starRingEnd ℂ z+(m:ℂ):=fun m=>by
  rw [map_add,map_natCast]
 simp only [map_mul,map_pow,map_div₀,map_prod,map_add,map_neg,map_one,map_ofNat,
  map_natCast,hrat,← Complex.cos_conj,← Complex.Gamma_conj,hpi,hsub27,hadd]
lemma z5
  {z3:ℕ→ ℝ}
  (hF_vert:∀ {n M:ℕ},1 ≤ n→ M ≤ 27*n →
   Integrable (fun y:ℝ=>Z4.z88 n ((M:ℂ)+1/2+(y:ℂ)*I)) ∧
   ((z3 n:ℂ))=-(1/(2*(Real.pi:ℂ))) *
    ∫ y:ℝ,Z4.z88 n ((M:ℂ)+1/2+(y:ℂ)*I))
  {n M:ℕ} (hn:1 ≤ n) (hM:M ≤ 27*n) :
  z3 n=-(1/Real.pi) *
   (∫ y in Set.Iic (0:ℝ),Z4.z88 n ((M:ℂ)+1/2+(y:ℂ)*I)).re:=by
 obtain ⟨hint,hF⟩:=hF_vert hn hM
 let g:ℝ→ ℂ:=fun y=>Z4.z88 n ((M:ℂ)+1/2+(y:ℂ)*I)
 have hsplit:∫ y:ℝ,g y=(∫ y in Set.Iic (0:ℝ),g y)+∫ y in Set.Ioi (0:ℝ),g y:=by
  rw [← Set.compl_Iic]
  exact (integral_add_compl measurableSet_Iic hint).symm
 have hpos_eq:∫ y in Set.Ioi (0:ℝ),g y=starRingEnd ℂ (∫ y in Set.Iic (0:ℝ),g y):=by
  have hcomp:=integral_comp_neg_Iic (c:=(0:ℝ)) (f:=g)
  rw [neg_zero] at hcomp
  rw [← hcomp]
  have hconj:(fun y:ℝ=>g (-y))=(fun y:ℝ=>starRingEnd ℂ (g y)):=
   funext fun y=>z89 n M y
  rw [hconj,integral_conj]
 have hsum_re:(∫ y:ℝ,g y)=(2:ℂ)*(((∫ y in Set.Iic (0:ℝ),g y).re:ℝ):ℂ):=by
  rw [hsplit,hpos_eq,Complex.add_conj]
  push_cast;ring
 have hF_re:=congr_arg Complex.re hF
 rw [hsum_re] at hF_re
 have hcancel:(-(1/(2*(Real.pi:ℂ)))*((2:ℂ)*(((∫ y in Set.Iic (0:ℝ),g y).re:ℝ):ℂ))) =
   (((-(1/Real.pi)*(∫ y in Set.Iic (0:ℝ),g y).re:ℝ):ℂ)):=by
  push_cast;ring
 rw [hcancel,Complex.ofReal_re,Complex.ofReal_re] at hF_re
 exact hF_re
lemma z106 (C:ℝ) :
  Integrable (fun s:ℝ=>C*(Real.exp (-(s^2)/280)+Real.exp (-|s| / 10))):=by
 have h1:Integrable (fun s:ℝ=>Real.exp (-(s^2)/280)):=by
  have h:=integrable_exp_neg_mul_sq (show (0:ℝ)< 1/280 by norm_num)
  refine h.congr (Filter.Eventually.of_forall fun s=>by ring_nf)
 have h2:Integrable (fun s:ℝ=>Real.exp (-|s| / 10)):=by
  rw [← integrableOn_univ,← Set.Iic_union_Ioi (a:=(0:ℝ)),integrableOn_union]
  constructor
  ·
   have h:=integrableOn_exp_mul_Iic (show (0:ℝ)< 1/10 by norm_num) (0:ℝ)
   refine h.congr_fun (fun s hs=>?_) measurableSet_Iic
   have hs0:s ≤ 0:=hs
   rw [abs_of_nonpos hs0];ring_nf
  ·
   have h:=integrableOn_exp_mul_Ioi (show (-1/10:ℝ)< 0 by norm_num) (0:ℝ)
   refine h.congr_fun (fun s hs=>?_) measurableSet_Ioi
   have hs0:0 ≤ s:=hs.le
   rw [abs_of_nonneg hs0];ring_nf
 exact (h1.add h2).const_mul C
lemma saddle_rearrange (k a b n w w₀ r : ℂ) :
    k * a * b * Complex.exp (n * w + r) =
      (k * Complex.exp (n * w₀)) * (a * b * Complex.exp (n * (w - w₀) + r)) := by
  have he : Complex.exp (n * w + r) =
      Complex.exp (n * w₀) * Complex.exp (n * (w - w₀) + r) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [he]
  ring

set_option maxHeartbeats 6000000 in
lemma saddle_contour_identity
  (hlog_mul:∀ {a b:ℂ},0< a.re→ 0< b.re→ Complex.log (a*b)=Complex.log a+Complex.log b)
  (hstirling:∀ {s:ℂ},0< s.re→ 2 ≤ ‖s‖ →
   Complex.Gamma s=((Real.sqrt (2*Real.pi):ℝ):ℂ) *
    Complex.exp ((s-1/2)*Complex.log s-s+z260 s))
  (hfac_stirling:∀ {m:ℕ},2 ≤ m →
   (m.factorial:ℂ)=((Real.sqrt (2*Real.pi):ℝ):ℂ) *
    Complex.exp (((m:ℂ)+1/2)*Complex.log (m:ℂ)-(m:ℂ)+z260 (m:ℂ)))
  {z3:ℕ→ ℝ}
  (hF_vert:∀ {n M:ℕ},1 ≤ n→ M ≤ 27*n →
   Integrable (fun y:ℝ=>Z4.z88 n ((M:ℂ)+1/2+(y:ℂ)*I)) ∧
   ((z3 n:ℂ))=-(1/(2*(Real.pi:ℂ))) *
    ∫ y:ℝ,Z4.z88 n ((M:ℂ)+1/2+(y:ℂ)*I))
  (z₀ : ℂ) (M : ℕ → ℕ) (hM_le : ∀ n : ℕ, M n ≤ 27*n)
  (hx_strip : ∀ n : ℕ, 50 ≤ n →
    (234/10:ℝ) ≤ ((M n:ℝ)+1/2)/(n:ℝ) ∧ ((M n:ℝ)+1/2)/(n:ℝ) ≤ (236/10:ℝ)) :
  let x:ℕ→ ℝ:=fun n=>((M n:ℝ)+1/2)/(n:ℝ)
  let ζn:ℕ→ ℝ→ ℂ:=fun n s=>(x n:ℂ)+((z₀.im+s/Real.sqrt (n:ℝ):ℝ):ℂ)*I
  let fn:ℕ→ ℝ→ ℂ:=fun n s =>
   Set.indicator (Set.Iic (-Real.sqrt (n:ℝ)*z₀.im)) (fun s =>
    z182 (ζn n s) *
     (1+Complex.exp (-2*I*(Real.pi:ℂ)*(n:ℂ)*ζn n s)) *
     Complex.exp ((n:ℂ)*(wPot (ζn n s)-wPot z₀)+z262 n (ζn n s))) s
  let J:ℕ→ ℂ:=fun n=>∫ s:ℝ,fn n s
  ∀ n:ℕ,50 ≤ n →
   z3 n =
    -(Real.sqrt (n:ℝ)/(Real.pi*(n:ℝ)^7)) *
     Real.exp ((n:ℝ)*(wPot z₀).re) *
     (Complex.exp (I*(((n:ℝ)*(wPot z₀).im:ℝ):ℂ))*J n).re := by
  intro x ζn fn J n hn
  have hn1:1 ≤ n:=by omega
  have hn_pos:(0:ℝ)< n:=Nat.cast_pos.mpr hn1
  have hsqn_pos:0< Real.sqrt (n:ℝ):=Real.sqrt_pos.mpr hn_pos
  have hxs:=hx_strip n hn
  rw [z5 (z3 := z3) (n := n) (M := M n) hF_vert hn1 (hM_le n)]
  have hchg:∫ y in Set.Iic (0:ℝ),Z4.z88 n ((M n:ℂ)+1/2+(y:ℂ)*I) =
    ((Real.sqrt (n:ℝ):ℝ):ℂ)*(((n:ℂ)^7)⁻¹*Complex.exp ((n:ℂ)*wPot z₀))*J n:=by
   let g0:ℝ→ ℂ:=fun y =>
    Set.indicator (Set.Iic (0:ℝ)) (fun y=>Z4.z88 n ((M n:ℂ)+1/2+(y:ℂ)*I)) y
   have h1:∫ y in Set.Iic (0:ℝ),Z4.z88 n ((M n:ℂ)+1/2+(y:ℂ)*I) =
     ∫ y:ℝ,g0 y:=(integral_indicator measurableSet_Iic).symm
   rw [h1]
   have h2:∫ y:ℝ,g0 y=∫ y:ℝ,g0 ((n:ℝ)*z₀.im+y):=
    (integral_add_left_eq_self g0 ((n:ℝ)*z₀.im)).symm
   rw [h2]
   have h3:=(Measure.integral_comp_mul_left (fun y=>g0 ((n:ℝ)*z₀.im+y)) (Real.sqrt (n:ℝ))).symm
   rw [abs_of_pos (inv_pos.mpr hsqn_pos),inv_smul_eq_iff₀ hsqn_pos.ne'] at h3
   rw [h3,Complex.real_smul,← integral_const_mul,← integral_const_mul]
   congr 1;ext s
   dsimp only [g0,fn]
   have hiff:(n:ℝ)*z₀.im+Real.sqrt (n:ℝ)*s ≤ 0↔s ≤ -Real.sqrt (n:ℝ)*z₀.im:=by
    have hscaled :
        Real.sqrt (n:ℝ) * (Real.sqrt (n:ℝ) * z₀.im + s) =
          (n:ℝ) * z₀.im + Real.sqrt (n:ℝ) * s := by
      rw [mul_add, ← mul_assoc, Real.mul_self_sqrt hn_pos.le]
    have hcancel : Real.sqrt (n:ℝ) * (Real.sqrt (n:ℝ) * z₀.im + s) ≤
        Real.sqrt (n:ℝ) * 0 ↔ Real.sqrt (n:ℝ) * z₀.im + s ≤ 0 :=
      mul_le_mul_iff_right₀ hsqn_pos
    rw [mul_zero] at hcancel
    rw [← hscaled, hcancel, neg_mul]
    constructor <;> intro hs <;> linarith only [hs]
   by_cases hs:s ≤ -Real.sqrt (n:ℝ)*z₀.im
   ·
    have hy0:(n:ℝ)*z₀.im+Real.sqrt (n:ℝ)*s ≤ 0:=hiff.mpr hs
    rw [Set.indicator_of_mem (Set.mem_Iic.mpr hs),Set.indicator_of_mem (Set.mem_Iic.mpr hy0)]
    have harg:(M n:ℂ)+1/2+(((n:ℝ)*z₀.im+Real.sqrt (n:ℝ)*s:ℝ):ℂ)*I =
      (n:ℂ)*ζn n s:=by
     dsimp only [ζn,x]
     have hsq_eq:(n:ℂ)*(((s/Real.sqrt (n:ℝ):ℝ):ℂ))=((Real.sqrt (n:ℝ)*s:ℝ):ℂ):=by
      rw [show (n:ℂ)=((n:ℝ):ℂ) by norm_cast,← Complex.ofReal_mul]
      congr 1
      calc
       (n:ℝ)*(s/Real.sqrt (n:ℝ))
        = (Real.sqrt (n:ℝ)*Real.sqrt (n:ℝ))*(s/Real.sqrt (n:ℝ)):=by
         rw [Real.mul_self_sqrt hn_pos.le]
       _=Real.sqrt (n:ℝ)*s:=by field_simp [hsqn_pos.ne']
     have hx_eq:(n:ℂ)*((((M n:ℝ)+1/2)/(n:ℝ):ℝ):ℂ)=(M n:ℂ)+1/2:=by
      rw [show (n:ℂ)=((n:ℝ):ℂ) by norm_cast,← Complex.ofReal_mul,
       mul_div_cancel₀ _ hn_pos.ne']
      push_cast;rfl
     calc
      (M n:ℂ)+1/2+(((n:ℝ)*z₀.im+Real.sqrt (n:ℝ)*s:ℝ):ℂ)*I
       = (n:ℂ)*((((M n:ℝ)+1/2)/(n:ℝ):ℝ):ℂ) +
         ((n:ℂ)*(z₀.im:ℂ)+(n:ℂ)*((s/Real.sqrt (n:ℝ):ℝ):ℂ))*I:=by
        rw [hx_eq,hsq_eq];push_cast;ring
      _=(n:ℂ)*(((((M n:ℝ)+1/2)/(n:ℝ):ℝ):ℂ) +
         ((z₀.im+s/Real.sqrt (n:ℝ):ℝ):ℂ)*I):=by push_cast;ring
    rw [harg,z90 hlog_mul hstirling hfac_stirling hn1
     (by simp [ζn];exact hxs.1) (by simp [ζn];exact hxs.2)]
    have h := saddle_rearrange (((n:ℂ)^7)⁻¹) (z182 (ζn n s))
      (1+Complex.exp (-2*I*(Real.pi:ℂ)*(n:ℂ)*ζn n s))
      (n:ℂ) (wPot (ζn n s)) (wPot z₀) (z262 n (ζn n s))
    simpa only [mul_assoc] using congrArg (fun u : ℂ => ((Real.sqrt (n:ℝ):ℝ):ℂ) * u) h
   ·
    have hy0:¬ ((n:ℝ)*z₀.im+Real.sqrt (n:ℝ)*s ≤ 0):=mt hiff.mp hs
    rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr hs),
     Set.indicator_of_notMem (Set.mem_Iic.not.mpr hy0),mul_zero,mul_zero]
  rw [hchg]
  have hexp_split:Complex.exp ((n:ℂ)*wPot z₀) =
    ((Real.exp ((n:ℝ)*(wPot z₀).re):ℝ):ℂ) *
     Complex.exp (I*(((n:ℝ)*(wPot z₀).im:ℝ):ℂ)):=by
   rw [Complex.ofReal_exp,← Complex.exp_add]
   congr 1
   have hdecomp:wPot z₀=((wPot z₀).re:ℂ)+((wPot z₀).im:ℂ)*I:=
    (Complex.re_add_im _).symm
   conv_lhs=>rw [hdecomp]
   push_cast;ring
  rw [hexp_split]
  have hreal_factor :
    ((Real.sqrt (n:ℝ):ℝ):ℂ) *
     (((n:ℂ)^7)⁻¹*(((Real.exp ((n:ℝ)*(wPot z₀).re):ℝ):ℂ) *
      Complex.exp (I*(((n:ℝ)*(wPot z₀).im:ℝ):ℂ))))*J n =
    (((Real.sqrt (n:ℝ)/(n:ℝ)^7*Real.exp ((n:ℝ)*(wPot z₀).re):ℝ):ℂ)) *
     (Complex.exp (I*(((n:ℝ)*(wPot z₀).im:ℝ):ℂ))*J n):=by
   push_cast;ring
  rw [hreal_factor,Complex.re_ofReal_mul]
  ring

set_option maxHeartbeats 6000000 in
lemma saddle_domination
  (hrem_le:∀ {s:ℂ},0< s.re→ 2 ≤ ‖s‖→ ‖z260 s‖ ≤ 6 / ‖s‖)
  (hglobal:∀ {z₀:ℂ},(234/10:ℝ) ≤ z₀.re→ z₀.re ≤ (236/10:ℝ) →
   -4 ≤ z₀.im→ z₀.im ≤ -3→ dwPot z₀=0→ ∀ {y:ℝ},y ≤ 0 →
   (wPot ((z₀.re:ℂ)+(y:ℂ)*I)).re-(wPot z₀).re ≤
    if -37 ≤ y then -(y-z₀.im)^2/280 else -|y-z₀.im| / 10)
  (hhoriz:∀ {x x₀ y:ℝ},
   (234/10:ℝ) ≤ x→ x ≤ (236/10:ℝ) →
   (234/10:ℝ) ≤ x₀→ x₀ ≤ (236/10:ℝ) →
   |(wPot ((x:ℂ)+(y:ℂ)*I)).re-(wPot ((x₀:ℂ)+(y:ℂ)*I)).re| ≤
    120 * |x-x₀|)
  (z₀ : ℂ)
  (hz₀_re_bd : (2347/100:ℝ) ≤ z₀.re ∧ z₀.re ≤ (2349/100:ℝ))
  (hz₀_im_bd : (-34/10:ℝ) ≤ z₀.im ∧ z₀.im ≤ (-32/10:ℝ))
  (hdw0 : dwPot z₀ = 0)
  (x : ℕ → ℝ)
  (hx_diff : ∀ n : ℕ, 1 ≤ n → |x n-z₀.re| ≤ 1/(2*(n:ℝ)))
  (hx_strip : ∀ n : ℕ, 50 ≤ n → (234/10:ℝ) ≤ x n ∧ x n ≤ (236/10:ℝ)) :
  let ζn:ℕ→ ℝ→ ℂ:=fun n s=>(x n:ℂ)+((z₀.im+s/Real.sqrt (n:ℝ):ℝ):ℂ)*I
  let fn:ℕ→ ℝ→ ℂ:=fun n s =>
   Set.indicator (Set.Iic (-Real.sqrt (n:ℝ)*z₀.im)) (fun s =>
    z182 (ζn n s) *
     (1+Complex.exp (-2*I*(Real.pi:ℂ)*(n:ℂ)*ζn n s)) *
     Complex.exp ((n:ℂ)*(wPot (ζn n s)-wPot z₀)+z262 n (ζn n s))) s
  let Cdom:ℝ:=‖z180‖*24*Real.exp 64
  ∀ n:ℕ,50 ≤ n→ ∀ s:ℝ,
   ‖fn n s‖ ≤ Cdom*(Real.exp (-(s^2)/280)+Real.exp (-|s| / 10)) := by
  intro ζn fn Cdom n hn s
  have hxs:=hx_strip n hn
  have hn_pos:(0:ℝ)< n:=Nat.cast_pos.mpr (by omega)
  have hsqn_pos:0< Real.sqrt (n:ℝ):=Real.sqrt_pos.mpr hn_pos
  by_cases hs:s ≤ -Real.sqrt (n:ℝ)*z₀.im
  ·
   simp only [fn,Set.indicator_of_mem (show s∈Set.Iic _ from hs)]
   set y:ℝ:=z₀.im+s/Real.sqrt (n:ℝ)
   have hy0:y ≤ 0:=by
    dsimp only [y]
    have:s/Real.sqrt (n:ℝ) ≤ -z₀.im:=by
     rw [div_le_iff₀ hsqn_pos];nlinarith
    linarith
   have hζ_re:(ζn n s).re=x n:=by simp [ζn]
   have hζ_im:(ζn n s).im=y:=by simp [ζn,y]
   have hp_bd:‖z182 (ζn n s)‖ ≤ ‖z180‖*12:=
    z142 (by rw [hζ_re];exact hxs.1) (by rw [hζ_re];exact hxs.2)
   have hcos_bd:‖1+Complex.exp (-2*I*(Real.pi:ℂ)*(n:ℂ)*ζn n s)‖ ≤ 2:=by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,Complex.norm_exp]
    have hre_e:(-2*I*(Real.pi:ℂ)*(n:ℂ)*ζn n s).re=2*Real.pi*(n:ℝ)*y:=by
     rw [show -2*I*(Real.pi:ℂ)*(n:ℂ)*ζn n s =
       (((2*Real.pi*(n:ℝ):ℝ):ℂ))*(-I*ζn n s) by push_cast;ring,
      Complex.re_ofReal_mul]
     simp [hζ_im]
    rw [hre_e]
    have hle1:Real.exp (2*Real.pi*(n:ℝ)*y) ≤ 1:=
     Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hy0)
    linarith
   have hrem_bd:(z262 n (ζn n s)).re ≤ 4:=by
    have h1':=(Complex.re_le_norm _).trans
     (z145 hrem_le (n:=n) (by omega) (by rw [hζ_re];exact hxs.1) (by rw [hζ_re];exact hxs.2))
    have hn50:(50:ℝ) ≤ n:=by exact_mod_cast hn
    have h2':200/(n:ℝ) ≤ 4:=by rw [div_le_iff₀ hn_pos];linarith
    linarith
   have hhor_bd:(n:ℝ)*((wPot (ζn n s)).re-(wPot ((z₀.re:ℂ)+(y:ℂ)*I)).re) ≤ 60:=by
    have h1':=(le_abs_self _).trans (hhoriz (x:=x n) (x₀:=z₀.re) (y:=y)
     hxs.1 hxs.2 (by linarith [hz₀_re_bd.1]) (by linarith [hz₀_re_bd.2]))
    have h2':=hx_diff n (by omega)
    have h3':(n:ℝ)*(120 * |x n-z₀.re|) ≤ 60:=by
     calc
      (n:ℝ)*(120 * |x n-z₀.re|) ≤ (n:ℝ)*(120*(1/(2*(n:ℝ)))):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2' (by norm_num)) hn_pos.le
      _=60:=by field_simp [hn_pos.ne'];ring
    have hζ_eq:ζn n s=(x n:ℂ)+(y:ℂ)*I:=rfl
    rw [hζ_eq];nlinarith
   have hglob_bd:=hglobal (by linarith [hz₀_re_bd.1]) (by linarith [hz₀_re_bd.2])
    (by linarith [hz₀_im_bd.1]) (by linarith [hz₀_im_bd.2]) hdw0 hy0
   have hexp_main:Real.exp (((n:ℂ)*(wPot (ζn n s)-wPot z₀)+z262 n (ζn n s)).re) ≤
     Real.exp 64*(Real.exp (-(s^2)/280)+Real.exp (-|s| / 10)):=by
    have hre_tot:((n:ℂ)*(wPot (ζn n s)-wPot z₀)+z262 n (ζn n s)).re =
      (n:ℝ)*((wPot (ζn n s)).re-(wPot ((z₀.re:ℂ)+(y:ℂ)*I)).re) +
      (n:ℝ)*((wPot ((z₀.re:ℂ)+(y:ℂ)*I)).re-(wPot z₀).re) +
      (z262 n (ζn n s)).re:=by
     simp only [Complex.add_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
      zero_mul,sub_zero,Complex.sub_re]
     ring
    rw [hre_tot]
    split_ifs at hglob_bd with hy37
    ·
     have hysq:(n:ℝ)*(-(y-z₀.im)^2/280)=-(s^2)/280:=by
      have hy_sub:y-z₀.im=s/Real.sqrt (n:ℝ):=by dsimp only [y];ring
      rw [hy_sub,div_pow,Real.sq_sqrt hn_pos.le]
      field_simp [hn_pos.ne']
     have hle_exp:Real.exp ((n:ℝ)*((wPot (ζn n s)).re-(wPot ((z₀.re:ℂ)+(y:ℂ)*I)).re) +
        (n:ℝ)*((wPot ((z₀.re:ℂ)+(y:ℂ)*I)).re-(wPot z₀).re) +
        (z262 n (ζn n s)).re) ≤ Real.exp (64+-(s^2)/280):=by
      refine Real.exp_le_exp.mpr ?_
      have:=mul_le_mul_of_nonneg_left hglob_bd hn_pos.le
      linarith
     rw [Real.exp_add 64] at hle_exp
     nlinarith [Real.exp_pos 64,Real.exp_pos (-|s| / 10)]
    ·
     have hyabs:(n:ℝ)*(-|y-z₀.im| / 10) ≤ -|s| / 10:=by
      have hy_sub:y-z₀.im=s/Real.sqrt (n:ℝ):=by dsimp only [y];ring
      rw [hy_sub,abs_div,abs_of_pos hsqn_pos]
      have h1':(n:ℝ)*(-(|s| / Real.sqrt (n:ℝ))/10)=-(Real.sqrt (n:ℝ) * |s|)/10:=by
       calc
        (n:ℝ)*(-(|s| / Real.sqrt (n:ℝ))/10)
         = (Real.sqrt (n:ℝ)*Real.sqrt (n:ℝ))*(-(|s| / Real.sqrt (n:ℝ))/10):=by
          rw [Real.mul_self_sqrt hn_pos.le]
        _=-(Real.sqrt (n:ℝ) * |s|)/10:=by field_simp [hsqn_pos.ne']
      rw [h1']
      have hsq1:1 ≤ Real.sqrt (n:ℝ):=by
       rw [Real.one_le_sqrt];exact_mod_cast (show 1 ≤ n by omega)
      nlinarith [abs_nonneg s]
     have hle_exp:Real.exp ((n:ℝ)*((wPot (ζn n s)).re-(wPot ((z₀.re:ℂ)+(y:ℂ)*I)).re) +
        (n:ℝ)*((wPot ((z₀.re:ℂ)+(y:ℂ)*I)).re-(wPot z₀).re) +
        (z262 n (ζn n s)).re) ≤ Real.exp (64+-|s| / 10):=by
      refine Real.exp_le_exp.mpr ?_
      have:=mul_le_mul_of_nonneg_left hglob_bd hn_pos.le
      linarith
     rw [Real.exp_add 64] at hle_exp
     nlinarith [Real.exp_pos 64,Real.exp_pos (-(s^2)/280)]
   rw [norm_mul,norm_mul,Complex.norm_exp]
   have h12:=mul_le_mul hp_bd hcos_bd (norm_nonneg _) (by positivity)
   calc
    ‖z182 (ζn n s)‖*‖1+Complex.exp (-2*I*(Real.pi:ℂ)*(n:ℂ)*ζn n s)‖ *
      Real.exp (((n:ℂ)*(wPot (ζn n s)-wPot z₀)+z262 n (ζn n s)).re)
     ≤ (‖z180‖*12*2)*(Real.exp 64*(Real.exp (-(s^2)/280)+Real.exp (-|s| / 10))):=
      mul_le_mul h12 hexp_main (Real.exp_pos _).le (by positivity)
    _=Cdom*(Real.exp (-(s^2)/280)+Real.exp (-|s| / 10)):=by dsimp only [Cdom];ring
  ·
   simp only [fn,Set.indicator_of_notMem (show s∉Set.Iic _ from hs),norm_zero]
   have:0 ≤ Cdom:=by dsimp only [Cdom];positivity
   exact mul_nonneg this (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

set_option maxHeartbeats 8000000 in
lemma saddle_pointwise_limit
  (hrem_le:∀ {s:ℂ},0< s.re→ 2 ≤ ‖s‖→ ‖z260 s‖ ≤ 6 / ‖s‖)
  (hdw:∀ {z:ℂ},0< z.re→ z.re< 27→ HasDerivAt wPot (dwPot z) z)
  (hd2w:∀ {z:ℂ},0< z.re→ z.re< 27→ HasDerivAt dwPot (z53 z) z)
  (hd3w:∀ {z:ℂ},0< z.re→ z.re< 27→ HasDerivAt z53 (z55 z) z)
  (z₀ : ℂ)
  (hz₀_re_bd : (2347/100:ℝ) ≤ z₀.re ∧ z₀.re ≤ (2349/100:ℝ))
  (hz₀_im_bd : (-34/10:ℝ) ≤ z₀.im ∧ z₀.im ≤ (-32/10:ℝ))
  (hdw0 : dwPot z₀ = 0)
  (x : ℕ → ℝ)
  (hx_diff : ∀ n : ℕ, 1 ≤ n → |x n-z₀.re| ≤ 1/(2*(n:ℝ)))
  (hx_strip : ∀ n : ℕ, 50 ≤ n → (234/10:ℝ) ≤ x n ∧ x n ≤ (236/10:ℝ))
  (hd2_norm : ‖z53 z₀‖ ≤ 1) :
  let ζn:ℕ→ ℝ→ ℂ:=fun n s=>(x n:ℂ)+((z₀.im+s/Real.sqrt (n:ℝ):ℝ):ℂ)*I
  let fn:ℕ→ ℝ→ ℂ:=fun n s =>
   Set.indicator (Set.Iic (-Real.sqrt (n:ℝ)*z₀.im)) (fun s =>
    z182 (ζn n s) *
     (1+Complex.exp (-2*I*(Real.pi:ℂ)*(n:ℂ)*ζn n s)) *
     Complex.exp ((n:ℂ)*(wPot (ζn n s)-wPot z₀)+z262 n (ζn n s))) s
  let fLim:ℝ→ ℂ:=fun s=>z182 z₀*Complex.exp (-(z53 z₀/2)*(s:ℂ)^2)
  ∀ s:ℝ,Tendsto (fun n:ℕ=>fn n s) atTop (𝓝 (fLim s)) := by
  intro ζn fn fLim s
  have hinv_sq:Tendsto (fun n:ℕ=>(1:ℝ)/Real.sqrt (n:ℝ)) atTop (𝓝 0):=by
   have h:=tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
   exact h.congr fun n=>by simp [Function.comp_def,one_div]
  have hζ_lim:Tendsto (fun n:ℕ=>ζn n s) atTop (𝓝 z₀):=by
   have hx_lim:Tendsto x atTop (𝓝 z₀.re):=by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (a:=fun n:ℕ=>1/(2*(n:ℝ))) ?_ ?_
    ·
     filter_upwards [eventually_ge_atTop 1] with n hn
     simpa [Real.norm_eq_abs] using hx_diff n hn
    ·
     have h:=(tendsto_const_nhds (x:=(1/2:ℝ))).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
     rw [mul_zero] at h
     exact h.congr fun n=>by simp only [Function.comp_def];ring
   have hy_lim:Tendsto (fun n:ℕ=>z₀.im+s/Real.sqrt (n:ℝ)) atTop (𝓝 z₀.im):=by
    have hs0:Tendsto (fun n:ℕ=>s/Real.sqrt (n:ℝ)) atTop (𝓝 0):=by
     have h:=hinv_sq.const_mul s
     rw [mul_zero] at h
     exact h.congr fun n=>by ring
    simpa using tendsto_const_nhds.add hs0
   have hcomb:=((Complex.continuous_ofReal.tendsto _).comp hx_lim).add
    (((Complex.continuous_ofReal.tendsto _).comp hy_lim).mul_const I)
   simpa [ζn,Function.comp_def,Complex.re_add_im] using hcomb
  have hp_lim:Tendsto (fun n:ℕ=>z182 (ζn n s)) atTop (𝓝 (z182 z₀)):=
   (z50 (by linarith [hz₀_re_bd.1]) (by linarith [hz₀_re_bd.2])).tendsto.comp hζ_lim
  have hcos_lim:Tendsto (fun n:ℕ=>1+Complex.exp (-2*I*(Real.pi:ℂ)*(n:ℂ)*ζn n s))
    atTop (𝓝 1):=by
   have hexp0:Tendsto (fun n:ℕ=>Complex.exp (-2*I*(Real.pi:ℂ)*(n:ℂ)*ζn n s))
     atTop (𝓝 0):=by
    refine squeeze_zero_norm' (a:=fun n:ℕ=>Real.exp (-(n:ℝ))) ?_ ?_
    ·
     obtain ⟨N0,hN0⟩:=exists_nat_gt (|s|^2)
     filter_upwards [eventually_ge_atTop (max N0 1)] with n hn
     have hn1:1 ≤ n:=le_trans (le_max_right _ _) hn
     have hsqn_pos:0< Real.sqrt (n:ℝ):=Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
     have hs_div:|s| / Real.sqrt (n:ℝ) ≤ 1:=by
      rw [div_le_one hsqn_pos]
      have h1':|s|^2< (n:ℝ):=lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
      have hsq:|s|^2 ≤ (Real.sqrt (n:ℝ))^2:=by rw [Real.sq_sqrt (Nat.cast_nonneg n)];exact h1'.le
      nlinarith [abs_nonneg s,Real.sqrt_nonneg (n:ℝ)]
     have hy_le:z₀.im+s/Real.sqrt (n:ℝ) ≤ -1:=by
      have:=(le_abs_self (s/Real.sqrt (n:ℝ)))
      rw [abs_div,abs_of_pos hsqn_pos] at this
      linarith [hz₀_im_bd.2]
     rw [Complex.norm_exp]
     have hre_e:(-2*I*(Real.pi:ℂ)*(n:ℂ)*ζn n s).re =
       2*Real.pi*(n:ℝ)*(z₀.im+s/Real.sqrt (n:ℝ)):=by
      rw [show -2*I*(Real.pi:ℂ)*(n:ℂ)*ζn n s =
        (((2*Real.pi*(n:ℝ):ℝ):ℂ))*(-I*ζn n s) by push_cast;ring,
       Complex.re_ofReal_mul]
      simp [ζn]
     rw [hre_e]
     refine Real.exp_le_exp.mpr ?_
     calc
      2*Real.pi*(n:ℝ)*(z₀.im+s/Real.sqrt (n:ℝ))
       ≤ 2*Real.pi*(n:ℝ)*(-1):=mul_le_mul_of_nonneg_left hy_le (by positivity)
      _ ≤ -(n:ℝ):=by nlinarith [Real.two_le_pi,Nat.cast_nonneg (α:=ℝ) n]
    ·
     exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
   simpa using tendsto_const_nhds.add hexp0
  have hrem_lim:Tendsto (fun n:ℕ=>z262 n (ζn n s)) atTop (𝓝 0):=by
   refine squeeze_zero_norm' (a:=fun n:ℕ=>200/(n:ℝ)) ?_ ?_
   ·
    filter_upwards [eventually_ge_atTop 50] with n hn
    have hxs:=hx_strip n hn
    exact z145 hrem_le (n:=n) (by omega) (by simp [ζn];exact hxs.1) (by simp [ζn];exact hxs.2)
   ·
    have h:=(tendsto_const_nhds (x:=(200:ℝ))).mul
     (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h
    exact h.congr fun n=>by simp only [Function.comp_def];ring
  have hquad_lim:Tendsto (fun n:ℕ=>(n:ℂ)*(wPot (ζn n s)-wPot z₀)) atTop
    (𝓝 (-(z53 z₀/2)*(s:ℂ)^2)):=by
   rw [tendsto_iff_norm_sub_tendsto_zero]
   refine squeeze_zero_norm' (a:=fun n:ℕ=>(1+2 * |s|+2*(1+|s|)^3)/Real.sqrt (n:ℝ)) ?_ ?_
   ·
    obtain ⟨N0,hN0⟩:=exists_nat_gt ((20*(1+|s|))^2)
    filter_upwards [eventually_ge_atTop (max N0 50)] with n hn
    have hn50:50 ≤ n:=le_trans (le_max_right _ _) hn
    have hn_pos:(0:ℝ)< n:=Nat.cast_pos.mpr (by omega)
    have hsqn_pos:0< Real.sqrt (n:ℝ):=Real.sqrt_pos.mpr hn_pos
    have hsqn_ge:20*(1+|s|) ≤ Real.sqrt (n:ℝ):=by
     have h1':(20*(1+|s|))^2< (n:ℝ):=
      lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
     have h2':(20*(1+|s|))^2 ≤ (Real.sqrt (n:ℝ))^2:=by
      rw [Real.sq_sqrt hn_pos.le];exact h1'.le
     nlinarith [abs_nonneg s,Real.sqrt_nonneg (n:ℝ)]
    have hsqn_ge1:1 ≤ Real.sqrt (n:ℝ):=by linarith [abs_nonneg s]
    set dx:ℝ:=x n-z₀.re
    set dy:ℝ:=s/Real.sqrt (n:ℝ)
    set h:ℂ:=(dx:ℂ)+(dy:ℂ)*I
    have hζ_eq:ζn n s=z₀+h:=by
     calc
      ζn n s=(x n:ℂ)+((z₀.im+s/Real.sqrt (n:ℝ):ℝ):ℂ)*I:=rfl
      _=((z₀.re:ℂ)+(z₀.im:ℂ)*I)+h:=by dsimp only [h,dx,dy];push_cast;ring
      _=z₀+h:=by rw [Complex.re_add_im]
    have hdx:|dx| ≤ 1/(2*(n:ℝ)):=hx_diff n (by omega)
    have hh_bd:‖h‖ ≤ (1+|s|)/Real.sqrt (n:ℝ):=by
     have h1':‖h‖ ≤ |dx|+|dy|:=by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,
       Real.norm_eq_abs,Real.norm_eq_abs]
     have hdx_sq:|dx| ≤ 1/Real.sqrt (n:ℝ):=by
      refine hdx.trans ?_
      have hle:Real.sqrt (n:ℝ) ≤ 2*(n:ℝ):=by
       have:(n:ℝ)=Real.sqrt (n:ℝ)*Real.sqrt (n:ℝ):=(Real.mul_self_sqrt hn_pos.le).symm
       nlinarith
      exact div_le_div_of_nonneg_left zero_le_one hsqn_pos hle
     have hdy_eq:|dy|=|s| / Real.sqrt (n:ℝ):=by
      dsimp only [dy];rw [abs_div,abs_of_pos hsqn_pos]
     rw [add_div];linarith
    have hh10:‖h‖ ≤ 1/10:=by
     refine hh_bd.trans ?_
     rw [div_le_iff₀ hsqn_pos];linarith [abs_nonneg s]
    have htay:=z146 hdw hd2w hd3w (by linarith [hz₀_re_bd.1])
     (by linarith [hz₀_re_bd.2]) hdw0 hh10
    rw [← hζ_eq] at htay
    have hsplit:(n:ℂ)*(wPot (ζn n s)-wPot z₀)-(-(z53 z₀/2)*(s:ℂ)^2) =
      (n:ℂ)*(wPot (ζn n s)-wPot z₀-(1/2:ℂ)*z53 z₀*h^2) +
      (1/2:ℂ)*z53 z₀*((n:ℂ)*h^2+(s:ℂ)^2):=by ring
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),hsplit]
    have hterm1:‖(n:ℂ)*(wPot (ζn n s)-wPot z₀-(1/2:ℂ)*z53 z₀*h^2)‖ ≤
      2*(1+|s|)^3/Real.sqrt (n:ℝ):=by
     rw [norm_mul,Complex.norm_natCast]
     calc
      (n:ℝ)*‖wPot (ζn n s)-wPot z₀-(1/2:ℂ)*z53 z₀*h^2‖
       ≤ (n:ℝ)*(2*‖h‖^3):=mul_le_mul_of_nonneg_left htay hn_pos.le
      _ ≤ (n:ℝ)*(2*((1+|s|)/Real.sqrt (n:ℝ))^3):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
         (pow_le_pow_left₀ (norm_nonneg h) hh_bd 3) (by norm_num)) hn_pos.le
      _=2*(1+|s|)^3/Real.sqrt (n:ℝ):=by
        rw [div_pow,show (Real.sqrt (n:ℝ))^3=(Real.sqrt (n:ℝ))^2*Real.sqrt (n:ℝ) by ring,
         Real.sq_sqrt hn_pos.le]
        field_simp [hn_pos.ne',hsqn_pos.ne']
    have hterm2:‖(1/2:ℂ)*z53 z₀*((n:ℂ)*h^2+(s:ℂ)^2)‖ ≤
      (1+2 * |s|)/Real.sqrt (n:ℝ):=by
     have hnh2:(n:ℂ)*h^2+(s:ℂ)^2 =
       (((n:ℝ)*dx^2:ℝ):ℂ)+(((2*(n:ℝ)*dx*dy:ℝ):ℂ))*I:=by
      have hndy2:(n:ℂ)*(dy:ℂ)^2=(s:ℂ)^2:=by
       dsimp only [dy]
       rw [show (n:ℂ)=((n:ℝ):ℂ) by norm_cast,← Complex.ofReal_pow,← Complex.ofReal_mul,
        div_pow,Real.sq_sqrt hn_pos.le,mul_div_cancel₀ _ hn_pos.ne']
       push_cast;rfl
      dsimp only [h]
      calc
       (n:ℂ)*((dx:ℂ)+(dy:ℂ)*I)^2+(s:ℂ)^2
        = (n:ℂ)*(dx:ℂ)^2+2*(n:ℂ)*(dx:ℂ)*(dy:ℂ)*I -
          (n:ℂ)*(dy:ℂ)^2+(s:ℂ)^2:=by ring_nf;rw [Complex.I_sq];ring
       _=_:=by rw [hndy2];push_cast;ring
     rw [hnh2,norm_mul,norm_mul,norm_div,norm_one,Complex.norm_ofNat]
     have hpart1:|(n:ℝ)*dx^2| ≤ 1/Real.sqrt (n:ℝ):=by
      rw [abs_mul,abs_of_pos hn_pos,abs_pow]
      have hdx2:|dx|^2 ≤ (1/(2*(n:ℝ)))^2:=pow_le_pow_left₀ (abs_nonneg _) hdx 2
      calc
       (n:ℝ) * |dx|^2 ≤ (n:ℝ)*(1/(2*(n:ℝ)))^2:=
         mul_le_mul_of_nonneg_left hdx2 hn_pos.le
       _=1/(4*(n:ℝ)):=by field_simp [hn_pos.ne'];ring
       _ ≤ 1/Real.sqrt (n:ℝ):=by
         refine div_le_div_of_nonneg_left zero_le_one hsqn_pos ?_
         have:(n:ℝ)=Real.sqrt (n:ℝ)*Real.sqrt (n:ℝ):=(Real.mul_self_sqrt hn_pos.le).symm
         nlinarith
     have hpart2:|2*(n:ℝ)*dx*dy| ≤ |s| / Real.sqrt (n:ℝ):=by
      rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)< 2),abs_of_pos hn_pos]
      have hdy_eq:|dy|=|s| / Real.sqrt (n:ℝ):=by dsimp only [dy];rw [abs_div,abs_of_pos hsqn_pos]
      rw [hdy_eq]
      calc
       2*(n:ℝ) * |dx| * (|s| / Real.sqrt (n:ℝ))
        ≤ 2*(n:ℝ)*(1/(2*(n:ℝ)))*(|s| / Real.sqrt (n:ℝ)):=
         mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdx (by positivity)) (by positivity)
       _=|s| / Real.sqrt (n:ℝ):=by field_simp [hn_pos.ne']
     have hsum_norm:‖(((n:ℝ)*dx^2:ℝ):ℂ)+(((2*(n:ℝ)*dx*dy:ℝ):ℂ))*I‖ ≤
       (1+2 * |s|)/Real.sqrt (n:ℝ):=by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real,norm_mul (((2*(n:ℝ)*dx*dy:ℝ):ℂ)),Complex.norm_real,
       Complex.norm_I,mul_one,Real.norm_eq_abs,Real.norm_eq_abs]
      rw [add_div]
      have h1s:|s| / Real.sqrt (n:ℝ) ≤ 2 * |s| / Real.sqrt (n:ℝ):=
       div_le_div_of_nonneg_right (by linarith [abs_nonneg s]) hsqn_pos.le
      linarith
     calc
      (1/2:ℝ)*‖z53 z₀‖*‖(((n:ℝ)*dx^2:ℝ):ℂ)+(((2*(n:ℝ)*dx*dy:ℝ):ℂ))*I‖
       ≤ 1*((1+2 * |s|)/Real.sqrt (n:ℝ)):=by
        have hhalf:(1/2:ℝ)*‖z53 z₀‖ ≤ 1:=by linarith
        exact mul_le_mul hhalf hsum_norm (norm_nonneg _) (by norm_num)
      _=_:=one_mul _
    refine (norm_add_le _ _).trans ?_
    have htot:(1+2 * |s|)/Real.sqrt (n:ℝ)+2*(1+|s|)^3/Real.sqrt (n:ℝ) =
      (1+2 * |s|+2*(1+|s|)^3)/Real.sqrt (n:ℝ):=by ring
    linarith
   ·
    have h:=hinv_sq.const_mul (1+2 * |s|+2*(1+|s|)^3)
    rw [mul_zero] at h
    exact h.congr fun n=>by ring
  have hexp_lim:Tendsto (fun n:ℕ =>
     Complex.exp ((n:ℂ)*(wPot (ζn n s)-wPot z₀)+z262 n (ζn n s)))
    atTop (𝓝 (Complex.exp (-(z53 z₀/2)*(s:ℂ)^2))):=by
   have hsum:=hquad_lim.add hrem_lim
   rw [add_zero] at hsum
   exact (Complex.continuous_exp.tendsto _).comp hsum
  have hprod_lim:Tendsto (fun n:ℕ =>
     z182 (ζn n s) *
      (1+Complex.exp (-2*I*(Real.pi:ℂ)*(n:ℂ)*ζn n s)) *
      Complex.exp ((n:ℂ)*(wPot (ζn n s)-wPot z₀)+z262 n (ζn n s)))
    atTop (𝓝 (fLim s)):=by
   have h:=(hp_lim.mul hcos_lim).mul hexp_lim
   simpa [fLim] using h
  refine hprod_lim.congr' ?_
  obtain ⟨N0,hN0⟩:=exists_nat_gt ((max s 0)^2)
  filter_upwards [eventually_ge_atTop (max N0 1)] with n hn
  have hs_in:s ≤ -Real.sqrt (n:ℝ)*z₀.im:=by
   have hsq:max s 0 ≤ Real.sqrt (n:ℝ):=by
    have h1':(max s 0)^2< (n:ℝ):=
     lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
    have h2':(max s 0)^2 ≤ (Real.sqrt (n:ℝ))^2:=by
     rw [Real.sq_sqrt (Nat.cast_nonneg n)];exact h1'.le
    nlinarith [le_max_right s 0,Real.sqrt_nonneg (n:ℝ)]
   have hle:s ≤ Real.sqrt (n:ℝ):=(le_max_left s 0).trans hsq
   nlinarith [hz₀_im_bd.2,Real.sqrt_nonneg (n:ℝ)]
  dsimp only [fn]
  rw [Set.indicator_of_mem (Set.mem_Iic.mpr hs_in)]

lemma saddle_potential_measurable : Measurable wPot := by
  unfold wPot
  fun_prop

lemma saddle_prefactor_measurable : Measurable z182 := by
  unfold z182
  fun_prop

lemma stirling_correction_measurable (n : ℕ) : Measurable (z262 n) := by
  unfold z262 z260 z261
  fun_prop

set_option maxHeartbeats 6000000 in
theorem z4
  (hlog_mul:∀ {a b:ℂ},0< a.re→ 0< b.re→ Complex.log (a*b)=Complex.log a+Complex.log b)
  (hrem_le:∀ {s:ℂ},0< s.re→ 2 ≤ ‖s‖→ ‖z260 s‖ ≤ 6 / ‖s‖)
  (hstirling:∀ {s:ℂ},0< s.re→ 2 ≤ ‖s‖ →
   Complex.Gamma s=((Real.sqrt (2*Real.pi):ℝ):ℂ) *
    Complex.exp ((s-1/2)*Complex.log s-s+z260 s))
  (hfac_stirling:∀ {m:ℕ},2 ≤ m →
   (m.factorial:ℂ)=((Real.sqrt (2*Real.pi):ℝ):ℂ) *
    Complex.exp (((m:ℂ)+1/2)*Complex.log (m:ℂ)-(m:ℂ)+z260 (m:ℂ)))
  (hdw:∀ {z:ℂ},0< z.re→ z.re< 27→ HasDerivAt wPot (dwPot z) z)
  (hd2w:∀ {z:ℂ},0< z.re→ z.re< 27→ HasDerivAt dwPot (z53 z) z)
  (hd3w:∀ {z:ℂ},0< z.re→ z.re< 27→ HasDerivAt z53 (z55 z) z)
  (hsaddle:∃ z₀:ℂ,
   ‖z₀-z284‖ ≤ 1/1000 ∧
   dwPot z₀=0 ∧
   (wPot z₀).re ≤ -227.4 ∧
   (1/4:ℝ) ≤ |Real.sin (wPot z₀).im| ∧
   (1/2:ℝ) ≤ (z53 z₀).re ∧
   ‖z53 z₀‖ ≤ 1)
  (hglobal:∀ {z₀:ℂ},(234/10:ℝ) ≤ z₀.re→ z₀.re ≤ (236/10:ℝ) →
   -4 ≤ z₀.im→ z₀.im ≤ -3→ dwPot z₀=0→ ∀ {y:ℝ},y ≤ 0 →
   (wPot ((z₀.re:ℂ)+(y:ℂ)*I)).re-(wPot z₀).re ≤
    if -37 ≤ y then -(y-z₀.im)^2/280 else -|y-z₀.im| / 10)
  (hhoriz:∀ {x x₀ y:ℝ},
   (234/10:ℝ) ≤ x→ x ≤ (236/10:ℝ) →
   (234/10:ℝ) ≤ x₀→ x₀ ≤ (236/10:ℝ) →
   |(wPot ((x:ℂ)+(y:ℂ)*I)).re-(wPot ((x₀:ℂ)+(y:ℂ)*I)).re| ≤
    120 * |x-x₀|)
  {z3:ℕ→ ℝ}
  (hF_vert:∀ {n M:ℕ},1 ≤ n→ M ≤ 27*n →
   Integrable (fun y:ℝ=>Z4.z88 n ((M:ℂ)+1/2+(y:ℂ)*I)) ∧
   ((z3 n:ℂ))=-(1/(2*(Real.pi:ℂ))) *
    ∫ y:ℝ,Z4.z88 n ((M:ℂ)+1/2+(y:ℂ)*I)) :
  (∃ C:ℝ,0< C∧∀ᶠ n:ℕ in atTop,|z3 n| ≤ C*Real.exp (-227.4*(n:ℝ))) ∧
  (∀ᶠ n:ℕ in atTop,z3 n≠0∨z3 (n+1)≠0):=by
 obtain ⟨z₀,hz₀_dist,hdw0,hw0_re,hw0_sin,hd2_re,hd2_norm⟩:=hsaddle
 have hz₀_re_bd:(2347/100:ℝ) ≤ z₀.re∧z₀.re ≤ (2349/100:ℝ):=by
  have hre:=(Complex.abs_re_le_norm (z₀-z284)).trans hz₀_dist
  have hzt:z284.re=23479/1000:=by unfold z284;simp;norm_num
  simp only [Complex.sub_re,hzt] at hre
  constructor <;> linarith [abs_le.mp hre]
 have hz₀_im_bd:(-34/10:ℝ) ≤ z₀.im∧z₀.im ≤ (-32/10:ℝ):=by
  have him:=(Complex.abs_im_le_norm (z₀-z284)).trans hz₀_dist
  have hzt:z284.im=-33282/10000:=by unfold z284;simp;norm_num
  simp only [Complex.sub_im,hzt] at him
  constructor <;> linarith [abs_le.mp him]
 let M:ℕ→ ℕ:=fun n=>Nat.floor (z₀.re*(n:ℝ))
 let x:ℕ→ ℝ:=fun n=>((M n:ℝ)+1/2)/(n:ℝ)
 have hM_le:∀ n:ℕ,M n ≤ 27*n:=fun n=>by
  have h1:(M n:ℝ) ≤ z₀.re*(n:ℝ):=Nat.floor_le (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])
  have h2:(M n:ℝ)< ((27*n+1:ℕ):ℝ):=by push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have h3:M n< 27*n+1:=by exact_mod_cast h2
  omega
 have hx_diff:∀ n:ℕ,1 ≤ n→ |x n-z₀.re| ≤ 1/(2*(n:ℝ)):=by
  intro n hn
  have hn_pos:(0:ℝ)< n:=Nat.cast_pos.mpr hn
  have hfl_le:(M n:ℝ) ≤ z₀.re*(n:ℝ):=Nat.floor_le (by nlinarith)
  have hfl_lt:z₀.re*(n:ℝ)< (M n:ℝ)+1:=Nat.lt_floor_add_one _
  rw [abs_le]
  have hx_sub:x n-z₀.re=((M n:ℝ)+1/2-z₀.re*(n:ℝ))/(n:ℝ):=by
   dsimp only [x];field_simp [hn_pos.ne']
  rw [hx_sub]
  constructor
  ·
   rw [show -(1/(2*(n:ℝ)))=(-1/2)/(n:ℝ) by ring,div_le_div_iff_of_pos_right hn_pos];linarith
  ·
   rw [show 1/(2*(n:ℝ))=(1/2)/(n:ℝ) by ring,div_le_div_iff_of_pos_right hn_pos];linarith
 have hx_strip:∀ n:ℕ,50 ≤ n→ (234/10:ℝ) ≤ x n∧x n ≤ (236/10:ℝ):=by
  intro n hn
  have hn50:(50:ℝ) ≤ n:=by exact_mod_cast hn
  have hd:=(hx_diff n (by omega)).trans (show 1/(2*(n:ℝ)) ≤ 1/100 by
   exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
  constructor <;> linarith [abs_le.mp hd,hz₀_re_bd.1,hz₀_re_bd.2]
 let ζn:ℕ→ ℝ→ ℂ:=fun n s=>(x n:ℂ)+((z₀.im+s/Real.sqrt (n:ℝ):ℝ):ℂ)*I
 let fn:ℕ→ ℝ→ ℂ:=fun n s =>
  Set.indicator (Set.Iic (-Real.sqrt (n:ℝ)*z₀.im)) (fun s =>
   z182 (ζn n s) *
    (1+Complex.exp (-2*I*(Real.pi:ℂ)*(n:ℂ)*ζn n s)) *
    Complex.exp ((n:ℂ)*(wPot (ζn n s)-wPot z₀)+z262 n (ζn n s))) s
 let J:ℕ→ ℂ:=fun n=>∫ s:ℝ,fn n s
 have hF_eq_J:∀ n:ℕ,50 ≤ n →
   z3 n =
    -(Real.sqrt (n:ℝ)/(Real.pi*(n:ℝ)^7)) *
     Real.exp ((n:ℝ)*(wPot z₀).re) *
     (Complex.exp (I*(((n:ℝ)*(wPot z₀).im:ℝ):ℂ))*J n).re:=
  saddle_contour_identity hlog_mul hstirling hfac_stirling hF_vert z₀ M hM_le hx_strip
 let Cdom:ℝ:=‖z180‖*24*Real.exp 64
 have hdom_bd:∀ n:ℕ,50 ≤ n→ ∀ s:ℝ,
   ‖fn n s‖ ≤ Cdom*(Real.exp (-(s^2)/280)+Real.exp (-|s| / 10)):=
  saddle_domination hrem_le hglobal hhoriz z₀ hz₀_re_bd hz₀_im_bd hdw0 x hx_diff hx_strip
 let fLim:ℝ→ ℂ:=fun s=>z182 z₀*Complex.exp (-(z53 z₀/2)*(s:ℂ)^2)
 have hpt_lim:∀ s:ℝ,Tendsto (fun n:ℕ=>fn n s) atTop (𝓝 (fLim s)):=
  saddle_pointwise_limit hrem_le hdw hd2w hd3w z₀ hz₀_re_bd hz₀_im_bd hdw0 x hx_diff hx_strip hd2_norm
 have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fn (n+50)) volume := by
  intro n
  let m : ℕ := n + 50
  have hζ : Measurable (ζn m) := by
    dsimp only [ζn]
    fun_prop
  have ha : Measurable (fun s : ℝ => z182 (ζn m s)) := saddle_prefactor_measurable.comp hζ
  have hb : Measurable (fun s : ℝ => 1+Complex.exp (-2*I*(Real.pi:ℂ)*(m:ℂ)*ζn m s)) := by
    fun_prop
  have hw : Measurable (fun s : ℝ => wPot (ζn m s)) := saddle_potential_measurable.comp hζ
  have hr : Measurable (fun s : ℝ => z262 m (ζn m s)) := (stirling_correction_measurable m).comp hζ
  have hc : Measurable (fun s : ℝ => Complex.exp ((m:ℂ)*(wPot (ζn m s)-wPot z₀)+z262 m (ζn m s))) :=
    ((hw.sub_const _).const_mul (m:ℂ) |>.add hr).cexp
  exact (((ha.mul hb).mul hc).indicator measurableSet_Iic).aestronglyMeasurable
 have hJ_lim:Tendsto J atTop (𝓝 (∫ s:ℝ,fLim s)):=by
  rw [← tendsto_add_atTop_iff_nat 50]
  exact tendsto_integral_of_dominated_convergence
   (fun s=>Cdom*(Real.exp (-(s^2)/280)+Real.exp (-|s| / 10)))
   hmeas (z106 Cdom)
   (fun n=>Filter.Eventually.of_forall fun s=>hdom_bd (n+50) (by omega) s)
   (Filter.Eventually.of_forall fun s=>(hpt_lim s).comp (tendsto_add_atTop_nat 50))
 set L₀:ℂ:=∫ s:ℝ,fLim s
 have hL0_eq:L₀=z182 z₀*(((Real.pi:ℂ)/(z53 z₀/2))^(1/2:ℂ)):=by
  dsimp only [L₀,fLim]
  rw [integral_const_mul]
  congr 1
  have hb_re:0< (z53 z₀/2).re:=by
   rw [Complex.div_ofNat_re];linarith
  exact integral_gaussian_complex hb_re
 have hL0_ne:L₀≠0:=by
  rw [hL0_eq]
  refine mul_ne_zero (z183 (by linarith [hz₀_re_bd.1])) ?_
  have hdiv_ne:(Real.pi:ℂ)/(z53 z₀/2)≠0:=by
   refine div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) ?_
   intro h0
   have:=congr_arg Complex.re h0
   rw [Complex.div_ofNat_re,Complex.zero_re] at this
   linarith
  rw [Complex.cpow_def_of_ne_zero hdiv_ne]
  exact Complex.exp_ne_zero _
 constructor
 ·
  refine ⟨‖L₀‖+1,by positivity,?_⟩
  have hJ_bd:∀ᶠ n:ℕ in atTop,‖J n‖ ≤ ‖L₀‖+1:=by
   have h1':=(Metric.tendsto_atTop.mp hJ_lim) 1 zero_lt_one
   obtain ⟨N0,hN0⟩:=h1'
   filter_upwards [eventually_ge_atTop N0] with n hn
   have hd:‖J n-L₀‖ < 1:=by simpa [dist_eq_norm] using hN0 n hn
   have htri:=norm_sub_norm_le (J n) L₀
   linarith
  filter_upwards [eventually_ge_atTop 50,hJ_bd] with n hn hJn
  rw [hF_eq_J n hn,abs_mul,abs_mul,abs_neg,abs_of_pos (by positivity),
   abs_of_pos (Real.exp_pos _)]
  have hpref_le:Real.sqrt (n:ℝ)/(Real.pi*(n:ℝ)^7) ≤ 1:=by
   have hn1:(1:ℝ) ≤ n:=by exact_mod_cast (show 1 ≤ n by omega)
   have hsq:Real.sqrt (n:ℝ) ≤ (n:ℝ):=by
    have:(Real.sqrt (n:ℝ))^2 ≤ (n:ℝ)^2:=by rw [Real.sq_sqrt (by linarith)];nlinarith
    nlinarith [Real.sqrt_nonneg (n:ℝ)]
   have hpow:(n:ℝ) ≤ Real.pi*(n:ℝ)^7:=by
    have h1':(n:ℝ) ≤ (n:ℝ)^7:=le_self_pow₀ hn1 (by norm_num)
    nlinarith [Real.two_le_pi]
   exact (div_le_one (by positivity)).mpr (hsq.trans hpow)
  have hre_le:|(Complex.exp (I*(((n:ℝ)*(wPot z₀).im:ℝ):ℂ))*J n).re| ≤ ‖L₀‖+1:=by
   refine (Complex.abs_re_le_norm _).trans ?_
   rw [norm_mul,Complex.norm_exp]
   have hre0:(I*(((n:ℝ)*(wPot z₀).im:ℝ):ℂ)).re=0:=by simp
   rw [hre0,Real.exp_zero,one_mul]
   exact hJn
  have hexp_le:Real.exp ((n:ℝ)*(wPot z₀).re) ≤ Real.exp (-227.4*(n:ℝ)):=by
   refine Real.exp_le_exp.mpr ?_
   nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  calc
   Real.sqrt (n:ℝ)/(Real.pi*(n:ℝ)^7)*Real.exp ((n:ℝ)*(wPot z₀).re) *
     |(Complex.exp (I*(((n:ℝ)*(wPot z₀).im:ℝ):ℂ))*J n).re|
    ≤ 1*Real.exp (-227.4*(n:ℝ))*(‖L₀‖+1):=by
     refine mul_le_mul (mul_le_mul hpref_le hexp_le (Real.exp_pos _).le zero_le_one)
      hre_le (abs_nonneg _) (by positivity)
   _=(‖L₀‖+1)*Real.exp (-227.4*(n:ℝ)):=by ring
 ·
  set r:ℝ:=‖L₀‖
  have hr:0< r:=norm_pos_iff.mpr hL0_ne
  obtain ⟨N0,hN0⟩:=Metric.tendsto_atTop.mp hJ_lim (r/16) (by positivity)
  filter_upwards [eventually_ge_atTop (max N0 50)] with n hn
  by_contra hboth
  push Not at hboth
  obtain ⟨hFn,hFn1⟩:=hboth
  have hn50:50 ≤ n:=le_trans (le_max_right _ _) hn
  have hnN0:N0 ≤ n:=le_trans (le_max_left _ _) hn
  have hre_n:(Complex.exp (I*(((n:ℝ)*(wPot z₀).im:ℝ):ℂ))*J n).re=0:=by
   rw [hF_eq_J n hn50] at hFn
   have hc_ne:-(Real.sqrt (n:ℝ)/(Real.pi*(n:ℝ)^7))*Real.exp ((n:ℝ)*(wPot z₀).re)≠0:=by
    have:0< Real.sqrt (n:ℝ)/(Real.pi*(n:ℝ)^7)*Real.exp ((n:ℝ)*(wPot z₀).re):=by
     have:(0:ℝ)< n:=Nat.cast_pos.mpr (by omega)
     positivity
    linarith
   exact (mul_eq_zero.mp hFn).resolve_left hc_ne
  have hre_n1:(Complex.exp (I*((((n+1:ℕ):ℝ)*(wPot z₀).im:ℝ):ℂ))*J (n+1)).re=0:=by
   rw [hF_eq_J (n+1) (by omega)] at hFn1
   have hc_ne:-(Real.sqrt ((n+1:ℕ):ℝ)/(Real.pi*((n+1:ℕ):ℝ)^7)) *
     Real.exp (((n+1:ℕ):ℝ)*(wPot z₀).re)≠0:=by
    have:0< Real.sqrt ((n+1:ℕ):ℝ)/(Real.pi*((n+1:ℕ):ℝ)^7) *
      Real.exp (((n+1:ℕ):ℝ)*(wPot z₀).re):=by positivity
    linarith
   exact (mul_eq_zero.mp hFn1).resolve_left hc_ne
  set θ : ℝ:=(wPot z₀).im
  set w:ℂ:=Complex.exp (I*(((n:ℝ)*θ : ℝ):ℂ))*L₀
  have hw_norm:‖w‖=r:=by
   dsimp only [w,r]
   rw [norm_mul,Complex.norm_exp]
   have:(I*(((n:ℝ)*θ : ℝ):ℂ)).re=0:=by simp
   rw [this,Real.exp_zero,one_mul]
  have hw_re_lt:|w.re| < r/16:=by
   have hdiff:w.re=(Complex.exp (I*(((n:ℝ)*θ : ℝ):ℂ))*(L₀-J n)).re:=by
    rw [mul_sub,Complex.sub_re,hre_n,sub_zero]
   rw [hdiff]
   calc
    |(Complex.exp (I*(((n:ℝ)*θ : ℝ):ℂ))*(L₀-J n)).re|
     ≤ ‖Complex.exp (I*(((n:ℝ)*θ : ℝ):ℂ))*(L₀-J n)‖:=Complex.abs_re_le_norm _
    _=‖J n-L₀‖:=by
      rw [norm_mul,Complex.norm_exp,show (I*(((n:ℝ)*θ : ℝ):ℂ)).re=0 by simp,
       Real.exp_zero,one_mul,norm_sub_rev]
    _< r/16:=by simpa [dist_eq_norm] using hN0 n hnN0
  have hw_rot_lt:|(Complex.exp (I*(θ : ℂ))*w).re| < r/16:=by
   have hrot:Complex.exp (I*(θ : ℂ))*w =
     Complex.exp (I*((((n+1:ℕ):ℝ)*θ : ℝ):ℂ))*L₀:=by
    dsimp only [w]
    rw [← mul_assoc,← Complex.exp_add]
    congr 2;push_cast;ring
   have hdiff:(Complex.exp (I*(θ : ℂ))*w).re =
     (Complex.exp (I*((((n+1:ℕ):ℝ)*θ : ℝ):ℂ))*(L₀-J (n+1))).re:=by
    rw [hrot,mul_sub,Complex.sub_re,hre_n1,sub_zero]
   rw [hdiff]
   calc
    |(Complex.exp (I*((((n+1:ℕ):ℝ)*θ : ℝ):ℂ))*(L₀-J (n+1))).re|
     ≤ ‖Complex.exp (I*((((n+1:ℕ):ℝ)*θ : ℝ):ℂ))*(L₀-J (n+1))‖:=Complex.abs_re_le_norm _
    _=‖J (n+1)-L₀‖:=by
      rw [norm_mul,Complex.norm_exp,show (I*((((n+1:ℕ):ℝ)*θ : ℝ):ℂ)).re=0 by simp,
       Real.exp_zero,one_mul,norm_sub_rev]
    _< r/16:=by simpa [dist_eq_norm] using hN0 (n+1) (by omega)
  have hrot_re:(Complex.exp (I*(θ : ℂ))*w).re=Real.cos θ*w.re-Real.sin θ*w.im:=by
   rw [Complex.mul_re,show I*(θ : ℂ)=(θ : ℂ)*I by ring,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  have hsin_im:|Real.sin θ| * |w.im| < r/8:=by
   have heq:Real.sin θ*w.im=Real.cos θ*w.re-(Complex.exp (I*(θ : ℂ))*w).re:=by
    linarith [hrot_re]
   calc
    |Real.sin θ| * |w.im|=|Real.sin θ*w.im|:=(abs_mul _ _).symm
    _=|Real.cos θ*w.re-(Complex.exp (I*(θ : ℂ))*w).re|:=by rw [heq]
    _ ≤ |Real.cos θ*w.re|+|(Complex.exp (I*(θ : ℂ))*w).re|:=abs_sub _ _
    _ ≤ |w.re|+|(Complex.exp (I*(θ : ℂ))*w).re|:=by
      rw [abs_mul]
      have hcos1:|Real.cos θ| ≤ 1:=Real.abs_cos_le_one θ
      nlinarith [abs_nonneg w.re]
    _< r/8:=by linarith
  have hw_im_lt:|w.im| < r/2:=by
   have:(1/4:ℝ) * |w.im| < r/8:=lt_of_le_of_lt (mul_le_mul_of_nonneg_right hw0_sin (abs_nonneg _)) hsin_im
   linarith
  have hsq_eq:r^2=w.re^2+w.im^2:=by
   rw [← hw_norm,Complex.sq_norm,Complex.normSq_apply];ring
  have hre_sq:w.re^2< (r/16)^2:=by
   rw [← sq_abs];exact sq_lt_sq' (by linarith [abs_nonneg w.re]) hw_re_lt
  have him_sq:w.im^2< (r/2)^2:=by
   rw [← sq_abs];exact sq_lt_sq' (by linarith [abs_nonneg w.im]) hw_im_lt
  nlinarith
end Laplace
end Z5
theorem zudilin_irrationality_main :
  ({5,7,9,11} ∩ { a:ℂ | ∃ x:ℝ,Irrational x∧riemannZeta a=(x:ℂ) }).Nonempty:=by
 by_contra hne
 have hnot_irr:∀ k:ℕ,(k:ℂ)∈({5,7,9,11}:Set ℂ)→ 2 ≤ k →
   ¬ Irrational (Z4.z285 k):=by
  intro k hk hk2 hirr
  exact hne ⟨(k:ℂ),hk,Z4.z285 k,hirr,
   Z4.z251 hk2⟩
 have hrat_of:∀ x:ℝ,¬ Irrational x→ ∃ q:ℚ,(q:ℝ)=x:=by
  intro x hx
  unfold Irrational at hx
  push Not at hx
  exact hx
 obtain ⟨q5,hq5⟩:=hrat_of _ (hnot_irr 5 (by simp) (by omega))
 obtain ⟨q7,hq7⟩:=hrat_of _ (hnot_irr 7 (by simp) (by omega))
 obtain ⟨q9,hq9⟩:=hrat_of _ (hnot_irr 9 (by simp) (by omega))
 obtain ⟨q11,hq11⟩:=hrat_of _ (hnot_irr 11 (by simp) (by omega))
 let Q:ℕ:=q5.den*q7.den*q9.den*q11.den
 have hQ_pos:0< Q:=by
  have h5:=q5.den_pos;have h7:=q7.den_pos;have h9:=q9.den_pos;have h11:=q11.den_pos
  positivity
 have hQ_mul:∀ q:ℚ,q.den ∣ Q→ ∃ m:ℤ,(Q:ℝ)*(q:ℝ)=(m:ℝ):=by
  intro q hdvd
  rcases hdvd with ⟨c,hc⟩
  refine ⟨(c:ℤ)*q.num,?_⟩
  have hq:(q:ℝ)=(q.num:ℝ)/(q.den:ℝ):=by exact_mod_cast (Rat.num_div_den q).symm
  have hden:(q.den:ℝ)≠0:=Nat.cast_ne_zero.mpr q.den_pos.ne'
  rw [hc,hq];push_cast;field_simp [hden]
 obtain ⟨m5,hm5⟩:=hQ_mul q5 ⟨q7.den*q9.den*q11.den,by dsimp only [Q];ring⟩
 obtain ⟨m7,hm7⟩:=hQ_mul q7 ⟨q5.den*q9.den*q11.den,by dsimp only [Q];ring⟩
 obtain ⟨m9,hm9⟩:=hQ_mul q9 ⟨q5.den*q7.den*q11.den,by dsimp only [Q];ring⟩
 obtain ⟨m11,hm11⟩:=hQ_mul q11 ⟨q5.den*q7.den*q9.den,by dsimp only [Q];ring⟩
 let Phi:ℕ→ ℕ:=fun n=>∏ p∈Nat.primesLE (33*n),p^Z2.z168 n p
 have hPhi_pos:∀ n:ℕ,0< Phi n:=fun n =>
  Finset.prod_pos fun p hp=>pow_pos (Nat.mem_primesLE.mp hp).2.pos _
 have hone_le:∀ n:ℕ,1 ≤ n→ Z4.z3 n≠0 →
   (1:ℝ) ≤ (Q:ℝ)*((Z4.D_B n:ℝ)/(Phi n:ℝ)) * |Z4.z3 n|:=by
  intro n hn hFn
  obtain ⟨a0,a5,a7,a9,a11,hlin⟩:=Z4.z72
   Z2.z168
   (fun n' p hpos y hy0 hy1=>Z2.z173 n' p hpos hy0 hy1) hn
  let K:ℤ:=a5*m5+a7*m7+a9*m9+a11*m11-(Q:ℤ)*a0
  have hK_eq:(Q:ℝ)*((Z4.D_B n:ℝ)/(Phi n:ℝ))*Z4.z3 n=(K:ℝ):=by
   have h1:(Q:ℝ)*(((Z4.D_B n:ℝ)/(Phi n:ℝ))*Z4.z3 n) =
     (Q:ℝ)*((a5:ℝ)*Z4.z285 5+(a7:ℝ)*Z4.z285 7 +
      (a9:ℝ)*Z4.z285 9+(a11:ℝ)*Z4.z285 11-(a0:ℝ)):=by
    rw [hlin]
   rw [mul_assoc,h1,← hq5,← hq7,← hq9,← hq11]
   dsimp only [K];push_cast
   linear_combination (a5:ℝ)*hm5+(a7:ℝ)*hm7+(a9:ℝ)*hm9+(a11:ℝ)*hm11
  have hK_ne:K≠0:=by
   intro h0
   have hKr:(K:ℝ)=0:=by exact_mod_cast h0
   rw [hKr] at hK_eq
   have hQr:(Q:ℝ)≠0:=Nat.cast_ne_zero.mpr hQ_pos.ne'
   have hDBr:(Z4.D_B n:ℝ)≠0:=Nat.cast_ne_zero.mpr (Z4.z2 n).ne'
   have hPhir:(Phi n:ℝ)≠0:=Nat.cast_ne_zero.mpr (hPhi_pos n).ne'
   exact mul_ne_zero (mul_ne_zero hQr (div_ne_zero hDBr hPhir)) hFn hK_eq
  have hK_abs:(1:ℝ) ≤ |(K:ℝ)|:=by
   have h1:(1:ℤ) ≤ |K|:=Int.one_le_abs hK_ne
   exact_mod_cast h1
  rw [← hK_eq,abs_mul,abs_mul,abs_of_pos (Nat.cast_pos.mpr hQ_pos),
   abs_of_pos (div_pos (Nat.cast_pos.mpr (Z4.z2 n))
    (Nat.cast_pos.mpr (hPhi_pos n)))] at hK_abs
  exact hK_abs
 have hpsi_ev:=Z1.z246 (1/10000) (by norm_num)
 have hpsi_mul:∀ c:ℕ,0< c →
   ∀ᶠ n:ℕ in Filter.atTop,
    Real.log (Nat.lcmUpto (c*n):ℝ) ≤ (1+1/10000:ℝ)*((c:ℝ)*(n:ℝ)):=by
  intro c hc
  have ht:Filter.Tendsto (fun n:ℕ=>((c*n:ℕ):ℝ)) Filter.atTop Filter.atTop:=by
   have h1:Filter.Tendsto (fun n:ℕ=>(c:ℝ)*(n:ℝ)) Filter.atTop Filter.atTop:=
    Filter.Tendsto.const_mul_atTop (Nat.cast_pos.mpr hc) tendsto_natCast_atTop_atTop
   exact h1.congr fun n=>by push_cast;rfl
  filter_upwards [ht.eventually hpsi_ev] with n hn
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  simpa [Nat.cast_mul] using hn
 have hlog_DB:∀ᶠ n:ℕ in Filter.atTop,
   Real.log (Z4.D_B n:ℝ) ≤ (40305/100:ℝ)*(n:ℝ):=by
  filter_upwards [hpsi_mul 35 (by omega),hpsi_mul 34 (by omega),hpsi_mul 33 (by omega)] with n h35 h34 h33
  have h35p:(Nat.lcmUpto (35*n):ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.lcmUpto_pos _).ne'
  have h34p:(Nat.lcmUpto (34*n):ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.lcmUpto_pos _).ne'
  have h33p:(Nat.lcmUpto (33*n):ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.lcmUpto_pos _).ne'
  have hlog_eq:Real.log (Z4.D_B n:ℝ) =
    3*Real.log (Nat.lcmUpto (35*n):ℝ)+Real.log (Nat.lcmUpto (34*n):ℝ) +
     8*Real.log (Nat.lcmUpto (33*n):ℝ):=by
   unfold Z4.D_B
   push_cast
   rw [Real.log_mul (mul_ne_zero (pow_ne_zero 3 h35p) h34p) (pow_ne_zero 8 h33p),
    Real.log_mul (pow_ne_zero 3 h35p) h34p,Real.log_pow,Real.log_pow]
   push_cast;ring
  rw [hlog_eq]
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]
 have hlog_Phi:∀ᶠ n:ℕ in Filter.atTop,(176:ℝ)*(n:ℝ) ≤ Real.log (Phi n:ℝ):=by
  filter_upwards [Z2.z121 Z1.z269] with n hn
  have hlog_eq:Real.log (Phi n:ℝ) =
    ∑ p∈Nat.primesLE (33*n),(Z2.z168 n p:ℝ)*Real.log (p:ℝ):=by
   dsimp only [Phi]
   rw [Nat.cast_prod,Real.log_prod (fun p hp=>Nat.cast_ne_zero.mpr (pow_pos (Nat.mem_primesLE.mp hp).2.pos _).ne')]
   refine Finset.sum_congr rfl fun p _=>by rw [Nat.cast_pow,Real.log_pow]
  rw [hlog_eq];exact hn
 obtain ⟨⟨C,hC_pos,hF_bd⟩,hF_ne⟩:=Z5.z4
  Z5.z125
  Z5.z143
  Z5.z49
  Z5.z131
  Z5.z100
  Z5.z95
  Z5.z94
  Z5.z73
  Z5.z249
  Z5.z250
  (fun hn hM=>Z4.z7
   Z3.z115 hn hM)
 have hsmall_exp:∀ᶠ n:ℕ in Filter.atTop,
   (Q:ℝ)*C*Real.exp (-(35/100:ℝ)*(n:ℝ))< 1:=by
  have ht1:Filter.Tendsto (fun n:ℕ=>-(35/100:ℝ)*(n:ℝ)) Filter.atTop Filter.atBot:=
   Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_natCast_atTop_atTop
  have ht2:Filter.Tendsto (fun n:ℕ=>(Q:ℝ)*C*Real.exp (-(35/100:ℝ)*(n:ℝ)))
    Filter.atTop (nhds 0):=by
   simpa using (Real.tendsto_exp_atBot.comp ht1).const_mul ((Q:ℝ)*C)
  exact ht2.eventually (gt_mem_nhds zero_lt_one)
 have hgood:∀ᶠ n:ℕ in Filter.atTop,
   1 ≤ n ∧
   (Q:ℝ)*((Z4.D_B n:ℝ)/(Phi n:ℝ)) * |Z4.z3 n| < 1:=by
  filter_upwards [Filter.eventually_ge_atTop (1:ℕ),hlog_DB,hlog_Phi,hF_bd,hsmall_exp] with
   n hn hDB hPhi hF hexp
  refine ⟨hn,?_⟩
  have hDBp:(0:ℝ)< Z4.D_B n:=Nat.cast_pos.mpr (Z4.z2 n)
  have hPhip:(0:ℝ)< Phi n:=Nat.cast_pos.mpr (hPhi_pos n)
  have hratio:(Z4.D_B n:ℝ)/(Phi n:ℝ) ≤ Real.exp ((22705/100:ℝ)*(n:ℝ)):=by
   rw [← Real.exp_log hDBp,← Real.exp_log hPhip,← Real.exp_sub]
   exact Real.exp_le_exp.mpr (by linarith)
  have hprod_le:(Q:ℝ)*((Z4.D_B n:ℝ)/(Phi n:ℝ)) * |Z4.z3 n| ≤
    (Q:ℝ)*C*Real.exp (-(35/100:ℝ)*(n:ℝ)):=by
   calc
    (Q:ℝ)*((Z4.D_B n:ℝ)/(Phi n:ℝ)) * |Z4.z3 n|
     ≤ (Q:ℝ)*Real.exp ((22705/100:ℝ)*(n:ℝ))*(C*Real.exp (-227.4*(n:ℝ))):=by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg Q)) hF (abs_nonneg _) (by positivity)
    _=(Q:ℝ)*C*(Real.exp ((22705/100:ℝ)*(n:ℝ))*Real.exp (-227.4*(n:ℝ))):=by ring
    _=(Q:ℝ)*C*Real.exp (-(35/100:ℝ)*(n:ℝ)):=by
      rw [← Real.exp_add];congr 2;ring
  exact hprod_le.trans_lt hexp
 have hgood_succ:∀ᶠ n:ℕ in Filter.atTop,
   (1 ≤ n+1 ∧
    (Q:ℝ)*((Z4.D_B (n+1):ℝ)/(Phi (n+1):ℝ)) *
     |Z4.z3 (n+1)| < 1):=
  (Filter.tendsto_add_atTop_nat 1).eventually hgood
 obtain ⟨n,⟨hn1,hlt0⟩,⟨hn2,hlt1⟩,hne_or⟩:=(hgood.and (hgood_succ.and hF_ne)).exists
 rcases hne_or with h0 | h1
 ·
  linarith [hone_le n hn1 h0]
 ·
  linarith [hone_le (n+1) hn2 h1]


theorem finite_window :
    Irrational (riemannZeta 5).re ∨ Irrational (riemannZeta 7).re ∨
    Irrational (riemannZeta 9).re ∨ Irrational (riemannZeta 11).re := by
  obtain ⟨z, hz, x, hx, hzx⟩ := zudilin_irrationality_main
  have hr : (riemannZeta z).re = x := by rw [hzx, Complex.ofReal_re]
  have hi : Irrational (riemannZeta z).re := by
    rw [hr]
    exact hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr (Or.inl hi))
  · exact Or.inr (Or.inr (Or.inr hi))

end PolylogZudilin

