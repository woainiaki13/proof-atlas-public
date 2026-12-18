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

import Conjectures.Goldbach.PolylogBeukersTangHypergeometricIrrationality.FwB

namespace PolylogZudilin
namespace Z4
open scoped BigOperators
open Finset Polynomial Complex MeasureTheory
lemma z128 {ι : Type*} (s:Finset ι) (f:ι→ Polynomial ℚ) {N:ℕ}
  (hN:0< N) (h:∀ i∈s,(f i).natDegree< N) :
  (∑ i∈s,f i).natDegree< N:=by
 classical
 induction s using Finset.induction with
 | empty=>simpa using hN
 | insert a s ha ih =>
  rw [Finset.sum_insert ha]
  exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
   (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi=>h i (Finset.mem_insert_of_mem hi)))
theorem z11 {n:ℕ} (hn:1 ≤ n) :
  z10 n =
   ∑ m∈Finset.Icc (2*n) (35*n),
    ∑ i∈Finset.Icc 1 (z174 n m),
     C (z32 n i m)*(X+C (m:ℚ))^(z174 n m-i)*z18 n m:=by
 let H:Polynomial ℚ:=z10 n -
  ∑ m∈Finset.Icc (2*n) (35*n),
   ∑ i∈Finset.Icc 1 (z174 n m),
    C (z32 n i m)*(X+C (m:ℚ))^(z174 n m-i)*z18 n m
 suffices hH:H=0 by exact sub_eq_zero.mp hH
 have hdeg_H:H.natDegree< (z13 n).natDegree:=by
  rw [z17 n hn]
  have hdeg_P:(z10 n).natDegree< 240*n+10:=by
   have:=z12 n;omega
  have hdeg_sum:(∑ m∈Finset.Icc (2*n) (35*n),
    ∑ i∈Finset.Icc 1 (z174 n m),
     C (z32 n i m)*(X+C (m:ℚ))^(z174 n m-i)*z18 n m).natDegree <
    240*n+10:=by
   refine z128 _ _ (by omega) fun m _=>?_
   refine z128 _ _ (by omega) fun i hi=>?_
   rcases Finset.mem_Icc.mp hi with ⟨hi1,himk⟩
   have h1:(C (z32 n i m)*(X+C (m:ℚ))^(z174 n m-i)*z18 n m).natDegree ≤
     (z174 n m-i)+(z18 n m).natDegree:=by
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h2:(C (z32 n i m)*(X+C (m:ℚ))^(z174 n m-i)).natDegree ≤
      z174 n m-i:=
     (Polynomial.natDegree_C_mul_le _ _).trans (by
      rw [(Polynomial.monic_X_add_C _).natDegree_pow,Polynomial.natDegree_X_add_C,mul_one])
    omega
   rw [z20 n m hn] at h1
   have hmk10:=z177 n m
   omega
  exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hdeg_P hdeg_sum)
 have hdvd_Q:z13 n ∣ H:=by
  rw [z15 n hn]
  refine Finset.prod_dvd_of_coprime ?_ ?_
  ·
   intro m1 _ m2 _ hne
   refine IsCoprime.pow ?_
   have hsub:((m1:ℚ)-(m2:ℚ))≠0:=
    sub_ne_zero.mpr (by exact_mod_cast hne)
   refine ⟨C (((m1:ℚ)-(m2:ℚ))⁻¹),-C (((m1:ℚ)-(m2:ℚ))⁻¹),?_⟩
   have h1:C (((m1:ℚ)-(m2:ℚ))⁻¹)*(X+C (m1:ℚ)) +
     -C (((m1:ℚ)-(m2:ℚ))⁻¹)*(X+C (m2:ℚ)) =
     C (((m1:ℚ)-(m2:ℚ))⁻¹*((m1:ℚ)-(m2:ℚ))):=by
    rw [C_mul,map_sub];ring
   rw [h1,inv_mul_cancel₀ hsub,map_one]
  ·
   intro m hm
   have hmlo:=(Finset.mem_Icc.mp hm).1
   have hmhi:=(Finset.mem_Icc.mp hm).2
   have hother:∀ m'∈(Finset.Icc (2*n) (35*n)).erase m,
     (X+C (m:ℚ))^(z174 n m) ∣
      (∑ i∈Finset.Icc 1 (z174 n m'),
       C (z32 n i m')*(X+C (m':ℚ))^(z174 n m'-i)*z18 n m'):=by
    intro m' hm'
    refine Finset.dvd_sum fun i _=>?_
    refine dvd_mul_of_dvd_right ?_ _
    have hne:m≠m':=Ne.symm (Finset.mem_erase.mp hm').1
    have hmul:(X+C (m':ℚ))^(z174 n m')*z18 n m'=z13 n:=
     (z14 n m').symm
    have hdvd_prod:(X+C (m:ℚ))^(z174 n m) ∣ z13 n:=by
     rw [z14 n m];exact dvd_mul_right _ _
    rw [← hmul] at hdvd_prod
    have hcop:IsCoprime ((X+C (m:ℚ))^(z174 n m)) ((X+C (m':ℚ))^(z174 n m')):=by
     refine IsCoprime.pow ?_
     have hsub:((m:ℚ)-(m':ℚ))≠0:=sub_ne_zero.mpr (by exact_mod_cast hne)
     refine ⟨C (((m:ℚ)-(m':ℚ))⁻¹),-C (((m:ℚ)-(m':ℚ))⁻¹),?_⟩
     have h1:C (((m:ℚ)-(m':ℚ))⁻¹)*(X+C (m:ℚ)) +
       -C (((m:ℚ)-(m':ℚ))⁻¹)*(X+C (m':ℚ)) =
       C (((m:ℚ)-(m':ℚ))⁻¹*((m:ℚ)-(m':ℚ))):=by
      rw [C_mul,map_sub];ring
     rw [h1,inv_mul_cancel₀ hsub,map_one]
    exact hcop.dvd_of_dvd_mul_left hdvd_prod
   have hH_split:H=(z10 n -
     (∑ i∈Finset.Icc 1 (z174 n m),
      C (z32 n i m)*(X+C (m:ℚ))^(z174 n m-i)*z18 n m)) -
     ∑ m'∈(Finset.Icc (2*n) (35*n)).erase m,
      ∑ i∈Finset.Icc 1 (z174 n m'),
       C (z32 n i m')*(X+C (m':ℚ))^(z174 n m'-i)*z18 n m':=by
    dsimp only [H]
    rw [← Finset.add_sum_erase _ _ hm]
    ring
   rw [hH_split]
   refine dvd_sub ?_ (Finset.dvd_sum hother)
   set Dpoly:Polynomial ℚ:=z10 n -
    ∑ i∈Finset.Icc 1 (z174 n m),
     C (z32 n i m)*(X+C (m:ℚ))^(z174 n m-i)*z18 n m
   have hX_dvd:X^(z174 n m) ∣ Dpoly.comp (X-C (m:ℚ)):=by
    refine z26 fun d hd=>?_
    have hcomp:Dpoly.comp (X-C (m:ℚ)) =
      (z10 n).comp (X-C (m:ℚ)) -
       (z18 n m).comp (X-C (m:ℚ)) *
        (∑ r∈Finset.range (z174 n m),
         C (z243 n m r)*X^r):=by
     dsimp only [Dpoly]
     rw [Polynomial.sub_comp,Polynomial.sum_comp]
     congr 1
     rw [Finset.mul_sum]
     refine Finset.sum_bij (fun i _=>z174 n m-i) ?_ ?_ ?_ ?_
     ·
      intro i hi;simp only [Finset.mem_Icc] at hi;simp only [Finset.mem_range];omega
     ·
      intro i1 hi1 i2 hi2 h;simp only [Finset.mem_Icc] at hi1 hi2;omega
     ·
      intro r hr;simp only [Finset.mem_range] at hr
      exact ⟨z174 n m-r,Finset.mem_Icc.mpr (by omega),by omega⟩
     ·
      intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨hi1,himk⟩
      simp only [Polynomial.mul_comp,Polynomial.pow_comp,Polynomial.add_comp,
       Polynomial.C_comp,Polynomial.X_comp,sub_add_cancel]
      unfold z32
      rw [if_pos ⟨hi1,himk⟩]
      ring
    rw [hcomp,Polynomial.coeff_sub]
    have hP_coeff:((z10 n).comp (X-C (m:ℚ))).coeff d =
      toPS ((z10 n).comp (X-C (m:ℚ))) d:=rfl
    rw [hP_coeff,← z209 hmhi]
    have hQ_coeff:((z18 n m).comp (X-C (m:ℚ)) *
      ∑ r∈Finset.range (z174 n m),
       C (z243 n m r)*X^r).coeff d =
      psMul (toPS ((z18 n m).comp (X-C (m:ℚ)))) (z243 n m) d:=by
     change toPS ((z18 n m).comp (X-C (m:ℚ)) *
      ∑ r∈Finset.range (z174 n m),C (z243 n m r)*X^r) d=_
     rw [z275]
     unfold psMul toPS
     refine Finset.sum_congr rfl fun r hr=>?_
     have hrd:r ≤ d:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
     congr 1
     rw [Polynomial.finsetSum_coeff]
     rw [Finset.sum_eq_single (d-r)]
     ·
      simp [Polynomial.coeff_C_mul_X_pow]
     ·
      intro s hs hne
      simp [Polynomial.coeff_C_mul_X_pow,Ne.symm hne]
     ·
      intro hnot
      exfalso;exact hnot (Finset.mem_range.mpr (by omega))
    rw [hQ_coeff,sub_self]
   rcases hX_dvd with ⟨R,hR⟩
   refine ⟨R.comp (X+C (m:ℚ)),?_⟩
   have hcomp_back:=congr_arg (fun p=>p.comp (X+C (m:ℚ))) hR
   simp only [Polynomial.comp_assoc,Polynomial.sub_comp,Polynomial.X_comp,Polynomial.C_comp, add_sub_cancel_right,Polynomial.comp_X,Polynomial.mul_comp,Polynomial.pow_comp] at hcomp_back
   exact hcomp_back
 rcases hdvd_Q with ⟨K,hK⟩
 by_contra hH0
 have hK0:K≠0:=by intro h0;subst h0;simp at hK;exact hH0 hK
 have hQ0:z13 n≠0:=(z16 n).ne_zero
 have hdeg_mul:H.natDegree=(z13 n).natDegree+K.natDegree:=by
  rw [hK,Polynomial.natDegree_mul hQ0 hK0]
 omega
theorem z265 {n:ℕ} (hn:1 ≤ n) :
  ∑ m∈Finset.Icc (2*n) (35*n),z32 n 1 m=0:=by
 have hpf:=z11 hn
 have hcoeff:=congr_arg (fun p=>p.coeff (240*n+9)) hpf
 have hLHS:(z10 n).coeff (240*n+9)=0:=
  Polynomial.coeff_eq_zero_of_natDegree_lt (by have:=z12 n;omega)
 rw [hLHS,Polynomial.finsetSum_coeff] at hcoeff
 have hterm:∀ m∈Finset.Icc (2*n) (35*n),
   (∑ i∈Finset.Icc 1 (z174 n m),
    C (z32 n i m)*(X+C (m:ℚ))^(z174 n m-i)*z18 n m).coeff
     (240*n+9)=z32 n 1 m:=by
  intro m hm
  rw [Polynomial.finsetSum_coeff]
  have hmk_pos:=z178 (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
  have hmk10:=z177 n m
  rw [Finset.sum_eq_single 1]
  ·
   have hmon:((X+C (m:ℚ))^(z174 n m-1)*z18 n m).Monic:=
    ((Polynomial.monic_X_add_C _).pow _).mul (z19 n m)
   have hdeg:((X+C (m:ℚ))^(z174 n m-1)*z18 n m).natDegree=240*n+9:=by
    rw [Polynomial.natDegree_mul (((Polynomial.monic_X_add_C _).pow _).ne_zero)
     (z19 n m).ne_zero,(Polynomial.monic_X_add_C _).natDegree_pow,
     Polynomial.natDegree_X_add_C,mul_one,z20 n m hn]
    omega
   rw [mul_assoc,Polynomial.coeff_C_mul,← hdeg,Polynomial.coeff_natDegree,hmon.leadingCoeff,
    mul_one]
  ·
   intro i hi hne
   rcases Finset.mem_Icc.mp hi with ⟨hi1,himk⟩
   have hi2:2 ≤ i:=by omega
   refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
   have h1:(C (z32 n i m)*(X+C (m:ℚ))^(z174 n m-i)*z18 n m).natDegree ≤
     (z174 n m-i)+(z18 n m).natDegree:=by
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h2:(C (z32 n i m)*(X+C (m:ℚ))^(z174 n m-i)).natDegree ≤
      z174 n m-i:=
     (Polynomial.natDegree_C_mul_le _ _).trans (by
      rw [(Polynomial.monic_X_add_C _).natDegree_pow,Polynomial.natDegree_X_add_C,mul_one])
    omega
   rw [z20 n m hn] at h1
   omega
  ·
   intro hnot;exfalso;exact hnot (Finset.mem_Icc.mpr ⟨le_rfl,hmk_pos⟩)
 rw [Finset.sum_congr rfl hterm] at hcoeff
 exact hcoeff.symm
theorem z35 {n i m:ℕ} (hlo:2*n ≤ m) (hhi:m ≤ 35*n) :
  z32 n i (37*n-m)=(-1:ℚ)^(i+1)*z32 n i m:=by
 have hm37:m ≤ 37*n:=by omega
 have hmk:z174 n (37*n-m)=z174 n m:=z179 hm37
 unfold z32
 rw [hmk]
 split_ifs with h
 ·
  set m':=37*n-m
  have hP_symm:(z10 n).comp (C (-(37*n:ℕ):ℚ)-X)=-z10 n:=by
   unfold z10
   simp only [Polynomial.mul_comp,Polynomial.pow_comp,Polynomial.add_comp,Polynomial.C_comp,
    Polynomial.X_comp,Polynomial.prod_comp,Polynomial.sub_comp]
   have hL:C ((37*n:ℕ):ℚ)+C 2*(C (-(37*n:ℕ):ℚ)-X) =
     -(C ((37*n:ℕ):ℚ)+C 2*X):=by
    simp only [map_neg,map_ofNat];ring
   have hA:(∏ r∈Finset.Icc 1 (27*n),(C (-(37*n:ℕ):ℚ)-X-C (r:ℚ))) =
     C ((-1:ℚ)^(27*n)) *
      ∏ r∈Finset.Icc (37*n+1) (64*n),(X+C (r:ℚ)):=by
    have hbij:(∏ r∈Finset.Icc 1 (27*n),(C (-(37*n:ℕ):ℚ)-X-C (r:ℚ))) =
      ∏ r∈Finset.Icc (37*n+1) (64*n),(C (-1:ℚ)*(X+C (r:ℚ))):=by
     refine Finset.prod_bij (fun r _=>37*n+r) ?_ ?_ ?_ ?_
     ·
      intro r hr;simp only [Finset.mem_Icc] at hr ⊢;omega
     ·
      intro r1 _ r2 _ h;omega
     ·
      intro r hr;simp only [Finset.mem_Icc] at hr
      exact ⟨r-37*n,Finset.mem_Icc.mpr (by omega),by omega⟩
     ·
      intro r _
      simp only [Nat.cast_add,map_add,map_neg,map_one];ring
    rw [hbij,Finset.prod_mul_distrib,Finset.prod_const,Nat.card_Icc,
     show 64*n+1-(37*n+1)=27*n by omega,← C_pow]
   have hB:(∏ r∈Finset.Icc (37*n+1) (64*n),(C (-(37*n:ℕ):ℚ)-X+C (r:ℚ))) =
     C ((-1:ℚ)^(27*n)) *
      ∏ r∈Finset.Icc 1 (27*n),(X-C (r:ℚ)):=by
    have hbij:(∏ r∈Finset.Icc (37*n+1) (64*n),(C (-(37*n:ℕ):ℚ)-X+C (r:ℚ))) =
      ∏ r∈Finset.Icc 1 (27*n),(C (-1:ℚ)*(X-C (r:ℚ))):=by
     refine Finset.prod_bij (fun r _=>r-37*n) ?_ ?_ ?_ ?_
     ·
      intro r hr;simp only [Finset.mem_Icc] at hr ⊢;omega
     ·
      intro r1 hr1 r2 hr2 h;simp only [Finset.mem_Icc] at hr1 hr2;omega
     ·
      intro r hr;simp only [Finset.mem_Icc] at hr
      exact ⟨37*n+r,Finset.mem_Icc.mpr (by omega),by omega⟩
     ·
      intro r hr
      have hr1:37*n ≤ r:=by have:=(Finset.mem_Icc.mp hr).1;omega
      rw [Nat.cast_sub hr1];simp only [map_sub,map_neg,map_one];ring
    rw [hbij,Finset.prod_mul_distrib,Finset.prod_const,Nat.card_Icc,
     show 27*n+1-1=27*n by omega,← C_pow]
   rw [hL,hA,hB,mul_pow,mul_pow,← C_pow]
   have hsign:((-1:ℚ)^(27*n))^3*((-1:ℚ)^(27*n))^3=1:=by
    rw [← mul_pow,← pow_add,← two_mul,pow_mul];norm_num
   have hC:C (((-1:ℚ)^(27*n))^3)*C (((-1:ℚ)^(27*n))^3)=1:=by
    rw [← C_mul,hsign,map_one]
   linear_combination (C (z286 n)*-(C ((37*n:ℕ):ℚ)+C 2*X) *
    (∏ r∈Finset.Icc 1 (27*n),(X-C (r:ℚ)))^3 *
    (∏ r∈Finset.Icc (37*n+1) (64*n),(X+C (r:ℚ)))^3)*(hC-1)
  have hQ_wo_symm:(z18 n m).comp (C (-(37*n:ℕ):ℚ)-X) =
    C ((-1:ℚ)^(z174 n m))*z18 n m':=by
   unfold z18
   rw [Polynomial.prod_comp]
   have hterm:∀ u∈Finset.Icc 1 10,
     (∏ r∈(Finset.Icc ((1+u)*n) ((36-u)*n)).erase m,(X+C (r:ℚ))).comp
      (C (-(37*n:ℕ):ℚ)-X) =
     C ((-1:ℚ)^((35-2*u)*n+1 -
       (if (1+u)*n ≤ m∧m ≤ (36-u)*n then 1 else 0))) *
      ∏ r∈(Finset.Icc ((1+u)*n) ((36-u)*n)).erase m',(X+C (r:ℚ)):=by
    intro u hu
    have hu1:=(Finset.mem_Icc.mp hu).1
    have hu10:=(Finset.mem_Icc.mp hu).2
    have hsum_u:(1+u)*n+(36-u)*n=37*n:=by
     rw [← add_mul];congr 1;omega
    have hdiff_u:(36-u)*n-(1+u)*n=(35-2*u)*n:=by
     rw [← Nat.sub_mul];congr 1;omega
    have hle_u:(1+u)*n ≤ (36-u)*n:=Nat.mul_le_mul_right n (by omega)
    have hle37_u:(36-u)*n ≤ 37*n:=Nat.mul_le_mul_right n (by omega)
    rw [Polynomial.prod_comp]
    have hbij:(∏ r∈(Finset.Icc ((1+u)*n) ((36-u)*n)).erase m,
       (C (-(37*n:ℕ):ℚ)-X+C (r:ℚ))) =
      ∏ r∈(Finset.Icc ((1+u)*n) ((36-u)*n)).erase m',
       (C (-1:ℚ)*(X+C (r:ℚ))):=by
     refine Finset.prod_bij (fun r _=>37*n-r) ?_ ?_ ?_ ?_
     ·
      intro r hr
      rcases Finset.mem_erase.mp hr with ⟨hne,hrI⟩
      rcases Finset.mem_Icc.mp hrI with ⟨h1,h2⟩
      refine Finset.mem_erase.mpr ⟨by dsimp only [m'];omega,
       Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
     ·
      intro r1 hr1 r2 hr2 h
      have h1:=(Finset.mem_Icc.mp (Finset.mem_erase.mp hr1).2).2
      have h2:=(Finset.mem_Icc.mp (Finset.mem_erase.mp hr2).2).2
      omega
     ·
      intro r hr
      rcases Finset.mem_erase.mp hr with ⟨hne,hrI⟩
      rcases Finset.mem_Icc.mp hrI with ⟨h1,h2⟩
      refine ⟨37*n-r,Finset.mem_erase.mpr ⟨by dsimp only [m'] at hne;omega,
       Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩,by omega⟩
     ·
      intro r hr
      have hr2:=(Finset.mem_Icc.mp (Finset.mem_erase.mp hr).2).2
      have hle37:r ≤ 37*n:=hr2.trans hle37_u
      rw [Nat.cast_sub hle37];simp only [map_sub,map_neg,map_one];ring
    have hcomp_simp:(∏ r∈(Finset.Icc ((1+u)*n) ((36-u)*n)).erase m,
       (X+C (r:ℚ)).comp (C (-(37*n:ℕ):ℚ)-X)) =
      ∏ r∈(Finset.Icc ((1+u)*n) ((36-u)*n)).erase m,
       (C (-(37*n:ℕ):ℚ)-X+C (r:ℚ)):=
     Finset.prod_congr rfl fun r _=>by simp
    rw [hcomp_simp,hbij,Finset.prod_mul_distrib,Finset.prod_const,← C_pow]
    congr 2
    split_ifs with hcond
    ·
     have hm':m'∈Finset.Icc ((1+u)*n) ((36-u)*n):=
      Finset.mem_Icc.mpr ⟨by dsimp only [m'];omega,by dsimp only [m'];omega⟩
     rw [Finset.card_erase_of_mem hm',Nat.card_Icc,Nat.sub_add_comm hle_u,hdiff_u]
    ·
     have hm':m'∉Finset.Icc ((1+u)*n) ((36-u)*n):=by
      simp only [Finset.mem_Icc];dsimp only [m'];omega
     rw [Finset.erase_eq_of_notMem hm',Nat.card_Icc,Nat.sub_add_comm hle_u,hdiff_u,Nat.sub_zero]
   rw [Finset.prod_congr rfl hterm,Finset.prod_mul_distrib,← map_prod]
   congr 2
   rw [Finset.prod_pow_eq_pow_sum]
   have htot:(∑ u∈Finset.Icc 1 10,((35-2*u)*n+1 -
     (if (1+u)*n ≤ m∧m ≤ (36-u)*n then 1 else 0))) =
     240*n+10-z174 n m:=by
    have h1:∀ u∈Finset.Icc 1 10,
      ((35-2*u)*n+1-(if (1+u)*n ≤ m∧m ≤ (36-u)*n then 1 else 0)) +
       (if (1+u)*n ≤ m∧m ≤ (36-u)*n then 1 else 0) =
      (35-2*u)*n+1:=by
     intro u _;split_ifs <;> omega
    have hadd:=Finset.sum_congr rfl h1
    rw [Finset.sum_add_distrib] at hadd
    have hsum1:∑ u∈Finset.Icc 1 10,((35-2*u)*n+1)=240*n+10:=by
     rw [Finset.sum_Icc_succ_top (by omega:1 ≤ 10),Finset.sum_Icc_succ_top (by omega:1 ≤ 9),
      Finset.sum_Icc_succ_top (by omega:1 ≤ 8),Finset.sum_Icc_succ_top (by omega:1 ≤ 7),
      Finset.sum_Icc_succ_top (by omega:1 ≤ 6),Finset.sum_Icc_succ_top (by omega:1 ≤ 5),
      Finset.sum_Icc_succ_top (by omega:1 ≤ 4),Finset.sum_Icc_succ_top (by omega:1 ≤ 3),
      Finset.sum_Icc_succ_top (by omega:1 ≤ 2),Finset.Icc_self,Finset.sum_singleton]
     ring
    have hsum2:∑ u∈Finset.Icc 1 10,
      (if (1+u)*n ≤ m∧m ≤ (36-u)*n then 1 else 0)=z174 n m:=by
     unfold z174
     rw [Finset.sum_boole,Nat.cast_id]
    omega
   rw [htot]
   have hmk10:=z177 n m
   have heven:Even (240*n+10):=⟨120*n+5,by omega⟩
   have hsub_eq:(-1:ℚ)^(240*n+10-z174 n m)*(-1:ℚ)^(z174 n m)=1:=by
    rw [← pow_add,Nat.sub_add_cancel (by omega:z174 n m ≤ 240*n+10)]
    rcases heven with ⟨k,hk⟩
    rw [hk,← two_mul,pow_mul];norm_num
   have hpow2:(-1:ℚ)^(z174 n m)*(-1:ℚ)^(z174 n m)=1:=by
    rw [← pow_add,← two_mul,pow_mul];norm_num
   linear_combination ((-1:ℚ)^(z174 n m))*hsub_eq -
    ((-1:ℚ)^(240*n+10-z174 n m))*hpow2
  have hps_m:=congr_arg z216 (z209 hhi)
  rw [z217,z219,z219,Polynomial.comp_assoc,Polynomial.comp_assoc] at hps_m
  have hshift:(X-C (m:ℚ)).comp (-X)=(C (-(37*n:ℕ):ℚ)-X).comp (X-C (m':ℚ)):=by
   simp only [Polynomial.sub_comp,Polynomial.X_comp,Polynomial.C_comp,m']
   rw [Nat.cast_sub hm37];simp only [map_sub,map_neg];ring
  rw [hshift,← Polynomial.comp_assoc,← Polynomial.comp_assoc,hP_symm,hQ_wo_symm,
   Polynomial.neg_comp,Polynomial.mul_comp,Polynomial.C_comp,z273,z240] at hps_m
  have hm'_le:m' ≤ 35*n:=by dsimp only [m'];omega
  have hps_m':=z209 hm'_le
  have hneg_toPS:toPS (-(z10 n).comp (X-C (m':ℚ))) =
    z238 (-1:ℚ) (toPS ((z10 n).comp (X-C (m':ℚ)))):=by
   rw [show -(z10 n).comp (X-C (m':ℚ)) =
     C (-1:ℚ)*(z10 n).comp (X-C (m':ℚ)) by simp,z273]
  rw [hneg_toPS,← hps_m'] at hps_m
  let Qinv':PS:=z230 (Finset.Icc 1 10) fun u =>
   z230 ((Finset.Icc ((1+u)*n) ((36-u)*n)).erase m')
    (fun r=>z208 ((r:ℚ)-(m':ℚ)))
  have hQinv'_mul:psMul Qinv' (toPS ((z18 n m').comp (X-C (m':ℚ))))=psOne:=by
   unfold Qinv' z18
   rw [Polynomial.prod_comp,z278,z212,← z234]
   have hu:∀ u∈Finset.Icc 1 10,
     psMul (toPS ((∏ r∈(Finset.Icc ((1+u)*n) ((36-u)*n)).erase m',
       (X+C (r:ℚ))).comp (X-C (m':ℚ))))
      (z230 ((Finset.Icc ((1+u)*n) ((36-u)*n)).erase m')
       (fun r=>z208 ((r:ℚ)-(m':ℚ))))=psOne:=by
    intro u _
    rw [Polynomial.prod_comp,z278,← z234]
    have hr:∀ r∈(Finset.Icc ((1+u)*n) ((36-u)*n)).erase m',
      psMul (toPS ((X+C (r:ℚ)).comp (X-C (m':ℚ))))
       (z208 ((r:ℚ)-(m':ℚ)))=psOne:=by
     intro r hr
     have h1:(X+C (r:ℚ)).comp (X-C (m':ℚ))=X+C ((r:ℚ)-(m':ℚ)):=by
      simp [map_sub];ring
     rw [h1]
     have hne:(r:ℚ)-(m':ℚ)≠0:=by
      have:=(Finset.mem_erase.mp hr).1
      exact sub_ne_zero.mpr (by exact_mod_cast this)
     exact z215 hne
    rw [z231 rfl _ _ hr,z235]
   rw [z231 rfl _ _ hu,z235]
  have hcancel:=congr_arg (fun x=>psMul Qinv' x) hps_m
  rw [z241,z241,← z211,← z211,
   hQinv'_mul,z220,z220] at hcancel
  have hpt:=congr_fun hcancel (z174 n m-i)
  unfold z238 z216 at hpt
  have hexp:(-1:ℚ)^(z174 n m)*(-1:ℚ)^(z174 n m-i)=-((-1:ℚ)^(i+1)):=by
   rw [← pow_add,show z174 n m+(z174 n m-i)=2*(z174 n m-i)+i by omega,
    pow_add,pow_mul,show (-1:ℚ)^2=1 by norm_num,one_pow,one_mul,pow_succ]
   ring
  rw [← mul_assoc,hexp] at hpt
  linarith
 ·
  simp
theorem z264 {n i:ℕ} (heven:Even i) :
  ∑ m∈Finset.Icc (2*n) (35*n),z32 n i m=0:=by
 have hsum:∑ m∈Finset.Icc (2*n) (35*n),z32 n i m =
   ∑ m∈Finset.Icc (2*n) (35*n),z32 n i (37*n-m):=by
  refine Finset.sum_bij (fun m _=>37*n-m) ?_ ?_ ?_ ?_
  ·
   intro m hm;simp only [Finset.mem_Icc] at hm ⊢;omega
  ·
   intro m1 hm1 m2 hm2 h;simp only [Finset.mem_Icc] at hm1 hm2;omega
  ·
   intro m hm;simp only [Finset.mem_Icc] at hm
   exact ⟨37*n-m,Finset.mem_Icc.mpr (by omega),by omega⟩
  ·
   intro m hm
   have hmhi:=(Finset.mem_Icc.mp hm).2
   congr 1;omega
 have hneg:∑ m∈Finset.Icc (2*n) (35*n),z32 n i (37*n-m) =
   -∑ m∈Finset.Icc (2*n) (35*n),z32 n i m:=by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m hm=>?_
  rw [z35 (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2]
  rcases heven with ⟨k,rfl⟩
  have hpow:(-1:ℚ)^(k+k+1)=-1:=by
   rw [pow_succ,← two_mul,pow_mul];norm_num
  rw [hpow];ring
 linarith
noncomputable def z23 (n:ℕ) (z:ℂ):ℂ:=
 ((z286 n:ℚ):ℂ) *
  (((37*n:ℕ):ℂ)+2*z) *
  (∏ m∈Finset.Icc 1 (27*n),(z-(m:ℂ)))^3 *
  (∏ m∈Finset.Icc (37*n+1) (64*n),(z+(m:ℂ)))^3 /
  (∏ u∈Finset.Icc 1 10,∏ r∈Finset.Icc ((1+u)*n) ((36-u)*n),(z+(r:ℂ)))
lemma z24 {n:ℕ} (hn:1 ≤ n) {z:ℂ}
  (hz:∀ m∈Finset.Icc (2*n) (35*n),z+(m:ℂ)≠0) :
  z23 n z =
   ∑ m∈Finset.Icc (2*n) (35*n),∑ i∈Finset.Icc 1 10,
    ((z32 n i m:ℚ):ℂ)*(z+(m:ℂ))⁻¹^i:=by
 have hQne:Polynomial.aeval z (z13 n)≠0:=by
  rw [z15 n hn,map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun m hm=>?_
  rw [map_pow,map_add,Polynomial.aeval_X,Polynomial.aeval_C]
  simpa using pow_ne_zero _ (hz m hm)
 have hP_eval:Polynomial.aeval z (z10 n) =
   ((z286 n:ℚ):ℂ) *
    (((37*n:ℕ):ℂ)+2*z) *
    (∏ m∈Finset.Icc 1 (27*n),(z-(m:ℂ)))^3 *
    (∏ m∈Finset.Icc (37*n+1) (64*n),(z+(m:ℂ)))^3:=by
  unfold z10
  simp [map_mul,map_pow,map_add,map_sub,map_prod]
 have hQ_eval:Polynomial.aeval z (z13 n) =
   ∏ u∈Finset.Icc 1 10,∏ r∈Finset.Icc ((1+u)*n) ((36-u)*n),(z+(r:ℂ)):=by
  unfold z13
  simp [map_prod,map_add]
 unfold z23
 rw [← hP_eval,← hQ_eval,div_eq_iff hQne]
 have hpf:=congr_arg (Polynomial.aeval z) (z11 hn)
 rw [hpf,map_sum,Finset.sum_mul]
 refine Finset.sum_congr rfl fun m hm=>?_
 rw [map_sum,Finset.sum_mul]
 have hmk10:=z177 n m
 have hsplit:∑ i∈Finset.Icc 1 10,
   ((z32 n i m:ℚ):ℂ)*(z+(m:ℂ))⁻¹^i*Polynomial.aeval z (z13 n) =
   ∑ i∈Finset.Icc 1 (z174 n m),
    ((z32 n i m:ℚ):ℂ)*(z+(m:ℂ))⁻¹^i*Polynomial.aeval z (z13 n):=by
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hmk10) fun i hi hnot=>?_
  have hci:z32 n i m=0:=by
   unfold z32;rw [if_neg];intro ⟨h1,h2⟩;exact hnot (Finset.mem_Icc.mpr ⟨h1,h2⟩)
  simp [hci]
 rw [hsplit]
 refine Finset.sum_congr rfl fun i hi=>?_
 have himk:=(Finset.mem_Icc.mp hi).2
 have hQ_wo:=congr_arg (Polynomial.aeval z) (z14 n m)
 simp only [map_mul,map_pow,map_add,Polynomial.aeval_X,Polynomial.aeval_C,eq_ratCast,
  Rat.cast_natCast] at hQ_wo ⊢
 rw [hQ_wo]
 have hzm:z+(m:ℂ)≠0:=hz m hm
 have hpow:(z+(m:ℂ))⁻¹^i*(z+(m:ℂ))^(z174 n m) =
   (z+(m:ℂ))^(z174 n m-i):=by
  rw [inv_pow]
  conv_lhs=>rw [← Nat.sub_add_cancel himk]
  rw [pow_add]
  field_simp [pow_ne_zero i hzm]
 linear_combination ((z32 n i m:ℚ):ℂ)*Polynomial.aeval z (z18 n m)*hpow.symm
noncomputable def z21 (n:ℕ) (t:ℝ):ℝ:=
 ∑ m∈Finset.Icc (2*n) (35*n),∑ i∈Finset.Icc (1:ℕ) 10,
  ((i*(i+1):ℕ):ℝ)*((z32 n i m:ℚ):ℝ)/(t+(m:ℝ))^(i+2)
theorem z22 {n k:ℕ} (hn:1 ≤ n) (hk1:1 ≤ k) (hk27:k ≤ 27*n) :
  z21 n (k:ℝ)=0:=by
 let f:ℝ→ ℝ:=fun t =>
  Polynomial.aeval t (z10 n)/Polynomial.aeval t (z13 n)
 let g1:ℝ→ ℝ:=fun t =>
  ∑ m∈Finset.Icc (2*n) (35*n),∑ i∈Finset.Icc (1:ℕ) 10,
   ((z32 n i m:ℚ):ℝ)/(t+(m:ℝ))^i
 let g1':ℝ→ ℝ:=fun t =>
  ∑ m∈Finset.Icc (2*n) (35*n),∑ i∈Finset.Icc (1:ℕ) 10,
   -((i:ℝ)*((z32 n i m:ℚ):ℝ))/(t+(m:ℝ))^(i+1)
 have hQpos:∀ t:ℝ,0< t→ Polynomial.aeval t (z13 n)≠0:=by
  intro t ht
  rw [z15 n hn,map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun m _=>?_
  rw [map_pow,map_add,Polynomial.aeval_X,Polynomial.aeval_C]
  exact pow_ne_zero _ (by simp;positivity)
 have hfg:∀ t:ℝ,0< t→ f t=g1 t:=by
  intro t ht
  have hQne:=hQpos t ht
  dsimp only [f,g1]
  rw [div_eq_iff hQne]
  have hpf:=congr_arg (Polynomial.aeval t) (z11 hn)
  rw [hpf,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm=>?_
  rw [map_sum,Finset.sum_mul]
  have hmk10:=z177 n m
  have hsplit:∑ i∈Finset.Icc (1:ℕ) 10,
    ((z32 n i m:ℚ):ℝ)/(t+(m:ℝ))^i*Polynomial.aeval t (z13 n) =
    ∑ i∈Finset.Icc 1 (z174 n m),
     ((z32 n i m:ℚ):ℝ)/(t+(m:ℝ))^i*Polynomial.aeval t (z13 n):=by
   symm
   refine Finset.sum_subset (Finset.Icc_subset_Icc_right hmk10) fun i hi hnot=>?_
   have hci:z32 n i m=0:=by
    unfold z32;rw [if_neg];intro ⟨h1,h2⟩;exact hnot (Finset.mem_Icc.mpr ⟨h1,h2⟩)
   simp [hci]
  rw [hsplit]
  refine Finset.sum_congr rfl fun i hi=>?_
  have himk:=(Finset.mem_Icc.mp hi).2
  have hQ_wo:=congr_arg (Polynomial.aeval t) (z14 n m)
  simp only [map_mul,map_pow,map_add,Polynomial.aeval_X,Polynomial.aeval_C,eq_ratCast,
   Rat.cast_natCast] at hQ_wo ⊢
  rw [hQ_wo]
  have htm:t+(m:ℝ)≠0:=by positivity
  have hpow:(t+(m:ℝ))^(z174 n m) =
    (t+(m:ℝ))^(z174 n m-i)*(t+(m:ℝ))^i:=by
   rw [← pow_add,Nat.sub_add_cancel himk]
  rw [hpow]
  field_simp [pow_ne_zero i htm]
 have hg1_deriv:∀ t:ℝ,0< t→ HasDerivAt g1 (g1' t) t:=by
  intro t ht
  refine HasDerivAt.fun_sum fun m _=>HasDerivAt.fun_sum fun i _=>?_
  have htm:t+(m:ℝ)≠0:=by positivity
  have h1:HasDerivAt (fun x:ℝ=>(x+(m:ℝ))^i) ((i:ℝ)*(t+(m:ℝ))^(i-1)) t:=by
   have:=((hasDerivAt_id t).add_const (m:ℝ)).fun_pow i
   simpa using this
  have h2:HasDerivAt (fun x:ℝ=>((z32 n i m:ℚ):ℝ)/(x+(m:ℝ))^i)
    (-(((z32 n i m:ℚ):ℝ)*((i:ℝ)*(t+(m:ℝ))^(i-1))) /
     ((t+(m:ℝ))^i)^2) t:=by
   have:=(hasDerivAt_const t ((z32 n i m:ℚ):ℝ)).fun_div h1 (pow_ne_zero i htm)
   simpa using this
  have hval:-((i:ℝ)*((z32 n i m:ℚ):ℝ))/(t+(m:ℝ))^(i+1) =
    -(((z32 n i m:ℚ):ℝ)*((i:ℝ)*(t+(m:ℝ))^(i-1))) /
     ((t+(m:ℝ))^i)^2:=by
   rcases i with _ | i
   ·
    simp
   ·
    simp only [Nat.add_sub_cancel]
    field_simp [htm,pow_ne_zero (i+1) htm]
    ring
  rw [hval]
  exact h2
 have hg1'_deriv:HasDerivAt g1' (z21 n (k:ℝ)) (k:ℝ):=by
  have hkpos:(0:ℝ)< k:=Nat.cast_pos.mpr hk1
  refine HasDerivAt.fun_sum fun m _=>HasDerivAt.fun_sum fun i _=>?_
  have hkm:(k:ℝ)+(m:ℝ)≠0:=by positivity
  have h1:HasDerivAt (fun x:ℝ=>(x+(m:ℝ))^(i+1))
    (((i+1:ℕ):ℝ)*((k:ℝ)+(m:ℝ))^i) (k:ℝ):=by
   have:=((hasDerivAt_id (k:ℝ)).add_const (m:ℝ)).fun_pow (i+1)
   simpa using this
  have h2:HasDerivAt (fun x:ℝ=>-((i:ℝ)*((z32 n i m:ℚ):ℝ))/(x+(m:ℝ))^(i+1))
    (-(-((i:ℝ)*((z32 n i m:ℚ):ℝ))*(((i+1:ℕ):ℝ)*((k:ℝ)+(m:ℝ))^i)) /
     (((k:ℝ)+(m:ℝ))^(i+1))^2) (k:ℝ):=by
   have:=(hasDerivAt_const (k:ℝ) (-((i:ℝ)*((z32 n i m:ℚ):ℝ)))).fun_div h1
    (pow_ne_zero (i+1) hkm)
   simpa using this
  have hval:((i*(i+1):ℕ):ℝ)*((z32 n i m:ℚ):ℝ)/((k:ℝ)+(m:ℝ))^(i+2) =
    -(-((i:ℝ)*((z32 n i m:ℚ):ℝ))*(((i+1:ℕ):ℝ)*((k:ℝ)+(m:ℝ))^i)) /
     (((k:ℝ)+(m:ℝ))^(i+1))^2:=by
   push_cast
   have hpow:(((k:ℝ)+(m:ℝ))^(i+1))^2 =
     ((k:ℝ)+(m:ℝ))^(i+2)*((k:ℝ)+(m:ℝ))^i:=by
    rw [← pow_mul,← pow_add];congr 1;omega
   rw [hpow]
   field_simp [hkm,pow_ne_zero i hkm,pow_ne_zero (i+2) hkm]
  rw [hval]
  exact h2
 have hdvd3:(X-C (k:ℚ))^3 ∣ z10 n:=by
  unfold z10
  refine dvd_mul_of_dvd_left ?_ _
  refine dvd_mul_of_dvd_right ?_ _
  have hkmem:k∈Finset.Icc 1 (27*n):=Finset.mem_Icc.mpr ⟨hk1,hk27⟩
  rw [← Finset.mul_prod_erase _ _ hkmem,mul_pow]
  exact dvd_mul_right _ _
 rcases hdvd3 with ⟨S,hS⟩
 let h:ℝ→ ℝ:=fun t=>Polynomial.aeval t S/Polynomial.aeval t (z13 n)
 have hf_eq_cube:∀ t:ℝ,0< t→ f t=(t-(k:ℝ))^3*h t:=by
  intro t _
  dsimp only [f,h]
  have hSev:=congr_arg (Polynomial.aeval t) hS
  simp only [map_mul,map_pow,map_sub,Polynomial.aeval_X,Polynomial.aeval_C,eq_ratCast,
   Rat.cast_natCast] at hSev
  rw [hSev,mul_div_assoc]
 let SR:Polynomial ℝ:=S.map (algebraMap ℚ ℝ)
 let QR:Polynomial ℝ:=(z13 n).map (algebraMap ℚ ℝ)
 have hh_eq:∀ t:ℝ,h t=SR.eval t/QR.eval t:=by
  intro t;simp [h,SR,QR,Polynomial.aeval_def,Polynomial.eval_map]
 have hh_deriv:∀ t:ℝ,0< t →
   HasDerivAt h ((SR.derivative.eval t*QR.eval t-SR.eval t*QR.derivative.eval t) /
    (QR.eval t)^2) t:=by
  intro t ht
  have hQne:QR.eval t≠0:=by
   have:=hQpos t ht;simpa [QR,Polynomial.aeval_def,Polynomial.eval_map] using this
  rw [show h=fun x=>SR.eval x/QR.eval x from funext hh_eq]
  exact (SR.hasDerivAt t).fun_div (QR.hasDerivAt t) hQne
 let h':ℝ→ ℝ:=fun t =>
  (SR.derivative.eval t*QR.eval t-SR.eval t*QR.derivative.eval t)/(QR.eval t)^2
 have hh'_diff:DifferentiableAt ℝ h' (k:ℝ):=by
  have hkpos:(0:ℝ)< k:=Nat.cast_pos.mpr hk1
  have hQne:QR.eval (k:ℝ)≠0:=by
   have:=hQpos (k:ℝ) hkpos;simpa [QR,Polynomial.aeval_def,Polynomial.eval_map] using this
  have hnum:DifferentiableAt ℝ (fun t=>SR.derivative.eval t*QR.eval t -
    SR.eval t*QR.derivative.eval t) (k:ℝ):=
   ((SR.derivative.hasDerivAt _).differentiableAt.fun_mul (QR.hasDerivAt _).differentiableAt).fun_sub
    ((SR.hasDerivAt _).differentiableAt.fun_mul (QR.derivative.hasDerivAt _).differentiableAt)
  have hden:DifferentiableAt ℝ (fun t=>(QR.eval t)^2) (k:ℝ):=
   (QR.hasDerivAt _).differentiableAt.fun_pow 2
  exact hnum.fun_div hden (pow_ne_zero 2 hQne)
 have hg1'_eq:∀ t:ℝ,0< t →
   g1' t=3*(t-(k:ℝ))^2*h t+(t-(k:ℝ))^3*h' t:=by
  intro t ht
  have hcube_d:HasDerivAt (fun x=>(x-(k:ℝ))^3*h x)
    (3*(t-(k:ℝ))^2*h t+(t-(k:ℝ))^3*h' t) t:=by
   have h1:HasDerivAt (fun x:ℝ=>(x-(k:ℝ))^3) (3*(t-(k:ℝ))^2) t:=by
    have:=((hasDerivAt_id t).sub_const (k:ℝ)).fun_pow 3
    simpa using this
   exact h1.fun_mul (hh_deriv t ht)
  have hev:g1 =ᶠ[nhds t] (fun x=>(x-(k:ℝ))^3*h x):=by
   filter_upwards [eventually_gt_nhds ht] with x hx
   rw [← hfg x hx,hf_eq_cube x hx]
  exact (hg1_deriv t ht).unique (hcube_d.congr_of_eventuallyEq hev)
 have hkpos:(0:ℝ)< k:=Nat.cast_pos.mpr hk1
 have hRHS_d:HasDerivAt (fun x=>3*(x-(k:ℝ))^2*h x+(x-(k:ℝ))^3*h' x)
   0 (k:ℝ):=by
  have hA:HasDerivAt (fun x=>3*(x-(k:ℝ))^2*h x) 0 (k:ℝ):=by
   have h1:HasDerivAt (fun x:ℝ=>3*(x-(k:ℝ))^2) 0 (k:ℝ):=by
    have:=(((hasDerivAt_id (k:ℝ)).sub_const (k:ℝ)).fun_pow 2).const_mul 3
    simpa using this
   have h2:=h1.fun_mul (hh_deriv (k:ℝ) hkpos)
   simpa using h2
  have hB:HasDerivAt (fun x=>(x-(k:ℝ))^3*h' x) 0 (k:ℝ):=by
   have h1:HasDerivAt (fun x:ℝ=>(x-(k:ℝ))^3) 0 (k:ℝ):=by
    have:=((hasDerivAt_id (k:ℝ)).sub_const (k:ℝ)).fun_pow 3
    simpa using this
   have h2:=h1.fun_mul hh'_diff.hasDerivAt
   simpa using h2
  simpa using hA.fun_add hB
 have hev':g1' =ᶠ[nhds (k:ℝ)]
   (fun x=>3*(x-(k:ℝ))^2*h x+(x-(k:ℝ))^3*h' x):=by
  filter_upwards [eventually_gt_nhds hkpos] with x hx
  exact hg1'_eq x hx
 exact hg1'_deriv.unique (hRHS_d.congr_of_eventuallyEq hev')
noncomputable def z285 (j:ℕ):ℝ:=
 ∑' m:ℕ,(1:ℝ)/((m:ℝ)+1)^j
lemma z251 {j:ℕ} (hj:2 ≤ j) :
  riemannZeta (j:ℂ)=(z285 j:ℂ):=by
 have hj1:1< ((j:ℂ)).re:=by
  simp only [Complex.natCast_re]
  exact_mod_cast (show 1< j by omega)
 rw [zeta_eq_tsum_one_div_nat_add_one_cpow hj1]
 unfold z285
 rw [Complex.ofReal_tsum]
 congr 1;ext m
 push_cast
 rw [Complex.cpow_natCast]
lemma z266 {j:ℕ} (hj:2 ≤ j) (k:ℕ) :
  Summable (fun m:ℕ=>(1:ℝ)/((m:ℝ)+1+(k:ℝ))^j):=by
 have hbase:Summable (fun n:ℕ=>((n:ℝ)^j)⁻¹):=
  Real.summable_nat_pow_inv.mpr (by omega)
 have hshift:=(summable_nat_add_iff (k+1)).mpr hbase
 refine hshift.congr fun m=>?_
 rw [one_div];congr 1;push_cast;ring
lemma z101 {j:ℕ} (hj:2 ≤ j) (k:ℕ) :
  HasSum (fun m:ℕ=>(1:ℝ)/((m:ℝ)+1+(k:ℝ))^j)
   (z285 j - ∑ i∈Finset.Icc 1 k,(1:ℝ)/(i:ℝ)^j):=by
 have hsum0:Summable (fun m:ℕ=>(1:ℝ)/((m:ℝ)+1)^j):=by
  simpa using z266 hj 0
 have hshift:=hsum0.sum_add_tsum_nat_add k
 have hfin:∑ i∈Finset.range k,(1:ℝ)/((i:ℝ)+1)^j =
   ∑ i∈Finset.Icc 1 k,(1:ℝ)/(i:ℝ)^j:=by
  refine Finset.sum_bij (fun i _=>i+1) ?_ ?_ ?_ ?_
  ·
   intro i hi;simp only [Finset.mem_range] at hi;simp only [Finset.mem_Icc];omega
  ·
   intro i1 _ i2 _ h;omega
  ·
   intro i hi;simp only [Finset.mem_Icc] at hi
   exact ⟨i-1,by simp only [Finset.mem_range];omega,by omega⟩
  ·
   intro i _;push_cast;rfl
 have htsum:∑' m:ℕ,(1:ℝ)/((m:ℝ)+1+(k:ℝ))^j =
   z285 j - ∑ i∈Finset.Icc 1 k,(1:ℝ)/(i:ℝ)^j:=by
  have heq:(fun m:ℕ=>(1:ℝ)/((m:ℝ)+1+(k:ℝ))^j) =
    (fun m:ℕ=>(1:ℝ)/(((m+k:ℕ):ℝ)+1)^j):=by
   ext m;push_cast;ring_nf
  rw [heq]
  unfold z285
  linarith
 rw [← htsum]
 exact (z266 hj k).hasSum
noncomputable def z3 (n:ℕ):ℝ:=
 (1/2:ℝ)*∑' k:ℕ,z21 n ((k:ℝ)+1)
noncomputable def z48 (n i:ℕ):ℚ:=
 ((i*(i+1)/2:ℕ):ℚ)*∑ m∈Finset.Icc (2*n) (35*n),z32 n i m
noncomputable def z47 (n:ℕ):ℚ:=
 ∑ i∈Finset.Icc 1 10,
  ((i*(i+1)/2:ℕ):ℚ) *
   ∑ m∈Finset.Icc (2*n) (35*n),
    z32 n i m*∑ j∈Finset.Icc 1 m,(1:ℚ)/(j:ℚ)^(i+2)
lemma z280 (i:ℕ):2 ∣ i*(i+1):=by
 rcases Nat.even_or_odd i with ⟨k,rfl⟩ | ⟨k,rfl⟩
 ·
  exact ⟨k*(2*k+1),by ring⟩
 ·
  exact ⟨(2*k+1)*(k+1),by ring⟩
lemma z93 (i:ℕ) :
  (1/2:ℝ)*((i*(i+1):ℕ):ℝ)=((i*(i+1)/2:ℕ):ℝ):=by
 have hdvd:=z280 i
 have h:2*(i*(i+1)/2)=i*(i+1):=Nat.mul_div_cancel' hdvd
 have hr:(2:ℝ)*((i*(i+1)/2:ℕ):ℝ)=((i*(i+1):ℕ):ℝ):=by exact_mod_cast h
 linarith
theorem z6 {n:ℕ} (hn:1 ≤ n) :
  z3 n =
   ((z48 n 3:ℚ):ℝ)*z285 5 +
   ((z48 n 5:ℚ):ℝ)*z285 7 +
   ((z48 n 7:ℚ):ℝ)*z285 9 +
   ((z48 n 9:ℚ):ℝ)*z285 11 -
   ((z47 n:ℚ):ℝ):=by
 have hhasSum_term:∀ m∈Finset.Icc (2*n) (35*n),∀ i∈Finset.Icc 1 10,
   HasSum (fun k:ℕ=>((i*(i+1):ℕ):ℝ)*((z32 n i m:ℚ):ℝ) /
     (((k:ℝ)+1)+(m:ℝ))^(i+2))
    (((i*(i+1):ℕ):ℝ)*((z32 n i m:ℚ):ℝ) *
     (z285 (i+2) - ∑ j∈Finset.Icc 1 m,(1:ℝ)/(j:ℝ)^(i+2))):=by
  intro m _ i hi
  have h:=(z101 (j:=i+2) (by omega) m).mul_left
   (((i*(i+1):ℕ):ℝ)*((z32 n i m:ℚ):ℝ))
  refine h.congr_fun fun k=>by ring
 have hhasSum_tot:HasSum (fun k:ℕ=>z21 n ((k:ℝ)+1))
   (∑ m∈Finset.Icc (2*n) (35*n),∑ i∈Finset.Icc 1 10,
    ((i*(i+1):ℕ):ℝ)*((z32 n i m:ℚ):ℝ) *
     (z285 (i+2) - ∑ j∈Finset.Icc 1 m,(1:ℝ)/(j:ℝ)^(i+2))):=by
  unfold z21
  exact hasSum_sum fun m hm=>hasSum_sum fun i hi=>hhasSum_term m hm i hi
 unfold z3
 rw [hhasSum_tot.tsum_eq,Finset.sum_comm,Finset.mul_sum]
 have hsplit:∑ i∈Finset.Icc 1 10,
   (1/2:ℝ)*∑ m∈Finset.Icc (2*n) (35*n),
    ((i*(i+1):ℕ):ℝ)*((z32 n i m:ℚ):ℝ) *
     (z285 (i+2) - ∑ j∈Finset.Icc 1 m,(1:ℝ)/(j:ℝ)^(i+2)) =
   (∑ i∈Finset.Icc 1 10,((z48 n i:ℚ):ℝ)*z285 (i+2)) -
    ((z47 n:ℚ):ℝ):=by
  unfold z48 z47
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [← z93 i]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  rw [mul_sub]
  congr 1
  ·
   rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
   refine Finset.sum_congr rfl fun m _=>by push_cast;ring
  ·
   rw [Finset.mul_sum,Finset.mul_sum]
   refine Finset.sum_congr rfl fun m _=>by push_cast;ring
 rw [hsplit]
 congr 1
 have h1:z48 n 1=0:=by unfold z48;rw [z265 hn,mul_zero]
 have h2:z48 n 2=0:=by unfold z48;rw [z264 (by decide),mul_zero]
 have h4:z48 n 4=0:=by unfold z48;rw [z264 (by decide),mul_zero]
 have h6:z48 n 6=0:=by unfold z48;rw [z264 (by decide),mul_zero]
 have h8:z48 n 8=0:=by unfold z48;rw [z264 (by decide),mul_zero]
 have h10:z48 n 10=0:=by unfold z48;rw [z264 (by decide),mul_zero]
 rw [Finset.sum_Icc_succ_top (by omega:1 ≤ 10),Finset.sum_Icc_succ_top (by omega:1 ≤ 9),
  Finset.sum_Icc_succ_top (by omega:1 ≤ 8),Finset.sum_Icc_succ_top (by omega:1 ≤ 7),
  Finset.sum_Icc_succ_top (by omega:1 ≤ 6),Finset.sum_Icc_succ_top (by omega:1 ≤ 5),
  Finset.sum_Icc_succ_top (by omega:1 ≤ 4),Finset.sum_Icc_succ_top (by omega:1 ≤ 3),
  Finset.sum_Icc_succ_top (by omega:1 ≤ 2),Finset.Icc_self,Finset.sum_singleton]
 simp only [h1,h2,h4,h6,h8,h10,Rat.cast_zero,zero_mul,add_zero,zero_add]
def D_B (n:ℕ):ℕ:=
 (Nat.lcmUpto (35*n))^3*Nat.lcmUpto (34*n)*(Nat.lcmUpto (33*n))^8
lemma z2 (n:ℕ):0< D_B n:=by
 unfold D_B
 have h1:=Nat.lcmUpto_pos (35*n)
 have h2:=Nat.lcmUpto_pos (34*n)
 have h3:=Nat.lcmUpto_pos (33*n)
 positivity
lemma z33 {n i m:ℕ} (hlo:2*n ≤ m) (hhi:m ≤ 35*n)
  (hi1:1 ≤ i) (himk:i ≤ z174 n m) :
  z56 ((Nat.lcmUpto (33*n))^(10-i)) (z32 n i m):=by
 unfold z32
 rw [if_pos ⟨hi1,himk⟩]
 unfold z243
 have hL:z199 (Nat.lcmUpto (33*n)) 0
   (toPS (C (((37*n:ℤ)-2*(m:ℤ):ℤ):ℚ)+C 2*X)):=by
  intro d
  unfold toPS
  rw [Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul,Polynomial.coeff_X]
  rcases d with _ | _ | d
  ·
   simp only [↓reduceIte,one_ne_zero,mul_zero,add_zero,pow_zero]
   exact z59 _
  ·
   simp only [Nat.one_ne_zero,↓reduceIte,mul_one,zero_add,add_zero,pow_one]
   exact z58 (one_dvd _) (z62 2)
  ·
   simp only [show ¬(d+2=0) by omega,show ¬(1=d+2) by omega,
    ↓reduceIte,mul_zero,add_zero]
   exact z67 _
 have hA:z199 (Nat.lcmUpto (33*n)) 0
   (psPow (z238 ((-1:ℚ)^(27*n))
    (z216 (toPS (C (((27*n).factorial:ℚ)⁻¹) *
     ∏ r∈Finset.Icc 1 (27*n),(X+C ((m+r:ℕ):ℚ)))))) 3):=by
  have h1:=z189 m (27*n)
  have h2:=z200 (z120 (by omega:27*n ≤ 33*n)) h1
  have h3:=z204 h2
  have hscale:((-1:ℚ)^(27*n))=(((-1:ℤ)^(27*n):ℤ):ℚ):=by push_cast;rfl
  rw [hscale]
  simpa using z206 (z201 ((-1:ℤ)^(27*n)) h3) 3
 have hB:z199 (Nat.lcmUpto (33*n)) 0
   (psPow (toPS (C (((27*n).factorial:ℚ)⁻¹) *
    ∏ r∈Finset.Icc 1 (27*n),(X+C ((37*n-m+r:ℕ):ℚ)))) 3):=by
  have h1:=z189 (37*n-m) (27*n)
  have h2:=z200 (z120 (by omega:27*n ≤ 33*n)) h1
  simpa using z206 h2 3
 have hC:z199 (Nat.lcmUpto (33*n)) (10-z174 n m)
   (z230 (Finset.Icc 1 10) fun u =>
    if (1+u)*n ≤ m∧m ≤ (36-u)*n then
     z195 ((1+u)*n) ((36-u)*n) m
    else
     z191 ((1+u)*n) ((36-u)*n) m):=by
  have hsum:(∑ u∈Finset.Icc 1 10,
    if (1+u)*n ≤ m∧m ≤ (36-u)*n then (0:ℕ) else 1)=10-z174 n m:=by
   have h1:∀ u∈Finset.Icc 1 10,
     (if (1+u)*n ≤ m∧m ≤ (36-u)*n then (0:ℕ) else 1) +
     (if (1+u)*n ≤ m∧m ≤ (36-u)*n then (1:ℕ) else 0)=1:=by
    intro u _;split_ifs <;> omega
   have hadd:=Finset.sum_congr rfl h1
   rw [Finset.sum_add_distrib] at hadd
   have hcard10:(∑ _u∈Finset.Icc 1 10,(1:ℕ))=10:=by decide
   have hpm:(∑ u∈Finset.Icc 1 10,
     if (1+u)*n ≤ m∧m ≤ (36-u)*n then (1:ℕ) else 0)=z174 n m:=by
    unfold z174;rw [Finset.sum_boole,Nat.cast_id]
   omega
  rw [← hsum]
  refine z207 _ _ _ fun u hu=>?_
  rcases Finset.mem_Icc.mp hu with ⟨hu1,hu10⟩
  split_ifs with hcond
  ·
   refine z197 hcond.1 hcond.2 ?_
   have:(36-u)*n-(1+u)*n=(35-2*u)*n:=by
    rw [← Nat.sub_mul];congr 1;omega
   rw [this];exact Nat.mul_le_mul_right n (by omega)
  ·
   have hu2:2 ≤ u:=by
    by_contra! hlt
    have hu_eq:u=1:=by omega
    subst hu_eq
    exact hcond ⟨by omega,by omega⟩
   have hab:(1+u)*n ≤ (36-u)*n:=Nat.mul_le_mul_right n (by omega)
   have hnot:m∉Finset.Icc ((1+u)*n) ((36-u)*n):=by
    simpa [Finset.mem_Icc] using hcond
   refine z193 hab hnot fun r hr=>?_
   rcases Finset.mem_Icc.mp hr with ⟨hr1,hr2⟩
   have h34:(36-u)*n ≤ 34*n:=Nat.mul_le_mul_right n (by omega)
   have h3:3*n ≤ (1+u)*n:=Nat.mul_le_mul_right n (by omega)
   omega
 have htot:=z203 hL (z203 hA (z203 hB hC))
 have hval:=htot (z174 n m-i)
 have hexp:z174 n m-i+(0+(0+(0+(10-z174 n m))))=10-i:=by
  have:=z177 n m;omega
 rwa [hexp] at hval
theorem z1 {n i:ℕ} (hi1:1 ≤ i) (hi10:i ≤ 10) :
  z56 (D_B n) (z48 n i):=by
 unfold z48
 refine z60 ((i*(i+1)/2:ℕ):ℤ) ?_
 refine z66 fun m hm=>?_
 by_cases himk:i ≤ z174 n m
 ·
  have h:=z33 (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2 hi1 himk
  refine z58 ?_ h
  unfold D_B
  have hd1:Nat.lcmUpto (33*n) ∣ Nat.lcmUpto (35*n):=z120 (by omega)
  have hd2:Nat.lcmUpto (33*n) ∣ Nat.lcmUpto (34*n):=z120 (by omega)
  have h12:(Nat.lcmUpto (33*n))^12 ∣
    (Nat.lcmUpto (35*n))^3*Nat.lcmUpto (34*n)*(Nat.lcmUpto (33*n))^8:=by
   have:(Nat.lcmUpto (33*n))^12 =
     (Nat.lcmUpto (33*n))^3*Nat.lcmUpto (33*n)*(Nat.lcmUpto (33*n))^8:=by ring
   rw [this]
   exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd hd1 3) hd2) dvd_rfl
  exact (pow_dvd_pow _ (by omega:10-i ≤ 12)).trans h12
 ·
  have h0:z32 n i m=0:=by
   unfold z32;rw [if_neg];intro h;exact himk h.2
  rw [h0];exact z67 _
theorem z0 (n:ℕ) :
  z56 (D_B n) (z47 n):=by
 unfold z47
 refine z66 fun i hi=>?_
 rcases Finset.mem_Icc.mp hi with ⟨hi1,hi10⟩
 refine z60 ((i*(i+1)/2:ℕ):ℤ) ?_
 refine z66 fun m hm=>?_
 rcases Finset.mem_Icc.mp hm with ⟨hmlo,hmhi⟩
 rw [Finset.mul_sum]
 refine z66 fun j hj=>?_
 rcases Finset.mem_Icc.mp hj with ⟨hj1,hjm⟩
 by_cases himk:i ≤ z174 n m
 ·
  have hc:=z33 hmlo hmhi hi1 himk
  have hmk_cases:z174 n m=1∨z174 n m=2∨3 ≤ z174 n m:=by omega
  rcases hmk_cases with hmk1 | hmk2 | hmk3
  ·
   have hi_eq:i=1:=by omega
   subst hi_eq
   have hj_dvd:j ∣ Nat.lcmUpto (35*n):=z130 hj1 (hjm.trans hmhi)
   have hj3:z56 ((Nat.lcmUpto (35*n))^3) ((1:ℚ)/(j:ℚ)^3):=by
    have hbase:=z65 hj1 hj_dvd
    have h3:=z61 (z61 hbase hbase) hbase
    have hD:Nat.lcmUpto (35*n)*Nat.lcmUpto (35*n)*Nat.lcmUpto (35*n) =
      (Nat.lcmUpto (35*n))^3:=by ring
    have hq:(1/(j:ℚ))*(1/(j:ℚ))*(1/(j:ℚ))=1/(j:ℚ)^3:=by ring
    rwa [hD,hq] at h3
   have hprod:=z61 hc hj3
   refine z58 ?_ hprod
   unfold D_B
   have hd2:Nat.lcmUpto (33*n) ∣ Nat.lcmUpto (34*n):=z120 (by omega)
   have h9:(Nat.lcmUpto (33*n))^(10-1)*(Nat.lcmUpto (35*n))^3 =
     (Nat.lcmUpto (35*n))^3*Nat.lcmUpto (33*n)*(Nat.lcmUpto (33*n))^8:=by
    rw [show 10-1=9 by norm_num];ring
   rw [h9]
   exact mul_dvd_mul_right (mul_dvd_mul_left _ hd2) _
  ·
   have hm34:m ≤ 34*n:=z176 (by omega)
   have hj_dvd34:j ∣ Nat.lcmUpto (34*n):=z130 hj1 (hjm.trans hm34)
   have hj_dvd35:j ∣ Nat.lcmUpto (35*n):=hj_dvd34.trans (z120 (by omega))
   have hi_cases:i=1∨i=2:=by omega
   rcases hi_cases with rfl | rfl
   ·
    have hbase35:=z65 hj1 hj_dvd35
    have hj3:z56 ((Nat.lcmUpto (35*n))^3) ((1:ℚ)/(j:ℚ)^3):=by
     have h3:=z61 (z61 hbase35 hbase35) hbase35
     have hD:Nat.lcmUpto (35*n)*Nat.lcmUpto (35*n)*Nat.lcmUpto (35*n) =
       (Nat.lcmUpto (35*n))^3:=by ring
     have hq:(1/(j:ℚ))*(1/(j:ℚ))*(1/(j:ℚ))=1/(j:ℚ)^3:=by ring
     rwa [hD,hq] at h3
    have hprod:=z61 hc hj3
    refine z58 ?_ hprod
    unfold D_B
    have hd2:Nat.lcmUpto (33*n) ∣ Nat.lcmUpto (34*n):=z120 (by omega)
    have h9:(Nat.lcmUpto (33*n))^(10-1)*(Nat.lcmUpto (35*n))^3 =
      (Nat.lcmUpto (35*n))^3*Nat.lcmUpto (33*n)*(Nat.lcmUpto (33*n))^8:=by
     rw [show 10-1=9 by norm_num];ring
    rw [h9]
    exact mul_dvd_mul_right (mul_dvd_mul_left _ hd2) _
   ·
    have hbase35:=z65 hj1 hj_dvd35
    have hbase34:=z65 hj1 hj_dvd34
    have hj4:z56 ((Nat.lcmUpto (35*n))^3*Nat.lcmUpto (34*n)) ((1:ℚ)/(j:ℚ)^4):=by
     have h4:=z61 (z61 (z61 hbase35 hbase35) hbase35) hbase34
     have hpow4:(1/(j:ℚ))*(1/(j:ℚ))*(1/(j:ℚ))*(1/(j:ℚ)) =
       1/(j:ℚ)^4:=by ring
     have hD:Nat.lcmUpto (35*n)*Nat.lcmUpto (35*n)*Nat.lcmUpto (35*n) *
       Nat.lcmUpto (34*n)=(Nat.lcmUpto (35*n))^3*Nat.lcmUpto (34*n):=by ring
     rwa [hpow4,hD] at h4
    have hprod:=z61 hc hj4
    refine z58 ?_ hprod
    unfold D_B
    rw [show 10-2=8 by norm_num,mul_comm]
  ·
   have hm33:m ≤ 33*n:=z175 hmk3
   have hj_dvd33:j ∣ Nat.lcmUpto (33*n):=z130 hj1 (hjm.trans hm33)
   have hjpow:z56 ((Nat.lcmUpto (33*n))^(i+2)) ((1:ℚ)/(j:ℚ)^(i+2)):=by
    have hbase:=z65 hj1 hj_dvd33
    have hpow:∀ k:ℕ,z56 ((Nat.lcmUpto (33*n))^k) ((1:ℚ)/(j:ℚ)^k):=by
     intro k;induction k with
     | zero=>simpa using z62 1
     | succ k ih =>
      have hm:=z61 ih hbase
      have heq:(1:ℚ)/(j:ℚ)^k*(1/(j:ℚ))=1/(j:ℚ)^(k+1):=by
       rw [pow_succ];ring
      rwa [heq,← pow_succ] at hm
    exact hpow (i+2)
   have hprod:=z61 hc hjpow
   rw [← pow_add,show 10-i+(i+2)=12 by omega] at hprod
   refine z58 ?_ hprod
   unfold D_B
   have hd1:Nat.lcmUpto (33*n) ∣ Nat.lcmUpto (35*n):=z120 (by omega)
   have hd2:Nat.lcmUpto (33*n) ∣ Nat.lcmUpto (34*n):=z120 (by omega)
   have:(Nat.lcmUpto (33*n))^12 =
     (Nat.lcmUpto (33*n))^3*Nat.lcmUpto (33*n)*(Nat.lcmUpto (33*n))^8:=by ring
   rw [this]
   exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd hd1 3) hd2) dvd_rfl
 ·
  have h0:z32 n i m=0:=by
   unfold z32;rw [if_neg];intro h;exact himk h.2
  rw [h0,zero_mul];exact z67 _
noncomputable def z164 (x y:ℝ):ℤ:=
 3*(⌊y⌋ - ⌊(27:ℝ)*x⌋ - ⌊y-(27:ℝ)*x⌋) +
 3*(⌊(91:ℝ)*x-y⌋ - ⌊(27:ℝ)*x⌋ - ⌊(64:ℝ)*x-y⌋) +
 ∑ u∈Finset.Icc (1:ℕ) 10,
  (⌊((35-2*u:ℕ):ℝ)*x⌋ - ⌊y-((28+u:ℕ):ℝ)*x⌋ - ⌊((63-u:ℕ):ℝ)*x-y⌋)
lemma z165 (x y:ℝ) (k:ℤ) :
  z164 x (y+k)=z164 x y:=by
 unfold z164
 have h1:⌊y+k⌋=⌊y⌋+k:=Int.floor_add_intCast y k
 have h2:⌊y+k-(27:ℝ)*x⌋=⌊y-(27:ℝ)*x⌋+k:=by
  rw [show y+k-(27:ℝ)*x=(y-(27:ℝ)*x)+k by ring,Int.floor_add_intCast]
 have h3:⌊(91:ℝ)*x-(y+k)⌋=⌊(91:ℝ)*x-y⌋ - k:=by
  rw [show (91:ℝ)*x-(y+k)=((91:ℝ)*x-y)+((-k:ℤ):ℝ) by push_cast;ring,
   Int.floor_add_intCast];ring
 have h4:⌊(64:ℝ)*x-(y+k)⌋=⌊(64:ℝ)*x-y⌋ - k:=by
  rw [show (64:ℝ)*x-(y+k)=((64:ℝ)*x-y)+((-k:ℤ):ℝ) by push_cast;ring,
   Int.floor_add_intCast];ring
 have h5:∀ u∈Finset.Icc (1:ℕ) 10,
   ⌊((35-2*u:ℕ):ℝ)*x⌋ - ⌊y+k-((28+u:ℕ):ℝ)*x⌋ -
    ⌊((63-u:ℕ):ℝ)*x-(y+k)⌋ =
   ⌊((35-2*u:ℕ):ℝ)*x⌋ - ⌊y-((28+u:ℕ):ℝ)*x⌋ -
    ⌊((63-u:ℕ):ℝ)*x-y⌋:=by
  intro u _
  have ha:⌊y+k-((28+u:ℕ):ℝ)*x⌋=⌊y-((28+u:ℕ):ℝ)*x⌋+k:=by
   rw [show y+k-((28+u:ℕ):ℝ)*x=(y-((28+u:ℕ):ℝ)*x)+k by ring,
    Int.floor_add_intCast]
  have hb:⌊((63-u:ℕ):ℝ)*x-(y+k)⌋=⌊((63-u:ℕ):ℝ)*x-y⌋ - k:=by
   rw [show ((63-u:ℕ):ℝ)*x-(y+k) =
     (((63-u:ℕ):ℝ)*x-y)+((-k:ℤ):ℝ) by push_cast;ring,
    Int.floor_add_intCast];ring
  omega
 rw [h1,h2,h3,h4,Finset.sum_congr rfl h5]
 ring
lemma z34 {p n i m:ℕ} [Fact p.Prime]
  (hlo:2*n ≤ m) (hhi:m ≤ 35*n) (hsq:91*n< p*p)
  (hi1:1 ≤ i) (himk:i ≤ z174 n m) :
  z147 p
   (z164 ((n:ℝ)/p) (Int.fract (((m+27*n:ℕ):ℝ)/p))-10+(i:ℤ))
   (z32 n i m):=by
 have hphi_eq:z164 ((n:ℝ)/p) (Int.fract (((m+27*n:ℕ):ℝ)/p)) =
   z164 ((n:ℝ)/p) (((m+27*n:ℕ):ℝ)/p):=by
  have h:=z165 ((n:ℝ)/p) (Int.fract (((m+27*n:ℕ):ℝ)/p))
   ⌊((m+27*n:ℕ):ℝ)/p⌋
  rw [show Int.fract (((m+27*n:ℕ):ℝ)/p)+(⌊((m+27*n:ℕ):ℝ)/p⌋ : ℝ) =
   ((m+27*n:ℕ):ℝ)/p by linarith [Int.floor_add_fract (((m+27*n:ℕ):ℝ)/p)]] at h
  exact h.symm
 rw [hphi_eq]
 unfold z32
 rw [if_pos ⟨hi1,himk⟩]
 unfold z243
 have hL:z221 p 0
   (toPS (C (((37*n:ℤ)-2*(m:ℤ):ℤ):ℚ)+C 2*X)):=by
  intro d
  unfold toPS
  rw [Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul,Polynomial.coeff_X]
  rcases d with _ | _ | d
  ·
   simp only [↓reduceIte,one_ne_zero,mul_zero,add_zero,CharP.cast_eq_zero,sub_zero]
   exact z149 p _
  ·
   simp only [Nat.one_ne_zero,↓reduceIte,mul_one,zero_add,Nat.cast_one,zero_sub]
   exact z151 (by omega) (z153 p 2)
  ·
   simp only [show ¬(d+2=0) by omega,show ¬(1=d+2) by omega,
    ↓reduceIte,mul_zero,add_zero]
   exact z158 p _
 have hA:z221 p
   (3*(⌊((m+27*n:ℕ):ℝ)/p⌋ - ⌊(27:ℝ)*((n:ℝ)/p)⌋ -
    ⌊((m+27*n:ℕ):ℝ)/p-(27:ℝ)*((n:ℝ)/p)⌋))
   (psPow (z238 ((-1:ℚ)^(27*n))
    (z216 (toPS (C (((27*n).factorial:ℚ)⁻¹) *
     ∏ r∈Finset.Icc 1 (27*n),(X+C ((m+r:ℕ):ℚ)))))) 3):=by
  have h1:=z190 (p:=p) (M:=m) (L:=27*n) (by omega)
  have h2:=z224 h1
  have hsign:z147 p 0 ((-1:ℚ)^(27*n)):=by
   have:((-1:ℚ)^(27*n))=(((-1:ℤ)^(27*n):ℤ):ℚ):=by push_cast;rfl
   rw [this];exact z149 p _
  have h3:=z227
   (z222 (B1:=⌊((m+27*n:ℕ):ℝ)/p⌋ - ⌊(m:ℝ)/p⌋ - ⌊((27*n:ℕ):ℝ)/p⌋)
    (by omega) (z229 hsign h2)) 3
  refine z222 ?_ h3
  have heq1:(27:ℝ)*((n:ℝ)/p)=((27*n:ℕ):ℝ)/p:=by push_cast;ring
  have heq2:((m+27*n:ℕ):ℝ)/p-(27:ℝ)*((n:ℝ)/p)=(m:ℝ)/p:=by
   push_cast;ring
  rw [heq2,heq1];norm_num;linarith
 have hB:z221 p
   (3*(⌊(91:ℝ)*((n:ℝ)/p)-((m+27*n:ℕ):ℝ)/p⌋ -
    ⌊(27:ℝ)*((n:ℝ)/p)⌋ -
    ⌊(64:ℝ)*((n:ℝ)/p)-((m+27*n:ℕ):ℝ)/p⌋))
   (psPow (toPS (C (((27*n).factorial:ℚ)⁻¹) *
    ∏ r∈Finset.Icc 1 (27*n),(X+C ((37*n-m+r:ℕ):ℚ)))) 3):=by
  have h1:=z190 (p:=p) (M:=37*n-m) (L:=27*n) (by omega)
  have h2:=z227 h1 3
  refine z222 ?_ h2
  have heq1:(91:ℝ)*((n:ℝ)/p)-((m+27*n:ℕ):ℝ)/p =
    ((37*n-m+27*n:ℕ):ℝ)/p:=by
   rw [show 37*n-m+27*n=64*n-m by omega,Nat.cast_sub (by omega)]
   push_cast;ring
  have heq2:(27:ℝ)*((n:ℝ)/p)=((27*n:ℕ):ℝ)/p:=by push_cast;ring
  have heq3:(64:ℝ)*((n:ℝ)/p)-((m+27*n:ℕ):ℝ)/p =
    ((37*n-m:ℕ):ℝ)/p:=by
   rw [Nat.cast_sub (by omega)];push_cast;ring
  rw [heq1,heq2,heq3];norm_num;linarith
 have hC:z221 p
   ((∑ u∈Finset.Icc (1:ℕ) 10,
    (⌊((35-2*u:ℕ):ℝ)*((n:ℝ)/p)⌋ -
     ⌊((m+27*n:ℕ):ℝ)/p-((28+u:ℕ):ℝ)*((n:ℝ)/p)⌋ -
     ⌊((63-u:ℕ):ℝ)*((n:ℝ)/p)-((m+27*n:ℕ):ℝ)/p⌋)) -
    ((10-z174 n m:ℕ):ℤ))
   (z230 (Finset.Icc 1 10) fun u =>
    if (1+u)*n ≤ m∧m ≤ (36-u)*n then
     z195 ((1+u)*n) ((36-u)*n) m
    else
     z191 ((1+u)*n) ((36-u)*n) m):=by
  have hsum_eq:(∑ u∈Finset.Icc (1:ℕ) 10,
    ((⌊((35-2*u:ℕ):ℝ)*((n:ℝ)/p)⌋ -
     ⌊((m+27*n:ℕ):ℝ)/p-((28+u:ℕ):ℝ)*((n:ℝ)/p)⌋ -
     ⌊((63-u:ℕ):ℝ)*((n:ℝ)/p)-((m+27*n:ℕ):ℝ)/p⌋) -
     (if (1+u)*n ≤ m∧m ≤ (36-u)*n then (0:ℤ) else 1))) =
    (∑ u∈Finset.Icc (1:ℕ) 10,
     (⌊((35-2*u:ℕ):ℝ)*((n:ℝ)/p)⌋ -
      ⌊((m+27*n:ℕ):ℝ)/p-((28+u:ℕ):ℝ)*((n:ℝ)/p)⌋ -
      ⌊((63-u:ℕ):ℝ)*((n:ℝ)/p)-((m+27*n:ℕ):ℝ)/p⌋)) -
    ((10-z174 n m:ℕ):ℤ):=by
   rw [Finset.sum_sub_distrib]
   congr 1
   have h1:∀ u∈Finset.Icc (1:ℕ) 10,
     (if (1+u)*n ≤ m∧m ≤ (36-u)*n then (0:ℤ) else 1) +
     (if (1+u)*n ≤ m∧m ≤ (36-u)*n then (1:ℤ) else 0)=1:=by
    intro u _;split_ifs <;> omega
   have hadd:=Finset.sum_congr rfl h1
   rw [Finset.sum_add_distrib] at hadd
   have hcard10:(∑ _u∈Finset.Icc (1:ℕ) 10,(1:ℤ))=10:=by decide
   have hpm:(∑ u∈Finset.Icc (1:ℕ) 10,
     if (1+u)*n ≤ m∧m ≤ (36-u)*n then (1:ℤ) else 0)=(z174 n m:ℤ):=by
    unfold z174;rw [Finset.sum_boole]
   have hmk10:=z177 n m
   omega
  rw [← hsum_eq]
  refine z228 _ _ _ fun u hu=>?_
  rcases Finset.mem_Icc.mp hu with ⟨hu1,hu10⟩
  have hdiff:(36-u)*n-(1+u)*n=(35-2*u)*n:=by
   rw [← Nat.sub_mul];congr 1;omega
  have heq1:((35-2*u:ℕ):ℝ)*((n:ℝ)/p) =
    (((36-u)*n-(1+u)*n:ℕ):ℝ)/p:=by
   rw [hdiff];push_cast;ring
  have heq2:((m+27*n:ℕ):ℝ)/p-((28+u:ℕ):ℝ)*((n:ℝ)/p) =
    ((m:ℝ)-(((1+u)*n:ℕ):ℝ))/p:=by
   push_cast;ring
  have heq3:((63-u:ℕ):ℝ)*((n:ℝ)/p)-((m+27*n:ℕ):ℝ)/p =
    ((((36-u)*n:ℕ):ℝ)-(m:ℝ))/p:=by
   have h63:((63-u:ℕ):ℝ)=63-(u:ℝ):=Nat.cast_sub (by omega)
   have h36:((36-u:ℕ):ℝ)=36-(u:ℝ):=Nat.cast_sub (by omega)
   push_cast [h63,h36];ring
  rw [heq1,heq2,heq3]
  split_ifs with hcond
  ·
   rw [sub_zero]
   refine z198 hcond.1 hcond.2 ?_
   rw [hdiff]
   have:(35-2*u)*n ≤ 33*n:=Nat.mul_le_mul_right n (by omega)
   omega
  ·
   have hab:(1+u)*n ≤ (36-u)*n:=Nat.mul_le_mul_right n (by omega)
   have hnot:m∉Finset.Icc ((1+u)*n) ((36-u)*n):=by
    simpa [Finset.mem_Icc] using hcond
   refine z194 hab hnot ?_ ?_
   ·
    rw [hdiff]
    have:(35-2*u)*n ≤ 33*n:=Nat.mul_le_mul_right n (by omega)
    omega
   ·
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr1,hr2⟩
    have h35:(36-u)*n ≤ 35*n:=Nat.mul_le_mul_right n (by omega)
    omega
 have htot:=z223 hL (z223 hA (z223 hB hC))
 have hval:=htot (z174 n m-i)
 refine z151 ?_ hval
 unfold z164
 have hmk10:=z177 n m
 have:((10-z174 n m:ℕ):ℤ)=10-(z174 n m:ℤ):=Int.ofNat_sub hmk10
 have:((z174 n m-i:ℕ):ℤ)=(z174 n m:ℤ)-(i:ℤ):=Int.ofNat_sub himk
 omega
theorem z72
  (z168:ℕ→ ℕ→ ℕ)
  (hphi_le:∀ n p,0< z168 n p→ ∀ y:ℝ,0 ≤ y→ y< 1 →
   (91*n< p*p∧p ≤ 33*n)∧(z168 n p:ℤ) ≤ z164 ((n:ℝ)/p) y)
  {n:ℕ} (hn:1 ≤ n) :
  ∃ a0 a5 a7 a9 a11:ℤ,
   ((D_B n:ℝ)/((∏ p∈Nat.primesLE (33*n),p^(z168 n p):ℕ):ℝ))*z3 n =
    (a5:ℝ)*z285 5+(a7:ℝ)*z285 7 +
    (a9:ℝ)*z285 9+(a11:ℝ)*z285 11-(a0:ℝ):=by
 set Phi:ℕ:=∏ p∈Nat.primesLE (33*n),p^(z168 n p)
 have hPhi_pos:0< Phi:=by
  refine Finset.prod_pos fun p hp=>pow_pos (Nat.mem_primesLE.mp hp).2.pos _
 have hDB_val:∀ p:ℕ,[Fact p.Prime]→ p ≤ 33*n→ z147 p 12 (D_B n:ℚ):=by
  intro p hp hp33
  have hdiv33:p ∣ Nat.lcmUpto (33*n):=z130 hp.out.pos hp33
  have hdiv34:p ∣ Nat.lcmUpto (34*n):=z130 hp.out.pos (by omega)
  have hdiv35:p ∣ Nat.lcmUpto (35*n):=z130 hp.out.pos (by omega)
  have h12:p^12 ∣ D_B n:=by
   unfold D_B
   have:p^12=p^3*p*p^8:=by ring
   rw [this]
   exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd hdiv35 3) hdiv34)
    (pow_dvd_pow_of_dvd hdiv33 8)
  have h12z:((p^12:ℕ):ℤ) ∣ (D_B n:ℤ):=Int.ofNat_dvd.mpr h12
  simpa using (z150 (p:=p) (D_B n:ℤ) 12).mpr h12z
 have hdiv_Phi:∀ (q:ℚ) (hq_int:z56 (D_B n) q)
   (hq_padic:∀ p:ℕ,∀ (_hp:p∈Nat.primesLE (33*n)),0< z168 n p →
    z147 p (z168 n p:ℤ) ((D_B n:ℚ)*q)),
   ∃ a:ℤ,(a:ℝ)=((D_B n:ℝ)/(Phi:ℝ))*(q:ℝ):=by
  intro q hq_int hq_padic
  rcases hq_int with ⟨z,hz⟩
  have hPhi_dvd:(Phi:ℤ) ∣ z:=by
   rw [show (Phi:ℤ)=∏ p∈Nat.primesLE (33*n),((p^(z168 n p):ℕ):ℤ) by
    simp [Phi,Nat.cast_prod]]
   refine Finset.prod_dvd_of_coprime ?_ ?_
   ·
    intro p1 hp1 p2 hp2 hne
    have hpr1:=(Nat.mem_primesLE.mp hp1).2
    have hpr2:=(Nat.mem_primesLE.mp hp2).2
    have hcop:Nat.Coprime (p1^z168 n p1) (p2^z168 n p2):=
     ((Nat.coprime_primes hpr1 hpr2).mpr hne).pow _ _
    exact hcop.isCoprime
   ·
    intro p hp
    rcases eq_or_ne (z168 n p) 0 with h0 | hpos
    ·
     simp [h0]
    ·
     have:Fact p.Prime:=⟨(Nat.mem_primesLE.mp hp).2⟩
     have hv:=hq_padic p hp (Nat.pos_of_ne_zero hpos)
     rw [← hz] at hv
     exact (z150 z (z168 n p)).mp hv
  rcases hPhi_dvd with ⟨a,ha⟩
  refine ⟨a,?_⟩
  have hPhir:(Phi:ℝ)≠0:=Nat.cast_ne_zero.mpr hPhi_pos.ne'
  have hzr:(z:ℝ)=(D_B n:ℝ)*(q:ℝ):=by exact_mod_cast hz
  have har:(z:ℝ)=(Phi:ℝ)*(a:ℝ):=by exact_mod_cast ha
  field_simp [hPhir];linarith
 have hzeta_int:∀ i:ℕ,1 ≤ i→ i ≤ 10 →
   ∃ a:ℤ,(a:ℝ)=((D_B n:ℝ)/(Phi:ℝ))*(z48 n i:ℝ):=by
  intro i hi1 hi10
  refine hdiv_Phi (z48 n i) (z1 hi1 hi10) ?_
  intro p hp hpos
  have:Fact p.Prime:=⟨(Nat.mem_primesLE.mp hp).2⟩
  unfold z48
  rw [mul_left_comm,Finset.mul_sum]
  refine z152 (b1:=0) (b2:=(z168 n p:ℤ)) (z153 p _) ?_ |>
   fun h=>by simpa using h
  refine z157 fun m hm=>?_
  rcases Finset.mem_Icc.mp hm with ⟨hmlo,hmhi⟩
  by_cases himk:i ≤ z174 n m
  ·
   have hphi:=hphi_le n p hpos (Int.fract (((m+27*n:ℕ):ℝ)/p))
    (Int.fract_nonneg _) (Int.fract_lt_one _)
   have hDB:=hDB_val p hphi.1.2
   have hc:=z34 (p:=p) hmlo hmhi hphi.1.1 hi1 himk
   have hmul:=z152 hDB hc
   refine z151 ?_ hmul
   omega
  ·
   have h0:z32 n i m=0:=by
    unfold z32;rw [if_neg];intro h;exact himk h.2
   rw [h0,mul_zero];exact z158 p _
 have hconst_int:∃ a:ℤ,(a:ℝ)=((D_B n:ℝ)/(Phi:ℝ))*(z47 n:ℝ):=by
  refine hdiv_Phi (z47 n) (z0 n) ?_
  intro p hp hpos
  have:Fact p.Prime:=⟨(Nat.mem_primesLE.mp hp).2⟩
  unfold z47
  rw [Finset.mul_sum]
  refine z157 fun i hi=>?_
  rcases Finset.mem_Icc.mp hi with ⟨hi1,hi10⟩
  rw [mul_left_comm,Finset.mul_sum]
  refine z152 (b1:=0) (b2:=(z168 n p:ℤ)) (z153 p _) ?_ |>
   fun h=>by simpa using h
  refine z157 fun m hm=>?_
  rcases Finset.mem_Icc.mp hm with ⟨hmlo,hmhi⟩
  rw [← mul_assoc,Finset.mul_sum]
  refine z157 fun j hj=>?_
  rcases Finset.mem_Icc.mp hj with ⟨hj1,hjm⟩
  by_cases himk:i ≤ z174 n m
  ·
   have hphi:=hphi_le n p hpos (Int.fract (((m+27*n:ℕ):ℝ)/p))
    (Int.fract_nonneg _) (Int.fract_lt_one _)
   have hDB:=hDB_val p hphi.1.2
   have hc:=z34 (p:=p) hmlo hmhi hphi.1.1 hi1 himk
   have hj_val:z147 p (-((i+2:ℕ):ℤ)) ((1:ℚ)/(j:ℚ)^(i+2)):=by
    have h1:z147 p (-1) (1/((j:ℤ):ℚ)):=
     z155 (by omega) (by rw [Int.natAbs_natCast];omega)
    have hpow:=z156 h1 (i+2)
    have heq:(1/((j:ℤ):ℚ))^(i+2)=(1:ℚ)/(j:ℚ)^(i+2):=by
     push_cast;rw [one_div_pow]
    rw [heq] at hpow
    exact z151 (by omega) hpow
   have hmul:=z152 (z152 hDB hc) hj_val
   rw [← one_div]
   refine z151 ?_ hmul
   omega
  ·
   have h0:z32 n i m=0:=by
    unfold z32;rw [if_neg];intro h;exact himk h.2
   rw [h0,mul_zero,zero_mul];exact z158 p _
 rcases hconst_int with ⟨a0,ha0⟩
 rcases hzeta_int 3 (by omega) (by omega) with ⟨a5,ha5⟩
 rcases hzeta_int 5 (by omega) (by omega) with ⟨a7,ha7⟩
 rcases hzeta_int 7 (by omega) (by omega) with ⟨a9,ha9⟩
 rcases hzeta_int 9 (by omega) (by omega) with ⟨a11,ha11⟩
 refine ⟨a0,a5,a7,a9,a11,?_⟩
 rw [z6 hn]
 rw [ha0,ha5,ha7,ha9,ha11]
 ring
noncomputable def z88 (n:ℕ) (z:ℂ):ℂ:=
 ((-1:ℂ)^n)*Complex.cos ((Real.pi:ℂ)*z) *
  ((z286 n:ℚ):ℂ) *
  (((37*n:ℕ):ℂ)+2*z) *
  (Complex.Gamma z^3*Complex.Gamma ((27*n+1:ℕ)-z)^3 *
   (Complex.Gamma (z+(64*n+1:ℕ))/Complex.Gamma (z+(37*n+1:ℕ)))^3) *
  ∏ u∈Finset.Icc 1 10,
   (Complex.Gamma (z+((1+u)*n:ℕ))/Complex.Gamma (z+((36-u)*n+1:ℕ)))
lemma z92 {z:ℂ} (hz:∀ k:ℕ,z≠(k:ℂ)) (N:ℕ) :
  Complex.Gamma ((N+1:ℕ)-z) =
   ((-1:ℂ)^N)*(∏ m∈Finset.Icc 1 N,(z-(m:ℂ)))*Complex.Gamma (1-z):=by
 induction N with
 | zero=>simp
 | succ N ih =>
  have harg:(((N+1+1:ℕ):ℂ)-z)=(((N+1:ℕ):ℂ)-z)+1:=by push_cast;ring
  have hne:(((N+1:ℕ):ℂ)-z)≠0:=by
   intro heq;exact hz (N+1) (sub_eq_zero.mp heq).symm
  rw [harg,Complex.Gamma_add_one _ hne,ih,Finset.prod_Icc_succ_top (by omega:1 ≤ N+1)]
  rw [pow_succ];push_cast;ring
lemma z91 {z:ℂ} (hz:0< z.re) (a b:ℕ) (hab:a ≤ b) :
  (∏ m∈Finset.Icc a b,(z+(m:ℂ)))*Complex.Gamma (z+(a:ℂ)) =
   Complex.Gamma (z+((b+1:ℕ):ℂ)):=by
 induction b,hab using Nat.le_induction with
 | base =>
  simp only [Finset.Icc_self,Finset.prod_singleton]
  have harg:z+((a+1:ℕ):ℂ)=(z+(a:ℂ))+1:=by push_cast;ring
  have hne:z+(a:ℂ)≠0:=by
   intro h;have hre:=congr_arg Complex.re h;simp at hre;linarith
  rw [harg,Complex.Gamma_add_one _ hne]
 | succ k hle ih =>
  rw [Finset.prod_Icc_succ_top (by omega:a ≤ k+1),mul_right_comm,ih]
  have harg:z+((k+1+1:ℕ):ℂ)=(z+((k+1:ℕ):ℂ))+1:=by push_cast;ring
  have hne:z+((k+1:ℕ):ℂ)≠0:=by
   intro h;have hre:=congr_arg Complex.re h;simp at hre;linarith
  rw [harg,Complex.Gamma_add_one _ hne,mul_comm]
theorem z25 {n:ℕ} {z:ℂ}
  (hz_re:0< z.re) (hz_not_int:∀ k:ℤ,z≠(k:ℂ)) :
  z23 n z *
   ((Real.pi:ℂ)^3*Complex.cos ((Real.pi:ℂ)*z) /
    Complex.sin ((Real.pi:ℂ)*z)^3) =
  z88 n z:=by
 have hz_nat:∀ k:ℕ,z≠(k:ℂ):=fun k=>by simpa using hz_not_int (k:ℤ)
 have hGamma_pos_ne:∀ a:ℕ,Complex.Gamma (z+(a:ℂ))≠0:=fun a =>
  Complex.Gamma_ne_zero_of_re_pos (by simp;linarith)
 have hrefl:Complex.Gamma z*Complex.Gamma (1-z) =
   (Real.pi:ℂ)/Complex.sin ((Real.pi:ℂ)*z):=Complex.Gamma_mul_Gamma_one_sub z
 have hA_refl:(∏ m∈Finset.Icc 1 (27*n),(z-(m:ℂ))) *
   ((Real.pi:ℂ)/Complex.sin ((Real.pi:ℂ)*z)) =
   ((-1:ℂ)^(27*n))*(Complex.Gamma z*Complex.Gamma ((27*n+1:ℕ)-z)):=by
  rw [z92 hz_nat (27*n),← hrefl]
  have hs2:((-1:ℂ)^(27*n))*((-1:ℂ)^(27*n))=1:=by
   rw [← pow_add,← two_mul,pow_mul];norm_num
  linear_combination -(Complex.Gamma z*Complex.Gamma (1-z) *
   ∏ m∈Finset.Icc 1 (27*n),(z-(m:ℂ)))*hs2
 have hA3:(∏ m∈Finset.Icc 1 (27*n),(z-(m:ℂ)))^3 *
   ((Real.pi:ℂ)^3/Complex.sin ((Real.pi:ℂ)*z)^3) =
   ((-1:ℂ)^n)*(Complex.Gamma z^3*Complex.Gamma ((27*n+1:ℕ)-z)^3):=by
  have hcube:=congr_arg (fun w:ℂ=>w^3) hA_refl
  rw [mul_pow,div_pow,mul_pow,mul_pow,← pow_mul] at hcube
  have hpow81:((-1:ℂ)^(27*n*3))=(-1:ℂ)^n:=by
   rw [show 27*n*3=2*(40*n)+n by omega,pow_add,pow_mul]
   norm_num
  rwa [hpow81] at hcube
 have hB:(∏ m∈Finset.Icc (37*n+1) (64*n),(z+(m:ℂ))) =
   Complex.Gamma (z+(64*n+1:ℕ))/Complex.Gamma (z+(37*n+1:ℕ)):=by
  rcases eq_or_ne n 0 with rfl | hn0
  ·
   have hne1:Complex.Gamma (z+1)≠0:=by simpa using hGamma_pos_ne 1
   simp [hne1]
  ·
   rw [eq_div_iff (hGamma_pos_ne (37*n+1))]
   exact z91 hz_re (37*n+1) (64*n) (by omega)
 have hC:(∏ u∈Finset.Icc 1 10,∏ r∈Finset.Icc ((1+u)*n) ((36-u)*n),(z+(r:ℂ)))⁻¹ =
   ∏ u∈Finset.Icc 1 10,
    (Complex.Gamma (z+((1+u)*n:ℕ))/Complex.Gamma (z+((36-u)*n+1:ℕ))):=by
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun u hu=>?_
  have hab:(1+u)*n ≤ (36-u)*n:=Nat.mul_le_mul_right n (by have:=Finset.mem_Icc.mp hu;omega)
  have hprod:=z91 hz_re ((1+u)*n) ((36-u)*n) hab
  have hne2:=hGamma_pos_ne ((36-u)*n+1)
  have hprod_ne:(∏ r∈Finset.Icc ((1+u)*n) ((36-u)*n),(z+(r:ℂ)))≠0:=by
   intro h0;rw [h0,zero_mul] at hprod;exact hne2 hprod.symm
  rw [eq_div_iff hne2,inv_mul_eq_iff_eq_mul₀ hprod_ne]
  exact hprod.symm
 unfold z23 z88
 rw [div_eq_mul_inv,hC,hB]
 have hstep:(Real.pi:ℂ)^3*Complex.cos ((Real.pi:ℂ)*z)/Complex.sin ((Real.pi:ℂ)*z)^3 =
   ((Real.pi:ℂ)^3/Complex.sin ((Real.pi:ℂ)*z)^3)*Complex.cos ((Real.pi:ℂ)*z):=by ring
 rw [hstep]
 linear_combination ((z286 n:ℚ):ℂ)*(((37*n:ℕ):ℂ)+2*z) *
  (Complex.Gamma (z+(64*n+1:ℕ))/Complex.Gamma (z+(37*n+1:ℕ)))^3 *
  (∏ u∈Finset.Icc 1 10,
   (Complex.Gamma (z+((1+u)*n:ℕ))/Complex.Gamma (z+((36-u)*n+1:ℕ)))) *
  Complex.cos ((Real.pi:ℂ)*z)*hA3
theorem z7
  (hInt1:∀ (i:ℕ),1 ≤ i→ ∀ (M m:ℕ),0< m →
   Integrable (fun y:ℝ =>
    ((((M:ℂ)+1/2+(y:ℂ)*I)+(m:ℂ))⁻¹^i) *
     (2*(Real.pi:ℂ)^3*Complex.cos ((Real.pi:ℂ)*((M:ℂ)+1/2+(y:ℂ)*I)) /
      Complex.sin ((Real.pi:ℂ)*((M:ℂ)+1/2+(y:ℂ)*I))^3)) ∧
   ∫ y:ℝ,((((M:ℂ)+1/2+(y:ℂ)*I)+(m:ℂ))⁻¹^i) *
     (2*(Real.pi:ℂ)^3*Complex.cos ((Real.pi:ℂ)*((M:ℂ)+1/2+(y:ℂ)*I)) /
      Complex.sin ((Real.pi:ℂ)*((M:ℂ)+1/2+(y:ℂ)*I))^3) =
    -2*(Real.pi:ℂ) *
     ∑' t:ℕ,((i*(i+1):ℕ):ℂ)/((((M+t+1:ℕ):ℂ)+(m:ℂ))^(i+2)))
  {n M:ℕ} (hn:1 ≤ n) (hM:M ≤ 27*n) :
  Integrable (fun y:ℝ=>z88 n ((M:ℂ)+1/2+(y:ℂ)*I)) ∧
  ((z3 n:ℂ)) =
   -(1/(2*(Real.pi:ℂ))) *
    ∫ y:ℝ,z88 n ((M:ℂ)+1/2+(y:ℂ)*I):=by
 let z:ℝ→ ℂ:=fun y=>(M:ℂ)+1/2+(y:ℂ)*I
 let K:ℝ→ ℂ:=fun y =>
  2*(Real.pi:ℂ)^3*Complex.cos ((Real.pi:ℂ)*z y) /
   Complex.sin ((Real.pi:ℂ)*z y)^3
 have hz_re:∀ y:ℝ,0< (z y).re:=fun y=>by
  simp only [z,Complex.add_re,Complex.natCast_re,Complex.div_ofNat_re,Complex.one_re,
   Complex.mul_re,Complex.ofReal_re,Complex.I_re,mul_zero,Complex.ofReal_im,Complex.I_im,
   mul_one,sub_self,add_zero]
  positivity
 have hz_not_int:∀ (y:ℝ) (k:ℤ),z y≠(k:ℂ):=by
  intro y k heq
  have hre:=congr_arg Complex.re heq
  simp only [z,Complex.add_re,Complex.natCast_re,Complex.div_ofNat_re,Complex.one_re,
   Complex.mul_re,Complex.ofReal_re,Complex.I_re,mul_zero,Complex.ofReal_im,Complex.I_im,
   mul_one,sub_self,add_zero,Complex.intCast_re] at hre
  have h2:2*(M:ℤ)+1=2*k:=by
   have:(2*(M:ℝ)+1)=2*(k:ℝ):=by linarith
   exact_mod_cast this
  omega
 have hz_ne_neg:∀ (y:ℝ),∀ m∈Finset.Icc (2*n) (35*n),z y+(m:ℂ)≠0:=by
  intro y m _ heq
  have hre:=congr_arg Complex.re heq
  simp only [Complex.add_re,Complex.natCast_re,Complex.zero_re] at hre
  have:=hz_re y;linarith [Nat.cast_nonneg (α:=ℝ) m]
 have hpt:∀ y:ℝ,
   2*z88 n (z y) =
    ∑ m∈Finset.Icc (2*n) (35*n),∑ i∈Finset.Icc 1 10,
     ((z32 n i m:ℚ):ℂ)*(((z y+(m:ℂ))⁻¹^i)*K y):=by
  intro y
  rw [← z25 (hz_re y) (hz_not_int y)]
  rw [z24 hn (hz_ne_neg y)]
  have hK:2*(z23 n (z y) *
    ((Real.pi:ℂ)^3*Complex.cos ((Real.pi:ℂ)*z y) /
     Complex.sin ((Real.pi:ℂ)*z y)^3)) =
    z23 n (z y)*K y:=by
   dsimp only [K];ring
  rw [← z24 hn (hz_ne_neg y),hK,z24 hn (hz_ne_neg y)]
  simp_rw [Finset.sum_mul,mul_assoc]
 have hint_term:∀ m∈Finset.Icc (2*n) (35*n),∀ i∈Finset.Icc 1 10,
   Integrable (fun y:ℝ=>((z32 n i m:ℚ):ℂ)*(((z y+(m:ℂ))⁻¹^i)*K y)):=by
  intro m hm i hi
  have hm_pos:0< m:=by have:=(Finset.mem_Icc.mp hm).1;omega
  exact ((hInt1 i (Finset.mem_Icc.mp hi).1 M m hm_pos).1).const_mul _
 have hint_two:Integrable (fun y:ℝ=>2*z88 n (z y)):=by
  rw [show (fun y:ℝ=>2*z88 n (z y)) =
    (fun y:ℝ=>∑ m∈Finset.Icc (2*n) (35*n),∑ i∈Finset.Icc 1 10,
     ((z32 n i m:ℚ):ℂ)*(((z y+(m:ℂ))⁻¹^i)*K y)) from funext hpt]
  exact integrable_finsetSum _ fun m hm=>integrable_finsetSum _ fun i hi=>hint_term m hm i hi
 have hint_gamma:Integrable (fun y:ℝ=>z88 n (z y)):=by
  have:=hint_two.const_mul (1/2:ℂ)
  refine this.congr (Filter.Eventually.of_forall fun y=>by ring)
 refine ⟨hint_gamma,?_⟩
 have hint_eq:∫ y:ℝ,2*z88 n (z y) =
   -2*(Real.pi:ℂ) *
    ∑ m∈Finset.Icc (2*n) (35*n),∑ i∈Finset.Icc 1 10,
     ((z32 n i m:ℚ):ℂ) *
      ∑' t:ℕ,((i*(i+1):ℕ):ℂ)/((((M+t+1:ℕ):ℂ)+(m:ℂ))^(i+2)):=by
  rw [show (fun y:ℝ=>2*z88 n (z y)) =
    (fun y:ℝ=>∑ m∈Finset.Icc (2*n) (35*n),∑ i∈Finset.Icc 1 10,
     ((z32 n i m:ℚ):ℂ)*(((z y+(m:ℂ))⁻¹^i)*K y)) from funext hpt]
  rw [integral_finsetSum _ (fun m hm=>integrable_finsetSum _ fun i hi=>hint_term m hm i hi)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm=>?_
  rw [integral_finsetSum _ (fun i hi=>hint_term m hm i hi),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi=>?_
  have hm_pos:0< m:=by have:=(Finset.mem_Icc.mp hm).1;omega
  rw [integral_const_mul,(hInt1 i (Finset.mem_Icc.mp hi).1 M m hm_pos).2]
  ring
 have htsum_eq:(∑ m∈Finset.Icc (2*n) (35*n),∑ i∈Finset.Icc 1 10,
   ((z32 n i m:ℚ):ℂ) *
    ∑' t:ℕ,((i*(i+1):ℕ):ℂ)/((((M+t+1:ℕ):ℂ)+(m:ℂ))^(i+2))) =
   ((2*z3 n:ℝ):ℂ):=by
  have hreal_term:∀ m∈Finset.Icc (2*n) (35*n),∀ i∈Finset.Icc 1 10,
    ((z32 n i m:ℚ):ℂ) *
     (∑' t:ℕ,((i*(i+1):ℕ):ℂ)/((((M+t+1:ℕ):ℂ)+(m:ℂ))^(i+2))) =
    (((∑' t:ℕ,((i*(i+1):ℕ):ℝ)*((z32 n i m:ℚ):ℝ) /
      ((((M+t:ℕ):ℝ)+1)+(m:ℝ))^(i+2)):ℝ):ℂ):=by
   intro m _ i _
   rw [Complex.ofReal_tsum,← tsum_mul_left]
   congr 1;ext t
   push_cast;ring
  rw [Finset.sum_congr rfl fun m hm=>Finset.sum_congr rfl fun i hi=>hreal_term m hm i hi]
  simp_rw [← Complex.ofReal_sum]
  congr 1
  have hsumm:∀ m∈Finset.Icc (2*n) (35*n),∀ i∈Finset.Icc 1 10,
    Summable (fun t:ℕ=>((i*(i+1):ℕ):ℝ)*((z32 n i m:ℚ):ℝ) /
     ((((M+t:ℕ):ℝ)+1)+(m:ℝ))^(i+2)):=by
   intro m _ i hi
   have h1:=(z266 (j:=i+2) (by omega) (M+m)).mul_left
    (((i*(i+1):ℕ):ℝ)*((z32 n i m:ℚ):ℝ))
   refine h1.congr fun t=>?_
   push_cast;ring
  have hswap:(∑ m∈Finset.Icc (2*n) (35*n),∑ i∈Finset.Icc 1 10,
    ∑' t:ℕ,((i*(i+1):ℕ):ℝ)*((z32 n i m:ℚ):ℝ) /
     ((((M+t:ℕ):ℝ)+1)+(m:ℝ))^(i+2)) =
    ∑' t:ℕ,z21 n (((M+t:ℕ):ℝ)+1):=by
   unfold z21
   have hhas:HasSum (fun t:ℕ=>∑ m∈Finset.Icc (2*n) (35*n),∑ i∈Finset.Icc 1 10,
     ((i*(i+1):ℕ):ℝ)*((z32 n i m:ℚ):ℝ) /
      ((((M+t:ℕ):ℝ)+1)+(m:ℝ))^(i+2))
     (∑ m∈Finset.Icc (2*n) (35*n),∑ i∈Finset.Icc 1 10,
      ∑' t:ℕ,((i*(i+1):ℕ):ℝ)*((z32 n i m:ℚ):ℝ) /
       ((((M+t:ℕ):ℝ)+1)+(m:ℝ))^(i+2)):=
    hasSum_sum fun m hm=>hasSum_sum fun i hi=>(hsumm m hm i hi).hasSum
   exact hhas.tsum_eq.symm
  rw [hswap]
  have hsumm_all:Summable (fun k:ℕ=>z21 n ((k:ℝ)+1)):=by
   unfold z21
   refine summable_sum fun m hm=>summable_sum fun i hi=>?_
   have h1:=(z266 (j:=i+2) (by omega) m).mul_left
    (((i*(i+1):ℕ):ℝ)*((z32 n i m:ℚ):ℝ))
   refine h1.congr fun k=>by ring
  have hsplit:=hsumm_all.sum_add_tsum_nat_add M
  have hhead:∑ k∈Finset.range M,z21 n ((k:ℝ)+1)=0:=by
   refine Finset.sum_eq_zero fun k hk=>?_
   have hkM:k< M:=Finset.mem_range.mp hk
   have hcast:(k:ℝ)+1=((k+1:ℕ):ℝ):=by push_cast;rfl
   rw [hcast]
   exact z22 hn (by omega) (by omega)
  rw [hhead,zero_add] at hsplit
  have hcomm:(fun t:ℕ=>z21 n (((M+t:ℕ):ℝ)+1)) =
    (fun t:ℕ=>z21 n (((t+M:ℕ):ℝ)+1)):=by
   ext t;rw [add_comm M t]
  rw [hcomm,hsplit]
  unfold z3;ring
 rw [integral_const_mul,htsum_eq] at hint_eq
 have hpi:(Real.pi:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
 have h2pi:(2:ℂ)*(Real.pi:ℂ)≠0:=mul_ne_zero two_ne_zero hpi
 push_cast at hint_eq
 change ((z3 n:ℂ))=-(1/(2*(Real.pi:ℂ)))*∫ y:ℝ,z88 n (z y)
 have hmul:(2*(Real.pi:ℂ))*((z3 n:ℂ)) =
   (2*(Real.pi:ℂ))*(-(1/(2*(Real.pi:ℂ)))*∫ y:ℝ,z88 n (z y)):=by
  have hcancel:(2*(Real.pi:ℂ))*(-(1/(2*(Real.pi:ℂ)))*∫ y:ℝ,z88 n (z y)) =
    -(∫ y:ℝ,z88 n (z y)):=by
   rw [← mul_assoc,mul_neg,mul_one_div_cancel h2pi];ring
  rw [hcancel]
  linear_combination hint_eq/2
 exact mul_left_cancel₀ h2pi hmul
end Z4
end PolylogZudilin
