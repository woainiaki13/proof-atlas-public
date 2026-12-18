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

import Conjectures.Goldbach.PolylogBeukersTangHypergeometricIrrationality.FwA

namespace PolylogZudilin
namespace Z4
open scoped BigOperators
open Finset Polynomial Complex MeasureTheory
abbrev PS:=ℕ→ ℚ
def psOne:PS:=fun d=>if d=0 then 1 else 0
def z238 (c:ℚ) (f:PS):PS:=fun d=>c*f d
def psMul (f g:PS):PS:=fun d =>
 ∑ r∈Finset.range (d+1),f r*g (d-r)
def psPow (f:PS):ℕ→ PS
 | 0=>psOne
 | k+1=>psMul f (psPow f k)
lemma z212 (f g:PS):psMul f g=psMul g f:=by
 funext d
 unfold psMul
 refine Finset.sum_bij (fun r _=>d-r) ?_ ?_ ?_ ?_
 ·
  intro r hr;simp only [Finset.mem_range] at hr ⊢;omega
 ·
  intro r1 hr1 r2 hr2 h;simp only [Finset.mem_range] at hr1 hr2;omega
 ·
  intro r hr;simp only [Finset.mem_range] at hr
  exact ⟨d-r,Finset.mem_range.mpr (by omega),by omega⟩
 ·
  intro r hr
  simp only [Finset.mem_range] at hr
  have hsub:d-(d-r)=r:=by omega
  rw [mul_comm,hsub]
lemma z211 (f g h:PS):psMul (psMul f g) h=psMul f (psMul g h):=by
 funext d
 unfold psMul
 simp_rw [Finset.sum_mul,Finset.mul_sum]
 have hL:(∑ x∈Finset.range (d+1),∑ i∈Finset.range (x+1),f i*g (x-i)*h (d-x)) =
   ∑ p∈(Finset.range (d+1)).sigma (fun x=>Finset.range (x+1)),
    f p.2*g (p.1-p.2)*h (d-p.1):=
  (Finset.sum_sigma (Finset.range (d+1)) (fun x=>Finset.range (x+1))
   (fun p=>f p.2*g (p.1-p.2)*h (d-p.1))).symm
 have hR:(∑ x∈Finset.range (d+1),∑ i∈Finset.range (d-x+1),f x*(g i*h (d-x-i))) =
   ∑ p∈(Finset.range (d+1)).sigma (fun x=>Finset.range (d-x+1)),
    f p.1*(g p.2*h (d-p.1-p.2)):=
  (Finset.sum_sigma (Finset.range (d+1)) (fun x=>Finset.range (d-x+1))
   (fun p=>f p.1*(g p.2*h (d-p.1-p.2)))).symm
 rw [hL,hR]
 refine Finset.sum_bij (fun p _=>(⟨p.2,p.1-p.2⟩ : Σ _:ℕ,ℕ)) ?_ ?_ ?_ ?_
 ·
  intro ⟨r,a⟩ hp
  simp only [Finset.mem_sigma,Finset.mem_range] at hp ⊢
  omega
 ·
  intro ⟨r1,a1⟩ hp1 ⟨r2,a2⟩ hp2 heq
  simp only [Finset.mem_sigma,Finset.mem_range] at hp1 hp2
  simp only [Sigma.mk.inj_iff,heq_eq_eq] at heq
  have ha:a1=a2:=heq.1
  have hr:r1=r2:=by omega
  subst ha;subst hr;rfl
 ·
  intro ⟨a,b⟩ hp
  simp only [Finset.mem_sigma,Finset.mem_range] at hp
  refine ⟨⟨a+b,a⟩,?_,?_⟩
  ·
   simp only [Finset.mem_sigma,Finset.mem_range];omega
  ·
   simp
 ·
  intro ⟨r,a⟩ hp
  simp only [Finset.mem_sigma,Finset.mem_range] at hp
  rw [mul_assoc,show d-a-(r-a)=d-r by omega]
instance:Std.Commutative psMul:=⟨z212⟩
instance:Std.Associative psMul:=⟨z211⟩
def z230 {ι : Type*} (s:Finset ι) (f:ι→ PS):PS:=
 s.fold psMul psOne f
lemma z213 (f:PS):psMul f psOne=f:=by
 funext d
 unfold psMul psOne
 rw [Finset.sum_eq_single d]
 ·
  simp
 ·
  intro r hr hne
  have:d-r≠0:=by simp only [Finset.mem_range] at hr;omega
  simp [this]
 ·
  intro h;exfalso;exact h (Finset.mem_range.mpr (by omega))
lemma z220 (f:PS):psMul psOne f=f:=by
 rw [z212,z213]
lemma z240 (c:ℚ) (f g:PS) :
  psMul (z238 c f) g=z238 c (psMul f g):=by
 funext d;unfold psMul z238
 rw [Finset.mul_sum]
 refine Finset.sum_congr rfl fun r _=>by ring
lemma z241 (c:ℚ) (f g:PS) :
  psMul f (z238 c g)=z238 c (psMul f g):=by
 rw [z212,z240,z212]
lemma z239 (c1 c2:ℚ) (f:PS) :
  z238 c1 (z238 c2 f)=z238 (c1*c2) f:=by
 funext d;unfold z238;ring
lemma z242 (f:PS):z238 1 f=f:=by
 funext d;simp [z238]
lemma z210 (f g h:PS) :
  psMul f (fun d=>g d+h d)=(fun d=>psMul f g d+psMul f h d):=by
 funext d;unfold psMul
 rw [← Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun r _=>by ring
lemma z214 {ι : Type*} (s:Finset ι) (f:PS) (g:ι→ PS) :
  psMul f (fun d=>∑ i∈s,g i d)=(fun d=>∑ i∈s,psMul f (g i) d):=by
 classical
 induction s using Finset.induction with
 | empty=>funext d;simp [psMul]
 | insert a s ha ih =>
  funext d
  simp only [Finset.sum_insert ha]
  have h1:=congr_fun (z210 f (g a) (fun d=>∑ i∈s,g i d)) d
  rw [h1,congr_fun ih d]
lemma z232 {ι : Type*} (f:ι→ PS) :
  z230 (∅ : Finset ι) f=psOne:=by
 simp [z230]
lemma z233 {ι : Type*} [DecidableEq ι] {a:ι} {s:Finset ι} (ha:a∉s)
  (f:ι→ PS) :
  z230 (insert a s) f=psMul (f a) (z230 s f):=by
 simp [z230,Finset.fold_insert ha]
lemma z231 {ι : Type*} {s t:Finset ι} (h:s=t) (f g:ι→ PS)
  (hfg:∀ i∈t,f i=g i):z230 s f=z230 t g:=by
 subst h
 classical
 induction s using Finset.induction with
 | empty=>simp [z230]
 | insert a s ha ih =>
  rw [z233 ha,z233 ha,hfg a (Finset.mem_insert_self a s),
   ih (fun i hi=>hfg i (Finset.mem_insert_of_mem hi))]
lemma z234 {ι : Type*} (s:Finset ι) (f g:ι→ PS) :
  z230 s (fun i=>psMul (f i) (g i))=psMul (z230 s f) (z230 s g):=by
 classical
 induction s using Finset.induction with
 | empty=>simp [z230,z213]
 | insert a s ha ih =>
  rw [z233 ha,z233 ha,z233 ha,ih]
  rw [z211,← z211 (g a),z212 (g a) (z230 s f),
   z211 (z230 s f),← z211]
lemma z236 {ι : Type*} (s:Finset ι) (c:ι→ ℚ) (f:ι→ PS) :
  z230 s (fun i=>z238 (c i) (f i))=z238 (∏ i∈s,c i) (z230 s f):=by
 classical
 induction s using Finset.induction with
 | empty=>simp [z230,z242]
 | insert a s ha ih =>
  rw [z233 ha,ih,z240,z241,z239,
   Finset.prod_insert ha,z233 ha]
lemma z237 {ι : Type*} [DecidableEq ι] {s t:Finset ι} (hd:Disjoint s t)
  (f:ι→ PS) :
  z230 (s ∪ t) f=psMul (z230 s f) (z230 t f):=by
 induction s using Finset.induction with
 | empty=>simp [z230,z220]
 | insert a s ha ih =>
  have ha_t:a∉t:=fun h=>Finset.disjoint_left.mp hd (Finset.mem_insert_self a s) h
  have hd':Disjoint s t:=Finset.disjoint_of_subset_left (Finset.subset_insert a s) hd
  rw [Finset.insert_union,z233 (by simp [ha,ha_t]),z233 ha,ih hd',z211]
lemma z235 {ι : Type*} (s:Finset ι) :
  z230 s (fun _=>psOne)=psOne:=by
 classical
 induction s using Finset.induction with
 | empty=>simp [z230]
 | insert a s ha ih=>rw [z233 ha,ih,z213]
def toPS (p:Polynomial ℚ):PS:=fun d=>p.coeff d
lemma z276:toPS 1=psOne:=by
 funext d;simp [toPS,psOne,Polynomial.coeff_one]
lemma z272 (c:ℚ):toPS (C c)=z238 c psOne:=by
 funext d;simp [toPS,z238,psOne,Polynomial.coeff_C]
lemma z273 (c:ℚ) (p:Polynomial ℚ) :
  toPS (C c*p)=z238 c (toPS p):=by
 funext d;simp [toPS,z238]
lemma z274 (p q:Polynomial ℚ) :
  toPS (p+q)=fun d=>toPS p d+toPS q d:=by
 funext d;simp [toPS]
lemma z279 {ι : Type*} (s:Finset ι) (f:ι→ Polynomial ℚ) :
  toPS (∑ i∈s,f i)=fun d=>∑ i∈s,toPS (f i) d:=by
 funext d;simp [toPS,Polynomial.finsetSum_coeff]
lemma z275 (p q:Polynomial ℚ):toPS (p*q)=psMul (toPS p) (toPS q):=by
 funext d
 unfold toPS psMul
 rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b=>p.coeff a*q.coeff b)]
lemma z277 (p:Polynomial ℚ) (k:ℕ):toPS (p^k)=psPow (toPS p) k:=by
 induction k with
 | zero=>simp [psPow,z276]
 | succ k ih=>rw [pow_succ',z275,ih,psPow]
lemma z278 {ι : Type*} (s:Finset ι) (f:ι→ Polynomial ℚ) :
  toPS (∏ i∈s,f i)=z230 s (fun i=>toPS (f i)):=by
 classical
 induction s using Finset.induction with
 | empty=>simp [z230,z276]
 | insert a s ha ih=>rw [Finset.prod_insert ha,z275,ih,z233 ha]
def z208 (a:ℚ):PS:=fun d=>(-1:ℚ)^d/a^(d+1)
lemma z215 {a:ℚ} (ha:a≠0) :
  psMul (toPS (X+C a)) (z208 a)=psOne:=by
 funext d
 unfold psMul toPS z208 psOne
 cases d with
 | zero=>simp [ha]
 | succ d =>
  rw [if_neg (Nat.succ_ne_zero d)]
  have hcoeff:∀ r:ℕ,(X+C a:Polynomial ℚ).coeff r =
    (if r=1 then 1 else 0)+(if r=0 then a else 0):=by
   intro r;simp [Polynomial.coeff_X,Polynomial.coeff_C,eq_comm]
  rw [Finset.sum_range_succ']
  simp only [hcoeff,zero_ne_one,↓reduceIte,zero_add,Nat.sub_zero]
  rw [Finset.sum_eq_single 0]
  ·
   simp only [Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceIte,add_zero,one_mul,
    Nat.succ_sub_one,zero_add]
   have h1:a*((-1:ℚ)^(d+1)/a^(d+1+1))=-((-1:ℚ)^d/a^(d+1)):=by
    have hp:a^(d+1+1)=a*a^(d+1):=by ring
    rw [hp,pow_succ]
    field_simp [ha,pow_ne_zero (d+1) ha]
   linarith
  ·
   intro b hb hne
   simp only [Finset.mem_range] at hb
   have hb1:b+1≠1:=by omega
   have hb0:b+1≠0:=by omega
   rw [if_neg hb1,if_neg hb0,add_zero,zero_mul]
  ·
   intro h;exfalso;exact h (Finset.mem_range.mpr (by omega))
def z216 (f:PS):PS:=fun d=>(-1:ℚ)^d*f d
lemma z217 (f g:PS) :
  z216 (psMul f g)=psMul (z216 f) (z216 g):=by
 funext d
 unfold z216 psMul
 rw [Finset.mul_sum]
 refine Finset.sum_congr rfl fun r hr=>?_
 have hrd:r ≤ d:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
 have hpow:(-1:ℚ)^d=(-1:ℚ)^r*(-1:ℚ)^(d-r):=by
  rw [← pow_add,Nat.add_sub_of_le hrd]
 rw [hpow];ring
lemma z218 (c:ℚ) (f:PS) :
  z216 (z238 c f)=z238 c (z216 f):=by
 funext d;unfold z216 z238;ring
lemma z219 (p:Polynomial ℚ) :
  z216 (toPS p)=toPS (p.comp (-X)):=by
 funext d
 unfold z216 toPS
 induction p using Polynomial.induction_on' with
 | add p q ihp ihq =>
  rw [Polynomial.add_comp,Polynomial.coeff_add,Polynomial.coeff_add,mul_add,ihp,ihq]
 | monomial n a =>
  rw [Polynomial.monomial_comp,Polynomial.coeff_monomial]
  have hpow:(-X:Polynomial ℚ)^n=C ((-1:ℚ)^n)*X^n:=by
   rw [show (-X:Polynomial ℚ)=C (-1:ℚ)*X by simp,mul_pow,← C_pow]
  rw [hpow,← mul_assoc,← C_mul,Polynomial.coeff_C_mul_X_pow]
  by_cases h:d=n
  ·
   subst h;simp;ring
  ·
   simp [h,Ne.symm h]
lemma z26 {p:Polynomial ℚ} {k:ℕ}
  (h:∀ d< k,p.coeff d=0):X^k ∣ p:=by
 rw [Polynomial.X_pow_dvd_iff]
 exact h
def z56 (D:ℕ) (q:ℚ):Prop:=
 ∃ z:ℤ,(z:ℚ)=(D:ℚ)*q
lemma z67 (D:ℕ):z56 D 0:=⟨0,by simp⟩
lemma z59 (z:ℤ):z56 1 (z:ℚ):=⟨z,by simp⟩
lemma z62 (n:ℕ):z56 1 (n:ℚ):=⟨n,by simp⟩
lemma z58 {D1 D2:ℕ} {q:ℚ} (hd:D1 ∣ D2) (h:z56 D1 q) :
  z56 D2 q:=by
 rcases hd with ⟨k,rfl⟩
 rcases h with ⟨z,hz⟩
 refine ⟨z*k,?_⟩
 push_cast
 linear_combination (k:ℚ)*hz
lemma z57 {D:ℕ} {q1 q2:ℚ} (h1:z56 D q1) (h2:z56 D q2) :
  z56 D (q1+q2):=by
 rcases h1 with ⟨z1,hz1⟩;rcases h2 with ⟨z2,hz2⟩
 refine ⟨z1+z2,?_⟩;push_cast;linear_combination hz1+hz2
lemma z63 {D:ℕ} {q:ℚ} (h:z56 D q):z56 D (-q):=by
 rcases h with ⟨z,hz⟩
 refine ⟨-z,?_⟩;push_cast;linear_combination -hz
lemma z66 {ι : Type*} {D:ℕ} {s:Finset ι} {f:ι→ ℚ}
  (h:∀ i∈s,z56 D (f i)):z56 D (∑ i∈s,f i):=by
 classical
 induction s using Finset.induction with
 | empty=>simpa using z67 D
 | insert a s ha ih =>
  rw [Finset.sum_insert ha]
  exact z57 (h a (Finset.mem_insert_self a s))
   (ih fun i hi=>h i (Finset.mem_insert_of_mem hi))
lemma z61 {D1 D2:ℕ} {q1 q2:ℚ} (h1:z56 D1 q1) (h2:z56 D2 q2) :
  z56 (D1*D2) (q1*q2):=by
 rcases h1 with ⟨z1,hz1⟩;rcases h2 with ⟨z2,hz2⟩
 refine ⟨z1*z2,?_⟩
 push_cast;rw [hz1,hz2];ring
lemma z60 {D:ℕ} (c:ℤ) {q:ℚ} (h:z56 D q) :
  z56 D ((c:ℚ)*q):=by
 simpa using z61 (z59 c) h
lemma z65 {D m:ℕ} (hm:0< m) (hd:m ∣ D) :
  z56 D (1/(m:ℚ)):=by
 rcases hd with ⟨k,rfl⟩
 refine ⟨k,?_⟩
 have hmq:(m:ℚ)≠0:=Nat.cast_ne_zero.mpr hm.ne'
 push_cast;field_simp [hmq]
lemma z64 {D:ℕ} {a:ℤ} (ha:a≠0) (hd:a.natAbs ∣ D) :
  z56 D (1/(a:ℚ)):=by
 have hm:0< a.natAbs:=Int.natAbs_pos.mpr ha
 have h1:=z65 hm hd
 rcases Int.natAbs_eq a with hpos | hneg
 ·
  have:(a:ℚ)=(a.natAbs:ℚ):=by conv_lhs=>rw [hpos];rw [Int.cast_natCast]
  rwa [this]
 ·
  have:(a:ℚ)=-(a.natAbs:ℚ):=by conv_lhs=>rw [hneg];rw [Int.cast_neg,Int.cast_natCast]
  rw [this,div_neg]
  exact z63 h1
lemma z130 {m N:ℕ} (hm:0< m) (hle:m ≤ N) :
  m ∣ Nat.lcmUpto N:=by
 unfold Nat.lcmUpto
 exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hm,hle⟩)
lemma z120 {M N:ℕ} (hle:M ≤ N) :
  Nat.lcmUpto M ∣ Nat.lcmUpto N:=by
 unfold Nat.lcmUpto
 exact Finset.lcm_dvd fun k hk =>
  Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,(Finset.mem_Icc.mp hk).2.trans hle⟩)
def z199 (D a:ℕ) (f:PS):Prop:=
 ∀ d:ℕ,z56 (D^(d+a)) (f d)
lemma z205 (D:ℕ):z199 D 0 psOne:=by
 intro d
 unfold psOne
 split_ifs with h
 ·
  subst h;simpa using z62 1
 ·
  exact z67 _
lemma z200 {D1 D2 a:ℕ} {f:PS} (hd:D1 ∣ D2) (h:z199 D1 a f) :
 z199 D2 a f:=fun d=>z58 (pow_dvd_pow_of_dvd hd _) (h d)
lemma z201 {D a:ℕ} (c:ℤ) {f:PS} (h:z199 D a f) :
 z199 D a (z238 (c:ℚ) f):=fun d=>z60 c (h d)
lemma z204 {D a:ℕ} {f:PS} (h:z199 D a f) :
  z199 D a (z216 f):=by
 intro d
 unfold z216
 have:((-1:ℚ)^d)=(((-1:ℤ)^d:ℤ):ℚ):=by push_cast;rfl
 rw [this]
 exact z60 ((-1:ℤ)^d) (h d)
lemma z203 {D a b:ℕ} {f g:PS}
  (hf:z199 D a f) (hg:z199 D b g) :
  z199 D (a+b) (psMul f g):=by
 intro d
 unfold psMul
 refine z66 fun r hr=>?_
 have hrd:r ≤ d:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
 have hmul:=z61 (hf r) (hg (d-r))
 have hexp:D^(r+a)*D^(d-r+b)=D^(d+(a+b)):=by
  rw [← pow_add];congr 1;omega
 rwa [hexp] at hmul
lemma z206 {D a:ℕ} {f:PS} (hf:z199 D a f) (k:ℕ) :
  z199 D (k*a) (psPow f k):=by
 induction k with
 | zero=>simpa [psPow] using z205 D
 | succ k ih =>
  rw [psPow,show (k+1)*a=a+k*a by ring]
  exact z203 hf ih
lemma z207 {ι : Type*} {D:ℕ} (s:Finset ι) (a:ι→ ℕ) (f:ι→ PS)
  (hf:∀ i∈s,z199 D (a i) (f i)) :
  z199 D (∑ i∈s,a i) (z230 s f):=by
 classical
 induction s using Finset.induction with
 | empty=>simpa [z230] using z205 D
 | insert x s hx ih =>
  rw [Finset.sum_insert hx,z233 hx]
  exact z203 (hf x (Finset.mem_insert_self x s))
   (ih fun i hi=>hf i (Finset.mem_insert_of_mem hi))
lemma z202 {D:ℕ} {a:ℤ} (ha:a≠0) (hd:a.natAbs ∣ D) :
  z199 D 1 (z208 (a:ℚ)):=by
 intro d
 unfold z208
 have h1:((-1:ℚ)^d)/(a:ℚ)^(d+1) =
   (((-1:ℤ)^d:ℤ):ℚ)*(1/(a:ℚ))^(d+1):=by
  push_cast;rw [one_div_pow];ring
 rw [h1]
 refine z60 ((-1:ℤ)^d) ?_
 have hbase:=z64 ha hd
 have hpow:∀ k:ℕ,z56 (D^k) ((1/(a:ℚ))^k):=by
  intro k;induction k with
  | zero=>simpa using z62 1
  | succ k ih=>rw [pow_succ,pow_succ];exact z61 ih hbase
 exact hpow (d+1)
def z147 (p:ℕ) (b:ℤ) (q:ℚ):Prop:=
 q=0∨b ≤ padicValRat p q
lemma z158 (p:ℕ) (b:ℤ):z147 p b 0:=Or.inl rfl
lemma z151 {p:ℕ} {b1 b2:ℤ} {q:ℚ} (hle:b1 ≤ b2)
  (h:z147 p b2 q):z147 p b1 q:=
 h.imp_right fun hv=>hle.trans hv
lemma z149 (p:ℕ) [Fact p.Prime] (z:ℤ):z147 p 0 (z:ℚ):=by
 rcases eq_or_ne z 0 with rfl | hz
 ·
  exact Or.inl (by simp)
 ·
  right
  rw [padicValRat.of_int]
  exact Int.natCast_nonneg _
lemma z153 (p:ℕ) [Fact p.Prime] (n:ℕ):z147 p 0 (n:ℚ):=by
 simpa using z149 p (n:ℤ)
lemma z154 {p:ℕ} {b:ℤ} {q:ℚ} (h:z147 p b q) :
  z147 p b (-q):=by
 rcases h with rfl | hv
 ·
  exact Or.inl (by simp)
 ·
  right;rwa [padicValRat.neg]
lemma z148 {p:ℕ} [Fact p.Prime] {b:ℤ} {q1 q2:ℚ}
  (h1:z147 p b q1) (h2:z147 p b q2):z147 p b (q1+q2):=by
 by_cases hsum:q1+q2=0
 ·
  exact Or.inl hsum
 ·
  rcases h1 with rfl | hv1
  ·
   rw [zero_add];exact h2
  ·
   rcases h2 with rfl | hv2
   ·
    rw [add_zero];exact Or.inr hv1
   ·
    right
    exact (le_min hv1 hv2).trans (padicValRat.min_le_padicValRat_add hsum)
lemma z157 {ι : Type*} {p:ℕ} [Fact p.Prime] {b:ℤ} {s:Finset ι} {f:ι→ ℚ}
  (h:∀ i∈s,z147 p b (f i)):z147 p b (∑ i∈s,f i):=by
 classical
 induction s using Finset.induction with
 | empty=>simpa using z158 p b
 | insert a s ha ih =>
  rw [Finset.sum_insert ha]
  exact z148 (h a (Finset.mem_insert_self a s))
   (ih fun i hi=>h i (Finset.mem_insert_of_mem hi))
lemma z152 {p:ℕ} [Fact p.Prime] {b1 b2:ℤ} {q1 q2:ℚ}
  (h1:z147 p b1 q1) (h2:z147 p b2 q2):z147 p (b1+b2) (q1*q2):=by
 rcases h1 with rfl | hv1
 ·
  exact Or.inl (by simp)
 ·
  rcases h2 with rfl | hv2
  ·
   exact Or.inl (by simp)
  ·
   by_cases hq1:q1=0
   ·
    exact Or.inl (by simp [hq1])
   ·
    by_cases hq2:q2=0
    ·
     exact Or.inl (by simp [hq2])
    ·
     right;rw [padicValRat.mul hq1 hq2];linarith
lemma z156 {p:ℕ} [Fact p.Prime] {b:ℤ} {q:ℚ}
  (h:z147 p b q) (k:ℕ):z147 p ((k:ℤ)*b) (q^k):=by
 induction k with
 | zero =>
  right;simp
 | succ k ih =>
  rw [pow_succ,show ((k+1:ℕ):ℤ)*b=(k:ℤ)*b+b by push_cast;ring]
  exact z152 ih h
lemma z150 {p:ℕ} [Fact p.Prime] (z:ℤ) (e:ℕ) :
  z147 p (e:ℤ) (z:ℚ)↔((p^e:ℕ):ℤ) ∣ z:=by
 rcases eq_or_ne z 0 with rfl | hz
 ·
  simp [z147]
 ·
  have hzq:(z:ℚ)≠0:=Int.cast_ne_zero.mpr hz
  simp only [z147,hzq,false_or,padicValRat.of_int]
  unfold padicValInt
  rw [Int.ofNat_le,← multiplicity_dvd_iff_le (Int.natAbs_ne_zero.mpr hz),
   Int.natCast_dvd]
lemma z160 {p m:ℕ} [Fact p.Prime] (hm:0< m)
  (hlt:m< p*p):multiplicity p m ≤ 1:=by
 by_contra! hgt
 have h2:2 ≤ multiplicity p m:=hgt
 have hdvd:p^2 ∣ m:=(multiplicity_dvd_iff_le hm.ne').mpr h2
 have hle:p^2 ≤ m:=Nat.le_of_dvd hm hdvd
 nlinarith
lemma z159 {p m:ℕ} [hp:Fact p.Prime]
  (hlt:m< p*p):multiplicity p m.factorial=m/p:=by
 rcases eq_or_ne m 0 with rfl | hm0
 ·
  simp
 ·
  have hlog:Nat.log p m< 2:=by
   rw [Nat.log_lt_iff_lt_pow hp.out.one_lt hm0]
   simpa [sq] using hlt
  rw [multiplicity_factorial hlog]
  have hIco:Finset.Ico 1 2={1}:=by decide
  rw [hIco,Finset.sum_singleton,pow_one]
lemma z129 (m p:ℕ) :
  ((m/p:ℕ):ℤ)=⌊(m:ℝ)/(p:ℝ)⌋:=by
 rcases eq_or_ne p 0 with rfl | hp0
 ·
  simp
 ·
  symm
  rw [Int.floor_eq_iff]
  have hppos:(0:ℝ)< p:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)
  have hdiv:=Nat.div_add_mod m p
  have hmod:=Nat.mod_lt m (Nat.pos_of_ne_zero hp0)
  have hdivr:(p:ℝ)*((m/p:ℕ):ℝ)+((m % p:ℕ):ℝ)=m:=by exact_mod_cast hdiv
  have hmodr:((m % p:ℕ):ℝ)< p:=by exact_mod_cast hmod
  have hmodnn:(0:ℝ) ≤ (m % p:ℕ):=Nat.cast_nonneg _
  rw [Int.cast_natCast]
  constructor
  ·
   rw [le_div_iff₀ hppos];linarith
  ·
   rw [div_lt_iff₀ hppos];linarith
lemma z84 {A p:ℕ} (hA:1 ≤ A) (hp:1 ≤ p) :
  (((A-1)/p:ℕ):ℤ)=-⌊(-(A:ℝ))/(p:ℝ)⌋ - 1:=by
 have hppos:(0:ℝ)< p:=Nat.cast_pos.mpr hp
 have hdiv:=Nat.div_add_mod (A-1) p
 have hmod:=Nat.mod_lt (A-1) hp
 set q:=(A-1)/p
 set r:=(A-1) % p
 have hAr:(A:ℝ)=(p:ℝ)*(q:ℝ)+(r:ℝ)+1:=by
  have:A=p*q+r+1:=by omega
  exact_mod_cast this
 have hr1:(r:ℝ)+1 ≤ p:=by exact_mod_cast (show r+1 ≤ p by omega)
 have hrnn:(0:ℝ) ≤ r:=Nat.cast_nonneg r
 have hfl:⌊(-(A:ℝ))/(p:ℝ)⌋=-((q:ℤ)+1):=by
  rw [Int.floor_eq_iff,Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one]
  have hdist1:-((q:ℝ)+1)*(p:ℝ)=-(p:ℝ)*(q:ℝ)-(p:ℝ):=by ring
  have hdist2:(-((q:ℝ)+1)+1)*(p:ℝ)=-(p:ℝ)*(q:ℝ):=by ring
  constructor
  ·
   rw [le_div_iff₀ hppos,hdist1];linarith
  ·
   rw [div_lt_iff₀ hppos,hdist2];linarith
 omega
def z221 (p:ℕ) (B:ℤ) (f:PS):Prop:=
 ∀ d:ℕ,z147 p (B-(d:ℤ)) (f d)
lemma z226 (p:ℕ) [Fact p.Prime]:z221 p 0 psOne:=by
 intro d
 unfold psOne
 split_ifs with h
 ·
  subst h;simpa using z153 p 1
 ·
  exact z158 p _
lemma z222 {p:ℕ} {B1 B2:ℤ} {f:PS} (hle:B1 ≤ B2)
  (h:z221 p B2 f):z221 p B1 f:=
 fun d=>z151 (by linarith) (h d)
lemma z229 {p:ℕ} [Fact p.Prime] {B1 B2:ℤ} {c:ℚ} {f:PS}
  (hc:z147 p B1 c) (hf:z221 p B2 f) :
  z221 p (B1+B2) (z238 c f):=by
 intro d
 unfold z238
 exact z151 (by omega) (z152 hc (hf d))
lemma z224 {p:ℕ} {B:ℤ} {f:PS} (h:z221 p B f) :
  z221 p B (z216 f):=by
 intro d
 unfold z216
 rcases Nat.even_or_odd d with ⟨k,hk⟩ | ⟨k,hk⟩
 ·
  have:(-1:ℚ)^d=1:=by rw [hk,← two_mul,pow_mul];norm_num
  rw [this,one_mul];exact h d
 ·
  have:(-1:ℚ)^d=-1:=by rw [hk,pow_succ,pow_mul];norm_num
  rw [this,neg_one_mul];exact z154 (h d)
lemma z223 {p:ℕ} [Fact p.Prime] {B1 B2:ℤ} {f g:PS}
  (hf:z221 p B1 f) (hg:z221 p B2 g) :
  z221 p (B1+B2) (psMul f g):=by
 intro d
 unfold psMul
 refine z157 fun r hr=>?_
 have hrd:r ≤ d:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
 have h1:=z152 (hf r) (hg (d-r))
 refine z151 ?_ h1
 have:((d-r:ℕ):ℤ)=(d:ℤ)-(r:ℤ):=Int.ofNat_sub hrd
 omega
lemma z227 {p:ℕ} [Fact p.Prime] {B:ℤ} {f:PS}
  (hf:z221 p B f) (k:ℕ) :
  z221 p ((k:ℤ)*B) (psPow f k):=by
 induction k with
 | zero=>simpa [psPow] using z226 p
 | succ k ih =>
  rw [psPow,show ((k+1:ℕ):ℤ)*B=B+(k:ℤ)*B by push_cast;ring]
  exact z223 hf ih
lemma z228 {ι : Type*} {p:ℕ} [Fact p.Prime] (s:Finset ι)
  (B:ι→ ℤ) (f:ι→ PS) (hf:∀ i∈s,z221 p (B i) (f i)) :
  z221 p (∑ i∈s,B i) (z230 s f):=by
 classical
 induction s using Finset.induction with
 | empty=>simpa [z230] using z226 p
 | insert x s hx ih =>
  rw [Finset.sum_insert hx,z233 hx]
  exact z223 (hf x (Finset.mem_insert_self x s))
   (ih fun i hi=>hf i (Finset.mem_insert_of_mem hi))
lemma z155 {p:ℕ} [Fact p.Prime] {a:ℤ}
  (ha:a≠0) (hlt:a.natAbs< p*p) :
  z147 p (-1) (1/(a:ℚ)):=by
 have haq:(a:ℚ)≠0:=Int.cast_ne_zero.mpr ha
 right
 rw [one_div,padicValRat.inv,padicValRat.of_int]
 unfold padicValInt
 have hle:=z160 (Int.natAbs_pos.mpr ha) hlt
 omega
lemma z225 {p:ℕ} [Fact p.Prime] {a:ℤ}
  (ha:a≠0) (hlt:a.natAbs< p*p) :
  z221 p 0 (z238 (a:ℚ) (z208 (a:ℚ))):=by
 intro d
 unfold z238 z208
 have haq:(a:ℚ)≠0:=Int.cast_ne_zero.mpr ha
 have h1:(a:ℚ)*((-1:ℚ)^d/(a:ℚ)^(d+1)) =
   ((-1:ℚ)^d)*(1/(a:ℚ))^d:=by
  rw [pow_succ,one_div_pow];field_simp [haq,pow_ne_zero d haq]
 rw [h1]
 have hsign:z147 p 0 ((-1:ℚ)^d):=by
  have:((-1:ℚ)^d)=(((-1:ℤ)^d:ℤ):ℚ):=by push_cast;rfl
  rw [this];exact z149 p _
 have hpow:=z156 (z155 ha hlt) d
 have hmul:=z152 hsign hpow
 exact z151 (by omega) hmul
lemma z185 (M L:ℕ) :
  (∏ r∈Finset.Icc 1 L,((M+r:ℕ):ℚ)) =
   (L.factorial:ℚ)*(Nat.choose (M+L) L:ℚ):=by
 induction L with
 | zero=>simp
 | succ L ih =>
  rw [Finset.prod_Icc_succ_top (by omega:1 ≤ L+1),ih]
  have hch:(L+1)*Nat.choose (M+L+1) (L+1)=(M+L+1)*Nat.choose (M+L) L:=by
   have:=Nat.add_one_mul_choose_eq (M+L) L
   linarith
  have hchr:((L+1:ℕ):ℚ)*(Nat.choose (M+L+1) (L+1):ℚ) =
    ((M+L+1:ℕ):ℚ)*(Nat.choose (M+L) L:ℚ):=by exact_mod_cast hch
  rw [Nat.factorial_succ,Nat.cast_mul,show M+(L+1)=M+L+1 by omega]
  linear_combination (L.factorial:ℚ)*hchr.symm
lemma z187 (w s:ℕ) :
  (∏ j∈Finset.range s,((w:ℚ)-(j:ℚ))) =
   (s.factorial:ℚ)*(Nat.choose w s:ℚ):=by
 induction s with
 | zero=>simp
 | succ s ih =>
  rw [Finset.prod_range_succ,ih]
  by_cases hsw:s ≤ w
  ·
   have hch:(s+1)*Nat.choose w (s+1)=(w-s)*Nat.choose w s:=by
    have:=Nat.choose_succ_right_eq w s
    linarith
   have hchr:((s+1:ℕ):ℚ)*(Nat.choose w (s+1):ℚ) =
     ((w:ℚ)-(s:ℚ))*(Nat.choose w s:ℚ):=by
    have h1:((w-s:ℕ):ℚ)=(w:ℚ)-(s:ℚ):=Nat.cast_sub hsw
    rw [← h1];exact_mod_cast hch
   rw [Nat.factorial_succ,Nat.cast_mul]
   linear_combination (s.factorial:ℚ)*hchr.symm
  ·
   have h1:Nat.choose w (s+1)=0:=Nat.choose_eq_zero_of_lt (by omega)
   have h2:Nat.choose w s=0:=by
    rcases eq_or_lt_of_le (show w ≤ s by omega) with rfl | hlt
    ·
     exfalso;omega
    ·
     exact Nat.choose_eq_zero_of_lt hlt
   by_cases hws:w=s
   ·
    subst hws;simp [h1]
   ·
    have hlt:w< s:=by omega
    rw [Nat.choose_eq_zero_of_lt hlt,h1];simp
lemma z188 (M L:ℕ) :
  C ((L.factorial:ℚ)⁻¹)*(∏ r∈Finset.Icc 1 L,(X+C ((M+r:ℕ):ℚ))) =
  ∑ s∈Finset.range (L+1),
   C ((Nat.choose (M+L) (L-s):ℚ)*(s.factorial:ℚ)⁻¹) *
    (∏ j∈Finset.range s,(X-C (j:ℚ))):=by
 set p1:Polynomial ℚ:=C ((L.factorial:ℚ)⁻¹)*(∏ r∈Finset.Icc 1 L,(X+C ((M+r:ℕ):ℚ)))
 set p2:Polynomial ℚ:=∑ s∈Finset.range (L+1),
   C ((Nat.choose (M+L) (L-s):ℚ)*(s.factorial:ℚ)⁻¹) *
    (∏ j∈Finset.range s,(X-C (j:ℚ)))
 have heval:∀ w:ℕ,p1.eval (w:ℚ)=p2.eval (w:ℚ):=by
  intro w
  simp only [p1,p2,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,
   Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_finsetSum]
  have hL:(L.factorial:ℚ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L)
  have hLHS:(∏ r∈Finset.Icc 1 L,((w:ℚ)+((M+r:ℕ):ℚ))) =
    (L.factorial:ℚ)*(Nat.choose (w+M+L) L:ℚ):=by
   have hcongr:(∏ r∈Finset.Icc 1 L,((w:ℚ)+((M+r:ℕ):ℚ))) =
     ∏ r∈Finset.Icc 1 L,(((w+M+r:ℕ):ℚ)):=by
    refine Finset.prod_congr rfl fun r _=>by push_cast;ring
   rw [hcongr,z185 (w+M) L]
  rw [hLHS,inv_mul_cancel_left₀ hL]
  have hRHS:∑ s∈Finset.range (L+1),
    (Nat.choose (M+L) (L-s):ℚ)*(s.factorial:ℚ)⁻¹ *
     ∏ j∈Finset.range s,((w:ℚ)-(j:ℚ)) =
    ∑ s∈Finset.range (L+1),
     (Nat.choose w s:ℚ)*(Nat.choose (M+L) (L-s):ℚ):=by
   refine Finset.sum_congr rfl fun s _=>?_
   have hs:(s.factorial:ℚ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
   rw [z187 w s]
   field_simp [hs]
  rw [hRHS]
  have hv:=Nat.add_choose_eq w (M+L) L
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
  have hvr:(Nat.choose (w+(M+L)) L:ℚ) =
    ∑ s∈Finset.range (L+1),(Nat.choose w s:ℚ)*(Nat.choose (M+L) (L-s):ℚ):=by
   exact_mod_cast hv
  rw [show w+M+L=w+(M+L) by omega,hvr]
 by_contra hne
 have hsub:p1-p2≠0:=sub_ne_zero.mpr hne
 have hcard:=Polynomial.card_roots' (p1-p2)
 set N:=(p1-p2).natDegree+1
 have hsub_roots:(Finset.range N).val.map (fun w:ℕ=>(w:ℚ)) ⊆ (p1-p2).roots:=by
  intro x hx
  rcases Multiset.mem_map.mp hx with ⟨w,_,rfl⟩
  rw [Polynomial.mem_roots hsub,Polynomial.IsRoot,Polynomial.eval_sub,heval w,sub_self]
 have hnd:((Finset.range N).val.map (fun w:ℕ=>(w:ℚ))).Nodup:=
  (Finset.range N).nodup.map (fun _ _ h=>Nat.cast_injective h)
 have hle:Multiset.card ((Finset.range N).val.map (fun w:ℕ=>(w:ℚ))) ≤
   Multiset.card (p1-p2).roots:=
  Multiset.card_le_card (Multiset.le_iff_subset hnd |>.mpr hsub_roots)
 simp only [Multiset.card_map,Finset.card_val,Finset.card_range] at hle
 omega
lemma z80 {L s:ℕ} (hs:s ≤ L) :
  z199 (Nat.lcmUpto L) 0
   (toPS (C ((s.factorial:ℚ)⁻¹)*(∏ j∈Finset.range s,(X-C (j:ℚ))))):=by
 cases s with
 | zero =>
  simpa [z276] using z205 (Nat.lcmUpto L)
 | succ s =>
  have hsplit:(∏ j∈Finset.range (s+1),(X-C (j:ℚ))) =
    X*∏ j∈Finset.Icc 1 s,(X-C (j:ℚ)):=by
   rw [Finset.prod_range_succ']
   simp only [Nat.cast_zero,map_zero,sub_zero,mul_comm _ X]
   congr 1
   refine Finset.prod_bij (fun j _=>j+1) ?_ ?_ ?_ ?_
   ·
    intro j hj;simp only [Finset.mem_range] at hj;simp only [Finset.mem_Icc];omega
   ·
    intro j1 _ j2 _ h;omega
   ·
    intro j hj;simp only [Finset.mem_Icc] at hj
    exact ⟨j-1,Finset.mem_range.mpr (by omega),by omega⟩
   ·
    intro j _;push_cast;rfl
  have hfac:(∏ j∈Finset.Icc 1 s,(j:ℚ))=(s.factorial:ℚ):=by
   clear hs hsplit
   induction s with
   | zero=>simp
   | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega:1 ≤ k+1),ih,Nat.factorial_succ,Nat.cast_mul]
    ring
  have hpoly:C (((s+1).factorial:ℚ)⁻¹)*(∏ j∈Finset.range (s+1),(X-C (j:ℚ))) =
    (C (1/((s+1:ℕ):ℚ))*X) *
     (∏ j∈Finset.Icc 1 s,(C (1/(j:ℚ))*X-1)):=by
   rw [hsplit]
   have hprod_eq:(∏ j∈Finset.Icc 1 s,(C (1/(j:ℚ))*X-1)) =
     C ((s.factorial:ℚ)⁻¹)*(∏ j∈Finset.Icc 1 s,(X-C (j:ℚ))):=by
    have hstep:∀ j∈Finset.Icc 1 s,
      (C (1/(j:ℚ))*X-1:Polynomial ℚ) =
       C ((j:ℚ)⁻¹)*(X-C (j:ℚ)):=by
     intro j hj
     have hj0:(j:ℚ)≠0:=Nat.cast_ne_zero.mpr (by have:=(Finset.mem_Icc.mp hj).1;omega)
     rw [mul_sub,← C_mul,inv_mul_cancel₀ hj0,map_one,one_div]
    rw [Finset.prod_congr rfl hstep,Finset.prod_mul_distrib,← map_prod,
     Finset.prod_inv_distrib,hfac]
   rw [hprod_eq,Nat.factorial_succ,Nat.cast_mul,mul_inv,one_div]
   rw [← mul_assoc,← mul_assoc]
   have hcomm:C ((s+1:ℕ):ℚ)⁻¹*X*C (s.factorial:ℚ)⁻¹ =
     C (((s+1:ℕ):ℚ)⁻¹*(s.factorial:ℚ)⁻¹)*X:=by
    rw [C_mul];ring
   rw [hcomm]
  rw [hpoly,z275,z278]
  have hX:z199 (Nat.lcmUpto L) 0 (toPS (C (1/((s+1:ℕ):ℚ))*X)):=by
   intro d
   unfold toPS
   rw [Polynomial.coeff_C_mul,Polynomial.coeff_X]
   by_cases hd1:d=1
   ·
    subst hd1
    simp only [↓reduceIte,mul_one,add_zero,pow_one]
    exact z65 (by omega) (z130 (by omega) hs)
   ·
    simp only [if_neg (Ne.symm hd1),mul_zero]
    exact z67 _
  have hprod:z199 (Nat.lcmUpto L) 0
    (z230 (Finset.Icc 1 s) fun j=>toPS (C (1/(j:ℚ))*X-1)):=by
   have h0:∑ _j∈Finset.Icc 1 s,(0:ℕ)=0:=by simp
   rw [← h0]
   refine z207 _ (fun _=>0) _ fun j hj=>?_
   intro d
   unfold toPS
   rw [Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_X,Polynomial.coeff_one]
   rcases d with _ | _ | d
   ·
    simp only [one_ne_zero,↓reduceIte,mul_zero,zero_sub,zero_add,pow_zero]
    simpa using z63 (z62 1)
   ·
    simp only [zero_add,pow_one,↓reduceIte,mul_one,one_ne_zero,sub_zero,add_zero]
    exact z65 (Finset.mem_Icc.mp hj).1
     (z130 (Finset.mem_Icc.mp hj).1 (le_trans (Finset.mem_Icc.mp hj).2 (by omega:s ≤ L)))
   ·
    simp only [show ¬(1=d+2) by omega,show ¬(d+2=0) by omega,
     ↓reduceIte,mul_zero,sub_zero]
    exact z67 _
  simpa using z203 hX hprod
lemma z189 (M L:ℕ) :
  z199 (Nat.lcmUpto L) 0
   (toPS (C ((L.factorial:ℚ)⁻¹)*(∏ r∈Finset.Icc 1 L,(X+C ((M+r:ℕ):ℚ))))):=by
 rw [z188,z279]
 intro d
 refine z66 fun s hs=>?_
 have hsL:s ≤ L:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
 have h1:C ((Nat.choose (M+L) (L-s):ℚ)*(s.factorial:ℚ)⁻¹) *
   ∏ j∈Finset.range s,(X-C (j:ℚ)) =
   C ((Nat.choose (M+L) (L-s):ℚ)) *
    (C ((s.factorial:ℚ)⁻¹)*∏ j∈Finset.range s,(X-C (j:ℚ))):=by
  rw [C_mul,mul_assoc]
 rw [h1,z273]
 unfold z238
 exact z60 (Nat.choose (M+L) (L-s):ℤ) (z80 hsL d)
lemma z190 {p:ℕ} [Fact p.Prime] {M L:ℕ}
  (hlt:M+L< p*p) :
  z221 p (⌊((M+L:ℕ):ℝ)/p⌋ - ⌊(M:ℝ)/p⌋ - ⌊(L:ℝ)/p⌋)
   (toPS (C ((L.factorial:ℚ)⁻¹)*(∏ r∈Finset.Icc 1 L,(X+C ((M+r:ℕ):ℚ))))):=by
 have hpoly:C ((L.factorial:ℚ)⁻¹)*(∏ r∈Finset.Icc 1 L,(X+C ((M+r:ℕ):ℚ))) =
   C (Nat.choose (M+L) L:ℚ) *
    (∏ r∈Finset.Icc 1 L,(C (1/((M+r:ℕ):ℚ))*X+1)):=by
  have hstep:∀ r∈Finset.Icc 1 L,
    (C (1/((M+r:ℕ):ℚ))*X+1:Polynomial ℚ) =
     C (((M+r:ℕ):ℚ)⁻¹)*(X+C ((M+r:ℕ):ℚ)):=by
   intro r hr
   have hr0:((M+r:ℕ):ℚ)≠0:=Nat.cast_ne_zero.mpr (by have:=(Finset.mem_Icc.mp hr).1;omega)
   rw [mul_add,← C_mul,inv_mul_cancel₀ hr0,map_one,one_div]
  rw [Finset.prod_congr rfl hstep,Finset.prod_mul_distrib,← map_prod,
   Finset.prod_inv_distrib,z185 M L,mul_inv,
   ← mul_assoc,← C_mul]
  have hch0:(Nat.choose (M+L) L:ℚ)≠0:=
   Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hcancel:(Nat.choose (M+L) L:ℚ)*((L.factorial:ℚ)⁻¹*(Nat.choose (M+L) L:ℚ)⁻¹) =
    (L.factorial:ℚ)⁻¹:=by
   field_simp [hch0]
  rw [hcancel]
 rw [hpoly,z273,z278]
 have hch_val:z147 p (⌊((M+L:ℕ):ℝ)/p⌋ - ⌊(M:ℝ)/p⌋ - ⌊(L:ℝ)/p⌋)
   (Nat.choose (M+L) L:ℚ):=by
  have hch_pos:0< Nat.choose (M+L) L:=Nat.choose_pos (by omega)
  have hch_eq:(Nat.choose (M+L) L:ℚ) =
    ((M+L).factorial:ℚ)/((M.factorial:ℚ)*(L.factorial:ℚ)):=by
   have h:=Nat.choose_mul_factorial_mul_factorial (show L ≤ M+L by omega)
   rw [Nat.add_sub_cancel] at h
   have hr:(Nat.choose (M+L) L:ℚ)*(L.factorial:ℚ)*(M.factorial:ℚ) =
     ((M+L).factorial:ℚ):=by exact_mod_cast h
   have hLf:(L.factorial:ℚ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L)
   have hMf:(M.factorial:ℚ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
   field_simp [hLf,hMf];linarith
  right
  rw [hch_eq,padicValRat.div (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
   (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))),
   padicValRat.mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
   padicValRat.of_nat,padicValRat.of_nat,padicValRat.of_nat,
   z159 hlt,
   z159 (by omega),
   z159 (by omega),
   z129,z129,z129]
  omega
 have hprod:z221 p 0
   (z230 (Finset.Icc 1 L) fun r=>toPS (C (1/((M+r:ℕ):ℚ))*X+1)):=by
  have h0:∑ _r∈Finset.Icc 1 L,(0:ℤ)=0:=by simp
  rw [← h0]
  refine z228 _ (fun _=>0) _ fun r hr=>?_
  intro d
  unfold toPS
  rw [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X,Polynomial.coeff_one]
  rcases d with _ | _ | d
  ·
   simp only [one_ne_zero,↓reduceIte,mul_zero,zero_add,CharP.cast_eq_zero,sub_zero]
   simpa using z153 p 1
  ·
   simp only [↓reduceIte,mul_one,one_ne_zero,add_zero,Nat.cast_one,zero_sub]
   have hr1:1 ≤ r:=(Finset.mem_Icc.mp hr).1
   have hrL:r ≤ L:=(Finset.mem_Icc.mp hr).2
   simpa using z155 (a:=((M+r:ℕ):ℤ)) (by omega) (by
    rw [Int.natAbs_natCast];omega)
  ·
   simp only [show ¬(1=d+2) by omega,show ¬(d+2=0) by omega,
    ↓reduceIte,mul_zero,add_zero]
   exact z158 p _
 simpa using z229 hch_val hprod
def z195 (a b m:ℕ):PS:=
 z238 (((b-a).factorial:ℚ))
  (z230 ((Finset.Icc a b).erase m) (fun r=>z208 ((r:ℚ)-(m:ℚ))))
def z191 (a b m:ℕ):PS:=
 z238 (((b-a).factorial:ℚ))
  (z230 (Finset.Icc a b) (fun r=>z208 ((r:ℚ)-(m:ℚ))))
lemma z186 {a b m:ℕ} (ham:a ≤ m) (hmb:m ≤ b) :
  (∏ r∈(Finset.Icc a b).erase m,((r:ℚ)-(m:ℚ))) =
   (-1:ℚ)^(m-a)*(((m-a).factorial:ℚ)*((b-m).factorial:ℚ)):=by
 have hsplit:(Finset.Icc a b).erase m=Finset.Ico a m ∪ Finset.Ioc m b:=by
  ext r;simp only [Finset.mem_erase,Finset.mem_Icc,Finset.mem_union,Finset.mem_Ico,
   Finset.mem_Ioc];omega
 have hdisj:Disjoint (Finset.Ico a m) (Finset.Ioc m b):=by
  rw [Finset.disjoint_left];intro r h1 h2
  simp only [Finset.mem_Ico,Finset.mem_Ioc] at h1 h2;omega
 rw [hsplit,Finset.prod_union hdisj]
 have hleft:(∏ r∈Finset.Ico a m,((r:ℚ)-(m:ℚ))) =
   (-1:ℚ)^(m-a)*((m-a).factorial:ℚ):=by
  have hbij:(∏ r∈Finset.Ico a m,((r:ℚ)-(m:ℚ))) =
    ∏ j∈Finset.Icc 1 (m-a),(-(j:ℚ)):=by
   refine Finset.prod_bij (fun r _=>m-r) ?_ ?_ ?_ ?_
   ·
    intro r hr;simp only [Finset.mem_Ico] at hr;simp only [Finset.mem_Icc];omega
   ·
    intro r1 hr1 r2 hr2 h;simp only [Finset.mem_Ico] at hr1 hr2;omega
   ·
    intro j hj;simp only [Finset.mem_Icc] at hj
    exact ⟨m-j,Finset.mem_Ico.mpr (by omega),by omega⟩
   ·
    intro r hr
    have hrm:r ≤ m:=(Finset.mem_Ico.mp hr).2.le
    rw [Nat.cast_sub hrm];ring
  have hneg_eq:(∏ j∈Finset.Icc 1 (m-a),-(j:ℚ)) =
    ∏ j∈Finset.Icc 1 (m-a),((-1:ℚ)*(j:ℚ)):=
   Finset.prod_congr rfl fun j _=>by ring
  rw [hbij,hneg_eq,Finset.prod_mul_distrib,Finset.prod_const,Nat.card_Icc,
   show m-a+1-1=m-a by omega]
  congr 1
  clear hbij hsplit hdisj
  induction (m-a) with
  | zero=>simp
  | succ k ih =>
   rw [Finset.prod_Icc_succ_top (by omega:1 ≤ k+1),ih,Nat.factorial_succ,Nat.cast_mul]
   ring
 have hright:(∏ r∈Finset.Ioc m b,((r:ℚ)-(m:ℚ)))=((b-m).factorial:ℚ):=by
  have hbij:(∏ r∈Finset.Ioc m b,((r:ℚ)-(m:ℚ))) =
    ∏ j∈Finset.Icc 1 (b-m),(j:ℚ):=by
   refine Finset.prod_bij (fun r _=>r-m) ?_ ?_ ?_ ?_
   ·
    intro r hr;simp only [Finset.mem_Ioc] at hr;simp only [Finset.mem_Icc];omega
   ·
    intro r1 hr1 r2 hr2 h;simp only [Finset.mem_Ioc] at hr1 hr2;omega
   ·
    intro j hj;simp only [Finset.mem_Icc] at hj
    exact ⟨m+j,Finset.mem_Ioc.mpr (by omega),by omega⟩
   ·
    intro r hr
    have hmr:m ≤ r:=(Finset.mem_Ioc.mp hr).1.le
    rw [Nat.cast_sub hmr]
  rw [hbij]
  clear hbij hleft hsplit hdisj
  induction (b-m) with
  | zero=>simp
  | succ k ih =>
   rw [Finset.prod_Icc_succ_top (by omega:1 ≤ k+1),ih,Nat.factorial_succ,Nat.cast_mul]
   ring
 rw [hleft,hright];ring
lemma z196 {a b m:ℕ} (ham:a ≤ m) (hmb:m ≤ b) :
  z195 a b m =
   z238 ((-1:ℚ)^(m-a)*(Nat.choose (b-a) (m-a):ℚ))
    (z230 ((Finset.Icc a b).erase m)
     (fun r=>z238 ((r:ℚ)-(m:ℚ)) (z208 ((r:ℚ)-(m:ℚ))))):=by
 unfold z195
 rw [z236,z239,z186 ham hmb]
 congr 1
 have hch:=Nat.choose_mul_factorial_mul_factorial (show m-a ≤ b-a by omega)
 rw [show b-a-(m-a)=b-m by omega] at hch
 have hchr:(Nat.choose (b-a) (m-a):ℚ)*(((m-a).factorial:ℚ)*((b-m).factorial:ℚ)) =
   ((b-a).factorial:ℚ):=by
  have:(Nat.choose (b-a) (m-a):ℚ)*((m-a).factorial:ℚ)*((b-m).factorial:ℚ) =
    ((b-a).factorial:ℚ):=by exact_mod_cast hch
  linarith
 have hsign:(-1:ℚ)^(m-a)*(-1:ℚ)^(m-a)=1:=by
  rw [← pow_add,← two_mul,pow_mul];norm_num
 calc
  ((b-a).factorial:ℚ)
   = (Nat.choose (b-a) (m-a):ℚ)*(((m-a).factorial:ℚ)*((b-m).factorial:ℚ)):=hchr.symm
  _=((-1:ℚ)^(m-a)*(-1:ℚ)^(m-a)) *
    ((Nat.choose (b-a) (m-a):ℚ)*(((m-a).factorial:ℚ)*((b-m).factorial:ℚ))):=by
    rw [hsign,one_mul]
  _=(-1:ℚ)^(m-a)*(Nat.choose (b-a) (m-a):ℚ) *
    ((-1:ℚ)^(m-a)*(((m-a).factorial:ℚ)*((b-m).factorial:ℚ))):=by ring
lemma z197 {a b m D:ℕ} (ham:a ≤ m) (hmb:m ≤ b)
  (hba:b-a ≤ D) :
  z199 (Nat.lcmUpto D) 0 (z195 a b m):=by
 rw [z196 ham hmb]
 have hscale:((-1:ℚ)^(m-a)*(Nat.choose (b-a) (m-a):ℚ)) =
   ((((-1:ℤ)^(m-a)*(Nat.choose (b-a) (m-a):ℤ)):ℤ):ℚ):=by push_cast;rfl
 rw [hscale]
 refine z201 _ ?_
 have h0:∑ _r∈(Finset.Icc a b).erase m,(0:ℕ)=0:=by simp
 rw [← h0]
 refine z207 _ (fun _=>0) _ fun r hr=>?_
 rcases Finset.mem_erase.mp hr with ⟨hne,hrIcc⟩
 rcases Finset.mem_Icc.mp hrIcc with ⟨hra,hrb⟩
 intro d
 unfold z238 z208
 have hrm_ne:((r:ℤ)-(m:ℤ))≠0:=by omega
 have hrm_abs_pos:0< ((r:ℤ)-(m:ℤ)).natAbs:=Int.natAbs_pos.mpr hrm_ne
 have hrm_abs_le:((r:ℤ)-(m:ℤ)).natAbs ≤ D:=by omega
 have hrmq:(r:ℚ)-(m:ℚ)=(((r:ℤ)-(m:ℤ):ℤ):ℚ):=by push_cast;rfl
 have hrmq_ne:(r:ℚ)-(m:ℚ)≠0:=by rw [hrmq];exact Int.cast_ne_zero.mpr hrm_ne
 have hsimp:((r:ℚ)-(m:ℚ))*((-1:ℚ)^d/((r:ℚ)-(m:ℚ))^(d+1)) =
   (((-1:ℤ)^d:ℤ):ℚ)*(1/(((r:ℤ)-(m:ℤ):ℤ):ℚ))^d:=by
  rw [pow_succ,one_div_pow,hrmq];push_cast
  field_simp [show (((r:ℤ)-(m:ℤ):ℤ):ℚ)≠0 from Int.cast_ne_zero.mpr hrm_ne]
 rw [hsimp,add_zero]
 refine z60 ((-1:ℤ)^d) ?_
 have hbase:=z64 hrm_ne (z130 hrm_abs_pos hrm_abs_le)
 have hpow:∀ k:ℕ,z56 ((Nat.lcmUpto D)^k) ((1/(((r:ℤ)-(m:ℤ):ℤ):ℚ))^k):=by
  intro k;induction k with
  | zero=>simpa using z62 1
  | succ k ih=>rw [pow_succ,pow_succ];exact z61 ih hbase
 exact hpow d
lemma z198 {p a b m:ℕ} [Fact p.Prime] (ham:a ≤ m) (hmb:m ≤ b)
  (hlt:b-a< p*p) :
  z221 p (⌊((b-a:ℕ):ℝ)/p⌋ - ⌊((m:ℝ)-(a:ℝ))/p⌋ - ⌊((b:ℝ)-(m:ℝ))/p⌋)
   (z195 a b m):=by
 rw [z196 ham hmb]
 have hch_val:z147 p
   (⌊((b-a:ℕ):ℝ)/p⌋ - ⌊((m:ℝ)-(a:ℝ))/p⌋ - ⌊((b:ℝ)-(m:ℝ))/p⌋)
   ((-1:ℚ)^(m-a)*(Nat.choose (b-a) (m-a):ℚ)):=by
  have hsign:z147 p 0 ((-1:ℚ)^(m-a)):=by
   have:((-1:ℚ)^(m-a))=(((-1:ℤ)^(m-a):ℤ):ℚ):=by push_cast;rfl
   rw [this];exact z149 p _
  have hch:z147 p
    (⌊((b-a:ℕ):ℝ)/p⌋ - ⌊((m-a:ℕ):ℝ)/p⌋ - ⌊((b-m:ℕ):ℝ)/p⌋)
    (Nat.choose (b-a) (m-a):ℚ):=by
   have hch_eq:(Nat.choose (b-a) (m-a):ℚ) =
     ((b-a).factorial:ℚ)/(((m-a).factorial:ℚ)*((b-m).factorial:ℚ)):=by
    have h:=Nat.choose_mul_factorial_mul_factorial (show m-a ≤ b-a by omega)
    rw [show b-a-(m-a)=b-m by omega] at h
    have hr:(Nat.choose (b-a) (m-a):ℚ)*((m-a).factorial:ℚ)*((b-m).factorial:ℚ) =
      ((b-a).factorial:ℚ):=by exact_mod_cast h
    have hf1:((m-a).factorial:ℚ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2:((b-m).factorial:ℚ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hf1,hf2];linarith
   right
   rw [hch_eq,padicValRat.div (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
     (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))),
    padicValRat.mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
     (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
    padicValRat.of_nat,padicValRat.of_nat,padicValRat.of_nat,
    z159 hlt,
    z159 (by omega),
    z159 (by omega),
    z129,z129,z129]
   omega
  have hmul:=z152 hsign hch
  rw [zero_add,Nat.cast_sub ham,Nat.cast_sub hmb] at hmul
  exact hmul
 have hprod:z221 p 0
   (z230 ((Finset.Icc a b).erase m)
    (fun r=>z238 ((r:ℚ)-(m:ℚ)) (z208 ((r:ℚ)-(m:ℚ))))):=by
  have h0:∑ _r∈(Finset.Icc a b).erase m,(0:ℤ)=0:=by simp
  rw [← h0]
  refine z228 _ (fun _=>0) _ fun r hr=>?_
  rcases Finset.mem_erase.mp hr with ⟨hne,hrIcc⟩
  rcases Finset.mem_Icc.mp hrIcc with ⟨hra,hrb⟩
  have hrmq:(r:ℚ)-(m:ℚ)=(((r:ℤ)-(m:ℤ):ℤ):ℚ):=by push_cast;rfl
  rw [hrmq]
  exact z225 (by omega) (by omega)
 simpa using z229 hch_val hprod
lemma z192 {a b m:ℕ} (hab:a ≤ b) (hm:m∉Finset.Icc a b) :
  z191 a b m=fun d =>
   ∑ r∈Finset.Icc a b,
    (-1:ℚ)^(r-a)*(Nat.choose (b-a) (r-a):ℚ)*z208 ((r:ℚ)-(m:ℚ)) d:=by
 let Q:Polynomial ℚ:=∏ r∈Finset.Icc a b,(X+C ((r:ℚ)-(m:ℚ)))
 let Qinv:PS:=z230 (Finset.Icc a b) (fun r=>z208 ((r:ℚ)-(m:ℚ)))
 have hQQinv:psMul (toPS Q) Qinv=psOne:=by
  rw [z278,← z234]
  have h1:∀ r∈Finset.Icc a b,
    psMul (toPS (X+C ((r:ℚ)-(m:ℚ)))) (z208 ((r:ℚ)-(m:ℚ)))=psOne:=by
   intro r hr
   have hne:(r:ℚ)-(m:ℚ)≠0:=by
    intro heq
    have:r=m:=by exact_mod_cast sub_eq_zero.mp heq
    exact hm (this ▸ hr)
   exact z215 hne
  rw [z231 rfl _ _ h1,z235]
 let RHS_poly:Polynomial ℚ:=
  ∑ r∈Finset.Icc a b,
   C ((-1:ℚ)^(r-a)*(Nat.choose (b-a) (r-a):ℚ)) *
    (∏ j∈(Finset.Icc a b).erase r,(X+C ((j:ℚ)-(m:ℚ))))
 have hpoly_eq:C (((b-a).factorial:ℚ))=RHS_poly:=by
  have hdeg_rhs:RHS_poly.natDegree ≤ b-a:=by
   have hsum_le:∀ (s:Finset ℕ) (f:ℕ→ Polynomial ℚ) (N:ℕ),
     (∀ r∈s,(f r).natDegree ≤ N)→ (∑ r∈s,f r).natDegree ≤ N:=by
    intro s f N hf
    induction s using Finset.induction with
    | empty=>simp
    | insert x s hx ih =>
     rw [Finset.sum_insert hx]
     exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (hf x (Finset.mem_insert_self x s)) (ih fun r hr=>hf r (Finset.mem_insert_of_mem hr)))
   refine hsum_le (Finset.Icc a b)
    (fun r=>C ((-1:ℚ)^(r-a)*(Nat.choose (b-a) (r-a):ℚ)) *
     ∏ j∈(Finset.Icc a b).erase r,(X+C ((j:ℚ)-(m:ℚ)))) (b-a) fun r hr=>?_
   refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
   refine (Polynomial.natDegree_prod_le _ _).trans ?_
   calc
    ∑ j∈(Finset.Icc a b).erase r,(X+C ((j:ℚ)-(m:ℚ))).natDegree
     = ∑ _j∈(Finset.Icc a b).erase r,1:=Finset.sum_congr rfl fun j _ =>
      Polynomial.natDegree_X_add_C _
    _=((Finset.Icc a b).erase r).card:=by simp
    _ ≤ b-a:=by rw [Finset.card_erase_of_mem hr,Nat.card_Icc];omega
  have heval:∀ r0∈Finset.Icc a b,
    RHS_poly.eval ((m:ℚ)-(r0:ℚ))=((b-a).factorial:ℚ):=by
   intro r0 hr0
   simp only [RHS_poly,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_prod,Polynomial.eval_add,Polynomial.eval_X]
   rw [Finset.sum_eq_single r0]
   ·
    have hprod:(∏ j∈(Finset.Icc a b).erase r0,((m:ℚ)-(r0:ℚ)+((j:ℚ)-(m:ℚ)))) =
      ∏ j∈(Finset.Icc a b).erase r0,((j:ℚ)-(r0:ℚ)):=
     Finset.prod_congr rfl fun j _=>by ring
    rw [hprod,z186 (Finset.mem_Icc.mp hr0).1 (Finset.mem_Icc.mp hr0).2]
    have hch:=Nat.choose_mul_factorial_mul_factorial
     (show r0-a ≤ b-a by have:=Finset.mem_Icc.mp hr0;omega)
    rw [show b-a-(r0-a)=b-r0 by have:=Finset.mem_Icc.mp hr0;omega] at hch
    have hchr:(Nat.choose (b-a) (r0-a):ℚ) *
      (((r0-a).factorial:ℚ)*((b-r0).factorial:ℚ))=((b-a).factorial:ℚ):=by
     have:(Nat.choose (b-a) (r0-a):ℚ)*((r0-a).factorial:ℚ)*((b-r0).factorial:ℚ) =
       ((b-a).factorial:ℚ):=by exact_mod_cast hch
     linarith
    have hsign:(-1:ℚ)^(r0-a)*(-1:ℚ)^(r0-a)=1:=by
     rw [← pow_add,← two_mul,pow_mul];norm_num
    calc
     (-1:ℚ)^(r0-a)*(Nat.choose (b-a) (r0-a):ℚ) *
       ((-1:ℚ)^(r0-a)*(((r0-a).factorial:ℚ)*((b-r0).factorial:ℚ)))
      = ((-1:ℚ)^(r0-a)*(-1:ℚ)^(r0-a)) *
       ((Nat.choose (b-a) (r0-a):ℚ) *
        (((r0-a).factorial:ℚ)*((b-r0).factorial:ℚ))):=by ring
     _=((b-a).factorial:ℚ):=by rw [hsign,one_mul,hchr]
   ·
    intro r hr hne
    have hr0_mem:r0∈(Finset.Icc a b).erase r:=Finset.mem_erase.mpr ⟨Ne.symm hne,hr0⟩
    have hzero:(∏ j∈(Finset.Icc a b).erase r,((m:ℚ)-(r0:ℚ)+((j:ℚ)-(m:ℚ))))=0:=
     Finset.prod_eq_zero hr0_mem (by ring)
    rw [hzero,mul_zero]
   ·
    intro h;exact (h hr0).elim
  by_contra hne
  have hdiff:C (((b-a).factorial:ℚ))-RHS_poly≠0:=sub_ne_zero.mpr hne
  have hdeg_diff:(C (((b-a).factorial:ℚ))-RHS_poly).natDegree ≤ b-a:=
   (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) hdeg_rhs)
  have hroots:((Finset.Icc a b).val.map (fun r:ℕ=>(m:ℚ)-(r:ℚ))) ⊆
    (C (((b-a).factorial:ℚ))-RHS_poly).roots:=by
   intro x hx
   rcases Multiset.mem_map.mp hx with ⟨r,hr,rfl⟩
   rw [Polynomial.mem_roots hdiff,Polynomial.IsRoot,Polynomial.eval_sub,Polynomial.eval_C,
    heval r hr,sub_self]
  have hnd:((Finset.Icc a b).val.map (fun r:ℕ=>(m:ℚ)-(r:ℚ))).Nodup:=
   (Finset.Icc a b).nodup.map (fun r1 r2 h=>by
    have:(r1:ℚ)=(r2:ℚ):=by linarith
    exact Nat.cast_injective this)
  have hle:=Multiset.card_le_card (Multiset.le_iff_subset hnd |>.mpr hroots)
  have hcard:=Polynomial.card_roots' (C (((b-a).factorial:ℚ))-RHS_poly)
  simp only [Multiset.card_map,Finset.card_val,Nat.card_Icc] at hle
  omega
 have hps:=congr_arg (fun p=>psMul Qinv (toPS p)) hpoly_eq
 have hLHS:psMul Qinv (toPS (C (((b-a).factorial:ℚ))))=z191 a b m:=by
  rw [z272,z241,z213];rfl
 rw [hLHS] at hps
 rw [hps]
 rw [z279,z214]
 funext d
 refine Finset.sum_congr rfl fun r hr=>?_
 rw [z273,z241]
 unfold z238
 congr 1
 have hQinv_split:Qinv=psMul (z208 ((r:ℚ)-(m:ℚ)))
   (z230 ((Finset.Icc a b).erase r) (fun j=>z208 ((j:ℚ)-(m:ℚ)))):=by
  unfold Qinv
  conv_lhs=>rw [← Finset.insert_erase hr]
  rw [z233 (Finset.notMem_erase r _)]
 have hcancel:psMul (z230 ((Finset.Icc a b).erase r) (fun j=>z208 ((j:ℚ)-(m:ℚ))))
   (toPS (∏ j∈(Finset.Icc a b).erase r,(X+C ((j:ℚ)-(m:ℚ)))))=psOne:=by
  rw [z278,z212,← z234]
  have h1:∀ j∈(Finset.Icc a b).erase r,
    psMul (toPS (X+C ((j:ℚ)-(m:ℚ)))) (z208 ((j:ℚ)-(m:ℚ)))=psOne:=by
   intro j hj
   have hj_mem:j∈Finset.Icc a b:=(Finset.mem_erase.mp hj).2
   have hne:(j:ℚ)-(m:ℚ)≠0:=by
    intro heq
    have:j=m:=by exact_mod_cast sub_eq_zero.mp heq
    exact hm (this ▸ hj_mem)
   exact z215 hne
  rw [z231 rfl _ _ h1,z235]
 rw [hQinv_split,z211,hcancel,z213]
lemma z193 {a b m D:ℕ} (hab:a ≤ b) (hm:m∉Finset.Icc a b)
  (hdist:∀ r∈Finset.Icc a b,((r:ℤ)-(m:ℤ)).natAbs ≤ D) :
  z199 (Nat.lcmUpto D) 1 (z191 a b m):=by
 rw [z192 hab hm]
 intro d
 refine z66 fun r hr=>?_
 have hne:((r:ℤ)-(m:ℤ))≠0:=by
  intro heq
  have:r=m:=by omega
  exact hm (this ▸ hr)
 have hscale:((-1:ℚ)^(r-a)*(Nat.choose (b-a) (r-a):ℚ)) =
   ((((-1:ℤ)^(r-a)*(Nat.choose (b-a) (r-a):ℤ)):ℤ):ℚ):=by push_cast;rfl
 have hrmq:(r:ℚ)-(m:ℚ)=(((r:ℤ)-(m:ℤ):ℤ):ℚ):=by push_cast;rfl
 rw [hscale,hrmq]
 exact z60 _ (z202 hne
  (z130 (Int.natAbs_pos.mpr hne) (hdist r hr)) d)
lemma z194 {p a b m:ℕ} [hp:Fact p.Prime] (hab:a ≤ b)
  (hm:m∉Finset.Icc a b) (hlt_L:b-a< p*p)
  (hlt_dist:∀ r∈Finset.Icc a b,((r:ℤ)-(m:ℤ)).natAbs< p*p) :
  z221 p
   (⌊((b-a:ℕ):ℝ)/p⌋ - ⌊((m:ℝ)-(a:ℝ))/p⌋ - ⌊((b:ℝ)-(m:ℝ))/p⌋ - 1)
   (z191 a b m):=by
 have hfactor:z191 a b m =
   z238 (((b-a).factorial:ℚ)/(∏ r∈Finset.Icc a b,((r:ℚ)-(m:ℚ))))
    (z230 (Finset.Icc a b)
     (fun r=>z238 ((r:ℚ)-(m:ℚ)) (z208 ((r:ℚ)-(m:ℚ))))):=by
  unfold z191
  rw [z236,z239]
  congr 1
  have hprod_ne:(∏ r∈Finset.Icc a b,((r:ℚ)-(m:ℚ)))≠0:=by
   refine Finset.prod_ne_zero_iff.mpr fun r hr=>?_
   intro heq
   have:r=m:=by exact_mod_cast sub_eq_zero.mp heq
   exact hm (this ▸ hr)
  field_simp [hprod_ne]
 rw [hfactor]
 have hprod:z221 p 0
   (z230 (Finset.Icc a b)
    (fun r=>z238 ((r:ℚ)-(m:ℚ)) (z208 ((r:ℚ)-(m:ℚ))))):=by
  have h0:∑ _r∈Finset.Icc a b,(0:ℤ)=0:=by simp
  rw [← h0]
  refine z228 _ (fun _=>0) _ fun r hr=>?_
  have hne:((r:ℤ)-(m:ℤ))≠0:=by
   intro heq
   have hrm:r=m:=by omega
   subst hrm;exact hm hr
  have hrmq:(r:ℚ)-(m:ℚ)=(((r:ℤ)-(m:ℤ):ℤ):ℚ):=by push_cast;rfl
  rw [hrmq]
  exact z225 hne (hlt_dist r hr)
 have hscalar:z147 p
   (⌊((b-a:ℕ):ℝ)/p⌋ - ⌊((m:ℝ)-(a:ℝ))/p⌋ - ⌊((b:ℝ)-(m:ℝ))/p⌋ - 1)
   (((b-a).factorial:ℚ)/(∏ r∈Finset.Icc a b,((r:ℚ)-(m:ℚ)))):=by
  have hcases:m< a∨b< m:=by
   simp only [Finset.mem_Icc,not_and_or,not_le] at hm
   exact hm
  rcases hcases with hlt_m | hgt_m
  ·
   have hprod_eq:(∏ r∈Finset.Icc a b,((r:ℚ)-(m:ℚ))) =
     ((b-m).factorial:ℚ)/((a-1-m).factorial:ℚ):=by
    have hbij:(∏ r∈Finset.Icc a b,((r:ℚ)-(m:ℚ))) =
      ∏ j∈Finset.Icc (a-m) (b-m),(j:ℚ):=by
     refine Finset.prod_bij (fun r _=>r-m) ?_ ?_ ?_ ?_
     ·
      intro r hr;simp only [Finset.mem_Icc] at hr ⊢;omega
     ·
      intro r1 hr1 r2 hr2 h;simp only [Finset.mem_Icc] at hr1 hr2;omega
     ·
      intro j hj;simp only [Finset.mem_Icc] at hj
      exact ⟨j+m,Finset.mem_Icc.mpr (by omega),by omega⟩
     ·
      intro r hr;rw [Nat.cast_sub (by have:=(Finset.mem_Icc.mp hr).1;omega)]
    rw [hbij]
    have hmul:(∏ j∈Finset.Icc 1 (a-1-m),(j:ℚ)) *
      (∏ j∈Finset.Icc (a-m) (b-m),(j:ℚ)) =
      ∏ j∈Finset.Icc 1 (b-m),(j:ℚ):=by
     rw [← Finset.prod_union]
     ·
      congr 1;ext j;simp only [Finset.mem_union,Finset.mem_Icc];omega
     ·
      rw [Finset.disjoint_left];intro j h1 h2;simp only [Finset.mem_Icc] at h1 h2;omega
    have hfac:∀ N:ℕ,(∏ j∈Finset.Icc 1 N,(j:ℚ))=(N.factorial:ℚ):=by
     intro N;induction N with
     | zero=>simp
     | succ k ih =>
      rw [Finset.prod_Icc_succ_top (by omega:1 ≤ k+1),ih,Nat.factorial_succ,Nat.cast_mul]
      ring
    rw [hfac,hfac] at hmul
    have hne:((a-1-m).factorial:ℚ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hne];linarith
   have hbm_lt:b-m< p*p:=by
    have hb:=hlt_dist b (Finset.mem_Icc.mpr ⟨hab,le_rfl⟩)
    omega
   rw [hprod_eq,div_div_eq_mul_div]
   right
   rw [padicValRat.div
     (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
     (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
    padicValRat.mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
     (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
    padicValRat.of_nat,padicValRat.of_nat,padicValRat.of_nat,
    z159 hlt_L,
    z159 (by omega:a-1-m< p*p),
    z159 hbm_lt,
    z129 (b-a) p,
    z129 (b-m) p,
    Nat.cast_sub (by omega:m ≤ b)]
   have hsub1:=z84 (A:=a-m) (p:=p) (by omega) hp.out.pos
   rw [show a-m-1=a-1-m by omega,Nat.cast_sub (by omega:m ≤ a)] at hsub1
   have hneg:-((a:ℝ)-(m:ℝ))=(m:ℝ)-(a:ℝ):=by ring
   rw [hneg] at hsub1
   omega
  ·
   have hprod_eq:(∏ r∈Finset.Icc a b,((r:ℚ)-(m:ℚ))) =
     (-1:ℚ)^(b-a+1)*(((m-a).factorial:ℚ)/((m-1-b).factorial:ℚ)):=by
    have hbij:(∏ r∈Finset.Icc a b,((r:ℚ)-(m:ℚ))) =
      ∏ j∈Finset.Icc (m-b) (m-a),(-(j:ℚ)):=by
     refine Finset.prod_bij (fun r _=>m-r) ?_ ?_ ?_ ?_
     ·
      intro r hr;simp only [Finset.mem_Icc] at hr ⊢;omega
     ·
      intro r1 hr1 r2 hr2 h;simp only [Finset.mem_Icc] at hr1 hr2;omega
     ·
      intro j hj;simp only [Finset.mem_Icc] at hj
      exact ⟨m-j,Finset.mem_Icc.mpr (by omega),by omega⟩
     ·
      intro r hr
      rw [Nat.cast_sub (by have:=(Finset.mem_Icc.mp hr).2;omega)];ring
    have hneg_eq:(∏ j∈Finset.Icc (m-b) (m-a),-(j:ℚ)) =
      ∏ j∈Finset.Icc (m-b) (m-a),((-1:ℚ)*(j:ℚ)):=
     Finset.prod_congr rfl fun j _=>by ring
    rw [hbij,hneg_eq,Finset.prod_mul_distrib,Finset.prod_const,Nat.card_Icc,
     show m-a+1-(m-b)=b-a+1 by omega]
    congr 1
    have hmul:(∏ j∈Finset.Icc 1 (m-1-b),(j:ℚ)) *
      (∏ j∈Finset.Icc (m-b) (m-a),(j:ℚ)) =
      ∏ j∈Finset.Icc 1 (m-a),(j:ℚ):=by
     rw [← Finset.prod_union]
     ·
      congr 1;ext j;simp only [Finset.mem_union,Finset.mem_Icc];omega
     ·
      rw [Finset.disjoint_left];intro j h1 h2;simp only [Finset.mem_Icc] at h1 h2;omega
    have hfac:∀ N:ℕ,(∏ j∈Finset.Icc 1 N,(j:ℚ))=(N.factorial:ℚ):=by
     intro N;induction N with
     | zero=>simp
     | succ k ih =>
      rw [Finset.prod_Icc_succ_top (by omega:1 ≤ k+1),ih,Nat.factorial_succ,Nat.cast_mul]
      ring
    rw [hfac,hfac] at hmul
    have hne:((m-1-b).factorial:ℚ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hne];linarith
   have hma_lt:m-a< p*p:=by
    have ha:=hlt_dist a (Finset.mem_Icc.mpr ⟨le_rfl,hab⟩)
    omega
   rw [hprod_eq]
   have hsign_eq:((b-a).factorial:ℚ) /
     ((-1:ℚ)^(b-a+1)*(((m-a).factorial:ℚ)/((m-1-b).factorial:ℚ))) =
     (-1:ℚ)^(b-a+1)*(((b-a).factorial:ℚ)*((m-1-b).factorial:ℚ) /
      ((m-a).factorial:ℚ)):=by
    have hs2:(-1:ℚ)^(b-a+1)*(-1:ℚ)^(b-a+1)=1:=by
     rw [← pow_add,← two_mul,pow_mul];norm_num
    have hsne:(-1:ℚ)^(b-a+1)≠0:=pow_ne_zero _ (by norm_num)
    have hf1:((m-a).factorial:ℚ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2:((m-1-b).factorial:ℚ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hinv:((-1:ℚ)^(b-a+1))⁻¹=(-1:ℚ)^(b-a+1):=
     inv_eq_of_mul_eq_one_right hs2
    rw [div_mul_eq_div_div,div_div_eq_mul_div,
     div_eq_mul_inv ((b-a).factorial:ℚ) ((-1:ℚ)^(b-a+1)),hinv]
    ring
   rw [hsign_eq]
   have hsign:z147 p 0 ((-1:ℚ)^(b-a+1)):=by
    have:((-1:ℚ)^(b-a+1))=(((-1:ℤ)^(b-a+1):ℤ):ℚ):=by push_cast;rfl
    rw [this];exact z149 p _
   have hval:z147 p
     (⌊((b-a:ℕ):ℝ)/p⌋ - ⌊((m:ℝ)-(a:ℝ))/p⌋ - ⌊((b:ℝ)-(m:ℝ))/p⌋ - 1)
     (((b-a).factorial:ℚ)*((m-1-b).factorial:ℚ)/((m-a).factorial:ℚ)):=by
    right
    rw [padicValRat.div
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
       (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
     padicValRat.mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
     padicValRat.of_nat,padicValRat.of_nat,padicValRat.of_nat,
     z159 hlt_L,
     z159 (by omega:m-1-b< p*p),
     z159 hma_lt,
     z129 (b-a) p,
     z129 (m-a) p,
     Nat.cast_sub (by omega:a ≤ m)]
    have hsub1:=z84 (A:=m-b) (p:=p) (by omega) hp.out.pos
    rw [show m-b-1=m-1-b by omega,Nat.cast_sub (by omega:b ≤ m)] at hsub1
    have hneg:-((m:ℝ)-(b:ℝ))=(b:ℝ)-(m:ℝ):=by ring
    rw [hneg] at hsub1
    omega
   simpa using z152 hsign hval
 simpa using z229 hscalar hprod
def z174 (n m:ℕ):ℕ:=
 ((Finset.Icc 1 10).filter fun u=>(1+u)*n ≤ m∧m ≤ (36-u)*n).card
lemma z177 (n m:ℕ):z174 n m ≤ 10:=by
 unfold z174
 calc
  ((Finset.Icc 1 10).filter _).card ≤ (Finset.Icc 1 10).card:=Finset.card_filter_le _ _
  _=10:=by decide
lemma z178 {n m:ℕ} (hlo:2*n ≤ m) (hhi:m ≤ 35*n) :
  1 ≤ z174 n m:=by
 unfold z174
 refine Finset.card_pos.mpr ⟨1,Finset.mem_filter.mpr ⟨by decide,by omega⟩⟩
lemma z179 {n m:ℕ} (hm:m ≤ 37*n) :
  z174 n (37*n-m)=z174 n m:=by
 unfold z174
 congr 1;ext u
 simp only [Finset.mem_filter,Finset.mem_Icc]
 constructor
 ·
  intro ⟨hu,h1,h2⟩
  have hsum:(1+u)*n+(36-u)*n=37*n:=by rw [← add_mul];congr 1;omega
  exact ⟨hu,by omega,by omega⟩
 ·
  intro ⟨hu,h1,h2⟩
  have hsum:(1+u)*n+(36-u)*n=37*n:=by rw [← add_mul];congr 1;omega
  exact ⟨hu,by omega,by omega⟩
lemma z176 {n m:ℕ} (h:2 ≤ z174 n m):m ≤ 34*n:=by
 unfold z174 at h
 by_contra! hgt
 have hsub:((Finset.Icc 1 10).filter fun u=>(1+u)*n ≤ m∧m ≤ (36-u)*n) ⊆ {1}:=by
  intro u hu
  rcases Finset.mem_filter.mp hu with ⟨huIcc,_,h2⟩
  rcases Finset.mem_Icc.mp huIcc with ⟨hu1,hu10⟩
  rw [Finset.mem_singleton]
  by_contra hu_ne1
  have hu2:2 ≤ u:=by omega
  have hle:(36-u)*n ≤ 34*n:=Nat.mul_le_mul_right n (by omega)
  omega
 have hle:=Finset.card_le_card hsub
 simp only [Finset.card_singleton] at hle
 omega
lemma z175 {n m:ℕ} (h:3 ≤ z174 n m):m ≤ 33*n:=by
 unfold z174 at h
 by_contra! hgt
 have hsub:((Finset.Icc 1 10).filter fun u=>(1+u)*n ≤ m∧m ≤ (36-u)*n) ⊆ {1,2}:=by
  intro u hu
  rcases Finset.mem_filter.mp hu with ⟨huIcc,_,h2⟩
  rcases Finset.mem_Icc.mp huIcc with ⟨hu1,hu10⟩
  simp only [Finset.mem_insert,Finset.mem_singleton]
  by_contra hu_ne
  have hu3:3 ≤ u:=by omega
  have hle:(36-u)*n ≤ 33*n:=Nat.mul_le_mul_right n (by omega)
  omega
 have hle:=Finset.card_le_card hsub
 have hcard2:({1,2}:Finset ℕ).card ≤ 2:=by decide
 omega
def z286 (n:ℕ):ℚ:=
 (∏ u∈Finset.Icc 1 10,(((35-2*u)*n).factorial:ℚ)) /
  (((27*n).factorial:ℚ)^6)
noncomputable def z10 (n:ℕ):Polynomial ℚ:=
 C (z286 n) *
  (C ((37*n:ℕ):ℚ)+C 2*X) *
  (∏ m∈Finset.Icc 1 (27*n),(X-C (m:ℚ)))^3 *
  (∏ m∈Finset.Icc (37*n+1) (64*n),(X+C (m:ℚ)))^3
noncomputable def z13 (n:ℕ):Polynomial ℚ:=
 ∏ u∈Finset.Icc 1 10,∏ r∈Finset.Icc ((1+u)*n) ((36-u)*n),(X+C (r:ℚ))
noncomputable def z18 (n m:ℕ):Polynomial ℚ:=
 ∏ u∈Finset.Icc 1 10,∏ r∈(Finset.Icc ((1+u)*n) ((36-u)*n)).erase m,(X+C (r:ℚ))
noncomputable def z243 (n m:ℕ):PS:=
 let psL:PS:=toPS (C (((37*n:ℤ)-2*(m:ℤ):ℤ):ℚ)+C 2*X)
 let psA:PS:=z238 ((-1:ℚ)^(27*n))
  (z216 (toPS (C (((27*n).factorial:ℚ)⁻¹) *
   ∏ r∈Finset.Icc 1 (27*n),(X+C ((m+r:ℕ):ℚ)))))
 let psB:PS:=toPS (C (((27*n).factorial:ℚ)⁻¹) *
  ∏ r∈Finset.Icc 1 (27*n),(X+C ((37*n-m+r:ℕ):ℚ)))
 let psC:PS:=z230 (Finset.Icc 1 10) fun u =>
  if (1+u)*n ≤ m∧m ≤ (36-u)*n then
   z195 ((1+u)*n) ((36-u)*n) m
  else
   z191 ((1+u)*n) ((36-u)*n) m
 psMul psL (psMul (psPow psA 3) (psMul (psPow psB 3) psC))
noncomputable def z32 (n i m:ℕ):ℚ:=
 if 1 ≤ i∧i ≤ z174 n m then
  z243 n m (z174 n m-i)
 else 0
lemma z14 (n m:ℕ) :
  z13 n=(X+C (m:ℚ))^(z174 n m)*z18 n m:=by
 unfold z13 z18 z174
 have hterm:∀ u∈Finset.Icc 1 10,
   (∏ r∈Finset.Icc ((1+u)*n) ((36-u)*n),(X+C (r:ℚ))) =
   (if (1+u)*n ≤ m∧m ≤ (36-u)*n then (X+C (m:ℚ)) else 1) *
    (∏ r∈(Finset.Icc ((1+u)*n) ((36-u)*n)).erase m,(X+C (r:ℚ))):=by
  intro u _
  split_ifs with hm
  ·
   have hmem:m∈Finset.Icc ((1+u)*n) ((36-u)*n):=Finset.mem_Icc.mpr hm
   rw [← Finset.mul_prod_erase _ _ hmem]
  ·
   have hnot:m∉Finset.Icc ((1+u)*n) ((36-u)*n):=by
    simpa [Finset.mem_Icc] using hm
   rw [Finset.erase_eq_of_notMem hnot,one_mul]
 rw [Finset.prod_congr rfl hterm,Finset.prod_mul_distrib]
 congr 1
 rw [Finset.prod_ite,Finset.prod_const_one,mul_one,Finset.prod_const]
lemma z15 (n:ℕ) (hn:1 ≤ n) :
  z13 n=∏ m∈Finset.Icc (2*n) (35*n),(X+C (m:ℚ))^(z174 n m):=by
 unfold z13 z174
 have hsub:∀ u∈Finset.Icc 1 10,
   Finset.Icc ((1+u)*n) ((36-u)*n) ⊆ Finset.Icc (2*n) (35*n):=by
  intro u hu r hr
  rcases Finset.mem_Icc.mp hu with ⟨hu1,hu10⟩
  rcases Finset.mem_Icc.mp hr with ⟨hr1,hr2⟩
  refine Finset.mem_Icc.mpr ⟨?_,?_⟩
  ·
   exact le_trans (Nat.mul_le_mul_right n (by omega)) hr1
  ·
   exact le_trans hr2 (Nat.mul_le_mul_right n (by omega))
 have h1:∀ u∈Finset.Icc 1 10,
   (∏ r∈Finset.Icc ((1+u)*n) ((36-u)*n),(X+C (r:ℚ))) =
   ∏ m∈Finset.Icc (2*n) (35*n),
    if (1+u)*n ≤ m∧m ≤ (36-u)*n then (X+C (m:ℚ)) else 1:=by
  intro u hu
  rw [Finset.prod_ite,Finset.prod_const_one,mul_one]
  congr 1;ext m
  simp only [Finset.mem_filter,Finset.mem_Icc]
  constructor
  ·
   intro hm;exact ⟨⟨le_trans (Nat.mul_le_mul_right n (by have:=(Finset.mem_Icc.mp hu).1;omega)) hm.1,
    le_trans hm.2 (Nat.mul_le_mul_right n (by have:=(Finset.mem_Icc.mp hu).1;omega))⟩,hm⟩
  ·
   intro ⟨_,hm⟩;exact hm
 rw [Finset.prod_congr rfl h1,Finset.prod_comm]
 refine Finset.prod_congr rfl fun m _=>?_
 rw [Finset.prod_ite,Finset.prod_const_one,mul_one,Finset.prod_const]
lemma z16 (n:ℕ):(z13 n).Monic:=by
 unfold z13
 exact Polynomial.monic_prod_of_monic _ _ fun u _ =>
  Polynomial.monic_prod_of_monic _ _ fun r _=>Polynomial.monic_X_add_C _
lemma z19 (n m:ℕ):(z18 n m).Monic:=by
 unfold z18
 exact Polynomial.monic_prod_of_monic _ _ fun u _ =>
  Polynomial.monic_prod_of_monic _ _ fun r _=>Polynomial.monic_X_add_C _
lemma z17 (n:ℕ) (hn:1 ≤ n) :
  (z13 n).natDegree=240*n+10:=by
 unfold z13
 rw [Polynomial.natDegree_prod_of_monic _ _ (fun u _ =>
  Polynomial.monic_prod_of_monic _ _ fun r _=>Polynomial.monic_X_add_C _)]
 have hinner:∀ u∈Finset.Icc 1 10,
   (∏ r∈Finset.Icc ((1+u)*n) ((36-u)*n),(X+C (r:ℚ))).natDegree =
    (35-2*u)*n+1:=by
  intro u hu
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _=>Polynomial.monic_X_add_C _)]
  simp only [Polynomial.natDegree_X_add_C,Finset.sum_const,smul_eq_mul,mul_one,Nat.card_Icc]
  have hu1:=(Finset.mem_Icc.mp hu).1
  have hu10:=(Finset.mem_Icc.mp hu).2
  have h1:(1+u)*n ≤ (36-u)*n:=Nat.mul_le_mul_right n (by omega)
  have h2:(36-u)*n-(1+u)*n=(35-2*u)*n:=by
   rw [← Nat.sub_mul];congr 1;omega
  omega
 rw [Finset.sum_congr rfl hinner]
 rw [Finset.sum_Icc_succ_top (by omega:1 ≤ 10),Finset.sum_Icc_succ_top (by omega:1 ≤ 9),
  Finset.sum_Icc_succ_top (by omega:1 ≤ 8),Finset.sum_Icc_succ_top (by omega:1 ≤ 7),
  Finset.sum_Icc_succ_top (by omega:1 ≤ 6),Finset.sum_Icc_succ_top (by omega:1 ≤ 5),
  Finset.sum_Icc_succ_top (by omega:1 ≤ 4),Finset.sum_Icc_succ_top (by omega:1 ≤ 3),
  Finset.sum_Icc_succ_top (by omega:1 ≤ 2),Finset.Icc_self,Finset.sum_singleton]
 ring
lemma z20 (n m:ℕ) (hn:1 ≤ n) :
  (z18 n m).natDegree=240*n+10-z174 n m:=by
 have h:=z14 n m
 have h1:(z13 n).natDegree =
   ((X+C (m:ℚ))^(z174 n m)).natDegree+(z18 n m).natDegree:=by
  rw [h,Polynomial.natDegree_mul]
  ·
   exact ((Polynomial.monic_X_add_C _).pow _).ne_zero
  ·
   exact (z19 n m).ne_zero
 rw [z17 n hn,((Polynomial.monic_X_add_C _).natDegree_pow),
  Polynomial.natDegree_X_add_C,mul_one] at h1
 omega
lemma z12 (n:ℕ) :
  (z10 n).natDegree ≤ 162*n+1:=by
 unfold z10
 refine (Polynomial.natDegree_mul_le).trans ?_
 have hA:((∏ m∈Finset.Icc 1 (27*n),(X-C (m:ℚ)))^3).natDegree ≤ 81*n:=by
  refine (Polynomial.natDegree_pow_le).trans ?_
  have hp:(∏ m∈Finset.Icc 1 (27*n),(X-C (m:ℚ))).natDegree ≤ 27*n:=by
   refine (Polynomial.natDegree_prod_le _ _).trans ?_
   calc
    ∑ m∈Finset.Icc 1 (27*n),(X-C (m:ℚ)).natDegree
     = ∑ _m∈Finset.Icc 1 (27*n),1:=Finset.sum_congr rfl fun m _=>Polynomial.natDegree_X_sub_C _
    _ ≤ 27*n:=by simp
  omega
 have hB:((∏ m∈Finset.Icc (37*n+1) (64*n),(X+C (m:ℚ)))^3).natDegree ≤ 81*n:=by
  refine (Polynomial.natDegree_pow_le).trans ?_
  have hp:(∏ m∈Finset.Icc (37*n+1) (64*n),(X+C (m:ℚ))).natDegree ≤ 27*n:=by
   refine (Polynomial.natDegree_prod_le _ _).trans ?_
   calc
    ∑ m∈Finset.Icc (37*n+1) (64*n),(X+C (m:ℚ)).natDegree
     = ∑ _m∈Finset.Icc (37*n+1) (64*n),1:=Finset.sum_congr rfl fun m _=>Polynomial.natDegree_X_add_C _
    _ ≤ 27*n:=by simp;omega
  omega
 have hL:(C (z286 n)*(C ((37*n:ℕ):ℚ)+C 2*X)).natDegree ≤ 1:=by
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  ·
   rw [Polynomial.natDegree_C];omega
  ·
   exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X])
 have h12:(C (z286 n)*(C ((37*n:ℕ):ℚ)+C 2*X) *
   (∏ m∈Finset.Icc 1 (27*n),(X-C (m:ℚ)))^3).natDegree ≤ 81*n+1:=
  (Polynomial.natDegree_mul_le).trans (by omega)
 omega
lemma z209 {n m:ℕ} (hm:m ≤ 35*n) :
  psMul (toPS ((z18 n m).comp (X-C (m:ℚ)))) (z243 n m) =
   toPS ((z10 n).comp (X-C (m:ℚ))):=by
 have hQ_comp:(z18 n m).comp (X-C (m:ℚ)) =
   ∏ u∈Finset.Icc 1 10,
    ∏ r∈(Finset.Icc ((1+u)*n) ((36-u)*n)).erase m,
     (X+C ((r:ℚ)-(m:ℚ))):=by
  unfold z18
  rw [Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun u _=>?_
  rw [Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun r _=>?_
  simp only [Polynomial.add_comp,Polynomial.X_comp,Polynomial.C_comp,map_sub]
  ring
 have hQ_psC:psMul (toPS ((z18 n m).comp (X-C (m:ℚ))))
   (z230 (Finset.Icc 1 10) fun u =>
    if (1+u)*n ≤ m∧m ≤ (36-u)*n then
     z195 ((1+u)*n) ((36-u)*n) m
    else
     z191 ((1+u)*n) ((36-u)*n) m) =
   toPS (C (∏ u∈Finset.Icc 1 10,(((35-2*u)*n).factorial:ℚ))):=by
  rw [hQ_comp,z278,← z234]
  have hu:∀ u∈Finset.Icc 1 10,
    psMul (toPS (∏ r∈(Finset.Icc ((1+u)*n) ((36-u)*n)).erase m,
      (X+C ((r:ℚ)-(m:ℚ)))))
     (if (1+u)*n ≤ m∧m ≤ (36-u)*n then
      z195 ((1+u)*n) ((36-u)*n) m
     else
      z191 ((1+u)*n) ((36-u)*n) m) =
    z238 ((((35-2*u)*n).factorial:ℚ)) psOne:=by
   intro u hu
   have hdiff:(36-u)*n-(1+u)*n=(35-2*u)*n:=by
    rw [← Nat.sub_mul];congr 1;have:=Finset.mem_Icc.mp hu;omega
   split_ifs with hmem
   ·
    unfold z195
    rw [hdiff,z241,z278,← z234]
    have h1:∀ r∈(Finset.Icc ((1+u)*n) ((36-u)*n)).erase m,
      psMul (toPS (X+C ((r:ℚ)-(m:ℚ)))) (z208 ((r:ℚ)-(m:ℚ)))=psOne:=by
     intro r hr
     have hne:(r:ℚ)-(m:ℚ)≠0:=
      sub_ne_zero.mpr (Nat.cast_injective.ne (Finset.mem_erase.mp hr).1)
     exact z215 hne
    rw [z231 rfl _ _ h1,z235]
   ·
    unfold z191
    have hnot:m∉Finset.Icc ((1+u)*n) ((36-u)*n):=by
     simpa [Finset.mem_Icc] using hmem
    rw [Finset.erase_eq_of_notMem hnot,hdiff,z241,z278,← z234]
    have h1:∀ r∈Finset.Icc ((1+u)*n) ((36-u)*n),
      psMul (toPS (X+C ((r:ℚ)-(m:ℚ)))) (z208 ((r:ℚ)-(m:ℚ)))=psOne:=by
     intro r hr
     have hne:(r:ℚ)-(m:ℚ)≠0:=by
      intro heq;have:r=m:=by exact_mod_cast sub_eq_zero.mp heq
      exact hnot (this ▸ hr)
     exact z215 hne
    rw [z231 rfl _ _ h1,z235]
  rw [z231 rfl _ _ hu,z236,z235,z272]
 have hP_comp:(z10 n).comp (X-C (m:ℚ)) =
   C (∏ u∈Finset.Icc 1 10,(((35-2*u)*n).factorial:ℚ)) *
   (C (((37*n:ℤ)-2*(m:ℤ):ℤ):ℚ)+C 2*X) *
   (C ((-1:ℚ)^(27*n)) *
    (C (((27*n).factorial:ℚ)⁻¹) *
     ∏ r∈Finset.Icc 1 (27*n),(X+C ((m+r:ℕ):ℚ))).comp (-X))^3 *
   (C (((27*n).factorial:ℚ)⁻¹) *
    ∏ r∈Finset.Icc 1 (27*n),(X+C ((37*n-m+r:ℕ):ℚ)))^3:=by
  unfold z10 z286
  simp only [Polynomial.mul_comp,Polynomial.pow_comp,Polynomial.add_comp,Polynomial.C_comp,
   Polynomial.X_comp,Polynomial.prod_comp,Polynomial.sub_comp]
  have hL:C ((37*n:ℕ):ℚ)+C 2*(X-C (m:ℚ)) =
    C (((37*n:ℤ)-2*(m:ℤ):ℤ):ℚ)+C 2*X:=by
   rw [Nat.cast_mul,Nat.cast_ofNat,C_mul]
   simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,map_sub,map_mul]
   ring
  have hA:(∏ r∈Finset.Icc 1 (27*n),(X-C (m:ℚ)-C (r:ℚ))) =
    C ((-1:ℚ)^(27*n)) *
     (∏ r∈Finset.Icc 1 (27*n),(X+C ((m+r:ℕ):ℚ))).comp (-X):=by
   rw [Polynomial.prod_comp]
   have hstep:∀ r∈Finset.Icc 1 (27*n),
     (X-C (m:ℚ)-C (r:ℚ):Polynomial ℚ) =
      C (-1:ℚ)*((X+C ((m+r:ℕ):ℚ)).comp (-X)):=by
    intro r _
    simp only [Polynomial.add_comp,Polynomial.X_comp,Polynomial.C_comp,Nat.cast_add,map_add,
     map_neg,map_one]
    ring
   rw [Finset.prod_congr rfl hstep,Finset.prod_mul_distrib,Finset.prod_const,
    Nat.card_Icc,show 27*n+1-1=27*n by omega,← C_pow]
  have hB:(∏ r∈Finset.Icc (37*n+1) (64*n),(X-C (m:ℚ)+C (r:ℚ))) =
    ∏ r∈Finset.Icc 1 (27*n),(X+C ((37*n-m+r:ℕ):ℚ)):=by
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
    have hr1:37*n+1 ≤ r:=(Finset.mem_Icc.mp hr).1
    have hcast:((37*n-m+(r-37*n):ℕ):ℚ)=(r:ℚ)-(m:ℚ):=by
     have h1:37*n-m+(r-37*n)=r-m:=by omega
     rw [h1,Nat.cast_sub (by omega)]
    rw [hcast,map_sub];ring
  rw [hL,hA,hB]
  have hApoly_comp:(∏ r∈Finset.Icc 1 (27*n),(X+C ((m+r:ℕ):ℚ))).comp (-X) =
    ∏ r∈Finset.Icc 1 (27*n),(-X+C ((m+r:ℕ):ℚ)):=by
   rw [Polynomial.prod_comp]
   refine Finset.prod_congr rfl fun r _=>by simp
  rw [hApoly_comp]
  set F1:=∏ u∈Finset.Icc 1 10,(((35-2*u)*n).factorial:ℚ)
  set F2:=((27*n).factorial:ℚ)
  have hdiv:C (F1/F2^6)=C F1*(C (F2⁻¹))^3*(C (F2⁻¹))^3:=by
   rw [div_eq_mul_inv,← inv_pow,← C_pow,← C_mul,← C_mul]
   congr 1;ring
  rw [hdiv]
  simp only [mul_pow,← C_pow]
  ring
 set qW:=toPS ((z18 n m).comp (X-C (m:ℚ)))
 set pL:=toPS (C (((37*n:ℤ)-2*(m:ℤ):ℤ):ℚ)+C 2*X)
 set pA:=z238 ((-1:ℚ)^(27*n))
  (z216 (toPS (C (((27*n).factorial:ℚ)⁻¹) *
   ∏ r∈Finset.Icc 1 (27*n),(X+C ((m+r:ℕ):ℚ)))))
 set pB:=toPS (C (((27*n).factorial:ℚ)⁻¹) *
  ∏ r∈Finset.Icc 1 (27*n),(X+C ((37*n-m+r:ℕ):ℚ)))
 set pC:=z230 (Finset.Icc 1 10) fun u =>
  if (1+u)*n ≤ m∧m ≤ (36-u)*n then
   z195 ((1+u)*n) ((36-u)*n) m
  else
   z191 ((1+u)*n) ((36-u)*n) m
 set pF:=toPS (C (∏ u∈Finset.Icc 1 10,(((35-2*u)*n).factorial:ℚ)))
 change psMul qW (psMul pL (psMul (psPow pA 3) (psMul (psPow pB 3) pC)))=_
 have hLHS:psMul qW (psMul pL (psMul (psPow pA 3) (psMul (psPow pB 3) pC))) =
   psMul (psMul (psMul pF pL) (psPow pA 3)) (psPow pB 3):=by
  calc
   psMul qW (psMul pL (psMul (psPow pA 3) (psMul (psPow pB 3) pC)))
    = psMul pL (psMul (psPow pA 3) (psMul (psPow pB 3) (psMul qW pC))):=by
     rw [← z211,z212 qW pL,z211,
      ← z211 qW,z212 qW (psPow pA 3),z211,
      ← z211 qW,z212 qW (psPow pB 3),z211]
   _=psMul pL (psMul (psPow pA 3) (psMul (psPow pB 3) pF)):=by rw [hQ_psC]
   _=psMul (psMul (psMul pF pL) (psPow pA 3)) (psPow pB 3):=by
     rw [z212 (psPow pB 3) pF,← z211 (psPow pA 3) pF,
      z212 (psPow pA 3) pF,← z211 pL,← z211 pL,
      z212 pL pF]
 rw [hLHS,hP_comp,z275,z275,z275,z277,z277,z273,
  ← z219]
end Z4
end PolylogZudilin
