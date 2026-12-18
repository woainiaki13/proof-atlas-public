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


namespace PolylogZudilin

namespace Z1

open Filter

lemma z246 (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Chebyshev.psi x ≤ (1 + ε) * x := by
  filter_upwards [Chebyshev.tendsto_psi_div_atTop.eventually_lt_const
    (show (1 : ℝ) < 1 + ε by linarith), eventually_gt_atTop (0 : ℝ)] with x hx hx0
  exact (div_lt_iff₀ hx0 |>.mp hx).le

theorem z269 : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (nhds 1) :=
  Chebyshev.tendsto_theta_div_atTop

end Z1

namespace Z2
open scoped BigOperators
open Finset Filter Topology
noncomputable def phi0 (x y:ℝ):ℤ:=
 3*(⌊y⌋ - ⌊(27:ℝ)*x⌋ - ⌊y-(27:ℝ)*x⌋) +
 3*(⌊(91:ℝ)*x-y⌋ - ⌊(27:ℝ)*x⌋ - ⌊(64:ℝ)*x-y⌋) +
 ∑ u∈Finset.Icc (1:ℕ) 10,
  (⌊((35-2*u:ℕ):ℝ)*x⌋ - ⌊y-((28+u:ℕ):ℝ)*x⌋ - ⌊((63-u:ℕ):ℝ)*x-y⌋)
def wtL (m:ℕ):ℕ:=
 if m=27 then 3 else if 29 ≤ m∧m ≤ 38 then 1 else 0
def z283 (m:ℕ):ℕ:=
 if m=64 then 3 else if 53 ≤ m∧m ≤ 62 then 1 else 0
def z282 (m:ℕ):ℕ:=
 if m=91 then 3 else 0
def wtR (m:ℕ):ℤ:=(z283 m:ℤ)-(z282 m:ℤ)
def all23:List ℕ:=
 [27,29,30,31,32,33,34,35,36,37,38,53,54,55,56,57,58,59,60,61,62,64,91]
def z81:List ℕ:=
 [15,17,19,21,23,25,27,29,30,31,32,33,34,35,36,37,38,
  53,54,55,56,57,58,59,60,61,62,64,91]
lemma z83 {a y:ℝ} (hy0:0 ≤ y) (hy1:y< 1) :
  ⌊y-a⌋=-⌊a⌋ - (if y< Int.fract a then 1 else 0):=by
 have hfract:a=⌊a⌋+Int.fract a:=(Int.floor_add_fract a).symm
 have hf0:0 ≤ Int.fract a:=Int.fract_nonneg a
 have hf1:Int.fract a< 1:=Int.fract_lt_one a
 have h1:y-a=(y-Int.fract a)+(-⌊a⌋ : ℤ):=by push_cast;linarith
 rw [h1,Int.floor_add_intCast]
 split_ifs with hlt
 ·
  have hfl:⌊y-Int.fract a⌋=-1:=by
   rw [Int.floor_eq_iff];norm_num;constructor <;> linarith
  omega
 ·
  have hfl:⌊y-Int.fract a⌋=0:=by
   rw [Int.floor_eq_iff];norm_num;constructor <;> linarith
  omega
lemma z85 {a y:ℝ} (hy0:0 ≤ y) (hy1:y< 1) :
  ⌊a-y⌋=⌊a⌋ - (if Int.fract a< y then 1 else 0):=by
 have hfract:a=⌊a⌋+Int.fract a:=(Int.floor_add_fract a).symm
 have hf0:0 ≤ Int.fract a:=Int.fract_nonneg a
 have hf1:Int.fract a< 1:=Int.fract_lt_one a
 have h1:a-y=(Int.fract a-y)+(⌊a⌋ : ℤ):=by linarith
 rw [h1,Int.floor_add_intCast]
 split_ifs with hlt
 ·
  have hfl:⌊Int.fract a-y⌋=-1:=by
   rw [Int.floor_eq_iff];norm_num;constructor <;> linarith
  omega
 ·
  have hfl:⌊Int.fract a-y⌋=0:=by
   rw [Int.floor_eq_iff];norm_num;constructor <;> linarith
  omega
noncomputable def phiC (x:ℝ):ℤ:=
 3*(⌊(91:ℝ)*x⌋ - ⌊(27:ℝ)*x⌋ - ⌊(64:ℝ)*x⌋) +
 ∑ u∈Finset.Icc (1:ℕ) 10,
  (⌊((35-2*u:ℕ):ℝ)*x⌋+⌊((28+u:ℕ):ℝ)*x⌋ - ⌊((63-u:ℕ):ℝ)*x⌋)
noncomputable def phiW (x y:ℝ):ℤ:=
 (all23.map fun (m:ℕ) =>
  (if y< Int.fract ((m:ℝ)*x) then (wtL m:ℤ) else 0) +
  (if Int.fract ((m:ℝ)*x)< y then wtR m else 0)).sum
lemma z167 {x y:ℝ} (hy0:0 ≤ y) (hy1:y< 1) :
  phi0 x y=phiC x+phiW x y:=by
 have hy_fl:⌊y⌋=0:=by rw [Int.floor_eq_iff];norm_num;exact ⟨hy0,hy1⟩
 have h1:=z83 (a:=(27:ℝ)*x) hy0 hy1
 have h2:=z85 (a:=(91:ℝ)*x) hy0 hy1
 have h3:=z85 (a:=(64:ℝ)*x) hy0 hy1
 have hsum:∑ u∈Finset.Icc (1:ℕ) 10,
   (⌊((35-2*u:ℕ):ℝ)*x⌋ - ⌊y-((28+u:ℕ):ℝ)*x⌋ - ⌊((63-u:ℕ):ℝ)*x-y⌋) =
  (∑ u∈Finset.Icc (1:ℕ) 10,
   (⌊((35-2*u:ℕ):ℝ)*x⌋+⌊((28+u:ℕ):ℝ)*x⌋ - ⌊((63-u:ℕ):ℝ)*x⌋)) +
  ∑ u∈Finset.Icc (1:ℕ) 10,
   ((if y< Int.fract (((28+u:ℕ):ℝ)*x) then (1:ℤ) else 0) +
    (if Int.fract (((63-u:ℕ):ℝ)*x)< y then (1:ℤ) else 0)):=by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _=>?_
  rw [z83 (a:=((28+u:ℕ):ℝ)*x) hy0 hy1,
     z85 (a:=((63-u:ℕ):ℝ)*x) hy0 hy1]
  ring
 unfold phi0 phiC phiW all23 wtL wtR z283 z282
 rw [hy_fl,h1,h2,h3,hsum]
 have hIcc:Finset.Icc (1:ℕ) 10={1,2,3,4,5,6,7,8,9,10}:=by decide
 rw [hIcc]
 simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Finset.sum_singleton,
  List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
 simp only [show (27:ℕ)=27 from rfl,show ¬(29=27) from by decide,
  show ¬(30=27) from by decide,show ¬(31=27) from by decide,
  show ¬(32=27) from by decide,show ¬(33=27) from by decide,
  show ¬(34=27) from by decide,show ¬(35=27) from by decide,
  show ¬(36=27) from by decide,show ¬(37=27) from by decide,
  show ¬(38=27) from by decide,show ¬(53=27) from by decide,
  show ¬(54=27) from by decide,show ¬(55=27) from by decide,
  show ¬(56=27) from by decide,show ¬(57=27) from by decide,
  show ¬(58=27) from by decide,show ¬(59=27) from by decide,
  show ¬(60=27) from by decide,show ¬(61=27) from by decide,
  show ¬(62=27) from by decide,show ¬(64=27) from by decide,
  show ¬(91=27) from by decide]
 norm_num
 have hmul:∀ (P:Prop) [Decidable P] (c:ℤ),
   (if P then c else 0)=c*(if P then (1:ℤ) else 0):=by
  intro P _ c;split_ifs <;> ring
 rw [hmul (y< Int.fract (27*x)) 3,hmul (Int.fract (64*x)< y) 3,
   hmul (Int.fract (91*x)< y) (-3)]
 ring
structure CertEntry where
 p1:ℕ
 q1:ℕ
 p2:ℕ
 q2:ℕ
 v:ℕ
def z127 (p1 q1 p2 q2 m:ℕ):ℕ:=
 let c:=(m*p1)/q1
 m*(p1*q2+p2*q1)-c*(2*q1*q2)
def z102 (p1 q1 p2 q2:ℕ) (m:ℕ):List ℕ→ List ℕ
 | []=>[m]
 | h :: t =>
  if Nat.ble (z127 p1 q1 p2 q2 m) (z127 p1 q1 p2 q2 h) then m :: h :: t
  else h :: z102 p1 q1 p2 q2 m t
def z258 (p1 q1 p2 q2:ℕ):List ℕ→ List ℕ
 | []=>[]
 | h :: t=>z102 p1 q1 p2 q2 h (z258 p1 q1 p2 q2 t)
def z161 (p1 q1 p2 q2 m1 m2:ℕ):Bool:=
 let c1:=(m1*p1)/q1
 let c2:=(m2*p1)/q1
 let a1:=m1*p1+c2*q1
 let a2:=m2*p1+c1*q1
 let b1:=m1*p2+c2*q2
 let b2:=m2*p2+c1*q2
 Nat.ble a1 a2 && Nat.ble b1 b2 && (Nat.blt a1 a2 || Nat.blt b1 b2)
def z38 (p1 q1 p2 q2:ℕ):List ℕ→ Bool
 | []=>true
 | [_]=>true
 | m1 :: m2 :: t=>z161 p1 q1 p2 q2 m1 m2 && z38 p1 q1 p2 q2 (m2 :: t)
def z43 (v:ℕ) (pos neg accL:ℕ):List ℕ→ Bool
 | []=>Nat.ble (v+neg) (pos+accL)
 | m :: t =>
  let accL':=accL-wtL m
  Nat.ble (v+neg) (pos+accL) &&
  Nat.ble (v+neg) (pos+accL') &&
  z43 v (pos+z283 m) (neg+z282 m) accL' t
def z40 (e:CertEntry):Bool:=
 let p1:=e.p1;let q1:=e.q1;let p2:=e.p2;let q2:=e.q2
 Nat.blt 0 q1 && Nat.blt 0 q2 && Nat.blt (p1*q2) (p2*q1) &&
 Nat.ble q1 (33*p1) && Nat.ble p2 q2 &&
 z81.all (fun m=>Nat.ble (m*p2) (((m*p1)/q1+1)*q2)) &&
 let ord:=z258 p1 q1 p2 q2 all23
 z38 p1 q1 p2 q2 ord &&
 let c (m:ℕ):ℕ:=(m*p1)/q1
 let cPos:ℕ:=
  3*c 91 +
  (c 33+c 29)+(c 31+c 30)+(c 29+c 31)+(c 27+c 32)+(c 25+c 33) +
  (c 23+c 34)+(c 21+c 35)+(c 19+c 36)+(c 17+c 37)+(c 15+c 38)
 let cNeg:ℕ:=
  3*c 27+3*c 64 +
  (c 62+c 61+c 60+c 59+c 58+c 57+c 56+c 55+c 54+c 53)
 z43 e.v cPos cNeg 13 ord
def z39:List CertEntry→ Bool
 | []=>true
 | [_]=>true
 | e1 :: e2 :: t=>Nat.ble (e1.p2*e2.q1) (e2.p1*e1.q2) && z39 (e2 :: t)
def z253 (e:CertEntry):ℕ:=
 (List.range 10).foldl (fun acc k =>
  acc+(100000*e.v*(e.p2*e.q1-e.p1*e.q2))/((k*e.q1+e.p1)*(k*e.q2+e.p2))) 0
def z36:List CertEntry:=
[
 ⟨1,33,1,32,7⟩,⟨1,32,1,31,7⟩,⟨1,31,2,61,8⟩,⟨2,61,3,91,8⟩,⟨3,91,1,30,8⟩,⟨1,30,2,59,8⟩,
 ⟨2,59,1,29,8⟩,⟨1,29,2,57,9⟩,⟨2,57,1,28,9⟩,⟨1,28,2,55,8⟩,⟨2,55,1,27,8⟩,⟨1,27,2,53,4⟩,
 ⟨2,53,1,26,4⟩,⟨1,26,1,25,4⟩,⟨1,25,1,24,5⟩,⟨1,24,1,23,4⟩,⟨1,23,4,91,4⟩,⟨4,91,1,22,4⟩,
 ⟨1,22,3,64,3⟩,⟨3,64,1,21,3⟩,⟨1,21,3,62,3⟩,⟨3,62,3,61,3⟩,⟨3,61,1,20,3⟩,⟨1,20,3,59,2⟩,
 ⟨3,59,3,58,2⟩,⟨3,58,1,19,2⟩,⟨1,19,3,56,2⟩,⟨3,56,2,37,2⟩,⟨2,37,3,55,2⟩,⟨3,55,5,91,2⟩,
 ⟨5,91,1,18,5⟩,⟨1,18,3,53,4⟩,⟨3,53,2,35,4⟩,⟨2,35,1,17,5⟩,⟨1,17,2,33,7⟩,⟨2,33,1,16,7⟩,
 ⟨1,16,2,31,7⟩,⟨2,31,4,61,7⟩,⟨4,61,6,91,7⟩,⟨6,91,1,15,8⟩,⟨1,15,4,59,8⟩,⟨4,59,2,29,8⟩,
 ⟨2,29,4,57,9⟩,⟨4,57,1,14,9⟩,⟨1,14,4,55,8⟩,⟨4,55,2,27,8⟩,⟨2,27,4,53,4⟩,⟨4,53,1,13,4⟩,
 ⟨1,13,5,64,4⟩,⟨5,64,3,38,4⟩,⟨3,38,2,25,5⟩,⟨2,25,5,62,5⟩,⟨5,62,3,37,5⟩,⟨3,37,5,61,5⟩,
 ⟨5,61,1,12,5⟩,⟨1,12,5,59,4⟩,⟨5,59,3,35,4⟩,⟨3,35,5,58,4⟩,⟨5,58,2,23,4⟩,⟨2,23,5,57,4⟩,
 ⟨5,57,8,91,4⟩,⟨8,91,3,34,5⟩,⟨3,34,5,56,4⟩,⟨5,56,1,11,4⟩,⟨1,11,5,54,4⟩,⟨5,54,3,32,4⟩,
 ⟨3,32,5,53,4⟩,⟨5,53,2,21,4⟩,⟨2,21,3,31,5⟩,⟨3,31,6,61,5⟩,⟨6,61,9,91,5⟩,⟨9,91,1,10,8⟩,
 ⟨1,10,6,59,7⟩,⟨6,59,3,29,7⟩,⟨3,29,2,19,8⟩,⟨2,19,3,28,8⟩,⟨3,28,4,37,8⟩,⟨4,37,6,55,5⟩,
 ⟨6,55,7,64,5⟩,⟨7,64,10,91,5⟩,⟨10,91,1,9,8⟩,⟨1,9,7,62,4⟩,⟨7,62,6,53,4⟩,⟨6,53,4,35,4⟩,
 ⟨4,35,7,61,4⟩,⟨7,61,3,26,4⟩,⟨3,26,7,60,3⟩,⟨7,60,2,17,3⟩,⟨2,17,7,59,4⟩,⟨7,59,3,25,4⟩,
 ⟨3,25,7,58,4⟩,⟨7,58,11,91,4⟩,⟨11,91,4,33,4⟩,⟨4,33,7,57,5⟩,⟨7,57,1,8,5⟩,⟨1,8,7,55,3⟩,
 ⟨7,55,4,31,3⟩,⟨4,31,7,54,4⟩,⟨7,54,3,23,4⟩,⟨3,23,8,61,4⟩,⟨8,61,5,38,4⟩,⟨5,38,12,91,5⟩,
 ⟨12,91,7,53,7⟩,⟨7,53,2,15,7⟩,⟨2,15,5,37,8⟩,⟨5,37,8,59,6⟩,⟨8,59,3,22,6⟩,⟨3,22,4,29,6⟩,
 ⟨4,29,5,36,6⟩,⟨5,36,8,57,6⟩,⟨8,57,9,64,6⟩,⟨9,64,1,7,6⟩,⟨1,7,9,62,8⟩,⟨9,62,8,55,8⟩,
 ⟨8,55,5,34,8⟩,⟨5,34,9,61,8⟩,⟨9,61,4,27,8⟩,⟨4,27,3,20,3⟩,⟨3,20,8,53,3⟩,⟨8,53,5,33,3⟩,
 ⟨5,33,9,59,4⟩,⟨9,59,2,13,4⟩,⟨2,13,9,58,4⟩,⟨9,58,5,32,4⟩,⟨5,32,3,19,4⟩,⟨3,19,4,25,5⟩,
 ⟨4,25,9,56,5⟩,⟨9,56,5,31,5⟩,⟨5,31,6,37,5⟩,⟨6,37,9,55,5⟩,⟨9,55,10,61,5⟩,⟨10,61,15,91,5⟩,
 ⟨15,91,1,6,5⟩,⟨1,6,10,59,4⟩,⟨10,59,9,53,4⟩,⟨9,53,6,35,4⟩,⟨6,35,11,64,4⟩,⟨11,64,5,29,4⟩,
 ⟨5,29,4,23,5⟩,⟨4,23,10,57,5⟩,⟨10,57,16,91,5⟩,⟨16,91,3,17,7⟩,⟨3,17,11,62,8⟩,⟨11,62,5,28,8⟩,
 ⟨5,28,11,61,7⟩,⟨11,61,2,11,7⟩,⟨2,11,11,60,7⟩,⟨11,60,7,38,7⟩,⟨7,38,5,27,8⟩,⟨5,27,11,59,4⟩,
 ⟨11,59,17,91,4⟩,⟨17,91,3,16,4⟩,⟨3,16,10,53,4⟩,⟨10,53,7,37,4⟩,⟨7,37,11,58,4⟩,⟨11,58,4,21,4⟩,
 ⟨4,21,5,26,5⟩,⟨5,26,11,57,4⟩,⟨11,57,6,31,4⟩,⟨6,31,7,36,4⟩,⟨7,36,11,56,4⟩,⟨11,56,12,61,4⟩,
 ⟨12,61,18,91,4⟩,⟨18,91,1,5,4⟩,⟨1,5,13,64,4⟩,⟨13,64,12,59,4⟩,⟨12,59,11,54,4⟩,⟨11,54,7,34,4⟩,
 ⟨7,34,6,29,4⟩,⟨6,29,11,53,5⟩,⟨11,53,5,24,5⟩,⟨5,24,19,91,5⟩,⟨19,91,13,62,7⟩,⟨13,62,4,19,7⟩,
 ⟨4,19,7,33,7⟩,⟨7,33,13,61,8⟩,⟨13,61,3,14,8⟩,⟨3,14,8,37,8⟩,⟨8,37,13,60,5⟩,⟨13,60,5,23,5⟩,
 ⟨5,23,12,55,6⟩,⟨12,55,7,32,6⟩,⟨7,32,20,91,6⟩,⟨20,91,13,59,8⟩,⟨13,59,2,9,8⟩,⟨2,9,13,58,4⟩,
 ⟨13,58,7,31,4⟩,⟨7,31,12,53,4⟩,⟨12,53,5,22,4⟩,⟨5,22,13,57,4⟩,⟨13,57,8,35,4⟩,⟨8,35,14,61,4⟩,
 ⟨14,61,3,13,4⟩,⟨3,13,13,56,4⟩,⟨13,56,7,30,4⟩,⟨7,30,15,64,3⟩,⟨15,64,4,17,3⟩,⟨4,17,13,55,4⟩,
 ⟨13,55,9,38,4⟩,⟨9,38,14,59,4⟩,⟨14,59,5,21,4⟩,⟨5,21,6,25,5⟩,⟨6,25,13,54,5⟩,⟨13,54,7,29,5⟩,
 ⟨7,29,22,91,6⟩,⟨22,91,15,62,7⟩,⟨15,62,8,33,7⟩,⟨8,33,9,37,8⟩,⟨9,37,13,53,5⟩,⟨13,53,14,57,5⟩,
 ⟨14,57,15,61,5⟩,⟨15,61,1,4,5⟩,⟨1,4,23,91,5⟩,⟨23,91,15,59,6⟩,⟨15,59,14,55,6⟩,⟨14,55,9,35,6⟩,
 ⟨9,35,8,31,7⟩,⟨8,31,15,58,7⟩,⟨15,58,7,27,7⟩,⟨7,27,6,23,4⟩,⟨6,23,16,61,4⟩,⟨16,61,5,19,4⟩,
 ⟨5,19,24,91,4⟩,⟨24,91,14,53,4⟩,⟨14,53,9,34,4⟩,⟨9,34,17,64,4⟩,⟨17,64,4,15,4⟩,⟨4,15,15,56,5⟩,
 ⟨15,56,7,26,5⟩,⟨7,26,10,37,5⟩,⟨10,37,16,59,4⟩,⟨16,59,3,11,4⟩,⟨3,11,17,62,4⟩,⟨17,62,25,91,4⟩,
 ⟨25,91,8,29,4⟩,⟨8,29,5,18,4⟩,⟨5,18,17,61,4⟩,⟨17,61,7,25,4⟩,⟨7,25,16,57,4⟩,⟨16,57,9,32,4⟩,
 ⟨9,32,15,53,4⟩,⟨15,53,17,60,4⟩,⟨17,60,2,7,4⟩,⟨2,7,17,59,7⟩,⟨17,59,11,38,7⟩,⟨11,38,9,31,7⟩,
 ⟨9,31,16,55,8⟩,⟨16,55,7,24,8⟩,⟨7,24,17,58,7⟩,⟨17,58,5,17,7⟩,⟨5,17,18,61,8⟩,⟨18,61,8,27,8⟩,
 ⟨8,27,27,91,5⟩,⟨27,91,19,64,5⟩,⟨19,64,11,37,5⟩,⟨11,37,17,57,5⟩,⟨17,57,3,10,5⟩,⟨3,10,16,53,4⟩,
 ⟨16,53,10,33,4⟩,⟨10,33,17,56,4⟩,⟨17,56,7,23,4⟩,⟨7,23,18,59,5⟩,⟨18,59,11,36,5⟩,⟨11,36,19,62,5⟩,
 ⟨19,62,4,13,5⟩,⟨4,13,17,55,4⟩,⟨17,55,9,29,4⟩,⟨9,29,19,61,4⟩,⟨19,61,5,16,4⟩,⟨5,16,11,35,4⟩,
 ⟨11,35,17,54,4⟩,⟨17,54,6,19,4⟩,⟨6,19,19,60,5⟩,⟨19,60,7,22,5⟩,⟨7,22,29,91,5⟩,⟨29,91,8,25,7⟩,
 ⟨8,25,17,53,7⟩,⟨17,53,9,28,7⟩,⟨9,28,19,59,6⟩,⟨19,59,10,31,6⟩,⟨10,31,11,34,7⟩,⟨11,34,12,37,6⟩,
 ⟨12,37,18,55,3⟩,⟨18,55,19,58,3⟩,⟨19,58,20,61,3⟩,⟨20,61,21,64,3⟩,⟨21,64,30,91,3⟩,⟨30,91,1,3,6⟩,
 ⟨1,3,21,62,3⟩,⟨21,62,20,59,3⟩,⟨20,59,19,56,3⟩,⟨19,56,18,53,3⟩,⟨18,53,31,91,3⟩,⟨31,91,13,38,4⟩,
 ⟨13,38,12,35,4⟩,⟨12,35,11,32,4⟩,⟨11,32,21,61,4⟩,⟨21,61,10,29,4⟩,⟨10,29,19,55,5⟩,⟨19,55,9,26,5⟩,
 ⟨9,26,8,23,5⟩,⟨8,23,7,20,5⟩,⟨7,20,20,57,4⟩,⟨20,57,13,37,4⟩,⟨13,37,32,91,5⟩,⟨32,91,19,54,5⟩,
 ⟨19,54,6,17,5⟩,⟨6,17,11,31,5⟩,⟨11,31,21,59,5⟩,⟨21,59,5,14,5⟩,⟨5,14,19,53,4⟩,⟨19,53,23,64,4⟩,
 ⟨23,64,9,25,4⟩,⟨9,25,22,61,4⟩,⟨22,61,13,36,4⟩,⟨13,36,21,58,4⟩,⟨21,58,33,91,4⟩,⟨33,91,4,11,7⟩,
 ⟨4,11,11,30,8⟩,⟨11,30,7,19,8⟩,⟨7,19,10,27,9⟩,⟨10,27,23,62,5⟩,⟨23,62,13,35,5⟩,⟨13,35,22,59,5⟩,
 ⟨22,59,34,91,5⟩,⟨34,91,3,8,5⟩,⟨3,8,23,61,3⟩,⟨23,61,20,53,3⟩,⟨20,53,14,37,3⟩,⟨14,37,11,29,4⟩,
 ⟨11,29,8,21,4⟩,⟨8,21,21,55,5⟩,⟨21,55,13,34,5⟩,⟨13,34,23,60,5⟩,⟨23,60,5,13,5⟩,⟨5,13,22,57,4⟩,
 ⟨22,57,12,31,4⟩,⟨12,31,7,18,4⟩,⟨7,18,23,59,4⟩,⟨23,59,25,64,4⟩,⟨25,64,9,23,4⟩,⟨9,23,11,28,4⟩,
 ⟨11,28,24,61,3⟩,⟨24,61,13,33,3⟩,⟨13,33,15,38,5⟩,⟨15,38,36,91,6⟩,⟨36,91,21,53,7⟩,⟨21,53,23,58,7⟩,
 ⟨23,58,2,5,7⟩,⟨2,5,25,62,7⟩,⟨25,62,23,57,7⟩,⟨23,57,15,37,7⟩,⟨15,37,13,32,6⟩,⟨13,32,37,91,6⟩,
 ⟨37,91,24,59,8⟩,⟨24,59,11,27,8⟩,⟨11,27,9,22,4⟩,⟨9,22,25,61,3⟩,⟨25,61,23,56,3⟩,⟨23,56,7,17,3⟩,
 ⟨7,17,12,29,4⟩,⟨12,29,22,53,5⟩,⟨22,53,5,12,5⟩,⟨5,12,38,91,4⟩,⟨38,91,23,55,4⟩,⟨23,55,13,31,4⟩,
 ⟨13,31,8,19,4⟩,⟨8,19,27,64,5⟩,⟨27,64,11,26,5⟩,⟨11,26,25,59,4⟩,⟨25,59,14,33,4⟩,⟨14,33,23,54,5⟩,
 ⟨23,54,26,61,5⟩,⟨26,61,3,7,5⟩,⟨3,7,25,58,7⟩,⟨25,58,16,37,7⟩,⟨16,37,13,30,5⟩,⟨13,30,23,53,4⟩,
 ⟨23,53,10,23,4⟩,⟨10,23,27,62,4⟩,⟨27,62,24,55,4⟩,⟨24,55,7,16,4⟩,⟨7,16,25,57,4⟩,⟨25,57,40,91,4⟩,
 ⟨40,91,11,25,7⟩,⟨11,25,26,59,7⟩,⟨26,59,15,34,7⟩,⟨15,34,27,61,7⟩,⟨27,61,4,9,7⟩,⟨4,9,25,56,4⟩,
 ⟨25,56,17,38,4⟩,⟨17,38,13,29,4⟩,⟨13,29,9,20,4⟩,⟨9,20,41,91,4⟩,⟨41,91,14,31,4⟩,⟨14,31,24,53,4⟩,
 ⟨24,53,29,64,4⟩,⟨29,64,5,11,4⟩,⟨5,11,26,57,5⟩,⟨26,57,16,35,5⟩,⟨16,35,27,59,5⟩,⟨27,59,11,24,5⟩,
 ⟨11,24,28,61,4⟩,⟨28,61,17,37,4⟩,⟨17,37,6,13,5⟩,⟨6,13,25,54,4⟩,⟨25,54,13,28,4⟩,⟨13,28,27,58,3⟩,
 ⟨27,58,7,15,3⟩,⟨7,15,29,62,3⟩,⟨29,62,15,32,3⟩,⟨15,32,8,17,3⟩,⟨8,17,25,53,4⟩,⟨25,53,17,36,4⟩,
 ⟨17,36,43,91,5⟩,⟨43,91,26,55,5⟩,⟨26,55,9,19,5⟩,⟨9,19,28,59,6⟩,⟨28,59,29,61,6⟩,⟨29,61,10,21,6⟩,
 ⟨10,21,11,23,7⟩,⟨11,23,12,25,8⟩,⟨12,25,13,27,9⟩,⟨13,27,27,56,4⟩,⟨27,56,14,29,4⟩,⟨14,29,29,60,4⟩,
 ⟨29,60,44,91,4⟩,⟨44,91,15,31,4⟩,⟨15,31,31,64,4⟩,⟨31,64,16,33,4⟩,⟨16,33,17,35,5⟩,⟨17,35,18,37,5⟩,
 ⟨18,37,26,53,5⟩,⟨26,53,27,55,5⟩,⟨27,55,28,57,5⟩,⟨28,57,29,59,5⟩,⟨29,59,30,61,5⟩,⟨30,61,45,91,5⟩,
 ⟨45,91,1,2,5⟩,⟨1,2,46,91,3⟩,⟨46,91,31,61,3⟩,⟨31,61,30,59,3⟩,⟨30,59,29,57,3⟩,⟨29,57,28,55,3⟩,
 ⟨28,55,27,53,3⟩,⟨27,53,19,37,3⟩,⟨19,37,18,35,4⟩,⟨18,35,17,33,4⟩,⟨17,33,33,64,4⟩,⟨33,64,16,31,4⟩,
 ⟨16,31,47,91,5⟩,⟨47,91,31,60,7⟩,⟨31,60,15,29,7⟩,⟨15,29,29,56,7⟩,⟨29,56,14,27,7⟩,⟨14,27,13,25,4⟩,
 ⟨13,25,12,23,4⟩,⟨12,23,11,21,4⟩,⟨11,21,32,61,4⟩,⟨32,61,31,59,4⟩,⟨31,59,10,19,4⟩,⟨10,19,29,55,4⟩,
 ⟨29,55,48,91,4⟩,⟨48,91,19,36,4⟩,⟨19,36,28,53,4⟩,⟨28,53,9,17,4⟩,⟨9,17,17,32,4⟩,⟨17,32,33,62,4⟩,
 ⟨33,62,8,15,4⟩,⟨8,15,31,58,5⟩,⟨31,58,15,28,5⟩,⟨15,28,29,54,5⟩,⟨29,54,7,13,5⟩,⟨7,13,20,37,8⟩,
 ⟨20,37,33,61,5⟩,⟨33,61,13,24,5⟩,⟨13,24,32,59,5⟩,⟨32,59,19,35,5⟩,⟨19,35,31,57,4⟩,⟨31,57,6,11,4⟩,
 ⟨6,11,35,64,4⟩,⟨35,64,29,53,4⟩,⟨29,53,17,31,4⟩,⟨17,31,50,91,5⟩,⟨50,91,11,20,7⟩,⟨11,20,16,29,7⟩,
 ⟨16,29,21,38,8⟩,⟨21,38,31,56,8⟩,⟨31,56,5,9,8⟩,⟨5,9,34,61,4⟩,⟨34,61,19,34,4⟩,⟨19,34,33,59,4⟩,
 ⟨33,59,14,25,4⟩,⟨14,25,51,91,4⟩,⟨51,91,32,57,4⟩,⟨32,57,9,16,4⟩,⟨9,16,31,55,4⟩,⟨31,55,35,62,4⟩,
 ⟨35,62,13,23,4⟩,⟨13,23,30,53,4⟩,⟨30,53,17,30,4⟩,⟨17,30,21,37,4⟩,⟨21,37,33,58,4⟩,⟨33,58,4,7,4⟩,
 ⟨4,7,35,61,4⟩,⟨35,61,31,54,4⟩,⟨31,54,19,33,4⟩,⟨19,33,34,59,5⟩,⟨34,59,15,26,5⟩,⟨15,26,37,64,4⟩,
 ⟨37,64,11,19,4⟩,⟨11,19,18,31,4⟩,⟨18,31,32,55,5⟩,⟨32,55,53,91,5⟩,⟨53,91,7,12,8⟩,⟨7,12,31,53,7⟩,
 ⟨31,53,17,29,7⟩,⟨17,29,10,17,8⟩,⟨10,17,33,56,8⟩,⟨33,56,36,61,8⟩,⟨36,61,13,22,8⟩,⟨13,22,16,27,8⟩,
 ⟨16,27,35,59,4⟩,⟨35,59,54,91,4⟩,⟨54,91,19,32,4⟩,⟨19,32,22,37,4⟩,⟨22,37,34,57,4⟩,⟨34,57,37,62,4⟩,
 ⟨37,62,3,5,4⟩,⟨3,5,35,58,4⟩,⟨35,58,32,53,4⟩,⟨32,53,55,91,4⟩,⟨55,91,23,38,4⟩,⟨23,38,20,33,4⟩,
 ⟨20,33,37,61,5⟩,⟨37,61,17,28,5⟩,⟨17,28,14,23,4⟩,⟨14,23,39,64,4⟩,⟨39,64,36,59,4⟩,⟨36,59,11,18,4⟩,
 ⟨11,18,19,31,4⟩,⟨19,31,35,57,5⟩,⟨35,57,8,13,5⟩,⟨8,13,37,60,7⟩,⟨37,60,21,34,7⟩,⟨21,34,34,55,7⟩,
 ⟨34,55,13,21,7⟩,⟨13,21,18,29,8⟩,⟨18,29,23,37,8⟩,⟨23,37,33,53,5⟩,⟨33,53,38,61,5⟩,⟨38,61,5,8,5⟩,
 ⟨5,8,57,91,5⟩,⟨57,91,37,59,7⟩,⟨37,59,22,35,7⟩,⟨22,35,39,62,7⟩,⟨39,62,17,27,7⟩,⟨17,27,12,19,4⟩,
 ⟨12,19,19,30,4⟩,⟨19,30,7,11,4⟩,⟨7,11,58,91,4⟩,⟨58,91,37,58,4⟩,⟨37,58,23,36,4⟩,⟨23,36,39,61,4⟩,
 ⟨39,61,16,25,4⟩,⟨16,25,41,64,4⟩,⟨41,64,34,53,4⟩,⟨34,53,9,14,4⟩,⟨9,14,38,59,3⟩,⟨38,59,20,31,3⟩,
 ⟨20,31,11,17,4⟩,⟨11,17,35,54,5⟩,⟨35,54,59,91,5⟩,⟨59,91,24,37,7⟩,⟨24,37,37,57,5⟩,⟨37,57,13,20,5⟩,
 ⟨13,20,15,23,5⟩,⟨15,23,17,26,6⟩,⟨17,26,36,55,5⟩,⟨36,55,19,29,5⟩,⟨19,29,40,61,5⟩,⟨40,61,21,32,5⟩,
 ⟨21,32,23,35,5⟩,⟨23,35,25,38,6⟩,⟨25,38,60,91,6⟩,⟨60,91,35,53,6⟩,⟨35,53,37,56,6⟩,⟨37,56,39,59,6⟩,
 ⟨39,59,41,62,6⟩,⟨41,62,2,3,6⟩,⟨2,3,61,91,3⟩,⟨61,91,43,64,3⟩,⟨43,64,41,61,3⟩,⟨41,61,39,58,3⟩,
 ⟨39,58,37,55,3⟩,⟨37,55,25,37,3⟩,⟨25,37,23,34,3⟩,⟨23,34,21,31,3⟩,⟨21,31,40,59,4⟩,⟨40,59,19,28,4⟩,
 ⟨19,28,36,53,4⟩,⟨36,53,17,25,4⟩,⟨17,25,62,91,5⟩,⟨62,91,15,22,5⟩,⟨15,22,41,60,4⟩,⟨41,60,13,19,4⟩,
 ⟨13,19,37,54,4⟩,⟨37,54,24,35,4⟩,⟨24,35,11,16,4⟩,⟨11,16,42,61,4⟩,⟨42,61,20,29,4⟩,⟨20,29,38,55,5⟩,
 ⟨38,55,9,13,5⟩,⟨9,13,43,62,7⟩,⟨43,62,25,36,7⟩,⟨25,36,41,59,7⟩,⟨41,59,16,23,7⟩,⟨16,23,39,56,7⟩,
 ⟨39,56,23,33,7⟩,⟨23,33,37,53,8⟩,⟨37,53,7,10,8⟩,⟨7,10,40,57,7⟩,⟨40,57,26,37,7⟩,⟨26,37,45,64,5⟩,
 ⟨45,64,64,91,5⟩,⟨64,91,19,27,8⟩,⟨19,27,43,61,4⟩,⟨43,61,12,17,4⟩,⟨12,17,41,58,5⟩,⟨41,58,17,24,5⟩,
 ⟨17,24,39,55,4⟩,⟨39,55,22,31,4⟩,⟨22,31,27,38,4⟩,⟨27,38,42,59,4⟩,⟨42,59,5,7,4⟩,⟨5,7,43,60,4⟩,
 ⟨43,60,38,53,4⟩,⟨38,53,23,32,4⟩,⟨23,32,41,57,4⟩,⟨41,57,18,25,4⟩,⟨18,25,44,61,4⟩,⟨44,61,13,18,4⟩,
 ⟨13,18,21,29,4⟩,⟨21,29,66,91,5⟩,⟨66,91,45,62,7⟩,⟨45,62,8,11,7⟩,⟨8,11,43,59,7⟩,⟨43,59,27,37,7⟩,
 ⟨27,37,19,26,6⟩,⟨19,26,41,56,5⟩,⟨41,56,11,15,5⟩,⟨11,15,47,64,5⟩,⟨47,64,25,34,5⟩,⟨25,34,39,53,5⟩,
 ⟨39,53,67,91,5⟩,⟨67,91,14,19,7⟩,⟨14,19,45,61,8⟩,⟨45,61,17,23,8⟩,⟨17,23,20,27,9⟩,⟨20,27,43,58,4⟩,
 ⟨43,58,23,31,4⟩,⟨23,31,26,35,5⟩,⟨26,35,41,55,5⟩,⟨41,55,44,59,5⟩,⟨44,59,68,91,5⟩,⟨68,91,3,4,5⟩,
 ⟨3,4,46,61,2⟩,⟨46,61,43,57,2⟩,⟨43,57,40,53,2⟩,⟨40,53,28,37,2⟩,⟨28,37,25,33,3⟩,⟨25,33,47,62,4⟩,
 ⟨47,62,69,91,4⟩,⟨69,91,22,29,5⟩,⟨22,29,41,54,5⟩,⟨41,54,19,25,5⟩,⟨19,25,16,21,5⟩,⟨16,21,45,59,5⟩,
 ⟨45,59,29,38,5⟩,⟨29,38,42,55,5⟩,⟨42,55,13,17,5⟩,⟨13,17,49,64,6⟩,⟨49,64,23,30,6⟩,⟨23,30,43,56,6⟩,
 ⟨43,56,10,13,6⟩,⟨10,13,47,61,8⟩,⟨47,61,27,35,8⟩,⟨27,35,44,57,7⟩,⟨44,57,17,22,7⟩,⟨17,22,41,53,7⟩,
 ⟨41,53,24,31,7⟩,⟨24,31,45,58,7⟩,⟨45,58,7,9,7⟩,⟨7,9,46,59,4⟩,⟨46,59,71,91,4⟩,⟨71,91,25,32,4⟩,
 ⟨25,32,43,55,4⟩,⟨43,55,18,23,4⟩,⟨18,23,47,60,4⟩,⟨47,60,29,37,4⟩,⟨29,37,11,14,4⟩,⟨11,14,48,61,3⟩,
 ⟨48,61,26,33,3⟩,⟨26,33,15,19,4⟩,⟨15,19,49,62,5⟩,⟨49,62,72,91,5⟩,⟨72,91,19,24,5⟩,⟨19,24,42,53,4⟩,
 ⟨42,53,23,29,4⟩,⟨23,29,27,34,4⟩,⟨27,34,43,54,4⟩,⟨43,54,47,59,4⟩,⟨47,59,51,64,4⟩,⟨51,64,4,5,4⟩,
 ⟨4,5,73,91,6⟩,⟨73,91,49,61,7⟩,⟨49,61,45,56,7⟩,⟨45,56,29,36,7⟩,⟨29,36,25,31,7⟩,⟨25,31,46,57,8⟩,
 ⟨46,57,21,26,8⟩,⟨21,26,17,21,8⟩,⟨17,21,47,58,8⟩,⟨47,58,30,37,8⟩,⟨30,37,43,53,6⟩,⟨43,53,13,16,6⟩,
 ⟨13,16,74,91,6⟩,⟨74,91,48,59,8⟩,⟨48,59,22,27,8⟩,⟨22,27,31,38,4⟩,⟨31,38,49,60,4⟩,⟨49,60,9,11,4⟩,
 ⟨9,11,50,61,4⟩,⟨50,61,23,28,4⟩,⟨23,28,51,62,3⟩,⟨51,62,14,17,3⟩,⟨14,17,75,91,5⟩,⟨75,91,47,57,5⟩,
 ⟨47,57,19,23,5⟩,⟨19,23,24,29,5⟩,⟨24,29,53,64,5⟩,⟨53,64,29,35,5⟩,⟨29,35,44,53,5⟩,⟨44,53,49,59,5⟩,
 ⟨49,59,5,6,5⟩,⟨5,6,76,91,5⟩,⟨76,91,51,61,6⟩,⟨51,61,46,55,6⟩,⟨46,55,31,37,6⟩,⟨31,37,26,31,5⟩,
 ⟨26,31,47,56,5⟩,⟨47,56,21,25,5⟩,⟨21,25,16,19,5⟩,⟨16,19,27,32,6⟩,⟨27,32,49,58,6⟩,⟨49,58,11,13,6⟩,
 ⟨11,13,50,59,8⟩,⟨50,59,28,33,8⟩,⟨28,33,45,53,8⟩,⟨45,53,17,20,8⟩,⟨17,20,23,27,8⟩,⟨23,27,52,61,3⟩,
 ⟨52,61,29,34,3⟩,⟨29,34,47,55,3⟩,⟨47,55,53,62,3⟩,⟨53,62,6,7,3⟩,⟨6,7,55,64,3⟩,⟨55,64,49,57,3⟩,
 ⟨49,57,31,36,3⟩,⟨31,36,25,29,4⟩,⟨25,29,19,22,5⟩,⟨19,22,51,59,4⟩,⟨51,59,32,37,4⟩,⟨32,37,13,15,4⟩,
 ⟨13,15,46,53,4⟩,⟨46,53,79,91,4⟩,⟨79,91,33,38,4⟩,⟨33,38,53,61,4⟩,⟨53,61,20,23,4⟩,⟨20,23,47,54,4⟩,
 ⟨47,54,27,31,4⟩,⟨27,31,48,55,5⟩,⟨48,55,7,8,5⟩,⟨7,8,50,57,4⟩,⟨50,57,29,33,4⟩,⟨29,33,80,91,6⟩,
 ⟨80,91,51,58,8⟩,⟨51,58,22,25,8⟩,⟨22,25,52,59,8⟩,⟨52,59,15,17,8⟩,⟨15,17,53,60,9⟩,⟨53,60,23,26,9⟩,
 ⟨23,26,54,61,8⟩,⟨54,61,31,35,8⟩,⟨31,35,47,53,7⟩,⟨47,53,55,62,7⟩,⟨55,62,8,9,7⟩,⟨8,9,81,91,4⟩,
 ⟨81,91,57,64,4⟩,⟨57,64,49,55,4⟩,⟨49,55,33,37,4⟩,⟨33,37,25,28,4⟩,⟨25,28,17,19,4⟩,⟨17,19,26,29,4⟩,
 ⟨26,29,53,59,5⟩,⟨53,59,9,10,5⟩,⟨9,10,82,91,4⟩,⟨82,91,55,61,4⟩,⟨55,61,28,31,4⟩,⟨28,31,19,21,5⟩,
 ⟨19,21,48,53,5⟩,⟨48,53,29,32,5⟩,⟨29,32,49,54,5⟩,⟨49,54,10,11,5⟩,⟨10,11,51,56,5⟩,⟨51,56,31,34,5⟩,
 ⟨31,34,83,91,6⟩,⟨83,91,52,57,8⟩,⟨52,57,21,23,8⟩,⟨21,23,53,58,8⟩,⟨53,58,32,35,8⟩,⟨32,35,54,59,8⟩,
 ⟨54,59,11,12,8⟩,⟨11,12,56,61,7⟩,⟨56,61,34,37,7⟩,⟨34,37,57,62,5⟩,⟨57,62,23,25,5⟩,⟨23,25,35,38,6⟩,
 ⟨35,38,59,64,6⟩,⟨59,64,12,13,6⟩,⟨12,13,49,53,8⟩,⟨49,53,25,27,8⟩,⟨25,27,51,55,3⟩,⟨51,55,13,14,3⟩,
 ⟨13,14,53,57,2⟩,⟨53,57,27,29,2⟩,⟨27,29,55,59,2⟩,⟨55,59,14,15,2⟩,⟨14,15,85,91,3⟩,⟨85,91,57,61,4⟩,
 ⟨57,61,29,31,4⟩,⟨29,31,15,16,4⟩,⟨15,16,31,33,4⟩,⟨31,33,16,17,6⟩,⟨16,17,33,35,6⟩,⟨33,35,50,53,5⟩,
 ⟨50,53,17,18,5⟩,⟨17,18,86,91,5⟩,⟨86,91,52,55,5⟩,⟨52,55,35,37,5⟩,⟨35,37,53,56,2⟩,⟨53,56,18,19,2⟩,
 ⟨18,19,55,58,3⟩,⟨55,58,56,59,3⟩,⟨56,59,19,20,3⟩,⟨19,20,58,61,3⟩,⟨58,61,59,62,3⟩,⟨59,62,20,21,3⟩,
 ⟨20,21,61,64,4⟩,⟨61,64,21,22,4⟩,⟨21,22,87,91,4⟩,⟨87,91,22,23,7⟩,⟨22,23,23,24,8⟩,⟨23,24,24,25,8⟩,
 ⟨24,25,25,26,9⟩,⟨25,26,51,53,8⟩,⟨51,53,26,27,8⟩,⟨26,27,53,55,3⟩,⟨53,55,27,28,3⟩,⟨27,28,55,57,2⟩,
 ⟨55,57,28,29,2⟩,⟨28,29,57,59,2⟩,⟨57,59,29,30,2⟩,⟨29,30,88,91,2⟩,⟨88,91,59,61,3⟩,⟨59,61,30,31,3⟩,
 ⟨30,31,31,32,3⟩,⟨31,32,32,33,3⟩,⟨32,33,33,34,5⟩,⟨33,34,34,35,4⟩,⟨34,35,35,36,3⟩,⟨35,36,36,37,3⟩,
 ⟨90,91,1,1,3⟩
]
lemma z103 (p1 q1 p2 q2 m:ℕ) (l:List ℕ) :
  (z102 p1 q1 p2 q2 m l).Perm (m :: l):=by
 induction l with
 | nil=>exact List.Perm.refl _
 | cons h t ih =>
  unfold z102
  split_ifs
  ·
   exact List.Perm.refl _
  ·
   exact (ih.cons h).trans (List.Perm.swap m h t)
lemma z259 (p1 q1 p2 q2:ℕ) (l:List ℕ) :
  (z258 p1 q1 p2 q2 l).Perm l:=by
 induction l with
 | nil=>exact List.Perm.refl _
 | cons h t ih =>
  exact (z103 p1 q1 p2 q2 h _).trans (ih.cons h)
lemma z82 {p1 q1 p2 q2 m:ℕ} {x:ℝ}
  (hq1:0< q1) (hq2:0< q2) (hm:0< m)
  (hlo:(p1:ℝ)/q1< x) (hhi:x< (p2:ℝ)/q2)
  (hbnd:m*p2 ≤ ((m*p1)/q1+1)*q2) :
  ⌊(m:ℝ)*x⌋=(((m*p1)/q1:ℕ):ℤ):=by
 rw [Int.floor_eq_iff]
 have hq1r:(0:ℝ)< q1:=Nat.cast_pos.mpr hq1
 have hq2r:(0:ℝ)< q2:=Nat.cast_pos.mpr hq2
 have hmr:(0:ℝ)< m:=Nat.cast_pos.mpr hm
 constructor
 ·
  have h1:((m*p1)/q1:ℕ)*q1 ≤ m*p1:=Nat.div_mul_le_self (m*p1) q1
  have h1r:(((m*p1)/q1:ℕ):ℝ)*q1 ≤ (m:ℝ)*p1:=by exact_mod_cast h1
  have h2:(((m*p1)/q1:ℕ):ℝ) ≤ (m:ℝ)*((p1:ℝ)/q1):=by
   rw [← mul_div_assoc,le_div_iff₀ hq1r];exact h1r
  have h3:(m:ℝ)*((p1:ℝ)/q1)< (m:ℝ)*x:=mul_lt_mul_of_pos_left hlo hmr
  exact_mod_cast (h2.trans h3.le)
 ·
  have h1r:(m:ℝ)*p2 ≤ ((((m*p1)/q1:ℕ):ℝ)+1)*q2:=by exact_mod_cast hbnd
  have h2:(m:ℝ)*((p2:ℝ)/q2) ≤ (((m*p1)/q1:ℕ):ℝ)+1:=by
   rw [← mul_div_assoc,div_le_iff₀ hq2r];exact h1r
  have h3:(m:ℝ)*x< (m:ℝ)*((p2:ℝ)/q2):=mul_lt_mul_of_pos_left hhi hmr
  exact_mod_cast (h3.trans_le h2)
lemma z86 {p1 q1 p2 q2 m1 m2:ℕ} {x:ℝ}
  (hq1:0< q1) (hq2:0< q2)
  (hlo:(p1:ℝ)/q1< x) (hhi:x< (p2:ℝ)/q2)
  (hfl1:⌊(m1:ℝ)*x⌋=(((m1*p1)/q1:ℕ):ℤ))
  (hfl2:⌊(m2:ℝ)*x⌋=(((m2*p1)/q1:ℕ):ℤ))
  (hord:z161 p1 q1 p2 q2 m1 m2=true) :
  Int.fract ((m1:ℝ)*x)< Int.fract ((m2:ℝ)*x):=by
 unfold z161 at hord
 simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.blt_eq] at hord
 rcases hord with ⟨⟨ha_nat,hb_nat⟩,hab⟩
 set c1:ℕ:=(m1*p1)/q1
 set c2:ℕ:=(m2*p1)/q1
 have hq1r:(0:ℝ)< q1:=Nat.cast_pos.mpr hq1
 have hq2r:(0:ℝ)< q2:=Nat.cast_pos.mpr hq2
 have ha':(m1:ℝ)*((p1:ℝ)/q1)-(c1:ℝ) ≤ (m2:ℝ)*((p1:ℝ)/q1)-(c2:ℝ):=by
  have h:(m1:ℝ)*p1+(c2:ℝ)*q1 ≤ (m2:ℝ)*p1+(c1:ℝ)*q1:=by exact_mod_cast ha_nat
  have hsub:(m1:ℝ)*p1-(c1:ℝ)*q1 ≤ (m2:ℝ)*p1-(c2:ℝ)*q1:=by linarith
  have:=div_le_div_of_nonneg_right hsub hq1r.le
  simpa [sub_div,mul_div_assoc,mul_div_cancel_right₀ _ hq1r.ne'] using this
 have hb':(m1:ℝ)*((p2:ℝ)/q2)-(c1:ℝ) ≤ (m2:ℝ)*((p2:ℝ)/q2)-(c2:ℝ):=by
  have h:(m1:ℝ)*p2+(c2:ℝ)*q2 ≤ (m2:ℝ)*p2+(c1:ℝ)*q2:=by exact_mod_cast hb_nat
  have hsub:(m1:ℝ)*p2-(c1:ℝ)*q2 ≤ (m2:ℝ)*p2-(c2:ℝ)*q2:=by linarith
  have:=div_le_div_of_nonneg_right hsub hq2r.le
  simpa [sub_div,mul_div_assoc,mul_div_cancel_right₀ _ hq2r.ne'] using this
 have hstrict:((m1:ℝ)*((p1:ℝ)/q1)-(c1:ℝ)< (m2:ℝ)*((p1:ℝ)/q1)-(c2:ℝ)) ∨
     ((m1:ℝ)*((p2:ℝ)/q2)-(c1:ℝ)< (m2:ℝ)*((p2:ℝ)/q2)-(c2:ℝ)):=by
  rcases hab with hlt | hlt
  ·
   left
   have h:(m1:ℝ)*p1+(c2:ℝ)*q1< (m2:ℝ)*p1+(c1:ℝ)*q1:=by exact_mod_cast hlt
   have hsub:(m1:ℝ)*p1-(c1:ℝ)*q1< (m2:ℝ)*p1-(c2:ℝ)*q1:=by linarith
   have:=div_lt_div_of_pos_right hsub hq1r
   simpa [sub_div,mul_div_assoc,mul_div_cancel_right₀ _ hq1r.ne'] using this
  ·
   right
   have h:(m1:ℝ)*p2+(c2:ℝ)*q2< (m2:ℝ)*p2+(c1:ℝ)*q2:=by exact_mod_cast hlt
   have hsub:(m1:ℝ)*p2-(c1:ℝ)*q2< (m2:ℝ)*p2-(c2:ℝ)*q2:=by linarith
   have:=div_lt_div_of_pos_right hsub hq2r
   simpa [sub_div,mul_div_assoc,mul_div_cancel_right₀ _ hq2r.ne'] using this
 rw [Int.fract,Int.fract,hfl1,hfl2]
 simp only [Int.cast_natCast]
 set a:=(p1:ℝ)/q1
 set b:=(p2:ℝ)/q2
 set d:=b-a
 have hd:0< d:=sub_pos.mpr (hlo.trans hhi)
 set t:=(x-a)/d
 have ht0:0< t:=div_pos (sub_pos.mpr hlo) hd
 have ht1:t< 1:=(div_lt_one hd).mpr (by linarith)
 have hx_eq:x=(1-t)*a+t*b:=by
  have htd:t*d=x-a:=div_mul_cancel₀ (x-a) hd.ne'
  have:d=b-a:=rfl
  nlinarith
 have hlin:((m2:ℝ)*x-(c2:ℝ))-((m1:ℝ)*x-(c1:ℝ)) =
   (1-t)*(((m2:ℝ)*a-(c2:ℝ))-((m1:ℝ)*a-(c1:ℝ))) +
   t*(((m2:ℝ)*b-(c2:ℝ))-((m1:ℝ)*b-(c1:ℝ))):=by
  rw [hx_eq];ring
 have hpos:0< ((m2:ℝ)*x-(c2:ℝ))-((m1:ℝ)*x-(c1:ℝ)):=by
  rw [hlin]
  rcases hstrict with hlt | hlt
  ·
   have h1:0< (1-t)*(((m2:ℝ)*a-(c2:ℝ))-((m1:ℝ)*a-(c1:ℝ))):=
    mul_pos (by linarith) (by linarith)
   have h2:0 ≤ t*(((m2:ℝ)*b-(c2:ℝ))-((m1:ℝ)*b-(c1:ℝ))):=
    mul_nonneg ht0.le (by linarith)
   linarith
  ·
   have h1:0 ≤ (1-t)*(((m2:ℝ)*a-(c2:ℝ))-((m1:ℝ)*a-(c1:ℝ))):=
    mul_nonneg (by linarith) (by linarith)
   have h2:0< t*(((m2:ℝ)*b-(c2:ℝ))-((m1:ℝ)*b-(c1:ℝ))):=
    mul_pos ht0 (by linarith)
   linarith
 linarith
lemma z162 {p1 q1 p2 q2:ℕ} {x:ℝ}
  (hq1:0< q1) (hq2:0< q2)
  (hlo:(p1:ℝ)/q1< x) (hhi:x< (p2:ℝ)/q2) :
  ∀ (l:List ℕ),
   (∀ m∈l,⌊(m:ℝ)*x⌋=(((m*p1)/q1:ℕ):ℤ)) →
   z38 p1 q1 p2 q2 l=true →
   l.Pairwise (fun (m1 m2:ℕ)=>Int.fract ((m1:ℝ)*x)< Int.fract ((m2:ℝ)*x))
 | [],_,_=>List.Pairwise.nil
 | [_],_,_=>by simp
 | m1 :: m2 :: t,hfl,hchk=>by
  unfold z38 at hchk
  simp only [Bool.and_eq_true] at hchk
  have hlt:=z86 hq1 hq2 hlo hhi
   (hfl m1 (by simp)) (hfl m2 (by simp)) hchk.1
  have hrest:=z162 hq1 hq2 hlo hhi (m2 :: t)
   (fun m hm=>hfl m (by simp [hm])) hchk.2
  rw [List.pairwise_cons] at hrest ⊢
  refine ⟨fun k hk=>?_,List.pairwise_cons.mpr hrest⟩
  rcases List.mem_cons.mp hk with rfl | hkt
  ·
   exact hlt
  ·
   exact hlt.trans (hrest.1 k hkt)
lemma z44 {x y:ℝ} {v:ℕ} :
  ∀ (l:List ℕ) (pos neg accL:ℕ),
   accL=(l.map wtL).sum →
   l.Pairwise (fun (m1 m2:ℕ)=>Int.fract ((m1:ℝ)*x)< Int.fract ((m2:ℝ)*x)) →
   z43 v pos neg accL l=true →
   (v:ℤ) ≤ ((pos:ℤ)-(neg:ℤ))+(l.map fun (m:ℕ) =>
    (if y< Int.fract ((m:ℝ)*x) then (wtL m:ℤ) else 0) +
    (if Int.fract ((m:ℝ)*x)< y then wtR m else 0)).sum
 | [],pos,neg,accL,hacc,_,hchk=>by
  simp only [List.map_nil,List.sum_nil] at hacc ⊢
  subst hacc
  unfold z43 at hchk
  simp only [Nat.ble_eq,add_zero] at hchk
  omega
 | m :: t,pos,neg,accL,hacc,hpw,hchk=>by
  simp only [List.map_cons,List.sum_cons] at hacc
  unfold z43 at hchk
  simp only [Bool.and_eq_true,Nat.ble_eq] at hchk
  rcases hchk with ⟨⟨h1,h2⟩,h3⟩
  have hpw':=List.pairwise_cons.mp hpw
  have hacc_t:accL-wtL m=(t.map wtL).sum:=by omega
  rcases lt_trichotomy y (Int.fract ((m:ℝ)*x)) with hlt | heq | hgt_y
  ·
   have hmap:((m :: t).map fun (k:ℕ) =>
     (if y< Int.fract ((k:ℝ)*x) then (wtL k:ℤ) else 0) +
     (if Int.fract ((k:ℝ)*x)< y then wtR k else 0)).sum =
     (((m :: t).map wtL).sum:ℕ):=by
    rw [Nat.cast_list_sum,List.map_map]
    congr 1
    refine List.map_congr_left fun k hk=>?_
    have hk_lt:y< Int.fract ((k:ℝ)*x):=by
     rcases List.mem_cons.mp hk with rfl | hkt
     ·
      exact hlt
     ·
      exact hlt.trans (hpw'.1 k hkt)
    simp [if_pos hk_lt,if_neg (not_lt.mpr hk_lt.le)]
   rw [hmap]
   simp only [List.map_cons,List.sum_cons]
   omega
  ·
   have hmap:((m :: t).map fun (k:ℕ) =>
     (if y< Int.fract ((k:ℝ)*x) then (wtL k:ℤ) else 0) +
     (if Int.fract ((k:ℝ)*x)< y then wtR k else 0)).sum =
     ((t.map wtL).sum:ℕ):=by
    rw [List.map_cons,List.sum_cons,heq,if_neg (lt_irrefl _),if_neg (lt_irrefl _), add_zero,zero_add,Nat.cast_list_sum,List.map_map]
    congr 1
    refine List.map_congr_left fun k hk=>?_
    have hk_lt:Int.fract ((m:ℝ)*x)< Int.fract ((k:ℝ)*x):=hpw'.1 k hk
    simp [if_pos hk_lt,if_neg (not_lt.mpr hk_lt.le)]
   rw [hmap]
   omega
  ·
   have ih:=z44 t (pos+z283 m) (neg+z282 m) (accL-wtL m)
    hacc_t hpw'.2 h3 (y:=y)
   rw [List.map_cons,List.sum_cons,if_neg (not_lt.mpr hgt_y.le),if_pos hgt_y,zero_add]
   unfold wtR at *
   push_cast at ih ⊢
   linarith
lemma z42 {e:CertEntry} (hchk:z40 e=true)
  {x y:ℝ} (hlo:(e.p1:ℝ)/e.q1< x) (hhi:x< (e.p2:ℝ)/e.q2)
  (hy0:0 ≤ y) (hy1:y< 1) :
  (e.v:ℤ) ≤ phi0 x y:=by
 dsimp only [z40] at hchk
 have h1:=Bool.and_eq_true _ _ |>.mp hchk
 have h2:=Bool.and_eq_true _ _ |>.mp h1.1
 have h3:=Bool.and_eq_true _ _ |>.mp h2.1
 have h4:=Bool.and_eq_true _ _ |>.mp h3.1
 have h5:=Bool.and_eq_true _ _ |>.mp h4.1
 have h6:=Bool.and_eq_true _ _ |>.mp h5.1
 have hcs:=Bool.and_eq_true _ _ |>.mp h1.2
 have hq1:0< e.q1:=Nat.blt_eq.mp h6.1
 have hq2:0< e.q2:=Nat.blt_eq.mp h6.2
 have hfl_all:∀ m∈z81,m*e.p2 ≤ ((m*e.p1)/e.q1+1)*e.q2:=fun m hm =>
  Nat.ble_eq.mp (List.all_eq_true.mp h2.2 m hm)
 have hchain:=hcs.1
 have hsweep:=hcs.2
 have hfl:∀ m∈z81,⌊(m:ℝ)*x⌋=(((m*e.p1)/e.q1:ℕ):ℤ):=by
  intro m hm
  have hm_pos:0< m:=(show ∀ k,k∈z81→ 0< k by decide) m hm
  exact z82 hq1 hq2 hm_pos hlo hhi (hfl_all m hm)
 have hperm:=z259 e.p1 e.q1 e.p2 e.q2 all23
 have hsub:∀ m∈z258 e.p1 e.q1 e.p2 e.q2 all23,m∈z81:=
  fun m hm=>(show ∀ k,k∈all23→ k∈z81 by decide) m (hperm.subset hm)
 have hpw:=z162 hq1 hq2 hlo hhi _ (fun m hm=>hfl m (hsub m hm)) hchain
 have hsumL:(13:ℕ)=((z258 e.p1 e.q1 e.p2 e.q2 all23).map wtL).sum:=by
  rw [(hperm.map wtL).sum_eq]
  decide
 have hsw:=z44 (y:=y) _ _ _ 13 hsumL hpw hsweep
 have hW:phiW x y=((z258 e.p1 e.q1 e.p2 e.q2 all23).map fun (m:ℕ) =>
   (if y< Int.fract ((m:ℝ)*x) then (wtL m:ℤ) else 0) +
   (if Int.fract ((m:ℝ)*x)< y then wtR m else 0)).sum:=
  (hperm.symm.map _).sum_eq
 have hC:phiC x =
   ((3*((91*e.p1)/e.q1) +
    (((33*e.p1)/e.q1)+((29*e.p1)/e.q1))+(((31*e.p1)/e.q1)+((30*e.p1)/e.q1)) +
    (((29*e.p1)/e.q1)+((31*e.p1)/e.q1))+(((27*e.p1)/e.q1)+((32*e.p1)/e.q1)) +
    (((25*e.p1)/e.q1)+((33*e.p1)/e.q1))+(((23*e.p1)/e.q1)+((34*e.p1)/e.q1)) +
    (((21*e.p1)/e.q1)+((35*e.p1)/e.q1))+(((19*e.p1)/e.q1)+((36*e.p1)/e.q1)) +
    (((17*e.p1)/e.q1)+((37*e.p1)/e.q1))+(((15*e.p1)/e.q1)+((38*e.p1)/e.q1)):ℕ):ℤ) -
   ((3*((27*e.p1)/e.q1)+3*((64*e.p1)/e.q1) +
    (((62*e.p1)/e.q1)+((61*e.p1)/e.q1)+((60*e.p1)/e.q1)+((59*e.p1)/e.q1) +
     ((58*e.p1)/e.q1)+((57*e.p1)/e.q1)+((56*e.p1)/e.q1)+((55*e.p1)/e.q1) +
     ((54*e.p1)/e.q1)+((53*e.p1)/e.q1)):ℕ):ℤ):=by
  unfold phiC
  rw [Finset.sum_Icc_succ_top (by omega:1 ≤ 10),Finset.sum_Icc_succ_top (by omega:1 ≤ 9),
   Finset.sum_Icc_succ_top (by omega:1 ≤ 8),Finset.sum_Icc_succ_top (by omega:1 ≤ 7),
   Finset.sum_Icc_succ_top (by omega:1 ≤ 6),Finset.sum_Icc_succ_top (by omega:1 ≤ 5),
   Finset.sum_Icc_succ_top (by omega:1 ≤ 4),Finset.sum_Icc_succ_top (by omega:1 ≤ 3),
   Finset.sum_Icc_succ_top (by omega:1 ≤ 2),Finset.Icc_self,Finset.sum_singleton]
  norm_num
  have hfl':∀ m:ℕ,m∈z81→ ⌊(m:ℝ)*x⌋=(((m*e.p1)/e.q1:ℕ):ℤ):=hfl
  have h91:=hfl' 91 (by unfold z81;decide)
  have h27:=hfl' 27 (by unfold z81;decide)
  have h64:=hfl' 64 (by unfold z81;decide)
  have h33:=hfl' 33 (by unfold z81;decide)
  have h29:=hfl' 29 (by unfold z81;decide)
  have h62:=hfl' 62 (by unfold z81;decide)
  have h31:=hfl' 31 (by unfold z81;decide)
  have h30:=hfl' 30 (by unfold z81;decide)
  have h61:=hfl' 61 (by unfold z81;decide)
  have h60:=hfl' 60 (by unfold z81;decide)
  have h32:=hfl' 32 (by unfold z81;decide)
  have h59:=hfl' 59 (by unfold z81;decide)
  have h25:=hfl' 25 (by unfold z81;decide)
  have h58:=hfl' 58 (by unfold z81;decide)
  have h23:=hfl' 23 (by unfold z81;decide)
  have h34:=hfl' 34 (by unfold z81;decide)
  have h57:=hfl' 57 (by unfold z81;decide)
  have h21:=hfl' 21 (by unfold z81;decide)
  have h35:=hfl' 35 (by unfold z81;decide)
  have h56:=hfl' 56 (by unfold z81;decide)
  have h19:=hfl' 19 (by unfold z81;decide)
  have h36:=hfl' 36 (by unfold z81;decide)
  have h55:=hfl' 55 (by unfold z81;decide)
  have h17:=hfl' 17 (by unfold z81;decide)
  have h37:=hfl' 37 (by unfold z81;decide)
  have h54:=hfl' 54 (by unfold z81;decide)
  have h15:=hfl' 15 (by unfold z81;decide)
  have h38:=hfl' 38 (by unfold z81;decide)
  have h53:=hfl' 53 (by unfold z81;decide)
  norm_num at h91 h27 h64 h33 h29 h62 h31 h30 h61 h60 h32 h59 h25 h58 h23 h34 h57 h21 h35 h56 h19 h36 h55 h17 h37 h54 h15 h38 h53
  rw [h91,h27,h64,h33,h29,h62,h31,h30,h61,h60,h32,h59,h25,h58,h23,h34,h57,h21,h35,h56,h19,h36,h55,h17,h37,h54,h15,h38,h53]
  push_cast
  ring
 rw [z167 hy0 hy1,hW,hC]
 exact hsw
theorem z37 :
  z36.all z40=true ∧
  z39 z36=true ∧
  17610000 ≤ (z36.foldl (fun acc e=>acc+z253 e) 0):=by
 have h1:z36.all z40=true:=by decide +kernel
 have h2:z39 z36=true:=by decide +kernel
 have h3:17610000 ≤ (z36.foldl (fun acc e=>acc+z253 e) 0):=by decide +kernel
 exact ⟨h1,h2,h3⟩
end Z2
namespace Z2
open scoped BigOperators
open Finset Filter Topology
noncomputable def z169 (L:List CertEntry) (n p:ℕ):ℕ:=
 if 91*n< p*p∧p ≤ 33*n then
  ∑ k∈Finset.range 10,
   (L.map fun e =>
    if (n:ℝ)/((k:ℝ)+(e.p2:ℝ)/e.q2)< (p:ℝ) ∧
     (p:ℝ)< (n:ℝ)/((k:ℝ)+(e.p1:ℝ)/e.q1) then e.v else 0).sum
 else 0
noncomputable def z168 (n p:ℕ):ℕ:=z169 z36 n p
lemma z166 (x y:ℝ) (k:ℤ) :
  phi0 (x+k) y=phi0 x y:=by
 unfold phi0
 have hfl:∀ (m:ℕ),⌊(m:ℝ)*(x+k)⌋=⌊(m:ℝ)*x⌋+(m:ℤ)*k:=by
  intro m
  have h:(m:ℝ)*(x+k)=(m:ℝ)*x+(((m:ℤ)*k:ℤ):ℝ):=by push_cast;ring
  rw [h,Int.floor_add_intCast]
 have hsub1:∀ (m:ℕ),⌊y-(m:ℝ)*(x+k)⌋=⌊y-(m:ℝ)*x⌋ - (m:ℤ)*k:=by
  intro m
  have h:y-(m:ℝ)*(x+k)=(y-(m:ℝ)*x)+((-(m:ℤ)*k:ℤ):ℝ):=by
   push_cast;ring
  rw [h,Int.floor_add_intCast];ring
 have hsub2:∀ (m:ℕ),⌊(m:ℝ)*(x+k)-y⌋=⌊(m:ℝ)*x-y⌋+(m:ℤ)*k:=by
  intro m
  have h:(m:ℝ)*(x+k)-y=((m:ℝ)*x-y)+(((m:ℤ)*k:ℤ):ℝ):=by
   push_cast;ring
  rw [h,Int.floor_add_intCast]
 have h27:⌊(27:ℝ)*(x+k)⌋=⌊(27:ℝ)*x⌋+27*k:=by simpa using hfl 27
 have h27s:⌊y-(27:ℝ)*(x+k)⌋=⌊y-(27:ℝ)*x⌋ - 27*k:=by simpa using hsub1 27
 have h91s:⌊(91:ℝ)*(x+k)-y⌋=⌊(91:ℝ)*x-y⌋+91*k:=by simpa using hsub2 91
 have h64s:⌊(64:ℝ)*(x+k)-y⌋=⌊(64:ℝ)*x-y⌋+64*k:=by simpa using hsub2 64
 have hsum:∑ u∈Finset.Icc (1:ℕ) 10,
   (⌊((35-2*u:ℕ):ℝ)*(x+k)⌋ - ⌊y-((28+u:ℕ):ℝ)*(x+k)⌋ -
    ⌊((63-u:ℕ):ℝ)*(x+k)-y⌋) =
   ∑ u∈Finset.Icc (1:ℕ) 10,
   (⌊((35-2*u:ℕ):ℝ)*x⌋ - ⌊y-((28+u:ℕ):ℝ)*x⌋ -
    ⌊((63-u:ℕ):ℝ)*x-y⌋):=by
  refine Finset.sum_congr rfl fun u hu=>?_
  rw [hfl (35-2*u),hsub1 (28+u),hsub2 (63-u)]
  have hu1:1 ≤ u:=(Finset.mem_Icc.mp hu).1
  have hu10:u ≤ 10:=(Finset.mem_Icc.mp hu).2
  have hcoef:((35-2*u:ℕ):ℤ)+((28+u:ℕ):ℤ)-((63-u:ℕ):ℤ)=0:=by omega
  linear_combination k*hcoef
 rw [h27,h27s,h91s,h64s,hsum]
 ring
lemma z41 {e:CertEntry} (hchk:z40 e=true) :
  0< e.q1∧0< e.q2 ∧
  (e.p1:ℝ)/e.q1< (e.p2:ℝ)/e.q2 ∧
  (1:ℝ)/33 ≤ (e.p1:ℝ)/e.q1 ∧
  (e.p2:ℝ)/e.q2 ≤ 1:=by
 dsimp only [z40] at hchk
 have h1:=Bool.and_eq_true _ _ |>.mp hchk
 have h2:=Bool.and_eq_true _ _ |>.mp h1.1
 have h3:=Bool.and_eq_true _ _ |>.mp h2.1
 have h4:=Bool.and_eq_true _ _ |>.mp h3.1
 have h5:=Bool.and_eq_true _ _ |>.mp h4.1
 have h6:=Bool.and_eq_true _ _ |>.mp h5.1
 have hq1:0< e.q1:=Nat.blt_eq.mp h6.1
 have hq2:0< e.q2:=Nat.blt_eq.mp h6.2
 have hlt_ab:e.p1*e.q2< e.p2*e.q1:=Nat.blt_eq.mp h5.2
 have hge33:e.q1 ≤ 33*e.p1:=Nat.ble_eq.mp h4.2
 have hle1:e.p2 ≤ e.q2:=Nat.ble_eq.mp h3.2
 have hq1r:(0:ℝ)< e.q1:=Nat.cast_pos.mpr hq1
 have hq2r:(0:ℝ)< e.q2:=Nat.cast_pos.mpr hq2
 refine ⟨hq1,hq2,?_,?_,?_⟩
 ·
  rw [div_lt_div_iff₀ hq1r hq2r];exact_mod_cast hlt_ab
 ·
  rw [div_le_div_iff₀ (by positivity:(0:ℝ)< 33) hq1r];norm_num
  exact_mod_cast (show e.q1 ≤ e.p1*33 by omega)
 ·
  rw [div_le_one hq2r];exact_mod_cast hle1
lemma z70 :
  ∀ (l:List CertEntry) (x:ℝ) (B:ℤ),
   l.all z40=true →
   z39 l=true →
   0 ≤ B →
   (∀ e∈l,(e.p1:ℝ)/e.q1< x→ x< (e.p2:ℝ)/e.q2→ (e.v:ℤ) ≤ B) →
   (((l.map fun e=>if (e.p1:ℝ)/e.q1< x∧x< (e.p2:ℝ)/e.q2 then e.v else 0).sum:ℕ):ℤ) ≤ B
 | [],_,_,_,_,hB0,_=>by simpa using hB0
 | [e],x,B,_,_,hB0,hle=>by
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  split_ifs with h
  ·
   exact hle e (by simp) h.1 h.2
  ·
   simpa using hB0
 | e1 :: e2 :: t,x,B,hall,hdisj,hB0,hle=>by
  simp only [List.all_cons,Bool.and_eq_true] at hall
  unfold z39 at hdisj
  simp only [Bool.and_eq_true,Nat.ble_eq] at hdisj
  have hb1:=z41 hall.1
  have hb2:=z41 hall.2.1
  have he12:(e1.p2:ℝ)/e1.q2 ≤ (e2.p1:ℝ)/e2.q1:=by
   rw [div_le_div_iff₀ (Nat.cast_pos.mpr hb1.2.1) (Nat.cast_pos.mpr hb2.1)]
   exact_mod_cast hdisj.1
  have hall_t:(e2 :: t).all z40=true:=by
   simp only [List.all_cons,Bool.and_eq_true];exact hall.2
  have hle_tail:∀ l':List CertEntry,l'.all z40=true→ z39 l'=true →
    ∀ a0:ℝ,(∀ e0∈l'.head?,a0 ≤ (e0.p1:ℝ)/e0.q1) →
    ∀ e∈l',a0 ≤ (e.p1:ℝ)/e.q1:=by
   intro l'
   induction l' with
   | nil=>intro _ _ _ _ e he;simp at he
   | cons hd tl ih =>
    intro hal hdj a0 ha0 e he
    simp only [List.mem_cons] at he
    rcases he with rfl | htl
    ·
     exact ha0 e (by simp)
    ·
     cases tl with
     | nil=>simp at htl
     | cons hd2 tl2 =>
      simp only [List.all_cons,Bool.and_eq_true] at hal
      unfold z39 at hdj
      simp only [Bool.and_eq_true,Nat.ble_eq] at hdj
      have hba:=z41 hal.1
      have hbb:=z41 hal.2.1
      have h12:(hd.p2:ℝ)/hd.q2 ≤ (hd2.p1:ℝ)/hd2.q1:=by
       rw [div_le_div_iff₀ (Nat.cast_pos.mpr hba.2.1) (Nat.cast_pos.mpr hbb.1)]
       exact_mod_cast hdj.1
      have ha0':a0 ≤ (hd2.p1:ℝ)/hd2.q1:=
       (ha0 hd (by simp)).trans (hba.2.2.1.le.trans h12)
      exact ih (by simp [List.all_cons,hal.2]) hdj.2 a0 (fun e0 he0=>by simp at he0;subst he0;exact ha0') e htl
  by_cases h1:(e1.p1:ℝ)/e1.q1< x∧x< (e1.p2:ℝ)/e1.q2
  ·
   have htail_zero:((e2 :: t).map fun e =>
     if (e.p1:ℝ)/e.q1< x∧x< (e.p2:ℝ)/e.q2 then e.v else 0).sum=0:=by
    rw [List.sum_eq_zero_iff]
    intro val hval
    rcases List.mem_map.mp hval with ⟨e,he,rfl⟩
    have hge:(e1.p2:ℝ)/e1.q2 ≤ (e.p1:ℝ)/e.q1:=
     hle_tail (e2 :: t) hall_t hdisj.2 ((e1.p2:ℝ)/e1.q2)
      (fun e0 he0=>by simp at he0;subst he0;exact he12) e he
    rw [if_neg];intro hlt;linarith [h1.2,hlt.1]
   rw [List.map_cons,List.sum_cons,if_pos h1,htail_zero,add_zero]
   exact hle e1 (by simp) h1.1 h1.2
  ·
   simp only [List.map_cons,List.sum_cons,if_neg h1,zero_add]
   exact z70 (e2 :: t) x B hall_t hdisj.2 hB0
    (fun e he hlo hhi=>hle e (by simp [he]) hlo hhi)
lemma z170 (L:List CertEntry)
  (hL1:L.all z40=true) (hL2:z39 L=true)
  (n p:ℕ) {y:ℝ} (hy0:0 ≤ y) (hy1:y< 1)
  (hnonneg:0 ≤ phi0 ((n:ℝ)/p) y) :
  (z169 L n p:ℤ) ≤ phi0 ((n:ℝ)/p) y:=by
 unfold z169
 split_ifs with hp
 ·
  rcases eq_or_ne n 0 with rfl | hn0
  ·
   simp only [Nat.cast_zero,zero_div]
   have h0:∑ k∈Finset.range 10,(L.map fun e =>
     if (0:ℝ)< (p:ℝ)∧(p:ℝ)< 0 then e.v else 0).sum=0:=by
    refine Finset.sum_eq_zero fun k _=>?_
    rw [List.sum_eq_zero_iff]
    intro v hv;rcases List.mem_map.mp hv with ⟨e,_,rfl⟩
    rw [if_neg];intro h;linarith
   rw [h0];simpa using hnonneg
  have hnpos:(0:ℝ)< n:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hppos:(0:ℝ)< p:=by
   have:0< p*p:=lt_of_le_of_lt (Nat.zero_le _) hp.1
   exact Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left this)
  set x:=(n:ℝ)/p
  set k0:ℕ:=⌊x⌋₊
  have hterm_eq:∀ k∈Finset.range 10,
    (L.map fun e =>
     if (n:ℝ)/((k:ℝ)+(e.p2:ℝ)/e.q2)< (p:ℝ) ∧
       (p:ℝ)< (n:ℝ)/((k:ℝ)+(e.p1:ℝ)/e.q1) then e.v else 0).sum =
    if k=k0 then
     (L.map fun e =>
      if (e.p1:ℝ)/e.q1< x-(k0:ℝ)∧x-(k0:ℝ)< (e.p2:ℝ)/e.q2 then e.v else 0).sum
    else 0:=by
   intro k _
   have hall:=hL1
   simp only [List.all_eq_true] at hall
   by_cases hkk0:k=k0
   ·
    subst hkk0
    rw [if_pos rfl]
    congr 1
    refine List.map_congr_left fun e he=>?_
    have hb:=z41 (hall e he)
    have hd1:0< (k0:ℝ)+(e.p1:ℝ)/e.q1:=by linarith [hb.2.2.2.1,Nat.cast_nonneg (α:=ℝ) k0]
    have hd2:0< (k0:ℝ)+(e.p2:ℝ)/e.q2:=by linarith [hb.2.2.1]
    have hiff:((n:ℝ)/((k0:ℝ)+(e.p2:ℝ)/e.q2)< (p:ℝ) ∧
      (p:ℝ)< (n:ℝ)/((k0:ℝ)+(e.p1:ℝ)/e.q1)) ↔
      ((e.p1:ℝ)/e.q1< x-(k0:ℝ)∧x-(k0:ℝ)< (e.p2:ℝ)/e.q2):=by
     rw [div_lt_iff₀ hd2,lt_div_iff₀ hd1]
     have hx1:(e.p1:ℝ)/e.q1< x-(k0:ℝ)↔((k0:ℝ)+(e.p1:ℝ)/e.q1)*p< n:=by
      simp only [x];rw [lt_sub_iff_add_lt',lt_div_iff₀ hppos]
     have hx2:x-(k0:ℝ)< (e.p2:ℝ)/e.q2↔(n:ℝ)< ((k0:ℝ)+(e.p2:ℝ)/e.q2)*p:=by
      simp only [x];rw [sub_lt_iff_lt_add',div_lt_iff₀ hppos]
     rw [hx1,hx2];constructor <;> intro ⟨h1,h2⟩ <;> exact ⟨by linarith,by linarith⟩
    simp only [hiff]
   ·
    rw [if_neg hkk0,List.sum_eq_zero_iff]
    intro val hval
    rcases List.mem_map.mp hval with ⟨e,he,rfl⟩
    rw [if_neg]
    intro ⟨h1,h2⟩
    have hb:=z41 (hall e he)
    have hd1:0< (k:ℝ)+(e.p1:ℝ)/e.q1:=by linarith [hb.2.2.2.1,Nat.cast_nonneg (α:=ℝ) k]
    have hd2:0< (k:ℝ)+(e.p2:ℝ)/e.q2:=by linarith [hb.2.2.1]
    rw [div_lt_iff₀ hd2] at h1
    rw [lt_div_iff₀ hd1] at h2
    have hx_lo:(k:ℝ)< x:=by
     have:(k:ℝ)*p< n:=by nlinarith [hb.2.2.2.1]
     exact (lt_div_iff₀ hppos).mpr this
    have hx_hi:x< (k:ℝ)+1:=by
     have:(n:ℝ)< ((k:ℝ)+1)*p:=by nlinarith [hb.2.2.2.2]
     exact (div_lt_iff₀ hppos).mpr this
    have hk_eq:k=k0:=by
     have:⌊x⌋₊=k:=Nat.floor_eq_iff (by positivity:(0:ℝ) ≤ x) |>.mpr ⟨hx_lo.le,hx_hi⟩
     exact this.symm
    exact hkk0 hk_eq
  rw [Finset.sum_congr rfl hterm_eq]
  by_cases hk0:k0∈Finset.range 10
  ·
   rw [Finset.sum_ite_eq' (Finset.range 10) k0,if_pos hk0]
   have hshift:phi0 x y=phi0 (x-(k0:ℝ)) y:=by
    have h:=z166 (x-(k0:ℝ)) y (k0:ℤ)
    have heq:x-(k0:ℝ)+((k0:ℤ):ℝ)=x:=by push_cast;ring
    rw [heq] at h;exact h
   rw [hshift]
   refine z70 L (x-(k0:ℝ)) (phi0 (x-(k0:ℝ)) y)
    hL1 hL2 (by rwa [← hshift]) fun e he hlo hhi=>?_
   have hall:=hL1
   simp only [List.all_eq_true] at hall
   exact z42 (hall e he) hlo hhi hy0 hy1
  ·
   rw [Finset.sum_ite_eq' (Finset.range 10) k0,if_neg hk0]
   simpa using hnonneg
 ·
  simpa using hnonneg
lemma z172 (n p:ℕ) {y:ℝ} (hy0:0 ≤ y) (hy1:y< 1)
  (hnonneg:0 ≤ phi0 ((n:ℝ)/p) y) :
  (z168 n p:ℤ) ≤ phi0 ((n:ℝ)/p) y:=
 z170 z36 z37.1 z37.2.1 n p hy0 hy1 hnonneg
lemma z171 (L:List CertEntry)
  (hL1:L.all z40=true)
  (n p:ℕ) (hpos:0< z169 L n p) {y:ℝ} (hy0:0 ≤ y) (hy1:y< 1) :
  (91*n< p*p∧p ≤ 33*n)∧0 ≤ phi0 ((n:ℝ)/p) y:=by
 unfold z169 at hpos
 split_ifs at hpos with hp
 ·
  refine ⟨hp,?_⟩
  have hn0:n≠0:=by
   intro h0;subst h0
   simp only [Nat.cast_zero] at hpos
   have:∑ k∈Finset.range 10,(L.map fun e =>
     if (0:ℝ)/((k:ℝ)+(e.p2:ℝ)/e.q2)< (p:ℝ) ∧
      (p:ℝ)< (0:ℝ)/((k:ℝ)+(e.p1:ℝ)/e.q1) then e.v else 0).sum=0:=by
    refine Finset.sum_eq_zero fun k _=>?_
    rw [List.sum_eq_zero_iff]
    intro v hv;rcases List.mem_map.mp hv with ⟨e,_,rfl⟩
    rw [zero_div,zero_div,if_neg];intro h;linarith
   omega
  have hppos:(0:ℝ)< p:=Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) hp.1))
  obtain ⟨k,_,hkpos⟩ : ∃ k∈Finset.range 10,
    0< (L.map fun e =>
     if (n:ℝ)/((k:ℝ)+(e.p2:ℝ)/e.q2)< (p:ℝ) ∧
      (p:ℝ)< (n:ℝ)/((k:ℝ)+(e.p1:ℝ)/e.q1) then e.v else 0).sum:=by
   by_contra! hall0
   have:∑ k∈Finset.range 10,(L.map fun e =>
     if (n:ℝ)/((k:ℝ)+(e.p2:ℝ)/e.q2)< (p:ℝ) ∧
      (p:ℝ)< (n:ℝ)/((k:ℝ)+(e.p1:ℝ)/e.q1) then e.v else 0).sum=0:=
    Finset.sum_eq_zero fun k hk=>Nat.le_zero.mp (hall0 k hk)
   omega
  obtain ⟨val,hval_mem,hval_pos⟩ : ∃ val∈(L.map fun e =>
     if (n:ℝ)/((k:ℝ)+(e.p2:ℝ)/e.q2)< (p:ℝ) ∧
      (p:ℝ)< (n:ℝ)/((k:ℝ)+(e.p1:ℝ)/e.q1) then e.v else 0),0< val:=by
   by_contra! hall0
   have:(L.map fun e =>
     if (n:ℝ)/((k:ℝ)+(e.p2:ℝ)/e.q2)< (p:ℝ) ∧
      (p:ℝ)< (n:ℝ)/((k:ℝ)+(e.p1:ℝ)/e.q1) then e.v else 0).sum=0:=
    List.sum_eq_zero_iff.mpr fun v hv=>Nat.le_zero.mp (hall0 v hv)
   omega
  rcases List.mem_map.mp hval_mem with ⟨e,he,rfl⟩
  split_ifs at hval_pos with hlt
  ·
   have hall:=List.all_eq_true.mp hL1
   have hb:=z41 (hall e he)
   have hd1:0< (k:ℝ)+(e.p1:ℝ)/e.q1:=by linarith [hb.2.2.2.1,Nat.cast_nonneg (α:=ℝ) k]
   have hd2:0< (k:ℝ)+(e.p2:ℝ)/e.q2:=by linarith [hb.2.2.1]
   have h1:=(div_lt_iff₀ hd2).mp hlt.1
   have h2:=(lt_div_iff₀ hd1).mp hlt.2
   have hlo:(e.p1:ℝ)/e.q1< (n:ℝ)/p-(k:ℝ):=by
    rw [lt_sub_iff_add_lt',lt_div_iff₀ hppos];linarith
   have hhi:(n:ℝ)/p-(k:ℝ)< (e.p2:ℝ)/e.q2:=by
    rw [sub_lt_iff_lt_add',div_lt_iff₀ hppos];linarith
   have hshift:phi0 ((n:ℝ)/p) y=phi0 ((n:ℝ)/p-(k:ℝ)) y:=by
    have h:=z166 ((n:ℝ)/p-(k:ℝ)) y (k:ℤ)
    have heq:(n:ℝ)/p-(k:ℝ)+((k:ℤ):ℝ)=(n:ℝ)/p:=by push_cast;ring
    rw [heq] at h;exact h
   rw [hshift]
   exact le_trans (Int.natCast_nonneg e.v) (z42 (hall e he) hlo hhi hy0 hy1)
  ·
   omega
 ·
  omega
lemma z173 (n p:ℕ) (hpos:0< z168 n p) {y:ℝ} (hy0:0 ≤ y) (hy1:y< 1) :
  (91*n< p*p∧p ≤ 33*n)∧(z168 n p:ℤ) ≤ phi0 ((n:ℝ)/p) y:=by
 have h:=z171 z36 z37.1 n p hpos hy0 hy1
 exact ⟨h.1,z172 n p hy0 hy1 h.2⟩
lemma z254 {e:CertEntry} (hchk:z40 e=true) :
  (z253 e:ℝ)/100000 ≤
   (e.v:ℝ)*∑ k∈Finset.range 10,
    (1/((k:ℝ)+(e.p1:ℝ)/e.q1)-1/((k:ℝ)+(e.p2:ℝ)/e.q2)):=by
 have hb:=z41 hchk
 have hq1r:(0:ℝ)< e.q1:=Nat.cast_pos.mpr hb.1
 have hq2r:(0:ℝ)< e.q2:=Nat.cast_pos.mpr hb.2.1
 have hp_lt:e.p1*e.q2< e.p2*e.q1:=by
  have:=hb.2.2.1;rw [div_lt_div_iff₀ hq1r hq2r] at this;exact_mod_cast this
 have hfold:∀ (l:List ℕ) (init:ℕ),
   l.foldl (fun acc k=>acc+(100000*e.v*(e.p2*e.q1-e.p1*e.q2)) /
    ((k*e.q1+e.p1)*(k*e.q2+e.p2))) init =
   init+(l.map fun k=>(100000*e.v*(e.p2*e.q1-e.p1*e.q2)) /
    ((k*e.q1+e.p1)*(k*e.q2+e.p2))).sum:=by
  intro l
  induction l with
  | nil=>intro init;simp
  | cons h t ih =>
   intro init;simp only [List.foldl_cons,List.map_cons,List.sum_cons];rw [ih];omega
 unfold z253
 rw [hfold,zero_add]
 have hlist_sum:(((List.range 10).map fun k=>(100000*e.v*(e.p2*e.q1-e.p1*e.q2)) /
   ((k*e.q1+e.p1)*(k*e.q2+e.p2))).sum:ℕ) =
   ∑ k∈Finset.range 10,(100000*e.v*(e.p2*e.q1-e.p1*e.q2)) /
   ((k*e.q1+e.p1)*(k*e.q2+e.p2)):=by
  have haux:∀ (f:ℕ→ ℕ) (m:ℕ),((List.range m).map f).sum=∑ k∈Finset.range m,f k:=by
   intro f m
   induction m with
   | zero=>simp
   | succ m ih =>
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
     Finset.sum_range_succ,ih]
  exact haux _ 10
 rw [hlist_sum,Nat.cast_sum,Finset.sum_div,Finset.mul_sum]
 refine Finset.sum_le_sum fun k _=>?_
 have hd1:(0:ℝ)< (k:ℝ)*e.q1+e.p1:=by
  have:(0:ℝ)< e.p1:=by
   have h1:=hb.2.2.2.1;have:(0:ℝ)< (e.p1:ℝ)/e.q1:=by linarith
   exact (div_pos_iff_of_pos_right hq1r).mp this
  positivity
 have hd2:(0:ℝ)< (k:ℝ)*e.q2+e.p2:=by
  have:(0:ℝ)< e.p2:=by
   have h1:=hb.2.2.2.1.trans_lt hb.2.2.1;have:(0:ℝ)< (e.p2:ℝ)/e.q2:=by linarith
   exact (div_pos_iff_of_pos_right hq2r).mp this
  positivity
 have hden_pos:(0:ℝ)< ((k:ℝ)*e.q1+e.p1)*((k:ℝ)*e.q2+e.p2):=mul_pos hd1 hd2
 have hnat_le:(((100000*e.v*(e.p2*e.q1-e.p1*e.q2)) /
   ((k*e.q1+e.p1)*(k*e.q2+e.p2)):ℕ):ℝ) *
   (((k:ℝ)*e.q1+e.p1)*((k:ℝ)*e.q2+e.p2)) ≤
   (100000:ℝ)*e.v*((e.p2:ℝ)*e.q1-(e.p1:ℝ)*e.q2):=by
  have h1:=Nat.div_mul_le_self (100000*e.v*(e.p2*e.q1-e.p1*e.q2))
   ((k*e.q1+e.p1)*(k*e.q2+e.p2))
  have h2:(((100000*e.v*(e.p2*e.q1-e.p1*e.q2)) /
    ((k*e.q1+e.p1)*(k*e.q2+e.p2)):ℕ):ℝ) *
    ((((k*e.q1+e.p1)*(k*e.q2+e.p2):ℕ):ℝ)) ≤
    ((100000*e.v*(e.p2*e.q1-e.p1*e.q2):ℕ):ℝ):=by exact_mod_cast h1
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hp_lt.le] at h2
  push_cast at h2 ⊢
  exact h2
 have hident:1/((k:ℝ)+(e.p1:ℝ)/e.q1)-1/((k:ℝ)+(e.p2:ℝ)/e.q2) =
   ((e.p2:ℝ)*e.q1-(e.p1:ℝ)*e.q2)/(((k:ℝ)*e.q1+e.p1)*((k:ℝ)*e.q2+e.p2)):=by
  have h1:(k:ℝ)+(e.p1:ℝ)/e.q1=((k:ℝ)*e.q1+e.p1)/e.q1:=by
   field_simp [hq1r.ne']
  have h2:(k:ℝ)+(e.p2:ℝ)/e.q2=((k:ℝ)*e.q2+e.p2)/e.q2:=by
   field_simp [hq2r.ne']
  rw [h1,h2,one_div_div,one_div_div]
  rw [div_sub_div _ _ hd1.ne' hd2.ne']
  congr 1;ring
 rw [hident,div_le_iff₀ (by positivity:(0:ℝ)< 100000)]
 rw [← mul_div_assoc,mul_comm _ (100000:ℝ),← mul_div_assoc,le_div_iff₀ hden_pos]
 linarith
theorem z122 (L:List CertEntry)
  (hL1:L.all z40=true)
  (hL3:17610000 ≤ (L.foldl (fun acc e=>acc+z253 e) 0))
  (htheta:Tendsto (fun x:ℝ=>Chebyshev.theta x/x) atTop (𝓝 1)) :
  ∀ᶠ n:ℕ in atTop,
   (176:ℝ)*(n:ℝ) ≤
    ∑ p∈(Nat.primesLE (33*n)),(z169 L n p:ℝ)*Real.log (p:ℝ):=by
 have hsum_ge:(176.1:ℝ) ≤
   (L.map fun e=>(e.v:ℝ)*∑ k∈Finset.range 10,
    (1/((k:ℝ)+(e.p1:ℝ)/e.q1)-1/((k:ℝ)+(e.p2:ℝ)/e.q2))).sum:=by
  have hfold:∀ (l:List CertEntry) (init:ℕ),
    l.foldl (fun acc e=>acc+z253 e) init =
    init+(l.map z253).sum:=by
   intro l
   induction l with
   | nil=>intro init;simp
   | cons h t ih=>intro init;simp only [List.foldl_cons,List.map_cons,List.sum_cons];rw [ih];omega
  have hcert:=hL3
  rw [hfold,zero_add] at hcert
  have hcert_r:(176.1:ℝ) ≤ ((L.map z253).sum:ℝ)/100000:=by
   have:(17610000:ℝ) ≤ ((L.map z253).sum:ℝ):=by exact_mod_cast hcert
   linarith
  refine hcert_r.trans ?_
  have hdiv:∀ (l:List CertEntry),
    ((l.map z253).sum:ℝ)/100000 =
    (l.map fun e=>(z253 e:ℝ)/100000).sum:=by
   intro l
   induction l with
   | nil=>simp
   | cons h t ih=>simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div,ih]
  rw [hdiv L]
  have hall:=hL1
  simp only [List.all_eq_true] at hall
  have hle_list:∀ (l:List CertEntry),(∀ e∈l,z40 e=true) →
    (l.map fun e=>(z253 e:ℝ)/100000).sum ≤
    (l.map fun e=>(e.v:ℝ)*∑ k∈Finset.range 10,
     (1/((k:ℝ)+(e.p1:ℝ)/e.q1)-1/((k:ℝ)+(e.p2:ℝ)/e.q2))).sum:=by
   intro l
   induction l with
   | nil=>intro _;simp
   | cons h t ih =>
    intro hl
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (z254 (hl h (by simp)))
     (ih fun e he=>hl e (by simp [he]))
  exact hle_list L hall
 have hsingle_tend:∀ (a b:ℝ),(1:ℝ)/33 ≤ a→ a< b→ b ≤ 10 →
   Tendsto (fun n:ℕ =>
    (∑ p∈Nat.primesLE (33*n),
     if (n:ℝ)/b< (p:ℝ)∧(p:ℝ)< (n:ℝ)/a then Real.log (p:ℝ) else 0)/(n:ℝ))
    atTop (𝓝 (1/a-1/b)):=by
  intro a b ha hab hb
  have ha_pos:0< a:=by linarith
  have hb_pos:0< b:=by linarith
  have ht_a:Tendsto (fun n:ℕ=>Chebyshev.theta ((n:ℝ)/a)/(n:ℝ)) atTop (𝓝 (1/a)):=by
   have h1:=htheta.comp (tendsto_natCast_atTop_atTop.atTop_div_const ha_pos)
   have h2:=h1.div_const a
   simpa [one_div] using h2.congr' (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnr:(0:ℝ)< n:=Nat.cast_pos.mpr hn
    simp only [Function.comp_apply]
    field_simp [ha_pos.ne',hnr.ne'])
  have ht_b:Tendsto (fun n:ℕ=>Chebyshev.theta ((n:ℝ)/b)/(n:ℝ)) atTop (𝓝 (1/b)):=by
   have h1:=htheta.comp (tendsto_natCast_atTop_atTop.atTop_div_const hb_pos)
   have h2:=h1.div_const b
   simpa [one_div] using h2.congr' (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnr:(0:ℝ)< n:=Nat.cast_pos.mpr hn
    simp only [Function.comp_apply]
    field_simp [hb_pos.ne',hnr.ne'])
  have hlog_zero:Tendsto (fun n:ℕ=>Real.log (33*(n:ℝ))/(n:ℝ)) atTop (𝓝 0):=by
   have h1:Tendsto (fun x:ℝ=>Real.log x/x) atTop (𝓝 0):=by
    simpa [Real.rpow_neg_one,div_eq_mul_inv] using
     Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
   have h2:=h1.comp ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity:(0:ℝ)< 33)))
   have h3:=h2.const_mul 33
   simpa using h3.congr' (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnr:(0:ℝ)< n:=Nat.cast_pos.mpr hn
    simp only [Function.comp_apply]
    field_simp [hnr.ne'])
  have hdiff:=ht_a.sub ht_b
  have hlo:Tendsto (fun n:ℕ =>
    (Chebyshev.theta ((n:ℝ)/a)-Chebyshev.theta ((n:ℝ)/b))/(n:ℝ) -
    Real.log (33*(n:ℝ))/(n:ℝ)) atTop (𝓝 (1/a-1/b)):=by
   have:=hdiff.sub hlog_zero
   simpa [sub_div] using this
  have hhi:Tendsto (fun n:ℕ =>
    (Chebyshev.theta ((n:ℝ)/a)-Chebyshev.theta ((n:ℝ)/b))/(n:ℝ)) atTop (𝓝 (1/a-1/b)):=by
   simpa [sub_div] using hdiff
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  ·
   filter_upwards [eventually_ge_atTop 1] with n hn
   have hnr:(0:ℝ)< n:=Nat.cast_pos.mpr hn
   rw [← sub_div]
   refine div_le_div_of_nonneg_right ?_ hnr.le
   rw [Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE]
   have hsub_set:Nat.primesLE ⌊(n:ℝ)/b⌋₊ ⊆ Nat.primesLE ⌊(n:ℝ)/a⌋₊:=by
    intro p hp
    simp only [Nat.mem_primesLE] at hp ⊢
    refine ⟨?_,hp.2⟩
    exact hp.1.trans (Nat.floor_mono (div_le_div_of_nonneg_left hnr.le ha_pos hab.le))
   have hsub_33:Nat.primesLE ⌊(n:ℝ)/a⌋₊ ⊆ Nat.primesLE (33*n):=by
    intro p hp
    simp only [Nat.mem_primesLE] at hp ⊢
    refine ⟨?_,hp.2⟩
    have hle33:(n:ℝ)/a ≤ (33*n:ℕ):=by
     push_cast
     rw [div_le_iff₀ ha_pos];nlinarith
    exact hp.1.trans (Nat.floor_le_of_le hle33)
   rw [← Finset.sum_sdiff hsub_set]
   have hsdiff_split:∑ p∈Nat.primesLE ⌊(n:ℝ)/a⌋₊ \ Nat.primesLE ⌊(n:ℝ)/b⌋₊,Real.log (p:ℝ) ≤
     (∑ p∈Nat.primesLE (33*n),
       if (n:ℝ)/b< (p:ℝ)∧(p:ℝ)< (n:ℝ)/a then Real.log (p:ℝ) else 0) +
     Real.log (33*(n:ℝ)):=by
    set M:=⌊(n:ℝ)/a⌋₊
    have hM_le:(M:ℝ) ≤ 33*(n:ℝ):=by
     calc
       (M:ℝ) ≤ (n:ℝ)/a:=Nat.floor_le (by positivity)
       _ ≤ 33*(n:ℝ):=by rw [div_le_iff₀ ha_pos];nlinarith
    have hrest:∑ p∈(Nat.primesLE M \ Nat.primesLE ⌊(n:ℝ)/b⌋₊).erase M,Real.log (p:ℝ) ≤
       ∑ p∈Nat.primesLE (33*n),
         if (n:ℝ)/b< (p:ℝ)∧(p:ℝ)< (n:ℝ)/a then Real.log (p:ℝ) else 0:=by
     rw [← Finset.sum_filter]
     refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ =>
       Real.log_nonneg (by
         have:=(Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2.one_lt
         exact_mod_cast this.le))
     intro p hp
     rw [Finset.mem_erase,Finset.mem_sdiff] at hp
     rw [Finset.mem_filter]
     refine ⟨hsub_33 hp.2.1,?_,?_⟩
     ·
       by_contra! hle
       apply hp.2.2
       rw [Nat.mem_primesLE]
       exact ⟨Nat.le_floor hle,(Nat.mem_primesLE.mp hp.2.1).2⟩
     ·
       have hpm:p< M:=lt_of_le_of_ne (Nat.mem_primesLE.mp hp.2.1).1 hp.1
       have hpm_r:(p:ℝ)< M:=by exact_mod_cast hpm
       exact hpm_r.trans_le (Nat.floor_le (by positivity))
    by_cases hM_mem:M∈Nat.primesLE M \ Nat.primesLE ⌊(n:ℝ)/b⌋₊
    ·
     rw [← Finset.add_sum_erase _ _ hM_mem]
     have hM_pos:(0:ℝ)< M:=by
       have:=(Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hM_mem).1).2.pos
       exact Nat.cast_pos.mpr this
     have hlogM:Real.log (M:ℝ) ≤ Real.log (33*(n:ℝ)):=
       Real.log_le_log hM_pos hM_le
     linarith
    ·
     rw [Finset.erase_eq_of_notMem hM_mem] at hrest
     have hn1r:(1:ℝ) ≤ n:=by exact_mod_cast hn
     have hlog_nn:0 ≤ Real.log (33*(n:ℝ)):=Real.log_nonneg (by linarith)
     linarith
   linarith
  ·
   filter_upwards [eventually_ge_atTop 1] with n hn
   have hnr:(0:ℝ)< n:=Nat.cast_pos.mpr hn
   refine div_le_div_of_nonneg_right ?_ hnr.le
   rw [Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE]
   have hsub_set:Nat.primesLE ⌊(n:ℝ)/b⌋₊ ⊆ Nat.primesLE ⌊(n:ℝ)/a⌋₊:=by
    intro p hp
    simp only [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono (div_le_div_of_nonneg_left hnr.le ha_pos hab.le)),hp.2⟩
   rw [← Finset.sum_sdiff hsub_set,add_sub_cancel_right,← Finset.sum_filter]
   refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ =>
    Real.log_nonneg (by
     have:=(Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2.one_lt
     exact_mod_cast this.le))
   intro p hp
   rw [Finset.mem_filter] at hp
   rw [Finset.mem_sdiff]
   have hpr:=(Nat.mem_primesLE.mp hp.1).2
   refine ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hp.2.2.le,hpr⟩,?_⟩
   intro hmem
   have hle:=(Nat.mem_primesLE.mp hmem).1
   have hle_r:(p:ℝ) ≤ (n:ℝ)/b:=(Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
   linarith [hp.2.1]
 have htotal_tend:Tendsto (fun n:ℕ =>
   ((L.map fun e=>(e.v:ℝ)*∑ k∈Finset.range 10,
    (∑ p∈Nat.primesLE (33*n),
     if (n:ℝ)/((k:ℝ)+(e.p2:ℝ)/e.q2)< (p:ℝ) ∧
        (p:ℝ)< (n:ℝ)/((k:ℝ)+(e.p1:ℝ)/e.q1) then Real.log (p:ℝ) else 0)).sum)/(n:ℝ))
   atTop (𝓝 ((L.map fun e=>(e.v:ℝ)*∑ k∈Finset.range 10,
    (1/((k:ℝ)+(e.p1:ℝ)/e.q1)-1/((k:ℝ)+(e.p2:ℝ)/e.q2))).sum)):=by
  have hall:=hL1
  simp only [List.all_eq_true] at hall
  have hlist:∀ (l:List CertEntry),(∀ e∈l,z40 e=true) →
    Tendsto (fun n:ℕ =>
     ((l.map fun e=>(e.v:ℝ)*∑ k∈Finset.range 10,
       (∑ p∈Nat.primesLE (33*n),
         if (n:ℝ)/((k:ℝ)+(e.p2:ℝ)/e.q2)< (p:ℝ) ∧
            (p:ℝ)< (n:ℝ)/((k:ℝ)+(e.p1:ℝ)/e.q1) then Real.log (p:ℝ) else 0)).sum)/(n:ℝ))
     atTop (𝓝 ((l.map fun e=>(e.v:ℝ)*∑ k∈Finset.range 10,
       (1/((k:ℝ)+(e.p1:ℝ)/e.q1)-1/((k:ℝ)+(e.p2:ℝ)/e.q2))).sum)):=by
   intro l
   induction l with
   | nil=>intro _;simp [tendsto_const_nhds]
   | cons e t ih =>
    intro hl
    have hb:=z41 (hl e (by simp))
    have he_tend:Tendsto (fun n:ℕ =>
       ((e.v:ℝ)*∑ k∈Finset.range 10,
         (∑ p∈Nat.primesLE (33*n),
           if (n:ℝ)/((k:ℝ)+(e.p2:ℝ)/e.q2)< (p:ℝ) ∧
              (p:ℝ)< (n:ℝ)/((k:ℝ)+(e.p1:ℝ)/e.q1) then Real.log (p:ℝ) else 0))/(n:ℝ))
       atTop (𝓝 ((e.v:ℝ)*∑ k∈Finset.range 10,
         (1/((k:ℝ)+(e.p1:ℝ)/e.q1)-1/((k:ℝ)+(e.p2:ℝ)/e.q2)))):=by
     have hk:∀ k∈Finset.range 10,
         Tendsto (fun n:ℕ =>
           (∑ p∈Nat.primesLE (33*n),
             if (n:ℝ)/((k:ℝ)+(e.p2:ℝ)/e.q2)< (p:ℝ) ∧
               (p:ℝ)< (n:ℝ)/((k:ℝ)+(e.p1:ℝ)/e.q1) then Real.log (p:ℝ) else 0)/(n:ℝ))
           atTop (𝓝 (1/((k:ℝ)+(e.p1:ℝ)/e.q1)-1/((k:ℝ)+(e.p2:ℝ)/e.q2))):=by
       intro k hk
       have hk9:k ≤ 9:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
       have hk9r:(k:ℝ) ≤ 9:=by exact_mod_cast hk9
       exact hsingle_tend ((k:ℝ)+(e.p1:ℝ)/e.q1) ((k:ℝ)+(e.p2:ℝ)/e.q2)
         (by linarith [hb.2.2.2.1]) (by linarith [hb.2.2.1]) (by linarith [hb.2.2.2.2])
     have hfin:=tendsto_finsetSum (Finset.range 10) hk
     have hmul:=hfin.const_mul (e.v:ℝ)
     refine hmul.congr fun n=>?_
     rw [← Finset.sum_div,mul_div_assoc]
    have hadd:=he_tend.add (ih fun e' he'=>hl e' (by simp [he']))
    refine hadd.congr fun n=>?_
    simp only [List.map_cons,List.sum_cons,add_div]
  exact hlist L hall
 have hev_gt:∀ᶠ n:ℕ in atTop,
   (176:ℝ)< ((L.map fun e=>(e.v:ℝ)*∑ k∈Finset.range 10,
    (∑ p∈Nat.primesLE (33*n),
     if (n:ℝ)/((k:ℝ)+(e.p2:ℝ)/e.q2)< (p:ℝ) ∧
        (p:ℝ)< (n:ℝ)/((k:ℝ)+(e.p1:ℝ)/e.q1) then Real.log (p:ℝ) else 0)).sum)/(n:ℝ):=
  (tendsto_order.mp htotal_tend).1 176 (by linarith)
 filter_upwards [hev_gt,eventually_ge_atTop 9101] with n hgt hn
 have hnr:(0:ℝ)< n:=Nat.cast_pos.mpr (by omega)
 have hswapped:(L.map fun e=>(e.v:ℝ)*∑ k∈Finset.range 10,
   (∑ p∈Nat.primesLE (33*n),
    if (n:ℝ)/((k:ℝ)+(e.p2:ℝ)/e.q2)< (p:ℝ) ∧
      (p:ℝ)< (n:ℝ)/((k:ℝ)+(e.p1:ℝ)/e.q1) then Real.log (p:ℝ) else 0)).sum =
   ∑ p∈Nat.primesLE (33*n),(z169 L n p:ℝ)*Real.log (p:ℝ):=by
  have hall:=hL1
  simp only [List.all_eq_true] at hall
  have hlist_swap:∀ (l:List CertEntry),(∀ e∈l,z40 e=true) →
    (l.map fun e=>(e.v:ℝ)*∑ k∈Finset.range 10,
     (∑ p∈Nat.primesLE (33*n),
       if (n:ℝ)/((k:ℝ)+(e.p2:ℝ)/e.q2)< (p:ℝ) ∧
          (p:ℝ)< (n:ℝ)/((k:ℝ)+(e.p1:ℝ)/e.q1) then Real.log (p:ℝ) else 0)).sum =
    ∑ p∈Nat.primesLE (33*n),
     ((∑ k∈Finset.range 10,
       (l.map fun e =>
         if (n:ℝ)/((k:ℝ)+(e.p2:ℝ)/e.q2)< (p:ℝ) ∧
            (p:ℝ)< (n:ℝ)/((k:ℝ)+(e.p1:ℝ)/e.q1) then e.v else 0).sum:ℕ):ℝ) *
     Real.log (p:ℝ):=by
   intro l
   induction l with
   | nil=>intro _;simp
   | cons e t ih =>
    intro hl
    simp only [List.map_cons,List.sum_cons]
    rw [ih fun e' he'=>hl e' (by simp [he'])]
    have he_eq:(e.v:ℝ)*∑ k∈Finset.range 10,
       (∑ p∈Nat.primesLE (33*n),
         if (n:ℝ)/((k:ℝ)+(e.p2:ℝ)/e.q2)< (p:ℝ) ∧
            (p:ℝ)< (n:ℝ)/((k:ℝ)+(e.p1:ℝ)/e.q1) then Real.log (p:ℝ) else 0) =
       ∑ p∈Nat.primesLE (33*n),
         ((∑ k∈Finset.range 10,
           if (n:ℝ)/((k:ℝ)+(e.p2:ℝ)/e.q2)< (p:ℝ) ∧
              (p:ℝ)< (n:ℝ)/((k:ℝ)+(e.p1:ℝ)/e.q1) then e.v else 0:ℕ):ℝ) *
         Real.log (p:ℝ):=by
     rw [Finset.sum_comm,Finset.mul_sum]
     refine Finset.sum_congr rfl fun p _=>?_
     rw [Nat.cast_sum,Finset.sum_mul,Finset.mul_sum]
     refine Finset.sum_congr rfl fun k _=>?_
     split_ifs <;> simp
    rw [he_eq,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _=>?_
    rw [← add_mul,← Nat.cast_add,← Finset.sum_add_distrib]
  rw [hlist_swap L hall]
  refine Finset.sum_congr rfl fun p hp=>?_
  congr 1
  have hp33:p ≤ 33*n:=(Nat.mem_primesLE.mp hp).1
  unfold z169
  by_cases hsq:91*n< p*p
  ·
   rw [if_pos ⟨hsq,hp33⟩]
  ·
   rw [if_neg (by tauto)]
   simp only [Nat.cast_zero]
   suffices h0:∑ k∈Finset.range 10,
     (L.map fun e =>
       if (n:ℝ)/((k:ℝ)+(e.p2:ℝ)/e.q2)< (p:ℝ) ∧
          (p:ℝ)< (n:ℝ)/((k:ℝ)+(e.p1:ℝ)/e.q1) then e.v else 0).sum=0 by
    simp [h0]
   refine Finset.sum_eq_zero fun k hk=>?_
   rw [List.sum_eq_zero_iff]
   intro val hval
   rcases List.mem_map.mp hval with ⟨e,he,rfl⟩
   rw [if_neg]
   intro ⟨h1,_⟩
   have hb:=z41 (hall e he)
   have hk9:(k:ℝ) ≤ 9:=by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
   have hden:(k:ℝ)+(e.p2:ℝ)/e.q2 ≤ 10:=by linarith [hb.2.2.2.2]
   have hden_pos:0< (k:ℝ)+(e.p2:ℝ)/e.q2:=by linarith [hb.2.2.1,hb.2.2.2.1]
   have hp_gt:(n:ℝ)/10< (p:ℝ):=
    (div_le_div_of_nonneg_left hnr.le hden_pos hden).trans_lt h1
   have hp2_gt:91*(n:ℝ)< (p:ℝ)*(p:ℝ):=by nlinarith [show (9101:ℝ) ≤ n by exact_mod_cast hn]
   have:91*n< p*p:=by exact_mod_cast hp2_gt
   exact hsq this
 rw [← hswapped]
 exact ((lt_div_iff₀ hnr).mp hgt).le
theorem z121
  (htheta:Tendsto (fun x:ℝ=>Chebyshev.theta x/x) atTop (𝓝 1)) :
  ∀ᶠ n:ℕ in atTop,
   (176:ℝ)*(n:ℝ) ≤
    ∑ p∈(Nat.primesLE (33*n)),(z168 n p:ℝ)*Real.log (p:ℝ):=
 z122 z36 z37.1 z37.2.2 htheta
end Z2
namespace Z3
open scoped Real BigOperators
open Complex Filter Topology MeasureTheory
lemma z99 {z:ℂ} (hsin:Complex.sin (π*z)≠0) :
  HasDerivAt (fun x:ℂ=>(π : ℂ)*Complex.cot ((π : ℂ)*x))
   (-((π : ℂ)^2)/Complex.sin ((π : ℂ)*z)^2) z:=by
 have h1:HasDerivAt (fun x:ℂ=>(π : ℂ)*x) (π : ℂ) z:=by
  simpa using (hasDerivAt_id z).const_mul (π : ℂ)
 have hcos:HasDerivAt (fun x:ℂ=>Complex.cos ((π : ℂ)*x))
   (-Complex.sin ((π : ℂ)*z)*(π : ℂ)) z:=
  (Complex.hasDerivAt_cos ((π : ℂ)*z)).comp z h1
 have hsin_d:HasDerivAt (fun x:ℂ=>Complex.sin ((π : ℂ)*x))
   (Complex.cos ((π : ℂ)*z)*(π : ℂ)) z:=
  (Complex.hasDerivAt_sin ((π : ℂ)*z)).comp z h1
 have hdiv:HasDerivAt (fun x:ℂ=>(π : ℂ)*(Complex.cos ((π : ℂ)*x)/Complex.sin ((π : ℂ)*x)))
   ((π : ℂ)*((-Complex.sin ((π : ℂ)*z)*(π : ℂ)*Complex.sin ((π : ℂ)*z) -
    Complex.cos ((π : ℂ)*z)*(Complex.cos ((π : ℂ)*z)*(π : ℂ))) /
    Complex.sin ((π : ℂ)*z)^2)) z:=
  (hcos.fun_div hsin_d hsin).const_mul (π : ℂ)
 have hfun:(fun x:ℂ=>(π : ℂ)*(Complex.cos ((π : ℂ)*x)/Complex.sin ((π : ℂ)*x))) =
   (fun x:ℂ=>(π : ℂ)*Complex.cot ((π : ℂ)*x)):=by
  funext x;rw [Complex.cot_eq_cos_div_sin]
 rw [hfun] at hdiv
 refine hdiv.congr_deriv ?_
 have hpyth:=Complex.sin_sq_add_cos_sq ((π : ℂ)*z)
 have hnum:-Complex.sin ((π : ℂ)*z)*(π : ℂ)*Complex.sin ((π : ℂ)*z) -
   Complex.cos ((π : ℂ)*z)*(Complex.cos ((π : ℂ)*z)*(π : ℂ))=-(π : ℂ):=by
  linear_combination -(π : ℂ)*hpyth
 rw [hnum]
 ring
lemma z98 {z:ℂ} (hsin:Complex.sin (π*z)≠0) :
  HasDerivAt (fun x:ℂ=>-((π : ℂ)^2)/Complex.sin ((π : ℂ)*x)^2)
   (2*(π : ℂ)^3*Complex.cos ((π : ℂ)*z)/Complex.sin ((π : ℂ)*z)^3) z:=by
 have h1:HasDerivAt (fun x:ℂ=>(π : ℂ)*x) (π : ℂ) z:=by
  simpa using (hasDerivAt_id z).const_mul (π : ℂ)
 have hsin_d:HasDerivAt (fun x:ℂ=>Complex.sin ((π : ℂ)*x))
   (Complex.cos ((π : ℂ)*z)*(π : ℂ)) z:=
  (Complex.hasDerivAt_sin ((π : ℂ)*z)).comp z h1
 have hsq:HasDerivAt (fun x:ℂ=>Complex.sin ((π : ℂ)*x)^2)
   (2*Complex.sin ((π : ℂ)*z)*(Complex.cos ((π : ℂ)*z)*(π : ℂ))) z:=by
  simpa [pow_one] using hsin_d.fun_pow 2
 have hdiv:HasDerivAt (fun x:ℂ=>-((π : ℂ)^2)/Complex.sin ((π : ℂ)*x)^2)
   ((0*Complex.sin ((π : ℂ)*z)^2 -
    (-((π : ℂ)^2))*(2*Complex.sin ((π : ℂ)*z)*(Complex.cos ((π : ℂ)*z)*(π : ℂ)))) /
    (Complex.sin ((π : ℂ)*z)^2)^2) z:=
  (hasDerivAt_const z (-((π : ℂ)^2))).fun_div hsq (pow_ne_zero 2 hsin)
 convert hdiv using 1
 field_simp [hsin]
 ring
lemma z256 {z:ℂ} (hz:z.im≠0) :
  Complex.sin ((π : ℂ)*z)≠0:=by
 intro h
 rw [Complex.sin_eq_zero_iff] at h
 obtain ⟨k,hk⟩:=h
 have hpi:(π : ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
 have hz_eq:z=k:=mul_left_cancel₀ hpi (by rw [hk];ring)
 have:z.im=0:=by rw [hz_eq];simp
 exact hz this
lemma z281 {z:ℂ} (hz:z.im≠0) :
  2*(π : ℂ)^3*Complex.cos ((π : ℂ)*z)/Complex.sin ((π : ℂ)*z)^3 =
   2*∑' m:ℤ,(1:ℂ)/(z-(m:ℂ))^3:=by
 have hpos_case:∀ w:ℂ,0< w.im →
   2*(π : ℂ)^3*Complex.cos ((π : ℂ)*w)/Complex.sin ((π : ℂ)*w)^3 =
    2*∑' m:ℤ,(1:ℂ)/(w-(m:ℂ))^3:=by
  intro w hw
  have hw_mem:w∈UpperHalfPlane.upperHalfPlaneSet:=hw
  have hcot:=iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow (k:=2) (by omega) hw_mem
  have hopen:IsOpen UpperHalfPlane.upperHalfPlaneSet:=UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hderiv1:∀ x∈UpperHalfPlane.upperHalfPlaneSet,
    derivWithin (fun u:ℂ=>(π : ℂ)*Complex.cot ((π : ℂ)*u))
     UpperHalfPlane.upperHalfPlaneSet x =
    -((π : ℂ)^2)/Complex.sin ((π : ℂ)*x)^2:=by
   intro x hx
   rw [derivWithin_of_isOpen hopen hx]
   exact (z99 (z256 (ne_of_gt hx))).deriv
  have hderiv2:iteratedDerivWithin 2 (fun u:ℂ=>(π : ℂ)*Complex.cot ((π : ℂ)*u))
    UpperHalfPlane.upperHalfPlaneSet w =
    2*(π : ℂ)^3*Complex.cos ((π : ℂ)*w)/Complex.sin ((π : ℂ)*w)^3:=by
   rw [iteratedDerivWithin_succ,iteratedDerivWithin_one]
   rw [derivWithin_congr hderiv1 (hderiv1 w hw_mem),derivWithin_of_isOpen hopen hw_mem]
   exact (z98 (z256 (ne_of_gt hw))).deriv
  rw [hderiv2] at hcot
  have hreindex:(∑' m:ℤ,(1:ℂ)/(w+(m:ℂ))^3) =
    ∑' m:ℤ,(1:ℂ)/(w-(m:ℂ))^3:=by
   rw [← (Equiv.neg ℤ).tsum_eq] <;> congr 1 <;> ext m <;> simp [sub_eq_add_neg]
  rw [hreindex] at hcot
  simpa [Nat.factorial] using hcot
 rcases lt_or_gt_of_ne hz with hneg | hpos
 ·
  have hconj_pos:0< ((starRingEnd ℂ) z).im:=by simp [hneg]
  have h:=hpos_case ((starRingEnd ℂ) z) hconj_pos
  have h2:=congrArg (starRingEnd ℂ) h
  have hsin_conj:(starRingEnd ℂ) (Complex.sin ((π : ℂ)*(starRingEnd ℂ) z)) =
    Complex.sin ((π : ℂ)*z):=by
   rw [← Complex.sin_conj]
   simp
  have hcos_conj:(starRingEnd ℂ) (Complex.cos ((π : ℂ)*(starRingEnd ℂ) z)) =
    Complex.cos ((π : ℂ)*z):=by
   rw [← Complex.cos_conj]
   simp
  have htsum_conj:(starRingEnd ℂ) (∑' m:ℤ,(1:ℂ)/((starRingEnd ℂ) z-(m:ℂ))^3) =
    ∑' m:ℤ,(1:ℂ)/(z-(m:ℂ))^3:=by
   rw [Complex.conj_tsum]
   congr 1;ext m
   simp
  simp only [map_div₀,map_mul,map_pow,map_ofNat,Complex.conj_ofReal,
   hcos_conj,hsin_conj,htsum_conj] at h2
  exact h2
 ·
  exact hpos_case z hpos
lemma z135 (A y:ℝ) :
  ‖(A:ℂ)+(y:ℂ)*I‖=Real.sqrt (A^2+y^2):=by
 rw [Complex.norm_def,Complex.normSq_apply]
 simp [sq]
lemma z28 {A:ℝ} (hA:A≠0) (y:ℝ) :
  (A:ℂ)+(y:ℂ)*I≠0:=by
 intro h
 have:=congrArg Complex.re h
 simp at this
 exact hA this
lemma z105 {A:ℝ} (hA:A≠0) {m:ℕ} (hm:2 ≤ m) :
  Integrable (fun y:ℝ=>((A:ℂ)+(y:ℂ)*I)⁻¹^m):=by
 have hcont:Continuous (fun y:ℝ=>((A:ℂ)+(y:ℂ)*I)⁻¹^m):=by
  refine Continuous.pow (Continuous.inv₀ ?_ (fun y=>z28 hA y)) m
  exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
 have hint_sq:Integrable (fun y:ℝ=>(1+(y / |A|)^2)⁻¹):=by
  have h1:=integrable_inv_one_add_sq
  simpa [div_eq_mul_inv] using h1.comp_mul_right' (inv_ne_zero (abs_ne_zero.mpr hA))
 refine (hint_sq.const_mul (|A|⁻¹^m)).mono' hcont.aestronglyMeasurable
  (Filter.Eventually.of_forall fun y=>?_)
 rw [norm_pow,norm_inv,z135]
 have hsq:A^2+y^2=|A|^2*(1+(y / |A|)^2):=by
  have ha:|A|≠0:=abs_ne_zero.mpr hA
  field_simp [ha]
  rw [sq_abs]
 have h1p:1 ≤ 1+(y / |A|)^2:=by nlinarith [sq_nonneg (y / |A|)]
 have hsqrt:Real.sqrt (A^2+y^2)=|A| * Real.sqrt (1+(y / |A|)^2):=by
  rw [hsq,Real.sqrt_mul (sq_nonneg |A|),Real.sqrt_sq (abs_nonneg A)]
 rw [hsqrt,mul_inv,mul_pow]
 have hle:(Real.sqrt (1+(y / |A|)^2))⁻¹^m ≤ (Real.sqrt (1+(y / |A|)^2))⁻¹^2:=
  pow_le_pow_of_le_one (inv_nonneg.mpr (Real.sqrt_nonneg _))
   (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr h1p)) hm
 have hsq2:(Real.sqrt (1+(y / |A|)^2))⁻¹^2=(1+(y / |A|)^2)⁻¹:=by
  rw [inv_pow,Real.sq_sqrt (by linarith)]
 rw [hsq2] at hle
 exact mul_le_mul_of_nonneg_left hle (pow_nonneg (inv_nonneg.mpr (abs_nonneg A)) m)
lemma z110 {A:ℝ} (hA:A≠0) {m:ℕ} (hm:2 ≤ m) :
  ∫ y:ℝ,((A:ℂ)+(y:ℂ)*I)⁻¹^m=0:=by
 set k:ℕ:=m-1
 have hk:1 ≤ k:=by omega
 have hkm:k+1=m:=by omega
 set F:ℝ→ ℂ:=fun y=>-((1:ℂ)/((k:ℂ)*I))*((A:ℂ)+(y:ℂ)*I)⁻¹^k
 have hderiv:∀ y:ℝ,HasDerivAt F (((A:ℂ)+(y:ℂ)*I)⁻¹^m) y:=by
  intro y
  have h1:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 y:=Complex.ofRealCLM.hasDerivAt
  have hlin:HasDerivAt (fun t:ℝ=>(A:ℂ)+(t:ℂ)*I) I y:=by
   have h2:=h1.mul_const I
   have h3:=(hasDerivAt_const y (A:ℂ)).fun_add h2
   simpa using h3
  have hne:(A:ℂ)+(y:ℂ)*I≠0:=z28 hA y
  have hinv:HasDerivAt (fun t:ℝ=>((A:ℂ)+(t:ℂ)*I)⁻¹)
    (-I/((A:ℂ)+(y:ℂ)*I)^2) y:=hlin.fun_inv hne
  have hpow:HasDerivAt (fun t:ℝ=>((A:ℂ)+(t:ℂ)*I)⁻¹^k)
    ((k:ℂ)*((A:ℂ)+(y:ℂ)*I)⁻¹^(k-1)*(-I/((A:ℂ)+(y:ℂ)*I)^2)) y:=
   hinv.fun_pow k
  have hmul:=hpow.const_mul (-((1:ℂ)/((k:ℂ)*I)))
  refine hmul.congr_deriv ?_
  have hk_ne:(k:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
  rw [← hkm]
  have hk1:k=(k-1)+1:=by omega
  rw [pow_succ,inv_pow,inv_pow]
  conv_rhs=>rw [hk1,pow_succ]
  field_simp [hne,hk_ne,Complex.I_ne_zero]
  ring
 have htend:∀ (l:Filter ℝ),Tendsto (fun y:ℝ=>|y|) l atTop→ Tendsto F l (𝓝 0):=by
  intro l hl
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hle:∀ᶠ y:ℝ in l,‖F y‖ ≤ (1/(k:ℝ))*(|y|⁻¹^k):=by
   filter_upwards [hl.eventually (eventually_ge_atTop (1:ℝ))] with y hy1
   simp only [F,norm_mul,norm_neg,norm_div,norm_one,norm_pow,norm_inv,
    Complex.norm_natCast,Complex.norm_I,mul_one,z135]
   have hyle:|y| ≤ Real.sqrt (A^2+y^2):=by
    calc
     |y|=Real.sqrt (y^2):=(Real.sqrt_sq_eq_abs y).symm
     _ ≤ Real.sqrt (A^2+y^2):=Real.sqrt_le_sqrt (by nlinarith [sq_nonneg A])
   have hinv_le:(Real.sqrt (A^2+y^2))⁻¹ ≤ |y|⁻¹:=
    inv_anti₀ (by linarith) hyle
   exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) hinv_le k) (by positivity)
  have ht0:Tendsto (fun y:ℝ=>(1/(k:ℝ))*(|y|⁻¹^k)) l (𝓝 0):=by
   have h1:Tendsto (fun y:ℝ=>|y|⁻¹) l (𝓝 0):=tendsto_inv_atTop_zero.comp hl
   have h2:Tendsto (fun y:ℝ=>|y|⁻¹^k) l (𝓝 (0^k)):=h1.pow k
   rw [zero_pow (by omega)] at h2
   simpa using h2.const_mul (1/(k:ℝ))
  exact squeeze_zero' (Filter.Eventually.of_forall fun y=>norm_nonneg _) hle ht0
 have htop:Tendsto F atTop (𝓝 0):=
  htend atTop tendsto_abs_atTop_atTop
 have hbot:Tendsto F atBot (𝓝 0):=
  htend atBot tendsto_abs_atBot_atTop
 simpa using integral_of_hasDerivAt_of_tendsto hderiv (z105 hA hm) hbot htop
lemma z113 {A:ℝ} (hA:0< A) :
  ∫ y:ℝ,A/(A^2+y^2)=π:=by
 have hfun:(fun y:ℝ=>A/(A^2+y^2))=(fun y:ℝ=>A⁻¹*(1+(A⁻¹*y)^2)⁻¹):=by
  funext y;field_simp [hA.ne']
 rw [hfun,integral_const_mul,Measure.integral_comp_mul_left (fun u=>(1+u^2)⁻¹) A⁻¹]
 rw [integral_univ_inv_one_add_sq,smul_eq_mul,inv_inv,abs_of_pos hA]
 field_simp [hA.ne']
lemma z107 {A:ℝ} (hA:0< A) :
  Integrable (fun y:ℝ=>A/(A^2+y^2)):=by
 have hfun:(fun y:ℝ=>A/(A^2+y^2))=(fun y:ℝ=>A⁻¹*(1+(A⁻¹*y)^2)⁻¹):=by
  funext y;field_simp [hA.ne']
 rw [hfun]
 exact (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hA.ne')).const_mul A⁻¹
lemma z111 {A B:ℝ} (hA:A≠0) (hB:B≠0) :
  ∫ y:ℝ,(((A:ℂ)+(y:ℂ)*I)⁻¹ - ((B:ℂ)+(y:ℂ)*I)⁻¹) =
   (((if 0< A then π else -π)-(if 0< B then π else -π):ℝ):ℂ):=by
 have hre_fn:∀ C:ℝ,C≠0→ ∀ y:ℝ,
   (((C:ℂ)+(y:ℂ)*I)⁻¹) =
    ((C/(C^2+y^2):ℝ):ℂ)+(((-y)/(C^2+y^2):ℝ):ℂ)*I:=by
  intro C hC y
  have hden:(C^2+y^2:ℝ)≠0:=by positivity
  have hne:(C:ℂ)+(y:ℂ)*I≠0:=z28 hC y
  apply mul_left_cancel₀ hne
  rw [mul_inv_cancel₀ hne]
  push_cast
  have hdenC:((C:ℂ)^2+(y:ℂ)^2)≠0:=by exact_mod_cast hden
  field_simp [hdenC]
  ring_nf
  simp [Complex.I_sq]
 have hsplit:(fun y:ℝ=>((A:ℂ)+(y:ℂ)*I)⁻¹ - ((B:ℂ)+(y:ℂ)*I)⁻¹) =
   (fun y:ℝ =>
    (((A/(A^2+y^2):ℝ):ℂ)-((B/(B^2+y^2):ℝ):ℂ)) +
    (((y*(A^2-B^2)/((A^2+y^2)*(B^2+y^2)):ℝ):ℂ)*I)):=by
  funext y
  rw [hre_fn A hA y,hre_fn B hB y]
  have hA2:(A^2+y^2:ℝ)≠0:=by positivity
  have hB2:(B^2+y^2:ℝ)≠0:=by positivity
  have him:(-y)/(A^2+y^2)-(-y)/(B^2+y^2) =
    y*(A^2-B^2)/((A^2+y^2)*(B^2+y^2)):=by
   field_simp [hA2,hB2];ring
  have himC:(((-y)/(A^2+y^2):ℝ):ℂ)-(((-y)/(B^2+y^2):ℝ):ℂ) =
    ((y*(A^2-B^2)/((A^2+y^2)*(B^2+y^2)):ℝ):ℂ):=by
   rw [← Complex.ofReal_sub,him]
  linear_combination himC*I
 have hint_re_C:∀ C:ℝ,C≠0→ Integrable (fun y:ℝ=>C/(C^2+y^2)):=by
  intro C hC
  rcases lt_or_gt_of_ne hC with hneg | hpos
  ·
   have h:=(z107 (neg_pos.mpr hneg)).neg
   refine h.congr (Filter.Eventually.of_forall fun y=>?_)
   simp [neg_div]
  ·
   exact z107 hpos
 have hint_re_val:∀ C:ℝ,C≠0→ ∫ y:ℝ,C/(C^2+y^2)=if 0< C then π else -π:=by
  intro C hC
  rcases lt_or_gt_of_ne hC with hneg | hpos
  ·
   rw [if_neg (not_lt.mpr hneg.le)]
   have h:(fun y:ℝ=>C/(C^2+y^2))=fun y=>-((-C)/((-C)^2+y^2)):=by
    funext y;simp [neg_div]
   rw [h,integral_neg,z113 (neg_pos.mpr hneg)]
  ·
   rw [if_pos hpos]
   exact z113 hpos
 have hint_im:Integrable (fun y:ℝ=>y*(A^2-B^2)/((A^2+y^2)*(B^2+y^2))):=by
  have hcont:Continuous (fun y:ℝ=>y*(A^2-B^2)/((A^2+y^2)*(B^2+y^2))):=by
   refine Continuous.div (continuous_id.mul continuous_const)
    ((continuous_const.add (continuous_pow 2)).mul (continuous_const.add (continuous_pow 2)))
    (fun y => mul_ne_zero
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hA) (sq_nonneg y)).ne'
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hB) (sq_nonneg y)).ne')
  have hdom:Integrable (fun y:ℝ=>(|A^2-B^2| / (2 * |A|))*(1/(B^2+y^2))):=by
   have hb:Integrable (fun y:ℝ=>1/(B^2+y^2)):=by
    have:=(z107 (abs_pos.mpr hB)).div_const |B|
    refine this.congr (Filter.Eventually.of_forall fun y=>?_)
    rw [sq_abs];field_simp [abs_ne_zero.mpr hB]
   exact hb.const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y=>?_)
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (by positivity:0< (A^2+y^2)*(B^2+y^2))]
  have ham:2 * |A| * |y| ≤ A^2+y^2:=by
   have:0 ≤ (|A| - |y|)^2:=sq_nonneg _
   nlinarith [sq_abs A,sq_abs y]
  have h1:|y| / (A^2+y^2) ≤ 1/(2 * |A|):=by
   rw [div_le_div_iff₀ (by positivity) (by positivity)]
   linarith
  have hA2p:(A^2+y^2:ℝ)≠0:=by positivity
  have hB2p:(B^2+y^2:ℝ)≠0:=by positivity
  calc
   |y| * |A^2-B^2| / ((A^2+y^2)*(B^2+y^2))
    = (|y| / (A^2+y^2)) * |A^2-B^2| * (1/(B^2+y^2)):=by
     field_simp [hA2p,hB2p]
   _ ≤ (1/(2 * |A|)) * |A^2-B^2| * (1/(B^2+y^2)):=by
     gcongr
   _=|A^2-B^2| / (2 * |A|)*(1/(B^2+y^2)):=by ring
 have hint_im_zero:∫ y:ℝ,y*(A^2-B^2)/((A^2+y^2)*(B^2+y^2))=0:=by
  have hneg:=Measure.integral_comp_mul_left
   (fun y:ℝ=>y*(A^2-B^2)/((A^2+y^2)*(B^2+y^2))) (-1)
  have hodd:(fun y:ℝ=>(-1*y)*(A^2-B^2)/((A^2+(-1*y)^2)*(B^2+(-1*y)^2))) =
    fun y=>-(y*(A^2-B^2)/((A^2+y^2)*(B^2+y^2))):=by
   funext y;simp [neg_div]
  rw [hodd,integral_neg,smul_eq_mul] at hneg
  norm_num at hneg
  linarith
 rw [hsplit]
 have hA':Integrable (fun y:ℝ=>((A/(A^2+y^2):ℝ):ℂ)):=
  Complex.ofRealCLM.integrable_comp (hint_re_C A hA)
 have hB':Integrable (fun y:ℝ=>((B/(B^2+y^2):ℝ):ℂ)):=
  Complex.ofRealCLM.integrable_comp (hint_re_C B hB)
 have h1:Integrable (fun y:ℝ =>
   (((A/(A^2+y^2):ℝ):ℂ)-((B/(B^2+y^2):ℝ):ℂ))):=hA'.sub hB'
 have h2:Integrable (fun y:ℝ =>
   ((y*(A^2-B^2)/((A^2+y^2)*(B^2+y^2)):ℝ):ℂ)*I):=
  (Complex.ofRealCLM.integrable_comp hint_im).mul_const I
 rw [integral_add h1 h2,integral_mul_const]
 have h_im_c:(∫ y:ℝ,((y*(A^2-B^2)/((A^2+y^2)*(B^2+y^2)):ℝ):ℂ))=0:=by
  have:=Complex.ofRealCLM.integral_comp_comm hint_im
  simpa [hint_im_zero] using this
 have h_re_A:(∫ y:ℝ,((A/(A^2+y^2):ℝ):ℂ))=((if 0< A then π else -π : ℝ):ℂ):=by
  have:=Complex.ofRealCLM.integral_comp_comm (hint_re_C A hA)
  simpa [hint_re_val A hA] using this
 have h_re_B:(∫ y:ℝ,((B/(B^2+y^2):ℝ):ℂ))=((if 0< B then π else -π : ℝ):ℂ):=by
  have:=Complex.ofRealCLM.integral_comp_comm (hint_re_C B hB)
  simpa [hint_re_val B hB] using this
 rw [h_im_c,zero_mul,add_zero,integral_sub hA' hB',h_re_A,h_re_B]
 push_cast
 ring
lemma z163 (i:ℕ) (hi:1 ≤ i) {a t:ℂ} (hat:a+t≠0) :
  ∃ c:ℕ→ ℂ,
   c 1=-((i*(i+1):ℕ):ℂ)/(2*(a+t)^(i+2)) ∧
   ∀ u:ℂ,u+a≠0→ u-t≠0 →
    1/((u+a)^i*(u-t)^3) =
     1/((a+t)^i*(u-t)^3) -
     (i:ℂ)/((a+t)^(i+1)*(u-t)^2) +
     ((i*(i+1):ℕ):ℂ)/(2*(a+t)^(i+2)*(u-t)) +
     ∑ m∈Finset.Icc 1 i,c m/(u+a)^m:=by
 induction i with
 | zero=>omega
 | succ k ih =>
  cases k with
  | zero =>
   refine ⟨fun m=>if m=1 then -(1:ℂ)/(a+t)^3 else 0,by
    simp only [↓reduceIte,zero_add,mul_two,Nat.cast_add,Nat.cast_one]
    field_simp [hat];ring,fun u hua hut=>?_⟩
   simp only [Finset.Icc_self,Finset.sum_singleton,↓reduceIte,pow_one]
   field_simp [hat,hua,hut]
   ring
  | succ j =>
   obtain ⟨c,hc1,hpf⟩:=ih (by omega)
   set c':ℕ→ ℂ:=fun m =>
    if m=1 then -(((j+2)*(j+3):ℕ):ℂ)/(2*(a+t)^(j+4))
    else c (m-1)
   refine ⟨c',by simp only [c',↓reduceIte],fun u hua hut=>?_⟩
   have hprev:=hpf u hua hut
   have hmul:1/((u+a)^(j+2)*(u-t)^3) =
     (1/((u+a)^(j+1)*(u-t)^3))*(1/(u+a)):=by
    rw [pow_succ];field_simp [hua,hut]
   rw [hmul,hprev]
   have hsum_split:∑ m∈Finset.Icc 1 (j+2),c' m/(u+a)^m =
     c' 1/(u+a)+∑ m∈Finset.Icc 1 (j+1),c m/(u+a)^(m+1):=by
    have h1:Finset.Icc 1 (j+2)=insert 1 (Finset.Icc 2 (j+2)):=by
     ext m;simp only [Finset.mem_Icc,Finset.mem_insert];omega
    rw [h1,Finset.sum_insert (by simp),pow_one]
    congr 1
    refine Finset.sum_bij (fun m _=>m-1) ?_ ?_ ?_ ?_
    ·
     intro m hm;simp only [Finset.mem_Icc] at hm ⊢;omega
    ·
     intro m1 hm1 m2 hm2 heq;simp only [Finset.mem_Icc] at hm1 hm2;omega
    ·
     intro m hm;refine ⟨m+1,?_,by omega⟩;simp only [Finset.mem_Icc] at hm ⊢;omega
    ·
     intro m hm
     simp only [Finset.mem_Icc] at hm
     have hm1:m≠1:=by omega
     have hm2:m-1+1=m:=by omega
     simp [c',hm1,hm2]
   rw [hsum_split]
   have hsum_mul:(∑ m∈Finset.Icc 1 (j+1),c m/(u+a)^m)*(1/(u+a)) =
     ∑ m∈Finset.Icc 1 (j+1),c m/(u+a)^(m+1):=by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _=>?_
    rw [pow_succ];field_simp [hua]
   simp only [add_mul,sub_mul,hsum_mul]
   simp only [c',↓reduceIte]
   have hstep:1/((a+t)^(j+1)*(u-t)^3)*(1/(u+a)) -
     ((j+1:ℕ):ℂ)/((a+t)^(j+2)*(u-t)^2)*(1/(u+a)) +
     (((j+1)*(j+2):ℕ):ℂ)/(2*(a+t)^(j+3)*(u-t))*(1/(u+a)) =
     1/((a+t)^(j+2)*(u-t)^3) -
     ((j+2:ℕ):ℂ)/((a+t)^(j+3)*(u-t)^2) +
     (((j+2)*(j+3):ℕ):ℂ)/(2*(a+t)^(j+4)*(u-t)) +
     -(((j+2)*(j+3):ℕ):ℂ)/(2*(a+t)^(j+4))/(u+a):=by
    push_cast
    field_simp [hat,hua,hut]
    ring
   have hnat3:j+1+2=j+3:=by omega
   have hnat4:j+1+1+2=j+4:=by omega
   have hnat5:j+1+1=j+2:=by omega
   rw [hnat3,hnat4,hnat5]
   push_cast at hstep ⊢
   linear_combination hstep
lemma z116 (i:ℕ) (hi:1 ≤ i) {a:ℝ} (ha:0< a) (t:ℤ) :
  ∫ y:ℝ,(1:ℂ)/((((1/2+a:ℝ):ℂ)+(y:ℂ)*I)^i *
   ((((1/2-(t:ℝ):ℝ):ℂ)+(y:ℂ)*I)^3)) =
  if 1 ≤ t then -((π : ℂ)*((i*(i+1):ℕ):ℂ)/(((t:ℂ)+a)^(i+2))) else 0:=by
 set A:ℝ:=1/2+a
 set B:ℝ:=1/2-(t:ℝ)
 have hA_pos:0< A:=by simp only [A];linarith
 have hA_ne:A≠0:=hA_pos.ne'
 have hB_ne:B≠0:=by
  intro h
  have h1:(2:ℝ)*(t:ℝ)=1:=by simp only [B] at h;linarith
  have h2t:(2*t:ℤ)=1:=by exact_mod_cast h1
  omega
 by_cases hat:(a:ℝ)+(t:ℝ)=0
 ·
  have ht_neg:¬ (1 ≤ t):=by
   intro h1
   have:(1:ℝ) ≤ (t:ℝ):=by exact_mod_cast h1
   linarith
  rw [if_neg ht_neg]
  have hAB:B=A:=by simp only [A,B];linarith
  have hfun:(fun y:ℝ=>(1:ℂ)/(((A:ℂ)+(y:ℂ)*I)^i*((B:ℂ)+(y:ℂ)*I)^3)) =
    fun y:ℝ=>((A:ℂ)+(y:ℂ)*I)⁻¹^(i+3):=by
   funext y;rw [hAB,← pow_add,one_div,inv_pow]
  rw [hfun]
  exact z110 hA_ne (by omega)
 ·
  have hatC:((a:ℂ)+(t:ℂ))≠0:=by exact_mod_cast hat
  obtain ⟨c,hc1,hpf⟩:=z163 i hi hatC
  set K:ℂ:=((i*(i+1):ℕ):ℂ)/(2*((a:ℂ)+(t:ℂ))^(i+2))
  have hsplit:(fun y:ℝ=>(1:ℂ)/(((A:ℂ)+(y:ℂ)*I)^i*((B:ℂ)+(y:ℂ)*I)^3)) =
    fun y:ℝ =>
     ((1/((a:ℂ)+(t:ℂ))^i)*((B:ℂ)+(y:ℂ)*I)⁻¹^3) -
     (((i:ℂ)/((a:ℂ)+(t:ℂ))^(i+1))*((B:ℂ)+(y:ℂ)*I)⁻¹^2) +
     (K*(((B:ℂ)+(y:ℂ)*I)⁻¹ - ((A:ℂ)+(y:ℂ)*I)⁻¹)) +
     ∑ m∈Finset.Icc 2 i,c m*((A:ℂ)+(y:ℂ)*I)⁻¹^m:=by
   funext y
   set u:ℂ:=(1/2:ℂ)+(y:ℂ)*I
   have huA:u+(a:ℂ)=(A:ℂ)+(y:ℂ)*I:=by simp only [u,A];push_cast;ring
   have huB:u-(t:ℂ)=(B:ℂ)+(y:ℂ)*I:=by simp only [u,B];push_cast;ring
   have hneA:u+(a:ℂ)≠0:=by rw [huA];exact z28 hA_ne y
   have hneB:u-(t:ℂ)≠0:=by rw [huB];exact z28 hB_ne y
   have hp:=hpf u hneA hneB
   rw [huA,huB] at hp
   rw [hp]
   have hIcc:Finset.Icc 1 i=insert 1 (Finset.Icc 2 i):=by
    ext m;simp only [Finset.mem_Icc,Finset.mem_insert];omega
   rw [hIcc,Finset.sum_insert (by simp),pow_one,hc1]
   have hsum_eq:∑ m∈Finset.Icc 2 i,c m/((A:ℂ)+(y:ℂ)*I)^m =
     ∑ m∈Finset.Icc 2 i,c m*((A:ℂ)+(y:ℂ)*I)⁻¹^m:=by
    refine Finset.sum_congr rfl fun m _=>?_
    rw [div_eq_mul_inv,inv_pow]
   rw [hsum_eq]
   simp only [K,div_eq_mul_inv,mul_inv,inv_pow]
   ring
  have hint1:Integrable (fun y:ℝ=>(1/((a:ℂ)+(t:ℂ))^i)*((B:ℂ)+(y:ℂ)*I)⁻¹^3):=
   (z105 hB_ne (by omega)).const_mul _
  have hint2:Integrable (fun y:ℝ=>((i:ℂ)/((a:ℂ)+(t:ℂ))^(i+1))*((B:ℂ)+(y:ℂ)*I)⁻¹^2):=
   (z105 hB_ne (by omega)).const_mul _
  have hint3:Integrable (fun y:ℝ=>K*(((B:ℂ)+(y:ℂ)*I)⁻¹ - ((A:ℂ)+(y:ℂ)*I)⁻¹)):=by
   have hdiff:Integrable (fun y:ℝ=>((B:ℂ)+(y:ℂ)*I)⁻¹ - ((A:ℂ)+(y:ℂ)*I)⁻¹):=by
    have hcont:Continuous (fun y:ℝ=>((B:ℂ)+(y:ℂ)*I)⁻¹ - ((A:ℂ)+(y:ℂ)*I)⁻¹):=
     (Continuous.inv₀ (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      (z28 hB_ne)).sub
     (Continuous.inv₀ (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      (z28 hA_ne))
    set m:ℝ:=min |A| |B|
    have hm_pos:0< m:=lt_min (abs_pos.mpr hA_ne) (abs_pos.mpr hB_ne)
    have hdom2:Integrable (fun y:ℝ=>(|A-B| / m)*(m/(m^2+y^2))):=
     (z107 hm_pos).const_mul _
    refine hdom2.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y=>?_)
    have hneA:=z28 hA_ne y
    have hneB:=z28 hB_ne y
    have hsub:((B:ℂ)+(y:ℂ)*I)⁻¹ - ((A:ℂ)+(y:ℂ)*I)⁻¹ =
      ((A-B:ℝ):ℂ)/(((B:ℂ)+(y:ℂ)*I)*((A:ℂ)+(y:ℂ)*I)):=by
     push_cast;field_simp [hneA,hneB];ring
    rw [hsub,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,z135,z135]
    have hmA:m^2+y^2 ≤ A^2+y^2:=by
     have:m^2 ≤ |A|^2:=pow_le_pow_left₀ hm_pos.le (min_le_left _ _) 2
     rw [sq_abs] at this;linarith
    have hmB:m^2+y^2 ≤ B^2+y^2:=by
     have:m^2 ≤ |B|^2:=pow_le_pow_left₀ hm_pos.le (min_le_right _ _) 2
     rw [sq_abs] at this;linarith
    have hmul_ge:m^2+y^2 ≤ Real.sqrt (B^2+y^2)*Real.sqrt (A^2+y^2):=by
     calc
      m^2+y^2
       = Real.sqrt (m^2+y^2)*Real.sqrt (m^2+y^2):=
        (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ Real.sqrt (B^2+y^2)*Real.sqrt (A^2+y^2):=
        mul_le_mul (Real.sqrt_le_sqrt hmB) (Real.sqrt_le_sqrt hmA)
         (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hrhs:|A-B| / m*(m/(m^2+y^2))=|A-B| / (m^2+y^2):=by
     field_simp [hm_pos.ne']
    rw [hrhs]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hmul_ge
   exact hdiff.const_mul K
  have hint4:∀ m∈Finset.Icc 2 i,Integrable (fun y:ℝ=>c m*((A:ℂ)+(y:ℂ)*I)⁻¹^m):=by
   intro m hm
   exact (z105 hA_ne (Finset.mem_Icc.mp hm).1).const_mul _
  have hint_sum:Integrable (fun y:ℝ=>∑ m∈Finset.Icc 2 i,c m*((A:ℂ)+(y:ℂ)*I)⁻¹^m):=
   integrable_finsetSum _ hint4
  have hint12:Integrable (fun y:ℝ =>
    ((1/((a:ℂ)+(t:ℂ))^i)*((B:ℂ)+(y:ℂ)*I)⁻¹^3) -
    (((i:ℂ)/((a:ℂ)+(t:ℂ))^(i+1))*((B:ℂ)+(y:ℂ)*I)⁻¹^2)):=
   hint1.sub hint2
  have hint123:Integrable (fun y:ℝ =>
    ((1/((a:ℂ)+(t:ℂ))^i)*((B:ℂ)+(y:ℂ)*I)⁻¹^3) -
    (((i:ℂ)/((a:ℂ)+(t:ℂ))^(i+1))*((B:ℂ)+(y:ℂ)*I)⁻¹^2) +
    (K*(((B:ℂ)+(y:ℂ)*I)⁻¹ - ((A:ℂ)+(y:ℂ)*I)⁻¹))):=
   hint12.add hint3
  rw [hsplit]
  rw [integral_add hint123 hint_sum]
  rw [integral_add hint12 hint3,integral_sub hint1 hint2]
  rw [integral_const_mul,integral_const_mul,integral_const_mul]
  rw [z110 hB_ne (by omega),
    z110 hB_ne (by omega)]
  rw [integral_finsetSum _ hint4]
  have hsum0:∑ m∈Finset.Icc 2 i,∫ y:ℝ,c m*((A:ℂ)+(y:ℂ)*I)⁻¹^m=0:=by
   refine Finset.sum_eq_zero fun m hm=>?_
   rw [integral_const_mul,z110 hA_ne (Finset.mem_Icc.mp hm).1,mul_zero]
  rw [hsum0,z111 hB_ne hA_ne]
  simp only [mul_zero,sub_zero,zero_add,add_zero,if_pos hA_pos]
  by_cases ht1:1 ≤ t
  ·
   rw [if_pos ht1]
   have hB_neg:¬ (0< B):=by
    have:(1:ℝ) ≤ (t:ℝ):=by exact_mod_cast ht1
    simp only [B];linarith
   rw [if_neg hB_neg]
   simp only [K]
   have hcomm:(t:ℂ)+(a:ℂ)=(a:ℂ)+(t:ℂ):=add_comm _ _
   rw [hcomm]
   push_cast
   field_simp [hatC]
   ring
  ·
   rw [if_neg ht1]
   have hB_pos:0< B:=by
    have:t ≤ 0:=by omega
    have:(t:ℝ) ≤ 0:=by exact_mod_cast this
    simp only [B];linarith
   rw [if_pos hB_pos]
   simp
set_option maxHeartbeats 4000000 in
lemma z112 (i:ℕ) (hi:1 ≤ i) {a:ℝ} (ha:0< a) :
  ∫ y:ℝ,(((1/2+a:ℝ):ℂ)+(y:ℂ)*I)⁻¹^i *
   (2*(π : ℂ)^3*Complex.cos ((π : ℂ)*((1/2:ℂ)+(y:ℂ)*I)) /
    Complex.sin ((π : ℂ)*((1/2:ℂ)+(y:ℂ)*I))^3) =
  -2*(π : ℂ)*∑' t:ℕ,((i*(i+1):ℕ):ℂ)/((((t+1:ℕ):ℂ)+(a:ℂ))^(i+2)):=by
 set F:ℤ→ ℝ→ ℂ:=fun t y =>
  2*((1:ℂ)/((((1/2+a:ℝ):ℂ)+(y:ℂ)*I)^i *
   ((((1/2-(t:ℝ):ℝ):ℂ)+(y:ℂ)*I)^3)))
 have hae:(fun y:ℝ=>(((1/2+a:ℝ):ℂ)+(y:ℂ)*I)⁻¹^i *
   (2*(π : ℂ)^3*Complex.cos ((π : ℂ)*((1/2:ℂ)+(y:ℂ)*I)) /
    Complex.sin ((π : ℂ)*((1/2:ℂ)+(y:ℂ)*I))^3)) =ᵐ[volume]
   fun y:ℝ=>∑' t:ℤ,F t y:=by
  have hne0:∀ᵐ y:ℝ ∂volume,y≠0:=by
   rw [ae_iff];simp
  filter_upwards [hne0] with y hy
  have him:((1/2:ℂ)+(y:ℂ)*I).im≠0:=by simp [hy]
  rw [z281 him,← mul_assoc,mul_comm _ (2:ℂ),mul_assoc,
   ← tsum_mul_left,← tsum_mul_left]
  congr 1;ext t
  have hsub:(1/2:ℂ)+(y:ℂ)*I-(t:ℂ)=(((1/2-(t:ℝ):ℝ):ℂ)+(y:ℂ)*I):=by
   push_cast;ring
  simp only [F]
  rw [hsub]
  simp only [one_div,inv_pow,mul_inv]
 rw [integral_congr_ae hae]
 set A:ℝ:=1/2+a
 have hA_pos:0< A:=by simp only [A];linarith
 have hB_ne:∀ t:ℤ,(1/2-(t:ℝ))≠0:=by
  intro t h
  have:(2*t:ℤ)=1:=by exact_mod_cast (show (2:ℝ)*(t:ℝ)=1 by linarith)
  omega
 have hB_abs_pos:∀ t:ℤ,0 < |1/2-(t:ℝ)|:=fun t=>abs_pos.mpr (hB_ne t)
 have hF_norm_le:∀ (t:ℤ) (y:ℝ),
   ‖F t y‖ ≤ (2/(A^i * |1/2-(t:ℝ)|))*(1/((1/2-(t:ℝ))^2+y^2)):=by
  intro t y
  simp only [F,norm_mul,norm_div,norm_one,norm_pow,norm_ofNat,z135]
  have hA_le:A ≤ Real.sqrt (A^2+y^2):=by
   calc
    A=Real.sqrt (A^2):=(Real.sqrt_sq hA_pos.le).symm
    _ ≤ Real.sqrt (A^2+y^2):=Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
  have hAi:A^i ≤ Real.sqrt (A^2+y^2)^i:=pow_le_pow_left₀ hA_pos.le hA_le i
  have hB_le:|1/2-(t:ℝ)| ≤ Real.sqrt ((1/2-(t:ℝ))^2+y^2):=by
   calc
    |1/2-(t:ℝ)|=Real.sqrt ((1/2-(t:ℝ))^2):=(Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((1/2-(t:ℝ))^2+y^2):=Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
  have hB3:|1/2-(t:ℝ)| * ((1/2-(t:ℝ))^2+y^2) ≤
    Real.sqrt ((1/2-(t:ℝ))^2+y^2)^3:=by
   have hsq:Real.sqrt ((1/2-(t:ℝ))^2+y^2)^2=(1/2-(t:ℝ))^2+y^2:=
    Real.sq_sqrt (by positivity)
   calc
    |1/2-(t:ℝ)| * ((1/2-(t:ℝ))^2+y^2)
     ≤ Real.sqrt ((1/2-(t:ℝ))^2+y^2)*((1/2-(t:ℝ))^2+y^2):=
      mul_le_mul_of_nonneg_right hB_le (by positivity)
    _=Real.sqrt ((1/2-(t:ℝ))^2+y^2)*Real.sqrt ((1/2-(t:ℝ))^2+y^2)^2:=by
      rw [hsq]
    _=Real.sqrt ((1/2-(t:ℝ))^2+y^2)^3:=by ring
  have hprod:A^i * |1/2-(t:ℝ)| * ((1/2-(t:ℝ))^2+y^2) ≤
    Real.sqrt (A^2+y^2)^i*Real.sqrt ((1/2-(t:ℝ))^2+y^2)^3:=by
   rw [mul_assoc]
   exact mul_le_mul hAi hB3 (by positivity) (by positivity)
  have hden_pos:0< A^i * |1/2-(t:ℝ)| * ((1/2-(t:ℝ))^2+y^2):=by
   have h1:0< (1/2-(t:ℝ))^2+y^2:=by
    have:=sq_pos_of_ne_zero (hB_ne t);linarith [sq_nonneg y]
   have h2:=hB_abs_pos t
   positivity
  have hrhs:2/(A^i * |1/2-(t:ℝ)|)*(1/((1/2-(t:ℝ))^2+y^2)) =
    2*(1/(A^i * |1/2-(t:ℝ)| * ((1/2-(t:ℝ))^2+y^2))):=by
   rw [div_mul_div_comm,mul_one,mul_one_div]
  rw [hrhs]
  exact mul_le_mul_of_nonneg_left
   (one_div_le_one_div_of_le hden_pos hprod) (by norm_num)
 have hinv_int:∀ t:ℤ,Integrable (fun y:ℝ=>1/((1/2-(t:ℝ))^2+y^2)):=by
  intro t
  have hb:=hB_abs_pos t
  have h1:=(z107 hb).div_const |1/2-(t:ℝ)|
  refine h1.congr (Filter.Eventually.of_forall fun y=>?_)
  dsimp only
  rw [sq_abs,div_div,mul_comm,← div_div,div_self hb.ne']
 have hF_int:∀ t:ℤ,Integrable (F t):=by
  intro t
  have hcont:Continuous (F t):=by
   refine continuous_const.mul (continuous_const.div ?_ fun y =>
    mul_ne_zero (pow_ne_zero i (z28 hA_pos.ne' y))
     (pow_ne_zero 3 (z28 (hB_ne t) y)))
   exact ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow i).mul
    ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 3)
  exact ((hinv_int t).const_mul _).mono' hcont.aestronglyMeasurable
   (Filter.Eventually.of_forall (hF_norm_le t))
 have hF_sum:Summable (fun t:ℤ=>∫ y:ℝ,‖F t y‖):=by
  have hbound:∀ t:ℤ,∫ y:ℝ,‖F t y‖ ≤ (2*π / A^i)*(1/(1/2-(t:ℝ))^2):=by
   intro t
   have hb:=hB_abs_pos t
   have hle:=integral_mono (hF_int t).norm ((hinv_int t).const_mul _) (hF_norm_le t)
   have hint_val:∫ y:ℝ,(1/((1/2-(t:ℝ))^2+y^2))=π / |1/2-(t:ℝ)|:=by
    have h1:=z113 hb
    have h2:(fun y:ℝ=>1/((1/2-(t:ℝ))^2+y^2)) =
      fun y=>(|1/2-(t:ℝ)| / (|1/2-(t:ℝ)|^2+y^2)) / |1/2-(t:ℝ)|:=by
     funext y
     rw [sq_abs,div_div,mul_comm,← div_div,div_self hb.ne']
    rw [h2,integral_div,h1]
   rw [integral_const_mul,hint_val] at hle
   refine hle.trans_eq ?_
   have hsq:|1/2-(t:ℝ)|^2=(1/2-(t:ℝ))^2:=sq_abs _
   rw [← hsq]
   field_simp [hA_pos.ne',hb.ne']
  have hsum_inv:Summable (fun t:ℤ=>(1:ℝ)/(1/2-(t:ℝ))^2):=by
   have hnat:Summable (fun n:ℕ=>(16:ℝ)/((n:ℝ)+1)^2):=by
    have h:=Real.summable_one_div_nat_pow.mpr (show 1< 2 by omega)
    have hshift:=(summable_nat_add_iff 1).mpr h
    simpa [Nat.cast_add,Nat.cast_one,div_eq_mul_inv] using hshift.mul_left (16:ℝ)
   rw [summable_int_iff_summable_nat_and_neg]
   constructor
   ·
    refine Summable.of_nonneg_of_le (fun n=>by positivity) (fun n=>?_) hnat
    have hge:((n:ℝ)+1)/4 ≤ |1/2-(n:ℝ)|:=by
     rcases n with _ | m
     ·
      norm_num
     ·
      push_cast;rw [abs_of_neg (by linarith)];linarith
    have hsq:((n:ℝ)+1)^2/16 ≤ (1/2-(n:ℝ))^2:=by
     have:=pow_le_pow_left₀ (by positivity) hge 2
     rw [sq_abs] at this;linarith
    have hdiv:(1:ℝ)/(1/2-(n:ℝ))^2 ≤ 1/(((n:ℝ)+1)^2/16):=
     one_div_le_one_div_of_le (by positivity) hsq
    rw [one_div_div] at hdiv
    simpa using hdiv
   ·
    refine Summable.of_nonneg_of_le (fun n=>by positivity) (fun n=>?_) hnat
    have hge:((n:ℝ)+1)/4 ≤ 1/2-((-(n:ℤ):ℤ):ℝ):=by push_cast;linarith
    have hsq:((n:ℝ)+1)^2/16 ≤ (1/2-((-(n:ℤ):ℤ):ℝ))^2:=by
     have:=pow_le_pow_left₀ (by positivity) hge 2;linarith
    have hdiv:(1:ℝ)/(1/2-((-(n:ℤ):ℤ):ℝ))^2 ≤ 1/(((n:ℝ)+1)^2/16):=
     one_div_le_one_div_of_le (by positivity) hsq
    rw [one_div_div] at hdiv
    exact hdiv
  exact Summable.of_nonneg_of_le (fun t=>integral_nonneg fun y=>norm_nonneg _)
   hbound (hsum_inv.mul_left _)
 rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
 have hterm:∀ t:ℤ,∫ y:ℝ,F t y =
   if 1 ≤ t then -2*(π : ℂ)*(((i*(i+1):ℕ):ℂ)/(((t:ℂ)+a)^(i+2))) else 0:=by
  intro t
  simp only [F]
  rw [integral_const_mul,z116 i hi ha t]
  split_ifs <;> ring
 simp_rw [hterm]
 rw [← tsum_mul_left]
 set g:ℤ→ ℂ:=fun t=>-2*(π : ℂ)*(((i*(i+1):ℕ):ℂ)/(((t:ℂ)+a)^(i+2)))
 have heq_tsum:(∑' t:ℤ,if 1 ≤ t then g t else 0)=∑' k:ℕ,g ((k+1:ℕ):ℤ):=by
  have hinj:Function.Injective (fun k:ℕ=>((k+1:ℕ):ℤ)):=by
   intro k1 k2 h
   dsimp only at h
   exact Nat.succ.inj (Int.ofNat.inj h)
  have hsupp:Function.support (fun t:ℤ=>if 1 ≤ t then g t else 0) ⊆
    Set.range (fun k:ℕ=>((k+1:ℕ):ℤ)):=by
   intro t ht
   rw [Function.mem_support] at ht
   have ht1:1 ≤ t:=by by_contra h;rw [if_neg h] at ht;exact ht rfl
   refine ⟨(t-1).toNat,?_⟩
   dsimp only
   omega
  rw [← tsum_subtype_eq_of_support_subset hsupp,tsum_range (fun t:ℤ=>if 1 ≤ t then g t else 0) hinj]
  congr 1;ext k
  rw [if_pos (by omega)]
 rw [heq_tsum]
 congr 1
lemma z52 (z:ℂ) (M:ℕ) :
  Complex.cos (z+(M:ℂ)*(π : ℂ))=(-1:ℂ)^M*Complex.cos z:=by
 induction M with
 | zero=>simp
 | succ k ih =>
  rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,Complex.cos_add_pi,ih,pow_succ]
  ring
lemma z255 (z:ℂ) (M:ℕ) :
  Complex.sin (z+(M:ℂ)*(π : ℂ))=(-1:ℂ)^M*Complex.sin z:=by
 induction M with
 | zero=>simp
 | succ k ih =>
  rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,Complex.sin_add_pi,ih,pow_succ]
  ring
lemma z115_continuous (i M m : ℕ)
    (hsin_half : ∀ y : ℝ,
      Complex.sin ((π : ℂ) * ((1 / 2 : ℂ) + (y : ℂ) * I)) = (Real.cosh (π * y) : ℂ)) :
    Continuous (fun y : ℝ => ((((M : ℂ) + 1 / 2 + (y : ℂ) * I) + (m : ℂ))⁻¹ ^ i) *
      (2 * (π : ℂ)^3 * Complex.cos ((π : ℂ) * ((M : ℂ) + 1 / 2 + (y : ℂ) * I)) /
        Complex.sin ((π : ℂ) * ((M : ℂ) + 1 / 2 + (y : ℂ) * I))^3)) := by
  have hline : Continuous (fun y : ℝ => (M : ℂ) + 1 / 2 + (y : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hshift : Continuous (fun y : ℝ => ((M : ℂ) + 1 / 2 + (y : ℂ) * I) + (m : ℂ)) :=
    hline.add continuous_const
  have hphase : Continuous (fun y : ℝ => (π : ℂ) * ((M : ℂ) + 1 / 2 + (y : ℂ) * I)) :=
    continuous_const.mul hline
  have hshift_ne (y : ℝ) : ((M : ℂ) + 1 / 2 + (y : ℂ) * I) + (m : ℂ) ≠ 0 := by
    intro hz
    have hre := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.natCast_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re] at hre
    have hpos : 0 < (M : ℝ) + 1 / 2 + (m : ℝ) := by
      exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (Nat.cast_nonneg M) (by norm_num)) (Nat.cast_nonneg m)
    exact hpos.ne' hre
  have hsin_ne (y : ℝ) : Complex.sin ((π : ℂ) * ((M : ℂ) + 1 / 2 + (y : ℂ) * I))^3 ≠ 0 := by
    have harg : (π : ℂ) * ((M : ℂ) + 1 / 2 + (y : ℂ) * I) =
        (π : ℂ) * ((1 / 2 : ℂ) + (y : ℂ) * I) + (M : ℂ) * (π : ℂ) := by ring
    rw [harg, z255, hsin_half]
    exact pow_ne_zero 3 (mul_ne_zero (pow_ne_zero M (by norm_num))
      (Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'))
  have hnum : Continuous (fun y : ℝ => 2 * (π : ℂ)^3 *
      Complex.cos ((π : ℂ) * ((M : ℂ) + 1 / 2 + (y : ℂ) * I))) :=
    continuous_const.mul (Complex.continuous_cos.comp hphase)
  have hden : Continuous (fun y : ℝ =>
      Complex.sin ((π : ℂ) * ((M : ℂ) + 1 / 2 + (y : ℂ) * I))^3) :=
    (Complex.continuous_sin.comp hphase).pow 3
  exact ((hshift.inv₀ hshift_ne).pow i).mul (hnum.div hden hsin_ne)

set_option maxHeartbeats 8000000 in
theorem z115 (i:ℕ) (hi:1 ≤ i) (M m:ℕ) (hm:0< m) :
  Integrable (fun y:ℝ =>
   ((((M:ℂ)+1/2+(y:ℂ)*I)+(m:ℂ))⁻¹^i) *
    (2*(π : ℂ)^3*Complex.cos ((π : ℂ)*((M:ℂ)+1/2+(y:ℂ)*I)) /
     Complex.sin ((π : ℂ)*((M:ℂ)+1/2+(y:ℂ)*I))^3)) ∧
  ∫ y:ℝ,((((M:ℂ)+1/2+(y:ℂ)*I)+(m:ℂ))⁻¹^i) *
   (2*(π : ℂ)^3*Complex.cos ((π : ℂ)*((M:ℂ)+1/2+(y:ℂ)*I)) /
    Complex.sin ((π : ℂ)*((M:ℂ)+1/2+(y:ℂ)*I))^3) =
  -2*(π : ℂ)*∑' t:ℕ,((i*(i+1):ℕ):ℂ)/((((M+t+1:ℕ):ℂ)+(m:ℂ))^(i+2)):=by
 have ha:(0:ℝ)< (M+m:ℕ):=Nat.cast_pos.mpr (by omega)
 have h0:=z112 i hi ha
 have hsin_half:∀ y:ℝ,
   Complex.sin ((π : ℂ)*((1/2:ℂ)+(y:ℂ)*I))=(Real.cosh (π*y):ℂ):=by
  intro y
  rw [show (π : ℂ)*((1/2:ℂ)+(y:ℂ)*I)=(π : ℂ)/2+((π*y:ℝ):ℂ)*I by
   push_cast;ring]
  rw [Complex.sin_add,Complex.sin_pi_div_two,Complex.cos_pi_div_two,one_mul,zero_mul,add_zero,
   Complex.cos_mul_I,Complex.ofReal_cosh]
 have hcos_half:∀ y:ℝ,
   Complex.cos ((π : ℂ)*((1/2:ℂ)+(y:ℂ)*I))=-((Real.sinh (π*y):ℂ)*I):=by
  intro y
  rw [show (π : ℂ)*((1/2:ℂ)+(y:ℂ)*I)=(π : ℂ)/2+((π*y:ℝ):ℂ)*I by
   push_cast;ring]
  rw [Complex.cos_add,Complex.sin_pi_div_two,Complex.cos_pi_div_two,one_mul,zero_mul,zero_sub,
   Complex.sin_mul_I,Complex.ofReal_sinh]
 have htrig:∀ y:ℝ,
   Complex.cos ((π : ℂ)*((M:ℂ)+1/2+(y:ℂ)*I)) /
    Complex.sin ((π : ℂ)*((M:ℂ)+1/2+(y:ℂ)*I))^3 =
   Complex.cos ((π : ℂ)*((1/2:ℂ)+(y:ℂ)*I)) /
    Complex.sin ((π : ℂ)*((1/2:ℂ)+(y:ℂ)*I))^3:=by
  intro y
  have harg:(π : ℂ)*((M:ℂ)+1/2+(y:ℂ)*I) =
    (π : ℂ)*((1/2:ℂ)+(y:ℂ)*I)+(M:ℂ)*(π : ℂ):=by ring
  rw [harg,z52,z255]
  rw [mul_pow,← pow_mul]
  have hsign:(-1:ℂ)^(M*3)=(-1:ℂ)^M:=by
   have h2:(-1:ℂ)^(2*M)=1:=by rw [pow_mul];norm_num
   calc
    (-1:ℂ)^(M*3)=(-1:ℂ)^(2*M+M):=by congr 1;omega
    _=(-1:ℂ)^(2*M)*(-1:ℂ)^M:=pow_add _ _ _
    _=(-1:ℂ)^M:=by rw [h2,one_mul]
  rw [hsign]
  have hne:(-1:ℂ)^M≠0:=pow_ne_zero M (by norm_num)
  field_simp [hne]
 constructor
 ·
  have hcont := z115_continuous i M m hsin_half
  refine (integrable_inv_one_add_sq.const_mul (8*π^3)).mono' hcont.aestronglyMeasurable
   (Filter.Eventually.of_forall fun y=>?_)
  rw [mul_div_assoc,htrig y,hcos_half y,hsin_half y]
  simp only [norm_mul,norm_pow,norm_inv,norm_div,norm_neg,Complex.norm_I,mul_one,
   norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,
   abs_of_pos (Real.cosh_pos _)]
  have hinv_le:‖((M:ℂ)+1/2+(y:ℂ)*I)+(m:ℂ)‖⁻¹ ≤ 1:=by
   refine inv_le_one_of_one_le₀ ?_
   have hre:(1:ℝ) ≤ (((M:ℂ)+1/2+(y:ℂ)*I)+(m:ℂ)).re:=by
    simp only [Complex.add_re,Complex.natCast_re,Complex.div_ofNat_re,Complex.one_re,
     Complex.mul_re,Complex.ofReal_re,Complex.I_re,mul_zero,Complex.ofReal_im,Complex.I_im,
     mul_one,sub_self,add_zero]
    have:(1:ℝ) ≤ m:=by exact_mod_cast hm
    linarith [Nat.cast_nonneg (α:=ℝ) M]
   exact hre.trans (Complex.re_le_norm _)
  have hpow_le:(‖((M:ℂ)+1/2+(y:ℂ)*I)+(m:ℂ)‖⁻¹)^i ≤ 1:=
   pow_le_one₀ (inv_nonneg.mpr (norm_nonneg _)) hinv_le
  have hsinh_le:|Real.sinh (π*y)| ≤ Real.cosh (π*y):=by
   rw [Real.sinh_eq,Real.cosh_eq,abs_div]
   rw [show |(2:ℝ)|=2 by norm_num]
   refine div_le_div_of_nonneg_right ?_ two_pos.le
   rw [abs_le];constructor <;> linarith [Real.exp_pos (π*y),Real.exp_pos (-(π*y))]
  have hcosh_ge:(1+|y|)/2 ≤ Real.cosh (π*y):=by
   rw [← Real.cosh_abs,Real.cosh_eq]
   have h1:1+|π*y| ≤ Real.exp |π*y|:=by linarith [Real.add_one_le_exp |π*y|]
   have h2:|y| ≤ |π*y|:=by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    nlinarith [Real.two_le_pi,abs_nonneg y]
   linarith [Real.exp_pos (-|π*y|)]
  have hcosh_sq:1+y^2 ≤ 4*Real.cosh (π*y)^2:=by
   have hsq:((1+|y|)/2)^2 ≤ Real.cosh (π*y)^2:=
    pow_le_pow_left₀ (by positivity) hcosh_ge 2
   have habs2:|y|^2=y^2:=sq_abs y
   nlinarith [abs_nonneg y,hsq,habs2]
  have htrig_le:|Real.sinh (π*y)| / Real.cosh (π*y)^3 ≤ 4*(1+y^2)⁻¹:=by
   have hcpos:=Real.cosh_pos (π*y)
   calc
    |Real.sinh (π*y)| / Real.cosh (π*y)^3
     ≤ Real.cosh (π*y)/Real.cosh (π*y)^3:=
      div_le_div_of_nonneg_right hsinh_le (by positivity)
    _=1/Real.cosh (π*y)^2:=by field_simp [hcpos.ne']
    _ ≤ 1/((1+y^2)/4):=one_div_le_one_div_of_le (by positivity) (by linarith)
    _=4*(1+y^2)⁻¹:=by field_simp
  calc
   ‖((M:ℂ)+1/2+(y:ℂ)*I)+(m:ℂ)‖⁻¹^i *
      (2*π^3*(|Real.sinh (π*y)| / Real.cosh (π*y)^3))
    ≤ 1*(2*π^3*(4*(1+y^2)⁻¹)):=
     mul_le_mul hpow_le (mul_le_mul_of_nonneg_left htrig_le (by positivity))
      (by positivity) zero_le_one
   _=8*π^3*(1+y^2)⁻¹:=by ring
 ·
  convert h0 using 2
  ·
   ext y
   rw [mul_div_assoc,htrig y,← mul_div_assoc]
   congr 2
   push_cast;ring
  ·
   congr 1;ext t
   congr 2
   push_cast;ring
end Z3
end PolylogZudilin
