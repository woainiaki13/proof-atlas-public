import Mathlib.Data.Int.Basic
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-
Erdős 840. Lower bound via the digit construction of Will Howe,
Grant Huffman, Jensen Kohlmeyer and Liam Kruer.
Source and original formalization assisted by OpenAI Codex
https://github.com/Ghuffy1/Erdos840/blob/8814a1ad1731b0eff3a4da746f4aab1c533fe97b/Erdos840.lean
Mathematical precedent by Cinna Davis
https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-819-quasi-sidon
This adaptation retains the lower bound argument, splits the development
into modules for version 4.36, and uses a one-point distribution.
The upper bound, extremum and numerical search are not needed.
Original authors retain their rights. The Apache license printed in
Intervals applies to the Formal Conjectures material as in the source.
-/
/-
IsQuasiSidonConstant adapted from FormalConjectures/ErdosProblems/840.lean
Copyright 2026 The Formal Conjectures Authors. Apache License 2.0.
                                 APACHE LICENSE
                           VERSION 2.0, JANUARY 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. DEFINITIONS.

      “LICENSE” SHALL MEAN THE TERMS AND CONDITIONS FOR USE, REPRODUCTION,
      AND DISTRIBUTION AS DEFINED BY SECTIONS 1 THROUGH 9 OF THIS DOCUMENT.

      “LICENSOR” SHALL MEAN THE COPYRIGHT OWNER OR ENTITY AUTHORIZED BY
      THE COPYRIGHT OWNER THAT IS GRANTING THE LICENSE.

      “LEGAL ENTITY” SHALL MEAN THE UNION OF THE ACTING ENTITY AND ALL
      OTHER ENTITIES THAT CONTROL, ARE CONTROLLED BY, OR ARE UNDER COMMON
      CONTROL WITH THAT ENTITY. FOR THE PURPOSES OF THIS DEFINITION,
      “CONTROL” MEANS (I) THE POWER, DIRECT OR INDIRECT, TO CAUSE THE
      DIRECTION OR MANAGEMENT OF SUCH ENTITY, WHETHER BY CONTRACT OR
      OTHERWISE, OR (II) OWNERSHIP OF FIFTY PERCENT (50 %) OR MORE OF THE
      OUTSTANDING SHARES, OR (III) BENEFICIAL OWNERSHIP OF SUCH ENTITY.

      “YOU” (OR “YOUR”) SHALL MEAN AN INDIVIDUAL OR LEGAL ENTITY
      EXERCISING PERMISSIONS GRANTED BY THIS LICENSE.

      “SOURCE” FORM SHALL MEAN THE PREFERRED FORM FOR MAKING MODIFICATIONS,
      INCLUDING BUT NOT LIMITED TO SOFTWARE SOURCE CODE, DOCUMENTATION
      SOURCE, AND CONFIGURATION FILES.

      “OBJECT” FORM SHALL MEAN ANY FORM RESULTING FROM MECHANICAL
      TRANSFORMATION OR TRANSLATION OF A SOURCE FORM, INCLUDING BUT
      NOT LIMITED TO COMPILED OBJECT CODE, GENERATED DOCUMENTATION,
      AND CONVERSIONS TO OTHER MEDIA TYPES.

      “WORK” SHALL MEAN THE WORK OF AUTHORSHIP, WHETHER IN SOURCE OR
      OBJECT FORM, MADE AVAILABLE UNDER THE LICENSE, AS INDICATED BY A
      COPYRIGHT NOTICE THAT IS INCLUDED IN OR ATTACHED TO THE WORK
      (AN EXAMPLE IS PROVIDED IN THE APPENDIX BELOW).

      “DERIVATIVE WORKS” SHALL MEAN ANY WORK, WHETHER IN SOURCE OR OBJECT
      FORM, THAT IS BASED ON (OR DERIVED FROM) THE WORK AND FOR WHICH THE
      EDITORIAL REVISIONS, ANNOTATIONS, ELABORATIONS, OR OTHER MODIFICATIONS
      REPRESENT, AS A WHOLE, AN ORIGINAL WORK OF AUTHORSHIP. FOR THE PURPOSES
      OF THIS LICENSE, DERIVATIVE WORKS SHALL NOT INCLUDE WORKS THAT REMAIN
      SEPARABLE FROM, OR MERELY LINK (OR BIND BY NAME) TO THE INTERFACES OF,
      THE WORK AND DERIVATIVE WORKS THEREOF.

      “CONTRIBUTION” SHALL MEAN ANY WORK OF AUTHORSHIP, INCLUDING
      THE ORIGINAL VERSION OF THE WORK AND ANY MODIFICATIONS OR ADDITIONS
      TO THAT WORK OR DERIVATIVE WORKS THEREOF, THAT IS INTENTIONALLY
      SUBMITTED TO LICENSOR FOR INCLUSION IN THE WORK BY THE COPYRIGHT OWNER
      OR BY AN INDIVIDUAL OR LEGAL ENTITY AUTHORIZED TO SUBMIT ON BEHALF OF
      THE COPYRIGHT OWNER. FOR THE PURPOSES OF THIS DEFINITION, “SUBMITTED”
      MEANS ANY FORM OF ELECTRONIC, VERBAL, OR WRITTEN COMMUNICATION SENT
      TO THE LICENSOR OR ITS REPRESENTATIVES, INCLUDING BUT NOT LIMITED TO
      COMMUNICATION ON ELECTRONIC MAILING LISTS, SOURCE CODE CONTROL SYSTEMS,
      AND ISSUE TRACKING SYSTEMS THAT ARE MANAGED BY, OR ON BEHALF OF, THE
      LICENSOR FOR THE PURPOSE OF DISCUSSING AND IMPROVING THE WORK, BUT
      EXCLUDING COMMUNICATION THAT IS CONSPICUOUSLY MARKED OR OTHERWISE
      DESIGNATED IN WRITING BY THE COPYRIGHT OWNER AS “NOT A CONTRIBUTION.”

      “CONTRIBUTOR” SHALL MEAN LICENSOR AND ANY INDIVIDUAL OR LEGAL ENTITY
      ON BEHALF OF WHOM A CONTRIBUTION HAS BEEN RECEIVED BY LICENSOR AND
      SUBSEQUENTLY INCORPORATED WITHIN THE WORK.

   2. GRANT OF COPYRIGHT LICENSE. SUBJECT TO THE TERMS AND CONDITIONS OF
      THIS LICENSE, EACH CONTRIBUTOR HEREBY GRANTS TO YOU A PERPETUAL,
      WORLDWIDE, NON-EXCLUSIVE, NO-CHARGE, ROYALTY-FREE, IRREVOCABLE
      COPYRIGHT LICENSE TO REPRODUCE, PREPARE DERIVATIVE WORKS OF,
      PUBLICLY DISPLAY, PUBLICLY PERFORM, SUBLICENSE, AND DISTRIBUTE THE
      WORK AND SUCH DERIVATIVE WORKS IN SOURCE OR OBJECT FORM.

   3. GRANT OF PATENT LICENSE. SUBJECT TO THE TERMS AND CONDITIONS OF
      THIS LICENSE, EACH CONTRIBUTOR HEREBY GRANTS TO YOU A PERPETUAL,
      WORLDWIDE, NON-EXCLUSIVE, NO-CHARGE, ROYALTY-FREE, IRREVOCABLE
      (EXCEPT AS STATED IN THIS SECTION) PATENT LICENSE TO MAKE, HAVE MADE,
      USE, OFFER TO SELL, SELL, IMPORT, AND OTHERWISE TRANSFER THE WORK,
      WHERE SUCH LICENSE APPLIES ONLY TO THOSE PATENT CLAIMS LICENSABLE
      BY SUCH CONTRIBUTOR THAT ARE NECESSARILY INFRINGED BY THEIR
      CONTRIBUTION(S) ALONE OR BY COMBINATION OF THEIR CONTRIBUTION(S)
      WITH THE WORK TO WHICH SUCH CONTRIBUTION(S) WAS SUBMITTED. IF YOU
      INSTITUTE PATENT LITIGATION AGAINST ANY ENTITY (INCLUDING A
      CROSS-CLAIM OR COUNTERCLAIM IN A LAWSUIT) ALLEGING THAT THE WORK
      OR A CONTRIBUTION INCORPORATED WITHIN THE WORK CONSTITUTES DIRECT
      OR CONTRIBUTORY PATENT INFRINGEMENT, THEN ANY PATENT LICENSES
      GRANTED TO YOU UNDER THIS LICENSE FOR THAT WORK SHALL TERMINATE
      AS OF THE DATE SUCH LITIGATION IS FILED.

   4. REDISTRIBUTION. YOU MAY REPRODUCE AND DISTRIBUTE COPIES OF THE
      WORK OR DERIVATIVE WORKS THEREOF IN ANY MEDIUM, WITH OR WITHOUT
      MODIFICATIONS, AND IN SOURCE OR OBJECT FORM, PROVIDED THAT YOU
      MEET THE FOLLOWING CONDITIONS:

      (A) YOU MUST GIVE ANY OTHER RECIPIENTS OF THE WORK OR
          DERIVATIVE WORKS A COPY OF THIS LICENSE; AND

      (B) YOU MUST CAUSE ANY MODIFIED FILES TO CARRY PROMINENT NOTICES
          STATING THAT YOU CHANGED THE FILES; AND

      (C) YOU MUST RETAIN, IN THE SOURCE FORM OF ANY DERIVATIVE WORKS
          THAT YOU DISTRIBUTE, ALL COPYRIGHT, PATENT, TRADEMARK, AND
          ATTRIBUTION NOTICES FROM THE SOURCE FORM OF THE WORK,
          EXCLUDING THOSE NOTICES THAT DO NOT PERTAIN TO ANY PART OF
          THE DERIVATIVE WORKS; AND

      (D) IF THE WORK INCLUDES A “NOTICE” TEXT FILE AS PART OF ITS
          DISTRIBUTION, THEN ANY DERIVATIVE WORKS THAT YOU DISTRIBUTE MUST
          INCLUDE A READABLE COPY OF THE ATTRIBUTION NOTICES CONTAINED
          WITHIN SUCH NOTICE FILE, EXCLUDING THOSE NOTICES THAT DO NOT
          PERTAIN TO ANY PART OF THE DERIVATIVE WORKS, IN AT LEAST ONE
          OF THE FOLLOWING PLACES: WITHIN A NOTICE TEXT FILE DISTRIBUTED
          AS PART OF THE DERIVATIVE WORKS; WITHIN THE SOURCE FORM OR
          DOCUMENTATION, IF PROVIDED ALONG WITH THE DERIVATIVE WORKS; OR,
          WITHIN A DISPLAY GENERATED BY THE DERIVATIVE WORKS, IF AND
          WHEREVER SUCH THIRD-PARTY NOTICES NORMALLY APPEAR. THE CONTENTS
          OF THE NOTICE FILE ARE FOR INFORMATIONAL PURPOSES ONLY AND
          DO NOT MODIFY THE LICENSE. YOU MAY ADD YOUR OWN ATTRIBUTION
          NOTICES WITHIN DERIVATIVE WORKS THAT YOU DISTRIBUTE, ALONGSIDE
          OR AS AN ADDENDUM TO THE NOTICE TEXT FROM THE WORK, PROVIDED
          THAT SUCH ADDITIONAL ATTRIBUTION NOTICES CANNOT BE CONSTRUED
          AS MODIFYING THE LICENSE.

      YOU MAY ADD YOUR OWN COPYRIGHT STATEMENT TO YOUR MODIFICATIONS AND
      MAY PROVIDE ADDITIONAL OR DIFFERENT LICENSE TERMS AND CONDITIONS
      FOR USE, REPRODUCTION, OR DISTRIBUTION OF YOUR MODIFICATIONS, OR
      FOR ANY SUCH DERIVATIVE WORKS AS A WHOLE, PROVIDED YOUR USE,
      REPRODUCTION, AND DISTRIBUTION OF THE WORK OTHERWISE COMPLIES WITH
      THE CONDITIONS STATED IN THIS LICENSE.

   5. SUBMISSION OF CONTRIBUTIONS. UNLESS YOU EXPLICITLY STATE OTHERWISE,
      ANY CONTRIBUTION INTENTIONALLY SUBMITTED FOR INCLUSION IN THE WORK
      BY YOU TO THE LICENSOR SHALL BE UNDER THE TERMS AND CONDITIONS OF
      THIS LICENSE, WITHOUT ANY ADDITIONAL TERMS OR CONDITIONS.
      NOTWITHSTANDING THE ABOVE, NOTHING HEREIN SHALL SUPERSEDE OR MODIFY
      THE TERMS OF ANY SEPARATE LICENSE AGREEMENT YOU MAY HAVE EXECUTED
      WITH LICENSOR REGARDING SUCH CONTRIBUTIONS.

   6. TRADEMARKS. THIS LICENSE DOES NOT GRANT PERMISSION TO USE THE TRADE
      NAMES, TRADEMARKS, SERVICE MARKS, OR PRODUCT NAMES OF THE LICENSOR,
      EXCEPT AS REQUIRED FOR REASONABLE AND CUSTOMARY USE IN DESCRIBING THE
      ORIGIN OF THE WORK AND REPRODUCING THE CONTENT OF THE NOTICE FILE.

   7. DISCLAIMER OF WARRANTY. UNLESS REQUIRED BY APPLICABLE LAW OR
      AGREED TO IN WRITING, LICENSOR PROVIDES THE WORK (AND EACH
      CONTRIBUTOR PROVIDES ITS CONTRIBUTIONS) ON AN “AS IS” BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, EITHER EXPRESS OR
      IMPLIED, INCLUDING, WITHOUT LIMITATION, ANY WARRANTIES OR CONDITIONS
      OF TITLE, NON-INFRINGEMENT, MERCHANTABILITY, OR FITNESS FOR A
      PARTICULAR PURPOSE. YOU ARE SOLELY RESPONSIBLE FOR DETERMINING THE
      APPROPRIATENESS OF USING OR REDISTRIBUTING THE WORK AND ASSUME ANY
      RISKS ASSOCIATED WITH YOUR EXERCISE OF PERMISSIONS UNDER THIS LICENSE.

   8. LIMITATION OF LIABILITY. IN NO EVENT AND UNDER NO LEGAL THEORY,
      WHETHER IN TORT (INCLUDING NEGLIGENCE), CONTRACT, OR OTHERWISE,
      UNLESS REQUIRED BY APPLICABLE LAW (SUCH AS DELIBERATE AND GROSSLY
      NEGLIGENT ACTS) OR AGREED TO IN WRITING, SHALL ANY CONTRIBUTOR BE
      LIABLE TO YOU FOR DAMAGES, INCLUDING ANY DIRECT, INDIRECT, SPECIAL,
      INCIDENTAL, OR CONSEQUENTIAL DAMAGES OF ANY CHARACTER ARISING AS A
      RESULT OF THIS LICENSE OR OUT OF THE USE OR INABILITY TO USE THE
      WORK (INCLUDING BUT NOT LIMITED TO DAMAGES FOR LOSS OF GOODWILL,
      WORK STOPPAGE, COMPUTER FAILURE OR MALFUNCTION, OR ANY AND ALL
      OTHER COMMERCIAL DAMAGES OR LOSSES), EVEN IF SUCH CONTRIBUTOR
      HAS BEEN ADVISED OF THE POSSIBILITY OF SUCH DAMAGES.

   9. ACCEPTING WARRANTY OR ADDITIONAL LIABILITY. WHILE REDISTRIBUTING
      THE WORK OR DERIVATIVE WORKS THEREOF, YOU MAY CHOOSE TO OFFER,
      AND CHARGE A FEE FOR, ACCEPTANCE OF SUPPORT, WARRANTY, INDEMNITY,
      OR OTHER LIABILITY OBLIGATIONS AND/OR RIGHTS CONSISTENT WITH THIS
      LICENSE. HOWEVER, IN ACCEPTING SUCH OBLIGATIONS, YOU MAY ACT ONLY
      ON YOUR OWN BEHALF AND ON YOUR SOLE RESPONSIBILITY, NOT ON BEHALF
      OF ANY OTHER CONTRIBUTOR, AND ONLY IF YOU AGREE TO INDEMNIFY,
      DEFEND, AND HOLD EACH CONTRIBUTOR HARMLESS FOR ANY LIABILITY
      INCURRED BY, OR CLAIMS ASSERTED AGAINST, SUCH CONTRIBUTOR BY REASON
      OF YOUR ACCEPTING ANY SUCH WARRANTY OR ADDITIONAL LIABILITY.

   END OF TERMS AND CONDITIONS

   APPENDIX: HOW TO APPLY THE APACHE LICENSE TO YOUR WORK.

      TO APPLY THE APACHE LICENSE TO YOUR WORK, ATTACH THE FOLLOWING
      BOILERPLATE NOTICE, WITH THE FIELDS ENCLOSED BY BRACKETS “[]”
      REPLACED WITH YOUR OWN IDENTIFYING INFORMATION. (DON'T INCLUDE
      THE BRACKETS!)  THE TEXT SHOULD BE ENCLOSED IN THE APPROPRIATE
      COMMENT SYNTAX FOR THE FILE FORMAT. WE ALSO RECOMMEND THAT A
      FILE OR CLASS NAME AND DESCRIPTION OF PURPOSE BE INCLUDED ON THE
      SAME “PRINTED PAGE” AS THE COPYRIGHT NOTICE FOR EASIER
      IDENTIFICATION WITHIN THIRD-PARTY ARCHIVES.

   COPYRIGHT [YYYY] [NAME OF COPYRIGHT OWNER]

   LICENSED UNDER THE APACHE LICENSE, VERSION 2.0 (THE “LICENSE”);
   YOU MAY NOT USE THIS FILE EXCEPT IN COMPLIANCE WITH THE LICENSE.
   YOU MAY OBTAIN A COPY OF THE LICENSE AT

       http://www.apache.org/licenses/LICENSE-2.0

   UNLESS REQUIRED BY APPLICABLE LAW OR AGREED TO IN WRITING, SOFTWARE
   DISTRIBUTED UNDER THE LICENSE IS DISTRIBUTED ON AN “AS IS” BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, EITHER EXPRESS OR IMPLIED.
   SEE THE LICENSE FOR THE SPECIFIC LANGUAGE GOVERNING PERMISSIONS AND
   LIMITATIONS UNDER THE LICENSE.
-/

open Finset Filter Asymptotics
open scoped Pointwise Topology
noncomputable section
namespace Erdos840

def IsQuasiSidonConstant (c : ℝ) : Prop :=
  ∃ A : ℕ → Finset ℕ, (∀ N, A N ⊆ Finset.Icc 1 N) ∧
    (fun N ↦ (#(A N) : ℝ)) ~[atTop] (fun N ↦ c * Real.sqrt N) ∧
    (fun N ↦ (#(A N + A N) : ℝ)) ~[atTop] (fun N ↦ ((#(A N)).choose 2 : ℝ))

theorem two_orders (A : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    2 * ∑ s ∈ A + A, w s ≤
    (∑ a ∈ A, ∑ b ∈ A, w (a+b)) + ∑ a ∈ A, w (a+a) := by
  let U := (A ×ˢ A).filter fun p => p.1 ≤ p.2
  let add : ℕ × ℕ → ℕ := fun p => p.1 + p.2
  have hu : U.image add = A + A := by
    ext s
    constructor
    · rintro h
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hab).1
      exact mem_add.mpr ⟨a,ha,b,hb,rfl⟩
    · intro h
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp h
      rcases le_total a b with hab | hba
      · exact mem_image.mpr ⟨(a,b), mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hab⟩,rfl⟩
      · exact mem_image.mpr ⟨(b,a), mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,hba⟩,add_comm b a⟩
  have h := sum_image_le_of_nonneg (s:=U) (g:=add) (f:=w) (fun u _ => hw u)
  rw [hu] at h
  unfold U at h
  rw [sum_filter, sum_product] at h
  change ∑ s ∈ A+A, w s ≤ ∑ a ∈ A, ∑ b ∈ A, if a ≤ b then w (a+b) else 0 at h
  have h' := h
  rw [sum_comm] at h'
  rw [two_mul]
  refine (add_le_add h h').trans (le_of_eq ?_)
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  have diag : (∑ b ∈ A, if a=b then w (a+a) else 0) = w (a+a) := by simp [ha]
  rw [← diag, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [add_comm b a]
  rcases lt_trichotomy a b with l|e|g
  · simp [l.le,not_le.mpr l,l.ne]
  · simp [e]
  · simp [g.le,not_le.mpr g,g.ne']

def loss (A : Finset ℕ) : ℝ :=
  (A.card : ℝ)^2 + A.card - 2 * ((A+A).card : ℝ)

theorem loss_nonneg (A : Finset ℕ) : 0 ≤ loss A := by
  have hh := two_orders A (fun _ => 1) (fun _ => zero_le_one)
  simp only [sum_const, nsmul_eq_mul, mul_one] at hh
  unfold loss
  nlinarith

end Erdos840
end
namespace Erdos840.Decoder

theorem unwrap {x y t e k : ℤ} (ht : 0 < t) (hy : 0 ≤ y ∧ y < t)
    (hi : 0 ≤ x + e ∧ x + e < t) (he : y - x = e + k*t) : y = x + e := by
  rcases lt_trichotomy k 0 with hk|hk|hk
  · have h := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) ht.le
    linarith
  · rw [hk] at he
    linarith
  · have h := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) ht.le
    linarith

theorem split_places {b r r' z z' : ℤ} (hb : 0 < b)
    (hz : 0 ≤ z ∧ z < b) (hz' : 0 ≤ z' ∧ z' < b)
    (h : b*r + z = b*r' + z') : r = r' ∧ z = z' := by
  have hzz : z' = z + 0 := unwrap (k:=r-r') hb hz' (by omega) (by linarith)
  have he : b*r = b*r' := by omega
  exact ⟨mul_left_cancel₀ hb.ne' he,by omega⟩

theorem rank_and_sum {b j J s S v V w W c C u U : ℤ}
    (hb : 0 < b) (hv : 10 ≤ v ∧ v ≤ b-11) (hV : 10 ≤ V ∧ V ≤ b-11)
    (hw : 10 ≤ w ∧ w ≤ b-11) (hW : 10 ≤ W ∧ W ≤ b-11)
    (hc : 0 ≤ c ∧ c ≤ 1) (hC : 0 ≤ C ∧ C ≤ 1)
    (hu : 0 ≤ u ∧ u ≤ 1) (hU : 0 ≤ U ∧ U ≤ 1)
    (hrank : b*j + v + u = b*J + V + U)
    (hlead : b*s + v + w + c = b*S + V + W + C) :
    j = J ∧ s = S ∧ v+u = V+U ∧ -1 ≤ V-v ∧ V-v ≤ 1 ∧ -2 ≤ W-w ∧ W-w ≤ 2 := by
  obtain ⟨hj,huv⟩ := split_places (r:=j) (r':=J) (z:=v+u) (z':=V+U)
    hb (by omega) (by omega) (by omega)
  obtain ⟨hs,_⟩ := split_places (r:=s) (r':=S) (z:=w+c-u) (z':=W+C-U)
    hb (by omega) (by omega) (by omega)
  subst S
  exact ⟨hj,rfl,huv,by omega,by omega,by omega,by omega⟩

theorem bin_gap {Q T q x y i j r k e a : ℤ}
    (hQ : 0 < Q) (hT : 0 < T) (hq : Q ≤ q)
    (hi : i*(Q*T) ≤ q*x ∧ q*x < (i+1)*(Q*T))
    (hj : j*(Q*T) ≤ q*y ∧ q*y < (j+1)*(Q*T))
    (hr : y-x = r*T) (hk : j-i = e+k*q) (he : -a ≤ e ∧ e ≤ a)
    (hx : a*T ≤ x ∧ x+a*T < Q*T) (hy : 0 ≤ y ∧ y < Q*T) :
    -(a*T) ≤ y-x ∧ y-x ≤ a*T := by
  have hqp : 0 < q := hQ.trans_le hq
  have ha : 0 ≤ a := by omega
  have h1 := congrArg (fun z : ℤ => q*z) hr
  have h2 := congrArg (fun z : ℤ => z*(Q*T)) hk

  have pos : 0 < Q*T := by positivity
  have h3 := mul_le_mul_of_nonneg_right he.2 pos.le
  have h4 := mul_le_mul_of_nonneg_right he.1 pos.le
  have h5 := mul_le_mul_of_nonneg_right hq
    (show 0 ≤ (a+1)*T by positivity)
  have hbound : -a ≤ r-k*Q ∧ r-k*Q ≤ a := by
    constructor
    · by_contra! h
      have h6 := mul_le_mul_of_nonneg_right (show r-k*Q ≤ -a-1 by omega)
        (show 0 ≤ q*T by positivity)
      linarith only [hi.1,hj.2,hi.2,hj.1,h1,h2,h4,h5,h6]
    · by_contra! h
      have h6 := mul_le_mul_of_nonneg_right (show a+1 ≤ r-k*Q by omega)
        (show 0 ≤ q*T by positivity)
      linarith only [hi.1,hj.2,hi.2,hj.1,h1,h2,h3,h5,h6]
  have hlow := mul_le_mul_of_nonneg_right hbound.1 hT.le
  have hhigh := mul_le_mul_of_nonneg_right hbound.2 hT.le
  have hu := unwrap (x:=x) (e:=(r-k*Q)*T) (k:=k) pos hy
    (by constructor <;> linarith) (by linarith)
  constructor <;> linarith only [hu,hlow,hhigh]

theorem pair_carry {x y X Y t k h a u U : ℤ} (ht : 0 < t)
    (hx : X-x = h + k*t) (hh : -a ≤ h ∧ h ≤ a)
    (hxy : a ≤ x ∧ x+a < t) (hyy : a ≤ y ∧ y+a < t)
    (hX : 0 ≤ X ∧ X < t) (hY : 0 ≤ Y ∧ Y < t)
    (hs : X+Y-U*t = x+y-u*t) :
    X=x+h ∧ Y=y-h ∧ U=u := by
  have hx' := unwrap ht hX (by omega) hx
  have hy' := unwrap (x:=y) (e:= -h) (k:=U-u) ht hY (by omega) (by linarith)
  have he : U*t = u*t := by omega
  exact ⟨hx',by omega,mul_right_cancel₀ ht.ne' he⟩

theorem fractional_carry {H x y X Y g G D k l : ℤ} (hH : 0 < H)
    (hx : 0 ≤ x+D ∧ x+D < H) (hy : 0 ≤ y-D ∧ y-D < H)
    (hX : 0 ≤ X ∧ X < H) (hY : 0 ≤ Y ∧ Y < H)
    (h1 : X-x = D+k*H) (h2 : Y-y = -D+l*H)
    (hg : 0 ≤ x+y-g*H ∧ x+y-g*H < H)
    (hG : 0 ≤ X+Y-G*H ∧ X+Y-G*H < H) : G = g := by
  have hx' := unwrap hH hX hx h1
  have hy' := unwrap hH hY (by omega) h2
  exact (split_places (r:=G) (r':=g) hH hG hg (by linarith)).1

theorem common {Q T q x y X Y i j z Z u U c C g G v w V W r k : ℤ}
    (hQ : 0 < Q) (hT : 0 < T) (hq : Q ≤ q)
    (hi : i*(Q*T) ≤ q*x ∧ q*x < (i+1)*(Q*T))
    (hj : j*(Q*T) ≤ q*X ∧ q*X < (j+1)*(Q*T))
    (hr : X-x = r*T) (hk : j-i = Z-z + k*q)
    (hx : T ≤ x ∧ x+T < Q*T) (hy : T ≤ y ∧ y+T < Q*T)
    (hX : 0 ≤ X ∧ X < Q*T) (hY : 0 ≤ Y ∧ Y < Q*T)
    (hs : X+Y-U*(Q*T) = x+y-u*(Q*T))
    (hz : 4 ≤ z ∧ z+4 ≤ q) (hZ : 0 ≤ Z ∧ Z < q)
    (hg : 0 ≤ g ∧ g ≤ 1) (hG : 0 ≤ G ∧ G ≤ 1)
    (hcheck : Z+G-C*q = z+g-c*q)
    (hslot : V+U = v+u) (hlead : V+W+C = v+w+c)
    (hfinal : V = v → W = w → X+Y = x+y → -T ≤ X-x → X-x ≤ T → G=g) :
    V = v ∧ W = w ∧ U = u ∧ C = c ∧ G = g ∧ X = x ∧ Y = y := by
  have hqp : 0 < q := hQ.trans_le hq
  have hzz := unwrap (x:=z) (e:=g-G) (k:=C-c) hqp hZ (by omega) (by linarith)
  have hcc : C = c := mul_right_cancel₀ hqp.ne' (by omega : C*q = c*q)
  have hdist := bin_gap (a:=1) hQ hT hq hi hj hr hk (by omega) (by omega) hX
  have hp : 0 < Q*T := by positivity
  obtain ⟨_,hY',hU⟩ := pair_carry (x:=x) (h:=X-x) (a:=T) (k:=0)
    hp (by ring) (by omega) hx hy hX hY hs
  have hV : V = v := by omega
  have hW : W = w := by omega
  have hGG := hfinal hV hW (by omega) (by omega) (by omega)
  have hzero := bin_gap (a:=0) hQ hT hq hi hj hr hk (by omega) (by omega) hX
  exact ⟨hV,hW,hU,hcc,hGG,by omega,by omega⟩

end Erdos840.Decoder
open Finset Filter Asymptotics
open scoped Pointwise Topology
noncomputable section
namespace Erdos840

def score (p : ℝ) (N : ℕ) (A : Finset ℕ) : ℝ :=
  |(A.card : ℝ)^2/N - p| + loss A/N

def Approx (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ A ⊆ Icc 1 N, score p N A < ε

theorem attain {p : ℝ} (hp : 0 < p) (ha : Approx p) :
    IsQuasiSidonConstant (Real.sqrt p) := by
  have minimizer (N : ℕ) := Finset.exists_min_image (Icc 1 N).powerset
    (score p N) (powerset_nonempty _)
  choose A hA hmin using minimizer
  have hscore (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n : ℕ in atTop, score p n (A n) < ε := by
    filter_upwards [ha ε hε] with n hn
    obtain ⟨S,hs,hs'⟩ := hn
    exact lt_of_le_of_lt (hmin n S (mem_powerset.mpr hs)) hs'
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hd (n : ℕ) : 0 ≤ loss (A n) / n :=
    div_nonneg (loss_nonneg _) (Nat.cast_nonneg _)
  have hsq : Tendsto (fun n => (#(A n):ℝ)^2 / n) atTop (𝓝 p) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply tendsto_order.mpr
    constructor
    · intro a ha'
      exact Eventually.of_forall fun n => ha'.trans_le (norm_nonneg _)
    · intro b hb
      filter_upwards [hscore b hb] with n h
      rw [Real.norm_eq_abs]
      exact lt_of_le_of_lt (le_add_of_nonneg_right (hd n)) h
  have hl : Tendsto (fun n => loss (A n) / n) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha'
      exact Eventually.of_forall fun n => ha'.trans_le (hd n)
    · intro b hb
      filter_upwards [hscore b hb] with n h
      exact lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) h
  have hroot : Tendsto (fun n => (#(A n):ℝ) / Real.sqrt n) atTop (𝓝 (Real.sqrt p)) := by
    simpa only [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)] using hsq.sqrt
  have hlin : Tendsto (fun n => (#(A n):ℝ) / n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,div_div,Real.mul_self_sqrt (Nat.cast_nonneg _)] using
      hroot.div_atTop (Real.tendsto_sqrt_atTop.comp hn)
  refine ⟨A, fun n => mem_powerset.mp (hA n), ?_, ?_⟩
  · apply isEquivalent_of_tendsto_one
    have h := hroot.div_const (Real.sqrt p)
    rw [div_self (by positivity : Real.sqrt p ≠ 0)] at h
    apply h.congr'
    filter_upwards with n
    simp only [Pi.div_apply, div_div, mul_comm]
  · have hbin : Tendsto (fun n => ((#(A n)).choose 2 : ℝ) / n) atTop (𝓝 (p/2)) := by
      have h := (hsq.sub hlin).div_const 2
      rw [sub_zero] at h
      apply h.congr'
      filter_upwards with n
      rw [Nat.cast_choose_two]
      ring
    have hsum : Tendsto (fun n => (#(A n+A n):ℝ)/n) atTop (𝓝 (p/2)) := by
      have h := ((hsq.add hlin).sub hl).div_const 2
      rw [add_zero,sub_zero] at h
      apply h.congr'
      filter_upwards with n
      unfold loss
      ring
    apply isEquivalent_of_tendsto_one
    have h := hsum.div hbin (by positivity)
    rw [div_self (by positivity : p/2 ≠ 0)] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn'
    simp only [Pi.div_apply]
    exact div_div_div_cancel_right₀ (by positivity : (n:ℝ) ≠ 0) _ _

def width (J d n : ℕ) : ℕ := J * (1+d*n)^2

theorem width_large {J d : ℕ} (hJ : 0 < J) (hd : 0 < d)
    (n : ℕ) : n < width J d n := by
  have h := Nat.le_mul_of_pos_left n hd
  have h' : 0 < 1 + d*n := by omega
  have h'' := Nat.le_mul_of_pos_left (1+d*n) h'
  unfold width
  rw [sq]
  exact (show n < 1+d*n by omega).trans_le
    (h''.trans (Nat.le_mul_of_pos_left _ hJ))

theorem width_ratio {J d : ℕ} (hJ : 0 < J) (hd : 0 < d) :
    Tendsto (fun n => (width J d (n+1):ℝ) / width J d n) atTop (𝓝 1) := by
  have hg : Tendsto (fun n : ℕ => 1+(d:ℝ)*n) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_natCast_atTop_atTop
    filter_upwards with n
    exact_mod_cast (show n ≤ 1+d*n from (Nat.le_mul_of_pos_left n hd).trans (by omega))
  have h := ((tendsto_const_nhds (x:=(1:ℝ))).add (hg.const_div_atTop d)).pow 2
  rw [add_zero,one_pow] at h
  apply h.congr'
  filter_upwards with n
  simp only [width, Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  have hne : 0 < 1 + (d:ℝ)*n := by positivity
  field_simp
  ring

theorem fit_width {J d : ℕ} (hJ : 0 < J) (hd : 0 < d)
    (n₀ : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∃ n ≥ n₀, width J d n ≤ N ∧
      (N:ℝ) ≤ (1+δ)*(width J d n:ℝ) := by
  obtain ⟨n₁,h₁⟩ := eventually_atTop.1
    ((width_ratio hJ hd).eventually (gt_mem_nhds (show (1:ℝ) < 1+δ by linarith)))
  let a := max n₀ n₁
  filter_upwards [eventually_ge_atTop (width J d a)] with N hN
  let s := (range (N+1)).filter (fun n => width J d n ≤ N)
  have mem : ∀ n, width J d n ≤ N → n ∈ s := by
    intro n hn
    exact mem_filter.mpr ⟨mem_range.mpr (by have := width_large hJ hd n; omega),hn⟩
  have ne : s.Nonempty := ⟨a,mem a hN⟩
  let n := s.max' ne
  have ha : a ≤ n := le_max' s a (mem a hN)
  have hnext : N < width J d (n+1) := by
    by_contra! h
    have hbad : n+1 ≤ n := le_max' s (n+1) (mem _ h)
    omega
  have hpos : 0 < (width J d n : ℝ) := by
    exact_mod_cast (show 0 < width J d n from (Nat.zero_le _).trans_lt (width_large hJ hd n))
  refine ⟨n, le_trans (le_max_left ..) ha, (mem_filter.mp (max'_mem _ ne)).2, ?_⟩
  have h₀ : (N:ℝ) < width J d (n+1) := by exact_mod_cast hnext
  exact (h₀.trans ((div_lt_iff₀ hpos).mp (h₁ n (le_trans (le_max_right ..) ha)))).le

def Certificate (p ε : ℝ) (W : ℕ) : Prop :=
  ∃ (A : Finset ℕ) (pairs : Finset (ℕ × ℕ)),
    A ⊆ Icc 1 W ∧ pairs ⊆ A ×ˢ A ∧
    Set.InjOn (fun xy : ℕ × ℕ => xy.1 + xy.2) ↑pairs ∧
    |(A.card:ℝ)^2/W - p| +
      ((A.card:ℝ)^2 + A.card - 2*pairs.card)/W < ε

theorem certificate_score {p ε : ℝ} {W : ℕ} (h : Certificate p ε W) :
    ∃ A ⊆ Icc 1 W, score p W A < ε := by
  obtain ⟨A,S,hA,hS,hi,he⟩ := h
  have hsub : S.image (fun xy => xy.1 + xy.2) ⊆ A+A := by
    intro x hx
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp (hS hab)
    exact mem_add.mpr ⟨a,ha,b,hb,rfl⟩
  have hcard := card_le_card hsub
  rw [card_image_iff.mpr hi] at hcard
  refine ⟨A,hA,lt_of_le_of_lt ?_ he⟩
  unfold score loss
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (by norm_num)) _)
    (Nat.cast_nonneg _))

theorem increase_width {N W : ℕ} {p δ : ℝ} (hp : 0 ≤ p) (hW : 0 < W)
    (hWN : W ≤ N) (hclose : (N:ℝ) ≤ (1+δ)*(W:ℝ)) (hδ : 0 ≤ δ)
    (A : Finset ℕ) : score p N A ≤ score p W A + p*δ := by
  have hwp : (0:ℝ) < W := by exact_mod_cast hW
  have hnp : (0:ℝ) < N := hwp.trans_le (Nat.cast_le.mpr hWN)
  let u : ℝ := W / (N:ℝ)
  have h0 : 0 ≤ u := div_nonneg hwp.le hnp.le
  have h1 : u ≤ 1 := (div_le_one hnp).mpr (Nat.cast_le.mpr hWN)
  have h2 : 1-u ≤ δ := by
    unfold u
    rw [sub_le_comm, le_div_iff₀ hnp]
    nlinarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hWN : (W:ℝ) ≤ N) hδ]
  have heq : (A.card:ℝ)^2/N - p =
      ((A.card:ℝ)^2/W - p) * u - p*(1-u) := by
    unfold u
    field_simp
    ring
  unfold score
  rw [heq]
  have ha : |((A.card:ℝ)^2/W - p) * u - p*(1-u)| ≤
      |(A.card:ℝ)^2/W - p| + p*δ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg h0,abs_of_nonneg (mul_nonneg hp (sub_nonneg.mpr h1))]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) h1)
      (mul_le_mul_of_nonneg_left h2 hp)
  have hb := div_le_div_of_nonneg_left (loss_nonneg A) hwp
    (Nat.cast_le.mpr hWN : (W:ℝ) ≤ N)
  linarith only [ha,hb]

def Progression (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ J d : ℕ, 0 < J ∧ 0 < d ∧
    ∀ᶠ n : ℕ in atTop, Certificate p ε (width J d n)

theorem progression_approx {p : ℝ} (hp : 0 < p) (h : Progression p) : Approx p := by
  intro ε hε
  obtain ⟨J,d,hJ,hd,hev⟩ := h (ε/2) (by positivity)
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 hev
  filter_upwards [fit_width hJ hd n₀ (ε/2/p) (by positivity)] with N hN
  obtain ⟨n,hn,hw,hc⟩ := hN
  obtain ⟨A,hA,hscore⟩ := certificate_score (h₀ n hn)
  have hpos := (Nat.zero_le n).trans_lt (width_large hJ hd n)
  refine ⟨A, fun x hx => ?_, ?_⟩
  · obtain ⟨hl,hr⟩ := mem_Icc.mp (hA hx)
    exact mem_Icc.mpr ⟨hl,hr.trans hw⟩
  · refine (increase_width hp.le hpos hw hc (by positivity) A).trans_lt ?_
    rw [mul_div_cancel₀ _ hp.ne']
    linarith

end Erdos840
end

section PartChip

open Finset
noncomputable section
namespace Erdos840
structure Chip (T : ℕ) (A : Type) where
  J : ℕ
  v : Fin T → A → ℕ
  ρ : Fin T → A → ℝ
  ok : Fin T → Fin T → A → A → Prop

namespace Chip
variable {T : ℕ} {A : Type} (p : Chip T A)
def key (i j : Fin T) : ℕ × ℕ := (min i.val j.val,max i.val j.val)
def distinct (i j k l : Fin T) : Prop :=
  i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
def close (i j k l : Fin T) (a b c d : A) : Prop :=
  ∃ z : ℤ, -2 ≤ z ∧ z ≤ 2 ∧ (p.J:ℤ) ∣
    (p.v i a : ℤ) + p.v j b - p.v k c - p.v l d - z
variable [Fintype A]
open scoped Classical in
def mass (i j : Fin T) (s : ℕ) :=
  ∑ a, p.ρ i a * ∑ b, p.ρ j b *
    (if p.ok i j a b ∧ (p.v i a + p.v j b) % p.J = s then (1:ℝ) else 0)
open scoped Classical in
def loss (i j : Fin T) :=
  ∑ a, p.ρ i a * ∑ b, p.ρ j b *
    (if p.ok i j a b then (0:ℝ) else 1)

structure Valid (S : Finset (ℕ × ℕ)) (F β : ℝ) : Prop where
  pos : 0 < p.J
  small : ∀ i a, p.v i a < p.J
  nonneg : ∀ i a, 0 ≤ p.ρ i a
  total : ∀ i, ∑ a, p.ρ i a = 1
  symm : ∀ i j a b, p.ok i j a b → p.ok j i b a
  bound : ∀ i j, i ≠ j → ∀ s, p.mass i j s ≤ (if key i j ∈ S then F else 1) / p.J
  bad : ∀ i j, i ≠ j → p.loss i j ≤ β
  avoid : ∀ i j k l, distinct i j k l → key j l ∈ S → ∀ a b c d,
    0 < p.ρ j b → 0 < p.ρ l d → p.close i j k l a b c d → ¬ p.ok i k a c

def allKeys (T : ℕ) := ((range T) ×ˢ (range T)).filter fun e => e.1 < e.2
def Available (T : ℕ) (ε : ℝ) : Prop :=
  ∃ (A : Type) (inst : Fintype A) (p : Chip T A),
    @Valid T A p inst (allKeys T) (1+ε) ε
end Chip
end Erdos840
end

end PartChip

section PartGraph

namespace Erdos840.Graph

structure Data (ι V E : Type) where
  row : V → ℤ
  left : E → V
  right : E → V
  slot : E → ι
  rank : E → ℤ

namespace Data

variable {ι V E : Type} (p : Data ι V E)

def rows (e : E) := p.row (p.left e) + p.row (p.right e)
def inc (v : V) (e : E) := v = p.left e ∨ v = p.right e

structure Valid (M h : ℕ) : Prop where
  inj : Function.Injective p.row
  bound : ∀ v, 0 ≤ p.row v ∧ p.row v < M
  ne : ∀ e, p.left e ≠ p.right e
  adjacent : ∀ e f, -1 ≤ p.rows e - p.rows f → p.rows e - p.rows f ≤ 1 →
    p.slot e = p.slot f
  distinct : ∀ e f, p.rows e = p.rows f → p.rank e = p.rank f → e = f
  ranks : ∀ e, 0 ≤ p.rank e ∧ p.rank e < h
  matching : ∀ e f v, p.slot e = p.slot f → p.inc v e → p.inc v f → e = f
  induced : ∀ e f g, p.slot f = p.slot g → p.inc (p.left e) f →
    p.inc (p.right e) g → e = f

structure Blocks (d : ℕ) : Prop where
  positive : 0 < d
  onto : Function.Surjective p.slot
  same : ∀ e f, p.slot e = p.slot f ↔ p.rows e / d = p.rows f / d
  inside : ∀ e, 0 < p.rows e % d ∧ p.rows e % d + 1 < d

variable {p} {M h : ℕ}

theorem Valid.simple (hp : p.Valid M h) (e f : E)
    (hl : p.inc (p.left e) f) (hr : p.inc (p.right e) f) : e = f :=
  hp.induced e f f rfl hl hr

theorem Valid.capacity [Fintype E] (hp : p.Valid M h) (s : ℤ) :
    (Finset.univ.filter fun e : E => p.rows e = s).card ≤ h := by
  let I := Finset.univ.filter fun e : E => p.rows e = s
  have hI : Set.InjOn (fun e => (p.rank e).toNat) I := by
    intro e he f hf heq
    refine hp.distinct e f ((Finset.mem_filter.mp he).2.trans
      (Finset.mem_filter.mp hf).2.symm) ?_
    change (p.rank e).toNat = (p.rank f).toNat at heq
    have := hp.ranks e
    have := hp.ranks f
    omega
  classical
  rw [← Finset.card_image_of_injOn hI]
  refine (Finset.card_le_card (t := Finset.range h) ?_).trans (Finset.card_range h).le
  intro n hn
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hn
  apply Finset.mem_range.mpr
  have := hp.ranks e
  omega

end Data

def pairs (k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range k) ×ˢ (Finset.range k)).filter fun e => e.1 < e.2

@[simp] theorem mem_pairs {k : ℕ} {e : ℕ × ℕ} :
    e ∈ pairs k ↔ e.1 < e.2 ∧ e.2 < k := by
  simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

end Erdos840.Graph

end PartGraph

section PartGraphCosts

open Finset
namespace Erdos840.Graph

@[simp] theorem card_pairs (k : ℕ) : (pairs k).card = k.choose 2 := by
  rw [pairs, card_product_filter_lt, card_range]

variable (k M h d : ℕ) (x : ℕ → ℕ) (good : ℕ → ℕ → Prop)
  [DecidableRel good] (blocked : Finset ((ℕ × ℕ) × (ℕ × ℕ)))

def closePairs : Finset (ℕ × ℕ) :=
  (pairs k).filter fun e => x e.1 ≤ x e.2 + d ∧ x e.2 ≤ x e.1 + d

def rejected : Finset (ℕ × ℕ) :=
  (pairs k).filter fun e => ¬good e.1 e.2

def boundary : Finset (ℕ × ℕ) :=
  (pairs k).filter fun e => good e.1 e.2 ∧
    ((x e.1 + x e.2) % d = 0 ∨ (x e.1 + x e.2) % d + 1 = d)

def fiber (s : ℕ) : Finset (ℕ × ℕ) :=
  (pairs k).filter fun e => good e.1 e.2 ∧ x e.1 + x e.2 = s

def excess : ℕ :=
  ∑ s ∈ range (2*M), ((fiber k x good s).card - h)

noncomputable def excessReal : ℝ :=
  ∑ s ∈ range (2*M), max (((fiber k x good s).card : ℝ) - h) 0

def Covers : Prop :=
  ∀ f ∈ pairs k, ∀ g ∈ pairs k,
    f.1 ≠ g.1 → f.1 ≠ g.2 → f.2 ≠ g.1 → f.2 ≠ g.2 →
    good f.1 f.2 → good g.1 g.2 →
    x f.1 + x f.2 < x g.1 + x g.2 + d → x g.1 + x g.2 < x f.1 + x f.2 + d →
    ∀ i j, (i = f.1 ∨ i = f.2) → (j = g.1 ∨ j = g.2) → good i j → (f,g) ∈ blocked

noncomputable def cost : ℝ :=
  2 * (k : ℝ) * (closePairs k d x).card + (rejected k good).card +
  (boundary k d x good).card + blocked.card + excessReal k M h x good

theorem cast_excess : (excess k M h x good : ℝ) = excessReal k M h x good := by
  unfold excess excessReal
  rw [Nat.cast_sum]
  refine sum_congr rfl fun s _ => ?_
  rcases le_total h (fiber k x good s).card with hle|hle
  · exact (Nat.cast_sub hle).trans (max_eq_left (sub_nonneg.mpr (by exact_mod_cast hle))).symm
  · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero, max_eq_right]
    exact sub_nonpos.mpr (by exact_mod_cast hle)

end Erdos840.Graph

end PartGraphCosts

section PartSamplingLaw

open Finset
noncomputable section
namespace Erdos840.Sampling

variable {Ω A : Type*} [Fintype Ω] [Fintype A] {k : ℕ}

def avg (ρ : Ω → ℝ) (F : Ω → ℝ) : ℝ := ∑ ω, ρ ω * F ω

theorem avg_mono {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω)
    {F G : Ω → ℝ} (h : ∀ ω, F ω ≤ G ω) : avg ρ F ≤ avg ρ G :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hρ ω)

theorem avg_nonneg {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω)
    {F : Ω → ℝ} (h : ∀ ω, 0 ≤ F ω) : 0 ≤ avg ρ F :=
  sum_nonneg fun ω _ => mul_nonneg (hρ ω) (h ω)

theorem avg_const {ρ : Ω → ℝ} (h : ∑ ω, ρ ω = 1) (c : ℝ) :
    avg ρ (fun _ => c) = c := by
  unfold avg
  rw [← sum_mul, h, one_mul]

theorem avg_add (ρ : Ω → ℝ) (F G : Ω → ℝ) :
    avg ρ (fun ω => F ω + G ω) = avg ρ F + avg ρ G := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sub (ρ : Ω → ℝ) (F G : Ω → ℝ) :
    avg ρ (fun ω => F ω - G ω) = avg ρ F - avg ρ G := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_mul (ρ : Ω → ℝ) (F : Ω → ℝ) (c : ℝ) :
    avg ρ (fun ω => F ω * c) = avg ρ F * c := by
  simp only [avg, sum_mul, mul_assoc]

theorem avg_const_mul (ρ : Ω → ℝ) (c : ℝ) (F : Ω → ℝ) :
    avg ρ (fun ω => c * F ω) = c * avg ρ F := by
  simp only [avg, mul_sum, mul_left_comm c]

theorem avg_sum {I : Type*} (ρ : Ω → ℝ) (s : Finset I) (F : Ω → I → ℝ) :
    avg ρ (fun ω => ∑ i ∈ s, F ω i) = ∑ i ∈ s, avg ρ (fun ω => F ω i) := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]

def iid (k : ℕ) (ρ : A → ℝ) (ω : Fin k → A) : ℝ := ∏ i, ρ (ω i)

def get [Inhabited A] (ω : Fin k → A) (i : ℕ) : A :=
  if hi : i < k then ω ⟨i,hi⟩ else default

def pairLaw (ρ : A → ℝ) (F : A → A → ℝ) : ℝ :=
  avg ρ (fun a => avg ρ (fun b => F a b))

def quadLaw (ρ : A → ℝ) (F : A → A → A → A → ℝ) : ℝ :=
  avg ρ (fun a => avg ρ (fun b => pairLaw ρ (F a b)))

variable {ρ : A → ℝ}

omit [Fintype A] in
theorem iid_nonneg (k : ℕ) (hρ : ∀ a, 0 ≤ ρ a) (ω : Fin k → A) :
    0 ≤ iid k ρ ω := prod_nonneg fun i _ => hρ (ω i)

theorem iid_one (k : ℕ) (h : ∑ a, ρ a = 1) : ∑ ω, iid k ρ ω = 1 := by
  unfold iid
  rw [← Fintype.sum_pow, h, one_pow]

private def swapSite (i : Fin k) (p : (Fin k → A) × A) : (Fin k → A) × A :=
  (Function.update p.1 i p.2, p.1 i)

omit [Fintype A] in
private theorem swapSite_inv (i : Fin k) :
    Function.Involutive (swapSite (A := A) i) := by
  rintro ⟨ω,a⟩
  simp [swapSite]

omit [Fintype A] in
private theorem swapSite_mass (ρ : A → ℝ) (i : Fin k) (p : (Fin k → A) × A) :
    iid k ρ (swapSite i p).1 * ρ (swapSite i p).2 = iid k ρ p.1 * ρ p.2 := by
  rcases p with ⟨ω,a⟩
  change (∏ j, ρ (Function.update ω i a j)) * ρ (ω i) = (∏ j, ρ (ω j)) * ρ a
  rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i (fun j => ρ (ω j)),
    Function.update_self]
  have he : (∏ j ∈ ({i} : Finset (Fin k))ᶜ, ρ (Function.update ω i a j)) =
      ∏ j ∈ ({i} : Finset (Fin k))ᶜ, ρ (ω j) := by
    refine prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (by simpa using hj : j ≠ i)]
  rw [he]
  ring

theorem resample (h : ∑ a, ρ a = 1) (i : Fin k) (F : (Fin k → A) → ℝ) :
    avg (iid k ρ) F =
      avg (iid k ρ) (fun ω => avg ρ (fun a => F (Function.update ω i a))) := by
  let g := fun p : (Fin k → A) × A => iid k ρ p.1 * ρ p.2 * F p.1
  have he : (∑ p, g p) = ∑ p, g (swapSite i p) :=
    (Equiv.sum_comp (swapSite_inv (A := A) i).toPerm g).symm
  have hr (p : (Fin k → A) × A) : g (swapSite i p) =
      iid k ρ p.1 * ρ p.2 * F (Function.update p.1 i p.2) := by
    unfold g
    rw [swapSite_mass]
    rfl
  simp_rw [hr] at he
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simp only [g, ← sum_mul, ← mul_sum, h, mul_one] at he
  simpa only [avg, mul_sum, mul_assoc] using he

theorem resample_pair (h : ∑ a, ρ a = 1) (i j : Fin k) (F : (Fin k → A) → ℝ) :
    avg (iid k ρ) F = avg (iid k ρ) (fun ω => avg ρ (fun a => avg ρ (fun b =>
      F (Function.update (Function.update ω j b) i a)))) := by
  rw [resample h i F, resample h j]
  unfold avg
  refine sum_congr rfl fun ω _ => congrArg (fun z => iid k ρ ω * z) ?_
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => mul_left_comm _ _ _

theorem iid_pair_fin (h : ∑ a, ρ a = 1) {i j : Fin k} (hij : i ≠ j) (F : A → A → ℝ) :
    avg (iid k ρ) (fun ω => F (ω i) (ω j)) = pairLaw ρ F := by
  rw [resample_pair h i j]
  simp only [Function.update_self, Function.update_of_ne hij.symm]
  exact avg_const (iid_one k h) _

theorem iid_pair [Inhabited A] (h : ∑ a, ρ a = 1) {i j : ℕ}
    (hi : i < k) (hj : j < k) (hij : i ≠ j) (F : A → A → ℝ) :
    avg (iid k ρ) (fun ω => F (get ω i) (get ω j)) = pairLaw ρ F := by
  simp only [get, dite_eq_left hi, dite_eq_left hj]
  exact iid_pair_fin h (i := ⟨i,hi⟩) (j := ⟨j,hj⟩)
    (fun e => hij (congrArg Fin.val e)) F

theorem iid_quad_fin (h : ∑ a, ρ a = 1) {i j l m : Fin k}
    (hij : i ≠ j) (hlm : l ≠ m) (hil : i ≠ l) (him : i ≠ m)
    (hjl : j ≠ l) (hjm : j ≠ m) (F : A → A → A → A → ℝ) :
    avg (iid k ρ) (fun ω => F (ω i) (ω j) (ω l) (ω m)) = quadLaw ρ F := by
  rw [resample_pair h l m]
  simp only [Function.update_of_ne hil, Function.update_of_ne him,
    Function.update_of_ne hjl, Function.update_of_ne hjm,
    Function.update_of_ne hlm.symm, Function.update_self]
  exact iid_pair_fin h hij (fun a b => avg ρ (fun c => avg ρ (fun d => F a b c d)))

theorem iid_quad [Inhabited A] (h : ∑ a, ρ a = 1) {i j l m : ℕ}
    (hi : i < k) (hj : j < k) (hl : l < k) (hm : m < k)
    (hij : i ≠ j) (hlm : l ≠ m) (hil : i ≠ l) (him : i ≠ m)
    (hjl : j ≠ l) (hjm : j ≠ m) (F : A → A → A → A → ℝ) :
    avg (iid k ρ) (fun ω => F (get ω i) (get ω j) (get ω l) (get ω m)) =
    quadLaw ρ F := by
  simp only [get, dite_eq_left hi, dite_eq_left hj, dite_eq_left hl, dite_eq_left hm]
  exact iid_quad_fin h (i := ⟨i,hi⟩) (j := ⟨j,hj⟩) (l := ⟨l,hl⟩) (m := ⟨m,hm⟩)
    (fun e => hij (congrArg Fin.val e)) (fun e => hlm (congrArg Fin.val e))
    (fun e => hil (congrArg Fin.val e)) (fun e => him (congrArg Fin.val e))
    (fun e => hjl (congrArg Fin.val e)) (fun e => hjm (congrArg Fin.val e)) F

theorem quad_mul (ρ : A → ℝ) (F G : A → A → ℝ) :
    quadLaw ρ (fun a b c d => F a b * G c d) = pairLaw ρ F * pairLaw ρ G := by
  simp only [quadLaw, pairLaw, avg_const_mul, avg_mul]

end Erdos840.Sampling
end

end PartSamplingLaw

section PartBudget

open Finset Erdos840.Sampling
noncomputable section
namespace Erdos840.Expectation

def budget (k M d : ℕ) (δ μ β γ : ℝ) : ℝ :=
  let N := (k.choose 2 : ℝ)
  2 * k * N * (2 * d + 1) * δ + N * β + N * (2 * (2 * M / d + 1)) * μ +
    N ^ 2 * γ + Real.sqrt (2 * M * N * (1 + 4 * k * δ))

def AlmostFull (k M h d : ℕ) (C : ℝ) : Prop :=
  ∃ (ι V E : Type) (_ : Fintype ι) (fV : Fintype V) (fE : Fintype E)
      (p : Graph.Data ι V E),
    p.Valid M h ∧ p.Blocks d ∧ @Fintype.card V fV ≤ k ∧
    (k : ℝ) * (k - (@Fintype.card V fV : ℝ)) ≤ C ∧
    (k.choose 2 : ℝ) ≤ @Fintype.card E fE + C

theorem AlmostFull.mono {k M h d : ℕ} {C C' : ℝ} (hG : AlmostFull k M h d C)
    (hC : C ≤ C') : AlmostFull k M h d C' := by
  obtain ⟨ι, V, E, fi, fv, fe, p, hp, hb, hv, hv', he⟩ := hG
  exact ⟨ι, V, E, fi, fv, fe, p, hp, hb, hv, hv'.trans hC,
    he.trans (add_le_add le_rfl hC)⟩

def conflict {A : Type*} (v : A → ℕ) (Good : A → A → Prop) (d : ℕ)
    (a b c e : A) : Prop :=
  Good a b ∧ Good c e ∧
  v a + v b < v c + v e + d ∧ v c + v e < v a + v b + d ∧
  (Good a c ∨ Good a e ∨ Good b c ∨ Good b e)

instance {A : Type*} (v : A → ℕ) (Good : A → A → Prop) [DecidableRel Good]
    (d : ℕ) (a b c e : A) : Decidable (conflict v Good d a b c e) := by
  unfold conflict
  infer_instance

structure Bounds {A : Type*} [Fintype A] (ρ : A → ℝ) (v : A → ℕ)
    (Good : A → A → Prop) [DecidableRel Good] (M d : ℕ) (δ μ β γ : ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ ρ a
  mass : ∑ a, ρ a = 1
  range : ∀ a, v a < M
  positive : 0 < d
  atom : ∀ t : ℕ, avg ρ (fun a => if v a = t then 1 else 0) ≤ δ
  peak : ∀ s : ℕ, pairLaw ρ (fun a b => if Good a b ∧ v a + v b = s then 1 else 0) ≤ μ
  reject : pairLaw ρ (fun a b => if ¬Good a b then 1 else 0) ≤ β
  cross : quadLaw ρ (fun a b c e => if conflict v Good d a b c e then 1 else 0) ≤ γ

def Model (M d : ℕ) (δ μ β γ : ℝ) : Prop :=
  ∃ (A : Type) (fA : Fintype A) (_ : Inhabited A)
      (ρ : A → ℝ) (v : A → ℕ) (Good : A → A → Prop) (dec : DecidableRel Good),
    @Bounds A fA ρ v Good dec M d δ μ β γ

end Erdos840.Expectation
end

end PartBudget

section PartTagged

open Finset
noncomputable section
namespace Erdos840
structure Profile (B : ℕ) (m₀ : ℝ) (X : Type) [Fintype X] where
  f : X → ℕ
  small : ∀ x, f x < B
  μ : X → ℝ
  nonneg : ∀ x, 0 ≤ μ x
  total : ∑ x, μ x = 1
  peak : ∀ t : ℕ, (∑ x, μ x * ∑ y, μ y *
    (if f x + f y = t then (1:ℝ) else 0)) ≤ m₀

structure Tagged (T : ℕ) (A : Type) where
  v : Fin T → A → ℕ
  ρ : Fin T → A → ℝ
  ok : Fin T → Fin T → A → A → Prop

namespace Tagged
variable {T B : ℕ} {A X : Type} {m₀ : ℝ} [Fintype X]
def rows (p : Chip T A) (w : Profile B m₀ X) (H : ℕ) :
    Tagged T (A × Fin H × X) where
  v i a := H * p.J * w.f a.2.2 + H * p.v i a.1 + a.2.1.val
  ρ i a := p.ρ i a.1 * ((1:ℝ) / H) * w.μ a.2.2
  ok i j a b := i ≠ j ∧ p.ok i j a.1 b.1

variable (p : Tagged T A)
def good (a b : Fin T × A) := p.ok a.1 b.1 a.2 b.2
def val (a : Fin T × A) := p.v a.1 a.2
def weight (a : Fin T × A) := (1:ℝ) / T * p.ρ a.1 a.2
variable [Fintype A]
open scoped Classical in
def peak (i j : Fin T) (s : ℕ) :=
  ∑ a, p.ρ i a * ∑ b, p.ρ j b *
    (if p.ok i j a b ∧ p.v i a + p.v j b = s then (1:ℝ) else 0)
open scoped Classical in
def loss (i j : Fin T) :=
  ∑ a, p.ρ i a * ∑ b, p.ρ j b *
    (if p.ok i j a b then (0:ℝ) else 1)

structure Valid (M d : ℕ) (δ μ β : ℝ) : Prop where
  pos : 0 < T
  dpos : 0 < d
  small : ∀ i a, p.v i a < M
  nonneg : ∀ i a, 0 ≤ p.ρ i a
  total : ∀ i, ∑ a, p.ρ i a = 1
  atom : ∀ i t, Sampling.avg (p.ρ i) (fun a => if p.v i a = t then 1 else 0) ≤ δ
  bound : ∀ i j s, p.peak i j s ≤ μ
  bad : ∀ i j, i ≠ j → p.loss i j ≤ β
  disjoint : ∀ i j a b, p.ok i j a b → i ≠ j
  avoid : ∀ a b c e, 0 < p.weight a → 0 < p.weight b → 0 < p.weight c → 0 < p.weight e →
    Expectation.conflict p.val p.good d a b c e → ¬Chip.distinct a.1 b.1 c.1 e.1
end Tagged
end Erdos840
end

end PartTagged
