import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The low-dimensional split test. The true-label subsets below appear only in its
analysis; the rejection witness consists entirely of distances and observed counts. -/
noncomputable section
namespace SeparatedGMM.Annulus

/-- Density comparison used under the radial doubling substitution in a small ball.
`b` is the squared radial distance in standard deviations, `t` the linear term. -/
theorem smallRadiusWeight (d : ℕ) (hd : 1 ≤ d) (b t : ℝ) (hb : b ≤ 1/4) :
    (5/4)*Real.cosh t ≤ (2:ℝ)^d * Real.exp (-3*b/2) * Real.cosh (2*t) := by
  have scale : (2:ℝ) ≤ (2:ℝ)^d := by simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hd
  have radial : 5/8 ≤ Real.exp (-3*b/2) := by linarith [Real.add_one_le_exp (-3*b/2)]
  have cosh : Real.cosh t ≤ Real.cosh (2*t) := by apply Real.cosh_le_cosh.mpr; rw [abs_mul]; norm_num; linarith [abs_nonneg t]
  have coef : 5/4 ≤ (2:ℝ)^d * Real.exp (-3*b/2) := by nlinarith [mul_le_mul scale radial (by norm_num) (by positivity)]
  exact mul_le_mul coef cosh (Real.cosh_pos _).le (by positivity)

/-- Positive annular mass forces an observed annulus point from the two empirical ball
estimates. Thresholds and tolerances are precisely those in the manuscript. -/
theorem trueNodePasses (s a b c ein etotal : ℝ) (hs : 1 ≤ s)
    (hi : 1/(3*s) ≤ ein) (ho : 1/(3*s) ≤ 1-etotal)
    (hin : |ein-a| ≤ 1/(1000*s^2)) (hout : |etotal-(1-b)| ≤ 1/(1000*s^2))
    (mass : c=1-b-a) (hann : a*b/4 ≤ c) : 0 < etotal-ein := by
  have hs0 : 0 < s := by linarith
  have small : 1/(1000*s^2) ≤ 1/(12*s) := by apply one_div_le_one_div_of_le (by positivity); nlinarith [sq_nonneg (s-1)]
  have frac : 1/(3*s)-1/(12*s) = 1/(4*s) := by field_simp; ring
  have ai : 1/(4*s) ≤ a := by have := (abs_le.mp hin).2; linarith
  have bi : 1/(4*s) ≤ b := by have := (abs_le.mp hout).1; linarith
  have prod := mul_le_mul ai bi (by positivity) ((show 0 < 1/(4*s) by positivity).le.trans ai)
  have diff : 2/(1000*s^2) < (1/(4*s))*(1/(4*s))/4 := by field_simp; nlinarith [sq_pos_of_pos hs0]
  have i := (abs_le.mp hin).2
  have o := (abs_le.mp hout).1
  rw [show 2/(1000*s^2) = 1/(1000*s^2)+1/(1000*s^2) by ring] at diff
  have ac := (div_le_div_of_nonneg_right prod (show (0:ℝ) ≤ 4 by norm_num)).trans hann
  linarith only [i,o,diff.trans_le ac,mass]

section Nodes
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

def pure (label : ι → κ) (U : Finset ι) : Prop := ∀ x ∈ U, ∀ y ∈ U, label x = label y

def rejected (D : ι → ι → ℝ) (s : ℕ) (U : Finset ι) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, 0 < D x y ∧
    U.card ≤ 3*s*(U.filter (fun z => D x z ≤ D x y)).card ∧
    U.card ≤ 3*s*(U.filter (fun z => 2*D x y < D x z)).card ∧
    ∀ z ∈ U, D x z ≤ D x y ∨ 2*D x y < D x z

/-- A whole constituent label group in a mixed node supplies a computable empty-annulus
witness: take any point and its farthest in-group neighbor. -/
theorem mixedRejected (D : ι → ι → ℝ) (s : ℕ) (U G : Finset ι) (x : ι)
    (hx : x ∈ G) (hg : G ⊆ U) (hn : ∃ y ∈ G, 0 < D x y)
    (hgap : ∀ y ∈ G, ∀ z ∈ U, z ∉ G → 2*D x y < D x z)
    (h1 : U.card ≤ 3*s*G.card) (h2 : U.card ≤ 3*s*(U \ G).card) : rejected D s U := by
  classical
  obtain ⟨y, hy, far⟩ := Finset.exists_max_image G (D x) ⟨x,hx⟩
  obtain ⟨w,hw,dw⟩ := hn
  refine ⟨x,hg hx,y,hg hy,dw.trans_le (far w hw),?_,?_,?_⟩
  · apply h1.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro z hz; exact Finset.mem_filter.mpr ⟨hg hz,far z hz⟩
  · apply h2.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro z hz; obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_filter.mpr ⟨hu,hgap y hy z hu hn⟩
  · intro z hz; by_cases h : z ∈ G
    · exact Or.inl (far z h)
    · exact Or.inr (hgap y hy z hz h)

omit [DecidableEq ι] [DecidableEq κ] in
/-- Maximal passing nodes are precisely whole groups, assuming every true group occurs
in the dendrogram and the tests have classified all pure/mixed candidates as required. -/
theorem maximalPassed {nodes : Set (Finset ι)} (pass : Finset ι → Prop) (group : κ → Finset ι)
    (cover : ∀ U ∈ nodes, pass U → ∃ i, U ⊆ group i)
    (saved : ∀ i, group i ∈ nodes ∧ pass (group i))
    (incomparable : ∀ i j, group i ⊆ group j → group i = group j) (U : Finset ι) :
    (U ∈ nodes ∧ pass U ∧ ∀ V ∈ nodes, pass V → U ⊆ V → V = U) ↔ ∃ i, U = group i := by
  constructor
  · rintro ⟨hn,hp,hmax⟩
    obtain ⟨i,hi⟩ := cover U hn hp
    exact ⟨i,(hmax _ (saved i).1 (saved i).2 hi).symm⟩
  · rintro ⟨i,rfl⟩
    refine ⟨(saved i).1,(saved i).2,?_⟩
    intro V hn hp hsub
    obtain ⟨j,hj⟩ := cover V hn hp
    exact Finset.Subset.antisymm ((incomparable i j (hsub.trans hj)) ▸ hj) hsub
end Nodes
end SeparatedGMM.Annulus
