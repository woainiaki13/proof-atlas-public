import SeparatedGMM.GaussianOperator
import SeparatedGMM.Screen
import Mathlib.MeasureTheory.Measure.Real

/-! Gaussian control for sample groups selected after observing a panel, §6. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace SeparatedGMM.Adaptive
open GaussianOperator

/-- Adding independent spherical standard Gaussian blocks, with coefficients on the
unit circle, preserves the entire product law including independence across coordinates. -/
theorem normalizedSumPreserves (d n : ℕ) (h : 0 < n) :
    MeasurePreserving (fun (x : Fin n → Fin d → ℝ) i => (∑ j, x j i)/Real.sqrt n)
      (Measure.pi (fun _ : Fin n => γ (Fin d))) (γ (Fin d)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    let G := γ (Fin d)
    let split := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => G) 0
    by_cases hn : n=0
    · subst n
      have eq : (fun (x : Fin (0+1) → Fin d → ℝ) i => (∑ j, x j i) / Real.sqrt (0+1:ℕ)) = fun x => x 0 := by funext x i; simp
      rw [eq]; exact (measurePreserving_fst ..).comp split
    have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    let a := 1/Real.sqrt ((n:ℝ)+1)
    let b := Real.sqrt (n:ℝ)/Real.sqrt ((n:ℝ)+1)
    have sp : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hp
    have ss : 0 < (n:ℝ)+1 := by positivity
    have unit : a^2+b^2=1 := by dsimp [a,b]; rw [div_pow,div_pow,Real.sq_sqrt hp.le,Real.sq_sqrt ss.le,←add_div,one_pow,add_comm,div_self ss.ne']
    have hi := ih (Nat.pos_of_ne_zero hn)
    have comp := (secondPreserves (ι := Fin d) a b unit).comp (((MeasurePreserving.id G).prod hi).comp split)
    convert comp using 1
    ext x i
    simp only [Fin.sum_univ_succ, Nat.cast_succ, Function.comp_apply, second]
    change (x 0 i+(∑ j : Fin n, x j.succ i))/Real.sqrt ((n:ℝ)+1) =
      a*x 0 i + b*((∑ j : Fin n, x j.succ i)/Real.sqrt n)
    dsimp [a,b]; field_simp

/-- An all-threshold tail for the squared radius. This permits a union over exponentially
many candidate subsets of a large panel without using the ambient dimension as an exponent. -/
theorem radialTail (d : ℕ) (t : ℝ) : (γ (Fin d)).real {x | t ≤ Screen.sqDistance 0 x} ≤
    Real.exp ((d:ℝ)/2 * Real.log 2 - t/4) := by
  have h := Screen.panelChernoff (0 : Fin d → ℝ) (1/4) t (by norm_num)
  convert h using 1
  · congr 1; ext x; exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<1/4)).symm
  · congr 1; norm_num [Real.log_div]; ring

/-- A precise adaptive-subset union bound. Each individual normalized subset sum has the
standard Gaussian law. Candidate subsets may share all but one of their observations. -/
theorem adaptiveUnion {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (d : ℕ) (sum : ι → Ω → Fin d → ℝ)
    (law : ∀ i, MeasurePreserving (sum i) μ (γ (Fin d))) (t : ℝ) :
    μ.real {x | ∃ i, t ≤ Screen.sqDistance 0 (sum i x)} ≤
      Fintype.card ι * Real.exp ((d:ℝ)/2 * Real.log 2 - t/4) := by
  let S : Set (Fin d → ℝ) := {x | t ≤ Screen.sqDistance 0 x}
  have hm : MeasurableSet S := by unfold S Screen.sqDistance; apply measurableSet_le measurable_const; fun_prop
  have id : {x | ∃ i, t ≤ Screen.sqDistance 0 (sum i x)} = ⋃ i, sum i ⁻¹' S := by ext x; simp [S]
  rw [id]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ _i : ι, Real.exp ((d:ℝ)/2 * Real.log 2 - t/4) := by
      apply Finset.sum_le_sum; intro i _
      have e := (law i).measure_preimage hm.nullMeasurableSet
      change (μ (sum i ⁻¹' S)).toReal ≤ _
      rw [e]; exact radialTail d t
    _ = _ := by simp
theorem subsetSumPreserves (d m : ℕ) (U : Finset (Fin m)) (hu : 0 < U.card) :
    MeasurePreserving (fun (x : Fin m → Fin d → ℝ) i => (∑ j ∈ U, x j i)/Real.sqrt U.card)
      (Measure.pi (fun _ : Fin m => γ (Fin d))) (γ (Fin d)) := by
  classical
  let G := γ (Fin d)
  let e := Fintype.equivFin (↥U)
  have select : MeasurePreserving (fun (x : Fin m → Fin d → ℝ) (j : U) => x j.val)
      (Measure.pi (fun _ : Fin m => G)) (Measure.pi (fun _ : U => G)) := by
    convert (measurePreserving_fst ..).comp (measurePreserving_piEquivPiSubtypeProd
      (fun _ : Fin m => G) (fun j => j ∈ U)) using 1
    congr 1; exact Subsingleton.elim _ _
  have order : MeasurePreserving (fun (x : U → Fin d → ℝ) (j : Fin (Fintype.card U)) => x (e.symm j))
      (Measure.pi (fun _ : U => G)) (Measure.pi (fun _ : Fin (Fintype.card U) => G)) := by
    convert measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card U) => G) e using 1
    ext x j i
    obtain ⟨k,rfl⟩ := e.surjective j
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  have pos : 0 < Fintype.card U := by simpa using hu
  have res := (normalizedSumPreserves d (Fintype.card U) pos).comp (order.comp select)
  convert res using 1
  funext x i
  change (∑ j ∈ U, x j i) / _ = (∑ j : Fin (Fintype.card U), x ((e.symm j).val) i) / _
  apply congrArg₂ (· / ·)
  · rw [← Finset.sum_attach U (fun j => x j i)]
    exact (e.symm.sum_comp (fun j : U => x j.val i)).symm
  · simp

/-- Concrete simultaneous bound for every subset of a fixed size in an iid panel. In
particular it applies to the set chosen by any graph rule on the same observations. -/
theorem allSubsets (d m h : ℕ) (hh : 0 < h) (t : ℝ) :
    (Measure.pi (fun _ : Fin m => γ (Fin d))).real
      {x | ∃ U : Finset (Fin m), U.card=h ∧
        t ≤ Screen.sqDistance 0 (fun i => (∑ j ∈ U, x j i)/Real.sqrt U.card)} ≤
      m.choose h * Real.exp ((d:ℝ)/2 * Real.log 2 - t/4) := by
  classical
  let C := (Finset.univ : Finset (Fin m)).powersetCard h
  let sum := fun (U : C) (x : Fin m → Fin d → ℝ) i => (∑ j ∈ U.val, x j i)/Real.sqrt U.val.card
  have law := adaptiveUnion (Measure.pi (fun _ : Fin m => γ (Fin d))) d sum
    (fun U => subsetSumPreserves d m U.val (by rwa [(Finset.mem_powersetCard.1 U.property).2])) t
  have count : Fintype.card C = m.choose h := by simp [C]
  rw [count] at law
  refine (measureReal_mono ?_).trans law
  rintro x ⟨U,hU,hx⟩
  exact ⟨⟨U,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hU⟩⟩,hx⟩

end SeparatedGMM.Adaptive
