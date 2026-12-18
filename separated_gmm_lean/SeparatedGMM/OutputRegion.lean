import SeparatedGMM.Decision
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic

/-! The success criterion is a finite union of Borel regions in the actual output
word coordinates. The common permutation and validity of all mixture parameters
are both included. -/
noncomputable section
open MeasureTheory
namespace SeparatedGMM.OutputRegion
variable {k d : ℕ}

abbrev Vector (k d : ℕ) := Fin (k*(d+2)) → ℝ

def entry (v : Vector k d) (i : Fin k) (j : Fin (d+2)) := v (finProdFinEquiv (i,j))
def weight (v : Vector k d) (i : Fin k) := entry v i 0
def center (v : Vector k d) (i : Fin k) (j : Fin d) := entry v i j.castSucc.succ
def scale (v : Vector k d) (i : Fin k) := entry v i (Fin.last d).succ

def pack (p : Parameters k d) (l : Fin (k*(d+2))) : ℝ :=
  let ij := finProdFinEquiv.symm l
  Fin.cons (α := fun _ => ℝ) (p.weight ij.1 : ℝ) (Fin.snoc (α := fun _ => ℝ) (p.center ij.1) (p.scale ij.1 : ℝ)) ij.2

private theorem packEntry (p : Parameters k d) (i : Fin k) (j : Fin (d+2)) :
    entry (pack p) i j = Fin.cons (α := fun _ => ℝ) (p.weight i : ℝ) (Fin.snoc (α := fun _ => ℝ) (p.center i) (p.scale i : ℝ)) j := by
  simp [entry,pack]

@[simp] theorem weightPack (p : Parameters k d) (i : Fin k) :
    weight (pack p) i = (p.weight i : ℝ) := by simp [weight,packEntry]
@[simp] theorem centerPack (p : Parameters k d) (i : Fin k) :
    center (pack p) i = p.center i := by funext j; simp [center,packEntry]
@[simp] theorem scalePack (p : Parameters k d) (i : Fin k) :
    scale (pack p) i = (p.scale i : ℝ) := by simp [scale,packEntry]

theorem packWords (p : Parameters k d) : List.ofFn (pack p) = p.words := by
  rw [List.ofFn_mul]
  unfold Parameters.words
  congr 1
  apply congrArg List.ofFn
  funext i
  have hx (j : Fin (d+2)) {h : i.val * (d+2) + j.val < k * (d+2)} :
      pack p ⟨i.val*(d+2)+j.val,h⟩ = entry (pack p) i j := by
    apply congrArg (pack p)
    apply Fin.ext
    change i.val*(d+2)+j.val = j.val+(d+2)*i.val
    ac_rfl
  simp_rw [hx,packEntry]
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [List.ofFn_succ']
  simp

def region (p : Parameters k d) (t : ℕ) : Set (Vector k d) := {v |
  (∀ i, 0 ≤ weight v i) ∧ (∑ i, weight v i) = 1 ∧ (∀ i, 0 < scale v i) ∧
  ∃ τ : Equiv.Perm (Fin k), ∀ i,
    |weight v (τ i) - p.weight i| ≤ (p.weight i : ℝ) / t ∧
    Parameters.dist₂ (center v (τ i)) (p.center i) ≤ (p.scale i : ℝ) / t ∧
    |scale v (τ i) - p.scale i| ≤ (p.scale i : ℝ) / ((t : ℝ)*d)}

theorem region_measurable (p : Parameters k d) (t : ℕ) : MeasurableSet (region p t) := by
  classical
  unfold region
  simp only [Set.setOf_and, Set.setOf_forall, Set.setOf_exists]
  refine ((MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply _)).inter
    ((measurableSet_eq_fun ?_ measurable_const).inter
    ((MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply _)).inter
    (MeasurableSet.iUnion fun τ => MeasurableSet.iInter fun i => ?_))))
  · unfold weight entry
    fun_prop
  · unfold weight center scale entry Parameters.dist₂
    refine (measurableSet_le ?_ measurable_const).inter
      ((measurableSet_le ?_ measurable_const).inter (measurableSet_le ?_ measurable_const)) <;> fun_prop

theorem region_iff (p : Parameters k d) (t : ℕ) (v : Vector k d) :
    v ∈ region p t ↔ ∃ q : Parameters k d, List.ofFn v = q.words ∧ p.Accurate q t := by
  constructor
  · rintro ⟨hw,ht,hs,hacc⟩
    let q : Parameters k d := {
      weight := fun i => ⟨weight v i, hw i⟩
      center := center v
      scale := fun i => ⟨scale v i,(hs i).le⟩
      total := by apply NNReal.coe_injective; simpa using ht
      positive := hs }
    have rep : v = pack q := by
      funext z
      obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective z
      change entry v i j = entry (pack q) i j
      refine Fin.cases ?_ (fun l => ?_) j
      · exact (weightPack q i).symm
      · refine Fin.lastCases ?_ (fun a => ?_) l
        · exact (scalePack q i).symm
        · exact (congrFun (centerPack q i) a).symm
    exact ⟨q, rep ▸ packWords q, hacc⟩
  · rintro ⟨q, heq, hacc⟩
    have rep := List.ofFn_injective (heq.trans (packWords q).symm)
    subst v
    unfold region
    simp only [Set.mem_setOf_eq,weightPack,centerPack,scalePack,NNReal.coe_nonneg,implies_true,
      true_and,← NNReal.coe_sum,q.total,NNReal.coe_one]
    exact ⟨fun i => q.positive i,hacc⟩

/-- Unconditional measurability of the exact success event in the problem statement,
for every finite program and even when its run can fault. -/
theorem good_measurable (p : Parameters k d) (P : Machine.Program) (s R t n : ℕ) :
    MeasurableSet (good p P s R t n) := by
  apply (Decision.output_region_measurable P k d s R t n (k*(d+2))
    (region p t) (region_measurable p t)).congr
  ext h
  constructor
  · rintro ⟨v,hv,out⟩
    rcases (region_iff p t v).mp hv with ⟨q,he,ha⟩
    exact ⟨q,out.trans (congrArg some he),ha⟩
  · rintro ⟨q,out,ha⟩
    exact ⟨pack q,(region_iff p t _).mpr ⟨q,packWords q,ha⟩,out.trans (congrArg some (packWords q).symm)⟩

end SeparatedGMM.OutputRegion
