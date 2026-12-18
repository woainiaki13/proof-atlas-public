import SeparatedGMM.MachineBasinFold
import SeparatedGMM.AffineData

/-! Exact algebra linking the three entries from the physical accumulator to the
original-space group mean and unbiased scalar variance, including empty groups. -/
noncomputable section
open scoped BigOperators
namespace SeparatedGMM.MachineBasin
open AffineSampling BasinScatter
variable {N d k : ℕ}

def columnSum (U : Finset (Fin N)) (X : Fin N → Point d) (a : Fin d) : ℝ :=
  ∑ j ∈ U, X j a

def columnSq (U : Finset (Fin N)) (X : Fin N → Point d) (a : Fin d) : ℝ :=
  ∑ j ∈ U, (X j a)^2

theorem meanValue (U : Finset (Fin N)) (X : Fin N → Point d) (a : Fin d) :
    meanU U X a=columnSum U X a/(U.card:ℝ) := by
  simp [AffineFit.centerCoord,Pi.smul_apply,Finset.sum_apply,columnSum,div_eq_inv_mul]

theorem scanValues (l : Fin N → Fin k) (i : Fin k) (X : Fin N → Point d) (a : Fin d) (v : Fin 3) :
    (∑ j, contributions (i.val:ℝ) ((l j).val:ℝ) (X j a) v)=
      ![((fiber l i).card:ℝ),columnSum (fiber l i) X a,columnSq (fiber l i) X a] v := by
  classical
  have eq (j : Fin N) : (((l j).val:ℝ)=(i.val:ℝ)) ↔ l j=i := by
    exact_mod_cast Fin.val_inj
  simp only [contributions,eq]
  fin_cases v <;> simp [fiber,columnSum,columnSq,Finset.sum_filter,ite_apply]

theorem scatterValue (U : Finset (Fin N)) (X : Fin N → Point d) :
    centerEnergy U X=∑ a, (columnSq U X a-columnSum U X a*meanU U X a) := by
  by_cases h : U.card=0
  · simp [Finset.card_eq_zero.mp h,centerEnergy,columnSq,columnSum]
  have pos : (0:ℝ)<U.card := by exact_mod_cast (Nat.pos_of_ne_zero h)
  rw [centerIdentity U (by omega) X]
  have ene (z : Point d) : energy z=∑ a,z a^2 := by
    simp [energy,EuclideanSpace.norm_sq_eq,vec,Real.norm_eq_abs]
  simp_rw [ene]
  rw [Finset.sum_comm,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro a _
  change columnSq U X a- (columnSum U X a / Real.sqrt (U.card:ℝ))^2=_
  rw [div_pow,Real.sq_sqrt pos.le,meanValue]
  ring

theorem scalarValue (U : Finset (Fin N)) (X : Fin N → Point d) :
    ((BasinInitialization.safeScale (variance U X)):ℝ) =
    if (U.card:ℝ)≤1 then 1 else
      let v := centerEnergy U X/((d:ℝ)*((U.card:ℝ)-1))
      if v≤0 then 1 else Real.sqrt v := by
  by_cases small : (U.card:ℝ)≤1
  · rw [if_pos small]
    have le1 : U.card≤1 := by exact_mod_cast small
    rcases Nat.eq_zero_or_pos U.card with h|h
    · simp [Finset.card_eq_zero.mp h,variance,centerEnergy,BasinInitialization.safeScale]
    · have co : U.card=1 := by omega
      simp [variance,co,BasinInitialization.safeScale]
  · rw [if_neg small]
    by_cases h : 0<variance U X
    · simp [BasinInitialization.safeScale,h,show ¬centerEnergy U X/((d:ℝ)*((U.card:ℝ)-1))≤0 from not_le.mpr h]
      rfl
    · simp [BasinInitialization.safeScale,h,show centerEnergy U X/((d:ℝ)*((U.card:ℝ)-1))≤0 from not_lt.mp h]

end SeparatedGMM.MachineBasin
