import SeparatedGMM.MachineOrderLearner

/-! Terminal interface between the machine realization and the unconditional
statistical estimate. It combines time and sample padding into the card's one
budget and allows the checked serializer to use a proper fallback. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SeparatedGMM.RecoveryCompilerInterface
open PhysicalLearner

/-- A sufficient realization condition at a fixed simulator parameter. The
program and its resource coefficients precede all public and private inputs. -/
def Realizes (A : ℕ) (prog : Machine.Program) (K e : ℕ) : Prop :=
  ∀ {k d s R t n : ℕ} (hk : 3≤k) (hd : 1≤d) (ks : k≤s) (hr : 1≤R) (ht : 3≤t)
    (cap : size A k d s R t hk ks hr≤n), K*(d+k+s+R+t)^e≤n →
    (∀ h : History d n, ∃ q : Parameters k d,output prog k d s R t n h=some q.words) ∧
    ∀ (P : Parameters k d), P.Promised s R separation → ∀ h : History d n,
      P.Accurate (MachineOrderLearner.read A k d s R t n hk hd ks hr (by omega) cap h) t →
      ∃ q : Parameters k d,output prog k d s R t n h=some q.words ∧ P.Accurate q t

theorem uniform_of_realizes
    (machine : ∀ A : ℕ,1≤A → ∃ (prog : Machine.Program) (K e : ℕ), Realizes A prog K e) :
    UniformRecovery := by
  obtain ⟨A,ha,prob⟩ := MachineOrderLearner.success
  obtain ⟨prog,K,e,exec⟩ := machine A ha
  obtain ⟨B,a,hB,he,tape⟩ := LearnerPadding.size_bound A
  have sge : 1≤separation := (show 1≤ProjectedCoarse.fullSep from
    (by decide : 1≤8192).trans ProjectedCoarse.sepLarge).trans (le_max_left ..)
  refine ⟨prog,separation,B+K,max a e,sge,by omega,by omega,?_⟩
  intro k d s R t hk hd ks hr ht P hp n
  let S := d+k+s+R+t
  have sp : 1≤S := by dsimp [S]; omega
  have up (x j : ℕ) (hx : x≤B+K) (hj : j≤max a e) : x*S^j≤n :=
    Nat.mul_le_mul hx (Nat.pow_le_pow_right sp hj)
  have ht' : 1≤t := by omega
  have cap : size A k d s R t hk ks hr≤n := (tape hk hd ks hr ht').trans (up _ _ (by omega) (le_max_left ..))
  obtain ⟨valid,accurate⟩ := exec hk hd ks hr ht cap (up K e (by omega) (le_max_right ..))
  have suc := (prob P hk hd ks hr ht' cap hp).2
  have event := measure_mono (μ:=historyLaw P n) (show
    {h | P.Accurate (MachineOrderLearner.read A k d s R t n hk hd ks hr ht' cap h) t}
      ⊆ good P prog s R t n from fun h hit => accurate P hp h hit)
  exact ⟨valid,OutputRegion.good_measurable P prog s R t n,
    (by apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp; norm_num [ENNReal.toReal_div] : (2/3:ENNReal)≤9259/10000).trans (suc.trans event)⟩

end SeparatedGMM.RecoveryCompilerInterface
