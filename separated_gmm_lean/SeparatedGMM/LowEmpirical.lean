import SeparatedGMM.LowInitializer
import Mathlib.Probability.Moments.SubGaussian

/-! A leave-two-out alternative to VC theory for the observable annulus test.
Given its two anchors, all the remaining samples of a planted group are independent. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace SeparatedGMM.LowEmpirical

variable {E : Type*} [MeasurableSpace E]
def count {n : ℕ} (S : Set E) (v : Fin n → E) : ℝ :=
  ∑ i,S.indicator (fun _ => (1:ℝ)) (v i)

omit [MeasurableSpace E] in
theorem count_eq_card {n : ℕ} (S : Set E) [DecidablePred (· ∈ S)] (v : Fin n → E) :
    count S v = (Finset.univ.filter (fun i => v i ∈ S)).card := by
  classical
  simp [count,Set.indicator_apply,Finset.sum_boole]

/-- One-sided additive Hoeffding for the observed count under the actual iid
product distribution; no parameter occurs in the statistic. -/
theorem overcount (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) (hn : 0<n)
    (S : Set E) (hm : MeasurableSet S) {a : ℝ} (ha : 0≤a) :
    (Sampling.tape μ n).real {v | (n:ℝ)*(μ.real S+a) ≤ count S v} ≤
      Real.exp (-2*n*a^2) := by
  classical
  let P := Sampling.tape μ n
  let Y := S.indicator (fun _ => (1:ℝ))
  let T := fun v : E => Y v - μ.real S
  have mY : Measurable Y := measurable_const.indicator hm
  have mean : ∫ v,Y v ∂μ = μ.real S := by simp [Y,integral_indicator hm,measureReal_def]
  have sub : HasSubgaussianMGF T ((‖(1:ℝ)-0‖₊/2)^2) μ := by
    have bounded : ∀ᵐ v ∂μ, Y v ∈ Icc (0:ℝ) 1 := ae_of_all _ fun v => by
      by_cases h : v ∈ S <;> simp [Y,h]
    simpa only [mean,T] using hasSubgaussianMGF_of_mem_Icc mY.aemeasurable bounded
  have mT : Measurable T := mY.sub_const _
  have iid := iIndepFun_pi (μ:=fun _ : Fin n => μ) (X:=fun _ => T) (fun _ => mT.aemeasurable)
  have per (i : Fin n) : HasSubgaussianMGF (fun v : Fin n → E => T (v i)) ((‖(1:ℝ)-0‖₊/2)^2) P := by
    have eval := measurePreserving_eval (fun _ : Fin n => μ) i
    have aux : HasSubgaussianMGF T ((‖(1:ℝ)-0‖₊/2)^2) ((Measure.pi (fun _ : Fin n => μ)).map (Function.eval i)) := by
      rwa [eval.map_eq]
    exact HasSubgaussianMGF.of_map eval.measurable.aemeasurable aux
  have bd := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s:=Finset.univ) iid
    (fun i _ => per i) (mul_nonneg (Nat.cast_nonneg n) ha)
  have incl : {v | (n:ℝ)*(μ.real S+a) ≤ count S v} ⊆
      {v : Fin n → E | n*a ≤ ∑ i,T (v i)} := by
    intro v hv
    change _ ≤ ∑ i,Y (v i) at hv
    simp only [Set.mem_setOf_eq,T,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    linarith
  apply ((measureReal_mono (μ:=P) incl).trans bd).trans_eq
  congr 1
  norm_num
  field_simp
  ring

variable [PseudoMetricSpace E] [BorelSpace E]
def innerBall (x : E) (r : ℝ) := {y | dist y x ≤ r}
def exterior (x : E) (r : ℝ) := {y | 2*r < dist y x}
def shell (x : E) (r : ℝ) := {y | r < dist y x ∧ dist y x ≤ 2*r}

def witness {N : ℕ} (s : ℕ) (x y : E) (v : Fin N → E) : Prop :=
  let r := dist x y
  0<r ∧ (N+2:ℕ) ≤ (3*s:ℝ)*(2+count (innerBall x r) v) ∧
    (N+2:ℕ) ≤ (3*s:ℝ)*(2+count (exterior x r) v) ∧
    ∀ j, v j ∉ shell x r

theorem fixedAnchors {N s : ℕ} (μ : Measure E) [IsProbabilityMeasure μ] (x y : E)
    (hs : 1≤s) (hn : 48*s≤N) {ε : ℝ} (he : 0<ε) (emax : ε≤1/(24*s:ℝ))
    (mass : ∀ x : E, ∀ r>0, 1/(4*s:ℝ) ≤ μ.real (innerBall x r) →
      1/(4*s:ℝ) ≤ μ.real (exterior x r) → ε ≤ μ.real (shell x r)) :
    (Sampling.tape μ N).real {v | witness s x y v} ≤ Real.exp (-2*N*ε^2) := by
  classical
  let r := dist x y
  let I := innerBall x r
  let O := exterior x r
  let S := shell x r
  have mi : MeasurableSet I := measurableSet_le (by fun_prop : Measurable (fun y => dist y x)) measurable_const
  have mo : MeasurableSet O := measurableSet_lt measurable_const (by fun_prop : Measurable (fun y => dist y x))
  have ms : MeasurableSet S := (measurableSet_lt measurable_const (by fun_prop : Measurable (fun y => dist y x))).inter
    (measurableSet_le (by fun_prop : Measurable (fun y => dist y x)) measurable_const)
  have sp : 0<(s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have hnr : 48*(s:ℝ) ≤ N := by exact_mod_cast hn
  have hN : 0<N := by omega
  have small (B : Set E) (mB : MeasurableSet B) (low : μ.real B < 1/(4*s:ℝ))
      (g : ∀ v : Fin N → E, witness s x y v → (N+2:ℕ) ≤ (3*s:ℝ)*(2+count B v)) :
      (Sampling.tape μ N).real {v | witness s x y v} ≤ Real.exp (-2*N*ε^2) := by
    apply (measureReal_mono (μ:=Sampling.tape μ N) ?_).trans (overcount μ N hN B mB he.le)
    intro v hv
    have times := g v hv
    push_cast at times
    have delta : μ.real B+ε ≤ 7/(24*s:ℝ) := by
      have eq : 1/(4*s:ℝ)+1/(24*s:ℝ) = 7/(24*s:ℝ) := by field_simp; ring
      linarith
    apply (mul_le_mul_of_nonneg_left delta (Nat.cast_nonneg N)).trans
    apply (le_of_mul_le_mul_left (a:=3*(s:ℝ)) _ (by positivity))
    have eq : (3*(s:ℝ))*((N:ℝ)*(7/(24*s:ℝ))) = (7/8)*(N:ℝ) := by field_simp; ring
    rw [eq]
    nlinarith
  by_cases hI : 1/(4*s:ℝ) ≤ μ.real I
  · by_cases hO : 1/(4*s:ℝ) ≤ μ.real O
    · apply (measureReal_mono (μ:=Sampling.tape μ N) ?_).trans (overcount μ N hN Sᶜ ms.compl he.le)
      intro v hv
      have h := mass x r hv.1 hI hO
      have every : count Sᶜ v = N := by
        have each (i : Fin N) : v i ∈ Sᶜ := hv.2.2.2 i
        simp [count,Set.indicator_of_mem (each _)]
      change _ ≤ count Sᶜ v
      rw [every,measureReal_compl ms]
      simp only [measureReal_univ_eq_one]
      exact (mul_le_mul_of_nonneg_left (by linarith : 1-μ.real S+ε ≤ 1) (Nat.cast_nonneg N)).trans_eq (by ring)
    · exact small O mo (lt_of_not_ge hO) (fun v hv => hv.2.2.1)
  · exact small I mi (lt_of_not_ge hI) (fun v hv => hv.2.1)

end SeparatedGMM.LowEmpirical
