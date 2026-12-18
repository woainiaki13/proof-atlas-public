import SeparatedGMM.LowAnchorPairs
import SeparatedGMM.LowGaussianAnnulus

/-! A numerical leave-two-out rejection guarantee for a planted group of iid
spherical observations. Its sample threshold is polynomial in s, k and d. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SeparatedGMM.LowEmpirical
open AffineSampling

def massDen (s d : ℕ) := 64*s^2*(LowGaussianAnnulus.meshCount s d+1)

/-- Numerical tail bound usable uniformly over a group's (random) empirical size. -/
theorem countCap {N D k : ℕ} (hN : 0<N) (hD : 0<D) (hk : 0<k)
    (hn : 10000*k*D^6 ≤ N) :
    ((N+2:ℕ):ℝ)*(N+1:ℕ)*Real.exp (-2*N*(1/(D:ℝ))^2) ≤ 1/(2000*k:ℝ) := by
  let x : ℝ := 2*(N:ℝ)*(1/(D:ℝ))^2
  have nx : 0<x := by dsimp [x]; positivity
  have nr : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have dr : 0 < (D:ℝ) := by exact_mod_cast hD
  have kr : 0 < (k:ℝ) := by exact_mod_cast hk
  have exp := Real.pow_div_factorial_le_exp x nx.le 3
  norm_num at exp
  have inv : Real.exp (-x) ≤ 6/x^3 := by
    rw [Real.exp_neg]
    apply (inv_le_comm₀ (Real.exp_pos _) (div_pos (by norm_num) (pow_pos nx 3))).mpr
    simpa [one_div] using exp
  have sch : 10000*(k:ℝ)*(D:ℝ)^6 ≤ N := by exact_mod_cast hn
  have pair : ((N+2:ℕ):ℝ)*(N+1:ℕ) ≤ 6*(N:ℝ)^2 := by
    push_cast
    nlinarith [sq_nonneg ((N:ℝ)-1)]
  have pos : 0≤Real.exp (-x) := (Real.exp_pos _).le
  change _*Real.exp (-2*N*(1/(D:ℝ))^2) ≤ _
  rw [show -2*(N:ℝ)*(1/(D:ℝ))^2= -x by dsimp [x]; ring]
  apply (mul_le_mul pair inv pos (by positivity)).trans
  dsimp [x]
  field_simp
  nlinarith only [sch,mul_nonneg kr.le (pow_nonneg dr.le 6)]

theorem euclideanGroup {d N s : ℕ} (μ : Point d) (σ : NNReal) (hσ : 0<σ)
    (hd : 0<d) (hs : 1≤s) (hn : 48*s≤N) :
    (Sampling.tape ((Screen.spherical μ σ).map vec) (N+2)).real
      {v | Annulus.rejected (fun a b => dist (v a) (v b)) s Finset.univ} ≤
      ((N+2:ℕ):ℝ)*(N+1:ℕ)*Real.exp (-2*N*(1/(massDen s d:ℝ))^2) := by
  let H := Screen.spherical μ σ
  let V := H.map vec
  have vpres : MeasurePreserving vec H V := ⟨mvec d,rfl⟩
  letI : IsProbabilityMeasure V := Measure.isProbabilityMeasure_map (mvec d).aemeasurable
  have mass (x : Vec d) (r : ℝ) (hr : 0<r)
      (inner : 1/(4*s:ℝ) ≤ V.real (innerBall x r)) (out : 1/(4*s:ℝ) ≤ V.real (exterior x r)) :
      1/(massDen s d:ℝ) ≤ V.real (shell x r) := by
    have mi : MeasurableSet (innerBall x r) := measurableSet_le (by fun_prop : Measurable (fun y => dist y x)) measurable_const
    have mo : MeasurableSet (exterior x r) := measurableSet_lt measurable_const (by fun_prop : Measurable (fun y => dist y x))
    have ms : MeasurableSet (shell x r) := (measurableSet_lt measurable_const (by fun_prop : Measurable (fun y => dist y x))).inter
      (measurableSet_le (by fun_prop : Measurable (fun y => dist y x)) measurable_const)
    rw [measureReal_def,←vpres.measure_preimage mi.nullMeasurableSet] at inner
    rw [measureReal_def,←vpres.measure_preimage mo.nullMeasurableSet] at out
    rw [measureReal_def,←vpres.measure_preimage ms.nullMeasurableSet]
    simpa only [massDen,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      LowGaussianAnnulus.sphericalMass hd s hs μ σ hσ x hr inner out
  have dp : 0<massDen s d := by dsimp [massDen]; positivity
  have max : 1/(massDen s d:ℝ) ≤ 1/(24*s:ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    have a : s≤s^2 := Nat.le_self_pow (by decide) s
    have b := Nat.mul_le_mul_left (64*s^2) (show 1≤LowGaussianAnnulus.meshCount s d+1 by omega)
    unfold massDen; exact_mod_cast (show 24*s ≤ _ by nlinarith only [a,b])
  have cap := rejectedGroup V hs hn (by positivity : (0:ℝ)<1/(massDen s d)) max mass
  exact cap

theorem singleGroup {d N s : ℕ} (μ : Point d) (σ : NNReal) (hσ : 0<σ)
    (hd : 0<d) (hs : 1≤s) (hn : 48*s≤N) :
    (Sampling.tape (Screen.spherical μ σ) (N+2)).real
      {v | Annulus.rejected (fun a b => dist (vec (v a)) (vec (v b))) s Finset.univ} ≤
      ((N+2:ℕ):ℝ)*(N+1:ℕ)*Real.exp (-2*N*(1/(massDen s d:ℝ))^2) := by
  let H := Screen.spherical μ σ
  let V := H.map vec
  have vpres : MeasurePreserving vec H V := ⟨mvec d,rfl⟩
  letI : IsProbabilityMeasure V := Measure.isProbabilityMeasure_map (mvec d).aemeasurable
  have cap := euclideanGroup μ σ hσ hd hs hn
  have whole := measurePreserving_pi (fun _ : Fin (N+2) => H) (fun _ => V) (fun _ => vpres)
  have proj := whole.measure_preimage_le {v | Annulus.rejected (fun a b => dist (v a) (v b)) s Finset.univ}
  exact (ENNReal.toReal_mono (measure_ne_top _ _) proj).trans cap

theorem singleGroupRisk {d N s k : ℕ} (μ : Point d) (σ : NNReal) (hσ : 0<σ)
    (hd : 0<d) (hs : 1≤s) (hk : 0<k) (hn : 48*s≤N) (hlarge : 10000*k*(massDen s d)^6≤N) :
    (Sampling.tape (Screen.spherical μ σ) (N+2)).real
      {v | Annulus.rejected (fun a b => dist (vec (v a)) (vec (v b))) s Finset.univ} ≤ 1/(2000*k:ℝ) :=
  (singleGroup μ σ hσ hd hs hn).trans (countCap (by omega) (by unfold massDen; positivity) hk hlarge)

theorem euclideanGroupRisk {d N s k : ℕ} (μ : Point d) (σ : NNReal) (hσ : 0<σ)
    (hd : 0<d) (hs : 1≤s) (hk : 0<k) (hn : 48*s≤N) (hlarge : 10000*k*(massDen s d)^6≤N) :
    (Sampling.tape ((Screen.spherical μ σ).map vec) (N+2)).real
      {v | Annulus.rejected (fun a b => dist (v a) (v b)) s Finset.univ} ≤ 1/(2000*k:ℝ) :=
  (euclideanGroup μ σ hσ hd hs hn).trans (countCap (by omega) (by unfold massDen; positivity) hk hlarge)

end SeparatedGMM.LowEmpirical
