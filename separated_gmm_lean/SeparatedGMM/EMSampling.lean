import SeparatedGMM.ObservedEM
import SeparatedGMM.PhysicalPopulation
import SeparatedGMM.PhaseRecovery
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Physical moment and denominator estimates for the observed spherical EM update. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace SeparatedGMM.EMSampling
open ObservedEM PhysicalPopulation
variable {k d n : ℕ}

def minimum (q : Parameters k d) (hk : 0<k) : ℝ :=
  Finset.univ.inf' (show (Finset.univ : Finset (Fin k)).Nonempty from ⟨⟨0,hk⟩,by simp⟩)
    (fun i => (q.scale i:ℝ))

theorem minimum_exists (q : Parameters k d) (hk : 0<k) :
    ∃ j, minimum q hk=(q.scale j : ℝ) := by
  obtain ⟨j,_,eq⟩ := Finset.exists_mem_eq_inf' (s:=Finset.univ)
    (f:= fun i => (q.scale i:ℝ)) ⟨⟨0,hk⟩,by simp⟩
  exact ⟨j,eq⟩

theorem minimum_pos (q : Parameters k d) (hk : 0<k) : 0<minimum q hk := by
  obtain ⟨j,eq⟩ := minimum_exists q hk
  rw [eq]; exact q.positive j

theorem minimum_le (q : Parameters k d) (hk : 0<k) (i : Fin k) : minimum q hk ≤ q.scale i :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem posterior_eq (q : Parameters k d) {hmin : ℝ} (hm : 0<hmin) (i : Fin k) (x : Point d) :
    posterior q i x = exactScore q hmin i x/∑ j,exactScore q hmin j x := by
  simp_rw [exactScore_density,←Finset.mul_sum]
  unfold posterior pdf joint density
  rw [mul_div_mul_left _ _ (by positivity : (hmin*Real.sqrt (2*Real.pi))^d ≠ 0)]

theorem scaleBounds (p q : Parameters k d) (hd : 1≤d) {D : ℝ} (hD : D≤1/2)
    (bas : InBasin p q D) (i : Fin k) :
    (p.scale i:ℝ)^2/2 ≤ (q.scale i:ℝ)^2 ∧ (q.scale i:ℝ)^2 ≤ 3*(p.scale i:ℝ)^2/2 := by
  have r1 : 1 ≤ Real.sqrt d := (Real.le_sqrt (by norm_num) (by positivity)).2
    (by exact_mod_cast (by simpa using hd : 1^2 ≤ d))
  have h := (le_mul_of_one_le_left (abs_nonneg _) r1).trans ((bas i).2.2.trans
    (mul_le_mul_of_nonneg_left hD (sq_nonneg _)))
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]

def noiseSq (g : Point d) : ℝ := ∑ j,(g j)^2

theorem noise_nn (g : Point d) : 0≤noiseSq g := Finset.sum_nonneg fun _ _ => sq_nonneg _

abbrev planted (p : Parameters k d) (j : Fin k) (g : Point d) :=
  (PhaseRecovery.makeLabeled p (j,g)).2

theorem planted_energy (p q : Parameters k d) (hd : 1≤d) {D : ℝ} (hD : D≤1/2)
    (bas : InBasin p q D) (i : Fin k) (g : Point d) :
    radiusSq q i (planted p i g)/2 ≤ 1+2*noiseSq g := by
  let a := (p.scale i:ℝ)
  let b := (q.scale i:ℝ)
  let B := ∑ j,(p.center i j-q.center i j)^2
  have ap : 0<a := p.positive i
  have bp : 0<b := q.positive i
  have b0 : 0≤B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have bm : Real.sqrt B ≤ a/2 := ((bas i).2.1.trans (mul_le_mul_of_nonneg_left hD ap.le)).trans_eq (by ring)
  have bm2 := pow_le_pow_left₀ (Real.sqrt_nonneg B) bm 2
  rw [Real.sq_sqrt b0] at bm2
  have geom : (∑ j,(p.center i j+a*g j-q.center i j)^2) ≤ 2*B+2*a^2*noiseSq g := by
    dsimp [B,noiseSq]
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro j _
    nlinarith only [sq_nonneg (p.center i j-q.center i j-a*g j)]
  have eq : radiusSq q i (planted p i g) =
      (∑ j,(p.center i j+a*g j-q.center i j)^2)/b^2 := by
    simp [radiusSq,z,planted,PhaseRecovery.makeLabeled,a,b,div_pow,Finset.sum_div]
  rw [eq,div_div,div_le_iff₀ (by positivity)]
  have sb : a^2/2 ≤ b^2 := (scaleBounds p q hd hD bas i).1
  nlinarith [mul_le_mul_of_nonneg_right sb (noise_nn g),noise_nn g]

def envelope (s R d : ℕ) (g : Point d) : ℝ := 2*s + 4*(d:ℝ)*R + 1 + 2*noiseSq g

theorem planted_denominator (p q : Parameters k d) (hk : 0<k) (hd : 1≤d) {s R C : ℕ}
    (hs : 1≤s) (hR : 1≤R) (hp : p.Promised s R C) {D : ℝ} (hD : D≤1/2)
    (bas : InBasin p q D) (j : Fin k) (g : Point d) :
    Real.exp (-envelope s R d g) ≤ ∑ i,exactScore q (minimum q hk) i (planted p j g) := by
  let h := minimum q hk
  have sp : 0<(s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have rp : 0<(R:ℝ) := by exact_mod_cast (show 0<R by omega)
  have wh : (2*(s:ℝ))⁻¹ ≤ q.weight j := by
    have h1 := (abs_le.mp (bas j).1).1
    have h2 := mul_le_mul_of_nonneg_left hD (p.weight j).coe_nonneg
    have h3 := hp.1 j
    rw [one_div] at h3
    rw [mul_inv_rev]
    linarith
  obtain ⟨l,hl⟩ := minimum_exists q hk
  have hpos : 0<h := minimum_pos q hk
  have sh (a : Fin k) := scaleBounds p q hd hD bas a
  have lo (a : Fin k) : (p.scale a:ℝ) ≤ 2*q.scale a := by
    have hnn := (p.scale a).coe_nonneg
    have hnn' := (q.scale a).coe_nonneg
    nlinarith [(sh a).1,sq_nonneg ((q.scale a:ℝ)-(p.scale a:ℝ)/2),
      sq_nonneg (q.scale a:ℝ),sq_nonneg (p.scale a:ℝ)]
  have hi (a : Fin k) : (q.scale a:ℝ) ≤ 2*p.scale a := by
    apply (sq_le_sq₀ (q.scale a).coe_nonneg (by positivity)).mp
    nlinarith [(sh a).2,sq_nonneg (p.scale a:ℝ)]
  have ratio : (q.scale j:ℝ) ≤ 4*R*h := by
    change _ ≤ 4*R*minimum q hk
    rw [hl]
    nlinarith only [hi j,hp.2.1 j l,mul_le_mul_of_nonneg_left (lo l) rp.le]
  have er : Real.exp (-(4*(R:ℝ))) ≤ h / (q.scale j:ℝ) := by
    rw [Real.exp_neg]
    apply (inv_anti₀ (by positivity : 0<4*(R:ℝ)) (by linarith [Real.add_one_le_exp (4*(R:ℝ))])).trans
    rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (show (0:ℝ)<q.scale j from q.positive j)]
    linarith
  have ew : Real.exp (-(2*(s:ℝ))) ≤ q.weight j := by
    rw [Real.exp_neg]
    exact (inv_anti₀ (by positivity : 0<2*(s:ℝ)) (by linarith [Real.add_one_le_exp (2*(s:ℝ))])).trans wh
  have et := Real.exp_le_exp.mpr (neg_le_neg (planted_energy p q hd hD bas j g))
  have ep := pow_le_pow_left₀ (Real.exp_pos _).le er d
  have product := mul_le_mul (mul_le_mul ew ep (pow_nonneg (Real.exp_pos _).le d)
    (q.weight j).coe_nonneg) et (Real.exp_pos _).le
    (mul_nonneg (q.weight j).coe_nonneg (pow_nonneg (div_nonneg hpos.le (q.scale j).coe_nonneg) _))
  rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add] at product
  apply le_trans _ (Finset.single_le_sum (f:=fun i => exactScore q h i (planted p j g))
    (fun i _ => mul_nonneg (mul_nonneg (q.weight i).coe_nonneg
      (pow_nonneg (div_nonneg hpos.le (q.scale i).coe_nonneg) _)) (Real.exp_pos _).le) (Finset.mem_univ j))
  convert product using 2
  dsimp [envelope]
  ring

/-- One index for each scalar statistic in the update. -/
abbrev Coordinate (d : ℕ) := Bool ⊕ Fin d

def test (q : Parameters k d) (i : Fin k) (c : Coordinate d) (x : Point d) : ℝ :=
  match c with
  | .inl false => 1
  | .inl true => radiusSq q i x
  | .inr j => z q i x j

theorem measurable_test (q : Parameters k d) (i : Fin k) (c : Coordinate d) :
    Measurable (test q i c) := by
  rcases c with b|j
  · cases b <;> unfold test <;> first | exact measurable_const | unfold radiusSq z; fun_prop
  · unfold test z; fun_prop

theorem test_bound (q : Parameters k d) (i : Fin k) (c : Coordinate d) (x : Point d) :
    |test q i c x| ≤ 1+radiusSq q i x := by
  rcases c with b|j
  · cases b <;> simp [test,abs_of_nonneg (radius_nonneg ..),radius_nonneg]
  · change |z q i x j| ≤ _
    have e : (z q i x j)^2 ≤ radiusSq q i x :=
      Finset.single_le_sum (f:=fun j => (z q i x j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    nlinarith [sq_nonneg (|z q i x j|-1/2),sq_abs (z q i x j)]

def statistic (q : Parameters k d) (i : Fin k) (c : Coordinate d) (x : Point d) : ℝ :=
  posterior q i x * test q i c x

theorem mstat (q : Parameters k d) (i : Fin k) (c : Coordinate d) :
    Measurable (statistic q i c) := (measurable_posterior ..).mul (measurable_test ..)

def limit (d s R : ℕ) : ℕ := 5+4*s+8*d*R
def secondBound (d s R : ℕ) : ℕ := 2*(limit d s R)^2+32*d*(d+2)

theorem statistic_envelope (p q : Parameters k d) (hk : 0<k) (hd : 1≤d) {s R C : ℕ}
    (hs : 1≤s) (hR : 1≤R) (hp : p.Promised s R C) {D : ℝ} (hD : D≤1/2)
    (bas : InBasin p q D) (i j : Fin k) (g : Point d) (c : Coordinate d) :
    |statistic q i c (planted p j g)| ≤ (limit d s R:ℝ)+4*noiseSq g := by
  let x := planted p j g
  let h := minimum q hk
  let E := envelope s R d g
  let u := radiusSq q i x/2
  let w := posterior q i x
  have enz : 0≤E := by have := noise_nn g; unfold E envelope; positivity
  have un : 0≤u := div_nonneg (radius_nonneg ..) (by norm_num)
  have pp : 0<h := minimum_pos q hk
  have qe : prefactor q h i ≤ 1 := by
    have a : (h/(q.scale i:ℝ))^d ≤ 1 := pow_le_one₀ (div_nonneg pp.le (q.scale i).coe_nonneg)
      ((div_le_one (show (0:ℝ)<q.scale i from q.positive i)).mpr (minimum_le ..))
    have wgt : (q.weight i:ℝ) ≤ 1 := by
      exact_mod_cast (Finset.single_le_sum (f:=q.weight) (fun _ _ => zero_le _) (Finset.mem_univ i)).trans_eq q.total
    unfold prefactor
    exact ((mul_le_mul_of_nonneg_left a (q.weight i).coe_nonneg).trans_eq (mul_one _)).trans wgt
  have den := planted_denominator p q hk hd hs hR hp hD bas j g
  change Real.exp (-E) ≤ ∑ j,exactScore q h j x at den
  have tail : w ≤ Real.exp (E-u) := by
    dsimp [w]
    rw [posterior_eq q pp, div_le_iff₀ ((Real.exp_pos _).trans_le den)]
    calc
      exactScore q h i x ≤ Real.exp (-u) := (mul_le_mul_of_nonneg_right qe (Real.exp_pos _).le).trans_eq (one_mul _)
      _ = Real.exp (E-u) * Real.exp (-E) := by rw [←Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left den (Real.exp_pos _).le
  have wnn := (posterior_mem q i x).1
  have wle := (posterior_mem q i x).2
  have prod := Refinement.responsibility_envelope un enz wle tail
  change |w * test q i c x| ≤ _
  rw [abs_mul,abs_of_nonneg wnn]
  apply (mul_le_mul_of_nonneg_left (test_bound ..) wnn).trans
  dsimp [u,w,E,envelope] at prod
  dsimp [limit,w]
  push_cast
  linarith

def generator (p : Parameters k d) (pair : Fin k × Point d) := planted p pair.1 pair.2

theorem generatorLaw (p : Parameters k d) : MeasurePreserving (generator p)
    ((PhaseRecovery.labelLaw p).prod (Screen.gaussianPanel d)) p.law :=
  (Latent.forgetOne p).comp (PhaseRecovery.makeLabeledLaw p)

theorem noise_fourth (hd : 1≤d) : Integrable (fun g : Point d => (noiseSq g)^2) (Screen.gaussianPanel d) ∧
    (∫ g : Point d,(noiseSq g)^2 ∂Screen.gaussianPanel d) = (d:ℝ)*(d+2) := by
  have eq := Empirical.gaussian_radial_fourth_moment d (by omega)
  exact ⟨Integrable.of_integral_ne_zero (eq.trans_ne (by positivity)),eq⟩

/-- A numerical second-moment bound uniform in all physical locations and absolute scales. -/
theorem statistic_second (p q : Parameters k d) (hk : 0<k) (hd : 1≤d) {s R C : ℕ}
    (hs : 1≤s) (hR : 1≤R) (hp : p.Promised s R C) {D : ℝ} (hD : D≤1/2)
    (bas : InBasin p q D) (i : Fin k) (c : Coordinate d) :
    MemLp (statistic q i c) 2 p.law ∧
    (∫ x,(statistic q i c x)^2 ∂p.law) ≤ secondBound d s R := by
  let M := (PhaseRecovery.labelLaw p).prod (Screen.gaussianPanel d)
  let Y (v : Fin k × Point d) := statistic q i c (generator p v)
  let r (v : Fin k × Point d) := noiseSq v.2
  have raw := generatorLaw p
  have sndLaw : MeasurePreserving (Prod.snd : Fin k × Point d → _) M (Screen.gaussianPanel d) :=
    measurePreserving_snd
  have f := noise_fourth (d:=d) hd
  have mr : Measurable (fun g : Point d => (noiseSq g)^2) := by unfold noiseSq; fun_prop
  have ri : Integrable (fun v => (r v)^2) M := sndLaw.integrable_comp_of_integrable f.1
  have re : (∫ v,(r v)^2 ∂M) = (d:ℝ)*(d+2) :=
    by
    rw [←sndLaw.map_eq] at f
    exact (integral_map sndLaw.measurable.aemeasurable mr.aestronglyMeasurable).symm.trans f.2
  have mY : Measurable Y := (mstat ..).comp raw.measurable
  have B := Empirical.gaussian_envelope_second_moment (d:=d) (L:=(limit d s R:ℝ)) mY.aestronglyMeasurable ri re
    (ae_of_all M (fun v => by rw [Real.norm_eq_abs]; exact statistic_envelope p q hk hd hs hR hp hD bas i v.1 v.2 c))
  have m := mstat q i c
  have lhs : MemLp (statistic q i c) 2 p.law := by
    rw [←raw.map_eq]
    exact (memLp_map_measure_iff m.aestronglyMeasurable raw.measurable.aemeasurable).mpr B.1
  refine ⟨lhs,?_⟩
  rw [←raw.map_eq,integral_map raw.measurable.aemeasurable (m.pow_const 2).aestronglyMeasurable]
  simpa [Y,Real.norm_eq_abs,sq_abs,secondBound, Nat.cast_add,Nat.cast_mul,Nat.cast_pow,mul_assoc] using B.2

theorem scalar_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → ℝ} (hF : MemLp F 2 μ) (hn : 0<n) {V tau : ℝ}
    (hV : (∫ x,(F x)^2 ∂μ) ≤ V) (ht : 0<tau) :
    (Empirical.batchLaw μ n).real {t | tau ≤ |avg (fun j => F (t j)) - ∫ x,F x ∂μ|} ≤
      V / ((n:ℝ)*tau^2) := by
  let Z (t : Fin n → Ω) := Empirical.batchMean F t-∫ x,F x ∂μ
  have zLp : MemLp Z 2 (Empirical.batchLaw μ n) := (Empirical.batchMean_memLp hF).sub (memLp_const _)
  have mark := mul_meas_ge_le_integral_of_nonneg (μ:=Empirical.batchLaw μ n)
    (ae_of_all _ fun t => sq_nonneg (Z t)) zLp.integrable_sq (tau^2)
  have same : {t | tau^2 ≤ (Z t)^2} = {t | tau ≤ |avg (fun j => F (t j)) - ∫ x,F x ∂μ|} := by
    ext t
    change tau^2 ≤ (Z t)^2 ↔ _
    rw [←sq_abs (Z t),sq_le_sq₀ ht.le (abs_nonneg _)]
    simp [Z,avg,Empirical.batchMean,div_eq_inv_mul]
  rw [same,mul_comm] at mark
  rw [←div_div,le_div_iff₀ (sq_pos_of_pos ht)]
  exact mark.trans ((Empirical.scalar_batchMean_mse hF hn).trans (div_le_div_of_nonneg_right hV (Nat.cast_nonneg n)))

theorem batch_concentration (p q : Parameters k d) (hk : 0<k) (hd : 1≤d) {s R C : ℕ}
    (hs : 1≤s) (hR : 1≤R) (hp : p.Promised s R C) {D : ℝ} (hD : D≤1/2)
    (bas : InBasin p q D) (hn : 0<n) {tau : ℝ} (ht : 0<tau) :
    (Empirical.batchLaw p.law n).real {t | ∃ i c, tau ≤
      |avg (fun j => statistic q i c (t j)) - ∫ x,statistic q i c x ∂p.law|} ≤
        (k:ℝ)*(d+2)*secondBound d s R / ((n:ℝ)*tau^2) := by
  let bad (ic : Fin k × Coordinate d) := {t : Fin n → Point d | tau ≤
    |avg (fun j => statistic q ic.1 ic.2 (t j)) - ∫ x,statistic q ic.1 ic.2 x ∂p.law|}
  have eq : {t : Fin n → Point d | ∃ i c, tau ≤
      |avg (fun j => statistic q i c (t j)) - ∫ x,statistic q i c x ∂p.law|} = ⋃ ic,bad ic := by
    ext t; simp [bad]
  rw [eq]
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    _ ≤ ∑ _ : Fin k × Coordinate d, (secondBound d s R:ℝ)/((n:ℝ)*tau^2) := by
      apply Finset.sum_le_sum; rintro ⟨i,c⟩ _
      have b := statistic_second p q hk hd hs hR hp hD bas i c
      exact scalar_tail b.1 hn b.2 ht
    _ = _ := by simp [Coordinate]; ring

def typical (p : Parameters k d) (W : ℕ) : Set (Point d) :=
  {x | ∃ j, radiusSq p j x ≤ W}

theorem mtypical (p : Parameters k d) (W : ℕ) : MeasurableSet (typical p W) := by
  simp only [typical, Set.setOf_exists]
  apply MeasurableSet.iUnion; intro j
  exact measurableSet_le (by unfold radiusSq z; fun_prop) measurable_const

theorem planted_radius (p : Parameters k d) (j : Fin k) (g : Point d) :
    radiusSq p j (planted p j g) = noiseSq g := by
  have h : (p.scale j:ℝ) ≠ 0 := (show (0:ℝ)<p.scale j from p.positive j).ne'
  simp [radiusSq,z,planted,PhaseRecovery.makeLabeled,noiseSq,h]

theorem atypical (p : Parameters k d) (hd : 1≤d) (W : ℕ) (hw : 0<W) :
    p.law.real (typical p W)ᶜ ≤ (d:ℝ)*(d+2)/(W:ℝ)^2 := by
  let M := (PhaseRecovery.labelLaw p).prod (Screen.gaussianPanel d)
  let E := {g : Point d | (W:ℝ)^2 ≤ (noiseSq g)^2}
  have mE : MeasurableSet E := measurableSet_le measurable_const (by unfold noiseSq; fun_prop)
  have gen := generatorLaw p
  have sndLaw : MeasurePreserving (Prod.snd : Fin k × Point d → _) M (Screen.gaussianPanel d) :=
    measurePreserving_snd
  have inc : generator p ⁻¹' (typical p W)ᶜ ⊆ Prod.snd ⁻¹' E := by
    rintro ⟨j,g⟩ bad
    have val : ¬radiusSq p j (planted p j g) ≤ W := fun yes => bad ⟨j,yes⟩
    rw [planted_radius] at val
    exact pow_le_pow_left₀ (Nat.cast_nonneg W) (le_of_not_ge val) 2
  have bound := measureReal_mono (μ:=M) inc
  rw [show M.real (generator p ⁻¹' (typical p W)ᶜ) = p.law.real (typical p W)ᶜ from
    congrArg ENNReal.toReal (gen.measure_preimage (mtypical p W).compl.nullMeasurableSet),
    show M.real (Prod.snd ⁻¹' E) = (Screen.gaussianPanel d).real E from
      congrArg ENNReal.toReal (sndLaw.measure_preimage mE.nullMeasurableSet)] at bound
  apply bound.trans
  rw [le_div_iff₀ (by positivity : 0<(W:ℝ)^2),mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (μ:=Screen.gaussianPanel d) (ae_of_all _
    (fun g : Point d => sq_nonneg (noiseSq g))) (noise_fourth hd).1 ((W:ℝ)^2)).trans_eq (noise_fourth hd).2

theorem atypical_batch (p : Parameters k d) (hd : 1≤d) (W : ℕ) (hw : 0<W) :
    (Empirical.batchLaw p.law n).real {t | ∃ a, t a ∉ typical p W} ≤
      (n:ℝ)*((d:ℝ)*(d+2)/(W:ℝ)^2) := by
  rw [Set.setOf_exists]
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    _ ≤ ∑ _ : Fin n, (d:ℝ)*(d+2)/(W:ℝ)^2 := by
      apply Finset.sum_le_sum; intro a _
      have ev := measurePreserving_eval (fun _ : Fin n => p.law) a
      exact (congrArg ENNReal.toReal (ev.measure_preimage
        (mtypical p W).compl.nullMeasurableSet)).trans_le (atypical p hd W hw)
    _ = _ := by simp

def energyCap (d s R W : ℕ) := 2*s+4*d*R+1+2*W
def precision (d k s R W U : ℕ) := 4*energyCap d s R W + (1600*k*U+4)

theorem precision_budget (k A U : ℕ) (hU : 0<U) :
    16*(k:ℝ)*(100/((2^(4*A+(1600*k*U+4)):ℕ):ℝ)) ≤
      (1/(U:ℝ))*((1/(4:ℝ)^A)^2) := by
  have grow (b : ℕ) : b ≤ 2^b := by
    induction b with
    | zero => simp
    | succ b ih => rw [pow_succ]; have := Nat.one_le_two_pow (n:=b); omega
  have h : (1600*(k:ℝ)*U) ≤ (2:ℝ)^(1600*k*U+4) := by
    exact_mod_cast ((Nat.le_add_right (1600*k*U) 4).trans (grow _))
  push_cast
  rw [pow_add,show (2:ℝ)^(4*A) = ((4:ℝ)^A)^2 by rw [pow_mul,←pow_mul (4:ℝ),Nat.mul_comm A 2,pow_mul]; norm_num]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (show 0≤((4:ℝ)^A)^2 by positivity)]

theorem numerical_weighted (p q : Parameters k d) (hk : 0<k) (hd : 1≤d)
    {s R C W U : ℕ} (hs : 1≤s) (hR : 1≤R) (hp : p.Promised s R C)
    {D : ℝ} (hD : D≤1/2) (bas : InBasin p q D) (hU : 0<U) (i : Fin k)
    (x : Point d) (xt : x ∈ typical p W) :
    (1+radiusSq q i x)*|resp (precision d k s R W U) q (minimum q hk) i x -
      posterior q i x| ≤ 1/(U:ℝ) := by
  obtain ⟨j,typ⟩ := xt
  let g := z p j x
  have px : planted p j g = x := by
    ext a; unfold planted PhaseRecovery.makeLabeled
    dsimp [g,z]
    field_simp [(show (0:ℝ)<p.scale j from p.positive j).ne']
    ring
  have gg : noiseSq g ≤ W := typ
  let A := energyCap d s R W
  have ecap : envelope s R d g ≤ (A:ℝ) := by dsimp [A,envelope,energyCap]; push_cast; linarith
  have lower : 1/(4:ℝ)^A ≤ Real.exp (-envelope s R d g) := by
    rw [one_div,Real.exp_neg]
    apply inv_anti₀ (Real.exp_pos _)
    have efour : Real.exp 1 ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
    apply (Real.exp_le_exp.mpr ecap).trans
    simpa [←Real.exp_nat_mul] using pow_le_pow_left₀ (Real.exp_pos _).le efour A
  have hZ := (planted_denominator p q hk hd hs hR hp hD bas j g)
  rw [px] at hZ
  have h := weighted_resp_precision (precision d k s R W U) (by simp [precision]; omega) q
    (minimum_pos q hk) (minimum_le q hk) x i (by positivity : 0<1/(4:ℝ)^A)
    (by positivity : 0≤1/(U:ℝ)) (lower.trans hZ) (precision_budget k A U hU)
  rw [←posterior_eq q (minimum_pos q hk)] at h
  exact h

theorem numerical_on_typical (p q : Parameters k d) (hk : 0<k) (hd : 1≤d)
    {s R C W U : ℕ} (hs : 1≤s) (hR : 1≤R) (hp : p.Promised s R C)
    {D : ℝ} (hD : D≤1/2) (bas : InBasin p q D) (hU : 0<U) (i : Fin k)
    (c : Coordinate d) (x : Point d) (xt : x ∈ typical p W) :
    |resp (precision d k s R W U) q (minimum q hk) i x * test q i c x -
      statistic q i c x| ≤ 1/(U:ℝ) := by
  have h := numerical_weighted p q hk hd hs hR hp hD bas hU i x xt
  change |_*test q i c x - _*test q i c x| ≤ _
  rw [←sub_mul,abs_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_right (test_bound ..) (abs_nonneg _)).trans h

end SeparatedGMM.EMSampling
