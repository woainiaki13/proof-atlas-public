import SeparatedGMM.Latent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Section 4's scale bracket is an observable minimum from independent pairs of
unlabeled observations. The component indices in the proof never enter the minimum. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace SeparatedGMM.ScalePilot
variable {k d : ℕ}
abbrev component (p : Parameters k d) (i : Fin k) := Screen.spherical (p.center i) (p.scale i)
abbrev pairLaw (p : Parameters k d) := p.law.prod p.law
def distance (z : Point d × Point d) := Screen.radius 0 (z.1-z.2)
theorem distance_measurable : Measurable (distance (d:=d)) := by
  unfold distance Screen.radius Screen.sqDistance
  fun_prop

theorem mixturePairs (p : Parameters k d) (S : Set (Point d × Point d)) (hm : MeasurableSet S) :
    (pairLaw p).real S = ∑ i, ∑ j, (p.weight i : ℝ)*(p.weight j : ℝ)*
      ((component p i).prod (component p j)).real S := by
  let l (i : Fin k) := (p.weight i : ℝ≥0∞) • component p i
  have e : p.law = Measure.sum l := (Measure.sum_fintype _).symm
  change (p.law.prod p.law S).toReal = _
  rw [e,Measure.prod_sum]
  simp only [Measure.sum_apply _ hm,tsum_fintype, l, Measure.prod_smul_left,
    Measure.prod_smul_right, Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun _ _ => by finiteness), Fintype.sum_prod_type]
  simp [ENNReal.toReal_mul,measureReal_def,mul_assoc,mul_left_comm]

theorem scalarInterval {v : NNReal} {b a : ℝ} (μ : ℝ) (hb : 0 < b) (hvar : b^2 ≤ (v:ℝ))
    (ha : 0 ≤ a) : (gaussianReal μ v).real (Set.Icc (-a) a) ≤ 2*a/b := by
  have hv : 0 < (v:ℝ) := (sq_pos_of_pos hb).trans_le hvar
  have hn : v ≠ 0 := by exact_mod_cast hv.ne'
  have hbase : b ≤ Real.sqrt (2*Real.pi*v) := by
    apply (Real.le_sqrt hb.le (by positivity)).2
    exact hvar.trans (le_mul_of_one_le_left hv.le (by linarith [Real.two_le_pi]))
  have bound (x : ℝ) : gaussianPDFReal μ v x ≤ b⁻¹ := by
    unfold gaussianPDFReal
    have E : Real.exp (-(x-μ)^2/(2*v)) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have h := inv_anti₀ hb hbase
    exact (mul_le_of_le_one_right (by positivity) E).trans h
  rw [measureReal_def,gaussianReal_apply_eq_integral μ hn,ENNReal.toReal_ofReal
    (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  calc
    _ ≤ ∫ _ : ℝ in Set.Icc (-a) a, b⁻¹ := integral_mono
      (integrable_gaussianPDFReal _ _).restrict (integrableOn_const (hs := by simp)) bound
    _ = _ := by simp [Real.volume_real_Icc,div_eq_mul_inv]; rw [max_eq_left (by linarith)]; simp [two_mul]

theorem pairSmall {a b : ℝ} (hb : 0 < b) (ha : 0 ≤ a) (hd : 0 < d)
    (μ ν : Point d) (σ τ : NNReal) (hbσ : b ≤ σ) :
    ((Screen.spherical μ σ).prod (Screen.spherical ν τ)).real {z | distance z ≤ a} ≤ 2*a/b := by
  let j : Fin d := ⟨0,hd⟩
  let v := σ^2+τ^2
  have hpres := (measurePreserving_eval (fun i => gaussianReal (μ i-ν i) v) j).comp
    (Screen.pairDifference μ ν σ τ)
  have sub : {z | distance z ≤ a} ⊆ ((fun z : Point d × Point d => (z.1-z.2) j) ⁻¹' Set.Icc (-a) a) := by
    intro z hz
    have rad : Real.sqrt (Screen.sqDistance 0 (z.1-z.2)) ≤ a := hz
    have each := Finset.single_le_sum (f := fun i : Fin d => ((z.1-z.2) i - (0 : Point d) i)^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    have sq := (Real.sqrt_le_left ha).mp rad
    change _ ≤ Screen.sqDistance 0 (z.1-z.2) at each
    simp only [Pi.zero_apply,sub_zero] at each
    exact ⟨by nlinarith [each.trans sq,sq_nonneg ((z.1-z.2) j+a)], by nlinarith [each.trans sq,sq_nonneg ((z.1-z.2) j-a)]⟩
  have he := congrArg ENNReal.toReal (hpres.measure_preimage (s := Set.Icc (-a) a) measurableSet_Icc.nullMeasurableSet)
  refine (measureReal_mono sub).trans (he.trans_le (scalarInterval _ hb ?_ ha))
  dsimp [v]
  nlinarith [sq_nonneg (τ:ℝ),pow_le_pow_left₀ hb.le hbσ 2]

theorem lowerPair (p : Parameters k d) (hd : 0 < d) {b a : ℝ}
    (hb : 0 < b) (hmin : ∀ i, b ≤ p.scale i) (ha : 0 ≤ a) :
    (pairLaw p).real {z | distance z ≤ a} ≤ 2*a/b := by
  rw [mixturePairs p _ (measurableSet_le distance_measurable measurable_const)]
  have ht : ∑ i, (p.weight i : ℝ) = 1 := by exact_mod_cast p.total
  calc
    _ ≤ ∑ i, ∑ j, (p.weight i:ℝ)*(p.weight j:ℝ)*(2*a/b) := by
      gcongr with i _ j _
      exact pairSmall hb ha hd _ _ _ _ (hmin i)
    _ = _ := by simp [← Finset.sum_mul,← Finset.mul_sum,ht]

/-- A same-component pair with arbitrary common mean lands in a ball of radius
four times the maximum scale times the square root of the dimension. -/
theorem equalPair (μ : Point d) (σ : NNReal) (hσ : 0 < σ) {b : ℝ} (hb : (σ:ℝ) ≤ b)
    (hd : 0 < d) : 1/17 ≤ ((Screen.spherical μ σ).prod (Screen.spherical μ σ)).real
      {z | distance z ≤ 4*b*Real.sqrt d} := by
  let δ := NNReal.sqrt (σ^2+σ^2)
  have hδ : δ ^ 2 = σ^2+σ^2 := NNReal.sq_sqrt _
  have hs : 0 < (σ:ℝ) := by exact_mod_cast hσ
  have hdR : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd2 : (δ:ℝ)^2=(σ:ℝ)^2+σ^2 := by exact_mod_cast hδ
  have hpos : 0 < δ := NNReal.sqrt_pos.mpr (by positivity)
  have hle : (δ:ℝ) ≤ 2*b := by nlinarith [sq_nonneg ((δ:ℝ)-σ),sq_nonneg ((δ:ℝ)-2*σ)]
  let B := 4*b*Real.sqrt d
  have law : MeasurePreserving (fun z : Point d × Point d => z.1-z.2)
      ((Screen.spherical μ σ).prod (Screen.spherical μ σ)) (Screen.spherical 0 δ) := by
    simpa [Screen.spherical,hδ] using Screen.pairDifference μ μ σ σ
  let S : Set (Point d) := {z | B < Screen.radius 0 z}
  have mS : MeasurableSet S := measurableSet_lt measurable_const (by unfold Screen.radius Screen.sqDistance; fun_prop)
  have he := congrArg ENNReal.toReal (law.measure_preimage (s:=S) mS.nullMeasurableSet)
  have hh := Screen.sphericalUpperTail (0 : Point d) hpos (ε:=1) (b:=B) (by norm_num) le_rfl (by
    dsimp [B]; nlinarith [mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg (d:ℝ))])
  have htail : (Screen.spherical 0 δ).real S ≤ Real.exp (-(d:ℝ)/16) :=
    (measureReal_mono (μ := Screen.spherical 0 δ)
      (show S ⊆ {x | B ≤ Real.sqrt (Screen.sqDistance 0 x)} from by intro y hy; change B < Real.sqrt (Screen.sqDistance 0 y) at hy; exact hy.le)).trans (by simpa using hh)
  have rexp : Real.exp (-(d:ℝ)/16) ≤ 16/17 := by
    rw [neg_div,Real.exp_neg]
    have v := Real.add_one_le_exp ((d:ℝ)/16)
    apply (inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<16/17)).mpr
    norm_num
    linarith
  have hc := measureReal_add_measureReal_compl (μ := (Screen.spherical μ σ).prod (Screen.spherical μ σ))
    (measurableSet_le distance_measurable (measurable_const (a:=B)))
  rw [measureReal_univ_eq_one] at hc
  have eq : {z : Point d × Point d | distance z ≤ B}ᶜ = (fun z : Point d × Point d => z.1-z.2) ⁻¹' S := by
    ext z; simp [S,distance]
  rw [eq] at hc
  change ((Screen.spherical μ σ).prod (Screen.spherical μ σ)).real _ = (Screen.spherical 0 δ).real S at he
  linarith only [hc,he,htail,rexp]

theorem upperPair (p : Parameters k d) (hd : 0 < d) (hk : 0 < k) {b : ℝ}
    (hmax : ∀ i, (p.scale i:ℝ) ≤ b) :
    1/(17*(k:ℝ)) ≤ (pairLaw p).real {z | distance z ≤ 4*b*Real.sqrt d} := by
  rw [mixturePairs p _ (measurableSet_le distance_measurable measurable_const)]
  have ht : ∑ i, (p.weight i:ℝ) = 1 := by exact_mod_cast p.total
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin k => (1:ℝ))
    (fun i => (p.weight i:ℝ))
  simp [ht] at hsq
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  calc
    _ ≤ (∑ i, (p.weight i:ℝ)^2)*(1/17) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    _ = ∑ i, (p.weight i:ℝ)*(p.weight i:ℝ)*(1/17) := by simp [Finset.sum_mul,pow_two]
    _ ≤ _ := by
      apply Finset.sum_le_sum; intro i _
      exact (mul_le_mul_of_nonneg_left (equalPair _ _ (p.positive i) (hmax i) hd) (by positivity)).trans
        (Finset.single_le_sum (f := fun j : Fin k => (p.weight i:ℝ)*(p.weight j:ℝ)*
          ((component p i).prod (component p j)).real {z | distance z ≤ 4*b*Real.sqrt d})
          (fun j _ => mul_nonneg (by positivity) measureReal_nonneg) (Finset.mem_univ i))

/-- One observable number per independent raw pair. -/
def pilotMin {n : ℕ} (hn : 0 < n) (z : Fin n → Point d × Point d) : ℝ :=
  Finset.univ.inf' ⟨⟨0,hn⟩,Finset.mem_univ _⟩ (fun i => distance (z i))

private theorem failurePower {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (n : ℕ) :
    (1-u)^n ≤ 1/(1+n*u) := by
  apply (le_div_iff₀ (by positivity)).2
  induction n with
  | zero => simp
  | succ n ih =>
    have non : 0 ≤ (1-u)^n := pow_nonneg (sub_nonneg.mpr hu') _
    rw [pow_succ,Nat.cast_succ]
    nlinarith only [ih,mul_nonneg non (mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) (sq_nonneg u))]

theorem minFailure (p : Parameters k d) (hd : 0 < d) (hk : 0 < k)
    {lo hi a : ℝ} (hlo : 0 < lo) (hmin : ∀ i, lo ≤ p.scale i)
    (hmax : ∀ i, (p.scale i:ℝ) ≤ hi) (ha : 0 ≤ a) (n : ℕ) (hn : 0 < n) :
    (Measure.pi (fun _ : Fin n => pairLaw p)).real
      {z | pilotMin hn z < a ∨ 4*hi*Real.sqrt d < pilotMin hn z} ≤
      n*(2*a/lo) + 1/(1+n*(1/(17*(k:ℝ)))) := by
  classical
  let μ := pairLaw p
  let tape := Measure.pi (fun _ : Fin n => μ)
  let bad := {x : Point d × Point d | 4*hi*Real.sqrt d < distance x}
  let L := ⋃ i : Fin n, {z : Fin n → Point d × Point d | distance (z i) ≤ a}
  let U := Set.univ.pi (fun _ : Fin n => bad)
  have mA : MeasurableSet {x : Point d × Point d | distance x ≤ a} :=
    measurableSet_le distance_measurable measurable_const
  have l : tape.real L ≤ n*(2*a/lo) := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have le (i : Fin n) : tape.real {z | distance (z i) ≤ a} ≤ 2*a/lo := by
      have h := congrArg ENNReal.toReal ((measurePreserving_eval (fun _ : Fin n => μ) i).measure_preimage mA.nullMeasurableSet)
      exact h.trans_le (lowerPair p hd hlo hmin ha)
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => le i)
  have good := upperPair p hd hk hmax
  have total := measureReal_add_measureReal_compl (μ := μ)
    (measurableSet_le distance_measurable (measurable_const (a := 4*hi*Real.sqrt d)))
  rw [measureReal_univ_eq_one] at total
  have hcom : {x : Point d × Point d | distance x ≤ 4*hi*Real.sqrt d}ᶜ = bad := by ext x; simp [bad]
  rw [hcom] at total
  have prob : μ.real bad ≤ 1-1/(17*(k:ℝ)) := by linarith only [total,good]
  have hkR : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have u : tape.real U ≤ 1/(1+n*(1/(17*(k:ℝ)))) := by
    change (Measure.pi (fun _ : Fin n => μ) (Set.univ.pi _)).toReal ≤ _
    rw [Measure.pi_pi]; simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow]
    exact (pow_le_pow_left₀ measureReal_nonneg prob n).trans
      (failurePower (by positivity) (by apply (div_le_one (by positivity)).2; linarith) _)
  have sub : {z | pilotMin hn z < a ∨ 4*hi*Real.sqrt d < pilotMin hn z} ⊆ L ∪ U := by
    intro z hz
    rcases hz with h|h
    · left
      obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_inf' ⟨⟨0,hn⟩,Finset.mem_univ _⟩ (fun i : Fin n => distance (z i))
      exact Set.mem_iUnion.mpr ⟨i,by change distance (z i) ≤ a; exact (by simpa [pilotMin,he] using h.le)⟩
    · right
      intro i _
      exact h.trans_le (Finset.inf'_le _ (Finset.mem_univ i))
  exact (measureReal_mono (μ:=tape) sub).trans ((measureReal_union_le L U).trans (add_le_add l u))

/-- An explicit 99% minimum-distance bracket, uniform in the means, absolute scale and weights. -/
theorem scaleBracket (p : Parameters k d) (hd : 0 < d) (hk : 0 < k)
    {lo hi : ℝ} (hlo : 0 < lo) (hmin : ∀ i, lo ≤ p.scale i) (hmax : ∀ i, (p.scale i:ℝ) ≤ hi) :
    let n := 3400*k
    let hn : 0 < n := Nat.mul_pos (by norm_num) hk
    (Measure.pi (fun _ : Fin n => pairLaw p)).real
      {z | pilotMin hn z < lo/(2000000*k) ∨ 4*hi*Real.sqrt d < pilotMin hn z} ≤ 1/100 := by
  dsimp only
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  refine (minFailure p hd hk hlo hmin hmax (by positivity) _ _).trans ?_
  push_cast
  field_simp
  nlinarith

/-- A single-coordinate marginal retains the same mixture weights and scales. -/
def marginal (p : Parameters k d) (c : Fin d) : Parameters k 1 where
  weight := p.weight
  center := fun i _ => p.center i c
  scale := p.scale
  total := p.total
  positive := p.positive

def select (c : Fin d) (x : Point d) : Point 1 := fun _ => x c

theorem marginalLaw (p : Parameters k d) (c : Fin d) :
    MeasurePreserving (select c) p.law (marginal p c).law := by
  have hm : Measurable (select c) := measurable_pi_lambda _ (fun _ => measurable_pi_apply c)
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS]
  simp only [Parameters.law,Measure.finset_sum_apply,Measure.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  let g := gaussianReal (p.center i c) (p.scale i^2)
  have hc := (measurePreserving_funUnique g (Fin 1)).symm.comp
    (measurePreserving_eval (fun j => gaussianReal (p.center i j) (p.scale i^2)) c)
  have pres : MeasurePreserving (select c) (component p i) (component (marginal p c) i) := hc
  rw [pres.measure_preimage hS.nullMeasurableSet]
  rfl

/-- A common pilot for the simulator uses one coordinate of the actual full-dimensional
sample stream. At the fixed accuracy required by the main theorem, a single longer
block already suffices; the bounds are independent of the absolute locations. -/
theorem simulatorPilot (p : Parameters k d) (c : Fin d) (hk : 0 < k) {lo hi : ℝ}
    (hlo : 0 < lo) (hmin : ∀ i, lo ≤ p.scale i) (hmax : ∀ i, (p.scale i:ℝ) ≤ hi) :
    let n := 34000*k
    let hn : 0 < n := Nat.mul_pos (by norm_num) hk
    let scalarMin (x : Fin n → Point d × Point d) :=
      Finset.univ.inf' ⟨⟨0,hn⟩, Finset.mem_univ _⟩ (fun i => |(x i).1 c-(x i).2 c|)
    (Measure.pi (fun _ : Fin n => pairLaw p)).real
      {x | scalarMin x < lo/(200000000*k) ∨ 4*hi < scalarMin x} ≤ 1/400 := by
  dsimp only
  let n := 34000*k
  have hn : 0 < n := Nat.mul_pos (by norm_num) hk
  let q := marginal p c
  let T (x : Fin n → Point d × Point d) (i : Fin n) := (select c (x i).1,select c (x i).2)
  let a := lo/(200000000*k)
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have law : MeasurePreserving T (Measure.pi (fun _ : Fin n => pairLaw p))
      (Measure.pi (fun _ : Fin n => pairLaw q)) := measurePreserving_pi _ _
        (fun _ => (marginalLaw p c).prod (marginalLaw p c))
  let M (y : Fin n → Point 1 × Point 1) := pilotMin hn y
  have cDist : Continuous (distance (d:=1)) := by unfold distance Screen.radius Screen.sqDistance; fun_prop
  have mM : Measurable M := (Continuous.finset_inf'_apply _ (fun i _ => cDist.comp (continuous_apply i))).measurable
  let S := {y | M y < a ∨ 4*hi < M y}
  have mS : MeasurableSet S := (measurableSet_lt mM measurable_const).union (measurableSet_lt measurable_const mM)
  have tr := congrArg ENNReal.toReal (law.measure_preimage mS.nullMeasurableSet)
  have eq (x : Fin n → Point d × Point d) : M (T x) =
      Finset.univ.inf' ⟨⟨0,hn⟩,Finset.mem_univ _⟩ (fun i => |(x i).1 c-(x i).2 c|) := by
    unfold M pilotMin
    congr 1
    funext i
    simp [distance, Screen.radius, Screen.sqDistance, T, select, Real.sqrt_sq_eq_abs]
  change (Measure.pi (fun _ : Fin n => pairLaw p)).real {x | _} ≤ _
  rw [show {x | Finset.univ.inf' ⟨⟨0,hn⟩,Finset.mem_univ _⟩ (fun i => |(x i).1 c-(x i).2 c|) < a ∨
    4*hi < Finset.univ.inf' ⟨⟨0,hn⟩,Finset.mem_univ _⟩ (fun i => |(x i).1 c-(x i).2 c|)} = T ⁻¹' S by
      ext x; simp [S,eq]]
  refine tr.trans_le ?_
  have l := minFailure q (by decide) hk hlo hmin hmax ha n hn
  have l' : (Measure.pi (fun _ : Fin n => pairLaw q)).real S ≤ n*(2*a/lo) + 1/(1+n*(1/(17*(k:ℝ)))) := by
    simpa [S,M] using l
  refine l'.trans ?_
  dsimp [a,n]; push_cast
  field_simp
  nlinarith

/-- Use both halves of one raw iid batch, pairing the entries with the same index. -/
def makePairs {α : Type*} {n : ℕ} (x : Fin (n+n) → α) (i : Fin n) : α × α :=
  (x (Fin.castAdd n i),x (Fin.natAdd n i))

theorem makePairsLaw {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (n : ℕ) : MeasurePreserving makePairs (Measure.pi (fun _ : Fin (n+n) => μ))
      (Measure.pi (fun _ : Fin n => μ.prod μ)) := by
  let e : Fin n ⊕ Fin n ≃ Fin (n+n) := finSumFinEquiv
  have a := (measurePreserving_piCongrLeft (fun _ : Fin (n+n) => μ) e).symm
  have b := measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => μ)
  have c := (measurePreserving_arrowProdEquivProdArrow α α (Fin n) (fun _ => μ) (fun _ => μ)).symm
  exact c.comp (b.comp a)

/-- Start and end of the geometric grid in Section 4, directly on the raw observation
stream. Failure includes a zero observed minimum or any uncovered true scale. -/
theorem rawScaleGrid (p : Parameters k d) (hd : 0 < d) (hk : 0 < k) {lo hi R : ℝ}
    (hlo : 0 < lo) (hmin : ∀ i, lo ≤ p.scale i) (hmax : ∀ i, (p.scale i:ℝ) ≤ hi)
    (hR : 1 ≤ R) (hRatio : hi ≤ R*lo) :
    let n := 3400*k
    let hn : 0 < n := Nat.mul_pos (by norm_num) hk
    (Measure.pi (fun _ : Fin (n+n) => p.law)).real {x |
      let v := pilotMin hn (makePairs x)
      ¬ (0 < v ∧ ∀ i, v/(4*R*Real.sqrt d) ≤ (p.scale i:ℝ) ∧
        (p.scale i:ℝ) ≤ 2000000*k*R*v)} ≤ 1/100 := by
  dsimp only
  let n := 3400*k
  have hn : 0 < n := Nat.mul_pos (by norm_num) hk
  let lower := lo/(2000000*k)
  let upper := 4*hi*Real.sqrt d
  let S := {y : Fin n → Point d × Point d | pilotMin hn y < lower ∨ upper < pilotMin hn y}
  have cDist : Continuous (distance (d:=d)) := by unfold distance Screen.radius Screen.sqDistance; fun_prop
  have mM : Measurable (pilotMin (d:=d) hn) := (Continuous.finset_inf'_apply _
    (fun i _ => cDist.comp (continuous_apply i))).measurable
  have mS : MeasurableSet S := (measurableSet_lt mM measurable_const).union (measurableSet_lt measurable_const mM)
  have hu := (makePairsLaw p.law n).measure_preimage mS.nullMeasurableSet
  have Sbound := scaleBracket p hd hk hlo hmin hmax
  apply le_trans _ (le_trans (le_of_eq (congrArg ENNReal.toReal hu)) Sbound)
  apply measureReal_mono (μ := Measure.pi (fun _ : Fin (n+n) => p.law)) _ (measure_ne_top _ _)
  intro x hx
  by_contra outside
  change ¬ (pilotMin hn (makePairs x) < lower ∨ upper < pilotMin hn (makePairs x)) at outside
  have fact : lower ≤ pilotMin hn (makePairs x) ∧ pilotMin hn (makePairs x) ≤ upper := by
    simpa [S,not_or] using outside
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have hdR : 0 < Real.sqrt (d:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hden : 0 < 4*R*Real.sqrt d := by positivity
  have L : 0 < lower := by dsimp [lower]; positivity
  apply hx
  refine ⟨L.trans_le fact.1,fun i => ⟨(div_le_iff₀ hden).mpr ?_,?_⟩⟩
  · refine fact.2.trans ?_; dsimp [upper]
    calc
      _ ≤ 4*(R*lo)*Real.sqrt d := by gcongr
      _ ≤ 4*(R*(p.scale i:ℝ))*Real.sqrt d := by gcongr; exact hmin i
      _ = _ := by ring
  · have v := (div_le_iff₀ (show 0 < 2000000*(k:ℝ) by positivity)).mp fact.1
    refine (hmax i).trans (hRatio.trans ?_)
    calc
      _ ≤ R * (pilotMin hn (makePairs x) * (2000000*k)) := mul_le_mul_of_nonneg_left v (by positivity)
      _ = _ := by ring

end SeparatedGMM.ScalePilot
