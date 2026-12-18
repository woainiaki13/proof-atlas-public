import SeparatedGMM.PhysicalViews

/-! Instantiate the recursive grid trainer on raw spherical-mixture observations,
with the paper's injected variance and observable tag mask. -/
noncomputable section
open MeasureTheory
open scoped Matrix
namespace SeparatedGMM.PhysicalGrid
open PhysicalViews PhysicalSplit PhysicalEdge

variable {k d m H r n J : ℕ}

def variance (M : PhysicalMask.Mask m H) : NNReal :=
  ⟨2*M.b^2*(1-Screen.lowerSlack M.C*M.e)^2,by positivity⟩

def ceiling (M : PhysicalMask.Mask m H) := 2*(Screen.lowerSlack M.C*M.e)

theorem band (p : Parameters k d) (M : PhysicalMask.Mask m H) {i j : Fin k} (ad : M.admissible p i j)
    (hb : 0<M.b) (he : 0≤M.e) (hC : 1≤M.C) (narrow : Screen.lowerSlack M.C*M.e<1) :
    let t := pairVar p (i,j)
    let v := variance M
    v ≤ t ∧ 0 ≤ corr t v ∧ corr t v ≤ ceiling M ∧ corr t v^2 + beta t v^2=1 := by
  intro t v
  let δ := Screen.lowerSlack M.C*M.e
  have hL : 8 ≤ Screen.lowerSlack M.C := by
    unfold Screen.lowerSlack Screen.activeSlack Screen.radiusSlack; linarith
  have hδ : 0 ≤ δ := mul_nonneg (by linarith) he
  have hδ' : δ < 1 := narrow
  have pos : (0:ℝ) < 2*M.b^2 := by positivity
  have low : (v:ℝ) ≤ (t:ℝ) := by
    have l := pow_le_pow_left₀ (mul_nonneg hb.le (sub_nonneg.mpr hδ'.le)) ad.1 2
    have l' := pow_le_pow_left₀ (mul_nonneg hb.le (sub_nonneg.mpr hδ'.le)) ad.2.1 2
    change 2*M.b^2*(1-δ)^2 ≤ (p.scale i:ℝ)^2+(p.scale j:ℝ)^2
    nlinarith only [l,l']
  have upper : (t:ℝ) ≤ 2*M.b^2*(1+δ)^2 := by
    have actual : Real.sqrt (t:ℝ) ≤ Real.sqrt 2*M.b*(1+8*M.e) := by
      change Real.sqrt (↑(p.scale i^2+p.scale j^2):ℝ) ≤ _
      rw [←Real.coe_sqrt]; exact ad.2.2
    have h' : Real.sqrt (t:ℝ) ≤ Real.sqrt 2*M.b*(1+δ) :=
      actual.trans (mul_le_mul_of_nonneg_left (by dsimp [δ]; nlinarith only [mul_le_mul_of_nonneg_right hL he])
        (mul_nonneg (Real.sqrt_nonneg _) hb.le))
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) h' 2
    simpa only [mul_pow,Real.sq_sqrt t.coe_nonneg,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] using hs
  have vv : (0:ℝ)<v := mul_pos pos (sq_pos_of_pos (sub_pos.mpr hδ'))
  have hsum : 0<(t:ℝ)+v := add_pos_of_nonneg_of_pos t.coe_nonneg vv
  have w := Coupling.varianceWeights (t:ℝ) (v:ℝ) t.coe_nonneg v.coe_nonneg hsum
  have ρ : corr t v = ((t:ℝ)-v)/(t+v) := w.2.1
  have bound := Band.viewCorrelationOfBand pos hδ hδ' low upper
  exact ⟨by exact_mod_cast low,ρ ▸ bound.1,ρ ▸ bound.2,w.2.2⟩

theorem card (p : Parameters k d) (M : PhysicalMask.Mask m H) : Fintype.card (Atom p M) ≤ k^2 := by
  simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using
    (Fintype.card_le_of_injective (fun a : Atom p M => a.val) Subtype.val_injective)

def atScale (M : PhysicalMask.Mask m H) (Q : Rotation d) (dim : (r+r)+m≤d) (base : ℝ) (a : Fin (J+1)) :=
  observe (k:=k) M Q dim (grid base a) (Real.sqrt (variance M:ℝ))

def model (p : Parameters k d) (M : PhysicalMask.Mask m H) (Q : Rotation d) (dim : (r+r)+m≤d)
    (hQ : Q*Qᵀ=1) (base : ℝ) {c : RecursiveTraining.Schedule}
    (D : RecursiveTraining.Design r n c (fun q : Atom p M => corr (pairVar p q.val) (variance M))
      (fun q => beta (pairVar p q.val) (variance M))) :
    GridTraining.Model (RowLaw p r) (atomLaw p M Q dim) J n r c (atScale M Q dim base) where
  mean a q := loc p Q dim (grid base a) q.val
  scale a q := amp (grid base a) (pairVar p q.val) (variance M)
  corr q := corr (pairVar p q.val) (variance M)
  innovation q := beta (pairVar p q.val) (variance M)
  design := D
  ideal a := ideal p M Q dim (grid base a) (Real.sqrt (variance M:ℝ))
  push a := idealPush p M Q dim hQ (variance M) (grid base a)
  measurableRead _ := mobserve ..
  leak := leak p M Q dim
  measurableLeak := mleak ..
  agree x ok _ := agree p M Q dim x ok _ _

def calibration (p : Parameters k d) (M : PhysicalMask.Mask m H) (Q : Rotation d) (dim : (r+r)+m≤d)
    (hQ : Q*Qᵀ=1) {B w α : ℝ} {c : RecursiveTraining.Schedule}
    (D : RecursiveTraining.Design r n c (fun q : Atom p M => corr (pairVar p q.val) (variance M))
      (fun q => beta (pairVar p q.val) (variance M)))
    (hb : 0<M.b) (he : 0≤M.e) (he' : M.e≤1/32) (hC : 1≤M.C) (narrow : Screen.lowerSlack M.C*M.e<1)
    (hB : 0<B) (large : 512≤B^2) (hn : 0<n) (hlow : D.low ≤ w^2*α) :
    GridTraining.Calibration (model (J:=J) p M Q dim hQ (B*M.b*Real.sqrt n) D)
      p Q dim M (B*M.b*Real.sqrt n) w α where
  atom i j a := ⟨(i,j),a⟩
  mass i j ad := atomMass p M Q dim i j ad
  mean a i j _ := by
    change (_:ℝ)⁻¹ • meanDiff p Q dim i j = ((_ : ℂ)⁻¹) • meanDiff p Q dim i j
    ext l; simp [PiLp.smul_apply,Complex.real_smul]
  variance a i j ad := by
    apply GridTraining.trainingVariance hb hB large hn he he' (pairVar p (i,j)) (variance M)
      (band p M ad hb he hC narrow).1 _ a
    exact (le_of_eq Real.coe_sqrt.symm).trans ad.2.2
  lower := hlow

/-- The one-sided dyadic tail test used in the implemented degree schedule.
The large-dimension cutoff is uniform in the unknown component variances. -/
theorem tail (M : PhysicalMask.Mask m H) {x : ℝ} {h : ℕ} (hx : 0<x)
    (width : M.e^2*x=1) (bin : (2:ℝ)^h≤x) (cutoff : (2*Screen.lowerSlack M.C)^4≤x) :
    ceiling M^4 * (2:ℝ)^h ≤ 1 := by
  have eq : M.e^4*x^2=1 := by rw [show M.e^4*x^2=(M.e^2*x)^2 by ring,width]; norm_num
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hx)).mp
  calc
    ceiling M^4*2^h*x^2 = (2*Screen.lowerSlack M.C)^4 * (2:ℝ)^h * (M.e^4*x^2) := by unfold ceiling; ring
    _ ≤ x*x*1 := by rw [eq]; gcongr
    _ = 1*x^2 := by ring

/-- All the data of the recursive design are obtained from the public schedule
and the admissible true variances. No projection or capture estimate is an input. -/
def design (p : Parameters k d) (M : PhysicalMask.Mask m H)
    {A E h : ℕ} {low : ℝ} (hr : 2≤r) (hn : 0<n) (hh : 0<h) (hhn : h≤n)
    (hd : r+r ≤ 2*A*n*2^h) (hk : k≤2^n) (hlow : 0<low) (hm : (r:ℝ)/low ≤ 2^(E*n))
    (hb : 0<M.b) (he : 0≤M.e) (hC : 1≤M.C) (slim : Screen.lowerSlack M.C*M.e ≤ 1/2)
    (decay : ceiling M^4*2^h ≤ 1) :
    RecursiveTraining.Design r n (TrainingSchedule.schedule A E n h r k low)
      (fun q : Atom p M => corr (pairVar p q.val) (variance M)) (fun q => beta (pairVar p q.val) (variance M)) := by
  have b (q : Atom p M) := band p M q.property hb he hC (slim.trans_lt (by norm_num))
  exact TrainingSchedule.design hr hn hh hhn hd hk (card p M) hlow hm
    (mul_nonneg (by norm_num) (mul_nonneg (by unfold Screen.lowerSlack Screen.activeSlack Screen.radiusSlack; linarith) he))
    (by linarith only [slim]) decay (fun q => (b q).2.2.2) (fun q => (b q).2.1) (fun q => (b q).2.2.1)

structure Sizes (M : PhysicalMask.Mask m H) (k r n A E h : ℕ) (low : ℝ) : Prop where
  signal : 2≤r
  levels : 0<n
  logBin : 0<h
  logDegree : h≤n
  dimension : r+r ≤ 2*A*n*2^h
  components : k≤2^n
  mass : 0<low
  massBudget : (r:ℝ)/low ≤ 2^(E*n)
  fitConstant : 1≤M.C
  slim : Screen.lowerSlack M.C*M.e ≤ 1/2
  decay : ceiling M^4*2^h ≤ 1

/-- For every fixed valid phase history, the real multilevel tester on fresh
unlabeled observations has the advertised conditional pair risk on all training
tapes in G. The estimate below accounts for every training tape outside G. -/
theorem edges (p : Parameters k d) (M : PhysicalMask.Mask m H) (Q : Rotation d) (dim : (r+r)+m≤d)
    {A E h N : ℕ} {low B w α ε : ℝ} (fit : M.Good Q dim p n) (sizes : Sizes M k r n A E h low)
    (hB : 0<B) (large : 512≤B^2) (he : M.e≤1/32) (Npos : 0<N)
    (hw : 0≤w) (hα : 0≤α) (weights : ∀ i, w≤p.weight i) (heavy : low≤w^2*α)
    (geo : GridTraining.Geometry p Q dim M (B*M.b*Real.sqrt n) α ε J n (TrainingSchedule.width n h r k E)) :
    let c := TrainingSchedule.schedule A E n h r k low
    let base := B*M.b*Real.sqrt n
    let read := atScale (k:=k) (J:=J) M Q dim base
    ∃ G : Set (GridTraining.Tape (Row k d r) n N), MeasurableSet G ∧
      (GridTraining.law (RowLaw p r) n N).real Gᶜ ≤
        GridTraining.error J n N c (Real.exp (-(m:ℝ)*M.e^2/16)) ∧
      ∀ t ∈ G, (taggedPair p).real (EdgePanel.badPair (GridTraining.test c read Q dim M base t) (M.target p)) ≤ ε := by
  intro c base read
  let D := design p M sizes.signal sizes.levels sizes.logBin sizes.logDegree sizes.dimension sizes.components
    sizes.mass sizes.massBudget fit.hb fit.he.le sizes.fitConstant sizes.slim sizes.decay
  let Z := model (J:=J) p M Q dim fit.orthogonal base D
  have C := calibration (J:=J) p M Q dim fit.orthogonal D fit.hb fit.he.le he sizes.fitConstant
    (sizes.slim.trans_lt (by norm_num)) hB large sizes.levels (show D.low≤w^2*α from heavy)
  obtain ⟨G,mG,bound,cert⟩ := GridTraining.trainedAt Z C geo Npos
  refine ⟨G,mG,bound.trans (add_le_add_left (mul_le_mul_of_nonneg_left (leakBound p M Q dim fit) (by positivity)) _),?_⟩
  intro t ht
  have a := cert t ht
  rw [GridTraining.testFamily]
  let K := GridTraining.spaces c read t
  let rank := fun i => Module.finrank ℂ (K i)
  let bases := fun i => stdOrthonormalBasis ℂ (K i)
  exact (freshPair p Q dim M fit he K rank bases a.retained a.positive hw hα weights a.top a.lowerGrid a.residual).trans a.numeric

end SeparatedGMM.PhysicalGrid
