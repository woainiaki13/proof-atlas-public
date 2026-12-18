import SeparatedGMM.PhysicalEMScore

/-! Interpolating weights, means and variances along the local EM segment. -/
noncomputable section
open MeasureTheory
open scoped NNReal
namespace SeparatedGMM.PhysicalPopulation
open EMPath
variable {k d : ℕ}

private theorem line_mix (u v t : ℝ) : line u v t = (1-t)*u+t*v := by unfold line; ring

private theorem line_nn {u v t : ℝ} (u0 : 0 ≤ u) (v0 : 0 ≤ v) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ line u v t := by rw [line_mix]; exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) u0) (mul_nonneg ht.1 v0)

private theorem line_pos {u v t : ℝ} (u0 : 0 < u) (v0 : 0 < v) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < line u v t := by
  rw [line_mix]
  rcases eq_or_lt_of_le ht.1 with z|z
  · rw [← z]; simpa using u0
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) u0.le) (mul_pos z v0)

def snapshot (p r : Parameters k d) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : Parameters k d where
  weight i := ⟨line (p.weight i) (r.weight i) t, line_nn (p.weight i).coe_nonneg (r.weight i).coe_nonneg ht⟩
  center i j := line (p.center i j) (r.center i j) t
  scale i := ⟨Real.sqrt (line ((p.scale i : ℝ)^2) ((r.scale i : ℝ)^2) t), Real.sqrt_nonneg _⟩
  total := by
    apply NNReal.eq
    push_cast
    simp only [line_mix,Finset.sum_add_distrib,← Finset.mul_sum, ← NNReal.coe_sum,p.total,r.total,
      NNReal.coe_one]; ring
  positive i := Real.sqrt_pos.mpr (line_pos (sq_pos_of_pos (show (0:ℝ)<p.scale i from p.positive i))
    (sq_pos_of_pos (show (0:ℝ)<r.scale i from r.positive i)) ht)

@[simp] theorem snapshot_weight (p r : Parameters k d) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (i) :
    ((snapshot p r t ht).weight i : ℝ) = line (p.weight i) (r.weight i) t := rfl

@[simp] theorem snapshot_variance (p r : Parameters k d) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (i) :
    ((snapshot p r t ht).scale i : ℝ)^2 = line ((p.scale i : ℝ)^2) ((r.scale i : ℝ)^2) t :=
  Real.sq_sqrt (line_nn (sq_nonneg _) (sq_nonneg _) ht)

theorem snapshot_basin (p r : Parameters k d) {D t : ℝ} (h : InBasin p r D)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : InBasin p (snapshot p r t ht) D := by
  intro i
  have dl (u v : ℝ) : |line u v t-u| = t*|v-u| := by
    simp [line,abs_mul,abs_of_nonneg ht.1]
  refine ⟨?_,?_,?_⟩
  · rw [snapshot_weight,dl]
    exact ((mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)).trans_eq (one_mul _)).trans (h i).1
  · have eq : Parameters.dist₂ (p.center i) ((snapshot p r t ht).center i) =
        t*Parameters.dist₂ (p.center i) (r.center i) := by
      unfold Parameters.dist₂
      have zz (j : Fin d) : (p.center i j-(snapshot p r t ht).center i j)^2 =
          t^2*(p.center i j-r.center i j)^2 := by dsimp [snapshot,line]; ring
      simp_rw [zz]; rw [← Finset.mul_sum,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht.1]
    rw [eq]
    exact ((mul_le_mul_of_nonneg_right ht.2 (Real.sqrt_nonneg _)).trans_eq (one_mul _)).trans (h i).2.1
  · rw [snapshot_variance,dl,←mul_left_comm]
    exact ((mul_le_mul_of_nonneg_right ht.2 (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))).trans_eq
      (one_mul _)).trans (h i).2.2

def logMass (p r : Parameters k d) (i : Fin k) (x : Point d) :=
  logScore (p.weight i) (r.weight i) ((p.scale i : ℝ)^2) ((r.scale i : ℝ)^2) (p.center i) (r.center i) x

def pathPosterior (p r : Parameters k d) (i : Fin k) (t : ℝ) (x : Point d) :=
  resp (fun j v => Real.exp (logMass p r j x v)) i t

def pathScore (p r : Parameters k d) (i : Fin k) (t : ℝ) (x : Point d) :=
  scoreDerivative (p.weight i) (r.weight i) ((p.scale i : ℝ)^2) ((r.scale i : ℝ)^2)
    (p.center i) (r.center i) x t

theorem pathScore_eq (p r : Parameters k d) (i : Fin k) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (x) :
    pathScore p r i t x = score p r (snapshot p r t ht) i x := by
  simp only [score,snapshot_weight,snapshot_variance]; rfl

theorem pathPosterior_eq (p r : Parameters k d) (hpi : ∀ i, 0 < p.weight i)
    (hri : ∀ i, 0 < r.weight i) (i : Fin k) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (x) :
    pathPosterior p r i t x = posterior (snapshot p r t ht) i x := by
  let q := snapshot p r t ht
  let c := (d:ℝ)/2*Real.log (2*Real.pi)
  have eq (j : Fin k) : Real.exp (logMass p r j x t) = Real.exp c * joint q j x := by
    have qpos : (0:ℝ)<q.weight j := line_pos (hpi j) (hri j) ht
    have hpos : 0 < joint q j x := mul_pos qpos (density_pos q j x)
    rw [← Real.exp_log hpos, ← Real.exp_add]
    apply congrArg Real.exp
    unfold joint
    rw [Real.log_mul qpos.ne' (density_pos q j x).ne',density,
      GaussianOverlap.log_productPDF _ (pow_pos (q.positive j) 2), Fintype.card_fin, NNReal.coe_pow]
    unfold logMass logScore sqResidual c
    change _ = _ + (Real.log (line _ _ _) + (-(_/2)*(Real.log _+Real.log ((q.scale j : ℝ)^2)) -
      (∑ l, (x l-line (p.center j l) (r.center j l) t)^2)/(2*(q.scale j : ℝ)^2)))
    rw [show (q.scale j : ℝ)^2 = _ from snapshot_variance p r ht j]; ring
  unfold pathPosterior resp
  simp_rw [eq]; rw [← Finset.mul_sum, mul_div_mul_left _ _ (Real.exp_pos c).ne']; rfl

theorem path_derivative (p r : Parameters k d) (hpi : ∀ i, 0 < p.weight i)
    (hri : ∀ i, 0 < r.weight i) (i : Fin k) (x : Point d) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (fun s => pathPosterior p r i s x)
      (∑ j, pathPosterior p r i t x * pathPosterior p r j t x *
        (pathScore p r i t x-pathScore p r j t x)) t :=
  gaussianResponsibilities_deriv _ _ _ _ _ _ x i t (fun j => line_pos (hpi j) (hri j) ht)
    (fun j => line_pos (sq_pos_of_pos (show (0:ℝ)<p.scale j from p.positive j))
      (sq_pos_of_pos (show (0:ℝ)<r.scale j from r.positive j)) ht)

def pairConstant : ℝ := ((2:ℝ)^(4/3:ℝ) * Real.exp (5/6))^(3/4:ℝ) *
  momentConstant^(1/16:ℝ) * momentConstant^(1/16:ℝ)

def separationConstant : ℕ := 4 + ⌈384*(64*pairConstant+2)⌉₊

theorem separation_small {sep k s R : ℕ} (hc : separationConstant ≤ sep)
    (hk : k ≤ s) (hs : 3 ≤ s) (hR : 1 ≤ R) :
    2*(k:ℝ)*pairConstant*((s:ℝ)*R)^(-((sep:ℝ)^2)/384) ≤ 1/(16*(s:ℝ)) := by
  let K := pairConstant
  let M := (s:ℝ)*R
  let e := (sep:ℝ)^2/384
  have K0 : 0 ≤ K := by unfold K pairConstant; have := momentConstant_pos; positivity
  have cs : (4:ℝ)+⌈384*(64*K+2)⌉₊ ≤ sep := by exact_mod_cast hc
  have e0 : 64*K+2 ≤ e := by
    have le := Nat.le_ceil (384*(64*K+2))
    have cs1 : 1 ≤ (sep:ℝ) := by linarith
    dsimp [e]; nlinarith [mul_nonneg (sub_nonneg.mpr cs1) (Nat.cast_nonneg sep)]
  have m3 : 3 ≤ M := by dsimp [M]; exact_mod_cast (show 3 ≤ s*R by nlinarith)
  have mp : 0 < M := by linarith
  have sp : (0:ℝ) < s := by exact_mod_cast (by omega : 0<s)
  have lm : 1/2 ≤ Real.log M := by
    have hi : M⁻¹ ≤ 1/2 := by rw [inv_eq_one_div,div_le_iff₀ mp]; linarith
    linarith [Real.one_sub_inv_le_log_of_pos mp]
  have big : 32*K ≤ M^(e-2) := by
    rw [Real.rpow_def_of_pos mp]
    have ex := Real.add_one_le_exp (Real.log M*(e-2))
    nlinarith [mul_le_mul_of_nonneg_right lm (show 0 ≤ e-2 by linarith)]
  have sm : (s:ℝ) ≤ M := by dsimp [M]; exact_mod_cast (show s ≤ s*R by nlinarith)
  have ks : (k:ℝ)*s ≤ M^2 := by
    rw [sq]; exact mul_le_mul (le_trans (by exact_mod_cast hk) sm) sm sp.le mp.le
  have ident : M^e = M^2 * M^(e-2) := by
    rw [← Real.rpow_two, ← Real.rpow_add mp]; congr 1; ring
  change 2*(k:ℝ)*K*M^(-((sep:ℝ)^2)/384) ≤ _
  rw [show -((sep:ℝ)^2)/384 = -e by dsimp [e]; ring,Real.rpow_neg mp.le,
    ← div_eq_mul_inv,div_le_div_iff₀ (Real.rpow_pos_of_pos mp e) (by positivity : 0<16*(s:ℝ)),ident]
  nlinarith only [mul_le_mul_of_nonneg_left big (sq_nonneg M),mul_le_mul_of_nonneg_left ks K0]

theorem derivative_bound (p r : Parameters k d) {D : ℝ} {s R sep : ℕ} (hd : 1 ≤ d)
    (hk : k ≤ s) (hs : 3 ≤ s) (hR : 1 ≤ R) (hc : separationConstant ≤ sep)
    (hp : p.Promised s R sep) (hD0 : 0 < D) (hD : D ≤ 1/2) (h : InBasin p r D)
    (i : Fin k) (T : Test d) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let f (x : Point d) := T.value p i x * ∑ j, pathPosterior p r i t x * pathPosterior p r j t x *
      (pathScore p r i t x - pathScore p r j t x)
    Integrable f p.law ∧ (∫ x, |f x| ∂p.law) ≤ (p.weight i : ℝ)*D/16 := by
  intro f
  let q := snapshot p r t ht
  have sp : (0:ℝ)<s := by exact_mod_cast (by omega : 0<s)
  have pw (j) : 0 < p.weight j := show (0:ℝ) < p.weight j from (one_div_pos.mpr sp).trans_le (hp.1 j)
  have rwgt (j) : 0 < r.weight j := by
    change (0:ℝ)<r.weight j
    have π : (0:ℝ)<p.weight j := pw j
    linarith [(abs_le.mp (h j).1).1,mul_le_mul_of_nonneg_left hD π.le]
  have qh : InBasin p q D := snapshot_basin p r h ht
  let W := posterior q
  let S := score p r q
  let F := T.value p i
  let G (j l : Fin k) (x : Point d) := W i x * W j x * |F x| * |S l x|
  let E := ((s:ℝ)*R)^(-((sep:ℝ)^2)/384)
  have kp : 0 ≤ pairConstant := by unfold pairConstant; have := momentConstant_pos; positivity
  have ep : 0 ≤ E := Real.rpow_nonneg (by positivity) _
  have each (j l) (ij : i ≠ j) (hl : l=i ∨ l=j) :
      Integrable (G j l) p.law ∧ (∫ x, G j l x ∂p.law) ≤ pairConstant * D * E := by
    have left := test_moment p q hd hD0.le hD qh i T
    have right := score_moment p r q hd hD0 hD h qh l (pw l)
    have four : 4 ≤ sep := (Nat.le_add_right 4 _).trans hc
    have est := pair_estimate p q hd hs hR four hp hD qh i j l ij hl (T.measurable ..)
      (measurable_score ..) left.1 left.2 right.1 right.2
    refine ⟨est.1,est.2.trans_eq ?_⟩
    rw [Real.mul_rpow (pow_nonneg hD0.le 16) momentConstant_pos.le,
      show (1/16:ℝ) = (16:ℝ)⁻¹ by norm_num, show (D^16)^(16:ℝ)⁻¹ = D by simpa using Real.pow_rpow_inv_natCast (n:=16) hD0.le (by decide)]
    simp only [pairConstant,E,one_div,mul_assoc,mul_left_comm,mul_comm]
  let B (j : Fin k) (x : Point d) := F x * (W i x * W j x * (S i x-S j x))
  have bound (j) : Integrable (B j) p.law ∧ (∫ x, |B j x| ∂p.law) ≤ 2*pairConstant*D*E := by
    by_cases ij : i=j
    · subst j; simp [B]; positivity
    have ii := each j i ij (.inl rfl)
    have jj := each j j ij (.inr rfl)
    have dom (x) : |B j x| ≤ G j i x + G j j x := by
      have le := mul_le_mul_of_nonneg_left (abs_sub (S i x) (S j x))
        (mul_nonneg (mul_nonneg (posterior_mem q i x).1 (posterior_mem q j x).1) (abs_nonneg (F x)))
      simp only [B, abs_mul,abs_of_nonneg (posterior_mem q i x).1, abs_of_nonneg (posterior_mem q j x).1,W,G] at *
      linarith only [le]
    have big := ii.1.add jj.1
    have bi : Integrable (B j) p.law := big.mono' (by dsimp [B,W,S,F]; fun_prop)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact dom x)
    refine ⟨bi, (integral_mono bi.abs big dom).trans ?_⟩
    change (∫ x, G j i x + G j j x ∂p.law) ≤ _
    rw [integral_add ii.1 jj.1]; linarith only [ii.2,jj.2]
  have feq (x) : f x = ∑ j, B j x := by
    simp only [f,Finset.mul_sum, pathPosterior_eq p r pw rwgt _ ht,
      pathScore_eq p r _ ht]; rfl
  have int : Integrable f p.law := by
    simp_rw [show f = fun x => ∑ j, B j x from funext feq]
    exact integrable_finset_sum _ fun j _ => (bound j).1
  refine ⟨int, ?_⟩
  calc
    _ ≤ ∫ x, ∑ j, |B j x| ∂p.law := integral_mono int.abs
      (integrable_finset_sum _ fun j _ => (bound j).1.abs) (fun x => feq x ▸ Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ j, ∫ x, |B j x| ∂p.law := integral_finset_sum _ fun j _ => (bound j).1.abs
    _ ≤ ∑ _ : Fin k, 2*pairConstant*D*E := Finset.sum_le_sum fun j _ => (bound j).2
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      have sm : 2*(k:ℝ)*pairConstant*E ≤ 1/(16*(s:ℝ)) := separation_small hc hk hs hR
      have pp := mul_le_mul_of_nonneg_right (hp.1 i) (show 0 ≤ D/16 by positivity)
      have comb := mul_le_mul_of_nonneg_right sm hD0.le
      convert comb.trans (show 1/(16*(s:ℝ))*D ≤ (p.weight i:ℝ)*D/16 by
        convert pp using 1 <;> ring) using 1; ring

end SeparatedGMM.PhysicalPopulation
