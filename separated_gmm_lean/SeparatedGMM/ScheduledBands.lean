import SeparatedGMM.PhaseBudget
import SeparatedGMM.SeededPhysical

/-! Instantiate the high-dimensional coarse-learner budgets uniformly with
respect to all component parameters. -/
noncomputable section
set_option synthInstance.maxSize 600
open MeasureTheory
namespace SeparatedGMM.ScheduledBands
open PhaseBudget

private theorem logOfPow {v : ℝ} (hv : 0<v) {j : ℕ} (bound : v ≤ (2:ℝ)^j) :
    Real.log v ≤ j := by
  have hh := Real.log_le_log hv bound
  rw [Real.log_pow] at hh
  exact hh.trans (by nlinarith only [mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_lt_d9] : Real.log 2≤1) (Nat.cast_nonneg (α:=ℝ) j)])

theorem sepScale {P z B : ℕ} (hP : 2≤P) (hz : z=Nat.clog 2 P) (hB : 1≤B)
    (large : 512≤(B:ℝ)^2) :
    (B:ℝ)*Real.sqrt (depth z) ≤ (512*(B+1):ℕ)*Real.sqrt (Real.log P)/6 ∧
    40*Real.sqrt (depth z) < (512*(B+1):ℕ)*Real.sqrt (Real.log P) := by
  subst z
  have root := Real.sqrt_le_sqrt (depthLog hP)
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4096),show Real.sqrt 4096=64 by rw [show (4096:ℝ)=64^2 by norm_num,Real.sqrt_sq (by norm_num)]] at root
  have g := Real.sqrt_pos.mpr (Real.log_pos (show 1<(P:ℝ) by exact_mod_cast hP))
  have b : (0:ℝ)<B := by exact_mod_cast hB
  have bb : (5:ℝ)≤B := by nlinarith only [b,large,(sq_lt_sq₀ b.le (by norm_num : (0:ℝ)≤5))]
  constructor
  · push_cast; nlinarith only [mul_le_mul_of_nonneg_left root b.le,mul_nonneg b.le g.le,g.le]
  · push_cast; nlinarith only [root,mul_le_mul_of_nonneg_right bb g.le,g]

theorem scheduled {s R k d B J L : ℕ} (sPos : 1≤s) (rPos : 1≤R) (kbound : k≤s) (dbound : d≤k)
    (pPos : 2≤s*R) (hB : 1≤B) (Bsize : 512≤(B:ℝ)^2) (Bwidth : 32*Real.exp (10000+3)≤(B:ℝ)^2) :
    let z := Nat.clog 2 (s*R)
    let n := depth z
    let r := d/4
    let m := d-2*r
    let l := RankCost.gridExponent d aspect n
    let e := relative d z
    let T := panel s d z
    cutoff*(aspect*n)≤d → L≤GlobalBands.cap k d R+1 → J≤32*(d+n+2) →
    32*(Real.sqrt d+Real.sqrt n)≤((B:ℝ)*Real.sqrt n)*2^J →
    SeededPhysical.Budgets k d r m n J (batch z) T d s R (512*(B+1)) aspect 1 l L
      (low z) B 16 e (1/(s:ℝ)) (rare z) (rare z) 10000 (4*Real.sqrt n) e (5*e) n := by
  intro z n r m l e T high bands dyadic top
  have hz : 0<z := Nat.clog_pos (by decide) (by omega)
  have pow := Nat.le_pow_clog (by decide : 1<2) (s*R)
  have sp : s≤2^z := (Nat.le_mul_of_pos_right s rPos).trans pow
  have kp := kbound.trans sp
  have dp := dbound.trans kp
  have t := PhaseBudget.shape hz dp high
  have hn : 0<n := Nat.mul_pos (by decide) hz
  have tpos : (0:ℝ)<n := by exact_mod_cast hn
  have rb : r≤2^z := (Nat.div_le_self d 4).trans dp
  have dm := PhaseBudget.mass sPos sp rb
  have budgets := counts hz pow sPos rPos dbound kbound bands dyadic
  have dpos : 0<d := by have u := t.realSignal; omega
  have b := sepScale pPos (rfl : z=_) hB Bsize
  have W := RankCost.rankCap_dyadic (C:=TrainingSchedule.degreeConstant 1) t.binPos t.binDepth t.signalUpper
    (kp.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left z (by decide : 0<1024))))
  have wr : (TrainingSchedule.width n l r k 1:ℝ)≤Real.exp (10000*n) := calc
    _ ≤ (2:ℝ)^(TrainingSchedule.widthExponent aspect 1*n) := by exact_mod_cast W
    _ ≤ (Real.exp 1)^(10000*n) :=
      (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9] : 2≤Real.exp 1) _).trans
        (pow_le_pow_right₀ (Real.one_le_exp (by norm_num)) (Nat.mul_le_mul_right n rankCost))
    _ = _ := by rw [←Real.exp_nat_mul]; norm_num
  have pT : (T:ℝ)+1 ≤ 2^(17*z) := by exact_mod_cast budgets.1
  have pJ : (J:ℝ)+1 ≤ 2^(20*z) := by exact_mod_cast budgets.2.2.1
  have pLT : ((L*T:ℕ):ℝ)≤2^(45*z) := by exact_mod_cast budgets.2.2.2
  have hp : 0<rare z := by unfold rare; positivity
  have log16 : Real.log (16*((J:ℝ)+1)/rare z) ≤ n := by
    apply (logOfPow (by positivity) (j:=124*z) ?_).trans (by dsimp [n,depth]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) z])
    unfold rare; rw [div_inv_eq_mul]
    calc _ ≤ (2:ℝ)^(4*z)*2^(20*z)*2^(100*z) := by
               gcongr; exact (by norm_num : (16:ℝ)≤2^4).trans (pow_le_pow_right₀ (by norm_num) (by omega))
         _ = _ := by rw [←pow_add,←pow_add]; congr 1; omega
  have log4 : Real.log (4*(2*(L*T:ℕ)+1:ℝ)/rare z) ≤ m*e^2/16 := by
    have one : 1 ≤ (2:ℝ)^(45*z) := one_le_pow₀ (by norm_num)
    have sl : 4*(2*(L*T:ℕ)+1:ℝ) ≤ 16*2^(45*z) := by linarith
    have num : 4*(2*(L*T:ℕ)+1:ℝ)/rare z ≤ (2:ℝ)^(149*z) := by
      unfold rare; rw [div_inv_eq_mul]
      calc _ ≤ (2:ℝ)^(4*z)*2^(45*z)*2^(100*z) := by
                 apply mul_le_mul_of_nonneg_right _ (by positivity)
                 exact sl.trans (mul_le_mul_of_nonneg_right ((by norm_num : (16:ℝ)≤2^4).trans
                   (pow_le_pow_right₀ (by norm_num) (by omega : 4≤4*z))) (by positivity))
           _ = _ := by rw [←pow_add,←pow_add]; congr 1; omega
    exact (logOfPow (by positivity) num).trans (le_trans (by dsimp [n,e,aspect,depth]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) z]) t.tagExponent)
  have subset : 4*(Real.log (T+1:ℝ)+n+1) ≤ (4*Real.sqrt n)^2 := by
    have u := logOfPow (by positivity) pT
    rw [mul_pow,Real.sq_sqrt tpos.le]
    dsimp [n,depth]
    push_cast at u ⊢
    linarith only [u,show (1:ℝ)≤z by exact_mod_cast hz]
  have slim : Screen.lowerSlack 16 * e ≤ 1/2 := by
    have := t.narrow; change e≤_ at this
    norm_num [Screen.lowerSlack,Screen.activeSlack,Screen.radiusSlack]; linarith
  refine ⟨⟨t.realSignal,hn,t.binPos,t.binDepth,t.signalUpper,?_,dm.1,dm.2.1,by norm_num [SeededPhysical.prototype],
    slim,t.tail⟩,?_,t.pos,?_,?_,t.dimension,?_,?_,?_,Bsize,Bwidth,wr,?_,top,by positivity,hp.le,dm.2.2,hp,
    le_rfl,log16,log4,dpos,le_rfl,by positivity,tpos.le,subset,t.pos,?_⟩
  · exact kp.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left z (by decide : 0<1024)))
  · unfold batch TrainingSchedule.rows; positivity
  · exact t.narrow.trans (by norm_num)
  · have h := t.narrow; change e≤_ at h; linarith
  · nlinarith only [Real.sqrt_nonneg (n:ℝ)]
  · nlinarith only [t.pos]
  · exact_mod_cast (show 0<B from hB)
  · simpa only [Nat.cast_mul] using b.1
  · exact t.narrow.trans (by norm_num)

private theorem charge (P Q K : ℕ) (h : P+K≤Q) :
    (2:ℝ)^P*((2:ℝ)^Q)⁻¹ ≤ ((2:ℝ)^K)⁻¹ := by
  rw [←div_eq_mul_inv,←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

private theorem expTail {x : ℝ} (j : ℕ) (h : (j:ℝ)≤x) : Real.exp (-x) ≤ ((2:ℝ)^j)⁻¹ := by
  rw [Real.exp_neg,inv_le_inv₀ (Real.exp_pos _) (by positivity)]
  exact (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (by linarith only [Real.exp_one_gt_d9] : 2≤Real.exp 1) j).trans
    (by rw [←Real.exp_nat_mul, mul_one]; exact Real.exp_le_exp.mpr h)

/-- Costs of the clipped Gram batches, inadmissible rows, pair comparisons,
occupancies and fit accuracy, summed over all actual phase calls. -/
theorem phaseCost {s R k d J L : ℕ} (sPos : 1≤s) (rPos : 1≤R) (kbound : k≤s) (dbound : d≤k)
    (pPos : 2≤s*R) :
    let z := Nat.clog 2 (s*R)
    let n := depth z
    let r := d/4
    let m := d-2*r
    let l := RankCost.gridExponent d aspect n
    let e := relative d z
    let T := panel s d z
    let c := TrainingSchedule.schedule aspect 1 n l r k (low z)
    cutoff*(aspect*n)≤d → L≤GlobalBands.cap k d R+1 → J≤32*(d+n+2) →
    (L:ℝ)*SeededPhysical.cost k d m n J (batch z) T d c e (1/(s:ℝ)) (rare z) e n ≤ 1/100 ∧
    (k:ℝ)^2*(2*Real.exp (-(d:ℝ)/432)) ≤ 1/100 := by
  intro z n r m l e T c high bands scales
  have hz : 0<z := Nat.clog_pos (by decide) (by omega)
  have pow := Nat.le_pow_clog (by decide : 1<2) (s*R)
  have sp : s≤2^z := (Nat.le_mul_of_pos_right s rPos).trans pow
  have kp := kbound.trans sp
  have dp := dbound.trans kp
  have sh := PhaseBudget.shape hz dp high
  have hn : 0<n := Nat.mul_pos (by decide) hz
  have hnz : z≤n := Nat.le_mul_of_pos_left z (by decide : 0<1024)
  have hs : (0:ℝ)<s := by exact_mod_cast sPos
  have ns : (n:ℝ)≤2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  have kp' : (k:ℝ)≤2^z := by exact_mod_cast kp
  have kz := kp.trans (Nat.pow_le_pow_right (by decide : 0<2) hnz)
  have dm := PhaseBudget.mass sPos sp ((Nat.div_le_self d 4).trans dp)
  have count := counts hz pow sPos rPos dbound kbound bands scales
  have jmax : (↑(J+1):ℝ)≤2^(20*z) := by exact_mod_cast count.2.2.1
  have lmax : (L:ℝ)≤2^(28*z) := by exact_mod_cast count.2.1
  have tmax : (T:ℝ)+1 ≤ 2^(17*z) := by exact_mod_cast count.1
  have tmax' : (T:ℝ)≤2^(17*z) := by linarith
  let small := ((2:ℝ)^(65*z))⁻¹
  let f := TrainingSchedule.sweepExponent aspect 1
  have gram := TrainingSchedule.sampleBudget (J:=4) hn sh.binPos sh.binDepth sh.signalUpper kz dm.1 dm.2.1
  change (n:ℝ)*(16*c.clip^4/((batch z:ℝ)*c.threshold^2)) ≤ (2:ℝ)^(-((4*n:ℕ):ℤ)) at gram
  rw [zpow_neg,zpow_natCast] at gram
  have training : (↑(J+1):ℝ)*(n*(16*c.clip^4/((batch z:ℝ)*c.threshold^2)))≤small :=
    (mul_le_mul jmax gram (by positivity) (by positivity)).trans (charge _ _ _ (by dsimp [n,depth]; omega))
  have nrows : (n:ℝ)*batch z ≤ 2^((f+6)*n) := calc
    _ ≤ (2:ℝ)^n*2^((f+5)*n) := by change _*(↑(2^((f+4+1)*n):ℕ):ℝ)≤_; push_cast; gcongr
    _ = _ := by rw [←pow_add]; congr 1; ring
  have aspect₀ : (32:ℝ)*(f+16)≤aspect := by exact_mod_cast aspectPays
  have maskCost := expTail ((f+16)*n) (show (↑((f+16)*n):ℝ)≤(m:ℝ)*e^2/16 from
    (show _ ≤ (aspect:ℝ)*n/32 by push_cast; nlinarith only [mul_le_mul_of_nonneg_right aspect₀ (Nat.cast_nonneg (α:=ℝ) n)]).trans sh.tagExponent)
  have tag : (n:ℝ)*batch z*Real.exp (-(m:ℝ)*e^2/16)≤small := by
    rw [show -(m:ℝ)*e^2/16= -((m:ℝ)*e^2/16) by ring]
    apply (mul_le_mul nrows maskCost (Real.exp_pos _).le (by positivity)).trans
    apply charge; dsimp [n,depth]; nlinarith
  have pair : (T:ℝ)^2*rare z ≤ small := by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg T) tmax' 2) (by unfold rare; positivity)).trans
    rw [←pow_mul]
    exact charge _ _ _ (by omega)
  have ct : (d:ℝ)-(T:ℝ)*(1/(s:ℝ))/2 ≤ -(n:ℝ) := by
    change (d:ℝ)-(↑(8*s*(d+n)):ℝ)*(1/(s:ℝ))/2≤_
    push_cast; field_simp; nlinarith only [Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) n,
      mul_nonneg hs.le (Nat.cast_nonneg (α:=ℝ) d),mul_nonneg hs.le (Nat.cast_nonneg (α:=ℝ) n)]
  have en := expTail n (le_refl _)
  have occupancy : (k:ℝ)*Real.exp ((d:ℝ)-T*(1/(s:ℝ))/2)≤small :=
    (mul_le_mul kp' ((Real.exp_le_exp.mpr ct).trans en) (Real.exp_pos _).le (by positivity)).trans
      (charge _ _ _ (by dsimp [n,depth]; omega))
  have means : ((T:ℝ)+1)*Real.exp (-(n:ℝ))≤small :=
    (mul_le_mul tmax en (Real.exp_pos _).le (by positivity)).trans (charge _ _ _ (by dsimp [n,depth]; omega))
  have radius : (T:ℝ)*(2*Real.exp (-(d:ℝ)*e^2/16))≤small := by
    have ex : (n:ℝ)≤(d:ℝ)*e^2/16 := by
      rw [sh.exactWidth]; norm_num [aspect]; linarith only [Nat.cast_nonneg (α:=ℝ) (depth z)]
    rw [show -(d:ℝ)*e^2/16= -((d:ℝ)*e^2/16) by ring,←mul_assoc]
    have t2 : (T:ℝ)*2≤2^(17*z+1) := by rw [pow_succ]; gcongr
    exact (mul_le_mul t2 (expTail n ex) (Real.exp_pos _).le (by positivity)).trans (charge _ _ _ (by dsimp [n,depth]; omega))
  have step : SeededPhysical.cost k d m n J (batch z) T d c e (1/(s:ℝ)) (rare z) e n ≤ 6*small := by
    unfold SeededPhysical.cost GridTraining.error
    linarith only [training,tag,pair,occupancy,means,radius]
  constructor
  · calc
      _ ≤ (2:ℝ)^(28*z)*(6*small) := mul_le_mul lmax step (by unfold SeededPhysical.cost GridTraining.error rare; positivity) (by positivity)
      _ = 6*(2^(28*z)*small) := by ring
      _ ≤ 6*((2:ℝ)^10)⁻¹ := mul_le_mul_of_nonneg_left (charge _ _ _ (by omega)) (by norm_num)
      _ ≤ _ := by norm_num
  · have dne : 432*n≤d := (show 432*n ≤ cutoff*(aspect*n) by
        rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right n (by decide)).trans high
    have df : (n:ℝ)≤(d:ℝ)/432 := by have := (show (432:ℝ)*n≤d by exact_mod_cast dne); linarith
    have er := expTail n df
    rw [show -(d:ℝ)/432 = -((d:ℝ)/432) by ring]
    calc
      _ ≤ ((2:ℝ)^z)^2*(2*((2:ℝ)^n)⁻¹) := by gcongr
      _ = 2*(2^(2*z)*((2:ℝ)^n)⁻¹) := by rw [←pow_mul,Nat.mul_comm z 2]; ring
      _ ≤ 2*((2:ℝ)^10)⁻¹ := mul_le_mul_of_nonneg_left (charge _ _ _ (by dsimp [n,depth]; omega)) (by norm_num)
      _ ≤ _ := by norm_num

/-- A fixed dyadic witness for the pair-test scale. Its exponent is independent
of the input; the actual classifier can embed the rational literal. -/
def multiplier : ℕ := 2^10010
theorem multiplierSpec : 1≤multiplier ∧ 512≤(multiplier:ℝ)^2 ∧ 32*Real.exp (10000+3)≤(multiplier:ℝ)^2 := by
  have cast : (multiplier:ℝ)=(2:ℝ)^10010 := by rw [multiplier,Nat.cast_pow,Nat.cast_ofNat]
  rw [cast,←pow_mul]
  refine ⟨Nat.one_le_pow _ _ (by decide),?_,?_⟩
  · exact (by norm_num : (512:ℝ)≤2^9).trans (pow_le_pow_right₀ (by norm_num) (by decide))
  · have e : Real.exp 1≤(2:ℝ)^2 := by linarith only [Real.exp_one_lt_d9]
    have x : Real.exp (10000+3)=(Real.exp 1)^10003 := by rw [←Real.exp_nat_mul];norm_num
    rw [x]
    calc
      _ ≤ 2^5*((2:ℝ)^2)^10003 := by
        rw [show (2:ℝ)^5=32 by norm_num]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le e _) (by norm_num)
      _ = (2:ℝ)^(5+2*10003) := by rw [←pow_mul,←pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by decide)

attribute [irreducible] multiplier

def separation := 512*(multiplier+1)

/-- Failure on the reference high-dimensional branch is at most three percent.
Only the promised parameters and the publicly tested dimension cutoff are
hypotheses. The algorithm does not look at the actual mixture to pick constants. -/
theorem coarse {s R k d : ℕ} (p : Parameters k d) (hp : p.Promised s R separation)
    (hk : 3≤k) (hd : d≤k) (ks : k≤s) (hR : 1≤R) :
    let z := Nat.clog 2 (s*R)
    let n := depth z
    let r := d/4
    let e := relative d z
    let l := RankCost.gridExponent d aspect n
    let B := multiplier
    let T := panel s d z
    let N := batch z
    ∀ high : cutoff*(aspect*n)≤d,
    let hn : 0<n := Nat.mul_pos (by decide) (Nat.clog_pos (by decide) (by nlinarith [Nat.le_mul_of_pos_right s hR]))
    let dpos : 0<d := (Nat.mul_pos (by decide : 0<cutoff) (Nat.mul_pos (by decide : 0<aspect) hn)).trans_le high
    let he := Real.sqrt_nonneg ((aspect:ℝ)*n/d)
    let hw := GlobalBands.manuscriptWidth d aspect n dpos (by decide) hn
    let L := GlobalBands.lastPhase k d R e he hw+1
    let J := PhysicalEdge.gridLast d n (B:ℝ) (by exact_mod_cast multiplierSpec.1) hn
    let plan := SeededPhysical.setup (@SeededPhysical.seedQ k d) (HaarRotation.splitSize d) k n aspect 1 l (low z) B 16 e
    let ν := SeededBands.packetLaw p (PhysicalViews.RowLaw p r) n N T
    ((SeededPhysical.seedLaw p).prod (Sampling.tape ν L)).real {z |
      let data := SeededBands.savedPrefix (J:=J) plan z.1 z.2 (GlobalBands.first k d R (by omega) z.1.1) (Real.sqrt d) d L
      ¬∃ τ : Fin (PhaseRecovery.finalKeys data (16*Real.sqrt n)).card ≃ Fin k, ∀ j,
        PhaseRecovery.Fits (fun i => WithLp.toLp 2 (p.center i)) (fun i => (p.scale i:ℝ))
          (4*Real.sqrt n) (5*e) (PhaseRecovery.representatives data (16*Real.sqrt n) j) (τ j)}
      ≤ 3/100 := by
  intro z n r e l B T N high hn dpos he hw L J plan ν
  have hs : 1≤s := by omega
  have pPos : 2≤s*R := (show 2≤s by omega).trans (Nat.le_mul_of_pos_right _ hR)
  have d8 : 8≤d := (show 8≤cutoff*(aspect*n) from (by decide : 8≤cutoff).trans
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide : 0<aspect) hn))).trans high
  have capL : L≤GlobalBands.cap k d R +1 := Nat.succ_le_succ (GlobalBands.scheduleSpec k d R e he hw).1
  have B1 : (1:ℝ)≤B := by exact_mod_cast multiplierSpec.1
  have capJ := PhysicalEdge.gridLastSpec d n (B:ℝ) B1 hn (b:=1) (by norm_num)
  have top : 32*(Real.sqrt d+Real.sqrt n) ≤ ((B:ℝ)*Real.sqrt n)*2^J := by simpa using capJ.1
  have bgt := scheduled hs hR ks hd pPos multiplierSpec.1 multiplierSpec.2.1 multiplierSpec.2.2 high capL capJ.2.2 top
  have bounds := phaseCost hs hR ks hd pPos high capL capJ.2.2
  have sh := PhaseBudget.shape (z:=z) (Nat.clog_pos (by decide) pPos)
    (hd.trans (ks.trans ((Nat.le_mul_of_pos_right s hR).trans (Nat.le_pow_clog (by decide) (s*R))))) high
  have er := sh.narrow
  have prec : (4*Real.sqrt n)+Real.sqrt d*e ≤ 5*e*Real.sqrt d := by
    have h : Real.sqrt n ≤ e*Real.sqrt d := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg he (Real.sqrt_nonneg _))).mp
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _),mul_comm _ (d:ℝ)]
      change (n:ℝ) ≤ (d:ℝ)*e^2
      rw [show (d:ℝ)*e^2=(aspect:ℝ)*n from sh.exactWidth]
      exact_mod_cast Nat.le_mul_of_pos_left n (by decide : 0<aspect)
    linarith
  have merged := (sepScale pPos (rfl : z=_) multiplierSpec.1 multiplierSpec.2.1).2
  change 40*Real.sqrt n < (separation:ℝ)*Real.sqrt (Real.log ((s*R:ℕ):ℝ)) at merged
  rw [Nat.cast_mul] at merged
  have meq : d-2*(d/4)=HaarRotation.screeningDim d := by unfold HaarRotation.screeningDim; omega
  rw [meq] at bgt bounds
  have result := SeededPhysical.gaussian (J:=J) (n:=n) (N:=N) (T:=T) (h:=d) (e:=e) (C:=16) (rankRate:=10000) p hp (by omega) d8 hR he hw (le_refl _) prec
    (show 4*(4*Real.sqrt n)≤16*Real.sqrt n by ring_nf; rfl)
    (show 5*e≤1/2 by change e≤_ at er; linarith)
    (show 2*(4*Real.sqrt n)+2*(16*Real.sqrt n)<(separation:ℝ)*Real.sqrt (Real.log ((s:ℝ)*R)) by
      linarith only [merged]) bgt
  have q : L*SeededPhysical.cost k d (HaarRotation.screeningDim d) n J N T d plan.c e (1/(s:ℝ)) (rare z) e n ≤ (1:ℝ)/100 := bounds.1
  exact result.trans (by linarith only [q,bounds.2])

end SeparatedGMM.ScheduledBands
