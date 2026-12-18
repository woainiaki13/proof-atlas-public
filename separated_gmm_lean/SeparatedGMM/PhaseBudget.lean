import SeparatedGMM.PhysicalGrid
import SeparatedGMM.GlobalBands
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Public choices common to all large-dimensional phases. The dimension d
in this file is the reduced dimension, which is bounded by k. -/
noncomputable section
namespace SeparatedGMM.PhaseBudget
open PhysicalGrid TrainingSchedule

def aspect : ℕ := 2^30
def depth (z : ℕ) := 1024*z
def panel (s d z : ℕ) := 8*s*(d+depth z)
def rare (z : ℕ) : ℝ := ((2:ℝ)^(100*z))⁻¹
def low (z : ℕ) : ℝ := ((2:ℝ)^(104*z))⁻¹
def relative (d z : ℕ) := Real.sqrt ((aspect:ℝ)*depth z/d)
def cutoff : ℕ := 2^32
def batch (z : ℕ) := TrainingSchedule.rows aspect 1 4 (depth z)

theorem aspectPays : 32*(sweepExponent aspect 1 + 16) ≤ aspect := by
  unfold sweepExponent widthExponent RankCost.rankExponent degreeConstant aspect
  rw [Nat.clog_pow 2 30 (by decide)]; norm_num
theorem rankCost : widthExponent aspect 1 ≤ 10000 := by
  unfold widthExponent RankCost.rankExponent degreeConstant aspect
  rw [Nat.clog_pow 2 30 (by decide)]; norm_num

private theorem natAbsorb (a b z : ℕ) (h : 0<z) : 2^a*2^(b*z) ≤ (2:ℕ)^((a+b)*z) := by
  rw [←pow_add]; apply Nat.pow_le_pow_right (by decide)
  nlinarith [Nat.mul_le_mul_left a h]

/-- Public panel, stored-record, phase and dyadic-scale counts in terms of the
base-two ceiling logarithm of sR. In particular no bound depends on the means. -/
theorem counts {s R k d z J L : ℕ} (hz : 0<z) (hp : s*R≤2^z) (hs : 1≤s) (hR : 1≤R)
    (hd : d≤k) (hk : k≤s) (hl : L≤GlobalBands.cap k d R+1) (hj : J≤32*(d+depth z+2)) :
    panel s d z + 1 ≤ 2^(17*z) ∧ L ≤ 2^(28*z) ∧ J+1≤2^(20*z) ∧ L*panel s d z ≤ 2^(45*z) := by
  have sp : s≤2^z := (Nat.le_mul_of_pos_right _ hR).trans hp
  have rp : R≤2^z := (Nat.le_mul_of_pos_left _ hs).trans hp
  have kp := hk.trans sp
  have dp := hd.trans kp
  have dz : depth z ≤ 2^(11*z) := by
    exact (Nat.mul_le_mul_left 1024 (Nat.lt_two_pow_self (n:=z)).le).trans (by simpa using natAbsorb 10 1 z hz)
  have dz' : 2^z ≤ (2:ℕ)^(11*z) := Nat.pow_le_pow_right (by decide) (by omega)
  have sum : d+depth z+2 ≤ 2^(13*z) := by
    have t := dp.trans dz'
    have one : 1 ≤ (2:ℕ)^(11*z) := Nat.one_le_two_pow
    exact (show d+depth z+2 ≤ 2^2*2^(11*z) by omega).trans (natAbsorb 2 11 z hz)
  have sum' : d+depth z ≤ 2^(12*z) :=
    (show d+depth z ≤ 2^1*2^(11*z) by have := dp.trans dz'; omega).trans (natAbsorb 1 11 z hz)
  have T : panel s d z ≤ 2^(16*z) := calc
    _ ≤ 2^3*(2^z*2^(12*z)) := by unfold panel; rw [Nat.mul_assoc]; gcongr; norm_num
    _ ≤ _ := by rw [←pow_add,show z+12*z=13*z by omega]; exact natAbsorb 3 13 z hz
  have TL : panel s d z+1 ≤ 2^(17*z) :=
    (show panel s d z+1 ≤ 2^1*2^(16*z) by have := Nat.one_le_two_pow (n:=16*z); omega).trans (natAbsorb 1 16 z hz)
  have cap : GlobalBands.cap k d R ≤ 2^(27*z) := calc
    _ ≤ 2^23*(2^z*(2^z)^2*2^z) := by unfold GlobalBands.cap; simp only [Nat.mul_assoc]; gcongr; norm_num
    _ ≤ _ := by rw [←pow_mul,←pow_add,←pow_add,show z+z*2+z=4*z by omega]; exact natAbsorb 23 4 z hz
  have boundL : L ≤ 2^(28*z) :=
    (show L ≤ 2^1*2^(27*z) by have := Nat.one_le_two_pow (n:=27*z); omega).trans (natAbsorb 1 27 z hz)
  have leJ : J≤2^(18*z) := hj.trans ((Nat.mul_le_mul_left 32 sum).trans (natAbsorb 5 13 z hz))
  have boundJ : J+1≤2^(19*z) :=
    (show J+1 ≤ 2^1*2^(18*z) by have := Nat.one_le_two_pow (n:=18*z); omega).trans (natAbsorb 1 18 z hz)
  refine ⟨TL,boundL,boundJ.trans (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  calc _ ≤ 2^(28*z)*2^(17*z) := Nat.mul_le_mul boundL (by omega)
       _ = _ := by rw [←pow_add]; congr 1; omega

theorem mass {s r z : ℕ} (hs : 0<s) (hz : s≤2^z) (hr : r≤2^z) :
    0<low z ∧ (r:ℝ)/low z ≤ 2^(1*depth z) ∧ low z ≤ (1/(s:ℝ))^2*rare z := by
  have hz' : (s:ℝ)≤2^z := by exact_mod_cast hz
  have hr' : (r:ℝ)≤2^z := by exact_mod_cast hr
  have spos : (0:ℝ)<s := by exact_mod_cast hs
  refine ⟨by unfold low; positivity,?_,?_⟩
  · unfold low; rw [div_inv_eq_mul,one_mul]
    calc _ ≤ 2^z*(2:ℝ)^(104*z) := mul_le_mul_of_nonneg_right hr' (by positivity)
         _ ≤ _ := by rw [←pow_add]; apply pow_le_pow_right₀ (by norm_num); unfold depth; omega
  · unfold low rare
    rw [one_div,inv_pow,←mul_inv,inv_le_inv₀ (by positivity) (by positivity)]
    calc _ ≤ ((2:ℝ)^z)^2*2^(100*z) := by gcongr
         _ ≤ _ := by rw [←pow_mul,←pow_add]; apply pow_le_pow_right₀ (by norm_num); omega

structure Shape (d z : ℕ) : Prop where
  realSignal : 2≤d/4
  binPos : 0<RankCost.gridExponent d aspect (depth z)
  binDepth : RankCost.gridExponent d aspect (depth z)≤depth z
  signalUpper : d/4+d/4 ≤ 2*aspect*depth z*2^(RankCost.gridExponent d aspect (depth z))
  pos : 0<relative d z
  narrow : relative d z ≤ 1/65536
  exactWidth : (d:ℝ)*(relative d z)^2=aspect*depth z
  tail : (2*(Screen.lowerSlack 16*relative d z))^4 * (2:ℝ)^(RankCost.gridExponent d aspect (depth z)) ≤ 1
  dimension : Real.sqrt (depth z) ≤ 2*relative d z*Real.sqrt (d-2*(d/4):ℕ)
  tagExponent : (aspect:ℝ)*depth z/32 ≤ (d-2*(d/4):ℕ)*(relative d z)^2/16

theorem shape {d z : ℕ} (hz : 0<z) (dp : d≤2^z) (large : cutoff*(aspect*depth z)≤d) : Shape d z := by
  let n := depth z
  let den := aspect*n
  let h := RankCost.gridExponent d aspect n
  let m := d-2*(d/4)
  let e := relative d z
  have hn : 0<n := Nat.mul_pos (by decide) hz
  have hd0 : 0<den := Nat.mul_pos (by decide) hn
  have d8 : 8≤d := (show 8 ≤ cutoff*den by
    have := Nat.mul_le_mul_left cutoff hd0; norm_num [cutoff] at this ⊢; omega).trans large
  have gd : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have gc : 0<(den:ℝ) := by exact_mod_cast hd0
  have fr : (den:ℝ)=(aspect:ℝ)*n := Nat.cast_mul .. 
  have cut : (cutoff:ℝ)*den ≤ d := by exact_mod_cast large
  have divlarge : 2≤d/den := (Nat.le_div_iff_mul_le hd0).2
    ((Nat.mul_le_mul_right den (by decide : 2≤cutoff)).trans large)
  have hpos : 0<h := (Nat.le_log_iff_pow_le (by decide) (by omega : d/den ≠ 0)).2 (by simpa using divlarge)
  have hpow : 2^h≤d/den := Nat.pow_log_le_self 2 (by omega : d/den ≠ 0)
  have hp' : 2^h≤d := hpow.trans (Nat.div_le_self ..)
  have hhz : h≤z := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (hp'.trans dp)
  have last := (Nat.div_lt_iff_lt_mul hd0).1 (Nat.lt_pow_succ_log_self (by decide : 1<2) (d/den))
  change d < 2^(h+1)*den at last
  rw [pow_succ] at last
  have ep : 0<e := by change 0<Real.sqrt ((aspect:ℝ)*n/d); rw [←fr]; positivity
  have e2 : e^2=(den:ℝ)/d := by change (Real.sqrt _ )^2 = _; rw [fr,Real.sq_sqrt (by positivity)]
  have ed : (d:ℝ)*e^2=(den:ℝ) := by rw [e2]; field_simp
  have es : e ≤ 1/65536 := by
    apply (sq_le_sq₀ ep.le (by norm_num)).mp
    rw [e2,div_le_iff₀ gd]
    norm_num [cutoff] at cut ⊢
    linarith
  have xm : (d:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast (show d≤2*m by dsimp [m]; omega)
  have tailBound : (2*(Screen.lowerSlack 16*e))^4*(2:ℝ)^h ≤ 1 := by
    let P : PhysicalMask.Mask 0 0 := ⟨Fin.elim0,Fin.elim0,1,16,e⟩
    change PhysicalGrid.ceiling P^4* (2:ℝ)^h≤1
    apply PhysicalGrid.tail P (x:=(d:ℝ)/den) (div_pos gd gc)
    · change e^2*((d:ℝ)/den)=1; rw [e2]; field_simp
    · rw [le_div_iff₀ gc]; exact_mod_cast (Nat.le_div_iff_mul_le hd0).1 hpow
    · change (2*Screen.lowerSlack 16)^4 ≤ (d:ℝ)/den
      rw [le_div_iff₀ gc]
      exact (mul_le_mul_of_nonneg_right (by norm_num [Screen.lowerSlack,Screen.activeSlack,Screen.radiusSlack,cutoff]) gc.le).trans cut
  have expo : (den:ℝ) ≤ 2*(m:ℝ)*e^2 := ed ▸ mul_le_mul_of_nonneg_right xm (sq_nonneg _)
  have nden : (n:ℝ) ≤ den := by exact_mod_cast (Nat.le_mul_of_pos_left n (by decide : 0<aspect))
  have dim : Real.sqrt (n:ℝ) ≤ 2*e*Real.sqrt (m:ℝ) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (Nat.cast_nonneg n),mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg m)]
    nlinarith only [expo,nden,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sq_nonneg e)]
  refine ⟨by omega,hpos,hhz.trans (Nat.le_mul_of_pos_left z (by decide : 0<1024)),?_,ep,es,ed.trans fr,tailBound,dim,?_⟩
  · change d/4+d/4 ≤ 2*aspect*n*2^h
    have eq : 2*aspect*n*2^h= 2^h*2*den := by dsimp [den]; ring
    rw [eq]; omega
  · change (aspect:ℝ)*n/32 ≤ (m:ℝ)*e^2/16
    rw [←fr]; linarith only [expo]

theorem depthLog {P : ℕ} (hP : 2≤P) : (depth (Nat.clog 2 P):ℝ) ≤ 4096*Real.log P := by
  let z := Nat.clog 2 P
  have hz : 0<z := Nat.clog_pos (by decide) (by omega)
  have pred := Nat.pow_pred_clog_lt_self (by decide : 1<2) (by omega : 1<P)
  have logP := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤P by exact_mod_cast hP)
  have lp : ((2:ℝ)^(z-1))<(P:ℝ) := by exact_mod_cast pred
  have l := Real.log_lt_log (by positivity) lp
  rw [Real.log_pow,Nat.cast_sub (by omega : 1≤z),Nat.cast_one] at l
  have log₂ : 1/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have u := mul_le_mul_of_nonneg_left log₂ (show (0:ℝ)≤(z:ℝ)-1 by exact sub_nonneg.mpr (by exact_mod_cast hz))
  change (↑(1024*z):ℝ) ≤ _
  push_cast
  linarith only [u,l,logP,log₂]

end SeparatedGMM.PhaseBudget
