import SeparatedGMM.LowSample
import SeparatedGMM.LowGroupTail
/-! Public training schedule and raw-sample success theorem for the
low-dimensional initializer. -/
noncomputable section
set_option maxHeartbeats 600000
open MeasureTheory ProbabilityTheory Set
namespace SeparatedGMM.LowInitializer
open AffineSampling
variable {k d : ℕ}

def threshold (k d s : ℕ) := 2+48*s+10000*k*(LowEmpirical.massDen s d)^6+1000000*k*(d+1)
def sampleCount (k d s : ℕ) := 3*s*threshold k d s
def radiusFactor (k d s : ℕ) : ℝ := Real.sqrt (4*((d:ℝ)+Real.log (2000*sampleCount k d s:ℝ)))

/-- With the explicit polynomial group size and a Gaussian radius cutoff,
the failure probability is at most 1/500 on the actual unlabelled sample. -/
theorem lowBranchSuccess (p : Parameters k d) (s : ℕ) (hs : 1≤s) (hk : 0<k) (hd : 0<d)
    (hw : ∀ i,1/(s:ℝ)≤p.weight i)
    (separated : ∀ i j,i≠j → 6*max (radiusFactor k d s*(p.scale i:ℝ)) (radiusFactor k d s*(p.scale j:ℝ)) <
      dist (vec (p.center i)) (vec (p.center j))) :
    (Sampling.tape p.law (sampleCount k d s)).real
      {x | ¬Success p s (1/16) (fun j => vec (x j))} ≤ 1/500 := by
  let h := threshold k d s
  let m := sampleCount k d s
  let K := radiusFactor k d s
  have h₂ : 2≤h := by unfold h threshold; omega
  have hp : (0:ℝ)<h := by exact_mod_cast (show 0<h by omega)
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  have sp : (0:ℝ)<s := by exact_mod_cast (show 0<s by omega)
  have mv : (m:ℝ) = 3*(s:ℝ)*h := by dsimp [m,sampleCount,h]; push_cast; ring
  have mp : (0:ℝ)<m := by rw [mv]; positivity
  have m1 : (1:ℝ)≤m := by exact_mod_cast (show 1≤m from (by exact_mod_cast mp : 0<m))
  have emp (i : Fin k) (u : ℕ) (hu : h≤u) :
      (Sampling.tape (euclideanLaw p i) u).real {X | ¬passes X s Finset.univ} ≤ 1/(2000*k:ℝ) := by
    let j := u-2
    have el : j+2=u := by dsimp [j]; omega
    have hn : 48*s≤j := by dsimp [h,threshold] at hu; dsimp [j]; omega
    have hn' : 10000*k*(LowEmpirical.massDen s d)^6≤j := by dsimp [h,threshold] at hu; dsimp [j]; omega
    have cap := LowEmpirical.euclideanGroupRisk (p.center i) (p.scale i) (p.positive i) hd hs hk hn hn'
    rw [←el]
    simpa [passes,euclideanLaw] using cap
  have result := rawFailure (m:=m) p s h₂ (le_refl _) hd hw (Real.sqrt_nonneg _) (by norm_num : (0:ℝ)<1/16) separated emp
  have hfloor : 1000000*k*(d+1)≤h := by dsimp [h,threshold]; omega
  have hr : 1000000*(k:ℝ)*(d+1)≤h := by exact_mod_cast hfloor
  have C : (k:ℝ)*Real.exp ((h:ℝ)-(m:ℝ)*(1/(s:ℝ))/2) ≤ 1/2000 := by
    have eq : (h:ℝ)-(m:ℝ)*(1/(s:ℝ))/2 = -((h:ℝ)/2) := by rw [mv]; field_simp; ring
    rw [eq,Real.exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    nlinarith only [hr,Real.add_one_le_exp ((h:ℝ)/2),mul_nonneg kp.le (Nat.cast_nonneg d),kp.le]
  have R : (m:ℝ)*Real.exp ((d:ℝ)/2*Real.log 2 - K^2/4) ≤ 1/2000 := by
    have lm : 0≤Real.log (2000*(m:ℝ)) := Real.log_nonneg (by linarith only [m1])
    have sq : K^2=4*((d:ℝ)+Real.log (2000*(m:ℝ))) := Real.sq_sqrt (by positivity)
    have logTwo : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have ex : (d:ℝ)/2*Real.log 2-K^2/4 ≤ -Real.log (2000*(m:ℝ)) := by
      rw [sq]; nlinarith only [mul_le_mul_of_nonneg_left logTwo (Nat.cast_nonneg d),(Nat.cast_nonneg d : (0:ℝ)≤d)]
    calc
      _ ≤ m*Real.exp (-Real.log (2000*(m:ℝ))) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ex) mp.le
      _ = _ := by rw [Real.exp_neg,Real.exp_log (by positivity)]; field_simp
  have M : (k:ℝ)*d/(h*(1/16:ℝ)^2) ≤ 1/2000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hr,mul_nonneg kp.le (Nat.cast_nonneg d),kp.le]
  have E : (k:ℝ)*(1/(2000*k:ℝ)) = 1/2000 := by field_simp
  exact result.trans ((add_le_add C (add_le_add (add_le_add E.le R) M)).trans_eq (by norm_num))

def sampleConstant : ℕ := 5000000*(250000:ℕ)^6

private theorem cubeProduct (a b S : ℕ) : a*S*(b*S^5)^6=(a*b^6)*S^31 := by ring
private theorem finalProduct (a b c S : ℕ) : a*S*((b*c)*S^31)=((a*b)*c)*S^32 := by ring

theorem sampleCountBound (k d s : ℕ) :
    sampleCount k d s ≤ sampleConstant*(k+d+s+1)^32 := by
  let S := k+d+s+1
  have ks : k≤S := by dsimp [S]; omega
  have ds : d+1≤S := by dsimp [S]; omega
  have ss : s≤S := by dsimp [S]; omega
  have one : 1≤S := by dsimp [S]; omega
  have a : LowGaussianAnnulus.meshCount s d ≤ 3200*S^3 := by
    calc
      _ ≤ 3200*S^2*S := by unfold LowGaussianAnnulus.meshCount; gcongr
      _ = _ := by ring
  have plus : LowGaussianAnnulus.meshCount s d+1≤3201*S^3 := by
    have : S≤S^3 := le_self_pow one (by decide)
    omega
  have b : LowEmpirical.massDen s d ≤ 250000*S^5 := by
    calc
      _ ≤ 64*S^2*(3201*S^3) := by unfold LowEmpirical.massDen; gcongr
      _ = 204864*S^5 := by ring
      _ ≤ _ := by gcongr; decide
  have hp : S^2≤S^31 := pow_le_pow_right₀ one (by decide)
  have cp : S≤S^31 := le_self_pow one (by decide)
  have aux : 1000000*k*(d+1) ≤ 1000000*S^31 := by
    calc
      _ ≤ 1000000*S*S := by gcongr
      _ = 1000000*S^2 := by ring
      _ ≤ _ := by gcongr
  have cub : 10000*k*(LowEmpirical.massDen s d)^6 ≤ (10000*250000^6)*S^31 := by
    calc
      _ ≤ 10000*S*(250000*S^5)^6 := Nat.mul_le_mul (Nat.mul_le_mul_left _ ks) (Nat.pow_le_pow_left b _)
      _ = _ := cubeProduct _ _ _
  have h : threshold k d s ≤ (1500000*250000^6)*S^31 := by unfold threshold; omega
  change 3*s*threshold k d s ≤ sampleConstant*S^32
  calc
    _ ≤ 3*S*((1500000*250000^6)*S^31) := by gcongr
    _ = (4500000*250000^6)*S^32 := finalProduct _ _ _ _
    _ ≤ _ := by unfold sampleConstant; gcongr; decide

/-- A universal coefficient bounding the logarithm of the low-dimensional
sample schedule when the projected dimension is at most the component count. -/
def logCoefficient : ℝ := Real.log (2000*(sampleConstant:ℝ)*4^32)/Real.log 2 + 32

theorem radiusAtLogScale {s R : ℕ} (hs : 2≤s) (hR : 1≤R) (hd : d≤k) (hk : k≤s)
    {D : ℝ} (hD : 0≤D) (dim : (d:ℝ)≤D*Real.log ((s:ℝ)*R)) :
    radiusFactor k d s ≤ Real.sqrt (4*(D+logCoefficient))*Real.sqrt (Real.log ((s:ℝ)*R)) := by
  let C : ℝ := 2000*(sampleConstant:ℝ)*4^32
  let L := Real.log ((s:ℝ)*R)
  have s1 : (2:ℝ)≤s := by exact_mod_cast hs
  have sp : (0:ℝ)<s := by linarith only [s1]
  have r1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  have sc : (1:ℝ)≤sampleConstant := by norm_num [sampleConstant]
  have cp : 1≤C := by dsimp [C]; nlinarith only [sc]
  have lp2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have sr : (s:ℝ)≤(s:ℝ)*R := by nlinarith only [mul_le_mul_of_nonneg_left r1 sp.le]
  have ll : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (s1.trans sr)
  have lcs : 0≤Real.log C := Real.log_nonneg cp
  have lc : Real.log C ≤ (Real.log C/Real.log 2)*L := by
    calc
      _ = (Real.log C/Real.log 2)*Real.log 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ll (div_nonneg lcs lp2.le)
  have lnS : Real.log (s:ℝ)≤L := Real.log_le_log sp sr
  have cnt : 2000*(sampleCount k d s:ℝ) ≤ C*(s:ℝ)^32 := by
    have S : k+d+s+1≤4*s := by omega
    have q := (sampleCountBound k d s).trans (Nat.mul_le_mul_left sampleConstant (Nat.pow_le_pow_left S 32))
    have q' : (sampleCount k d s:ℝ) ≤ (sampleConstant:ℝ)*(4*(s:ℝ))^32 := by exact_mod_cast q
    calc
      _ ≤ 2000*((sampleConstant:ℝ)*(4*(s:ℝ))^32) := mul_le_mul_of_nonneg_left q' (by norm_num)
      _ = _ := by dsimp [C]; rw [mul_pow]; ac_rfl
  have mpos : 0<sampleCount k d s := by
    have : 0<s := by omega
    unfold sampleCount threshold
    positivity
  have logBound := Real.log_le_log (by positivity : 0<2000*(sampleCount k d s:ℝ)) cnt
  rw [Real.log_mul (by linarith only [cp] : C≠0) (pow_ne_zero _ sp.ne'), Real.log_pow] at logBound
  norm_num only [Nat.cast_ofNat] at logBound
  change (d:ℝ)≤D*L at dim
  have pre : 4*((d:ℝ)+Real.log (2000*(sampleCount k d s:ℝ))) ≤ (4*(D+logCoefficient))*L := by
    change 4*(_+_) ≤ (4*(D+(Real.log C/Real.log 2 + 32)))*L
    linarith only [logBound,lc,lnS,dim]
  change Real.sqrt _ ≤ _*Real.sqrt L
  rw [←Real.sqrt_mul (by
    change 0≤4*(D+(Real.log C/Real.log 2+32))
    positivity : 0≤4*(D+logCoefficient))]
  exact Real.sqrt_le_sqrt pre

end SeparatedGMM.LowInitializer
