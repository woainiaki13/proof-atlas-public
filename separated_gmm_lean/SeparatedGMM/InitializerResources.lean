import SeparatedGMM.FullInitialization
import SeparatedGMM.BandResources

/-! Count both sample and coin coordinates of the complete original-space initializer. -/
namespace SeparatedGMM.InitializerResources
open PhysicalLayout ProjectedCoarse PhaseBudget

private theorem highCounts (k d n N T L : ℕ) :
    let z := HighPhysical.layout k d (d/4) n N T L
    z.raw = BandResources.raw k L n N T ∧ z.scalars = BandResources.gaussian d L n N := by
  intro z
  change (3400*k+3400*k+0)+L*(n*(N*((1+1)+0))+T) = _ ∧ (0+d*d)+L*(n*(N*((0+0)+(d/4+d/4)))+0)=_
  unfold BandResources.raw BandResources.gaussian; constructor <;> ring

def deg : ℕ := 40000000

private theorem highDegree : 3*BandResources.exponent≤deg := by
  unfold BandResources.exponent TrainingSchedule.sweepExponent TrainingSchedule.widthExponent
    RankCost.rankExponent TrainingSchedule.degreeConstant aspect deg
  rw [Nat.clog_pow 2 30 (by decide)]; norm_num
def coef := LowInitializer.sampleConstant+1

private theorem stageBound {k d s R : ℕ} (hk : 3≤k) (ks : k≤s) (hr : 1≤R) (dk : d≤k) :
    let S := k+d+s+R+1
    let f := stage k d s R hk ks hr
    f.raw ≤ coef*S^deg ∧ f.scalars ≤ coef*S^deg := by
  intro S f
  have Spos : 0<S := by dsimp [S]; omega
  have powers {a : ℕ} (h : a≤deg) : S^a ≤ S^deg := Nat.pow_le_pow_right Spos h
  have coeff : 1≤coef := Nat.succ_pos _
  unfold f stage
  split
  next hh =>
    let A := design hk ks hr hh
    have Lbound : A.L ≤ GlobalBands.cap k d R+1 :=
      Nat.succ_le_succ (GlobalBands.scheduleSpec ..).1
    have pPos : 2≤s*R := (show 2≤s by omega).trans (Nat.le_mul_of_pos_right _ hr)
    have x := BandResources.bounds (show 1≤s by omega) hr ks dk pPos Lbound
    have hc := highCounts k d A.n A.N A.T A.L
    have co : 2*(s*R) ≤ S^3 := by
      rw [show S^3=S*(S*S) by ring]
      exact Nat.mul_le_mul (by dsimp [S]; omega) (Nat.mul_le_mul (by dsimp [S]; omega) (by dsimp [S]; omega))
    have b : (2*(s*R))^BandResources.exponent ≤ coef*S^deg := calc
      _ ≤ (S^3)^BandResources.exponent := Nat.pow_le_pow_left co _
      _ ≤ S^deg := by rw [←pow_mul]; exact powers highDegree
      _ ≤ _ := Nat.le_mul_of_pos_left _ coeff
    exact ⟨hc.1.le.trans (x.1.trans b),hc.2.le.trans (x.2.trans b)⟩
  next =>
    refine ⟨?_,Nat.zero_le _⟩
    change LowInitializer.sampleCount k d s≤_
    exact (LowInitializer.sampleCountBound k d s).trans
      (Nat.mul_le_mul (Nat.le_succ _) ((Nat.pow_le_pow_left (by dsimp [S]; omega : k+d+s+1≤S) _).trans
        (powers (by unfold deg; omega))))

def rawCoefficient := 48000000000000000+coef+2000000
def scalarCoefficient := 1+coef
def simulatorCoefficient (A : ℕ) := 2*(34000+27200)+A^2*(54400000000*1600^3)^8

theorem layoutBound (k d s R : ℕ) (hk : 3≤k) (ks : k≤s) (hr : 1≤R) :
    let S := k+d+s+R+1
    let L := FullInitialization.layout k d s R (stage k (min d k) s R hk ks hr)
    L.raw ≤ rawCoefficient*S^deg ∧ L.scalars ≤ scalarCoefficient*S^deg := by
  intro S L
  let f := stage k (min d k) s R hk ks hr
  have small := stageBound hk ks hr (Nat.min_le_right d k)
  let x := S^deg
  have pos : 0<S := by dsimp [S]; omega
  have bound (j : ℕ) (hj : j≤deg) : S^j ≤ x := Nat.pow_le_pow_right pos hj
  have s' : k+min d k+s+R+1≤S := by dsimp [S]; omega
  have cap := Nat.mul_le_mul_left coef (Nat.pow_le_pow_left s' deg)
  have raw : f.raw≤coef*x := small.1.trans cap
  have g : f.scalars≤coef*x := small.2.trans cap
  have fit := (AffineSampling.sampleSizeBound k d s R).trans
    (Nat.mul_le_mul_left _ (bound 10 (by unfold deg; omega)))
  have pilot : BasinInitialization.pilotSize k s (min d k) ≤ 2000000*x := calc
    _ ≤ 2000000*S^3 := by
      unfold BasinInitialization.pilotSize BasinInitialization.groupSize
      rw [show 2*s*(1000000*k*(min d k+s+1))=2000000*(s*(k*(min d k+s+1))) by ring,
        show S^3=S*(S*S) by ring]
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul (by dsimp [S]; omega)
      apply Nat.mul_le_mul <;> dsimp [S] <;> omega
    _ ≤ _ := Nat.mul_le_mul_left _ (bound 3 (by unfold deg; omega))
  have qr : d*min d k ≤ x := (show d*min d k ≤ S^2 by rw [sq]; exact Nat.mul_le_mul (by dsimp [S]; omega) (by dsimp [S]; omega)).trans
    (bound 2 (by unfold deg; omega))
  change ((AffineSampling.sampleSize k d s R + d*0)+(f.raw+0))+BasinInitialization.pilotSize k s (min d k) ≤ _ ∧
    ((0+d*(min d k))+(0+f.scalars))+0 ≤ _
  unfold rawCoefficient scalarCoefficient
  simp only [add_mul,one_mul,zero_add,add_zero,Nat.mul_zero]
  exact ⟨Nat.add_le_add (Nat.add_le_add fit raw) pilot,Nat.add_le_add qr g⟩

theorem budgetBound (A : ℕ) : ∃ C a : ℕ, 1≤C ∧ 1≤a ∧ ∀ (k d s R : ℕ)
    (hk : 3≤k) (ks : k≤s) (hr : 1≤R),
    FullInitialization.budget A k d s R hk ks hr ≤ C*(k+d+s+R+1)^a := by
  refine ⟨rawCoefficient+simulatorCoefficient A*(1+scalarCoefficient)^57,deg*57,?_,?_,?_⟩
  · unfold rawCoefficient; omega
  · unfold deg; omega
  intro k d s R hk ks hr
  let S := k+d+s+R+1
  let L := FullInitialization.layout k d s R (stage k (min d k) s R hk ks hr)
  let x := S^deg
  have h := layoutBound k d s R hk ks hr
  have p : 0<S := by dsimp [S]; omega
  have dx : S≤x := Nat.le_self_pow (by unfold deg; omega : deg≠0) S
  have base : 1+k+R+L.scalars ≤ (1+scalarCoefficient)*x := by
    have hsum : 1+k+R≤S := by dsimp [S]; omega
    rw [add_mul,one_mul]
    exact Nat.add_le_add (hsum.trans dx) h.2
  have sim : simSize A k d R L.scalars ≤ simulatorCoefficient A*(1+k+R+L.scalars)^57 := by
    apply le_trans _ (GaussianTape.totalBudget A k R L.scalars)
    unfold simSize TapeLayout.nObs TapeLayout.nBits GaussianTape.bitCount
    exact le_of_eq (by ring)
  have sx := sim.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base 57))
  rw [mul_pow] at sx
  have xs : x≤x^57 := Nat.le_self_pow (by decide) x
  change L.raw+simSize A k d R L.scalars≤_*S^(deg*57)
  rw [pow_mul,add_mul,Nat.mul_assoc]
  exact Nat.add_le_add (h.1.trans (Nat.mul_le_mul_left _ xs)) sx

end SeparatedGMM.InitializerResources
