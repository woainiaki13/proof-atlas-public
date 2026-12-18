import SeparatedGMM.ScheduledBands

/-! Public lengths of the physical iid panel/training layout for the large-dimensional branch. -/
namespace SeparatedGMM.BandResources
open PhaseBudget

def raw (k L n N T : ℕ) := 3400*k+3400*k + L*(n*N*2+T)
def gaussian (d L n N : ℕ) := d*d+L*n*N*(d/4+d/4)
def exponent := 1024*(TrainingSchedule.sweepExponent aspect 1+5)+100

/-- One input pair and its perturbation may feed the paired-view reader at all
scales. The bounds include the separate starting-scale pilot and QR array. -/
theorem bounds {s R k d L : ℕ} (sPos : 1≤s) (rPos : 1≤R) (kbound : k≤s) (dbound : d≤k)
    (pPos : 2≤s*R) (hL : L≤GlobalBands.cap k d R+1) :
    let z := Nat.clog 2 (s*R)
    let n := depth z
    let N := batch z
    let T := panel s d z
    raw k L n N T ≤ (2*(s*R))^exponent ∧ gaussian d L n N ≤ (2*(s*R))^exponent := by
  intro z n N T
  have hz : 0<z := Nat.clog_pos (by decide) pPos
  have pow := Nat.le_pow_clog (by decide : 1<2) (s*R)
  have sp := (Nat.le_mul_of_pos_right s rPos).trans pow
  have kp : k≤2^z := kbound.trans sp
  have dp := dbound.trans kp
  have cnt := counts (J:=0) hz pow sPos rPos dbound kbound hL (Nat.zero_le _)
  let f := 1024*(TrainingSchedule.sweepExponent aspect 1+5)
  have num : N = 2^(f*z) := by
    change 2^((TrainingSchedule.sweepExponent aspect 1+4+1)*(1024*z)) = 2^((1024*(TrainingSchedule.sweepExponent aspect 1+5))*z)
    apply congrArg (2^· : ℕ → ℕ)
    generalize TrainingSchedule.sweepExponent aspect 1 = u
    ring
  have nd : n ≤ 2^(11*z) := calc
    _ ≤ 2^10*2^z := Nat.mul_le_mul_left 1024 (Nat.lt_two_pow_self (n:=z)).le
    _ ≤ _ := by rw [←pow_add]; apply Nat.pow_le_pow_right (by decide); omega
  have nl : n*N ≤ 2^((f+11)*z) := calc
    _ ≤ 2^(11*z)*2^(f*z) := Nat.mul_le_mul nd num.le
    _ = _ := by rw [←pow_add]; congr 1; ring
  have t : T ≤ 2^(17*z) := by exact (Nat.le_succ _).trans cnt.1
  have lp : L≤2^(28*z) := cnt.2.1
  have nn : n*N*2 ≤ 2^((f+12)*z) := by
    apply (Nat.mul_le_mul_right _ nl).trans
    rw [←pow_succ]; apply Nat.pow_le_pow_right (by decide); rw [Nat.add_mul,Nat.add_mul]; omega
  have t' : T ≤ 2^((f+12)*z) := t.trans (Nat.pow_le_pow_right (by decide) (by
    dsimp [f]; nlinarith only [Nat.zero_le (TrainingSchedule.sweepExponent aspect 1*z)]))
  have per : n*N*2+T ≤ 2^((f+13)*z) := calc
    _ ≤ 2^((f+12)*z)*2 := by omega
    _ ≤ _ := by rw [←pow_succ]; apply Nat.pow_le_pow_right (by decide); rw [Nat.add_mul,Nat.add_mul]; omega
  have train : L*(n*N*2+T) ≤ 2^((f+41)*z) := calc
    _ ≤ 2^(28*z)*2^((f+13)*z) := Nat.mul_le_mul lp per
    _ = _ := by rw [←pow_add]; congr 1; ring
  have pilot : 3400*k+3400*k ≤ 2^((f+41)*z) := calc
    _ ≤ 2^13*2^z := by change 3400*k+3400*k ≤ 8192*2^z; omega
    _ ≤ _ := by rw [←pow_add]; apply Nat.pow_le_pow_right (by decide); rw [Nat.add_mul]; omega
  have gTrain : L*n*N*(d/4+d/4) ≤ 2^((f+41)*z) := calc
    _ ≤ 2^(28*z)*2^((f+11)*z)*2^z := by rw [Nat.mul_assoc L]; exact Nat.mul_le_mul (Nat.mul_le_mul lp nl) (le_trans (by omega : d/4+d/4 ≤ d) dp)
    _ ≤ _ := by rw [←pow_add,←pow_add]; apply Nat.pow_le_pow_right (by decide); simp only [Nat.add_mul]; omega
  have qr : d*d ≤ 2^((f+41)*z) := calc
    _ ≤ 2^z*2^z := Nat.mul_le_mul dp dp
    _ ≤ _ := by rw [←pow_add]; apply Nat.pow_le_pow_right (by decide); rw [Nat.add_mul]; omega
  have endBound : 2^((f+41)*z)*2 ≤ (2*(s*R))^exponent := calc
    _ ≤ 2^(z*exponent) := by rw [←pow_succ]; apply Nat.pow_le_pow_right (by decide); change (f+41)*z+1≤z*(f+100); nlinarith
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left (RankCost.ceil_log_rounding pPos) _
  constructor
  · exact (show raw k L n N T ≤ 2^((f+41)*z)*2 by unfold raw; omega).trans endBound
  · exact (show gaussian d L n N ≤ 2^((f+41)*z)*2 by unfold gaussian; omega).trans endBound

end SeparatedGMM.BandResources
