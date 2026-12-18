import SeparatedGMM.RecursiveTraining

/-! # A public training schedule and its finite sample budget -/

noncomputable section
open MeasureTheory SeparatedGMM.RecursiveTraining
namespace SeparatedGMM.TrainingSchedule

def degreeConstant (E : ℕ) := 4*(E+38)
def widthExponent (A E : ℕ) := RankCost.rankExponent (degreeConstant E) A+4
def sweepExponent (A E : ℕ) := 2*(widthExponent A E+E+33)
def width (n h r k E : ℕ) := RankCost.rankCap (degreeConstant E) n h (r+r) k
def radius (r M n : ℕ) : ℝ := 5^n * Real.sqrt ((M:ℝ)*r) / Capture.clippingTolerance n
def cutoff (low : ℝ) (n : ℕ) : ℝ := low*(1/200:ℝ)^n/(24*n)

def schedule (A E n h r k : ℕ) (low : ℝ) : Schedule where
  width := width n h r k E
  clip := radius r (width n h r k E) n
  threshold := cutoff low n
  sweeps := sweepExponent A E * n

/-- The number of fresh rows allocated separately to each training level. -/
def rows (A E J n : ℕ) := 2^((sweepExponent A E + J + 1)*n)

private theorem tolPos {n : ℕ} (hn : 0<n) : 0<Capture.clippingTolerance n := by
  unfold Capture.clippingTolerance
  positivity

private theorem cutPos {low : ℝ} (hlow : 0<low) {n : ℕ} (hn : 0<n) : 0<cutoff low n := by
  unfold cutoff; positivity

private theorem radPos {r M n : ℕ} (hr : 0<r) (hM : 0<M) (hn : 0<n) : 0<radius r M n := by
  exact div_pos (by positivity) (tolPos hn)

private theorem ratio {low : ℝ} (hlow : 0<low) (r M : ℕ) {n : ℕ} (hn : 0<n) :
    4*(radius r M n)^2/cutoff low n =
      1536*(n:ℝ)^2*M*((r:ℝ)/low)*(1000000:ℝ)^n := by
  unfold radius cutoff Capture.clippingTolerance
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity),div_pow,mul_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  rw [show (1000000:ℝ) = 5^2*200^2 by norm_num,mul_pow,←pow_mul,←pow_mul]
  simp only [one_div, inv_pow]
  field_simp
  ring_nf
  rw [show (40000:ℝ) = (200:ℝ)^2 by norm_num,←pow_mul,Nat.mul_comm 2 n]

/-- Finite precision of the Jacobi output and concentration of the clipped
Gram matrix can be paid for by the same explicit integer power of two. -/
theorem gramBudget {A E n h r k : ℕ} {low : ℝ} (hn : 0<n) (hh : 0<h) (hhn : h≤n)
    (hd : r+r ≤ 2*A*n*2^h) (hk : k≤2^n) (hlow : 0<low) (hm : (r:ℝ)/low ≤ 2^(E*n)) :
    let c := schedule A E n h r k low
    16*c.clip^4/c.threshold^2 ≤ (2:ℝ)^c.sweeps := by
  let M := width n h r k E
  let W := widthExponent A E
  have hM : (M:ℝ) ≤ 2^(W*n) := by
    exact_mod_cast RankCost.rankCap_dyadic (C:=degreeConstant E) hh hhn hd hk
  have hn' : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  have hn2 : (n:ℝ)^2 ≤ 2^(2*n) := by
    simpa only [←pow_mul,Nat.mul_comm n 2] using pow_le_pow_left₀ (Nat.cast_nonneg n : (0:ℝ)≤n) hn' 2
  have ha : (1536:ℝ) ≤ 2^(11*n) :=
    (by norm_num : (1536:ℝ) ≤ 2^11).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hb : (1000000:ℝ)^n ≤ 2^(20*n) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hraw : 4*(radius r M n)^2/cutoff low n ≤ 2^((W+E+33)*n) := calc
    _ = _ := ratio hlow r M hn
    _ ≤ 2^(11*n) * 2^(2*n) * 2^(W*n) * 2^(E*n) * (2:ℝ)^(20*n) := by gcongr
    _ = 2^((W+E+33)*n) := by rw [←pow_add,←pow_add,←pow_add,←pow_add]; congr 1; ring
  have theta := cutPos hlow hn
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 4*(radius r M n)^2/cutoff low n) hraw 2
  change 16*(radius r M n)^4/(cutoff low n)^2 ≤ 2^(2*(W+E+33)*n)
  convert hsq using 1 <;> ring

/-- All deterministic obligations of the compact trainer from public grid
bounds, the true innovation-correlation bound, and the lower mass budget. -/
def design {κ : Type*} [Fintype κ] {A E n h r k : ℕ} {low q : ℝ} {ρ b : κ → ℝ}
    (hr : 2≤r) (hn : 0<n) (hh : 0<h) (hhn : h≤n)
    (hd : r+r ≤ 2*A*n*2^h) (hk : k≤2^n) (hc : Fintype.card κ≤k^2)
    (hlow : 0<low) (hm : (r:ℝ)/low ≤ 2^(E*n))
    (hq : 0≤q) (hq1 : q≤1) (htail : q^4*2^h ≤ 1)
    (horth : ∀ i, ρ i^2+b i^2=1) (hpos : ∀ i, 0≤ρ i) (hcorr : ∀ i, ρ i≤q) :
    Design r n (schedule A E n h r k low) ρ b := by
  let M := width n h r k E
  have hM : 0<M := by dsimp [M,width,RankCost.rankCap]; omega
  have hr' : 0<r := by omega
  have ht := cutPos hlow hn
  have hH := radPos hr' hM hn
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have htol := tolPos hn
  refine { degree := RankCost.degree (degreeConstant E) n h, ceiling := q, low := low,
           size := Real.sqrt ((M:ℝ)*r), signal := hr, levels := hn, width := hM,
           theta_pos := ht, clip_pos := hH, q_nonneg := hq, q_le_one := hq1, orth := horth,
           corr_nonneg := hpos, corr_le := hcorr, rankBudget := ?_, traceBudget := ?_, low_pos := hlow,
           thresholdBudget := ?_, size_pos := by positivity, dimension := ?_, clipping := ?_, rotation := ?_ }
  · dsimp [schedule,width,RankCost.rankCap]
    calc
      _ ≤ 2 * (k ^ 2 * (r + r + RankCost.degree (degreeConstant E) n h).choose _) := by gcongr
      _ ≤ _ := by rw [←Nat.mul_assoc]; omega
  · exact Training.paperTraceSchedule (M:=M) hn hh hlow hq hq1 htail hm
  · change 3*cutoff low n/2 ≤ low*(Capture.clippingTolerance n)^2
    have he := Capture.clippingBudget hn
    unfold cutoff
    rw [show (1/200:ℝ)^n = 16*Capture.clippingTolerance n^2*n by linarith only [he]]
    apply le_of_eq; field_simp; ring
  · rw [Real.sq_sqrt (by positivity)]; change (r:ℝ)*M ≤ (M:ℝ)*r; rw [mul_comm]
  · change Real.sqrt ((M:ℝ)*r)*5^n/radius r M n ≤ Capture.clippingTolerance n
    apply (div_le_iff₀ hH).2
    unfold radius
    field_simp
    rfl
  · have budget := gramBudget hn hh hhn hd hk hlow hm
    change 16*(radius r M n)^4/(cutoff low n)^2 ≤ (2:ℝ)^(sweepExponent A E * n) at budget
    have hb := (div_le_iff₀ (sq_pos_of_pos ht)).1 budget
    change (radius r M n)^4 ≤ 2^(sweepExponent A E * n)*(cutoff low n/4)^2
    nlinarith only [hb]

/-- End-to-end training failure budget, allowing a further union bound over
an arbitrary number of public tests up to its advertised dyadic allowance. -/
theorem sampleBudget {A E J n h r k : ℕ} {low : ℝ} (hn : 0<n) (hh : 0<h) (hhn : h≤n)
    (hd : r+r ≤ 2*A*n*2^h) (hk : k≤2^n) (hlow : 0<low) (hm : (r:ℝ)/low ≤ 2^(E*n)) :
    let c := schedule A E n h r k low
    n*(16*c.clip^4/((rows A E J n:ℝ)*c.threshold^2)) ≤ (2:ℝ)^(-((J*n:ℕ):ℤ)) := by
  let c := schedule A E n h r k low
  have hn' : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  have h := gramBudget hn hh hhn hd hk hlow hm
  change 16*c.clip^4/c.threshold^2 ≤ (2:ℝ)^(sweepExponent A E*n) at h
  change _ ≤ _
  rw [zpow_neg,zpow_natCast]
  have hR : (0:ℝ) < rows A E J n := by unfold rows; positivity
  have hθ : 0<c.threshold := cutPos hlow hn
  calc
    (n:ℝ)*(16*c.clip^4/((rows A E J n:ℝ)*c.threshold^2))
      = (n*(16*c.clip^4/c.threshold^2))/(rows A E J n:ℝ) := by ring
    _ ≤ (2^n*(2:ℝ)^(sweepExponent A E*n))/(rows A E J n:ℝ) := by
      gcongr
    _ = ((2:ℝ)^(J*n))⁻¹ := by
      dsimp [rows]
      simp only [Nat.cast_pow,Nat.cast_ofNat]
      rw [show (sweepExponent A E + J + 1)*n = n+sweepExponent A E*n+J*n by ring,
        pow_add,pow_add,mul_comm ((2:ℝ)^n)]
      field_simp

/-- The per-level allocation is polynomial in P when n is the manuscript's
fixed multiple of the base-two ceiling logarithm of P. -/
theorem rowsPolynomial {A E J C P : ℕ} (hP : 1<P) :
    rows A E J (C*Nat.clog 2 P) ≤ (2*P)^(C*(sweepExponent A E+J+1)) := by
  unfold rows
  rw [show (sweepExponent A E+J+1)*(C*Nat.clog 2 P) =
    Nat.clog 2 P*(C*(sweepExponent A E+J+1)) by ring,pow_mul]
  exact Nat.pow_le_pow_left (RankCost.ceil_log_rounding hP) _

end SeparatedGMM.TrainingSchedule
