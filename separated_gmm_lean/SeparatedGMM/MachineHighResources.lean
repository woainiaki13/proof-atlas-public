import SeparatedGMM.MachineHighSchedule
import SeparatedGMM.BandResources

/-! Polynomial charges for the actual grid-preparation program. The public
size table supplies z as the ceiling logarithm of sR. The batch length by
itself is exponential in an unrestricted, independently supplied z. -/
noncomputable section
set_option maxRecDepth 12000
namespace SeparatedGMM.MachineHighResources
open PhaseBudget

def batchExponent := 1024*(TrainingSchedule.sweepExponent aspect 1+5)
def coefficient := 72*batchExponent+50000
def degree := 3*(batchExponent+100)

attribute [local irreducible] TrainingSchedule.sweepExponent batchExponent degree

/-- Exact dependence of the batch length on its logarithmic argument. -/
theorem batchExact (z : ℕ) : batch z=(2^z)^batchExponent := by
  unfold batch TrainingSchedule.rows depth batchExponent
  rw [←pow_mul];congr 1
  generalize TrainingSchedule.sweepExponent aspect 1 = f
  ring

/-- The charge is quadratic in the numerical operands passed to the two
grid scans and batch counter, including the size of that counter's output. -/
theorem formal (d k s R p z L J T : ℕ) (pos : 1≤T)
    (hk : k≤T) (hr : R≤T) (hp : p≤T) (hz : z≤T) (hn : batch z≤T) (hl : L≤T) (hj : J≤T) :
    MachineHighSchedule.cost d k s R p z L J≤coefficient*T^2 := by
  let c := batchExponent
  have n : depth z≤1024*T := Nat.mul_le_mul_left _ hz
  have e : (TrainingSchedule.sweepExponent aspect 1+4+1)*depth z=c*z := by unfold c batchExponent depth;ring
  have first : (40+32*batch z)*(c*z)≤72*c*T^2 := calc
    _ ≤ (72*T)*(c*T) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hz)
    _ = _ := by ring
  have second : (32*(4+p)+120)*(p+1)≤560*T^2 := calc
    _ ≤ (280*T)*(2*T) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring
  have square : T≤T^2 := Nat.le_self_pow (by decide) T
  have len : MachineOuterBands.shared.length=20 := rfl
  dsimp only [MachineHighSchedule.cost]
  rw [e,len]
  change _≤(72*c+50000)*T^2
  rw [Nat.add_mul (72*c) 50000];omega

theorem exponentialLower (d k s R p z L J : ℕ) (hz : 0<z) :
    2^z ≤ MachineHighSchedule.cost d k s R p z L J := by
  have nn : 0<depth z := Nat.mul_pos (by decide) hz
  let e := (TrainingSchedule.sweepExponent aspect 1+4+1)*depth z
  have ep : 0<e := Nat.mul_pos (Nat.succ_pos _) nn
  have pow : 2^z≤batch z := by
    rw [batchExact];exact Nat.le_self_pow (by unfold batchExponent;omega) _
  have big := Nat.le_mul_of_pos_right (40+32*batch z) ep
  change _≤(40+32*batch z)*e+_+_+_+_
  omega

private theorem twoProduct (s R base : ℕ) (two : 2≤base) (hs : s≤base) (hr : R≤base) :
    2*(s*R)≤base^3 := by
  rw [show base^3=base*(base*base) by ring]
  exact Nat.mul_le_mul two (Nat.mul_le_mul hs hr)

private theorem rounded (s R : ℕ) (hs : 1≤s) (hr : 1≤R) :
    2^Nat.clog 2 (s*R)≤2*(s*R) := by
  by_cases h : 1<s*R
  · exact RankCost.ceil_log_rounding h
  · have pos := Nat.mul_le_mul hs hr
    have one : s*R=1 := by omega
    simp [one]

/-- Public estimate for the batch used in either entry of the dispatch table. -/
theorem batchBound : ∃ B e : ℕ,∀ (s R : ℕ) (_ : 1≤s) (_ : 1≤R),
    batch (Nat.clog 2 (s*R))≤B*(s+R+1)^e := by
  refine ⟨1,3*batchExponent,fun s R hs hr=>?_⟩
  rw [batchExact,one_mul,pow_mul]
  exact Nat.pow_le_pow_left ((rounded s R hs hr).trans (twoProduct s R _ (by omega) (by omega) (by omega))) _

structure Fields (s p z L J T : ℕ) : Prop where
  zLe : z≤T
  depthLe : depth z≤T
  panelLe : panel s p z≤T
  batchLe : batch z≤T
  phaseLe : L≤T
  gridLe : J≤T

private theorem countFields {s R k p L J : ℕ} (hs : 1≤s) (hr : 1≤R) (ks : k≤s) (pk : p≤k)
    (prod : 2≤s*R) (hL : L≤GlobalBands.cap k p R+1) (hJ : J≤32*(p+depth (Nat.clog 2 (s*R))+2)) :
    let z := Nat.clog 2 (s*R)
    Fields s p z L J ((2*(s*R))^(batchExponent+100)) := by
  intro z
  have hz : 0<z := Nat.clog_pos (by decide) prod
  have pow : s*R≤2^z := Nat.le_pow_clog (by decide) _
  have bound := counts hz pow hs hr pk ks hL hJ
  let T := (2*(s*R))^(batchExponent+100)
  have raise (a : ℕ) (small : a≤batchExponent+100) : 2^(a*z)≤T := by
    rw [Nat.mul_comm a z,pow_mul]
    exact (Nat.pow_le_pow_left (rounded s R hs hr) _).trans (Nat.pow_le_pow_right (by omega) small)
  have deep : depth z ≤ 2^(11*z) := calc
    _ ≤ 2^10*2^z := Nat.mul_le_mul_left 1024 (Nat.lt_two_pow_self (n:=z)).le
    _ ≤ _ := by rw [←pow_add];apply Nat.pow_le_pow_right (by decide);omega
  refine ⟨(Nat.lt_two_pow_self (n:=z)).le.trans (by simpa using raise 1 (by omega)),
    deep.trans (raise 11 (by omega)),(Nat.le_succ _).trans (bound.1.trans (raise 17 (by omega))),?_,
    bound.2.1.trans (raise 28 (by omega)),(Nat.le_succ _).trans (bound.2.2.1.trans (raise 20 (by omega)))⟩
  rw [batchExact,←pow_mul,Nat.mul_comm z]
  exact raise batchExponent (by omega)

private theorem fieldScale {d k s R : ℕ} (hk : 3≤k) (ks : k≤s) (hr : 1≤R) :
    (2*(s*R))^(batchExponent+100)≤(k+d+s+R+1)^degree := by
  rw [degree,pow_mul]
  exact Nat.pow_le_pow_left (twoProduct s R _ (by omega) (by omega) (by omega)) _

/-- All data-dependent-looking grid lengths of the public design have a
common polynomial bound in the numeric input header. -/
theorem scheduledFields (k d s R p : ℕ) (hk : 3≤k) (ks : k≤s) (hr : 1≤R) (pk : p≤k)
    (high : ProjectedCoarse.high p s R) :
    let z := Nat.clog 2 (s*R)
    let A := ProjectedCoarse.design hk ks hr high
    Fields s p z A.L A.J ((k+d+s+R+1)^degree) := by
  intro z A
  have product : 2≤s*R := (show 2≤s by omega).trans (Nat.le_mul_of_pos_right s hr)
  have hn : 0<depth z := Nat.mul_pos (by decide) (Nat.clog_pos (by decide) product)
  have L : A.L≤GlobalBands.cap k p R+1 := Nat.succ_le_succ (GlobalBands.scheduleSpec ..).1
  have grid := PhysicalEdge.gridLastSpec p (depth z) ScheduledBands.multiplier
    (by exact_mod_cast ScheduledBands.multiplierSpec.1) hn (b:=1) (by norm_num)
  have J : A.J≤32*(p+depth z+2) := grid.2.2
  have f := countFields (by omega : 1≤s) hr ks pk product L J
  have q := fieldScale (d:=d) hk ks hr
  exact ⟨f.zLe.trans q,f.depthLe.trans q,f.panelLe.trans q,f.batchLe.trans q,f.phaseLe.trans q,f.gridLe.trans q⟩

private theorem degreePos : 0<degree := by
  unfold degree
  exact Nat.mul_pos (by decide) (Nat.add_pos_right batchExponent (by decide : 0<100))

private theorem maxCharge (x last S b a : ℕ) (main : x≤b*(S^a)^2)
    (size : last≤S^a) : max x last≤(b+1)*S^(a*2) := by
  rw [pow_mul,Nat.add_mul b 1,one_mul]
  have square : S^a≤(S^a)^2 := Nat.le_self_pow (by decide) _
  exact max_le (main.trans (Nat.le_add_right _ _)) (size.trans (square.trans (Nat.le_add_left _ _)))

private theorem combine (d k s R p z L J S : ℕ) (f : Fields s p z L J (S^degree))
    (positive : 1≤S) (ks : k≤S) (rs : R≤S) (ps : p≤S) :
    max (MachineHighSchedule.cost d k s R p z (L-1) J) (L-1)≤(coefficient+1)*S^(degree*2) := by
  have embed : S≤S^degree := Nat.le_self_pow (Nat.ne_of_gt degreePos) S
  have small : L-1≤S^degree := (Nat.sub_le L 1).trans f.phaseLe
  apply maxCharge (MachineHighSchedule.cost d k s R p z (L-1) J) (L-1) S coefficient degree _ small
  exact formal d k s R p z (L-1) J (S^degree) (positive.trans embed)
    (ks.trans embed) (rs.trans embed) (ps.trans embed) f.zLe f.batchLe small f.gridLe

/-- The concrete high-dispatch branch, including both the computed last
phase and grid endpoints, costs a uniform polynomial on every valid header. -/
theorem scheduled : ∃ B e : ℕ,∀ (k d s R : ℕ) (hk : 3≤k) (ks : k≤s) (hr : 1≤R)
    (h : ProjectedCoarse.high (min d k) s R),
    let p := min d k
    let z := Nat.clog 2 (s*R)
    let A := ProjectedCoarse.design hk ks hr h
    max (MachineHighSchedule.cost d k s R p z (A.L-1) A.J) (A.L-1)≤B*(k+d+s+R+1)^e := by
  refine ⟨coefficient+1,degree*2,fun k d s R hk ks hr hi=>?_⟩
  intro p z A
  have fields : Fields s p z A.L A.J ((k+d+s+R+1)^degree) :=
    scheduledFields k d s R p hk ks hr (Nat.min_le_right d k) hi
  exact combine d k s R p z A.L A.J (k+d+s+R+1) fields (by omega) (by omega) (by omega)
    ((Nat.min_le_right d k).trans (by omega))

end SeparatedGMM.MachineHighResources
