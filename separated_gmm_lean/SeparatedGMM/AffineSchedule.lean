import SeparatedGMM.AffineReference

/-! Public arithmetic loop count and input length for the complete reference stage. -/
namespace SeparatedGMM.AffineFit

theorem stepsExact (d R s : ℕ) (hs : 0<s) :
    steps d R (tolerance s) = 1000000000000*(d+1)^3*(R+1)^2*s := by
  have eq : (1000000:ℝ)*((d:ℝ)+1)^3*((R:ℝ)+1)^2/tolerance s =
      ((1000000000000*(d+1)^3*(R+1)^2*s:ℕ):ℝ) := by
    unfold tolerance
    push_cast
    field_simp
    ring
  unfold steps
  rw [eq,Nat.ceil_natCast]

theorem referenceInputBound (A k d s R : ℕ) :
    historySize A k d s R ≤
      (48000000000000000+(2*(34000+27200)+A^2*(54400000000*1600^3)^8)*2^57)*(k+d+s+R+1)^114 := by
  let V := k+d+s+R+1
  let T := 1+k+R+d*k
  let C := 2*(34000+27200)+A^2*(54400000000*1600^3)^8
  have dk : d*k≤V*V := Nat.mul_le_mul (by dsimp [V]; omega) (by dsimp [V]; omega)
  have vpos : 0<V := by dsimp [V]; omega
  have vsq : V ≤ V^2 := Nat.le_self_pow (by decide) V
  have t : T≤2*V^2 := by
    have b : 1+k+R≤V := by dsimp [V]; omega
    dsimp [T]; rw [←sq] at dk; omega
  have cap := GaussianTape.totalBudget A k R (d*k)
  have eq : seedSize A k d R =
      2*(34000*k+(d*k)*GaussianTape.rejectCount k (d*k)) + (d*k)*GaussianTape.bitCount A k R (d*k) := by
    unfold seedSize TapeLayout.nObs TapeLayout.nBits GaussianTape.bitCount
    ring
  have power : T^57 ≤ 2^57*V^114 := by
    apply (Nat.pow_le_pow_left t 57).trans_eq
    rw [mul_pow,←pow_mul]
  calc
    _ ≤ 48000000000000000*V^10 + C*T^57 :=
      Nat.add_le_add (AffineSampling.sampleSizeBound k d s R) (eq.trans_le cap)
    _ ≤ 48000000000000000*V^114+C*(2^57*V^114) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right vpos (by decide)))
        (Nat.mul_le_mul_left C power)
    _ = _ := by change _ = (48000000000000000+C*2^57)*V^114; exact calc _ = 48000000000000000*V^114+(C*2^57)*V^114 := by rw [Nat.mul_assoc C]
                                                              _ = _ := (add_mul _ _ _).symm

end SeparatedGMM.AffineFit
