import SeparatedGMM.AffineSpectrum
import SeparatedGMM.AffineProjection
import SeparatedGMM.Affine

/-! The computed sketch is the power of the *empirical* covariance times a
rectangular Gaussian matrix drawn in physical coordinates. -/
noncomputable section
open Matrix MeasureTheory
open scoped Matrix ENNReal
namespace SeparatedGMM.AffineFit

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

def quad (M : Matrix ι ι ℝ) (x : ι → ℝ) := x ⬝ᵥ (M *ᵥ x)

omit [DecidableEq ι] in
theorem energy_dot (x : ι → ℝ) : PowerSketch.energy x = x ⬝ᵥ x := by
  simp [PowerSketch.energy,dotProduct,pow_two]

theorem dot_rotate (Q : Matrix ι ι ℝ) (hQ : Q*Qᵀ=1) (x y : ι → ℝ) :
    (x ᵥ* Q) ⬝ᵥ (y ᵥ* Q) = x ⬝ᵥ y := by
  rw [← Matrix.dotProduct_mulVec,Matrix.mulVec_vecMul,hQ,Matrix.one_mulVec]

theorem quad_eigen (M Q : Matrix ι ι ℝ) (ev : ι → ℝ) (hQ : Q*Qᵀ=1)
    (hM : Q*M=Matrix.diagonal ev*Q) (z : ι → ℝ) :
    quad M (z ᵥ* Q) = ∑ i, z i^2 * ev i := by
  unfold quad
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,hM,← Matrix.vecMul_vecMul,
    dot_rotate Q hQ]
  unfold dotProduct
  exact Finset.sum_congr rfl (fun i _ => by rw [Matrix.vecMul_diagonal]; ring)

omit [Fintype κ] in
theorem rayleighTransfer (M Q : Matrix ι ι ℝ) (ev : ι → ℝ) (hQ : Q*Qᵀ=1)
    (hM : Q*M=Matrix.diagonal ev*Q) (A : Matrix ι κ ℝ) {L : ℝ}
    (rank : LinearIndependent ℝ (Q*A).col)
    (ray : ∀ z, PowerSketch.energy z=1 → z ᵥ* (Q*A)=0 → (∑ i,z i^2*ev i) ≤ L) :
    LinearIndependent ℝ A.col ∧
      ∀ x, PowerSketch.energy x=1 → x ᵥ* A=0 → quad M x ≤ L := by
  refine ⟨LinearIndependent.of_comp Q.mulVecLin rank,?_⟩
  intro x hx hker
  let z := x ᵥ* Qᵀ
  have back : z ᵥ* Q = x := by
    rw [show z = x ᵥ* Qᵀ from rfl,Matrix.vecMul_vecMul,Matrix.mul_eq_one_comm.mp hQ,Matrix.vecMul_one]
  have norm : PowerSketch.energy z=1 := by
    rw [energy_dot,← dot_rotate Q hQ,back,← energy_dot,hx]
  have ker : z ᵥ* (Q*A)=0 := by rw [← Matrix.vecMul_vecMul,back,hker]
  simpa only [← quad_eigen M Q ev hQ hM,back] using ray z norm ker

def steps (d : ℕ) (R b : ℝ) : ℕ := ⌈1000000*((d:ℝ)+1)^3*(R+1)^2/b⌉₊

/-- Physical probability statement conditional on a fixed well-concentrated empirical
scatter decomposition. Finite rank and the gap-independent Rayleigh bound are conclusions. -/
theorem observedPower {n m : ℕ} (M : SMat (n+1) m) (sym : M.IsHermitian)
    (w : Fin (n+1) → ℝ) (v : Fin (n+1) → Slot (n+1) m → ℝ)
    {c δ R b : ℝ} (hw : ∀ i, 0 ≤ w i) (hδ : 0 ≤ δ) (hc : δ < c) (hR : 0 ≤ R) (hb : 0 < b)
    (hsc : ∀ x, |quad M x - (∑ i, w i*(x ⬝ᵥ v i)^2) - c*PowerSketch.energy x| ≤
      δ*PowerSketch.energy x) :
    let d := n+1+m
    let q := steps d R b
    Eigenbasis.sketchLaw (Slot (n+1) m) (Fin (n+1))
      {G | let A := M^q*Matrix.of G
           ¬ (LinearIndependent ℝ A.col ∧ ∀ x, PowerSketch.energy x=1 → x ᵥ* A=0 →
             quad M x ≤ (1+b/(R+1)^2)*(c+δ))} ≤ ENNReal.ofReal (21/10000) := by
  classical
  obtain ⟨Q,ev,hQ,hM,ord⟩ := has_sorted_basis M sym
  let V := fun i => Q *ᵥ v i
  have spec (z : Slot (n+1) m → ℝ) :
      |(∑ a,z a^2 * ev a) - (∑ i,w i*(z ⬝ᵥ V i)^2) - c*PowerSketch.energy z| ≤
        δ*PowerSketch.energy z := by
    have hEn : PowerSketch.energy (z ᵥ* Q) = PowerSketch.energy z := by
      simp only [energy_dot,dot_rotate Q hQ]
    simpa only [quad_eigen M Q ev hQ hM, ← Matrix.dotProduct_mulVec,hEn,V] using hsc (z ᵥ* Q)
  have bot := tail_of_kernel ev V (c+δ) ord (fun z hz => by
    have h := (abs_le.mp (spec z)).2
    simp only [hz,zero_pow (by decide : 2≠0),mul_zero,Finset.sum_const_zero,sub_zero] at h
    linarith)
  have pos (i : Slot (n+1) m) : 0 < ev i := by
    let z : Slot (n+1) m → ℝ := Pi.single i 1
    have low := (abs_le.mp (spec z)).1
    have en : PowerSketch.energy z = 1 := by
      rw [energy_dot]; simp [z]
    have e : (∑ a,z a^2*ev a) = ev i := by
      dsimp only [z]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · simp
    have nonneg := Finset.sum_nonneg (s:=Finset.univ)
      (f:= fun j => w j*(z ⬝ᵥ V j)^2) (fun j _ => mul_nonneg (hw j) (sq_nonneg _))
    rw [en,e] at low
    linarith
  let q := steps (n+1+m) R b
  have hp := Eigenbasis.originalCoordinatePowerSketch (d:=n+1+m) rfl Q hQ ev hb hR
    (by linarith : 0 ≤ c+δ) (fun i => (pos i).le) (fun i => pos (.inl i)) bot
  apply (measure_mono ?_).trans hp
  intro G hg hgood
  apply hg
  have rew : Q*(M^q*Matrix.of G) = (Matrix.diagonal ev)^q * Matrix.of (Eigenbasis.rotate Q G) :=
    Eigenbasis.powerCoordinates Q M ev hM q _
  apply rayleighTransfer M Q ev hQ hM (M^q*Matrix.of G)
  · rw [rew]; exact hgood.1
  · rw [rew]; exact hgood.2

end SeparatedGMM.AffineFit
