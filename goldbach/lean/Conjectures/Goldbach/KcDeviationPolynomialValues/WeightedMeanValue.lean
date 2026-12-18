import Conjectures.Goldbach.SingleNPrimeKthPowerGrh

-- Weighted form of the finite prime-power iteration of cjz97 in SingleNPrimeKthPowerGrh.

namespace KcWeightedVM

/- The prime-power argument of PrimePowerVM with each leaf assigned a positive mass.
   Transport preserves the mass of a block, and the mixed interpolation averages
   over child blocks with their relative masses. -/

open Finset PrimePowerVM
open scoped Classical

noncomputable section

variable {p R n d l a b c B : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

private def density (p n : ℕ) (W : ℤ → ℝ) (a : ℕ) (x : ℤ) : ℝ := L p n W a x

private theorem density_pos (p n : ℕ) [Fact p.Prime] {W : ℤ → ℝ}
    (hW : ∀ y, 0 < W y) (a : ℕ) (x : ℤ) : 0 < density p n W a x := by
  unfold density L
  have hp := (Fact.out : Nat.Prime p).pos
  exact sum_pos (fun _ _ => hW _) ⟨0, mem_range.mpr (pow_pos hp _)⟩

private theorem density_leaf (p n : ℕ) (W : ℤ → ℝ) (x : ℤ) : density p n W n x = W x := by
  simp [density, L, center]

omit [Fact p.Prime] in
private theorem density_split (W : ℤ → ℝ) (x : ℤ) (hac : a ≤ c) (hcn : c ≤ n) :
    density p n W a x = ∑ j ∈ range (p ^ (c-a)), density p n W c (center p a x j) :=
  L_split hac hcn W x

private def val' (n : ℕ) (D : Packet ι d) (W : ℤ → ℝ) (a : ℕ) (x : ℤ)
    (α : Freq p R d) : ℝ := ‖amp n D a x α‖ ^ 2 / density p n W a x

private theorem val'_nonneg (D : Packet ι d) {W : ℤ → ℝ} (hW : ∀ x, 0 < W x)
    (a : ℕ) (x : ℤ) (α : Freq p R d) : 0 ≤ val' n D W a x α :=
  div_nonneg (sq_nonneg _) (density_pos p n hW a x).le

private def mass' (p R n : ℕ) [Fact p.Prime] (D : Packet ι d) (W : ℤ → ℝ) (a : ℕ) (x : ℤ) : ℝ :=
  L p n (fun y => W y * ∑ α : Freq p R d, val' n D W n y α ^ tri d) a x /
    density p n W a x

private theorem mass'_nonneg (D : Packet ι d) {W : ℤ → ℝ} (hW : ∀ x, 0 < W x)
    (a : ℕ) (x : ℤ) : 0 ≤ mass' p R n D W a x :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg (hW _).le
    (sum_nonneg fun _ _ => pow_nonneg (val'_nonneg D hW _ _ _) _)) (density_pos p n hW a x).le

private theorem mass'_split (D : Packet ι d) {W : ℤ → ℝ} (hW : ∀ x, 0 < W x)
    (x : ℤ) (hac : a ≤ c) (hcn : c ≤ n) :
    (∑ j ∈ range (p^(c-a)), density p n W c (center p a x j) * mass' p R n D W c (center p a x j)) =
      density p n W a x * mass' p R n D W a x := by
  simp_rw [mass', mul_div_cancel₀ _ (density_pos p n hW _ _).ne']
  exact (L_split hac hcn _ x).symm

private def Linear' (p d n : ℕ) [Fact p.Prime] (K : ℝ) : Prop :=
  ∀ (R : ℕ), d*n ≤ R → ∀ {ι : Type} [Fintype ι] (D : Packet ι d), regular p D.φ →
    ∀ (W : ℤ → ℝ), (∀ y, 0 < W y) →
      (∑ α : Freq p R d, val' n D W 0 0 α ^ tri d) ≤ K * mass' p R n D W 0 0

private def bil' (p R n l : ℕ) [Fact p.Prime] (D : Packet ι d) (W : ℤ → ℝ) (a b : ℕ) (x y : ℤ) : ℝ :=
  ∑ α : Freq p R d, hmono d l (val' n D W a x α) (val' n D W b y α)

private def Mixed' (p d n l a b : ℕ) [Fact p.Prime] (K : ℝ) : Prop :=
  ∀ (R : ℕ), d*n ≤ R → ∀ {ι : Type} [Fintype ι] (D : Packet ι d), regular p D.φ →
    ∀ (W : ℤ → ℝ), (∀ y, 0 < W y) → ∀ x y : ℤ, (x : ZMod p) ≠ (y : ZMod p) →
      bil' p R n l D W a b x y ≤ K * bill d l (mass' p R n D W a x) (mass' p R n D W b y)

private theorem zoom_average' {K : ℝ} (hlin : Linear' p l (c-a) K)
    (hR : l*(c-a) ≤ R) (hac : a ≤ c) (hcn : c ≤ n)
    (D : Packet ι d) (ψ : PolynomialFamily l) (hψ : regular p ψ) (x : ℤ)
    (W : ℤ → ℝ) (hW : ∀ x, 0 < W x)
    (α : Freq p R d) (τ : Freq p R l → Freq p R d)
    (h : ∀ β t, block p a x t → phase n D.φ t (τ β) - phase n D.φ x (τ β) =
      phase (c-a) ψ ((t-x)/(p:ℤ)^a) β) :
    (∑ β, val' n D W a x (α+τ β) ^ tri l) ≤
     K * ((∑ j ∈ range (p^(c-a)), density p n W c (center p a x j) * ∑ β,
       val' n D W c (center p a x j) (α+τ β) ^ tri l) / density p n W a x) := by
  let B := zoom n D ψ α a x
  let U (j : ℤ) := density p n W c (x + (p : ℤ)^a * j)
  have hu : ∀ j, 0 < U j := fun _ => density_pos p n hW _ _
  have hroot_mass : density p (c-a) U 0 0 = density p n W a x := by
    rw [density_split W x hac hcn]
    simp [density, L, U, center]
  have hroot (β : Freq p R l) :
      val' (c-a) B U 0 0 β = val' n D W a x (α+τ β) := by
    unfold val'
    rw [hroot_mass]
    congr 2
    symm
    simpa only [B,center,Nat.cast_zero,mul_zero,add_zero,Nat.sub_self]
      using zoom_norm D ψ a c x α (τ β) β (h β) 0 a le_rfl
  have hchild (j : ℕ) (β : Freq p R l) :
      val' (c-a) B U (c-a) j β = val' n D W c (center p a x j) (α+τ β) := by
    unfold val'
    rw [density_leaf]
    change _ / density p n W c (center p a x j) = _
    rw [zoom_norm D ψ a c x α (τ β) β (h β) j c hac]
  have hl := hlin R hR B hψ U hu
  simp only [mass', L, center, pow_zero, one_mul, zero_add, Nat.sub_zero, hroot_mass, hroot, hchild] at hl
  unfold U at hl
  simpa only [center] using hl

private theorem lift_bound' {K : ℝ} (hlin : Linear' p l (c-a) K) (hd : d < p)
    (hl₀ : 1 ≤ l) (hl : l ≤ d) (hR : d*n ≤ R)
    (ha : 1 ≤ a) (hac : a ≤ c) (hcn : c ≤ n) (hbc : l*c ≤ (d-l+1)*b)
    (x y : ℤ) (hne : (x : ZMod p) ≠ (y : ZMod p))
    (D : Packet ι d) (hD : regular p D.φ) (W : ℤ → ℝ) (hW : ∀ x, 0 < W x)
    (F : Freq p R d → ℝ) (hf : ∀ α, 0 ≤ F α)
    (hinv : ∀ δ : Freq p R d, (∀ t : ℤ, block p b y t →
      phase n D.φ t δ = phase n D.φ y δ) → ∀ α, F (α+δ) = F α) :
    (∑ α, val' n D W a x α ^ tri l * F α) ≤ K *
      ((∑ j ∈ range (p^(c-a)), density p n W c (center p a x j) * ∑ α,
        val' n D W c (center p a x j) α ^ tri l * F α) / density p n W a x) := by
  obtain ⟨ψ,hψ,τ,hτ⟩ := project_phase hd hl₀ hl hR ha hac hcn x y hne D.φ hD
  have hR' : l*(c-a) ≤ R := (Nat.mul_le_mul hl (by omega : c-a ≤ n)).trans hR
  let G (j : ℕ) (α : Freq p R d) :=
    density p n W c (center p a x j) * (val' n D W c (center p a x j) α ^ tri l * F α)
  let g (α : Freq p R d) := K * ((∑ j ∈ range (p^(c-a)), G j α) / density p n W a x)
  have he : ∑ α, g α = K * ((∑ j ∈ range (p^(c-a)), ∑ α, G j α) / density p n W a x) := by
    unfold g
    rw [← mul_sum, ← sum_div, sum_comm]
  refine le_trans ?_ (he.trans ?_).le
  · apply shift_sums τ
    intro α
    have hi (β : Freq p R l) : F (α+τ β) = F α :=
      hinv (τ β) ((hτ β).2 b hbc) α
    have hh := zoom_average' hlin hR' hac hcn D ψ hψ x W hW α τ (fun β => (hτ β).1)
    simp only [g,hi, ← sum_mul, ← mul_sum, ← sum_div]
    refine (mul_le_mul_of_nonneg_right hh (hf α)).trans_eq ?_
    rw [mul_assoc, div_mul_eq_mul_div]
    congr 2
    simp_rw [G, hi]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  · simp only [G, ← Finset.mul_sum]

private theorem local_linear' {K : ℝ} (hlin : Linear' p d (n-a) K)
    (hd : d < p) (hd₀ : 1 ≤ d) (hR : d*n ≤ R) (ha : 1 ≤ a) (han : a ≤ n)
    (D : Packet ι d) (hD : regular p D.φ) (W : ℤ → ℝ) (hW : ∀ x, 0 < W x) (x : ℤ) :
    (∑ α : Freq p R d, val' n D W a x α ^ tri d) ≤ K * mass' p R n D W a x := by
  have hne : (x : ZMod p) ≠ ((x+1:ℤ) : ZMod p) := by simp
  have he := lift_bound' hlin hd hd₀ le_rfl hR ha han le_rfl
    (b:=d*n) (by simp) x (x+1) hne D hD W hW (fun _ => 1) (by simp) (by simp)
  simpa only [mass', L, density_leaf, mul_one] using he

private theorem val'_flat (D : Packet ι d) (W : ℤ → ℝ) (b : ℕ) (y : ℤ) (α δ : Freq p R d)
    (h : ∀ t : ℤ, block p b y t → phase n D.φ t δ = phase n D.φ y δ) :
    val' n D W b y (α+δ) = val' n D W b y α := by
  have hf := flat_phase D b y α δ h
  have hp := pow_pos (show (0:ℝ) < p from Nat.cast_pos.mpr (Fact.out : p.Prime).pos) (n-b)
  simp only [PrimePowerVM.val] at hf
  exact congrArg (· / density p n W b y) ((div_left_inj₀ hp.ne').mp hf)

private theorem weighted_affine' (w X : ℕ → ℝ) (T : Finset ℕ)
    {ρ Z : ℝ} (hw : ∑ j ∈ T, w j = ρ) (hX : ∑ j ∈ T, w j * X j = ρ * Z)
    (u v : ℝ) : (∑ j ∈ T, w j * (u * X j + v)) = ρ * (u * Z + v) := by
  simp_rw [mul_add, mul_left_comm _ u]
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, hX, hw]

private theorem lift_mixed' {K T : ℝ} (hd : d < p) (hl₀ : 1 ≤ l) (hl : l ≤ d)
    (ha : 1 ≤ a) (hac : a ≤ c) (hcn : c ≤ n) (hbc : l*c ≤ (d-l+1)*b) (hT : 0 ≤ T)
    (hlin : Linear' p l (c-a) T) (hmix : Mixed' p d n l c b K) :
    Mixed' p d n l a b (T*K) := by
  intro R hR ι inst D hD W hW x y hxy
  have h := lift_bound' hlin hd hl₀ hl hR ha hac hcn hbc x y hxy D hD W hW
    (fun α => val' n D W b y α ^ (tri d-tri l))
    (fun α => pow_nonneg (val'_nonneg D hW _ _ _) _)
    (fun δ he α => by rw [val'_flat D W b y α δ he])
  refine h.trans ?_
  have hout (j : ℕ) : (center p a x j : ZMod p) ≠ (y : ZMod p) := by
    simpa [center,zero_pow (show a≠0 by omega)] using hxy
  let ρ (j : ℕ) := density p n W c (center p a x j)
  let M (j : ℕ) := bill d l (mass' p R n D W c (center p a x j)) (mass' p R n D W b y)
  have hsum : (∑ j ∈ range (p^(c-a)), ρ j * M j) =
      density p n W a x * bill d l (mass' p R n D W a x) (mass' p R n D W b y) :=
    weighted_affine' _ _ _ (density_split W x hac hcn).symm (mass'_split D hW x hac hcn) _ _
  have hh : (∑ j ∈ range (p^(c-a)), ρ j * bil' p R n l D W c b (center p a x j) y) ≤
      ∑ j ∈ range (p^(c-a)), ρ j * (K * M j) := by
    refine sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_left (hmix R hR D hD W hW _ y (hout j))
      (density_pos p n hW c (center p a x j)).le
  have hint : (∑ j ∈ range (p^(c-a)), ρ j * (K * M j)) =
      K * (∑ j ∈ range (p^(c-a)), ρ j * M j) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hh (density_pos p n hW _ _).le) hT).trans_eq ?_
  change T * ((∑ j ∈ range (p^(c-a)), ρ j * (K * M j)) / density p n W a x) = _
  rw [hint, hsum]
  have hpos := (density_pos p n hW a x).ne'
  field_simp [hpos]

private theorem mixed_mono' {K T : ℝ} (h : Mixed' p d n l a b K) (hk : K ≤ T) :
    Mixed' p d n l a b T := by
  intro R hR ι inst D hD W hW x y hxy
  refine (h R hR D hD W hW x y hxy).trans (mul_le_mul_of_nonneg_right hk ?_)
  unfold bill
  exact add_nonneg (mul_nonneg (by positivity) (mass'_nonneg D hW _ _))
    (mul_nonneg (by positivity) (mass'_nonneg D hW _ _))

private theorem mixed_combine' {P Q K : ℝ} (hl₀ : 1 ≤ l) (hl : l < d)
    (hP : 0 < P) (hQ : 0 < Q) (hK : 0 < K)
    (hpow : K ^ (d-l+1) = P * Q ^ (d-l))
    (h₁ : Mixed' p d n (d-l) b a P) (h₂ : Mixed' p d n (l-1) a b Q) :
    Mixed' p d n l a b K := by
  intro R hR ι inst D hD W hW x y hxy
  apply hmono_interp hl₀ hl (val' n D W a x) (val' n D W b y)
    (val'_nonneg D hW _ _) (val'_nonneg D hW _ _) hP hQ hK hpow
  · simpa only [bil',bill,add_comm] using h₁ R hR D hD W hW y x hxy.symm
  · exact h₂ R hR D hD W hW x y hxy

private theorem coarse_at' (D : Packet ι d) {W : ℤ → ℝ} (hW : ∀ x, 0 < W x)
    (x : ℤ) (α : Freq p R d) {r : ℕ} (hr : 1 ≤ r) (hac : a ≤ c) (hcn : c ≤ n) :
    val' n D W a x α ^ r ≤ (p:ℝ)^((c-a)*(2*r-1)) *
      ((∑ j ∈ range (p^(c-a)), density p n W c (center p a x j) *
        val' n D W c (center p a x j) α ^ r) / density p n W a x) := by
  let ρ := density p n W a x
  let ρ' := fun j => density p n W c (center p a x j)
  have hρ : 0 < ρ := density_pos p n hW _ _
  have hsum : ρ = ∑ j ∈ range (p^(c-a)), ρ' j := density_split W x hac hcn
  have h' (j : ℕ) : 0 < ρ' j := density_pos p n hW _ _
  have hsplit := amp_split n D hac x α
  have hc := PrimePowerMoment.coarse_split (range (p^(c-a)))
    (fun j => amp n D c (center p a x j) α) hr
  simp only [← hsplit, card_range, Nat.cast_pow, pow_mul _ 2 r] at hc
  have hterm (j : ℕ) (hj : j ∈ range (p^(c-a))) :
      (‖amp n D c (center p a x j) α‖ ^ 2) ^ r ≤
        ρ ^ (r-1) * (ρ' j * val' n D W c (center p a x j) α ^ r) := by
    have hle : ρ' j ≤ ρ := by rw [hsum]; exact single_le_sum (fun i _ => (h' i).le) hj
    have hρeq : ρ' j * val' n D W c (center p a x j) α = ‖amp n D c (center p a x j) α‖ ^ 2 := by
      change ρ' j * (_ / ρ' j) = _
      exact mul_div_cancel₀ _ (h' j).ne'
    rw [← hρeq, mul_pow]
    conv_lhs => arg 1; rw [show r = (r-1)+1 by omega, pow_succ]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h' j).le hle _)
      (mul_nonneg (h' j).le (pow_nonneg (val'_nonneg D hW _ _ _) _))
  have hb := hc.trans (mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity))
  change (‖amp n D a x α‖^2 / ρ)^r ≤ _
  rw [div_pow]
  apply (div_le_iff₀ (pow_pos hρ _)).mpr
  refine hb.trans_eq ?_
  rw [← Finset.mul_sum, show ρ ^ r = ρ ^ (r-1) * ρ by rw [← pow_succ]; congr 1; omega]
  change _ = (p : ℝ) ^ ((c-a)*(2*r-1)) * (_ / ρ) * (ρ^(r-1)*ρ)
  field_simp [hρ.ne']
  ring

private theorem coarse_avg' {Ω : Type} [Fintype Ω] (V F : Ω → ℝ) (U : ℕ → Ω → ℝ)
    (w bill' : ℕ → ℝ) (q ρ B K : ℝ) (m : ℕ) (hF : ∀ α, 0 ≤ F α) (hq : 0 ≤ q) (hρ : 0 < ρ)
    (hw : ∀ j ∈ range m, 0 ≤ w j)
    (hV : ∀ α, V α ≤ q * ((∑ j ∈ range m, w j * U j α) / ρ))
    (hB : (∑ j ∈ range m, w j * bill' j) = ρ * B)
    (hU : ∀ j ∈ range m, (∑ α, U j α * F α) ≤ K * bill' j) :
    (∑ α, V α * F α) ≤ q * K * B := by
  refine (sum_le_sum (s:=univ) (fun α _ => mul_le_mul_of_nonneg_right (hV α) (hF α))).trans ?_
  simp only [mul_assoc,div_mul_eq_mul_div, sum_mul, ← mul_sum, ← sum_div]
  rw [sum_comm]
  simp_rw [← Finset.mul_sum]
  have hh := sum_le_sum (s:=range m) (fun j hj => mul_le_mul_of_nonneg_left (hU j hj) (hw j hj))
  have hh' : (∑ j ∈ range m, w j * (∑ α, U j α * F α)) ≤ K * ρ * B := by
    calc
      _ ≤ ∑ j ∈ range m, w j * (K * bill' j) := hh
      _ = K * (∑ j ∈ range m, w j * bill' j) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [hB]; ring
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh' hρ.le) hq).trans_eq ?_
  field_simp [hρ.ne']

private theorem coarse_first' {K : ℝ} (ha : 1 ≤ a) (hc : a ≤ c) (hcn : c ≤ n) (hl : 1 ≤ l)
    (h : Mixed' p d n l c b K) :
    Mixed' p d n l a b ((p:ℝ)^((c-a)*(2*tri l-1))*K) := by
  intro R hR ι inst D hD W hW x y hxy
  refine coarse_avg' (fun α : Freq p R d => val' n D W a x α ^ tri l)
    (fun α => val' n D W b y α ^ (tri d-tri l))
    (fun j α => val' n D W c (center p a x j) α ^ tri l)
    (fun j => density p n W c (center p a x j))
    (fun j => bill d l (mass' p R n D W c (center p a x j)) (mass' p R n D W b y))
    _ (density p n W a x) _ K (p^(c-a))
    (fun α => pow_nonneg (val'_nonneg D hW _ _ _) _) (by positivity)
    (density_pos p n hW _ _) (fun j _ => (density_pos p n hW _ _).le) ?_ ?_ ?_
  · intro α
    exact coarse_at' D hW x α (tri_pos hl) hc hcn
  · exact weighted_affine' _ _ _ (density_split W x hc hcn).symm (mass'_split D hW x hc hcn) _ _
  · intro j _
    exact h R hR D hD W hW _ y (by simpa [center, zero_pow (show a ≠ 0 by omega)] using hxy)

private theorem coarse_second' {K : ℝ} (hb : 1 ≤ b) (hc : b ≤ c) (hcn : c ≤ n) (hl : l < d)
    (h : Mixed' p d n l a c K) :
    Mixed' p d n l a b ((p:ℝ)^((c-b)*(2*(tri d-tri l)-1))*K) := by
  intro R hR ι inst D hD W hW x y hxy
  unfold bil' hmono
  simp_rw [mul_comm (val' n D W a x _ ^ tri l)]
  refine coarse_avg' (fun α : Freq p R d => val' n D W b y α ^ (tri d-tri l))
    (fun α => val' n D W a x α ^ tri l)
    (fun j α => val' n D W c (center p b y j) α ^ (tri d-tri l))
    (fun j => density p n W c (center p b y j))
    (fun j => bill d l (mass' p R n D W a x) (mass' p R n D W c (center p b y j)))
    _ (density p n W b y) _ K (p^(c-b))
    (fun α => pow_nonneg (val'_nonneg D hW _ _ _) _) (by positivity)
    (density_pos p n hW _ _) (fun j _ => (density_pos p n hW _ _).le) ?_ ?_ ?_
  · intro α
    exact coarse_at' D hW y α (Nat.sub_pos_of_lt (tri_strict hl)) hc hcn
  · unfold bill
    simp only [add_comm ((tri l : ℝ) * mass' p R n D W a x)]
    exact weighted_affine' _ _ _ (density_split W y hc hcn).symm (mass'_split D hW y hc hcn) _ _
  · intro j _
    have hne : (x : ZMod p) ≠ (center p b y j : ZMod p) := by
      simpa [center, zero_pow (show b ≠ 0 by omega)] using hxy
    simpa only [mul_comm (val' n D W a x _ ^ tri l), bil', hmono] using h R hR D hD W hW x _ hne

private theorem crude_linear' (hd : 1 ≤ d) (n : ℕ) :
    Linear' p d n ((p : ℝ)^(n*(2*tri d-1))) := by
  intro R _ ι inst D _ W hW
  have hr := tri_pos hd
  refine (sum_le_sum (s := univ) (fun α _ => coarse_at' D hW 0 α hr (Nat.zero_le n) le_rfl)).trans_eq ?_
  simp only [Nat.sub_zero, ← mul_sum, ← sum_div, sum_comm (s := univ), ← Finset.mul_sum]
  simp only [mass', L, density_leaf, Nat.sub_zero]

private theorem linear_one' (n : ℕ) : Linear' p 1 n 1 := by
  intro R hR ι inst D hD W hW
  have hn : n ≤ R := by simpa using hR
  have he := amp_one_energy hn D hD
  have htri : tri 1 = 1 := by decide
  have hleaf (j : ℕ) (α : Freq p R 1) :
      W j * val' n D W n j α = ‖amp n D n j α‖ ^ 2 := by
    simp only [val', density_leaf]
    exact mul_div_cancel₀ _ (hW _).ne'
  simp only [mass', L, htri, pow_one, Nat.sub_zero, center, pow_zero, one_mul, zero_add]
  simp_rw [Finset.mul_sum, hleaf]
  change (∑ α : Freq p R 1, ‖amp n D 0 0 α‖ ^ 2 / density p n W 0 0) ≤ _
  rw [← Finset.sum_div, he]


open Filter

private theorem linear_mono' {p d n : ℕ} [Fact p.Prime] {K T : ℝ}
    (h : Linear' p d n K) (hk : K ≤ T) :
    Linear' p d n T := by
  intro R hR ι inst D hD W hW
  exact (h R hR D hD W hW).trans
    (mul_le_mul_of_nonneg_right hk (mass'_nonneg D hW 0 0))

private theorem absorb_lower_dimensions' {p d : ℕ} [Fact p.Prime]
    (hd : 2 ≤ d) {e : ℝ} (he : 0 < e)
    (hD : ∀ i : ℕ, 1 ≤ i → i < d → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        Linear' p i n (C * (p : ℝ)^(ε * (n : ℝ)))) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ b : ℕ, B ≤ b →
      ∀ i t : ℕ, 1 ≤ i → i < d → t ≤ d*d*b →
        Linear' p i t ((p : ℝ)^(e / (2 * (d : ℝ)) * (b : ℝ))) := by
  have hp : 1 < (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : 0 < (p : ℝ) := zero_lt_one.trans hp
  have hd0 : 0 < (d : ℝ) := by
    exact_mod_cast (show 0 < d by omega)
  let a : ℝ := e / (2 * (d : ℝ))
  let δ : ℝ := (a / 2) / ((d : ℝ) * (d : ℝ))
  have ha : 0 < a := by
    dsimp only [a]
    positivity
  have hδ : 0 < δ := by
    dsimp only [δ]
    positivity
  have hδmul : δ * ((d : ℝ) * (d : ℝ)) = a / 2 := by
    dsimp only [δ]
    exact div_mul_cancel₀ _ (by positivity)
  have hg : 1 < (p : ℝ)^(a / 2) :=
    Real.one_lt_rpow hp (half_pos ha)
  have hall :
      ∀ᶠ b : ℕ in atTop, ∀ i ∈ Finset.Ico 1 d,
        ∀ t : ℕ, t ≤ d*d*b →
          Linear' p i t ((p : ℝ)^(a * (b : ℝ))) := by
    rw [Filter.eventually_all_finset]
    intro i hi
    obtain ⟨hi1, hid⟩ := Finset.mem_Ico.mp hi
    obtain ⟨C, _, hC⟩ := hD i hi1 hid δ hδ
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C hg
    filter_upwards [eventually_ge_atTop m] with b hb
    intro t ht
    have hc : C ≤ (p : ℝ)^(a / 2 * (b : ℝ)) := by
      rw [Real.rpow_mul_natCast hp0.le]
      exact hm.le.trans (pow_le_pow_right₀ hg.le hb)
    have ht' : (t : ℝ) ≤ (d : ℝ) * (d : ℝ) * (b : ℝ) := by
      exact_mod_cast ht
    have hδt : δ * (t : ℝ) ≤ a / 2 * (b : ℝ) := by
      calc
        _ ≤ δ * ((d : ℝ) * (d : ℝ) * (b : ℝ)) :=
          mul_le_mul_of_nonneg_left ht' hδ.le
        _ = _ := by rw [← mul_assoc, hδmul]
    apply linear_mono' (hC t)
    calc
      C * (p : ℝ)^(δ * (t : ℝ)) ≤
          (p : ℝ)^(a / 2 * (b : ℝ)) * (p : ℝ)^(δ * (t : ℝ)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (p : ℝ)^(a / 2 * (b : ℝ) + δ * (t : ℝ)) :=
        (Real.rpow_add hp0 _ _).symm
      _ ≤ (p : ℝ)^(a * (b : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le hp.le
        linarith
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro b hb i t hi hid ht
  exact hB b ((le_max_right 1 B).trans hb) i
    (Finset.mem_Ico.mpr ⟨hi, hid⟩) t ht


private theorem mixed_start' {K : ℝ} (hd : d < p) (hl₀ : 1 ≤ l) (hl : l < d)
    (ha : 1 ≤ a) (han : a ≤ n) (hb : 1 ≤ b) (hbn : b ≤ n)
    (hK : 0 ≤ K) (h₁ : Linear' p d (n-a) K) (h₂ : Linear' p d (n-b) K) :
    Mixed' p d n l a b K := by
  have hd1 := hl₀.trans hl.le
  have hs := interp_tri_mono hl.le
  intro R hR ι inst D hD W hW x y _
  have hpt (α : Freq p R d) :
      hmono d l (val' n D W a x α) (val' n D W b y α) ≤
      val' n D W a x α ^ tri d + val' n D W b y α ^ tri d := by
    let X := val' n D W a x α
    let Y := val' n D W b y α
    have hx : 0 ≤ X := val'_nonneg D hW _ _ _
    have hy : 0 ≤ Y := val'_nonneg D hW _ _ _
    change X^tri l * Y^(tri d-tri l) ≤ X^tri d + Y^tri d
    rcases le_total X Y with h | h
    · apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h _) (pow_nonneg hy _))
      rw [← pow_add, Nat.add_sub_of_le hs]
      exact le_add_of_nonneg_left (by positivity)
    · apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h _) (pow_nonneg hx _))
      rw [← pow_add, Nat.add_sub_of_le hs]
      exact le_add_of_nonneg_right (by positivity)
  refine (sum_le_sum (s:=univ) (fun α _ => hpt α)).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add (local_linear' h₁ hd hd1 hR ha han D hD W hW x)
    (local_linear' h₂ hd hd1 hR hb hbn D hD W hW y)).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hK
  exact add_le_add
    (le_mul_of_one_le_left (mass'_nonneg D hW _ _) (by exact_mod_cast tri_pos hl₀))
    (le_mul_of_one_le_left (mass'_nonneg D hW _ _) (by
      exact_mod_cast Nat.sub_pos_of_lt (tri_strict hl)))

private theorem mixed_zero' {K : ℝ} (hd : d < p) (hd₀ : 1 ≤ d)
    (hb : 1 ≤ b) (hbn : b ≤ n) (hK : 0 ≤ K)
    (h₂ : Linear' p d (n-b) K) : Mixed' p d n 0 a b K := by
  intro R hR ι inst D hD W hW x y _
  have hz : tri 0 = 0 := rfl
  simp only [bil',hmono,bill,hz,pow_zero,one_mul,tsub_zero,Nat.cast_zero,zero_mul,zero_add]
  exact (local_linear' h₂ hd hd₀ hR hb hbn D hD W hW y).trans
    (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (mass'_nonneg D hW _ _) (by exact_mod_cast tri_pos hd₀)) hK)


private def Lower' (p d B : ℕ) [Fact p.Prime] (e : ℝ) : Prop :=
  ∀ b : ℕ, B ≤ b → ∀ i t : ℕ, 1 ≤ i → i < d → t ≤ d*d*b → Linear' p i t (fee p d e b)

private def Smaller' (p d n : ℕ) [Fact p.Prime] (e C : ℝ) : Prop :=
  ∀ t < n, Linear' p d t (C * (p:ℝ)^(e*t))

private theorem smaller_le' {e C : ℝ} (hs : Smaller' p d n e C) (he : 0 < e) (hC : 0 < C)
    {a : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    Linear' p d (n-a) (C * (p:ℝ)^(e*n)) := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  apply linear_mono' (hs _ (by omega : n-a < n))
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hp (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.sub_le n a : ((n-a : ℕ):ℝ) ≤ n) he.le)) hC.le

private theorem zero_bill' {e C : ℝ} (hs : Smaller' p d n e C) (he : 0 < e) (hC : 0 < C)
    (hd : d < p) (hd₀ : 2 ≤ d) (r a : ℕ) {b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n) :
    Mixed' p d n 0 a b (fee p d e b * charge p d e C n r 0 b) := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hf : 1 ≤ fee p d e b :=
    Real.one_le_rpow hp (by positivity)
  have hz : gain d e r 0 = e := by cases r <;> simp [gain]
  have heq : charge p d e C n r 0 b = C * (p:ℝ)^(e*((n-b:ℕ):ℝ)) := by
    rw [charge,hz,Nat.cast_sub hbn,mul_sub]
  rw [heq]
  have hpos : 0 ≤ C * (p:ℝ)^(e*((n-b:ℕ):ℝ)) := by positivity
  exact mixed_mono' (mixed_zero' hd (by omega) hb hbn hpos (hs _ (by omega)))
    (le_mul_of_one_le_left hpos hf)

private theorem iterate' {e C : ℝ} (hd : d < p) (hd₀ : 2 ≤ d) (he : 0 < e) (hC : 0 < C)
    (hB : 1 ≤ B) (hlow : Lower' p d B e) (hs : Smaller' p d n e C)
    (r l a b : ℕ) (hl₀ : 1 ≤ l) (hl : l < d)
    (hb : d^r * B ≤ b) (hdiv : d.factorial^r ∣ b)
    (hab : l*a=(d-l+1)*b) (hn : d^(r+1)*b ≤ n) :
    Mixed' p d n l a b (charge p d e C n r l b) := by
  have hpos : 0 < d := by omega
  have hp := (Fact.out : p.Prime).pos
  induction r generalizing l a b with
  | zero =>
    have hb₀ : 1 ≤ b := by simpa using (Nat.mul_le_mul_left (d^0) hB).trans hb
    rw [pow_one] at hn
    have ha : 1 ≤ a := by
      by_contra h
      rw [show a = 0 by omega, mul_zero] at hab
      exact (Nat.mul_pos (by omega : 0 < d-l+1) hb₀).ne' hab.symm
    have han : a ≤ n := calc
      a ≤ l*a := Nat.le_mul_of_pos_left _ hl₀
      _ = (d-l+1)*b := hab
      _ ≤ d*b := Nat.mul_le_mul_right _ (by omega)
      _ ≤ n := hn
    have hbn := (Nat.le_mul_of_pos_left b hpos).trans hn
    rw [charge,gain,ite_eq_right (by omega : l ≠ 0),zero_mul,sub_zero]
    exact mixed_start' hd hl₀ hl ha han hb₀ hbn (by positivity)
      (smaller_le' hs he hC ha han) (smaller_le' hs he hC hb₀ hbn)
  | succ r ih =>
    have hBb : B ≤ b := (Nat.le_mul_of_pos_left B (pow_pos hpos _)).trans hb
    have hb₀ := hB.trans hBb
    obtain ⟨ha,hda,hdb,hab',hba',hna,hnb⟩ :=
      depth_bounds hd₀ hl₀ hl hb₀ hdiv hab hn
    have hb' : d^r*B ≤ b :=
      (Nat.mul_le_mul_right B (Nat.pow_le_pow_right hpos (Nat.le_succ r))).trans hb
    have ha' : d^r*B ≤ a := by
      apply Nat.le_of_mul_le_mul_left _ hpos
      rw [← mul_assoc, ← pow_succ']
      exact hb.trans hba'
    have hsmall (i t : ℕ) (hi : 1 ≤ i) (hid : i < d) (ht : t ≤ d*d*b) :=
      hlow b hBb i t hi hid ht
    have hfee : 0 < fee p d e b := fee_pos d e b
    refine mixed_combine' hl₀ hl
      (mul_pos hfee (charge_pos d e hC n r (d-l) a))
      (mul_pos hfee (charge_pos d e hC n r (l-1) b))
      (charge_pos d e hC n (r+1) l b) (charge_step n r e C hl₀ hl hab) ?_ ?_
    · obtain ⟨c,hbc,hcn,hce,hcu⟩ := depth_swap hd₀ hl₀ hl hdiv hab hna
      rw [show l+1 = d-(d-l)+1 by omega] at hce
      have hc : c-b ≤ d*d*b :=
        (Nat.sub_le _ _).trans (hcu.trans ((Nat.mul_le_mul_left d hab').trans_eq (mul_assoc _ _ _).symm))
      refine lift_mixed' hd (by omega) (by omega) hb₀ hbc hcn hce.le hfee.le
        (hsmall _ _ (by omega) (by omega) hc) ?_
      exact ih (d-l) c a (by omega) (by omega) ha' hda hce hna
    · by_cases h : 1 < l
      · obtain ⟨c,hac,hcn,hce,hcu⟩ := depth_lower hd₀ h hl hdiv hab hnb
        rw [show d-l+2 = d-(l-1)+1 by omega] at hce
        have hc : c-a ≤ d*d*b :=
          (Nat.sub_le _ _).trans (hcu.trans (Nat.mul_le_mul_right b (Nat.le_mul_of_pos_left _ hpos)))
        refine lift_mixed' hd (by omega) (by omega) ha hac hcn hce.le hfee.le
          (hsmall _ _ (by omega) (by omega) hc) ?_
        exact ih (l-1) c b (by omega) (by omega) hb' hdb hce hnb
      · rw [show l-1 = 0 by omega]
        exact zero_bill' hs he hC hd hd₀ r a hb₀
          ((Nat.le_mul_of_pos_left _ (pow_pos hpos _)).trans hnb)


private theorem small_mixed' {e C : ℝ} {r : ℕ}
    (hp : 17 ≤ p) (hd : d < p) (hd₀ : 2 ≤ d)
    (he : 0 < e) (hC : 0 < C) (hB : 1 ≤ B)
    (hlow : Lower' p d B e) (hs : Smaller' p d n e C)
    (hl₀ : 1 ≤ l) (hl : l < d) (hg : (d : ℝ) * (2 * tri d) + 1 < gain d e r l)
    (hb : d^r * B ≤ b) (hdiv : d.factorial^(r+1) ∣ b) (hn : d^(r+1)*b ≤ n) :
    Mixed' p d n l 1 1 (C * (p:ℝ)^(e*n)/(p:ℝ)^b) := by
  obtain ⟨a,hab⟩ := depth_initial hl₀ hl hdiv
  have hpos : 0 < d := by omega
  have hb₀ : 1 ≤ b := hB.trans ((Nat.le_mul_of_pos_left B (pow_pos hpos _)).trans hb)
  have ha₀ : 1 ≤ a := by
    have ht : 0 < l*a := by rw [hab]; exact Nat.mul_pos (by omega) hb₀
    exact Nat.pos_of_mul_pos_left ht
  have had : a ≤ d*b :=
    calc
      a ≤ l*a := Nat.le_mul_of_pos_left _ hl₀
      _ = (d-l+1)*b := hab
      _ ≤ d*b := Nat.mul_le_mul_right _ (by omega)
  have hbn := depth_small hd₀ hn
  have hdb := dvd_trans (pow_dvd_pow d.factorial (Nat.le_succ r)) hdiv
  have H := iterate' hd hd₀ he hC hB hlow hs r l a b hl₀ hl hb hdb hab hn
  have H' := coarse_second' le_rfl hb₀ ((Nat.le_mul_of_pos_left b hpos).trans hbn) hl H
  refine mixed_mono' (coarse_first' le_rfl ha₀ (had.trans hbn) hl₀ H') ?_
  have hp₀ : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp₁ : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have ht := interp_tri_mono hl.le
  have hg' : (d : ℝ) * ((2 * tri d : ℕ) : ℝ) + 1 ≤ gain d e r l := by
    push_cast
    exact hg.le
  have hc := scalar_gain (s := 2*tri d) (u := 2*tri l) hp hd₀ had (Nat.mul_le_mul_left _ ht) hg'
  have hs₂ : 2 * (tri d - tri l) = 2 * tri d - 2 * tri l := Nat.mul_sub_left_distrib 2 _ _
  have hc' : (p:ℝ)^((a-1)*(2*tri l-1)) * (p:ℝ)^((b-1)*(2*(tri d-tri l)-1)) *
      (p:ℝ)^(-gain d e r l * (b:ℝ)) ≤ 1 / (p:ℝ)^b := by
    refine le_trans ?_ hc
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul (pow_le_pow_right₀ hp₁ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) _ (by positivity) (by positivity)
    apply pow_le_pow_right₀ hp₁
    rw [← hs₂]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hc'' := mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ C*(p:ℝ)^(e*n))
  rw [charge, sub_eq_add_neg, ← neg_mul, Real.rpow_add hp₀]
  convert hc'' using 1 <;> ring


private theorem root_split_small {p s u : ℕ} (F : ℕ → ℂ)
    (hp : 0 < p) (hu : u ≤ s) {τ : ℝ} (hτ : 0 < τ) :
    ‖∑ i ∈ range p, F i‖ ^ (2 * s) ≤
      (1 + τ) ^ (2 * s) * (∑ i ∈ range p, ‖F i‖ ^ (2 * s)) +
      (p : ℝ) ^ (2 * s) * ((p : ℝ) / τ) ^ (2 * u) *
        (∑ i ∈ range p, ∑ j ∈ range p,
          if i ≠ j then ‖F i‖ ^ (2 * u) * ‖F j‖ ^ (2 * (s - u)) else 0) := by
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (range p)
    (fun i => ‖F i‖) ⟨0, mem_range.mpr hp⟩
  let c : ℕ → ℕ → ℝ := fun i j =>
    if i ≠ j then ‖F i‖ ^ (2 * u) * ‖F j‖ ^ (2 * (s - u)) else 0
  have hc (i j : ℕ) : 0 ≤ c i j := by
    dsimp only [c]
    split <;> positivity
  have hC : 0 ≤ ∑ a ∈ range p, ∑ b ∈ range p, c a b :=
    sum_nonneg fun a _ => sum_nonneg fun b _ => hc a b
  have hd : 0 ≤ (1 + τ) ^ (2 * s) * (∑ i ∈ range p, ‖F i‖ ^ (2 * s)) := by positivity
  change ‖∑ i ∈ range p, F i‖ ^ (2 * s) ≤
    (1 + τ) ^ (2 * s) * (∑ i ∈ range p, ‖F i‖ ^ (2 * s)) +
      (p : ℝ) ^ (2 * s) * ((p : ℝ) / τ) ^ (2 * u) * (∑ i ∈ range p, ∑ j ∈ range p, c i j)
  by_cases h : ∃ i ∈ range p, i ≠ j ∧ τ * ‖F j‖ < (p : ℝ) * ‖F i‖
  · obtain ⟨i, hi, hij, hlarge⟩ := h
    have hlarge' : ‖F j‖ ≤ ((p : ℝ) / τ) * ‖F i‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hτ, mul_comm ‖F j‖ τ]
      exact hlarge.le
    have ht : ‖∑ a ∈ range p, F a‖ ≤ (p : ℝ) * ‖F j‖ := by
      calc
        _ ≤ ∑ a ∈ range p, ‖F a‖ := norm_sum_le _ _
        _ ≤ ∑ _a ∈ range p, ‖F j‖ := sum_le_sum hmax
        _ = _ := by simp
    have hpair : ‖F i‖ ^ (2 * u) * ‖F j‖ ^ (2 * (s - u)) ≤
        ∑ a ∈ range p, ∑ b ∈ range p, c a b := by
      calc
        _ = c i j := by simp [c, hij]
        _ ≤ ∑ b ∈ range p, c i b := single_le_sum (f := c i) (fun b _ => hc i b) hj
        _ ≤ ∑ a ∈ range p, ∑ b ∈ range p, c a b :=
          single_le_sum (f := fun a => ∑ b ∈ range p, c a b)
            (fun a _ => sum_nonneg fun b _ => hc a b) hi
    refine le_trans ?_ (le_add_of_nonneg_left hd)
    calc
      _ ≤ ((p : ℝ) * ‖F j‖) ^ (2 * s) := pow_le_pow_left₀ (norm_nonneg _) ht _
      _ = (p : ℝ) ^ (2 * s) * (‖F j‖ ^ (2 * u) * ‖F j‖ ^ (2 * (s - u))) := by
        rw [mul_pow, ← pow_add, show 2 * u + 2 * (s - u) = 2 * s by omega]
      _ ≤ (p : ℝ) ^ (2 * s) *
          ((((p : ℝ) / τ) * ‖F i‖) ^ (2 * u) * ‖F j‖ ^ (2 * (s - u))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hlarge' _) (by positivity))
          (by positivity)
      _ = (p : ℝ) ^ (2 * s) * ((p : ℝ) / τ) ^ (2 * u) *
          (‖F i‖ ^ (2 * u) * ‖F j‖ ^ (2 * (s - u))) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpair (by positivity)
  · have hrest : (p : ℝ) * (∑ a ∈ (range p).erase j, ‖F a‖) ≤ (p : ℝ) * (τ * ‖F j‖) := by
      rw [mul_sum]
      calc
        _ ≤ ∑ _a ∈ (range p).erase j, τ * ‖F j‖ := by
          refine sum_le_sum fun a ha => ?_
          obtain ⟨haj, ha'⟩ := mem_erase.mp ha
          exact le_of_not_gt fun hlt => h ⟨a, ha', haj, hlt⟩
        _ ≤ ∑ _a ∈ range p, τ * ‖F j‖ :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
        _ = _ := by simp
    have hr : (∑ a ∈ (range p).erase j, ‖F a‖) ≤ τ * ‖F j‖ :=
      le_of_mul_le_mul_left hrest hpR
    have ht : ‖∑ a ∈ range p, F a‖ ≤ (1 + τ) * ‖F j‖ := by
      calc
        _ ≤ ∑ a ∈ range p, ‖F a‖ := norm_sum_le _ _
        _ = ‖F j‖ + ∑ a ∈ (range p).erase j, ‖F a‖ :=
          (add_sum_erase (range p) (fun a => ‖F a‖) hj).symm
        _ ≤ ‖F j‖ + τ * ‖F j‖ := add_le_add_right hr _
        _ = _ := by ring
    have hsingle : ‖F j‖ ^ (2 * s) ≤ ∑ a ∈ range p, ‖F a‖ ^ (2 * s) :=
      single_le_sum (f := fun a => ‖F a‖ ^ (2 * s)) (fun _ _ => by positivity) hj
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by positivity) hC))
    calc
      _ ≤ ((1 + τ) * ‖F j‖) ^ (2 * s) := pow_le_pow_left₀ (norm_nonneg _) ht _
      _ = (1 + τ) ^ (2 * s) * ‖F j‖ ^ (2 * s) := by rw [mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsingle (by positivity)


private theorem root_step' (hd : d < p) (hl₀ : 1 ≤ l) (hl : l < d) (hn : 1 ≤ n)
    {τ K₀ K₁ K : ℝ} (hτ : 0 < τ) (_hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁)
    (hlin : Linear' p d (n - 1) K₀) (hmix : Mixed' p d n l 1 1 K₁)
    (hconstant : (1 + τ) ^ (2 * tri d) * K₀ +
      ((p : ℝ) ^ (2 * tri d) * ((p : ℝ) / τ) ^ (2 * tri l)) * ((tri d : ℝ) * K₁) ≤ K) :
    Linear' p d n K := by
  intro R hR ι _ D hD W hW
  let s := tri d
  let u := tri l
  let A : ℝ := (1 + τ) ^ (2 * s)
  let B : ℝ := (p : ℝ) ^ (2 * s) * ((p : ℝ) / τ) ^ (2 * u)
  let ρ : ℝ := density p n W 0 0
  let w (i : ℕ) := density p n W 1 (i : ℤ) / ρ
  let M (i : ℕ) := mass' p R n D W 1 (i : ℤ)
  let M₀ := mass' p R n D W 0 0
  let V (i : ℕ) (α : Freq p R d) := val' n D W 1 (i : ℤ) α
  let F (i : ℕ) (α : Freq p R d) := amp n D 1 (i : ℤ) α / (Real.sqrt ρ : ℂ)
  have hs : 1 ≤ s := tri_pos (by omega : 1 ≤ d)
  have hu : 1 ≤ u := tri_pos hl₀
  have hus : u < s := tri_strict hl
  have huv : 1 ≤ s - u := by omega
  have hρ : 0 < ρ := density_pos p n hW _ _
  have hw (i : ℕ) : 0 ≤ w i := div_nonneg (density_pos p n hW _ _).le hρ.le
  have hV (i : ℕ) (α : Freq p R d) : 0 ≤ V i α := val'_nonneg D hW _ _ _
  have hM (i : ℕ) : 0 ≤ M i := mass'_nonneg D hW _ _
  have hM₀ : 0 ≤ M₀ := mass'_nonneg D hW _ _
  have hwSum : ∑ i ∈ range p, w i = 1 := by
    have h := density_split (p := p) W 0 (show (0 : ℕ) ≤ 1 by omega) hn
    simp only [Nat.sub_zero, pow_one, center, pow_zero, one_mul, zero_add] at h
    simp only [w, ← sum_div, ← h, ρ, div_self hρ.ne']
  have hwLe (i : ℕ) (hi : i ∈ range p) : w i ≤ 1 := by
    rw [← hwSum]
    exact single_le_sum (fun j _ => hw j) hi
  have hwM : (∑ i ∈ range p, w i * M i) = M₀ := by
    have h := mass'_split (p := p) (n := n) (R := R) D hW 0 (show (0 : ℕ) ≤ 1 by omega) hn
    simp only [Nat.sub_zero, pow_one, center, pow_zero, one_mul, zero_add] at h
    simp only [w, M, ρ, div_mul_eq_mul_div, ← sum_div, h, M₀]
    apply (div_eq_iff hρ.ne').mpr
    ring
  have hNorm (z : ℂ) : ‖z / (Real.sqrt ρ : ℂ)‖ ^ 2 = ‖z‖ ^ 2 / ρ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt hρ.le]
  have hChild (i : ℕ) (α : Freq p R d) : ‖F i α‖ ^ 2 = w i * V i α := by
    dsimp only [F]
    rw [hNorm]
    dsimp only [w, V, val']
    field_simp [(density_pos p n hW 1 (i : ℤ)).ne', hρ.ne']
  have hRoot (α : Freq p R d) : ‖∑ i ∈ range p, F i α‖ ^ 2 = val' n D W 0 0 α := by
    have h := amp_split n D (show (0 : ℕ) ≤ 1 by omega) 0 α
    simp only [Nat.sub_zero, pow_one, center, pow_zero, one_mul, zero_add] at h
    simp only [F, ← sum_div, ← h, hNorm, val', ρ]
  have hwPow (k : ℕ) (hk : 1 ≤ k) (i : ℕ) (hi : i ∈ range p) : w i ^ k ≤ w i := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, pow_one]
    exact mul_le_of_le_one_right (hw i) (pow_le_one₀ (hw i) (hwLe i hi))
  have hPoint (α : Freq p R d) :
      val' n D W 0 0 α ^ s ≤ A * (∑ i ∈ range p, w i * V i α ^ s) +
        B * (∑ i ∈ range p, ∑ j ∈ range p, if i ≠ j then
          w i * w j * hmono d l (V i α) (V j α) else 0) := by
    have hsplit := root_split_small (fun i => F i α)
      (Fact.out : p.Prime).pos hus.le hτ
    simp only [pow_mul _ 2, hRoot, hChild, mul_pow] at hsplit
    have hAeq : ((1 + τ) ^ 2) ^ s = A := (pow_mul (1 + τ) 2 s).symm
    have hBeq : (((p : ℝ) ^ 2) ^ s) * ((((p : ℝ) / τ) ^ 2) ^ u) = B := by
      rw [← pow_mul, ← pow_mul]
    rw [hAeq, hBeq] at hsplit
    refine hsplit.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ A))
      (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ B)))
    · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hwPow s hs i hi) (pow_nonneg (hV i α) _)
    · refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [ite_eq_left hij, hmono]
        calc
          _ = (w i ^ u * w j ^ (s - u)) * (V i α ^ u * V j α ^ (s - u)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul (hwPow u hu i hi) (hwPow (s - u) huv j hj) (pow_nonneg (hw j) _) (hw i))
            (mul_nonneg (pow_nonneg (hV i α) _) (pow_nonneg (hV j α) _))
  have hTotal :
      (∑ α : Freq p R d, val' n D W 0 0 α ^ s) ≤
        A * (∑ i ∈ range p, w i * ∑ α : Freq p R d, V i α ^ s) +
          B * (∑ i ∈ range p, ∑ j ∈ range p, if i ≠ j then
            w i * w j * bil' p R n l D W 1 1 (i : ℤ) (j : ℤ) else 0) := by
    refine (sum_le_sum fun α _ => hPoint α).trans_eq ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    apply congrArg₂ (· + ·)
    · congr 1
      rw [Finset.sum_comm]
      exact sum_congr rfl (fun i _ => (Finset.mul_sum ..).symm)
    · congr 1
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [ite_eq_left hij, bil', V, ← Finset.mul_sum]
  have hDiag : (∑ i ∈ range p, w i * ∑ α : Freq p R d, V i α ^ s) ≤ K₀ * M₀ := by
    calc
      _ ≤ ∑ i ∈ range p, w i * (K₀ * M i) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
        exact local_linear' hlin hd (by omega) hR le_rfl hn D hD W hW (i : ℤ)
      _ = K₀ * M₀ := by
        simp_rw [← mul_assoc, mul_comm (w _) K₀, mul_assoc, ← Finset.mul_sum]
        rw [hwM]
  have hCast (i j : ℕ) (hi : i ∈ range p) (hj : j ∈ range p) (hij : i ≠ j) :
      ((i : ℤ) : ZMod p) ≠ ((j : ℤ) : ZMod p) := by
    simp only [Int.cast_natCast]
    intro he
    apply hij
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hi),
      Nat.mod_eq_of_lt (mem_range.mp hj)] using congrArg ZMod.val he
  have hOff : (∑ i ∈ range p, ∑ j ∈ range p, if i ≠ j then
      w i * w j * bil' p R n l D W 1 1 (i : ℤ) (j : ℤ) else 0) ≤ (s : ℝ) * K₁ * M₀ := by
    calc
      _ ≤ ∑ i ∈ range p, ∑ j ∈ range p, w i * w j * (K₁ * bill d l (M i) (M j)) := by
        refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
        by_cases hij : i = j
        · rw [ite_eq_right (not_not_intro hij)]
          unfold bill
          exact mul_nonneg (mul_nonneg (hw i) (hw j)) (mul_nonneg hK₁
            (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM i)) (mul_nonneg (Nat.cast_nonneg _) (hM j))))
        · rw [ite_eq_left hij]
          exact mul_le_mul_of_nonneg_left (hmix R hR D hD W hW _ _ (hCast i j hi hj hij))
            (mul_nonneg (hw i) (hw j))
      _ = (s : ℝ) * K₁ * M₀ := by
        have he (i j : ℕ) : w i * w j * (K₁ * bill d l (M i) (M j)) =
            K₁ * ((u : ℝ) * ((w i * M i) * w j) + ((s - u : ℕ) : ℝ) * (w i * (w j * M j))) := by
          unfold bill s u
          ring
        calc
          _ = ∑ i ∈ range p, K₁ * ((u : ℝ) * (w i * M i) +
              ((s - u : ℕ) : ℝ) * (w i * M₀)) := by
            refine sum_congr rfl fun i _ => ?_
            simp_rw [he, ← Finset.mul_sum, Finset.sum_add_distrib]
            simp only [← Finset.mul_sum, hwSum, hwM, mul_one]
          _ = K₁ * ((u : ℝ) * (∑ i ∈ range p, w i * M i) +
              ((s - u : ℕ) : ℝ) * ((∑ i ∈ range p, w i) * M₀)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
            congr 1
            simp only [Finset.sum_mul, Finset.mul_sum]
          _ = _ := by
            rw [hwM, hwSum, one_mul, Nat.cast_sub hus.le]
            ring
  refine hTotal.trans ((add_le_add (mul_le_mul_of_nonneg_left hDiag (by positivity))
    (mul_le_mul_of_nonneg_left hOff (by positivity))).trans ?_)
  have hfinal := mul_le_mul_of_nonneg_right hconstant hM₀
  change (A * K₀ + B * ((s : ℝ) * K₁)) * M₀ ≤ K * M₀ at hfinal
  convert hfinal using 1 <;> ring


private theorem root_constants (p d : ℕ) (hp : 1 < p) (hd : 1 ≤ d) {e : ℝ} (he : 0 < e) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ b₀ : ℕ, ∀ (l b n : ℕ), l ≤ d → b₀ ≤ b → 1 ≤ n →
      ∀ C : ℝ, 0 ≤ C →
      (1 + τ) ^ (2 * tri d) * (C * (p : ℝ) ^ (e * ((n - 1 : ℕ) : ℝ))) +
        ((p : ℝ) ^ (2 * tri d) * ((p : ℝ) / τ) ^ (2 * tri l)) *
          ((tri d : ℝ) * (C * (p : ℝ) ^ (e * (n : ℝ)) / (p : ℝ) ^ b)) ≤
        C * (p : ℝ) ^ (e * (n : ℝ)) := by
  let s := tri d
  have hs : 0 < s := tri_pos hd
  have hsR : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hpR : 1 < (p : ℝ) := by exact_mod_cast hp
  have hp₀ : 0 < (p : ℝ) := zero_lt_one.trans hpR
  let x := (p : ℝ) ^ (e / (2 * (s : ℝ)))
  have hx : 1 < x := Real.one_lt_rpow hpR (div_pos he (by positivity))
  let τ := min 1 ((x - 1) / 2)
  have hτ : 0 < τ := lt_min zero_lt_one (by linarith)
  have hτ₁ : τ ≤ 1 := min_le_left _ _
  have hτ₂ : τ ≤ (x - 1) / 2 := min_le_right _ _
  have hτx : 1 + τ < x := by linarith
  let A : ℝ := (1 + τ) ^ (2 * s)
  let B : ℝ := (p : ℝ) ^ (2 * s) * ((p : ℝ) / τ) ^ (2 * s)
  have hA : A < (p : ℝ) ^ e := by
    have hxpow : x ^ (2 * s) = (p : ℝ) ^ e := by
      unfold x
      rw [← Real.rpow_mul_natCast hp₀.le]
      congr 1
      push_cast
      field_simp [hsR.ne']
    rw [← hxpow]
    exact pow_lt_pow_left₀ hτx (by positivity) (by omega)
  let κ := 1 - A / (p : ℝ) ^ e
  have hκ : 0 < κ := sub_pos.mpr ((div_lt_one (Real.rpow_pos_of_pos hp₀ _)).mpr hA)
  obtain ⟨b₀, hb₀⟩ := pow_unbounded_of_one_lt (B * (s : ℝ) / κ) hpR
  refine ⟨τ, hτ, b₀, ?_⟩
  intro l b n hl hb hn C hC
  let K := C * (p : ℝ) ^ (e * (n : ℝ))
  have hK : 0 ≤ K := mul_nonneg hC (Real.rpow_nonneg hp₀.le _)
  have hsmall : B * (s : ℝ) / (p : ℝ) ^ b ≤ κ := by
    have ht := hb₀.le.trans (pow_le_pow_right₀ hpR.le hb)
    rw [div_le_iff₀ hκ] at ht
    exact (div_le_iff₀ (pow_pos hp₀ _)).mpr (by simpa only [mul_comm] using ht)
  have hB : (p : ℝ) ^ (2 * s) * ((p : ℝ) / τ) ^ (2 * tri l) ≤ B := by
    have ht : 1 ≤ (p : ℝ) / τ := (le_div_iff₀ hτ).mpr (by linarith)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ht (Nat.mul_le_mul_left 2 (interp_tri_mono hl))) (by positivity)
  have hN : C * (p : ℝ) ^ (e * ((n - 1 : ℕ) : ℝ)) = K / (p : ℝ) ^ e := by
    rw [Nat.cast_sub hn, Nat.cast_one, mul_sub, mul_one, Real.rpow_sub hp₀]
    ring
  change A * (C * (p : ℝ) ^ (e * ((n - 1 : ℕ) : ℝ))) +
    ((p : ℝ) ^ (2 * s) * ((p : ℝ) / τ) ^ (2 * tri l)) * ((s : ℝ) * (K / (p : ℝ) ^ b)) ≤ K
  rw [hN]
  calc
    _ ≤ A * (K / (p : ℝ) ^ e) + B * ((s : ℝ) * (K / (p : ℝ) ^ b)) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hB (by positivity))
    _ = (A / (p : ℝ) ^ e) * K + (B * (s : ℝ) / (p : ℝ) ^ b) * K := by ring
    _ ≤ (A / (p : ℝ) ^ e) * K + κ * K :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hsmall hK))
    _ = K := by dsimp only [κ]; ring


private theorem linear_all' :
    ∀ (d p : ℕ) [Fact p.Prime], 1 ≤ d → d < p → 17 ≤ p →
      ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧
        ∀ n : ℕ, Linear' p d n (C * (p : ℝ) ^ (e * (n : ℝ))) := by
  intro d p inst hd₁ hd hp
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp₁ : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro e he
    by_cases h : d = 1
    · subst d
      refine ⟨1,one_pos,fun n => linear_mono' (linear_one' n) ?_⟩
      rw [one_mul]
      exact Real.one_le_rpow hp₁ (by positivity)
    have hd₀ : 2 ≤ d := by omega
    obtain ⟨B,hB,hlow⟩ := absorb_lower_dimensions' (p:=p) hd₀ he
      (fun i hi hid => ih i hid hi (hid.trans hd))
    obtain ⟨r,l,hl₀,hl,hg⟩ := gain_large hd₀ he ((d:ℝ) * (2 * tri d) + 1)
    obtain ⟨τ,hτ,b₀,hRoot⟩ := root_constants p d (by omega) hd₁ he
    let b := d.factorial^(r+1) * max (d^r*B) b₀
    have hb : max (d^r*B) b₀ ≤ b :=
      Nat.le_mul_of_pos_left _ (pow_pos (Nat.factorial_pos _) _)
    have hb₁ := (le_max_left _ _).trans hb
    have hb₂ := (le_max_right _ _).trans hb
    have hdiv : d.factorial^(r+1) ∣ b := dvd_mul_right _ _
    let m := d^(r+1)*b
    let C := (p:ℝ)^(m*(2*tri d-1))
    have hC : 0 < C := by unfold C; positivity
    refine ⟨C,hC,?_⟩
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih' =>
      by_cases hn : n < m
      · refine linear_mono' (crude_linear' hd₁ n) ?_
        refine le_trans ?_ (le_mul_of_one_le_right hC.le (Real.one_le_rpow hp₁ (by positivity)))
        exact pow_le_pow_right₀ hp₁ (Nat.mul_le_mul_right _ hn.le)
      have hn' : m ≤ n := le_of_not_gt hn
      have hbpos : 1 ≤ b := hB.trans ((Nat.le_mul_of_pos_left B (pow_pos (by omega : 0 < d) _)).trans hb₁)
      have h1 : 1 ≤ n := hbpos.trans ((Nat.le_mul_of_pos_left b
          (pow_pos (show 0 < d by omega) _)).trans hn')
      have hs : Smaller' p d n e C := ih'
      exact root_step' hd hl₀ hl h1 hτ (by positivity) (by positivity)
        (ih' (n-1) (by omega))
        (small_mixed' hp hd hd₀ he hC hB hlow hs hl₀ hl hg hb₁ hdiv hn')
        (hRoot l b n hl.le hb₂ h1 C hC.le)

end

end KcWeightedVM

namespace KcWeightedVM

open Finset PrimePowerVM PrimePowerMoment
open scoped Classical

noncomputable section

variable {p n d R M : ℕ} [Fact p.Prime] {A : Finset ℕ}

private def monoOccupied (p n : ℕ) (A : Finset ℕ) (x : ℤ) : Prop :=
  ∃ i : ↥A, block p n x ((i : ℕ) : ℤ)

private def monoWeight (p n : ℕ) (A : Finset ℕ) (x : ℤ) : ℝ :=
  if monoOccupied p n A x then 1 else ((p : ℝ)^n)⁻¹

private theorem monoWeight_pos (p n : ℕ) [Fact p.Prime] (A : Finset ℕ) (x : ℤ) :
    0 < monoWeight p n A x := by
  unfold monoWeight
  split_ifs
  · exact one_pos
  · have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    positivity

private theorem mono_density_le (p n : ℕ) [Fact p.Prime] (A : Finset ℕ) :
    density p n (monoWeight p n A) 0 0 ≤ (A.card : ℝ)+1 := by
  let T := (range (p^n)).filter fun k : ℕ => monoOccupied p n A (k : ℤ)
  have ht : T.card ≤ A.card := by
    let f (k : ℕ) : ℕ := if hk : monoOccupied p n A (k : ℤ) then
      (hk.choose : ℕ) else 0
    have hf (k : ℕ) (hk : k ∈ T) :
        f k ∈ A ∧ block p n (k : ℤ) (f k : ℤ) := by
      have ho := (mem_filter.mp hk).2
      simpa only [f, dite_eq_left ho] using And.intro ho.choose.property ho.choose_spec
    refine card_le_card_of_injOn f (fun k hk => (hf k hk).1) ?_
    intro x hx y hy he
    have h₁ := (hf x hx).2
    have h₂ := (hf y hy).2
    unfold block at h₁ h₂
    have hd : (p : ℤ)^n ∣ ((x : ℤ)-(y : ℤ)) := by
      rw [← he] at h₂
      convert dvd_sub h₂ h₁ using 1 <;> ring
    have hx' := mem_range.mp (mem_filter.mp hx).1
    have hy' := mem_range.mp (mem_filter.mp hy).1
    have hh : ((x : ℤ)-(y : ℤ)).natAbs < p^n := by omega
    have hd' : p^n ∣ ((x : ℤ)-(y : ℤ)).natAbs := by
      apply Int.natCast_dvd.mp
      rw [Nat.cast_pow]
      exact hd
    by_contra hne
    have hpos : 0 < ((x : ℤ)-(y : ℤ)).natAbs := by omega
    exact (Nat.not_le_of_lt hh) (Nat.le_of_dvd hpos hd')
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  unfold density L
  simp only [Nat.sub_zero, center, pow_zero, one_mul, zero_add]
  have hu : ∀ j ∈ range (p^n), monoWeight p n A (j : ℤ) ≤
      (if monoOccupied p n A (j : ℤ) then (1 : ℝ) else 0) + ((p:ℝ)^n)⁻¹ := by
    intro j _
    unfold monoWeight
    split_ifs <;> linarith [show 0 ≤ ((p:ℝ)^n)⁻¹ by positivity]
  refine (sum_le_sum hu).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_range]
  simp only [nsmul_eq_mul, mul_one, Nat.cast_pow]
  rw [mul_inv_cancel₀ (pow_ne_zero n hp.ne')]
  have ht' : (T.card : ℝ) ≤ A.card := by exact_mod_cast ht
  exact add_le_add ht' le_rfl

private theorem mono_mass'_le (R d : ℕ) (hA : A ⊆ Icc 1 M) (hM : M ≤ p^n) :
    mass' p R n (monoPacket A d) (monoWeight p n A) 0 0 ≤
      (Fintype.card (Freq p R d) : ℝ) := by
  let D := monoPacket A d
  let W := monoWeight p n A
  have hleaf (y : ℤ) (α : Freq p R d) : val' n D W n y α ≤ 1 := by
    unfold val'
    rw [density_leaf]
    by_cases hy : monoOccupied p n A y
    · simp only [W, monoWeight, ite_eq_left hy, div_one]
      simpa only [PrimePowerVM.val, Nat.sub_self, pow_zero, div_one] using
        (mono_leaf_val (p := p) (n := n) (d := d) hA hM y α)
    · have hz : amp n D n y α = 0 := by
        unfold amp
        apply sum_eq_zero
        intro i _
        have hi : ¬block p n y (D.t i) := fun hb => hy ⟨i,hb⟩
        simp [hi]
      rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div]
      exact zero_le_one
  have hw : ∀ y, 0 < W y := monoWeight_pos p n A
  unfold mass'
  apply (div_le_iff₀ (density_pos p n hw 0 0)).mpr
  unfold density L
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_comm (Fintype.card (Freq p R d) : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (hw _).le
  calc
    _ ≤ ∑ _α : Freq p R d, (1 : ℝ) := by
      refine sum_le_sum fun α _ => ?_
      simpa only [one_pow] using pow_le_pow_left₀
        (val'_nonneg D hw n (center p 0 0 j) α) (hleaf (center p 0 0 j) α) (tri d)
    _ = _ := by simp

private theorem mono_full' {K : ℝ} (hK : 0 ≤ K)
    (h : Linear' p d n K) (hM : M ≤ p^n) (hA : A ⊆ Icc 1 M) (hn : A.Nonempty) :
    ((fullSolutions A d (tri d)).card : ℝ) ≤ K * (2*(A.card : ℝ))^tri d := by
  let W := monoWeight p n A
  let root := density p n W 0 0
  let Q : ℝ := Fintype.card (Freq p (d*n) d)
  have hroot : 0 < root := density_pos p n (monoWeight_pos p n A) 0 0
  have hQ : 0 < Q := Nat.cast_pos.mpr Fintype.card_pos
  have hroot_le : root ≤ 2*(A.card : ℝ) := by
    have hcap := mono_density_le p n A
    have hcard : 1 ≤ (A.card : ℝ) := by exact_mod_cast hn.card_pos
    dsimp only [root,W]
    linarith only [hcap,hcard]
  have hlin := h (d*n) le_rfl (monoPacket A d) (mono_regular p d A) W (monoWeight_pos p n A)
  have hnorm :
      (∑ α : Freq p (d*n) d, ‖residueSum A α‖^(2*tri d)) / root^tri d =
        ∑ α : Freq p (d*n) d, val' n (monoPacket A d) W 0 0 α ^ tri d := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro α _
    rw [val', div_pow, mono_root, pow_mul ‖residueSum A α‖ 2 (tri d)]
  have hm := hlin.trans
    (mul_le_mul_of_nonneg_left (mono_mass'_le (p := p) (n := n) (d*n) d hA hM) hK)
  have ht := (div_le_iff₀ (pow_pos hroot (tri d))).mp (hnorm.trans_le hm)
  refine (fullSolutions_le_residueMoment A d (tri d) (p^(d*n))).trans ?_
  change (∑ α : Freq p (d*n) d, ‖residueSum A α‖^(2*tri d)) / Q ≤ _
  apply (div_le_iff₀ hQ).mpr
  calc
    _ ≤ K*Q*root^tri d := ht
    _ ≤ K*Q*(2*(A.card : ℝ))^tri d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hroot.le hroot_le _) (mul_nonneg hK hQ.le)
    _ = _ := by ring

private theorem sparse_full_of_linear'
    (h : ∀ (d p : ℕ) [Fact p.Prime], 1 ≤ d → d < p → 17 ≤ p →
      ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧
        ∀ n : ℕ, Linear' p d n (C * (p : ℝ)^(e * (n : ℝ))))
    (d : ℕ) (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → ∀ A ⊆ Icc 1 M, A.Nonempty →
      ((fullSolutions A d (tri d)).card : ℝ) ≤ C * (M : ℝ)^ε * (A.card : ℝ)^tri d := by
  obtain ⟨q,hq,hqp⟩ := Nat.exists_infinite_primes (d+17)
  letI : Fact q.Prime := ⟨hqp⟩
  obtain ⟨C,hC,hlin⟩ := h d q hd (by omega) (by omega) ε hε
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hqp.pos
  refine ⟨C*(q : ℝ)^ε*(2:ℝ)^tri d, by positivity, ?_⟩
  intro M hM A hA hn
  let n := Nat.clog q M
  have ⟨hl,hu⟩ := clog_window hqp.two_le hM
  have hu' : (q : ℝ)^n ≤ (q:ℝ)*(M:ℝ) := by exact_mod_cast hu
  have hb := mono_full' (by positivity) (hlin n) (show M ≤ q^n from hl) hA hn
  have hpow : (q : ℝ)^(ε*(n:ℝ)) ≤ (q:ℝ)^ε*(M:ℝ)^ε := by
    rw [mul_comm ε, Real.rpow_natCast_mul hq0.le, ← Real.mul_rpow hq0.le (Nat.cast_nonneg M)]
    exact Real.rpow_le_rpow (by positivity) hu' hε.le
  calc
    _ ≤ C * (q:ℝ)^(ε*(n:ℝ)) * (2*(A.card : ℝ))^tri d := hb
    _ ≤ C * ((q:ℝ)^ε*(M:ℝ)^ε) * (2*(A.card : ℝ))^tri d := by gcongr
    _ = _ := by rw [mul_pow]; ring

end

end KcWeightedVM

namespace KcWeightedVM

/-- The critical power-sum mean value on an arbitrary finite subset of the interval. -/
theorem sparse_full (d : ℕ) (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      ((PrimePowerMoment.fullSolutions A d (PrimePowerVM.tri d)).card : ℝ) ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ PrimePowerVM.tri d := by
  obtain ⟨C,hC,H⟩ := sparse_full_of_linear' linear_all' d hd hε
  refine ⟨C,hC,?_⟩
  intro M hM A hA
  by_cases h : A.Nonempty
  · exact H M hM A hA h
  have hS : (PrimePowerMoment.fullSolutions A d (PrimePowerVM.tri d)).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨uv,_⟩
    let i : Fin (PrimePowerVM.tri d) := ⟨0,PrimePowerVM.tri_pos hd⟩
    exact h ⟨(uv.1 i).val,(uv.1 i).property⟩
  rw [hS,Nat.cast_zero]
  positivity

end KcWeightedVM
