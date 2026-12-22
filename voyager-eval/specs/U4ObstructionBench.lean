/-
  VoyagerEval — Standalone Lean 4 Kernel Verification & Obstruction Bench
  Zero external dependencies (compiles directly with `lean -DwarningAsError=true -DautoImplicit=false`
  under Lean 4.36+ as well as inside the pinned Mathlib 4.36.0 workspace).
  Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

set_option autoImplicit false

namespace VoyagerEval

/-- Five-part cardinality cover decomposition for the frozen U4 deletion set `D`:
    `D_PP`, `U_A`, the gap complement `D_nonPP \ U_1^unres`, the endpoint rough
    pieces (`p ≤ L^{A_0}` or `p ≥ H^δ`), and the remaining open core `R`. -/
structure U4CardCover where
  card_D             : Nat
  card_D_PP          : Nat
  card_U_A           : Nat
  card_D_nonPP_gap   : Nat
  card_U_1_rough_end : Nat
  card_R             : Nat
  cover_bound        :
    card_D ≤ card_D_PP + card_U_A + card_D_nonPP_gap + card_U_1_rough_end + card_R

/-- Combinatorial reduction: bounding the four stamped components plus `R`
    immediately bounds `card_D`. -/
theorem u4_card_le_of_bounds
    (dec : U4CardCover)
    {B_PP B_UA B_gap B_end B_R : Nat}
    (h_PP  : dec.card_D_PP ≤ B_PP)
    (h_UA  : dec.card_U_A ≤ B_UA)
    (h_gap : dec.card_D_nonPP_gap ≤ B_gap)
    (h_end : dec.card_U_1_rough_end ≤ B_end)
    (h_R   : dec.card_R ≤ B_R) :
    dec.card_D ≤ B_PP + B_UA + B_gap + B_end + B_R := by
  have hcov := dec.cover_bound
  omega

/-- Constant-multiple reduction to frozen target scale `T`. -/
theorem u4_from_R
    (dec : U4CardCover)
    {T c_PP c_UA c_gap c_end c_R : Nat}
    (h_PP  : dec.card_D_PP ≤ c_PP * T)
    (h_UA  : dec.card_U_A ≤ c_UA * T)
    (h_gap : dec.card_D_nonPP_gap ≤ c_gap * T)
    (h_end : dec.card_U_1_rough_end ≤ c_end * T)
    (h_R   : dec.card_R ≤ c_R * T) :
    dec.card_D ≤ (c_PP + c_UA + c_gap + c_end + c_R) * T := by
  have h := u4_card_le_of_bounds dec h_PP h_UA h_gap h_end h_R
  have hdist :
      c_PP * T + c_UA * T + c_gap * T + c_end * T + c_R * T =
        (c_PP + c_UA + c_gap + c_end + c_R) * T := by
    simp only [Nat.add_mul]
  omega

/-- Elementary primality predicate (zero external imports). -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Obstruction OBS-02 (principal-character blindness on near-square semiprimes):
    for any modulus `q ≥ 1` and any prime `p₂ > q`, `Nat.gcd p₂ q = 1`,
    so `Nat.gcd (p₁ * p₂) q = 1 ↔ Nat.gcd p₁ q = 1` (hence every principal
    Dirichlet character satisfies `χ_{0,q}(p₁ p₂) = χ_{0,q}(p₁)` identically). -/
theorem principal_coprime_indistinguishable {q p₁ p₂ : Nat}
    (hq : 1 ≤ q) (hp₂ : IsPrimeNat p₂) (hgt : q < p₂) :
    Nat.gcd (p₁ * p₂) q = 1 ↔ Nat.gcd p₁ q = 1 := by
  have hgcd₂ : Nat.gcd p₂ q = 1 := by
    have hdvd_p₂ : Nat.gcd p₂ q ∣ p₂ := Nat.gcd_dvd_left p₂ q
    have hdvd_q  : Nat.gcd p₂ q ∣ q  := Nat.gcd_dvd_right p₂ q
    cases hp₂.2 (Nat.gcd p₂ q) hdvd_p₂ with
    | inl h1 => exact h1
    | inr hp =>
      rw [hp] at hdvd_q
      have hle : p₂ ≤ q := Nat.le_of_dvd (by omega) hdvd_q
      omega
  have hcop₂ : Nat.Coprime p₂ q := hgcd₂
  constructor
  · intro h
    exact Nat.Coprime.coprime_dvd_left (Nat.dvd_mul_right p₁ p₂) h
  · intro h
    exact Nat.Coprime.mul_left h hcop₂

/-- Obstruction OBS-03 (`L^2` character-energy diagonal ceiling):
    whenever `2 * K ≤ B_sq`, the diagonal bound `2 * K * Q` cannot exceed the
    pointwise U4 ceiling `Q * B_sq`. -/
theorem l2_diagonal_le_ceiling {K Q B_sq : Nat} (h : 2 * K ≤ B_sq) :
    2 * K * Q ≤ Q * B_sq := by
  calc 2 * K * Q = Q * (2 * K) := Nat.mul_comm (2 * K) Q
    _ ≤ Q * B_sq := Nat.mul_le_mul_left Q h

#print axioms u4_card_le_of_bounds
#print axioms u4_from_R
#print axioms principal_coprime_indistinguishable
#print axioms l2_diagonal_le_ceiling

end VoyagerEval
