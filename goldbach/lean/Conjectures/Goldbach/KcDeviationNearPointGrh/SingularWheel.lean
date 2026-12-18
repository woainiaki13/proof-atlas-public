import Mathlib
import Conjectures.Goldbach.CentralSieveUpper

/-!
Adapted from the Goldbach proof repository module
Conjectures.Goldbach.KcDeviationComparisonEquivalence.SingularWheel,
commit cbc50640996a5a6369f6559695539366ca8a0263.
The retained part establishes the wheel count, pointwise singular-series error,
and second moments on an arbitrary natural-number interval.
The unrelated periodic averages are omitted.
-/

namespace KcNearPointWheel

open scoped BigOperators
open Finset Filter

noncomputable section

def w (p : ℕ) : ℝ := if Nat.Prime p then Real.log (p : ℝ) else 0

def twin (p : ℕ) : ℝ := if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

def C2 : ℝ := ∏' p : ℕ, twin p

def S (n : ℕ) : ℝ :=
  2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

def V (z : ℕ) : ℕ := primorial z

def betaV (z t : ℕ) : ℝ :=
  if Nat.Coprime t (V z) then (V z : ℝ) / ((V z).totient : ℝ) else 0

def goldbachUnitSet (q τ : ℕ) [NeZero q] : Finset (ZMod q) :=
  Finset.univ.filter (fun c : ZMod q => Nat.Coprime c.val q ∧ Nat.Coprime ((τ : ZMod q) - c).val q)

def goldbachCoprimeCount (n d : ℕ) : ℕ :=
  Nat.card {c : ZMod d // IsUnit c ∧ IsUnit ((n : ZMod d) - c)}

def SV (z n : ℕ) : ℝ :=
  (V z : ℝ) / ((V z).totient : ℝ) ^ 2 * (goldbachCoprimeCount n (V z) : ℝ)

def Sq (q n : ℕ) : ℝ :=
  (q : ℝ) / ((q.totient : ℝ) ^ 2) * (goldbachCoprimeCount n q : ℝ)

def sigmaZ (z n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors.filter (fun p => z < p), (1 : ℝ) / (p : ℝ)

theorem zmod_isUnit_iff_coprime_val {d : ℕ} [NeZero d] (c : ZMod d) :
    IsUnit c ↔ Nat.Coprime c.val d := by
  rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]

theorem mem_goldbachUnitSet {q τ : ℕ} [NeZero q] (c : ZMod q) :
    c ∈ goldbachUnitSet q τ ↔ IsUnit c ∧ IsUnit ((τ : ZMod q) - c) := by
  unfold goldbachUnitSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, zmod_isUnit_iff_coprime_val]

theorem goldbachCoprimeCount_eq_card {n d : ℕ} [NeZero d] :
    goldbachCoprimeCount n d = (goldbachUnitSet d n).card := by
  unfold goldbachCoprimeCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_goldbachUnitSet]

theorem w_nonneg (p : ℕ) : 0 ≤ w p := by
  unfold w
  split_ifs with hp
  · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
  · exact le_rfl

theorem w_le_log {p : ℕ} {X : ℝ} (hp : (p : ℝ) ≤ X) (hX : 1 ≤ X) : w p ≤ Real.log X := by
  unfold w
  split_ifs with hpr
  · exact Real.log_le_log (by exact_mod_cast hpr.pos) hp
  · exact Real.log_nonneg hX

theorem V_pos (z : ℕ) : 0 < V z := primorial_pos z

theorem V_ne_zero (z : ℕ) : V z ≠ 0 := primorial_ne_zero z

theorem V_squarefree (z : ℕ) : Squarefree (V z) := squarefree_primorial z

theorem V_totient_pos (z : ℕ) : 0 < (V z).totient := Nat.totient_pos.mpr (V_pos z)

theorem V_eq_prod_primesLE (z : ℕ) : V z = ∏ p ∈ z.primesLE, p := by
  unfold V primorial
  rw [Nat.primesLE_eq_filter_range]

theorem two_dvd_V {z : ℕ} (hz : 2 ≤ z) : 2 ∣ V z := by
  rw [V_eq_prod_primesLE]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primesLE.mpr ⟨hz, Nat.prime_two⟩)

theorem dvd_V_of_squarefree {q z : ℕ} (hq : Squarefree q) (hmax : ∀ p ∈ q.primeFactors, p ≤ z) :
    q ∣ V z := by
  rw [← Nat.prod_primeFactors_of_squarefree hq, V_eq_prod_primesLE]
  refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
  intro p hp
  exact Nat.mem_primesLE.mpr ⟨hmax p hp, Nat.prime_of_mem_primeFactors hp⟩

theorem betaV_nonneg (z t : ℕ) : 0 ≤ betaV z t := by
  unfold betaV
  split_ifs
  · positivity
  · exact le_rfl

theorem betaV_le_ratio (z t : ℕ) : betaV z t ≤ (V z : ℝ) / ((V z).totient : ℝ) := by
  unfold betaV
  split_ifs
  · exact le_rfl
  · positivity

theorem S_eq_two_C2_singular (n : ℕ) : S n = 2 * C2 * CentralSelberg.singular n := by
  unfold S CentralSelberg.singular
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
  have hne : (p : ℝ) - 2 ≠ 0 := by linarith
  field_simp [hne]
  ring

/-! ### Elementary harmonic and reciprocal-square bounds -/

theorem sum_inv_sq_Icc_le (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2)) ≤ 2 := by
  cases N with
  | zero => simp
  | succ m =>
    have hrec : ∀ n : ℕ, 1 ≤ n →
        (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 2)) ≤ 2 - 1 / (n : ℝ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ j ih =>
        cases j with
        | zero => norm_num
        | succ r =>
          have hI : Finset.Icc 1 (r + 2) = insert (r + 2) (Finset.Icc 1 (r + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : r + 2 ∉ Finset.Icc 1 (r + 1) := by simp
          rw [hI, Finset.sum_insert hnot]
          have hih := ih (by omega)
          have hstep : (1 : ℝ) / ((r + 2 : ℕ) : ℝ) ^ 2 ≤
              1 / ((r + 1 : ℕ) : ℝ) - 1 / ((r + 2 : ℕ) : ℝ) := by
            push_cast
            have h1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
            have h2 : (0 : ℝ) < (r : ℝ) + 2 := by positivity
            rw [div_sub_div _ _ h1.ne' h2.ne']
            rw [div_le_div_iff₀ (sq_pos_of_pos h2) (mul_pos h1 h2)]
            nlinarith
          linarith
    have h1 := hrec (m + 1) (by omega)
    have hpos : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) := by positivity
    linarith

theorem sum_inv_sub_one_sq_Ioc_le {z N : ℕ} (hz : 2 ≤ z) :
    (∑ k ∈ Finset.Ioc z N, (1 : ℝ) / (((k : ℝ) - 1) ^ 2)) ≤ 2 / (z : ℝ) := by
  by_cases hle : N ≤ z
  · have hemp : Finset.Ioc z N = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · have hlt : z < N := by omega
    have htel : ∀ M : ℕ, z ≤ M →
        (∑ k ∈ Finset.Ioc z M, (1 : ℝ) / (((k : ℝ) - 1) ^ 2)) ≤
          1 / ((z : ℝ) - 1) - 1 / ((M : ℝ) - 1) := by
      intro M hM
      induction M with
      | zero => omega
      | succ m ih =>
        by_cases hzm : z = m + 1
        · subst hzm
          simp
        · have hle' : z ≤ m := by omega
          have hI : Finset.Ioc z (m + 1) = insert (m + 1) (Finset.Ioc z m) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hnot : m + 1 ∉ Finset.Ioc z m := by simp
          rw [hI, Finset.sum_insert hnot]
          have hih := ih hle'
          have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (hz.trans hle')
          have ha : (0 : ℝ) < (m : ℝ) - 1 := by linarith
          have hb : (0 : ℝ) < (m : ℝ) := by linarith
          have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) - 1) ^ 2 ≤
              1 / ((m : ℝ) - 1) - 1 / (((m + 1 : ℕ) : ℝ) - 1) := by
            push_cast
            rw [show (m : ℝ) + 1 - 1 = (m : ℝ) by ring]
            rw [div_sub_div _ _ ha.ne' hb.ne']
            rw [div_le_div_iff₀ (sq_pos_of_pos hb) (mul_pos ha hb)]
            nlinarith
          linarith
    have h1 := htel N (le_of_lt hlt)
    have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_le_of_lt hz hlt)
    have hNpos : (0 : ℝ) < 1 / ((N : ℝ) - 1) := one_div_pos.mpr (by linarith)
    have hzR : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    have hcmp : 1 / ((z : ℝ) - 1) ≤ 2 / (z : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    linarith

/-! ### Twin-prime constant C2 and Euler tail estimate -/

theorem twin_pos (p : ℕ) : 0 < twin p := by
  unfold twin
  split_ifs with h
  · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hlt : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by norm_num)]
      linarith
    linarith
  · norm_num

theorem twin_le_one (p : ℕ) : twin p ≤ 1 := by
  unfold twin
  split_ifs with h
  · have hpos : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    linarith
  · exact le_rfl

theorem exp_neg_two_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have hpos : 0 < 1 + 2 * x := by linarith
  have hexp : Real.exp (-2 * x) = (Real.exp (2 * x))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [hexp]
  have h2 : (Real.exp (2 * x))⁻¹ ≤ (1 + 2 * x)⁻¹ := inv_anti₀ hpos h1
  have h3 : (1 + 2 * x)⁻¹ ≤ 1 - x := by
    rw [inv_le_comm₀ hpos (by linarith)]
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  exact h2.trans h3

theorem exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  have hexp : Real.exp x = (Real.exp (-x))⁻¹ := by rw [Real.exp_neg, inv_inv]
  rw [hexp]
  have h2 : (Real.exp (-x))⁻¹ ≤ (1 - x)⁻¹ := inv_anti₀ hpos h1
  have h3 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_comm₀ hpos (by linarith)]
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  exact h2.trans h3

theorem neg_log_twin_le (p : ℕ) :
    0 ≤ -Real.log (twin p) ∧
      -Real.log (twin p) ≤ if 3 ≤ p then 2 / ((p : ℝ) - 1) ^ 2 else 0 := by
  constructor
  · linarith [Real.log_nonpos (twin_pos p).le (twin_le_one p)]
  · unfold twin
    split_ifs with h1 h2
    · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2
      have hx0 : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) ^ 2 := by positivity
      have hx1 : (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by norm_num)]
        nlinarith
      have hexp := exp_neg_two_le_one_sub hx0 hx1
      have hlog := Real.log_le_log (Real.exp_pos _) hexp
      rw [Real.log_exp] at hlog
      have hmul : -2 * (1 / ((p : ℝ) - 1) ^ 2) = -(2 / ((p : ℝ) - 1) ^ 2) := by ring
      linarith
    · omega
    · simp; positivity
    · simp

theorem summable_log_twin : Summable (fun p : ℕ => Real.log (twin p)) := by
  have hdom : Summable (fun p : ℕ => if 3 ≤ p then (2 : ℝ) / ((p : ℝ) - 1) ^ 2 else 0) := by
    refine summable_of_sum_le (fun p => by split_ifs <;> positivity) (c := 2) ?_
    intro s
    let N := s.sup id + 3
    calc
      ∑ p ∈ s, (if 3 ≤ p then (2 : ℝ) / ((p : ℝ) - 1) ^ 2 else 0)
        ≤ ∑ p ∈ Finset.Ioc 2 N, (2 : ℝ) / ((p : ℝ) - 1) ^ 2 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro p hp
          obtain ⟨hps, hp3⟩ := Finset.mem_filter.mp hp
          have hle : p ≤ s.sup id := Finset.le_sup (f := id) hps
          exact Finset.mem_Ioc.mpr ⟨by omega, by dsimp [N]; omega⟩
      _ = 2 * ∑ p ∈ Finset.Ioc 2 N, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ 2 * (2 / (2 : ℝ)) := by
          gcongr
          exact sum_inv_sub_one_sq_Ioc_le (by norm_num)
      _ = 2 := by norm_num
  have hneg : Summable (fun p : ℕ => -Real.log (twin p)) :=
    Summable.of_nonneg_of_le (fun p => (neg_log_twin_le p).1) (fun p => (neg_log_twin_le p).2) hdom
  simpa using hneg.neg

theorem hasProd_twin : HasProd twin (Real.exp (∑' p : ℕ, Real.log (twin p))) := by
  have hsum : HasSum (fun p : ℕ => Real.log (twin p)) (∑' p : ℕ, Real.log (twin p)) :=
    summable_log_twin.hasSum
  rw [HasSum] at hsum
  rw [HasProd]
  have ht := (Real.continuous_exp.tendsto _).comp hsum
  refine ht.congr fun s => ?_
  simp only [Function.comp_apply, Real.exp_sum]
  exact Finset.prod_congr rfl fun p _ => Real.exp_log (twin_pos p)

theorem C2_eq_exp_tsum : C2 = Real.exp (∑' p : ℕ, Real.log (twin p)) :=
  hasProd_twin.tprod_eq

theorem C2_pos : 0 < C2 := by
  rw [C2_eq_exp_tsum]
  exact Real.exp_pos _

theorem C2_le_one : C2 ≤ 1 := by
  rw [C2_eq_exp_tsum]
  apply Real.exp_le_one_iff.mpr
  have hnonpos : ∀ p : ℕ, Real.log (twin p) ≤ 0 := fun p =>
    Real.log_nonpos (twin_pos p).le (twin_le_one p)
  exact tsum_nonpos hnonpos

theorem C2_tail_bound {z : ℕ} (hz : 2 ≤ z) :
    let Pz := ∏ p ∈ z.primesLE.filter (fun p => 2 < p), twin p
    1 ≤ Pz / C2 ∧ Pz / C2 ≤ Real.exp (4 / (z : ℝ)) := by
  intro Pz
  have hPz_eq : Pz = ∏ p ∈ Finset.range (z + 1), twin p := by
    dsimp [Pz]
    symm
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (z + 1)) (fun p => Nat.Prime p ∧ 2 < p)]
    have hrest : ∏ p ∈ (Finset.range (z + 1)).filter (fun p => ¬ (Nat.Prime p ∧ 2 < p)), twin p = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      unfold twin
      exact ite_eq_right (Finset.mem_filter.mp hp).2
    rw [hrest, mul_one]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primesLE, Nat.lt_succ_iff]
    tauto
  have hPz_exp : Pz = Real.exp (∑ p ∈ Finset.range (z + 1), Real.log (twin p)) := by
    rw [hPz_eq, Real.exp_sum]
    exact Finset.prod_congr rfl fun p _ => (Real.exp_log (twin_pos p)).symm
  have hsplit := summable_log_twin.sum_add_tsum_compl (s := Finset.range (z + 1))
  let Tset : Set ℕ := ((Finset.range (z + 1) : Set ℕ)ᶜ)
  have hratio : Pz / C2 = Real.exp (-(∑' p : Tset, Real.log (twin p.1))) := by
    rw [hPz_exp, C2_eq_exp_tsum, ← Real.exp_sub, ← hsplit]
    congr 1
    dsimp [Tset]
    ring
  rw [hratio]
  have hneg_sum : Summable (fun p : Tset => -Real.log (twin p.1)) :=
    (summable_log_twin.subtype _).neg
  have htail_nonneg : 0 ≤ -(∑' p : Tset, Real.log (twin p.1)) := by
    rw [← tsum_neg]
    exact tsum_nonneg fun p => (neg_log_twin_le p.1).1
  constructor
  · exact Real.one_le_exp htail_nonneg
  · apply Real.exp_le_exp.mpr
    rw [← tsum_neg]
    refine hneg_sum.tsum_le_of_sum_le ?_
    intro s
    let N := s.sup (fun x => x.1) + z + 1
    calc
      ∑ p ∈ s, -Real.log (twin p.1)
        ≤ ∑ p ∈ s, (2 : ℝ) / ((p.1 : ℝ) - 1) ^ 2 := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hgt : z < p.1 := by
            have hpnot : p.1 ∉ Finset.range (z + 1) := p.2
            simp only [Finset.mem_range, not_lt] at hpnot
            omega
          have h3 : 3 ≤ p.1 := by omega
          simpa [h3] using (neg_log_twin_le p.1).2
      _ = ∑ k ∈ s.image Subtype.val, (2 : ℝ) / ((k : ℝ) - 1) ^ 2 := by
          rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      _ ≤ ∑ k ∈ Finset.Ioc z N, (2 : ℝ) / ((k : ℝ) - 1) ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro k hk
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
          have hgt : z < p.1 := by
            have hpnot : p.1 ∉ Finset.range (z + 1) := p.2
            simp only [Finset.mem_range, not_lt] at hpnot
            omega
          have hle : p.1 ≤ s.sup (fun x => x.1) := Finset.le_sup (f := fun x => x.1) hp
          exact Finset.mem_Ioc.mpr ⟨hgt, by dsimp [N]; omega⟩
      _ = 2 * ∑ k ∈ Finset.Ioc z N, (1 : ℝ) / ((k : ℝ) - 1) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ 2 * (2 / (z : ℝ)) := by
          gcongr
          exact sum_inv_sub_one_sq_Ioc_le hz
      _ = 4 / (z : ℝ) := by ring

/-! ### CRT formula for SV and Lemma 63 comparison -/

theorem goldbachCoprimeCount_one (n : ℕ) : goldbachCoprimeCount n 1 = 1 := by
  rw [goldbachCoprimeCount_eq_card]
  have huniv : goldbachUnitSet 1 n = Finset.univ := by
    ext c
    simp only [mem_goldbachUnitSet, Finset.mem_univ, iff_true]
    exact ⟨Subsingleton.elim c 1 ▸ isUnit_one, Subsingleton.elim ((n : ZMod 1) - c) 1 ▸ isUnit_one⟩
  rw [huniv, Finset.card_univ, ZMod.card]

theorem goldbachCoprimeCount_mul (n a b : ℕ) (hab : Nat.Coprime a b) :
    goldbachCoprimeCount n (a * b) = goldbachCoprimeCount n a * goldbachCoprimeCount n b := by
  unfold goldbachCoprimeCount
  let e := ZMod.chineseRemainder hab
  have hequiv : {c : ZMod (a * b) // IsUnit c ∧ IsUnit ((n : ZMod (a * b)) - c)} ≃
      {c : ZMod a // IsUnit c ∧ IsUnit ((n : ZMod a) - c)} ×
      {c : ZMod b // IsUnit c ∧ IsUnit ((n : ZMod b) - c)} := by
    refine (Equiv.subtypeEquiv e.toEquiv ?_).trans Equiv.subtypeProdEquivProd
    intro c
    have h1 : IsUnit c ↔ IsUnit (e c).1 ∧ IsUnit (e c).2 := by
      rw [← Prod.isUnit_iff]
      exact ⟨fun h => h.map e, fun h => by simpa using h.map e.symm⟩
    have h2 : IsUnit ((n : ZMod (a * b)) - c) ↔
        IsUnit ((n : ZMod a) - (e c).1) ∧ IsUnit ((n : ZMod b) - (e c).2) := by
      have hmap : e ((n : ZMod (a * b)) - c) = ((n : ZMod a) - (e c).1, (n : ZMod b) - (e c).2) := by
        simp [Prod.sub_def]
      have hiff : IsUnit ((n : ZMod (a * b)) - c) ↔ IsUnit (e ((n : ZMod (a * b)) - c)) :=
        ⟨fun h => h.map e, fun h => by simpa using h.map e.symm⟩
      rw [hiff, hmap, Prod.isUnit_iff]
    tauto
  rw [Nat.card_congr hequiv, Nat.card_prod]

theorem goldbachCoprimeCount_prime (n p : ℕ) (hp : Nat.Prime p) :
    goldbachCoprimeCount n p = if p ∣ n then p - 1 else p - 2 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [goldbachCoprimeCount_eq_card]
  have hset : goldbachUnitSet p n = Finset.univ \ ({0, (n : ZMod p)} : Finset (ZMod p)) := by
    ext c
    simp only [mem_goldbachUnitSet, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, isUnit_iff_ne_zero, sub_ne_zero, not_or]
    exact and_congr_right fun _ => ne_comm
  rw [hset, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card]
  by_cases hd : p ∣ n
  · have hz : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hd
    simp [hd, hz]
  · have hne : (n : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff n p).not.mpr hd
    simp [hd, Ne.symm hne]

theorem goldbachCoprimeCount_prod_primes (n : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    goldbachCoprimeCount n (∏ p ∈ s, p) = ∏ p ∈ s, goldbachCoprimeCount n p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [goldbachCoprimeCount_one]
  | @insert p s hp ih =>
    have hpp := hs p (Finset.mem_insert_self p s)
    have hsp : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hpp (hsp q hq)).mpr (fun he => hp (he ▸ hq))
    rw [Finset.prod_insert hp, Finset.prod_insert hp,
      goldbachCoprimeCount_mul n p _ hcop, ih hsp]

theorem totient_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hpp := hs p (Finset.mem_insert_self p s)
    have hsp : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hpp (hsp q hq)).mpr (fun he => hp (he ▸ hq))
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.totient_mul hcop,
      Nat.totient_prime hpp, ih hsp]

theorem card_zmod_coprime_eq_totient (d : ℕ) [NeZero d] :
    (Finset.univ.filter (fun c : ZMod d => Nat.Coprime c.val d)).card = d.totient := by
  rw [← ZMod.card_units_eq_totient, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun (u : (ZMod d)ˣ) _ => (u : ZMod d)) ?_ ?_ ?_
  · intro u _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (zmod_isUnit_iff_coprime_val (u : ZMod d)).mp u.isUnit⟩
  · intro u1 _ u2 _ h
    exact Units.ext h
  · intro c hc
    have hu : IsUnit c := (zmod_isUnit_iff_coprime_val c).mpr (Finset.mem_filter.mp hc).2
    exact ⟨hu.unit, Finset.mem_univ _, rfl⟩

theorem goldbachCoprimeCount_le_totient (n d : ℕ) [NeZero d] :
    goldbachCoprimeCount n d ≤ d.totient := by
  rw [goldbachCoprimeCount_eq_card, ← card_zmod_coprime_eq_totient d]
  refine Finset.card_le_card fun c hc => ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2.1⟩

theorem SV_nonneg (z n : ℕ) : 0 ≤ SV z n := by
  unfold SV
  positivity

theorem SV_le_ratio (z n : ℕ) : SV z n ≤ (V z : ℝ) / ((V z).totient : ℝ) := by
  have : NeZero (V z) := ⟨V_ne_zero z⟩
  unfold SV
  have hle : (goldbachCoprimeCount n (V z) : ℝ) ≤ ((V z).totient : ℝ) := by
    exact_mod_cast goldbachCoprimeCount_le_totient n (V z)
  have hφ : (0 : ℝ) < ((V z).totient : ℝ) := by exact_mod_cast V_totient_pos z
  calc
    (V z : ℝ) / ((V z).totient : ℝ) ^ 2 * (goldbachCoprimeCount n (V z) : ℝ)
      ≤ (V z : ℝ) / ((V z).totient : ℝ) ^ 2 * ((V z).totient : ℝ) := by gcongr
    _ = (V z : ℝ) / ((V z).totient : ℝ) := by field_simp [hφ.ne']

theorem Sq_le_ratio (q n : ℕ) (hq : 0 < q) : Sq q n ≤ (q : ℝ) / (q.totient : ℝ) := by
  have : NeZero q := ⟨hq.ne'⟩
  unfold Sq
  have hle : (goldbachCoprimeCount n q : ℝ) ≤ (q.totient : ℝ) := by
    exact_mod_cast goldbachCoprimeCount_le_totient n q
  have hφ : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  calc
    (q : ℝ) / (q.totient : ℝ) ^ 2 * (goldbachCoprimeCount n q : ℝ)
      ≤ (q : ℝ) / (q.totient : ℝ) ^ 2 * (q.totient : ℝ) := by gcongr
    _ = (q : ℝ) / (q.totient : ℝ) := by field_simp [hφ.ne']

theorem SV_odd {z n : ℕ} (hz : 2 ≤ z) (hodd : ¬ Even n) : SV z n = 0 := by
  unfold SV
  rw [V_eq_prod_primesLE]
  have hprime : ∀ p ∈ z.primesLE, Nat.Prime p := fun p hp => Nat.prime_of_mem_primesLE hp
  rw [goldbachCoprimeCount_prod_primes n z.primesLE hprime]
  have h2mem : 2 ∈ z.primesLE := Nat.mem_primesLE.mpr ⟨hz, Nat.prime_two⟩
  have hndvd : ¬ 2 ∣ n := fun h => hodd (even_iff_two_dvd.mpr h)
  have hzero : goldbachCoprimeCount n 2 = 0 := by
    rw [goldbachCoprimeCount_prime n 2 Nat.prime_two, ite_eq_right hndvd]
  have hprod0 : ∏ p ∈ z.primesLE, goldbachCoprimeCount n p = 0 :=
    Finset.prod_eq_zero h2mem hzero
  simp [hprod0]

theorem SV_even_euler {z n : ℕ} (hz : 2 ≤ z) (heven : Even n) (hn : 0 < n) :
    SV z n =
      2 * (∏ p ∈ z.primesLE.filter (fun p => 2 < p), twin p) *
        (∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ z),
          ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  have hprime : ∀ p ∈ z.primesLE, Nat.Prime p := fun p hp => Nat.prime_of_mem_primesLE hp
  have h2mem : 2 ∈ z.primesLE := Nat.mem_primesLE.mpr ⟨hz, Nat.prime_two⟩
  have h2dvd : 2 ∣ n := even_iff_two_dvd.mp heven
  unfold SV
  rw [V_eq_prod_primesLE]
  rw [goldbachCoprimeCount_prod_primes n z.primesLE hprime, totient_prod_primes z.primesLE hprime]
  push_cast
  rw [← Finset.prod_pow, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  rw [← Finset.mul_prod_erase z.primesLE _ h2mem]
  have h2val : ((2 : ℕ) : ℝ) / ((2 - 1 : ℕ) : ℝ) ^ 2 * (goldbachCoprimeCount n 2 : ℝ) = 2 := by
    rw [goldbachCoprimeCount_prime n 2 Nat.prime_two, ite_eq_left h2dvd]
    norm_num
  rw [h2val]
  have herase : z.primesLE.erase 2 = z.primesLE.filter (fun p => 2 < p) := by
    ext p
    simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨hne, hle, hpr⟩
      have h2le := hpr.two_le
      exact ⟨⟨hle, hpr⟩, by omega⟩
    · rintro ⟨⟨hle, hpr⟩, hgt⟩
      exact ⟨by omega, hle, hpr⟩
  rw [herase]
  have hloc : ∏ p ∈ z.primesLE.filter (fun p => 2 < p),
      ((p : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2) * (goldbachCoprimeCount n p : ℝ)) =
      ∏ p ∈ z.primesLE.filter (fun p => 2 < p),
        (twin p * (if p ∣ n then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hpmem, hp2⟩ := Finset.mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primesLE hpmem
    rw [goldbachCoprimeCount_prime n p hpr]
    have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    have hcast1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpr.one_le, Nat.cast_one]
    have hcast2 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by
      rw [Nat.cast_sub hpr.two_le]; norm_num
    unfold twin
    have htw : (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) =
        1 - 1 / ((p : ℝ) - 1) ^ 2 := ite_eq_left ⟨hpr, hp2⟩
    rw [htw]
    by_cases hpn : p ∣ n
    · rw [ite_eq_left hpn, ite_eq_left hpn, hcast1]
      field_simp [h1, h2]
      ring
    · rw [ite_eq_right hpn, ite_eq_right hpn, hcast1, hcast2]
      field_simp [h1]
      ring
  rw [hloc, Finset.prod_mul_distrib, mul_assoc]
  congr 2
  rw [← Finset.prod_filter]
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨⟨hle, hpr⟩, hgt⟩, hdvd⟩
    exact ⟨⟨⟨hpr, hdvd, hn.ne'⟩, hgt⟩, hle⟩
  · rintro ⟨⟨⟨hpr, hdvd, _⟩, hgt⟩, hle⟩
    exact ⟨⟨⟨hle, hpr⟩, hgt⟩, hdvd⟩

theorem one_sub_prod_one_sub_le_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∏ i ∈ s, (1 - a i) ≤ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hx0 := ha0 x (Finset.mem_insert_self x s)
    have hx1 := ha1 x (Finset.mem_insert_self x s)
    have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, a i ≤ 1 := fun i hi => ha1 i (Finset.mem_insert_of_mem hi)
    have hih := ih hs0 hs1
    have hprod_nonneg : 0 ≤ ∏ i ∈ s, (1 - a i) :=
      Finset.prod_nonneg fun i hi => by linarith [hs1 i hi]
    have hprod_le_one : ∏ i ∈ s, (1 - a i) ≤ 1 := by
      calc
        ∏ i ∈ s, (1 - a i) ≤ ∏ _i ∈ s, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun i hi => by linarith [hs1 i hi]) (fun i hi => by linarith [hs0 i hi])
        _ = 1 := Finset.prod_const_one
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    nlinarith

theorem abs_SV_sub_S_le {z n : ℕ} (hz : 8 ≤ z) (heven : Even n) (hn : 0 < n) :
    |S n - SV z n| ≤ S n * (4 * sigmaZ z n + 8 / (z : ℝ)) ∧ SV z n ≤ 2 * S n := by
  have hz2 : 2 ≤ z := by omega
  have hSpos : 0 < S n := by
    rw [S_eq_two_C2_singular]
    have h1 := CentralSelberg.singular_one_le n
    linarith [C2_pos, mul_pos C2_pos (show (0 : ℝ) < CentralSelberg.singular n by linarith)]
  let Pz := ∏ p ∈ z.primesLE.filter (fun p => 2 < p), twin p
  let A := Pz / C2
  let tailPrimes := n.primeFactors.filter (fun p => z < p)
  let B := ∏ p ∈ tailPrimes, ((p : ℝ) - 2) / ((p : ℝ) - 1)
  have htail := C2_tail_bound hz2
  have hA1 : 1 ≤ A := htail.1
  have hzR : (8 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hx0 : 0 ≤ 4 / (z : ℝ) := by positivity
  have hx1 : 4 / (z : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hA_le : A ≤ 1 + 8 / (z : ℝ) := by
    have h1 : A ≤ 1 + 2 * (4 / (z : ℝ)) := htail.2.trans (exp_le_one_add_two_mul hx0 hx1)
    have h2 : 2 * (4 / (z : ℝ)) = 8 / (z : ℝ) := by ring
    linarith
  have hA2 : A ≤ 2 := by
    have : 8 / (z : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hzR
    linarith
  have hSV_eq : SV z n = S n * (A * B) := by
    have hsplit : n.primeFactors.filter (fun p => 2 < p) =
        (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ z) ∪ tailPrimes := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, tailPrimes]
      constructor
      · intro hp
        by_cases hle : p ≤ z
        · exact Or.inl ⟨hp, hle⟩
        · exact Or.inr ⟨hp.1, by omega⟩
      · rintro (⟨hp, _⟩ | ⟨hmem, hgt⟩)
        · exact hp
        · exact ⟨hmem, by omega⟩
    have hdisj : Disjoint ((n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ z)) tailPrimes := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      omega
    have hSsplit : S n =
        2 * C2 * (∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ z),
            ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          (∏ p ∈ tailPrimes, ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
      unfold S
      conv_lhs => rw [hsplit, Finset.prod_union hdisj]
      ring
    have hcancel : (∏ p ∈ tailPrimes, ((p : ℝ) - 1) / ((p : ℝ) - 2)) * B = 1 := by
      dsimp [B]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun p hp => ?_
      have hgt : z < p := (Finset.mem_filter.mp hp).2
      have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
      have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp [h1, h2]
    rw [SV_even_euler hz2 heven hn, hSsplit]
    dsimp [A, Pz]
    have hC2 := C2_pos.ne'
    calc
      2 * (∏ p ∈ z.primesLE.filter (fun p => 2 < p), twin p) *
          ∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ z),
            ((p : ℝ) - 1) / ((p : ℝ) - 2)
        = (2 * C2 * ∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ z),
            ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
            ((∏ p ∈ z.primesLE.filter (fun p => 2 < p), twin p) / C2) * 1 := by
          field_simp [hC2]
      _ = (2 * C2 * ∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ z),
            ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
            ((∏ p ∈ z.primesLE.filter (fun p => 2 < p), twin p) / C2) *
            ((∏ p ∈ tailPrimes, ((p : ℝ) - 1) / ((p : ℝ) - 2)) * B) := by
          rw [hcancel]
      _ = _ := by ring
  have hB_eq : B = ∏ p ∈ tailPrimes, (1 - 1 / ((p : ℝ) - 1)) := by
    dsimp [B]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hgt : z < p := (Finset.mem_filter.mp hp).2
    have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [h1]
    ring
  have hB0 : 0 ≤ B := by
    rw [hB_eq]
    refine Finset.prod_nonneg fun p hp => ?_
    have hgt : z < p := (Finset.mem_filter.mp hp).2
    have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
    have hle : 1 / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have hB1 : B ≤ 1 := by
    rw [hB_eq]
    calc
      ∏ p ∈ tailPrimes, (1 - 1 / ((p : ℝ) - 1))
        ≤ ∏ _p ∈ tailPrimes, (1 : ℝ) := by
          refine Finset.prod_le_prod₀ ?_ ?_
          · intro p hp
            have hgt : z < p := (Finset.mem_filter.mp hp).2
            have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
            have hle : 1 / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            linarith
          · intro p hp
            have hgt : z < p := (Finset.mem_filter.mp hp).2
            have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
            have hpos : 0 ≤ 1 / ((p : ℝ) - 1) := by exact one_div_nonneg.mpr (by linarith)
            linarith
      _ = 1 := Finset.prod_const_one
  have h1mB : 1 - B ≤ 2 * sigmaZ z n := by
    rw [hB_eq]
    calc
      1 - ∏ p ∈ tailPrimes, (1 - 1 / ((p : ℝ) - 1))
        ≤ ∑ p ∈ tailPrimes, 1 / ((p : ℝ) - 1) := by
          refine one_sub_prod_one_sub_le_sum tailPrimes (fun p => 1 / ((p : ℝ) - 1)) ?_ ?_
          · intro p hp
            have hgt : z < p := (Finset.mem_filter.mp hp).2
            have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
            exact one_div_nonneg.mpr (by linarith)
          · intro p hp
            have hgt : z < p := (Finset.mem_filter.mp hp).2
            have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
            exact (div_le_one (by linarith)).mpr (by linarith)
      _ ≤ ∑ p ∈ tailPrimes, 2 * (1 / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hgt : z < p := (Finset.mem_filter.mp hp).2
          have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2 ≤ p by omega)
          rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
      _ = 2 * sigmaZ z n := by rw [← Finset.mul_sum]; rfl
  constructor
  · rw [hSV_eq, show S n - S n * (A * B) = S n * (1 - A * B) by ring,
      abs_mul, abs_of_pos hSpos]
    refine mul_le_mul_of_nonneg_left ?_ hSpos.le
    rw [show 1 - A * B = A * (1 - B) - (A - 1) by ring]
    calc
      |A * (1 - B) - (A - 1)| ≤ |A * (1 - B)| + |A - 1| := abs_sub _ _
      _ = A * (1 - B) + (A - 1) := by
          rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith)),
              abs_of_nonneg (by linarith)]
      _ ≤ 2 * (2 * sigmaZ z n) + 8 / (z : ℝ) := by
          have hmul : A * (1 - B) ≤ 2 * (2 * sigmaZ z n) :=
            mul_le_mul hA2 h1mB (by linarith) (by norm_num)
          linarith
      _ = 4 * sigmaZ z n + 8 / (z : ℝ) := by ring
  · rw [hSV_eq]
    have hAB : A * B ≤ 2 := by nlinarith
    nlinarith

/-! ### Prime Euler product growth bound via CentralSelberg.weighted_harmonic -/

theorem sum_inv_primes_le_one_add_log (u : ℕ) :
    (∑ p ∈ u.primesLE, (1 : ℝ) / (p : ℝ)) ≤ 1 + Real.log (max 1 u : ℕ) := by
  cases u with
  | zero => simp
  | succ m =>
    have hsub : (m + 1).primesLE ⊆ Finset.Icc 1 (m + 1) := by
      intro p hp
      obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
      exact Finset.mem_Icc.mpr ⟨hpr.one_le, hle⟩
    calc
      ∑ p ∈ (m + 1).primesLE, (1 : ℝ) / (p : ℝ)
        ≤ ∑ k ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / (k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = (harmonic (m + 1) : ℝ) := by
          rw [harmonic_eq_sum_Icc]
          push_cast
          refine Finset.sum_congr rfl fun k _ => by rw [one_div]
      _ ≤ 1 + Real.log ((m + 1 : ℕ) : ℝ) := harmonic_le_one_add_log (m + 1)
      _ = 1 + Real.log ((max 1 (m + 1) : ℕ) : ℝ) := by
          rw [max_eq_right (Nat.succ_pos m)]

theorem prod_one_add_const_div_prime_le {c δ : ℝ} (hc : 0 ≤ c) (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    {B : ℕ} (hB : 2 ≤ B) :
    (∏ p ∈ B.primesLE, (1 + c / (p : ℝ))) ≤
      Real.exp (c + 2 * c / δ) * (B : ℝ) ^ (c * δ) := by
  have hBR : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hBpos : (0 : ℝ) < (B : ℝ) := by linarith
  have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by linarith)
  let u : ℕ := max 1 ⌊(B : ℝ) ^ δ⌋₊
  have hu1 : 1 ≤ u := le_max_left _ _
  have hu_le : (u : ℝ) ≤ (B : ℝ) ^ δ := by
    have hpow1 : (1 : ℝ) ≤ (B : ℝ) ^ δ := Real.one_le_rpow (by linarith) hδ0.le
    dsimp [u]
    rcases le_total 1 ⌊(B : ℝ) ^ δ⌋₊ with h | h
    · rw [max_eq_right h]
      exact Nat.floor_le (by positivity)
    · rw [max_eq_left h]
      simpa using hpow1
  have hsum_small : (∑ p ∈ B.primesLE.filter (fun p => p ≤ u), (1 : ℝ) / (p : ℝ)) ≤
      1 + δ * Real.log (B : ℝ) := by
    have hsub : B.primesLE.filter (fun p => p ≤ u) ⊆ u.primesLE := by
      intro p hp
      obtain ⟨hpm, hpu⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨hpu, Nat.prime_of_mem_primesLE hpm⟩
    calc
      ∑ p ∈ B.primesLE.filter (fun p => p ≤ u), (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ u.primesLE, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 1 + Real.log ((max 1 u : ℕ) : ℝ) := sum_inv_primes_le_one_add_log u
      _ = 1 + Real.log (u : ℝ) := by rw [max_eq_right hu1]
      _ ≤ 1 + Real.log ((B : ℝ) ^ δ) := by
          have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu1
          gcongr
      _ = 1 + δ * Real.log (B : ℝ) := by rw [Real.log_rpow hBpos]
  have hsum_large : (∑ p ∈ B.primesLE.filter (fun p => ¬ p ≤ u), (1 : ℝ) / (p : ℝ)) ≤ 2 / δ := by
    have hstep : ∑ p ∈ B.primesLE.filter (fun p => ¬ p ≤ u), (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ B.primesLE.filter (fun p => ¬ p ≤ u),
          (1 / (δ * Real.log (B : ℝ))) * (Real.log (p : ℝ) / (p : ℝ)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hpm, hgt⟩ := Finset.mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primesLE hpm
      have hpu : (B : ℝ) ^ δ < (p : ℝ) := by
        have hfl : ⌊(B : ℝ) ^ δ⌋₊ < p := by
          have : ⌊(B : ℝ) ^ δ⌋₊ ≤ u := le_max_right _ _
          omega
        exact (Nat.lt_floor_add_one ((B : ℝ) ^ δ)).trans_le (by exact_mod_cast hfl)
      have hlp : δ * Real.log (B : ℝ) ≤ Real.log (p : ℝ) := by
        rw [← Real.log_rpow hBpos]
        exact Real.log_le_log (Real.rpow_pos_of_pos hBpos δ) hpu.le
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hdpos : 0 < δ * Real.log (B : ℝ) := mul_pos hδ0 hlogB
      calc
        (1 : ℝ) / (p : ℝ) = (1 / (δ * Real.log (B : ℝ))) * ((δ * Real.log (B : ℝ)) / (p : ℝ)) := by
          field_simp [hdpos.ne', hppos.ne']
        _ ≤ (1 / (δ * Real.log (B : ℝ))) * (Real.log (p : ℝ) / (p : ℝ)) := by
          gcongr
    have hsub_sum : (∑ p ∈ B.primesLE.filter (fun p => ¬ p ≤ u), Real.log (p : ℝ) / (p : ℝ)) ≤
        ∑ p ∈ B.primesLE, Real.log (p : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ => by
        have hpr := Nat.prime_of_mem_primesLE hp
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) (by positivity)
    calc
      ∑ p ∈ B.primesLE.filter (fun p => ¬ p ≤ u), (1 : ℝ) / (p : ℝ)
        ≤ (1 / (δ * Real.log (B : ℝ))) *
            ∑ p ∈ B.primesLE.filter (fun p => ¬ p ≤ u), Real.log (p : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]; exact hstep
      _ ≤ (1 / (δ * Real.log (B : ℝ))) * ∑ p ∈ B.primesLE, Real.log (p : ℝ) / (p : ℝ) :=
          mul_le_mul_of_nonneg_left hsub_sum (by positivity)
      _ ≤ (1 / (δ * Real.log (B : ℝ))) * (2 * Real.log (B : ℝ)) :=
          mul_le_mul_of_nonneg_left (CentralSelberg.weighted_harmonic B (by omega)) (by positivity)
      _ = 2 / δ := by field_simp [hδ0.ne', hlogB.ne']
  have hsum_all : (∑ p ∈ B.primesLE, (1 : ℝ) / (p : ℝ)) ≤ 1 + 2 / δ + δ * Real.log (B : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not B.primesLE (fun p => p ≤ u)]
    linarith
  calc
    ∏ p ∈ B.primesLE, (1 + c / (p : ℝ))
      ≤ ∏ p ∈ B.primesLE, Real.exp (c / (p : ℝ)) := by
        refine Finset.prod_le_prod₀ (fun p _ => by positivity) (fun p _ => ?_)
        linarith [Real.add_one_le_exp (c / (p : ℝ))]
    _ = Real.exp (∑ p ∈ B.primesLE, c / (p : ℝ)) := (Real.exp_sum _ _).symm
    _ = Real.exp (c * ∑ p ∈ B.primesLE, (1 : ℝ) / (p : ℝ)) := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
    _ ≤ Real.exp (c * (1 + 2 / δ + δ * Real.log (B : ℝ))) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left hsum_all hc
    _ = Real.exp (c + 2 * c / δ) * Real.exp (c * δ * Real.log (B : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ = Real.exp (c + 2 * c / δ) * (B : ℝ) ^ (c * δ) := by
        congr 1
        rw [Real.rpow_def_of_pos hBpos, mul_comm]

theorem wheel_ratio_le {z : ℕ} (hz : 2 ≤ z) :
    (V z : ℝ) / ((V z).totient : ℝ) ≤ Real.exp 162 * (z : ℝ) ^ (1 / 20 : ℝ) := by
  have hprime : ∀ p ∈ z.primesLE, Nat.Prime p := fun p hp => Nat.prime_of_mem_primesLE hp
  have heq : (V z : ℝ) / ((V z).totient : ℝ) =
      ∏ p ∈ z.primesLE, (p : ℝ) / ((p : ℝ) - 1) := by
    rw [V_eq_prod_primesLE, totient_prod_primes z.primesLE hprime]
    push_cast
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (hprime p hp).one_le, Nat.cast_one]
  rw [heq]
  calc
    ∏ p ∈ z.primesLE, (p : ℝ) / ((p : ℝ) - 1)
      ≤ ∏ p ∈ z.primesLE, (1 + 2 / (p : ℝ)) := by
        refine Finset.prod_le_prod₀ ?_ ?_
        · intro p hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hprime p hp).two_le
          exact div_nonneg (by linarith) (by linarith)
        · intro p hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hprime p hp).two_le
          have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          have h2 : (0 : ℝ) < (p : ℝ) := by linarith
          rw [show 1 + 2 / (p : ℝ) = ((p : ℝ) + 2) / (p : ℝ) by field_simp [h2.ne']]
          rw [div_le_div_iff₀ h1 h2]
          nlinarith
    _ ≤ Real.exp (2 + 2 * 2 / (1 / 40 : ℝ)) * (z : ℝ) ^ ((2 : ℝ) * (1 / 40 : ℝ)) :=
        prod_one_add_const_div_prime_le (by norm_num) (by norm_num) (by norm_num) hz
    _ = Real.exp 162 * (z : ℝ) ^ (1 / 20 : ℝ) := by norm_num

/-! ### Second moment of singular series and Lemma 76 -/

theorem singular_sq_le_sum_divisors {n : ℕ} (hn : 0 < n) :
    (CentralSelberg.singular n) ^ 2 ≤
      ∑ e ∈ n.divisors.filter Squarefree, (9 : ℝ) ^ e.primeFactors.card / (e : ℝ) := by
  have hn0 : n ≠ 0 := hn.ne'
  have hstep : (CentralSelberg.singular n) ^ 2 ≤
      ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), (1 + 9 / (p : ℝ)) := by
    unfold CentralSelberg.singular
    rw [← Finset.prod_pow]
    refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    rw [show (1 : ℝ) + 1 / ((p : ℝ) - 2) = ((p : ℝ) - 1) / ((p : ℝ) - 2) by
      field_simp [hp2.ne']; ring]
    rw [show (1 : ℝ) + 9 / (p : ℝ) = ((p : ℝ) + 9) / (p : ℝ) by field_simp [hp0.ne']]
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hp2) hp0]
    nlinarith
  have hexpand : ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), (1 + (9 : ℝ) / (p : ℝ)) =
      ∑ t ∈ (n.primeFactors.filter (fun p => 2 < p)).powerset,
        ∏ p ∈ t, (9 : ℝ) / (p : ℝ) := Finset.prod_one_add _
  refine hstep.trans ?_
  rw [hexpand]
  let Sodd := n.primeFactors.filter (fun p => 2 < p)
  have hprime (t : Finset ℕ) (ht : t ∈ Sodd.powerset) : ∀ p ∈ t, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_powerset.mp ht hp)).1
  have hfac (t : Finset ℕ) (ht : t ∈ Sodd.powerset) : (∏ p ∈ t, p).primeFactors = t :=
    Nat.primeFactors_prod (hprime t ht)
  have hinj : Set.InjOn (fun t : Finset ℕ => ∏ p ∈ t, p) (Sodd.powerset : Set (Finset ℕ)) := by
    intro t1 ht1 t2 ht2 h
    exact (hfac t1 ht1).symm.trans ((congrArg Nat.primeFactors h).trans (hfac t2 ht2))
  have hsub : Sodd.powerset.image (fun t => ∏ p ∈ t, p) ⊆ n.divisors.filter Squarefree := by
    intro e he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
    have ht_sub : t ⊆ n.primeFactors := (Finset.mem_powerset.mp ht).trans (Finset.filter_subset _ _)
    have hdvd : (∏ p ∈ t, p) ∣ n :=
      (Finset.prod_dvd_prod_of_subset _ _ _ ht_sub).trans (Nat.prod_primeFactors_dvd n)
    have hsq : Squarefree (∏ p ∈ t, p) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hpr hpp
      have hmem : p ∈ (∏ q ∈ t, q).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpr, (dvd_mul_left p p).trans hpp,
          (Finset.prod_pos fun q hq => (hprime t ht q hq).pos).ne'⟩
      rw [hfac t ht] at hmem
      have hsplit : p * ∏ q ∈ t.erase p, q = ∏ q ∈ t, q := Finset.mul_prod_erase t (fun q => q) hmem
      rw [← hsplit] at hpp
      have hdvd_rest : p ∣ ∏ q ∈ t.erase p, q :=
        (Nat.mul_dvd_mul_iff_left hpr.pos).mp (by simpa [mul_comm] using hpp)
      have hcop : Nat.Coprime p (∏ q ∈ t.erase p, q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        obtain ⟨hne, hqt⟩ := Finset.mem_erase.mp hq
        exact (Nat.coprime_primes hpr (hprime t ht q hqt)).mpr (Ne.symm hne)
      have h1 : p ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hdvd_rest
      exact hpr.ne_one (Nat.dvd_one.mp h1)
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn0⟩, hsq⟩
  calc
    ∑ t ∈ Sodd.powerset, ∏ p ∈ t, (9 : ℝ) / (p : ℝ)
      = ∑ t ∈ Sodd.powerset, (9 : ℝ) ^ (∏ p ∈ t, p).primeFactors.card / ((∏ p ∈ t, p : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [hfac t ht, Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
    _ = ∑ e ∈ Sodd.powerset.image (fun t => ∏ p ∈ t, p),
          (9 : ℝ) ^ e.primeFactors.card / (e : ℝ) :=
        (Finset.sum_image (f := fun e : ℕ => (9 : ℝ) ^ e.primeFactors.card / (e : ℝ)) hinj).symm
    _ ≤ ∑ e ∈ n.divisors.filter Squarefree, (9 : ℝ) ^ e.primeFactors.card / (e : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

theorem card_Icc_filter_dvd_le (A B e : ℕ) (he : 0 < e) :
    (((Finset.Icc A B).filter (fun n => e ∣ n)).card : ℝ) ≤
      ((Finset.Icc A B).card : ℝ) / (e : ℝ) + 1 := by
  by_cases hAB : B < A
  · have hemp : Finset.Icc A B = ∅ := Finset.Icc_eq_empty (by omega)
    simp [hemp]
  · have hI : Finset.Icc A B = Finset.Ico A (A + (B + 1 - A)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    have hcard : (Finset.Icc A B).card = B + 1 - A := by
      rw [Nat.card_Icc]
    have : NeZero e := ⟨he.ne'⟩
    have hfilt : (Finset.Icc A B).filter (fun n => e ∣ n) =
        (Finset.Ico A (A + (B + 1 - A))).filter (fun n : ℕ => (n : ZMod e) = 0) := by
      rw [hI]
      refine Finset.filter_congr fun n _ => ?_
      exact (ZMod.natCast_eq_zero_iff n e).symm
    have hdisc := OAI.Problem337.zmod_predicate_Ico_discrepancy e (fun x : ZMod e => x = 0)
      A (B + 1 - A)
    have h0card : (Finset.univ.filter (fun x : ZMod e => x = 0)).card = 1 := by
      have : Finset.univ.filter (fun x : ZMod e => x = 0) = {0} := by ext x; simp
      rw [this, Finset.card_singleton]
    rw [h0card, Nat.cast_one, mul_one] at hdisc
    rw [hfilt, hcard]
    linarith [(abs_le.mp hdisc).2]

theorem sum_sqfree_pow_div_sq_le (c : ℝ) (hc : 0 ≤ c) (N : ℕ) :
    (∑ e ∈ (Finset.Icc 1 N).filter Squarefree, c ^ e.primeFactors.card / ((e : ℝ) ^ 2)) ≤
      Real.exp (2 * c) := by
  let P := N.primesLE
  have hprime (t : Finset ℕ) (ht : t ∈ P.powerset) : ∀ p ∈ t, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primesLE (Finset.mem_powerset.mp ht hp)
  have hfac (t : Finset ℕ) (ht : t ∈ P.powerset) : (∏ p ∈ t, p).primeFactors = t :=
    Nat.primeFactors_prod (hprime t ht)
  have hinj : Set.InjOn (fun t : Finset ℕ => ∏ p ∈ t, p) (P.powerset : Set (Finset ℕ)) := by
    intro t1 ht1 t2 ht2 h
    exact (hfac t1 ht1).symm.trans ((congrArg Nat.primeFactors h).trans (hfac t2 ht2))
  have hsub : (Finset.Icc 1 N).filter Squarefree ⊆ P.powerset.image (fun t => ∏ p ∈ t, p) := by
    intro e he
    obtain ⟨heI, hsq⟩ := Finset.mem_filter.mp he
    obtain ⟨_, heN⟩ := Finset.mem_Icc.mp heI
    refine Finset.mem_image.mpr ⟨e.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hsq⟩
    refine Finset.mem_powerset.mpr fun p hp => ?_
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans heN, Nat.prime_of_mem_primeFactors hp⟩
  calc
    ∑ e ∈ (Finset.Icc 1 N).filter Squarefree, c ^ e.primeFactors.card / ((e : ℝ) ^ 2)
      ≤ ∑ e ∈ P.powerset.image (fun t => ∏ p ∈ t, p), c ^ e.primeFactors.card / ((e : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ t ∈ P.powerset, c ^ (∏ p ∈ t, p).primeFactors.card / (((∏ p ∈ t, p : ℕ) : ℝ) ^ 2) :=
        Finset.sum_image (f := fun e : ℕ => c ^ e.primeFactors.card / ((e : ℝ) ^ 2)) hinj
    _ = ∑ t ∈ P.powerset, ∏ p ∈ t, c / ((p : ℝ) ^ 2) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [hfac t ht, Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod, Finset.prod_pow]
    _ = ∏ p ∈ P, (1 + c / ((p : ℝ) ^ 2)) := (Finset.prod_one_add _).symm
    _ ≤ ∏ p ∈ P, Real.exp (c / ((p : ℝ) ^ 2)) := by
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun p _ => ?_)
        linarith [Real.add_one_le_exp (c / ((p : ℝ) ^ 2))]
    _ = Real.exp (c * ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2)) := by
        rw [← Real.exp_sum]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
    _ ≤ Real.exp (c * 2) := by
        apply Real.exp_le_exp.mpr
        refine mul_le_mul_of_nonneg_left ?_ hc
        have hPsub : P ⊆ Finset.Icc 1 N := fun p hp => by
          obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
          exact Finset.mem_Icc.mpr ⟨hpr.one_le, hle⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun _ _ _ => by positivity)).trans
          (sum_inv_sq_Icc_le N)
    _ = Real.exp (2 * c) := by ring_nf

theorem sum_sqfree_pow_div_le (c : ℝ) (hc : 0 ≤ c) (N : ℕ) :
    (∑ e ∈ (Finset.Icc 1 N).filter Squarefree, c ^ e.primeFactors.card / (e : ℝ)) ≤
      ∏ p ∈ N.primesLE, (1 + c / (p : ℝ)) := by
  let P := N.primesLE
  have hprime (t : Finset ℕ) (ht : t ∈ P.powerset) : ∀ p ∈ t, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primesLE (Finset.mem_powerset.mp ht hp)
  have hfac (t : Finset ℕ) (ht : t ∈ P.powerset) : (∏ p ∈ t, p).primeFactors = t :=
    Nat.primeFactors_prod (hprime t ht)
  have hinj : Set.InjOn (fun t : Finset ℕ => ∏ p ∈ t, p) (P.powerset : Set (Finset ℕ)) := by
    intro t1 ht1 t2 ht2 h
    exact (hfac t1 ht1).symm.trans ((congrArg Nat.primeFactors h).trans (hfac t2 ht2))
  have hsub : (Finset.Icc 1 N).filter Squarefree ⊆ P.powerset.image (fun t => ∏ p ∈ t, p) := by
    intro e he
    obtain ⟨heI, hsq⟩ := Finset.mem_filter.mp he
    obtain ⟨_, heN⟩ := Finset.mem_Icc.mp heI
    refine Finset.mem_image.mpr ⟨e.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hsq⟩
    refine Finset.mem_powerset.mpr fun p hp => ?_
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans heN, Nat.prime_of_mem_primeFactors hp⟩
  calc
    ∑ e ∈ (Finset.Icc 1 N).filter Squarefree, c ^ e.primeFactors.card / (e : ℝ)
      ≤ ∑ e ∈ P.powerset.image (fun t => ∏ p ∈ t, p), c ^ e.primeFactors.card / (e : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ t ∈ P.powerset, c ^ (∏ p ∈ t, p).primeFactors.card / ((∏ p ∈ t, p : ℕ) : ℝ) :=
        Finset.sum_image (f := fun e : ℕ => c ^ e.primeFactors.card / (e : ℝ)) hinj
    _ = ∑ t ∈ P.powerset, ∏ p ∈ t, c / (p : ℝ) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [hfac t ht, Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
    _ = ∏ p ∈ P, (1 + c / (p : ℝ)) := (Finset.prod_one_add _).symm

theorem sum_Icc_one_singular_sq_le (L : ℕ) :
    (∑ d ∈ Finset.Icc 1 L, (CentralSelberg.singular d) ^ 2) ≤ Real.exp 18 * (L : ℝ) := by
  calc
    ∑ d ∈ Finset.Icc 1 L, (CentralSelberg.singular d) ^ 2
      ≤ ∑ d ∈ Finset.Icc 1 L,
          ∑ e ∈ d.divisors.filter Squarefree, (9 : ℝ) ^ e.primeFactors.card / (e : ℝ) :=
        Finset.sum_le_sum fun d hd => singular_sq_le_sum_divisors (Finset.mem_Icc.mp hd).1
    _ = ∑ d ∈ Finset.Icc 1 L,
          ∑ e ∈ (Finset.Icc 1 L).filter Squarefree,
            if e ∣ d then (9 : ℝ) ^ e.primeFactors.card / (e : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        obtain ⟨hd1, hdL⟩ := Finset.mem_Icc.mp hd
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext e
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hed, _⟩, hsq⟩
          exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hed hd1, (Nat.le_of_dvd hd1 hed).trans hdL⟩, hsq⟩, hed⟩
        · rintro ⟨⟨⟨_, _⟩, hsq⟩, hed⟩
          exact ⟨⟨hed, by omega⟩, hsq⟩
    _ = ∑ e ∈ (Finset.Icc 1 L).filter Squarefree,
          ((9 : ℝ) ^ e.primeFactors.card / (e : ℝ)) *
            (((Finset.Icc 1 L).filter (fun d => e ∣ d)).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ e ∈ (Finset.Icc 1 L).filter Squarefree,
          ((9 : ℝ) ^ e.primeFactors.card / (e : ℝ)) * ((L : ℝ) / (e : ℝ)) := by
        refine Finset.sum_le_sum fun e he => ?_
        have hcnt : ((Finset.Icc 1 L).filter (fun d => e ∣ d)).card = L / e := by
          have hI : Finset.Icc 1 L = Finset.Ioc 0 L := by ext x; simp; omega
          rw [hI]
          exact Nat.Ioc_filter_dvd_card_eq_div L e
        have hle : (((Finset.Icc 1 L).filter (fun d => e ∣ d)).card : ℝ) ≤ (L : ℝ) / (e : ℝ) := by
          rw [hcnt]
          exact Nat.cast_div_le
        exact mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (L : ℝ) * ∑ e ∈ (Finset.Icc 1 L).filter Squarefree,
          (9 : ℝ) ^ e.primeFactors.card / ((e : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => by ring
    _ ≤ (L : ℝ) * Real.exp (2 * 9) := by
        gcongr
        exact sum_sqfree_pow_div_sq_le 9 (by norm_num) L
    _ = Real.exp 18 * (L : ℝ) := by ring_nf

theorem sum_Icc_singular_sq_le_general (A B : ℕ) (hA : 1 ≤ A) :
    (∑ n ∈ Finset.Icc A B, (CentralSelberg.singular n) ^ 2) ≤
      Real.exp 18 * ((Finset.Icc A B).card : ℝ) +
        ∏ p ∈ B.primesLE, (1 + (9 : ℝ) / (p : ℝ)) := by
  calc
    ∑ n ∈ Finset.Icc A B, (CentralSelberg.singular n) ^ 2
      ≤ ∑ n ∈ Finset.Icc A B,
          ∑ e ∈ n.divisors.filter Squarefree, (9 : ℝ) ^ e.primeFactors.card / (e : ℝ) :=
        Finset.sum_le_sum fun n hn => singular_sq_le_sum_divisors (hA.trans (Finset.mem_Icc.mp hn).1)
    _ = ∑ n ∈ Finset.Icc A B,
          ∑ e ∈ (Finset.Icc 1 B).filter Squarefree,
            if e ∣ n then (9 : ℝ) ^ e.primeFactors.card / (e : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun n hn => ?_
        obtain ⟨hnA, hnB⟩ := Finset.mem_Icc.mp hn
        have hn1 : 1 ≤ n := hA.trans hnA
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext e
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hen, _⟩, hsq⟩
          exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hen hn1, (Nat.le_of_dvd hn1 hen).trans hnB⟩, hsq⟩, hen⟩
        · rintro ⟨⟨⟨_, _⟩, hsq⟩, hen⟩
          exact ⟨⟨hen, by omega⟩, hsq⟩
    _ = ∑ e ∈ (Finset.Icc 1 B).filter Squarefree,
          ((9 : ℝ) ^ e.primeFactors.card / (e : ℝ)) *
            (((Finset.Icc A B).filter (fun n => e ∣ n)).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ e ∈ (Finset.Icc 1 B).filter Squarefree,
          ((9 : ℝ) ^ e.primeFactors.card / (e : ℝ)) *
            (((Finset.Icc A B).card : ℝ) / (e : ℝ) + 1) := by
        refine Finset.sum_le_sum fun e he => ?_
        have hepos : 0 < e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
        exact mul_le_mul_of_nonneg_left (card_Icc_filter_dvd_le A B e hepos) (by positivity)
    _ = ((Finset.Icc A B).card : ℝ) *
          (∑ e ∈ (Finset.Icc 1 B).filter Squarefree, (9 : ℝ) ^ e.primeFactors.card / ((e : ℝ) ^ 2)) +
          ∑ e ∈ (Finset.Icc 1 B).filter Squarefree, (9 : ℝ) ^ e.primeFactors.card / (e : ℝ) := by
        simp_rw [mul_add, mul_one]
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun e _ => by ring
    _ ≤ ((Finset.Icc A B).card : ℝ) * Real.exp (2 * 9) +
          ∏ p ∈ B.primesLE, (1 + (9 : ℝ) / (p : ℝ)) := by
        have h1 := sum_sqfree_pow_div_sq_le 9 (by norm_num) B
        have h2 := sum_sqfree_pow_div_le 9 (by norm_num) B
        have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (Finset.Icc A B).card)
        linarith
    _ = _ := by ring_nf

theorem sum_Icc_sigmaZ_sq_le {z A B : ℕ} (hz : 2 ≤ z) (hA : 1 ≤ A) :
    (∑ n ∈ Finset.Icc A B, (sigmaZ z n) ^ 2) ≤
      6 * ((Finset.Icc A B).card : ℝ) / ((z : ℝ) ^ 2) +
        (1 + Real.log ((max 1 B : ℕ) : ℝ)) ^ 2 + 2 / (z : ℝ) := by
  let Pz := B.primesLE.filter (fun p => z < p)
  have hsig (n : ℕ) (hn : n ∈ Finset.Icc A B) :
      sigmaZ z n = ∑ p ∈ Pz, if p ∣ n then (1 : ℝ) / (p : ℝ) else 0 := by
    obtain ⟨hnA, hnB⟩ := Finset.mem_Icc.mp hn
    have hn1 : 1 ≤ n := hA.trans hnA
    unfold sigmaZ
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Nat.mem_primesLE, Pz]
    constructor
    · rintro ⟨⟨hpr, hpn, _⟩, hgt⟩
      exact ⟨⟨⟨(Nat.le_of_dvd hn1 hpn).trans hnB, hpr⟩, hgt⟩, hpn⟩
    · rintro ⟨⟨⟨_, hpr⟩, hgt⟩, hpn⟩
      exact ⟨⟨hpr, hpn, by omega⟩, hgt⟩
  have hPsum_sq : (∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) ^ 2)) ≤ 2 / (z : ℝ) := by
    calc
      ∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) ^ 2)
        ≤ ∑ p ∈ Pz, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hgt : z < p := (Finset.mem_filter.mp hp).2
          have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
          rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith))]
          nlinarith
      _ ≤ ∑ k ∈ Finset.Ioc z B, (1 : ℝ) / (((k : ℝ) - 1) ^ 2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro p hp
          obtain ⟨hpm, hgt⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_Ioc.mpr ⟨hgt, (Nat.mem_primesLE.mp hpm).1⟩
      _ ≤ 2 / (z : ℝ) := sum_inv_sub_one_sq_Ioc_le hz
  have hPsum_cube : (∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) ^ 3)) ≤ 2 / ((z : ℝ) ^ 2) := by
    calc
      ∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) ^ 3)
        ≤ ∑ p ∈ Pz, (1 / (z : ℝ)) * ((1 : ℝ) / ((p : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hgt : z < p := (Finset.mem_filter.mp hp).2
          have hzR : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
          have hpR : (z : ℝ) < (p : ℝ) := by exact_mod_cast hgt
          have hppos : (0 : ℝ) < (p : ℝ) := hzR.trans hpR
          rw [one_div_mul_one_div, div_le_div_iff₀ (pow_pos hppos 3) (mul_pos hzR (sq_pos_of_pos hppos))]
          nlinarith [sq_pos_of_pos hppos]
      _ = (1 / (z : ℝ)) * ∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) ^ 2) := (Finset.mul_sum ..).symm
      _ ≤ (1 / (z : ℝ)) * (2 / (z : ℝ)) := by gcongr
      _ = 2 / ((z : ℝ) ^ 2) := by ring
  have hPsum_one : (∑ p ∈ Pz, (1 : ℝ) / (p : ℝ)) ≤ 1 + Real.log ((max 1 B : ℕ) : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => by positivity)).trans (sum_inv_primes_le_one_add_log B)
  have hexp : ∑ n ∈ Finset.Icc A B, (sigmaZ z n) ^ 2 =
      ∑ p ∈ Pz, ∑ q ∈ Pz,
        ((1 : ℝ) / ((p : ℝ) * (q : ℝ))) *
          (((Finset.Icc A B).filter (fun n => Nat.lcm p q ∣ n)).card : ℝ) := by
    calc
      ∑ n ∈ Finset.Icc A B, (sigmaZ z n) ^ 2
        = ∑ n ∈ Finset.Icc A B,
            ∑ p ∈ Pz, ∑ q ∈ Pz,
              if Nat.lcm p q ∣ n then (1 : ℝ) / ((p : ℝ) * (q : ℝ)) else 0 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [hsig n hn, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases hpn : p ∣ n <;> by_cases hqn : q ∣ n
          · have hlcm : Nat.lcm p q ∣ n := Nat.lcm_dvd hpn hqn
            rw [ite_eq_left hpn, ite_eq_left hqn, ite_eq_left hlcm]
            ring
          · have hnlcm : ¬ Nat.lcm p q ∣ n := fun h => hqn ((Nat.dvd_lcm_right p q).trans h)
            simp [hpn, hqn, hnlcm]
          · have hnlcm : ¬ Nat.lcm p q ∣ n := fun h => hpn ((Nat.dvd_lcm_left p q).trans h)
            simp [hpn, hqn, hnlcm]
          · have hnlcm : ¬ Nat.lcm p q ∣ n := fun h => hpn ((Nat.dvd_lcm_left p q).trans h)
            simp [hpn, hqn, hnlcm]
      _ = ∑ p ∈ Pz, ∑ n ∈ Finset.Icc A B, ∑ q ∈ Pz,
            if Nat.lcm p q ∣ n then (1 : ℝ) / ((p : ℝ) * (q : ℝ)) else 0 := Finset.sum_comm
      _ = ∑ p ∈ Pz, ∑ q ∈ Pz, ∑ n ∈ Finset.Icc A B,
            if Nat.lcm p q ∣ n then (1 : ℝ) / ((p : ℝ) * (q : ℝ)) else 0 := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hexp]
  let L := ((Finset.Icc A B).card : ℝ)
  have hsplit : ∑ p ∈ Pz, ∑ q ∈ Pz,
      ((1 : ℝ) / ((p : ℝ) * (q : ℝ))) *
        (((Finset.Icc A B).filter (fun n => Nat.lcm p q ∣ n)).card : ℝ) ≤
      ∑ p ∈ Pz, ∑ q ∈ Pz,
        ((1 : ℝ) / ((p : ℝ) * (q : ℝ))) * (L / (Nat.lcm p q : ℝ) + 1) := by
    refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
    have hp0 : 0 < p := (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).pos
    have hq0 : 0 < q := (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq).1).pos
    have hlcm0 : 0 < Nat.lcm p q := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hp0.ne' hq0.ne')
    exact mul_le_mul_of_nonneg_left (card_Icc_filter_dvd_le A B (Nat.lcm p q) hlcm0) (by positivity)
  refine hsplit.trans ?_
  have hdiag_off : ∑ p ∈ Pz, ∑ q ∈ Pz,
      ((1 : ℝ) / ((p : ℝ) * (q : ℝ))) * (L / (Nat.lcm p q : ℝ) + 1) ≤
      L * (∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) ^ 3)) +
        L * (∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) ^ 2)) ^ 2 +
        (∑ p ∈ Pz, (1 : ℝ) / (p : ℝ)) ^ 2 := by
    have h1 : ∀ p ∈ Pz, ∀ q ∈ Pz,
        ((1 : ℝ) / ((p : ℝ) * (q : ℝ))) * (L / (Nat.lcm p q : ℝ) + 1) ≤
        (if p = q then L * ((1 : ℝ) / ((p : ℝ) ^ 3)) else 0) +
          L * (((1 : ℝ) / ((p : ℝ) ^ 2)) * ((1 : ℝ) / ((q : ℝ) ^ 2))) +
          ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) := by
      intro p hp q hq
      by_cases hpq : p = q
      · subst hpq
        rw [ite_eq_left rfl, Nat.lcm_self]
        have hnonneg : 0 ≤ L * (((1 : ℝ) / ((p : ℝ) ^ 2)) * ((1 : ℝ) / ((p : ℝ) ^ 2))) := by
          positivity
        have heq : ((1 : ℝ) / ((p : ℝ) * (p : ℝ))) * (L / (p : ℝ) + 1) =
            L * ((1 : ℝ) / ((p : ℝ) ^ 3)) + ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (p : ℝ)) := by
          ring
        linarith
      · rw [ite_eq_right hpq, zero_add]
        have hprp := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
        have hprq := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq).1
        have hcop : Nat.Coprime p q := (Nat.coprime_primes hprp hprq).mpr hpq
        rw [hcop.lcm_eq_mul, Nat.cast_mul]
        have heq : ((1 : ℝ) / ((p : ℝ) * (q : ℝ))) * (L / ((p : ℝ) * (q : ℝ)) + 1) =
            L * (((1 : ℝ) / ((p : ℝ) ^ 2)) * ((1 : ℝ) / ((q : ℝ) ^ 2))) +
              ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) := by
          ring
        linarith
    calc
      ∑ p ∈ Pz, ∑ q ∈ Pz, ((1 : ℝ) / ((p : ℝ) * (q : ℝ))) * (L / (Nat.lcm p q : ℝ) + 1)
        ≤ ∑ p ∈ Pz, ∑ q ∈ Pz,
            ((if p = q then L * ((1 : ℝ) / ((p : ℝ) ^ 3)) else 0) +
              L * (((1 : ℝ) / ((p : ℝ) ^ 2)) * ((1 : ℝ) / ((q : ℝ) ^ 2))) +
              ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ))) :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => h1 p hp q hq
      _ = (∑ p ∈ Pz, ∑ q ∈ Pz, if p = q then L * ((1 : ℝ) / ((p : ℝ) ^ 3)) else 0) +
            (∑ p ∈ Pz, ∑ q ∈ Pz, L * (((1 : ℝ) / ((p : ℝ) ^ 2)) * ((1 : ℝ) / ((q : ℝ) ^ 2)))) +
            (∑ p ∈ Pz, ∑ q ∈ Pz, ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ))) := by
          simp only [Finset.sum_add_distrib]
      _ = L * (∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) ^ 3)) +
            L * (∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) ^ 2)) ^ 2 +
            (∑ p ∈ Pz, (1 : ℝ) / (p : ℝ)) ^ 2 := by
          have ha : ∑ p ∈ Pz, ∑ q ∈ Pz, (if p = q then L * ((1 : ℝ) / ((p : ℝ) ^ 3)) else 0) =
              L * ∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) ^ 3) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp => by simp [hp]
          have hb : ∑ p ∈ Pz, ∑ q ∈ Pz,
              L * (((1 : ℝ) / ((p : ℝ) ^ 2)) * ((1 : ℝ) / ((q : ℝ) ^ 2))) =
              L * (∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) ^ 2)) ^ 2 := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
          have hc : ∑ p ∈ Pz, ∑ q ∈ Pz, ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) =
              (∑ p ∈ Pz, (1 : ℝ) / (p : ℝ)) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum ..).symm
          rw [ha, hb, hc]
  refine hdiag_off.trans ?_
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  have hterm1 : L * ∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) ^ 3) ≤ L * (2 / ((z : ℝ) ^ 2)) :=
    mul_le_mul_of_nonneg_left hPsum_cube hL0
  have hterm2 : L * (∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) ^ 2)) ^ 2 ≤ L * (2 / (z : ℝ)) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hPsum_sq 2) hL0
  have hterm3 : (∑ p ∈ Pz, (1 : ℝ) / (p : ℝ)) ^ 2 ≤ (1 + Real.log ((max 1 B : ℕ) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hPsum_one 2
  have hposz : 0 ≤ 2 / (z : ℝ) := by positivity
  calc
    L * (∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) ^ 3)) +
        L * (∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) ^ 2)) ^ 2 +
        (∑ p ∈ Pz, (1 : ℝ) / (p : ℝ)) ^ 2
      ≤ L * (2 / ((z : ℝ) ^ 2)) + L * (2 / (z : ℝ)) ^ 2 +
          (1 + Real.log ((max 1 B : ℕ) : ℝ)) ^ 2 := by linarith
    _ = 6 * L / ((z : ℝ) ^ 2) + (1 + Real.log ((max 1 B : ℕ) : ℝ)) ^ 2 := by ring
    _ ≤ 6 * L / ((z : ℝ) ^ 2) + (1 + Real.log ((max 1 B : ℕ) : ℝ)) ^ 2 + 2 / (z : ℝ) := by linarith

end

end KcNearPointWheel
