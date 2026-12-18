import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open Finset
namespace OddRow
lemma solve {m a : ℕ} (hm : 0 < m) (ha : a.Coprime m) (b c : ℕ) :
    ∃ x < m, a*x+b ≡ c [MOD m] := by
  let : NeZero m := ⟨hm.ne'⟩
  let z : ZMod m := (a : ZMod m)⁻¹ * (c-b)
  refine ⟨z.val, z.val_lt, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
  unfold z
  rw [← mul_assoc,ZMod.coe_mul_inv_eq_one _ ha,one_mul,sub_add_cancel]

lemma initial {B Q : ℕ} (hb : Odd B) (hq : Odd Q) (hc : B.Coprime Q) :
    ∃ d e : ℕ, 0 < d ∧ d < 2*Q ∧
      ∀ a b : ℕ, (Odd a ∧ Odd b ∧ Q*b=B*a+2) ↔
        ∃ j, a=d+2*Q*j ∧ b=e+2*B*j := by
  have hp : 0 < Q := hq.pos
  have hcop : B.Coprime (2*Q) := (Nat.coprime_two_right.mpr hb).mul_right hc
  obtain ⟨d,hd,he⟩ := solve (by positivity : 0 < 2*Q) hcop 2 Q
  have hmod : (B*d+2)%(2*Q) = Q := Eq.trans he (Nat.mod_eq_of_lt (by omega : Q < 2*Q))
  let e := 2*((B*d+2)/(2*Q))+1
  have eq : Q*e = B*d+2 := by
    have hh := Nat.mod_add_div (B*d+2) (2*Q)
    rw [hmod] at hh
    unfold e
    linarith
  have hoe : Odd e := ⟨_,rfl⟩
  have hod : Odd d := by
    have hu := hq.mul hoe
    rw [eq] at hu
    rw [Nat.odd_add, Nat.odd_mul] at hu
    simp at hu
    tauto
  refine ⟨d,e,hod.pos,hd,fun a b => ⟨?_,?_⟩⟩
  · rintro ⟨_,⟨l,hl⟩,h⟩
    have ha : B*a+2 ≡ Q [MOD 2*Q] := by
      rw [← h,hl,show Q*(2*l+1) = Q+2*Q*l by ring]
      simp [Nat.ModEq]
    have hm : a ≡ d [MOD 2*Q] := Nat.ModEq.cancel_left_of_coprime hcop.symm
      (Nat.ModEq.add_right_cancel' 2 (ha.trans he.symm))
    have hh := Nat.mod_add_div a (2*Q)
    rw [show a % (2*Q)=d from Eq.trans hm (Nat.mod_eq_of_lt hd)] at hh
    refine ⟨a/(2*Q),hh.symm,?_⟩
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [h,mul_add Q e,eq]
    linarith [congrArg (fun x : ℕ => B*x) hh]
  · rintro ⟨j,rfl,rfl⟩
    exact ⟨hod.add_even (even_two.mul_right _ |>.mul_right _),
      hoe.add_even (even_two.mul_right _ |>.mul_right _), by linarith⟩

lemma split {B Q d e : ℕ} (hb : Odd B) (hd : Odd d) (he : Odd e)
    (h : Q*e=B*d+2) : d.Coprime (2*Q) ∧ e.Coprime (2*B) ∧ d.Coprime e := by
  have hc : (B*d).Coprime (Q*e) := by
    rw [h,Nat.coprime_self_add_right]
    exact Nat.coprime_two_right.mpr (hb.mul hd)
  have ha := Nat.Coprime.of_dvd_left (dvd_mul_left d B) hc
  have hu := Nat.Coprime.of_dvd_left (dvd_mul_left e Q) hc.symm
  exact ⟨(Nat.coprime_two_right.mpr hd).mul_right (Nat.Coprime.of_dvd_right (dvd_mul_right Q e) ha),
    (Nat.coprime_two_right.mpr he).mul_right (Nat.Coprime.of_dvd_right (dvd_mul_right B d) hu),
    Nat.Coprime.of_dvd_right (dvd_mul_left e Q) ha⟩

lemma residue {a b r i j : ℕ} (hc : r.Coprime b) (hi : r^2 ∣ a+b*i) :
    r^2 ∣ a+b*j ↔ j ≡ i [MOD r^2] := by
  rw [← Nat.modEq_zero_iff_dvd] at hi ⊢
  exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime (hc.pow_left 2)
    (Nat.ModEq.add_left_cancel' a (h.trans hi.symm)),
    fun h => ((h.mul_left b).add_left a).trans hi⟩

lemma joint {B Q d e : ℕ} (hb : Odd B)
    (h : ∀ j, Odd (d+2*Q*j) ∧ Odd (e+2*B*j) ∧ Q*(e+2*B*j)=B*(d+2*Q*j)+2)
    (r t : ℕ) (hr : 0 < r) (ht : 0 < t) :
    let P := fun j => r^2 ∣ d+2*Q*j ∧ t^2 ∣ e+2*B*j
    ((∃ j, P j) ↔ r.Coprime (2*Q) ∧ t.Coprime (2*B) ∧ r.Coprime t) ∧
    (∀ i, P i → ∀ j, (P j ↔ Nat.ModEq (r^2*t^2) j i)) := by
  intro P
  have nec (i) (hi : P i) : r.Coprime (2*Q) ∧ t.Coprime (2*B) ∧ r.Coprime t := by
    have hd := dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) hi.1
    have he := dvd_trans (dvd_pow_self t (by decide : 2 ≠ 0)) hi.2
    obtain ⟨h1,h2,h3⟩ := split hb (h i).1 (h i).2.1 (h i).2.2
    exact And.intro (Nat.Coprime.of_dvd_left hd h1)
      (And.intro (Nat.Coprime.of_dvd_left he h2) (Nat.Coprime.of_dvd hd he h3))
  constructor
  · refine ⟨fun ⟨i,hi⟩ => nec i hi, ?_⟩
    rintro ⟨h1,h2,h3⟩
    obtain ⟨i,_,hi⟩ := solve (by positivity : 0 < r^2) (h1.pow_left 2).symm d 0
    obtain ⟨j,_,hj⟩ := solve (by positivity : 0 < t^2) (h2.pow_left 2).symm e 0
    obtain ⟨l,hl,hl'⟩ := Nat.chineseRemainder ((h3.pow_left 2).pow_right 2) i j
    rw [add_comm] at hi hj
    exact ⟨l,(residue h1 (Nat.modEq_zero_iff_dvd.mp hi)).mpr hl,
      (residue h2 (Nat.modEq_zero_iff_dvd.mp hj)).mpr hl'⟩
  intro i hi j
  obtain ⟨h1,h2,h3⟩ := nec i hi
  unfold P
  rw [residue h1 hi.1, residue h2 hi.2]
  exact Nat.modEq_and_modEq_iff_modEq_mul ((h3.pow_left 2).pow_right 2)

open ArithmeticFunction
noncomputable section
def mu (n : ℕ) : ℝ := moebius n
def cut (R n : ℕ) := ∑ r ∈ Icc 1 R, if r^2 ∣ n then mu r else 0

lemma lc {a b n : ℕ} (hn : 0 < n) (ha : a^2 ∣ n) (hb : b^2 ∣ n) :
    (a.lcm b)^2 ∣ n := by
  have h1 := Nat.pos_of_dvd_of_pos ha hn
  have h2 := Nat.pos_of_dvd_of_pos hb hn
  have a0 : a ≠ 0 := by rintro rfl; simp at h1
  have b0 : b ≠ 0 := by rintro rfl; simp at h2
  rw [← Nat.factorization_le_iff_dvd h1.ne' hn.ne', Nat.factorization_pow] at ha
  rw [← Nat.factorization_le_iff_dvd h2.ne' hn.ne', Nat.factorization_pow] at hb
  rw [← Nat.factorization_le_iff_dvd (by positivity) hn.ne', Nat.factorization_pow,
    Nat.factorization_lcm a0 b0]
  intro p
  have h := ha p
  have h' := hb p
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.sup_apply] at *
  omega

lemma complete (n H : ℕ) (hn : 0 < n) (hh : Nat.sqrt n ≤ H) : cut H n = mu n ^ 2 := by
  let S := (Icc 1 H).filter fun r => r^2 ∣ n
  have mem (r : ℕ) : r ∈ S ↔ r^2 ∣ n := by
    refine ⟨fun h => (mem_filter.mp h).2,fun hr => mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,hr⟩⟩
    · by_contra! he
      have : r=0 := by omega
      simp [this,hn.ne'] at hr
    · exact (Nat.le_sqrt'.mpr (Nat.le_of_dvd hn hr)).trans hh
  have hs : S.Nonempty := ⟨1,(mem 1).mpr (by simp)⟩
  let m := S.max' hs
  have hm := (mem m).mp (max'_mem S hs)
  have mp : 0 < m := (mem_Icc.mp (mem_filter.mp (max'_mem S hs)).1).1
  have eq : S = m.divisors := by
    ext r
    rw [mem,Nat.mem_divisors]
    refine ⟨fun h => ⟨?_,mp.ne'⟩,fun h => dvd_trans (pow_dvd_pow_of_dvd h.1 _) hm⟩
    have hi : r.lcm m ≤ m := le_max' S _ ((mem _).mpr (lc hn h hm))
    have he := Nat.dvd_lcm_right r m
    have hp : 0 < r.lcm m := by
      have := Nat.pos_of_dvd_of_pos (lc hn h hm) hn
      by_contra! h0
      simp [Nat.eq_zero_of_le_zero h0] at this
    exact (show r.lcm m = m from le_antisymm hi (Nat.le_of_dvd hp he)) ▸ Nat.dvd_lcm_left r m
  have hf : Squarefree n ↔ m = 1 := by
    constructor
    · intro h
      exact Nat.isUnit_iff.mp (h m (by rwa [← sq]))
    · intro h r hr
      have h1 := (mem r).mpr (by rwa [sq])
      rw [eq,h] at h1
      exact Nat.isUnit_iff.mpr (Nat.eq_one_of_dvd_one (Nat.mem_divisors.mp h1).1)
  unfold cut
  rw [← sum_filter,show (Icc 1 H).filter (fun r => r^2 ∣ n) = m.divisors from eq]
  have he := congrArg (fun f : ArithmeticFunction ℤ => f m) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply,ArithmeticFunction.one_apply] at he
  unfold mu
  rw [← Int.cast_sum,he]
  by_cases h : Squarefree n
  · rw [hf.mp h, if_pos rfl, ← Int.cast_pow, moebius_sq_eq_one_of_squarefree h]
  · simp [mt hf.mpr h,moebius_eq_zero_of_not_squarefree h]

lemma count {u N D : ℕ} (hd : 0 < D) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ i, P i → ∀ j, P j → Nat.ModEq D j i) :
    (((Ico u (u+N)).filter P).card:ℝ) ≤ N/(D:ℝ)+1 := by
  let S := (Ico u (u+N)).filter P
  by_cases he : S.Nonempty
  · let i := S.min' he
    have hi : i ∈ S := min'_mem _ _
    have hq (j : ℕ) (hj : j ∈ S) : i + D*((j-i)/D) = j := by
      have hl := min'_le S j hj
      have hw := (Nat.modEq_iff_dvd' (show i ≤ j from hl)).mp
        (h i (mem_filter.mp hi).2 j (mem_filter.mp hj).2).symm
      rw [Nat.mul_div_cancel' hw,Nat.add_sub_of_le hl]
    have hc : S.card ≤ (range (N/D+1)).card := by
      apply card_le_card_of_injOn (fun j => (j-i)/D)
      · intro j hj
        have hu := (mem_Ico.mp (mem_filter.mp hi).1).1
        have hv := (mem_Ico.mp (mem_filter.mp hj).1).2
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
      intro j hj k hk hk'
      exact (hq j hj).symm.trans ((congrArg (fun x => i+D*x) hk').trans (hq k hk))
    rw [card_range] at hc
    apply (Nat.cast_le.mpr hc : (S.card:ℝ) ≤ ↑(N/D+1)).trans
    rw [Nat.cast_add,Nat.cast_one]
    gcongr
    rw [le_div_iff₀ (by positivity : (0:ℝ)<D)]
    exact_mod_cast Nat.div_mul_le_self N D
  · change (S.card:ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
    positivity

lemma tail (R H : ℕ) (hr : 0 < R) (hh : R ≤ H) :
    (∑ i ∈ Ioc R H, 1/(i:ℝ)^2) ≤ 1/(R:ℝ)-1/(H:ℝ) := by
  induction H, hh using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hi : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    have eq : Ioc R (k+1) = insert (k+1) (Ioc R k) := by
      ext x; simp; omega
    rw [eq,sum_insert (by simp),Nat.cast_add,Nat.cast_one]
    have hc : 1/((k:ℝ)+1)^2 ≤ 1/(k:ℝ)-1/((k:ℝ)+1) := by
      field_simp
      linarith
    linarith

lemma amu (r : ℕ) : |mu r| ≤ 1 := by
  unfold mu
  exact_mod_cast (abs_moebius_le_one (n := r))

lemma err (R H n : ℕ) (hn : 0 < n) (hh : Nat.sqrt n ≤ H) :
    |mu n ^ 2 - cut R n| ≤ ∑ r ∈ Ioc R H, if r^2 ∣ n then (1:ℝ) else 0 := by
  rcases le_total H R with hr|hr
  · rw [complete n R hn (hh.trans hr),sub_self,abs_zero]
    exact sum_nonneg fun _ _ => by split <;> simp
  rw [← complete n H hn hh]
  have he : Icc 1 H = Ioc R H ∪ Icc 1 R := by ext; simp; omega
  unfold cut
  rw [he,sum_union (by apply disjoint_left.mpr; intro i h1 h2; simp at *; omega),add_sub_cancel_right]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  split
  · exact amu _
  · simp

lemma row (a b u N R : ℕ) (ha : 0 < a) (hr : 0 < R)
    (hc : ∀ j, (a+b*j).Coprime b) :
    ∑ j ∈ Ico u (u+N), |mu (a+b*j)^2 - cut R (a+b*j)| ≤
      (N:ℝ)/R + Real.sqrt (a+b*(u+N-1) : ℕ) := by
  let H := Nat.sqrt (a+b*(u+N-1))
  have hh : (H:ℝ) ≤ Real.sqrt (a+b*(u+N-1) : ℕ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (Nat.le_sqrt'.mp (le_refl H))
  let J := Ico u (u+N)
  let f := fun (j r : ℕ) => if r^2 ∣ a+b*j then (1:ℝ) else 0
  apply le_trans (b := ∑ j ∈ J, ∑ r ∈ Ioc R H, f j r)
  · apply sum_le_sum
    intro j hj
    apply err _ _ _ (by positivity)
    exact Nat.sqrt_le_sqrt (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by have := (mem_Ico.mp hj).2; omega)) _)
  rw [sum_comm]
  apply le_trans (b := ∑ r ∈ Ioc R H, ((N:ℝ)*(1/(r:ℝ)^2)+1))
  · apply sum_le_sum
    intro r h
    have hp : 0 < r := hr.trans (mem_Ioc.mp h).1
    unfold f
    rw [← sum_filter, sum_const,nsmul_eq_mul,mul_one, ← mul_div_assoc, mul_one, ← Nat.cast_pow]
    apply count (by positivity)
    intro i hi j hj
    exact (residue (Nat.Coprime.of_dvd_left
      (dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) hi) (hc i)) hi).mp hj
  rw [sum_add_distrib, ← mul_sum, sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc]
  apply add_le_add _ ((Nat.cast_le.mpr (Nat.sub_le H R)).trans hh)
  rw [div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total R H with h|h
  · exact (tail R H hr h).trans (sub_le_self _ (by positivity))
  · rw [Ioc_eq_empty_of_le h,sum_empty]
    positivity

lemma sign (n : ℕ) : mu n = (-1:ℝ)^n.primeFactorsList.length * mu n^2 := by
  unfold mu
  by_cases h : Squarefree n
  · rw [← Int.cast_pow, moebius_sq_eq_one_of_squarefree h, moebius_apply_of_squarefree h,
      cardFactors_apply]
    simp
  simp [moebius_eq_zero_of_not_squarefree h]

lemma point (a b R : ℕ) :
    |mu a * mu b - (-1:ℝ)^(a.primeFactorsList.length+b.primeFactorsList.length)*cut R a*cut (R^2) b| ≤
    |mu a^2-cut R a| + R*|mu b^2-cut (R^2) b| := by
  have hc : |cut R a| ≤ R := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b := ∑ _i ∈ Icc 1 R, (1:ℝ))
    · apply sum_le_sum
      intro i _
      split
      · exact amu _
      · simp
    simp [Nat.card_Icc]
  have he : mu a * mu b = (-1:ℝ)^(a.primeFactorsList.length+b.primeFactorsList.length)*(mu a^2*mu b^2) := by
    calc
      _ = _ := congrArg₂ (· * ·) (sign a) (sign b)
      _ = _ := by rw [pow_add]; ring
  rw [he, mul_assoc _ (cut R a), ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      show mu a^2*mu b^2-cut R a*cut (R^2) b =
        (mu a^2-cut R a)*mu b^2 + cut R a*(mu b^2-cut (R^2) b) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_pow]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (amu b)))
    (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
end
end OddRow

theorem Conjectures.TwinPrimes.OddAffineAsymmetricSquareTail : (
by
  classical
  exact
    let mu := fun n : ℕ => (ArithmeticFunction.moebius n : ℝ)
    let om := fun n : ℕ => n.primeFactorsList.length
    let s := fun u n : ℕ => ∑ r ∈ Finset.Icc 1 u, if r^2 ∣ n then mu r else 0
    ∀ B Q : ℕ, Odd B → Odd Q → B.Coprime Q →
    ∃ d₀ e₀ : ℕ, 0 < d₀ ∧ d₀ < 2*Q ∧
    let d := fun j : ℕ => d₀ + 2*Q*j
    let e := fun j : ℕ => e₀ + 2*B*j
    (∀ a b : ℕ, (Odd a ∧ Odd b ∧ Q*b = B*a+2) ↔ ∃ j, a = d j ∧ b = e j) ∧
    (∀ r t : ℕ, 0 < r → 0 < t →
      let P := fun j => r^2 ∣ d j ∧ t^2 ∣ e j
      ((∃ j, P j) ↔ r.Coprime (2*Q) ∧ t.Coprime (2*B) ∧ r.Coprime t) ∧
      (∀ i, P i → ∀ j, (P j ↔ Nat.ModEq (r^2*t^2) j i))) ∧
    ∀ (u N R : ℕ) (v : ℕ → ℂ), 0 < N → 0 < R →
    let J := Finset.Ico u (u+N)
    (∀ j ∈ J, ‖v j‖ ≤ 1) →
    ‖∑ j ∈ J, v j * ((mu (d j)*mu (e j) - (-1:ℝ)^(om (d j)+om (e j))*s R (d j)*s (R^2) (e j) : ℝ) : ℂ)‖ ≤
    2*(N:ℝ)/R + Real.sqrt (d (u+N-1)) + R*Real.sqrt (e (u+N-1))
) := by
  intro mu om s B Q hb hq hc
  obtain ⟨d₀,e₀,hd,hl,he⟩ := OddRow.initial hb hq hc
  refine ⟨d₀,e₀,hd,hl,?_⟩
  intro d e
  have h (j : ℕ) := (he (d j) (e j)).mpr ⟨j,rfl,rfl⟩
  refine ⟨he, OddRow.joint hb h, ?_⟩
  intro u N R v _ hr J hv
  have hcop (j : ℕ) := OddRow.split hb (h j).1 (h j).2.1 (h j).2.2
  have h1 := OddRow.row d₀ (2*Q) u N R hd hr (fun j => (hcop j).1)
  have hp : 0 < e₀ := by simpa [e] using (h 0).2.1.pos
  have h2 := OddRow.row e₀ (2*B) u N (R^2) hp (by positivity) (fun j => (hcop j).2.1)
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ j ∈ J, (|mu (d j)^2-s R (d j)| + R*|mu (e j)^2-s (R^2) (e j)|))
  · apply sum_le_sum
    intro j hj
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hv j hj)).trans (OddRow.point _ _ _)
  rw [sum_add_distrib, ← mul_sum]
  apply (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg R))).trans
  rw [Nat.cast_pow]
  unfold d e
  exact le_of_eq (by field_simp; ring)

