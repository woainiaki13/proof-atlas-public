import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

open Filter
open scoped ENNReal

private noncomputable def rootCount (A : Set ℕ) (x : ℕ) := (A ∩ Set.Icc 1 x).ncard

private noncomputable def rootRatio (A : Set ℕ) (x : ℕ) : ℝ :=
  ((rootCount A x : ℝ) / (x : ℝ) ^ ((1 : ℝ) / 2)) *
    (Real.log (x : ℝ)) ^ ((1 : ℝ) / 2)

private theorem rootSquare (A : Set ℕ) (x : ℕ) (hx : 1 ≤ x) :
    rootRatio A x ^ 2 = ((rootCount A x : ℝ)^2 * Real.log (x : ℝ)) / x := by
  have h : (1:ℝ) ≤ x := by exact_mod_cast hx
  rw [rootRatio, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, mul_pow,div_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (Real.log_nonneg h),div_mul_eq_mul_div]

private theorem rootEventually (A : Set ℕ)
    (h : liminf (fun x => ENNReal.ofReal (rootRatio A x)) atTop ≠ 0) :
    ∃ m N : ℕ, 1 ≤ m ∧ ∀ j : ℕ, N ≤ j →
      2 ^ j ≤ m ^ 2 * j * (rootCount A (2 ^ j)) ^ 2 := by
  obtain ⟨y,hy,hyl⟩ := exists_between (lt_of_le_of_ne bot_le h.symm)
  have hyt : y ≠ ∞ := ne_top_of_lt hyl
  have hp : 0 < y.toReal := ENNReal.toReal_pos hy.ne' hyt
  obtain ⟨m,hm⟩ := exists_nat_gt ((y.toReal ^ 2)⁻¹)
  have hm0 : 0 < m := by exact_mod_cast (lt_trans (by positivity : 0 < (y.toReal ^ 2)⁻¹) hm)
  have hb : 1 ≤ (m:ℝ)^2 * y.toReal^2 := by
    have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm0
    have h2 : (y.toReal ^ 2)⁻¹ ≤ (m:ℝ)^2 := hm.le.trans (by nlinarith)
    exact (inv_le_iff_one_le_mul₀ (by positivity)).mp h2
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hyl)
  refine ⟨m,N,hm0,?_⟩
  intro j hj
  let n := rootCount A (2 ^ j)
  have aux := hN (2^j) (hj.trans Nat.lt_two_pow_self.le)
  have hlt : y.toReal < rootRatio A (2^j) := by
    rw [← ENNReal.ofReal_toReal hyt] at aux
    exact lt_of_not_ge (fun h => aux.not_ge (ENNReal.ofReal_le_ofReal h))
  have hsq : y.toReal ^ 2 ≤ rootRatio A (2^j) ^ 2 := by gcongr
  rw [rootSquare A _ (Nat.pow_pos (by decide)),Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hsq
  have hq := (le_div_iff₀ (by positivity)).mp hsq
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have cut : y.toReal^2 * (2:ℝ)^j ≤ (n:ℝ)^2 * ((j:ℝ)*1) := by
    apply hq.trans
    unfold n
    gcongr
  have res : (2:ℝ)^j ≤ (m:ℝ)^2 * j * (n:ℝ)^2 := by
    calc
      _ ≤ ((m:ℝ)^2 * y.toReal^2) * (2:ℝ)^j := le_mul_of_one_le_left (by positivity) hb
      _ = (m:ℝ)^2 * (y.toReal^2 * (2:ℝ)^j) := mul_assoc _ _ _
      _ ≤ (m:ℝ)^2 * ((n:ℝ)^2 * ((j:ℝ)*1)) := by gcongr
      _ = _ := by ring
  exact_mod_cast res

private theorem sepSum (L R : ℕ) (D : ℝ) (h : L ≤ R) (u w : ℕ → ℝ)
    (hs : ∀ j : ℕ, L ≤ j → j < R → 2 * w (j+1) = 2 * u (j+1) - u j)
    (hl : ∀ j : ℕ, L < j → j ≤ R → 1 ≤ D * u j) :
    (R:ℝ) + D * u R ≤ L + D * (2 * ∑ j ∈ Finset.Ioc L R, w j) + D * u L := by
  induction R, h using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hpre := ih (fun k hk hk' => hs k hk (by omega)) (fun k hk hk' => hl k hk (by omega))
    have hrec := congrArg (fun z => D * z) (hs j hj (Nat.lt_succ_self _))
    have hn := hl (j+1) (by omega) le_rfl
    have e : Finset.Ioc L (j+1) = insert (j+1) (Finset.Ioc L j) := by
      ext x
      simp only [Finset.mem_Ioc,Finset.mem_insert]
      omega
    rw [e,Finset.sum_insert (by simp), Nat.cast_succ]
    linarith only [hpre,hrec,hn]


theorem Conjectures.Erdos.E1191SeparatedLagMassTransfer : (by
  classical
  exact
    (let pairs := fun S : Finset ℕ => (S.product S).filter (fun z => z.1 < z.2)
     let lag := fun z : ℕ × ℕ => z.2 - z.1
     let mass := fun (S : Finset ℕ) (k n : ℕ) =>
       ∑ j ∈ Finset.Ioc (k * n) ((k + 1) * n),
         ((S.filter (fun x => 4 ^ (j - 1) < x ∧ x ≤ 4 ^ j)).card : ℝ) / (2 : ℝ) ^ j
     ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
       ∀ A B : Finset ℕ,
         A ⊆ Finset.Ioc (4 ^ (6 * n)) (4 ^ (7 * n)) →
         B ⊆ Finset.Ioc (4 ^ (8 * n)) (4 ^ (9 * n)) →
         Set.InjOn lag (pairs A : Set (ℕ × ℕ)) →
         Set.InjOn lag (pairs B : Set (ℕ × ℕ)) →
         Disjoint ((pairs A).image lag) ((pairs B).image lag) →
         mass A 6 n * mass B 8 n ≤ ε * (n : ℝ)) →
    (∀ A : Set ℕ, A.Infinite →
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      Filter.liminf (fun x : ℕ => ENNReal.ofReal
        ((((A ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ) ^ ((1 : ℝ) / 2)) *
          (Real.log (x : ℝ)) ^ ((1 : ℝ) / 2))) Filter.atTop = 0)) := by
  classical
  intro h A _ sid
  by_contra bad
  obtain ⟨m,M,hm,hM⟩ := rootEventually A bad
  let pairs (S : Finset ℕ) := (S.product S).filter (fun z => z.1 < z.2)
  let lag (z : ℕ × ℕ) := z.2-z.1
  let mass (S : Finset ℕ) (k n : ℕ) := ∑ j ∈ Finset.Ioc (k*n) ((k+1)*n),
    ((S.filter (fun x => 4^(j-1)<x ∧ x≤4^j)).card:ℝ)/(2:ℝ)^j
  have uniq {S T : Finset ℕ} (hs : ∀ x ∈ S, x ∈ A) (ht : ∀ x ∈ T, x ∈ A)
      {z w : ℕ × ℕ} (hz : z ∈ pairs S) (hw : w ∈ pairs T) (he : lag z = lag w) :
      z = w := by
    obtain ⟨za,zl⟩ := Finset.mem_filter.mp hz
    obtain ⟨wa,wl⟩ := Finset.mem_filter.mp hw
    obtain ⟨a,b⟩ := Finset.mem_product.mp za
    obtain ⟨c,d⟩ := Finset.mem_product.mp wa
    dsimp [lag] at he
    rcases sid _ (hs _ b) _ (ht _ c) _ (ht _ d) _ (hs _ a) (by omega) with hu|hu
    · exact Prod.ext hu.2.symm hu.1
    · omega
  have inj {S : Finset ℕ} (hs : ∀ x ∈ S, x ∈ A) :
      Set.InjOn lag (pairs S : Set (ℕ × ℕ)) := fun _ a _ b => uniq hs hs a b
  let C (j : ℕ) := (Finset.Icc 1 (4^j)).filter (fun x => x ∈ A)
  have ce (j : ℕ) : rootCount A (4^j) = (C j).card := by
    have e : A ∩ Set.Icc 1 (4^j) = ↑(C j) := by
      ext x
      simp only [C,Set.mem_inter_iff,Set.mem_Icc,Finset.mem_coe,Finset.mem_filter,Finset.mem_Icc]
      exact and_comm
    rw [rootCount,e,Set.ncard_coe_finset]
  have cap (j : ℕ) : (C j).card ≤ 2 * 2^j + 1 := by
    have sub : ((pairs (C j)).image lag) ⊆ Finset.Icc 1 (4^j) := by
      intro d hd
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hz
      have e := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp a).2).1).2
      dsimp [lag]
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have hi : Set.InjOn lag (pairs (C j) : Set (ℕ × ℕ)) :=
      inj (fun x hx => (Finset.mem_filter.mp hx).2)
    have hc : (pairs (C j)).card = (C j).card.choose 2 :=
      Finset.card_product_filter_lt (s := C j)
    have hb := Finset.card_le_card sub
    rw [Finset.card_image_of_injOn hi,hc,Nat.choose_two_right,Nat.card_Icc] at hb
    have h4 : 4^j = (2^j)^2 := by rw [← pow_mul, mul_comm, pow_mul, show (2:ℕ)^2 = 4 from rfl]
    rw [h4] at hb
    by_contra! hl
    have hh : (2*2^j+2)*(2*2^j+1) ≤ (C j).card*((C j).card-1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have aux : (C j).card*((C j).card-1) ≤ 2*(2^j)^2+1 := by omega
    have hd : ∀ z : ℕ, 2*z^2+1 < (2*z+2)*(2*z+1) := by intro z; nlinarith
    exact (hd _).not_ge (hh.trans aux)
  let u (j : ℕ) := ((C j).card : ℝ) / 2^j
  have hcap (j : ℕ) : u j ≤ 3 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hh : (C j).card ≤ 3*2^j := by
      have := cap j
      have hp : 0 < 2^j := Nat.pow_pos (by decide)
      omega
    exact_mod_cast hh
  have hm0 : 0 < (m:ℝ) := by positivity
  obtain ⟨N,hN⟩ := h (1 / (2 * (24 * (m:ℝ))^2)) (by positivity)
  let t := N+M+48*m
  let n := t^2
  have ht : 48*m ≤ t := by unfold t; omega
  have ht0 : 1 ≤ t := by omega
  have htn : t ≤ n := Nat.le_self_pow (by decide) _
  have hnm : M ≤ n := by unfold t at htn; omega
  let B (k : ℕ) := (Finset.Ioc (4^(k*n)) (4^((k+1)*n))).filter (fun x => x ∈ A)
  have bs (k : ℕ) : B k ⊆ Finset.Ioc (4^(k*n)) (4^((k+1)*n)) := Finset.filter_subset _ _
  have ba (k : ℕ) : ∀ x ∈ B k, x ∈ A := fun _ hx => (Finset.mem_filter.mp hx).2
  have dis : Disjoint ((pairs (B 6)).image lag) ((pairs (B 8)).image lag) := by
    apply Finset.disjoint_left.mpr
    intro d a b
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp a
    obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp b
    have e := uniq (ba 8) (ba 6) hw hz eq
    subst w
    have hi := (Finset.mem_Ioc.mp (bs 6 (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1)).2
    have lo := (Finset.mem_Ioc.mp (bs 8 (Finset.mem_product.mp (Finset.mem_filter.mp hw).1).1)).1
    exact lo.not_ge (hi.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have ht' : 0 < (t:ℝ) := by positivity
  have lower (k : ℕ) (hk : k = 6 ∨ k = 8) :
      (t:ℝ) ≤ 24 * m * mass (B k) k n := by
    let w (j : ℕ) := (((B k).filter (fun x => 4^(j-1)<x ∧ x≤4^j)).card:ℝ) / 2^j
    have step (j : ℕ) (hj : k*n ≤ j) (hj' : j < (k+1)*n) :
        2 * w (j+1) = 2 * u (j+1) - u j := by
      have e : (B k).filter (fun x => 4^(j+1-1)<x ∧ x≤4^(j+1)) = C (j+1) \ C j := by
        ext x
        have a : 4^(k*n) ≤ (4:ℕ)^j := Nat.pow_le_pow_right (by decide) hj
        have b : (4:ℕ)^(j+1) ≤ 4^((k+1)*n) := Nat.pow_le_pow_right (by decide) hj'
        have c : 0 < (4:ℕ)^j := Nat.pow_pos (by decide)
        simp only [B,C,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_Ioc,Finset.mem_Icc,Nat.add_sub_cancel]
        constructor
        · rintro ⟨⟨⟨l,r⟩,hx⟩,u,v⟩
          exact ⟨⟨⟨by omega,v⟩,hx⟩,fun hm => u.not_ge hm.1.2⟩
        · rintro ⟨⟨⟨l,r⟩,hx⟩,he⟩
          have hu : 4^j < x := lt_of_not_ge (fun hw => he ⟨⟨l,hw⟩,hx⟩)
          exact ⟨⟨⟨a.trans_lt hu,r.trans b⟩,hx⟩,hu,r⟩
      have sub : C j ⊆ C (j+1) := by
        intro x hx
        obtain ⟨hx,ha⟩ := Finset.mem_filter.mp hx
        obtain ⟨a,b⟩ := Finset.mem_Icc.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨a,b.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))⟩,ha⟩
      unfold w u
      rw [e,Finset.card_sdiff_of_subset sub,Nat.cast_sub (Finset.card_le_card sub),pow_succ]
      ring
    have dl (j : ℕ) (hj : k*n < j) (hj' : j ≤ (k+1)*n) :
        1 ≤ (6 * (m:ℝ) * t) * u j := by
      have h1 : M ≤ 2*j := by rcases hk with rfl|rfl <;> omega
      have h2 : 2*j ≤ 36*n := by rcases hk with rfl|rfl <;> omega
      have hd := hM (2*j) h1
      rw [pow_mul, show (2:ℕ)^2=4 from rfl, ce] at hd
      have hn : (2^j)^2 ≤ (6*m*t*(C j).card)^2 := calc
        _ = 4^j := by rw [← pow_mul, mul_comm, pow_mul, show (2:ℕ)^2 = 4 from rfl]
        _ ≤ m^2*(36*n)*(C j).card^2 := hd.trans (by gcongr)
        _ = _ := by unfold n; ring
      have hc : 2^j ≤ 6*m*t*(C j).card :=
        le_of_not_gt (fun he => hn.not_gt (Nat.pow_lt_pow_left he (by decide)))
      unfold u
      rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
      exact_mod_cast hc
    have hw := sepSum (k*n) ((k+1)*n) _ (by rw [add_mul]; omega) u w step dl
    have e : (∑ j ∈ Finset.Ioc (k*n) ((k+1)*n), w j) = mass (B k) k n := rfl
    rw [e,add_mul,one_mul,Nat.cast_add] at hw
    have hu : 0 ≤ 6 * (m:ℝ) * t * u (k*n+n) := by unfold u; positivity
    have hv := mul_le_mul_of_nonneg_left (hcap (k*n)) (show 0 ≤ 6 * (m:ℝ) * t by positivity)
    have hn : (n:ℝ) = (t:ℝ)^2 := by simp [n]
    have ht2 : 48 * (m:ℝ) ≤ t := by exact_mod_cast ht
    apply le_of_mul_le_mul_right _ ht'
    linarith only [hw,hu,hv,hn,mul_le_mul_of_nonneg_right ht2 ht'.le]
  have upper : mass (B 6) 6 n * mass (B 8) 8 n ≤
      1 / (2 * (24 * (m : ℝ))^2) * n :=
    hN n (by unfold t at htn; omega) _ _ (bs 6) (bs 8) (inj (ba 6)) (inj (ba 8)) dis
  have lo6 := lower 6 (Or.inl rfl)
  have lo8 := lower 8 (Or.inr rfl)
  have hh := mul_le_mul lo6 lo8 ht'.le (ht'.le.trans lo6)
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)] at upper
  have hn : (n:ℝ) = (t:ℝ)^2 := by simp [n]
  nlinarith only [hh,upper,hn,sq_pos_of_pos ht']
