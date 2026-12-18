import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

open Finset

private theorem gridCount : (by
  classical
  exact ∀ (d e a b w L U l u : ℕ),
    0 < d → 0 < e → Nat.Coprime a d → Nat.Coprime b e →
    (a * w) % d = 1 % d → L ≤ U → U ≤ d → l ≤ u → u ≤ e →
    let g := Nat.gcd d e
    let r := e / g
    let x : ℕ → ℤ := fun z => ((b * w * z : ℕ) : ℤ)
    let C : ℕ → ℤ := fun z =>
      ((u : ℤ) - 1 - x z) / (g : ℤ) + (x z - (l : ℤ)) / (g : ℤ) + 1
    (∀ z : ℕ, z < d →
      C z = (((Finset.range r).filter (fun k =>
        let y := (b * (w * z + d * k)) % e
        l ≤ y ∧ y < u)).card : ℤ))) := by
  classical
  intro d e a b w L U l u hd he _ hb _ _ _ hlu hue g r x C z _
  have hg : 0 < (g : ℤ) := by exact_mod_cast (Nat.gcd_pos_of_pos_left e hd)
  have hge : g ∣ e := Nat.gcd_dvd_right d e
  have hgd : g ∣ d := Nat.gcd_dvd_left d e
  have hrg : (r : ℤ) * g = e := by exact_mod_cast (Nat.div_mul_cancel hge)
  let y := fun k : ℕ => (b * (w * z + d * k)) % e
  let f := fun k : ℕ => ((y k : ℤ) - x z) / (g : ℤ)
  let lo := fun i : ℕ => -((x z - (i : ℤ)) / (g : ℤ))
  let hi := fun j : ℕ => ((j : ℤ) - 1 - x z) / (g : ℤ)
  have fy (k : ℕ) : f k * (g : ℤ) = (y k : ℤ) - x z := by
    apply Int.ediv_mul_cancel
    have hmod : b*w*z ≡ y k [MOD g] := by
      unfold y
      rw [Nat.ModEq, Nat.mod_mod_of_dvd _ hge, Nat.mul_add, ← Nat.mul_assoc b w z,
        Nat.add_mod, Nat.mod_eq_zero_of_dvd (show g ∣ b*(d*k) from
          dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hgd k) b), Nat.add_zero, Nat.mod_mod]
    exact hmod.dvd
  have mem (i j k : ℕ) : f k ∈ Icc (lo i) (hi j) ↔ i ≤ y k ∧ y k < j := by
    unfold lo hi
    rw [mem_Icc, neg_le, Int.le_ediv_iff_mul_le hg, Int.le_ediv_iff_mul_le hg,
      neg_mul, fy]
    omega
  have inj : Set.InjOn f (range r) := by
    intro k hk t ht hkt
    have hyt : y k = y t := by
      have h := fy k
      rw [hkt, fy] at h
      omega
    have h1 : b * (w * z + d * k) ≡ b * (w * z + d * t) [MOD e] := hyt
    have h2 := Nat.ModEq.cancel_left_of_coprime hb.symm.gcd_eq_one h1
    have h3 := Nat.ModEq.add_left_cancel' (w*z) h2
    have h4 := Nat.ModEq.cancel_left_div_gcd he h3
    rw [Nat.gcd_comm e d] at h4
    exact h4.eq_of_lt_of_lt (mem_range.mp hk) (mem_range.mp ht)
  have full : (range r).image f = Icc (lo 0) (hi e) := by
    have hsub : (range r).image f ⊆ Icc (lo 0) (hi e) := by
      intro i hi'
      obtain ⟨k, _, rfl⟩ := mem_image.mp hi'
      exact (mem 0 e k).mpr ⟨Nat.zero_le _, Nat.mod_lt _ he⟩
    apply eq_of_subset_of_card_le hsub
    rw [card_image_of_injOn inj, card_range, Int.card_Icc]
    have h₁ : hi e * (g : ℤ) ≤ (e : ℤ)-1-x z := (Int.le_ediv_iff_mul_le hg).mp le_rfl
    have h₂ : ((x z - (↑(0 : ℕ) : ℤ)) / g) * g ≤ x z - (↑(0 : ℕ) : ℤ) :=
      (Int.le_ediv_iff_mul_le hg).mp le_rfl
    have h₃ : hi e + 1 - lo 0 ≤ (r : ℤ) := by
      by_contra h
      have hr : (r : ℤ) ≤ hi e - lo 0 := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right hr hg.le
      unfold lo at hmul
      rw [Int.sub_mul, Int.neg_mul, hrg] at hmul
      omega
    exact Int.toNat_le.mpr h₃
  have span : lo l ≤ hi u + 1 := by
    have hlt := Int.emod_lt_of_pos (x z - l) hg
    rw [Int.emod_def] at hlt
    unfold lo hi
    rw [← sub_le_iff_le_add, Int.le_ediv_iff_mul_le hg, Int.sub_mul, Int.neg_mul,
      Int.one_mul, Int.mul_comm _ (g : ℤ)]
    omega
  have himage : ((range r).filter (fun k => l ≤ y k ∧ y k < u)).image f =
      Icc (lo l) (hi u) := by
    ext i
    constructor
    · intro hi'
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hi'
      exact (mem l u k).mpr (mem_filter.mp hk).2
    · intro hi'
      have hi0 : i ∈ Icc (lo 0) (hi e) := by
        have hlow : lo 0 ≤ lo l := by
          unfold lo
          exact Int.neg_le_neg (Int.ediv_le_ediv hg (by omega))
        have hhigh : hi u ≤ hi e := by
          unfold hi
          exact Int.ediv_le_ediv hg (by omega)
        exact mem_Icc.mpr ⟨hlow.trans (mem_Icc.mp hi').1, (mem_Icc.mp hi').2.trans hhigh⟩
      rw [← full] at hi0
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hi0
      exact mem_image.mpr ⟨k, mem_filter.mpr ⟨hk, (mem l u k).mp hi'⟩, rfl⟩
  change C z = (((range r).filter (fun k => l ≤ y k ∧ y k < u)).card : ℤ)
  rw [← card_image_of_injOn (f := f) (inj.mono (show
    (↑((range r).filter (fun k => l ≤ y k ∧ y k < u)) : Set ℕ) ⊆ ↑(range r)
    from fun _ h => (mem_filter.mp h).1)), himage, Int.card_Icc_of_le _ _ span]
  unfold C lo hi
  omega

private theorem gridSum :
  (by
  classical
  exact ∀ (d e a b w L U l u : ℕ),
    0 < d → 0 < e → Nat.Coprime a d → Nat.Coprime b e →
    (a * w) % d = 1 % d → L ≤ U → U ≤ d → l ≤ u → u ≤ e →
    let g := Nat.gcd d e
    let r := e / g
    let hit : ℕ → Prop := fun t =>
      L ≤ (a * t) % d ∧ (a * t) % d < U ∧
      l ≤ (b * t) % e ∧ (b * t) % e < u
    let x : ℕ → ℤ := fun z => ((b * w * z : ℕ) : ℤ)
    let C : ℕ → ℤ := fun z =>
      ((u : ℤ) - 1 - x z) / (g : ℤ) + (x z - (l : ℤ)) / (g : ℤ) + 1
    let P : ℕ → ℤ := fun n => ∑ z ∈ Finset.range n, C z
    (∀ z : ℕ, z < d →
      C z = (((Finset.range r).filter (fun k =>
        let y := (b * (w * z + d * k)) % e
        l ≤ y ∧ y < u)).card : ℤ)) →
    P U - P L = (((Finset.range (d * r)).filter hit).card : ℤ) ∧
    ((∃ t : ℕ, hit t) ↔ P L < P U)) := by
  classical
  intro d e a b w L U l u hd he _ _ hw hLU hUd _ _ g r hit x C P hC
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have hge : g ∣ e := Nat.gcd_dvd_right d e
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd he hge) hg
  have hperiod := Nat.mul_pos hd hr
  have heP : e ∣ d * r := by
    calc
      e = g * r := (Nat.mul_div_cancel' hge).symm
      _ ∣ d * r := Nat.mul_dvd_mul (Nat.gcd_dvd_left d e) (dvd_refl r)
  have residue (t c h : ℕ) (hdiv : h ∣ d*r) :
      c * (t % (d*r)) % h = c * t % h := by
    have hmod : t % (d*r) ≡ t [MOD h] := Nat.mod_mod_of_dvd t hdiv
    exact hmod.mul_left c
  have periodic (t : ℕ) : hit (t % (d*r)) ↔ hit t := by
    dsimp only [hit]
    rw [residue t a d (dvd_mul_right d r), residue t b e heP]
  have recover (z k : ℕ) (hz : z < d) : a * (w*z+d*k) % d = z := by
    have h1 : d*k ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d k)
    have h2 : a*w ≡ 1 [MOD d] := hw
    have h3 : a * (w*z+d*k) ≡ z [MOD d] := by
      refine ((h1.add_left (w*z)).mul_left a).trans ?_
      rw [add_zero, ← Nat.mul_assoc]
      simpa only [one_mul] using h2.mul_right z
    exact Eq.trans h3 (Nat.mod_eq_of_lt hz)
  let D : Finset (Σ _z : ℕ, ℕ) := (Finset.range d).sigma (fun _ => Finset.range r)
  let f : (Σ _z : ℕ, ℕ) → ℕ := fun y => (w*y.1 + d*y.2) % (d*r)
  have inj : Set.InjOn f (D : Set (Σ _z : ℕ, ℕ)) := by
    rintro ⟨z, k⟩ hz ⟨z', k'⟩ hz' heq
    change (w*z + d*k) % (d*r) = (w*z' + d*k') % (d*r) at heq
    have h1 : z < d := Finset.mem_range.mp (Finset.mem_sigma.mp hz).1
    have h2 : z' < d := Finset.mem_range.mp (Finset.mem_sigma.mp hz').1
    have h3 : k < r := Finset.mem_range.mp (Finset.mem_sigma.mp hz).2
    have h4 : k' < r := Finset.mem_range.mp (Finset.mem_sigma.mp hz').2
    have hmod : w*z + d*k ≡ w*z' + d*k' [MOD d*r] := heq
    have ez : z = z' := by
      rw [← recover z k h1, ← recover z' k' h2]
      exact (hmod.of_mul_right r).mul_left a
    subst z'
    have ek : k ≡ k' [MOD r] :=
      Nat.ModEq.mul_left_cancel' hd.ne' (Nat.ModEq.add_left_cancel' (w*z) hmod)
    rw [ek.eq_of_lt_of_lt h3 h4]
  have cover : D.image f = Finset.range (d*r) := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_range.mpr (Nat.mod_lt _ hperiod)
    · rw [Finset.card_image_of_injOn inj, Finset.card_range]
      simp [D, Finset.card_sigma]
  let good := fun z : ℕ => (Finset.range r).filter (fun k =>
    let y := (b * (w*z+d*k)) % e
    l ≤ y ∧ y < u)
  let B : Finset (Σ _z : ℕ, ℕ) := (Finset.Ico L U).sigma good
  have sub : B ⊆ D := by
    rintro ⟨z,k⟩ h
    obtain ⟨hz, hk⟩ := Finset.mem_sigma.mp h
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hz).2 hUd),
        (Finset.mem_filter.mp hk).1⟩
  have iffB (z k : ℕ) (hz : z < d) (hk : k < r) :
      (⟨z,k⟩ : Σ _z : ℕ, ℕ) ∈ B ↔ hit (f ⟨z,k⟩) := by
    dsimp only [f]
    rw [periodic]
    simp only [B, good, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter,
      Finset.mem_range, hk, true_and, hit, recover z k hz, and_assoc]
  have eq : B.image f = (Finset.range (d*r)).filter hit := by
    ext t
    constructor
    · intro ht
      obtain ⟨⟨z,k⟩, h, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hz,hk⟩ := Finset.mem_sigma.mp (sub h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hperiod),
        (iffB z k (Finset.mem_range.mp hz) (Finset.mem_range.mp hk)).mp h⟩
    · intro ht
      obtain ⟨ht,hh⟩ := Finset.mem_filter.mp ht
      rw [← cover] at ht
      obtain ⟨⟨z,k⟩, h, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hz,hk⟩ := Finset.mem_sigma.mp h
      exact Finset.mem_image.mpr ⟨⟨z,k⟩,
        (iffB z k (Finset.mem_range.mp hz) (Finset.mem_range.mp hk)).mpr hh, rfl⟩
  have total : P U - P L = (((Finset.range (d*r)).filter hit).card : ℤ) := by
    rw [← eq, Finset.card_image_of_injOn (inj.mono sub)]
    dsimp only [P, B]
    rw [← Finset.sum_Ico_eq_sub C hLU, Finset.card_sigma, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro z hz
    exact hC z (lt_of_lt_of_le (Finset.mem_Ico.mp hz).2 hUd)
  refine ⟨total, ?_⟩
  rw [← sub_pos, total]
  constructor
  · rintro ⟨t, ht⟩
    have h : 0 < ((Finset.range (d*r)).filter hit).card :=
      Finset.card_pos.mpr ⟨t % (d*r), Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt t hperiod), (periodic t).mpr ht⟩⟩
    exact_mod_cast h
  · intro h
    have hp : 0 < ((Finset.range (d*r)).filter hit).card := by exact_mod_cast h
    obtain ⟨t,ht⟩ := Finset.card_pos.mp hp
    exact ⟨t, (Finset.mem_filter.mp ht).2⟩

private theorem gridPick (d e a b w L U l u z v : ℕ)
    (hd : 0 < d) (he : 0 < e) (hw : (a*w) % d = 1 % d)
    (hL : L ≤ z) (hU : z < U) (hUd : U ≤ d) (hue : u ≤ e) :
    let g := Nat.gcd d e
    let r := e/g
    let x : ℤ := (b*w*z : ℕ)
    (v*b*(d/g)) % r = 1 % r →
    0 < ((u:ℤ)-1-x)/(g:ℤ) + (x-(l:ℤ))/(g:ℤ) + 1 →
    let k := (((v:ℤ) * (-((x - (l:ℤ)) / (g:ℤ)))) % (r:ℤ)).toNat
    let t := (w*z+d*k) % (d*r)
    k < r ∧ L ≤ (a*t) % d ∧ (a*t) % d < U ∧ l ≤ (b*t) % e ∧ (b*t) % e < u := by
  intro g r x hv hc k t
  have gp : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have er : r * g = e := Nat.div_mul_cancel (Nat.gcd_dvd_right d e)
  have dr : d/g * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d e)
  have rp : 0 < r := Nat.pos_of_ne_zero (fun hr => by rw [hr,zero_mul] at er; omega)
  have ed : e ∣ d*r := ⟨d/g, by calc
    d*r = r*(d/g*g) := by rw [dr,mul_comm]
    _ = (r*g)*(d/g) := by ring
    _ = e*(d/g) := by rw [er]⟩
  have atz : a*t % d = z := by
    calc
      _ = a*(w*z+d*k) % d :=
        ((Nat.mod_modEq _ (d*r)).of_dvd (dvd_mul_right d r)).mul_left a
      _ = z := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_left_comm a d, Nat.add_mul_mod_self_left]
        exact Eq.trans (show a*w*z % d = 1*z % d from (show a*w ≡ 1 [MOD d] from hw).mul_right z)
          (show 1*z % d = z by rw [one_mul,Nat.mod_eq_of_lt (hU.trans_le hUd)])
  let c := (x-(l:ℤ))/(g:ℤ)
  let y := x + -c*(g:ℤ)
  have gp' : 0 < (g:ℤ) := by omega
  have rp' : 0 < (r:ℤ) := by omega
  have ym : (l:ℤ) ≤ y ∧ y < u := by
    have h1 := (Int.ediv_mul_le (x-(l:ℤ)) gp'.ne')
    have h2 : -c ≤ ((u:ℤ)-1-x)/g := by unfold c; omega
    have h3 := (Int.le_ediv_iff_mul_le gp').mp h2
    unfold y
    unfold c at h3 ⊢
    rw [neg_mul] at h3 ⊢
    omega
  have hk : (k:ℤ) = (v:ℤ) * -c % r := Int.toNat_of_nonneg (Int.emod_nonneg _ rp'.ne')
  have hklt : k < r := by have := Int.emod_lt_of_pos ((v:ℤ) * -c) rp'; omega
  have hkmod : (k:ℤ) ≡ (v:ℤ) * -c [ZMOD (r:ℤ)] := by rw [hk]; exact Int.mod_modEq _ _
  have hvz := Int.natCast_modEq_iff.mpr (show v*b*(d/g) ≡ 1 [MOD r] from hv)
  simp only [Nat.cast_mul, Nat.cast_one] at hvz
  have hmul : (k:ℤ)*b*(↑(d/g):ℤ) ≡ -c [ZMOD (r:ℤ)] := by
    apply ((hkmod.mul_right (b:ℤ)).mul_right (↑(d/g):ℤ)).trans
    rw [show (v:ℤ) * -c * b * (↑(d/g):ℤ) = (v*b*(↑(d/g):ℤ)) * -c by ring]
    simpa only [one_mul] using hvz.mul_right (-c)
  have he' : (r:ℤ) * (g:ℤ) = e := by exact_mod_cast er
  have hd' : (↑(d/g):ℤ) * (g:ℤ) = d := by exact_mod_cast dr
  have hmod : ↑(b*(w*z+d*k):ℕ) ≡ y [ZMOD (e:ℤ)] := by
    have hlift : ((k:ℤ)*b*(↑(d/g):ℤ))*g ≡ -c*g [ZMOD (r:ℤ)*g] := hmul.mul_right'
    rw [he', mul_assoc ((k:ℤ)*b), hd'] at hlift
    change _ ≡ x + -c * (g:ℤ) [ZMOD (e:ℤ)]
    convert hlift.add_left x using 1
    unfold x
    push_cast
    ring
  have hbt : (↑(b*t:ℕ):ℤ) ≡ y [ZMOD (e:ℤ)] :=
    (Int.natCast_modEq_iff.mpr (((Nat.mod_modEq _ (d*r)).of_dvd ed).mul_left b)).trans hmod
  have hval : (↑(b*t % e:ℕ):ℤ) = y := by
    rw [Int.natCast_emod]
    exact (show (↑(b*t:ℕ):ℤ) % e = y % e from hbt).trans
      (Int.emod_eq_of_lt (by omega) (by omega))
  rw [atz]
  exact ⟨hklt,hL,hU,by omega,by omega⟩

private theorem gridBinary (P : ℕ → ℤ) (L U : ℕ) (hLU : L ≤ U) (h : P L < P U) :
    ∃ (m : ℕ) (lo hi : ℕ → ℕ), lo 0 = L ∧ hi 0 = U ∧ 2 ^ m < 2 * (U - L) ∧
      (∀ i ≤ m, lo i < hi i ∧ P (lo i) < P (hi i)) ∧
      (∀ i < m, let mid := (lo i + hi i) / 2
        (lo (i+1) = lo i ∧ hi (i+1) = mid) ∨ (lo (i+1) = mid ∧ hi (i+1) = hi i)) ∧
      hi m = lo m + 1 ∧ L ≤ lo m ∧ hi m ≤ U := by
  have hlt : L < U := by
    have hne : L ≠ U := fun e => (Int.lt_irrefl _ (e ▸ h : P U < P U))
    omega
  by_cases h1 : U = L + 1
  · refine ⟨0, fun _ => L, fun _ => U, rfl, rfl, ?_, fun _ _ => ⟨hlt, h⟩,
      fun _ hi => (Nat.not_lt_zero _ hi).elim, h1, le_rfl, le_rfl⟩
    rw [Nat.pow_zero]
    omega
  let mid := (L + U) / 2
  have hmid : L < mid ∧ mid < U := by dsimp only [mid]; omega
  have hside : ∃ l u : ℕ, ((l = L ∧ u = mid) ∨ (l = mid ∧ u = U)) ∧ P l < P u := by
    by_cases hm : P L < P mid
    · exact ⟨L, mid, Or.inl ⟨rfl, rfl⟩, hm⟩
    · exact ⟨mid, U, Or.inr ⟨rfl, rfl⟩, by omega⟩
  obtain ⟨l,u,hcases,hpos⟩ := hside
  have hb : L ≤ l ∧ l ≤ u ∧ u ≤ U ∧ u-l < U-L ∧ 2*(u-l) ≤ U-L+1 := by
    dsimp only [mid] at hcases
    omega
  obtain ⟨m, lo, hi, hlo, hhi, hpow, hvalid, hstep, hend, hleft, hright⟩ :=
    gridBinary P l u hb.2.1 hpos
  let low : ℕ → ℕ := fun i => Nat.casesOn (motive := fun _ => ℕ) i L lo
  let high : ℕ → ℕ := fun i => Nat.casesOn (motive := fun _ => ℕ) i U hi
  refine ⟨m+1, low, high, rfl, rfl, ?_, ?_, ?_, hend, Nat.le_trans hb.1 hleft,
    Nat.le_trans hright hb.2.2.1⟩
  · rw [Nat.pow_succ]
    cases m with
    | zero => rw [Nat.pow_zero]; omega
    | succ k =>
      rw [Nat.pow_succ] at hpow ⊢
      omega
  · intro i hi'
    cases i with
    | zero => exact ⟨hlt, h⟩
    | succ i => exact hvalid i (Nat.le_of_succ_le_succ hi')
  · intro i hi'
    cases i with
    | zero =>
      change (lo 0 = L ∧ hi 0 = mid) ∨ (lo 0 = mid ∧ hi 0 = U)
      rw [hlo, hhi]
      exact hcases
    | succ i => exact hstep i (Nat.lt_of_succ_lt_succ hi')
termination_by U - L
decreasing_by omega

theorem Conjectures.LonelyRunner.TwoGridsCommonParameter : (by
  classical
  exact ∀ (d e a b w L U l u : ℕ),
    0 < d → 0 < e → Nat.Coprime a d → Nat.Coprime b e →
    (a * w) % d = 1 % d → L ≤ U → U ≤ d → l ≤ u → u ≤ e →
    let g := Nat.gcd d e
    let r := e / g
    let hit : ℕ → Prop := fun t =>
      L ≤ (a * t) % d ∧ (a * t) % d < U ∧
      l ≤ (b * t) % e ∧ (b * t) % e < u
    let x : ℕ → ℤ := fun z => ((b * w * z : ℕ) : ℤ)
    let C : ℕ → ℤ := fun z =>
      ((u : ℤ) - 1 - x z) / (g : ℤ) + (x z - (l : ℤ)) / (g : ℤ) + 1
    let P : ℕ → ℤ := fun n => ∑ z ∈ Finset.range n, C z
    (∀ z : ℕ, z < d →
      C z = (((Finset.range r).filter (fun k =>
        let y := (b * (w * z + d * k)) % e
        l ≤ y ∧ y < u)).card : ℤ)) ∧
    P U - P L = (((Finset.range (d * r)).filter hit).card : ℤ) ∧
    ((∃ t : ℕ, hit t) ↔ P L < P U) ∧
    ∃ v : ℕ, v < r ∧ (v * b * (d / g)) % r = 1 % r ∧
      (P L < P U →
        ∃ (m : ℕ) (lo hi : ℕ → ℕ),
          lo 0 = L ∧ hi 0 = U ∧ 2 ^ m < 2 * (U - L) ∧
          (∀ i ≤ m, lo i < hi i ∧ P (lo i) < P (hi i)) ∧
          (∀ i < m,
            let mid := (lo i + hi i) / 2
            (lo (i + 1) = lo i ∧ hi (i + 1) = mid) ∨
            (lo (i + 1) = mid ∧ hi (i + 1) = hi i)) ∧
          hi m = lo m + 1 ∧
          let z := lo m
          let k := (((v : ℤ) * (-((x z - (l : ℤ)) / (g : ℤ)))) % (r : ℤ)).toNat
          k < r ∧ hit ((w * z + d * k) % (d * r)))) := by
  classical
  intro d e a b w L U l u hd he ha hb hw hLU hUd hlu hue g r hit x C P
  have cnt := gridCount d e a b w L U l u hd he ha hb hw hLU hUd hlu hue
  obtain ⟨hp, hex⟩ := gridSum d e a b w L U l u hd he ha hb hw hLU hUd hlu hue cnt
  refine ⟨cnt,hp,hex,?_⟩
  have gp : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have er : r * g = e := Nat.div_mul_cancel (Nat.gcd_dvd_right d e)
  have rn : r ≠ 0 := by intro h; rw [h,zero_mul] at er; omega
  have hbr : b.Coprime r := hb.of_dvd_right ⟨g,er.symm⟩
  have hcr : Nat.Coprime (d/g) r := Nat.coprime_div_gcd_div_gcd gp
  obtain ⟨v,hv,hvi⟩ := Nat.exists_mul_mod_eq_of_coprime 1 (hbr.mul_left hcr) rn
  rw [show b*(d/g)*v = v*b*(d/g) by ring] at hvi
  refine ⟨v,hv,hvi,?_⟩
  intro pos
  obtain ⟨m,lo,hi,h₁,h₂,h₃,h₄,h₅,h₆,hl,hu⟩ := gridBinary P L U hLU pos
  refine ⟨m,lo,hi,h₁,h₂,h₃,h₄,h₅,h₆,?_⟩
  have hbnd := (h₄ m le_rfl).2
  rw [h₆,show P (lo m + 1) = P (lo m) + C (lo m) from sum_range_succ C _] at hbnd
  have hc : 0 < C (lo m) := by omega
  exact gridPick d e a b w L U l u (lo m) v hd he hw hl (by omega) hUd hue hvi hc
