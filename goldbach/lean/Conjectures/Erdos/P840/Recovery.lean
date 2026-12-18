import Conjectures.Erdos.P840.Encoding

/-
Erdős 840. Lower bound via the digit construction of Will Howe,
Grant Huffman, Jensen Kohlmeyer and Liam Kruer.
Source and original formalization assisted by OpenAI Codex
https://github.com/Ghuffy1/Erdos840/blob/8814a1ad1731b0eff3a4da746f4aab1c533fe97b/Erdos840.lean
Mathematical precedent by Cinna Davis
https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-819-quasi-sidon
This adaptation retains the lower bound argument, splits the development
into modules for version 4.36, and uses a one-point distribution.
The upper bound, extremum and numerical search are not needed.
Original authors retain their rights. The Apache license printed in
Intervals applies to the Formal Conjectures material as in the source.
-/

section PartDecode

open Finset
namespace Erdos840.Encoding
open Erdos840.Decoder

theorem perturb {K i a : ℤ} (hi : -K ≤ i ∧ i ≤ K) (ha : -4 ≤ a ∧ a ≤ 4) :
    -(4*K) ≤ i*a ∧ i*a ≤ 4*K := by
  have ha' := abs_le.mpr ha
  have hi' := abs_le.mpr hi
  rw [← abs_le, abs_mul,mul_comm 4]
  exact mul_le_mul hi' ha' (abs_nonneg _) ((abs_nonneg _).trans hi')

theorem trim {v w a : ℤ} (h : bit a) {n : ℤ} (_h0 : 0 ≤ n)
    (lo : -n ≤ w-v) (up : w-v ≤ n) :
    -n ≤ a*v-a*w ∧ a*v-a*w ≤ n := by
  unfold bit at h
  rcases (show a = 0 ∨ a = 1 by omega) with h₁|h₁ <;> rw [h₁] <;> omega

namespace Scheme
variable {ι V E : Type} {p : Scheme ι V E} {e f : E} {x y X Y' : Word ι}

theorem safe_bin {u : ι} (h : p.Valid) (hs : p.safeBin x u)
    (h₁ : -(4*p.K u) ≤ X.x u - x.x u) (h₂ : X.x u - x.x u ≤ 4*p.K u) :
    p.bin X u = p.bin x u := by
  apply (Int.ediv_eq_iff_of_pos (h.ht u)).mpr
  constructor
  · exact hs.2.2.1.trans (mul_le_mul_of_nonneg_left (by omega) h.hq.le)
  · have ht := (mul_le_mul_of_nonneg_left
      (show X.x u ≤ x.x u+4*p.K u by omega) h.hq.le).trans_lt hs.2.2.2
    rwa [add_mul, one_mul] at ht

theorem low_eq {u : ι} (hm : (x.x u + y.x u) % p.t u = (X.x u + Y'.x u) % p.t u) :
    X.x u + Y'.x u - p.low X Y' u*p.t u =
    x.x u + y.x u - p.low x y u*p.t u := by
  unfold low
  rw [Int.emod_def, Int.emod_def] at hm
  linarith

variable [Fintype ι]

theorem off_slot (h : p.Valid) (k : p.Kept e x y) (l : p.Kept e X Y')
    (eq : p.total e x y = p.total e X Y') (u : ι) (hne : u ≠ p.slot e) :
    p.bin X u = p.bin x u ∧ p.bin Y' u = p.bin y u ∧
    (X.v = x.v → Y'.v = y.v → X.x u = x.x u ∧ Y'.x u = y.x u) := by
  obtain ⟨_,_,hv,hV,hw,hW⟩ := read_edge h k l eq
  obtain ⟨hlo,hhi⟩ := read_slot h (places h eq).2.2 u
  obtain ⟨i,hli,hui,hinv⟩ := h.other e u hne
  let L := p.shift (p.left e) u x.v + p.shift (p.right e) u y.v
  let R := p.shift (p.left e) u X.v + p.shift (p.right e) u Y'.v
  let a := L+p.low x y u-(R+p.low X Y' u)
  have hp : X.x u-x.x u ≡ i*a [ZMOD p.t u] := by
    unfold a
    apply offset_change hinv (show x.x u+y.x u ≡ X.x u + Y'.x u [ZMOD p.t u] from hlo)
    unfold L R
    unfold upperPart high at hhi
    convert hhi using 1 <;> ring
  have hb : -4 ≤ a ∧ a ≤ 4 := by
    have ht := trim (h.flags (p.left e) u) (by decide : (0:ℤ) ≤ 1) hv hV
    have ht' := trim (h.flags (p.right e) u) (by decide : (0:ℤ) ≤ 2) hw hW
    have hf := k.low_bit h u
    have hg := l.low_bit h u
    unfold bit at hf hg
    unfold a L R shift
    omega
  have hh := perturb ⟨hli,hui⟩ hb
  obtain ⟨z,hz⟩ := hp.symm.dvd
  obtain ⟨hs,ht⟩ := k.grid u hne
  obtain ⟨hx,hy,hc⟩ := pair_carry (x:=x.x u) (y:=y.x u) (h:=i*a) (k:=z)
    (h.ht u) (by linarith only [hz]) hh ⟨hs.1,hs.2.1⟩ ⟨ht.1,ht.2.1⟩
    (l.dx u) (l.dy u) (low_eq hlo)
  refine ⟨safe_bin h hs (by omega) (by omega), safe_bin h ht (by omega) (by omega), ?_⟩
  intro hV' hW'
  have hz' : a = 0 := by unfold a L R; rw [hc,hV',hW']; ring
  rw [hz',mul_zero,add_zero] at hx
  rw [hz',mul_zero,sub_zero] at hy
  exact ⟨hx,hy⟩

theorem recover_congruence (h : p.Valid) (k : p.Kept e x y) (l : p.Kept e X Y')
    (eq : p.total e x y = p.total e X Y') :
    p.a (p.left e) (p.slot e) * x.x (p.slot e) ≡
    p.a (p.left e) (p.slot e) * X.x (p.slot e) [ZMOD p.t (p.slot e)] := by
  have hi := (read_slot h (places h eq).2.2 (p.slot e)).2
  have hv := (read_edge h k l eq).2.1
  unfold upperPart high at hi
  simp only [h.leftShift,h.rightShift,h.rightSlope,zero_mul,add_zero] at hi
  exact Int.modEq_iff_dvd.mpr (by
    obtain ⟨a,ha⟩ := hi.dvd
    exact ⟨a,by linarith only [ha,hv]⟩)

theorem recover_class (h : p.Valid) (k : p.Kept e x y) (l : p.Kept e X Y')
    (eq : p.total e x y = p.total e X Y') :
    ∃ r, X.x (p.slot e)-x.x (p.slot e) = r*p.T (p.slot e) := by
  obtain ⟨m,hm⟩ := h.unitSlope e
  have ha := (recover_congruence h k l eq).mul_left m
  rw [← mul_assoc,← mul_assoc] at ha
  have he := (hm.mul_right _).symm.trans (ha.trans (hm.mul_right _))
  obtain ⟨r,hr⟩ := (Int.ModEq.mul_left_cancel' (h.hQ _).ne' he).dvd
  exact ⟨r,hr.trans (mul_comm _ _)⟩

theorem shift_check (h : p.Valid) (k : p.Kept e x y) (l : p.Kept e X Y')
    (eq : p.total e x y = p.total e X Y') :
    (∃ m, p.bin X (p.slot e) - p.bin x (p.slot e) =
      p.Z (p.left e) X - p.Z (p.left e) x + m*p.q) ∧
    p.Z (p.left e) X+p.gamma e X Y'-p.c e X Y'*p.q =
    p.Z (p.left e) x+p.gamma e x y-p.c e x y*p.q := by
  have hd := off_slot h k l eq
  have hr : p.Z (p.right e) Y' = p.Z (p.right e) y := by
    unfold Z
    congr 1
    exact sum_congr rfl fun u _ => by
      by_cases hu : u = p.slot e
      · rw [hu,h.rightFlag,zero_mul,zero_mul]
      · rw [(hd u hu).2.1]
  constructor
  · let f := fun z u => p.flag (p.left e) u * p.bin z u
    have he := weighted (p.slot e) (f X) (f x) (fun u hu => by
      unfold f; rw [(hd u hu).1])
    unfold f at he
    rw [h.leftFlag,one_mul,one_mul] at he
    refine ⟨(∑ u, f X u) / p.q - (∑ u, f x u) / p.q, ?_⟩
    unfold f Z
    rw [Int.emod_def,Int.emod_def]
    linarith only [he]
  · have hz := (places h eq).2.1
    rw [Int.emod_def,Int.emod_def] at hz
    unfold c Zsum
    unfold Zsum at hz
    rw [hr] at hz ⊢
    linarith only [hz]

theorem shift_y (i : V) (s : ι) (hv : X.v = x.v)
    (hd : ∀ u, u ≠ s → X.x u = x.x u)
    (ha : p.a i s * x.x s ≡ p.a i s * X.x s [ZMOD p.t s]) :
    ∃ z, p.Y i X - p.Y i x = p.R s*(X.x s-x.x s) + z*p.H := by
  let f := fun z u => p.R u * p.w i z u
  have he := weighted s (f X) (f x) (fun u hu => by
    unfold f w high; rw [hv,hd u hu])
  have hh : p.high i X s % p.t s = p.high i x s % p.t s := by
    unfold high
    rw [hv]
    exact ha.symm.add (Int.ModEq.refl _)
  change _ = p.R s * p.w i X s - p.R s * p.w i x s at he
  unfold w at he
  rw [hh] at he
  refine ⟨(∑ u, f x u)/p.H - (∑ u, f X u)/p.H, ?_⟩
  change (∑ u, f X u) % p.H - (∑ u, f x u) % p.H = _
  rw [Int.emod_def, Int.emod_def]
  linarith only [he]

theorem gamma_eq (h : p.Valid) (k : p.Kept e x y) (l : p.Kept e X Y')
    (eq : p.total e x y = p.total e X Y')
    (hv : X.v = x.v) (hw : Y'.v = y.v)
    (hs : X.x (p.slot e)+Y'.x (p.slot e) = x.x (p.slot e)+y.x (p.slot e))
    (hmin : -p.T (p.slot e) ≤ X.x (p.slot e)-x.x (p.slot e))
    (hmax : X.x (p.slot e)-x.x (p.slot e) ≤ p.T (p.slot e)) :
    p.gamma e X Y' = p.gamma e x y := by
  have ho (u : ι) (hu : u ≠ p.slot e) := (off_slot h k l eq u hu).2.2 hv hw
  obtain ⟨z₁,h₁⟩ := shift_y (p.left e) (p.slot e) hv (fun u hu => (ho u hu).1)
    (recover_congruence h k l eq)
  obtain ⟨z₂,h₂⟩ := shift_y (p:=p) (p.right e) (p.slot e) hw (fun u hu => (ho u hu).2)
    (by rw [h.rightSlope,zero_mul,zero_mul])
  have ha := mul_le_mul_of_nonneg_left hmin (h.hR (p.slot e)).le
  have hb := mul_le_mul_of_nonneg_left hmax (h.hR (p.slot e)).le
  have hx := k.ymX
  have hy := k.ymY
  unfold center at hx hy
  let D := p.R (p.slot e) * (X.x (p.slot e)-x.x (p.slot e))
  have hD : p.R (p.slot e) * (Y'.x (p.slot e) - y.x (p.slot e)) = -D := by
    unfold D
    rw [show Y'.x (p.slot e)-y.x (p.slot e) =
      -(X.x (p.slot e)-x.x (p.slot e)) by omega, mul_neg]
  rw [hD] at h₂
  have hm (a b : Word ι) :
      digit p.H (p.Y (p.left e) a+p.Y (p.right e) b-p.gamma e a b*p.H) := by
    have hh := rep h.hH (p.Ysum e a b)
    rw [Int.emod_def,mul_comm] at hh
    exact hh
  exact fractional_carry (D:=D) h.hH
    (by unfold D; constructor <;> linarith only [hx,ha,hb])
    (by unfold D; constructor <;> linarith only [hy,ha,hb])
    (show digit p.H (p.Y (p.left e) X) from rep h.hH _)
    (show digit p.H (p.Y (p.right e) Y') from rep h.hH _)
    h₁ h₂ (hm x y) (hm X Y')

omit [Fintype ι] in
theorem bin_spec (h : p.Valid) (x : Word ι) (u : ι) :
    p.bin x u * p.t u ≤ p.q*x.x u ∧ p.q*x.x u < (p.bin x u+1)*p.t u := by
  rw [add_mul (p.bin x u),one_mul]
  exact (Int.ediv_eq_iff_of_pos (h.ht u)).mp rfl

theorem injective (h : p.Valid) {e f : E} {x y X Y' : Word ι}
    (k : p.Kept e x y) (l : p.Kept f X Y') (eq : p.total e x y = p.total f X Y') :
    e = f ∧ x = X ∧ y = Y' := by
  obtain ⟨he,hslot,_⟩ := read_edge h k l eq
  subst f
  obtain ⟨r,hr⟩ := recover_class h k l eq
  obtain ⟨⟨m,hm⟩,hcheck⟩ := shift_check h k l eq
  have hl := (places h eq).1
  unfold lead at hl
  have hlead : X.v+Y'.v+p.c e X Y' = x.v+y.v+p.c e x y := by omega
  have hxy := low_eq (read_slot h (places h eq).2.2 (p.slot e)).1
  have hZ : digit p.q (p.Z (p.left e) X) := rep h.hq _
  obtain ⟨hv,hw,_,_,_,hx,hy⟩ := common
    (h.hQ (p.slot e)) (h.hT (p.slot e)) (h.qmax _)
    (bin_spec h x (p.slot e)) (bin_spec h X (p.slot e))
    hr hm k.nearX k.nearY (l.dx _) (l.dy _) hxy k.zmargin hZ
    (h.gamma_bit e x y) (h.gamma_bit e X Y') hcheck hslot.symm hlead (gamma_eq h k l eq)
  have hall (u : ι) : X.x u = x.x u ∧ Y'.x u = y.x u := by
    by_cases hu : u = p.slot e
    · subst u
      exact ⟨hx,hy⟩
    · exact (off_slot h k l eq u hu).2.2 hv hw
  have extW {a b : Word ι} (hv' : b.v = a.v) (hx' : ∀ u, b.x u = a.x u) : a = b := by
    cases a
    cases b
    congr 1
    · exact hv'.symm
    · exact (funext hx').symm
  exact ⟨rfl,extW hv (fun u => (hall u).1),extW hw (fun u => (hall u).2)⟩

end Scheme
end Erdos840.Encoding

end PartDecode

section PartBins

open Finset
open scoped Classical
namespace Erdos840.Bins
open Erdos840.Encoding Erdos840.Encoding.Scheme

theorem high_permutation {t a : ℤ} (ht : 0 < t) (hu : ∃ k, k*a ≡ 1 [ZMOD t]) (F : ℤ) :
    Set.BijOn (fun x : ℤ => (a*x + F) % t) (Set.Ico 0 t) (Set.Ico 0 t) := by
  obtain ⟨k,hk⟩ := hu
  refine ⟨fun x _ => rep ht _, ?_, ?_⟩
  · intro x hx y hy h
    have he : a*x ≡ a*y [ZMOD t] := Int.ModEq.add_right_cancel' F h
    have h' := he.mul_left k
    rw [← mul_assoc, ← mul_assoc] at h'
    apply digit.unique (n := t) hx hy
    simpa only [one_mul] using ((hk.mul_right x).symm.trans (h'.trans (hk.mul_right y)))
  · intro y hy
    refine ⟨(k*(y-F)) % t, rep ht _, ?_⟩
    have he := (Int.mod_modEq (k*(y-F)) t).mul_left a
    rw [← mul_assoc a k, mul_comm a k] at he
    have h := (he.trans (hk.mul_right (y-F))).add_right F
    rw [one_mul, sub_add_cancel] at h
    exact digit.unique (rep ht _) hy ((Int.mod_modEq _ t).trans h)

theorem count_width {L D : ℤ} (hL : 0 < L) (hD : 0 ≤ D)
    (A : Finset ℤ) (label : ℤ → ℤ) (hi : Set.InjOn label A)
    (hw : ∀ x ∈ A, ∀ y ∈ A, L * (label x - label y) ≤ D+L) :
    (A.card : ℤ) * L ≤ D + 2*L := by
  rcases eq_empty_or_nonempty A with h | h
  · rw [h,card_empty,Nat.cast_zero,zero_mul]
    omega
  obtain ⟨x,hx,hmax⟩ := A.exists_max_image label h
  obtain ⟨y,hy,hmin⟩ := A.exists_min_image label h
  have hsub : A.image label ⊆ Icc (label y) (label x) := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact mem_Icc.mpr ⟨hmin z hz,hmax z hz⟩
  have hc : ((A.image label).card : ℤ) ≤ ((Icc (label y) (label x)).card : ℤ) :=
    by exact_mod_cast card_le_card hsub
  have hxy := hmin x hx
  rw [card_image_of_injOn hi, Int.card_Icc_of_le _ _ (by omega)] at hc
  linarith only [hw x hx y hy,mul_le_mul_of_nonneg_right hc hL.le]

theorem arc_count {t R H d : ℤ} (ht : 0 < t) (hR : 0 < R)
    (hf : H = t*t*R) (hd : 0 ≤ d) (A : Finset ℤ) (high S : ℤ → ℤ)
    (hx : ∀ x ∈ A, digit t x)
    (hinj : ∀ x ∈ A, ∀ y ∈ A, high x ≡ high y [ZMOD t] → x = y)
    (hs : ∀ x ∈ A, ∀ y ∈ A, S x - S y =
      R*(x + t*high x) - R*(y + t*high y))
    (hbad : ∀ x ∈ A, ¬center H d (S x % H)) :
    (A.card : ℤ) * H ≤ 2*d*t + 2*H := by
  have hH : 0 < H := hf.symm ▸ mul_pos (mul_pos ht ht) hR
  let n := fun x => S x / H + if S x % H < d then (0 : ℤ) else 1
  let label := fun x => high x - t*n x
  have hb (x : ℤ) (h : x ∈ A) : -d ≤ S x - H*n x ∧ S x - H*n x < d := by
    have hg := hbad x h
    have hm := rep hH (S x)
    have he := Int.emod_add_mul_ediv (S x) H
    unfold center at hg
    unfold digit at hm
    unfold n
    split <;> rw [mul_add] <;> simp only [mul_zero, mul_one] <;> omega
  have hi : Set.InjOn label A := by
    intro x hx' y hy' e
    apply hinj x hx' y hy'
    have h : label x ≡ label y [ZMOD t] := congrArg (fun a => a % t) e
    unfold label at h
    simpa only [Int.sub_modulus_mul_modEq_iff,Int.modEq_sub_modulus_mul_iff] using h
  have hw : ∀ x ∈ A, ∀ y ∈ A, t*R * (label x - label y) ≤ 2*d+t*R := by
    intro x hx' y hy'
    have h₁ := (hb x hx').2
    have h₂ := (hb y hy').1
    have h₃ := mul_le_mul_of_nonneg_left
      (show y-x ≤ t by have := (hx x hx').1; have := (hx y hy').2; omega) hR.le
    rw [hf] at h₁ h₂
    unfold label
    linarith only [h₁,h₂,h₃,hs x hx' y hy']
  have hc := count_width (mul_pos ht hR) (by omega : 0 ≤ 2*d) A label hi hw
  rw [hf]
  linarith only [mul_le_mul_of_nonneg_right hc ht.le]

variable {ι V E : Type} [Fintype ι] {p : Scheme ι V E}

theorem y_count (hp : p.Valid) (i : V) (u : ι) (d : ℤ) (hmargin : 0 ≤ d)
    (hunit : ∃ k, k * p.a i u ≡ 1 [ZMOD p.t u]) (D : Finset ℤ) (f : ℤ → Word ι)
    (hd : ∀ z ∈ D, digit (p.t u) z) (hx : ∀ z ∈ D, (f z).x u = z)
    (hv : ∀ z ∈ D, ∀ w ∈ D, (f z).v = (f w).v)
    (hother : ∀ z ∈ D, ∀ w ∈ D, ∀ j, j ≠ u → (f z).x j = (f w).x j) :
    ((D.filter fun z => ¬center p.H d (p.Y i (f z))).card : ℝ) ≤
      2 * d * p.t u / p.H + 2 := by
  let A := D.filter fun z => ¬center p.H d (p.Y i (f z))
  let b := fun z => p.high i (f z) u % p.t u
  let S := fun z => ∑ j, p.R j * p.w i (f z) j
  have sub : A ⊆ D := filter_subset _ _
  have hi : ∀ z ∈ A, ∀ w ∈ A, b z ≡ b w [ZMOD p.t u] → z = w := by
    intro z hz w hw h
    have he : b z = b w := digit.unique (rep (hp.ht u) _) (rep (hp.ht u) _) h
    unfold b high at he
    rw [hx z (sub hz),hx w (sub hw),hv z (sub hz) w (sub hw)] at he
    exact (high_permutation (hp.ht u) hunit (p.shift i u (f w).v)).injOn
      (hd z (sub hz)) (hd w (sub hw)) he
  have hs : ∀ z ∈ A, ∀ w ∈ A, S z - S w =
      p.R u*(z + p.t u*b z) - p.R u*(w + p.t u*b w) := by
    intro z hz w hw
    have h := weighted u (fun j => p.R j * p.w i (f z) j) (fun j => p.R j * p.w i (f w) j)
      (by
        intro j hj
        unfold Scheme.w high
        rw [hv z (sub hz) w (sub hw),hother z (sub hz) w (sub hw) j hj])
    change S z - S w = p.R u*((f z).x u + p.t u*b z) - p.R u*((f w).x u + p.t u*b w) at h
    rwa [hx z (sub hz),hx w (sub hw)] at h
  have h := arc_count (hp.ht u) (hp.hR u) (hp.factor u) hmargin A b S
    (fun z hz => hd z (sub hz)) hi hs (fun _ hz => (mem_filter.mp hz).2)
  have hc : (A.card : ℝ) * p.H ≤ 2 * (d : ℝ) * p.t u + 2 * p.H := by exact_mod_cast h
  apply sub_le_iff_le_add.mp
  apply (le_div_iff₀ (show (0 : ℝ) < p.H by exact_mod_cast hp.hH)).mpr
  change ((A.card : ℝ) - 2) * p.H ≤ _
  linarith only [hc]

theorem y_count_slot (hp : p.Valid) (i : V) (u s : ι)
    (hunit : ∃ k, k * p.a i u ≡ 1 [ZMOD p.t u]) (D : Finset ℤ) (f : ℤ → Word ι)
    (hd : ∀ z ∈ D, digit (p.t u) z) (hx : ∀ z ∈ D, (f z).x u = z)
    (hv : ∀ z ∈ D, ∀ w ∈ D, (f z).v = (f w).v)
    (hother : ∀ z ∈ D, ∀ w ∈ D, ∀ j, j ≠ u → (f z).x j = (f w).x j) :
    ((D.filter fun z => ¬center p.H (p.R s * p.T s) (p.Y i (f z))).card : ℝ) ≤
      2 * (p.t u : ℝ) / p.Q s + 2 := by
  have hRT := mul_pos (hp.hR s) (hp.hT s)
  refine (y_count hp i u _ hRT.le hunit D f hd hx hv hother).trans ?_
  apply add_le_add_left
  apply (div_le_div_iff₀ (show (0:ℝ) < p.H by exact_mod_cast hp.hH)
    (show (0:ℝ) < p.Q s by exact_mod_cast hp.hQ s)).mpr
  have h : p.R s * p.T s * p.Q s ≤ p.H := by
    rw [hp.factor s]
    have h₁ : 1 ≤ p.t s := hp.ht s
    have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_pos (hp.ht s) (hp.hR s)).le
    unfold t at h₂ ⊢
    linarith only [h₂]
  have hc : ((p.R s * p.T s : ℤ) : ℝ) * p.Q s ≤ p.H := by exact_mod_cast h
  have hu : 0 ≤ 2 * (p.t u : ℝ) := by
    have : (0 : ℝ) < p.t u := by exact_mod_cast hp.ht u
    positivity
  linarith only [mul_le_mul_of_nonneg_left hc hu]

end Erdos840.Bins

end PartBins

section PartMargins

open Finset
open scoped Classical
open Erdos840.Encoding Erdos840.Encoding.Scheme
noncomputable section
namespace Erdos840.Margins

private theorem interval_size {a b : ℤ} (h : a ≤ b) :
    (#(Ico a b) : ℝ) = (b : ℝ) - a := by
  exact_mod_cast Int.card_Ico_of_le a b h

private theorem small_diameter {D : Finset ℤ} {d : ℤ} (hd : 0 ≤ d)
    (h : ∀ x ∈ D, ∀ y ∈ D, x - y < d) : (#D : ℝ) ≤ d := by
  rcases D.eq_empty_or_nonempty with he | hn
  · rw [he, card_empty, Nat.cast_zero]
    exact_mod_cast hd
  let y := D.min' hn
  have hy : y ∈ D := D.min'_mem hn
  have hs : D ⊆ Ico y (y+d) := by
    intro x hx
    have hxy := h x hx y hy
    exact mem_Ico.mpr ⟨D.min'_le _ hx, by omega⟩
  have hc : (#D : ℝ) ≤ #(Ico y (y+d)) := by exact_mod_cast card_le_card hs
  rwa [interval_size (by omega), Int.cast_add, add_sub_cancel_left] at hc

private theorem fiber_bound (D J : Finset ℤ) (f : ℤ → ℤ) (a : ℝ)
    (hf : ∀ z ∈ D, f z ∈ J)
    (ha : ∀ j ∈ J, (#{z ∈ D | f z = j} : ℝ) ≤ a) :
    (#D : ℝ) ≤ #J * a := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := J) (s := D) (fun _ hz => hf _ hz),
    Nat.cast_sum]
  exact (sum_le_sum ha).trans_eq (by simp)

private theorem two_parts {D L R : Finset ℤ} {a : ℝ}
    (hs : D ⊆ L ∪ R) (hl : (#L : ℝ) ≤ a) (hr : (#R : ℝ) ≤ a) :
    (#D : ℝ) ≤ 2 * a := by
  rw [two_mul]
  apply le_trans _ (add_le_add hl hr)
  exact_mod_cast (card_le_card hs).trans (card_union_le L R)

theorem center_count (D : Finset ℤ) {t a : ℤ} (ha : 0 ≤ a)
    (hd : ∀ z ∈ D, digit t z) : (#{z ∈ D | ¬ center t a z} : ℝ) ≤ 2 * a := by
  apply two_parts (L := Ico 0 a) (R := Ico (t-a) t)
  · intro z hz
    obtain ⟨hz,hc⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := hd z hz
    simp only [mem_union,mem_Ico]
    unfold center at hc
    omega
  · rw [interval_size ha, Int.cast_zero, sub_zero]
  · rw [interval_size (by omega),Int.cast_sub]
    linarith

variable {ι V E : Type} {p : Scheme ι V E}

private theorem bin_range (h : p.Valid) (z : Word ι) (u : ι)
    (hz : digit (p.t u) (z.x u)) : digit p.q (p.bin z u) := by
  exact ⟨(Int.ediv_nonneg_iff_of_pos (h.ht u)).mpr (mul_nonneg h.hq.le hz.1),
    (Int.ediv_lt_iff_lt_mul (h.ht u)).mpr (mul_lt_mul_of_pos_left hz.2 h.hq)⟩

private theorem in_bin (h : p.Valid) (z : Word ι) (u : ι) (j : ℤ)
    (hz : p.bin z u = j) :
    j * p.t u ≤ p.q * z.x u ∧ p.q * z.x u < (j+1) * p.t u := by
  rw [add_mul,one_mul]
  exact (Int.ediv_eq_iff_of_pos (h.ht u)).mp hz

private theorem grid_fiber (h : p.Valid) (u : ι) (hK : 0 ≤ p.K u)
    (D : Finset ℤ) (f : ℤ → Word ι) (j : ℤ) (hj : digit p.q j)
    (hx : ∀ z ∈ D, (f z).x u = z) (hb : ∀ z ∈ D, p.bin (f z) u = j)
    (hbad : ∀ z ∈ D, ¬ p.safeBin (f z) u) :
    (#D : ℝ) ≤ 8 * p.K u := by
  let L := D.filter fun z => p.q * (z-4*p.K u) < j * p.t u
  let R := D.filter fun z => (j+1) * p.t u ≤ p.q * (z+4*p.K u)
  have hlim (z) (hz : z ∈ D) :
      j * p.t u ≤ p.q * z ∧ p.q * z < (j+1) * p.t u := by
    simpa only [hx z hz] using in_bin h (f z) u j (hb z hz)
  have hs : D ⊆ L ∪ R := by
    intro z hz
    by_contra hn
    simp only [L,R,mem_union,mem_filter,hz,true_and,not_or,not_lt,not_le] at hn
    have hlo := (mul_nonneg hj.1 (h.ht u).le).trans hn.1
    have hhi := hn.2.trans_le (mul_le_mul_of_nonneg_right
      (show j+1 ≤ p.q from hj.2) (h.ht u).le)
    apply hbad z hz
    unfold safeBin
    rw [hx z hz,hb z hz]
    refine ⟨?_,(mul_lt_mul_iff_right₀ h.hq).mp hhi,hn⟩
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left h.hq).mp hlo)
  have hL : (#L : ℝ) ≤ ((4*p.K u : ℤ) : ℝ) := by
    apply small_diameter (by omega)
    intro x hx y hy
    obtain ⟨_,hx'⟩ := mem_filter.mp hx
    have hy' := (hlim y (mem_filter.mp hy).1).1
    have := (mul_lt_mul_iff_right₀ h.hq).mp (hx'.trans_le hy')
    omega
  have hR : (#R : ℝ) ≤ ((4*p.K u : ℤ) : ℝ) := by
    apply small_diameter (by omega)
    intro x hx y hy
    obtain ⟨_,hy'⟩ := mem_filter.mp hy
    have hx' := (hlim x (mem_filter.mp hx).1).2
    have := (mul_lt_mul_iff_right₀ h.hq).mp (hx'.trans_le hy')
    omega
  apply (two_parts hs hL hR).trans_eq
  push_cast
  ring

theorem grid_count (h : p.Valid) (u : ι) (hK : 0 ≤ p.K u)
    (D : Finset ℤ) (f : ℤ → Word ι) (hd : ∀ z ∈ D, digit (p.t u) z)
    (hx : ∀ z ∈ D, (f z).x u = z) :
    (#{z ∈ D | ¬ p.safeBin (f z) u} : ℝ) ≤ 8 * p.q * p.K u := by
  have hq : (#(Ico 0 p.q) : ℝ) = p.q := by rw [interval_size h.hq.le]; simp
  apply le_trans (b := (#(Ico 0 p.q) : ℝ) * (8 * p.K u))
  · apply fiber_bound _ _ (fun z => p.bin (f z) u)
    · intro z hz
      have hz' := (mem_filter.mp hz).1
      exact mem_Ico.mpr (bin_range h _ _ (by rw [hx z hz']; exact hd _ hz'))
    · intro j hj
      refine grid_fiber h u hK _ f j (mem_Ico.mp hj) ?_ ?_ ?_
      · exact fun z hz => hx z (mem_filter.mp (mem_filter.mp hz).1).1
      · exact fun _ hz => (mem_filter.mp hz).2
      · exact fun _ hz => (mem_filter.mp (mem_filter.mp hz).1).2
  · rw [hq]
    exact le_of_eq (by ring)

variable [Fintype ι]

private theorem checksum_bin (h : p.Valid) (e : E) (x y : Word ι)
    (hx : digit (p.t (p.slot e)) (x.x (p.slot e)))
    (hy : digit (p.t (p.slot e)) (y.x (p.slot e)))
    (he : ∀ j, j ≠ p.slot e → x.x j = y.x j)
    (hz : p.Z (p.left e) x = p.Z (p.left e) y) :
    p.bin x (p.slot e) = p.bin y (p.slot e) := by
  apply (bin_range h _ _ hx).unique (bin_range h _ _ hy)
  have hw := weighted (p.slot e) (fun j => p.flag (p.left e) j * p.bin y j)
    (fun j => p.flag (p.left e) j * p.bin x j)
    (fun j hj => by simp only [bin,he j hj])
  rw [h.leftFlag,one_mul,one_mul] at hw
  rw [Int.modEq_iff_dvd,← hw]
  exact Int.modEq_iff_dvd.mp hz

theorem checksum_fiber (h : p.Valid) (e : E) (D : Finset ℤ) (f : ℤ → Word ι)
    (hd : ∀ z ∈ D, digit (p.t (p.slot e)) z)
    (hx : ∀ z ∈ D, (f z).x (p.slot e) = z)
    (ho : ∀ z ∈ D, ∀ w ∈ D, ∀ j, j ≠ p.slot e → (f z).x j = (f w).x j)
    (hz : ∀ z ∈ D, ∀ w ∈ D, p.Z (p.left e) (f z) = p.Z (p.left e) (f w)) :
    (#D : ℝ) ≤ (p.t (p.slot e) : ℝ) / p.q + 1 := by
  let t := p.t (p.slot e)
  have ht : 0 < t := h.ht _
  have hq : (0 : ℝ) < p.q := by exact_mod_cast h.hq
  have hh : 0 ≤ t / p.q := (Int.ediv_nonneg_iff_of_pos h.hq).mpr ht.le
  apply le_trans (b := ((t / p.q + 1 : ℤ) : ℝ))
  · apply small_diameter (by omega)
    intro x hxd y hyd
    have he := checksum_bin h e (f x) (f y)
      (by rw [hx x hxd]; exact hd _ hxd) (by rw [hx y hyd]; exact hd _ hyd)
      (ho x hxd y hyd) (hz x hxd y hyd)
    have h₁ := (in_bin h _ _ _ he).2
    have h₂ := (in_bin h (f y) (p.slot e) _ rfl).1
    rw [hx x hxd] at h₁
    rw [hx y hyd] at h₂
    have : x-y ≤ t/p.q := (Int.le_ediv_iff_mul_le h.hq).mpr (by
      unfold t
      linarith only [h₁,h₂])
    omega
  · rw [Int.cast_add,Int.cast_one]
    apply add_le_add_left
    rw [le_div_iff₀ hq]
    exact_mod_cast (Int.le_ediv_iff_mul_le h.hq).mp (le_refl (t/p.q))

theorem checksum_count (h : p.Valid) (e : E) (D : Finset ℤ) (f : ℤ → Word ι)
    (hd : ∀ z ∈ D, digit (p.t (p.slot e)) z)
    (hx : ∀ z ∈ D, (f z).x (p.slot e) = z)
    (ho : ∀ z ∈ D, ∀ w ∈ D, ∀ j, j ≠ p.slot e → (f z).x j = (f w).x j) :
    (#{z ∈ D | ¬ (4 ≤ p.Z (p.left e) (f z) ∧
      p.Z (p.left e) (f z) + 4 ≤ p.q)} : ℝ) ≤
      8 * ((p.t (p.slot e) : ℝ) / p.q + 1) := by
  let J := (Ico 0 p.q).filter fun z => ¬ center p.q 4 z
  have hJ : (#J : ℝ) ≤ 8 := by
    have := center_count (Ico 0 p.q) (t := p.q) (a := 4) (by decide)
      (fun _ hz => mem_Ico.mp hz)
    norm_num at this
    unfold J
    exact_mod_cast this
  apply le_trans (b := (#J : ℝ) * ((p.t (p.slot e) : ℝ) / p.q + 1))
  · apply fiber_bound _ _ (fun z => p.Z (p.left e) (f z))
    · intro z hz
      refine mem_filter.mpr ⟨mem_Ico.mpr (rep h.hq _),?_⟩
      exact fun hc => (mem_filter.mp hz).2 ⟨hc.1,hc.2.le⟩
    · intro j _
      refine checksum_fiber h e _ f ?_ ?_ ?_ ?_
      · exact fun z hz => hd z (mem_filter.mp (mem_filter.mp hz).1).1
      · exact fun z hz => hx z (mem_filter.mp (mem_filter.mp hz).1).1
      · exact fun z hz w hw => ho z (mem_filter.mp (mem_filter.mp hz).1).1
          w (mem_filter.mp (mem_filter.mp hw).1).1
      · exact fun z hz w hw => (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
  · have ht := h.ht (p.slot e)
    have hq := h.hq
    exact mul_le_mul_of_nonneg_right hJ (by positivity)

section Union

variable {α : Type} {D : Finset α} {P Q : α → Prop} {a b : ℝ}

def Cost (D : Finset α) (P : α → Prop) (a : ℝ) : Prop :=
  (#{z ∈ D | ¬ P z} : ℝ) ≤ a * #D

theorem Cost.conj (hp : Cost D P a) (hq : Cost D Q b) :
    Cost D (fun z => P z ∧ Q z) (a + b) := by
  unfold Cost at *
  rw [add_mul]
  apply le_trans _ (add_le_add hp hq)
  have hs : {z ∈ D | ¬ (fun w => P w ∧ Q w) z} ⊆ {z ∈ D | ¬ P z} ∪ {z ∈ D | ¬ Q z} := by
    intro z hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    simp only [mem_union, mem_filter, hz, true_and]
    by_cases hP : P z
    · exact .inr fun hQ => h ⟨hP,hQ⟩
    · exact .inl hP
  have ht := (card_le_card hs).trans (card_union_le _ _)
  norm_cast
  convert ht using 1
  congr

theorem Cost.all (A : ι → α → Prop) (c : ι → ℝ) (h : ∀ j, Cost D (A j) (c j)) :
    Cost D (fun z => ∀ j, A j z) (∑ j, c j) := by
  let F := fun j => D.filter fun z => ¬ A j z
  have hs : {z ∈ D | ¬ ∀ j, A j z} ⊆ univ.biUnion F := by
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨j,hj⟩ := not_forall.mp hz'
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hz,hj⟩⟩
  unfold Cost
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum (s := univ) (fun j _ => show (#(F j) : ℝ) ≤ _ from h j))
  have ht := (card_le_card hs).trans (card_biUnion_le (t := F))
  norm_cast
  convert ht using 1
  congr

theorem Cost.pair (hp : Cost D P a) (hq : Cost D Q b) :
    Cost (D ×ˢ D) (fun z => P z.1 ∧ Q z.2) (a + b) := by
  apply Cost.conj
  · unfold Cost
    rw [filter_product_left (fun z => ¬ P z),card_product,card_product,Nat.cast_mul,Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)
  · unfold Cost
    rw [filter_product_right (fun z => ¬ Q z),card_product,card_product,Nat.cast_mul,Nat.cast_mul,
      mul_left_comm b]
    exact mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)

theorem Cost.lower (hp : Cost D P a) (Q : α → Prop)
    (h : ∀ z ∈ D, P z → Q z) :
    (1 - a) * (#D : ℝ) ≤ #{z ∈ D | Q z} := by
  have hs : {z ∈ D | ¬ Q z} ⊆ {z ∈ D | ¬ P z} := by
    intro z hz
    obtain ⟨hz,hq⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,fun hP => hq (h z hz hP)⟩
  have hc : (#{z ∈ D | ¬ Q z} : ℝ) ≤ #{z ∈ D | ¬ P z} := by
    exact_mod_cast card_le_card hs
  have he : (#{z ∈ D | Q z} : ℝ) + #{z ∈ D | ¬ Q z} = #D := by
    exact_mod_cast card_filter_add_card_filter_not (s := D) Q
  linarith only [he,hc.trans hp]

private theorem resample (D : Finset α) (n : ℤ) (hn : 0 < n)
    (get : α → ℤ) (put : α → ℤ → α)
    (hget : ∀ z ∈ D, digit n (get z))
    (hput : ∀ z ∈ D, ∀ k, digit n k → put z k ∈ D)
    (hback : ∀ z k, put (put z k) (get z) = z)
    (hread : ∀ z k, get (put z k) = k)
    (P : α → Prop) (a : ℝ)
    (hf : ∀ z ∈ D, (#{k ∈ Ico 0 n | ¬ P (put z k)} : ℝ) ≤ a) :
    Cost D P (a / n) := by
  let F := (D ×ˢ Ico 0 n).filter fun z => ¬ P (put z.1 z.2)
  let swap := fun z : α × ℤ => (put z.1 z.2,get z.1)
  have hi : Function.Involutive swap := by
    rintro ⟨z,k⟩
    simp only [swap,hback,hread]
  have hc : #({z ∈ D | ¬ P z} ×ˢ Ico 0 n) ≤ #F := by
    apply card_le_card_of_injOn swap _ hi.injective.injOn
    rintro ⟨z,k⟩ h
    obtain ⟨hz,hk⟩ := mem_product.mp h
    obtain ⟨hz,hp⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_product.mpr
      ⟨hput z hz k (mem_Ico.mp hk),mem_Ico.mpr (hget z hz)⟩,?_⟩
    simpa only [swap,hback] using hp
  have hr : (#{z ∈ D | ¬ P z} : ℝ) * #(Ico 0 n) ≤ #F := by
    rw [card_product] at hc
    exact_mod_cast hc
  rw [interval_size hn.le, Int.cast_zero, sub_zero] at hr
  have hF : (#F : ℝ) ≤ #D * a := by
    unfold F
    rw [natCast_card_filter,sum_product]
    apply le_trans (b := ∑ _z ∈ D, a)
    · refine sum_le_sum fun z hz => ?_
      rw [← natCast_card_filter]
      exact hf z hz
    · simp
  unfold Cost
  rw [div_mul_eq_mul_div,le_div_iff₀ (show (0:ℝ) < n by exact_mod_cast hn),mul_comm a]
  exact hr.trans hF

end Union

def err (p : Scheme ι V E) (u s : ι) : ℝ :=
  40 / (p.b : ℝ) + 8 / (p.Q s : ℝ) + 16 * (∑ j, (p.q : ℝ) * p.K j / p.t j) +
    8 / (p.q : ℝ) + 8 / (p.t s : ℝ) + 4 / (p.t u : ℝ)

private def replaceDigit (u : ι) (z : Word ι) (k : ℤ) : Word ι :=
  ⟨z.v,fun j => if j = u then k else z.x j⟩

omit [Fintype ι] in
private theorem replace_same (u : ι) (z : Word ι) (k : ℤ) :
    (replaceDigit u z k).x u = k := by simp [replaceDigit]

omit [Fintype ι] in
private theorem replace_other (u : ι) (z : Word ι) (k k' : ℤ)
    (j : ι) (hj : j ≠ u) :
    (replaceDigit u z k).x j = (replaceDigit u z k').x j := by simp [replaceDigit,hj]

section WholeBox
variable (h : p.Valid) (D : Finset (Word ι))
  (hD : ∀ z, z ∈ D ↔ digit p.b z.v ∧ ∀ j, digit (p.t j) (z.x j))

include h hD

omit [Fintype ι] in
private theorem sample_x (u : ι) (P : Word ι → Prop) (a : ℝ)
    (hf : ∀ z ∈ D, (#{k ∈ Ico 0 (p.t u) | ¬ P (replaceDigit u z k)} : ℝ) ≤ a) :
    Cost D P (a / p.t u) := by
  refine resample D (p.t u) (h.ht u) (fun z => z.x u) (replaceDigit u)
    (fun z hz => ((hD z).mp hz).2 u) ?_ ?_ (replace_same u) P a hf
  · intro z hz k hk
    obtain ⟨hv,hx⟩ := (hD z).mp hz
    refine (hD _).mpr ⟨hv,?_⟩
    intro j
    by_cases e : j = u
    · subst j
      rwa [replace_same]
    · simpa only [replaceDigit, ite_eq_right e] using hx j
  · rintro ⟨v,x⟩ k
    unfold replaceDigit
    congr 1
    funext j
    by_cases e : j = u <;> simp [e]

omit [Fintype ι] in
private theorem sample_v :
    Cost D (fun z => center p.b 10 z.v) (20 / p.b) := by
  refine resample D p.b h.hb Word.v (fun z k => ⟨k,z.x⟩)
    (fun z hz => ((hD z).mp hz).1) ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    _ 20 ?_
  · intro z hz k hk
    exact (hD _).mpr ⟨hk,((hD z).mp hz).2⟩
  · intro z _
    have hh := center_count (Ico 0 p.b) (t := p.b) (a := 10) (by decide)
      (fun _ hk => mem_Ico.mp hk)
    rw [show (2 : ℝ) * ((10 : ℤ) : ℝ) = 20 by norm_num] at hh
    exact hh

private theorem sample_grid (hK : ∀ j, 0 ≤ p.K j) :
    Cost D (fun z => ∀ j, p.safeBin z j) (8 * (∑ j, (p.q : ℝ)*p.K j / p.t j)) := by
  rw [mul_sum]
  refine Cost.all (fun j z => p.safeBin z j) _ ?_
  intro j
  rw [← mul_div_assoc,← mul_assoc]
  refine sample_x h D hD j _ _ ?_
  intro z _
  exact grid_count h j (hK j) _ (replaceDigit j z) (fun _ hk => mem_Ico.mp hk)
    (fun k _ => replace_same _ _ _)

omit [Fintype ι] in
private theorem sample_center (s : ι) :
    Cost D (fun z => center (p.t s) (p.T s) (z.x s)) (2 / p.Q s) := by
  have ht : (0 : ℝ) < p.T s := by exact_mod_cast h.hT s
  have he : (2 : ℝ) / p.Q s = (2 * p.T s) / p.t s := by
    unfold t
    rw [Int.cast_mul,mul_div_mul_right _ _ ht.ne']
  rw [he]
  refine sample_x h D hD s _ _ ?_
  intro z _
  have hh := center_count (Ico 0 (p.t s)) (t := p.t s) (h.hT s).le
    (fun _ hk => mem_Ico.mp hk)
  simpa only [replace_same] using hh

private theorem sample_checksum (e : E) :
    Cost D (fun z => 4 ≤ p.Z (p.left e) z ∧ p.Z (p.left e) z + 4 ≤ p.q)
      (8 / p.q + 8 / p.t (p.slot e)) := by
  have ht : (0 : ℝ) < p.t (p.slot e) := by exact_mod_cast h.ht _
  have hq : (0 : ℝ) < p.q := by exact_mod_cast h.hq
  have he : (8 : ℝ) / p.q + 8 / p.t (p.slot e) =
      8 * ((p.t (p.slot e) : ℝ) / p.q + 1) / p.t (p.slot e) := by
    field_simp
  rw [he]
  refine sample_x h D hD (p.slot e) _ _ ?_
  intro z _
  have hh := checksum_count h e (Ico 0 (p.t (p.slot e))) (replaceDigit (p.slot e) z)
    (fun _ hk => mem_Ico.mp hk) (fun _ _ => replace_same _ _ _)
    (fun k _ k' _ => replace_other _ _ k k')
  convert hh using 1
  congr

private theorem sample_Y (u s : ι) (i : V) (hu : ∃ k, k * p.a i u ≡ 1 [ZMOD p.t u]) :
    Cost D (fun z => center p.H (p.R s * p.T s) (p.Y i z)) (2 / p.Q s + 2 / p.t u) := by
  have ht : (0 : ℝ) < p.t u := by exact_mod_cast h.ht _
  have hQ : (0 : ℝ) < p.Q s := by exact_mod_cast h.hQ _
  have he : (2 : ℝ) / p.Q s + 2 / p.t u =
      (2 * (p.t u : ℝ) / p.Q s + 2) / p.t u := by
    field_simp
  rw [he]
  refine sample_x h D hD u _ _ ?_
  intro z _
  exact Erdos840.Bins.y_count_slot h i u s hu _ (replaceDigit u z)
    (fun _ hk => mem_Ico.mp hk) (fun _ _ => replace_same _ _ _) (fun _ _ _ _ => rfl)
    (fun k _ k' _ => replace_other _ _ k k')

theorem kept_card (u : ι) (hK : ∀ j, 0 ≤ p.K j)
    (hu : ∀ i, ∃ k, k * p.a i u ≡ 1 [ZMOD p.t u]) (e : E) :
    (1 - err p u (p.slot e)) * (D.card : ℝ)^2 ≤
      (((D ×ˢ D).filter fun xy => p.Kept e xy.1 xy.2).card : ℝ) := by
  have base := ((sample_v h D hD).conj (sample_grid h D hD hK)).conj
    (sample_center h D hD (p.slot e))
  have left := (base.conj (sample_Y h D hD u (p.slot e) (p.left e) (hu _))).conj
    (sample_checksum h D hD e)
  have right := base.conj (sample_Y h D hD u (p.slot e) (p.right e) (hu _))
  have hb := (left.pair right).lower (fun xy => p.Kept e xy.1 xy.2) (by
    rintro ⟨x,y⟩ hxy ⟨⟨⟨⟨⟨vx,gx⟩,nx⟩,ax⟩,cz⟩,⟨⟨⟨vy,gy⟩,ny⟩,ay⟩⟩
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    refine ⟨?_,?_,((hD x).mp hx).2,((hD y).mp hy).2,
      (fun j _ => ⟨gx j,gy j⟩),nx,ny,cz,ax,ay⟩
    · unfold center at vx
      omega
    · unfold center at vy
      omega)
  rw [card_product,Nat.cast_mul] at hb
  apply le_trans _ hb
  unfold err
  exact le_of_eq (by ring)

end WholeBox

theorem err_bound (h : p.Valid) (u s : ι) (n : ℕ) (hn : 0 < n)
    (hK : ∀ j, 0 ≤ p.K j) (hb : (n:ℤ) ≤ p.b) (hQ : (n:ℤ) ≤ p.Q s)
    (hT : ∀ j, (n:ℤ)*p.q*(p.K j+1) ≤ p.T j) :
    err p u s ≤ (68 + 16 * Fintype.card ι : ℝ) / n := by
  have hn' : (0:ℝ) < n := by positivity
  have hq : (n:ℤ) ≤ p.q := hQ.trans (h.qmax s)
  have h₁ (j : ι) : (n:ℤ)*p.q*p.K j + n ≤ p.t j := by
    have hm := mul_le_mul_of_nonneg_left (show 1 ≤ p.q from h.hq) (Int.natCast_nonneg n)
    have ht := mul_le_mul_of_nonneg_right (show 1 ≤ p.Q j from h.hQ j) (h.hT j).le
    unfold t
    linarith only [hm,ht,hT j]
  have h₂ (j : ι) : (n:ℤ) ≤ p.t j := by
    have := mul_nonneg (mul_nonneg (Int.natCast_nonneg n) h.hq.le) (hK j)
    linarith only [this,h₁ j]
  have hd (b : ℤ) (hl : (n:ℤ) ≤ b) : (1:ℝ)/b ≤ 1/n :=
    one_div_le_one_div_of_le hn' (by exact_mod_cast hl)
  have hg (j : ι) : (p.q:ℝ)*p.K j/p.t j ≤ 1/(n:ℝ) := by
    rw [div_le_div_iff₀ (show (0:ℝ) < p.t j by exact_mod_cast h.ht j) hn',one_mul]
    have ht : p.q*p.K j*(n:ℤ) ≤ p.t j := by
      linarith only [h₁ j, Int.natCast_nonneg n]
    exact_mod_cast ht
  have hs : (∑ j, (p.q:ℝ)*p.K j/p.t j) ≤ (Fintype.card ι:ℝ) * (1/n) := by
    apply (sum_le_sum (s:=univ) (fun j _ => hg j)).trans_eq
    simp
  unfold err
  simp only [div_eq_mul_inv,one_mul] at hd hs ⊢
  linarith only [hd _ hb,hd _ hQ,hd _ hq,hd _ (h₂ s), hd _ (h₂ u),hs]

theorem kept_bound (h : p.Valid) (u : ι) (n : ℕ) (hn : 0 < n)
    (hK : ∀ j, 0 ≤ p.K j) (hu : ∀ i, ∃ k, k * p.a i u ≡ 1 [ZMOD p.t u])
    (hb : (n:ℤ) ≤ p.b) (hT : ∀ j, (n:ℤ)*p.q*(p.K j+1) ≤ p.T j)
    (e : E) (hQ : (n:ℤ) ≤ p.Q (p.slot e)) :
    (1 - (68 + 16 * (Fintype.card ι:ℝ)) / n) * (p.fiber:ℝ)^2 ≤
      ((p.kept e).card:ℝ) := by
  have hc := kept_card h p.box (fun _ => mem_box) u hK hu e
  rw [card_box] at hc
  exact le_trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (err_bound h u (p.slot e) n hn hK hb hQ hT) 1) (sq_nonneg _)) hc

end Erdos840.Margins
end

end PartMargins

section PartStage

namespace Erdos840.Stage

theorem progression {r : ℝ} (hr : 0 < r) (ha : GraphApprox r) : Progression r := by
  apply progression_of_bounds hr ha
  · intro ι V E f p h e g x y X Y' k l heq
    exact Encoding.Scheme.injective h k l heq
  · intro ι V E f p h u n hn hK hu hb hT e hQ
    exact Margins.kept_bound h u n hn hK hu hb hT e hQ

end Erdos840.Stage

end PartStage

namespace Erdos840

theorem digit_systems (T : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Chip.Available T ε :=
  Chip.available_of_singletons hε (fun hδ i j hij => Chip.single hδ i j hij)

theorem profile_progression (B : ℕ) (r : ℝ) (X : Type) [Fintype X]
    (hB : 0 < B) (hr : 0 < r) (w : Profile B r X) :
    Progression (2 / ((B : ℝ) * r)) :=
  Stage.progression (by positivity)
    (Asymptotic.graphApprox hB hr (Asymptotic.laws_of_available w hr digit_systems))

end Erdos840
