import Conjectures.Erdos.P840.Selection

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

section PartEncoding

open Finset
namespace Erdos840.Encoding
open Erdos840.Decoder

def digit (n z : ℤ) := 0 ≤ z ∧ z < n
def bit (z : ℤ) := 0 ≤ z ∧ z ≤ 1

theorem rep {n : ℤ} (hn : 0 < n) (z : ℤ) : digit n (z % n) :=
  ⟨Int.emod_nonneg _ hn.ne',Int.emod_lt_of_pos _ hn⟩

theorem carry {n x : ℤ} (hn : 0 < n) (hx : 0 ≤ x) (hu : x < 2*n) :
    bit (x/n) := by
  have h := (Int.ediv_eq_iff_of_pos hn).mp (rfl : x/n=x/n)
  constructor
  · by_contra! he
    have h1 := mul_le_mul_of_nonneg_right (show x/n ≤ -1 by omega) hn.le
    linarith
  · by_contra! he
    have h1 := mul_le_mul_of_nonneg_right (show 2 ≤ x/n by omega) hn.le
    linarith

theorem digit.unique {n x y : ℤ} (hx : digit n x) (hy : digit n y)
    (h : x ≡ y [ZMOD n]) : x = y := by
  change x % n = y % n at h
  rwa [Int.emod_eq_of_lt hx.1 hx.2, Int.emod_eq_of_lt hy.1 hy.2] at h

theorem weighted {ι : Type} [Fintype ι] (p : ι) (f g : ι → ℤ)
    (h : ∀ i, i ≠ p → f i = g i) :
    (∑ i, f i) - (∑ i, g i) = f p - g p := by
  classical
  rw [← sum_sub_distrib, sum_eq_single p]
  · intro i _ hne
    exact sub_eq_zero.mpr (h i hne)
  · simp

theorem modpart {m a b c d : ℤ} (hm : 0 < m)
    (h : a + m*b ≡ c + m*d [ZMOD m*m]) :
    a % m = c % m ∧ (a/m + b ≡ c/m + d [ZMOD m]) := by
  have he : a ≡ c [ZMOD m] := by
    have hb : m*b ≡ 0 [ZMOD m] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have hd : m*d ≡ 0 [ZMOD m] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    simpa only [add_zero] using ((Int.ModEq.refl a).add hb).symm.trans
      ((h.of_dvd (dvd_mul_right m m)).trans ((Int.ModEq.refl c).add hd))
  refine ⟨he, Int.ModEq.mul_left_cancel' hm.ne' ?_⟩
  have hr : a % m = c % m := he
  have hd := h.sub (Int.ModEq.refl (a % m))
  rw [show a+m*b-a % m = m*(a/m+b) by linarith [Int.emod_add_mul_ediv a m],
    show c+m*d-a % m = m*(c/m+d) by rw [hr]; linarith [Int.emod_add_mul_ediv c m]] at hd
  exact hd

theorem offset_change {n a b x y X Y L R c C i : ℤ}
    (hinv : i*(a-b) ≡ 1 [ZMOD n])
    (hs : x+y ≡ X+Y [ZMOD n])
    (hv : a*x+b*y+L+c ≡ a*X+b*Y+R+C [ZMOD n]) :
    X-x ≡ i*(L+c-(R+C)) [ZMOD n] := by
  have h : (a-b)*(X-x) ≡ L+c-(R+C) [ZMOD n] := by
    have eq := (hv.symm.sub (hs.symm.mul_left b)).sub (Int.ModEq.refl ((a-b)*x+R+C))
    convert eq using 1 <;> ring
  have hh := (hinv.mul_right (X-x)).symm
  rw [one_mul,mul_assoc] at hh
  exact hh.trans (h.mul_left i)

structure Word (ι : Type) where
  v : ℤ
  x : ι → ℤ

structure Scheme (ι V E : Type) where
  b : ℤ
  q : ℤ
  H : ℤ
  Q : ι → ℤ
  T : ι → ℤ
  R : ι → ℤ
  K : ι → ℤ
  row : V → ℤ
  a : V → ι → ℤ
  flag : V → ι → ℤ
  base : V → ι → ℤ
  left : E → V
  right : E → V
  slot : E → ι
  rank : E → ℤ

namespace Scheme
variable {ι V E : Type} (p : Scheme ι V E)

def t (u : ι) := p.Q u * p.T u
def rows (e : E) := p.row (p.left e) + p.row (p.right e)
def shift (i : V) (u : ι) (v : ℤ) := p.base i u + p.flag i u * v
def high (i : V) (z : Word ι) (u : ι) := p.a i u*z.x u + p.shift i u z.v
def w (i : V) (z : Word ι) (u : ι) :=
  z.x u + p.t u * (p.high i z u % p.t u)
def bin (z : Word ι) (u : ι) := (p.q * z.x u) / p.t u

structure Valid : Prop where
  hb : 0 < p.b
  hq : 0 < p.q
  hH : 0 < p.H
  hQ : ∀ u, 0 < p.Q u
  hT : ∀ u, 0 < p.T u
  hR : ∀ u, 0 < p.R u
  qmax : ∀ u, p.Q u ≤ p.q
  factor : ∀ u, p.H = p.t u * p.t u * p.R u
  coprime : ∀ u, ∃ z, z * p.R u ≡ 1 [ZMOD p.t u * p.t u]
  sep : ∀ u v, v ≠ u → p.t u * p.t u ∣ p.R v
  adjacent : ∀ e f, -1 ≤ p.rows e - p.rows f → p.rows e - p.rows f ≤ 1 →
    p.slot e = p.slot f
  distinct : ∀ e f, p.rows e = p.rows f → p.rank e = p.rank f → e = f
  ranks : ∀ e, 0 ≤ p.b*p.rank e ∧ p.b*p.rank e+p.b ≤ p.Q (p.slot e)
  leftShift : ∀ e v, p.shift (p.left e) (p.slot e) v = p.b*p.rank e + v
  rightShift : ∀ e v, p.shift (p.right e) (p.slot e) v = 0
  flags : ∀ i u, bit (p.flag i u)
  leftFlag : ∀ e, p.flag (p.left e) (p.slot e) = 1
  rightFlag : ∀ e, p.flag (p.right e) (p.slot e) = 0
  leftSlope : ∀ e, p.Q (p.slot e) ∣ p.a (p.left e) (p.slot e)
  rightSlope : ∀ e, p.a (p.right e) (p.slot e) = 0
  unitSlope : ∀ e, ∃ k, k*p.a (p.left e) (p.slot e) ≡
    p.Q (p.slot e) [ZMOD p.t (p.slot e)]
  other : ∀ e u, u ≠ p.slot e → ∃ i : ℤ, -p.K u ≤ i ∧ i ≤ p.K u ∧
    i*(p.a (p.left e) u - p.a (p.right e) u) ≡ 1 [ZMOD p.t u]

theorem Valid.ht {p : Scheme ι V E} (h : p.Valid) (u : ι) : 0 < p.t u := mul_pos (h.hQ u) (h.hT u)

variable [Fintype ι]

def Y (i : V) (z : Word ι) := (∑ u, p.R u * p.w i z u) % p.H
def Z (i : V) (z : Word ι) := (∑ u, p.flag i u * p.bin z u) % p.q
def code (i : V) (z : Word ι) :=
  p.H * (p.q * (p.b*p.row i + z.v) + p.Z i z) + p.Y i z
def total (e : E) (x y : Word ι) := p.code (p.left e) x + p.code (p.right e) y
def Ysum (e : E) (x y : Word ι) := p.Y (p.left e) x + p.Y (p.right e) y
def gamma (e : E) (x y : Word ι) := p.Ysum e x y / p.H
def Zsum (e : E) (x y : Word ι) := p.Z (p.left e) x + p.Z (p.right e) y + p.gamma e x y
def c (e : E) (x y : Word ι) := p.Zsum e x y / p.q
def lead (e : E) (x y : Word ι) := p.b*p.rows e + x.v + y.v + p.c e x y
def low (x y : Word ι) (u : ι) := (x.x u + y.x u) / p.t u

def safeBin (z : Word ι) (u : ι) :=
  4*p.K u ≤ z.x u ∧ z.x u + 4*p.K u < p.t u ∧
  p.bin z u*p.t u ≤ p.q*(z.x u-4*p.K u) ∧
  p.q*(z.x u+4*p.K u) < (p.bin z u+1)*p.t u

def center (t a x : ℤ) := a ≤ x ∧ x+a < t

structure Kept (e : E) (x y : Word ι) : Prop where
  vx : 10 ≤ x.v ∧ x.v ≤ p.b-11
  vy : 10 ≤ y.v ∧ y.v ≤ p.b-11
  dx : ∀ u, digit (p.t u) (x.x u)
  dy : ∀ u, digit (p.t u) (y.x u)
  grid : ∀ u, u ≠ p.slot e → p.safeBin x u ∧ p.safeBin y u
  nearX : center (p.t (p.slot e)) (p.T (p.slot e)) (x.x (p.slot e))
  nearY : center (p.t (p.slot e)) (p.T (p.slot e)) (y.x (p.slot e))
  zmargin : 4 ≤ p.Z (p.left e) x ∧ p.Z (p.left e) x + 4 ≤ p.q
  ymX : center p.H (p.R (p.slot e)*p.T (p.slot e)) (p.Y (p.left e) x)
  ymY : center p.H (p.R (p.slot e)*p.T (p.slot e)) (p.Y (p.right e) y)

variable {p : Scheme ι V E} {e f : E} {x y X Y' : Word ι}

theorem Valid.gamma_bit (h : p.Valid) (e : E) (x y : Word ι) : bit (p.gamma e x y) := by
  have a : digit p.H (p.Y (p.left e) x) := rep h.hH _
  have b : digit p.H (p.Y (p.right e) y) := rep h.hH _
  unfold gamma Ysum
  unfold digit at a b
  exact carry h.hH (by omega) (by omega)

theorem Valid.c_bit (h : p.Valid) (e : E) (x y : Word ι) : bit (p.c e x y) := by
  have a : digit p.q (p.Z (p.left e) x) := rep h.hq _
  have b : digit p.q (p.Z (p.right e) y) := rep h.hq _
  have g := h.gamma_bit e x y
  unfold c Zsum
  unfold digit at a b
  unfold bit at g
  exact carry h.hq (by omega) (by omega)

theorem Kept.low_bit (k : p.Kept e x y) (h : p.Valid) (u : ι) :
    bit (p.low x y u) := by
  have a := k.dx u
  have b := k.dy u
  unfold digit at a b
  exact carry (h.ht u) (by omega) (by omega)

theorem decompose (p : Scheme ι V E) (e : E) (x y : Word ι) :
    p.total e x y = p.H * (p.q * p.lead e x y + p.Zsum e x y % p.q)
      + p.Ysum e x y % p.H := by
  rw [Int.emod_def,Int.emod_def]
  unfold total code lead rows c Zsum gamma Ysum
  ring

theorem places (h : p.Valid) (eq : p.total e x y = p.total f X Y') :
    p.lead e x y = p.lead f X Y' ∧
    p.Zsum e x y % p.q = p.Zsum f X Y' % p.q ∧
    p.Ysum e x y % p.H = p.Ysum f X Y' % p.H := by
  rw [decompose,decompose] at eq
  obtain ⟨h₁,h₂⟩ := split_places h.hH (rep h.hH (p.Ysum e x y))
    (rep h.hH (p.Ysum f X Y')) eq
  obtain ⟨h₃,h₄⟩ := split_places h.hq (rep h.hq (p.Zsum e x y))
    (rep h.hq (p.Zsum f X Y')) h₁
  exact ⟨h₃,h₄,h₂⟩

theorem block (h : p.Valid) (k : p.Kept e x y) (l : p.Kept f X Y')
    (eq : p.lead e x y = p.lead f X Y') : p.slot e = p.slot f := by
  have v := k.vx
  have w := k.vy
  have V' := l.vx
  have W := l.vy
  have c₁ := h.c_bit e x y
  have c₂ := h.c_bit f X Y'
  unfold bit at c₁ c₂
  unfold lead at eq
  apply h.adjacent
  · by_contra! he
    have hh := mul_le_mul_of_nonneg_left (show p.rows e - p.rows f ≤ -2 by omega) h.hb.le
    linarith
  · by_contra! he
    have hh := mul_le_mul_of_nonneg_left (show 2 ≤ p.rows e - p.rows f by omega) h.hb.le
    linarith

theorem isolate (h : p.Valid) (i : V) (z : Word ι) (u : ι) :
    p.Y i z ≡ p.R u * p.w i z u [ZMOD p.t u * p.t u] := by
  classical
  have hd : p.t u * p.t u ∣ p.H := ⟨p.R u,h.factor u⟩
  unfold Y
  refine ((Int.mod_modEq _ _).of_dvd hd).trans ?_
  rw [← sum_erase_add _ _ (mem_univ u)]
  have hg : (∑ j ∈ univ.erase u, p.R j * p.w i z j) ≡ 0 [ZMOD p.t u * p.t u] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_sum (fun j hj =>
      dvd_mul_of_dvd_left (h.sep u j (mem_erase.mp hj).1) _))
  simpa only [zero_add] using hg.add (Int.ModEq.refl (p.R u * p.w i z u))

theorem read_w (h : p.Valid) (eq : p.Ysum e x y % p.H = p.Ysum f X Y' % p.H) (u : ι) :
    p.w (p.left e) x u + p.w (p.right e) y u ≡
      p.w (p.left f) X u + p.w (p.right f) Y' u [ZMOD p.t u * p.t u] := by
  have he : p.Ysum e x y ≡ p.Ysum f X Y' [ZMOD p.H] := eq
  have hd : p.t u * p.t u ∣ p.H := ⟨p.R u,h.factor u⟩
  have hw := ((isolate h (p.left e) x u).add (isolate h (p.right e) y u)).symm.trans
    ((he.of_dvd hd).trans ((isolate h (p.left f) X u).add (isolate h (p.right f) Y' u)))
  obtain ⟨a,ha⟩ := h.coprime u
  rw [← mul_add,← mul_add] at hw
  have hh := hw.mul_left a
  rw [← mul_assoc,← mul_assoc] at hh
  simpa only [one_mul] using ((ha.mul_right _).symm.trans (hh.trans (ha.mul_right _)))

def upperPart (p : Scheme ι V E) (e : E) (x y : Word ι) (u : ι) :=
  p.low x y u + (p.high (p.left e) x u + p.high (p.right e) y u)

theorem read_slot (h : p.Valid) (eq : p.Ysum e x y % p.H = p.Ysum f X Y' % p.H) (u : ι) :
    (x.x u + y.x u) % p.t u = (X.x u + Y'.x u) % p.t u ∧
    p.upperPart e x y u ≡ p.upperPart f X Y' u [ZMOD p.t u] := by
  have hw := read_w h eq u
  unfold w at hw
  rw [add_add_add_comm,add_add_add_comm (X.x u),← mul_add,← mul_add] at hw
  obtain ⟨hlo,hhi⟩ := modpart (h.ht u) hw
  refine ⟨hlo,?_⟩
  unfold upperPart low
  exact ((Int.ModEq.refl _).add
    ((Int.mod_modEq _ _).add (Int.mod_modEq _ _))).symm.trans (hhi.trans
    ((Int.ModEq.refl _).add ((Int.mod_modEq _ _).add (Int.mod_modEq _ _))))

def labelRank (p : Scheme ι V E) (e : E) (x y : Word ι) :=
  p.b*p.rank e + x.v + p.low x y (p.slot e)

theorem small_rank (h : p.Valid) (k : p.Kept e x y) :
    digit (p.Q (p.slot e)) (p.labelRank e x y) := by
  have hr := h.ranks e
  have hv := k.vx
  have hu := k.low_bit h (p.slot e)
  unfold bit at hu
  unfold labelRank digit
  omega

omit [Fintype ι] in
theorem reduce_rank (h : p.Valid) (e : E) (x y : Word ι) :
    p.upperPart e x y (p.slot e) ≡ p.labelRank e x y [ZMOD p.Q (p.slot e)] := by
  unfold upperPart high labelRank
  rw [h.leftShift,h.rightShift,h.rightSlope]
  apply Int.modEq_iff_dvd.mpr
  obtain ⟨m,hm⟩ := h.leftSlope e
  exact ⟨-(m*x.x (p.slot e)),by rw [hm]; ring⟩

theorem read_edge (h : p.Valid) (k : p.Kept e x y) (l : p.Kept f X Y')
    (eq : p.total e x y = p.total f X Y') :
    e = f ∧ x.v+p.low x y (p.slot e) = X.v+p.low X Y' (p.slot f) ∧
    -1 ≤ X.v-x.v ∧ X.v-x.v ≤ 1 ∧ -2 ≤ Y'.v-y.v ∧ Y'.v-y.v ≤ 2 := by
  obtain ⟨hl,_,hY⟩ := places h eq
  have hb := block h k l hl
  have hi := (read_slot h hY (p.slot e)).2
  have hd : p.Q (p.slot e) ∣ p.t (p.slot e) := dvd_mul_right _ _
  have hr := (reduce_rank h e x y).symm.trans (hi.of_dvd hd)
  rw [hb] at hr
  have hs := small_rank h k
  rw [hb] at hs
  have ha := hs.unique (small_rank h l) (hr.trans (reduce_rank h f X Y'))
  obtain ⟨hj,hrow,hv,hrest⟩ := rank_and_sum h.hb k.vx l.vx k.vy l.vy
    (h.c_bit e x y) (h.c_bit f X Y') (k.low_bit h (p.slot e)) (l.low_bit h (p.slot f))
    ha hl
  exact ⟨h.distinct e f hrow hj,hv,hrest⟩

end Scheme
end Erdos840.Encoding

end PartEncoding

section PartParameters

namespace Erdos840.Parameters
open Encoding
open scoped Classical
noncomputable section

variable {σ V E : Type} {h M : ℕ}

theorem boundedInverse {K d z t : ℤ} (hK : 0 ≤ K) (hd : d ≠ 0)
    (hdv : d ∣ K) (hz : z * K ≡ 1 [ZMOD t]) :
    ∃ i : ℤ, -K ≤ i ∧ i ≤ K ∧ i * (d * z) ≡ 1 [ZMOD t] := by
  obtain ⟨i, hi⟩ := hdv
  have h1 : 1 ≤ |d| := Int.add_one_le_of_lt (abs_pos.mpr hd)
  have hle : |i| ≤ K := by
    calc
      |i| ≤ |d| * |i| := le_mul_of_one_le_left (abs_nonneg _) h1
      _ = |d * i| := (abs_mul _ _).symm
      _ = K := by rw [← hi, abs_of_nonneg hK]
  obtain ⟨hl, hu⟩ := abs_le.mp hle
  refine ⟨i, hl, hu, ?_⟩
  rw [show i * (d * z) = z * K by rw [hi]; ring]
  exact hz

variable (g : Graph.Data σ V E)

def active (i : V) (u : Option σ) : Prop :=
  ∃ e, u = some (g.slot e) ∧ g.inc i e

def first (i : V) (u : Option σ) : Prop :=
  ∃ e, u = some (g.slot e) ∧ i = g.left e

def flag (i : V) (u : Option σ) : ℤ := if first g i u then 1 else 0

theorem leftFirst (e : E) : first g (g.left e) (some (g.slot e)) :=
  ⟨e, rfl, rfl⟩

theorem rightSecond (hg : g.Valid M h) (e : E) :
    ¬ first g (g.right e) (some (g.slot e)) := by
  rintro ⟨f, hf, hright⟩
  have he := hg.matching e f (g.right e) (Option.some.inj hf)
    (Or.inr rfl) (Or.inl hright)
  subst f
  exact hg.ne e hright.symm

theorem outside (hg : g.Valid M h) (e : E) (u : Option σ) (hu : u ≠ some (g.slot e)) :
    ¬ active g (g.left e) u ∨ ¬ active g (g.right e) u := by
  by_cases hl : active g (g.left e) u
  · right
    obtain ⟨f, hf, hlf⟩ := hl
    rintro ⟨j, hj, hrj⟩
    have he := hg.induced e f j (Option.some.inj (hf.symm.trans hj)) hlf hrj
    exact hu (he.symm ▸ hf)
  · exact Or.inl hl

variable [Fintype V]

def number (i : V) : ℤ := ((Fintype.equivFin V i).val : ℤ) + 1

theorem number_range (i : V) : 0 < number i ∧ number i ≤ Fintype.card V := by
  have hi := (Fintype.equivFin V i).isLt
  unfold number
  omega

theorem number_injective : Function.Injective (number (V := V)) := by
  intro i j h
  apply (Fintype.equivFin V).injective
  apply Fin.ext
  unfold number at h
  omega

variable [Fintype σ] (m : Moduli.Data σ (Fintype.card V) h)

def A (i : V) (u : Option σ) : ℤ :=
  if active g i u then (if first g i u then (m.Q u : ℤ) else 0) else number i

def base (i : V) (u : Option σ) : ℤ :=
  if hf : first g i u then (m.b : ℤ) * g.rank (Classical.choose hf) else 0

def scale (u : Option σ) : ℤ := Classical.choose (m.inv u)

theorem scale_spec (u : Option σ) :
    scale m u * m.K u ≡ 1 [ZMOD (m.Q u : ℤ) * m.T u] :=
  Classical.choose_spec (m.inv u)

theorem leftA (e : E) : A g m (g.left e) (some (g.slot e)) = m.Q (some (g.slot e)) := by
  have ha : active g (g.left e) (some (g.slot e)) := ⟨e, rfl, Or.inl rfl⟩
  simp [A, ha, leftFirst g e]

theorem rightA (hg : g.Valid M h) (e : E) :
    A g m (g.right e) (some (g.slot e)) = 0 := by
  have ha : active g (g.right e) (some (g.slot e)) := ⟨e, rfl, Or.inr rfl⟩
  simp [A, ha, rightSecond g hg e]

theorem leftBase (hg : g.Valid M h) (e : E) :
    base g m (g.left e) (some (g.slot e)) = (m.b : ℤ) * g.rank e := by
  have hf := leftFirst g e
  obtain ⟨hs, hl⟩ := Classical.choose_spec hf
  have he := hg.matching e (Classical.choose hf) (g.left e) (Option.some.inj hs)
    (Or.inl rfl) (Or.inl hl)
  unfold base
  rw [dite_eq_left hf, ← he]

theorem inactiveDifference (i j : V) (hij : i ≠ j) (u : Option σ)
    (hj : ¬ active g j u) :
    A g m i u - A g m j u ≠ 0 ∧ A g m i u - A g m j u ∣ (m.K u : ℤ) := by
  have hni := number_range i
  have hnj := number_range j
  have hn : number i ≠ number j := number_injective.ne hij
  unfold A
  rw [ite_eq_right hj]
  by_cases hi : active g i u
  · rw [ite_eq_left hi]
    by_cases hf : first g i u
    · rw [ite_eq_left hf]
      obtain ⟨e, rfl, _⟩ := hi
      have hq := m.large (g.slot e)
      exact ⟨by omega, m.diff _ _ hnj.1 hnj.2⟩
    · rw [ite_eq_right hf, zero_sub]
      exact ⟨by omega, neg_dvd.mpr (m.small _ _ hnj.1 hnj.2)⟩
  · rw [ite_eq_right hi]
    refine ⟨sub_ne_zero.mpr hn, ?_⟩
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · rw [← neg_sub (number j) (number i), neg_dvd]
      exact m.small _ _ (by omega) (by omega)
    · exact m.small _ _ (by omega) (by omega)

theorem outsideDifference (hg : g.Valid M h) (e : E) (u : Option σ)
    (hu : u ≠ some (g.slot e)) :
    A g m (g.left e) u - A g m (g.right e) u ≠ 0 ∧
    A g m (g.left e) u - A g m (g.right e) u ∣ (m.K u : ℤ) := by
  rcases outside g hg e u hu with hl | hr
  · obtain ⟨hne, hd⟩ := inactiveDifference g m _ _ (hg.ne e).symm u hl
    rw [← neg_sub (A g m (g.right e) u) (A g m (g.left e) u)]
    exact ⟨neg_ne_zero.mpr hne, neg_dvd.mpr hd⟩
  · exact inactiveDifference g m _ _ (hg.ne e) u hr

def scheme : Scheme (Option σ) V E where
  b := m.b
  q := m.q
  H := m.H
  Q u := m.Q u
  T u := m.T u
  R u := m.R u
  K u := m.K u
  row := g.row
  a i u := A g m i u * scale m u
  flag := flag g
  base := base g m
  left := g.left
  right := g.right
  slot e := some (g.slot e)
  rank := g.rank

theorem auxUnit (i : V) :
    ∃ z : ℤ, z * (scheme g m).a i none ≡ 1 [ZMOD (scheme g m).t none] := by
  have hn := number_range i
  obtain ⟨z, _, _, hz⟩ := boundedInverse (Int.natCast_nonneg (m.K none)) hn.1.ne'
    (m.small none _ hn.1 hn.2) (scale_spec m none)
  have ha : ¬ active g i none := by simp [active]
  refine ⟨z, ?_⟩
  simpa only [scheme, A, ite_eq_right ha, Scheme.t] using hz

theorem valid (hg : g.Valid M h) : (scheme g m).Valid where
  hb := show 0 < (m.b : ℤ) by exact_mod_cast m.hb
  hq := show 0 < (m.q : ℤ) by exact_mod_cast m.hq
  hH := show 0 < (m.H : ℤ) by exact_mod_cast m.hH
  hQ u := show 0 < (m.Q u : ℤ) by exact_mod_cast m.hQ u
  hT u := show 0 < (m.T u : ℤ) by exact_mod_cast m.hT u
  hR u := show 0 < (m.R u : ℤ) by exact_mod_cast m.hR u
  qmax u := Int.ofNat_le.mpr (m.qmax u)
  factor u := by
    simp only [scheme, Scheme.t]
    exact_mod_cast m.factor u
  coprime := m.coprime
  sep u v hv := by
    simp only [scheme, Scheme.t]
    exact_mod_cast m.sep u v hv
  adjacent e f hlo hhi := congrArg some (hg.adjacent e f hlo hhi)
  distinct := hg.distinct
  ranks e := by
    simp only [scheme]
    obtain ⟨hr, hlt⟩ := hg.ranks e
    refine ⟨mul_nonneg (Int.natCast_nonneg _) hr, ?_⟩
    calc
      (m.b : ℤ) * g.rank e + m.b = (g.rank e + 1) * m.b := by ring
      _ ≤ (h : ℤ) * m.b := mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
      _ ≤ m.Q (some (g.slot e)) := by exact_mod_cast (m.rank (g.slot e)).le
  leftShift e v := by
    simp [Scheme.shift, scheme, leftBase g m hg e, flag, leftFirst g e]
  rightShift e v := by
    simp [Scheme.shift, scheme, base, flag, rightSecond g hg e]
  flags i u := by
    by_cases hf : first g i u <;> simp [scheme, bit, flag, hf]
  leftFlag e := by simp [scheme, flag, leftFirst g e]
  rightFlag e := by simp [scheme, flag, rightSecond g hg e]
  leftSlope e := by
    simp only [scheme, leftA]
    exact dvd_mul_right _ _
  rightSlope e := by simp [scheme, rightA g m hg e]
  unitSlope e := by
    refine ⟨m.K (some (g.slot e)), ?_⟩
    simp only [scheme, Scheme.t, leftA]
    have hi := (scale_spec m (some (g.slot e))).mul_left (m.Q (some (g.slot e)) : ℤ)
    convert hi using 1 <;> ring
  other e u hu := by
    obtain ⟨hne, hd⟩ := outsideDifference g m hg e u hu
    simp only [scheme, Scheme.t, ← sub_mul]
    exact boundedInverse (Int.natCast_nonneg _) hne hd (scale_spec m u)

end
end Erdos840.Parameters

end PartParameters

section PartBox

open Finset
noncomputable section
namespace Erdos840.Encoding.Scheme

variable {ι V E : Type} [Fintype ι] (p : Scheme ι V E)

def fiber : ℕ := p.b.toNat * ∏ u, (p.t u).toNat

private def pack : (ℤ × (ι → ℤ)) ↪ Word ι where
  toFun z := ⟨z.1, z.2⟩
  inj' := by
    rintro ⟨v,x⟩ ⟨w,y⟩ h
    cases h
    rfl

def box : Finset (Word ι) := by
  classical
  exact ((Ico 0 p.b) ×ˢ Fintype.piFinset (fun u => Ico 0 (p.t u))).map pack

@[simp] theorem card_box : p.box.card = p.fiber := by
  classical
  simp only [box, card_map, card_product, Fintype.card_piFinset, Int.card_Ico,
    sub_zero, fiber]

@[simp] theorem mem_box {p : Scheme ι V E} {z : Word ι} :
    z ∈ p.box ↔ digit p.b z.v ∧ ∀ u, digit (p.t u) (z.x u) := by
  classical
  constructor
  · intro hz
    obtain ⟨⟨v,x⟩,h,rfl⟩ := mem_map.mp hz
    obtain ⟨hv,hx⟩ := mem_product.mp h
    exact ⟨mem_Ico.mp hv, fun u => mem_Ico.mp (Fintype.mem_piFinset.mp hx u)⟩
  · rintro ⟨hv,hx⟩
    exact mem_map.mpr ⟨(z.v,z.x), mem_product.mpr ⟨mem_Ico.mpr hv,
      Fintype.mem_piFinset.mpr fun u => mem_Ico.mpr (hx u)⟩, rfl⟩

def kept (e : E) : Finset (Word ι × Word ι) := by
  classical
  exact (p.box ×ˢ p.box).filter fun xy => p.Kept e xy.1 xy.2

theorem kept_subset (e : E) : p.kept e ⊆ p.box ×ˢ p.box := by
  classical
  exact filter_subset _ _

@[simp] theorem mem_kept {p : Scheme ι V E} {e : E} {z : Word ι × Word ι} :
    z ∈ p.kept e ↔ p.Kept e z.1 z.2 := by
  classical
  constructor
  · exact fun hz => (mem_filter.mp hz).2
  · intro k
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_box.mpr ⟨?_, k.dx⟩,
      mem_box.mpr ⟨?_, k.dy⟩⟩,k⟩
    · have := k.vx
      unfold digit
      omega
    · have := k.vy
      unfold digit
      omega

end Erdos840.Encoding.Scheme
end

end PartBox

section PartLift

open Finset
noncomputable section
namespace Erdos840
open Encoding

namespace Encoding.Scheme

variable {ι V E : Type} (p : Scheme ι V E)

def width (M : ℕ) : ℕ := M * p.b.toNat * p.q.toNat * p.H.toNat

theorem width_cast {p : Scheme ι V E} (h : p.Valid) (M : ℕ) :
    (p.width M : ℤ) = M * p.b * p.q * p.H := by
  simp only [width, Nat.cast_mul, Int.toNat_of_nonneg h.hb.le,
    Int.toNat_of_nonneg h.hq.le, Int.toNat_of_nonneg h.hH.le]

private theorem append_digit {m n x y : ℤ} (hx : digit m x) (hy : digit n y) :
    digit (m*n) (n*x + y) := by
  have hn := hy.1.trans hy.2.le
  have hx' := hx.2
  have hu := mul_le_mul_of_nonneg_left (show x+1 ≤ m by omega) hn
  exact ⟨add_nonneg (mul_nonneg hn hx.1) hy.1, by linarith only [hy.2,hu]⟩

variable [Fintype ι] {p : Scheme ι V E} {M : ℕ}

theorem code_bounds (h : p.Valid) (hrange : ∀ i, digit M (p.row i))
    (i : V) {x : Word ι} (hx : x ∈ p.box) :
    digit (p.width M) (p.code i x) := by
  rw [width_cast h]
  exact append_digit (append_digit (append_digit (hrange i) (mem_box.mp hx).1)
    (rep h.hq _)) (rep h.hH _)

theorem code_injective (h : p.Valid) (hrow : Function.Injective p.row)
    {i j : V} {x y : Word ι} (hx : x ∈ p.box) (hy : y ∈ p.box)
    (eq : p.code i x = p.code j y) : i = j ∧ x = y := by
  obtain ⟨hxv,hxx⟩ := mem_box.mp hx
  obtain ⟨hyv,hyx⟩ := mem_box.mp hy
  obtain ⟨ha,hY⟩ := Decoder.split_places h.hH
    (rep h.hH (∑ u, p.R u * p.w i x u)) (rep h.hH (∑ u, p.R u * p.w j y u)) eq
  obtain ⟨hb,_⟩ := Decoder.split_places h.hq
    (rep h.hq (∑ u, p.flag i u * p.bin x u))
    (rep h.hq (∑ u, p.flag j u * p.bin y u)) ha
  obtain ⟨hr,hv⟩ := Decoder.split_places h.hb hxv hyv hb
  refine ⟨hrow hr, congrArg₂ Word.mk hv (funext fun u => ?_)⟩
  change p.Y i x = p.Y j y at hY
  have hm : p.Y i x ≡ p.Y j y [ZMOD p.t u * p.t u] := by rw [hY]
  have hw := (isolate h i x u).symm.trans (hm.trans (isolate h j y u))
  obtain ⟨a,ha⟩ := h.coprime u
  have hh := hw.mul_left a
  rw [← mul_assoc,← mul_assoc] at hh
  have he : p.w i x u ≡ p.w j y u [ZMOD p.t u * p.t u] := by
    simpa only [one_mul] using ((ha.mul_right _).symm.trans (hh.trans (ha.mul_right _)))
  unfold w at he
  exact (hxx u).unique (hyx u) (modpart (h.ht u) he).1

end Encoding.Scheme

namespace Lift
open Encoding.Scheme

variable {ι V E : Type} [Fintype ι] (p : Scheme ι V E)

def point (i : V) (x : Word ι) : ℕ := (p.code i x).toNat + 1

def points [Fintype V] : Finset ℕ :=
  (univ ×ˢ p.box).image fun s : V × Word ι => point p s.1 s.2

def sourcePair (s : Σ _ : E, Word ι × Word ι) : ℕ × ℕ :=
  (point p (p.left s.1) s.2.1, point p (p.right s.1) s.2.2)

def pairs [Fintype E] : Finset (ℕ × ℕ) :=
  (univ.sigma p.kept).image (sourcePair p)

def Separated : Prop :=
  ∀ {e f : E} {x y X Y' : Word ι}, p.Kept e x y → p.Kept f X Y' →
    p.total e x y = p.total f X Y' → e = f ∧ x = X ∧ y = Y'

variable {p} {M : ℕ}

theorem points_subset [Fintype V] (h : p.Valid) (hrange : ∀ i, digit M (p.row i)) :
    points p ⊆ Icc 1 (p.width M) := by
  intro a ha
  obtain ⟨⟨i,x⟩,hx,rfl⟩ := mem_image.mp ha
  have hb := code_bounds h hrange i (x := x) (mem_product.mp hx).2
  apply mem_Icc.mpr
  change 1 ≤ (p.code i x).toNat + 1 ∧ (p.code i x).toNat + 1 ≤ p.width M
  unfold digit at hb
  omega

theorem card_points [Fintype V] (h : p.Valid) (hrange : ∀ i, digit M (p.row i))
    (hrow : Function.Injective p.row) :
    (points p).card = Fintype.card V * p.fiber := by
  unfold points
  rw [card_image_iff.mpr ?_, card_product, card_univ, card_box]
  rintro ⟨i,x⟩ hx ⟨j,y⟩ hy he
  have h₁ : x ∈ p.box := (mem_product.mp hx).2
  have h₂ : y ∈ p.box := (mem_product.mp hy).2
  have hx0 := (code_bounds h hrange i h₁).1
  have hy0 := (code_bounds h hrange j h₂).1
  change (p.code i x).toNat + 1 = (p.code j y).toNat + 1 at he
  obtain ⟨rfl,rfl⟩ := code_injective h hrow h₁ h₂ (i:=i) (j:=j) (by omega)
  rfl

theorem pairs_subset [Fintype V] [Fintype E] (p : Scheme ι V E) :
    pairs p ⊆ points p ×ˢ points p := by
  intro a ha
  obtain ⟨⟨e,x,y⟩,hs,rfl⟩ := mem_image.mp ha
  obtain ⟨hx,hy⟩ := mem_product.mp (p.kept_subset e (mem_sigma.mp hs).2)
  exact mem_product.mpr ⟨mem_image.mpr ⟨(p.left e,x),mem_product.mpr
    ⟨mem_univ _,hx⟩,rfl⟩,mem_image.mpr ⟨(p.right e,y),mem_product.mpr
    ⟨mem_univ _,hy⟩,rfl⟩⟩

private theorem sum_sourcePair (h : p.Valid) (hrange : ∀ i, digit M (p.row i))
    {s : Σ _ : E, Word ι × Word ι} (hs : s.2 ∈ p.kept s.1) :
    (((sourcePair p s).1 + (sourcePair p s).2 : ℕ) : ℤ) =
      p.total s.1 s.2.1 s.2.2 + 2 := by
  obtain ⟨hx,hy⟩ := mem_product.mp (p.kept_subset _ hs)
  have hx0 := (code_bounds h hrange (p.left s.1) hx).1
  have hy0 := (code_bounds h hrange (p.right s.1) hy).1
  simp only [sourcePair, point, total, Nat.cast_add, Nat.cast_one,
    Int.toNat_of_nonneg hx0, Int.toNat_of_nonneg hy0]
  ring

theorem source_injective [Fintype E] (h : p.Valid)
    (hrange : ∀ i, digit M (p.row i)) (hinj : Separated p) :
    Set.InjOn (fun s => (sourcePair p s).1 + (sourcePair p s).2)
      ↑(univ.sigma p.kept) := by
  intro s hs t ht he
  have hs' := (mem_sigma.mp hs).2
  have ht' := (mem_sigma.mp ht).2
  have hsum := congrArg (Nat.cast : ℕ → ℤ) he
  dsimp only at hsum
  rw [sum_sourcePair h hrange hs',sum_sourcePair h hrange ht'] at hsum
  obtain ⟨he,hx,hy⟩ := hinj (mem_kept.mp hs') (mem_kept.mp ht') (add_right_cancel hsum)
  cases s
  cases t
  simp only at he hx hy
  subst_vars
  exact congrArg (Sigma.mk _) (Prod.ext hx hy)

theorem pairs_injective [Fintype E] (h : p.Valid)
    (hrange : ∀ i, digit M (p.row i)) (hinj : Separated p) :
    Set.InjOn (fun xy : ℕ × ℕ => xy.1 + xy.2) ↑(pairs p) := by
  intro a ha b hb he
  obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
  exact congrArg (sourcePair p) (source_injective h hrange hinj hs ht he)

theorem card_pairs [Fintype E] (h : p.Valid)
    (hrange : ∀ i, digit M (p.row i)) (hinj : Separated p) :
    (pairs p).card = ∑ e, (p.kept e).card := by
  unfold pairs
  rw [card_image_iff.mpr ?_, card_sigma]
  intro s hs t ht he
  exact source_injective h hrange hinj hs ht
    (congrArg (fun a : ℕ × ℕ => a.1 + a.2) he)

theorem pair_bound [Fintype E] {δ : ℝ} (h : p.Valid)
    (hrange : ∀ i, digit M (p.row i)) (hinj : Separated p)
    (hcount : ∀ e, (1-δ)*(p.fiber:ℝ)^2 ≤ ((p.kept e).card:ℝ)) :
    (1-δ)*Fintype.card E*(p.fiber:ℝ)^2 ≤ ((pairs p).card:ℝ) := by
  rw [card_pairs h hrange hinj, Nat.cast_sum]
  calc
    _ = ∑ _ : E, (1-δ)*(p.fiber:ℝ)^2 := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      ring
    _ ≤ _ := sum_le_sum fun e _ => hcount e

theorem certificate [Fintype V] [Fintype E] {r ε δ : ℝ} (h : p.Valid)
    (hrange : ∀ i, digit M (p.row i)) (hrow : Function.Injective p.row)
    (hinj : Separated p)
    (hcount : ∀ e, (1-δ)*(p.fiber:ℝ)^2 ≤ ((p.kept e).card:ℝ))
    (herror : let k : ℝ := Fintype.card V
              let F : ℝ := p.fiber
              let W : ℝ := p.width M
              |(k*F)^2/W-r| + ((k*F)^2 + k*F - 2*(1-δ)*Fintype.card E*F^2)/W < ε) :
    Certificate r ε (p.width M) := by
  refine ⟨points p,pairs p,points_subset h hrange,pairs_subset p,
    pairs_injective h hrange hinj,?_⟩
  rw [card_points h hrange hrow,Nat.cast_mul]
  refine lt_of_le_of_lt ?_ herror
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  linarith only [pair_bound h hrange hinj hcount]

end Lift
end Erdos840
end

end PartLift

section PartStageReduction

open Finset Filter
namespace Erdos840.Stage
open Encoding Parameters

variable {σ V E : Type} [Fintype σ] [Fintype V] {h : ℕ}

theorem scheme_width (g : Graph.Data σ V E)
    (p : Moduli.Data σ (Fintype.card V) h) (M : ℕ) :
    (scheme g p).width M = M*p.b*p.q*p.H := by
  simp only [Scheme.width, scheme, Int.toNat_natCast]

theorem scheme_fiber (g : Graph.Data σ V E)
    (p : Moduli.Data σ (Fintype.card V) h) :
    (scheme g p).fiber = p.b * ∏ u, p.Q u * p.T u := by
  simp only [Scheme.fiber, Scheme.t, scheme, ← Nat.cast_mul, Int.toNat_natCast]

theorem progression_of_bounds {r : ℝ} (hr : 0 < r) (ha : GraphApprox r)
    (hsep : ∀ {ι V E : Type} [Fintype ι] {p : Scheme ι V E},
      p.Valid → Lift.Separated p)
    (hcount : ∀ {ι V E : Type} [Fintype ι] {p : Scheme ι V E},
      p.Valid → ∀ (u : ι) (n : ℕ), 0 < n →
      (∀ j, 0 ≤ p.K j) → (∀ i, ∃ z : ℤ, z*p.a i u ≡ 1 [ZMOD p.t u]) →
      (n:ℤ) ≤ p.b → (∀ j, (n:ℤ)*p.q*(p.K j+1) ≤ p.T j) →
      ∀ e, (n:ℤ) ≤ p.Q (p.slot e) →
        (1 - (68 + 16*(Fintype.card ι:ℝ))/n) * (p.fiber:ℝ)^2 ≤
          ((p.kept e).card:ℝ)) :
    Progression r := by
  intro ε hε
  obtain ⟨δ,hδ,hd,herr⟩ := tolerance hr hε
  obtain ⟨ι,V',E',fι,fV,fE,g,M,l,hM,hl,hk,hg,hx,he⟩ := ha δ hδ
  have hC : 1 ≤ 68 + 16*(Fintype.card (Option ι):ℝ) := by
    linarith only [Nat.cast_nonneg (α:=ℝ) (Fintype.card (Option ι))]
  obtain ⟨n,hn,hnδ,hCδ⟩ := scale hC hδ
  obtain ⟨b,q,d,J,N,hb,hq,hstep,hJ,hnb,_,hbq,hnq,hstage⟩ :=
    Moduli.exists_stage ι (Fintype.card V') l n hl
  refine ⟨M*b*q*J,d,by positivity,hstep,?_⟩
  filter_upwards [eventually_ge_atTop N] with m hm
  obtain ⟨p,pb,pq,pH,hQ,hT⟩ := hstage m hm
  have hv := valid g p hg
  have hwidth : (scheme g p).width M = Erdos840.width (M*b*q*J) d m := by
    rw [scheme_width,pb,pq,pH,Erdos840.width,mul_assoc (M*b*q)]
  rw [← hwidth]
  refine Lift.certificate (δ:=δ) hv hg.bound hg.inj (hsep hv) ?_ ?_
  · have hK : ∀ j, 0 ≤ (scheme g p).K j := fun j => Int.natCast_nonneg (p.K j)
    have hb' : (n:ℤ) ≤ (scheme g p).b := by
      change (n:ℤ) ≤ p.b
      rw [pb]
      exact_mod_cast hnb
    have hT' : ∀ j, (n:ℤ)*(scheme g p).q*((scheme g p).K j + 1) ≤ (scheme g p).T j := by
      intro j
      simp only [scheme,pq]
      exact_mod_cast hT j
    intro e
    have hQ' : (n:ℤ) ≤ (scheme g p).Q ((scheme g p).slot e) :=
      Int.ofNat_le.mpr (hQ (g.slot e))
    exact le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hCδ 1) (sq_nonneg _))
      (hcount hv none n hn hK (auxUnit g p) hb' hT' e hQ')
  · dsimp only
    rw [scheme_width, scheme_fiber]
    exact estimate p hM hl hk hδ hd herr hx he hnδ
      (by rwa [pb]) (by rwa [pb,pq]) (by rwa [pb,pq])

end Erdos840.Stage

end PartStageReduction
