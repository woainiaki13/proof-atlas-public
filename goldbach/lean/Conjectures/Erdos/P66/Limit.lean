import Conjectures.Erdos.P66.Assembly

/- MathLab, Erdős 66. See Fields for copyright, source and MIT license. -/

/- RemoteProjection -/
section
/-! Earlier words inside one later position. Restricted digits enter
whole. A run of free bits may be clipped from above by zero bits. -/


open Finset Real
open scoped Classical

noncomputable section

namespace Erdos66.Remote

open Digit

/-- Earlier q X X₀ H d u k describes respectively the old projection, the
projection with all free bits zero, and the old variable's fiber. The
free-bit value is d, u counts the free strings, and k charges each earlier
restricted digit by sqrt(lambda). -/
inductive Earlier :
    ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℕ → ℝ → ℝ → Prop where
  | restricted {q : ℕ} {D H : Finset ℕ} (hq : 0 < q)
      (hd : ∀ x ∈ D, x < q) (hh : H ⊆ D) (hl : q ≤ D.card ^ 2) :
      Earlier q D D H 0 1 √((D.card : ℝ)^2 / q)
  | clipped {q r d : ℕ} (hr : r ≤ q) (hd : d < r) :
      Earlier q (range r) {0} {d} d r 1
  | join {q m : ℕ} {X X₀ H Y Y₀ J : Finset ℕ} {d e : ℕ} {u v k l : ℝ}
      (lo : Earlier q X X₀ H d u k) (hi : Earlier m Y Y₀ J e v l) :
      Earlier (q*m) (packSet q X Y) (packSet q X₀ Y₀) (packSet q H J)
        (d+q*e) (u*v) (k*l)

namespace Earlier

variable {q m : ℕ} {X X₀ H Y Y₀ J : Finset ℕ} {d e : ℕ} {u v k l : ℝ}

theorem pack_mono {X' Y' : Finset ℕ} (q : ℕ) (hx : X ⊆ X') (hy : Y ⊆ Y') :
    packSet q X Y ⊆ packSet q X' Y' :=
  image_subset_image (product_subset_product hx hy)

theorem pack_shift (q : ℕ)
    (hx : H ⊆ X₀.image (· + d)) (hy : J ⊆ Y₀.image (· + e)) :
    packSet q H J ⊆ (packSet q X₀ Y₀).image (· + (d+q*e)) := by
  intro z hz
  obtain ⟨⟨x,y⟩, hp, rfl⟩ := mem_image.mp hz
  obtain ⟨a, ha, rfl⟩ := mem_image.mp (hx (mem_product.mp hp).1)
  obtain ⟨b, hb, rfl⟩ := mem_image.mp (hy (mem_product.mp hp).2)
  refine mem_image.mpr ⟨pack q (a,b), mem_image.mpr ⟨(a,b), mk_mem_product ha hb, rfl⟩, ?_⟩
  simp only [pack]
  ring

theorem pack_size (hq : 0 ≤ u) (hk : 0 ≤ k)
    (hx : ∀ x ∈ X, x < q) (ha : (X.card : ℝ) ≤ k * √((q : ℝ)*u))
    (hb : (Y.card : ℝ) ≤ l * √((m : ℝ)*v)) :
    ((packSet q X Y).card : ℝ) ≤ (k*l) * √(((q*m : ℕ) : ℝ)*(u*v)) := by
  rw [card_packSet hx, Nat.cast_mul, Nat.cast_mul]
  refine (mul_le_mul ha hb (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  rw [show (q : ℝ)*m*(u*v) = (q*u)*(m*v) by ring, Real.sqrt_mul (x := (q : ℝ)*u) (by positivity)]
  ring

structure Facts (q : ℕ) (X X₀ H : Finset ℕ) (d : ℕ) (u k : ℝ) : Prop where
  pos : 0 < q
  free_one : 1 ≤ u
  loss_one : 1 ≤ k
  valid : ∀ x ∈ X, x < q
  zero_sub : X₀ ⊆ X
  fixed_sub : H ⊆ X
  shift : H ⊆ X₀.image (· + d)
  size : (X.card : ℝ) ≤ k * √((q : ℝ)*u)
  zero_size : (X₀.card : ℝ) ≤ k * √(q : ℝ)

theorem facts (h : Earlier q X X₀ H d u k) : Facts q X X₀ H d u k := by
  induction h with
  | @restricted q D H hq hd hh hl =>
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    have hl' : (q : ℝ) ≤ (D.card : ℝ)^2 := by exact_mod_cast hl
    have hsize : (D.card : ℝ) = √((D.card : ℝ)^2/q) * √(q : ℝ) := by
      rw [← Real.sqrt_mul' _ hq'.le, div_mul_cancel₀ _ hq'.ne',
        Real.sqrt_sq (Nat.cast_nonneg _)]
    refine ⟨hq, le_rfl, Real.one_le_sqrt.mpr ((one_le_div hq').mpr hl'), hd,
      Subset.refl _, hh, ?_, ?_, hsize.le⟩
    · simpa using hh
    · rw [mul_one]
      exact hsize.le
  | @clipped q r d hr hd =>
    have hq : 0 < q := (Nat.zero_lt_of_lt hd).trans_le hr
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_of_lt (Nat.zero_lt_of_lt hd)
    refine ⟨hq, hr', le_rfl, fun _ hx ↦ (mem_range.mp hx).trans_le hr, ?_, ?_, ?_, ?_, ?_⟩
    · exact singleton_subset_iff.mpr (mem_range.mpr (Nat.zero_lt_of_lt hd))
    · exact singleton_subset_iff.mpr (mem_range.mpr hd)
    · simp
    · rw [card_range, one_mul]
      simpa only [Real.sqrt_mul_self (Nat.cast_nonneg r)] using
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr hr : (r : ℝ) ≤ q) (Nat.cast_nonneg r))
    · rw [card_singleton, Nat.cast_one, one_mul]
      exact Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_of_lt hq)
  | @join q m X X₀ H Y Y₀ J d e u v k l _ _ a b =>
    have hu := zero_le_one.trans a.free_one
    have hk := zero_le_one.trans a.loss_one
    refine ⟨Nat.mul_pos a.pos b.pos,
      one_le_mul_of_one_le_of_one_le a.free_one b.free_one,
      one_le_mul_of_one_le_of_one_le a.loss_one b.loss_one,
      fun _ hx ↦ lt_packSet a.valid b.valid hx,
      pack_mono q a.zero_sub b.zero_sub, pack_mono q a.fixed_sub b.fixed_sub,
      pack_shift q a.shift b.shift, pack_size hu hk a.valid a.size b.size, ?_⟩
    have hx : ∀ x ∈ X₀, x < q := fun x hx ↦ a.valid x (a.zero_sub hx)
    have hsize := pack_size (q := q) (m := m) (Y := Y₀) (l := l)
      (u := 1) (v := 1) zero_le_one hk hx
      (by simpa using a.zero_size) (by simpa using b.zero_size)
    simpa using hsize

/-- Bounds at a newly imposed restriction. The two supplied tests use
the same old data as in the construction, not the later selected set. -/
theorem new_restriction {A : Position} {B P T C D Tq : ℝ}
    (h : Earlier A.q A.old X₀ A.oldFixed d u k)
    (hold : A.Tested A.old C D Tq) (hzero : A.Tested X₀ C D Tq)
    (hC : 0 ≤ C) (hB : 2*C ≤ B) (hD : 0 ≤ D) (hP : D+20 ≤ P)
    (hT : 1 ≤ T) (hTq : T ≤ Tq) :
    A.Bounds B P k u 1 T :=
  Position.restricted hold hzero h.facts.shift h.facts.size h.facts.zero_size
    hC hB hD hP h.facts.loss_one h.facts.free_one hT hTq

theorem free_position {A : Position} {B P T : ℝ}
    (h : Earlier A.q A.old X₀ A.oldFixed d u k)
    (hB : 1 ≤ B) (hP : 1 ≤ P) (hT : 1 ≤ T)
    (hnew : A.freshFixed.card ≤ 1) : A.Bounds B P k u A.q T := by
  have hs : A.oldFixed.card ≤ X₀.card := (card_le_card h.facts.shift).trans card_image_le
  exact Position.free hB hP h.facts.loss_one hT
    (by rw [mul_comm u]; exact h.facts.size) ((Nat.cast_le.mpr hs).trans h.facts.zero_size)
    (by exact_mod_cast hnew)

end Earlier

/-- At the later top all old bits are free or zero. A later variable
identifies its entire top, so the new upper bound uses W₀ rather than W. -/
theorem top_position {A : Position} {B P T : ℝ} {W₀ : ℕ}
    (hW : 0 < W₀) (ho : A.old ⊆ range W₀) (hold : A.oldFixed.card ≤ 1)
    (hnew : A.freshFixed.card ≤ 1) (hB : 1 ≤ B) (hP : 1 ≤ P) (hT : 1 ≤ T) :
    A.Bounds B P 1 W₀ W₀ T := by
  refine Position.free hB hP le_rfl hT ?_ ?_ (by exact_mod_cast hnew)
  · rw [one_mul, Real.sqrt_mul_self (Nat.cast_nonneg W₀)]
    exact Nat.cast_le.mpr ((card_le_card ho).trans_eq (card_range W₀))
  · rw [one_mul]
    refine (show (A.oldFixed.card : ℝ) ≤ 1 by exact_mod_cast hold).trans ?_
    exact Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_of_lt hW)

end Erdos66.Remote
end
end

/- GridProjection -/
section
/-! Size and translations of every earlier projection. The cost counter
only charges old restricted positions. The upper clipping is crucial when
the old resolution is arbitrarily smaller than the new one. -/


noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66
open Digit Remote

theorem Word.scale_eq (W : Word) : W.tile.scale = √((W.D.card:ℝ)^2 / W.q) := by
  unfold Tile.scale
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  rfl

namespace Grid
variable {A : Library} {g : Grid} {y x w n : ℕ} {C : ℝ}

def CostLimit (g : Grid) (A : Library) (C : ℝ) : Prop :=
  ∀ x w, g.Restricted x w → (A x w).q ≤ (A x w).D.card ^ 2 ∧ (A x w).tile.scale ≤ C

def Projected (g : Grid) (A : Library) (C : ℝ) (y x w : ℕ) : Prop :=
  let lo := g.slice A y x w
  ∀ a ∈ lo.D, ∃ (d e : ℕ) (k : ℝ),
    e*g.l ≤ min g.m (x+w) - min g.m x ∧ k ≤ C^e ∧
    Earlier lo.q lo.D (g.slice A 0 x w).D (lo.fiber a) d (g.freeCount y x w) k

theorem Restricted.projected (h : g.Restricted x w) (v : g.Valid)
    (hy : g.m ≤ y) (hc : g.CostLimit A C) : g.Projected A C y x w := by
  intro a _
  obtain ⟨hsize,hscale⟩ := hc x w h
  refine ⟨0,1,(A x w).tile.scale,?_,by rwa [pow_one],?_⟩
  · have he := h.1.end_le
    have := (h.1.range v).1
    omega
  rw [h.word A v y,h.word A v 0,h.freeCount_eq hy,Nat.cast_one,Word.scale_eq]
  exact Earlier.restricted (A x w).pos (A x w).lt ((A x w).fiber_sub a) hsize

theorem Released.projected (h : g.Released x w) (v : g.Valid)
    (hy : g.m ≤ y) : g.Projected A C y x w := by
  intro a ha

  have ha' := ha
  rw [h.slice_D A v hy,mem_range] at ha'
  refine ⟨a,0,1,by simp,by simp,?_⟩
  rw [h.slice_fiber A v ha,h.zero_D A v,h.slice_D A v hy,h.radix A v y]
  exact Earlier.clipped (by rw [h.freeCount_eq hy]; exact Nat.pow_le_pow_right (by decide) (min_le_left _ _)) ha'

theorem Projected.add (h : g.Projected A C y x w)
    (h' : g.Projected A C y (x+w) n) (hC : 0 ≤ C)
    (hq : (g.slice A 0 x w).q = (g.slice A y x w).q) :
    g.Projected A C y x (w+n) := by
  intro a ha

  rw [slice_add,Word.join_mem] at ha
  obtain ⟨d,e,k,he,hk,h1⟩ := h _ ha.1
  obtain ⟨d',e',k',he',hk',h2⟩ := h' _ ha.2
  have hk'0 := zero_le_one.trans h2.facts.loss_one
  refine ⟨d + (g.slice A y x w).q*d', e+e', k*k', ?_,?_,?_⟩
  · rw [add_mul]
    omega
  · rw [pow_add]
    exact mul_le_mul hk hk' hk'0 (by positivity)
  rw [slice_add,slice_add,Word.join_q,Word.fiber_join,Word.join_D,Word.join_D,
    freeCount_add,Nat.cast_mul,hq]
  exact h1.join h2

theorem projected (v : g.Valid) (hA : Radices A) (hy : g.m ≤ y) (hC : 1 ≤ C)
    (hc : g.CostLimit A C) (hx : g.Edge x) (hw : g.Edge (x+w)) :
    g.Projected A C y x w := by
  refine segment_induction v (P := g.Projected A C y) ?_ ?_ ?_ ?_ hx hw
  · intro a _ b hb

    rw [slice_zero, Word.free_D, pow_zero, mem_range] at hb
    have he : (Word.free 0).fiber b = {0} := by
      ext z
      simp [Word.mem_fiber,Word.free_D,Word.free_code,Nat.mod_one]
    refine ⟨0,0,1,by simp,by simp,?_⟩
    rw [slice_zero, slice_zero, he, Word.free_D, Word.free_q, pow_zero, range_one]
    simpa [freeCount] using
      (Earlier.clipped (q := 1) (r := 1) (d := 0) le_rfl one_pos)
  · intro a z hz
    rcases hz.cases with h | ⟨rfl,rfl⟩
    · exact h.projected v hy hc
    · exact Released.projected (Or.inr ⟨le_rfl,le_rfl⟩) v hy
  · exact fun _ _ hh ↦ Released.projected (Or.inl hh) v hy
  · intro a z r he₁ he₂ _ ha hb
    exact ha.add hb (zero_le_one.trans hC) ((slice_radix v hA 0 he₁ he₂).trans
      (slice_radix v hA y he₁ he₂).symm)

end Grid

namespace Prepared
variable {B : ℕ → ℕ} {A : Library} {j : ℕ} {C : ℝ}

theorem cost_limit (hA : Prepared B A)
    (hC : ∀ x w, (Grid.schedule B j).Slot x w → (A x w).cost ≤ C) :
    (Grid.schedule B j).CostLimit A C := by
  intro x w h
  have hc := hA.stage_core h.1
  refine ⟨?_,hc.scale_hi.trans (hC _ _ h.1)⟩
  have h' := hc.scale_lo
  rw [Word.scale_eq, Real.one_le_sqrt, one_le_div (Nat.cast_pos.mpr (A x w).pos)] at h'
  exact_mod_cast h'

end Prepared
end Erdos66
end
end

/- Experiment -/
section
/-! A single finite Bernoulli space for both adjacent and distant stages.
A vertex carries its stage and the integer obtained by recoding the low
digits. We include unused labels in the domain, so every full column has
the same index type. -/


noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66
open Digit Grid

namespace Word
variable (W : Word)

def encode (n : ℕ) := W.code n + W.q*(n/W.q)

theorem encode_div (n : ℕ) : W.encode n / W.q = n / W.q := by
  rw [encode, Nat.add_mul_div_left _ _ W.pos, Nat.div_eq_of_lt (W.code_lt _), Nat.zero_add]

theorem encode_mod (n : ℕ) : W.encode n % W.q = W.code n := by
  rw [encode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (W.code_lt _)]

theorem encode_eq (x y : ℕ) : W.encode x = W.encode y ↔
    W.code x = W.code y ∧ x/W.q = y/W.q :=
  ⟨pack_inj (W.code_lt _) (W.code_lt _), fun ⟨hx,hy⟩ ↦ by rw [encode, encode, hx,hy]⟩

end Word

namespace Experiment

abbrev V := ℕ × ℕ

variable (B : ℕ → ℕ) (A : Library)

def word (j : ℕ) := (schedule B j).lower A

def S (N : ℕ) : Finset V :=
  (range (N+2)).biUnion fun j ↦ (Ico (X B j) (X B (j+1))).image fun n ↦ (j,n)

def p (c : ℝ) (B : ℕ → ℕ) (A : Library) (v : V) : ℝ :=
  sample c (word B A v.1).q (word B A v.1).tile.density v.2

def selected (C : Finset V) : Set ℕ :=
  {n | ∃ j : ℕ, X B j ≤ n ∧ n < X B (j+1) ∧ n % (word B A j).q ∈ (word B A j).D ∧
        (j,(word B A j).encode n) ∈ C}

theorem mem_S {N j n : ℕ} :
    (j,n) ∈ S B N ↔ j < N+2 ∧ X B j ≤ n ∧ n < X B (j+1) := by
  simp [S, mem_biUnion, mem_Ico]

theorem selected_iff {j n : ℕ} {C : Finset V}
    (hl : X B j ≤ n) (hr : n < X B (j+1)) :
    n ∈ selected B A C ↔ n % (word B A j).q ∈ (word B A j).D ∧ (j,(word B A j).encode n) ∈ C := by
  refine ⟨fun ⟨k,hk,hk',h⟩ ↦ ?_, fun h ↦ ⟨j,hl,hr,h⟩⟩
  have h₁ := (strict_X B).lt_iff_lt.mp (hk.trans_lt hr)
  have h₂ := (strict_X B).lt_iff_lt.mp (hl.trans_lt hk')
  have : k = j := by omega
  subst k
  exact h

theorem zero_notMem (C : Finset V) : 0 ∉ selected B A C := by
  rintro ⟨j,hj,_⟩
  exact (X_pos B j).not_ge hj

end Experiment
end Erdos66
end
end

/- Match -/
section
/-! Adjacent stages use the same radix even when their top digits
start at different positions. The left diagonal estimate is retained
for the case when the two stages coincide. -/


noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66.Word
open Digit

def Matched (U V : Word) (q : ℕ) (ε P : ℝ) (z r : ℕ) : Prop :=
  ∃ (F G : Tile q) (hf : F.Periodic) (hg : G.Periodic),
    U = ⟨q,F,hf⟩ ∧ V = ⟨q,G,hg⟩ ∧ F.Controlled G ε P z r ∧ (F.table F).LocalBound Eq P

variable {U V W Y : Word} {q t z r z' r' w : ℕ} {ε P P' C : ℝ}

theorem Matched.add (h : U.Matched V q ε P z r) (h' : W.Matched Y t ε P' z' r')
    (he : 0 ≤ ε) (he' : ε ≤ 1) :
    (U.join W).Matched (V.join Y) (q*t) ε (P*P') (z+z') (r*r') := by
  obtain ⟨F,G,hf,hg,rfl,rfl,hfg,hb⟩ := h
  obtain ⟨F',G',hf',hg',rfl,rfl,hfg',hb'⟩ := h'
  exact ⟨_,_,hf.join hf',hg.join hg',rfl,rfl,hfg.join hfg' he he',Tile.loops_join hb hb'⟩

theorem Matched.mono (h : U.Matched V q ε P z r) (hp : P ≤ P') :
    U.Matched V q ε P' z r := by
  obtain ⟨F,G,hf,hg,rfl,rfl,hfg,hb⟩ := h
  exact ⟨_,_,hf,hg,rfl,rfl,hfg.mono hp le_rfl,hb.mono hp⟩

private theorem rows_pos {α β : Type*} (D : Labeled α β) (hd : 0 < D.q) :
    0 < #D.rows := card_pos.mpr ⟨_,mem_image_of_mem _ (mem_range.mpr hd)⟩

theorem common (h : U.tile.Good ε C) (he : 0 ≤ ε) (he' : ε ≤ 1) (hq : U.q = 2^w) :
    ∃ r : ℕ, 0 < r ∧ log r ≤ (1 + 2*ε*w)*log 2 ∧ U.Matched U (2^w) ε (2*C) 1 r := by
  let b := #(U.tile.table U.tile).rows
  have hb : 0 < b := rows_pos (U.tile.table U.tile) U.pos
  refine ⟨b*(b*2),by positivity,?_,?_⟩
  · have hb' := Nat.cast_pos (α := ℝ) |>.mpr hb
    have hl : log b ≤ ε * log (U.q:ℝ) := h.records
    rw [hq,log_power_two] at hl
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, log_mul hb'.ne' (by positivity),
      log_mul hb'.ne' (by norm_num)]
    linarith
  rw [← hq]
  exact ⟨_,_,U.periodic,U.periodic,rfl,rfl,h.common he le_rfl he',h.localBound he' _⟩

theorem left_free (h : U.tile.Good ε C) (hq : U.q = 2^w) :
    (free w).Matched U (2^w) ε (2*C) 0 (2^w) := by
  have he : free w = ⟨U.q,Tile.free _ U.pos,Tile.periodic_free _⟩ := by
    refine ext hq.symm ?_ ?_
    · intro x
      change x ∈ range (2^w) ↔ x ∈ range U.q
      rw [hq]
    intro x
    change x % (2^w) = x % U.q
    rw [hq]
  rw [he,← hq]
  exact ⟨_,_,Tile.periodic_free _,U.periodic,rfl,rfl,
    Tile.left_free U.tile h.scale_lo (h.scale_hi.trans (by linarith [h.cap])) ε,
    (Tile.loops_free _).mono (by linarith [h.cap])⟩

theorem right_free (h : U.tile.Good ε C) (he : ε ≤ 1) (hq : U.q = 2^w) :
    U.Matched (free w) (2^w) ε (2*C) 0 (2^w) := by
  have heq : free w = ⟨U.q,Tile.free _ U.pos,Tile.periodic_free _⟩ := by
    refine ext hq.symm ?_ ?_
    · intro x
      change x ∈ range (2^w) ↔ x ∈ range U.q
      rw [hq]
    intro x
    change x % (2^w) = x % U.q
    rw [hq]
  rw [heq,← hq]
  exact ⟨_,_,U.periodic,Tile.periodic_free _,rfl,rfl,
    Tile.right_free U.tile h.scale_lo (h.scale_hi.trans (by linarith [h.cap])) ε,h.localBound he _⟩

theorem both_free (hC : 1 ≤ C) (w : ℕ) (ε : ℝ) :
    (free w).Matched (free w) (2^w) ε (2*C) 0 (2^w) :=
  Matched.mono ⟨_,_,(free w).periodic,(free w).periodic,rfl,rfl,Tile.both_free _ ε,
    Tile.loops_free _⟩ (by linarith)

end Erdos66.Word
end
end

/- GridMatch -/
section
/-! Counting lists across a common refinement. A shared restricted
position incurs two ordinary lists and one bit. Each free side costs at
most the actual bit length released on that side. -/


noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66.Grid

variable {g g' : Grid} {A : Library} {x w t : ℕ} {ε C : ℝ}

def Catalog (g : Grid) (A : Library) (ε C : ℝ) : Prop :=
  ∀ x w, g.Restricted x w → (A x w).tile.Good ε C

def Summary (g g' : Grid) (A : Library) (ε C : ℝ) (x w : ℕ) : Prop :=
  ∃ k z r : ℕ, 0 < r ∧ k*g.l ≤ w ∧ z ≤ k ∧
    log r ≤ ((k:ℝ) + 2*ε*w + (g.freeBits (x+w) - (g.freeBits x:ℝ)) +
      (g'.freeBits (x+w) - (g'.freeBits x:ℝ)))*log 2 ∧
    (g.full A x w).Matched (g'.full A x w) (2^w) ε ((2*C)^k) z r

theorem Summary.add (h : g.Summary g' A ε C x w) (h' : g.Summary g' A ε C (x+w) t)
    (he : 0 ≤ ε) (he' : ε ≤ 1) : g.Summary g' A ε C x (w+t) := by
  obtain ⟨k,z,r,hr,hk,hz,hl,hd⟩ := h
  obtain ⟨k',z',r',hr',hk',hz',hl',hd'⟩ := h'
  refine ⟨k+k',z+z',r*r',by positivity,?_,Nat.add_le_add hz hz',?_,?_⟩
  · rw [add_mul]
    exact Nat.add_le_add hk hk'
  · rw [Nat.cast_mul, log_mul (Nat.cast_pos.mpr hr).ne' (Nat.cast_pos.mpr hr').ne',
      ← Nat.add_assoc x, Nat.cast_add, Nat.cast_add]
    linarith
  rw [full_add, full_add, pow_add, pow_add]
  exact hd.add hd' he he'

theorem summary_unit (hw : g.l ≤ w) (he : 0 ≤ ε) (he' : ε ≤ 1) (hC : 1 ≤ C)
    (v : g.Valid) (v' : g'.Valid) (hA : Radices A)
    (hc : g.Catalog A ε C) (hc' : g'.Catalog A ε C)
    (ha : g.Restricted x w ∨ g.Released x w) (hb : g'.SameOrFree x w) :
    g.Summary g' A ε C x w := by
  have hl : (0:ℝ) < log 2 := log_pos (by norm_num)
  have hew : 0 ≤ 2*ε*(w:ℝ) := by positivity
  have hw' : 1*g.l ≤ w := by rwa [one_mul]
  rcases ha with a | a <;> rcases hb with b | b
  · obtain ⟨r,hr,hlog,hh⟩ := Word.common (hc x w a) he he' (hA x w)
    refine ⟨1,1,r,hr,hw',le_rfl,?_,?_⟩
    · rw [a.bits,b.bits,sub_self,sub_self,add_zero,add_zero,Nat.cast_one]
      exact hlog
    rw [a.full A v, b.full A v', pow_one]
    exact hh
  · have rb : g'.Released x w := Or.inr b
    refine ⟨1,0,2^w,by positivity,hw',by decide,?_,?_⟩
    · rw [log_power_two,a.bits,rb.bits,Nat.cast_add,Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (by linarith) hl.le
    rw [a.full A v, rb.full A v', pow_one]
    exact Word.right_free (hc x w a) he' (hA x w)
  · refine ⟨1,0,2^w,by positivity,hw',by decide,?_,?_⟩
    · rw [log_power_two,a.bits,b.bits,Nat.cast_add,Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (by linarith) hl.le
    rw [a.full A v, b.full A v', pow_one]
    exact Word.left_free (hc' x w b) (hA x w)
  · have rb : g'.Released x w := Or.inr b
    refine ⟨1,0,2^w,by positivity,hw',by decide,?_,?_⟩
    · rw [log_power_two,a.bits,rb.bits,Nat.cast_add,Nat.cast_add,Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) w]) hl.le
    rw [a.full A v, rb.full A v', pow_one]
    exact Word.both_free hC _ _

theorem Slot.same_or_free (h : g.Slot x w) : g.SameOrFree x w := by
  rcases h.cases with h | ⟨rfl,rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨le_rfl,le_rfl⟩

theorem summary_lower (he : 0 ≤ ε) (he' : ε ≤ 1) (hC : 1 ≤ C)
    (v : g.Valid) (v' : g'.Valid) (hA : Radices A)
    (hc : g.Catalog A ε C) (hc' : g'.Catalog A ε C)
    (halign : ∀ a z, g.Slot a z → g'.SameOrFree a z) :
    g.Summary g' A ε C 0 g.m := by
  have hp : 0 < g.m := (Nat.mul_pos g.d_pos v.h_pos).trans_le g.m_lo
  refine lower_induction v (P := fun x w ↦ 0 < w → g.Summary g' A ε C x w) ?_ ?_ ?_ hp
  · exact fun _ _ hh ↦ False.elim (lt_irrefl _ hh)
  · intro a z h _
    refine summary_unit (h.range v).1 he he' hC v v' hA hc hc' ?_ (halign a z h)
    exact h.same_or_free.imp_right Or.inr
  intro a z b h h' hz
  by_cases hez : z = 0
  · subst z
    rw [zero_add] at hz ⊢
    exact h' hz
  by_cases heb : b = 0
  · subst b
    exact h hz
  exact (h (by omega)).add (h' (by omega)) he he'

theorem summary (he : 0 ≤ ε) (he' : ε ≤ 1) (hC : 1 ≤ C)
    (v : g.Valid) (v' : g'.Valid) (hA : Radices A)
    (hc : g.Catalog A ε C) (hc' : g'.Catalog A ε C)
    (halign : g = g' ∨ g.Aligned g') :
    g.Summary g' A ε C 0 g'.m := by
  rcases halign with rfl | h
  · exact summary_lower he he' hC v v hA hc hc (fun _ _ ha ↦ ha.same_or_free)
  rw [h.grows]
  apply (summary_lower he he' hC v v' hA hc hc' h.old).add _ he he'
  rw [zero_add]
  exact summary_unit v.l_le he he' hC v v' hA hc hc' (Or.inr (Or.inl le_rfl)) h.extra

end Erdos66.Grid
end
end

/- DigitsDiagonal -/
section
/-! The one equal column. Ordered label pairs use the same map on both
sides. Discard loops for the random graph and retain both orientations
in the exact table. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit.Diagonal

variable {α V : Type*} [Fintype α]
variable (l : α → V) (m : α → α → ℕ)

def pair (z : α × α) : Finset V := {l z.1, l z.2}

def active := (univ : Finset (α × α)).filter (fun z ↦ z.1 ≠ z.2 ∧ 0 < m z.1 z.2)

def edges := (active m).image (pair l)

theorem mem_edges {e : Finset V} :
    e ∈ edges l m ↔ ∃ a b, a ≠ b ∧ 0 < m a b ∧ {l a,l b} = e := by
  simp only [edges, active, pair, mem_image, mem_filter, mem_univ, true_and, Prod.exists,
    and_assoc]

theorem twoGraph {S : Finset V} (hl : Function.Injective l) (hs : ∀ u, l u ∈ S) :
    TwoGraph (edges l m) S where
  contained e he := by
    obtain ⟨u,v,_,_,rfl⟩ := (mem_edges l m).mp he
    exact insert_subset (hs u) (singleton_subset_iff.mpr (hs v))
  pair e he := by
    obtain ⟨u,v,h,_,rfl⟩ := (mem_edges l m).mp he
    exact card_pair (hl.ne h)

theorem sum_edges {w : Finset V → ℝ} (hw : ∀ e ∈ edges l m, 0 ≤ w e) :
    (∑ e ∈ edges l m, w e) ≤
      ∑ u, ∑ v, if u ≠ v ∧ 0 < m u v then w {l u, l v} else 0 := by
  have h := sum_image_le_of_nonneg (g := pair l) (s := active m) hw
  rw [active, sum_filter, Fintype.sum_prod_type] at h
  exact h

theorem graphMean_le (hl : Function.Injective l) {p : V → ℝ} (hp : ∀ u, 0 ≤ p (l u)) :
    graphMean (edges l m) p ≤ mass (p ∘ l) (p ∘ l) m := by
  unfold graphMean
  refine le_trans (sum_edges l m ?_) ?_
  · intro e he
    obtain ⟨u,v,h,_,rfl⟩ := (mem_edges l m).mp he
    rw [prod_pair (hl.ne h)]
    exact mul_nonneg (hp _) (hp _)
  · refine sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ ?_
    split_ifs with h
    · rw [prod_pair (hl.ne h.1)]
      exact le_mul_of_one_le_right (mul_nonneg (hp u) (hp v))
        (by exact_mod_cast (show 1 ≤ m u v from h.2))
    · exact mul_nonneg (mul_nonneg (hp u) (hp v)) (Nat.cast_nonneg _)

theorem neighbor_at (hl : Function.Injective l) {p : V → ℝ} (hp : ∀ u, 0 ≤ p (l u)) (a : α) :
    neighborMass (edges l m) p (l a) ≤
      (∑ v, p (l v) * m a v) + (∑ u, p (l u) * m u a) := by
  let w : Finset V → ℝ := fun e ↦ if l a ∈ e then ∏ t ∈ e.erase (l a), p t else 0
  have hw (e) (he : e ∈ edges l m) : 0 ≤ w e := by
    unfold w
    split
    · obtain ⟨u,v,_,_,rfl⟩ := (mem_edges l m).mp he
      refine prod_nonneg fun t ht ↦ ?_
      have ht' := (mem_erase.mp ht).2
      simp only [mem_insert, mem_singleton] at ht'
      rcases ht' with rfl | rfl <;> exact hp _
    · exact le_rfl
  rw [neighborMass, incidentEdges, sum_filter]
  refine le_trans (sum_edges l m hw) ?_
  calc
    _ ≤ ∑ u, ∑ v, ((if u = a then p (l v) * (m u v : ℝ) else 0) +
          (if v = a then p (l u) * (m u v : ℝ) else 0)) := by
      refine sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ ?_
      have ht (b) : 0 ≤ p (l b) * (m u v : ℝ) := mul_nonneg (hp b) (Nat.cast_nonneg _)
      by_cases h : u ≠ v ∧ 0 < m u v
      · rw [ite_eq_left h]
        have hf (b) := le_mul_of_one_le_right (hp b)
          (show (1:ℝ) ≤ m u v by exact_mod_cast (show 1 ≤ m u v from h.2))
        have hn : l u ∉ ({l v} : Finset V) := fun hh ↦ hl.ne h.1 (mem_singleton.mp hh)
        have hn' : l v ∉ ({l u} : Finset V) := fun hh ↦ hl.ne h.1 (mem_singleton.mp hh).symm
        by_cases hu : u = a
        · subst a
          simpa [w, h.1.symm, erase_insert hn] using hf v
        · by_cases hv : v = a
          · subst a
            rw [pair_comm (l u) (l v)]
            simpa [w, hu, erase_insert hn'] using hf u
          · simp [hu, hv, hl.eq_iff, Ne.symm hu, Ne.symm hv]
      · rw [ite_eq_right h]
        exact add_nonneg (ite_nonneg (ht _) le_rfl) (ite_nonneg (ht _) le_rfl)
    _ = _ := by
      simp_rw [sum_add_distrib]
      rw [sum_comm]
      simp

theorem neighbor_le (hl : Function.Injective l) {p : V → ℝ} (hp : ∀ u, 0 ≤ p (l u))
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hh : ∀ a, (∑ v, p (l v) * m a v) + (∑ u, p (l u) * m u a) ≤ Δ) (t : V) :
    neighborMass (edges l m) p t ≤ Δ := by
  by_cases ht : ∃ a, l a = t
  · obtain ⟨a,rfl⟩ := ht
    exact (neighbor_at l m hl hp a).trans (hh a)
  · have hz : incidentEdges (edges l m) t = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro e he hte
      obtain ⟨u,v,_,_,rfl⟩ := (mem_edges l m).mp he
      simp only [mem_insert, mem_singleton] at hte
      rcases hte with h | h
      · exact ht ⟨u,h.symm⟩
      · exact ht ⟨v,h.symm⟩
    rw [neighborMass, hz, sum_empty]
    exact hΔ

def hits (C : Finset V) := (active m).filter (fun z ↦ pair l z ⊆ C)

theorem mem_hits {C : Finset V} {u v : α} :
    (u,v) ∈ hits l m C ↔ u ≠ v ∧ 0 < m u v ∧ l u ∈ C ∧ l v ∈ C := by
  simp [hits, active, pair, and_assoc, insert_subset_iff]

theorem hits_card (hl : Function.Injective l) (C : Finset V) :
    #(hits l m C) ≤ 2 * #(presentEdges (edges l m) C) := by
  refine card_le_mul_card_image_of_maps_to (f := pair l) ?_ 2 ?_
  · intro z hz
    obtain ⟨ha,hc⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_image_of_mem _ ha,hc⟩
  · intro e he
    obtain ⟨a,b,_,_,rfl⟩ := (mem_edges l m).mp (mem_filter.mp he).1
    refine le_trans (card_le_card (t := {(a,b),(b,a)}) ?_) card_le_two
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hh⟩ := mem_filter.mp h
    have hn := ((mem_hits l m).mp hx).1
    have hx' : l x ∈ ({l a,l b} : Finset V) := hh ▸ (show l x ∈ pair l (x,y) by simp [pair])
    have hy' : l y ∈ ({l a,l b} : Finset V) := hh ▸ (show l y ∈ pair l (x,y) by simp [pair])
    simp only [mem_insert, mem_singleton, hl.eq_iff] at hx' hy'
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> simp_all

open ColumnMaps

theorem selected_le (hl : Function.Injective l) (C : Finset V)
    {G : ℝ} (hG : 0 ≤ G) (h : ∀ u v, (m u v : ℝ) ≤ G) :
    mass (selected C ∘ l) (selected C ∘ l) m ≤
      ((∑ u, ∑ v, if u = v then m u v else 0 : ℕ) : ℝ) +
        2 * #(presentEdges (edges l m) C) * G := by
  have hc : ((#(hits l m C) : ℝ) * G) ≤ 2 * #(presentEdges (edges l m) C) * G := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hits_card l m hl C) hG
  refine le_trans ?_ (add_le_add_right hc _)
  change _ ≤ _ + ((_ : ℕ) : ℝ) * G
  rw [← nsmul_eq_mul, ← sum_const, hits, sum_filter, active, sum_filter, Fintype.sum_prod_type]
  simp only [Nat.cast_sum, ← sum_add_distrib]
  refine sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ ?_
  by_cases he : u = v
  · subst v
    by_cases ha : l u ∈ C <;> simp [selected, ha]
  · by_cases hp : 0 < m u v
    · by_cases ha : l u ∈ C <;> by_cases hb : l v ∈ C <;>
        simp [selected, he, hp, pair, ha, hb, insert_subset_iff, h u v]
    · simp [he, Nat.eq_zero_of_not_pos hp]

end Erdos66.Digit.Diagonal
end
end

/- DigitsEstimate -/
section
/-! The same finite convolution, evaluated at vertex probabilities or at
the indicator of a sample. The self term keeps both orientations. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

def lifted {V : Type*} {q : ℕ} (A : Tile q) (f : ℕ → Fin q → V) (p : V → ℝ) (x : ℕ) :=
  p (f (x/q) (A.τ (x % q)))

theorem lifted_pack {V : Type*} {q : ℕ} (A : Tile q) (f : ℕ → Fin q → V)
    (p : V → ℝ) {x : ℕ} (hx : x < q) (a : ℕ) :
    lifted A f p (x+q*a) = p (f a (A.τ x)) := by
  rw [lifted, pack_mod hx, pack_div hx]

theorem masked_ext {q : ℕ} (_hq : 0 < q) {D L : Finset ℕ} {f g : ℕ → ℝ}
    (he : ∀ a ∈ L, ∀ x ∈ D, f (x+q*a) = g (x+q*a)) :
    masked q D L f = masked q D L g := by
  funext x
  unfold masked
  split_ifs with h
  · have H := he _ h.2 _ h.1
    rwa [Nat.mod_add_div] at H
  · rfl

theorem conv_cut_zero {f g : ℕ → ℝ} {a b i j n : ℕ} (hn : b+j ≤ n) :
    conv (cut f a b) (cut g i j) n = 0 := by
  refine sum_eq_zero fun p hp ↦ ?_
  have h := mem_antidiagonal.mp hp
  unfold cut
  split_ifs <;> first | omega | simp

namespace NearData
variable {V : Type*} {q : ℕ} {S : Finset V} {p : V → ℝ}
    {ε η c P W L : ℝ} {z r κ D : ℕ}
variable (N : NearData V q)

def width := q*N.b + q*N.j

def targets := range N.width

def tests (e : Bool) (n : ℕ) :=
  N.map.test (N.A.table N.B) (Ico N.a N.b) (Ico N.i N.j) e n

def ordered (p : V → ℝ) (n : ℕ) :=
  ∑ e, (N.tests e n).productMean p (N.tests e n).weight

def diagMass (p : V → ℝ) (n : ℕ) (j : Bool × ℕ) :=
  mass (p ∘ N.map.left j.2) (p ∘ N.map.left j.2)
    ((N.A.table N.B).entry (n % q) false j.1)

def diagonal (p : V → ℝ) (n : ℕ) :=
  ∑ j ∈ selfIndices (Ico N.a N.b) (n/q), N.diagMass p n j

def estimate (p : V → ℝ) (n : ℕ) :=
  conv (masked q N.A.D (Ico N.a N.b) (lifted N.A N.map.left p))
    (masked q N.B.D (Ico N.i N.j) (lifted N.B N.map.right p)) n

def ideal (c : ℝ) (n : ℕ) :=
  conv (cut (weight c) (q*N.a) (q*N.b)) (cut (weight c) (q*N.i) (q*N.j)) n

theorem error_eq (c : ℝ) (C : Finset V) (n : ℕ) :
    N.error c C n = |N.estimate (ColumnMaps.selected C) n - N.ideal c n| := by
  rw [estimate, masked_Ico N.A.pos, masked_Ico N.B.pos]
  rfl

theorem error_of_not_mem {n : ℕ} (hn : n ∉ N.targets) (c : ℝ) (C : Finset V) :
    N.error c C n = 0 := by
  have h : q*N.b + q*N.j ≤ n := not_lt.mp (mt mem_range.mpr hn)
  rw [error, left, right, conv_cut_zero h, conv_cut_zero h, sub_self, abs_zero]

theorem lifted_encodes (p : V → ℝ) :
    N.map.Encodes (N.A.table N.B) (Ico N.a N.b) (Ico N.i N.j) p
      (lifted N.A N.map.left p) (lifted N.B N.map.right p) :=
  ⟨fun _ _ _ hx ↦ (lifted_pack N.A _ _ (N.A.lt _ hx) _).symm,
    fun _ _ _ hy ↦ (lifted_pack N.B _ _ (N.B.lt _ hy) _).symm⟩

variable {N}

theorem estimate_cross (h : N.b ≤ N.i) (p : V → ℝ) (n : ℕ) :
    N.estimate p n = N.ordered p n := by
  exact (N.lifted_encodes p).cross (fun _ ha _ hb ↦
    ((mem_Ico.mp ha).2.trans_le h).trans_le (mem_Ico.mp hb).1) n

theorem Self.estimate (h : N.Self P) (p : V → ℝ) (n : ℕ) :
    N.estimate p n = 2 * N.ordered p n + N.diagonal p n := by
  obtain ⟨hA,_,ha,hb,hm,_⟩ := h
  have H := N.lifted_encodes p
  rw [← ha, ← hb, ← hm, ← hA] at H
  have he := H.self rfl n
  unfold NearData.estimate ordered tests diagonal diagMass
  rw [← ha, ← hb, ← hm, ← hA]
  refine he.trans ?_
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' := (mem_selfIndices.mp hj).1
  have hc := H.component hj' hj' (n % q) j.1
  rw [← hm] at hc
  exact hc.symm

theorem Sampling.estimate (h : N.Sampling c S p) (n : ℕ) :
    N.estimate p n =
    conv (masked q N.A.D (Ico N.a N.b) (sample c N.d N.A.density))
      (masked q N.B.D (Ico N.i N.j) (sample c N.e N.B.density)) n := by
  have H := N.lifted_encodes p
  unfold NearData.estimate
  rw [masked_ext N.A.pos (f := lifted N.A N.map.left p)
    (g := sample c N.d N.A.density) (D := N.A.D) (L := Ico N.a N.b)
    (fun _ ha _ hx ↦ (H.1 _ ha _ hx).symm.trans (h.encodes.1 _ ha _ hx))]
  rw [masked_ext N.B.pos (f := lifted N.B N.map.right p)
    (g := sample c N.e N.B.density) (D := N.B.D) (L := Ico N.i N.j)
    (fun _ hb _ hy ↦ (H.2 _ hb _ hy).symm.trans (h.encodes.2 _ hb _ hy))]

theorem estimate_error (hs : N.Sampling c S p) (hd : N.Sized D L P ε W z r κ)
    (hc : 0 < c) (hε : ε ≤ 1) (hk : 2 ≤ κ) (hη : 0 ≤ η) (he : 2 ≤ η*κ) (n : ℕ) :
    |N.estimate p n - N.ideal c n| ≤
      (relError ((1-ε)^z) ((1+ε)^z) η + 2*(1+ε)^z/κ) * (c * log ((n:ℝ)+2)) := by
  have hA := hd.data.profile.flatBlock hd.tol_nonneg hε (Tile.density_pos hd.data.left)
    (Tile.density_pos hd.data.right) (N.A.mean_eq N.B)
  rw [hs.estimate, masked_Ico N.A.pos, masked_Ico N.B.pos]
  exact hA.cut_error (b := N.b) (j := N.j) hc hk hη he hd.left hd.right
    hs.left_dvd hs.right_dvd n

end NearData
end Erdos66.Digit
end
end

/- DigitsTrial -/
section
/-! Explicit numerical tests for all targets of a pair of stages.
The parameter E majorizes c log(n+q+2), including the shifted targets
needed when the two carries are compared. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

structure Trial where
  G : ℝ
  M : ℝ
  H : ℝ
  R : ℝ
  D : ℝ
  η : ℝ
  a : ℝ
  u : ℝ
  x : ℝ
  y : ℝ
  t : ℕ

namespace Trial

variable (T : Trial)

def allowance := ColumnTest.allowance T.G T.D T.x T.y (T.t+1) T.t

def omission (P : ℝ) :=
  P + 2 * ((2*(T.t+1)^2 : ℕ) : ℝ) * T.G + exp (-T.R)

def loss (ε P E : ℝ) (z κ : ℕ) :=
  (relError ((1-ε)^z) ((1+ε)^z) T.η + 2*(1+ε)^z/κ) * E +
    4 * T.allowance + T.omission P

def risk (L W : ℝ) :=
  2 * (exp (128*W) * ColumnTest.failure T.G T.M T.R T.D (exp (64*W))
    T.a T.u T.x T.y (T.t+1) T.t) +
    exp (64*L) * (3 * exp (-((T.t+1 : ℕ) : ℝ) * T.R))

structure Valid (ε P E : ℝ) (z κ : ℕ) : Prop where
  tol : ε ≤ 1
  columns : 2 ≤ κ
  variation : 0 ≤ T.η
  round : 2 ≤ T.η*κ
  weight : (((2^16)^z : ℕ) : ℝ) ≤ T.G
  total : (1+ε)^z * ((1+T.η)^2 * (2*E)) ≤ T.M
  heavy : (z * ε * (1+ε)^z) * ((1+T.η)^2 * (2*E)) ≤ T.H
  small : (1+ε)^z * (E/κ) ≤ exp (-T.R)
  degree : 2 * (P * √(E/κ)) ≤ exp (-T.R)
  second : 3 * T.M * exp (-T.R) ≤ exp (-T.D)
  light_param : T.a ∈ Set.Icc (0:ℝ) 1
  heavy_param : 0 ≤ T.u
  light_cost : 0 ≤ T.x
  heavy_cost : 0 ≤ T.y
  tilt : exp T.u * T.H ≤ T.y

variable {T} {ε P E : ℝ} {z κ : ℕ}

theorem Valid.weight_pos (h : T.Valid ε P E z κ) : 0 < T.G :=
  lt_of_lt_of_le (by positivity) h.weight

theorem Valid.allowance_nonneg (h : T.Valid ε P E z κ) : 0 ≤ T.allowance := by
  have hG := h.weight_pos
  have hx := h.light_cost
  have hy := h.heavy_cost
  unfold allowance ColumnTest.allowance
  positivity

theorem Valid.omission_nonneg (h : T.Valid ε P E z κ) (hP : 0 ≤ P) : 0 ≤ T.omission P := by
  have hG := h.weight_pos
  unfold omission
  positivity

theorem Valid.rel_nonneg (h : T.Valid ε P E z κ) (hε : 0 ≤ ε) :
    0 ≤ relError ((1-ε)^z) ((1+ε)^z) T.η + 2*(1+ε)^z/κ := by
  have hu := one_le_pow₀ (show 1 ≤ 1+ε by linarith) (n := z)
  have hv := one_le_pow₀ (show 1 ≤ 1+T.η by linarith [h.variation]) (n := 2)
  have hl := pow_le_one₀ (sub_nonneg.mpr h.tol) (show 1-ε ≤ 1 by linarith) (n := z)
  exact add_nonneg (sub_nonneg.mpr (hl.trans (one_le_mul_of_one_le_of_one_le hu hv)))
    (by positivity)

end Trial

namespace NearData

variable {V : Type*} {q D z r κ : ℕ} {N : NearData V q}
    {S : Finset V} {p : V → ℝ} {L P ε W c : ℝ}

theorem Sized.width (h : N.Sized D L P ε W z r κ) :
    (N.width : ℝ) ≤ exp (64*L) := by
  have H := h.length
  apply le_trans _ ((log_le_iff_le_exp (by positivity)).mp H)
  unfold NearData.width
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) N.b,
    Nat.cast_nonneg (α := ℝ) N.j]

theorem Sized.log_bound (h : N.Sized D L P ε W z r κ) {n : ℕ} (hn : n ≤ N.width+q) :
    log ((n:ℝ)+2) ≤ 64*L := by
  refine le_trans (log_le_log (by positivity) ?_) h.length
  have hn' : (n:ℝ) ≤ N.width+q := by exact_mod_cast hn
  unfold NearData.width at hn'
  push_cast at hn'
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem Sized.log_cost (h : N.Sized D L P ε W z r κ) (hc : 0 < c)
    {n : ℕ} (hn : n ≤ N.width+q) : c * log ((n:ℝ)+2) ≤ c * (64*L) :=
  mul_le_mul_of_nonneg_left (h.log_bound hn) hc.le

theorem Sized.column_count (h : N.Sized D L P ε W z r κ) (n : ℕ) (e : Bool) :
    ((#(N.tests e n).indices : ℕ) : ℝ) ≤ exp (64*W) := by
  refine le_trans ?_ ((log_le_iff_le_exp (by positivity)).mp h.columns)
  refine le_trans (Nat.cast_le.mpr (N.map.test_card _ _ _ _ _)) ?_
  rw [Nat.card_Ico]
  have hl : ((N.b-N.a : ℕ):ℝ) ≤ N.b := Nat.cast_le.mpr (Nat.sub_le _ _)
  linarith [Nat.cast_nonneg (α := ℝ) N.j]

theorem Sized.record_count (h : N.Sized D L P ε W z r κ) (e : Bool) :
    ((#(N.targets.image (N.tests e)) : ℕ) : ℝ) ≤ exp (128*W) := by
  have htop : ∀ n ∈ N.targets, n / (N.A.table N.B).q < N.b+N.j := by
    intro n hn
    apply (Nat.div_lt_iff_lt_mul N.A.pos).mpr
    rw [Nat.mul_comm, Nat.mul_add]
    exact mem_range.mp hn
  have hc := N.map.test_image (N.A.table N.B) (Ico N.a N.b) (Ico N.i N.j) e N.targets htop
  have hr : (r:ℝ) ≤ exp (64*W) := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · simp [hr, (exp_pos _).le]
    · exact (log_le_iff_le_exp (Nat.cast_pos.mpr hr)).mp h.records
  have hk := (log_le_iff_le_exp (by positivity)).mp h.columns
  refine le_trans (Nat.cast_le.mpr hc) ?_
  rw [Nat.cast_mul, Nat.cast_add, show 128*W = 64*W+64*W by ring, exp_add]
  exact mul_le_mul (by linarith) ((Nat.cast_le.mpr h.data.profile.records).trans hr)
    (Nat.cast_nonneg _) (exp_pos _).le

end NearData
end Erdos66.Digit
end
end

/- DigitsApply -/
section
/-! Uniform bounds for the unequal-column tests. The square root of
the radix times the sampling density is the scale used in the degree
bound, so the support sizes cancel exactly. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

theorem sample_le {q κ d x a n : ℕ} {A : Tile q} {c E : ℝ}
    (hc : 0 < c) (hs : 1 ≤ A.scale) (hk : 0 < κ) (ha : κ ≤ a)
    (hx : x < q) (hd : d ∣ q) (hn : x+q*a ≤ n) (hE : c * log ((n:ℝ)+2) ≤ E) :
    sample c d A.density (x+q*a) ≤ √(E/κ) / A.scale := by
  have hpos := zero_lt_one.trans_le hs
  have hρ := Tile.density_pos hs
  have hlo := ((in_column hx a).round hd).lower ha
  have hup := (Nat.mul_div_le (x+q*a) d).trans hn
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr A.pos
  rw [le_div_iff₀ hpos, ← A.density_scale, sample, ← mul_assoc, div_mul_cancel₀ _ hρ.ne']
  apply le_sqrt_of_sq_le
  rw [mul_pow, sq_sqrt hq.le, sq]
  exact ((le_div_iff₀ hq).mp (weight_pair_small hc A.pos hk hlo hlo hup hup)).trans
    (div_le_div_of_nonneg_right hE (Nat.cast_nonneg _))

theorem scale_cancel {u P R : ℝ} (h : 0 < u) (hP : 0 ≤ P) {x : ℝ}
    (ht : 2*(P * √x) ≤ exp (-R)) : √x / u * (P*u) ≤ exp (-R) := by
  have h₁ : √x / u * (P*u) = P * √x := by field_simp
  rw [h₁]
  linarith [mul_nonneg hP (sqrt_nonneg x)]

namespace NearData

variable {V : Type*} {q D z r κ : ℕ} {N : NearData V q}
    {S : Finset V} {p : V → ℝ} {L P ε W c : ℝ} {T : Trial}

theorem Sized.bounded (h : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hk : 0 < κ) :
    N.map.Bounded (Ico N.a N.b) (Ico N.i N.j) S p
      (√(c*(64*L)/κ) / N.A.scale) (√(c*(64*L)/κ) / N.B.scale) where
  nonneg v hv := (hs.prob v hv).1
  mem_left := hs.mem_left
  mem_right := hs.mem_right
  left_nonneg := div_nonneg (sqrt_nonneg _) N.A.scale_nonneg
  right_nonneg := div_nonneg (sqrt_nonneg _) N.B.scale_nonneg
  left a ha u := by
    obtain ⟨x,hx,hp⟩ := hs.upper_left a ha u
    have hlt := (in_column hx a).2.trans_le (Nat.mul_le_mul_left q (mem_Ico.mp ha).2)
    refine hp.trans (sample_le hc h.data.left hk (h.left.trans (mem_Ico.mp ha).1) hx
      hs.left_dvd hlt.le (h.log_cost hc ?_))
    unfold NearData.width
    omega
  right b hb v := by
    obtain ⟨x,hx,hp⟩ := hs.upper_right b hb v
    have hlt := (in_column hx b).2.trans_le (Nat.mul_le_mul_left q (mem_Ico.mp hb).2)
    refine hp.trans (sample_le hc h.data.right hk (h.right.trans (mem_Ico.mp hb).1) hx
      hs.right_dvd hlt.le (h.log_cost hc ?_))
    unfold NearData.width
    omega

theorem Sized.test_valid (h : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (ht : T.Valid ε P (c*(64*L)) z κ)
    (e : Bool) {n : ℕ} (hn : n ∈ N.targets) :
    ∃ U, (N.tests e n).Valid S p U T.G T.M T.H T.R T.D := by
  have hk := ht.columns
  have hb := h.bounded hs hc (by omega)
  have hn' : n < N.width := mem_range.mp hn
  have hE := h.log_cost hc (Nat.add_le_add_right hn'.le q)
  have hE' := h.log_cost hc (hn'.le.trans (Nat.le_add_right N.width q))
  have h₀ := h.tol_nonneg
  have hP := zero_le_one.trans h.data.bound
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (show (0:ℝ) ≤ 2 by norm_num))
    (sq_nonneg (1+T.η))
  refine ⟨_, ColumnMaps.test_valid hs.encodes hb h.data.profile h.data.degree h₀ ht.tol
    (Tile.density_pos h.data.left) (Tile.density_pos h.data.right) (N.A.mean_eq N.B) hc hk
    ht.variation ht.round (fun _ ha ↦ h.left.trans (mem_Ico.mp ha).1)
    (fun _ hb ↦ h.right.trans (mem_Ico.mp hb).1) hs.left_dvd hs.right_dvd ht.weight
    ?_ ?_ ?_ (scale_cancel (zero_lt_one.trans_le h.data.right) hP ht.degree)
    (scale_cancel (zero_lt_one.trans_le h.data.left) hP ht.degree) ht.second e⟩
  · exact (mul_le_mul_of_nonneg_left hmul (by positivity)).trans ht.total
  · exact (mul_le_mul_of_nonneg_left hmul (by positivity)).trans ht.heavy
  · exact (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hE' (Nat.cast_nonneg _)) (by positivity)).trans ht.small

theorem Sized.carry_tail (h : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (ht : T.Valid ε P (c*(64*L)) z κ) (e : Bool) :
    eventMass S.powerset (bernoulliWeight S p) (fun C ↦ ∃ n ∈ N.targets,
      T.allowance < |(N.tests e n).raw C - (N.tests e n).productMean p (N.tests e n).weight|) ≤
      exp (128*W) * ColumnTest.failure T.G T.M T.R T.D (exp (64*W))
        T.a T.u T.x T.y (T.t+1) T.t :=
  ColumnTest.all_records ht.weight_pos hs.prob (fun _ ↦ h.test_valid hs hc ht e)
    (fun n _ ↦ h.column_count n e) (exp_pos _).le (h.record_count e)
    ht.light_param ht.heavy_param ht.tilt _ _

end NearData
end Erdos66.Digit
end
end

/- DigitsEqual -/
section
/-! Equal-column self pairs. The loop bound uses no probability. The
remaining graph is simple after discarding the order of its edges. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

theorem sum_le_one_term {I : Type*} {A : Finset I} {f : I → ℝ} {M : ℝ}
    (hA : #A ≤ 1) (hM : 0 ≤ M) (h : ∀ i ∈ A, f i ≤ M) : (∑ i ∈ A, f i) ≤ M := by
  refine le_trans (sum_le_sum h) ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_of_le_one_left hM (by exact_mod_cast hA)

namespace NearData
variable {V : Type*} {q D z r κ : ℕ} {N : NearData V q}
    {S : Finset V} {p : V → ℝ} {L P ε W c : ℝ} {T : Trial}

def diagEdges (N : NearData V q) (n : ℕ) (j : Bool × ℕ) :=
  Diagonal.edges (N.map.left j.2) ((N.A.table N.B).entry (n % q) false j.1)

def many (N : NearData V q) (t n : ℕ) (C : Finset V) :=
  ∃ j ∈ selfIndices (Ico N.a N.b) (n/q),
    2*(t+1)^2 ≤ #(presentEdges (N.diagEdges n j) C)

theorem Self.mass_bound (h : N.Self P)
    (hd : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hL : 0 ≤ L) (ht : T.Valid ε P (c*(64*L)) z κ)
    (n : ℕ) {j : Bool × ℕ} (hj : j ∈ selfIndices (Ico N.a N.b) (n/q)) :
    N.diagMass p n j ≤ exp (-T.R) := by
  have ha := (mem_selfIndices.mp hj).1
  have hk := ht.columns
  have hb := hd.bounded hs hc (by omega)
  have he : (N.A.table N.B).mean = N.A.scale^2 := by rw [← h.1, N.A.scale_sq]
  have hpos := zero_lt_one.trans_le hd.data.left
  have hm : 0 < (N.A.table N.B).mean := he.symm ▸ (sq_pos_of_pos hpos)
  have h₀ := (hd.data.profile.supported n j.1).2
  let Z := c*(64*L)/κ
  have hZ : 0 ≤ Z := by unfold Z; positivity
  refine le_trans (mass_le hm hZ h₀ ?_) ht.small
  intro x y _
  have hxy := mul_le_mul (hb.left _ ha x) (hb.left _ ha y)
    (hb.nonneg _ (hb.mem_left _ ha y)) (hb.left_nonneg)
  refine (mul_le_mul_of_nonneg_left hxy hm.le).trans_eq ?_
  rw [he]
  change N.A.scale^2 * (√Z/N.A.scale * (√Z/N.A.scale)) = Z
  field_simp
  rw [sq_sqrt hZ]

theorem Self.graph_bounds (h : N.Self P)
    (hd : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hL : 0 ≤ L) (ht : T.Valid ε P (c*(64*L)) z κ)
    (n : ℕ) {j : Bool × ℕ} (hj : j ∈ selfIndices (Ico N.a N.b) (n/q)) :
    TwoGraph (N.diagEdges n j) S ∧ graphMean (N.diagEdges n j) p ≤ exp (-T.R) ∧
      ∀ v ∈ S, neighborMass (N.diagEdges n j) p v ≤ exp (-T.R) := by
  have ha := (mem_selfIndices.mp hj).1
  have hk := ht.columns
  have hb := hd.bounded hs hc (by omega)
  have hi := N.map.left_inj j.2
  have hm := hb.mem_left _ ha
  have h₀ := fun u ↦ hb.nonneg _ (hm u)
  refine ⟨Diagonal.twoGraph _ _ hi hm,
    (Diagonal.graphMean_le _ _ hi h₀).trans (h.mass_bound hd hs hc hL ht n hj), ?_⟩
  intro v _
  refine Diagonal.neighbor_le _ _ hi h₀ (exp_pos _).le ?_ v
  intro a
  have hq : n % q < (N.A.table N.B).q := Nat.mod_lt _ N.A.pos
  have hu := hd.data.degree.left_sum hq false j.1 a
  have hv := hd.data.degree.right_sum hq false j.1 a
  rw [← congrArg Tile.scale h.1] at hu
  have hu' := row_expectation hb.left_nonneg (hb.left _ ha) hu
  have hv' := row_expectation hb.left_nonneg (hb.left _ ha) hv
  have hpos := zero_lt_one.trans_le hd.data.left
  have H : √(c*(64*L)/κ) / N.A.scale * (P*N.A.scale) = P*√(c*(64*L)/κ) := by field_simp
  refine (add_le_add hu' hv').trans ?_
  rw [H, ← two_mul]
  exact ht.degree

theorem Self.many_tail (h : N.Self P)
    (hd : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hL : 0 ≤ L) (ht : T.Valid ε P (c*(64*L)) z κ) (n : ℕ) :
    eventMass S.powerset (bernoulliWeight S p) (N.many T.t n) ≤
      3 * exp (-((T.t+1 : ℕ) : ℝ) * T.R) := by
  have law := bernoulli_law S p hs.prob
  refine (eventMass_union_bound law.nonneg (selfIndices (Ico N.a N.b) (n/q))
    (fun j C ↦ 2*(T.t+1)^2 ≤ #(presentEdges (N.diagEdges n j) C))).trans ?_
  refine sum_le_one_term (selfIndices_card _ _) (by positivity) ?_
  intro j hj
  obtain ⟨hg,hm,hn⟩ := h.graph_bounds hd hs hc hL ht n hj
  exact law.many_edges_exp hg hm hn T.t

theorem Self.loop_bound (h : N.Self P) (n : ℕ) (e : Bool) :
    ((N.A.table N.B).rowTally Eq (n % q) false e : ℝ) ≤ P := by
  have H := h.2.2.2.2.2 _ (Nat.mod_lt n N.A.pos) false
  exact (Nat.cast_le.mpr ((N.A.table N.B).rowTally_tally Eq (n % q) false e)).trans H

theorem Self.diagonal_error (h : N.Self P)
    (hd : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hL : 0 ≤ L) (ht : T.Valid ε P (c*(64*L)) z κ)
    (n : ℕ) (C : Finset V) (hn : ¬ N.many T.t n C) :
    |N.diagonal (ColumnMaps.selected C) n - N.diagonal p n| ≤ T.omission P := by
  have hG := ht.weight_pos
  have hP := zero_le_one.trans hd.data.bound
  have h₁ : N.diagonal p n ≤ exp (-T.R) :=
    sum_le_one_term (selfIndices_card _ _) (exp_pos _).le (fun _ ↦ h.mass_bound hd hs hc hL ht n)
  have h₂ : N.diagonal (ColumnMaps.selected C) n ≤
      P + 2*((2*(T.t+1)^2 : ℕ):ℝ)*T.G := by
    refine sum_le_one_term (selfIndices_card _ _) (by positivity) ?_
    intro j hj
    have hcard : #(presentEdges (N.diagEdges n j) C) < 2*(T.t+1)^2 :=
      lt_of_not_ge fun hh ↦ hn ⟨j,hj,hh⟩
    refine le_trans (Diagonal.selected_le _ _ (N.map.left_inj _) C hG.le ?_)
      (add_le_add (h.loop_bound n j.1) ?_)
    · intro u v
      exact (Nat.cast_le.mpr (hd.data.profile.edge _ (Nat.mod_lt n N.A.pos) _ _ u v)).trans ht.weight
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard.le)
        (by norm_num)) hG.le
  have h₃ : 0 ≤ N.diagonal p n := by
    unfold diagonal diagMass mass
    simp only [Function.comp_apply]
    refine sum_nonneg fun j hj ↦ ?_
    have hp := fun u ↦ (hs.prob _ (hs.mem_left _ (mem_selfIndices.mp hj).1 u)).1
    exact sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦
      mul_nonneg (mul_nonneg (hp u) (hp v)) (Nat.cast_nonneg _)
  have h₄ : 0 ≤ N.diagonal (ColumnMaps.selected C) n := by
    unfold diagonal diagMass mass
    simp only [Function.comp_apply]
    have hsel (v : V) : 0 ≤ ColumnMaps.selected C v := by
      unfold ColumnMaps.selected
      split <;> norm_num
    exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg (hsel _) (hsel _)) (Nat.cast_nonneg _)
  rw [abs_le, Trial.omission]
  constructor <;> linarith

end NearData
end Erdos66.Digit
end
end

/- DigitsFiniteTail -/
section
/-! A simultaneous bound for all integer targets at a fixed pair of
stages. Only the equal-column graph spends a union over all integers. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit.NearData

variable {V : Type*} {q D z r κ : ℕ} {N : NearData V q}
    {S : Finset V} {p : V → ℝ} {L P ε W c : ℝ} {T : Trial}

def carryEvent (N : NearData V q) (p : V → ℝ) (T : Trial) (C : Finset V) :=
  ∃ e ∈ (univ : Finset Bool), ∃ n ∈ N.targets,
    T.allowance < |(N.tests e n).raw C - (N.tests e n).productMean p (N.tests e n).weight|

def selfEvent (N : NearData V q) (P : ℝ) (T : Trial) (C : Finset V) :=
  N.Self P ∧ ∃ n ∈ N.targets, N.many T.t n C

theorem Sized.carryEvent_le (h : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (ht : T.Valid ε P (c*(64*L)) z κ) :
    eventMass S.powerset (bernoulliWeight S p) (N.carryEvent p T) ≤
      2 * (exp (128*W) * ColumnTest.failure T.G T.M T.R T.D (exp (64*W))
        T.a T.u T.x T.y (T.t+1) T.t) := by
  unfold carryEvent
  refine le_trans (eventMass_union_bound (bernoulli_law S p hs.prob).nonneg _ _) ?_
  rw [Fintype.sum_bool, two_mul]
  exact add_le_add (h.carry_tail hs hc ht true) (h.carry_tail hs hc ht false)

theorem Sized.selfEvent_le (h : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hL : 0 ≤ L) (ht : T.Valid ε P (c*(64*L)) z κ) :
    eventMass S.powerset (bernoulliWeight S p) (N.selfEvent P T) ≤
      exp (64*L) * (3 * exp (-((T.t+1 : ℕ) : ℝ) * T.R)) := by
  by_cases he : N.Self P
  · have law := bernoulli_law S p hs.prob
    refine le_trans (eventMass_mono law.nonneg (fun _ _ hC ↦ hC.2)) ?_
    refine le_trans (eventMass_union_bound law.nonneg N.targets (N.many T.t)) ?_
    have hw : (#N.targets : ℝ) ≤ exp (64*L) := by rw [targets, card_range]; exact h.width
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (by positivity))
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun n _ ↦ he.many_tail h hs hc hL ht n
  · have hzero : eventMass S.powerset (bernoulliWeight S p) (N.selfEvent P T) = 0 := by
      simp [eventMass, selfEvent, he]
    rw [hzero]
    positivity

theorem ordered_error {C : Finset V} (hC : ¬ N.carryEvent p T C)
    {n : ℕ} (hn : n ∈ N.targets) :
    |N.ordered (ColumnMaps.selected C) n - N.ordered p n| ≤ 2 * T.allowance := by
  have hh (e : Bool) :
      |(N.tests e n).productMean (ColumnMaps.selected C) (N.tests e n).weight -
        (N.tests e n).productMean p (N.tests e n).weight| ≤ T.allowance := by
    have H := le_of_not_gt (fun h ↦ hC ⟨e,mem_univ _,n,hn,h⟩)
    unfold tests at H ⊢
    rw [ColumnMaps.raw_selected] at H
    exact H
  rw [ordered, ordered, ← sum_sub_distrib, Fintype.sum_bool, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (hh true) (hh false))

theorem Sized.estimate_deviation (h : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hL : 0 ≤ L) (ht : T.Valid ε P (c*(64*L)) z κ)
    {C : Finset V} (ho : ¬ N.carryEvent p T C) (he : ¬ N.selfEvent P T C)
    {n : ℕ} (hn : n ∈ N.targets) :
    |N.estimate (ColumnMaps.selected C) n - N.estimate p n| ≤
      4*T.allowance + T.omission P := by
  have ho' := ordered_error ho hn
  rcases h.shape with hself | hcross
  · have hdiag := hself.diagonal_error h hs hc hL ht n C (fun hm ↦ he ⟨hself,n,hn,hm⟩)
    rw [hself.estimate, hself.estimate, abs_le]
    rw [abs_le] at hdiag ho'
    constructor <;> linarith
  · rw [estimate_cross hcross, estimate_cross hcross]
    exact ho'.trans (by linarith [ht.allowance_nonneg,
      ht.omission_nonneg (zero_le_one.trans h.data.bound)])

theorem Sized.no_exception (h : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hL : 0 ≤ L) (ht : T.Valid ε P (c*(64*L)) z κ)
    {C : Finset V} (ho : ¬ N.carryEvent p T C) (he : ¬ N.selfEvent P T C)
    (n : ℕ) : N.error c C n ≤ T.loss ε P (c*(64*L)) z κ := by
  have hrel := ht.rel_nonneg h.tol_nonneg
  unfold Trial.loss
  by_cases hn : n ∈ N.targets
  · rw [N.error_eq]
    have hn' : n ≤ N.width + q := (mem_range.mp hn).le.trans (Nat.le_add_right _ _)
    have H := (estimate_error hs h hc ht.tol ht.columns ht.variation ht.round n).trans
      (mul_le_mul_of_nonneg_left (h.log_cost hc hn') hrel)
    exact (abs_sub_le _ (N.estimate p n) _).trans
      ((add_le_add (h.estimate_deviation hs hc hL ht ho he hn) H).trans_eq (by ring))
  · rw [N.error_of_not_mem hn]
    exact add_nonneg (add_nonneg (mul_nonneg hrel (by positivity))
      (mul_nonneg (by norm_num) ht.allowance_nonneg))
      (ht.omission_nonneg (zero_le_one.trans h.data.bound))

theorem Sized.simultaneous (h : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hL : 0 ≤ L) (ht : T.Valid ε P (c*(64*L)) z κ) :
    eventMass S.powerset (bernoulliWeight S p)
      (fun C ↦ ∃ n : ℕ, T.loss ε P (c*(64*L)) z κ < N.error c C n) ≤ T.risk L W := by
  have law := bernoulli_law S p hs.prob
  refine le_trans (eventMass_mono law.nonneg ?_) ((eventMass_or law.nonneg
    (N.carryEvent p T) (N.selfEvent P T)).trans
      (add_le_add (h.carryEvent_le hs hc ht) (h.selfEvent_le hs hc hL ht)))
  rintro C _ ⟨n,hn⟩
  by_contra! H
  exact hn.not_ge (h.no_exception hs hc hL ht H.1 H.2 n)

end Erdos66.Digit.NearData
end
end

/- DigitsConstants -/
section
/-! A choice of parameters with truncation order proportional to the
number of digits. The threshold does not depend on the requested
accuracy, the digit construction constants, or the target. -/


open Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

namespace Scale

def rate (c : ℝ) := 1 + 1024*c

def G (D : ℕ) := (2:ℝ)^(256*D)

def t (D : ℕ) := 1048576*D

def hits (D : ℕ) := ((2*(t D+1)^2 : ℕ):ℝ)

def R (D : ℕ) (L : ℝ) := L/(512*D)

def param (c β : ℝ) := β/(2*rate c)

def exponent (c β : ℝ) := param c β * β / 8

def trial (c β L ε : ℝ) (D z : ℕ) : Trial where
  G := G D
  M := rate c * L
  H := z * ε * (rate c * L)
  R := R D L
  D := R D L / 2
  η := 1/D
  a := param c β
  u := 2 * G D
  x := β*L
  y := β*L
  t := t D

end Scale

open Scale in
def threshold (c : ℝ) (D : ℕ) :=
  max (8 * Scale.rate c * (2048*D)^2)
    ((D:ℝ) * ((((t D+1 : ℕ) : ℝ)+2) * (hits D * G D) + G D))

/-- All hypotheses used in the scalar estimates. -/
structure Scale (c L P ε W : ℝ) (D z κ : ℕ) : Prop where
  positive : 0 < c
  many : 2 ≤ D
  length : threshold c D ≤ L
  growth : P^2 ≤ L
  bound : 1 ≤ P
  positions : z ≤ 16*D
  tol_nonneg : 0 ≤ ε
  tol : ε ≤ exp (-((2:ℝ)^(512*D)))
  step_low : L ≤ 64 * D * W
  step_high : D * W ≤ 64 * L
  start : W ≤ log κ

namespace Scale
variable {c L P ε W : ℝ} {D z κ : ℕ}

theorem G_pos (D : ℕ) : 0 < G D := by unfold G; positivity

theorem hits_pos (D : ℕ) : 0 < hits D := by unfold hits; positivity

theorem rate_ge_one (hc : 0 < c) : 1 ≤ rate c := by unfold rate; linarith

theorem cast_many (h : Scale c L P ε W D z κ) : (2:ℝ) ≤ D := by exact_mod_cast h.many

theorem D_pos (h : Scale c L P ε W D z κ) : (0:ℝ) < D := by linarith [h.cast_many]

theorem rate_pos (h : Scale c L P ε W D z κ) : 0 < rate c :=
  zero_lt_one.trans_le (rate_ge_one h.positive)

theorem L_bound (h : Scale c L P ε W D z κ) :
    8 * rate c * (2048*D)^2 ≤ L :=
  (le_max_left _ _).trans h.length

theorem L_large (h : Scale c L P ε W D z κ) : (D:ℝ)^2 ≤ L := by
  have H := mul_le_mul_of_nonneg_right (rate_ge_one h.positive) (sq_nonneg (2048*(D:ℝ)))
  nlinarith [h.L_bound, sq_nonneg (D:ℝ)]

theorem L_ge_D (h : Scale c L P ε W D z κ) : (D:ℝ) ≤ L := by
  nlinarith [h.cast_many, h.L_large]

theorem L_pos (h : Scale c L P ε W D z κ) : 0 < L := h.D_pos.trans_le h.L_ge_D

theorem R_pos (h : Scale c L P ε W D z κ) : 0 < R D L :=
  div_pos h.L_pos (mul_pos (by norm_num) h.D_pos)

theorem W_bound (h : Scale c L P ε W D z κ) : 8*R D L ≤ W := by
  rw [R, ← mul_div_assoc, div_le_iff₀ (mul_pos (by norm_num) h.D_pos)]
  linarith [h.step_low]

theorem truncation (h : Scale c L P ε W D z κ) :
    (((t D+1 : ℕ) : ℝ)+2) * (hits D * G D) + G D ≤ L/D := by
  rw [le_div_iff₀ h.D_pos, mul_comm]
  exact (le_max_right _ _).trans h.length

theorem target_size (h : Scale c L P ε W D z κ) : P ≤ L/D := by
  rw [le_div_iff₀ h.D_pos]
  nlinarith [sq_nonneg (P-(D:ℝ)), h.L_large, h.growth]

theorem multiplication (h : Scale c L P ε W D z κ) :
    8 * rate c * L ≤ exp (R D L / 2) := by
  have hd := h.D_pos
  have hr := h.R_pos
  have he : R D L / 4 ≤ exp (R D L / 4) := by linarith [add_one_le_exp (R D L / 4)]
  rw [show R D L / 2 = R D L / 4 + R D L / 4 by ring, exp_add, ← sq]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) he 2)
  rw [R, div_div, show 512*(D:ℝ)*4 = 2048*D by ring, div_pow,
    le_div_iff₀ (by positivity)]
  have H := mul_le_mul_of_nonneg_right h.L_bound h.L_pos.le
  linarith

theorem k_big (h : Scale c L P ε W D z κ) : exp (8*R D L) ≤ κ := by
  have hκ : 0 < κ := by
    by_contra! hκ
    have h' := h.start
    rw [Nat.eq_zero_of_le_zero hκ, Nat.cast_zero, log_zero] at h'
    linarith [h.W_bound, h.R_pos]
  exact (le_log_iff_exp_le (Nat.cast_pos.mpr hκ)).mp (h.W_bound.trans h.start)

theorem k_le (h : Scale c L P ε W D z κ) : 2*(D:ℝ) ≤ κ := by
  have h₁ := mul_le_mul_of_nonneg_right (rate_ge_one h.positive) h.L_pos.le
  have h₂ := exp_le_exp.mpr (show R D L / 2 ≤ 8*R D L by linarith [h.R_pos])
  linarith [h.L_ge_D,h.D_pos,h.multiplication,h.k_big]

theorem k_ge_two (h : Scale c L P ε W D z κ) : 2 ≤ κ := by
  exact_mod_cast (show (2:ℝ) ≤ κ by linarith [h.k_le,h.cast_many])

end Scale
end Erdos66.Digit
end
end

/- DigitsTolerance -/
section
/-! The same tolerance pays for the heavy-edge exponential tilt and
for the deterministic nonuniformity of the two lower supports. -/


open Real
noncomputable section

namespace Erdos66.Digit.Scale

variable {c L P ε W : ℝ} {D z κ : ℕ}

theorem tol_eq (D : ℕ) : (2:ℝ)^(512*D) = (G D)^2 := by
  rw [G, ← pow_mul, show 256*D*2 = 512*D by omega]

theorem G_lower (D : ℕ) : 1 + 256*(D:ℝ) ≤ G D := by
  have H := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) (256*D)
  norm_num only [Nat.cast_mul, Nat.cast_ofNat, mul_one, show (1:ℝ)+1=2 by norm_num] at H
  exact H

theorem tilt_small (h : Scale c L P ε W D z κ) :
    exp (2*G D) * (z*ε) ≤ 1/D := by
  have hz : (z:ℝ) ≤ 16*D := by exact_mod_cast h.positions
  have hd := h.D_pos
  have hd' := h.cast_many
  have he : 16*(D:ℝ)^2 ≤ exp ((G D)^2 - 2*G D) := by
    refine le_trans ?_ (add_one_le_exp _)
    rw [show G D ^ 2 - 2*G D + 1 = (G D - 1)^2 by ring]
    have H := pow_le_pow_left₀ (show 0 ≤ 4*(D:ℝ) by positivity)
      (show 4*(D:ℝ) ≤ G D-1 by linarith [G_lower D]) 2
    linarith
  have hε := h.tol
  rw [tol_eq] at hε
  calc
    _ ≤ exp (2*G D) * (16*D * exp (-(G D)^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hz hε h.tol_nonneg (by positivity)) (exp_pos _).le
    _ = 16*(D:ℝ) / exp ((G D)^2 - 2*G D) := by
      rw [div_eq_mul_inv, ← exp_neg, neg_sub, sub_eq_add_neg, exp_add]
      ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) hd]
      linarith

theorem z_tol (h : Scale c L P ε W D z κ) : z*ε ≤ 1/(D:ℝ) := by
  have h₀ := h.tol_nonneg
  exact (le_mul_of_one_le_left (by positivity)
    (one_le_exp_iff.mpr (show 0 ≤ 2*G D by linarith [G_pos D]))).trans h.tilt_small

theorem one_over_D (h : Scale c L P ε W D z κ) : 1/(D:ℝ) ≤ 1/2 := by
  exact one_div_le_one_div_of_le (by norm_num) h.cast_many

theorem small_tol (h : Scale c L P ε W D z κ) : ε ≤ 1 :=
  h.tol.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

theorem lower (h : Scale c L P ε W D z κ) : 1 - 1/(D:ℝ) ≤ (1-ε)^z := by
  have H := one_add_mul_le_pow (show -2 ≤ -ε by linarith [h.small_tol]) z
  rw [sub_eq_add_neg]
  exact le_trans (by linarith [h.z_tol]) H

theorem upper (h : Scale c L P ε W D z κ) : (1+ε)^z ≤ 1 + 2*(1/(D:ℝ)) := by
  let x := (z:ℝ)*ε
  have hx : x ≤ 1/2 := h.z_tol.trans h.one_over_D
  have h₀ := h.tol_nonneg
  have hx₀ : 0 ≤ x := by unfold x; positivity
  have H : exp x ≤ 1 + 2*x := by
    rw [← neg_neg x, exp_neg]
    rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
    have he := add_one_le_exp (-x)
    have hm := mul_le_mul_of_nonneg_right he (show 0 ≤ 1 + 2*x by positivity)
    nlinarith
  refine le_trans ?_ (H.trans (by linarith [show x ≤ 1/(D:ℝ) from h.z_tol]))
  unfold x
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp ε]) _

theorem upper_two (h : Scale c L P ε W D z κ) : (1+ε)^z ≤ 2 := by
  linarith [h.upper,h.one_over_D]

theorem relative (h : Scale c L P ε W D z κ) :
    relError ((1-ε)^z) ((1+ε)^z) (1/D) + 2*(1+ε)^z/κ ≤ 16*(1/(D:ℝ)) := by
  let x := 1/(D:ℝ)
  have hx : x ≤ 1/2 := h.one_over_D
  have h₀ : 0 ≤ x := by unfold x; positivity
  have hs : (1+x)^2 ≤ 1+3*x := by nlinarith
  have hε := h.tol_nonneg
  have hm := mul_le_mul h.upper hs (sq_nonneg _) (show 0 ≤ 1+2*x by positivity)
  have hk : (0:ℝ) < κ := by linarith [h.k_le,h.D_pos]
  have hc : 2*(1+ε)^z/κ ≤ 2*x := by
    unfold x
    rw [← mul_div_assoc, div_le_div_iff₀ hk h.D_pos]
    have H := mul_le_mul_of_nonneg_right h.upper_two h.D_pos.le
    linarith [h.k_le]
  change (1+ε)^z * (1+x)^2 - (1-ε)^z + 2*(1+ε)^z/κ ≤ 16*x
  have hl : 1-x ≤ (1-ε)^z := h.lower
  change (1+ε)^z * (1+x)^2 ≤ (1+2*x) * (1+3*x) at hm
  nlinarith

end Erdos66.Digit.Scale
end
end

/- DigitsRates -/
section
/-! Verifying the scalar hypotheses for the finite deviation estimate. -/


open Real
noncomputable section

namespace Erdos66.Digit.Scale

variable {c β L P ε W : ℝ} {D z κ : ℕ}

theorem energy (h : Scale c L P ε W D z κ) : c*(64*L) ≤ rate c * L := by
  have H : 64*c ≤ rate c := by unfold rate; linarith [h.positive]
  linarith [mul_le_mul_of_nonneg_right H h.L_pos.le]

theorem energy_nonneg (h : Scale c L P ε W D z κ) : 0 ≤ c*(64*L) :=
  mul_nonneg h.positive.le (mul_nonneg (by norm_num) h.L_pos.le)

theorem total (h : Scale c L P ε W D z κ) :
    (1+ε)^z * ((1+1/(D:ℝ))^2 * (2*(c*(64*L)))) ≤ rate c * L := by
  have hu := h.one_over_D
  have hp : (1+1/(D:ℝ))^2 ≤ 4 := by
    have h₀ : 0 ≤ 1/(D:ℝ) := by positivity
    nlinarith
  have hE := h.energy_nonneg
  refine (mul_le_mul h.upper_two
    (mul_le_mul_of_nonneg_right hp (show 0 ≤ 2*(c*(64*L)) by positivity))
    (by positivity) (by norm_num)).trans ?_
  unfold rate
  linarith [h.L_pos]

theorem second (h : Scale c L P ε W D z κ) :
    3*(rate c * L)*exp (-R D L) ≤ exp (-(R D L/2)) := by
  have hm : 3*(rate c * L) ≤ exp (R D L/2) := by
    linarith [h.multiplication,mul_nonneg h.rate_pos.le h.L_pos.le]
  refine (mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

theorem k_pos (h : Scale c L P ε W D z κ) : (0:ℝ) < κ :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (by exact_mod_cast h.k_ge_two)

theorem small (h : Scale c L P ε W D z κ) :
    (1+ε)^z * (c*(64*L)/κ) ≤ exp (-R D L) := by
  have hm : 2*(c*(64*L)) ≤ exp (R D L/2) := by
    linarith [h.energy,h.multiplication,h.energy_nonneg]
  rw [← mul_div_assoc, div_le_iff₀ h.k_pos]
  refine le_trans ((mul_le_mul_of_nonneg_right h.upper_two h.energy_nonneg).trans hm) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.k_big (exp_pos _).le)
  rw [← exp_add, exp_le_exp]
  linarith [h.R_pos]

theorem degree (h : Scale c L P ε W D z κ) :
    2*(P*√(c*(64*L)/κ)) ≤ exp (-R D L) := by
  have hm : 4*(P^2*(c*(64*L))) ≤ exp (R D L/2)*exp (R D L/2) := by
    have h₁ := mul_le_mul_of_nonneg_right (rate_ge_one h.positive) h.L_pos.le
    have hp : 4*P^2 ≤ exp (R D L/2) := by
      linarith [h.growth,h.multiplication,h.L_pos]
    have he : c*(64*L) ≤ exp (R D L/2) := by
      linarith [h.energy,h.multiplication,h.energy_nonneg]
    rw [← mul_assoc]
    exact mul_le_mul hp he h.energy_nonneg (exp_pos _).le
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [mul_pow, mul_pow, sq_sqrt (div_nonneg h.energy_nonneg (Nat.cast_nonneg _)),
    show (2:ℝ)^2 = 4 by norm_num, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ h.k_pos]
  refine hm.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.k_big (sq_nonneg _))
  rw [sq, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  linarith [h.R_pos]

theorem weight (h : Scale c L P ε W D z κ) : (((2^16)^z : ℕ):ℝ) ≤ G D := by
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [← pow_mul, G]
  exact pow_le_pow_right₀ (by norm_num) (by have := h.positions; omega)

theorem param_mem (hc : 0 < c) (hβ : 0 < β) (hβ' : β ≤ 1) :
    param c β ∈ Set.Icc (0:ℝ) 1 := by
  have hr := rate_ge_one hc
  unfold param
  exact ⟨div_nonneg hβ.le (by linarith),
    (div_le_one (by linarith : 0 < 2*rate c)).mpr (by linarith)⟩

theorem valid (h : Scale c L P ε W D z κ)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hD : rate c ≤ β*D) :
    (trial c β L ε D z).Valid ε P (c*(64*L)) z κ := by
  have ht := h.tol_nonneg
  have hp := h.L_pos
  refine ⟨h.small_tol, h.k_ge_two, ?_, ?_, h.weight, h.total, ?_, h.small, h.degree, h.second,
    param_mem h.positive hβ hβ', ?_, ?_, ?_, ?_⟩
  · change (0:ℝ) ≤ 1/D
    positivity
  · change (2:ℝ) ≤ 1/D*κ
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ h.D_pos]
    exact h.k_le
  · change z*ε*(1+ε)^z * _ ≤ z*ε*(rate c*L)
    rw [mul_assoc ((z:ℝ)*ε)]
    exact mul_le_mul_of_nonneg_left h.total (by positivity)
  · exact mul_nonneg (by norm_num) (G_pos D).le
  · exact mul_nonneg hβ.le hp.le
  · exact mul_nonneg hβ.le hp.le
  · change exp (2*G D) * (z*ε*(rate c*L)) ≤ β*L
    rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hp.le
    refine (mul_le_mul_of_nonneg_right h.tilt_small h.rate_pos.le).trans ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h.D_pos]
    exact hD

end Erdos66.Digit.Scale
end
end

/- DigitsRisk -/
section
/-! The exponential rate and the first admissible D depend on the
requested accuracy. The preassigned lower bound on L at each D
depends only on c and D. -/


open Real
noncomputable section

namespace Erdos66.Digit.Scale

variable {c β L P ε W : ℝ} {D z κ : ℕ}

theorem loss_le (h : Scale c L P ε W D z κ) (hD : rate c ≤ β*D) :
    (trial c β L ε D z).loss ε P (c*(64*L)) z κ ≤ 20*β*L := by
  have h₁ : rate c * L / D ≤ β*L := by
    rw [div_le_iff₀ h.D_pos]
    linarith [mul_le_mul_of_nonneg_right hD h.L_pos.le]
  have h₂ : L/D ≤ β*L := by
    refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg D)) h₁
    exact le_mul_of_one_le_left h.L_pos.le (rate_ge_one h.positive)
  have h₃ : 16*(1/(D:ℝ)) * (c*(64*L)) ≤ β*L := by
    refine le_trans ?_ h₁
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg D)
    unfold rate
    linarith [h.L_pos]
  have hr := (mul_le_mul_of_nonneg_right h.relative h.energy_nonneg).trans h₃
  have h₄ := exp_le_one_iff.mpr (show -R D L ≤ 0 by linarith [h.R_pos])
  have h₅ := exp_le_one_iff.mpr (show -(R D L/2) ≤ 0 by linarith [h.R_pos])
  have h₆ := mul_le_mul_of_nonneg_left h₅ (G_pos D).le
  have h₇ : 0 ≤ hits D * G D := mul_nonneg (hits_pos D).le (G_pos D).le
  change (relError ((1-ε)^z) ((1+ε)^z) (1/D) + 2*(1+ε)^z/κ) * (c*(64*L)) +
    4 * (((((t D+1 : ℕ):ℝ) * (hits D * G D) + β*L) + β*L) +
    G D * exp (-(R D L/2))) + (P + 2 * hits D * G D + exp (-R D L)) ≤ _
  linarith only [h.truncation,h.target_size,h.bound,h₂,hr,h₄,h₆,h₇]

theorem exponent_pos (hc : 0 < c) (hβ : 0 < β) : 0 < exponent c β := by
  have hr := zero_lt_one.trans_le (rate_ge_one hc)
  unfold exponent param
  positivity

theorem exponent_le (hc : 0 < c) (hβ : 0 < β) (hβ' : β ≤ 1) : 8*exponent c β ≤ β := by
  have h := mul_le_mul_of_nonneg_right (param_mem hc hβ hβ').2 hβ.le
  unfold exponent
  linarith

theorem light_exponent (hc : 0 < c) (β L : ℝ) :
    (param c β)^2*(rate c*L) - param c β*(β*L) = -4*exponent c β*L := by
  have hr := zero_lt_one.trans_le (rate_ge_one hc)
  unfold exponent param
  field_simp
  ring

theorem heavy_exponent (h : Scale c L P ε W D z κ) (hβ : 0 < β) :
    (1-2*G D)*(β*L/G D) ≤ -(β*L) := by
  have hG := G_pos D
  have h₀ := mul_pos hβ h.L_pos
  have h₁ : 1-2*G D ≤ -G D := by linarith [G_lower D,h.D_pos]
  exact (mul_le_mul_of_nonneg_right h₁ (div_pos h₀ hG).le).trans_eq (by field_simp)

theorem many_exponent (h : Scale c L P ε W D z κ) :
    2048*L ≤ ((t D+1 : ℕ):ℝ)*R D L := by
  rw [R, ← mul_div_assoc, le_div_iff₀ (mul_pos (by norm_num) h.D_pos), t]
  push_cast
  linarith [h.L_pos]

theorem entropy (h : Scale c L P ε W D z κ) {γ : ℝ} (hD : 8192 ≤ γ*D) :
    128*W ≤ γ*L := by
  apply (mul_le_mul_iff_right₀ h.D_pos).mp
  linarith [mul_le_mul_of_nonneg_right hD h.L_pos.le,h.step_high]

theorem risk_arithmetic {B N K A G J X Y : ℝ}
    (h₁ : K*X ≤ B) (h₂ : K*(N*Y) ≤ B) (h₃ : K*A ≤ B)
    (h₄ : K*G ≤ B) (h₅ : J*Y ≤ B) :
    2 * (K * (X + N*(3*Y) + (2*A + G))) + J * (3*Y) ≤ 17*B := by
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem risk_le (h : Scale c L P ε W D z κ) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hD : 8192 ≤ exponent c β*D) :
    (trial c β L ε D z).risk L W ≤ exp (-exponent c β * L) := by
  let γ := exponent c β
  have hγ : 0 < γ := exponent_pos h.positive hβ
  have hβγ : 8*γ ≤ β := exponent_le h.positive hβ hβ'
  have hγL := mul_le_mul_of_nonneg_right hβγ h.L_pos.le
  have hβL := mul_le_mul_of_nonneg_right hβ' h.L_pos.le
  have hE : 128*W ≤ γ*L := h.entropy hD
  have hW : 0 ≤ W := by linarith [h.W_bound,h.R_pos]
  have hm := h.many_exponent
  have hfac : 17*exp (-2*γ*L) ≤ exp (-γ*L) := by
    have ht : 17 ≤ exp (γ*L) :=
      le_trans (by linarith [hD,mul_le_mul_of_nonneg_left h.L_ge_D hγ.le]) (add_one_le_exp _)
    refine (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  refine le_trans ?_ hfac
  unfold Trial.risk ColumnTest.failure
  simp only [trial]
  apply risk_arithmetic
  · rw [← exp_add, exp_le_exp]
    linarith
  · rw [← exp_add, ← exp_add, exp_le_exp]
    linarith
  · rw [light_exponent h.positive, ← exp_add, exp_le_exp]
    linarith
  · rw [← exp_add, exp_le_exp]
    linarith [h.heavy_exponent hβ]
  · rw [← exp_add, exp_le_exp]
    linarith

end Erdos66.Digit.Scale
end
end

/- DigitsNear -/
section
/-! Simultaneous near-stage concentration at all integer targets.
The cutoff on D may depend on the requested accuracy. The lower
bound on L is fixed as a function of c and D before that choice. -/


open Finset Filter Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit
variable {V : Type*} {q D z r κ : ℕ} {N : NearData V q}
    {S : Finset V} {p : V → ℝ} {L P ε W c β η : ℝ}

theorem NearData.Sized.tail (h : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hD : 2 ≤ D) (hL : threshold c D ≤ L) (hP : P^2 ≤ L)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hη : 20*β ≤ η)
    (hr : Scale.rate c ≤ β*D) (he : 8192 ≤ Scale.exponent c β*D) :
    eventMass S.powerset (bernoulliWeight S p)
      (fun C ↦ ∃ n : ℕ, η*L < N.error c C n) ≤ exp (-Scale.exponent c β * L) := by
  have H : Scale c L P ε W D z κ :=
    ⟨hc,hD,hL,hP,h.data.bound,h.positions,h.tol_nonneg,h.tol,h.step_low,h.step_high,h.start⟩
  have ht := H.valid hβ hβ' hr
  refine le_trans (eventMass_mono (bernoulli_law S p hs.prob).nonneg ?_)
    ((h.simultaneous hs hc H.L_pos.le ht).trans (H.risk_le hβ hβ' he))
  rintro C _ ⟨n,hn⟩
  exact ⟨n,((H.loss_le hr).trans (mul_le_mul_of_nonneg_right hη H.L_pos.le)).trans_lt hn⟩

theorem near_tail (V : Type*) (hc : 0 < c) (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ D : ℕ in atTop,
      ∀ {q : ℕ} {N : NearData V q} {S : Finset V} {p : V → ℝ}
        {L P ε W : ℝ} {z r κ : ℕ},
        N.Sized D L P ε W z r κ → N.Sampling c S p →
        threshold c D ≤ L → P^2 ≤ L →
        eventMass S.powerset (bernoulliWeight S p)
          (fun C ↦ ∃ n : ℕ, η*L < N.error c C n) ≤ exp (-γ * L) := by
  let β := min 1 (η/20)
  have hβ : 0 < β := lt_min zero_lt_one (by positivity)
  have hβ' : β ≤ 1 := min_le_left _ _
  have hβη : 20*β ≤ η := by linarith [show β ≤ η/20 from min_le_right _ _]
  have he := Scale.exponent_pos hc hβ
  obtain ⟨a,ha⟩ := exists_nat_gt (Scale.rate c / β)
  obtain ⟨b,hb⟩ := exists_nat_gt (8192 / Scale.exponent c β)
  refine ⟨_,he,?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop a, eventually_ge_atTop b]
    with D hD ha' hb'
  intro q N S p L P ε W z r κ hd hs hl hp
  refine hd.tail hs hc hD hl hp hβ hβ' hβη ?_ ?_
  · rw [mul_comm]
    exact (div_le_iff₀ hβ).mp (ha.le.trans (Nat.cast_le.mpr ha'))
  · rw [mul_comm]
    exact (div_le_iff₀ he).mp (hb.le.trans (Nat.cast_le.mpr hb'))

end Erdos66.Digit
end
end

/- Timing -/
section
/-! Choose thresholds before the schedule or its table of digits.
The single width delay is sufficient for every sample size and
every accuracy subsequently requested. -/


noncomputable section
open Finset Filter Real
open scoped Classical
namespace Erdos66
open Digit Grid

structure Ready (c : ℝ) (d : ℕ) (L : ℝ) : Prop where
  size : 1 ≤ log L
  slow : (d:ℝ) ≤ log (log L)
  minLength : threshold c d ≤ L
  power : (2*log L)^(32*d) ≤ L

theorem eventually_ready (c : ℝ) (d : ℕ) : ∀ᶠ L : ℝ in atTop, Ready c d L := by
  let m := 32*d
  have h := (isLittleO_log_rpow_rpow_atTop (m:ℝ) (s := 1) zero_lt_one).def
    (show (0:ℝ) < ((2:ℝ)^m)⁻¹ by positivity)
  filter_upwards [h,eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop d,
    eventually_ge_atTop (threshold c d)] with L hp hL hl hs ht
  refine ⟨hl,hs,ht,?_⟩
  rw [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg (pow_nonneg (log_nonneg hL) _),
    Real.norm_of_nonneg (zero_le_one.trans hL), ← div_eq_inv_mul, le_div_iff₀' (by positivity)] at hp
  rw [mul_pow]
  exact hp

def Timing (c : ℝ) (B : ℕ → ℕ) : Prop :=
  ∀ d, ∀ L : ℝ, (B d:ℝ) ≤ L → Ready c d L

theorem schedule_exists (hf : FiniteInput) (c : ℝ) :
    ∃ B A, Timing c B ∧ Prepared B A := by
  obtain ⟨U⟩ := supply_exists hf
  choose T hT using fun d ↦ eventually_atTop.mp (eventually_ready c d)
  let B d := max (max 64 (U.threshold d)) (⌈T d⌉₊)
  refine ⟨B, U.build B, ?_, Supply.prepared (fun d ↦
    ⟨(le_max_left _ _).trans (le_max_left _ _),(le_max_right _ _).trans (le_max_left _ _)⟩)⟩
  intro d L hL
  exact hT d L ((Nat.le_ceil _).trans ((Nat.cast_le.mpr (le_max_right _ _)).trans hL))

namespace Grid
variable {B : ℕ → ℕ} {i j : ℕ} {c : ℝ} {A : Library}

theorem log_X (B : ℕ → ℕ) (j : ℕ) : log (X B j) = (bits B j : ℝ)*log 2 :=
  log_power_two _

theorem log_X_ge (B : ℕ → ℕ) (j : ℕ) : ((schedule B j).l:ℝ) ≤ log (X B j) := by
  have v := valid B j
  have hx : 2*(schedule B j).l ≤ bits B j := (Nat.mul_le_mul
    ((by decide : 2 ≤ 8).trans v.big) v.l_le).trans (bits_bounds B j).1
  have h' : 2*((schedule B j).l:ℝ) ≤ bits B j := by exact_mod_cast hx
  rw [log_X]
  linarith [mul_le_mul_of_nonneg_left log_two_lower (Nat.cast_nonneg (α := ℝ) (bits B j))]

theorem log_X_mono (B : ℕ → ℕ) : Monotone (fun j ↦ log (X B j)) :=
  fun i _ hij ↦ log_le_log (Nat.cast_pos.mpr (X_pos B i))
    (Nat.cast_le.mpr ((strict_X B).monotone hij))

theorem ready (ht : Timing c B) (hij : i ≤ j) :
    Ready c (schedule B i).d (log (X B j)) :=
  ht _ _ ((Nat.cast_le.mpr (valid_delay B i).2).trans
    ((log_X_ge B i).trans (log_X_mono B hij)))

theorem limit_cost (hA : Prepared B A) (hij : i ≤ j) {x w : ℕ}
    (hs : (schedule B i).Slot x w) : (A x w).cost ≤ log (log (X B j)) := by
  have hw := (valid B i).l_pos.trans_le (hs.range (valid B i)).1
  have hb : w ≤ bits B i := (hs.range (valid B i)).2.trans
    ((Nat.le_mul_of_pos_left _ (schedule B i).d_pos).trans (bits_bounds B i).1)
  rw [Word.cost, hA.radix, log_power_two, log_X]
  have hlog := log_pos (show (1:ℝ) < 2 by norm_num)
  exact log_le_log (by positivity) (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hb.trans ((strict_bits B).monotone hij))) hlog.le)

theorem catalog (hA : Prepared B A) {k : ℕ} (hi : i ≤ k) (hj : k ≤ j) :
    (schedule B k).Catalog A (precision (schedule B i).d) (log (log (X B j))) :=
  fun _ _ h ↦ (hA.stage_core h.1).relax (precision_anti (mono_d B hi)) (limit_cost hA hj h.1)

end Grid
end Erdos66
end
end

/- GridWindow -/
section
/-! A single set of inequalities covers both pairs (i,i) and (i,i+1).
Columns always use the later radix. -/


noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66.Grid

def Q (B : ℕ → ℕ) (j : ℕ) := 2^(schedule B j).m
def K (B : ℕ → ℕ) (i : ℕ) := 2^(schedule B i).h
def L (B : ℕ → ℕ) (j : ℕ) := log (X B j)
def W (B : ℕ → ℕ) (i : ℕ) := ((schedule B i).h:ℝ)*log 2
def P (B : ℕ → ℕ) (i j : ℕ) := (2*log (L B j))^(16*(schedule B i).d)

theorem Q_pos (B : ℕ → ℕ) (j : ℕ) : 0 < Q B j := by unfold Q; positivity
theorem K_pos (B : ℕ → ℕ) (i : ℕ) : 0 < K B i := by unfold K; positivity
theorem W_eq (B : ℕ → ℕ) (i : ℕ) : W B i = log (K B i) := (log_power_two _).symm
theorem log_two_pos : 0 < log 2 := log_pos (by norm_num)

def Neighbors (i j : ℕ) : Prop := i ≤ j ∧ j ≤ i+1

theorem neighbors_refl (i : ℕ) : Neighbors i i := ⟨le_rfl,Nat.le_succ _⟩
theorem neighbors_succ (i : ℕ) : Neighbors i (i+1) := ⟨Nat.le_succ _,le_rfl⟩

namespace Neighbors
variable {i j k : ℕ} (h : Neighbors i j) (B : ℕ → ℕ)
include h

theorem cases : i = j ∨ j = i+1 := by unfold Neighbors at h; omega

theorem align : schedule B i = schedule B j ∨ (schedule B i).Aligned (schedule B j) := by
  rcases h.cases with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ((valid B i).align B)

theorem h_le : (schedule B j).h ≤ 2*(schedule B i).h :=
  (mono_h B h.2).trans (Valid.next_h B).2

theorem m_le : (schedule B j).m ≤ (schedule B i).m + (schedule B i).h :=
  ((strict_m B).monotone h.2).trans_eq (step B i)

theorem m_bound : (schedule B j).m ≤ 2*(schedule B i).d*(schedule B i).h :=
  (h.m_le B).trans (schedule B i).m_hi

theorem lo : (schedule B j).m + (schedule B i).h ≤ bits B i := by
  have hm := h.m_le B
  have hb := (m_bounds B i).1
  omega

theorem hi : bits B (j+1) ≤ (schedule B j).m + 14*(schedule B i).h := by
  have hm := h.h_le B
  have hb := (m_bounds B j).2.2
  omega

theorem bit_bound : bits B (j+1) ≤ 4 * bits B j := by
  have hp := h.hi B
  have hm := h.m_bound B
  have hu := (strict_bits B).monotone h.1
  have hl := (bits_bounds B i).1
  have hv := Nat.mul_le_mul_right (schedule B i).h (valid B i).big
  rw [Nat.mul_assoc] at hm
  omega

theorem bits_lo : (schedule B i).d * (schedule B i).h ≤ bits B j :=
  (bits_bounds B i).1.trans ((strict_bits B).monotone h.1)

theorem step_low : L B j ≤ 64 * (schedule B i).d * W B i := by
  have hb := ((strict_bits B).monotone h.2).trans (bits_bounds B i).2
  have hc : bits B j ≤ 64*(schedule B i).d*(schedule B i).h :=
    hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  rw [L,log_X,W,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) log_two_pos.le

theorem step_high : (schedule B i).d * W B i ≤ 64 * L B j := by
  have hb := (h.bits_lo B).trans (Nat.le_mul_of_pos_left (bits B j) (show 0 < 64 by decide))
  rw [L,log_X,W,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) log_two_pos.le

theorem start (hk : i ≤ k) : K B i ≤ X B k / Q B j := by
  rw [Nat.le_div_iff_mul_le (Q_pos B _),mul_comm,Q,K,← pow_add]
  exact Nat.pow_le_pow_right (by decide) ((h.lo B).trans ((strict_bits B).monotone hk))

theorem dvd (hk : i ≤ k) : Q B j ∣ X B k :=
  pow_dvd_pow _ ((Nat.le_add_right _ _).trans ((h.lo B).trans ((strict_bits B).monotone hk)))

theorem end_le (hk : k ≤ j+1) : X B k / Q B j ≤ 2^(14*(schedule B i).h) := by
  have hx : X B k ≤ Q B j * 2^(14*(schedule B i).h) := by
    rw [Q,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (((strict_bits B).monotone hk).trans (h.hi B))
  exact (Nat.div_le_div_right hx).trans_eq (Nat.mul_div_cancel_left _ (Q_pos B _))

theorem columns :
    log (((X B (i+1)/Q B j:ℕ):ℝ) + (X B (j+1)/Q B j:ℕ) + 2) ≤ 64 * W B i := by
  have h₁ := h.end_le B (Nat.add_le_add_right h.1 1)
  have h₂ := h.end_le B le_rfl
  have ha : 1 ≤ 2^(14*(schedule B i).h) := Nat.one_le_two_pow
  have hb : X B (i+1)/Q B j + X B (j+1)/Q B j + 2 ≤ 2^(14*(schedule B i).h+2) := by
    rw [pow_add]
    omega
  have hc : 14*(schedule B i).h+2 ≤ 64*(schedule B i).h := by
    have := (valid B i).h_pos
    omega
  refine (log_le_log (by positivity) (y := (↑(2^(14*(schedule B i).h+2):ℕ):ℝ))
    (by exact_mod_cast hb)).trans ?_
  rw [log_power_two,W,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) log_two_pos.le

theorem length :
    log (2*((Q B j:ℝ)*(X B (i+1)/Q B j:ℕ) + (Q B j:ℝ)*(X B (j+1)/Q B j:ℕ) + Q B j + 2)) ≤
      64 * L B j := by
  have h₁ := Nat.mul_div_cancel' (h.dvd B (show i ≤ i+1 by omega))
  have h₂ := Nat.mul_div_cancel' (h.dvd B (h.1.trans (show j ≤ j+1 by omega)))
  have hb : Q B j ≤ X B (j+1) := Nat.le_of_dvd (X_pos B _) (h.dvd B (h.1.trans (show j ≤ j+1 by omega)))
  have hu := (strict_X B).monotone (Nat.add_le_add_right h.1 1)
  have ht := X_pos B (j+1)
  have hc : 2*(Q B j*(X B (i+1)/Q B j) + Q B j*(X B (j+1)/Q B j) + Q B j + 2) ≤
      2^(bits B (j+1)+4) := by
    rw [pow_add,mul_comm (2^bits B (j+1))]
    change _ ≤ 16*X B (j+1)
    rw [h₁,h₂]
    omega
  have he : bits B (j+1)+4 ≤ 64*bits B j := by
    have hp := h.bit_bound B
    have hq := h.bits_lo B
    have := Nat.mul_pos (schedule B i).d_pos (valid B i).h_pos
    omega
  refine (log_le_log (by positivity) (y := (↑(2^(bits B (j+1)+4):ℕ):ℝ))
    (by exact_mod_cast hc)).trans ?_
  rw [log_power_two,L,log_X,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) log_two_pos.le

end Neighbors
end Erdos66.Grid
end
end

/- GridBudget -/
section
/-! The constants passed to the concentration theorem. The exponent
in the record count charges the two released regions separately. -/


noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66.Grid
open Digit

theorem precision_mul (d : ℕ) : precision d * d ≤ 1 := by
  refine (mul_le_mul_of_nonneg_right (precision_le d) (Nat.cast_nonneg _)).trans ?_
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _),mul_one]
  refine le_trans ?_ (add_one_le_exp _)
  rw [Scale.tol_eq]
  nlinarith [Scale.G_lower d,Nat.cast_nonneg (α := ℝ) d,sq_nonneg (Scale.G d-1)]

namespace Neighbors
variable {i j k : ℕ} (h : Neighbors i j) (B : ℕ → ℕ)
include h

theorem count (hk : k*(schedule B i).l ≤ (schedule B j).m) : k ≤ 4*(schedule B i).d := by
  apply Nat.le_of_mul_le_mul_right _ (valid B i).l_pos
  exact hk.trans ((h.m_bound B).trans
    ((Nat.mul_le_mul_left _ (valid B i).h_le).trans_eq (by ring)))

theorem tol : precision (schedule B i).d * (schedule B j).m ≤ 2*((schedule B i).h:ℝ) := by
  have hm : ((schedule B j).m:ℝ) ≤ 2*(schedule B i).d*(schedule B i).h := by
    exact_mod_cast h.m_bound B
  refine (mul_le_mul_of_nonneg_left hm (precision_pos _).le).trans ?_
  linarith [mul_le_mul_of_nonneg_right (precision_mul (schedule B i).d)
    (Nat.cast_nonneg (α := ℝ) (schedule B i).h)]

theorem released : (schedule B i).freeBits (schedule B j).m ≤ 2*(schedule B i).h := by
  rw [freeBits_top _ ((strict_m B).monotone h.1)]
  have := h.m_le B
  omega

theorem records {r : ℕ} (hk : k*(schedule B i).l ≤ (schedule B j).m)
    (hl : log r ≤ ((k:ℝ) + 2*precision (schedule B i).d*(schedule B j).m +
      ((schedule B i).freeBits (0+(schedule B j).m) - ((schedule B i).freeBits 0:ℝ)) +
      ((schedule B j).freeBits (0+(schedule B j).m) - ((schedule B j).freeBits 0:ℝ)))*log 2) :
    log r ≤ 64*W B i := by
  rw [zero_add,freeBits_m] at hl
  have h₁ : (k:ℝ) ≤ 4*(schedule B i).h :=
    by exact_mod_cast ((h.count B hk).trans (Nat.mul_le_mul_left 4 (valid B i).d_le))
  have h₂ : ((schedule B i).freeBits (schedule B j).m:ℝ) ≤ 2*(schedule B i).h :=
    by exact_mod_cast h.released B
  have h₃ : ((schedule B j).h:ℝ) ≤ 2*(schedule B i).h := by exact_mod_cast h.h_le B
  rw [W,← mul_assoc]
  refine hl.trans (mul_le_mul_of_nonneg_right ?_ log_two_pos.le)
  linarith [h.tol B,
    Nat.cast_nonneg (α := ℝ) ((schedule B i).freeBits 0),
    Nat.cast_nonneg (α := ℝ) ((schedule B j).freeBits 0),
    Nat.cast_nonneg (α := ℝ) (schedule B i).h]

variable {B} {c : ℝ} {A : Library}

theorem P_sq (ht : Timing c B) : (P B i j)^2 ≤ L B j := by
  rw [P,← pow_mul,show 16*(schedule B i).d*2 = 32*(schedule B i).d by omega]
  exact (ready ht h.1).power

theorem match_pair (ht : Timing c B) (hA : Prepared B A) :
    ∃ z r : ℕ, z ≤ 16*(schedule B i).d ∧ log r ≤ 64*W B i ∧
      ((schedule B i).full A 0 (schedule B j).m).Matched ((schedule B j).lower A)
        (Q B j) (precision (schedule B i).d) (P B i j) z r := by
  have hc := (ready ht h.1).size
  obtain ⟨k,z,r,_,hk,hz,hl,hm⟩ := summary (precision_pos _).le
    ((precision_lt _).le.trans (by norm_num)) hc (valid B i) (valid B j) hA.radix
    (catalog hA le_rfl h.1) (catalog hA h.1 le_rfl) (h.align B)
  have hk' : k ≤ 16*(schedule B i).d := (h.count B hk).trans (by omega)
  exact ⟨z,r,hz.trans hk',h.records B hk hl,hm.mono
    (pow_le_pow_right₀ (by linarith) hk')⟩

theorem scales (hc : 0 < c) (ht : Timing c B) :
    Scale c (L B j) (P B i j) (precision (schedule B i).d) (W B i) (schedule B i).d 0 (K B i) :=
  ⟨hc,(by decide : 2 ≤ 8).trans (valid B i).big,(ready ht h.1).minLength,
    h.P_sq ht,one_le_pow₀ (show 1 ≤ 2*log (L B j) by
      unfold L; linarith [(ready ht h.1).size]),
    Nat.zero_le _,(precision_pos _).le,precision_le _,h.step_low B,h.step_high B,(W_eq B i).le⟩

end Neighbors
end Erdos66.Grid
end
end

/- ExperimentProb -/
section
/-! The probabilities are the unmodified analytic rates, including
at the first finite stage and on the unused labels. -/


noncomputable section
open Finset Filter Real
open scoped Classical
namespace Erdos66.Experiment
open Grid Digit

variable {B : ℕ → ℕ} {c : ℝ} {A : Library}

theorem radix (hA : Prepared B A) (j : ℕ) : (word B A j).q = Q B j :=
  lower_radix (valid B j) hA.radix

theorem scale_lo (ht : Timing c B) (hA : Prepared B A) (j : ℕ) :
    1 ≤ (word B A j).tile.scale := by
  obtain ⟨_,_,_,_,F,G,hf,hg,_,hG,h,_⟩ := (neighbors_refl j).match_pair ht hA
  rw [word,hG]
  exact h.right

theorem energy (hc : 0 < c) (B : ℕ → ℕ) (j : ℕ) :
    c * log ((X B (j+1):ℝ)+2) ≤ c*(64*L B j) := by
  have h := (neighbors_refl j).length B
  have hu := Nat.mul_div_cancel' ((neighbors_refl j).dvd B (show j ≤ j+1 by omega))
  have hu' : (Q B j:ℝ)*(X B (j+1)/Q B j:ℕ) = (X B (j+1):ℝ) := by exact_mod_cast hu
  rw [hu'] at h
  exact mul_le_mul_of_nonneg_left ((log_le_log (by positivity)
    (by linarith [Nat.cast_nonneg (α := ℝ) (Q B j), Nat.cast_nonneg (α := ℝ) (X B (j+1))])).trans h) hc.le

theorem prob (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A) (N : ℕ) :
    ∀ v ∈ S B N, p c B A v ∈ Set.Icc (0:ℝ) 1 := by
  rintro ⟨j,n⟩ hv
  obtain ⟨_,hn,hn'⟩ := (mem_S B).mp hv
  have hs := scale_lo ht hA j
  have h := (neighbors_refl j).scales hc ht
  have hq : K B j ≤ n / (word B A j).q := by
    rw [radix hA]
    exact ((neighbors_refl j).start B le_rfl).trans (Nat.div_le_div_right hn)
  have he := sample_le hc hs (K_pos B j) hq (Nat.mod_lt n (word B A j).pos) (dvd_refl _)
    ((Nat.mod_add_div _ _).trans_le hn'.le) (energy hc B j)
  rw [Nat.mod_add_div] at he
  refine ⟨sample_nonneg _ _ (Tile.density_pos hs).le _, he.trans ?_⟩
  refine (div_le_one (zero_lt_one.trans_le hs)).mpr (le_trans ?_ hs)
  have he' := h.small
  rw [pow_zero,one_mul] at he'
  exact Real.sqrt_le_one.mpr (he'.trans (exp_le_one_iff.mpr (neg_nonpos.mpr h.R_pos.le)))

end Erdos66.Experiment
end
end

/- ExperimentWord -/
section
/-! Moving a column cut upwards leaves each key and every probability
unchanged. In particular a carry inside this additional free digit
does not replace any original label. -/


noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66.Word
open Digit

variable (U : Word)

theorem encode_extend (w n : ℕ) : (U.join (free w)).encode n = U.encode n := by
  rw [encode,join_code,free_code,join_q,free_q,← Nat.div_div_eq_div_mul, add_assoc, mul_assoc,← mul_add, Nat.mod_add_div]
  rfl

theorem mem_extend (w n : ℕ) :
    n % (U.join (free w)).q ∈ (U.join (free w)).D ↔ n % U.q ∈ U.D := by
  rw [join_mem,join_q,free_q,free_D,mem_range,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),
    Nat.mod_mul_right_div_self,and_iff_left (Nat.mod_lt _ (by positivity : 0 < 2^w))]

theorem density_extend (w : ℕ) : (U.join (free w)).tile.density = U.tile.density := by
  change (U.tile.join (free w).tile).density = _
  rw [Tile.density_join]
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (free w).pos
  rw [free_q] at hp
  change U.tile.density * ((#(free w).D:ℝ)/(free w).q) = _
  rw [free_D,card_range,free_q,div_self hp.ne',mul_one]

structure Represents (U V : Word) : Prop where
  dvd : U.q ∣ V.q
  density : V.tile.density = U.tile.density
  support : ∀ n, n % V.q ∈ V.D ↔ n % U.q ∈ U.D
  label : ∀ n, V.encode n = U.encode n

theorem represents (w : ℕ) : U.Represents (U.join (free w)) :=
  ⟨dvd_mul_right _ _,U.density_extend w,U.mem_extend w,U.encode_extend w⟩

namespace Represents
variable {U V : Word} (h : U.Represents V)
include h

theorem sampling (c : ℝ) (a x : ℕ) (hx : x < V.q) :
    sample c U.q U.tile.density (V.code x + V.q*a) =
      sample c U.q V.tile.density (x+V.q*a) := by
  have hkey : V.code x + V.q*a = V.encode (x+V.q*a) := by
    have h₁ := V.code_mod (x+V.q*a)
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx] at h₁
    rw [encode,h₁,Nat.add_mul_div_left _ _ V.pos,Nat.div_eq_of_lt hx,Nat.zero_add]
  rw [hkey,h.label,h.density,sample,sample,rate,rate,rounded,rounded,encode_div]

end Represents

end Erdos66.Word

namespace Erdos66.Experiment
open Grid

theorem represents {B : ℕ → ℕ} (A : Library) {i j : ℕ} (hij : i ≤ j) :
    (word B A i).Represents ((schedule B i).full A 0 (schedule B j).m) := by
  obtain ⟨w,h⟩ := Nat.exists_eq_add_of_le ((strict_m B).monotone hij)
  rw [h, lower_extend _ A (valid B i)]
  exact Word.represents _ w

end Erdos66.Experiment
end
end

/- ExperimentColumns -/
section
/-! Identification of the column tests with the original ordered sums. -/


noncomputable section
open Finset Filter Real
open scoped Classical
namespace Erdos66.Experiment
open Grid Digit

variable {B : ℕ → ℕ} {A : Library} {c : ℝ} {q i j k N : ℕ} {F G : Tile q}

def key (i a : ℕ) (u : Fin q) : V := (i,u.val+q*a)

theorem key_inj (i a : ℕ) : Function.Injective (key (q := q) i a) := by
  intro u v h
  exact Fin.ext (Nat.add_right_cancel (congrArg Prod.snd h))

theorem key_col (i a : ℕ) (u : Fin q) : (key i a u).2 / q = a := by
  rw [key]
  dsimp only
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt u.isLt),Nat.div_eq_of_lt u.isLt,zero_add]

def maps (q i j : ℕ) : ColumnMaps (Fin q) (Fin q) V where
  left := key i
  right := key j
  col := fun v ↦ v.2/q
  left_inj := key_inj _
  right_inj := key_inj _
  left_col := key_col _
  right_col := key_col _

def pair (B : ℕ → ℕ) (A : Library) (i j : ℕ) (F G : Tile q) : NearData V q where
  A := F
  B := G
  map := maps q i j
  d := (word B A i).q
  e := (word B A j).q
  a := X B i/q
  b := X B (i+1)/q
  i := X B j/q
  j := X B (j+1)/q

def Fits (U : Word) (F : Tile q) : Prop := ∃ h : F.Periodic, U.Represents ⟨q,F,h⟩

theorem mem_column (hk : k < N+2) (hx : q ∣ X B k) (hy : q ∣ X B (k+1))
    (a : ℕ) (ha : a ∈ Ico (X B k/q) (X B (k+1)/q)) (u : Fin q) :
    key k a u ∈ S B N := by
  obtain ⟨ha,ha'⟩ := mem_Ico.mp ha
  have hl := Nat.mul_le_mul_left q ha
  have hr := Nat.mul_le_mul_left q ha'
  rw [Nat.mul_div_cancel' hx] at hl
  rw [Nat.mul_div_cancel' hy] at hr
  exact (mem_S B).mpr ⟨hk,hl.trans (in_column u.isLt _).1,(in_column u.isLt _).2.trans_le hr⟩

theorem Fits.encode (h : Fits (word B A i) F) (c : ℝ) (a x : ℕ) (hx : x ∈ F.D) :
    p c B A (key i a (F.τ x)) = sample c (word B A i).q F.density (x+q*a) := by
  obtain ⟨hf,h⟩ := h
  exact h.sampling c a x (F.lt x hx)

theorem Fits.upper (h : Fits (word B A i) F) (c : ℝ) (a : ℕ) (u : Fin q) :
    ∃ x < q, p c B A (key i a u) ≤ sample c (word B A i).q F.density (x+q*a) := by
  obtain ⟨hf,h⟩ := h
  refine ⟨u.val,u.isLt,?_⟩
  change sample _ _ _ _ ≤ sample _ _ (Word.mk q F hf).tile.density _
  rw [h.density]
  exact le_rfl

theorem sampling (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A)
    (hn : j < N) (h : Neighbors i j)
    {F G : Tile (Q B j)} (hf : Fits (word B A i) F) (hg : Fits (word B A j) G) :
    (pair B A i j F G).Sampling c (S B N) (p c B A) := by
  have hi : i < N+2 := by have := h.1; omega
  exact ⟨prob hc ht hA N,hf.choose_spec.dvd,hg.choose_spec.dvd,
    mem_column hi (h.dvd B le_rfl) (h.dvd B (show i ≤ i+1 by omega)),
    mem_column (by omega : j < N+2) (h.dvd B h.1) (h.dvd B (h.1.trans (show j ≤ j+1 by omega))),
    ⟨fun a _ ↦ hf.encode c a,fun a _ ↦ hg.encode c a⟩,
    fun a _ ↦ hf.upper c a,fun a _ ↦ hg.upper c a⟩

theorem Fits.cut_eq (h : Fits (word B A k) F) (C : Finset V) :
    cut (fun x ↦ if x % q ∈ F.D then ColumnMaps.selected C (key k (x/q) (F.τ (x % q))) else 0)
      (X B k) (X B (k+1)) = cut (memWeight (selected B A C)) (X B k) (X B (k+1)) := by
  obtain ⟨hf,h⟩ := h
  funext x
  unfold cut
  split <;> rename_i hx
  · rw [memWeight, selected_iff B A hx.1 hx.2]
    have hd : x % q ∈ F.D ↔ x % (word B A k).q ∈ (word B A k).D := h.support x
    have he : key k (x/q) (F.τ (x % q)) = (k,(word B A k).encode x) := by
      rw [hf,← h.label]
      rfl
    simp only [he,hd,ColumnMaps.selected]
    split_ifs <;> tauto
  · rfl

def discrepancy (c : ℝ) (B : ℕ → ℕ) (A : Library) (i j : ℕ) (C : Finset V) (n : ℕ) :=
  let f := memWeight (selected B A C)
  let g := weight c
  |conv (cut f (X B i) (X B (i+1))) (cut f (X B j) (X B (j+1))) n -
   conv (cut g (X B i) (X B (i+1))) (cut g (X B j) (X B (j+1))) n|

theorem error_eq (c : ℝ) (h : Neighbors i j)
    {F G : Tile (Q B j)} (hf : Fits (word B A i) F) (hg : Fits (word B A j) G) :
    (pair B A i j F G).error c = discrepancy c B A i j := by
  funext C n
  simp only [NearData.error,NearData.left,NearData.right,pair,maps,
    Nat.mul_div_cancel' (h.dvd B le_rfl), Nat.mul_div_cancel' (h.dvd B (show i ≤ i+1 by omega)),
    Nat.mul_div_cancel' (h.dvd B h.1), Nat.mul_div_cancel' (h.dvd B (h.1.trans (show j ≤ j+1 by omega))),
    discrepancy]
  exact congrArg₂ (fun u v ↦ |conv u v n -
    conv (cut (weight c) (X B i) (X B (i+1))) (cut (weight c) (X B j) (X B (j+1))) n|)
    (hf.cut_eq C) (hg.cut_eq C)

end Erdos66.Experiment
end
end

/- ExperimentNear -/
section
/-! Uniform concentration on the actual set, for both transition types. -/


noncomputable section
open Finset Filter Real
open scoped Classical
namespace Erdos66.Experiment
open Grid Digit

variable {B : ℕ → ℕ} {A : Library} {c η : ℝ} {i j N : ℕ}

private theorem tile_inj {q : ℕ} {F G : Tile q} {hf : F.Periodic} {hg : G.Periodic}
    (h : Word.mk q F hf = Word.mk q G hg) : F = G := by cases h; rfl

theorem data (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A)
    (hn : j < N) (h : Neighbors i j) :
    ∃ (T : NearData V (Q B j)) (z r : ℕ),
      T.Sized (schedule B i).d (L B j) (P B i j) (precision (schedule B i).d) (W B i) z r (K B i) ∧
      T.Sampling c (S B N) (p c B A) ∧ T.error c = discrepancy c B A i j := by
  obtain ⟨z,r,hz,hr,F,G,hf,hg,hF,hG,hd,he⟩ := h.match_pair ht hA
  have h₁ : Fits (word B A i) F :=
    ⟨hf,hF ▸ represents (B := B) A h.1⟩
  have h₂ : Fits (word B A j) G :=
    ⟨hg,hG ▸ represents (B := B) A (le_refl j)⟩
  refine ⟨pair B A i j F G,z,r,?_,sampling hc ht hA hn h h₁ h₂,error_eq c h h₁ h₂⟩
  refine ⟨hd,?_,hz,(precision_pos _).le,precision_le _,h.step_low B,h.step_high B,
    (W_eq B _).le,h.start B le_rfl,h.start B h.1,h.columns B,hr,h.length B⟩
  rcases h.cases with rfl | rfl
  · have hh : F = G := tile_inj (hF.symm.trans hG)
    subst G
    exact Or.inl ⟨rfl,rfl,rfl,rfl,rfl,he⟩
  · exact Or.inr le_rfl

def nearEvent (c η : ℝ) (B : ℕ → ℕ) (A : Library) (i j : ℕ) (C : Finset V) :=
  ∃ n : ℕ, η*L B j < discrepancy c B A i j C n

theorem near (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A) (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ i : ℕ in atTop, ∀ j, Neighbors i j → ∀ N > j,
      eventMass (S B N).powerset (bernoulliWeight (S B N) (p c B A)) (nearEvent c η B A i j)
        ≤ exp (-γ * L B j) := by
  obtain ⟨γ,hγ,hγ'⟩ := near_tail V hc hη
  refine ⟨γ,hγ,?_⟩
  filter_upwards [(grow_d B).eventually hγ'] with i hi
  intro j h N hN
  obtain ⟨T,z,r,hs,hp,he⟩ := data hc ht hA hN h
  have hd := hi hs hp (ready ht h.1).minLength (h.P_sq ht)
  rw [he] at hd
  exact hd

end Erdos66.Experiment
end
end

/- StageErrors -/
section
/-! The probabilities of failure form a summable tail. The estimates
must hold for every horizon N, on exactly the same sample space. -/


noncomputable section
open Finset Filter Real
open scoped Classical Topology
namespace Erdos66.Experiment
open Grid

variable {B : ℕ → ℕ} {A : Library} {c η γ : ℝ} {i j N : ℕ}

def farEvent (η : ℝ) (B : ℕ → ℕ) (A : Library) (j : ℕ) (C : Finset V) : Prop :=
  ¬∀ n : ℕ, conv (cut (memWeight (selected B A C)) 0 (X B j))
    (cut (memWeight (selected B A C)) (X B (j+1)) (X B (j+2))) n ≤ η * log (X B (j+1))

def Far (c : ℝ) (B : ℕ → ℕ) (A : Library) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ j : ℕ in atTop, ∀ N > j,
    eventMass (S B N).powerset (bernoulliWeight (S B N) (p c B A)) (farEvent η B A j) ≤
      1/(X B (j+1):ℝ)^2

theorem bits_eventually (B : ℕ → ℕ) (m : ℕ) :
    ∀ᶠ i : ℕ in atTop, m*(i+4) ≤ bits B (i+1) := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp ((grow_h B).eventually_ge_atTop (2*m))
  have hb (t : ℕ) : 2*m*t ≤ bits B (J+t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc,bits_step]
      exact Nat.add_le_add ih (hJ _ (by omega))
  filter_upwards [eventually_ge_atTop (2*J+4)] with i hi
  calc
    _ ≤ m*(2*(i+1-J)) := Nat.mul_le_mul_left m (by omega)
    _ = 2*m*(i+1-J) := by ring
    _ ≤ _ := by simpa only [Nat.add_sub_of_le (by omega : J ≤ i+1)] using hb (i+1-J)

theorem exponential (B : ℕ → ℕ) (hγ : 0 < γ) :
    ∀ᶠ i : ℕ in atTop, exp (-γ*L B (i+1)) ≤ (1/16:ℝ)*(1/2)^i := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/γ)
  have hm' : 1 ≤ γ*m := ((div_lt_iff₀' hγ).mp hm).le
  filter_upwards [bits_eventually B m] with i hi
  have hx : ((i+4:ℕ):ℝ) ≤ γ * bits B (i+1) := by
    have hb : (m:ℝ)*(↑(i+4:ℕ):ℝ) ≤ bits B (i+1) := by exact_mod_cast hi
    exact (le_mul_of_one_le_left (Nat.cast_nonneg _) hm').trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hb hγ.le))
  calc
    _ ≤ exp (-(((i+4:ℕ):ℝ)*log 2)) := by
      rw [L,log_X,neg_mul,← mul_assoc,exp_le_exp,neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right hx log_two_pos.le
    _ = _ := by
      rw [exp_neg,exp_nat_mul,exp_log (by norm_num),pow_add]
      norm_num [mul_inv,inv_pow,mul_comm,div_pow,one_div]

theorem inverse_sq (B : ℕ → ℕ) :
    ∀ᶠ i : ℕ in atTop, 1/(X B (i+1):ℝ)^2 ≤ (1/16:ℝ)*(1/2)^i := by
  filter_upwards [exponential B (show (0:ℝ) < 2 by norm_num)] with i hi
  rw [neg_mul,exp_neg,two_mul,exp_add,← sq,L,exp_log (Nat.cast_pos.mpr (X_pos B _))] at hi
  rwa [one_div]

theorem union (C : Finset V) (h : ¬StageGood c (X B) (selected B A C) j η) :
    (nearEvent c η B A (j+1) (j+1) C ∨ nearEvent c η B A j (j+1) C) ∨ farEvent η B A j C := by
  by_contra! he
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := he
  apply h
  intro n
  exact ⟨le_of_not_gt (fun hn ↦ h₁ ⟨n,hn⟩),le_of_not_gt (fun hn ↦ h₂ ⟨n,hn⟩),
    not_not.mp h₃ n⟩

end Erdos66.Experiment
end
end

/- ExperimentLimit -/
section
/-! From the common finite experiments to one set of positive integers.
The union covers every ordered target at once, prior to compactness. -/


noncomputable section
open Finset Filter Real
open scoped Classical Topology
namespace Erdos66.Experiment
open Grid

variable {B : ℕ → ℕ} {A : Library} {c η : ℝ}

theorem all_errors (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A) (hf : Far c B A)
    (he : 0 < η) :
    ∀ᶠ j : ℕ in atTop, ∀ N > j,
      eventMass (S B (N+1)).powerset (bernoulliWeight (S B (N+1)) (p c B A))
        (fun C ↦ ¬StageGood c (X B) (selected B A C) j η) ≤ (1/4:ℝ)*(1/2)^j := by
  obtain ⟨γ,hγ,htail⟩ := near hc ht hA he
  obtain ⟨J,hJ⟩ := eventually_atTop.mp htail
  filter_upwards [eventually_ge_atTop J,exponential B hγ,inverse_sq B,hf η he]
    with j hj hγ' hu hfar
  intro N hN
  have h₁ := (hJ (j+1) (by omega) _ (neighbors_refl _) (N+1) (by omega)).trans hγ'
  have h₂ := (hJ j hj _ (neighbors_succ _) (N+1) (by omega)).trans hγ'
  have h₃ := (hfar (N+1) (by omega)).trans hu
  have hw := (bernoulli_law _ _ (prob hc ht hA (N+1))).nonneg
  refine (eventMass_mono hw (fun C _ h ↦ union C h)).trans ((eventMass_or hw _ _).trans ?_)
  refine (add_le_add ((eventMass_or hw _ _).trans (add_le_add h₁ h₂)) h₃).trans ?_
  linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) j]

theorem limit (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A) (hf : Far c B A) :
    ∃ M : Set ℕ, (∀ a ∈ M, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun u ↦ u.1 ∈ M ∧ u.2 ∈ M)).card : ℝ) / log n) atTop (𝓝 c) := by
  refine ordered_limit_of_finite_experiments (Ω := fun _ ↦ Finset V)
    (s := fun N ↦ (S B (N+1)).powerset) (w := fun N ↦ bernoulliWeight (S B (N+1)) (p c B A))
    (A := fun _ ↦ selected B A) hc (strict_X B) (gap_X B)
    (fun N ↦ (bernoulli_law _ _ (prob hc ht hA (N+1))).nonneg)
    (fun _ ↦ bernoulli_total _ _) ?_ (fun _ ↦ all_errors hc ht hA hf)
  rintro _ C _ x ⟨j,hj,_⟩
  exact (X_pos B j).trans_le hj

end Erdos66.Experiment
end
end

/- Construction -/
section
/-! The finite digit and a simultaneous assignment to the whole schedule. -/


noncomputable section
open Finset Filter Real
open scoped Classical Topology
namespace Erdos66

/-- The digit works for every sufficiently large integer modulus, with
one choice of threshold before the prescribed family of tests. -/
theorem finite_digit : Digit.FiniteInput := Digit.wordInput.finiteInput

/-- The construction has no input involving an accuracy, horizon, or target. -/
theorem grids (c : ℝ) : ∃ B A, Timing c B ∧ Prepared B A :=
  schedule_exists finite_digit c

end Erdos66
end
end

/- Conventions -/
section
/-! Exact comparison with the strictly increasing convention and a
check that every positive limit requires an infinite set. -/


open Filter Finset
open scoped Classical Topology
namespace Erdos66

theorem split_ordered (A : Set ℕ) (n : ℕ) :
    ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card =
      ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2)).card +
      ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2)).card := by
  let S := (antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)
  let U := (antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2)
  let T := (antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2)
  let V := (antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 < p.1)
  have hv : V.card = T.card := by
    apply card_equiv (Equiv.prodComm ℕ ℕ)
    rintro ⟨a, b⟩
    simp [V,T,add_comm,and_left_comm]
  have hu : U ∪ V = S := by
    ext p
    simp only [U,V,S,mem_union,mem_filter]
    grind
  have hd : Disjoint U V := disjoint_left.mpr fun _ h h' ↦
    (mem_filter.mp h').2.2.2.not_ge (mem_filter.mp h).2.2.2
  change S.card = U.card + T.card
  rw [← hu,card_union_of_disjoint hd,hv]

theorem strict_of_ordered {A : Set ℕ} {c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
      (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
      (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2)).card : ℝ) / Real.log n)
      atTop (𝓝 (c / 2)) := by
  have h' := h.sub (unordered_of_ordered h)
  rw [show c-c/2=c/2 by ring] at h'
  apply h'.congr'
  filter_upwards with n
  rw [split_ordered,Nat.cast_add,add_div]
  ring

theorem infinite_of_ordered {A : Set ℕ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
      (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c)) :
    A.Infinite := by
  intro hf
  obtain ⟨b,hb⟩ := hf.bddAbove
  obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop (b+b)).and (h.eventually (lt_mem_nhds hc))).exists
  have he : ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr (fun p hp ↦ ?_)
    obtain ⟨hp,h₁,h₂⟩ := mem_filter.mp hp
    exact hn.not_ge ((mem_antidiagonal.mp hp).symm.trans_le (Nat.add_le_add (hb h₁) (hb h₂)))
  simp [he] at hn'

end Erdos66
end

