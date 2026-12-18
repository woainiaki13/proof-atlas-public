import Conjectures.Erdos.P840.Intervals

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

section PartDigitRoute

open Finset
open scoped Pointwise
noncomputable section
namespace Erdos840.DigitRoute

def UniqueDiff (q : ℕ) (D : Finset ℕ) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D, a ≠ b →
    (a : ZMod q) - b = (c : ZMod q) - d → a = c ∧ b = d

theorem card_digitSums (D : Finset ℕ) : 2 * (D + D).card ≤ D.card * (D.card + 1) := by
  have h := Erdos840.two_orders D (fun _ => 1) (fun _ => zero_le_one)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  rw [mul_add, mul_one]
  exact_mod_cast h

def blockSums (q L : ℕ) (D : Finset ℕ) : Finset ℕ :=
  (Fintype.piFinset fun _ : Fin L => D + D).image fun s => ∑ i, q^i.val * s i

theorem mem_blockSums {q L : ℕ} {D : Finset ℕ} {a b : Fin L → ℕ}
    (ha : ∀ i, a i ∈ D) (hb : ∀ i, b i ∈ D) :
    (∑ i, q^i.val * a i) + (∑ i, q^i.val * b i) ∈ blockSums q L D := by
  refine mem_image.mpr ⟨fun i => a i + b i,
    Fintype.mem_piFinset.mpr (fun i => mem_add.mpr ⟨a i, ha i, b i, hb i, rfl⟩), ?_⟩
  simp only [mul_add, sum_add_distrib]

theorem card_blockSums (q L : ℕ) (D : Finset ℕ) :
    2^L * (blockSums q L D).card ≤ (D.card * (D.card + 1))^L := by
  unfold blockSums
  refine (Nat.mul_le_mul_left _ card_image_le).trans ?_
  rw [Fintype.card_piFinset_const, ← mul_pow]
  exact Nat.pow_le_pow_left (card_digitSums D) _

private theorem exp_map (m : ℕ) [NeZero m] [Fact (m+1).Prime] :
    ∃ f : ZMod m → ZMod (m+1), Function.Injective f ∧
      (∀ x, f x ≠ 0) ∧ ∀ a b, f (a+b) = f a * f b := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod (m+1))ˣ)
  have ho : orderOf g = m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    omega
  refine ⟨fun x => ↑(g^x.val), ?_, fun x => (g^x.val).ne_zero, ?_⟩
  · intro a b hab
    have h : g^a.val = g^b.val := Units.ext hab
    rwa [pow_eq_pow_iff_modEq, ho, ← ZMod.natCast_eq_natCast_iff,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h
  · intro a b
    have h : g^(a+b).val = g^a.val * g^b.val := by
      rw [← pow_add, pow_eq_pow_iff_modEq, ho, ← ZMod.natCast_eq_natCast_iff,
        Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact congrArg Units.val h

private theorem graph_unique {m : ℕ} [Fact (m+1).Prime]
    {f : ZMod m → ZMod (m+1)} (hf : Function.Injective f)
    (hadd : ∀ a b, f (a+b) = f a * f b) {a b c d : ZMod m}
    (hne : a ≠ b) (h : a-b = c-d) (h' : f a - f b = f c - f d) :
    a = c ∧ b = d := by
  have e : a + d = c + b := by
    calc
      _ = a - b + b + d := by ring
      _ = _ := by rw [h]; ring
  have mul : f a * f d = f c * f b := by rw [← hadd, ← hadd, e]
  have cancel : (f a - f b) * f d = (f a - f b) * f b := by
    calc
      _ = (f c - f d) * f b := by rw [sub_mul, mul, mul_comm (f b) (f d), sub_mul]
      _ = _ := by rw [h']
  have hd : d = b := hf (mul_left_cancel₀ (sub_ne_zero.mpr (hf.ne hne)) cancel)
  subst d
  exact ⟨by simpa using congrArg (fun u => u + b) h, rfl⟩

theorem digits_of_prime (m : ℕ) (hm : 0 < m) (hp : (m+1).Prime) :
    ∃ D : Finset ℕ, D.card = m ∧ (∀ a ∈ D, 0 < a ∧ a < m*(m+1)) ∧
      UniqueDiff (m*(m+1)) D := by
  let : Fact (m+1).Prime := ⟨hp⟩
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨f,hf,hnz,hadd⟩ := exp_map m
  let e := ZMod.chineseRemainder (show m.Coprime (m+1) by simp)
  let u : ZMod m → ℕ := fun x => (e.symm (x, f x)).val
  have hu (x : ZMod m) : e (u x : ZMod (m*(m+1))) = (x, f x) := by
    unfold u
    rw [ZMod.natCast_zmod_val, e.apply_symm_apply]
  have inj : Function.Injective u := by
    intro a b hab
    have he := hu a
    rw [hab,hu] at he
    exact (congrArg Prod.fst he).symm
  refine ⟨univ.image u, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ inj, card_univ, ZMod.card]
  · intro a ha
    obtain ⟨x, -, rfl⟩ := mem_image.mp ha
    refine ⟨Nat.pos_of_ne_zero ?_, ZMod.val_lt _⟩
    intro h
    have he := hu x
    rw [h,Nat.cast_zero,map_zero] at he
    exact hnz x (congrArg Prod.snd he).symm
  · intro a ha b hb c hc d hd hab h
    obtain ⟨x, -, rfl⟩ := mem_image.mp ha
    obtain ⟨y, -, rfl⟩ := mem_image.mp hb
    obtain ⟨z, -, rfl⟩ := mem_image.mp hc
    obtain ⟨t, -, rfl⟩ := mem_image.mp hd
    have he := congrArg e h
    rw [map_sub,map_sub,hu,hu,hu,hu] at he
    obtain ⟨rfl,rfl⟩ := graph_unique hf hadd (show x ≠ y from fun h => hab (congrArg u h))
      (show x-y = z-t from congrArg Prod.fst he) (congrArg Prod.snd he)
    exact ⟨rfl,rfl⟩

theorem exists_digits (A : ℕ) :
    ∃ (m : ℕ) (D : Finset ℕ), A < m ∧ D.card = m ∧
      (∀ a ∈ D, 0 < a ∧ a < m*(m+1)) ∧ UniqueDiff (m*(m+1)) D := by
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (A+2)
  cases p with
  | zero => omega
  | succ m =>
    obtain ⟨D,hD⟩ := digits_of_prime m (by omega) prime
    exact ⟨m,D,by omega,hD⟩

end Erdos840.DigitRoute
end

end PartDigitRoute

section PartBlockCore

open Finset
open scoped Pointwise
namespace Erdos840.Blocks

structure Block (m L : ℕ) where
  S : Finset ℕ
  C : ℕ
  G : Finset (ℕ × ℕ)
  lt : ∀ x ∈ S, x < (m*(m+1))^L
  le : ∀ x ∈ S, x ≤ C
  refl_lt : ∀ x ∈ S, C-x < (m*(m+1))^L
  card : S.card = m^L
  sum_card : 2^L * (S+S).card ≤ (m*(m+1))^L
  good : G ⊆ S ×ˢ S
  good_card : (m*(m-1))^L ≤ G.card
  inj : Set.InjOn (fun p : ℕ × ℕ => (p.1 : ZMod ((m*(m+1))^L)) - p.2)
    (↑G : Set (ℕ × ℕ))

end Erdos840.Blocks

end PartBlockCore

section PartBlocks

open Finset
open scoped Pointwise
namespace Erdos840.Blocks

def pack (q : ℕ) (p : ℕ × ℕ) : ℕ := p.1 + q*p.2

def packPair (q : ℕ) (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  (p.1.1 + q*p.2.1, p.1.2 + q*p.2.2)

theorem packed_lt {q J a x : ℕ} (ha : a < q) (hx : x < J) : a + q*x < q*J := by
  have h := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hx)
  rw [Nat.mul_succ] at h
  omega

theorem pack_inj {q : ℕ} {D S : Finset ℕ} (hq : 0 < q) (hD : ∀ a ∈ D, a < q) :
    Set.InjOn (pack q) (↑(D ×ˢ S) : Set (ℕ × ℕ)) := by
  rintro ⟨a,x⟩ hax ⟨b,y⟩ hby he
  have ha : a < q := hD a (mem_product.mp hax).1
  have hb : b < q := hD b (mem_product.mp hby).1
  change a + q*x = b + q*y at he
  have he' := congrArg (· % q) he
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at he'
  subst b
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel he))

theorem pack_sum_card (q : ℕ) (D S : Finset ℕ) :
    ((D ×ˢ S).image (pack q) + (D ×ˢ S).image (pack q)).card ≤
    (D+D).card * (S+S).card := by
  have hs : (D ×ˢ S).image (pack q) + (D ×ˢ S).image (pack q) ⊆
      ((D+D) ×ˢ (S+S)).image (pack q) := by
    intro z hz
    obtain ⟨_,ha,_,hb,rfl⟩ := mem_add.mp hz
    obtain ⟨⟨a,x⟩,hax,rfl⟩ := mem_image.mp ha
    obtain ⟨⟨b,y⟩,hby,rfl⟩ := mem_image.mp hb
    obtain ⟨ha',hx⟩ := mem_product.mp hax
    obtain ⟨hb',hy⟩ := mem_product.mp hby
    refine mem_image.mpr ⟨(a+b,x+y),mk_mem_product
      (add_mem_add ha' hb') (add_mem_add hx hy),?_⟩
    simp only [pack, mul_add, add_add_add_comm a b]
  exact (card_le_card hs).trans (card_image_le.trans (card_product _ _).le)

theorem diff_iff {q a b c d : ℕ} :
    (a : ZMod q) - b = (c : ZMod q) - d ↔ a + d ≡ c + b [MOD q] := by
  rw [sub_eq_sub_iff_add_eq_add, ← Nat.cast_add, ← Nat.cast_add,
    ZMod.natCast_eq_natCast_iff]

theorem packPair_inj {q J : ℕ} {A G : Finset (ℕ × ℕ)} (hq : 0 < q)
    (ha : Set.InjOn (fun p : ℕ × ℕ => (p.1 : ZMod q) - p.2) (↑A : Set (ℕ × ℕ)))
    (hg : Set.InjOn (fun p : ℕ × ℕ => (p.1 : ZMod J) - p.2) (↑G : Set (ℕ × ℕ))) :
    Set.InjOn (fun p => ((packPair q p).1 : ZMod (q*J)) - (packPair q p).2)
      (↑(A ×ˢ G) : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
  rintro ⟨⟨a,b⟩,x,y⟩ h₁ ⟨⟨c,d⟩,z,w⟩ h₂ he
  obtain ⟨hab,hxy⟩ := mem_product.mp h₁
  obtain ⟨hcd,hzw⟩ := mem_product.mp h₂
  have h : (a + q*x) + (d + q*w) ≡ (c + q*z) + (b + q*y) [MOD q*J] :=
    diff_iff.mp he
  rw [add_add_add_comm a, add_add_add_comm c, ← mul_add, ← mul_add] at h
  have hlo : a + d ≡ c + b [MOD q] := by
    simpa only [Nat.ModEq, Nat.add_mul_mod_self_left] using h.of_mul_right J
  have hl : (a,b) = (c,d) := ha hab hcd (diff_iff.mpr hlo)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hl
  have hhi : x + w ≡ z + y [MOD J] := Nat.ModEq.mul_left_cancel' hq.ne'
    (Nat.ModEq.add_left_cancel' (a+b) h)
  exact Prod.ext rfl (hg hxy hzw (diff_iff.mpr hhi))

def base (m : ℕ) : Block m 0 where
  S := {0}
  C := 0
  G := {(0,0)}
  lt := by simp
  le := by simp
  refl_lt := by simp
  card := by simp
  sum_card := by simp [singleton_add_singleton]
  good := by simp
  good_card := by simp
  inj := by
    intro x hx y hy _
    exact (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm

variable {m : ℕ} {D : Finset ℕ}

def extend (hm : 0 < m) (hd : D.card = m)
    (hr : ∀ a ∈ D, 0 < a ∧ a < m*(m+1))
    (hu : DigitRoute.UniqueDiff (m*(m+1)) D) {L : ℕ} (B : Block m L) :
    Block m (L+1) := by
  let q := m*(m+1)
  have hq : 0 < q := Nat.mul_pos hm (Nat.succ_pos _)
  have hlo : Set.InjOn (fun p : ℕ × ℕ => (p.1 : ZMod q) - p.2)
      (↑D.offDiag : Set (ℕ × ℕ)) := by
    intro u hu' v hv' he
    obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hu'
    obtain ⟨hc,hd',_⟩ := mem_offDiag.mp hv'
    exact Prod.ext_iff.mpr (hu _ ha _ hb _ hc _ hd' hne he)
  have hi := packPair_inj hq hlo B.inj
  refine {
    S := (D ×ˢ B.S).image (pack q)
    C := q + q*B.C
    G := (D.offDiag ×ˢ B.G).image (packPair q)
    lt := ?_
    le := ?_
    refl_lt := ?_
    card := ?_
    sum_card := ?_
    good := ?_
    good_card := ?_
    inj := ?_ }
  · intro z hz
    obtain ⟨⟨a,x⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hx⟩ := mem_product.mp h
    rw [pow_succ']
    exact packed_lt (hr a ha).2 (B.lt x hx)
  · intro z hz
    obtain ⟨⟨a,x⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hx⟩ := mem_product.mp h
    exact Nat.add_le_add (hr a ha).2.le (Nat.mul_le_mul_left q (B.le x hx))
  · intro z hz
    obtain ⟨⟨a,x⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hx⟩ := mem_product.mp h
    have hax : q + q*B.C - (a + q*x) = (q-a) + q*(B.C-x) := by
      have h₁ : a < q := (hr a ha).2
      have h₂ := Nat.mul_le_mul_left q (B.le x hx)
      rw [Nat.mul_sub]
      omega
    rw [pow_succ']
    change q + q*B.C - (a + q*x) < q*q^L
    rw [hax]
    exact packed_lt (Nat.sub_lt hq (hr a ha).1) (B.refl_lt x hx)
  · rw [card_image_of_injOn (pack_inj hq (fun a ha => (hr a ha).2)),
      card_product, hd, B.card, pow_succ']
  · have hd' : 2 * (D+D).card ≤ q := by
      simpa only [hd] using DigitRoute.card_digitSums D
    rw [pow_succ' 2, pow_succ' (m*(m+1))]
    refine (Nat.mul_le_mul_left _ (pack_sum_card q D B.S)).trans ?_
    rw [mul_mul_mul_comm]
    exact Nat.mul_le_mul hd' B.sum_card
  · intro p hp
    obtain ⟨⟨⟨a,b⟩,x,y⟩,h,rfl⟩ := mem_image.mp hp
    obtain ⟨hab,hxy⟩ := mem_product.mp h
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hab
    obtain ⟨hx,hy⟩ := mem_product.mp (B.good hxy)
    exact mk_mem_product (mem_image.mpr ⟨(a,x),mk_mem_product ha hx,rfl⟩)
      (mem_image.mpr ⟨(b,y),mk_mem_product hb hy,rfl⟩)
  · have hpi : Set.InjOn (packPair q)
        (↑(D.offDiag ×ˢ B.G) : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
      intro u hu' v hv' he
      exact hi hu' hv' (congrArg (fun p : ℕ × ℕ => (p.1 : ZMod (q*q^L)) - p.2) he)
    rw [card_image_of_injOn hpi, card_product, offDiag_card, hd, pow_succ',
      show m*m - m = m*(m-1) by rw [Nat.mul_sub, Nat.mul_one]]
    exact Nat.mul_le_mul_left _ B.good_card
  · rw [pow_succ']
    intro u hu' v hv' he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv'
    exact congrArg (packPair q) (hi hx hy he)

def ofDigits (hm : 0 < m) (hd : D.card = m)
    (hr : ∀ a ∈ D, 0 < a ∧ a < m*(m+1))
    (hu : DigitRoute.UniqueDiff (m*(m+1)) D) : (L : ℕ) → Block m L
  | 0 => base m
  | L+1 => extend hm hd hr hu (ofDigits hm hd hr hu L)

theorem ofDigits_center (hm : 0 < m) (hd : D.card = m)
    (hr : ∀ a ∈ D, 0 < a ∧ a < m*(m+1))
    (hu : DigitRoute.UniqueDiff (m*(m+1)) D) (L : ℕ) :
    (ofDigits hm hd hr hu L).C = ∑ i ∈ range L, (m*(m+1))^(i+1) := by
  induction L with
  | zero => simp [ofDigits, base]
  | succ L ih =>
    change m*(m+1) + m*(m+1) * (ofDigits hm hd hr hu L).C = _
    rw [ih, sum_range_succ', mul_sum, add_comm]
    simp only [pow_succ' _ (_+1), zero_add, pow_one]

theorem exists_block (A L : ℕ) : ∃ m, A < m ∧ Nonempty (Block m L) := by
  obtain ⟨m,D,hm,hd,hr,hu⟩ := DigitRoute.exists_digits A
  exact ⟨m,hm,⟨ofDigits (Nat.zero_le A |>.trans_lt hm) hd hr hu L⟩⟩

end Erdos840.Blocks

end PartBlocks

section PartChipDiff

open Finset
open scoped Pointwise Classical
namespace Erdos840.Chip

def directed (J C : ℕ) (S : Finset ℕ) (x y : ℕ) : Prop :=
  ∃ s ∈ S + S, ∃ z ∈ Icc (-2 : ℤ) 2, (y : ℤ) + C - s + z ≡ x [ZMOD J]

def forbidden (J C : ℕ) (S : Finset ℕ) (x y : ℕ) : Prop :=
  directed J C S x y ∨ directed J C S y x

theorem forbidden_swap {J C : ℕ} {S : Finset ℕ} {x y : ℕ}
    (h : forbidden J C S x y) : forbidden J C S y x := h.symm

theorem forbidden_of_close {J C : ℕ} {S : Finset ℕ} {x b y d : ℕ}
    (hb : b ∈ S) (hd : d ∈ S) (hle : d ≤ C)
    (h : ∃ z : ℤ, -2 ≤ z ∧ z ≤ 2 ∧ (J:ℤ) ∣ (x:ℤ) + b - y - (↑(C-d) : ℤ) - z) :
    forbidden J C S x y := by
  obtain ⟨z,hl,hu,hz⟩ := h
  refine Or.inl ⟨b+d,mem_add.mpr ⟨b,hb,d,hd,rfl⟩,z,mem_Icc.mpr ⟨hl,hu⟩,?_⟩
  apply Int.modEq_iff_dvd.mpr
  rw [Int.natCast_sub hle] at hz
  rw [Int.natCast_add]
  convert hz using 1
  ring

theorem forbidden_card (J C : ℕ) (S : Finset ℕ) (hJ : 0 < J) :
    (((range J ×ˢ range J).filter fun u => forbidden J C S u.1 u.2).card) ≤
      J * (10 * (S+S).card) := by
  let U := range J ×ˢ ((S+S) ×ˢ Icc (-2 : ℤ) 2)
  let pair : ℕ × ℕ × ℤ → ℕ × ℕ := fun p =>
    ((((p.1 : ℤ) + C - p.2.1 + p.2.2) % J).toNat,p.1)
  have gen {x y : ℕ} (hx : x ∈ range J) (hy : y ∈ range J) (h : directed J C S x y) :
      ∃ p ∈ U, pair p = (x,y) := by
    obtain ⟨s,hs,z,hz,he⟩ := h
    refine ⟨(y,s,z),mem_product.mpr ⟨hy,mem_product.mpr ⟨hs,hz⟩⟩,?_⟩
    change ((((y : ℤ) + C - s + z) % J).toNat,y) = (x,y)
    refine Prod.ext ?_ rfl
    change (((y : ℤ) + C - s + z) % J).toNat = x
    apply Nat.cast_injective (R := ℤ)
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (show (J:ℤ) ≠ 0 by positivity)),he.eq]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast mem_range.mp hx)
  have sub : ((range J ×ˢ range J).filter fun u => forbidden J C S u.1 u.2) ⊆
      U.image pair ∪ U.image (Prod.swap ∘ pair) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hm,hf⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    rcases hf with hl | hr
    · exact mem_union.mpr (Or.inl (mem_image.mpr (gen hx hy hl)))
    · obtain ⟨p,hp,he⟩ := gen hy hx hr
      exact mem_union.mpr (Or.inr (mem_image.mpr ⟨p,hp,by rw [Function.comp_apply,he]; rfl⟩))
  calc
    _ ≤ (U.image pair ∪ U.image (Prod.swap ∘ pair)).card := card_le_card sub
    _ ≤ (U.image pair).card + (U.image (Prod.swap ∘ pair)).card := card_union_le _ _
    _ ≤ U.card + U.card := Nat.add_le_add card_image_le card_image_le
    _ = _ := by
      have five : (Icc (-2 : ℤ) 2).card = 5 := by rw [Int.card_Icc]; decide
      unfold U
      rw [card_product,card_product,card_range,five]
      ring

end Erdos840.Chip

end PartChipDiff

section PartChipUniform

open Finset
namespace Erdos840.Chip

private theorem residue_unique {J a b c s : ℕ} (ha : a < J) (hb : b < J)
    (h : (a + c) % J = s) (h' : (b + c) % J = s) : a = b := by
  have he : a + c ≡ b + c [MOD J] := h.trans h'.symm
  have hu : a % J = b % J := Nat.ModEq.add_right_cancel' c he
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hu

theorem uniform_card (J : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) (s : ℕ) :
    (((range J ×ˢ S).filter fun u => (u.1 + f u.2) % J = s).card) ≤ S.card := by
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro x hx
    exact (mem_product.mp (mem_filter.mp hx).1).2
  · rintro ⟨a, x⟩ ha ⟨b, y⟩ hb (he : x = y)
    subst y
    simp only [mem_coe, mem_filter, mem_product, mem_range] at ha hb
    exact Prod.ext (residue_unique ha.1.1 hb.1.1 ha.2 hb.2) rfl

theorem uniform_card' (J : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) (s : ℕ) :
    (((S ×ˢ range J).filter fun u => (f u.1 + u.2) % J = s).card) ≤ S.card := by
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro x hx
    exact (mem_product.mp (mem_filter.mp hx).1).1
  · rintro ⟨x, a⟩ ha ⟨y, b⟩ hb (he : x = y)
    subst y
    simp only [mem_coe, mem_filter, mem_product, mem_range, Nat.add_comm (f x)] at ha hb
    exact Prod.ext rfl (residue_unique ha.1.2 hb.1.2 ha.2 hb.2)

end Erdos840.Chip

end PartChipUniform

section PartSingleCore

open Finset
open scoped Classical Pointwise
noncomputable section

namespace Erdos840.Chip.Single
open Blocks
variable {T m L : ℕ}

def J (m L : ℕ) := (m * (m+1))^L

def outside (i j k : Fin T) : Prop := k ≠ i ∧ k ≠ j

def source (b : Block m L) (i j k : Fin T) : Finset ℕ :=
  if k = i ∨ k = j then b.S else range (J m L)

def value (b : Block m L) (j k : Fin T) (x : ℕ) : ℕ :=
  if k = j ∧ x ∈ b.S then b.C - x else x

def pass (b : Block m L) (i j k l : Fin T) (x y : ℕ) : Prop :=
  (k = i → l = j → (x,y) ∈ b.G) ∧
  (l = i → k = j → (y,x) ∈ b.G) ∧
  (outside i j k → outside i j l → ¬ forbidden (J m L) b.C b.S x y)

def weight (S : Finset ℕ) (x : ℕ) : ℝ := if x ∈ S then 1 / (S.card : ℝ) else 0

def piece (b : Block m L) (i j : Fin T) : Chip T (Fin (J m L)) where
  J := J m L
  v k a := value b j k a.val
  ρ k a := weight (source b i j k) a.val
  ok k l a c := pass b i j k l a.val c.val

theorem positive (hm : 0 < m) (L : ℕ) : 0 < J m L := by unfold J; positivity

theorem small (b : Block m L) (j k : Fin T) (x : Fin (J m L)) : value b j k x.val < J m L := by
  unfold value
  split
  · next h => exact b.refl_lt _ h.2
  · exact x.isLt

theorem subset (b : Block m L) (i j k : Fin T) : source b i j k ⊆ range (J m L) := by
  unfold source
  split
  · exact fun x hx => mem_range.mpr (b.lt x hx)
  · exact Subset.rfl

theorem source_pos (b : Block m L) (hm : 0 < m) (i j k : Fin T) :
    0 < (source b i j k).card := by
  unfold source
  split
  · rw [b.card]
    positivity
  · rw [card_range]
    exact positive hm L

theorem source_out (b : Block m L) {i j k : Fin T} (h : outside i j k) :
    source b i j k = range (J m L) := by simp [source, h.1, h.2]

theorem value_out (b : Block m L) {i j k : Fin T} (h : outside i j k) (x : ℕ) :
    value b j k x = x := by simp [value, h.2]

theorem weight_pos {S : Finset ℕ} {x : ℕ} (h : 0 < weight S x) : x ∈ S := by
  by_contra hn
  simp [weight, hn] at h

theorem weighted_sum {n : ℕ} {S : Finset ℕ} (hs : S ⊆ range n) (f : ℕ → ℝ) :
    ∑ a : Fin n, weight S a.val * f a.val = (1 / (S.card : ℝ)) * ∑ x ∈ S, f x := by
  rw [Fin.sum_univ_eq_sum_range (fun x => weight S x * f x) n]
  have he : (range n).filter (· ∈ S) = S := by
    ext x
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨hs h,h⟩⟩
  simp only [weight, ite_mul, zero_mul, ← sum_filter, he, mul_sum]

theorem total (b : Block m L) (hm : 0 < m) (i j k : Fin T) :
    ∑ a : Fin (J m L), weight (source b i j k) a.val = 1 := by
  have h := weighted_sum (subset b i j k) (fun _ => 1)
  have hp : 0 < ((source b i j k).card : ℝ) := by exact_mod_cast source_pos b hm i j k
  simpa [one_div, hp.ne'] using h

theorem prob {n : ℕ} {S U : Finset ℕ} (hs : S ⊆ range n) (hu : U ⊆ range n)
    (P : ℕ → ℕ → Prop) [∀ x y, Decidable (P x y)] :
    ∑ a : Fin n, weight S a.val * ∑ b : Fin n, weight U b.val *
      (if P a.val b.val then (1:ℝ) else 0) =
    (((S ×ˢ U).filter fun z => P z.1 z.2).card : ℝ) / (S.card * (U.card : ℝ)) := by
  rw [weighted_sum hs (fun x => ∑ b : Fin n, weight U b.val * (if P x b.val then (1:ℝ) else 0))]
  simp_rw [fun x => weighted_sum hu (fun y => if P x y then (1:ℝ) else 0)]
  rw [← mul_sum, ← sum_boole, sum_product]
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
  ring

theorem mass_count (b : Block m L) (i j k l : Fin T) (s : ℕ) :
    (piece b i j).mass k l s =
    (((source b i j k ×ˢ source b i j l).filter fun z =>
      pass b i j k l z.1 z.2 ∧ (value b j k z.1 + value b j l z.2) % J m L = s).card : ℝ) /
      ((source b i j k).card * ((source b i j l).card : ℝ)) :=
  prob (subset b i j k) (subset b i j l) (fun x y =>
    pass b i j k l x y ∧ (value b j k x + value b j l y) % J m L = s)

theorem loss_count (b : Block m L) (i j k l : Fin T) :
    (piece b i j).loss k l =
    (((source b i j k ×ˢ source b i j l).filter fun z =>
      ¬ pass b i j k l z.1 z.2).card : ℝ) /
      ((source b i j k).card * ((source b i j l).card : ℝ)) := by
  rw [← prob (subset b i j k) (subset b i j l) (fun x y => ¬ pass b i j k l x y)]
  unfold loss
  refine sum_congr rfl fun a _ => congrArg (_ * ·) ?_
  refine sum_congr rfl fun c _ => congrArg (_ * ·) ?_
  by_cases h : pass b i j k l a.val c.val <;> simp [piece, h]

theorem swap (b : Block m L) (i j k l : Fin T) (x y : ℕ) (h : pass b i j k l x y) :
    pass b i j l k y x :=
  ⟨h.2.1,h.1,fun hl hk he => h.2.2 hk hl (forbidden_swap he)⟩

theorem comm {A : Type} [Fintype A] (p : Chip T A)
    (hs : ∀ i j a b, p.ok i j a b → p.ok j i b a) (i j : Fin T) :
    (∀ s, p.mass i j s = p.mass j i s) ∧ p.loss i j = p.loss j i := by
  have eq (a b : A) : p.ok i j a b ↔ p.ok j i b a := ⟨hs _ _ _ _,hs _ _ _ _⟩
  constructor
  · intro s
    unfold mass
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    simp only [eq, add_comm (p.v i a)]
    ring
  · unfold loss
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    simp only [eq]
    ring

theorem key_cases {i j k l : Fin T} (hij : i < j) (h : key k l = key i j) :
    (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by
  have hij' : i.val < j.val := hij
  rcases le_total k.val l.val with hkl|hlk
  · simp [key, min_eq_left hij'.le, max_eq_right hij'.le, min_eq_left hkl,
      max_eq_right hkl] at h
    exact Or.inl ⟨Fin.ext h.1,Fin.ext h.2⟩
  · simp [key, min_eq_left hij'.le, max_eq_right hij'.le, min_eq_right hlk,
      max_eq_left hlk] at h
    exact Or.inr ⟨Fin.ext h.2,Fin.ext h.1⟩

end Erdos840.Chip.Single
end

end PartSingleCore

section PartChipGrowth

open Filter
open scoped Topology
namespace Erdos840.Chip

theorem choose_length {ε : ℝ} (hε : 0 < ε) : ∃ L : ℕ, 10 ≤ ε * (2:ℝ)^L := by
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (10 / ε) (show (1:ℝ) < 2 by norm_num)
  exact ⟨L, by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hL |>.le⟩

theorem choose_base {ε : ℝ} (hε : 0 < ε) (L : ℕ) :
    ∃ A : ℕ, ∀ m : ℕ, A < m →
      ((m:ℝ) * (m+1))^L ≤ (1+ε)*(m:ℝ)^L*(m:ℝ)^L ∧
      (1-ε)*(m:ℝ)^L*(m:ℝ)^L ≤ ((m:ℝ)*(m-1))^L := by
  have h0 : Tendsto (fun m : ℕ => 1 / (m:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hp : Tendsto (fun m : ℕ => (1 + 1 / (m:ℝ))^L) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add h0).pow L
  have hn : Tendsto (fun m : ℕ => (1 - 1 / (m:ℝ))^L) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub h0).pow L
  obtain ⟨A, hA⟩ := eventually_atTop.1
    ((hp.eventually (gt_mem_nhds (show 1 < 1 + ε by linarith))).and
      (hn.eventually (lt_mem_nhds (show 1 - ε < 1 by linarith))))
  refine ⟨A, fun m hm => ?_⟩
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (Nat.zero_le A).trans_lt hm
  obtain ⟨hu, hl⟩ := hA m hm.le
  have hplus : (m:ℝ) + 1 = (1 + 1 / (m:ℝ)) * (m:ℝ) := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ hm'.ne']
  have hminus : (m:ℝ) - 1 = (1 - 1 / (m:ℝ)) * (m:ℝ) := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hm'.ne']
  constructor
  · rw [hplus, mul_pow, mul_pow, mul_comm ((m:ℝ)^L)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu.le
      (pow_nonneg hm'.le L)) (pow_nonneg hm'.le L)
  · rw [hminus, mul_pow, mul_pow, mul_comm ((m:ℝ)^L)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl.le
      (pow_nonneg hm'.le L)) (pow_nonneg hm'.le L)

end Erdos840.Chip

end PartChipGrowth

section PartSingleChip

open Finset
open scoped Classical Pointwise
noncomputable section

namespace Erdos840.Chip
open Blocks
variable {T m L : ℕ} {ε : ℝ}

namespace Single

theorem mass_target (b : Block m L) (hm : 0 < m) {i j : Fin T} (hij : i < j)
    (hu : (J m L : ℝ) ≤ (1+ε) * b.S.card * b.S.card) (s : ℕ) :
    (piece b i j).mass i j s ≤ (1+ε) / J m L := by
  rw [mass_count]
  simp only [source, eq_self, true_or, or_true, ite_true]
  have hc : ((b.S ×ˢ b.S).filter fun z =>
      pass b i j i j z.1 z.2 ∧ (value b j i z.1 + value b j j z.2) % J m L = s).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro x hx y hy
    obtain ⟨hxS,hxG,hxs⟩ := mem_filter.mp hx
    obtain ⟨hyS,hyG,hys⟩ := mem_filter.mp hy
    have eq : ((value b j i x.1 + value b j j x.2 : ℕ) : ZMod (J m L)) =
        ((value b j i y.1 + value b j j y.2 : ℕ) : ZMod (J m L)) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (hxs.trans hys.symm)
    have hx2 := (mem_product.mp hxS).2
    have hy2 := (mem_product.mp hyS).2
    simp [value,hij.ne,hx2,hy2,Nat.cast_sub (b.le _ hx2),Nat.cast_sub (b.le _ hy2)] at eq
    refine b.inj (hxG.1 rfl rfl) (hyG.1 rfl rfl) ?_
    change (x.1 : ZMod (J m L)) - x.2 = y.1 - (y.2 : ZMod (J m L))
    rw [show (x.1 : ZMod (J m L)) - x.2 =
      x.1 + (b.C - (x.2 : ZMod (J m L))) - b.C by ring, eq]
    ring
  have hs : 0 < (b.S.card : ℝ) := by rw [b.card]; positivity
  have hJ : 0 < (J m L : ℝ) := by exact_mod_cast positive hm L
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans ?_
  rw [Nat.cast_one, div_le_div_iff₀ (by positivity) hJ, one_mul, ← mul_assoc]
  exact hu

theorem loss_target (b : Block m L) (hm : 0 < m) {i j : Fin T} (hij : i < j)
    (hg : (1-ε) * b.S.card * b.S.card ≤ b.G.card) :
    (piece b i j).loss i j ≤ ε := by
  rw [loss_count]
  simp only [source, eq_self, true_or, or_true, ite_true]
  have he : ((b.S ×ˢ b.S).filter fun z => ¬ pass b i j i j z.1 z.2) =
      (b.S ×ˢ b.S) \ b.G := by
    ext ⟨x,y⟩
    simp [pass,outside,hij.ne,hij.ne']
  have hs : 0 < (b.S.card : ℝ) := by rw [b.card]; positivity
  rw [he, card_sdiff_of_subset b.good, Nat.cast_sub (card_le_card b.good),
    card_product, Nat.cast_mul, div_le_iff₀ (by positivity)]
  linarith only [hg]

theorem mass_out (b : Block m L) (hm : 0 < m) {i j k : Fin T} (hk : outside i j k)
    (l : Fin T) (s : ℕ) :
    (piece b i j).mass k l s ≤ 1 / (J m L : ℝ) := by
  rw [mass_count, source_out b hk, card_range]
  have hp : 0 < ((source b i j l).card : ℝ) := by exact_mod_cast source_pos b hm i j l
  have hJ : 0 < (J m L : ℝ) := by exact_mod_cast positive hm L
  have hu := uniform_card (J m L) (source b i j l) (value b j l) s
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_trans (card_le_card ?_) hu))
    (by positivity)).trans ?_
  rotate_left
  · field_simp; exact le_rfl
  · intro z hz
    obtain ⟨hz',-,he⟩ := mem_filter.mp hz
    rw [value_out b hk] at he
    exact mem_filter.mpr ⟨hz',he⟩

theorem loss_out (b : Block m L) (hm : 0 < m) {i j k : Fin T} (hk : outside i j k)
    (l : Fin T) (hε : 0 < ε) (hh : 10 * ((b.S+b.S).card : ℝ) ≤ ε * (J m L : ℝ)) :
    (piece b i j).loss k l ≤ ε := by
  rw [loss_count, source_out b hk]
  by_cases hl : outside i j l
  · rw [source_out b hl, card_range]
    have hf := forbidden_card (J m L) b.C b.S (positive hm L)
    have hJ : 0 < (J m L : ℝ) := by exact_mod_cast positive hm L
    refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_trans (card_le_card ?_) hf))
      (by positivity)).trans ?_
    rotate_left
    · rw [div_le_iff₀ (by positivity), Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [mul_le_mul_of_nonneg_left hh hJ.le]
    · intro z hz
      obtain ⟨hz',he⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨hz',?_⟩
      by_contra hn
      exact he ⟨fun h => (hk.1 h).elim, fun _ h => (hk.2 h).elim, fun _ _ => hn⟩
  · have hpass (x y : ℕ) : pass b i j k l x y :=
      ⟨fun h => (hk.1 h).elim, fun _ h => (hk.2 h).elim, fun _ h => (hl h).elim⟩
    simp [hpass,hε.le]

theorem avoid_direct (b : Block m L) {i j k l : Fin T} (hij : i < j)
    (hk : outside i j k) (hl : outside i j l) (a x c y : Fin (J m L))
    (hx : 0 < (piece b i j).ρ i x) (hy : 0 < (piece b i j).ρ j y)
    (hc : (piece b i j).close k i l j a x c y) :
    ¬ (piece b i j).ok k l a c := by
  have hx' : x.val ∈ b.S := by
    simpa [source] using weight_pos (S := source b i j i) (x := x.val) hx
  have hy' : y.val ∈ b.S := by
    simpa [source] using weight_pos (S := source b i j j) (x := y.val) hy
  intro hp
  apply hp.2.2 hk hl
  apply forbidden_of_close hx' hy' (b.le _ hy')
  simpa [close,piece,value,hk.2,hl.2,hij.ne,hy'] using hc

theorem close_flip {A : Type} (p : Chip T A) {k i l j : Fin T} {a x c y : A}
    (hc : p.close k i l j a x c y) : p.close l j k i c y a x := by
  obtain ⟨z,hz,hz',hd⟩ := hc
  refine ⟨-z,by omega,by omega,?_⟩
  convert dvd_neg.mpr hd using 1
  ring

theorem avoid (b : Block m L) {i j : Fin T} (hij : i < j)
    (k u l w : Fin T) (h : distinct k u l w) (hkey : key u w ∈ ({key i j} : Finset _))
    (a x c y : Fin (J m L)) (hx : 0 < (piece b i j).ρ u x)
    (hy : 0 < (piece b i j).ρ w y) (hc : (piece b i j).close k u l w a x c y) :
    ¬ (piece b i j).ok k l a c := by
  obtain ⟨hku, -, hkw, hul, -, hlw⟩ := h
  rcases key_cases hij (mem_singleton.mp hkey) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact avoid_direct b hij ⟨hku,hkw⟩ ⟨hul.symm,hlw⟩ a x c y hx hy hc
  · intro hp
    exact avoid_direct b hij ⟨hlw,hul.symm⟩ ⟨hkw,hku⟩ c y a x hy hx (close_flip _ hc)
      (swap b _ _ _ _ _ _ hp)

theorem other_key {i j k l : Fin T} (hkl : k ≠ l) (hn : key k l ≠ key i j) :
    outside i j k ∨ outside i j l := by
  by_cases hk : outside i j k
  · exact Or.inl hk
  by_cases hl : outside i j l
  · exact Or.inr hl
  simp only [outside, not_and_or, not_not] at hk hl
  exfalso
  rcases hk with rfl|rfl <;> rcases hl with rfl|rfl
  · exact hkl rfl
  · exact hn rfl
  · apply hn
    simp [key,min_comm,max_comm]
  · exact hkl rfl

theorem valid (b : Block m L) (hm : 0 < m) {i j : Fin T} (hij : i < j)
    (hε : 0 < ε) (hu : (J m L : ℝ) ≤ (1+ε) * b.S.card * b.S.card)
    (hg : (1-ε) * b.S.card * b.S.card ≤ b.G.card)
    (hh : 10 * ((b.S+b.S).card : ℝ) ≤ ε * (J m L : ℝ)) :
    (piece b i j).Valid {key i j} (1+ε) ε := by
  have hs : ∀ k l x y, (piece b i j).ok k l x y → (piece b i j).ok l k y x :=
    fun k l x y => swap b i j k l x.val y.val
  have he := comm (piece b i j) hs
  refine ⟨positive hm _, small b j, ?_, total b hm i j, hs, ?_, ?_, avoid b hij⟩
  · intro k a
    change 0 ≤ weight (source b i j k) a.val
    unfold weight
    split <;> positivity
  · intro k l hkl s
    simp only [mem_singleton]
    split
    · next h =>
      rcases key_cases hij h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact mass_target b hm hij hu s
      · rw [(he _ _).1 s]
        exact mass_target b hm hij hu s
    · next h =>
      rcases other_key hkl h with hk|hl
      · exact mass_out b hm hk l s
      · rw [(he _ _).1 s]
        exact mass_out b hm hl k s
  · intro k l hkl
    by_cases h : key k l = key i j
    · rcases key_cases hij h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact loss_target b hm hij hg
      · rw [(he _ _).2]
        exact loss_target b hm hij hg
    · rcases other_key hkl h with hk|hl
      · exact loss_out b hm hk l hε hh
      · rw [(he _ _).2]
        exact loss_out b hm hl k hε hh

end Single

open Single

theorem single (hε : 0 < ε) (i j : Fin T) (hij : i < j) :
    ∃ (A : Type) (inst : Fintype A) (p : Chip T A),
      @Valid T A p inst {key i j} (1+ε) ε := by
  obtain ⟨L,hL⟩ := choose_length hε
  obtain ⟨A,hA⟩ := choose_base hε L
  obtain ⟨m,hm,⟨b⟩⟩ := exists_block A L
  have hm0 : 0 < m := (Nat.zero_le _).trans_lt hm
  obtain ⟨hu,hg⟩ := hA m hm
  refine ⟨Fin (Single.J m L), inferInstance, piece b i j, valid b hm0 hij hε ?_ ?_ ?_⟩
  · rw [b.card]
    unfold Single.J
    push_cast
    exact hu
  · rw [b.card,Nat.cast_pow]
    refine hg.trans ?_
    have h : (((m * (m-1))^L : ℕ) : ℝ) ≤ b.G.card := by exact_mod_cast b.good_card
    rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_sub hm0,Nat.cast_one] at h
    exact h
  · have h : (2:ℝ)^L * ((b.S+b.S).card : ℝ) ≤ (Single.J m L : ℝ) := by
      exact_mod_cast b.sum_card
    calc
      _ ≤ ε * 2^L * ((b.S+b.S).card : ℝ) := mul_le_mul_of_nonneg_right hL (by positivity)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h hε.le

end Erdos840.Chip
end

end PartSingleChip

section PartChipProd

open Finset
open scoped Classical
noncomputable section
namespace Erdos840.Chip

variable {T : ℕ} {A B : Type}

def prod (p : Chip T A) (q : Chip T B) : Chip T (A × B) where
  J := p.J * q.J
  v i a := p.v i a.1 + p.J * q.v i a.2
  ρ i a := p.ρ i a.1 * q.ρ i a.2
  ok i j a b := p.ok i j a.1 b.1 ∧ q.ok i j a.2 b.2

theorem split_target {L : ℕ} (hL : 0 < L) (H s a : ℕ) :
    ∃ t : ℕ, ∀ y : ℕ, (a + L * y) % (L * H) = s → a % L = s % L ∧ y % H = t := by
  by_cases h : ∃ z : ℕ, (a + L * z) % (L * H) = s
  · obtain ⟨z,hz⟩ := h
    refine ⟨z % H, fun y hy => ⟨?_, ?_⟩⟩
    · rw [← hy, Nat.mod_mod_of_dvd _ (dvd_mul_right L H), Nat.add_mul_mod_self_left]
    · have h' : a + L * y ≡ a + L * z [MOD L * H] := hy.trans hz.symm
      exact Nat.ModEq.mul_left_cancel' hL.ne' (Nat.ModEq.add_left_cancel' a h')
  · exact ⟨0, fun y hy => (h ⟨y,hy⟩).elim⟩

variable [Fintype A] [Fintype B] {p : Chip T A} {q : Chip T B}
variable {S U : Finset (ℕ × ℕ)} {F β γ : ℝ}

def pairAvg (p : Chip T A) (i j : Fin T) (f : A → A → ℝ) : ℝ :=
  ∑ a, p.ρ i a * ∑ b, p.ρ j b * f a b

theorem pairAvg_prod (p : Chip T A) (q : Chip T B) (i j : Fin T)
    (f : A × B → A × B → ℝ) :
    (p.prod q).pairAvg i j f =
    p.pairAvg i j (fun a b => q.pairAvg i j fun x y => f (a,x) (b,y)) := by
  simp only [pairAvg, prod, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

theorem pairAvg_mono (hp : p.Valid S F β) {i j : Fin T} {f g : A → A → ℝ}
    (h : ∀ a b, f a b ≤ g a b) : p.pairAvg i j f ≤ p.pairAvg i j g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h a b) (hp.nonneg j b))
    (hp.nonneg i a)

theorem pairAvg_const (hp : p.Valid S F β) (i j : Fin T) (x : ℝ) :
    p.pairAvg i j (fun _ _ => x) = x := by
  simp only [pairAvg, ← sum_mul, hp.total, one_mul]

theorem pairAvg_add (p : Chip T A) (i j : Fin T) (f g : A → A → ℝ) :
    p.pairAvg i j (fun a b => f a b + g a b) = p.pairAvg i j f + p.pairAvg i j g := by
  simp only [pairAvg, mul_add, sum_add_distrib]

theorem pairAvg_mul (p : Chip T A) (i j : Fin T) (f : A → A → ℝ) (r : ℝ) :
    p.pairAvg i j (fun a b => f a b * r) = p.pairAvg i j f * r := by
  simp only [pairAvg, sum_mul, mul_assoc]

theorem prod_loss (hp : p.Valid S F β) (hq : q.Valid U F γ) (i j : Fin T) :
    (p.prod q).loss i j ≤ p.loss i j + q.loss i j := by
  let f (a b : A) := if p.ok i j a b then (0:ℝ) else 1
  let g (x y : B) := if q.ok i j x y then (0:ℝ) else 1
  let h (a b : A × B) := if (p.prod q).ok i j a b then (0:ℝ) else 1
  change (p.prod q).pairAvg i j h ≤ p.pairAvg i j f + q.pairAvg i j g
  rw [pairAvg_prod]
  calc
    _ ≤ p.pairAvg i j (fun a b => q.pairAvg i j (fun x y => f a b + g x y)) := by
      refine pairAvg_mono hp fun a b => pairAvg_mono hq fun x y => ?_
      by_cases e : p.ok i j a b <;> by_cases d : q.ok i j x y <;>
        norm_num [h, f, g, prod, e, d]
    _ = _ := by simp only [pairAvg_add, pairAvg_const hq, pairAvg_const hp]

def hit (p : Chip T A) (i j : Fin T) (s : ℕ) (a b : A) : ℝ :=
  if p.ok i j a b ∧ (p.v i a + p.v j b) % p.J = s then 1 else 0

omit [Fintype B] in
theorem prod_hit {i j : Fin T} (s : ℕ) (a b : A) (hp : p.Valid S F β) (q : Chip T B) :
    ∃ t, ∀ x y, (p.prod q).hit i j s (a,x) (b,y) ≤
      p.hit i j (s % p.J) a b * q.hit i j t x y := by
  obtain ⟨t,ht⟩ := split_target hp.pos q.J s (p.v i a + p.v j b)
  refine ⟨t, fun x y => ?_⟩
  unfold hit
  split
  · next h =>
      obtain ⟨⟨ha,hx⟩,hs⟩ := h
      have hs' : (p.v i a + p.v j b + p.J * (q.v i x + q.v j y)) % (p.J * q.J) = s := by
        simpa only [prod, mul_add, add_add_add_comm (p.v i a) (p.J * q.v i x)] using hs
      obtain ⟨hl,hu⟩ := ht _ hs'
      simp [ha, hx, hl, hu]
  · positivity

theorem prod_mass (hp : p.Valid S F β) (hq : q.Valid U F γ) {i j : Fin T}
    (hij : i ≠ j) (s : ℕ) :
    (p.prod q).mass i j s ≤ p.mass i j (s % p.J) *
      ((if key i j ∈ U then F else 1) / q.J) := by
  let r := (if key i j ∈ U then F else 1) / (q.J : ℝ)
  change (p.prod q).pairAvg i j ((p.prod q).hit i j s) ≤
    p.pairAvg i j (p.hit i j (s % p.J)) * r
  rw [pairAvg_prod, ← pairAvg_mul]
  refine pairAvg_mono hp fun a b => ?_
  obtain ⟨t,ht⟩ := prod_hit (i := i) (j := j) s a b hp q
  calc
    _ ≤ q.pairAvg i j (fun x y => q.hit i j t x y * p.hit i j (s % p.J) a b) := by
      refine pairAvg_mono hq fun x y => ?_
      rw [mul_comm]
      exact ht x y
    _ ≤ _ := by
      rw [pairAvg_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hq.bound _ _ hij t) (by unfold hit; positivity)

theorem prod_bound (hp : p.Valid S F β) (hq : q.Valid U F γ) (hd : Disjoint S U)
    {i j : Fin T} (hij : i ≠ j) (s : ℕ) :
    (p.prod q).mass i j s ≤ (if key i j ∈ S ∪ U then F else 1) / (p.prod q).J := by
  have hr : 0 ≤ (if key i j ∈ U then F else 1) / (q.J : ℝ) := by
    refine le_trans ?_ (hq.bound i j hij 0)
    exact sum_nonneg fun a _ => mul_nonneg (hq.nonneg i a)
      (sum_nonneg fun b _ => mul_nonneg (hq.nonneg j b) (by positivity))
  refine (prod_mass hp hq hij s).trans
    ((mul_le_mul_of_nonneg_right (hp.bound _ _ hij _) hr).trans_eq ?_)
  rw [div_mul_div_comm, show (p.prod q).J = p.J * q.J from rfl, Nat.cast_mul]
  by_cases hs : key i j ∈ S
  · have hu := disjoint_left.mp hd hs
    simp [hs, hu]
  · simp [hs]

theorem split_close {L a b c d : ℕ} (hL : 0 < L)
    (ha : a < L) (hb : b < L) (hc : c < L) (hd : d < L)
    {H x z : ℤ} (hz : -2 ≤ z) (hz' : z ≤ 2)
    (h : (L : ℤ) * H ∣ (a : ℤ) + b - c - d + L * x - z) :
    ((L : ℤ) ∣ (a : ℤ) + b - c - d - z) ∧
    ∃ u : ℤ, -2 ≤ u ∧ u ≤ 2 ∧ H ∣ x - u := by
  obtain ⟨t,ht⟩ := h
  let u := x - H * t
  have hu : (L : ℤ) * u = z - a - b + c + d := by
    unfold u
    linarith only [ht]
  have hpos : (0:ℤ) < L := by exact_mod_cast hL
  refine ⟨⟨-u, by rw [mul_neg, hu]; ring⟩, u, ?_, ?_, ⟨t, by unfold u; ring⟩⟩
  · apply (mul_le_mul_iff_right₀ hpos).mp
    rw [hu]
    omega
  · apply (mul_le_mul_iff_right₀ hpos).mp
    rw [hu]
    omega

omit [Fintype B] in
theorem prod_close (hp : p.Valid S F β) {i j k l : Fin T} {a b c d : A × B}
    (h : (p.prod q).close i j k l a b c d) :
    p.close i j k l a.1 b.1 c.1 d.1 ∧ q.close i j k l a.2 b.2 c.2 d.2 := by
  obtain ⟨z,hz,hz',ht⟩ := h
  have hh := split_close hp.pos (hp.small i a.1) (hp.small j b.1)
    (hp.small k c.1) (hp.small l d.1) (H := q.J)
    (x := (q.v i a.2 : ℤ) + q.v j b.2 - q.v k c.2 - q.v l d.2) hz hz'
  have hsplit := hh (by
    simp only [prod, Nat.cast_mul, Nat.cast_add] at ht
    convert ht using 1
    ring)
  exact ⟨⟨z,hz,hz',hsplit.1⟩, hsplit.2⟩

theorem prod_valid (hp : p.Valid S F β) (hq : q.Valid U F γ) (hd : Disjoint S U) :
    (p.prod q).Valid (S ∪ U) F (β + γ) := by
  refine ⟨Nat.mul_pos hp.pos hq.pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i a
    have h := Nat.mul_le_mul_left p.J (hq.small i a.2)
    rw [Nat.mul_succ] at h
    simp only [prod]
    have := hp.small i a.1
    omega
  · intro i a
    exact mul_nonneg (hp.nonneg i _) (hq.nonneg i _)
  · intro i
    simp only [prod, Fintype.sum_prod_type, ← mul_sum, hq.total, mul_one, hp.total]
  · intro i j a b h
    exact ⟨hp.symm _ _ _ _ h.1, hq.symm _ _ _ _ h.2⟩
  · exact fun i j hij s => prod_bound hp hq hd hij s
  · exact fun i j hij => (prod_loss hp hq i j).trans (add_le_add (hp.bad i j hij) (hq.bad i j hij))
  · intro i j k l hijkl hkey a b c d hb hd' hclose hok
    have hpos (r : Fin T) (v : A × B) (hv : 0 < (p.prod q).ρ r v) :
        0 < p.ρ r v.1 ∧ 0 < q.ρ r v.2 := by
      rcases (mul_pos_iff.mp hv) with h | h
      · exact h
      · exact ((hp.nonneg r v.1).not_gt h.1).elim
    have h1 := hpos _ _ hb
    have h2 := hpos _ _ hd'
    obtain ⟨hl,hu⟩ := prod_close hp hclose
    rcases mem_union.mp hkey with hs | hu'
    · exact hp.avoid i j k l hijkl hs _ _ _ _ h1.1 h2.1 hl hok.1
    · exact hq.avoid i j k l hijkl hu' _ _ _ _ h1.2 h2.2 hu hok.2

end Erdos840.Chip
end

end PartChipProd

section PartChipBuild

open Finset
noncomputable section
namespace Erdos840.Chip

variable {T : ℕ} {A : Type} {S U : Finset (ℕ × ℕ)} {F G β γ : ℝ}

theorem Valid.weaken [Fintype A] {p : Chip T A} (h : p.Valid S F β)
    (hF : F ≤ G) (hβ : β ≤ γ) : p.Valid S G γ where
  pos := h.pos
  small := h.small
  nonneg := h.nonneg
  total := h.total
  symm := h.symm
  bound i j hij s := by
    apply (h.bound i j hij s).trans
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    split <;> first | exact hF | exact le_rfl
  bad i j hij := (h.bad i j hij).trans hβ
  avoid := h.avoid

def trivialChip (T : ℕ) : Chip T Unit where
  J := 1
  v _ _ := 0
  ρ _ _ := 1
  ok _ _ _ _ := True

theorem trivial_valid (T : ℕ) (F : ℝ) : (trivialChip T).Valid ∅ F 0 where
  pos := by simp [trivialChip]
  small := by simp [trivialChip]
  nonneg := by simp [trivialChip]
  total := by simp [trivialChip]
  symm := by simp [trivialChip]
  bound := by
    intro i j hij s
    simp [trivialChip, mass]
    split <;> norm_num
  bad := by simp [trivialChip, loss]
  avoid := by simp

def CanBuild (T : ℕ) (S : Finset (ℕ × ℕ)) (F β : ℝ) : Prop :=
  ∃ (A : Type) (inst : Fintype A) (p : Chip T A), @Valid T A p inst S F β

theorem CanBuild.join (h : CanBuild T S F β) (k : CanBuild T U F γ) (hd : Disjoint S U) :
    CanBuild T (S ∪ U) F (β + γ) := by
  obtain ⟨A, ia, p, hp⟩ := h
  obtain ⟨B, ib, q, hq⟩ := k
  exact ⟨A × B, inferInstance, p.prod q, prod_valid hp hq hd⟩

theorem key_repr {e : ℕ × ℕ} (he : e ∈ allKeys T) :
    ∃ i j : Fin T, i < j ∧ key i j = e := by
  obtain ⟨⟨hi, hj⟩, hij⟩ :
      (e.1 < T ∧ e.2 < T) ∧ e.1 < e.2 := by
    simpa [allKeys] using he
  refine ⟨⟨e.1, hi⟩, ⟨e.2, hj⟩, hij, ?_⟩
  simp [key, min_eq_left hij.le, max_eq_right hij.le]

theorem build_finite
    (single : ∀ i j : Fin T, i < j → CanBuild T {key i j} F β)
    (hs : S ⊆ allKeys T) : CanBuild T S F ((S.card : ℝ) * β) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [card_empty, Nat.cast_zero, zero_mul]
    exact ⟨Unit, inferInstance, trivialChip T, trivial_valid T F⟩
  | @insert e s he ih =>
    have hsub : s ⊆ allKeys T := fun _ h => hs (mem_insert_of_mem h)
    obtain ⟨i, j, hij, hkey⟩ := key_repr (hs (mem_insert_self e s))
    have h := single i j hij
    rw [hkey] at h
    rw [card_insert_of_notMem he, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      ← Finset.union_singleton]
    exact (ih hsub).join h (disjoint_singleton_right.mpr he)

theorem available_of_singletons {ε : ℝ} (hε : 0 < ε)
    (single : ∀ {δ : ℝ}, 0 < δ → ∀ i j : Fin T, i < j →
      ∃ (A : Type) (inst : Fintype A) (p : Chip T A), @Valid T A p inst {key i j} (1+δ) δ) :
    Available T ε := by
  let n := ((allKeys T).card : ℝ)
  let δ := ε / (n+1)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hδ : 0 < δ := by unfold δ; positivity
  have heq : (n+1) * δ = ε := by
    unfold δ
    field_simp
  have hF : 1 + δ ≤ 1 + ε := by nlinarith [mul_nonneg hn hδ.le]
  have hβ : n * δ ≤ ε := by linarith
  obtain ⟨A, inst, p, hp⟩ :=
    build_finite (T := T) (F := 1 + δ) (β := δ) (single hδ) (Subset.refl (allKeys T))
  exact ⟨A, inst, p, hp.weaken hF hβ⟩

end Erdos840.Chip
end

end PartChipBuild
