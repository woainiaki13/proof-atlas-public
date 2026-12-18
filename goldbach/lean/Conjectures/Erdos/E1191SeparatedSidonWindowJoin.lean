import Mathlib.Data.Int.Basic
import Mathlib.Data.Set.Image
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Algebra.Order.Group.Defs

theorem Conjectures.Erdos.E1191SeparatedSidonWindowJoin : (by
  classical
  exact ∀ (n : ℕ) (B : Set ℤ) (center offset : Fin n → ℤ)
    (chosen : Set (Fin n)) (bmin bmax cmin cmax width period : ℤ),
    let sidon := fun (S : Set ℤ) =>
      ∀ a b c d : ℤ, a ∈ S → b ∈ S → c ∈ S → d ∈ S →
        a < b → c < d → b - a = d - c → a = c ∧ b = d
    0 ≤ width → 4 * width < period →
    (∀ b ∈ B, bmin ≤ b ∧ b ≤ bmax ∧ period ∣ b - bmin) →
    (∀ i, cmin ≤ center i ∧ center i ≤ cmax ∧ period ∣ center i - cmin) →
    (∀ i, -width ≤ offset i ∧ offset i ≤ width) →
    StrictMono center → sidon B → sidon (Set.range center) →
    max (bmax - bmin) (cmax - cmin + 2 * width) < cmin - width - bmax →
    (sidon (B ∪ (fun i => center i + offset i) '' chosen) ↔
      (∀ i ∈ chosen, ∀ j ∈ chosen, i < j →
        (∃ a ∈ B, ∃ b ∈ B, a < b ∧ center j - center i = b - a) →
        offset i ≠ offset j))) := by
  intro n B center offset chosen bmin bmax cmin cmax width period sidon
    hw hp hb hc ho hm hs hsc hsep
  let f := fun i => center i + offset i
  let T := f '' chosen
  have sep := max_lt_iff.mp hsep
  have hcd (i j : Fin n) : period ∣ center j - center i := by
    have h := Int.dvd_sub (hc j).2.2 (hc i).2.2
    rwa [show center j - cmin - (center i - cmin) = center j - center i by omega] at h
  have hfm : StrictMono f := by
    intro i j hij
    have lt := hm hij
    have h := Int.le_of_dvd (show 0 < center j - center i by omega) (hcd i j)
    have := ho i
    have := ho j
    unfold f
    omega
  have bounds (t : ℤ) (ht : t ∈ T) : cmin - width ≤ t ∧ t ≤ cmax + width := by
    obtain ⟨i, _, rfl⟩ := ht
    have := hc i
    have := ho i
    unfold f
    omega
  have zero {x : ℤ} (hx : period ∣ x) (hl : -period < x) (hu : x < period) : x = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hx (by omega)
  have htSid : sidon T := by
    rintro _ _ _ _ ⟨i, _, rfl⟩ ⟨j, _, rfl⟩ ⟨k, _, rfl⟩ ⟨l, _, rfl⟩ hij hkl h
    have oi := ho i
    have oj := ho j
    have ok := ho k
    have ol := ho l
    have eq : center j - center i = center l - center k := by
      unfold f at h
      have h0 := zero (Int.dvd_sub (hcd i j) (hcd k l)) (by omega) (by omega)
      omega
    obtain ⟨a, b⟩ := hsc _ _ _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ ⟨k,rfl⟩ ⟨l,rfl⟩
      (hm (hfm.lt_iff_lt.mp hij)) (hm (hfm.lt_iff_lt.mp hkl)) eq
    exact ⟨congrArg f (hm.injective a), congrArg f (hm.injective b)⟩
  constructor
  · intro h i hi j hj hij hpair he
    obtain ⟨a, ha, b, hbb, hab, hd⟩ := hpair
    have hdiff : f j - f i = b - a := by unfold f; omega
    have hbad := (h _ _ _ _ (.inr ⟨i,hi,rfl⟩) (.inr ⟨j,hj,rfl⟩)
      (.inl ha) (.inl hbb) (hfm hij) hab hdiff).1
    change f i = a at hbad
    have := hb a ha
    have := bounds (f i) ⟨i,hi,rfl⟩
    omega
  · intro hn
    have avoid {a b c d : ℤ} (ha : a ∈ B) (hbb : b ∈ B) (hc' : c ∈ T)
        (hd : d ∈ T) (hab : a < b) (hcd' : c < d) (eq : b-a = d-c) : False := by
      obtain ⟨i, hi, rfl⟩ := hc'
      obtain ⟨j, hj, rfl⟩ := hd
      have hdiv := Int.dvd_sub (hb b hbb).2.2 (hb a ha).2.2
      rw [show b - bmin - (a - bmin) = b - a by omega] at hdiv
      have := ho i
      have := ho j
      unfold f at eq
      have he := zero (Int.dvd_sub hdiv (hcd i j)) (by omega) (by omega)
      exact hn i hi j hj (hfm.lt_iff_lt.mp hcd') ⟨a,ha,b,hbb,hab,by omega⟩ (by omega)
    have cls (a b : ℤ) (ha : a ∈ B ∪ T) (hbb : b ∈ B ∪ T) (h : a < b) :
        (a ∈ B ∧ b ∈ B ∧ b-a ≤ bmax-bmin) ∨
        (a ∈ B ∧ b ∈ T ∧ cmin-width-bmax ≤ b-a) ∨
        (a ∈ T ∧ b ∈ T ∧ b-a ≤ cmax-cmin+2*width) := by
      rcases ha with ha|ha <;> rcases hbb with hbb|hbb
      · exact .inl ⟨ha,hbb,by have := hb a ha; have := hb b hbb; omega⟩
      · exact .inr (.inl ⟨ha,hbb,by have := hb a ha; have := bounds b hbb; omega⟩)
      · have := hb b hbb
        have := bounds a ha
        omega
      · exact .inr (.inr ⟨ha,hbb,by have := bounds a ha; have := bounds b hbb; omega⟩)
    intro a b c d ha hbb hc' hd hab hcd' eq
    rcases cls a b ha hbb hab with ⟨u,v,_⟩|⟨u,v,_⟩|⟨u,v,_⟩ <;>
      rcases cls c d hc' hd hcd' with ⟨s,t,_⟩|⟨s,t,_⟩|⟨s,t,_⟩
    · exact hs _ _ _ _ u v s t hab hcd' eq
    · omega
    · exact (avoid u v s t hab hcd' eq).elim
    · omega
    · rcases lt_trichotomy a c with h | h | h
      · exact (avoid u s v t h (by omega) (by omega)).elim
      · omega
      · exact (avoid s u t v h (by omega) (by omega)).elim
    · omega
    · exact (avoid s t u v hcd' hab eq.symm).elim
    · omega
    · exact htSid _ _ _ _ u v s t hab hcd' eq
