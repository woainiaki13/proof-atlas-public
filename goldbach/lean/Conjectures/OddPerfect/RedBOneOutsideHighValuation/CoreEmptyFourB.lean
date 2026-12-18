import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELGrid0
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELGrid3
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreEmptyFourA
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreVFirst
import Mathlib.Tactic.NormNum.Prime

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Empty.SmallReturn
open PairBudget

set_option maxHeartbeats 7000000 in
lemma four_10 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 2 1)
    (hr : q^(min α β) ∣ a+b+1) (hc : α ≤ β) (hb : b ∣ row a) (pb : b.Prime) :
    b^2*(min ((q^i)) ((q^α)^3)) ≤ 2^7*(max (b^4*L) (a*b^2*T)) := by
  let e := min (i) (α*3)
  have hqe : q^e = min ((q^i)) ((q^α)^3) := by simp only [e,d.pow_min,pow_mul]
  rw [← hqe]
  refine finish_b d.pq pb (d.hqa.trans d.hab) (P:=6*b*L+b*T+7*b^2*L+2*b^2*T+6*b^3*L+2*b^4*L+8*a*b*L+a*b*T+13*a*b^2*L+2*a*b^2*T+6*a*b^3*L+8*a^2*b*L+a^2*b*T+7*a^2*b^2*L+2*a^3*b*L)
    (Q:=2*L+4*a*L+6*a^2*L+4*a^3*L+2*a^4*L) ?_ ?_ ?_ ?_
  · let W := (a:ℤ)+b+1
    let S := (b:ℤ)^2+b+1
    have hw : (q:ℤ)^α ∣ W := by
      rw [min_eq_left hc] at hr
      unfold W
      exact_mod_cast hr
    have hs : (q:ℤ)^β ∣ S := by
      have h := d.hB
      unfold row at h
      unfold S
      exact_mod_cast h
    have he : (L:ℤ)=(a:ℤ)^2*(b:ℤ)^1*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^2*(b:ℤ)^1*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hw hs 0 0 1 i e
        (-2*(b:ℤ)+S-S*(b:ℤ)+S^2-3*W-3*W*(b:ℤ)-W*S-6*W*S*(b:ℤ)-5*W^2-W^2*(b:ℤ)+11*W^2*S-4*W^3-10*W^3*(b:ℤ)+2*W^4) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 0 3 0 i e
        (-(T:ℤ)*(b:ℤ)+8*W*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 1 2 0 i e
        (-8*(T:ℤ)-(T:ℤ)*(b:ℤ)-11*W*(T:ℤ)-24*W*(T:ℤ)*(b:ℤ)+38*W^2*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 2 1 0 i e
        (11*(T:ℤ)+20*(T:ℤ)*(b:ℤ)-51*W*(T:ℤ)-3*W*(T:ℤ)*(b:ℤ)-9*W^2*(T:ℤ)-33*W^2*(T:ℤ)*(b:ℤ)+14*W^3*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 3 0 0 i e
        (13*(T:ℤ)-2*(T:ℤ)*(b:ℤ)+9*W*(T:ℤ)+26*W*(T:ℤ)*(b:ℤ)-14*W^2*(T:ℤ)-6*W^2*(T:ℤ)*(b:ℤ)-2*W^3*(T:ℤ)*(b:ℤ)) (by unfold e;omega))))) using 1
    unfold S W
    ring
  · have hB : (b:ℤ) ∣ (a:ℤ)^2+a+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 2 0 (-2*(L:ℤ))) (dvd_add (Interpolation.extra hB 2 1 (6*(L:ℤ)+(T:ℤ)+2*(a:ℤ)*(L:ℤ))) (dvd_mul_right ((b:ℤ)^2) (7*(L:ℤ)+2*(T:ℤ)+13*(a:ℤ)*(L:ℤ)+2*(a:ℤ)*(T:ℤ)+7*(a:ℤ)^2*(L:ℤ)+6*(b:ℤ)*(L:ℤ)+6*(b:ℤ)*(a:ℤ)*(L:ℤ)+2*(b:ℤ)^2*(L:ℤ)))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      6*b*L+b*T+7*b^2*L+2*b^2*T+6*b^3*L+2*b^4*L+8*a*b*L+a*b*T+13*a*b^2*L+2*a*b^2*T+6*a*b^3*L+8*a^2*b*L+a^2*b*T+7*a^2*b^2*L+2*a^3*b*L ≠
      2*L+4*a*L+6*a^2*L+4*a^3*L+2*a^4*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^4*L) (a*b^2*T)
    change (6*b*L+b*T+7*b^2*L+2*b^2*T+6*b^3*L+2*b^4*L+8*a*b*L+a*b*T+13*a*b^2*L+2*a*b^2*T+6*a*b^3*L+8*a^2*b*L+a^2*b*T+7*a^2*b^2*L+2*a^3*b*L)+(2*L+4*a*L+6*a^2*L+4*a^3*L+2*a^4*L) ≤ _*M
    have r0 : b^4*L ≤ M := (le_max_left _ _)
    have r1 : a*b^2*T ≤ M := (le_max_right _ _)
    have r2 : L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r3 : b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 1 1 1 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : b^2*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 2 1 1 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : b^3*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 3 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : a*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : a*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : a*b*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 1 1 1 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : a*b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 2 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : a*b^3*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 3 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r14 : a^2*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r15 : a^2*b*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 1 1 1 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r16 : a^2*b^2*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 2 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r17 : a^3*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 0 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r18 : a^3*b*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 1 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r19 : a^4*L ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 4 0 0 0 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,Nat.zero_le M]

set_option maxHeartbeats 7000000 in
lemma four_11 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 2 1)
    (hr : q^(min α β) ∣ a+b+1) (hc : α ≤ β) (hb : b ∣ row a) (pb : b.Prime) :
    b^3*(min ((q^i)) (min ((q^α)*(q^β)^3) ((q^α)^5))) ≤ 2^15*(max (b^5*T) (max (a^2*b^4*L) (a^4*b^2*T))) := by
  let e := min (i) (min (α+β*3) (α*5))
  have hqe : q^e = min ((q^i)) (min ((q^α)*(q^β)^3) ((q^α)^5)) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine finish_b d.pq pb (d.hqa.trans d.hab) (P:=39*L+21*b^5*T+117*a*L+166*a*b^4*T+234*a^2*L+273*a^3*L+234*a^4*L+51*a^4*b^2*T+117*a^5*L+13*a^5*b*T+39*a^6*L)
    (Q:=30*T+429*b*L+130*b*T+630*b^2*L+303*b^2*T+653*b^3*L+345*b^3*T+333*b^4*L+77*b^4*T+90*a*T+966*a*b*L+247*a*b*T+1851*a*b^2*L+564*a*b^2*T+1192*a*b^3*L+345*a*b^3*T+354*a*b^4*L+180*a^2*T+1503*a^2*b*L+364*a^2*b*T+2355*a^2*b^2*L+513*a^2*b^2*T+1435*a^2*b^3*L+345*a^2*b^3*T+333*a^2*b^4*L+210*a^3*T+1182*a^3*b*L+221*a^3*b*T+1725*a^3*b^2*L+210*a^3*b^2*T+616*a^3*b^3*L+180*a^4*T+645*a^4*b*L+104*a^4*b*T+504*a^4*b^2*L+90*a^5*T+108*a^5*b*L+30*a^6*T) ?_ ?_ ?_ ?_
  · let W := (a:ℤ)+b+1
    let S := (b:ℤ)^2+b+1
    have hw : (q:ℤ)^α ∣ W := by
      rw [min_eq_left hc] at hr
      unfold W
      exact_mod_cast hr
    have hs : (q:ℤ)^β ∣ S := by
      have h := d.hB
      unfold row at h
      unfold S
      exact_mod_cast h
    have he : (L:ℤ)=(a:ℤ)^2*(b:ℤ)^1*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^2*(b:ℤ)^1*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hw hs 0 0 1 i e
        (98+243*(b:ℤ)-285*S-80*S*(b:ℤ)+74*S^2-44*S^2*(b:ℤ)+74*S^3+296*W+175*W*(b:ℤ)-105*W*S+72*W*S*(b:ℤ)-74*W*S^2-60*W*S^2*(b:ℤ)-68*W^2+18*W^2*(b:ℤ)-10*W^2*S+232*W^2*S*(b:ℤ)-156*W^2*S^2+274*W^3+159*W^3*(b:ℤ)-W^3*S+460*W^3*S*(b:ℤ)+387*W^4+141*W^4*(b:ℤ)-621*W^4*S+117*W^5+342*W^5*(b:ℤ)-39*W^6) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 0 4 0 i e
        (-30*(T:ℤ)-74*(T:ℤ)*(b:ℤ)+208*W*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 1 3 0 i e
        (-118*(T:ℤ)-14*(T:ℤ)*(b:ℤ)-180*W*(T:ℤ)-38*W*(T:ℤ)*(b:ℤ)-712*W^2*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 3 2 0 i e
        (922*(T:ℤ)+479*(T:ℤ)*(b:ℤ)+246*W*(T:ℤ)+1697*W*(T:ℤ)*(b:ℤ)-2044*W^2*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 4 1 0 i e
        (-426*(T:ℤ)-1368*(T:ℤ)*(b:ℤ)+2884*W*(T:ℤ)+626*W*(T:ℤ)*(b:ℤ)+132*W^2*(T:ℤ)+1344*W^2*(T:ℤ)*(b:ℤ)-420*W^3*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 5 0 0 i e
        (-750*(T:ℤ)-87*(T:ℤ)*(b:ℤ)-162*W*(T:ℤ)-969*W*(T:ℤ)*(b:ℤ)+420*W^2*(T:ℤ)+225*W^2*(T:ℤ)*(b:ℤ)+39*W^3*(T:ℤ)*(b:ℤ)) (by unfold e;omega)))))) using 1
    unfold S W
    ring
  · have hB : (b:ℤ) ∣ (a:ℤ)^2+a+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 3 0 (39*(L:ℤ)-30*(T:ℤ))) (dvd_add (Interpolation.extra hB 3 1 (-429*(L:ℤ)-130*(T:ℤ)-108*(a:ℤ)*(L:ℤ)+13*(a:ℤ)*(T:ℤ))) (dvd_add (Interpolation.extra hB 3 2 (-630*(L:ℤ)-303*(T:ℤ)-1221*(a:ℤ)*(L:ℤ)-261*(a:ℤ)*(T:ℤ)-504*(a:ℤ)^2*(L:ℤ)+51*(a:ℤ)^2*(T:ℤ))) (dvd_mul_right ((b:ℤ)^3) (-653*(L:ℤ)-345*(T:ℤ)-1192*(a:ℤ)*(L:ℤ)-345*(a:ℤ)*(T:ℤ)-1435*(a:ℤ)^2*(L:ℤ)-345*(a:ℤ)^2*(T:ℤ)-616*(a:ℤ)^3*(L:ℤ)-333*(b:ℤ)*(L:ℤ)-77*(b:ℤ)*(T:ℤ)-354*(b:ℤ)*(a:ℤ)*(L:ℤ)+166*(b:ℤ)*(a:ℤ)*(T:ℤ)-333*(b:ℤ)*(a:ℤ)^2*(L:ℤ)+21*(b:ℤ)^2*(T:ℤ))))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      39*L+21*b^5*T+117*a*L+166*a*b^4*T+234*a^2*L+273*a^3*L+234*a^4*L+51*a^4*b^2*T+117*a^5*L+13*a^5*b*T+39*a^6*L ≠
      30*T+429*b*L+130*b*T+630*b^2*L+303*b^2*T+653*b^3*L+345*b^3*T+333*b^4*L+77*b^4*T+90*a*T+966*a*b*L+247*a*b*T+1851*a*b^2*L+564*a*b^2*T+1192*a*b^3*L+345*a*b^3*T+354*a*b^4*L+180*a^2*T+1503*a^2*b*L+364*a^2*b*T+2355*a^2*b^2*L+513*a^2*b^2*T+1435*a^2*b^3*L+345*a^2*b^3*T+333*a^2*b^4*L+210*a^3*T+1182*a^3*b*L+221*a^3*b*T+1725*a^3*b^2*L+210*a^3*b^2*T+616*a^3*b^3*L+180*a^4*T+645*a^4*b*L+104*a^4*b*T+504*a^4*b^2*L+90*a^5*T+108*a^5*b*L+30*a^6*T by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^5*T) (max (a^2*b^4*L) (a^4*b^2*T))
    change (39*L+21*b^5*T+117*a*L+166*a*b^4*T+234*a^2*L+273*a^3*L+234*a^4*L+51*a^4*b^2*T+117*a^5*L+13*a^5*b*T+39*a^6*L)+(30*T+429*b*L+130*b*T+630*b^2*L+303*b^2*T+653*b^3*L+345*b^3*T+333*b^4*L+77*b^4*T+90*a*T+966*a*b*L+247*a*b*T+1851*a*b^2*L+564*a*b^2*T+1192*a*b^3*L+345*a*b^3*T+354*a*b^4*L+180*a^2*T+1503*a^2*b*L+364*a^2*b*T+2355*a^2*b^2*L+513*a^2*b^2*T+1435*a^2*b^3*L+345*a^2*b^3*T+333*a^2*b^4*L+210*a^3*T+1182*a^3*b*L+221*a^3*b*T+1725*a^3*b^2*L+210*a^3*b^2*T+616*a^3*b^3*L+180*a^4*T+645*a^4*b*L+104*a^4*b*T+504*a^4*b^2*L+90*a^5*T+108*a^5*b*L+30*a^6*T) ≤ _*M
    have r0 : b^5*T ≤ M := (le_max_left _ _)
    have r1 : a^2*b^4*L ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a^4*b^2*T ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 0 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 1 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 2 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 3 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : b^3*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 3 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : b^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 4 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : b^4*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 4 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r14 : a*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r15 : a*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 1 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r16 : a*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r17 : a*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 2 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r18 : a*b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 2 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r19 : a*b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 3 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r20 : a*b^3*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 3 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r21 : a*b^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 4 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r22 : a*b^4*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 4 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r23 : a^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 0 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r24 : a^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r25 : a^2*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 1 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r26 : a^2*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r27 : a^2*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 2 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r28 : a^2*b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 2 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r29 : a^2*b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 3 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r30 : a^2*b^3*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 3 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r31 : a^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 0 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r32 : a^3*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 0 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r33 : a^3*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 1 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r34 : a^3*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 1 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r35 : a^3*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 2 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r36 : a^3*b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 2 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r37 : a^3*b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 3 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r38 : a^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 0 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r39 : a^4*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 4 0 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r40 : a^4*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 1 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r41 : a^4*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 4 1 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r42 : a^4*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 2 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r43 : a^5*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 5 0 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r44 : a^5*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 5 0 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r45 : a^5*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 5 1 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r46 : a^5*b*T ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 5 1 1 4 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r47 : a^6*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 6 0 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r48 : a^6*T ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 6 0 1 4 2 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,Nat.zero_le M]

set_option maxHeartbeats 7000000 in
lemma four_12 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 2 1)
    (hr : q^(min α β) ∣ a+b+1) (hc : α ≤ β) (hb : b ∣ row a) (pb : b.Prime) :
    b^3*(min ((q^α)*(q^i)) (min ((q^α)^3*(q^β)^2) ((q^α)^6))) ≤ 2^15*(max (b^5*T) (max (a^2*b^4*T) (a^2*b^5*L))) := by
  let e := min (α+i) (min (α*3+β*2) (α*6))
  have hqe : q^e = min ((q^α)*(q^i)) (min ((q^α)^3*(q^β)^2) ((q^α)^6)) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine finish_b d.pq pb (d.hqa.trans d.hab) (P:=7*L+137*b*L+7*b*T+342*b^2*L+105*b^2*T+540*b^3*L+214*b^3*T+465*b^4*L+167*b^4*T+129*b^5*L+51*b^5*T+22*a*L+489*a*b*L+49*a*b*T+1265*a*b^2*L+339*a*b^2*T+1585*a*b^3*L+453*a*b^3*T+828*a*b^4*L+167*a*b^4*T+129*a*b^5*L+45*a^2*L+906*a^2*b*L+91*a^2*b*T+2163*a^2*b^2*L+444*a^2*b^2*T+2074*a^2*b^3*L+453*a^2*b^3*T+879*a^2*b^4*L+116*a^2*b^4*T+129*a^2*b^5*L+55*a^3*L+1049*a^3*b*L+119*a^3*b*T+2100*a^3*b^2*L+339*a^3*b^2*T+1585*a^3*b^3*L+239*a^3*b^3*T+414*a^3*b^4*L+49*a^4*L+762*a^4*b*L+77*a^4*b*T+1177*a^4*b^2*L+105*a^4*b^2*T+489*a^4*b^3*L+27*a^5*L+345*a^5*b*L+35*a^5*b*T+279*a^5*b^2*L+10*a^6*L+65*a^6*b*L+a^7*L)
    (Q:=11*T+33*a*T+66*a^2*T+77*a^3*T+66*a^4*T+33*a^5*T+11*a^6*T) ?_ ?_ ?_ ?_
  · let W := (a:ℤ)+b+1
    let S := (b:ℤ)^2+b+1
    have hw : (q:ℤ)^α ∣ W := by
      rw [min_eq_left hc] at hr
      unfold W
      exact_mod_cast hr
    have hs : (q:ℤ)^β ∣ S := by
      have h := d.hB
      unfold row at h
      unfold S
      exact_mod_cast h
    have he : (L:ℤ)=(a:ℤ)^2*(b:ℤ)^1*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^2*(b:ℤ)^1*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hw hs 0 1 1 i e
        (-6-31*(b:ℤ)+22*S*(b:ℤ)+11*S^2*(b:ℤ)+182*W-8*W*(b:ℤ)-18*W*S+7*W*S*(b:ℤ)-40*W*S^2+25*W^2-10*W^2*(b:ℤ)+33*W^2*S+15*W^2*S*(b:ℤ)-40*W^3-25*W^3*(b:ℤ)+17*W^3*S-18*W^4-34*W^4*(b:ℤ)+90*W^5) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 0 5 0 i e
        (-11*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 1 0 1 i e
        (-107-70*(b:ℤ)-91*W-60*W*(b:ℤ)+59*W^2-4*W^2*(b:ℤ)-11*W^3-20*W^3*(b:ℤ)-78*W^4-27*W^4*(b:ℤ)-3*W^5-58*W^5*(b:ℤ)-W^6) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 1 4 0 i e
        (33*(T:ℤ)+62*(T:ℤ)*(b:ℤ)-106*W*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 2 3 0 i e
        (40*(T:ℤ)-8*(T:ℤ)*(b:ℤ)+67*W*(T:ℤ)+53*W*(T:ℤ)*(b:ℤ)+53*W^2*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 3 2 0 i e
        (10*(T:ℤ)+32*(T:ℤ)*(b:ℤ)-119*W*(T:ℤ)-50*W*(T:ℤ)*(b:ℤ)-74*W^2*(T:ℤ)-175*W^2*(T:ℤ)*(b:ℤ)+272*W^3*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 5 1 0 i e
        (107*(T:ℤ)+211*(T:ℤ)*(b:ℤ)-463*W*(T:ℤ)-67*W*(T:ℤ)*(b:ℤ)+22*W^2*(T:ℤ)-205*W^2*(T:ℤ)*(b:ℤ)+56*W^3*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 6 0 0 i e
        (180*(T:ℤ)+42*(T:ℤ)*(b:ℤ)-22*W*(T:ℤ)+166*W*(T:ℤ)*(b:ℤ)-56*W^2*(T:ℤ)-55*W^2*(T:ℤ)*(b:ℤ)+W^3*(T:ℤ)*(b:ℤ)) (by unfold e;omega)))))))) using 1
    unfold S W
    ring
  · have hB : (b:ℤ) ∣ (a:ℤ)^2+a+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 3 0 (7*(L:ℤ)-11*(T:ℤ)+(a:ℤ)*(L:ℤ))) (dvd_add (Interpolation.extra hB 3 1 (137*(L:ℤ)+7*(T:ℤ)+215*(a:ℤ)*(L:ℤ)+35*(a:ℤ)*(T:ℤ)+65*(a:ℤ)^2*(L:ℤ))) (dvd_add (Interpolation.extra hB 3 2 (342*(L:ℤ)+105*(T:ℤ)+923*(a:ℤ)*(L:ℤ)+234*(a:ℤ)*(T:ℤ)+898*(a:ℤ)^2*(L:ℤ)+105*(a:ℤ)^2*(T:ℤ)+279*(a:ℤ)^3*(L:ℤ))) (dvd_mul_right ((b:ℤ)^3) (540*(L:ℤ)+214*(T:ℤ)+1585*(a:ℤ)*(L:ℤ)+453*(a:ℤ)*(T:ℤ)+2074*(a:ℤ)^2*(L:ℤ)+453*(a:ℤ)^2*(T:ℤ)+1585*(a:ℤ)^3*(L:ℤ)+239*(a:ℤ)^3*(T:ℤ)+489*(a:ℤ)^4*(L:ℤ)+465*(b:ℤ)*(L:ℤ)+167*(b:ℤ)*(T:ℤ)+828*(b:ℤ)*(a:ℤ)*(L:ℤ)+167*(b:ℤ)*(a:ℤ)*(T:ℤ)+879*(b:ℤ)*(a:ℤ)^2*(L:ℤ)+116*(b:ℤ)*(a:ℤ)^2*(T:ℤ)+414*(b:ℤ)*(a:ℤ)^3*(L:ℤ)+129*(b:ℤ)^2*(L:ℤ)+51*(b:ℤ)^2*(T:ℤ)+129*(b:ℤ)^2*(a:ℤ)*(L:ℤ)+129*(b:ℤ)^2*(a:ℤ)^2*(L:ℤ))))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      7*L+137*b*L+7*b*T+342*b^2*L+105*b^2*T+540*b^3*L+214*b^3*T+465*b^4*L+167*b^4*T+129*b^5*L+51*b^5*T+22*a*L+489*a*b*L+49*a*b*T+1265*a*b^2*L+339*a*b^2*T+1585*a*b^3*L+453*a*b^3*T+828*a*b^4*L+167*a*b^4*T+129*a*b^5*L+45*a^2*L+906*a^2*b*L+91*a^2*b*T+2163*a^2*b^2*L+444*a^2*b^2*T+2074*a^2*b^3*L+453*a^2*b^3*T+879*a^2*b^4*L+116*a^2*b^4*T+129*a^2*b^5*L+55*a^3*L+1049*a^3*b*L+119*a^3*b*T+2100*a^3*b^2*L+339*a^3*b^2*T+1585*a^3*b^3*L+239*a^3*b^3*T+414*a^3*b^4*L+49*a^4*L+762*a^4*b*L+77*a^4*b*T+1177*a^4*b^2*L+105*a^4*b^2*T+489*a^4*b^3*L+27*a^5*L+345*a^5*b*L+35*a^5*b*T+279*a^5*b^2*L+10*a^6*L+65*a^6*b*L+a^7*L ≠
      11*T+33*a*T+66*a^2*T+77*a^3*T+66*a^4*T+33*a^5*T+11*a^6*T by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^5*T) (max (a^2*b^4*T) (a^2*b^5*L))
    change (7*L+137*b*L+7*b*T+342*b^2*L+105*b^2*T+540*b^3*L+214*b^3*T+465*b^4*L+167*b^4*T+129*b^5*L+51*b^5*T+22*a*L+489*a*b*L+49*a*b*T+1265*a*b^2*L+339*a*b^2*T+1585*a*b^3*L+453*a*b^3*T+828*a*b^4*L+167*a*b^4*T+129*a*b^5*L+45*a^2*L+906*a^2*b*L+91*a^2*b*T+2163*a^2*b^2*L+444*a^2*b^2*T+2074*a^2*b^3*L+453*a^2*b^3*T+879*a^2*b^4*L+116*a^2*b^4*T+129*a^2*b^5*L+55*a^3*L+1049*a^3*b*L+119*a^3*b*T+2100*a^3*b^2*L+339*a^3*b^2*T+1585*a^3*b^3*L+239*a^3*b^3*T+414*a^3*b^4*L+49*a^4*L+762*a^4*b*L+77*a^4*b*T+1177*a^4*b^2*L+105*a^4*b^2*T+489*a^4*b^3*L+27*a^5*L+345*a^5*b*L+35*a^5*b*T+279*a^5*b^2*L+10*a^6*L+65*a^6*b*L+a^7*L)+(11*T+33*a*T+66*a^2*T+77*a^3*T+66*a^4*T+33*a^5*T+11*a^6*T) ≤ _*M
    have r0 : b^5*T ≤ M := (le_max_left _ _)
    have r1 : a^2*b^4*T ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a^2*b^5*L ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 0 0 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 0 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 0 1 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : b^2*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 0 2 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : b^3*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 0 3 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : b^3*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 3 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : b^4*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 0 4 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : b^4*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 4 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : b^5*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 0 5 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r14 : a*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 1 0 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r15 : a*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 0 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r16 : a*b*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 1 1 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r17 : a*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r18 : a*b^2*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 1 2 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r19 : a*b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 2 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r20 : a*b^3*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 1 3 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r21 : a*b^3*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 3 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r22 : a*b^4*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 1 4 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r23 : a*b^4*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 4 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r24 : a*b^5*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 1 5 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r25 : a^2*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 2 0 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r26 : a^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 0 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r27 : a^2*b*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 2 1 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r28 : a^2*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r29 : a^2*b^2*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 2 2 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r30 : a^2*b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 2 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r31 : a^2*b^3*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 2 3 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r32 : a^2*b^3*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 3 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r33 : a^2*b^4*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 2 4 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r34 : a^3*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 3 0 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r35 : a^3*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 0 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r36 : a^3*b*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 3 1 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r37 : a^3*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 1 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r38 : a^3*b^2*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 3 2 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r39 : a^3*b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 2 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r40 : a^3*b^3*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 3 3 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r41 : a^3*b^3*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 3 1 2 4 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r42 : a^3*b^4*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 3 4 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r43 : a^4*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 4 0 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r44 : a^4*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 4 0 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r45 : a^4*b*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 4 1 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r46 : a^4*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 4 1 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r47 : a^4*b^2*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 4 2 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r48 : a^4*b^2*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 2 1 2 4 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r49 : a^4*b^3*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 4 3 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r50 : a^5*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 5 0 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r51 : a^5*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 5 0 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r52 : a^5*b*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 5 1 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r53 : a^5*b*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 5 1 1 2 4 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r54 : a^5*b^2*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 5 2 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r55 : a^6*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 6 0 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r56 : a^6*T ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 6 0 1 2 4 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r57 : a^6*b*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 6 1 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r58 : a^7*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 7 0 0 2 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,Nat.zero_le M]

set_option maxHeartbeats 7000000 in
lemma four_13 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 2 1)
    (hr : q^(min α β) ∣ a+b+1) (hc : α ≤ β) (hb : b ∣ row a) (pb : b.Prime) :
    b^3*(min ((q^i)) (min ((q^β)^4) (min ((q^α)^3*(q^β)^2) ((q^α)^6)))) ≤ 2^23*(max (b^5*T) (b^7*L)) := by
  let e := min (i) (min (β*4) (min (α*3+β*2) (α*6)))
  have hqe : q^e = min ((q^i)) (min ((q^β)^4) (min ((q^α)^3*(q^β)^2) ((q^α)^6))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine finish_b d.pq pb (d.hqa.trans d.hab) (P:=5814*L+20104*a*L+42870*a^2*L+56670*a^3*L+53518*a^4*L+33414*a^5*L+13800*a^6*L+2662*a^7*L)
    (Q:=20301*b*L+3669*b*T+107526*b^2*L+7128*b^2*T+199356*b^3*L+9978*b^3*T+245346*b^4*L+7048*b^4*T+218277*b^5*L+606*b^5*T+103338*b^6*L+20529*b^7*L+54078*a*b*L+7338*a*b*T+328263*a*b^2*L+12987*a*b^2*T+583885*a*b^3*L+31200*a*b^3*T+663882*a*b^4*L+19791*a*b^4*T+407727*a*b^5*L+98685*a*b^6*L+88029*a^2*b*L+11007*a^2*b*T+490497*a^2*b^2*L+12987*a^2*b^2*T+784773*a^2*b^3*L+26547*a^2*b^3*T+636570*a^2*b^4*L+199665*a^2*b^5*L+81378*a^3*b*L+7338*a^3*b*T+424008*a^3*b^2*L+5859*a^3*b^2*T+499791*a^3*b^3*L+209694*a^3*b^4*L+47775*a^4*b*L+3669*a^4*b*T+203271*a^4*b^2*L+126826*a^4*b^3*L+13824*a^5*b*L+41037*a^5*b^2*L+174*a^6*b*L) ?_ ?_ ?_ ?_
  · let W := (a:ℤ)+b+1
    let S := (b:ℤ)^2+b+1
    have hw : (q:ℤ)^α ∣ W := by
      rw [min_eq_left hc] at hr
      unfold W
      exact_mod_cast hr
    have hs : (q:ℤ)^β ∣ S := by
      have h := d.hB
      unfold row at h
      unfold S
      exact_mod_cast h
    have he : (L:ℤ)=(a:ℤ)^2*(b:ℤ)^1*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^2*(b:ℤ)^1*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hw hs 0 0 1 i e
        (1789+3826*(b:ℤ)-5095*S+286*S*(b:ℤ)+77*S^2+363*S^2*(b:ℤ)+77*S^3+440*S^3*(b:ℤ)-12664*W+1062*W*(b:ℤ)+6332*W*S-12818*W*S*(b:ℤ)+6486*W*S^2-6486*W*S^2*(b:ℤ)+6640*W*S^3-6330*W^2+9264*W^2*(b:ℤ)-8487*W^2*S-11601*W^2*S*(b:ℤ)+3891*W^2*S^2-20319*W^2*S^2*(b:ℤ)+6281*W^3+11186*W^3*(b:ℤ)-16299*W^3*S-957*W^3*S*(b:ℤ)+16110*W^3*S^2+10447*W^4+7149*W^4*(b:ℤ)-10725*W^4*S+17421*W^4*S*(b:ℤ)+9393*W^5-315*W^5*(b:ℤ)-15909*W^5*S+4834*W^6+18808*W^6*(b:ℤ)-2662*W^7) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 0 4 0 i e
        (440*(T:ℤ)-77*(T:ℤ)*(b:ℤ)-440*S*(T:ℤ)-5760*W*(T:ℤ)*(b:ℤ)+33159*W^2*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 2 3 0 i e
        (-33159*(T:ℤ)-16500*(T:ℤ)*(b:ℤ)-885*W*(T:ℤ)-63388*W*(T:ℤ)*(b:ℤ)+35118*W^2*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 3 2 0 i e
        (885*(T:ℤ)+36873*(T:ℤ)*(b:ℤ)-35118*W*(T:ℤ)-15399*W*(T:ℤ)*(b:ℤ)-4269*W^2*(T:ℤ)+34641*W^2*(T:ℤ)*(b:ℤ)-68047*W^3*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 5 1 0 i e
        (4269*(T:ℤ)-30504*(T:ℤ)*(b:ℤ)+93658*W*(T:ℤ)+22682*W*(T:ℤ)*(b:ℤ)+12645*W^2*(T:ℤ)+56187*W^2*(T:ℤ)*(b:ℤ)-24132*W^3*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 6 0 0 i e
        (-25611*(T:ℤ)+2166*(T:ℤ)*(b:ℤ)-12645*W*(T:ℤ)-49986*W*(T:ℤ)*(b:ℤ)+24132*W^2*(T:ℤ)+13974*W^2*(T:ℤ)*(b:ℤ)+2662*W^3*(T:ℤ)*(b:ℤ)) (by unfold e;omega)))))) using 1
    unfold S W
    ring
  · have hB : (b:ℤ) ∣ (a:ℤ)^2+a+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 3 0 (5814*(L:ℤ)+2662*(a:ℤ)*(L:ℤ))) (dvd_add (Interpolation.extra hB 3 1 (-20301*(L:ℤ)-3669*(T:ℤ)-13476*(a:ℤ)*(L:ℤ)-174*(a:ℤ)^2*(L:ℤ))) (dvd_add (Interpolation.extra hB 3 2 (-107526*(L:ℤ)-7128*(T:ℤ)-220737*(a:ℤ)*(L:ℤ)-5859*(a:ℤ)*(T:ℤ)-162234*(a:ℤ)^2*(L:ℤ)-41037*(a:ℤ)^3*(L:ℤ))) (dvd_mul_right ((b:ℤ)^3) (-199356*(L:ℤ)-9978*(T:ℤ)-583885*(a:ℤ)*(L:ℤ)-31200*(a:ℤ)*(T:ℤ)-784773*(a:ℤ)^2*(L:ℤ)-26547*(a:ℤ)^2*(T:ℤ)-499791*(a:ℤ)^3*(L:ℤ)-126826*(a:ℤ)^4*(L:ℤ)-245346*(b:ℤ)*(L:ℤ)-7048*(b:ℤ)*(T:ℤ)-663882*(b:ℤ)*(a:ℤ)*(L:ℤ)-19791*(b:ℤ)*(a:ℤ)*(T:ℤ)-636570*(b:ℤ)*(a:ℤ)^2*(L:ℤ)-209694*(b:ℤ)*(a:ℤ)^3*(L:ℤ)-218277*(b:ℤ)^2*(L:ℤ)-606*(b:ℤ)^2*(T:ℤ)-407727*(b:ℤ)^2*(a:ℤ)*(L:ℤ)-199665*(b:ℤ)^2*(a:ℤ)^2*(L:ℤ)-103338*(b:ℤ)^3*(L:ℤ)-98685*(b:ℤ)^3*(a:ℤ)*(L:ℤ)-20529*(b:ℤ)^4*(L:ℤ))))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      5814*L+20104*a*L+42870*a^2*L+56670*a^3*L+53518*a^4*L+33414*a^5*L+13800*a^6*L+2662*a^7*L ≠
      20301*b*L+3669*b*T+107526*b^2*L+7128*b^2*T+199356*b^3*L+9978*b^3*T+245346*b^4*L+7048*b^4*T+218277*b^5*L+606*b^5*T+103338*b^6*L+20529*b^7*L+54078*a*b*L+7338*a*b*T+328263*a*b^2*L+12987*a*b^2*T+583885*a*b^3*L+31200*a*b^3*T+663882*a*b^4*L+19791*a*b^4*T+407727*a*b^5*L+98685*a*b^6*L+88029*a^2*b*L+11007*a^2*b*T+490497*a^2*b^2*L+12987*a^2*b^2*T+784773*a^2*b^3*L+26547*a^2*b^3*T+636570*a^2*b^4*L+199665*a^2*b^5*L+81378*a^3*b*L+7338*a^3*b*T+424008*a^3*b^2*L+5859*a^3*b^2*T+499791*a^3*b^3*L+209694*a^3*b^4*L+47775*a^4*b*L+3669*a^4*b*T+203271*a^4*b^2*L+126826*a^4*b^3*L+13824*a^5*b*L+41037*a^5*b^2*L+174*a^6*b*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^5*T) (b^7*L)
    change (5814*L+20104*a*L+42870*a^2*L+56670*a^3*L+53518*a^4*L+33414*a^5*L+13800*a^6*L+2662*a^7*L)+(20301*b*L+3669*b*T+107526*b^2*L+7128*b^2*T+199356*b^3*L+9978*b^3*T+245346*b^4*L+7048*b^4*T+218277*b^5*L+606*b^5*T+103338*b^6*L+20529*b^7*L+54078*a*b*L+7338*a*b*T+328263*a*b^2*L+12987*a*b^2*T+583885*a*b^3*L+31200*a*b^3*T+663882*a*b^4*L+19791*a*b^4*T+407727*a*b^5*L+98685*a*b^6*L+88029*a^2*b*L+11007*a^2*b*T+490497*a^2*b^2*L+12987*a^2*b^2*T+784773*a^2*b^3*L+26547*a^2*b^3*T+636570*a^2*b^4*L+199665*a^2*b^5*L+81378*a^3*b*L+7338*a^3*b*T+424008*a^3*b^2*L+5859*a^3*b^2*T+499791*a^3*b^3*L+209694*a^3*b^4*L+47775*a^4*b*L+3669*a^4*b*T+203271*a^4*b^2*L+126826*a^4*b^3*L+13824*a^5*b*L+41037*a^5*b^2*L+174*a^6*b*L) ≤ _*M
    have r0 : b^5*T ≤ M := (le_max_left _ _)
    have r1 : b^7*L ≤ M := (le_max_right _ _)
    have r2 : L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 0 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r3 : b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 1 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 2 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 3 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : b^3*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 3 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : b^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 4 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : b^4*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 4 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : b^5*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 5 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : b^6*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 6 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r14 : a*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 1 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r15 : a*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r16 : a*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 2 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r17 : a*b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 2 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r18 : a*b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 3 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r19 : a*b^3*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 3 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r20 : a*b^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 4 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r21 : a*b^4*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 4 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r22 : a*b^5*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 5 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r23 : a*b^6*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 6 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r24 : a^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 0 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r25 : a^2*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 1 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r26 : a^2*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r27 : a^2*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 2 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r28 : a^2*b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 2 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r29 : a^2*b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 3 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r30 : a^2*b^3*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 3 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r31 : a^2*b^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 4 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r32 : a^2*b^5*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 5 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r33 : a^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 0 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r34 : a^3*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 1 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r35 : a^3*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 1 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r36 : a^3*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 2 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r37 : a^3*b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 2 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r38 : a^3*b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 3 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r39 : a^3*b^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 4 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r40 : a^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 0 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r41 : a^4*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 1 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r42 : a^4*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 4 1 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r43 : a^4*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 2 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r44 : a^4*b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 3 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r45 : a^5*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 5 0 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r46 : a^5*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 5 1 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r47 : a^5*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 5 2 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r48 : a^6*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 6 0 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r49 : a^6*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 6 1 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r50 : a^7*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 7 0 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,Nat.zero_le M]

set_option maxHeartbeats 7000000 in
lemma four_14 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 2 1)
    (hr : q^(min α β) ∣ a+b+1) (hc : α ≤ β) (hb : b ∣ row a) (pb : b.Prime) :
    b^3*(min ((q^i)) (min ((q^β)^2) (min ((q^α)^2*(q^β)) ((q^α)^4)))) ≤ 2^9*(max (b^3*T) (max (b^5*L) (a^4*b^2*L))) := by
  let e := min (i) (min (β*2) (min (α*2+β) (α*4)))
  have hqe : q^e = min ((q^i)) (min ((q^β)^2) (min ((q^α)^2*(q^β)) ((q^α)^4))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine finish_b d.pq pb (d.hqa.trans d.hab) (P:=7*b*L+14*a*b*L+4*a*b^2*L+21*a^2*b*L+9*a^2*b^2*L+14*a^3*b*L+10*a^3*b^2*L+7*a^4*b*L+5*a^4*b^2*L)
    (Q:=6*L+b^2*L+18*b^3*L+3*b^3*T+15*b^4*L+6*b^5*L+18*a*L+24*a*b^3*L+12*a*b^4*L+36*a^2*L+12*a^2*b^3*L+42*a^3*L+36*a^4*L+18*a^5*L+6*a^6*L) ?_ ?_ ?_ ?_
  · let W := (a:ℤ)+b+1
    let S := (b:ℤ)^2+b+1
    have hw : (q:ℤ)^α ∣ W := by
      rw [min_eq_left hc] at hr
      unfold W
      exact_mod_cast hr
    have hs : (q:ℤ)^β ∣ S := by
      have h := d.hB
      unfold row at h
      unfold S
      exact_mod_cast h
    have he : (L:ℤ)=(a:ℤ)^2*(b:ℤ)^1*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^2*(b:ℤ)^1*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hw hs 0 0 1 i e
        (-3*(b:ℤ)+3*S+2*S^2+4*S^2*(b:ℤ)+S^3-6*W-6*W*(b:ℤ)-12*W*S*(b:ℤ)-12*W*S^2-16*W*S^2*(b:ℤ)-9*W^2-15*W^2*S+60*W^2*S^2+12*W^3*(b:ℤ)-42*W^3*S-100*W^3*S*(b:ℤ)-49*W^4-2*W^4*(b:ℤ)+85*W^4*S-18*W^5-36*W^5*(b:ℤ)+6*W^6) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 0 2 0 i e
        (-2*(T:ℤ)-(T:ℤ)*(b:ℤ)+7*S*(T:ℤ)-S*(T:ℤ)*(b:ℤ)-5*S^2*(T:ℤ)-S^2*(T:ℤ)*(b:ℤ)-12*W*(T:ℤ)-20*W*(T:ℤ)*(b:ℤ)-6*W*S*(T:ℤ)+20*W*S*(T:ℤ)*(b:ℤ)+18*W*S^2*(T:ℤ)+103*W^2*(T:ℤ)+85*W^2*(T:ℤ)*(b:ℤ)-88*W^2*S*(T:ℤ)-93*W^2*S*(T:ℤ)*(b:ℤ)-324*W^3*(T:ℤ)+38*W^3*(T:ℤ)*(b:ℤ)+236*W^3*S*(T:ℤ)-167*W^4*(T:ℤ)-345*W^4*(T:ℤ)*(b:ℤ)+306*W^5*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 2 1 0 i e
        (-15*(T:ℤ)+3*(T:ℤ)*(b:ℤ)+88*W*(T:ℤ)-54*W*(T:ℤ)*(b:ℤ)+214*W^2*(T:ℤ)+373*W^2*(T:ℤ)*(b:ℤ)-434*W^3*(T:ℤ)-44*W^3*(T:ℤ)*(b:ℤ)-40*W^4*(T:ℤ)-163*W^4*(T:ℤ)*(b:ℤ)+48*W^5*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 4 0 0 i e
        (-47*(T:ℤ)-64*(T:ℤ)*(b:ℤ)+128*W*(T:ℤ)-2*W*(T:ℤ)*(b:ℤ)+40*W^2*(T:ℤ)+125*W^2*(T:ℤ)*(b:ℤ)-48*W^3*(T:ℤ)-18*W^3*(T:ℤ)*(b:ℤ)-6*W^4*(T:ℤ)*(b:ℤ)) (by unfold e;omega)))) using 1
    unfold S W
    ring
  · have hB : (b:ℤ) ∣ (a:ℤ)^2+a+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 3 0 (-6*(L:ℤ))) (dvd_add (Interpolation.extra hB 3 1 (7*(L:ℤ))) (dvd_add (Interpolation.extra hB 3 2 (-(L:ℤ)+5*(a:ℤ)*(L:ℤ)+5*(a:ℤ)^2*(L:ℤ))) (dvd_mul_right ((b:ℤ)^3) (-18*(L:ℤ)-3*(T:ℤ)-24*(a:ℤ)*(L:ℤ)-12*(a:ℤ)^2*(L:ℤ)-15*(b:ℤ)*(L:ℤ)-12*(b:ℤ)*(a:ℤ)*(L:ℤ)-6*(b:ℤ)^2*(L:ℤ))))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      7*b*L+14*a*b*L+4*a*b^2*L+21*a^2*b*L+9*a^2*b^2*L+14*a^3*b*L+10*a^3*b^2*L+7*a^4*b*L+5*a^4*b^2*L ≠
      6*L+b^2*L+18*b^3*L+3*b^3*T+15*b^4*L+6*b^5*L+18*a*L+24*a*b^3*L+12*a*b^4*L+36*a^2*L+12*a^2*b^3*L+42*a^3*L+36*a^4*L+18*a^5*L+6*a^6*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^3*T) (max (b^5*L) (a^4*b^2*L))
    change (7*b*L+14*a*b*L+4*a*b^2*L+21*a^2*b*L+9*a^2*b^2*L+14*a^3*b*L+10*a^3*b^2*L+7*a^4*b*L+5*a^4*b^2*L)+(6*L+b^2*L+18*b^3*L+3*b^3*T+15*b^4*L+6*b^5*L+18*a*L+24*a*b^3*L+12*a*b^4*L+36*a^2*L+12*a^2*b^3*L+42*a^3*L+36*a^4*L+18*a^5*L+6*a^6*L) ≤ _*M
    have r0 : b^3*T ≤ M := (le_max_left _ _)
    have r1 : b^5*L ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a^4*b^2*L ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 0 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 1 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 2 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 3 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : b^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 4 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : a*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : a*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 1 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : a*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 2 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : a*b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 3 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : a*b^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 4 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 0 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r14 : a^2*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 1 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r15 : a^2*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 2 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r16 : a^2*b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 3 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r17 : a^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 0 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r18 : a^3*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 1 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r19 : a^3*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 2 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r20 : a^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 0 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r21 : a^4*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 1 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r22 : a^5*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 5 0 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r23 : a^6*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 6 0 0 4 2 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,Nat.zero_le M]

set_option maxHeartbeats 13000000 in
private lemma four_cross_coeff {v : Exp} (hu : ∀ r, 0 < val v r)
    (v0 : cmp v ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp v ⟨0,0,1,0,0,0,0,0⟩ ⟨1,0,0,0,0,0,0,0⟩)
    (v2 : cmp v ⟨0,1,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v3 : cmp v ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,1,0,0,0,0⟩)
    (v4 : cmp v ⟨0,0,0,4,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v5 : cmp v ⟨2,1,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩)
    (c0 : cmp v ⟨0,0,3,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,5⟩ ∨
      cmp v ⟨0,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,5⟩)
    (c1 : cmp v ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,2,2⟩ ∨
      cmp v ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,2,0,2⟩)
    (c2 : cmp v ⟨0,2,0,0,1,0,0,0⟩ ⟨0,4,0,0,0,1,0,7⟩ ∨
      cmp v ⟨0,2,0,0,1,0,0,0⟩ ⟨1,2,0,0,0,0,1,7⟩ ∨
      cmp v ⟨0,2,3,0,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,7⟩ ∨
      cmp v ⟨0,2,3,0,0,0,0,0⟩ ⟨1,2,0,0,0,0,1,7⟩)
    (c3 : cmp v ⟨0,3,0,0,1,0,0,0⟩ ⟨0,5,0,0,0,0,1,15⟩ ∨
      cmp v ⟨0,3,0,0,1,0,0,0⟩ ⟨2,4,0,0,0,1,0,15⟩ ∨
      cmp v ⟨0,3,0,0,1,0,0,0⟩ ⟨4,2,0,0,0,0,1,15⟩ ∨
      cmp v ⟨0,3,1,3,0,0,0,0⟩ ⟨0,5,0,0,0,0,1,15⟩ ∨
      cmp v ⟨0,3,1,3,0,0,0,0⟩ ⟨2,4,0,0,0,1,0,15⟩ ∨
      cmp v ⟨0,3,1,3,0,0,0,0⟩ ⟨4,2,0,0,0,0,1,15⟩ ∨
      cmp v ⟨0,3,5,0,0,0,0,0⟩ ⟨0,5,0,0,0,0,1,15⟩ ∨
      cmp v ⟨0,3,5,0,0,0,0,0⟩ ⟨2,4,0,0,0,1,0,15⟩ ∨
      cmp v ⟨0,3,5,0,0,0,0,0⟩ ⟨4,2,0,0,0,0,1,15⟩)
    (c4 : cmp v ⟨0,3,1,0,1,0,0,0⟩ ⟨0,5,0,0,0,0,1,15⟩ ∨
      cmp v ⟨0,3,1,0,1,0,0,0⟩ ⟨2,4,0,0,0,0,1,15⟩ ∨
      cmp v ⟨0,3,1,0,1,0,0,0⟩ ⟨2,5,0,0,0,1,0,15⟩ ∨
      cmp v ⟨0,3,3,2,0,0,0,0⟩ ⟨0,5,0,0,0,0,1,15⟩ ∨
      cmp v ⟨0,3,3,2,0,0,0,0⟩ ⟨2,4,0,0,0,0,1,15⟩ ∨
      cmp v ⟨0,3,3,2,0,0,0,0⟩ ⟨2,5,0,0,0,1,0,15⟩ ∨
      cmp v ⟨0,3,6,0,0,0,0,0⟩ ⟨0,5,0,0,0,0,1,15⟩ ∨
      cmp v ⟨0,3,6,0,0,0,0,0⟩ ⟨2,4,0,0,0,0,1,15⟩ ∨
      cmp v ⟨0,3,6,0,0,0,0,0⟩ ⟨2,5,0,0,0,1,0,15⟩)
    (c5 : cmp v ⟨0,3,0,0,1,0,0,0⟩ ⟨0,5,0,0,0,0,1,23⟩ ∨
      cmp v ⟨0,3,0,0,1,0,0,0⟩ ⟨0,7,0,0,0,1,0,23⟩ ∨
      cmp v ⟨0,3,0,4,0,0,0,0⟩ ⟨0,5,0,0,0,0,1,23⟩ ∨
      cmp v ⟨0,3,0,4,0,0,0,0⟩ ⟨0,7,0,0,0,1,0,23⟩ ∨
      cmp v ⟨0,3,3,2,0,0,0,0⟩ ⟨0,5,0,0,0,0,1,23⟩ ∨
      cmp v ⟨0,3,3,2,0,0,0,0⟩ ⟨0,7,0,0,0,1,0,23⟩ ∨
      cmp v ⟨0,3,6,0,0,0,0,0⟩ ⟨0,5,0,0,0,0,1,23⟩ ∨
      cmp v ⟨0,3,6,0,0,0,0,0⟩ ⟨0,7,0,0,0,1,0,23⟩)
    (c6 : cmp v ⟨0,3,0,0,1,0,0,0⟩ ⟨0,3,0,0,0,0,1,9⟩ ∨
      cmp v ⟨0,3,0,0,1,0,0,0⟩ ⟨0,5,0,0,0,1,0,9⟩ ∨
      cmp v ⟨0,3,0,0,1,0,0,0⟩ ⟨4,2,0,0,0,1,0,9⟩ ∨
      cmp v ⟨0,3,0,2,0,0,0,0⟩ ⟨0,3,0,0,0,0,1,9⟩ ∨
      cmp v ⟨0,3,0,2,0,0,0,0⟩ ⟨0,5,0,0,0,1,0,9⟩ ∨
      cmp v ⟨0,3,0,2,0,0,0,0⟩ ⟨4,2,0,0,0,1,0,9⟩ ∨
      cmp v ⟨0,3,2,1,0,0,0,0⟩ ⟨0,3,0,0,0,0,1,9⟩ ∨
      cmp v ⟨0,3,2,1,0,0,0,0⟩ ⟨0,5,0,0,0,1,0,9⟩ ∨
      cmp v ⟨0,3,2,1,0,0,0,0⟩ ⟨4,2,0,0,0,1,0,9⟩ ∨
      cmp v ⟨0,3,4,0,0,0,0,0⟩ ⟨0,3,0,0,0,0,1,9⟩ ∨
      cmp v ⟨0,3,4,0,0,0,0,0⟩ ⟨0,5,0,0,0,1,0,9⟩ ∨
      cmp v ⟨0,3,4,0,0,0,0,0⟩ ⟨4,2,0,0,0,1,0,9⟩)
    : cmp v ⟨0,0,7,7,0,0,0,0⟩ ⟨2,2,0,0,2,5,0,58⟩ := by
  rcases c1 with v6|v6
  · rcases c2 with v7|v7|v7|v7
    · exact finish 1 ⟨0,0,0,0,0,4,0,51⟩ hu
          (mul (mul (raise 2 v1) (raise 5 v3)) (mul (raise 3 v4) v7)) (by decide) rfl
    · exact finish 1 ⟨0,0,0,0,0,5,0,50⟩ hu
          (mul (mul (raise 3 v0) (mul (raise 6 v1) v3)) (mul (raise 2 v4) (mul v5 v7))) (by decide) rfl
    · rcases c3 with v8|v8|v8|v8|v8|v8|v8|v8|v8
      · exact finish 8 ⟨0,0,0,0,0,26,0,301⟩ hu
            (mul (mul (raise 13 v2) (mul (raise 14 v4) (raise 5 v5))) (mul v6 (mul (raise 14 v7) (raise 3 v8)))) (by decide) rfl
      · exact finish 4 ⟨0,0,0,0,0,10,0,125⟩ hu
            (mul (mul (raise 5 v2) (mul (raise 7 v4) (raise 4 v5))) (mul (raise 2 v6) (mul (raise 7 v7) (raise 3 v8)))) (by decide) rfl
      · exact finish 8 ⟨0,0,0,0,0,23,0,241⟩ hu
            (mul (mul (raise 4 v2) (mul (raise 14 v4) (raise 8 v5))) (mul v6 (mul (raise 17 v7) (raise 6 v8)))) (by decide) rfl
      · exact finish 14 ⟨0,0,0,0,0,47,0,529⟩ hu
            (mul (mul (raise 22 v2) (mul (raise 20 v4) (raise 8 v5))) (mul v6 (mul (raise 23 v7) (raise 6 v8)))) (by decide) rfl
      · exact finish 2 ⟨0,0,0,0,0,5,0,59⟩ hu
            (mul (mul (raise 2 v2) (mul (raise 2 v4) (raise 2 v5))) (mul v6 (mul (raise 3 v7) (raise 2 v8)))) (by decide) rfl
      · exact finish 1 ⟨0,0,0,0,0,3,0,28⟩ hu
            (mul (mul v4 v5) (mul (raise 2 v7) v8)) (by decide) rfl
      · exact finish 4 ⟨0,0,0,0,0,14,0,169⟩ hu
            (mul (mul (raise 5 v2) (raise 7 v4)) (mul v5 (mul (raise 6 v7) v8))) (by decide) rfl
      · exact finish 8 ⟨0,0,0,0,0,26,0,331⟩ hu
            (mul (mul (raise 7 v2) (mul (raise 14 v4) (raise 2 v5))) (mul v6 (mul (raise 11 v7) (raise 3 v8)))) (by decide) rfl
      · rcases c4 with v9|v9|v9|v9|v9|v9|v9|v9|v9
        · exact finish 16 ⟨0,0,0,0,0,54,0,653⟩ hu
              (mul (mul (raise 13 v2) (mul (raise 28 v4) (raise 5 v5))) (mul (raise 26 v7) (mul (raise 4 v8) v9))) (by decide) rfl
        · exact finish 8 ⟨0,0,0,0,0,27,0,319⟩ hu
              (mul (mul (raise 6 v2) (mul (raise 14 v4) (raise 3 v5))) (mul (raise 13 v7) (mul (raise 2 v8) v9))) (by decide) rfl
        · exact finish 8 ⟨0,0,0,0,0,27,0,313⟩ hu
              (mul (mul (raise 4 v2) (mul (raise 14 v4) (raise 3 v5))) (mul (raise 12 v7) (mul (raise 3 v8) v9))) (by decide) rfl
        · exact finish 10 ⟨0,0,0,0,0,34,0,411⟩ hu
              (mul (mul (raise 9 v2) (mul (raise 17 v4) (raise 3 v5))) (mul (raise 16 v7) (mul (raise 2 v8) v9))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,0,7,0,77⟩ hu
              (mul (mul (raise 2 v2) (raise 3 v4)) (mul v5 (mul (raise 3 v7) v9))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,0,7,0,71⟩ hu
              (mul (mul (raise 3 v4) v5) (mul (raise 2 v7) (mul v8 v9))) (by decide) rfl
        · exact finish 12 ⟨0,0,0,0,0,41,0,504⟩ hu
              (mul (mul (raise 11 v2) (mul (raise 21 v4) (raise 3 v5))) (mul (raise 19 v7) (mul (raise 2 v8) v9))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,14,0,170⟩ hu
              (mul (mul (raise 4 v2) (raise 7 v4)) (mul v5 (mul (raise 6 v7) v9))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,14,0,164⟩ hu
              (mul (mul (raise 2 v2) (mul (raise 7 v4) v5)) (mul (raise 5 v7) (mul v8 v9))) (by decide) rfl
    · rcases c0 with v8|v8
      · rcases c4 with v9|v9|v9|v9|v9|v9|v9|v9|v9
        · exact finish 32 ⟨0,0,0,0,0,160,0,1469⟩ hu
              (mul (mul (raise 37 v2) (mul (raise 56 v4) (raise 9 v5))) (mul (raise 8 v7) (mul (raise 54 v8) v9))) (by decide) rfl
        · exact finish 16 ⟨0,0,0,0,0,80,0,727⟩ hu
              (mul (mul (raise 18 v2) (mul (raise 28 v4) (raise 5 v5))) (mul (raise 4 v7) (mul (raise 27 v8) v9))) (by decide) rfl
        · exact finish 20 ⟨0,0,0,0,0,99,0,910⟩ hu
              (mul (mul (raise 22 v2) (mul (raise 35 v4) (raise 6 v5))) (mul (raise 6 v7) (mul (raise 33 v8) v9))) (by decide) rfl
        · exact finish 18 ⟨0,0,0,0,0,90,0,825⟩ hu
              (mul (mul (raise 21 v2) (mul (raise 31 v4) (raise 5 v5))) (mul (raise 4 v7) (mul (raise 30 v8) v9))) (by decide) rfl
        · exact finish 2 ⟨0,0,0,0,0,10,0,83⟩ hu
              (mul (mul (raise 2 v2) (raise 3 v4)) (mul v5 (mul (raise 3 v8) v9))) (by decide) rfl
        · exact finish 6 ⟨0,0,0,0,0,29,0,266⟩ hu
              (mul (mul (raise 6 v2) (mul (raise 10 v4) (raise 2 v5))) (mul (raise 2 v7) (mul (raise 9 v8) v9))) (by decide) rfl
        · exact finish 20 ⟨0,0,0,0,0,100,0,924⟩ hu
              (mul (mul (raise 23 v2) (mul (raise 35 v4) (raise 5 v5))) (mul (raise 4 v7) (mul (raise 33 v8) v9))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,20,0,182⟩ hu
              (mul (mul (raise 4 v2) (raise 7 v4)) (mul v5 (mul (raise 6 v8) v9))) (by decide) rfl
        · exact finish 8 ⟨0,0,0,0,0,39,0,365⟩ hu
              (mul (mul (raise 8 v2) (mul (raise 14 v4) (raise 2 v5))) (mul (raise 2 v7) (mul (raise 12 v8) v9))) (by decide) rfl
      · rcases c5 with v9|v9|v9|v9|v9|v9|v9|v9
        · exact finish 315 ⟨121,0,0,0,0,1575,0,0⟩ hu
              (mul (mul (raise 889 v2) (mul (raise 397 v4) (raise 751 v5))) (mul (raise 233 v7) (mul (raise 617 v8) (raise 518 v9)))) (by decide) rfl
        · rcases c4 with v10|v10|v10|v10|v10|v10|v10|v10|v10
          · exact finish 1 ⟨1,0,0,1,0,5,0,26⟩ hu
                (mul (mul (raise 5 v1) (raise 2 v4)) (mul (raise 2 v5) (raise 2 v10))) (by decide) rfl
          · exact finish 64 ⟨67,0,0,0,0,272,0,0⟩ hu
                (mul (mul (raise 125 v1) (mul (raise 112 v4) (raise 195 v5))) (mul (raise 64 v7) (mul (raise 48 v9) (raise 131 v10)))) (by decide) rfl
          · exact finish 4 ⟨0,0,11,0,0,11,0,17⟩ hu
                (mul (mul (raise 7 v4) (raise 10 v5)) (mul (raise 10 v7) (raise 9 v10))) (by decide) rfl
          · exact finish 4 ⟨0,0,0,0,0,19,0,145⟩ hu
                (mul (mul (raise 16 v1) (raise 5 v4)) (mul (raise 4 v5) (mul v9 (raise 4 v10)))) (by decide) rfl
          · exact finish 4 ⟨0,0,0,0,0,17,0,31⟩ hu
                (mul (mul (raise 4 v2) (raise 3 v4)) (mul (raise 8 v5) (mul (raise 3 v9) (raise 8 v10)))) (by decide) rfl
          · exact finish 2 ⟨0,0,1,0,0,7,0,55⟩ hu
                (mul (mul (raise 2 v4) (raise 2 v5)) (mul (raise 2 v7) (raise 3 v10))) (by decide) rfl
          · exact finish 12 ⟨0,0,0,0,0,55,0,449⟩ hu
                (mul (mul (raise 32 v1) (mul (raise 4 v2) (raise 21 v4))) (mul (raise 8 v5) (mul (raise 5 v9) (raise 8 v10)))) (by decide) rfl
          · exact finish 4 ⟨0,0,0,0,0,17,0,95⟩ hu
                (mul (mul (raise 4 v2) (raise 7 v4)) (mul (raise 4 v5) (mul (raise 3 v9) (raise 4 v10)))) (by decide) rfl
          · exact finish 4 ⟨0,0,0,0,0,16,0,148⟩ hu
                (mul (mul (raise 4 v1) (mul (raise 7 v4) (raise 2 v5))) (mul (raise 2 v7) (mul v9 (raise 3 v10)))) (by decide) rfl
        · exact finish 13 ⟨0,0,0,0,0,65,0,121⟩ hu
              (mul (mul (raise 34 v2) (raise 26 v5)) (mul (raise 10 v7) (mul (raise 27 v8) (raise 16 v9)))) (by decide) rfl
        · rcases c4 with v10|v10|v10|v10|v10|v10|v10|v10|v10
          · exact finish 1 ⟨1,0,0,1,0,5,0,26⟩ hu
                (mul (mul (raise 5 v1) (raise 2 v4)) (mul (raise 2 v5) (raise 2 v10))) (by decide) rfl
          · exact finish 64 ⟨67,0,0,0,0,272,0,0⟩ hu
                (mul (mul (raise 125 v1) (mul (raise 64 v4) (raise 195 v5))) (mul (raise 64 v7) (mul (raise 48 v9) (raise 131 v10)))) (by decide) rfl
          · exact finish 4 ⟨0,0,11,0,0,11,0,17⟩ hu
                (mul (mul (raise 7 v4) (raise 10 v5)) (mul (raise 10 v7) (raise 9 v10))) (by decide) rfl
          · exact finish 4 ⟨0,0,0,0,0,19,0,145⟩ hu
                (mul (mul (raise 16 v1) (raise 4 v4)) (mul (raise 4 v5) (mul v9 (raise 4 v10)))) (by decide) rfl
          · exact finish 4 ⟨0,0,0,0,0,17,0,31⟩ hu
                (mul (mul (raise 4 v2) (raise 8 v5)) (mul (raise 3 v9) (raise 8 v10))) (by decide) rfl
          · exact finish 2 ⟨0,0,1,0,0,7,0,55⟩ hu
                (mul (mul (raise 2 v4) (raise 2 v5)) (mul (raise 2 v7) (raise 3 v10))) (by decide) rfl
          · exact finish 12 ⟨0,0,0,0,0,55,0,449⟩ hu
                (mul (mul (raise 32 v1) (mul (raise 4 v2) (raise 16 v4))) (mul (raise 8 v5) (mul (raise 5 v9) (raise 8 v10)))) (by decide) rfl
          · exact finish 4 ⟨0,0,0,0,0,17,0,95⟩ hu
                (mul (mul (raise 4 v2) (raise 4 v4)) (mul (raise 4 v5) (mul (raise 3 v9) (raise 4 v10)))) (by decide) rfl
          · exact finish 4 ⟨0,0,0,0,0,16,0,148⟩ hu
                (mul (mul (raise 4 v1) (mul (raise 6 v4) (raise 2 v5))) (mul (raise 2 v7) (mul v9 (raise 3 v10)))) (by decide) rfl
        · exact finish 4 ⟨0,0,2,0,0,20,0,73⟩ hu
              (mul (mul (raise 9 v2) (raise 3 v4)) (mul (raise 5 v5) (mul (raise 6 v8) (raise 5 v9)))) (by decide) rfl
        · rcases c4 with v10|v10|v10|v10|v10|v10|v10|v10|v10
          · exact finish 52 ⟨0,0,0,0,0,206,0,1297⟩ hu
                (mul (mul (raise 77 v2) (mul (raise 64 v4) (raise 45 v5))) (mul (raise 40 v7) (mul (raise 54 v9) (raise 5 v10)))) (by decide) rfl
          · exact finish 26 ⟨0,0,0,0,0,103,0,611⟩ hu
                (mul (mul (raise 36 v2) (mul (raise 32 v4) (raise 25 v5))) (mul (raise 20 v7) (mul (raise 27 v9) (raise 5 v10)))) (by decide) rfl
          · exact finish 34 ⟨0,0,0,0,0,132,0,854⟩ hu
                (mul (mul (raise 44 v2) (mul (raise 43 v4) (raise 30 v5))) (mul (raise 30 v7) (mul (raise 33 v9) (raise 5 v10)))) (by decide) rfl
          · exact finish 6 ⟨0,0,0,0,0,24,0,153⟩ hu
                (mul (mul (raise 9 v2) (mul (raise 7 v4) (raise 5 v5))) (mul (raise 4 v7) (mul (raise 6 v9) v10))) (by decide) rfl
          · exact finish 4 ⟨0,0,0,0,0,17,0,79⟩ hu
                (mul (mul (raise 4 v2) (raise 3 v4)) (mul (raise 5 v5) (mul (raise 3 v9) (raise 5 v10)))) (by decide) rfl
          · exact finish 12 ⟨0,0,0,0,0,46,0,322⟩ hu
                (mul (mul (raise 12 v2) (mul (raise 14 v4) (raise 10 v5))) (mul (raise 10 v7) (mul (raise 9 v9) (raise 5 v10)))) (by decide) rfl
          · exact finish 34 ⟨0,0,0,0,0,137,0,924⟩ hu
                (mul (mul (raise 49 v2) (mul (raise 43 v4) (raise 25 v5))) (mul (raise 20 v7) (mul (raise 33 v9) (raise 5 v10)))) (by decide) rfl
          · exact finish 8 ⟨0,0,0,0,0,34,0,238⟩ hu
                (mul (mul (raise 8 v2) (raise 11 v4)) (mul (raise 5 v5) (mul (raise 6 v9) (raise 5 v10)))) (by decide) rfl
          · exact finish 16 ⟨0,0,0,0,0,63,0,481⟩ hu
                (mul (mul (raise 16 v2) (mul (raise 22 v4) (raise 10 v5))) (mul (raise 10 v7) (mul (raise 12 v9) (raise 5 v10)))) (by decide) rfl
        · rcases c6 with v10|v10|v10|v10|v10|v10|v10|v10|v10|v10|v10|v10
          · exact finish 30 ⟨0,0,0,0,0,150,0,994⟩ hu
                (mul (mul (raise 50 v2) (mul (raise 41 v4) (raise 20 v5))) (mul (raise 46 v8) (mul (raise 19 v9) v10))) (by decide) rfl
          · exact finish 34 ⟨0,0,0,0,0,169,0,1129⟩ hu
                (mul (mul (raise 56 v2) (mul (raise 47 v4) (raise 22 v5))) (mul (raise 50 v8) (mul (raise 22 v9) v10))) (by decide) rfl
          · exact finish 29 ⟨0,0,0,0,0,144,0,956⟩ hu
                (mul (mul (raise 46 v2) (mul (raise 40 v4) (raise 19 v5))) (mul (raise 43 v8) (mul (raise 19 v9) v10))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,0,10,0,58⟩ hu
                (mul (mul (raise 4 v2) (mul (raise 2 v4) (raise 2 v5))) (mul (raise 4 v8) (mul v9 v10))) (by decide) rfl
          · exact finish 6 ⟨0,0,0,0,0,29,0,193⟩ hu
                (mul (mul (raise 10 v2) (mul (raise 8 v4) (raise 4 v5))) (mul (raise 8 v8) (mul (raise 4 v9) v10))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,4,0,20⟩ hu
                (mul (mul v4 v5) (mul v8 (mul v9 v10))) (by decide) rfl
          · exact finish 4 ⟨0,0,0,0,0,20,0,132⟩ hu
                (mul (mul (raise 7 v2) (mul (raise 5 v4) (raise 3 v5))) (mul (raise 7 v8) (mul (raise 2 v9) v10))) (by decide) rfl
          · exact finish 8 ⟨0,0,0,0,0,39,0,267⟩ hu
                (mul (mul (raise 13 v2) (mul (raise 11 v4) (raise 5 v5))) (mul (raise 11 v8) (mul (raise 5 v9) v10))) (by decide) rfl
          · exact finish 3 ⟨0,0,0,0,0,14,0,94⟩ hu
                (mul (mul (raise 3 v2) (mul (raise 4 v4) (raise 2 v5))) (mul (raise 4 v8) (mul (raise 2 v9) v10))) (by decide) rfl
          · exact finish 6 ⟨0,0,0,0,0,30,0,206⟩ hu
                (mul (mul (raise 10 v2) (mul (raise 8 v4) (raise 4 v5))) (mul (raise 10 v8) (mul (raise 3 v9) v10))) (by decide) rfl
          · exact finish 10 ⟨0,0,0,0,0,49,0,341⟩ hu
                (mul (mul (raise 16 v2) (mul (raise 14 v4) (raise 6 v5))) (mul (raise 14 v8) (mul (raise 6 v9) v10))) (by decide) rfl
          · exact finish 5 ⟨0,0,0,0,0,24,0,168⟩ hu
                (mul (mul (raise 6 v2) (mul (raise 7 v4) (raise 3 v5))) (mul (raise 7 v8) (mul (raise 3 v9) v10))) (by decide) rfl
        · rcases c4 with v10|v10|v10|v10|v10|v10|v10|v10|v10
          · exact finish 32 ⟨0,0,0,0,0,133,0,1118⟩ hu
                (mul (mul (raise 37 v2) (mul (raise 56 v4) (raise 9 v5))) (mul (raise 8 v7) (mul (raise 27 v9) v10))) (by decide) rfl
          · exact finish 32 ⟨0,0,0,0,0,133,0,1103⟩ hu
                (mul (mul (raise 36 v2) (mul (raise 56 v4) (raise 10 v5))) (mul (raise 8 v7) (mul (raise 27 v9) (raise 2 v10)))) (by decide) rfl
          · exact finish 40 ⟨0,0,0,0,0,165,0,1391⟩ hu
                (mul (mul (raise 44 v2) (mul (raise 70 v4) (raise 12 v5))) (mul (raise 12 v7) (mul (raise 33 v9) (raise 2 v10)))) (by decide) rfl
          · exact finish 18 ⟨0,0,0,0,0,75,0,630⟩ hu
                (mul (mul (raise 21 v2) (mul (raise 31 v4) (raise 5 v5))) (mul (raise 4 v7) (mul (raise 15 v9) v10))) (by decide) rfl
          · exact finish 4 ⟨0,0,0,0,0,17,0,127⟩ hu
                (mul (mul (raise 4 v2) (raise 6 v4)) (mul (raise 2 v5) (mul (raise 3 v9) (raise 2 v10)))) (by decide) rfl
          · exact finish 12 ⟨0,0,0,0,0,49,0,415⟩ hu
                (mul (mul (raise 12 v2) (mul (raise 20 v4) (raise 4 v5))) (mul (raise 4 v7) (mul (raise 9 v9) (raise 2 v10)))) (by decide) rfl
          · exact finish 40 ⟨0,0,0,0,0,167,0,1419⟩ hu
                (mul (mul (raise 46 v2) (mul (raise 70 v4) (raise 10 v5))) (mul (raise 8 v7) (mul (raise 33 v9) (raise 2 v10)))) (by decide) rfl
          · exact finish 4 ⟨0,0,0,0,0,17,0,143⟩ hu
                (mul (mul (raise 4 v2) (raise 7 v4)) (mul v5 (mul (raise 3 v9) v10))) (by decide) rfl
          · exact finish 8 ⟨0,0,0,0,0,33,0,287⟩ hu
                (mul (mul (raise 8 v2) (mul (raise 14 v4) (raise 2 v5))) (mul (raise 2 v7) (mul (raise 6 v9) v10))) (by decide) rfl
  · exact finish 1 ⟨0,0,0,0,0,1,0,54⟩ hu
        (mul (mul (raise 2 v0) (raise 4 v1)) (mul v3 (mul (raise 2 v4) (raise 2 v6)))) (by decide) rfl

set_option maxHeartbeats 3300000 in
lemma four_cross {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 2 1)
    (hr : q^(min α β) ∣ a+b+1) (hc : α ≤ β) (hb : b ∣ row a) (pb : b.Prime)
    (ht : 0 < T) (hl : 0 < L) (hx : q^α ≤ a) (hbx : b*q^α ≤ a^2*2)
    (hi : (q^β)^4 ≤ q^i) (hu : a^2*b*T ≤ q^i*2)
    (h3 : (q^α)^3 ≤ b^2*2^5 ∨ q^α*q^β ≤ b^2*2^5)
    (hst : (q^α ≤ T^2*2^2 ∨ q^α ≤ L^2*2^2)) :
    (q^α)^7*(q^β)^7 ≤ 2^58*a^2*b^2*(q^i)^2*L^5 := by
  have hp : ∀ r, 0 < val ⟨a,b,q^α,q^β,q^i,L,T,2⟩ r := by
    have := d.pa.pos
    have := pb.pos
    have := d.pq.pos
    intro r
    simp only [val]
    positivity
  have hw := four_cross_coeff hp
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hw
  have f0 := four_10 d hr hc hb pb
  simp only [split_min,split_max,or_assoc] at f0
  have f1 := four_11 d hr hc hb pb
  simp only [split_min,split_max,or_assoc] at f1
  have f2 := four_12 d hr hc hb pb
  simp only [split_min,split_max,or_assoc] at f2
  have f3 := four_13 d hr hc hb pb
  simp only [split_min,split_max,or_assoc] at f3
  have f4 := four_14 d hr hc hb pb
  simp only [split_min,split_max,or_assoc] at f4
  have hz := hw d.hab.le hx hbx (Nat.pow_le_pow_right d.pq.pos hc) hi hu h3 hst (by simpa only [mul_assoc,mul_left_comm,mul_comm,or_assoc,or_left_comm,or_comm] using f0)
    (by simpa only [mul_assoc,mul_left_comm,mul_comm,or_assoc,or_left_comm,or_comm] using f1)
    (by simpa only [mul_assoc,mul_left_comm,mul_comm,or_assoc,or_left_comm,or_comm] using f2)
    (by simpa only [mul_assoc,mul_left_comm,mul_comm,or_assoc,or_left_comm,or_comm] using f3)
    (by simpa only [mul_assoc,mul_left_comm,mul_comm,or_assoc,or_left_comm,or_comm] using f4)
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hz

end Empty.SmallReturn

set_option maxHeartbeats 1800000 in
lemma Empty.Input.four {a b q α β i L : ℕ} (d : Input a b q α β i L)
    (hba : b ∣ row a) (hc : α ≤ β) (hi : 4*β ≤ i) : False := by
  obtain ⟨_,T,dt⟩ := d.split.resolve_right (fun h => h.1 hba)
  have ht : q^i+L=a^2*b*T := by simpa only [pow_one] using dt.he
  have hI := pow_pos d.pq.pos i
  have hT : 0 < T := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at ht;omega)
  have hL := d.hl
  have hLI := (Nat.le_mul_of_pos_left L d.pb.pos).trans d.hlb.le
  have hu : a^2*b*T ≤ q^i*2 := by omega
  have hbq := (Nat.coprime_primes d.pb d.pq).mpr (d.hqa.trans d.hab).ne'
  obtain ⟨U,hA⟩ := (hbq.pow_right α).mul_dvd_of_dvd_of_dvd hba d.hA
  have hU : 0 < U := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hA;unfold row at hA;omega)
  have hz : q^α*U ≤ a := by
    by_contra! h
    have hh := Nat.mul_le_mul (show a+1 ≤ b from d.hab) (show a+1 ≤ q^α*U from h)
    unfold row at hA
    linarith only [hh,hA,d.ha]
  have hx := (Nat.le_mul_of_pos_right _ hU).trans hz
  have hbx : b*q^α ≤ a^2*2 := by
    have h := (row_bound (show 3 ≤ a by have := d.ha;omega)).le
    rw [hA] at h
    linarith only [h,Nat.le_mul_of_pos_right (b*q^α) hU]
  have h3 : (q^α)^3 ≤ b^2*2^5 ∨ q^α*q^β ≤ b^2*2^5 := by
    rcases (TailA.roots d.pq d.hq d.ha d.hab hU hA hz d.hB).1 with h|h
    · right
      have h1 := hx.trans d.hab.le
      linarith only [Nat.mul_le_mul h1 (h.trans h1),Nat.zero_le (b^2)]
    exact h
  have hi' : (q^β)^4 ≤ q^i := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right d.pq.pos (by omega)
  have ha : (a:ZMod (q^α))^2+a+1=0 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr d.hA
    unfold row at h
    push_cast at h
    exact h
  have hh : (a:ZMod (q^α))^2*b*T=L := by
    have he := congrArg (fun z : ℕ => (z:ZMod (q^α))) ht
    have hq := (ZMod.natCast_eq_zero_iff _ _).mpr
      (pow_dvd_pow q (show α ≤ i by omega))
    rw [Nat.cast_add,hq,zero_add] at he
    push_cast at he
    exact he.symm
  have hrb := (pow_dvd_pow q hc).trans d.hB
  apply d.hbad
  rcases pair_cross_roots d.pq d.hq d.hab d.hA hrb with hr|hr
  · refine Empty.SmallReturn.four_same dt (by rwa [min_eq_left hc]) hc hba d.pb
      hT (by omega) hx hbx hi' hu h3 ?_
    have hab := (ZMod.natCast_eq_zero_iff _ _).mpr hr
    rw [Nat.cast_sub d.hab.le] at hab
    rw [sub_eq_zero.mp hab] at hh
    have he : (T:ZMod (q^α))=L := by
      linear_combination hh - ((a:ZMod (q^α))-1)*T*ha
    by_contra! hf
    have heq := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
    have htl : T=L := by
      simpa only [Nat.ModEq,Nat.mod_eq_of_lt hf.1,Nat.mod_eq_of_lt hf.2] using heq
    rw [htl] at ht
    have hd : L ∣ q^i := (Nat.dvd_add_left (dvd_refl L)).mp (by rw [ht];exact dvd_mul_left L _)
    have hp := (d.pq.coprime_iff_not_dvd.mpr d.hlq).symm.pow_right i
    have := Nat.eq_one_of_dvd_one (hp.dvd_of_dvd_mul_left (by rw [mul_one];exact hd))
    omega
  refine Empty.SmallReturn.four_cross dt (by rwa [min_eq_left hc]) hc hba d.pb
    hT (by omega) hx hbx hi' hu h3 ?_
  have hab := (ZMod.natCast_eq_zero_iff _ _).mpr hr
  push_cast at hab
  have hb := (ZMod.natCast_eq_zero_iff _ _).mpr hrb
  unfold row at hb
  push_cast at hb
  have hd : q^α ∣ L^2+L*T+T^2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [← hh, show (a:ZMod (q^α))^2=b by linear_combination ha - hab]
    linear_combination ((b:ZMod (q^α))^2-b+1)*T^2*hb
  have h0 := Nat.le_of_dvd (show 0 < L^2+L*T+T^2 by positivity) hd
  rcases le_total L T with h|h
  · left
    linarith only [h0,Nat.pow_le_pow_left h 2,Nat.mul_le_mul_right T h,Nat.zero_le (T^2)]
  right
  linarith only [h0,Nat.pow_le_pow_left h 2,Nat.mul_le_mul_left L h,Nat.zero_le (L^2)]


end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux SmallRows

namespace Empty
variable {a q s k p r X Y g h G : ℕ}

structure Cell (a q s k p X g : ℕ) : Prop where
  hx : 0 < X
  hg : 0 < g
  src : (p=1 ∧ X=1 ∧ g=1) ∨
    p.Prime ∧ Odd p ∧ p<a ∧ s.factorization p=k ∧ (∃ j : ℕ, X=q^j) ∧ sig (p^k)=X*g

structure Coupled (a q s G p r X Y g h : ℕ) : Prop where
  left : Cell a q s 2 p X g
  right : Cell a q s 4 r Y h
  budget : g*h ≤ G
  cap : X*Y ≤ weight q s
  cost : (weight q s)^15*g^140*h^226 ≤ 2^2464*q^15*(X*Y)^17*G^240

lemma Cell.hp (d : Cell a q s k p X g) : 0 < p := by
  rcases d.src with h|h
  · rw [h.1];decide
  exact h.1.pos

lemma Cell.val_le (d : Cell a q s k p X g) (hk : 0 < k) : X*g ≤ 2*p^k := by
  rcases d.src with ⟨rfl,rfl,rfl⟩|⟨pp,op,_,_,_,he⟩
  · simp
  have hp := pp.two_le
  have hp3 : 3 ≤ p := by obtain ⟨v,hv⟩ := op;omega
  rw [← he]
  apply Nat.le_of_mul_le_mul_left _ pp.pos
  exact (sig_pp_bounds pp hp3 hk).2.trans (by
    linarith only [Nat.mul_le_mul_right (p^k) (show p+2 ≤ 2*p by omega)])

lemma Cell.total (d : Cell a q s k p X g) (hk : 0 < k) (ha : 0<a) :
    X ≤ 2*a^k := by
  have hpa : p ≤ a := by
    rcases d.src with h|h
    · exact h.1.trans_le ha
    exact h.2.2.1.le
  exact (Nat.le_mul_of_pos_right _ d.hg).trans ((d.val_le hk).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpa k)))

lemma Cell.dvd (d : Cell a q s k p X g) : p^k ∣ s := by
  rcases d.src with ⟨rfl,_,_⟩|⟨_,_,_,he,_,_⟩
  · simp
  rw [← he]
  exact Nat.ordProj_dvd s p

namespace Coupled

private lemma bounds {v : ℕ} (pp : p.Prime) (he : sig (p^2) = v) :
    p^2 ≤ v ∧ row p = v := by
  have h : row p = v := by
    rw [← he,sig_pp pp]
    simp [Finset.sum_range_succ,row]
    ring
  exact ⟨by rw [← h];unfold row;omega,h⟩

set_option maxHeartbeats 1200000 in
private lemma square_pair {i j : ℕ}
    (pp : p.Prime) (op : Odd p) (pr : r.Prime) (orr : Odd r)
    (hl : r < p) (pq : q.Prime) (hq : 7 ≤ q) (hg : 0<g) (hh : 0<h)
    (hp : sig (p^2)=q^i*g) (hr : sig (r^2)=q^j*h) :
    (q^j)^15 ≤ 2^740*q^i*g^50*h^100 := by
  have hi : 0<q^i := pow_pos pq.pos _
  have hj : 0<q^j := pow_pos pq.pos _
  obtain ⟨hu,hu'⟩ := bounds pp hp
  have hv : q^j ≤ q^i*g := by
    apply (Nat.le_mul_of_pos_right _ hh).trans
    rw [← (bounds pr hr).2,← hu']
    unfold row
    have := Nat.pow_le_pow_left hl.le 2
    omega
  rcases outer_square pr orr pp op hl pq hq hr (show q^i ∣ row p from ⟨_,hu'⟩) with ht|ht
  · have hw : (q^i)^3 ≤ 2^148*g^7*h^20 := by
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hi 7)
      linarith only [Nat.pow_le_pow_left ht 2,
        Nat.mul_le_mul_left (2^148*h^20) (Nat.pow_le_pow_left hu 7)]
    calc
      _ ≤ (q^i*g)^15 := Nat.pow_le_pow_left hv _
      _ = ((q^i)^3)^5*g^15 := by ring
      _ ≤ (2^148*g^7*h^20)^5*g^15 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw _)
      _ = 2^740*g^50*h^100 := by generalize (2:ℕ)=u;ring
      _ ≤ _ := by linarith only [Nat.le_mul_of_pos_left (2^740*g^50*h^100) hi]
  rcases le_total (h^14) ((q^j)^4) with ht'|ht'
  · apply Nat.le_of_mul_le_mul_right _ (pow_pos hh 14)
    calc
      _ ≤ (q^j)^15*(q^j)^4 := Nat.mul_le_mul_left _ ht'
      _ = (q^j)^19 := by ring
      _ ≤ 2^408*p^2*h^114 := ht
      _ ≤ 2^740*(q^i*g^50)*h^114 := by
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by decide : 408 ≤ 740)) (hu.trans
          (Nat.mul_le_mul_left _ (show g ≤ g^50 by simpa using Nat.pow_le_pow_right hg (by decide : 1≤50))))
      _ = _ := by ring
  calc
    _ ≤ (q^j)^16 := Nat.pow_le_pow_right hj (by decide)
    _ = ((q^j)^4)^4 := by ring
    _ ≤ (h^14)^4 := Nat.pow_le_pow_left ht' _
    _ = h^56 := by ring
    _ ≤ h^100 := Nat.pow_le_pow_right hh (by decide)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

set_option maxHeartbeats 1200000 in
private lemma pack {m n d u B : ℕ}
    (_hg : 0 < g) (hh : 0 < h) (hhb : h ≤ B) (hm : 2*m+d=240)
    (hn : 2*n+30 ≤ 240) (hy : Y^15 ≤ 2^u*X*g^m*h^n) :
    (X*(Y^2*B^2))^15*g^d ≤ 2^(2*u)*X^17*(g*B)^240 := by
  have hb := hh.trans_le hhb
  have h0 : (h^n)^2*B^30 ≤ B^240 := by
    calc
      _ ≤ (B^n)^2*B^30 := Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (Nat.pow_le_pow_left hhb n) _)
      _ = B^(2*n+30) := by rw [←pow_mul,mul_comm n 2,pow_add]
      _ ≤ _ := Nat.pow_le_pow_right hb hn
  calc
    _ = X^15*(Y^15)^2*B^30*g^d := by ring
    _ ≤ X^15*(2^u*X*g^m*h^n)^2*B^30*g^d := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy _)))
    _ = (2^u)^2*X^17*((g^m)^2*g^d)*((h^n)^2*B^30) := by ring
    _ ≤ (2^u)^2*X^17*((g^m)^2*g^d)*B^240 := Nat.mul_le_mul_left _ h0
    _ = _ := by rw [←pow_mul g,mul_comm m 2,←pow_add g,hm,←pow_mul,mul_comm u 2,mul_pow];ring

private lemma selected {D : Finset ℕ} {t f : ℕ → ℕ} {p : ℕ}
    (pq : q.Prime) (oq : Odd q) (hq : 7 ≤ q) (h3 : 3 ∣ q-1)
    (hk : k=2 ∨ k=4)
    (hm : p ∈ D) (hmax : ∀ r ∈ D, (if k=2 then r else t r) ≤ (if k=2 then p else t p))
    (hf : ∀ r ∈ D, 0 < f r)
    (hd : ∀ r ∈ D, r.Prime ∧ Odd r ∧ sig (r^k)=q^(t r)*f r) :
    (∏ r ∈ D, q^(t r))^15*(f p)^(if k=2 then 140 else 226) ≤
      2^(if k=2 then 1480 else 984)*(q^(t p))^17*(∏ r ∈ D, f r)^240 := by
  let E := D.erase p
  have hE : E ⊆ D := Finset.erase_subset _ _
  have h0 : 0 < ∏ r ∈ E, f r := Finset.prod_pos fun r hr => hf r (hE hr)
  obtain ⟨Y,hy,hb⟩ := row_product pq oq hq h3 hk t f E (fun r hr => hd r (hE hr))
  obtain ⟨pp,op,hp⟩ := hd p hm
  have hx := hf p hm
  have ht : 0 < q^(t p) := pow_pos pq.pos _
  have hh : ∃ h : ℕ, 0 < h ∧ h ≤ ∏ r ∈ E, f r ∧
      (Y=1 ∨ ∃ r ∈ E, Y=q^(t r) ∧ h=f r) := by
    rcases hy with h|⟨r,hr,he⟩
    · exact ⟨1,Nat.one_pos,h0,.inl h⟩
    exact ⟨f r,hf r (hE hr),Finset.single_le_prod
      (f:=f) (fun z hz => hf z (hE hz)) hr,.inr ⟨r,hr,he,rfl⟩⟩
  obtain ⟨h,hh,hl,hcase⟩ := hh
  rw [← Finset.mul_prod_erase D (fun r => q^(t r)) hm,← Finset.mul_prod_erase D f hm]
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hb) _)).trans ?_
  rcases hk with rfl|rfl
  · apply pack (u:=740) (m:=50) (n:=100) hx hh hl (by decide) (by decide)
    rcases hcase with rfl|⟨r,hr,rfl,rfl⟩
    · rw [one_pow];exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    obtain ⟨pr,orr,hr'⟩ := hd r (hE hr)
    have he : r<p := lt_of_le_of_ne (hmax r (hE hr)) (Finset.mem_erase.mp hr).1
    exact square_pair pp op pr orr he pq hq hx hh hp hr'
  apply pack (u:=492) (m:=7) (n:=105) hx hh hl (by decide) (by decide)
  rcases hcase with rfl|⟨r,hr,rfl,rfl⟩
  · rw [one_pow];exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨pr,orr,hr'⟩ := hd r (hE hr)
  have he : t r ≤ t p := hmax r (hE hr)
  rw [mul_assoc _ (f p ^ 7),mul_comm (f p ^ 7)]
  exact outer_fourth_plus pr orr pp op (Finset.mem_erase.mp hr).1 pq hq h3 he hr' hp

lemma choose_cell (D : Finset ℕ) (t f : ℕ → ℕ)
    (pq : q.Prime) (oq : Odd q) (hq : 7 ≤ q) (h3 : 3 ∣ q-1)
    (hk : k=2 ∨ k=4) (hf : ∀ r ∈ D, 0 < f r)
    (hd : ∀ r ∈ D, r.Prime ∧ Odd r ∧ r<a ∧ s.factorization r=k ∧
      sig (r^k)=q^(t r)*f r) :
    ∃ p X g : ℕ, Cell a q s k p X g ∧ g ≤ ∏ r ∈ D, f r ∧
      X ≤ ∏ r ∈ D, q^(t r) ∧
      (∏ r ∈ D, q^(t r))^15*g^(if k=2 then 140 else 226) ≤
        2^(if k=2 then 1480 else 984)*X^17*(∏ r ∈ D, f r)^240 := by
  rcases D.eq_empty_or_nonempty with h|h
  · subst D
    refine ⟨1,1,1,⟨by decide,by decide,.inl ⟨rfl,rfl,rfl⟩⟩,by simp,by simp,?_⟩
    simp only [Finset.prod_empty,one_pow,mul_one]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨p,hm,hmx⟩ := Finset.exists_max_image D (fun r => if k=2 then r else t r) h
  obtain ⟨pp,op,hpa,hk',he⟩ := hd p hm
  refine ⟨p,q^(t p),f p,⟨pow_pos pq.pos _,hf p hm,.inr ⟨pp,op,hpa,hk',⟨_,rfl⟩,he⟩⟩,
    Finset.single_le_prod hf hm,Finset.single_le_prod (f:=fun r => q^(t r))
      (fun _ _ => pow_pos pq.pos _) hm,?_⟩
  exact selected pq oq hq h3 hk hm hmx hf fun r hr =>
    ⟨(hd r hr).1,(hd r hr).2.1,(hd r hr).2.2.2.2⟩

end Coupled

lemma Cell.witness (d : Cell a q s k p X g) : X=1 ∨
    ∃ p i : ℕ, p.Prime ∧ Odd p ∧ p<a ∧ X=q^i ∧ sig (p^k)=X*g ∧ p^k ∣ s := by
  rcases d.src with h|⟨pp,op,hpa,_,⟨i,he⟩,hs⟩
  · exact .inl h.2.1
  exact .inr ⟨p,i,pp,op,hpa,he,hs,d.dvd⟩

end Empty
open RedBOneOutsideHighValuationAux.Empty

set_option maxHeartbeats 2400000 in
lemma Data.coupled {a b c q e s G : ℕ} (d : Data a b c q e s)
    (hq : 7 ≤ q) (h3 : 3 ∣ q-1) (hG : sig s=tailQ q s*G) :
    ∃ p r X Y g h : ℕ, Coupled a q s G p r X Y g h := by
  let f := fun p : ℕ => sig (p^s.factorization p)
  let t := fun p : ℕ => (f p).factorization q
  let g := fun p : ℕ => f p/q^(t p)
  let D := s.primeFactors
  have hf : ∀ p ∈ D, f p ≠ 0 := fun p hp =>
    (sig_pos (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)).ne'
  have hg : ∀ p, f p = q^(t p)*g p := fun p =>
    (Nat.mul_div_cancel' (Nat.ordProj_dvd (f p) q)).symm
  have hg0 : ∀ p ∈ D, 0 < g p := by
    intro p hp
    exact Nat.pos_of_ne_zero (by intro h;apply hf p hp;rw [hg p,h,mul_zero])
  have hs : sig s = ∏ p ∈ D, f p := by
    have h := ArithmeticFunction.IsMultiplicative.multiplicative_factorization
      (ArithmeticFunction.sigma 1) ArithmeticFunction.isMultiplicative_sigma d.ps.ne'
    rw [Nat.prod_factorization_eq_prod_primeFactors] at h
    simpa [sig, f, D, ArithmeticFunction.sigma_one_apply] using h
  have ht : tailQ q s = ∏ p ∈ D, q^(t p) := by
    unfold tailQ
    rw [hs,Nat.factorization_prod_apply hf,Finset.prod_pow_eq_pow_sum]
  have hgp : G = ∏ p ∈ D, g p := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < tailQ q s from pow_pos d.pq.pos _)
    rw [← hG,hs,ht,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p _ => hg p)
  let F := fun p : ℕ => s.factorization p=2
  let I := D.filter F
  let J := D.filter (fun p => ¬ F p)
  have hi : I ⊆ D := Finset.filter_subset _ _
  have hJ : J ⊆ D := Finset.filter_subset _ _
  have hJ4 : ∀ p ∈ J, s.factorization p=4 := fun p hp =>
    (d.tail_even (hJ hp)).resolve_left (Finset.mem_filter.mp hp).2
  have hsplit : G=(∏ p ∈ I, g p)*(∏ p ∈ J, g p) := hgp.trans
    (Finset.prod_filter_mul_prod_filter_not D F g).symm
  have hweight : weight q s=q*(∏ p ∈ I, q^(t p))*(∏ p ∈ J, q^(t p)) := by
    unfold weight
    rw [ht,← Finset.prod_filter_mul_prod_filter_not D F,mul_assoc]
  obtain ⟨p,X,u,hp,hu,hX,hx⟩ :=
    Coupled.choose_cell (a:=a) (s:=s) (k:=2) I t g d.pq d.oq hq h3 (.inl rfl)
      (fun p hp => hg0 p (hi hp)) (by
        intro p hp
        have he : s.factorization p=2 := (Finset.mem_filter.mp hp).2
        refine ⟨Nat.prime_of_mem_primeFactors (hi hp),d.odd_s.of_dvd_nat
          (Nat.dvd_of_mem_primeFactors (hi hp)),(d.small p (hi hp)).1,he,?_⟩
        rw [← he]
        exact hg p)
  obtain ⟨r,Y,v,hr,hv,hY,hy⟩ :=
    Coupled.choose_cell (a:=a) (s:=s) (k:=4) J t g d.pq d.oq hq h3 (.inr rfl)
      (fun p hp => hg0 p (hJ hp)) (by
        intro p hp
        refine ⟨Nat.prime_of_mem_primeFactors (hJ hp),d.odd_s.of_dvd_nat
          (Nat.dvd_of_mem_primeFactors (hJ hp)),(d.small p (hJ hp)).1,hJ4 p hp,?_⟩
        rw [← hJ4 p hp]
        exact hg p)
  refine ⟨p,r,X,Y,u,v,hp,hr,(Nat.mul_le_mul hu hv).trans_eq hsplit.symm,?_,?_⟩
  · rw [hweight,mul_assoc]
    exact (Nat.mul_le_mul hX hY).trans (Nat.le_mul_of_pos_left _ d.pq.pos)
  simp only [ite_true] at hx
  simp only [show ¬(4:ℕ)=2 by decide,ite_false] at hy
  rw [hweight,hsplit]
  calc
    _ = q^15*(((∏ p ∈ I, q^(t p))^15*u^140)*((∏ p ∈ J, q^(t p))^15*v^226)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul hx hy)
    _ = _ := by ring

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Empty.Grid

structure Square (b q β i L : ℕ) : Prop where
  hb : 11 ≤ b
  pq : q.Prime
  hl : 0 < L
  hB : q^β ∣ row b
  hd : b^2 ∣ q^i+L
  hbL : b*L ≤ q^i
  hi : β ≤ i

namespace Square
variable {b q β i L k : ℕ} (d : Square b q β i L)
include d

lemma basic : (q^β)^7 ≤ b^2*(q^i)^2*L^5*2^25 := by
  have h : q^i=q^(i-β)*q^β := by rw [← pow_add,Nat.sub_add_cancel d.hi]
  have hb := d.hb
  have hv := power_estimate (by omega) d.pq d.hl
    (d.hbL.trans_eq h) d.hB (h ▸ d.hd : b^2 ∣ q^(i-β)*q^β+L) ⟨β,rfl⟩ ⟨i-β,rfl⟩
  rw [h]
  linarith only [Nat.mul_le_mul_right ((q^β)^2) hv,
    Nat.zero_le (b^2*(q^(i-β))^2*L^5*(q^β)^2)]

lemma reverse_of (hk : 2 ≤ k) (hk' : k ≤ 5) (h : i ≤ k*β) :
    q^i ≤ b^(2*k-2)*L*2^(k+1) := by
  let D := q^(k*β-i)
  have he : q^i*D=(q^β)^k := by rw [← pow_mul,mul_comm β];unfold D;rw [← pow_add,Nat.add_sub_of_le h]
  have hd : b^2 ∣ 1*(q^β)^k+D*L := by
    rw [one_mul,← he,mul_comm D,← add_mul]
    exact dvd_mul_of_dvd_left d.hd _
  obtain ⟨M,hM⟩ := d.hB
  have hb := d.hb
  have hp : 0 < b := by omega
  have h1 := Nat.le_of_dvd (by positivity : 0 < 1*(k*b+1)+(D*L)*M^k)
    (ScBounds.sq_shift hM hd)
  have h2 : 2*(k*b+1) ≤ b^2 := by nlinarith [Nat.mul_le_mul_right b hk']
  have h3 : b^2 ≤ 2*D*L*M^k := by linarith only [h1,h2]
  have hm : q^β*M ≤ 2*b^2 := hM.symm.le.trans (row_bound (by omega)).le
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 2)
  calc
    _ ≤ q^i*(2*D*L*M^k) := Nat.mul_le_mul_left _ h3
    _ = (q^β*M)^k*L*2 := by rw [mul_pow,← he];ring
    _ ≤ (2*b^2)^k*L*2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm k))
    _ = _ := by rw [mul_pow,← pow_mul,pow_succ (2:ℕ) k,
      show b^(2*k)=b^(2*k-2)*b^2 by rw [← pow_add,Nat.sub_add_cancel (by omega)]];ring

lemma reverse (hk : 2 ≤ k) (hk' : k ≤ 5) :
    (q^β)^k ≤ q^i ∨ q^i ≤ b^(2*k-2)*L*2^(k+1) := by
  rcases le_total (k*β) i with h|h
  · exact .inl (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.pq.pos h)
  exact .inr (d.reverse_of hk hk' h)

lemma forward (hk : 2 ≤ k) (hk' : k ≤ 5) :
    q^i ≤ (q^β)^k ∨ b*(q^β)^k ≤ q^i*2^4 ∨ (q^β)^k ≤ b^(2*k-2)*L*2^(k+1) := by
  rcases le_total i (k*β) with h|h
  · exact .inl (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.pq.pos h)
  right
  let K := q^(i-k*β)
  have he : q^i=K*(q^β)^k := by
    unfold K;rw [← pow_mul,mul_comm β,← pow_add,Nat.sub_add_cancel h]
  have hd := d.hd
  rw [he] at hd
  obtain ⟨M,hM⟩ := d.hB
  have hb := d.hb
  have hp : 0 < b := by omega
  have hK : 0 < K := pow_pos d.pq.pos _
  have h1 := Nat.le_of_dvd (by positivity : 0 < K*(k*b+1)+L*M^k) (ScBounds.sq_shift hM hd)
  rcases le_total (2*L*M^k) (b^2) with h2|h2
  · left
    have hb1 : b ≤ 16*K := by
      apply Nat.le_of_mul_le_mul_right _ hp
      have : k*b+1 ≤ 8*b := by have := Nat.mul_le_mul_right b hk';omega
      linarith only [h1,h2,Nat.mul_le_mul_left K this]
    rw [he]
    linarith only [Nat.mul_le_mul_right ((q^β)^k) hb1]
  right
  have hm : q^β*M ≤ 2*b^2 := hM.symm.le.trans (row_bound (by omega)).le
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 2)
  calc
    _ ≤ (q^β)^k*(2*L*M^k) := Nat.mul_le_mul_left _ h2
    _ = (q^β*M)^k*L*2 := by rw [mul_pow];ring
    _ ≤ (2*b^2)^k*L*2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm k))
    _ = _ := by rw [mul_pow,← pow_mul,pow_succ (2:ℕ) k,
      show b^(2*k)=b^(2*k-2)*b^2 by rw [← pow_add,Nat.sub_add_cancel (by omega)]];ring

lemma norm (hk : 2 ≤ k) (hk' : k ≤ 5) :
    q^i ≤ (q^β)^k ∨ b^2*(q^β)^(2*k-1) ≤ (q^i)^2*2^9 ∨
      (q^β)^(2*k-1) ≤ b^(4*k-6)*L^2*2^(2*k+1) := by
  rcases le_total i (k*β) with h|h
  · exact .inl (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.pq.pos h)
  right
  let K := q^(i-k*β)
  have he : q^i=K*(q^β)^k := by
    unfold K;rw [← pow_mul,mul_comm β,← pow_add,Nat.sub_add_cancel h]
  have hd := d.hd
  rw [he] at hd
  obtain ⟨M,hM⟩ := d.hB
  have hb := d.hb
  have hp : 0 < b := by omega
  have hK : 0 < K := pow_pos d.pq.pos _
  rcases power_norm (by omega) (show 0 < k by omega) hK hM hd with h1|h1
  · left
    have h2 : b^2 ≤ q^β*(2^9*K^2) := by
      have h3 : M ≤ 2^9*K^2 := by
        refine h1.trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_right K (show 3*k ≤ 15 by omega)) 2).trans ?_)
        linarith only [Nat.zero_le (K^2)]
      exact (show b^2 ≤ row b by unfold row;omega).trans
        (hM.le.trans (Nat.mul_le_mul_left _ h3))
    refine (Nat.mul_le_mul_right _ h2).trans_eq ?_
    rw [he,mul_pow,← pow_mul (q^β) k 2,mul_comm k 2,show (q^β)^(2*k)=(q^β)^(2*k-1)*q^β by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    ring
  right
  have hm : q^β*M ≤ 2*b^2 := hM.symm.le.trans (row_bound (by omega)).le
  have hm0 : 0 < M := by by_contra! h0;rw [show M=0 by omega,mul_zero] at hM;unfold row at hM;omega
  have h2 : b^4 ≤ M^(2*k-1)*L^2*4 := by
    apply Nat.le_of_mul_le_mul_left _ hm0
    refine h1.trans_eq ?_
    rw [mul_pow,← pow_mul,mul_comm k 2,show M^(2*k)=M^(2*k-1)*M by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    ring
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 4)
  calc
    _ ≤ (q^β)^(2*k-1)*(M^(2*k-1)*L^2*4) := Nat.mul_le_mul_left _ h2
    _ = (q^β*M)^(2*k-1)*L^2*4 := by rw [mul_pow];ring
    _ ≤ (2*b^2)^(2*k-1)*L^2*4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm _))
    _ = _ := by
      rw [mul_pow,← pow_mul,show 2*(2*k-1)=4*k-6+4 by omega,pow_add,
        show 2*k+1=2*k-1+2 by omega,pow_add]
      ring

lemma peak (hk : 2 ≤ k) (hk' : k ≤ 5) :
    b*(q^β)^k ≤ q^i*2^4 ∨ (q^β)^k ≤ b^(2*k-2)*L*2^(k+1) ∨
    q^i ≤ b^(2*k-2)*L*2^(k+1) := by
  rcases d.forward hk hk' with h|h|h
  · rw [← pow_mul,mul_comm β,Nat.pow_le_pow_iff_right d.pq.one_lt] at h
    exact .inr (.inr (d.reverse_of hk hk' h))
  · exact .inl h
  exact .inr (.inl h)

lemma peak_norm (hk : 2 ≤ k) (hk' : k ≤ 5) :
    b^2*(q^β)^(2*k-1) ≤ (q^i)^2*2^9 ∨ (q^β)^(2*k-1) ≤ b^(4*k-6)*L^2*2^(2*k+1) ∨
    q^i ≤ b^(2*k-2)*L*2^(k+1) := by
  rcases d.norm hk hk' with h|h|h
  · rw [← pow_mul,mul_comm β,Nat.pow_le_pow_iff_right d.pq.one_lt] at h
    exact .inr (.inr (d.reverse_of hk hk' h))
  · exact .inl h
  exact .inr (.inl h)

set_option maxHeartbeats 1000000 in
lemma low (hb : 13 ≤ b) (hhi : i ≤ 2*β) :
    (q^β)^7 ≤ b^4*L^6*2^23 ∧ (q^β)*q^i ≤ b^2*L^2*2^5 := by
  have hq := d.pq.pos
  have hlo := d.hi
  have hd := d.hd
  have hB := d.hB
  have hb0 : 0 < b := by omega
  let K := q^(i-β)
  let F := q^(2*β-i)
  have hk : 0 < K := pow_pos hq _
  have hI : q^i=K*q^β := by
    unfold K
    rw [← pow_add,Nat.sub_add_cancel hlo]
  have hR : q^β=K*F := by
    unfold K F
    rw [← pow_add,show i-β+(2*β-i)=β by omega]
  have hcmp : F ∣ K ∨ K ∣ F := by
    unfold F K
    rcases le_total (2*β-i) (i-β) with h|h
    · exact .inl (pow_dvd_pow _ h)
    · exact .inr (pow_dvd_pow _ h)
  obtain ⟨M,hm⟩ := hB
  have hB' : row b=K*(F*M) := by rw [hm,hR,mul_assoc]
  have hdiv : b^2 ∣ K*(b+1)+L*M := by
    have ht := dvd_mul_of_dvd_left hd M
    rw [show (q^i+L)*M=b^2*K+(K*(b+1)+L*M) by
      rw [hI]
      unfold row at hm
      linarith only [congrArg (fun x => K*x) hm]] at ht
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp ht
  have hml : L*M ≤ 2*b*K := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hq β)
    have h1 : b*L ≤ K*q^β := d.hbL.trans_eq hI
    have h2 : q^β*M ≤ 2*b^2 := hm.symm.le.trans (row_bound (by omega)).le
    apply Nat.le_of_mul_le_mul_left _ hb0
    linarith only [Nat.mul_le_mul_right (q^β*M) h1,Nat.mul_le_mul_left (K*q^β) h2]
  have hM : 8*(q^β*M) ≤ 9*b^2 := by rw [← hm];unfold row;nlinarith
  obtain ⟨_,hw,hz⟩ := ScBounds.first_aux hb hk hB' rfl hcmp hdiv hml
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < b^10 by positivity)
    linarith only [Nat.mul_le_mul_right ((q^β)^7) hz,
      Nat.mul_le_mul_right (L^6) (Nat.pow_le_pow_left hM 7),Nat.zero_le (b^14*L^6)]
  rw [hI]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < b^2 by positivity)
  linarith only [Nat.mul_le_mul_right ((q^β)^2) hw,
    Nat.mul_le_mul_right (L^2) (Nat.pow_le_pow_left hM 2),Nat.zero_le (b^4*L^2)]

set_option maxHeartbeats 1600000 in
lemma mid (hb : 13 ≤ b) :
    ((q^β)^3 ≤ q^i ∨ (q^β)^13 ≤ b^16*L^6*2^48) ∧
    ((q^β)^3 ≤ q^i ∨ (q^β)^2*q^i ≤ b^6*L^2*2^11) := by
  rcases le_total (3*β) i with h|h
  · have he : (q^β)^3 ≤ q^i := by
      rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.pq.pos h
    exact ⟨.inl he,.inl he⟩
  have hM := (Nat.le_of_dvd (by unfold row;omega) d.hB).trans (row_bound (by omega)).le
  rcases le_total i (2*β) with h2|h2
  · obtain ⟨h1,h3⟩ := d.low hb h2
    refine ⟨.inr ?_,.inr ?_⟩
    · linarith only [Nat.mul_le_mul h1 (Nat.pow_le_pow_left hM 6),Nat.zero_le (b^16*L^6)]
    have h4 := Nat.pow_le_pow_right (show 0 < b by omega) (show 4 ≤ 6 by decide)
    linarith only [Nat.mul_le_mul h3 hM,Nat.mul_le_mul_right (L^2) h4,Nat.zero_le (b^6*L^2)]
  refine ⟨.inr ?_,.inr ?_⟩
  · have hh := middle_second_power (by omega) d.pq.pos h2 h d.hB d.hd
    linarith only [hh,Nat.zero_le (L^6*b^16)]
  let K := q^(i-2*β)
  let F := q^(3*β-i)
  have hk : 0 < K := pow_pos d.pq.pos _
  have he : q^i = K*(q^β)^2 := by
    unfold K
    rw [← pow_mul,← pow_add,show i-2*β+β*2=i by omega]
  have hKF : q^β = K*F := by
    unfold K F
    rw [← pow_add,show i-2*β+(3*β-i)=β by omega]
  obtain ⟨M,hm⟩ := d.hB
  have hB' : row b=K*(F*M) := by rw [hm,hKF,mul_assoc]
  have hd := d.hd
  rw [he] at hd
  have ht := (middle_return_bound (by omega) hk hB' (ScBounds.sq_shift hm hd)).1
  have hm' : q^β*M ≤ 2*b^2 := hm.symm.le.trans (row_bound (by omega)).le
  rw [he]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < b^2 by positivity)
  linarith only [Nat.mul_le_mul_right ((q^β)^4) ht,
    Nat.mul_le_mul_right (L^2) (Nat.pow_le_pow_left hm' 4),Nat.zero_le (b^8*L^2)]

lemma shift (hk : 2 ≤ k) :
    q^i ≤ (q^β)^(k+1) → (q^β)^k ≤ q^i →
    q^i*(q^β)^k ≤ b^(4*k-2)*L^2*2^(5*k+5) := by
  intro hhi hlo
  rw [← pow_mul,Nat.pow_le_pow_iff_right d.pq.one_lt] at hhi hlo
  let K := q^(i-β*k)
  have hK : K ∣ q^β := pow_dvd_pow _ (by rw [mul_add,mul_one] at hhi;omega)
  have he : q^i=(q^β)^k*K := by unfold K;rw [← pow_mul,← pow_add,Nat.add_sub_of_le hlo]
  obtain ⟨M,hm⟩ := d.hB
  have hd := d.hd
  rw [he] at hd
  have hb := d.hb
  have ht := shift_square hb d.hl hm hK hd
  have hm' : q^β*M ≤ 2*b^2 := hm.symm.le.trans (row_bound (by omega)).le
  apply Nat.le_of_mul_le_mul_right _ (show 0 < b^2 by positivity)
  calc
    _ = K*b^2*((q^β)^k)^2 := by rw [he];ring
    _ ≤ 2^(3*k+5)*(L*M^k)^2*((q^β)^k)^2 := Nat.mul_le_mul_right _ ht
    _ = 2^(3*k+5)*L^2*((q^β*M)^k)^2 := by rw [mul_pow, mul_pow (q^β) M k]; ring
    _ ≤ 2^(3*k+5)*L^2*((2*b^2)^k)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hm' k) 2)
    _ = _ := by
      rw [mul_pow (2:ℕ) (b^2),mul_pow (2^k),← pow_mul (2:ℕ) k 2,← pow_mul (b^2),← pow_mul b,
        show 2*(k*2)=4*k-2+2 by omega,pow_add b,show 5*k+5=3*k+5+k*2 by omega,
        pow_add 2 (3*k+5)]
      ring

end Square
end Empty.Grid
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Supply


private def blocks (n m : ℕ) : Bool :=
  (List.range m).all fun i =>
    (List.range 128).all fun j => n % (128*i+j+2) != 0

private lemma check_prime {n m : ℕ} (hn : 2 ≤ n) (hb : n < (128*m+2)^2)
    (ht : blocks n m = true) : n.Prime := by
  by_contra h
  have hu : n.minFac < 128*m+2 := by
    by_contra! hw
    exact hb.not_ge ((Nat.pow_le_pow_left hw 2).trans (Nat.minFac_sq_le_self (by omega) h))
  have hf := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  have h1 := List.all_eq_true.mp ht ((n.minFac-2)/128) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 ((n.minFac-2) % 128) (List.mem_range.mpr (by omega))
  rw [show 128*((n.minFac-2)/128)+(n.minFac-2) % 128+2=n.minFac by omega,
    Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)] at h2
  simp at h2

lemma pr3 : Nat.Prime 3 := by decide

lemma pr5 : Nat.Prime 5 := by decide

lemma pr7 : Nat.Prime 7 := by decide

lemma pr11 : Nat.Prime 11 := by decide

lemma pr13 : Nat.Prime 13 := by decide

lemma pr19 : Nat.Prime 19 := by decide

lemma pr31 : Nat.Prime 31 := by decide

lemma pr37 : Nat.Prime 37 := by decide

lemma pr41 : Nat.Prime 41 := by decide

lemma pr43 : Nat.Prime 43 := by decide

lemma pr61 : Nat.Prime 61 := by decide

lemma pr67 : Nat.Prime 67 := by decide

lemma pr71 : Nat.Prime 71 := by decide

lemma pr79 : Nat.Prime 79 := by decide

lemma pr97 : Nat.Prime 97 := by decide

lemma pr127 : Nat.Prime 127 := by norm_num

lemma pr131 : Nat.Prime 131 := by norm_num

lemma pr151 : Nat.Prime 151 := by norm_num

lemma pr157 : Nat.Prime 157 := by norm_num

lemma pr181 : Nat.Prime 181 := by norm_num

lemma pr193 : Nat.Prime 193 := by norm_num

lemma pr199 : Nat.Prime 199 := by norm_num

lemma pr211 : Nat.Prime 211 := by norm_num

lemma pr271 : Nat.Prime 271 := by norm_num

lemma pr277 : Nat.Prime 277 := by norm_num

lemma pr307 : Nat.Prime 307 := by norm_num

lemma pr313 : Nat.Prime 313 := by norm_num

lemma pr331 : Nat.Prime 331 := by norm_num

lemma pr367 : Nat.Prime 367 := by norm_num

lemma pr409 : Nat.Prime 409 := by norm_num

lemma pr433 : Nat.Prime 433 := by norm_num

lemma pr541 : Nat.Prime 541 := by norm_num

lemma pr631 : Nat.Prime 631 := by norm_num

lemma pr701 : Nat.Prime 701 := by norm_num

lemma pr733 : Nat.Prime 733 := by norm_num

lemma pr761 : Nat.Prime 761 := by norm_num

lemma pr911 : Nat.Prime 911 := by norm_num

lemma pr1009 : Nat.Prime 1009 := by norm_num

lemma pr1051 : Nat.Prime 1051 := by norm_num

lemma pr1063 : Nat.Prime 1063 := by norm_num

lemma pr1321 : Nat.Prime 1321 := by norm_num

lemma pr1621 : Nat.Prime 1621 := by norm_num

lemma pr1693 : Nat.Prime 1693 := by norm_num

lemma pr1723 : Nat.Prime 1723 := by norm_num

lemma pr1783 : Nat.Prime 1783 := by norm_num

lemma pr1801 : Nat.Prime 1801 := by norm_num

lemma pr2221 : Nat.Prime 2221 := by norm_num

lemma pr2801 : Nat.Prime 2801 := by norm_num

lemma pr3169 : Nat.Prime 3169 := by norm_num

lemma pr3221 : Nat.Prime 3221 := by norm_num

lemma pr3463 : Nat.Prime 3463 := by norm_num

lemma pr3541 : Nat.Prime 3541 := by norm_num

lemma pr4271 : Nat.Prime 4271 := by norm_num

lemma pr4933 : Nat.Prime 4933 := by norm_num

lemma pr5113 : Nat.Prime 5113 := by norm_num

lemma pr5231 : Nat.Prime 5231 := by norm_num

lemma pr5233 : Nat.Prime 5233 := by norm_num

lemma pr5419 : Nat.Prime 5419 := by norm_num

lemma pr5581 : Nat.Prime 5581 := by norm_num

lemma pr6101 : Nat.Prime 6101 := by norm_num

lemma pr8011 : Nat.Prime 8011 := by norm_num

lemma pr9439 : Nat.Prime 9439 := by norm_num

lemma pr14083 : Nat.Prime 14083 := by norm_num

lemma pr14621 : Nat.Prime 14621 := by norm_num

lemma pr17351 : Nat.Prime 17351 := by norm_num

lemma pr21491 : Nat.Prime 21491 := by norm_num

lemma pr21787 : Nat.Prime 21787 := by norm_num

lemma pr24889 : Nat.Prime 24889 := by norm_num

lemma pr26881 : Nat.Prime 26881 := by norm_num

lemma pr30941 : Nat.Prime 30941 := by norm_num

lemma pr37861 : Nat.Prime 37861 := by norm_num

lemma pr42073 : Nat.Prime 42073 := by norm_num

lemma pr44041 : Nat.Prime 44041 := by norm_num

lemma pr46601 : Nat.Prime 46601 := by norm_num

lemma pr55897 : Nat.Prime 55897 := by norm_num

lemma pr63601 : Nat.Prime 63601 := by norm_num

lemma pr88741 : Nat.Prime 88741 := by norm_num

lemma pr154543 : Nat.Prime 154543 := by norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
lemma pr235003 : Nat.Prime 235003 := check_prime (m:=4) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
lemma pr262321 : Nat.Prime 262321 := check_prime (m:=4) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
lemma pr292561 : Nat.Prime 292561 := check_prime (m:=5) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
lemma pr492103 : Nat.Prime 492103 := check_prime (m:=6) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
lemma pr579281 : Nat.Prime 579281 := check_prime (m:=6) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
lemma pr732541 : Nat.Prime 732541 := check_prime (m:=7) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
lemma pr830833 : Nat.Prime 830833 := check_prime (m:=8) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
lemma pr990151 : Nat.Prime 990151 := check_prime (m:=8) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
lemma pr1645747 : Nat.Prime 1645747 := check_prime (m:=11) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
lemma pr1956611 : Nat.Prime 1956611 := check_prime (m:=11) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
lemma pr3348577 : Nat.Prime 3348577 := check_prime (m:=15) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
lemma pr3500201 : Nat.Prime 3500201 := check_prime (m:=15) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
lemma pr5885051 : Nat.Prime 5885051 := check_prime (m:=19) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
lemma pr6294091 : Nat.Prime 6294091 := check_prime (m:=20) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
lemma pr8715961 : Nat.Prime 8715961 := check_prime (m:=24) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
lemma pr10378063 : Nat.Prime 10378063 := check_prime (m:=26) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
lemma pr15349897 : Nat.Prime 15349897 := check_prime (m:=31) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
lemma pr16445251 : Nat.Prime 16445251 := check_prime (m:=32) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
lemma pr17884211 : Nat.Prime 17884211 := check_prime (m:=34) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
lemma pr28792661 : Nat.Prime 28792661 := check_prime (m:=42) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
lemma pr39449441 : Nat.Prime 39449441 := check_prime (m:=50) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
lemma pr48037081 : Nat.Prime 48037081 := check_prime (m:=55) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
lemma pr168820969 : Nat.Prime 168820969 := check_prime (m:=102) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
lemma pr262209281 : Nat.Prime 262209281 := check_prime (m:=127) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
lemma pr1445413861 : Nat.Prime 1445413861 := check_prime (m:=298) (by decide) (by decide) (by decide +kernel)


end Supply

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux SmallRows
namespace Empty.Five

variable {p r q Y X N k j : ℕ}

lemma size {s t : ℕ} (h : (s:ZMod N)=t) (hne : s≠t) : N ≤ s+t := by
  by_contra! hlt
  have he := (ZMod.natCast_eq_natCast_iff s t N).mp h
  exact hne (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt (show s<N by omega),
    Nat.mod_eq_of_lt (show t<N by omega)] using he)

lemma roots (hp : 0<p) (hr : 0<r) (hj : 1≤j) (hj4 : j≤4)
    (hd : N ∣ Y^k) (h5 : p^5 ≡ 1 [MOD Y]) (hr5 : r^5 ≡ 1 [MOD N])
    (he : p^j ≡ r [MOD Y]) :
    ∃ v : ZMod N, (v-1)^k=0 ∧ v^5=(p:ZMod N)^5 ∧ v^j*r=p^j ∧
      (j=4 → v=(p:ZMod N)*r) := by
  obtain ⟨d,w,h0,h1,h2⟩ : ∃ d w : ℕ, j*d+1=5*w ∧ d*j+1=5*w ∧ (j=4 → d=1) := by
    interval_cases j
    · exact ⟨4,1,by decide,by decide,by decide⟩
    · exact ⟨2,1,by decide,by decide,by decide⟩
    · exact ⟨3,2,by decide,by decide,by decide⟩
    · exact ⟨1,1,by decide,by decide,by decide⟩
  have hu : p*r^d ≡ 1 [MOD Y] := by
    calc
      _ ≡ p*(p^j)^d [MOD Y] := (he.symm.pow d).mul_left p
      _ = (p^5)^w := by rw [← pow_mul,mul_comm p,← pow_succ,h0,pow_mul]
      _ ≡ 1 [MOD Y] := by simpa only [one_pow] using h5.pow w
  have hl : N ∣ (p*r^d-1)^k := hd.trans (pow_dvd_pow_of_dvd
    ((Nat.modEq_iff_dvd' (show 1≤p*r^d from Nat.mul_pos hp (pow_pos hr _))).mp hu.symm) k)
  have hr' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr5
  push_cast at hr'
  refine ⟨(p:ZMod N)*r^d,?_,?_,?_,?_⟩
  · have hz := (ZMod.natCast_eq_zero_iff _ N).mpr hl
    rw [Nat.cast_pow,Nat.cast_sub (show 1≤p*r^d from Nat.mul_pos hp (pow_pos hr _))] at hz
    push_cast at hz
    exact hz
  · rw [mul_pow,← pow_mul,mul_comm d,pow_mul,hr',one_pow,mul_one]
  · rw [mul_pow,← pow_mul,mul_assoc,← pow_succ,h1,pow_mul,hr',one_pow,mul_one]
  intro h
  rw [h2 h,pow_one]

set_option maxHeartbeats 1400000 in
private lemma seven1 (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) (hp0 : 20≤p)
    (hd : N ∣ Y^7) (h5 : p^5 ≡ 1 [MOD Y]) (hr5 : r^5 ≡ 1 [MOD N])
    (he : p^1 ≡ r [MOD Y]) : N ≤ 2^16*p^23 ∨ N ≤ 2^16*r*p^11 := by
  obtain ⟨v,hv,hv5,hvj,_⟩ := roots hp.pos hr.pos (by decide : 1 ≤ 1) (by decide) hd h5 hr5 he
  have h0 : 150+1575*v^5+1400*v^10+42*v^16 = 308*v+1848*v^6+1008*v^11+3*v^21 := by
    linear_combination (-150 - 742*v - 2044*v^2 - 3976*v^3 - 5628*v^4 - 6195*v^5 - 5481*v^6 - 3972*v^7 - 2478*v^8 - 1344*v^9 - 630*v^10 - 252*v^11 - 84*v^12 - 21*v^13 - 3*v^14)*hv
  have h1 : ((↑(150*r+1575*p^5*r+1400*p^10*r+42*p^16 : ℕ)):ZMod N)=↑(308*p+1848*p^6+1008*p^11+3*p^21 : ℕ) := by
    push_cast
    have hmid : (r:ZMod N)*(150+1575*((p:ZMod N)^5)^1+1400*((p:ZMod N)^5)^2)+(p:ZMod N)^1*(42*((p:ZMod N)^5)^3)=(p:ZMod N)^1*(308+1848*((p:ZMod N)^5)^1+1008*((p:ZMod N)^5)^2+3*((p:ZMod N)^5)^4) := by
      rw [← hv5,← hvj]
      linear_combination (r:ZMod N)*h0
    linear_combination hmid
  have h2 : 150*r+1575*p^5*r+1400*p^10*r+42*p^16 ≠ 308*p+1848*p^6+1008*p^11+3*p^21 := by
    intro h
    have hx : p ∣ 150*r := by
      apply (ZMod.natCast_eq_zero_iff _ p).mp
      have h2 := congrArg (fun n : ℕ => (n:ZMod p)) h
      push_cast at h2 ⊢
      simpa [ZMod.natCast_self] using h2
    have he := (hp.dvd_mul.mp hx).resolve_right (fun w => hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp w))
    change p ∣ 2*(5*15) at he
    rcases hp.dvd_mul.mp he with hh|hh
    · have := Nat.le_of_dvd (by decide : 0<2) hh
      omega
    rcases hp.dvd_mul.mp hh with hh|hh
    · have := Nat.le_of_dvd (by decide : 0<5) hh
      omega
    have := Nat.le_of_dvd (by decide : 0<15) hh
    omega
  have hm := size h1 h2
  by_contra! hh
  linarith only [hm,hh.1,hh.2,
    Nat.le_mul_of_pos_left r (pow_pos hp.pos 11),
    Nat.mul_le_mul_right r (Nat.pow_le_pow_right hp.pos (by decide : 5 ≤ 11)),
    Nat.mul_le_mul_right r (Nat.pow_le_pow_right hp.pos (by decide : 10 ≤ 11)),
    Nat.pow_le_pow_right hp.pos (by decide : 1 ≤ 23),
    Nat.pow_le_pow_right hp.pos (by decide : 6 ≤ 23),
    Nat.pow_le_pow_right hp.pos (by decide : 11 ≤ 23),
    Nat.pow_le_pow_right hp.pos (by decide : 16 ≤ 23),
    Nat.pow_le_pow_right hp.pos (by decide : 21 ≤ 23),
    show 1 ≤ p^23 from pow_pos hp.pos _,
    Nat.zero_le (r*p^11)]

set_option maxHeartbeats 1400000 in
private lemma seven2 (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) (hp0 : 20≤p)
    (hd : N ∣ Y^7) (h5 : p^5 ≡ 1 [MOD Y]) (hr5 : r^5 ≡ 1 [MOD N])
    (he : p^2 ≡ r [MOD Y]) : N ≤ 2^16*p^23 ∨ N ≤ 2^16*r*p^11 := by
  obtain ⟨v,hv,hv5,hvj,_⟩ := roots hp.pos hr.pos (by decide : 1 ≤ 2) (by decide) hd h5 hr5 he
  have h0 : 300+4400*v^5+4675*v^10+176*v^17 = 1309*v^2+5984*v^7+2244*v^12+14*v^22 := by
    linear_combination (-300 - 2100*v - 7091*v^2 - 16037*v^3 - 26348*v^4 - 33044*v^5 - 33110*v^6 - 27258*v^7 - 19096*v^8 - 11704*v^9 - 6292*v^10 - 2940*v^11 - 1176*v^12 - 392*v^13 - 98*v^14 - 14*v^15)*hv
  have h1 : ((↑(300*r+4400*p^5*r+4675*p^10*r+176*p^17 : ℕ)):ZMod N)=↑(1309*p^2+5984*p^7+2244*p^12+14*p^22 : ℕ) := by
    push_cast
    have hmid : (r:ZMod N)*(300+4400*((p:ZMod N)^5)^1+4675*((p:ZMod N)^5)^2)+(p:ZMod N)^2*(176*((p:ZMod N)^5)^3)=(p:ZMod N)^2*(1309+5984*((p:ZMod N)^5)^1+2244*((p:ZMod N)^5)^2+14*((p:ZMod N)^5)^4) := by
      rw [← hv5,← hvj]
      linear_combination (r:ZMod N)*h0
    linear_combination hmid
  have h2 : 300*r+4400*p^5*r+4675*p^10*r+176*p^17 ≠ 1309*p^2+5984*p^7+2244*p^12+14*p^22 := by
    intro h
    have hx : p ∣ 300*r := by
      apply (ZMod.natCast_eq_zero_iff _ p).mp
      have h2 := congrArg (fun n : ℕ => (n:ZMod p)) h
      push_cast at h2 ⊢
      simpa [ZMod.natCast_self] using h2
    have he := (hp.dvd_mul.mp hx).resolve_right (fun w => hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp w))
    change p ∣ 2*(10*15) at he
    rcases hp.dvd_mul.mp he with hh|hh
    · have := Nat.le_of_dvd (by decide : 0<2) hh
      omega
    rcases hp.dvd_mul.mp hh with hh|hh
    · have := Nat.le_of_dvd (by decide : 0<10) hh
      omega
    have := Nat.le_of_dvd (by decide : 0<15) hh
    omega
  have hm := size h1 h2
  by_contra! hh
  linarith only [hm,hh.1,hh.2,
    Nat.le_mul_of_pos_left r (pow_pos hp.pos 11),
    Nat.mul_le_mul_right r (Nat.pow_le_pow_right hp.pos (by decide : 5 ≤ 11)),
    Nat.mul_le_mul_right r (Nat.pow_le_pow_right hp.pos (by decide : 10 ≤ 11)),
    Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 23),
    Nat.pow_le_pow_right hp.pos (by decide : 7 ≤ 23),
    Nat.pow_le_pow_right hp.pos (by decide : 12 ≤ 23),
    Nat.pow_le_pow_right hp.pos (by decide : 17 ≤ 23),
    Nat.pow_le_pow_right hp.pos (by decide : 22 ≤ 23),
    show 1 ≤ p^23 from pow_pos hp.pos _,
    Nat.zero_le (r*p^11)]

set_option maxHeartbeats 1400000 in
private lemma seven3 (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) (hp0 : 20≤p)
    (hd : N ∣ Y^7) (h5 : p^5 ≡ 1 [MOD Y]) (hr5 : r^5 ≡ 1 [MOD N])
    (he : p^3 ≡ r [MOD Y]) : N ≤ 2^16*p^23 ∨ N ≤ 2^16*r*p^11 := by
  obtain ⟨v,hv,hv5,hvj,_⟩ := roots hp.pos hr.pos (by decide : 1 ≤ 3) (by decide) hd h5 hr5 he
  have h0 : 175+4025*v^5+5175*v^10+161*v^18 = 1794*v^3+6279*v^8+1449*v^13+14*v^23 := by
    linear_combination (-175 - 1225*v - 4900*v^2 - 12906*v^3 - 24192*v^4 - 34643*v^5 - 39179*v^6 - 36260*v^7 - 28518*v^8 - 19516*v^9 - 11809*v^10 - 6307*v^11 - 2940*v^12 - 1176*v^13 - 392*v^14 - 98*v^15 - 14*v^16)*hv
  have h1 : ((↑(175*r+4025*p^5*r+5175*p^10*r+161*p^18 : ℕ)):ZMod N)=↑(1794*p^3+6279*p^8+1449*p^13+14*p^23 : ℕ) := by
    push_cast
    have hmid : (r:ZMod N)*(175+4025*((p:ZMod N)^5)^1+5175*((p:ZMod N)^5)^2)+(p:ZMod N)^3*(161*((p:ZMod N)^5)^3)=(p:ZMod N)^3*(1794+6279*((p:ZMod N)^5)^1+1449*((p:ZMod N)^5)^2+14*((p:ZMod N)^5)^4) := by
      rw [← hv5,← hvj]
      linear_combination (r:ZMod N)*h0
    linear_combination hmid
  have h2 : 175*r+4025*p^5*r+5175*p^10*r+161*p^18 ≠ 1794*p^3+6279*p^8+1449*p^13+14*p^23 := by
    intro h
    have hx : p ∣ 175*r := by
      apply (ZMod.natCast_eq_zero_iff _ p).mp
      have h2 := congrArg (fun n : ℕ => (n:ZMod p)) h
      push_cast at h2 ⊢
      simpa [ZMod.natCast_self] using h2
    have he := (hp.dvd_mul.mp hx).resolve_right (fun w => hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp w))
    change p ∣ 5*(5*7) at he
    rcases hp.dvd_mul.mp he with hh|hh
    · have := Nat.le_of_dvd (by decide : 0<5) hh
      omega
    rcases hp.dvd_mul.mp hh with hh|hh
    · have := Nat.le_of_dvd (by decide : 0<5) hh
      omega
    have := Nat.le_of_dvd (by decide : 0<7) hh
    omega
  have hm := size h1 h2
  by_contra! hh
  linarith only [hm,hh.1,hh.2,
    Nat.le_mul_of_pos_left r (pow_pos hp.pos 11),
    Nat.mul_le_mul_right r (Nat.pow_le_pow_right hp.pos (by decide : 5 ≤ 11)),
    Nat.mul_le_mul_right r (Nat.pow_le_pow_right hp.pos (by decide : 10 ≤ 11)),
    Nat.pow_le_pow_right hp.pos (by decide : 3 ≤ 23),
    Nat.pow_le_pow_right hp.pos (by decide : 8 ≤ 23),
    Nat.pow_le_pow_right hp.pos (by decide : 13 ≤ 23),
    Nat.pow_le_pow_right hp.pos (by decide : 18 ≤ 23),
    Nat.pow_le_pow_right hp.pos (by decide : 23 ≤ 23),
    show 1 ≤ p^23 from pow_pos hp.pos _,
    Nat.zero_le (r*p^11)]

set_option maxHeartbeats 1400000 in
private lemma seven4 (hp : p.Prime) (hr : r.Prime) (_hne : p ≠ r) (hp0 : 20≤p)
    (hd : N ∣ Y^7) (h5 : p^5 ≡ 1 [MOD Y]) (hr5 : r^5 ≡ 1 [MOD N])
    (he : p^4 ≡ r [MOD Y]) : N ≤ 2^16*p^23 ∨ N ≤ 2^16*r*p^11 := by
  obtain ⟨v,hv,hv5,_,hv4⟩ := roots hp.pos hr.pos (by decide : 1 ≤ 4) (by decide) hd h5 hr5 he
  have h0 : 399+4389*v^5+4389*v^10+209*v^15 = 825*v+5225*v^6+3325*v^11+11*v^20 := by
    linear_combination (-399 - 1968*v - 5397*v^2 - 10416*v^3 - 14490*v^4 - 15477*v^5 - 13024*v^6 - 8701*v^7 - 4873*v^8 - 2310*v^9 - 924*v^10 - 308*v^11 - 77*v^12 - 11*v^13)*hv
  have h1 : ((↑(399+4389*p^5+4389*p^10+209*p^15 : ℕ)):ZMod N)=↑(825*p*r+5225*p^6*r+3325*p^11*r+11*p^20 : ℕ) := by
    push_cast
    have hmid : 399+4389*((p:ZMod N)^5)^1+4389*((p:ZMod N)^5)^2+209*((p:ZMod N)^5)^3=(p:ZMod N)*r*(825+5225*((p:ZMod N)^5)^1+3325*((p:ZMod N)^5)^2)+11*((p:ZMod N)^5)^4 := by
      rw [← hv5,← hv4 rfl]
      linear_combination h0
    linear_combination hmid
  have h2 : 399+4389*p^5+4389*p^10+209*p^15 ≠ 825*p*r+5225*p^6*r+3325*p^11*r+11*p^20 := by
    intro h
    have he : p ∣ 399 := by
      apply (ZMod.natCast_eq_zero_iff _ p).mp
      have h2 := congrArg (fun n : ℕ => (n:ZMod p)) h
      push_cast at h2 ⊢
      simpa [ZMod.natCast_self] using h2
    change p ∣ 3*(7*19) at he
    rcases hp.dvd_mul.mp he with hh|hh
    · have := Nat.le_of_dvd (by decide : 0<3) hh
      omega
    rcases hp.dvd_mul.mp hh with hh|hh
    · have := Nat.le_of_dvd (by decide : 0<7) hh
      omega
    have := Nat.le_of_dvd (by decide : 0<19) hh
    omega
  have hm := size h1 h2
  by_contra! hh
  linarith only [hm,hh.1,hh.2,
    Nat.mul_le_mul_right r (Nat.pow_le_pow_right hp.pos (by decide : 1 ≤ 11)),
    Nat.mul_le_mul_right r (Nat.pow_le_pow_right hp.pos (by decide : 6 ≤ 11)),
    Nat.mul_le_mul_right r (Nat.pow_le_pow_right hp.pos (by decide : 11 ≤ 11)),
    Nat.pow_le_pow_right hp.pos (by decide : 5 ≤ 23),
    Nat.pow_le_pow_right hp.pos (by decide : 10 ≤ 23),
    Nat.pow_le_pow_right hp.pos (by decide : 15 ≤ 23),
    Nat.pow_le_pow_right hp.pos (by decide : 20 ≤ 23),
    show 1 ≤ p^23 from pow_pos hp.pos _,
    Nat.zero_le (r*p^11)]


lemma seven (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) (hp0 : 20≤p)
    (hd : N ∣ Y^7) (h5 : p^5 ≡ 1 [MOD Y]) (hr5 : r^5 ≡ 1 [MOD N])
    (hj : 1≤j) (hj4 : j≤4) (he : p^j ≡ r [MOD Y]) :
    N ≤ 2^16*p^23 ∨ N ≤ 2^16*r*p^11 := by
  interval_cases j
  · exact seven1 hp hr hne hp0 hd h5 hr5 he
  · exact seven2 hp hr hne hp0 hd h5 hr5 he
  · exact seven3 hp hr hne hp0 hd h5 hr5 he
  exact seven4 hp hr hne hp0 hd h5 hr5 he

end Empty.Five
end RedBOneOutsideHighValuationAux
